-- Adapted replay proofs using RKursatV PR #811 frontier equivalence.
import ProximityPrize.SubmissionLower.Band78A1_CaseI2Data
import ProximityPrize.SubmissionLower.Band78_CertDecode

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.CaseI2Certs1
noncomputable section

open Koala6978.Band78.CaseI2Core
open Koala6978.Band78.CertDecode
open Koala6978.Band78A1.CaseI2Data

private abbrev L := I2Cert.L
private abbrev S := I2Cert.S
private abbrev A := @all_cons_ok
private abbrev E := I2Cert.E
private def c_170_0_0 : I2Cert := (S 0 341 (L 46) (S 3 341 (L 39) (S 4 341 (L 46) (L 0))))
private theorem ok_170_0_0 : checkEntry [1, 2, 4, 8, 16] 0 0 c_170_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_1_0 : I2Cert := (S 0 336271 (S 0 275 (S 3 341 (L 35) (E [43,43])) (S 3 341 (L 35) (E [47,43]))) (S 3 341 (L 35) (S 4 341 (L 35) (E [63,59,59]))))
private theorem ok_170_1_0 : checkEntry [1, 2, 4, 8, 16] 1 0 c_170_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_1_1 : I2Cert := (S 0 66263137 (S 0 6442 (S 0 56 (S 0 4 (L 1) (S 3 341 (L 1) (S 4 341 (L 1) (L 1)))) (S 3 341 (E [63,51]) (S 4 341 (L 1) (E [63,59,47])))) (S 3 341 (S 4 341 (L 39) (S 2 341 (E [63,51]) (E [63,55,39]))) (S 4 341 (S 2 341 (L 43) (E [63,47,47])) (S 2 341 (E [63,59,43]) (L 1))))) (S 3 341 (S 4 341 (E [59,39]) (S 2 341 (E [59,51]) (L 1))) (S 4 341 (S 2 341 (E [59,43]) (E [55,47,47])) (S 2 341 (E [59,59,43]) (S 1 341 (E [25,59,55,47]) (S 0 4505 (L 1) (L 1)))))))
private theorem ok_170_1_1 : checkEntry [1, 2, 4, 8, 16] 1 1 c_170_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_2_0 : I2Cert := (S 1 336271 (S 1 275 (S 0 341 (L 78) (S 3 341 (L 71) (S 4 341 (L 78) (L 0)))) (S 0 341 (L 78) (S 3 341 (L 71) (S 4 341 (L 78) (L 2))))) (S 0 341 (L 78) (S 3 341 (L 71) (S 4 341 (L 78) (L 2)))))
private theorem ok_170_2_0 : checkEntry [1, 2, 4, 8, 16] 2 0 c_170_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_2_2 : I2Cert := (S 1 130488417 (S 1 6504 (S 1 56 (E [63,47]) (S 0 341 (L 78) (S 3 341 (L 39) (S 4 341 (L 78) (L 2))))) (E [63,47])) (S 0 341 (L 78) (S 3 341 (L 71) (S 4 341 (L 78) (L 2)))))
private theorem ok_170_2_2 : checkEntry [1, 2, 4, 8, 16] 2 2 c_170_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_3_0 : I2Cert := (S 0 336271 (S 1 336271 (S 1 275 (S 0 275 (S 3 341 (L 67) (E [11,91,11])) (S 3 341 (L 67) (E [79,91,11]))) (S 0 275 (S 3 341 (L 67) (E [11,91,11])) (S 3 341 (L 67) (E [79,91,11])))) (S 0 275 (S 3 341 (L 67) (E [63,11,11])) (S 3 341 (L 67) (E [63,79,75])))) (S 1 336271 (S 1 275 (S 3 341 (L 67) (E [63,91,11])) (S 3 341 (L 67) (S 4 341 (L 67) (L 1)))) (S 3 341 (L 67) (S 4 341 (L 67) (E [63,63,91,91])))))
private theorem ok_170_3_0 : checkEntry [1, 2, 4, 8, 16] 3 0 c_170_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_3_1 : I2Cert := (S 1 336271 (S 0 66263137 (S 0 6442 (S 1 275 (S 0 56 (S 0 4 (L 1) (S 3 341 (L 1) (S 4 341 (L 1) (L 1)))) (S 3 341 (E [63,83]) (E [63,79,7]))) (S 0 56 (S 0 4 (L 1) (S 3 341 (L 1) (S 4 341 (L 1) (L 1)))) (S 3 341 (E [63,83]) (E [63,79,7])))) (S 1 275 (S 3 341 (S 4 341 (L 39) (E [63,55,7])) (S 4 341 (E [63,47,47]) (E [63,91,51,43]))) (S 3 341 (S 4 341 (L 39) (E [63,55,7])) (S 4 341 (E [63,47,47]) (E [63,91,51,43]))))) (S 1 275 (S 3 341 (L 1) (S 4 341 (L 1) (L 1))) (S 3 341 (L 1) (S 4 341 (L 1) (L 1))))) (S 0 66263137 (S 0 6442 (S 0 56 (S 0 4 (L 3) (S 3 341 (L 3) (S 4 341 (L 3) (L 3)))) (S 3 341 (E [63,63,19]) (S 4 341 (L 3) (E [63,63,91,79])))) (S 3 341 (L 3) (S 4 341 (L 3) (L 3)))) (S 3 341 (L 3) (S 4 341 (L 3) (L 3)))))
private theorem ok_170_3_1 : checkEntry [1, 2, 4, 8, 16] 3 1 c_170_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_3_2 : I2Cert := (S 0 336271 (S 1 130488417 (S 0 275 (S 1 6504 (S 1 56 (E [63,47]) (S 3 341 (L 39) (E [63,47,75]))) (E [63,47])) (S 1 6504 (S 1 56 (E [63,47]) (S 3 341 (L 39) (E [63,47,75]))) (E [63,47]))) (L 2)) (S 1 130488417 (S 1 6504 (S 1 56 (E [63,63,47]) (L 3)) (E [63,63,47])) (L 3)))
private theorem ok_170_3_2 : checkEntry [1, 2, 4, 8, 16] 3 2 c_170_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_3_3 : I2Cert := (S 0 66263137 (S 1 130488417 (S 0 6442 (S 1 6504 (S 0 56 (S 1 56 (L 3) (S 0 4 (L 3) (S 3 341 (L 39) (S 4 341 (L 43) (E [63,63,31,63,59,59,59,47]))))) (S 1 56 (E [63,63,47]) (E [63,31,31,63,47,75]))) (L 3)) (S 1 6504 (S 1 56 (E [63,63,47]) (S 3 341 (L 39) (S 4 341 (L 43) (E [63,63,63,63,59,59,59,47])))) (L 3))) (S 0 6442 (S 0 56 (S 0 4 (L 3) (S 3 341 (E [63,63,31,63,51,51]) (S 4 341 (L 3) (E [63,63,63,95,59,59,59,47])))) (L 3)) (S 3 341 (E [63,63,63,63,51,51]) (S 4 341 (L 3) (E [63,63,63,95,59,59,59,47]))))) (S 1 130488417 (S 1 6504 (S 1 56 (L 3) (S 3 341 (L 39) (S 4 341 (L 43) (L 3)))) (L 3)) (S 3 341 (E [63,63,63,63,51,51]) (S 4 341 (L 3) (L 3)))))
private theorem ok_170_3_3 : checkEntry [1, 2, 4, 8, 16] 3 3 c_170_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_4_0 : I2Cert := (L 46)
private theorem ok_170_4_0 : checkEntry [1, 2, 4, 8, 16] 4 0 c_170_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_4_4 : I2Cert := (L 46)
private theorem ok_170_4_4 : checkEntry [1, 2, 4, 8, 16] 4 4 c_170_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_5_0 : I2Cert := (L 39)
private theorem ok_170_5_0 : checkEntry [1, 2, 4, 8, 16] 5 0 c_170_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_5_1 : I2Cert := (S 2 336271 (S 0 66263137 (E [63,39]) (L 5)) (L 5))
private theorem ok_170_5_1 : checkEntry [1, 2, 4, 8, 16] 5 1 c_170_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_5_4 : I2Cert := (L 39)
private theorem ok_170_5_4 : checkEntry [1, 2, 4, 8, 16] 5 4 c_170_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_5_5 : I2Cert := (E [55,55,39])
private theorem ok_170_5_5 : checkEntry [1, 2, 4, 8, 16] 5 5 c_170_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_6_0 : I2Cert := (L 78)
private theorem ok_170_6_0 : checkEntry [1, 2, 4, 8, 16] 6 0 c_170_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_6_2 : I2Cert := (L 78)
private theorem ok_170_6_2 : checkEntry [1, 2, 4, 8, 16] 6 2 c_170_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_6_4 : I2Cert := (L 46)
private theorem ok_170_6_4 : checkEntry [1, 2, 4, 8, 16] 6 4 c_170_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_6_6 : I2Cert := (L 78)
private theorem ok_170_6_6 : checkEntry [1, 2, 4, 8, 16] 6 6 c_170_6_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_7_0 : I2Cert := (L 71)
private theorem ok_170_7_0 : checkEntry [1, 2, 4, 8, 16] 7 0 c_170_7_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_7_1 : I2Cert := (S 1 336271 (S 2 336271 (S 0 66263137 (L 3) (L 3)) (L 5)) (S 2 336271 (S 0 66263137 (E [63,95,71]) (L 3)) (L 7)))
private theorem ok_170_7_1 : checkEntry [1, 2, 4, 8, 16] 7 1 c_170_7_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_7_2 : I2Cert := (L 39)
private theorem ok_170_7_2 : checkEntry [1, 2, 4, 8, 16] 7 2 c_170_7_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_7_3 : I2Cert := (S 2 336271 (S 0 66263137 (E [63,95,71]) (L 3)) (L 7))
private theorem ok_170_7_3 : checkEntry [1, 2, 4, 8, 16] 7 3 c_170_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_7_4 : I2Cert := (L 39)
private theorem ok_170_7_4 : checkEntry [1, 2, 4, 8, 16] 7 4 c_170_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_7_5 : I2Cert := (E [55,55,39])
private theorem ok_170_7_5 : checkEntry [1, 2, 4, 8, 16] 7 5 c_170_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_7_6 : I2Cert := (L 71)
private theorem ok_170_7_6 : checkEntry [1, 2, 4, 8, 16] 7 6 c_170_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_7_7 : I2Cert := (L 7)
private theorem ok_170_7_7 : checkEntry [1, 2, 4, 8, 16] 7 7 c_170_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_8_0 : I2Cert := (S 3 336271 (S 3 275 (S 0 341 (L 46) (L 0)) (S 0 341 (L 46) (L 0))) (L 8))
private theorem ok_170_8_0 : checkEntry [1, 2, 4, 8, 16] 8 0 c_170_8_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_8_8 : I2Cert := (S 3 264706145 (S 3 14666 (S 3 104 (E [63,58]) (S 0 341 (L 46) (S 4 341 (L 46) (L 8)))) (S 0 341 (E [60,40]) (S 4 341 (E [45,40]) (L 8)))) (S 0 341 (E [62,46]) (S 4 341 (E [62,46]) (L 8))))
private theorem ok_170_8_8 : checkEntry [1, 2, 4, 8, 16] 8 8 c_170_8_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_9_0 : I2Cert := (S 0 336271 (L 8) (S 3 336271 (L 1) (L 9)))
private theorem ok_170_9_0 : checkEntry [1, 2, 4, 8, 16] 9 0 c_170_9_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_9_1 : I2Cert := (S 3 336271 (S 0 66263137 (S 0 6442 (S 3 275 (S 0 56 (S 0 4 (L 1) (S 4 341 (L 1) (L 1))) (S 4 341 (L 43) (E [63,59,59]))) (S 0 56 (S 0 4 (L 1) (S 4 341 (L 1) (L 1))) (S 4 341 (L 43) (E [63,59,59])))) (S 3 275 (S 4 341 (E [63,43]) (E [63,59,47])) (S 4 341 (E [63,43]) (S 2 341 (E [63,59,59]) (E [59,59,59,47]))))) (S 3 275 (S 4 341 (L 1) (L 1)) (S 4 341 (L 1) (L 1)))) (S 0 66263137 (S 0 6442 (E [63,59,47]) (L 9)) (L 9)))
private theorem ok_170_9_1 : checkEntry [1, 2, 4, 8, 16] 9 1 c_170_9_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_9_8 : I2Cert := (S 0 336271 (S 3 264706145 (S 3 14666 (S 0 275 (S 3 104 (E [63,47]) (S 4 341 (L 43) (L 8))) (S 3 104 (E [63,47]) (S 4 341 (L 43) (E [59,63,59])))) (S 0 275 (S 4 341 (L 43) (L 8)) (S 4 341 (L 43) (E [59,63,47])))) (S 0 275 (S 4 341 (L 8) (L 8)) (S 4 341 (L 8) (L 8)))) (L 9))
private theorem ok_170_9_8 : checkEntry [1, 2, 4, 8, 16] 9 8 c_170_9_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_9_9 : I2Cert := (S 0 66263137 (S 3 264706145 (S 0 6442 (S 3 14666 (E [59,59,47]) (S 0 56 (S 0 4 (L 9) (E [63,63,63,63,47,47])) (L 9))) (S 3 14666 (S 3 104 (E [63,59,47]) (E [63,63,63,63,47,47])) (S 4 341 (E [59,63,63,59,47,47]) (S 2 341 (E [59,63,63,59,43,43]) (E [59,63,59,59,63,59,47,47]))))) (S 0 6442 (L 9) (S 4 341 (L 9) (S 2 341 (L 9) (S 1 341 (L 9) (S 3 12691 (L 9) (L 9))))))) (S 3 264706145 (S 3 14666 (L 9) (S 4 341 (L 9) (S 2 341 (L 9) (L 9)))) (S 4 341 (L 9) (S 2 341 (L 9) (S 1 341 (L 9) (S 0 4505 (L 9) (L 9)))))))
private theorem ok_170_9_9 : checkEntry [1, 2, 4, 8, 16] 9 9 c_170_9_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_10_0 : I2Cert := (S 3 336271 (S 1 336271 (S 1 275 (S 3 275 (S 0 341 (L 78) (L 1)) (S 0 341 (L 78) (L 3))) (S 3 275 (S 0 341 (L 78) (L 2)) (S 0 341 (L 78) (L 2)))) (S 3 275 (S 0 341 (L 78) (L 2)) (S 0 341 (L 78) (L 2)))) (L 10))
private theorem ok_170_10_0 : checkEntry [1, 2, 4, 8, 16] 10 0 c_170_10_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_10_2 : I2Cert := (S 3 336271 (S 1 130488417 (S 3 275 (E [31,11]) (E [31,11])) (E [31,31,27,15])) (L 10))
private theorem ok_170_10_2 : checkEntry [1, 2, 4, 8, 16] 10 2 c_170_10_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_10_8 : I2Cert := (S 1 336271 (S 3 264706145 (S 1 275 (S 3 14666 (S 3 104 (E [63,90]) (S 0 341 (L 78) (S 4 341 (L 78) (L 8)))) (S 0 341 (E [92,72]) (S 4 341 (E [77,46,77]) (L 8)))) (S 3 14666 (S 3 104 (E [63,90]) (S 0 341 (L 78) (S 4 341 (L 78) (L 9)))) (S 0 341 (E [92,72]) (S 4 341 (E [77,46,77]) (L 9))))) (S 1 275 (S 0 341 (L 8) (S 4 341 (L 8) (L 8))) (S 0 341 (L 8) (S 4 341 (L 8) (L 9))))) (S 3 264706145 (S 3 14666 (S 3 104 (E [63,63,90]) (S 0 341 (L 78) (S 4 341 (L 78) (L 10)))) (S 0 341 (E [92,92,92,30,76,14]) (S 4 341 (E [93,77,93,15,42,46]) (L 10)))) (S 0 341 (L 10) (S 4 341 (L 10) (L 10)))))
private theorem ok_170_10_8 : checkEntry [1, 2, 4, 8, 16] 10 8 c_170_10_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_10_10 : I2Cert := (L 10)
private theorem ok_170_10_10 : checkEntry [1, 2, 4, 8, 16] 10 10 c_170_10_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_11_0 : I2Cert := (L 11)
private theorem ok_170_11_0 : checkEntry [1, 2, 4, 8, 16] 11 0 c_170_11_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_11_1 : I2Cert := (S 3 336271 (S 1 336271 (S 0 66263137 (S 0 6442 (S 1 275 (S 3 275 (S 0 56 (S 0 4 (L 1) (S 4 341 (L 1) (L 1))) (E [63,91,11])) (S 0 56 (S 0 4 (L 3) (S 4 341 (L 1) (L 3))) (E [63,91,11]))) (S 3 275 (S 0 56 (S 0 4 (L 3) (S 4 341 (L 1) (L 3))) (E [63,91,11])) (E [63,79,11]))) (S 1 275 (S 3 275 (S 4 341 (E [63,47,47]) (E [63,59,59,47])) (S 4 341 (E [63,47,47]) (E [63,59,59,47]))) (S 3 275 (S 4 341 (E [63,47,47]) (E [63,59,59,47])) (S 4 341 (E [63,47,47]) (E [63,59,59,47]))))) (S 1 275 (S 3 275 (S 4 341 (L 1) (L 1)) (S 4 341 (L 1) (L 3))) (S 3 275 (S 4 341 (L 1) (L 3)) (S 4 341 (L 3) (L 3))))) (S 0 66263137 (S 0 6442 (S 3 275 (S 0 56 (S 0 4 (L 3) (L 3)) (E [63,63,11])) (S 0 56 (S 0 4 (L 3) (L 3)) (E [63,63,11]))) (S 3 275 (S 4 341 (L 3) (L 3)) (S 4 341 (L 3) (L 3)))) (S 3 275 (S 4 341 (L 3) (L 3)) (S 4 341 (L 3) (L 3))))) (S 1 336271 (S 0 66263137 (S 0 6442 (E [63,63,79]) (L 9)) (L 9)) (S 0 66263137 (L 11) (L 11))))
private theorem ok_170_11_1 : checkEntry [1, 2, 4, 8, 16] 11 1 c_170_11_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_11_2 : I2Cert := (S 0 336271 (L 10) (S 3 336271 (L 2) (L 10)))
private theorem ok_170_11_2 : checkEntry [1, 2, 4, 8, 16] 11 2 c_170_11_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_11_3 : I2Cert := (S 3 336271 (S 0 66263137 (S 1 130488417 (S 0 6442 (S 3 275 (E [63,63,43]) (E [63,63,43])) (S 3 275 (E [63,63,43]) (E [63,63,43]))) (E [63,63,63,63,59,47])) (S 1 130488417 (S 3 275 (L 3) (L 3)) (L 3))) (L 11))
private theorem ok_170_11_3 : checkEntry [1, 2, 4, 8, 16] 11 3 c_170_11_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_11_8 : I2Cert := (S 0 336271 (S 1 336271 (S 3 264706145 (S 1 275 (S 3 14666 (E [63,11,91]) (S 0 275 (S 4 341 (L 75) (L 8)) (S 4 341 (L 75) (E [59,91,95,79])))) (S 3 14666 (E [63,11,91]) (S 0 275 (S 4 341 (L 75) (L 8)) (E [95,11,79])))) (L 9)) (S 3 264706145 (S 3 14666 (E [95,95,11]) (L 10)) (L 10))) (L 11))
private theorem ok_170_11_8 : checkEntry [1, 2, 4, 8, 16] 11 8 c_170_11_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_11_9 : I2Cert := (S 1 336271 (S 0 66263137 (S 3 264706145 (S 0 6442 (S 1 275 (S 3 14666 (E [63,63,79]) (S 0 56 (S 0 4 (L 9) (L 9)) (E [63,31,31,95,91,79]))) (S 3 14666 (E [63,63,79]) (S 0 56 (S 0 4 (L 9) (E [63,63,31,95,79,79])) (E [63,31,31,95,91,79])))) (S 1 275 (S 3 14666 (S 3 104 (E [63,63,79]) (L 9)) (S 4 341 (E [63,63,63,63,47,79]) (E [63,63,59,91,63,59,47,11]))) (S 3 14666 (S 3 104 (E [63,63,79]) (E [63,31,63,63,79,79])) (S 4 341 (E [63,63,63,59,47,79]) (E [63,63,59,91,63,59,47,11]))))) (S 0 6442 (L 9) (S 1 275 (S 4 341 (E [63,63,63,63,47,47]) (E [63,63,91,27,63,61,11,11])) (S 4 341 (E [63,63,63,59,79,47]) (E [63,63,91,27,63,59,11,11]))))) (S 3 264706145 (S 1 275 (S 3 14666 (L 9) (S 4 341 (L 9) (L 9))) (S 3 14666 (L 9) (S 4 341 (L 9) (L 9)))) (L 9))) (S 0 66263137 (S 3 264706145 (S 0 6442 (L 11) (S 3 14666 (E [63,63,63,95,63,95,47,79]) (E [63,31,63,63,95,63,63,31,63,47,79,11]))) (S 0 6442 (L 11) (E [63,63,63,63,95,63,63,63,59,47,79,11]))) (S 3 264706145 (S 3 14666 (L 11) (L 11)) (L 11))))
private theorem ok_170_11_9 : checkEntry [1, 2, 4, 8, 16] 11 9 c_170_11_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_11_10 : I2Cert := (L 10)
private theorem ok_170_11_10 : checkEntry [1, 2, 4, 8, 16] 11 10 c_170_11_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_11_11 : I2Cert := (S 0 66263137 (S 3 264706145 (L 11) (L 11)) (L 11))
private theorem ok_170_11_11 : checkEntry [1, 2, 4, 8, 16] 11 11 c_170_11_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_12_0 : I2Cert := (L 46)
private theorem ok_170_12_0 : checkEntry [1, 2, 4, 8, 16] 12 0 c_170_12_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_12_4 : I2Cert := (L 46)
private theorem ok_170_12_4 : checkEntry [1, 2, 4, 8, 16] 12 4 c_170_12_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_12_8 : I2Cert := (E [62,46])
private theorem ok_170_12_8 : checkEntry [1, 2, 4, 8, 16] 12 8 c_170_12_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_12_12 : I2Cert := (E [94,94,78])
private theorem ok_170_12_12 : checkEntry [1, 2, 4, 8, 16] 12 12 c_170_12_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_13_0 : I2Cert := (E [47,47,47])
private theorem ok_170_13_0 : checkEntry [1, 2, 4, 8, 16] 13 0 c_170_13_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_13_1 : I2Cert := (L 13)
private theorem ok_170_13_1 : checkEntry [1, 2, 4, 8, 16] 13 1 c_170_13_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_13_4 : I2Cert := (E [47,47,47])
private theorem ok_170_13_4 : checkEntry [1, 2, 4, 8, 16] 13 4 c_170_13_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_13_5 : I2Cert := (S 3 336271 (S 0 66263137 (E [55,55,47]) (L 5)) (S 0 66263137 (L 13) (L 13)))
private theorem ok_170_13_5 : checkEntry [1, 2, 4, 8, 16] 13 5 c_170_13_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_13_8 : I2Cert := (E [47,47,47])
private theorem ok_170_13_8 : checkEntry [1, 2, 4, 8, 16] 13 8 c_170_13_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_13_9 : I2Cert := (S 2 336271 (S 0 66263137 (S 3 264706145 (S 0 6442 (E [59,63,47]) (S 2 275 (E [59,59,47]) (S 3 14666 (E [59,59,47]) (E [63,63,63,63,47,47])))) (L 9)) (L 9)) (S 0 66263137 (S 3 264706145 (S 0 6442 (E [47,47,47,47]) (E [47,63,63,47,47,63,47,47])) (L 13)) (L 13)))
private theorem ok_170_13_9 : checkEntry [1, 2, 4, 8, 16] 13 9 c_170_13_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_13_12 : I2Cert := (S 0 336271 (E [79,79,79]) (S 3 264706145 (E [79,79,79,79]) (L 13)))
private theorem ok_170_13_12 : checkEntry [1, 2, 4, 8, 16] 13 12 c_170_13_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_13_13 : I2Cert := (S 0 66263137 (S 3 264706145 (S 2 264706145 (S 0 6442 (E [79,79,79,79]) (S 3 14666 (E [79,79,79,79]) (E [79,95,79,79,95,79,79,79]))) (L 13)) (L 13)) (S 3 264706145 (L 13) (L 13)))
private theorem ok_170_13_13 : checkEntry [1, 2, 4, 8, 16] 13 13 c_170_13_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_14_0 : I2Cert := (L 78)
private theorem ok_170_14_0 : checkEntry [1, 2, 4, 8, 16] 14 0 c_170_14_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_14_2 : I2Cert := (L 14)
private theorem ok_170_14_2 : checkEntry [1, 2, 4, 8, 16] 14 2 c_170_14_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_14_4 : I2Cert := (L 78)
private theorem ok_170_14_4 : checkEntry [1, 2, 4, 8, 16] 14 4 c_170_14_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_14_6 : I2Cert := (L 78)
private theorem ok_170_14_6 : checkEntry [1, 2, 4, 8, 16] 14 6 c_170_14_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_14_8 : I2Cert := (E [94,79,78])
private theorem ok_170_14_8 : checkEntry [1, 2, 4, 8, 16] 14 8 c_170_14_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_14_10 : I2Cert := (L 14)
private theorem ok_170_14_10 : checkEntry [1, 2, 4, 8, 16] 14 10 c_170_14_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_14_12 : I2Cert := (E [30,30,14])
private theorem ok_170_14_12 : checkEntry [1, 2, 4, 8, 16] 14 12 c_170_14_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_14_14 : I2Cert := (L 14)
private theorem ok_170_14_14 : checkEntry [1, 2, 4, 8, 16] 14 14 c_170_14_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_0 : I2Cert := (E [47,79,79,79])
private theorem ok_170_15_0 : checkEntry [1, 2, 4, 8, 16] 15 0 c_170_15_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_1 : I2Cert := (L 14)
private theorem ok_170_15_1 : checkEntry [1, 2, 4, 8, 16] 15 1 c_170_15_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_2 : I2Cert := (E [63,15,15,15])
private theorem ok_170_15_2 : checkEntry [1, 2, 4, 8, 16] 15 2 c_170_15_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_3 : I2Cert := (L 15)
private theorem ok_170_15_3 : checkEntry [1, 2, 4, 8, 16] 15 3 c_170_15_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_4 : I2Cert := (E [79,79,79,79])
private theorem ok_170_15_4 : checkEntry [1, 2, 4, 8, 16] 15 4 c_170_15_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_5 : I2Cert := (S 3 336271 (S 1 336271 (S 0 66263137 (E [63,87,79,79]) (L 7)) (S 0 66263137 (L 7) (L 7))) (S 1 336271 (S 0 66263137 (L 15) (L 15)) (S 0 66263137 (L 15) (L 15))))
private theorem ok_170_15_5 : checkEntry [1, 2, 4, 8, 16] 15 5 c_170_15_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_6 : I2Cert := (L 46)
private theorem ok_170_15_6 : checkEntry [1, 2, 4, 8, 16] 15 6 c_170_15_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_7 : I2Cert := (S 3 336271 (S 0 66263137 (L 7) (L 7)) (S 0 66263137 (L 15) (L 15)))
private theorem ok_170_15_7 : checkEntry [1, 2, 4, 8, 16] 15 7 c_170_15_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_8 : I2Cert := (E [79,47,79,79])
private theorem ok_170_15_8 : checkEntry [1, 2, 4, 8, 16] 15 8 c_170_15_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_9 : I2Cert := (S 1 336271 (S 2 336271 (S 0 66263137 (S 3 264706145 (S 0 6442 (E [63,95,79,79]) (S 2 275 (E [63,91,79,79]) (S 1 275 (S 3 14666 (E [63,63,47,47]) (E [63,63,63,95,47,79,47,79])) (S 3 14666 (E [63,91,47,47]) (E [63,63,63,95,47,79,47,79]))))) (E [63,31,63,63,47,15,47,15])) (L 11)) (S 0 66263137 (S 3 264706145 (E [63,47,47,79]) (E [63,63,47,63,63,63,47,15])) (L 13))) (S 2 336271 (S 0 66263137 (S 3 264706145 (S 0 6442 (E [63,95,95,79]) (E [63,63,63,95,63,95,47,79])) (L 11)) (L 11)) (S 0 66263137 (S 3 264706145 (L 15) (L 15)) (L 15))))
private theorem ok_170_15_9 : checkEntry [1, 2, 4, 8, 16] 15 9 c_170_15_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_10 : I2Cert := (L 15)
private theorem ok_170_15_10 : checkEntry [1, 2, 4, 8, 16] 15 10 c_170_15_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_11 : I2Cert := (S 2 336271 (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 0 6442 (E [63,95,95,79]) (S 2 275 (L 11) (S 3 14666 (E [63,95,91,47]) (E [63,63,63,95,63,95,47,79])))) (L 11)) (L 11)) (L 11)) (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 0 6442 (E [63,95,79,47,47]) (E [63,63,95,95,63,79,47,95,47,47])) (E [63,63,95,63,63,47,63,47,15,47])) (L 15)) (L 15)))
private theorem ok_170_15_11 : checkEntry [1, 2, 4, 8, 16] 15 11 c_170_15_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_12 : I2Cert := (S 0 336271 (E [79,79,79,79]) (S 1 336271 (S 3 264706145 (E [79,79,79,79]) (L 13)) (S 3 264706145 (L 15) (L 15))))
private theorem ok_170_15_12 : checkEntry [1, 2, 4, 8, 16] 15 12 c_170_15_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_13 : I2Cert := (S 1 336271 (S 0 66263137 (S 3 264706145 (S 2 264706145 (E [47,79,79,79]) (L 13)) (L 13)) (S 3 264706145 (L 13) (L 13))) (S 0 66263137 (S 3 264706145 (S 2 264706145 (E [47,79,79,79,79]) (L 15)) (L 15)) (S 3 264706145 (L 15) (L 15))))
private theorem ok_170_15_13 : checkEntry [1, 2, 4, 8, 16] 15 13 c_170_15_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_14 : I2Cert := (S 0 336271 (L 14) (S 3 264706145 (L 14) (L 14)))
private theorem ok_170_15_14 : checkEntry [1, 2, 4, 8, 16] 15 14 c_170_15_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_15_15 : I2Cert := (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 2 264706145 (E [47,79,79,79,79]) (L 15)) (S 2 264706145 (E [63,47,95,47,63,79,63,79,47,47]) (L 15))) (L 15)) (S 3 264706145 (L 15) (L 15)))
private theorem ok_170_15_15 : checkEntry [1, 2, 4, 8, 16] 15 15 c_170_15_15 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_16_0 : I2Cert := (S 4 2690591 (S 4 1063 (S 0 341 (L 58) (L 0)) (S 0 341 (L 58) (S 3 341 (L 0) (L 0)))) (L 0))
private theorem ok_170_16_0 : checkEntry [1, 2, 4, 8, 16] 16 0 c_170_16_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_16_16 : I2Cert := (L 16)
private theorem ok_170_16_16 : checkEntry [1, 2, 4, 8, 16] 16 16 c_170_16_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_17_0 : I2Cert := (S 4 2690591 (S 0 336271 (S 4 1063 (S 0 275 (L 0) (L 0)) (S 0 275 (L 0) (S 3 341 (L 51) (L 0)))) (S 4 1063 (S 3 341 (L 51) (E [63,59,59])) (S 3 341 (L 51) (E [63,59,59])))) (E [59,63]))
private theorem ok_170_17_0 : checkEntry [1, 2, 4, 8, 16] 17 0 c_170_17_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_17_1 : I2Cert := (S 4 2690591 (S 0 66263137 (S 4 1063 (S 0 6442 (S 0 56 (S 0 4 (L 1) (S 3 341 (L 1) (L 1))) (S 3 341 (L 51) (E [63,59,59]))) (S 3 341 (S 2 341 (L 51) (L 1)) (S 2 341 (E [63,59,59]) (L 1)))) (S 0 6442 (S 0 56 (S 0 4 (L 1) (S 3 341 (L 1) (L 1))) (S 3 341 (L 1) (E [63,59,59]))) (S 3 341 (S 2 341 (L 51) (L 1)) (S 2 341 (E [63,59,59]) (L 1))))) (S 4 1063 (S 3 341 (L 1) (L 1)) (S 3 341 (L 1) (L 1)))) (S 0 66263137 (L 1) (L 1)))
private theorem ok_170_17_1 : checkEntry [1, 2, 4, 8, 16] 17 1 c_170_17_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_17_16 : I2Cert := (E [51,63])
private theorem ok_170_17_16 : checkEntry [1, 2, 4, 8, 16] 17 16 c_170_17_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_17_17 : I2Cert := (S 4 17591767073024 (S 0 66263137 (S 4 4190224 (S 0 6442 (E [63,59,31]) (S 4 1864 (E [63,59,31]) (L 17))) (S 0 6442 (L 17) (L 17))) (L 17)) (S 0 66263137 (S 0 6442 (L 17) (S 3 341 (L 17) (S 2 341 (L 17) (S 1 341 (L 17) (S 4 1622983 (L 17) (L 17)))))) (S 3 341 (L 17) (S 2 341 (L 17) (S 1 341 (L 17) (S 4 1622983 (L 17) (L 17)))))))
private theorem ok_170_17_17 : checkEntry [1, 2, 4, 8, 16] 17 17 c_170_17_17 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_18_0 : I2Cert := (S 4 2690591 (S 1 336271 (S 4 1063 (S 1 275 (S 0 341 (L 90) (L 0)) (S 0 341 (L 90) (L 2))) (S 1 275 (S 0 341 (L 90) (S 3 341 (L 0) (L 0))) (S 0 341 (L 90) (S 3 341 (L 2) (L 2))))) (S 4 1063 (S 0 341 (L 90) (L 2)) (S 0 341 (L 90) (S 3 341 (L 2) (L 2))))) (L 2))
private theorem ok_170_18_0 : checkEntry [1, 2, 4, 8, 16] 18 0 c_170_18_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_18_2 : I2Cert := (S 4 2690591 (S 1 130488417 (S 4 1063 (S 1 6504 (S 1 56 (E [63,51]) (S 0 341 (L 90) (L 2))) (E [63,51])) (S 1 6504 (S 1 56 (E [63,51]) (S 0 341 (L 90) (S 3 341 (L 2) (L 2)))) (E [63,51]))) (L 2)) (L 3))
private theorem ok_170_18_2 : checkEntry [1, 2, 4, 8, 16] 18 2 c_170_18_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_18_16 : I2Cert := (L 16)
private theorem ok_170_18_16 : checkEntry [1, 2, 4, 8, 16] 18 16 c_170_18_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_18_18 : I2Cert := (L 18)
private theorem ok_170_18_18 : checkEntry [1, 2, 4, 8, 16] 18 18 c_170_18_18 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_19_0 : I2Cert := (S 4 2690591 (S 0 336271 (E [59,91,19]) (S 1 336271 (E [63,91,19]) (S 4 1063 (E [63,63,19]) (S 3 341 (L 83) (E [63,63,27,91]))))) (E [59,91,95]))
private theorem ok_170_19_0 : checkEntry [1, 2, 4, 8, 16] 19 0 c_170_19_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_19_1 : I2Cert := (S 4 2690591 (S 1 336271 (S 0 66263137 (S 4 1063 (S 0 6442 (S 1 275 (S 0 56 (S 0 4 (L 1) (S 3 341 (L 1) (L 1))) (E [31,91,19])) (S 0 56 (S 0 4 (L 1) (S 3 341 (L 1) (L 1))) (E [63,91,19]))) (S 1 275 (S 3 341 (E [63,91,55]) (L 1)) (S 3 341 (E [63,91,55]) (L 1)))) (S 0 6442 (S 1 275 (S 0 56 (S 0 4 (L 1) (S 3 341 (L 1) (L 1))) (E [63,91,19])) (S 0 56 (S 0 4 (L 3) (S 3 341 (L 1) (L 3))) (E [63,91,19]))) (S 1 275 (S 3 341 (E [63,91,55]) (L 1)) (S 3 341 (E [63,91,19]) (S 2 341 (L 1) (E [63,63,63,63,63])))))) (S 4 1063 (S 1 275 (S 3 341 (L 1) (L 1)) (S 3 341 (L 1) (L 1))) (S 1 275 (S 3 341 (L 1) (L 1)) (S 3 341 (L 1) (L 3))))) (S 0 66263137 (S 4 1063 (S 0 6442 (S 0 56 (S 0 4 (L 3) (S 3 341 (L 3) (L 3))) (E [63,63,19])) (S 3 341 (L 3) (E [63,31,31,63,63,27,59,91]))) (S 0 6442 (S 0 56 (S 0 4 (L 3) (S 3 341 (L 3) (L 3))) (E [63,63,19])) (S 3 341 (L 3) (E [63,31,31,63,63,27,59,91])))) (S 4 1063 (S 3 341 (L 3) (L 3)) (S 3 341 (L 3) (L 3))))) (L 3))
private theorem ok_170_19_1 : checkEntry [1, 2, 4, 8, 16] 19 1 c_170_19_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_19_2 : I2Cert := (S 4 2690591 (S 0 336271 (S 1 130488417 (S 4 1063 (S 0 275 (L 2) (L 3)) (S 0 275 (L 2) (S 1 6504 (S 1 56 (E [63,59,51]) (S 3 341 (L 51) (L 3))) (E [63,59,51])))) (L 3)) (S 1 130488417 (S 4 1063 (S 1 6504 (S 1 56 (E [63,63,51]) (L 3)) (E [63,63,51])) (S 1 6504 (S 1 56 (E [63,63,51]) (L 3)) (E [63,63,51]))) (L 3))) (E [63,59,95]))
private theorem ok_170_19_2 : checkEntry [1, 2, 4, 8, 16] 19 2 c_170_19_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_19_3 : I2Cert := (S 4 2690591 (S 0 66263137 (S 1 130488417 (S 4 1063 (S 0 6442 (S 1 6504 (S 0 56 (S 1 56 (L 3) (S 0 4 (L 3) (S 3 341 (L 51) (L 3)))) (S 1 56 (E [63,31,19]) (E [63,31,31,31,59,91]))) (L 3)) (S 1 6504 (S 1 56 (E [63,63,51]) (S 3 341 (L 51) (E [63,31,31,63,63,59,59,59]))) (E [63,31,31,63,59,51]))) (S 0 6442 (S 1 6504 (S 0 56 (S 1 56 (L 3) (S 0 4 (L 3) (S 3 341 (L 51) (L 3)))) (S 1 56 (E [63,31,19]) (L 3))) (L 3)) (S 1 6504 (S 1 56 (E [63,63,51]) (S 3 341 (L 51) (L 3))) (E [63,31,31,63,59,51])))) (L 3)) (S 1 130488417 (S 4 1063 (S 1 6504 (S 1 56 (L 3) (S 3 341 (L 51) (L 3))) (L 3)) (S 1 6504 (S 1 56 (L 3) (S 3 341 (L 51) (L 3))) (L 3))) (L 3))) (E [63,63,59,59]))
private theorem ok_170_19_3 : checkEntry [1, 2, 4, 8, 16] 19 3 c_170_19_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_19_16 : I2Cert := (L 19)
private theorem ok_170_19_16 : checkEntry [1, 2, 4, 8, 16] 19 16 c_170_19_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_19_17 : I2Cert := (S 4 17591767073024 (S 1 336271 (S 0 66263137 (S 4 4190224 (S 0 6442 (E [63,91,31]) (S 1 275 (S 4 1864 (E [63,91,31]) (E [31,31,91,63,31,31])) (S 4 1864 (E [63,91,31]) (E [63,31,91,27,31,31])))) (S 0 6442 (L 17) (L 17))) (L 17)) (E [63,63,51,63])) (S 1 336271 (S 0 66263137 (L 17) (L 17)) (L 19)))
private theorem ok_170_19_17 : checkEntry [1, 2, 4, 8, 16] 19 17 c_170_19_17 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_19_18 : I2Cert := (L 19)
private theorem ok_170_19_18 : checkEntry [1, 2, 4, 8, 16] 19 18 c_170_19_18 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_19_19 : I2Cert := (L 19)
private theorem ok_170_19_19 : checkEntry [1, 2, 4, 8, 16] 19 19 c_170_19_19 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_20_0 : I2Cert := (L 4)
private theorem ok_170_20_0 : checkEntry [1, 2, 4, 8, 16] 20 0 c_170_20_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_20_4 : I2Cert := (E [63,86])
private theorem ok_170_20_4 : checkEntry [1, 2, 4, 8, 16] 20 4 c_170_20_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_20_16 : I2Cert := (L 20)
private theorem ok_170_20_16 : checkEntry [1, 2, 4, 8, 16] 20 16 c_170_20_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_20_20 : I2Cert := (L 20)
private theorem ok_170_20_20 : checkEntry [1, 2, 4, 8, 16] 20 20 c_170_20_20 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_21_0 : I2Cert := (E [55,55,55])
private theorem ok_170_21_0 : checkEntry [1, 2, 4, 8, 16] 21 0 c_170_21_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_21_1 : I2Cert := (S 4 2690591 (L 5) (E [63,55,55]))
private theorem ok_170_21_1 : checkEntry [1, 2, 4, 8, 16] 21 1 c_170_21_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_21_4 : I2Cert := (L 5)
private theorem ok_170_21_4 : checkEntry [1, 2, 4, 8, 16] 21 4 c_170_21_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_21_5 : I2Cert := (S 4 2690591 (S 0 66263137 (S 2 264706145 (L 5) (L 5)) (L 5)) (S 0 66263137 (S 2 264706145 (L 5) (L 5)) (L 5)))
private theorem ok_170_21_5 : checkEntry [1, 2, 4, 8, 16] 21 5 c_170_21_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_21_16 : I2Cert := (L 21)
private theorem ok_170_21_16 : checkEntry [1, 2, 4, 8, 16] 21 16 c_170_21_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_21_17 : I2Cert := (L 21)
private theorem ok_170_21_17 : checkEntry [1, 2, 4, 8, 16] 21 17 c_170_21_17 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_21_20 : I2Cert := (L 21)
private theorem ok_170_21_20 : checkEntry [1, 2, 4, 8, 16] 21 20 c_170_21_20 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_21_21 : I2Cert := (S 4 17591767073024 (E [55,55,55,55]) (L 21))
private theorem ok_170_21_21 : checkEntry [1, 2, 4, 8, 16] 21 21 c_170_21_21 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_22_0 : I2Cert := (L 6)
private theorem ok_170_22_0 : checkEntry [1, 2, 4, 8, 16] 22 0 c_170_22_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_22_2 : I2Cert := (L 6)
private theorem ok_170_22_2 : checkEntry [1, 2, 4, 8, 16] 22 2 c_170_22_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_22_4 : I2Cert := (L 22)
private theorem ok_170_22_4 : checkEntry [1, 2, 4, 8, 16] 22 4 c_170_22_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_22_6 : I2Cert := (E [95,95,118])
private theorem ok_170_22_6 : checkEntry [1, 2, 4, 8, 16] 22 6 c_170_22_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_22_16 : I2Cert := (L 22)
private theorem ok_170_22_16 : checkEntry [1, 2, 4, 8, 16] 22 16 c_170_22_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_22_18 : I2Cert := (L 22)
private theorem ok_170_22_18 : checkEntry [1, 2, 4, 8, 16] 22 18 c_170_22_18 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_22_20 : I2Cert := (L 20)
private theorem ok_170_22_20 : checkEntry [1, 2, 4, 8, 16] 22 20 c_170_22_20 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_22_22 : I2Cert := (L 22)
private theorem ok_170_22_22 : checkEntry [1, 2, 4, 8, 16] 22 22 c_170_22_22 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_0 : I2Cert := (L 7)
private theorem ok_170_23_0 : checkEntry [1, 2, 4, 8, 16] 23 0 c_170_23_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_1 : I2Cert := (S 4 2690591 (L 6) (L 6))
private theorem ok_170_23_1 : checkEntry [1, 2, 4, 8, 16] 23 1 c_170_23_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_2 : I2Cert := (E [31,23,23,55])
private theorem ok_170_23_2 : checkEntry [1, 2, 4, 8, 16] 23 2 c_170_23_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_3 : I2Cert := (S 4 2690591 (E [63,63,55,55]) (E [63,63,55,55]))
private theorem ok_170_23_3 : checkEntry [1, 2, 4, 8, 16] 23 3 c_170_23_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_4 : I2Cert := (L 7)
private theorem ok_170_23_4 : checkEntry [1, 2, 4, 8, 16] 23 4 c_170_23_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_5 : I2Cert := (S 4 2690591 (S 1 336271 (S 0 66263137 (S 2 264706145 (L 7) (L 7)) (L 7)) (S 0 66263137 (S 2 264706145 (L 7) (L 7)) (L 7))) (S 1 336271 (S 0 66263137 (S 2 264706145 (L 7) (L 7)) (L 7)) (S 0 66263137 (S 2 264706145 (L 7) (L 7)) (L 7))))
private theorem ok_170_23_5 : checkEntry [1, 2, 4, 8, 16] 23 5 c_170_23_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_6 : I2Cert := (L 7)
private theorem ok_170_23_6 : checkEntry [1, 2, 4, 8, 16] 23 6 c_170_23_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_7 : I2Cert := (S 4 2690591 (S 0 66263137 (S 1 130488417 (S 2 264706145 (L 7) (L 7)) (S 2 264706145 (L 7) (L 7))) (L 7)) (S 0 66263137 (S 1 130488417 (S 2 264706145 (L 7) (L 7)) (S 2 264706145 (L 7) (L 7))) (L 7)))
private theorem ok_170_23_7 : checkEntry [1, 2, 4, 8, 16] 23 7 c_170_23_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_16 : I2Cert := (L 23)
private theorem ok_170_23_16 : checkEntry [1, 2, 4, 8, 16] 23 16 c_170_23_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_17 : I2Cert := (L 23)
private theorem ok_170_23_17 : checkEntry [1, 2, 4, 8, 16] 23 17 c_170_23_17 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_18 : I2Cert := (L 23)
private theorem ok_170_23_18 : checkEntry [1, 2, 4, 8, 16] 23 18 c_170_23_18 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_19 : I2Cert := (L 23)
private theorem ok_170_23_19 : checkEntry [1, 2, 4, 8, 16] 23 19 c_170_23_19 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_20 : I2Cert := (L 23)
private theorem ok_170_23_20 : checkEntry [1, 2, 4, 8, 16] 23 20 c_170_23_20 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_21 : I2Cert := (S 4 17591767073024 (E [63,87,87,87]) (L 23))
private theorem ok_170_23_21 : checkEntry [1, 2, 4, 8, 16] 23 21 c_170_23_21 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_22 : I2Cert := (L 23)
private theorem ok_170_23_22 : checkEntry [1, 2, 4, 8, 16] 23 22 c_170_23_22 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_23_23 : I2Cert := (S 4 17591767073024 (L 23) (L 23))
private theorem ok_170_23_23 : checkEntry [1, 2, 4, 8, 16] 23 23 c_170_23_23 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_24_0 : I2Cert := (L 8)
private theorem ok_170_24_0 : checkEntry [1, 2, 4, 8, 16] 24 0 c_170_24_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_24_8 : I2Cert := (S 4 2690591 (S 3 264706145 (S 4 1063 (S 3 14666 (S 0 7 (L 8) (E [60,61,57])) (S 0 341 (E [63,58]) (L 8))) (S 3 14666 (S 0 7 (E [60,56]) (E [60,61,57])) (S 0 341 (E [30,56]) (L 8)))) (S 4 1063 (S 0 341 (L 8) (L 8)) (S 0 7 (L 8) (L 8)))) (L 8))
private theorem ok_170_24_8 : checkEntry [1, 2, 4, 8, 16] 24 8 c_170_24_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_24_16 : I2Cert := (L 24)
private theorem ok_170_24_16 : checkEntry [1, 2, 4, 8, 16] 24 16 c_170_24_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_24_24 : I2Cert := (S 2 255 (S 2 15 (L 24) (S 0 63 (L 24) (L 24))) (L 24))
private theorem ok_170_24_24 : checkEntry [1, 2, 4, 8, 16] 24 24 c_170_24_24 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_25_0 : I2Cert := (E [91,91,91])
private theorem ok_170_25_0 : checkEntry [1, 2, 4, 8, 16] 25 0 c_170_25_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_25_1 : I2Cert := (S 4 2690591 (S 3 336271 (S 0 66263137 (S 4 1063 (S 0 6442 (E [63,91,91]) (S 3 275 (S 2 341 (E [63,91,91]) (L 1)) (E [63,91,91]))) (E [63,91,91])) (L 1)) (S 0 66263137 (S 4 1063 (S 0 6442 (L 9) (L 9)) (S 0 6442 (L 9) (L 9))) (L 9))) (S 3 336271 (S 0 66263137 (L 9) (L 9)) (S 0 66263137 (S 0 6442 (L 9) (L 9)) (L 9))))
private theorem ok_170_25_1 : checkEntry [1, 2, 4, 8, 16] 25 1 c_170_25_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_25_8 : I2Cert := (S 4 2690591 (S 0 336271 (L 8) (S 3 264706145 (L 9) (L 9))) (S 0 336271 (E [59,63,59]) (S 3 264706145 (L 9) (L 9))))
private theorem ok_170_25_8 : checkEntry [1, 2, 4, 8, 16] 25 8 c_170_25_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_25_9 : I2Cert := (S 4 2690591 (S 0 66263137 (S 3 264706145 (S 4 1063 (S 0 6442 (S 3 14666 (E [95,95,91]) (S 0 56 (S 0 4 (L 9) (L 9)) (E [95,31,31,95,91,91]))) (S 3 14666 (S 3 104 (E [63,95,91]) (L 9)) (S 2 341 (L 9) (L 9)))) (S 0 6442 (S 3 14666 (E [95,95,91]) (S 0 56 (S 0 4 (L 9) (L 9)) (L 9))) (S 3 14666 (S 3 104 (E [63,95,91]) (L 9)) (S 2 341 (L 9) (L 9))))) (S 4 1063 (S 0 6442 (L 9) (S 2 341 (L 9) (L 9))) (S 0 6442 (L 9) (S 2 341 (L 9) (L 9))))) (S 3 264706145 (S 4 1063 (S 3 14666 (L 9) (S 2 341 (L 9) (L 9))) (S 3 14666 (L 9) (S 2 341 (L 9) (L 9)))) (L 9))) (S 0 66263137 (S 3 264706145 (S 0 6442 (S 3 14666 (L 9) (L 9)) (S 3 14666 (L 9) (L 9))) (S 0 6442 (L 9) (L 9))) (S 3 264706145 (S 3 14666 (L 9) (L 9)) (L 9))))
private theorem ok_170_25_9 : checkEntry [1, 2, 4, 8, 16] 25 9 c_170_25_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_25_16 : I2Cert := (L 25)
private theorem ok_170_25_16 : checkEntry [1, 2, 4, 8, 16] 25 16 c_170_25_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_25_17 : I2Cert := (S 4 17591767073024 (S 3 336271 (S 0 66263137 (S 4 4190224 (E [95,91,95]) (S 0 6442 (L 17) (L 17))) (L 17)) (L 25)) (L 25))
private theorem ok_170_25_17 : checkEntry [1, 2, 4, 8, 16] 25 17 c_170_25_17 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_25_24 : I2Cert := (L 25)
private theorem ok_170_25_24 : checkEntry [1, 2, 4, 8, 16] 25 24 c_170_25_24 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_25_25 : I2Cert := (S 4 17591767073024 (S 0 66263137 (S 3 264706145 (S 4 4190224 (E [59,59,59,63]) (S 0 6442 (L 25) (L 25))) (L 25)) (L 25)) (S 0 66263137 (L 25) (S 3 264706145 (L 25) (S 2 341 (L 25) (S 1 341 (L 25) (S 4 1622983 (L 25) (L 25)))))))
private theorem ok_170_25_25 : checkEntry [1, 2, 4, 8, 16] 25 25 c_170_25_25 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_26_0 : I2Cert := (L 10)
private theorem ok_170_26_0 : checkEntry [1, 2, 4, 8, 16] 26 0 c_170_26_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_26_2 : I2Cert := (L 10)
private theorem ok_170_26_2 : checkEntry [1, 2, 4, 8, 16] 26 2 c_170_26_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_26_8 : I2Cert := (S 4 2690591 (S 1 336271 (S 3 264706145 (S 4 1063 (S 1 275 (S 3 14666 (L 8) (S 0 341 (E [94,63,26]) (L 8))) (S 3 14666 (L 9) (S 0 341 (E [94,63,26]) (L 9)))) (S 1 275 (S 3 14666 (L 8) (S 0 341 (E [88,30,88]) (L 8))) (S 3 14666 (L 10) (S 0 341 (E [88,30,88]) (L 10))))) (S 4 1063 (L 9) (L 10))) (S 3 264706145 (S 4 1063 (S 3 14666 (E [63,63,58]) (S 0 341 (L 10) (L 10))) (S 3 14666 (E [93,93,58]) (S 0 341 (L 10) (L 10)))) (S 4 1063 (S 0 341 (L 10) (L 10)) (L 10)))) (L 10))
private theorem ok_170_26_8 : checkEntry [1, 2, 4, 8, 16] 26 8 c_170_26_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_26_10 : I2Cert := (S 4 2690591 (S 3 264706145 (S 1 130488417 (S 4 1063 (E [63,63,47]) (S 3 14666 (E [63,63,59]) (S 1 6504 (S 1 56 (E [63,63,59]) (E [63,63,63,63,59,59])) (L 10)))) (L 10)) (E [63,63,63,63,63,59])) (L 10))
private theorem ok_170_26_10 : checkEntry [1, 2, 4, 8, 16] 26 10 c_170_26_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_26_16 : I2Cert := (L 26)
private theorem ok_170_26_16 : checkEntry [1, 2, 4, 8, 16] 26 16 c_170_26_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_26_18 : I2Cert := (L 26)
private theorem ok_170_26_18 : checkEntry [1, 2, 4, 8, 16] 26 18 c_170_26_18 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_26_24 : I2Cert := (S 2 255 (S 2 15 (L 24) (S 0 63 (L 24) (L 24))) (L 24))
private theorem ok_170_26_24 : checkEntry [1, 2, 4, 8, 16] 26 24 c_170_26_24 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_26_26 : I2Cert := (S 2 255 (S 0 63 (L 26) (L 26)) (L 26))
private theorem ok_170_26_26 : checkEntry [1, 2, 4, 8, 16] 26 26 c_170_26_26 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_0 : I2Cert := (L 11)
private theorem ok_170_27_0 : checkEntry [1, 2, 4, 8, 16] 27 0 c_170_27_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_1 : I2Cert := (S 4 2690591 (S 3 336271 (E [63,59,59,59]) (S 1 336271 (E [63,59,63,59]) (S 0 66263137 (S 4 1063 (E [63,63,63,59]) (S 0 6442 (E [63,63,63,91]) (L 11))) (L 11)))) (E [63,59,59,59]))
private theorem ok_170_27_1 : checkEntry [1, 2, 4, 8, 16] 27 1 c_170_27_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_2 : I2Cert := (E [63,63,59,91])
private theorem ok_170_27_2 : checkEntry [1, 2, 4, 8, 16] 27 2 c_170_27_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_3 : I2Cert := (S 4 2690591 (E [63,63,59,59]) (E [63,63,59,59]))
private theorem ok_170_27_3 : checkEntry [1, 2, 4, 8, 16] 27 3 c_170_27_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_8 : I2Cert := (S 4 2690591 (S 0 336271 (L 10) (S 1 336271 (S 3 264706145 (L 9) (L 9)) (S 3 264706145 (L 11) (L 11)))) (S 0 336271 (L 10) (S 1 336271 (S 3 264706145 (L 9) (L 9)) (S 3 264706145 (L 11) (L 11)))))
private theorem ok_170_27_8 : checkEntry [1, 2, 4, 8, 16] 27 8 c_170_27_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_27_9 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 27) (slotsMaskOf [1, 2, 4, 8, 16] 9)
private def cur_170_27_9_0 := partCur [1, 2, 4, 8, 16] 27 9
private def cur_170_27_9_2 := splitIn cur_170_27_9_0 4 2690591
private def cur_170_27_9_3 := splitIn cur_170_27_9_2 1 336271
private def cur_170_27_9_4 := splitIn cur_170_27_9_3 0 66263137
private def sub_170_27_9_5 : I2Cert := (S 3 264706145 (S 4 1063 (S 0 6442 (S 1 275 (S 3 14666 (L 9) (S 0 56 (S 0 4 (L 9) (L 9)) (L 9))) (S 3 14666 (L 9) (S 0 56 (S 0 4 (L 9) (L 9)) (L 9)))) (S 1 275 (S 3 14666 (E [63,61,63,59]) (S 2 341 (L 9) (L 9))) (S 3 14666 (E [63,59,63,59]) (L 9)))) (S 0 6442 (S 1 275 (S 3 14666 (L 9) (S 0 56 (S 0 4 (L 9) (L 9)) (L 9))) (S 3 14666 (L 9) (S 0 56 (S 0 4 (L 9) (L 9)) (L 9)))) (S 1 275 (S 3 14666 (E [63,61,63,59]) (S 2 341 (L 9) (L 9))) (S 3 14666 (S 3 104 (L 3) (L 9)) (S 2 341 (L 9) (L 9)))))) (S 4 1063 (L 9) (L 9)))
private theorem ok_sub_170_27_9_5 : checkI2Cert booksS2 bp_170_27_9 [1, 2, 4, 8, 16] cur_170_27_9_4 sub_170_27_9_5 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_27_9_7 := splitOut cur_170_27_9_3 0 66263137
private def sub_170_27_9_8 : I2Cert := (S 3 264706145 (S 4 1063 (S 1 275 (L 9) (S 3 14666 (L 9) (S 2 341 (L 9) (L 9)))) (S 1 275 (S 3 14666 (L 9) (S 2 341 (L 9) (L 9))) (S 3 14666 (L 9) (S 2 341 (L 9) (L 9))))) (L 9))
private theorem ok_sub_170_27_9_8 : checkI2Cert booksS2 bp_170_27_9 [1, 2, 4, 8, 16] cur_170_27_9_7 sub_170_27_9_8 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_27_9_10 := splitOut cur_170_27_9_2 1 336271
private def sub_170_27_9_11 : I2Cert := (S 0 66263137 (S 3 264706145 (S 4 1063 (S 0 6442 (S 3 14666 (E [63,63,63,91]) (E [63,63,63,31,31,63,59,11])) (S 3 14666 (E [63,31,31,63,63,63,59,91]) (E [63,31,31,31,63,31,31,31,63,59,59,11]))) (S 0 6442 (S 3 14666 (E [63,63,63,91]) (S 0 56 (S 0 4 (L 11) (E [31,31,31,31,63,31,31,31,31,59,91,91])) (E [63,31,63,31,31,31,91,91]))) (S 3 14666 (E [63,31,31,63,63,63,59,91]) (S 2 341 (E [63,31,31,31,63,31,31,31,63,59,59,59]) (E [63,31,31,31,63,31,63,63,63,31,31,63,63,59,59]))))) (S 4 1063 (S 0 6442 (L 11) (L 11)) (S 0 6442 (L 11) (L 11)))) (S 3 264706145 (S 4 1063 (S 3 14666 (L 11) (L 11)) (S 3 14666 (L 11) (S 2 341 (L 11) (L 11)))) (L 11)))
private theorem ok_sub_170_27_9_11 : checkI2Cert booksS2 bp_170_27_9 [1, 2, 4, 8, 16] cur_170_27_9_10 sub_170_27_9_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_27_9_13 := splitOut cur_170_27_9_0 4 2690591
private def sub_170_27_9_14 : I2Cert := (S 1 336271 (S 0 66263137 (S 3 264706145 (S 0 6442 (S 1 275 (S 3 14666 (L 9) (L 9)) (S 3 14666 (L 11) (L 11))) (S 1 275 (S 3 14666 (L 9) (L 9)) (S 3 14666 (L 11) (L 11)))) (L 11)) (S 3 264706145 (S 1 275 (S 3 14666 (L 9) (L 9)) (S 3 14666 (L 11) (L 11))) (L 11))) (S 0 66263137 (S 3 264706145 (S 0 6442 (S 3 14666 (L 11) (L 11)) (S 3 14666 (E [63,31,31,63,63,63,63,63,31,59]) (E [31,31,31,31,31,63,63,63,63,31,31,31,31,31,59]))) (L 11)) (S 3 264706145 (S 3 14666 (L 11) (L 11)) (L 11))))
private theorem ok_sub_170_27_9_14 : checkI2Cert booksS2 bp_170_27_9 [1, 2, 4, 8, 16] cur_170_27_9_13 sub_170_27_9_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_27_9 : I2Cert := (S 4 2690591 (S 1 336271 (S 0 66263137 sub_170_27_9_5 sub_170_27_9_8) sub_170_27_9_11) sub_170_27_9_14)
private theorem ok_170_27_9 : checkEntry [1, 2, 4, 8, 16] 27 9 c_170_27_9 = true := (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_27_9_5 ok_sub_170_27_9_8) ok_sub_170_27_9_11) ok_sub_170_27_9_14)
private def c_170_27_10 : I2Cert := (S 4 2690591 (S 0 336271 (L 10) (S 3 264706145 (L 11) (L 11))) (S 0 336271 (L 11) (S 3 264706145 (L 11) (L 11))))
private theorem ok_170_27_10 : checkEntry [1, 2, 4, 8, 16] 27 10 c_170_27_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_11 : I2Cert := (S 4 2690591 (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 4 1063 (E [63,63,63,47]) (S 0 6442 (S 3 14666 (E [63,63,63,59]) (S 1 6504 (S 0 56 (S 1 56 (L 11) (L 11)) (E [63,63,63,63,63,63,59,91])) (L 11))) (S 3 14666 (E [63,63,63,59]) (S 1 6504 (S 1 56 (E [63,63,63,63,63,63,59,59]) (E [63,63,63,63,63,63,63,63,63,59,59,59])) (E [63,31,31,31,63,31,31,31,63,59,59,59]))))) (E [31,63,63,63,31,63,63,59])) (E [63,63,63,63,63,63,63,59])) (S 3 264706145 (S 1 130488417 (S 4 1063 (L 11) (S 3 14666 (L 11) (S 1 6504 (S 1 56 (L 11) (L 11)) (L 11)))) (L 11)) (L 11))) (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 0 6442 (S 3 14666 (L 11) (L 11)) (S 3 14666 (E [63,63,63,63,63,63,63,63,63,59]) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,59]))) (L 11)) (L 11)) (S 3 264706145 (S 1 130488417 (S 3 14666 (L 11) (L 11)) (L 11)) (L 11))))
private theorem ok_170_27_11 : checkEntry [1, 2, 4, 8, 16] 27 11 c_170_27_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_16 : I2Cert := (L 27)
private theorem ok_170_27_16 : checkEntry [1, 2, 4, 8, 16] 27 16 c_170_27_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_17 : I2Cert := (S 4 17591767073024 (E [63,59,59,63]) (L 27))
private theorem ok_170_27_17 : checkEntry [1, 2, 4, 8, 16] 27 17 c_170_27_17 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_18 : I2Cert := (L 27)
private theorem ok_170_27_18 : checkEntry [1, 2, 4, 8, 16] 27 18 c_170_27_18 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_19 : I2Cert := (L 27)
private theorem ok_170_27_19 : checkEntry [1, 2, 4, 8, 16] 27 19 c_170_27_19 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_24 : I2Cert := (L 27)
private theorem ok_170_27_24 : checkEntry [1, 2, 4, 8, 16] 27 24 c_170_27_24 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_25 : I2Cert := (S 4 17591767073024 (S 1 336271 (S 0 66263137 (S 3 264706145 (E [63,91,63,59]) (L 25)) (L 25)) (S 0 66263137 (S 3 264706145 (L 27) (L 27)) (L 27))) (S 1 336271 (S 0 66263137 (L 25) (S 3 264706145 (L 25) (S 1 275 (S 2 341 (L 25) (S 4 1622983 (L 25) (L 25))) (S 2 341 (L 25) (S 1 9 (L 25) (S 4 1622983 (L 25) (L 25))))))) (L 27)))
private theorem ok_170_27_25 : checkEntry [1, 2, 4, 8, 16] 27 25 c_170_27_25 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_26 : I2Cert := (L 27)
private theorem ok_170_27_26 : checkEntry [1, 2, 4, 8, 16] 27 26 c_170_27_26 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_27_27 : I2Cert := (S 4 17591767073024 (E [63,59,59,59,59]) (L 27))
private theorem ok_170_27_27 : checkEntry [1, 2, 4, 8, 16] 27 27 c_170_27_27 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_28_0 : I2Cert := (L 12)
private theorem ok_170_28_0 : checkEntry [1, 2, 4, 8, 16] 28 0 c_170_28_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_28_4 : I2Cert := (L 12)
private theorem ok_170_28_4 : checkEntry [1, 2, 4, 8, 16] 28 4 c_170_28_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_28_8 : I2Cert := (L 12)
private theorem ok_170_28_8 : checkEntry [1, 2, 4, 8, 16] 28 8 c_170_28_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_28_12 : I2Cert := (S 4 2690591 (S 3 264706145 (S 2 264706145 (L 12) (L 12)) (L 12)) (S 3 264706145 (S 2 264706145 (E [62,63,63,62]) (L 12)) (L 12)))
private theorem ok_170_28_12 : checkEntry [1, 2, 4, 8, 16] 28 12 c_170_28_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_28_16 : I2Cert := (L 28)
private theorem ok_170_28_16 : checkEntry [1, 2, 4, 8, 16] 28 16 c_170_28_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_28_20 : I2Cert := (L 28)
private theorem ok_170_28_20 : checkEntry [1, 2, 4, 8, 16] 28 20 c_170_28_20 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_28_24 : I2Cert := (L 28)
private theorem ok_170_28_24 : checkEntry [1, 2, 4, 8, 16] 28 24 c_170_28_24 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_28_28 : I2Cert := (S 4 17591767073024 (L 28) (L 28))
private theorem ok_170_28_28 : checkEntry [1, 2, 4, 8, 16] 28 28 c_170_28_28 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_29_0 : I2Cert := (S 4 2690591 (L 13) (L 13))
private theorem ok_170_29_0 : checkEntry [1, 2, 4, 8, 16] 29 0 c_170_29_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_29_1 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 29) (slotsMaskOf [1, 2, 4, 8, 16] 1)
private def cur_170_29_1_0 := partCur [1, 2, 4, 8, 16] 29 1
private def cur_170_29_1_2 := splitIn cur_170_29_1_0 4 2690591
private def sub_170_29_1_3 : I2Cert := (S 3 336271 (S 2 336271 (L 5) (S 0 66263137 (L 5) (L 5))) (S 2 336271 (S 0 66263137 (L 13) (L 13)) (S 0 66263137 (L 13) (L 13))))
private theorem ok_sub_170_29_1_3 : checkI2Cert booksS2 bp_170_29_1 [1, 2, 4, 8, 16] cur_170_29_1_2 sub_170_29_1_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_1_5 := splitOut cur_170_29_1_0 4 2690591
private def cur_170_29_1_6 := splitIn cur_170_29_1_5 3 336271
private def sub_170_29_1_7 : I2Cert := (S 2 336271 (S 0 66263137 (L 13) (L 13)) (S 0 66263137 (S 0 6442 (L 13) (L 13)) (L 13)))
private theorem ok_sub_170_29_1_7 : checkI2Cert booksS2 bp_170_29_1 [1, 2, 4, 8, 16] cur_170_29_1_6 sub_170_29_1_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_1_9 := splitOut cur_170_29_1_5 3 336271
private def cur_170_29_1_10 := splitIn cur_170_29_1_9 2 336271
private def sub_170_29_1_11 : I2Cert := (S 0 66263137 (S 0 6442 (L 13) (L 13)) (L 13))
private theorem ok_sub_170_29_1_11 : checkI2Cert booksS2 bp_170_29_1 [1, 2, 4, 8, 16] cur_170_29_1_10 sub_170_29_1_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_1_13 := splitOut cur_170_29_1_9 2 336271
private def cur_170_29_1_14 := splitIn cur_170_29_1_13 0 66263137
private def sub_170_29_1_15 : I2Cert := (S 0 6442 (S 0 56 (S 4 1329 (S 0 4 (L 13) (L 13)) (S 0 4 (L 13) (L 13))) (L 13)) (S 4 1329 (L 13) (S 4 11 (L 13) (S 1 341 (S 3 665 (L 13) (S 2 665 (L 13) (S 4 4 (E [31,31,31,31,95,31,31,95,31,31,95,31,31,31,95]) (S 3 17 (L 13) (L 13))))) (S 3 665 (L 13) (S 2 665 (L 13) (S 4 4 (L 13) (S 3 17 (L 13) (E [31,31,31,63,95,95,31,95,95,31,95,31,31,31,95])))))))))
private theorem ok_sub_170_29_1_15 : checkI2Cert booksS2 bp_170_29_1 [1, 2, 4, 8, 16] cur_170_29_1_14 sub_170_29_1_15 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_1_17 := splitOut cur_170_29_1_13 0 66263137
private def cur_170_29_1_18 := splitIn cur_170_29_1_17 4 1329
private def sub_170_29_1_19 : I2Cert := (S 1 341 (S 3 665 (L 13) (S 2 665 (L 13) (S 0 4505 (S 3 17 (L 13) (S 2 17 (L 13) (L 13))) (L 13)))) (S 3 665 (L 13) (S 2 665 (L 13) (S 0 4505 (S 3 17 (L 13) (S 2 17 (L 13) (L 13))) (L 13)))))
private theorem ok_sub_170_29_1_19 : checkI2Cert booksS2 bp_170_29_1 [1, 2, 4, 8, 16] cur_170_29_1_18 sub_170_29_1_19 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_1_21 := splitOut cur_170_29_1_17 4 1329
private def cur_170_29_1_22 := splitIn cur_170_29_1_21 4 11
private def sub_170_29_1_23 : I2Cert := (S 1 341 (S 3 665 (L 13) (S 2 665 (L 13) (S 0 4505 (S 3 17 (L 13) (S 2 17 (L 13) (S 2 2 (L 13) (L 13)))) (L 13)))) (S 3 665 (L 13) (S 2 665 (L 13) (S 0 4505 (S 3 17 (L 13) (S 2 17 (L 13) (S 1 3 (S 2 2 (L 13) (L 13)) (S 2 2 (L 13) (L 13))))) (L 13)))))
private theorem ok_sub_170_29_1_23 : checkI2Cert booksS2 bp_170_29_1 [1, 2, 4, 8, 16] cur_170_29_1_22 sub_170_29_1_23 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_1_25 := splitOut cur_170_29_1_21 4 11
private def sub_170_29_1_26 : I2Cert := (S 1 341 (S 3 665 (L 13) (S 2 665 (L 13) (S 0 4505 (S 4 4 (L 13) (S 3 17 (S 2 17 (L 13) (L 13)) (L 13))) (S 4 4 (L 13) (S 3 17 (L 13) (L 13)))))) (S 3 665 (L 13) (S 2 665 (L 13) (S 0 4505 (S 4 4 (L 13) (S 3 17 (S 2 17 (L 13) (L 13)) (L 13))) (S 4 4 (L 13) (S 3 17 (L 13) (L 13)))))))
private theorem ok_sub_170_29_1_26 : checkI2Cert booksS2 bp_170_29_1 [1, 2, 4, 8, 16] cur_170_29_1_25 sub_170_29_1_26 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_29_1 : I2Cert := (S 4 2690591 sub_170_29_1_3 (S 3 336271 sub_170_29_1_7 (S 2 336271 sub_170_29_1_11 (S 0 66263137 sub_170_29_1_15 (S 4 1329 sub_170_29_1_19 (S 4 11 sub_170_29_1_23 sub_170_29_1_26))))))
private theorem ok_170_29_1 : checkEntry [1, 2, 4, 8, 16] 29 1 c_170_29_1 = true := (checkI2Cert_S ok_sub_170_29_1_3 (checkI2Cert_S ok_sub_170_29_1_7 (checkI2Cert_S ok_sub_170_29_1_11 (checkI2Cert_S ok_sub_170_29_1_15 (checkI2Cert_S ok_sub_170_29_1_19 (checkI2Cert_S ok_sub_170_29_1_23 ok_sub_170_29_1_26))))))
private def c_170_29_4 : I2Cert := (S 4 2690591 (L 13) (S 0 336271 (L 13) (S 3 336271 (L 13) (S 2 264706145 (S 2 13130 (E [63,63,63,63,63]) (L 13)) (L 13)))))
private theorem ok_170_29_4 : checkEntry [1, 2, 4, 8, 16] 29 4 c_170_29_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_29_5 : I2Cert := (S 4 2690591 (L 13) (S 3 336271 (S 0 66263137 (S 2 264706145 (S 0 6442 (L 13) (L 13)) (L 13)) (L 13)) (S 0 66263137 (S 2 264706145 (S 0 6442 (S 2 13130 (L 13) (L 13)) (S 2 13130 (E [63,95,95,95,95,95,31,95,31,95]) (E [63,31,95,95,95,95,31,95,95,31,31,95,31,31,95]))) (S 0 6442 (L 13) (L 13))) (S 2 264706145 (S 2 13130 (L 13) (L 13)) (L 13)))))
private theorem ok_170_29_5 : checkEntry [1, 2, 4, 8, 16] 29 5 c_170_29_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_29_8 : I2Cert := (S 4 2690591 (E [95,95,95,79]) (S 0 336271 (S 2 336271 (E [95,95,95,94]) (S 3 264706145 (E [95,95,95,94]) (L 13))) (S 2 336271 (S 3 264706145 (E [95,95,95,91]) (L 13)) (S 3 264706145 (S 3 14666 (S 4 1329 (E [95,95,95,95,79]) (S 3 104 (E [63,95,95,95,95]) (L 13))) (L 13)) (S 4 1329 (L 13) (S 4 11 (L 13) (S 1 341 (S 0 651 (L 13) (S 2 665 (L 13) (S 3 12691 (S 4 4 (L 13) (S 2 17 (L 13) (L 13))) (L 13)))) (S 0 651 (L 13) (S 2 665 (L 13) (S 3 12691 (S 4 4 (L 13) (S 2 17 (L 13) (L 13))) (L 13)))))))))))
private theorem ok_170_29_8 : checkEntry [1, 2, 4, 8, 16] 29 8 c_170_29_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_29_9 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 29) (slotsMaskOf [1, 2, 4, 8, 16] 9)
private def cur_170_29_9_0 := partCur [1, 2, 4, 8, 16] 29 9
private def cur_170_29_9_2 := splitIn cur_170_29_9_0 4 2690591
private def sub_170_29_9_3 : I2Cert := (S 2 336271 (S 0 66263137 (S 3 264706145 (S 4 1063 (L 9) (S 0 6442 (L 13) (S 2 275 (S 3 14666 (E [95,95,95,91]) (E [95,95,95,95,95,95,91,91])) (S 3 14666 (S 3 104 (L 5) (L 13)) (L 13))))) (S 4 1063 (L 9) (L 13))) (S 3 264706145 (L 13) (L 13))) (S 0 66263137 (S 3 264706145 (S 4 1063 (E [95,79,95,79]) (S 0 6442 (E [95,95,95,79]) (S 3 14666 (L 13) (L 13)))) (S 4 1063 (E [31,95,31,95,95,95,95,79]) (S 0 6442 (L 13) (L 13)))) (S 3 264706145 (L 13) (L 13))))
private theorem ok_sub_170_29_9_3 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_2 sub_170_29_9_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_5 := splitOut cur_170_29_9_0 4 2690591
private def cur_170_29_9_6 := splitIn cur_170_29_9_5 2 336271
private def sub_170_29_9_7 : I2Cert := (S 0 66263137 (S 3 264706145 (S 0 6442 (S 2 275 (L 9) (S 3 14666 (L 13) (L 13))) (S 2 275 (E [95,95,95,95,95,95,95,91]) (S 3 14666 (L 13) (L 13)))) (S 0 6442 (L 13) (L 13))) (S 3 264706145 (S 2 275 (L 9) (S 3 14666 (L 13) (L 13))) (L 13)))
private theorem ok_sub_170_29_9_7 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_6 sub_170_29_9_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_9 := splitOut cur_170_29_9_5 2 336271
private def cur_170_29_9_10 := splitIn cur_170_29_9_9 0 66263137
private def cur_170_29_9_11 := splitIn cur_170_29_9_10 3 264706145
private def cur_170_29_9_12 := splitIn cur_170_29_9_11 0 6442
private def sub_170_29_9_13 : I2Cert := (S 3 14666 (S 0 56 (S 4 1329 (S 3 104 (L 5) (L 13)) (S 3 104 (L 5) (L 13))) (E [95,31,95,95,95,95,95,95,31,95])) (S 0 56 (S 4 1329 (S 0 4 (L 13) (L 13)) (S 0 4 (L 13) (L 13))) (E [95,31,31,95,95,95,95,31,95,31,31,31,31,31,95])))
private theorem ok_sub_170_29_9_13 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_12 sub_170_29_9_13 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_15 := splitOut cur_170_29_9_11 0 6442
private def cur_170_29_9_16 := splitIn cur_170_29_9_15 3 14666
private def sub_170_29_9_17 : I2Cert := (S 4 1329 (S 3 104 (E [31,31,95,95,31,95,95,95,31,95]) (E [31,31,31,95,95,95,31,95,95,31,95,31,31,31,95])) (S 3 104 (E [31,31,95,95,31,95,95,95,31,95]) (L 13)))
private theorem ok_sub_170_29_9_17 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_16 sub_170_29_9_17 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_19 := splitOut cur_170_29_9_15 3 14666
private def cur_170_29_9_20 := splitIn cur_170_29_9_19 4 1329
private def sub_170_29_9_21 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_21 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_20 sub_170_29_9_21 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_23 := splitOut cur_170_29_9_19 4 1329
private def cur_170_29_9_24 := splitIn cur_170_29_9_23 4 11
private def sub_170_29_9_25 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_25 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_24 sub_170_29_9_25 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_27 := splitOut cur_170_29_9_23 4 11
private def cur_170_29_9_28 := splitIn cur_170_29_9_27 1 341
private def sub_170_29_9_29 : I2Cert := (S 2 665 (L 13) (S 4 4 (E [31,31,31,31,95,95,95,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 17 (S 3 41 (S 0 37 (L 13) (S 4 2 (E [31,31,31,31,95,95,95,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 1 17 (S 2 1 (E [63,31,31,95,95,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,95,95,95,95,31,95,31,31,31,31,31,31,31,31,31,95])) (S 2 1 (E [31,31,31,95,95,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,95,95,95,95,31,95,31,31,31,31,31,31,31,31,31,95]))))) (L 13)) (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]))))
private theorem ok_sub_170_29_9_29 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_28 sub_170_29_9_29 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_31 := splitOut cur_170_29_9_27 1 341
private def sub_170_29_9_32 : I2Cert := (S 2 665 (L 13) (S 4 4 (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]) (S 2 17 (S 1 3 (S 3 41 (S 0 37 (L 13) (S 4 2 (E [31,31,31,31,95,95,95,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (E [63,31,31,63,95,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,95,95,95,95,31,95,31,31,31,31,31,31,31,31,31,95])))) (L 13)) (S 3 41 (S 0 37 (L 13) (S 1 4 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,31,31,31,31,31,31,95,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]))) (S 1 2 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,95]))) (S 4 2 (E [31,31,31,31,31,95,95,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,95,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,31,95,95,95,31,31,31,31,31,31,31,31,31,31,31,95])))))) (E [31,31,31,63,31,95,31,31,95,31,31,31,31,31,95]))) (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]))))
private theorem ok_sub_170_29_9_32 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_31 sub_170_29_9_32 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_34 := splitOut cur_170_29_9_10 3 264706145
private def cur_170_29_9_35 := splitIn cur_170_29_9_34 0 6442
private def sub_170_29_9_36 : I2Cert := (S 0 56 (S 4 1329 (S 0 4 (L 13) (L 13)) (S 0 4 (L 13) (L 13))) (L 13))
private theorem ok_sub_170_29_9_36 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_35 sub_170_29_9_36 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_38 := splitOut cur_170_29_9_34 0 6442
private def cur_170_29_9_39 := splitIn cur_170_29_9_38 4 1329
private def cur_170_29_9_40 := splitIn cur_170_29_9_39 1 341
private def sub_170_29_9_41 : I2Cert := (S 2 665 (L 13) (S 3 12691 (S 2 17 (S 4 24 (E [31,31,31,95,95,95,31,31,95,31,95,31,31,31,95]) (L 13)) (S 4 24 (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95]) (L 13))) (S 2 17 (S 4 24 (E [31,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (L 13)) (S 4 24 (E [31,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (S 2 2 (E [31,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (S 3 98 (S 0 37 (L 13) (S 4 2 (E [63,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (S 4 1 (L 13) (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])))) (L 13)))))))
private theorem ok_sub_170_29_9_41 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_40 sub_170_29_9_41 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_43 := splitOut cur_170_29_9_39 1 341
private def cur_170_29_9_44 := splitIn cur_170_29_9_43 2 665
private def sub_170_29_9_45 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_45 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_44 sub_170_29_9_45 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_47 := splitOut cur_170_29_9_43 2 665
private def sub_170_29_9_48 : I2Cert := (S 3 12691 (S 2 17 (S 4 24 (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95]) (L 13)) (S 4 24 (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95]) (L 13))) (S 2 17 (S 4 24 (E [63,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (L 13)) (S 4 24 (E [63,31,31,95,31,95,31,31,95,31,95,31,31,31,95]) (S 1 3 (S 2 2 (E [31,31,31,63,31,95,31,31,95,31,31,31,31,31,95]) (S 3 98 (S 0 37 (L 13) (S 4 2 (E [63,31,31,63,31,95,31,31,95,31,31,31,31,31,95]) (S 4 1 (L 13) (E [63,31,31,31,63,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])))) (L 13))) (S 2 2 (E [31,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (S 3 98 (S 0 37 (L 13) (S 4 2 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 1 4 (S 4 1 (E [31,31,31,31,31,31,31,31,31,31,31,95,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,95])) (S 4 1 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]))))) (E [31,31,31,95,31,95,31,31,95,31,31,31,31,31,95])))))))
private theorem ok_sub_170_29_9_48 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_47 sub_170_29_9_48 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_50 := splitOut cur_170_29_9_38 4 1329
private def cur_170_29_9_51 := splitIn cur_170_29_9_50 4 11
private def cur_170_29_9_52 := splitIn cur_170_29_9_51 1 341
private def sub_170_29_9_53 : I2Cert := (S 2 665 (L 13) (S 3 12691 (S 2 17 (S 0 37 (L 13) (S 4 1 (L 13) (S 3 97 (L 13) (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95])))) (S 2 2 (E [31,31,31,95,95,95,31,31,95,31,95,31,31,31,95]) (S 0 37 (L 13) (S 4 1 (S 3 97 (L 13) (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95])) (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]))))) (S 2 17 (L 13) (S 2 2 (E [63,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (S 3 98 (S 0 37 (L 13) (S 4 1 (L 13) (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]))) (L 13))))))
private theorem ok_sub_170_29_9_53 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_52 sub_170_29_9_53 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_55 := splitOut cur_170_29_9_51 1 341
private def cur_170_29_9_56 := splitIn cur_170_29_9_55 2 665
private def sub_170_29_9_57 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_57 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_56 sub_170_29_9_57 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_59 := splitOut cur_170_29_9_55 2 665
private def cur_170_29_9_60 := splitIn cur_170_29_9_59 3 12691
private def cur_170_29_9_61 := splitIn cur_170_29_9_60 2 17
private def sub_170_29_9_62 : I2Cert := (S 1 3 (S 0 37 (L 13) (S 4 1 (L 13) (S 3 97 (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95]) (E [63,31,31,63,31,95,31,31,95,31,31,31,31,31,95])))) (S 0 37 (L 13) (S 4 1 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 1 4 (S 3 97 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95])) (S 3 97 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]))))))
private theorem ok_sub_170_29_9_62 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_61 sub_170_29_9_62 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_64 := splitOut cur_170_29_9_60 2 17
private def sub_170_29_9_65 : I2Cert := (S 1 3 (S 2 2 (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95]) (S 0 37 (E [63,31,31,95,95,95,31,31,95,31,31,31,31,31,95]) (S 4 1 (S 3 97 (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95]) (E [63,31,31,63,31,95,31,31,95,31,31,31,31,31,95])) (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95])))) (S 2 2 (E [63,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (S 0 37 (E [63,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (S 4 1 (S 1 4 (S 3 97 (E [31,31,31,31,31,31,31,31,31,31,31,95,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,31,31,31,31,95,31,31,31,31,31,31,31,95])) (S 3 97 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]))) (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])))))
private theorem ok_sub_170_29_9_65 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_64 sub_170_29_9_65 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_67 := splitOut cur_170_29_9_59 3 12691
private def sub_170_29_9_68 : I2Cert := (S 2 17 (L 13) (S 1 3 (S 2 2 (E [31,31,31,63,31,95,31,31,95,31,31,31,31,31,95]) (S 3 98 (S 0 37 (L 13) (S 4 1 (L 13) (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]))) (L 13))) (S 2 2 (E [31,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (S 3 98 (S 0 37 (L 13) (S 4 1 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]))) (E [31,31,31,95,31,95,31,31,95,31,31,31,31,31,95])))))
private theorem ok_sub_170_29_9_68 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_67 sub_170_29_9_68 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_70 := splitOut cur_170_29_9_50 4 11
private def cur_170_29_9_71 := splitIn cur_170_29_9_70 1 341
private def sub_170_29_9_72 : I2Cert := (S 2 665 (L 13) (S 3 12691 (S 4 4 (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]) (S 2 17 (S 0 37 (L 13) (S 3 97 (S 4 2 (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]) (L 13)) (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95]))) (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]))) (S 4 4 (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,95,31,31,31,31,95]) (S 2 17 (S 3 98 (S 0 37 (L 13) (S 4 2 (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 1 17 (S 2 1 (L 13) (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])) (S 2 1 (E [63,31,31,95,31,95,31,31,95,31,31,31,31,31,91]) (E [31,31,31,31,95,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]))))) (L 13)) (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,95,31,31,31,31,95])))))
private theorem ok_sub_170_29_9_72 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_71 sub_170_29_9_72 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_74 := splitOut cur_170_29_9_70 1 341
private def cur_170_29_9_75 := splitIn cur_170_29_9_74 2 665
private def sub_170_29_9_76 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_76 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_75 sub_170_29_9_76 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_78 := splitOut cur_170_29_9_74 2 665
private def cur_170_29_9_79 := splitIn cur_170_29_9_78 3 12691
private def sub_170_29_9_80 : I2Cert := (S 4 4 (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]) (S 2 17 (S 1 3 (S 0 37 (L 13) (S 3 97 (S 4 2 (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]) (L 13)) (E [63,31,31,63,31,95,31,31,95,31,31,31,31,31,95]))) (S 0 37 (E [63,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (S 1 4 (S 3 97 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95])) (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95])) (S 3 97 (S 1 2 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95])) (S 4 2 (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]))) (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]))))) (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95])))
private theorem ok_sub_170_29_9_80 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_79 sub_170_29_9_80 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_82 := splitOut cur_170_29_9_78 3 12691
private def sub_170_29_9_83 : I2Cert := (S 4 4 (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,95,31,31,31,31,95]) (S 2 17 (S 1 3 (S 3 98 (S 0 37 (L 13) (S 4 2 (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (L 13) (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])))) (L 13)) (S 3 98 (S 0 37 (L 13) (S 1 4 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (L 13) (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]))) (S 1 2 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,91]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,95]))) (S 4 2 (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,91]) (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])))))) (E [31,31,31,95,31,95,31,31,95,31,31,31,31,31,95]))) (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,95,31,31,31,31,95])))
private theorem ok_sub_170_29_9_83 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_82 sub_170_29_9_83 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_85 := splitOut cur_170_29_9_9 0 66263137
private def cur_170_29_9_86 := splitIn cur_170_29_9_85 3 264706145
private def cur_170_29_9_87 := splitIn cur_170_29_9_86 3 14666
private def sub_170_29_9_88 : I2Cert := (S 4 1329 (S 3 104 (L 5) (L 13)) (S 3 104 (L 5) (L 13)))
private theorem ok_sub_170_29_9_88 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_87 sub_170_29_9_88 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_90 := splitOut cur_170_29_9_86 3 14666
private def cur_170_29_9_91 := splitIn cur_170_29_9_90 4 1329
private def sub_170_29_9_92 : I2Cert := (S 1 341 (S 2 665 (L 13) (S 0 4505 (S 2 17 (L 13) (S 4 24 (L 13) (L 13))) (L 13))) (S 2 665 (L 13) (S 0 4505 (S 2 17 (L 13) (S 4 24 (L 13) (L 13))) (L 13))))
private theorem ok_sub_170_29_9_92 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_91 sub_170_29_9_92 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_94 := splitOut cur_170_29_9_90 4 1329
private def cur_170_29_9_95 := splitIn cur_170_29_9_94 4 11
private def cur_170_29_9_96 := splitIn cur_170_29_9_95 1 341
private def sub_170_29_9_97 : I2Cert := (S 2 665 (L 13) (S 0 4505 (S 2 17 (S 3 41 (S 4 1 (L 13) (S 0 13 (E [63,31,31,95,95,95,31,31,95,31,31,31,31,31,95]) (S 1 17 (S 2 1 (L 13) (L 9)) (S 2 1 (L 13) (L 9))))) (L 13)) (S 2 2 (L 13) (S 3 41 (S 4 1 (S 0 13 (E [63,31,31,95,95,95,31,31,95,31,31,31,31,31,95]) (S 2 2 (L 13) (L 13))) (L 13)) (L 13)))) (L 13)))
private theorem ok_sub_170_29_9_97 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_96 sub_170_29_9_97 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_99 := splitOut cur_170_29_9_95 1 341
private def cur_170_29_9_100 := splitIn cur_170_29_9_99 2 665
private def sub_170_29_9_101 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_101 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_100 sub_170_29_9_101 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_103 := splitOut cur_170_29_9_99 2 665
private def cur_170_29_9_104 := splitIn cur_170_29_9_103 0 4505
private def cur_170_29_9_105 := splitIn cur_170_29_9_104 2 17
private def sub_170_29_9_106 : I2Cert := (S 1 3 (S 3 41 (S 4 1 (L 13) (S 0 13 (E [63,31,31,95,95,95,31,31,95,31,31,31,31,31,95]) (S 2 1 (L 13) (L 9)))) (L 13)) (S 3 41 (S 4 1 (L 13) (S 1 4 (S 0 13 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95]) (S 2 1 (L 13) (L 9))) (S 0 13 (E [31,31,31,31,95,95,31,31,95,31,31,31,31,31,95]) (S 1 2 (S 2 1 (L 13) (L 9)) (S 2 1 (L 13) (L 9)))))) (L 13)))
private theorem ok_sub_170_29_9_106 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_105 sub_170_29_9_106 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_108 := splitOut cur_170_29_9_104 2 17
private def sub_170_29_9_109 : I2Cert := (S 1 3 (S 2 2 (L 13) (S 3 41 (S 4 1 (S 0 13 (E [63,31,31,63,95,95,31,31,95,31,95,31,31,31,95]) (S 2 2 (L 13) (L 13))) (L 13)) (L 13))) (S 2 2 (L 13) (S 3 41 (S 4 1 (S 1 4 (S 0 13 (E [31,31,31,31,31,31,31,31,31,31,31,95,31,31,31,31,31,31,31,95]) (S 2 2 (L 13) (L 13))) (S 0 13 (E [31,31,31,31,95,95,31,31,95,31,31,31,31,31,95]) (S 1 2 (S 2 2 (L 13) (L 13)) (S 2 2 (L 13) (L 13))))) (L 13)) (L 13))))
private theorem ok_sub_170_29_9_109 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_108 sub_170_29_9_109 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_111 := splitOut cur_170_29_9_103 0 4505
private def sub_170_29_9_112 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_112 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_111 sub_170_29_9_112 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_114 := splitOut cur_170_29_9_94 4 11
private def cur_170_29_9_115 := splitIn cur_170_29_9_114 1 341
private def sub_170_29_9_116 : I2Cert := (S 2 665 (L 13) (S 0 4505 (S 4 4 (L 13) (S 2 17 (S 3 41 (S 0 13 (L 13) (S 4 2 (L 13) (S 1 17 (S 2 1 (L 13) (L 9)) (S 2 1 (L 13) (L 9))))) (L 13)) (L 13))) (S 4 4 (L 13) (S 2 17 (L 13) (L 13)))))
private theorem ok_sub_170_29_9_116 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_115 sub_170_29_9_116 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_118 := splitOut cur_170_29_9_114 1 341
private def cur_170_29_9_119 := splitIn cur_170_29_9_118 2 665
private def sub_170_29_9_120 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_120 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_119 sub_170_29_9_120 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_122 := splitOut cur_170_29_9_118 2 665
private def cur_170_29_9_123 := splitIn cur_170_29_9_122 0 4505
private def sub_170_29_9_124 : I2Cert := (S 4 4 (L 13) (S 2 17 (S 1 3 (S 3 41 (S 0 13 (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,91]) (S 4 2 (L 13) (S 2 1 (L 13) (L 9)))) (L 13)) (S 3 41 (S 1 4 (S 0 13 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,91]) (S 4 2 (L 13) (S 2 1 (L 13) (L 9)))) (S 0 13 (E [31,31,31,31,95,95,31,31,95,31,95,31,31,31,91]) (S 1 2 (S 4 2 (L 13) (S 2 1 (L 13) (L 9))) (S 4 2 (L 13) (S 2 1 (L 13) (L 9)))))) (L 13))) (L 13)))
private theorem ok_sub_170_29_9_124 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_123 sub_170_29_9_124 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_126 := splitOut cur_170_29_9_122 0 4505
private def sub_170_29_9_127 : I2Cert := (S 4 4 (L 13) (S 2 17 (L 13) (L 13)))
private theorem ok_sub_170_29_9_127 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_126 sub_170_29_9_127 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_129 := splitOut cur_170_29_9_85 3 264706145
private def cur_170_29_9_130 := splitIn cur_170_29_9_129 4 1329
private def cur_170_29_9_131 := splitIn cur_170_29_9_130 1 341
private def cur_170_29_9_132 := splitIn cur_170_29_9_131 2 665
private def sub_170_29_9_133 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_133 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_132 sub_170_29_9_133 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_135 := splitOut cur_170_29_9_131 2 665
private def cur_170_29_9_136 := splitIn cur_170_29_9_135 0 4505
private def cur_170_29_9_137 := splitIn cur_170_29_9_136 3 12691
private def sub_170_29_9_138 : I2Cert := (S 2 17 (S 4 24 (L 13) (S 4 2 (L 13) (S 3 97 (L 13) (L 13)))) (S 4 24 (L 13) (S 2 2 (L 13) (S 4 2 (L 13) (S 3 97 (S 0 13 (L 13) (S 4 1 (L 13) (L 13))) (L 13))))))
private theorem ok_sub_170_29_9_138 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_137 sub_170_29_9_138 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_140 := splitOut cur_170_29_9_136 3 12691
private def sub_170_29_9_141 : I2Cert := (S 2 17 (S 4 24 (L 13) (S 3 98 (S 4 2 (L 13) (S 0 13 (L 13) (S 4 1 (L 13) (L 13)))) (L 13))) (S 4 24 (L 13) (S 2 2 (L 13) (S 3 98 (S 4 2 (L 13) (S 0 13 (L 13) (S 4 1 (L 13) (L 13)))) (L 13)))))
private theorem ok_sub_170_29_9_141 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_140 sub_170_29_9_141 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_143 := splitOut cur_170_29_9_135 0 4505
private def sub_170_29_9_144 : I2Cert := (S 3 12691 (S 2 17 (S 4 24 (L 13) (L 13)) (S 4 24 (L 13) (S 0 97 (S 2 2 (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95]) (S 4 2 (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95]) (S 3 97 (L 13) (L 13)))) (L 13)))) (S 2 17 (L 13) (L 13)))
private theorem ok_sub_170_29_9_144 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_143 sub_170_29_9_144 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_146 := splitOut cur_170_29_9_130 1 341
private def cur_170_29_9_147 := splitIn cur_170_29_9_146 2 665
private def sub_170_29_9_148 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_148 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_147 sub_170_29_9_148 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_150 := splitOut cur_170_29_9_146 2 665
private def cur_170_29_9_151 := splitIn cur_170_29_9_150 0 4505
private def cur_170_29_9_152 := splitIn cur_170_29_9_151 3 12691
private def cur_170_29_9_153 := splitIn cur_170_29_9_152 2 17
private def sub_170_29_9_154 : I2Cert := (S 4 24 (L 13) (S 1 3 (S 4 2 (L 13) (S 3 97 (L 13) (L 13))) (S 4 2 (L 13) (S 1 4 (S 3 97 (L 13) (L 13)) (S 3 97 (L 13) (L 13))))))
private theorem ok_sub_170_29_9_154 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_153 sub_170_29_9_154 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_156 := splitOut cur_170_29_9_152 2 17
private def sub_170_29_9_157 : I2Cert := (S 4 24 (L 13) (S 1 3 (S 2 2 (L 13) (S 4 2 (L 13) (S 3 97 (S 0 13 (L 13) (S 4 1 (L 13) (L 13))) (L 13)))) (S 2 2 (L 13) (S 4 2 (L 13) (S 1 4 (S 3 97 (S 0 13 (L 13) (S 4 1 (L 13) (L 13))) (L 13)) (S 3 97 (S 0 13 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 4 1 (L 13) (L 13))) (L 13)))))))
private theorem ok_sub_170_29_9_157 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_156 sub_170_29_9_157 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_159 := splitOut cur_170_29_9_151 3 12691
private def cur_170_29_9_160 := splitIn cur_170_29_9_159 2 17
private def sub_170_29_9_161 : I2Cert := (S 4 24 (L 13) (S 1 3 (S 3 98 (S 4 2 (L 13) (S 0 13 (L 13) (S 4 1 (L 13) (L 13)))) (L 13)) (S 3 98 (S 4 2 (L 13) (S 1 4 (S 0 13 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95]) (S 4 1 (L 13) (L 13))) (S 0 13 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 4 1 (L 13) (L 13))))) (L 13))))
private theorem ok_sub_170_29_9_161 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_160 sub_170_29_9_161 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_163 := splitOut cur_170_29_9_159 2 17
private def sub_170_29_9_164 : I2Cert := (S 4 24 (L 13) (S 1 3 (S 2 2 (L 13) (S 3 98 (S 4 2 (L 13) (S 0 13 (L 13) (S 4 1 (L 13) (L 13)))) (L 13))) (S 2 2 (L 13) (S 3 98 (S 4 2 (L 13) (S 1 4 (S 0 13 (L 13) (S 4 1 (L 13) (L 13))) (S 0 13 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 4 1 (L 13) (L 13))))) (L 13)))))
private theorem ok_sub_170_29_9_164 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_163 sub_170_29_9_164 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_166 := splitOut cur_170_29_9_150 0 4505
private def sub_170_29_9_167 : I2Cert := (S 3 12691 (S 2 17 (S 4 24 (L 13) (L 13)) (S 4 24 (L 13) (S 1 3 (S 0 97 (S 2 2 (E [31,31,31,31,95,95,31,31,95,31,95,31,31,31,95]) (S 4 2 (E [31,31,31,31,95,95,31,31,95,31,95,31,31,31,95]) (S 3 97 (L 13) (L 13)))) (L 13)) (S 0 97 (S 2 2 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 1 4 (S 3 97 (L 13) (E [31,31,31,31,31,31,31,31,31,31,31,95,31,31,31,31,31,31,31,95])) (S 3 97 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]))))) (L 13))))) (S 2 17 (L 13) (L 13)))
private theorem ok_sub_170_29_9_167 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_166 sub_170_29_9_167 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_169 := splitOut cur_170_29_9_129 4 1329
private def cur_170_29_9_170 := splitIn cur_170_29_9_169 4 11
private def cur_170_29_9_171 := splitIn cur_170_29_9_170 1 341
private def cur_170_29_9_172 := splitIn cur_170_29_9_171 2 665
private def sub_170_29_9_173 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_173 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_172 sub_170_29_9_173 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_175 := splitOut cur_170_29_9_171 2 665
private def cur_170_29_9_176 := splitIn cur_170_29_9_175 0 4505
private def cur_170_29_9_177 := splitIn cur_170_29_9_176 3 12691
private def sub_170_29_9_178 : I2Cert := (S 2 17 (S 4 1 (S 3 97 (L 13) (L 13)) (S 3 97 (S 0 13 (L 13) (S 1 17 (S 2 1 (L 13) (L 9)) (S 2 1 (L 13) (L 9)))) (L 13))) (S 2 2 (L 13) (S 4 1 (S 3 97 (S 0 13 (L 13) (S 2 2 (L 13) (L 13))) (L 13)) (L 13))))
private theorem ok_sub_170_29_9_178 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_177 sub_170_29_9_178 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_180 := splitOut cur_170_29_9_176 3 12691
private def sub_170_29_9_181 : I2Cert := (S 2 17 (S 3 98 (S 4 1 (S 0 13 (L 13) (S 1 17 (S 2 1 (L 13) (L 9)) (S 2 1 (L 13) (L 9)))) (S 0 13 (L 13) (S 1 17 (S 2 1 (L 13) (L 9)) (S 2 1 (L 13) (L 9))))) (L 13)) (S 2 2 (L 13) (S 3 98 (S 4 1 (S 0 13 (L 13) (S 2 2 (L 13) (L 13))) (L 13)) (L 13))))
private theorem ok_sub_170_29_9_181 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_180 sub_170_29_9_181 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_183 := splitOut cur_170_29_9_175 0 4505
private def sub_170_29_9_184 : I2Cert := (S 3 12691 (S 2 17 (S 0 97 (S 4 1 (L 13) (S 3 97 (L 13) (L 13))) (L 13)) (S 0 97 (S 2 2 (E [63,31,31,95,95,95,31,31,95,31,95,31,31,31,95]) (S 4 1 (L 13) (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]))) (L 13))) (S 2 17 (L 13) (S 0 97 (S 2 2 (E [63,31,31,95,31,95,31,31,95,31,31,31,31,31,95]) (S 3 98 (S 4 1 (L 13) (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])) (L 13))) (L 13))))
private theorem ok_sub_170_29_9_184 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_183 sub_170_29_9_184 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_186 := splitOut cur_170_29_9_170 1 341
private def cur_170_29_9_187 := splitIn cur_170_29_9_186 2 665
private def sub_170_29_9_188 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_188 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_187 sub_170_29_9_188 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_190 := splitOut cur_170_29_9_186 2 665
private def cur_170_29_9_191 := splitIn cur_170_29_9_190 0 4505
private def cur_170_29_9_192 := splitIn cur_170_29_9_191 3 12691
private def cur_170_29_9_193 := splitIn cur_170_29_9_192 2 17
private def sub_170_29_9_194 : I2Cert := (S 1 3 (S 4 1 (S 3 97 (L 13) (L 13)) (S 3 97 (S 0 13 (L 13) (S 2 1 (L 13) (L 9))) (L 13))) (S 4 1 (S 1 4 (S 3 97 (L 13) (L 13)) (S 3 97 (L 13) (L 13))) (S 1 4 (S 3 97 (S 0 13 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95]) (S 2 1 (L 13) (L 9))) (L 13)) (S 3 97 (S 0 13 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 1 2 (S 2 1 (L 13) (L 9)) (S 2 1 (L 13) (L 9)))) (L 13)))))
private theorem ok_sub_170_29_9_194 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_193 sub_170_29_9_194 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_196 := splitOut cur_170_29_9_192 2 17
private def sub_170_29_9_197 : I2Cert := (S 1 3 (S 2 2 (L 13) (S 4 1 (S 3 97 (S 0 13 (L 13) (S 2 2 (L 13) (L 13))) (L 13)) (L 13))) (S 2 2 (L 13) (S 4 1 (S 1 4 (S 3 97 (S 0 13 (E [31,31,31,31,31,31,31,31,31,31,31,95,31,31,31,31,31,31,31,95]) (S 2 2 (L 13) (L 13))) (L 13)) (S 3 97 (S 0 13 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 1 2 (S 2 2 (L 13) (L 13)) (S 2 2 (L 13) (L 13)))) (L 13))) (L 13))))
private theorem ok_sub_170_29_9_197 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_196 sub_170_29_9_197 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_199 := splitOut cur_170_29_9_191 3 12691
private def cur_170_29_9_200 := splitIn cur_170_29_9_199 2 17
private def cur_170_29_9_201 := splitIn cur_170_29_9_200 1 3
private def sub_170_29_9_202 : I2Cert := (S 3 98 (S 4 1 (S 0 13 (L 13) (S 2 1 (L 13) (L 9))) (S 0 13 (L 13) (S 2 1 (L 13) (L 9)))) (L 13))
private theorem ok_sub_170_29_9_202 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_201 sub_170_29_9_202 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_204 := splitOut cur_170_29_9_200 1 3
private def sub_170_29_9_205 : I2Cert := (S 3 98 (S 4 1 (S 1 4 (S 0 13 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95]) (S 2 1 (L 13) (L 9))) (S 0 13 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 1 2 (S 2 1 (L 13) (L 9)) (S 2 1 (L 13) (L 9))))) (S 1 4 (S 0 13 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95]) (S 2 1 (L 13) (L 9))) (S 0 13 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 1 2 (S 2 1 (L 13) (L 9)) (S 2 1 (L 13) (L 9)))))) (L 13))
private theorem ok_sub_170_29_9_205 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_204 sub_170_29_9_205 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_207 := splitOut cur_170_29_9_199 2 17
private def sub_170_29_9_208 : I2Cert := (S 1 3 (S 2 2 (L 13) (S 3 98 (S 4 1 (S 0 13 (L 13) (S 2 2 (L 13) (L 13))) (L 13)) (L 13))) (S 2 2 (L 13) (S 3 98 (S 4 1 (S 1 4 (S 0 13 (L 13) (S 2 2 (L 13) (L 13))) (S 0 13 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 1 2 (S 2 2 (L 13) (L 13)) (S 2 2 (L 13) (L 13))))) (L 13)) (L 13))))
private theorem ok_sub_170_29_9_208 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_207 sub_170_29_9_208 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_210 := splitOut cur_170_29_9_190 0 4505
private def cur_170_29_9_211 := splitIn cur_170_29_9_210 3 12691
private def sub_170_29_9_212 : I2Cert := (S 2 17 (S 1 3 (S 0 97 (S 4 1 (L 13) (S 3 97 (L 13) (L 13))) (L 13)) (S 0 97 (S 4 1 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 1 4 (S 3 97 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95])) (S 3 97 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95])))) (L 13))) (S 1 3 (S 0 97 (S 2 2 (E [31,31,31,31,95,95,31,31,95,31,95,31,31,31,95]) (S 4 1 (L 13) (E [63,31,31,31,31,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]))) (L 13)) (S 0 97 (S 2 2 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 4 1 (E [63,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [63,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]))) (L 13))))
private theorem ok_sub_170_29_9_212 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_211 sub_170_29_9_212 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_214 := splitOut cur_170_29_9_210 3 12691
private def sub_170_29_9_215 : I2Cert := (S 2 17 (L 13) (S 1 3 (S 0 97 (S 2 2 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 3 98 (S 4 1 (L 13) (E [63,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])) (L 13))) (L 13)) (S 0 97 (S 2 2 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 3 98 (S 4 1 (E [63,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [63,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])) (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]))) (L 13))))
private theorem ok_sub_170_29_9_215 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_214 sub_170_29_9_215 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_217 := splitOut cur_170_29_9_169 4 11
private def cur_170_29_9_218 := splitIn cur_170_29_9_217 1 341
private def cur_170_29_9_219 := splitIn cur_170_29_9_218 2 665
private def sub_170_29_9_220 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_220 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_219 sub_170_29_9_220 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_222 := splitOut cur_170_29_9_218 2 665
private def cur_170_29_9_223 := splitIn cur_170_29_9_222 0 4505
private def cur_170_29_9_224 := splitIn cur_170_29_9_223 3 12691
private def sub_170_29_9_225 : I2Cert := (S 4 4 (L 13) (S 2 17 (S 3 97 (S 0 13 (S 4 2 (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]) (S 0 1 (L 13) (S 1 17 (S 2 1 (L 13) (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95])) (S 2 1 (E [31,31,31,31,95,95,31,31,95,31,95,31,31,31,95]) (E [31,31,31,31,31,95,95,95,31,95,31,31,31,31,31,31,31,31,31,95]))))) (S 4 2 (L 13) (S 1 17 (S 2 1 (L 13) (L 9)) (S 2 1 (L 13) (L 9))))) (S 0 13 (L 13) (S 4 2 (L 13) (L 13)))) (L 13)))
private theorem ok_sub_170_29_9_225 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_224 sub_170_29_9_225 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_227 := splitOut cur_170_29_9_223 3 12691
private def sub_170_29_9_228 : I2Cert := (S 4 4 (L 13) (S 2 17 (S 3 98 (S 0 13 (L 13) (S 4 2 (L 13) (S 1 17 (S 2 1 (L 13) (L 9)) (S 2 1 (L 13) (L 9))))) (L 13)) (L 13)))
private theorem ok_sub_170_29_9_228 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_227 sub_170_29_9_228 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_230 := splitOut cur_170_29_9_222 0 4505
private def sub_170_29_9_231 : I2Cert := (S 3 12691 (S 4 4 (L 13) (S 2 17 (S 0 97 (S 3 97 (S 4 2 (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]) (S 1 17 (S 2 1 (L 13) (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95])) (S 2 1 (E [31,31,31,31,95,95,31,31,95,31,95,31,31,31,95]) (E [31,31,31,31,31,95,95,95,31,95,31,31,31,31,31,31,31,31,31,95])))) (L 13)) (S 3 97 (L 13) (L 13))) (L 13))) (S 4 4 (L 13) (S 2 17 (S 0 97 (S 3 98 (S 4 2 (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 1 17 (S 2 1 (L 13) (E [63,31,31,31,95,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])) (S 2 1 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])))) (L 13)) (L 13)) (L 13))))
private theorem ok_sub_170_29_9_231 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_230 sub_170_29_9_231 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_233 := splitOut cur_170_29_9_217 1 341
private def cur_170_29_9_234 := splitIn cur_170_29_9_233 2 665
private def sub_170_29_9_235 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_235 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_234 sub_170_29_9_235 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_237 := splitOut cur_170_29_9_233 2 665
private def cur_170_29_9_238 := splitIn cur_170_29_9_237 0 4505
private def cur_170_29_9_239 := splitIn cur_170_29_9_238 3 12691
private def cur_170_29_9_240 := splitIn cur_170_29_9_239 4 4
private def sub_170_29_9_241 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_241 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_240 sub_170_29_9_241 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_243 := splitOut cur_170_29_9_239 4 4
private def cur_170_29_9_244 := splitIn cur_170_29_9_243 2 17
private def cur_170_29_9_245 := splitIn cur_170_29_9_244 1 3
private def sub_170_29_9_246 : I2Cert := (S 3 97 (S 0 13 (S 4 2 (E [63,31,31,31,95,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]) (S 0 1 (L 13) (S 2 1 (L 13) (E [31,31,31,31,31,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95])))) (S 4 2 (L 13) (S 2 1 (L 13) (L 9)))) (S 0 13 (L 13) (S 4 2 (L 13) (L 13))))
private theorem ok_sub_170_29_9_246 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_245 sub_170_29_9_246 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_248 := splitOut cur_170_29_9_244 1 3
private def cur_170_29_9_249 := splitIn cur_170_29_9_248 1 4
private def sub_170_29_9_250 : I2Cert := (S 3 97 (S 0 13 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (S 0 1 (L 13) (S 2 1 (E [31,31,31,31,31,31,31,31,31,31,31,95,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95])))) (S 4 2 (L 13) (S 2 1 (L 13) (L 9)))) (S 0 13 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,91]) (S 4 2 (L 13) (L 13))))
private theorem ok_sub_170_29_9_250 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_249 sub_170_29_9_250 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_252 := splitOut cur_170_29_9_248 1 4
private def cur_170_29_9_253 := splitIn cur_170_29_9_252 3 97
private def sub_170_29_9_254 : I2Cert := (S 0 13 (S 1 2 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (S 0 1 (L 13) (S 2 1 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,95])))) (S 4 2 (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 0 1 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]))))) (S 1 2 (S 4 2 (L 13) (S 2 1 (L 13) (L 9))) (S 4 2 (L 13) (S 2 1 (L 13) (L 9)))))
private theorem ok_sub_170_29_9_254 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_253 sub_170_29_9_254 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_256 := splitOut cur_170_29_9_252 3 97
private def sub_170_29_9_257 : I2Cert := (S 0 13 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,91]) (S 1 2 (S 4 2 (L 13) (L 13)) (S 4 2 (L 13) (L 13))))
private theorem ok_sub_170_29_9_257 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_256 sub_170_29_9_257 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_259 := splitOut cur_170_29_9_243 2 17
private def sub_170_29_9_260 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_260 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_259 sub_170_29_9_260 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_262 := splitOut cur_170_29_9_238 3 12691
private def sub_170_29_9_263 : I2Cert := (S 4 4 (L 13) (S 2 17 (S 1 3 (S 3 98 (S 0 13 (L 13) (S 4 2 (L 13) (S 2 1 (L 13) (L 9)))) (L 13)) (S 3 98 (S 1 4 (S 0 13 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,91]) (S 4 2 (L 13) (S 2 1 (L 13) (L 9)))) (S 0 13 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,91]) (S 1 2 (S 4 2 (L 13) (S 2 1 (L 13) (L 9))) (S 4 2 (L 13) (S 2 1 (L 13) (L 9)))))) (L 13))) (L 13)))
private theorem ok_sub_170_29_9_263 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_262 sub_170_29_9_263 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_265 := splitOut cur_170_29_9_237 0 4505
private def cur_170_29_9_266 := splitIn cur_170_29_9_265 3 12691
private def cur_170_29_9_267 := splitIn cur_170_29_9_266 4 4
private def sub_170_29_9_268 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_268 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_267 sub_170_29_9_268 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_270 := splitOut cur_170_29_9_266 4 4
private def cur_170_29_9_271 := splitIn cur_170_29_9_270 2 17
private def cur_170_29_9_272 := splitIn cur_170_29_9_271 1 3
private def sub_170_29_9_273 : I2Cert := (S 0 97 (S 3 97 (S 4 2 (E [31,31,31,31,31,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]) (S 2 1 (L 13) (E [31,31,31,31,31,95,95,95,31,95,31,31,31,31,95,31,31,31,31,95]))) (L 13)) (S 3 97 (L 13) (L 13)))
private theorem ok_sub_170_29_9_273 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_272 sub_170_29_9_273 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_275 := splitOut cur_170_29_9_271 1 3
private def sub_170_29_9_276 : I2Cert := (S 0 97 (S 1 4 (S 3 97 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (L 13) (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]))) (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,91])) (S 3 97 (S 1 2 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,95]))) (S 4 2 (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95])))) (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,91]))) (S 1 4 (S 3 97 (L 13) (L 13)) (S 3 97 (L 13) (L 13))))
private theorem ok_sub_170_29_9_276 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_275 sub_170_29_9_276 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_278 := splitOut cur_170_29_9_270 2 17
private def sub_170_29_9_279 : I2Cert := (L 13)
private theorem ok_sub_170_29_9_279 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_278 sub_170_29_9_279 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_9_281 := splitOut cur_170_29_9_265 3 12691
private def sub_170_29_9_282 : I2Cert := (S 4 4 (L 13) (S 2 17 (S 1 3 (S 0 97 (S 3 98 (S 4 2 (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (L 13) (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]))) (L 13)) (L 13)) (S 0 97 (S 3 98 (S 1 4 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (L 13) (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]))) (S 1 2 (S 4 2 (E [31,31,31,31,31,95,31,31,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,95,31,31,31,95,31,95,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,95]))) (S 4 2 (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95]) (E [31,31,31,31,31,95,31,95,31,95,31,31,31,31,31,31,31,31,31,95]))))) (E [31,31,31,31,31,95,31,31,95,31,31,31,31,31,95])) (L 13))) (L 13)))
private theorem ok_sub_170_29_9_282 : checkI2Cert booksS2 bp_170_29_9 [1, 2, 4, 8, 16] cur_170_29_9_281 sub_170_29_9_282 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_29_9 : I2Cert := (S 4 2690591 sub_170_29_9_3 (S 2 336271 sub_170_29_9_7 (S 0 66263137 (S 3 264706145 (S 0 6442 sub_170_29_9_13 (S 3 14666 sub_170_29_9_17 (S 4 1329 sub_170_29_9_21 (S 4 11 sub_170_29_9_25 (S 1 341 sub_170_29_9_29 sub_170_29_9_32))))) (S 0 6442 sub_170_29_9_36 (S 4 1329 (S 1 341 sub_170_29_9_41 (S 2 665 sub_170_29_9_45 sub_170_29_9_48)) (S 4 11 (S 1 341 sub_170_29_9_53 (S 2 665 sub_170_29_9_57 (S 3 12691 (S 2 17 sub_170_29_9_62 sub_170_29_9_65) sub_170_29_9_68))) (S 1 341 sub_170_29_9_72 (S 2 665 sub_170_29_9_76 (S 3 12691 sub_170_29_9_80 sub_170_29_9_83))))))) (S 3 264706145 (S 3 14666 sub_170_29_9_88 (S 4 1329 sub_170_29_9_92 (S 4 11 (S 1 341 sub_170_29_9_97 (S 2 665 sub_170_29_9_101 (S 0 4505 (S 2 17 sub_170_29_9_106 sub_170_29_9_109) sub_170_29_9_112))) (S 1 341 sub_170_29_9_116 (S 2 665 sub_170_29_9_120 (S 0 4505 sub_170_29_9_124 sub_170_29_9_127)))))) (S 4 1329 (S 1 341 (S 2 665 sub_170_29_9_133 (S 0 4505 (S 3 12691 sub_170_29_9_138 sub_170_29_9_141) sub_170_29_9_144)) (S 2 665 sub_170_29_9_148 (S 0 4505 (S 3 12691 (S 2 17 sub_170_29_9_154 sub_170_29_9_157) (S 2 17 sub_170_29_9_161 sub_170_29_9_164)) sub_170_29_9_167))) (S 4 11 (S 1 341 (S 2 665 sub_170_29_9_173 (S 0 4505 (S 3 12691 sub_170_29_9_178 sub_170_29_9_181) sub_170_29_9_184)) (S 2 665 sub_170_29_9_188 (S 0 4505 (S 3 12691 (S 2 17 sub_170_29_9_194 sub_170_29_9_197) (S 2 17 (S 1 3 sub_170_29_9_202 sub_170_29_9_205) sub_170_29_9_208)) (S 3 12691 sub_170_29_9_212 sub_170_29_9_215)))) (S 1 341 (S 2 665 sub_170_29_9_220 (S 0 4505 (S 3 12691 sub_170_29_9_225 sub_170_29_9_228) sub_170_29_9_231)) (S 2 665 sub_170_29_9_235 (S 0 4505 (S 3 12691 (S 4 4 sub_170_29_9_241 (S 2 17 (S 1 3 sub_170_29_9_246 (S 1 4 sub_170_29_9_250 (S 3 97 sub_170_29_9_254 sub_170_29_9_257))) sub_170_29_9_260)) sub_170_29_9_263) (S 3 12691 (S 4 4 sub_170_29_9_268 (S 2 17 (S 1 3 sub_170_29_9_273 sub_170_29_9_276) sub_170_29_9_279)) sub_170_29_9_282))))))))))
private theorem ok_170_29_9 : checkEntry [1, 2, 4, 8, 16] 29 9 c_170_29_9 = true := (checkI2Cert_S ok_sub_170_29_9_3 (checkI2Cert_S ok_sub_170_29_9_7 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_13 (checkI2Cert_S ok_sub_170_29_9_17 (checkI2Cert_S ok_sub_170_29_9_21 (checkI2Cert_S ok_sub_170_29_9_25 (checkI2Cert_S ok_sub_170_29_9_29 ok_sub_170_29_9_32))))) (checkI2Cert_S ok_sub_170_29_9_36 (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_41 (checkI2Cert_S ok_sub_170_29_9_45 ok_sub_170_29_9_48)) (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_53 (checkI2Cert_S ok_sub_170_29_9_57 (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_62 ok_sub_170_29_9_65) ok_sub_170_29_9_68))) (checkI2Cert_S ok_sub_170_29_9_72 (checkI2Cert_S ok_sub_170_29_9_76 (checkI2Cert_S ok_sub_170_29_9_80 ok_sub_170_29_9_83))))))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_88 (checkI2Cert_S ok_sub_170_29_9_92 (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_97 (checkI2Cert_S ok_sub_170_29_9_101 (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_106 ok_sub_170_29_9_109) ok_sub_170_29_9_112))) (checkI2Cert_S ok_sub_170_29_9_116 (checkI2Cert_S ok_sub_170_29_9_120 (checkI2Cert_S ok_sub_170_29_9_124 ok_sub_170_29_9_127)))))) (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_133 (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_138 ok_sub_170_29_9_141) ok_sub_170_29_9_144)) (checkI2Cert_S ok_sub_170_29_9_148 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_154 ok_sub_170_29_9_157) (checkI2Cert_S ok_sub_170_29_9_161 ok_sub_170_29_9_164)) ok_sub_170_29_9_167))) (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_173 (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_178 ok_sub_170_29_9_181) ok_sub_170_29_9_184)) (checkI2Cert_S ok_sub_170_29_9_188 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_194 ok_sub_170_29_9_197) (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_202 ok_sub_170_29_9_205) ok_sub_170_29_9_208)) (checkI2Cert_S ok_sub_170_29_9_212 ok_sub_170_29_9_215)))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_220 (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_225 ok_sub_170_29_9_228) ok_sub_170_29_9_231)) (checkI2Cert_S ok_sub_170_29_9_235 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_241 (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_246 (checkI2Cert_S ok_sub_170_29_9_250 (checkI2Cert_S ok_sub_170_29_9_254 ok_sub_170_29_9_257))) ok_sub_170_29_9_260)) ok_sub_170_29_9_263) (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_268 (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_9_273 ok_sub_170_29_9_276) ok_sub_170_29_9_279)) ok_sub_170_29_9_282))))))))))
private def c_170_29_12 : I2Cert := (S 4 2690591 (E [47,62,62,47]) (S 0 336271 (S 3 264706145 (S 2 264706145 (S 3 14666 (E [63,63,63,62]) (E [63,63,63,63,63,63,63,62])) (L 13)) (L 13)) (S 3 264706145 (S 2 264706145 (S 3 14666 (S 2 13130 (E [63,63,63,63,63]) (E [31,63,63,63,31,63,31,63,31,63])) (S 2 13130 (L 13) (L 13))) (S 3 14666 (L 13) (L 13))) (S 2 264706145 (S 2 13130 (L 13) (L 13)) (L 13)))))
private theorem ok_170_29_12 : checkEntry [1, 2, 4, 8, 16] 29 12 c_170_29_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_29_13 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 29) (slotsMaskOf [1, 2, 4, 8, 16] 13)
private def cur_170_29_13_0 := partCur [1, 2, 4, 8, 16] 29 13
private def cur_170_29_13_2 := splitIn cur_170_29_13_0 4 2690591
private def sub_170_29_13_3 : I2Cert := (S 0 66263137 (S 3 264706145 (S 2 264706145 (S 0 4904 (E [77,93,93,77]) (L 13)) (L 13)) (L 13)) (S 0 15 (L 13) (L 13)))
private theorem ok_sub_170_29_13_3 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_2 sub_170_29_13_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_5 := splitOut cur_170_29_13_0 4 2690591
private def cur_170_29_13_6 := splitIn cur_170_29_13_5 0 66263137
private def cur_170_29_13_7 := splitIn cur_170_29_13_6 3 264706145
private def cur_170_29_13_8 := splitIn cur_170_29_13_7 2 264706145
private def sub_170_29_13_9 : I2Cert := (S 0 6442 (S 3 14666 (S 2 13130 (S 0 56 (S 4 1329 (L 13) (S 3 104 (L 5) (L 13))) (E [95,31,95,95,95,95,95,95,31,95])) (S 0 56 (S 4 1329 (L 13) (S 3 104 (L 13) (L 13))) (E [31,95,31,95,95,95,31,31,31,31,95,95,31,31,95]))) (S 2 13130 (L 13) (L 13))) (S 3 14666 (S 2 13130 (E [95,95,95,95,95,95,95,95,95,95]) (S 4 1329 (E [31,95,95,95,95,95,95,95,95,31,95,95,31,95,95]) (E [31,95,95,95,95,95,95,95,95,31,95,95,31,95,95]))) (S 2 13130 (E [95,95,95,95,95,95,95,95,95,95,95,95,95,95,95]) (E [95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95]))))
private theorem ok_sub_170_29_13_9 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_8 sub_170_29_13_9 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_11 := splitOut cur_170_29_13_7 2 264706145
private def sub_170_29_13_12 : I2Cert := (S 0 6442 (S 3 14666 (S 0 56 (S 4 1329 (L 13) (S 3 104 (L 13) (L 13))) (L 13)) (S 0 56 (S 4 1329 (L 13) (S 0 4 (L 13) (L 13))) (L 13))) (S 3 14666 (S 4 1329 (L 13) (S 3 104 (L 13) (L 13))) (L 13)))
private theorem ok_sub_170_29_13_12 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_11 sub_170_29_13_12 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_14 := splitOut cur_170_29_13_6 3 264706145
private def cur_170_29_13_15 := splitIn cur_170_29_13_14 2 264706145
private def sub_170_29_13_16 : I2Cert := (S 0 6442 (S 2 13130 (S 0 56 (S 4 1329 (L 13) (S 2 104 (L 13) (L 13))) (L 13)) (S 0 56 (S 4 1329 (L 13) (S 0 4 (L 13) (L 13))) (L 13))) (S 2 13130 (L 13) (E [95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95])))
private theorem ok_sub_170_29_13_16 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_15 sub_170_29_13_16 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_18 := splitOut cur_170_29_13_14 2 264706145
private def sub_170_29_13_19 : I2Cert := (S 0 6442 (S 0 56 (S 4 1329 (L 13) (S 0 4 (L 13) (L 13))) (L 13)) (S 4 1329 (L 13) (S 4 11 (L 13) (S 1 341 (S 3 12691 (S 2 14611 (E [95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95]) (L 13)) (L 13)) (S 3 12691 (S 2 14611 (E [95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95,95]) (L 13)) (L 13))))))
private theorem ok_sub_170_29_13_19 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_18 sub_170_29_13_19 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_21 := splitOut cur_170_29_13_5 0 66263137
private def cur_170_29_13_22 := splitIn cur_170_29_13_21 3 264706145
private def sub_170_29_13_23 : I2Cert := (S 2 264706145 (S 3 14666 (S 2 13130 (S 4 1329 (L 13) (S 3 104 (L 5) (L 13))) (S 4 1329 (L 13) (S 3 104 (L 13) (L 13)))) (S 2 13130 (L 13) (L 13))) (S 3 14666 (S 4 1329 (L 13) (S 3 104 (L 13) (L 13))) (S 4 1329 (L 13) (S 4 11 (L 13) (S 1 341 (S 0 4505 (S 2 14611 (L 13) (L 13)) (L 13)) (S 0 4505 (S 2 14611 (L 13) (L 13)) (L 13)))))))
private theorem ok_sub_170_29_13_23 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_22 sub_170_29_13_23 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_25 := splitOut cur_170_29_13_21 3 264706145
private def cur_170_29_13_26 := splitIn cur_170_29_13_25 2 264706145
private def sub_170_29_13_27 : I2Cert := (S 2 13130 (L 13) (S 4 1329 (L 13) (S 4 11 (L 13) (S 1 341 (S 0 4505 (S 3 12691 (S 4 4 (L 13) (S 3 97 (L 13) (L 13))) (L 13)) (L 13)) (S 0 4505 (S 3 12691 (S 4 4 (L 13) (S 1 3 (S 3 97 (L 13) (L 13)) (S 1 4 (S 3 97 (L 13) (L 13)) (S 3 97 (L 13) (L 13))))) (L 13)) (L 13))))))
private theorem ok_sub_170_29_13_27 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_26 sub_170_29_13_27 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_29 := splitOut cur_170_29_13_25 2 264706145
private def cur_170_29_13_30 := splitIn cur_170_29_13_29 4 1329
private def sub_170_29_13_31 : I2Cert := (L 13)
private theorem ok_sub_170_29_13_31 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_30 sub_170_29_13_31 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_33 := splitOut cur_170_29_13_29 4 1329
private def cur_170_29_13_34 := splitIn cur_170_29_13_33 4 11
private def sub_170_29_13_35 : I2Cert := (L 13)
private theorem ok_sub_170_29_13_35 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_34 sub_170_29_13_35 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_37 := splitOut cur_170_29_13_33 4 11
private def cur_170_29_13_38 := splitIn cur_170_29_13_37 1 341
private def cur_170_29_13_39 := splitIn cur_170_29_13_38 0 4505
private def cur_170_29_13_40 := splitIn cur_170_29_13_39 3 12691
private def sub_170_29_13_41 : I2Cert := (S 2 14611 (S 4 4 (L 13) (L 13)) (S 4 4 (L 13) (S 2 84 (S 3 97 (L 13) (L 13)) (S 3 97 (L 13) (L 13)))))
private theorem ok_sub_170_29_13_41 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_40 sub_170_29_13_41 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_43 := splitOut cur_170_29_13_39 3 12691
private def sub_170_29_13_44 : I2Cert := (S 2 14611 (S 4 4 (L 13) (S 2 97 (S 3 98 (S 0 13 (E [95,95,31,95,95,95,31,95,95,95,31,95,95,95,95,95,95,95,31,95]) (S 4 2 (L 13) (L 13))) (L 13)) (L 13))) (S 4 4 (L 13) (S 3 98 (S 2 84 (S 0 13 (E [95,31,31,95,95,31,31,95,95,95,31,95,95,31,95,95,95,31,31,95]) (S 4 2 (L 13) (L 13))) (L 13)) (L 13))))
private theorem ok_sub_170_29_13_44 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_43 sub_170_29_13_44 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_46 := splitOut cur_170_29_13_38 0 4505
private def sub_170_29_13_47 : I2Cert := (S 3 12691 (S 2 14611 (L 13) (S 4 4 (L 13) (L 13))) (S 2 14611 (L 13) (L 13)))
private theorem ok_sub_170_29_13_47 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_46 sub_170_29_13_47 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_49 := splitOut cur_170_29_13_37 1 341
private def cur_170_29_13_50 := splitIn cur_170_29_13_49 0 4505
private def cur_170_29_13_51 := splitIn cur_170_29_13_50 3 12691
private def sub_170_29_13_52 : I2Cert := (S 2 14611 (S 4 4 (L 13) (L 13)) (S 4 4 (L 13) (S 1 3 (S 2 84 (S 3 97 (L 13) (L 13)) (S 3 97 (L 13) (L 13))) (S 2 84 (S 1 4 (S 3 97 (L 13) (L 13)) (S 3 97 (L 13) (L 13))) (S 1 4 (S 3 97 (L 13) (L 13)) (S 3 97 (L 13) (L 13)))))))
private theorem ok_sub_170_29_13_52 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_51 sub_170_29_13_52 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_54 := splitOut cur_170_29_13_50 3 12691
private def cur_170_29_13_55 := splitIn cur_170_29_13_54 2 14611
private def sub_170_29_13_56 : I2Cert := (S 4 4 (L 13) (S 1 3 (S 2 97 (S 3 98 (S 0 13 (E [95,95,31,95,95,95,31,95,95,95,31,95,95,95,95,95,95,95,31,95]) (S 4 2 (L 13) (L 13))) (L 13)) (L 13)) (S 2 97 (S 3 98 (S 1 4 (S 0 13 (E [29,31,31,31,31,31,95,31,31,31,31,31,95,31,31,31,31,31,95,31,31,31,31,31,95]) (S 4 2 (L 13) (L 13))) (S 0 13 (E [95,31,31,95,31,31,31,95,31,95,31,95,31,31,95,95,31,31,31,95]) (S 1 2 (S 4 2 (L 13) (L 13)) (S 4 2 (L 13) (L 13))))) (L 13)) (L 13))))
private theorem ok_sub_170_29_13_56 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_55 sub_170_29_13_56 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_58 := splitOut cur_170_29_13_54 2 14611
private def sub_170_29_13_59 : I2Cert := (S 4 4 (L 13) (S 1 3 (S 3 98 (S 2 84 (S 0 13 (E [95,31,31,95,95,31,31,95,95,95,31,95,95,31,95,95,95,31,31,95]) (S 4 2 (L 13) (L 13))) (L 13)) (L 13)) (S 3 98 (S 2 84 (S 1 4 (S 0 13 (E [63,31,31,31,31,31,95,31,31,31,31,31,95,31,31,31,31,31,95,31,31,31,31,31,95]) (S 4 2 (L 13) (L 13))) (S 0 13 (E [63,31,31,95,31,31,31,95,31,95,31,95,31,31,95,95,31,31,31,95]) (S 1 2 (S 4 2 (L 13) (L 13)) (S 4 2 (L 13) (L 13))))) (L 13)) (L 13))))
private theorem ok_sub_170_29_13_59 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_58 sub_170_29_13_59 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_13_61 := splitOut cur_170_29_13_49 0 4505
private def sub_170_29_13_62 : I2Cert := (S 3 12691 (S 2 14611 (L 13) (S 4 4 (L 13) (L 13))) (S 2 14611 (L 13) (L 13)))
private theorem ok_sub_170_29_13_62 : checkI2Cert booksS2 bp_170_29_13 [1, 2, 4, 8, 16] cur_170_29_13_61 sub_170_29_13_62 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_29_13 : I2Cert := (S 4 2690591 sub_170_29_13_3 (S 0 66263137 (S 3 264706145 (S 2 264706145 sub_170_29_13_9 sub_170_29_13_12) (S 2 264706145 sub_170_29_13_16 sub_170_29_13_19)) (S 3 264706145 sub_170_29_13_23 (S 2 264706145 sub_170_29_13_27 (S 4 1329 sub_170_29_13_31 (S 4 11 sub_170_29_13_35 (S 1 341 (S 0 4505 (S 3 12691 sub_170_29_13_41 sub_170_29_13_44) sub_170_29_13_47) (S 0 4505 (S 3 12691 sub_170_29_13_52 (S 2 14611 sub_170_29_13_56 sub_170_29_13_59)) sub_170_29_13_62))))))))
private theorem ok_170_29_13 : checkEntry [1, 2, 4, 8, 16] 29 13 c_170_29_13 = true := (checkI2Cert_S ok_sub_170_29_13_3 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_13_9 ok_sub_170_29_13_12) (checkI2Cert_S ok_sub_170_29_13_16 ok_sub_170_29_13_19)) (checkI2Cert_S ok_sub_170_29_13_23 (checkI2Cert_S ok_sub_170_29_13_27 (checkI2Cert_S ok_sub_170_29_13_31 (checkI2Cert_S ok_sub_170_29_13_35 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_13_41 ok_sub_170_29_13_44) ok_sub_170_29_13_47) (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_13_52 (checkI2Cert_S ok_sub_170_29_13_56 ok_sub_170_29_13_59)) ok_sub_170_29_13_62))))))))
private def c_170_29_16 : I2Cert := (L 29)
private theorem ok_170_29_16 : checkEntry [1, 2, 4, 8, 16] 29 16 c_170_29_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_29_17 : I2Cert := (S 4 17591767073024 (S 3 336271 (S 2 336271 (L 21) (L 21)) (S 2 336271 (S 0 66263137 (L 25) (L 25)) (S 0 66263137 (S 4 4190224 (L 29) (S 0 6442 (L 29) (L 29))) (L 29)))) (S 3 336271 (L 21) (L 29)))
private theorem ok_170_29_17 : checkEntry [1, 2, 4, 8, 16] 29 17 c_170_29_17 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_29_20 : I2Cert := (S 4 17591767073024 (L 29) (L 29))
private theorem ok_170_29_20 : checkEntry [1, 2, 4, 8, 16] 29 20 c_170_29_20 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_29_21 : I2Cert := (S 4 17591767073024 (S 3 336271 (S 0 66263137 (L 21) (L 21)) (S 0 66263137 (S 2 264706145 (S 4 4190224 (S 0 6442 (L 29) (E [95,95,95,95,95,95,95,95,95,95])) (S 0 6442 (L 29) (L 29))) (L 29)) (S 2 264706145 (L 29) (L 29)))) (S 3 336271 (L 21) (L 29)))
private theorem ok_170_29_21 : checkEntry [1, 2, 4, 8, 16] 29 21 c_170_29_21 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_29_24 : I2Cert := (S 4 17591767073024 (S 0 336271 (E [63,63,63,63]) (S 2 336271 (E [63,63,63,63]) (S 3 264706145 (E [63,63,63,63,63]) (L 29)))) (S 0 336271 (L 28) (L 29)))
private theorem ok_170_29_24 : checkEntry [1, 2, 4, 8, 16] 29 24 c_170_29_24 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_29_25 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 29) (slotsMaskOf [1, 2, 4, 8, 16] 25)
private def cur_170_29_25_0 := partCur [1, 2, 4, 8, 16] 29 25
private def cur_170_29_25_2 := splitIn cur_170_29_25_0 4 17591767073024
private def sub_170_29_25_3 : I2Cert := (S 2 336271 (S 0 66263137 (S 3 264706145 (S 4 4190224 (S 0 6442 (E [63,63,63,63]) (S 2 275 (E [59,59,63,63]) (S 3 14666 (E [63,63,63,63]) (E [63,63,63,63,63,63,63,63])))) (S 0 6442 (L 25) (L 25))) (S 4 4190224 (L 25) (S 0 6442 (L 25) (L 25)))) (S 3 264706145 (L 25) (L 25))) (S 0 66263137 (S 3 264706145 (S 4 4190224 (S 0 6442 (S 3 14666 (E [63,63,63,63,63]) (L 29)) (S 3 14666 (E [63,63,63,63,63,63,63,63,63,63]) (E [63,31,31,63,63,63,31,63,31,31,31,63,63,63,63]))) (S 0 6442 (S 3 14666 (L 29) (L 29)) (S 3 14666 (L 29) (L 29)))) (S 4 4190224 (S 0 6442 (L 29) (L 29)) (S 0 6442 (L 29) (L 29)))) (S 3 264706145 (S 4 4190224 (S 3 14666 (L 29) (L 29)) (S 3 14666 (L 29) (L 29))) (L 29))))
private theorem ok_sub_170_29_25_3 : checkI2Cert booksS2 bp_170_29_25 [1, 2, 4, 8, 16] cur_170_29_25_2 sub_170_29_25_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_25_5 := splitOut cur_170_29_25_0 4 17591767073024
private def sub_170_29_25_6 : I2Cert := (S 2 336271 (S 0 66263137 (L 25) (S 3 264706145 (L 25) (S 2 275 (L 25) (S 1 341 (S 2 9 (L 25) (S 4 1622983 (L 25) (L 25))) (S 2 9 (L 25) (S 4 1622983 (L 25) (L 25))))))) (S 0 66263137 (S 3 264706145 (L 29) (L 29)) (L 29)))
private theorem ok_sub_170_29_25_6 : checkI2Cert booksS2 bp_170_29_25 [1, 2, 4, 8, 16] cur_170_29_25_5 sub_170_29_25_6 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_29_25 : I2Cert := (S 4 17591767073024 sub_170_29_25_3 sub_170_29_25_6)
private theorem ok_170_29_25 : checkEntry [1, 2, 4, 8, 16] 29 25 c_170_29_25 = true := (checkI2Cert_S ok_sub_170_29_25_3 ok_sub_170_29_25_6)
private def c_170_29_28 : I2Cert := (S 4 17591767073024 (S 0 336271 (L 29) (S 3 264706145 (S 2 264706145 (S 4 4190224 (S 3 14666 (E [63,63,63,63,63]) (E [63,63,63,63,63,63,63,63,63,63])) (S 3 14666 (E [63,63,63,63,63]) (E [63,63,63,63,63,63,63,63,63,63]))) (L 29)) (L 29))) (L 29))
private theorem ok_170_29_28 : checkEntry [1, 2, 4, 8, 16] 29 28 c_170_29_28 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_29_29 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 29) (slotsMaskOf [1, 2, 4, 8, 16] 29)
private def cur_170_29_29_0 := partCur [1, 2, 4, 8, 16] 29 29
private def cur_170_29_29_2 := splitIn cur_170_29_29_0 4 17591767073024
private def cur_170_29_29_3 := splitIn cur_170_29_29_2 0 66263137
private def cur_170_29_29_4 := splitIn cur_170_29_29_3 3 264706145
private def sub_170_29_29_5 : I2Cert := (S 2 264706145 (S 4 4190224 (S 0 6442 (S 3 14666 (E [63,63,63,63,63]) (S 2 13130 (L 29) (L 29))) (S 3 14666 (S 2 13130 (E [63,63,63,63,63]) (E [31,63,63,63,63,63,31,63,31,63])) (E [63,63,63,63,63,63,63,63,63,63]))) (S 0 6442 (S 3 14666 (S 2 13130 (L 29) (L 29)) (L 29)) (S 3 14666 (L 29) (L 29)))) (S 4 4190224 (S 0 6442 (L 29) (S 3 14666 (L 29) (L 29))) (S 0 6442 (S 3 14666 (L 29) (L 29)) (L 29))))
private theorem ok_sub_170_29_29_5 : checkI2Cert booksS2 bp_170_29_29 [1, 2, 4, 8, 16] cur_170_29_29_4 sub_170_29_29_5 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_29_7 := splitOut cur_170_29_29_3 3 264706145
private def sub_170_29_29_8 : I2Cert := (S 2 264706145 (S 4 4190224 (S 0 6442 (L 29) (S 2 13130 (L 29) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63]))) (S 0 6442 (S 2 13130 (L 29) (L 29)) (L 29))) (S 4 4190224 (L 29) (S 0 6442 (L 29) (L 29))))
private theorem ok_sub_170_29_29_8 : checkI2Cert booksS2 bp_170_29_29 [1, 2, 4, 8, 16] cur_170_29_29_7 sub_170_29_29_8 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_29_10 := splitOut cur_170_29_29_2 0 66263137
private def sub_170_29_29_11 : I2Cert := (S 3 264706145 (S 2 264706145 (S 4 4190224 (S 3 14666 (L 29) (S 2 13130 (L 29) (L 29))) (S 3 14666 (S 2 13130 (L 29) (L 29)) (L 29))) (S 4 4190224 (L 29) (S 3 14666 (L 29) (L 29)))) (S 2 264706145 (S 4 4190224 (L 29) (S 2 13130 (L 29) (L 29))) (L 29)))
private theorem ok_sub_170_29_29_11 : checkI2Cert booksS2 bp_170_29_29 [1, 2, 4, 8, 16] cur_170_29_29_10 sub_170_29_29_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_29_29_13 := splitOut cur_170_29_29_0 4 17591767073024
private def sub_170_29_29_14 : I2Cert := (S 0 66263137 (S 3 264706145 (S 2 264706145 (L 29) (L 29)) (S 2 264706145 (L 29) (S 0 6442 (L 29) (S 1 341 (S 4 1622983 (L 29) (L 29)) (S 4 1622983 (L 29) (L 29)))))) (S 3 264706145 (S 2 264706145 (L 29) (L 29)) (S 2 264706145 (S 2 13130 (L 29) (L 29)) (S 1 341 (S 4 1622983 (L 29) (L 29)) (S 4 1622983 (L 29) (L 29))))))
private theorem ok_sub_170_29_29_14 : checkI2Cert booksS2 bp_170_29_29 [1, 2, 4, 8, 16] cur_170_29_29_13 sub_170_29_29_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_29_29 : I2Cert := (S 4 17591767073024 (S 0 66263137 (S 3 264706145 sub_170_29_29_5 sub_170_29_29_8) sub_170_29_29_11) sub_170_29_29_14)
private theorem ok_170_29_29 : checkEntry [1, 2, 4, 8, 16] 29 29 c_170_29_29 = true := (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_29_29_5 ok_sub_170_29_29_8) ok_sub_170_29_29_11) ok_sub_170_29_29_14)
private def c_170_30_0 : I2Cert := (L 14)
private theorem ok_170_30_0 : checkEntry [1, 2, 4, 8, 16] 30 0 c_170_30_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_2 : I2Cert := (L 46)
private theorem ok_170_30_2 : checkEntry [1, 2, 4, 8, 16] 30 2 c_170_30_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_4 : I2Cert := (L 46)
private theorem ok_170_30_4 : checkEntry [1, 2, 4, 8, 16] 30 4 c_170_30_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_6 : I2Cert := (L 46)
private theorem ok_170_30_6 : checkEntry [1, 2, 4, 8, 16] 30 6 c_170_30_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_8 : I2Cert := (L 14)
private theorem ok_170_30_8 : checkEntry [1, 2, 4, 8, 16] 30 8 c_170_30_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_10 : I2Cert := (L 14)
private theorem ok_170_30_10 : checkEntry [1, 2, 4, 8, 16] 30 10 c_170_30_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_12 : I2Cert := (S 4 2690591 (S 1 336271 (S 3 264706145 (S 2 264706145 (L 14) (L 14)) (L 14)) (S 3 264706145 (S 2 264706145 (L 14) (L 14)) (L 14))) (S 1 336271 (S 3 264706145 (S 2 264706145 (E [94,95,95,94]) (L 14)) (L 14)) (S 3 264706145 (S 2 264706145 (E [94,95,95,95,94]) (L 14)) (L 14))))
private theorem ok_170_30_12 : checkEntry [1, 2, 4, 8, 16] 30 12 c_170_30_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_14 : I2Cert := (S 4 2690591 (S 3 264706145 (S 1 130488417 (S 2 264706145 (L 14) (L 14)) (S 2 264706145 (L 14) (L 14))) (L 14)) (S 3 264706145 (S 1 130488417 (S 2 264706145 (E [62,63,63,63,62]) (L 14)) (S 2 264706145 (E [31,31,31,31,31,63,31,63,31,62]) (L 14))) (L 14)))
private theorem ok_170_30_14 : checkEntry [1, 2, 4, 8, 16] 30 14 c_170_30_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_16 : I2Cert := (L 30)
private theorem ok_170_30_16 : checkEntry [1, 2, 4, 8, 16] 30 16 c_170_30_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_18 : I2Cert := (L 30)
private theorem ok_170_30_18 : checkEntry [1, 2, 4, 8, 16] 30 18 c_170_30_18 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_20 : I2Cert := (L 30)
private theorem ok_170_30_20 : checkEntry [1, 2, 4, 8, 16] 30 20 c_170_30_20 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_22 : I2Cert := (L 30)
private theorem ok_170_30_22 : checkEntry [1, 2, 4, 8, 16] 30 22 c_170_30_22 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_24 : I2Cert := (L 30)
private theorem ok_170_30_24 : checkEntry [1, 2, 4, 8, 16] 30 24 c_170_30_24 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_26 : I2Cert := (L 30)
private theorem ok_170_30_26 : checkEntry [1, 2, 4, 8, 16] 30 26 c_170_30_26 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_28 : I2Cert := (S 4 17591767073024 (L 30) (L 30))
private theorem ok_170_30_28 : checkEntry [1, 2, 4, 8, 16] 30 28 c_170_30_28 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_30_30 : I2Cert := (S 4 17591767073024 (L 30) (L 30))
private theorem ok_170_30_30 : checkEntry [1, 2, 4, 8, 16] 30 30 c_170_30_30 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_31_0 : I2Cert := (S 4 2690591 (L 15) (E [63,63,63,63,95]))
private theorem ok_170_31_0 : checkEntry [1, 2, 4, 8, 16] 31 0 c_170_31_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_31_1 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 1)
private def cur_170_31_1_0 := partCur [1, 2, 4, 8, 16] 31 1
private def cur_170_31_1_2 := splitIn cur_170_31_1_0 4 2690591
private def sub_170_31_1_3 : I2Cert := (S 3 336271 (S 1 336271 (S 2 336271 (L 7) (S 0 66263137 (L 7) (L 7))) (S 2 336271 (L 7) (S 0 66263137 (L 7) (L 7)))) (S 1 336271 (S 2 336271 (S 0 66263137 (L 15) (L 15)) (S 0 66263137 (E [63,63,63,63,79]) (L 15))) (S 2 336271 (S 0 66263137 (L 15) (L 15)) (S 0 66263137 (E [63,63,63,63,79]) (L 15)))))
private theorem ok_sub_170_31_1_3 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_2 sub_170_31_1_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_1_5 := splitOut cur_170_31_1_0 4 2690591
private def cur_170_31_1_6 := splitIn cur_170_31_1_5 3 336271
private def sub_170_31_1_7 : I2Cert := (S 1 336271 (S 2 336271 (S 0 66263137 (L 15) (L 7)) (S 0 66263137 (S 0 6442 (L 15) (L 15)) (L 7))) (S 2 336271 (S 0 66263137 (L 15) (L 7)) (S 0 66263137 (S 0 6442 (L 15) (L 15)) (L 7))))
private theorem ok_sub_170_31_1_7 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_6 sub_170_31_1_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_1_9 := splitOut cur_170_31_1_5 3 336271
private def cur_170_31_1_10 := splitIn cur_170_31_1_9 1 336271
private def cur_170_31_1_11 := splitIn cur_170_31_1_10 2 336271
private def sub_170_31_1_12 : I2Cert := (S 0 66263137 (S 0 6442 (L 15) (L 15)) (L 15))
private theorem ok_sub_170_31_1_12 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_11 sub_170_31_1_12 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_1_14 := splitOut cur_170_31_1_10 2 336271
private def cur_170_31_1_15 := splitIn cur_170_31_1_14 0 66263137
private def sub_170_31_1_16 : I2Cert := (S 0 6442 (S 1 275 (L 13) (S 0 56 (S 4 1329 (S 0 4 (L 15) (L 15)) (S 0 4 (L 15) (L 15))) (E [63,31,63,63,63,63,63,63,31,95]))) (S 1 275 (L 13) (S 4 1329 (L 15) (S 4 11 (L 15) (S 3 665 (L 15) (S 2 665 (L 13) (S 1 9 (L 13) (S 1 2 (E [31,31,31,63,31,63,31,63,31,61]) (S 4 4 (E [31,31,31,31,63,31,31,63,31,31,63,31,31,31,63]) (S 3 17 (L 13) (E [31,31,31,31,63,63,31,63,63,31,63,31,31,31,63])))))))))))
private theorem ok_sub_170_31_1_16 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_15 sub_170_31_1_16 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_1_18 := splitOut cur_170_31_1_14 0 66263137
private def cur_170_31_1_19 := splitIn cur_170_31_1_18 1 275
private def sub_170_31_1_20 : I2Cert := (L 13)
private theorem ok_sub_170_31_1_20 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_19 sub_170_31_1_20 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_1_22 := splitOut cur_170_31_1_18 1 275
private def cur_170_31_1_23 := splitIn cur_170_31_1_22 4 1329
private def sub_170_31_1_24 : I2Cert := (S 3 665 (L 15) (S 2 665 (L 13) (S 1 9 (L 13) (S 0 4505 (S 1 2 (L 13) (S 3 17 (L 13) (S 2 17 (L 13) (L 13)))) (L 13)))))
private theorem ok_sub_170_31_1_24 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_23 sub_170_31_1_24 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_1_26 := splitOut cur_170_31_1_22 4 1329
private def sub_170_31_1_27 : I2Cert := (S 4 11 (S 3 665 (L 15) (S 2 665 (L 13) (S 1 9 (L 13) (S 0 4505 (S 1 2 (L 13) (S 3 17 (L 13) (S 2 17 (L 13) (S 2 2 (L 13) (L 13))))) (L 13))))) (S 3 665 (L 15) (S 2 665 (L 13) (S 1 9 (L 13) (S 0 4505 (S 1 2 (L 13) (S 4 4 (L 13) (S 3 17 (S 2 17 (L 13) (L 13)) (L 13)))) (S 1 2 (L 13) (S 4 4 (L 13) (S 3 17 (L 13) (L 13)))))))))
private theorem ok_sub_170_31_1_27 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_26 sub_170_31_1_27 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_1_29 := splitOut cur_170_31_1_9 1 336271
private def cur_170_31_1_30 := splitIn cur_170_31_1_29 2 336271
private def sub_170_31_1_31 : I2Cert := (S 0 66263137 (S 0 6442 (L 15) (L 15)) (L 15))
private theorem ok_sub_170_31_1_31 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_30 sub_170_31_1_31 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_1_33 := splitOut cur_170_31_1_29 2 336271
private def cur_170_31_1_34 := splitIn cur_170_31_1_33 0 66263137
private def sub_170_31_1_35 : I2Cert := (S 0 6442 (S 0 56 (S 4 1329 (S 0 4 (L 15) (L 15)) (S 0 4 (L 15) (L 15))) (E [63,31,63,63,63,63,63,63,31,95])) (S 4 1329 (L 15) (S 4 11 (L 15) (S 3 665 (L 15) (S 1 665 (S 2 665 (L 15) (S 4 4 (E [31,31,31,31,63,31,31,63,31,31,63,31,31,31,63]) (S 3 17 (L 15) (E [31,31,31,31,63,63,31,63,63,31,63,31,31,31,63])))) (S 2 665 (L 15) (S 4 4 (E [31,31,31,31,63,31,31,63,31,31,63,31,31,31,31]) (S 3 17 (L 15) (E [31,31,31,31,63,63,31,63,63,31,63,31,31,31,95])))))))))
private theorem ok_sub_170_31_1_35 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_34 sub_170_31_1_35 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_1_37 := splitOut cur_170_31_1_33 0 66263137
private def cur_170_31_1_38 := splitIn cur_170_31_1_37 4 1329
private def sub_170_31_1_39 : I2Cert := (S 3 665 (L 15) (S 1 665 (S 2 665 (L 15) (S 0 4505 (S 3 17 (L 15) (S 2 17 (L 15) (L 15))) (L 15))) (S 2 665 (L 15) (S 0 4505 (S 3 17 (L 15) (S 1 17 (S 2 17 (L 15) (L 15)) (S 2 17 (L 15) (L 15)))) (L 15)))))
private theorem ok_sub_170_31_1_39 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_38 sub_170_31_1_39 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_1_41 := splitOut cur_170_31_1_37 4 1329
private def cur_170_31_1_42 := splitIn cur_170_31_1_41 4 11
private def sub_170_31_1_43 : I2Cert := (S 3 665 (L 15) (S 1 665 (S 2 665 (L 15) (S 0 4505 (S 3 17 (L 15) (S 2 17 (L 15) (S 1 3 (S 2 2 (L 13) (L 15)) (S 2 2 (L 15) (L 15))))) (L 15))) (S 2 665 (L 15) (S 0 4505 (S 3 17 (L 15) (S 1 17 (S 2 17 (L 15) (S 2 2 (L 15) (L 15))) (S 2 17 (L 15) (S 1 2 (S 2 2 (L 15) (L 15)) (L 15))))) (L 15)))))
private theorem ok_sub_170_31_1_43 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_42 sub_170_31_1_43 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_1_45 := splitOut cur_170_31_1_41 4 11
private def sub_170_31_1_46 : I2Cert := (S 3 665 (L 15) (S 1 665 (S 2 665 (L 15) (S 0 4505 (S 4 4 (L 15) (S 3 17 (S 2 17 (L 15) (L 15)) (L 15))) (S 4 4 (L 15) (S 3 17 (L 15) (L 15))))) (S 2 665 (L 15) (S 0 4505 (S 4 4 (L 15) (S 3 17 (S 1 17 (S 2 17 (L 15) (L 15)) (S 2 17 (L 15) (L 15))) (L 15))) (S 4 4 (L 15) (S 3 17 (L 15) (L 15)))))))
private theorem ok_sub_170_31_1_46 : checkI2Cert booksS2 bp_170_31_1 [1, 2, 4, 8, 16] cur_170_31_1_45 sub_170_31_1_46 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_1 : I2Cert := (S 4 2690591 sub_170_31_1_3 (S 3 336271 sub_170_31_1_7 (S 1 336271 (S 2 336271 sub_170_31_1_12 (S 0 66263137 sub_170_31_1_16 (S 1 275 sub_170_31_1_20 (S 4 1329 sub_170_31_1_24 sub_170_31_1_27)))) (S 2 336271 sub_170_31_1_31 (S 0 66263137 sub_170_31_1_35 (S 4 1329 sub_170_31_1_39 (S 4 11 sub_170_31_1_43 sub_170_31_1_46)))))))
private theorem ok_170_31_1 : checkEntry [1, 2, 4, 8, 16] 31 1 c_170_31_1 = true := (checkI2Cert_S ok_sub_170_31_1_3 (checkI2Cert_S ok_sub_170_31_1_7 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_1_12 (checkI2Cert_S ok_sub_170_31_1_16 (checkI2Cert_S ok_sub_170_31_1_20 (checkI2Cert_S ok_sub_170_31_1_24 ok_sub_170_31_1_27)))) (checkI2Cert_S ok_sub_170_31_1_31 (checkI2Cert_S ok_sub_170_31_1_35 (checkI2Cert_S ok_sub_170_31_1_39 (checkI2Cert_S ok_sub_170_31_1_43 ok_sub_170_31_1_46)))))))
private def c_170_31_2 : I2Cert := (S 4 2690591 (L 15) (L 15))
private theorem ok_170_31_2 : checkEntry [1, 2, 4, 8, 16] 31 2 c_170_31_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_31_3 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 3)
private def cur_170_31_3_0 := partCur [1, 2, 4, 8, 16] 31 3
private def cur_170_31_3_2 := splitIn cur_170_31_3_0 4 2690591
private def sub_170_31_3_3 : I2Cert := (S 3 336271 (S 2 336271 (E [63,63,63,63,59]) (E [63,63,63,63,47])) (S 2 336271 (E [63,63,63,63,47]) (S 0 66263137 (E [63,63,63,63,79]) (L 15))))
private theorem ok_sub_170_31_3_3 : checkI2Cert booksS2 bp_170_31_3 [1, 2, 4, 8, 16] cur_170_31_3_2 sub_170_31_3_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_3_5 := splitOut cur_170_31_3_0 4 2690591
private def cur_170_31_3_6 := splitIn cur_170_31_3_5 3 336271
private def sub_170_31_3_7 : I2Cert := (S 2 336271 (S 0 66263137 (L 7) (L 7)) (S 0 66263137 (S 1 130488417 (S 0 6442 (L 7) (E [63,63,63,63,31,63,63,63,31,95])) (L 7)) (L 7)))
private theorem ok_sub_170_31_3_7 : checkI2Cert booksS2 bp_170_31_3 [1, 2, 4, 8, 16] cur_170_31_3_6 sub_170_31_3_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_3_9 := splitOut cur_170_31_3_5 3 336271
private def cur_170_31_3_10 := splitIn cur_170_31_3_9 2 336271
private def sub_170_31_3_11 : I2Cert := (S 0 66263137 (S 1 130488417 (S 0 6442 (L 15) (E [63,63,63,63,63,63,31,63,31,95])) (L 15)) (L 15))
private theorem ok_sub_170_31_3_11 : checkI2Cert booksS2 bp_170_31_3 [1, 2, 4, 8, 16] cur_170_31_3_10 sub_170_31_3_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_3_13 := splitOut cur_170_31_3_9 2 336271
private def cur_170_31_3_14 := splitIn cur_170_31_3_13 0 66263137
private def cur_170_31_3_15 := splitIn cur_170_31_3_14 1 130488417
private def sub_170_31_3_16 : I2Cert := (S 0 6442 (S 1 6504 (S 0 56 (S 4 1329 (S 1 56 (S 0 4 (L 15) (E [31,31,31,63,31,63,31,63,31,95])) (L 15)) (S 1 56 (S 0 4 (L 15) (E [31,31,31,63,31,63,31,63,31,95])) (S 0 4 (L 15) (E [31,31,31,31,31,31,31,31,63,31,31,63,31,31,95])))) (E [63,31,63,63,63,63,63,63,31,95])) (L 15)) (S 1 6504 (S 4 1329 (E [63,63,31,63,31,63,31,63,31,95]) (S 1 56 (S 1 4 (E [31,31,31,63,31,63,31,63,31,63]) (L 15)) (S 4 11 (E [31,31,31,31,31,31,31,31,63,31,31,63,31,31,63]) (S 3 665 (E [31,31,31,31,31,31,31,31,63,31,31,63,31,31,55]) (S 2 665 (E [31,31,31,31,31,31,31,31,63,31,31,63,31,31,95]) (S 4 4 (E [31,31,31,31,31,31,31,31,31,31,63,31,31,31,63,31,31,31,31,63]) (S 3 17 (E [31,31,31,31,31,31,31,31,63,31,31,63,31,31,63]) (E [31,31,31,31,31,31,31,31,31,31,63,63,31,31,63,31,31,31,31,63])))))))) (E [31,31,31,31,63,31,31,63,63,31,63,63,31,31,63])))
private theorem ok_sub_170_31_3_16 : checkI2Cert booksS2 bp_170_31_3 [1, 2, 4, 8, 16] cur_170_31_3_15 sub_170_31_3_16 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_3_18 := splitOut cur_170_31_3_14 1 130488417
private def sub_170_31_3_19 : I2Cert := (S 0 6442 (S 0 56 (S 4 1329 (S 0 4 (L 15) (L 15)) (S 0 4 (L 15) (L 15))) (E [31,63,31,31,31,31,31,63,63,31,63,63,31,31,95])) (S 4 1329 (L 15) (S 4 11 (L 15) (S 3 665 (L 15) (S 2 665 (L 15) (S 1 12691 (S 4 4 (E [31,31,31,31,31,31,31,31,31,31,63,31,31,31,63,31,31,31,31,63]) (S 3 17 (E [31,31,31,31,31,31,31,31,63,31,31,63,31,31,95]) (E [31,31,31,31,31,31,31,31,31,31,63,63,31,31,63,31,31,31,31,63]))) (S 4 4 (E [31,31,31,31,31,31,31,31,31,31,63,31,31,31,63,31,31,31,31,63]) (S 3 17 (E [31,31,31,31,63,31,31,31,63,31,31,63,31,31,95]) (E [31,31,31,31,31,63,31,31,31,31,63,63,31,31,63,31,31,31,31,63])))))))))
private theorem ok_sub_170_31_3_19 : checkI2Cert booksS2 bp_170_31_3 [1, 2, 4, 8, 16] cur_170_31_3_18 sub_170_31_3_19 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_3_21 := splitOut cur_170_31_3_13 0 66263137
private def cur_170_31_3_22 := splitIn cur_170_31_3_21 1 130488417
private def sub_170_31_3_23 : I2Cert := (S 1 6504 (S 4 1329 (S 1 56 (S 1 4 (L 13) (L 15)) (L 15)) (S 1 56 (S 1 4 (L 13) (L 15)) (S 4 11 (L 15) (S 3 665 (L 15) (S 2 665 (L 15) (S 0 4505 (S 4 4 (L 15) (S 3 17 (L 15) (L 15))) (S 4 4 (L 15) (S 3 17 (E [63,31,31,31,31,31,31,31,63,31,31,63,31,31,63]) (L 15))))))))) (L 15))
private theorem ok_sub_170_31_3_23 : checkI2Cert booksS2 bp_170_31_3 [1, 2, 4, 8, 16] cur_170_31_3_22 sub_170_31_3_23 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_3_25 := splitOut cur_170_31_3_21 1 130488417
private def cur_170_31_3_26 := splitIn cur_170_31_3_25 4 1329
private def sub_170_31_3_27 : I2Cert := (S 3 665 (L 15) (S 2 665 (L 15) (S 1 12691 (S 0 4505 (S 3 17 (L 7) (S 2 17 (L 11) (L 15))) (L 15)) (S 0 4505 (S 3 17 (L 7) (L 15)) (L 15)))))
private theorem ok_sub_170_31_3_27 : checkI2Cert booksS2 bp_170_31_3 [1, 2, 4, 8, 16] cur_170_31_3_26 sub_170_31_3_27 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_3_29 := splitOut cur_170_31_3_25 4 1329
private def cur_170_31_3_30 := splitIn cur_170_31_3_29 4 11
private def sub_170_31_3_31 : I2Cert := (S 3 665 (L 15) (S 2 665 (L 15) (S 1 12691 (S 0 4505 (S 3 17 (L 15) (L 15)) (L 15)) (S 0 4505 (S 3 17 (L 15) (S 2 17 (L 11) (L 15))) (L 15)))))
private theorem ok_sub_170_31_3_31 : checkI2Cert booksS2 bp_170_31_3 [1, 2, 4, 8, 16] cur_170_31_3_30 sub_170_31_3_31 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_3_33 := splitOut cur_170_31_3_29 4 11
private def sub_170_31_3_34 : I2Cert := (S 3 665 (L 15) (S 2 665 (L 15) (S 1 12691 (S 0 4505 (S 4 4 (L 15) (S 3 17 (S 2 17 (L 15) (L 15)) (L 15))) (S 4 4 (L 15) (S 3 17 (L 15) (L 15)))) (S 0 4505 (S 4 4 (L 15) (S 3 17 (S 2 17 (L 15) (L 15)) (L 15))) (S 4 4 (L 15) (S 3 17 (L 15) (L 15)))))))
private theorem ok_sub_170_31_3_34 : checkI2Cert booksS2 bp_170_31_3 [1, 2, 4, 8, 16] cur_170_31_3_33 sub_170_31_3_34 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_3 : I2Cert := (S 4 2690591 sub_170_31_3_3 (S 3 336271 sub_170_31_3_7 (S 2 336271 sub_170_31_3_11 (S 0 66263137 (S 1 130488417 sub_170_31_3_16 sub_170_31_3_19) (S 1 130488417 sub_170_31_3_23 (S 4 1329 sub_170_31_3_27 (S 4 11 sub_170_31_3_31 sub_170_31_3_34)))))))
private theorem ok_170_31_3 : checkEntry [1, 2, 4, 8, 16] 31 3 c_170_31_3 = true := (checkI2Cert_S ok_sub_170_31_3_3 (checkI2Cert_S ok_sub_170_31_3_7 (checkI2Cert_S ok_sub_170_31_3_11 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_3_16 ok_sub_170_31_3_19) (checkI2Cert_S ok_sub_170_31_3_23 (checkI2Cert_S ok_sub_170_31_3_27 (checkI2Cert_S ok_sub_170_31_3_31 ok_sub_170_31_3_34)))))))
private def c_170_31_4 : I2Cert := (S 4 2690591 (L 15) (S 0 336271 (L 15) (S 3 336271 (L 15) (S 1 336271 (S 2 264706145 (S 1 275 (S 2 13130 (E [63,63,63,63,95]) (L 13)) (S 2 13130 (E [63,63,63,63,95]) (L 15))) (L 15)) (S 2 264706145 (S 2 13130 (E [63,63,63,63,95]) (L 15)) (L 15))))))
private theorem ok_170_31_4 : checkEntry [1, 2, 4, 8, 16] 31 4 c_170_31_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_31_5 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 5)
private def cur_170_31_5_0 := partCur [1, 2, 4, 8, 16] 31 5
private def cur_170_31_5_2 := splitIn cur_170_31_5_0 4 2690591
private def sub_170_31_5_3 : I2Cert := (L 15)
private theorem ok_sub_170_31_5_3 : checkI2Cert booksS2 bp_170_31_5 [1, 2, 4, 8, 16] cur_170_31_5_2 sub_170_31_5_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_5_5 := splitOut cur_170_31_5_0 4 2690591
private def cur_170_31_5_6 := splitIn cur_170_31_5_5 3 336271
private def sub_170_31_5_7 : I2Cert := (S 1 336271 (S 0 66263137 (S 2 264706145 (S 0 6442 (L 23) (L 23)) (L 23)) (L 23)) (S 0 66263137 (S 2 264706145 (S 0 6442 (L 23) (L 23)) (L 23)) (L 23)))
private theorem ok_sub_170_31_5_7 : checkI2Cert booksS2 bp_170_31_5 [1, 2, 4, 8, 16] cur_170_31_5_6 sub_170_31_5_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_5_9 := splitOut cur_170_31_5_5 3 336271
private def sub_170_31_5_10 : I2Cert := (S 1 336271 (S 0 66263137 (S 2 264706145 (S 0 6442 (S 1 275 (S 2 13130 (L 15) (L 44)) (S 2 13130 (L 15) (L 46))) (S 1 275 (S 2 13130 (L 15) (L 44)) (S 2 13130 (L 15) (L 46)))) (S 0 6442 (L 46) (L 46))) (S 2 264706145 (S 1 275 (S 2 13130 (L 13) (L 44)) (S 2 13130 (L 15) (L 46))) (L 46))) (S 0 66263137 (S 2 264706145 (S 0 6442 (S 2 13130 (L 15) (L 46)) (S 2 13130 (L 15) (E [31,31,63,31,31,63,31,31,63,31,31,63,31,31,95]))) (S 0 6442 (L 46) (L 46))) (S 2 264706145 (S 2 13130 (L 15) (L 46)) (L 46))))
private theorem ok_sub_170_31_5_10 : checkI2Cert booksS2 bp_170_31_5 [1, 2, 4, 8, 16] cur_170_31_5_9 sub_170_31_5_10 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_5 : I2Cert := (S 4 2690591 sub_170_31_5_3 (S 3 336271 sub_170_31_5_7 sub_170_31_5_10))
private theorem ok_170_31_5 : checkEntry [1, 2, 4, 8, 16] 31 5 c_170_31_5 = true := (checkI2Cert_S ok_sub_170_31_5_3 (checkI2Cert_S ok_sub_170_31_5_7 ok_sub_170_31_5_10))
private def c_170_31_6 : I2Cert := (S 4 2690591 (L 15) (S 0 336271 (L 46) (S 3 336271 (L 23) (S 1 130488417 (S 2 264706145 (S 1 6504 (S 2 13130 (E [63,63,95,95,95]) (E [31,63,31,63,31,63,31,95,31,95])) (S 2 13130 (L 15) (L 46))) (L 46)) (S 2 264706145 (S 2 13130 (E [31,63,31,63,31,63,31,63,31,95]) (E [31,31,63,63,31,63,31,63,63,31,31,63,31,31,95])) (L 46))))))
private theorem ok_170_31_6 : checkEntry [1, 2, 4, 8, 16] 31 6 c_170_31_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_31_7 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 7)
private def cur_170_31_7_0 := partCur [1, 2, 4, 8, 16] 31 7
private def cur_170_31_7_2 := splitIn cur_170_31_7_0 4 2690591
private def sub_170_31_7_3 : I2Cert := (L 15)
private theorem ok_sub_170_31_7_3 : checkI2Cert booksS2 bp_170_31_7 [1, 2, 4, 8, 16] cur_170_31_7_2 sub_170_31_7_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_7_5 := splitOut cur_170_31_7_0 4 2690591
private def cur_170_31_7_6 := splitIn cur_170_31_7_5 3 336271
private def sub_170_31_7_7 : I2Cert := (S 0 66263137 (S 1 130488417 (S 2 264706145 (S 0 6442 (L 15) (L 23)) (L 23)) (S 2 264706145 (S 0 6442 (L 15) (L 23)) (L 23))) (L 23))
private theorem ok_sub_170_31_7_7 : checkI2Cert booksS2 bp_170_31_7 [1, 2, 4, 8, 16] cur_170_31_7_6 sub_170_31_7_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_7_9 := splitOut cur_170_31_7_5 3 336271
private def cur_170_31_7_10 := splitIn cur_170_31_7_9 0 66263137
private def sub_170_31_7_11 : I2Cert := (S 1 130488417 (S 2 264706145 (S 0 6442 (S 1 6504 (S 2 13130 (L 15) (L 15)) (S 2 13130 (L 15) (L 15))) (S 1 6504 (S 2 13130 (E [63,63,63,63,63,95,63,95,63,95]) (E [63,31,63,63,31,63,63,63,63,63,31,95,63,31,95])) (S 2 13130 (E [31,31,31,31,63,31,63,63,63,31,63,63,31,31,63]) (E [31,31,31,31,31,31,63,31,31,31,31,31,31,31,63,63,31,31,31,63])))) (S 0 6442 (L 15) (L 46))) (S 2 264706145 (S 0 6442 (S 2 13130 (L 15) (L 15)) (S 2 13130 (E [31,63,31,63,31,31,31,63,63,31,31,63,31,31,95]) (E [63,31,31,31,31,63,31,31,31,31,63,31,31,31,31,63,31,31,31,95]))) (S 0 6442 (L 15) (L 46))))
private theorem ok_sub_170_31_7_11 : checkI2Cert booksS2 bp_170_31_7 [1, 2, 4, 8, 16] cur_170_31_7_10 sub_170_31_7_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_7_13 := splitOut cur_170_31_7_9 0 66263137
private def sub_170_31_7_14 : I2Cert := (S 1 130488417 (S 2 264706145 (S 1 6504 (S 2 13130 (L 15) (L 15)) (S 2 13130 (L 15) (L 15))) (L 15)) (S 2 264706145 (S 2 13130 (L 15) (L 15)) (L 15)))
private theorem ok_sub_170_31_7_14 : checkI2Cert booksS2 bp_170_31_7 [1, 2, 4, 8, 16] cur_170_31_7_13 sub_170_31_7_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_7 : I2Cert := (S 4 2690591 sub_170_31_7_3 (S 3 336271 sub_170_31_7_7 (S 0 66263137 sub_170_31_7_11 sub_170_31_7_14)))
private theorem ok_170_31_7 : checkEntry [1, 2, 4, 8, 16] 31 7 c_170_31_7 = true := (checkI2Cert_S ok_sub_170_31_7_3 (checkI2Cert_S ok_sub_170_31_7_7 (checkI2Cert_S ok_sub_170_31_7_11 ok_sub_170_31_7_14)))
private def bp_170_31_8 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 8)
private def cur_170_31_8_0 := partCur [1, 2, 4, 8, 16] 31 8
private def cur_170_31_8_2 := splitIn cur_170_31_8_0 4 2690591
private def sub_170_31_8_3 : I2Cert := (L 15)
private theorem ok_sub_170_31_8_3 : checkI2Cert booksS2 bp_170_31_8 [1, 2, 4, 8, 16] cur_170_31_8_2 sub_170_31_8_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_8_5 := splitOut cur_170_31_8_0 4 2690591
private def cur_170_31_8_6 := splitIn cur_170_31_8_5 0 336271
private def sub_170_31_8_7 : I2Cert := (S 1 336271 (S 2 336271 (L 15) (S 3 264706145 (E [63,95,95,63,94]) (L 15))) (S 2 336271 (L 15) (S 3 264706145 (E [63,95,95,95,94]) (L 15))))
private theorem ok_sub_170_31_8_7 : checkI2Cert booksS2 bp_170_31_8 [1, 2, 4, 8, 16] cur_170_31_8_6 sub_170_31_8_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_8_9 := splitOut cur_170_31_8_5 0 336271
private def cur_170_31_8_10 := splitIn cur_170_31_8_9 1 336271
private def sub_170_31_8_11 : I2Cert := (S 2 336271 (S 3 264706145 (E [63,95,95,63,91]) (L 15)) (S 3 264706145 (S 1 275 (S 3 14666 (S 4 1329 (E [63,63,63,63,79]) (E [63,63,63,63,61])) (L 13)) (S 3 14666 (S 4 1329 (E [63,63,63,63,79]) (S 3 104 (E [63,63,63,63,95]) (L 15))) (L 15))) (S 1 275 (S 4 1329 (L 13) (S 4 11 (L 13) (S 0 651 (L 13) (S 2 665 (L 13) (S 1 5 (L 13) (S 3 12691 (S 4 4 (E [63,31,31,63,31,31,63,31,31,31,31,31,31,31,63]) (L 13)) (L 13))))))) (S 4 1329 (L 13) (S 4 11 (L 13) (S 0 651 (L 15) (S 2 665 (L 15) (S 1 9 (S 3 12691 (S 4 4 (E [63,31,31,63,31,31,63,31,31,31,31,31,31,31,63]) (L 13)) (L 13)) (S 1 2 (L 13) (S 3 12691 (S 4 4 (E [63,31,31,63,31,31,63,31,31,31,31,31,31,31,63]) (S 2 17 (L 15) (E [63,31,63,63,31,63,63,31,31,31,31,31,31,31,95]))) (L 13)))))))))))
private theorem ok_sub_170_31_8_11 : checkI2Cert booksS2 bp_170_31_8 [1, 2, 4, 8, 16] cur_170_31_8_10 sub_170_31_8_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_8_13 := splitOut cur_170_31_8_9 1 336271
private def sub_170_31_8_14 : I2Cert := (S 2 336271 (S 3 264706145 (E [63,95,95,63,91]) (L 15)) (S 3 264706145 (S 3 14666 (S 4 1329 (E [63,63,63,63,79]) (S 3 104 (E [63,63,63,63,95]) (L 15))) (L 15)) (S 4 1329 (L 15) (S 4 11 (L 15) (S 0 651 (L 15) (S 1 665 (S 2 665 (L 15) (S 3 12691 (S 4 4 (E [63,31,31,63,31,31,63,31,31,31,31,31,31,31,63]) (S 2 17 (L 15) (E [63,31,63,63,31,63,63,31,31,31,31,31,31,31,95]))) (L 15))) (S 2 665 (L 15) (S 3 12691 (S 4 4 (E [63,31,31,63,31,31,63,31,31,31,31,31,31,31,63]) (S 1 17 (S 2 17 (L 15) (E [63,31,63,63,31,63,63,31,31,31,31,31,31,31,95])) (S 2 17 (E [63,31,63,63,31,31,63,31,63,31,31,31,31,31,95]) (E [63,31,31,63,31,31,63,31,31,31,31,31,31,31,63])))) (L 15)))))))))
private theorem ok_sub_170_31_8_14 : checkI2Cert booksS2 bp_170_31_8 [1, 2, 4, 8, 16] cur_170_31_8_13 sub_170_31_8_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_8 : I2Cert := (S 4 2690591 sub_170_31_8_3 (S 0 336271 sub_170_31_8_7 (S 1 336271 sub_170_31_8_11 sub_170_31_8_14)))
private theorem ok_170_31_8 : checkEntry [1, 2, 4, 8, 16] 31 8 c_170_31_8 = true := (checkI2Cert_S ok_sub_170_31_8_3 (checkI2Cert_S ok_sub_170_31_8_7 (checkI2Cert_S ok_sub_170_31_8_11 ok_sub_170_31_8_14)))
private def bp_170_31_9 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 9)
private def cur_170_31_9_0 := partCur [1, 2, 4, 8, 16] 31 9
private def cur_170_31_9_2 := splitIn cur_170_31_9_0 4 2690591
private def cur_170_31_9_3 := splitIn cur_170_31_9_2 1 336271
private def sub_170_31_9_4 : I2Cert := (S 2 336271 (S 0 66263137 (S 3 264706145 (S 4 1063 (E [63,63,63,63,47]) (S 0 6442 (L 11) (S 2 275 (S 1 275 (S 3 14666 (E [63,63,63,63,61]) (L 9)) (S 3 14666 (E [63,63,63,63,59]) (L 11))) (S 1 275 (S 3 14666 (E [63,63,63,63,61]) (L 11)) (S 3 14666 (S 3 104 (E [63,63,63,63,63]) (L 11)) (L 11)))))) (S 4 1063 (L 11) (L 11))) (S 3 264706145 (L 11) (L 11))) (S 0 66263137 (S 3 264706145 (S 4 1063 (E [63,95,47,63,79]) (S 0 6442 (E [63,95,95,63,79]) (S 1 275 (E [63,63,63,95,63,95,63,63,61,79]) (S 3 14666 (E [63,31,63,63,31,63,63,63,79,79]) (L 13))))) (S 4 1063 (E [31,63,31,63,31,63,31,63,31,15]) (S 0 6442 (L 13) (L 13)))) (S 3 264706145 (L 13) (L 13))))
private theorem ok_sub_170_31_9_4 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_3 sub_170_31_9_4 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_6 := splitOut cur_170_31_9_2 1 336271
private def sub_170_31_9_7 : I2Cert := (S 2 336271 (S 0 66263137 (S 3 264706145 (S 4 1063 (L 11) (S 0 6442 (L 11) (S 2 275 (E [63,63,63,95,63,95,63,63,59,91]) (S 3 14666 (S 3 104 (E [63,31,31,63,63,63,63,63,63,63]) (L 11)) (L 11))))) (S 4 1063 (L 11) (L 11))) (S 3 264706145 (L 11) (L 11))) (S 0 66263137 (S 3 264706145 (S 4 1063 (E [63,95,47,63,79]) (S 0 6442 (E [63,95,95,63,79]) (S 3 14666 (L 15) (L 15)))) (S 4 1063 (E [31,63,31,63,31,63,63,63,31,15]) (S 0 6442 (L 15) (L 15)))) (S 3 264706145 (L 15) (L 15))))
private theorem ok_sub_170_31_9_7 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_6 sub_170_31_9_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_9 := splitOut cur_170_31_9_0 4 2690591
private def cur_170_31_9_10 := splitIn cur_170_31_9_9 1 336271
private def cur_170_31_9_11 := splitIn cur_170_31_9_10 2 336271
private def sub_170_31_9_12 : I2Cert := (S 0 66263137 (S 3 264706145 (S 0 6442 (S 2 275 (L 11) (S 1 275 (S 3 14666 (L 13) (L 13)) (S 3 14666 (L 15) (L 15)))) (S 2 275 (E [63,63,63,95,63,95,63,63,63,91]) (S 1 275 (S 3 14666 (E [63,31,63,63,63,63,63,63,31,91]) (E [63,31,31,63,63,63,63,63,63,31,63,31,31,31,61])) (S 3 14666 (E [63,31,63,63,63,63,63,63,31,91]) (E [63,31,31,63,63,63,63,63,63,31,63,31,31,31,91]))))) (S 0 6442 (L 15) (L 15))) (S 3 264706145 (S 2 275 (L 11) (S 1 275 (S 3 14666 (L 11) (L 11)) (S 3 14666 (L 11) (L 11)))) (L 15)))
private theorem ok_sub_170_31_9_12 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_11 sub_170_31_9_12 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_14 := splitOut cur_170_31_9_10 2 336271
private def cur_170_31_9_15 := splitIn cur_170_31_9_14 0 66263137
private def cur_170_31_9_16 := splitIn cur_170_31_9_15 3 264706145
private def cur_170_31_9_17 := splitIn cur_170_31_9_16 0 6442
private def sub_170_31_9_18 : I2Cert := (S 1 275 (S 3 14666 (S 0 56 (S 4 1329 (S 3 104 (L 5) (L 13)) (L 13)) (E [63,31,63,63,63,63,63,63,31,95])) (L 13)) (S 3 14666 (S 0 56 (S 4 1329 (S 3 104 (L 7) (L 13)) (S 3 104 (L 7) (L 15))) (E [63,31,63,63,63,63,63,63,31,95])) (S 0 56 (S 4 1329 (S 0 4 (L 13) (E [31,31,31,31,63,63,31,31,63,31,31,31,31,31,95])) (S 0 4 (L 13) (E [31,31,31,63,63,63,31,31,63,31,31,31,31,31,95]))) (E [63,31,31,63,31,63,63,31,63,31,31,31,31,31,95]))))
private theorem ok_sub_170_31_9_18 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_17 sub_170_31_9_18 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_20 := splitOut cur_170_31_9_16 0 6442
private def sub_170_31_9_21 : I2Cert := (S 1 275 (S 3 14666 (S 4 1329 (S 3 104 (E [31,31,31,63,31,63,31,63,31,63]) (E [31,31,31,31,63,63,31,63,63,31,63,31,31,31,63])) (E [63,31,63,63,31,63,63,63,31,61])) (E [63,31,31,63,63,63,31,31,63,31,63,31,31,31,61])) (S 3 14666 (S 4 1329 (S 3 104 (E [31,31,31,63,31,63,63,63,31,63]) (E [31,31,31,63,63,63,31,63,63,31,63,31,31,31,95])) (S 3 104 (E [31,31,63,63,31,63,63,63,31,95]) (E [31,31,31,63,63,63,31,63,63,31,63,31,31,31,95]))) (S 4 1329 (E [63,31,31,63,63,63,31,31,63,31,31,31,31,31,95]) (S 4 11 (E [63,31,31,63,63,63,31,31,63,31,63,31,31,31,95]) (S 2 665 (E [63,31,31,63,63,63,31,31,63,31,31,31,31,31,91]) (S 1 9 (E [63,31,31,63,63,63,31,31,63,31,63,31,31,31,61]) (S 1 2 (E [31,31,31,63,63,63,31,31,63,31,31,31,31,31,61]) (S 4 4 (E [31,31,31,31,63,63,63,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 17 (S 3 41 (S 1 1 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,63,63,31,63,31,31,31,31,31,31,31,31,31,63]) (E [31,31,31,31,63,63,31,31,63,31,31,31,31,31,61]))) (L 13)) (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95])) (E [63,31,31,31,63,63,63,63,31,63,31,31,31,31,63,31,31,31,31,63]))))))))))
private theorem ok_sub_170_31_9_21 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_20 sub_170_31_9_21 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_23 := splitOut cur_170_31_9_15 3 264706145
private def cur_170_31_9_24 := splitIn cur_170_31_9_23 0 6442
private def sub_170_31_9_25 : I2Cert := (S 1 275 (S 0 56 (S 4 1329 (S 0 4 (L 13) (L 13)) (S 0 4 (L 13) (L 13))) (E [63,31,31,63,31,63,63,31,63,31,31,31,31,31,95])) (S 0 56 (S 4 1329 (S 0 4 (L 13) (L 13)) (S 0 4 (L 15) (L 15))) (E [63,31,31,63,31,63,63,31,63,31,31,31,31,31,95])))
private theorem ok_sub_170_31_9_25 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_24 sub_170_31_9_25 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_27 := splitOut cur_170_31_9_23 0 6442
private def cur_170_31_9_28 := splitIn cur_170_31_9_27 1 275
private def sub_170_31_9_29 : I2Cert := (S 4 1329 (S 2 665 (L 13) (S 1 5 (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,61]) (S 3 12691 (S 2 17 (S 4 24 (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95])) (S 4 24 (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,95]))) (L 13)))) (S 4 11 (L 13) (S 2 665 (L 13) (S 1 5 (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,61]) (S 3 12691 (S 4 4 (E [31,31,31,31,63,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,61])) (L 13))))))
private theorem ok_sub_170_31_9_29 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_28 sub_170_31_9_29 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_31 := splitOut cur_170_31_9_27 1 275
private def cur_170_31_9_32 := splitIn cur_170_31_9_31 4 1329
private def sub_170_31_9_33 : I2Cert := (S 2 665 (L 13) (S 1 9 (S 3 12691 (S 2 17 (S 4 24 (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95])) (S 4 24 (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,95]))) (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,61])) (S 1 2 (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,61]) (S 3 12691 (S 2 17 (S 4 24 (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,95])) (S 4 24 (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,95]))) (S 2 17 (S 4 24 (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,95])) (S 4 24 (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 1 1 (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,61]) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63])) (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95])))))))))
private theorem ok_sub_170_31_9_33 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_32 sub_170_31_9_33 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_35 := splitOut cur_170_31_9_31 4 1329
private def cur_170_31_9_36 := splitIn cur_170_31_9_35 4 11
private def sub_170_31_9_37 : I2Cert := (S 2 665 (L 13) (S 1 9 (L 13) (S 1 2 (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,61]) (S 3 12691 (S 2 17 (S 1 1 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))) (L 13)) (S 2 2 (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (S 1 1 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]))) (L 13)))) (S 2 17 (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 1 1 (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,61]) (L 13)) (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95]))))))))
private theorem ok_sub_170_31_9_37 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_36 sub_170_31_9_37 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_39 := splitOut cur_170_31_9_35 4 11
private def sub_170_31_9_40 : I2Cert := (S 2 665 (L 15) (S 1 9 (S 3 12691 (S 4 4 (E [31,31,31,31,63,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,61])) (L 13)) (S 1 2 (E [63,31,31,63,31,63,31,31,63,31,31,31,31,31,61]) (S 3 12691 (S 4 4 (E [63,31,31,31,63,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 17 (S 1 1 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (L 13)) (E [63,31,31,31,63,63,31,63,31,63,31,31,31,31,31,31,31,31,31,95]))) (S 4 4 (E [63,31,31,31,63,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 17 (S 3 98 (S 1 1 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,61]))) (L 13)) (E [31,31,31,63,31,63,31,31,63,31,31,31,31,31,95])) (E [63,31,31,31,63,63,31,63,31,63,31,31,31,31,63,31,31,31,31,95])))))))
private theorem ok_sub_170_31_9_40 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_39 sub_170_31_9_40 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_42 := splitOut cur_170_31_9_14 0 66263137
private def cur_170_31_9_43 := splitIn cur_170_31_9_42 3 264706145
private def cur_170_31_9_44 := splitIn cur_170_31_9_43 1 275
private def sub_170_31_9_45 : I2Cert := (S 3 14666 (S 4 1329 (S 3 104 (L 5) (L 13)) (L 13)) (L 13))
private theorem ok_sub_170_31_9_45 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_44 sub_170_31_9_45 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_47 := splitOut cur_170_31_9_43 1 275
private def cur_170_31_9_48 := splitIn cur_170_31_9_47 3 14666
private def sub_170_31_9_49 : I2Cert := (S 4 1329 (S 3 104 (L 7) (L 13)) (S 3 104 (L 7) (L 13)))
private theorem ok_sub_170_31_9_49 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_48 sub_170_31_9_49 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_51 := splitOut cur_170_31_9_47 3 14666
private def cur_170_31_9_52 := splitIn cur_170_31_9_51 4 1329
private def sub_170_31_9_53 : I2Cert := (S 2 665 (L 13) (S 1 9 (L 13) (S 0 4505 (S 1 2 (L 13) (S 2 17 (L 13) (S 4 24 (L 13) (L 13)))) (L 13))))
private theorem ok_sub_170_31_9_53 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_52 sub_170_31_9_53 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_55 := splitOut cur_170_31_9_51 4 1329
private def cur_170_31_9_56 := splitIn cur_170_31_9_55 4 11
private def sub_170_31_9_57 : I2Cert := (S 2 665 (L 13) (S 1 9 (L 13) (S 0 4505 (S 1 2 (L 13) (S 2 17 (S 3 41 (S 1 1 (L 13) (L 13)) (L 13)) (S 2 2 (L 13) (S 3 41 (S 1 1 (L 13) (L 13)) (L 13))))) (E [63,31,31,31,63,63,31,31,63,31,63,31,31,31,95]))))
private theorem ok_sub_170_31_9_57 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_56 sub_170_31_9_57 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_59 := splitOut cur_170_31_9_55 4 11
private def sub_170_31_9_60 : I2Cert := (S 2 665 (L 13) (S 1 9 (L 13) (S 0 4505 (S 1 2 (L 13) (S 4 4 (L 13) (S 2 17 (S 3 41 (S 1 1 (S 0 13 (E [31,31,31,31,63,63,31,31,63,31,31,31,31,31,91]) (S 4 2 (L 13) (L 13))) (L 13)) (L 13)) (L 13)))) (S 1 2 (L 13) (S 4 4 (L 13) (S 2 17 (E [63,31,31,31,63,63,31,31,63,31,63,31,31,31,95]) (L 13)))))))
private theorem ok_sub_170_31_9_60 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_59 sub_170_31_9_60 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_62 := splitOut cur_170_31_9_42 3 264706145
private def cur_170_31_9_63 := splitIn cur_170_31_9_62 1 275
private def sub_170_31_9_64 : I2Cert := (S 4 1329 (S 2 665 (L 13) (S 1 5 (L 13) (S 0 4505 (S 3 12691 (S 2 17 (S 4 24 (L 13) (L 13)) (S 4 24 (L 13) (L 13))) (L 13)) (S 3 12691 (S 2 17 (S 4 24 (L 13) (L 13)) (S 4 24 (L 13) (L 13))) (L 13))))) (S 4 11 (L 13) (S 2 665 (L 13) (S 1 5 (L 13) (S 0 4505 (S 3 12691 (S 4 4 (L 13) (L 13)) (L 13)) (S 3 12691 (S 4 4 (L 13) (L 13)) (L 13)))))))
private theorem ok_sub_170_31_9_64 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_63 sub_170_31_9_64 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_66 := splitOut cur_170_31_9_62 1 275
private def cur_170_31_9_67 := splitIn cur_170_31_9_66 4 1329
private def cur_170_31_9_68 := splitIn cur_170_31_9_67 2 665
private def sub_170_31_9_69 : I2Cert := (L 13)
private theorem ok_sub_170_31_9_69 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_68 sub_170_31_9_69 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_71 := splitOut cur_170_31_9_67 2 665
private def cur_170_31_9_72 := splitIn cur_170_31_9_71 1 9
private def sub_170_31_9_73 : I2Cert := (S 0 4505 (S 3 12691 (S 2 17 (S 4 24 (L 11) (L 13)) (S 4 24 (L 13) (L 13))) (L 13)) (S 3 12691 (S 2 17 (S 4 24 (L 13) (L 13)) (S 4 24 (L 13) (L 13))) (L 13)))
private theorem ok_sub_170_31_9_73 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_72 sub_170_31_9_73 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_75 := splitOut cur_170_31_9_71 1 9
private def cur_170_31_9_76 := splitIn cur_170_31_9_75 0 4505
private def cur_170_31_9_77 := splitIn cur_170_31_9_76 1 2
private def sub_170_31_9_78 : I2Cert := (L 13)
private theorem ok_sub_170_31_9_78 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_77 sub_170_31_9_78 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_80 := splitOut cur_170_31_9_76 1 2
private def cur_170_31_9_81 := splitIn cur_170_31_9_80 3 12691
private def sub_170_31_9_82 : I2Cert := (S 2 17 (S 4 24 (L 13) (S 1 1 (S 4 2 (L 11) (S 3 97 (L 13) (L 11))) (L 13))) (S 4 24 (L 13) (S 2 2 (L 13) (S 1 1 (S 4 2 (L 13) (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (L 13) (L 13))) (L 13))) (L 13)))))
private theorem ok_sub_170_31_9_82 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_81 sub_170_31_9_82 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_84 := splitOut cur_170_31_9_80 3 12691
private def sub_170_31_9_85 : I2Cert := (S 2 17 (S 4 24 (L 11) (S 3 98 (S 1 1 (L 11) (L 13)) (L 13))) (S 4 24 (L 13) (S 2 2 (L 13) (S 3 98 (S 1 1 (L 13) (L 13)) (L 13)))))
private theorem ok_sub_170_31_9_85 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_84 sub_170_31_9_85 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_87 := splitOut cur_170_31_9_75 0 4505
private def sub_170_31_9_88 : I2Cert := (S 1 2 (L 13) (S 3 12691 (S 2 17 (S 4 24 (L 13) (L 13)) (S 4 24 (L 13) (S 0 97 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 1 1 (S 4 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]))) (L 13)))) (S 2 17 (L 13) (L 13))))
private theorem ok_sub_170_31_9_88 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_87 sub_170_31_9_88 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_90 := splitOut cur_170_31_9_66 4 1329
private def cur_170_31_9_91 := splitIn cur_170_31_9_90 4 11
private def cur_170_31_9_92 := splitIn cur_170_31_9_91 2 665
private def sub_170_31_9_93 : I2Cert := (L 13)
private theorem ok_sub_170_31_9_93 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_92 sub_170_31_9_93 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_95 := splitOut cur_170_31_9_91 2 665
private def cur_170_31_9_96 := splitIn cur_170_31_9_95 1 9
private def sub_170_31_9_97 : I2Cert := (L 13)
private theorem ok_sub_170_31_9_97 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_96 sub_170_31_9_97 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_99 := splitOut cur_170_31_9_95 1 9
private def cur_170_31_9_100 := splitIn cur_170_31_9_99 0 4505
private def sub_170_31_9_101 : I2Cert := (S 1 2 (L 13) (S 3 12691 (S 2 17 (S 1 1 (S 4 1 (S 3 97 (L 13) (L 11)) (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 13) (L 11))) (L 13))) (L 13)) (S 2 2 (L 13) (S 1 1 (S 4 1 (S 3 97 (L 13) (L 13)) (L 13)) (L 13)))) (S 2 17 (S 3 98 (S 1 1 (L 13) (L 13)) (L 13)) (S 2 2 (L 13) (S 3 98 (S 1 1 (L 13) (L 13)) (L 13))))))
private theorem ok_sub_170_31_9_101 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_100 sub_170_31_9_101 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_103 := splitOut cur_170_31_9_99 0 4505
private def sub_170_31_9_104 : I2Cert := (S 1 2 (E [63,31,31,31,31,63,31,31,63,31,31,31,31,31,61]) (S 3 12691 (S 2 17 (S 0 97 (S 1 1 (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63])) (L 13)) (S 0 97 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 1 1 (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63])) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63]))) (L 13))) (S 2 17 (L 13) (S 0 97 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 1 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,61]) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63])) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (L 13)))))
private theorem ok_sub_170_31_9_104 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_103 sub_170_31_9_104 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_106 := splitOut cur_170_31_9_90 4 11
private def cur_170_31_9_107 := splitIn cur_170_31_9_106 2 665
private def sub_170_31_9_108 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_108 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_107 sub_170_31_9_108 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_110 := splitOut cur_170_31_9_106 2 665
private def cur_170_31_9_111 := splitIn cur_170_31_9_110 1 9
private def sub_170_31_9_112 : I2Cert := (S 0 4505 (S 3 12691 (S 4 4 (L 13) (L 13)) (L 13)) (S 3 12691 (S 4 4 (L 13) (L 13)) (L 13)))
private theorem ok_sub_170_31_9_112 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_111 sub_170_31_9_112 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_114 := splitOut cur_170_31_9_110 1 9
private def cur_170_31_9_115 := splitIn cur_170_31_9_114 0 4505
private def sub_170_31_9_116 : I2Cert := (S 1 2 (L 13) (S 3 12691 (S 4 4 (L 13) (S 2 17 (S 1 1 (S 3 97 (S 0 13 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 0 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63])))) (S 4 2 (L 13) (S 2 1 (L 13) (L 11)))) (L 13)) (L 13)) (L 13))) (S 4 4 (L 13) (S 2 17 (S 3 98 (S 1 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (S 4 2 (L 13) (L 13))) (L 13)) (L 13)) (L 13)))))
private theorem ok_sub_170_31_9_116 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_115 sub_170_31_9_116 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_118 := splitOut cur_170_31_9_114 0 4505
private def sub_170_31_9_119 : I2Cert := (S 1 2 (L 13) (S 3 12691 (S 4 4 (L 13) (S 2 17 (S 0 97 (S 1 1 (S 3 97 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,61])) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63])) (S 1 1 (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63]))) (L 13))) (S 4 4 (L 13) (S 2 17 (S 0 97 (S 3 98 (S 1 1 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (L 13)) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63])) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (L 13)) (L 13)))))
private theorem ok_sub_170_31_9_119 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_118 sub_170_31_9_119 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_121 := splitOut cur_170_31_9_9 1 336271
private def cur_170_31_9_122 := splitIn cur_170_31_9_121 2 336271
private def sub_170_31_9_123 : I2Cert := (S 0 66263137 (S 3 264706145 (S 0 6442 (S 2 275 (L 11) (S 3 14666 (L 15) (L 15))) (S 2 275 (E [63,63,31,95,63,95,63,63,31,91]) (S 3 14666 (L 15) (E [63,31,31,31,31,63,63,63,63,31,63,31,31,31,91])))) (S 0 6442 (L 15) (L 15))) (S 3 264706145 (S 2 275 (L 11) (S 3 14666 (L 11) (L 11))) (L 15)))
private theorem ok_sub_170_31_9_123 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_122 sub_170_31_9_123 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_125 := splitOut cur_170_31_9_121 2 336271
private def cur_170_31_9_126 := splitIn cur_170_31_9_125 0 66263137
private def cur_170_31_9_127 := splitIn cur_170_31_9_126 3 264706145
private def cur_170_31_9_128 := splitIn cur_170_31_9_127 0 6442
private def sub_170_31_9_129 : I2Cert := (S 3 14666 (S 0 56 (S 4 1329 (S 3 104 (L 7) (L 15)) (S 3 104 (L 7) (L 15))) (E [63,31,63,95,63,95,63,63,31,95])) (S 0 56 (S 4 1329 (S 0 4 (L 15) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 0 4 (L 15) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (E [63,31,31,63,31,63,63,31,63,31,31,31,31,31,95])))
private theorem ok_sub_170_31_9_129 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_128 sub_170_31_9_129 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_131 := splitOut cur_170_31_9_127 0 6442
private def cur_170_31_9_132 := splitIn cur_170_31_9_131 3 14666
private def sub_170_31_9_133 : I2Cert := (S 4 1329 (S 3 104 (E [31,31,31,63,31,63,31,63,31,95]) (E [31,31,31,31,63,63,31,63,63,31,63,31,31,31,95])) (S 3 104 (E [31,31,31,63,31,63,31,63,31,95]) (E [31,31,31,31,63,63,31,63,63,31,63,31,31,31,95])))
private theorem ok_sub_170_31_9_133 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_132 sub_170_31_9_133 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_135 := splitOut cur_170_31_9_131 3 14666
private def cur_170_31_9_136 := splitIn cur_170_31_9_135 4 1329
private def sub_170_31_9_137 : I2Cert := (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])
private theorem ok_sub_170_31_9_137 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_136 sub_170_31_9_137 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_139 := splitOut cur_170_31_9_135 4 1329
private def cur_170_31_9_140 := splitIn cur_170_31_9_139 4 11
private def sub_170_31_9_141 : I2Cert := (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])
private theorem ok_sub_170_31_9_141 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_140 sub_170_31_9_141 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_143 := splitOut cur_170_31_9_139 4 11
private def cur_170_31_9_144 := splitIn cur_170_31_9_143 1 665
private def sub_170_31_9_145 : I2Cert := (S 2 665 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (S 4 4 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 17 (S 1 3 (S 3 41 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,63])) (S 3 41 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,95]))))
private theorem ok_sub_170_31_9_145 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_144 sub_170_31_9_145 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_147 := splitOut cur_170_31_9_143 1 665
private def sub_170_31_9_148 : I2Cert := (S 2 665 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (S 4 4 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 1 17 (S 2 17 (S 3 41 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,95])) (S 2 17 (S 1 2 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63]) (S 3 41 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 1 2 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63])))))
private theorem ok_sub_170_31_9_148 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_147 sub_170_31_9_148 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_150 := splitOut cur_170_31_9_126 3 264706145
private def cur_170_31_9_151 := splitIn cur_170_31_9_150 0 6442
private def sub_170_31_9_152 : I2Cert := (S 0 56 (S 4 1329 (S 0 4 (L 15) (L 15)) (S 0 4 (L 15) (L 15))) (E [63,31,31,63,31,63,63,31,63,31,31,31,31,31,95]))
private theorem ok_sub_170_31_9_152 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_151 sub_170_31_9_152 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_154 := splitOut cur_170_31_9_150 0 6442
private def cur_170_31_9_155 := splitIn cur_170_31_9_154 4 1329
private def cur_170_31_9_156 := splitIn cur_170_31_9_155 1 665
private def sub_170_31_9_157 : I2Cert := (S 2 665 (L 15) (S 3 12691 (S 2 17 (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (S 2 17 (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (L 15)) (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 1 3 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))))))))
private theorem ok_sub_170_31_9_157 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_156 sub_170_31_9_157 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_159 := splitOut cur_170_31_9_155 1 665
private def cur_170_31_9_160 := splitIn cur_170_31_9_159 2 665
private def sub_170_31_9_161 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_161 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_160 sub_170_31_9_161 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_163 := splitOut cur_170_31_9_159 2 665
private def cur_170_31_9_164 := splitIn cur_170_31_9_163 3 12691
private def sub_170_31_9_165 : I2Cert := (S 1 17 (S 2 17 (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (S 2 17 (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))))
private theorem ok_sub_170_31_9_165 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_164 sub_170_31_9_165 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_167 := splitOut cur_170_31_9_163 3 12691
private def sub_170_31_9_168 : I2Cert := (S 1 17 (S 2 17 (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))))) (S 2 17 (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (L 15)) (S 4 24 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 1 2 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63])) (S 2 2 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]) (S 3 98 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,95,95]) (S 4 2 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]) (S 4 1 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63])))))))
private theorem ok_sub_170_31_9_168 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_167 sub_170_31_9_168 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_170 := splitOut cur_170_31_9_154 4 1329
private def cur_170_31_9_171 := splitIn cur_170_31_9_170 4 11
private def cur_170_31_9_172 := splitIn cur_170_31_9_171 1 665
private def cur_170_31_9_173 := splitIn cur_170_31_9_172 2 665
private def sub_170_31_9_174 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_174 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_173 sub_170_31_9_174 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_176 := splitOut cur_170_31_9_172 2 665
private def cur_170_31_9_177 := splitIn cur_170_31_9_176 3 12691
private def sub_170_31_9_178 : I2Cert := (S 2 17 (S 1 3 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))) (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))))) (S 1 3 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63])))) (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]))))))
private theorem ok_sub_170_31_9_178 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_177 sub_170_31_9_178 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_180 := splitOut cur_170_31_9_176 3 12691
private def sub_170_31_9_181 : I2Cert := (S 2 17 (L 15) (S 1 3 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))))
private theorem ok_sub_170_31_9_181 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_180 sub_170_31_9_181 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_183 := splitOut cur_170_31_9_171 1 665
private def cur_170_31_9_184 := splitIn cur_170_31_9_183 2 665
private def sub_170_31_9_185 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_185 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_184 sub_170_31_9_185 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_187 := splitOut cur_170_31_9_183 2 665
private def cur_170_31_9_188 := splitIn cur_170_31_9_187 3 12691
private def cur_170_31_9_189 := splitIn cur_170_31_9_188 1 17
private def sub_170_31_9_190 : I2Cert := (S 2 17 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))) (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,95])))))
private theorem ok_sub_170_31_9_190 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_189 sub_170_31_9_190 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_192 := splitOut cur_170_31_9_188 1 17
private def sub_170_31_9_193 : I2Cert := (S 2 17 (S 1 2 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))) (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63]))))) (S 1 2 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63])) (S 2 2 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]) (S 0 37 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,95,95]) (S 4 1 (S 3 97 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63])) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63]))))))
private theorem ok_sub_170_31_9_193 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_192 sub_170_31_9_193 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_195 := splitOut cur_170_31_9_187 3 12691
private def sub_170_31_9_196 : I2Cert := (S 1 17 (S 2 17 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,95]))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))) (S 2 17 (L 15) (S 1 2 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63])) (S 2 2 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]) (S 3 98 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,95,95]) (S 4 1 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,95,95]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]))))))
private theorem ok_sub_170_31_9_196 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_195 sub_170_31_9_196 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_198 := splitOut cur_170_31_9_170 4 11
private def cur_170_31_9_199 := splitIn cur_170_31_9_198 1 665
private def cur_170_31_9_200 := splitIn cur_170_31_9_199 2 665
private def sub_170_31_9_201 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_201 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_200 sub_170_31_9_201 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_203 := splitOut cur_170_31_9_199 2 665
private def cur_170_31_9_204 := splitIn cur_170_31_9_203 3 12691
private def sub_170_31_9_205 : I2Cert := (S 4 4 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 17 (S 1 3 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,95])))
private theorem ok_sub_170_31_9_205 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_204 sub_170_31_9_205 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_207 := splitOut cur_170_31_9_203 3 12691
private def sub_170_31_9_208 : I2Cert := (S 4 4 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 17 (S 1 3 (S 3 98 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 3 98 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (E [31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,63,31,31,31,31,95])))
private theorem ok_sub_170_31_9_208 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_207 sub_170_31_9_208 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_210 := splitOut cur_170_31_9_198 1 665
private def cur_170_31_9_211 := splitIn cur_170_31_9_210 2 665
private def sub_170_31_9_212 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_212 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_211 sub_170_31_9_212 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_214 := splitOut cur_170_31_9_210 2 665
private def cur_170_31_9_215 := splitIn cur_170_31_9_214 3 12691
private def sub_170_31_9_216 : I2Cert := (S 4 4 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 1 17 (S 2 17 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,95])) (S 2 17 (S 1 2 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63]) (S 0 37 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,95]) (S 3 97 (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,95])))) (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]))))
private theorem ok_sub_170_31_9_216 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_215 sub_170_31_9_216 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_218 := splitOut cur_170_31_9_214 3 12691
private def sub_170_31_9_219 : I2Cert := (S 4 4 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,63,31,31,31,31,63]) (S 1 17 (S 2 17 (S 3 98 (S 0 37 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (E [31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,63,31,31,31,31,95])) (S 2 17 (S 1 2 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63]) (S 3 98 (S 0 37 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 1 2 (S 2 1 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63])) (S 2 1 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,91]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63]))))) (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,63,31,31,31,31,63]))))
private theorem ok_sub_170_31_9_219 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_218 sub_170_31_9_219 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_221 := splitOut cur_170_31_9_125 0 66263137
private def cur_170_31_9_222 := splitIn cur_170_31_9_221 3 264706145
private def cur_170_31_9_223 := splitIn cur_170_31_9_222 3 14666
private def sub_170_31_9_224 : I2Cert := (S 4 1329 (S 3 104 (L 7) (L 15)) (S 3 104 (L 7) (L 15)))
private theorem ok_sub_170_31_9_224 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_223 sub_170_31_9_224 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_226 := splitOut cur_170_31_9_222 3 14666
private def cur_170_31_9_227 := splitIn cur_170_31_9_226 4 1329
private def sub_170_31_9_228 : I2Cert := (S 1 665 (S 2 665 (L 15) (S 0 4505 (S 2 17 (L 15) (S 4 24 (L 15) (L 15))) (L 15))) (S 2 665 (L 15) (S 0 4505 (S 1 17 (S 2 17 (L 15) (S 4 24 (L 13) (L 15))) (S 2 17 (L 15) (S 4 24 (L 15) (L 15)))) (L 15))))
private theorem ok_sub_170_31_9_228 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_227 sub_170_31_9_228 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_230 := splitOut cur_170_31_9_226 4 1329
private def cur_170_31_9_231 := splitIn cur_170_31_9_230 4 11
private def cur_170_31_9_232 := splitIn cur_170_31_9_231 1 665
private def cur_170_31_9_233 := splitIn cur_170_31_9_232 2 665
private def sub_170_31_9_234 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_234 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_233 sub_170_31_9_234 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_236 := splitOut cur_170_31_9_232 2 665
private def cur_170_31_9_237 := splitIn cur_170_31_9_236 0 4505
private def cur_170_31_9_238 := splitIn cur_170_31_9_237 2 17
private def sub_170_31_9_239 : I2Cert := (S 1 3 (S 3 41 (S 4 1 (L 11) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11)))) (L 15)) (S 3 41 (S 4 1 (L 15) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11)))) (L 15)))
private theorem ok_sub_170_31_9_239 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_238 sub_170_31_9_239 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_241 := splitOut cur_170_31_9_237 2 17
private def sub_170_31_9_242 : I2Cert := (S 1 3 (S 2 2 (L 15) (S 3 41 (S 4 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (L 13) (L 13))) (L 15)) (L 13))) (S 2 2 (L 15) (S 3 41 (S 4 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (L 15) (L 15))) (L 15)) (L 15))))
private theorem ok_sub_170_31_9_242 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_241 sub_170_31_9_242 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_244 := splitOut cur_170_31_9_236 0 4505
private def sub_170_31_9_245 : I2Cert := (E [63,31,31,31,31,63,31,31,63,31,31,31,31,31,95])
private theorem ok_sub_170_31_9_245 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_244 sub_170_31_9_245 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_247 := splitOut cur_170_31_9_231 1 665
private def cur_170_31_9_248 := splitIn cur_170_31_9_247 2 665
private def sub_170_31_9_249 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_249 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_248 sub_170_31_9_249 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_251 := splitOut cur_170_31_9_247 2 665
private def cur_170_31_9_252 := splitIn cur_170_31_9_251 0 4505
private def cur_170_31_9_253 := splitIn cur_170_31_9_252 1 17
private def sub_170_31_9_254 : I2Cert := (S 2 17 (S 3 41 (S 4 1 (L 15) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11)))) (L 15)) (S 2 2 (L 15) (S 3 41 (S 4 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (L 15) (L 13))) (L 15)) (L 15))))
private theorem ok_sub_170_31_9_254 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_253 sub_170_31_9_254 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_256 := splitOut cur_170_31_9_252 1 17
private def sub_170_31_9_257 : I2Cert := (S 2 17 (S 1 2 (S 3 41 (S 4 1 (L 11) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11)))) (L 15)) (S 3 41 (S 4 1 (L 15) (L 15)) (L 15))) (S 1 2 (S 2 2 (L 15) (L 15)) (S 2 2 (L 15) (S 3 41 (S 4 1 (L 15) (L 15)) (L 15)))))
private theorem ok_sub_170_31_9_257 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_256 sub_170_31_9_257 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_259 := splitOut cur_170_31_9_251 0 4505
private def sub_170_31_9_260 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_260 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_259 sub_170_31_9_260 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_262 := splitOut cur_170_31_9_230 4 11
private def cur_170_31_9_263 := splitIn cur_170_31_9_262 1 665
private def sub_170_31_9_264 : I2Cert := (S 2 665 (L 15) (S 0 4505 (S 4 4 (L 15) (S 2 17 (S 1 3 (S 3 41 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (L 15)) (S 3 41 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (L 15))) (L 15))) (S 4 4 (L 15) (S 2 17 (E [63,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (L 15)))))
private theorem ok_sub_170_31_9_264 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_263 sub_170_31_9_264 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_266 := splitOut cur_170_31_9_262 1 665
private def cur_170_31_9_267 := splitIn cur_170_31_9_266 2 665
private def sub_170_31_9_268 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_268 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_267 sub_170_31_9_268 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_270 := splitOut cur_170_31_9_266 2 665
private def cur_170_31_9_271 := splitIn cur_170_31_9_270 0 4505
private def sub_170_31_9_272 : I2Cert := (S 4 4 (L 15) (S 1 17 (S 2 17 (S 3 41 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (L 15)) (L 15)) (S 2 17 (S 1 2 (L 15) (S 3 41 (S 0 13 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,91]) (S 4 2 (L 15) (S 1 2 (L 15) (L 15)))) (L 15))) (L 15))))
private theorem ok_sub_170_31_9_272 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_271 sub_170_31_9_272 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_274 := splitOut cur_170_31_9_270 0 4505
private def sub_170_31_9_275 : I2Cert := (S 4 4 (L 15) (S 1 17 (S 2 17 (E [63,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (L 15)) (S 2 17 (L 15) (L 15))))
private theorem ok_sub_170_31_9_275 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_274 sub_170_31_9_275 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_277 := splitOut cur_170_31_9_221 3 264706145
private def cur_170_31_9_278 := splitIn cur_170_31_9_277 4 1329
private def cur_170_31_9_279 := splitIn cur_170_31_9_278 1 665
private def cur_170_31_9_280 := splitIn cur_170_31_9_279 2 665
private def sub_170_31_9_281 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_281 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_280 sub_170_31_9_281 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_283 := splitOut cur_170_31_9_279 2 665
private def cur_170_31_9_284 := splitIn cur_170_31_9_283 0 4505
private def cur_170_31_9_285 := splitIn cur_170_31_9_284 3 12691
private def sub_170_31_9_286 : I2Cert := (S 2 17 (S 4 24 (L 15) (S 1 3 (S 4 2 (L 13) (S 3 97 (L 15) (L 11))) (S 4 2 (L 15) (S 3 97 (L 15) (L 11))))) (S 4 24 (L 15) (S 1 3 (S 2 2 (L 15) (S 4 2 (L 13) (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (L 13) (L 15))) (L 13)))) (S 2 2 (L 15) (S 4 2 (L 15) (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (L 15) (L 15))) (L 15)))))))
private theorem ok_sub_170_31_9_286 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_285 sub_170_31_9_286 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_288 := splitOut cur_170_31_9_284 3 12691
private def cur_170_31_9_289 := splitIn cur_170_31_9_288 2 17
private def sub_170_31_9_290 : I2Cert := (S 4 24 (L 11) (S 1 3 (S 3 98 (S 4 2 (L 11) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (L 11) (L 13)))) (L 11)) (S 3 98 (S 4 2 (L 11) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (L 11) (L 15)))) (L 11))))
private theorem ok_sub_170_31_9_290 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_289 sub_170_31_9_290 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_292 := splitOut cur_170_31_9_288 2 17
private def sub_170_31_9_293 : I2Cert := (S 4 24 (L 15) (S 1 3 (S 2 2 (L 13) (S 3 98 (S 4 2 (L 13) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (L 13) (L 13)))) (L 13))) (S 2 2 (L 15) (S 3 98 (S 4 2 (L 15) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (L 15) (L 15)))) (L 15)))))
private theorem ok_sub_170_31_9_293 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_292 sub_170_31_9_293 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_295 := splitOut cur_170_31_9_283 0 4505
private def sub_170_31_9_296 : I2Cert := (S 3 12691 (S 2 17 (S 4 24 (L 15) (L 15)) (S 4 24 (L 15) (S 0 97 (S 1 3 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))) (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))))) (L 15)))) (S 2 17 (L 15) (L 15)))
private theorem ok_sub_170_31_9_296 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_295 sub_170_31_9_296 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_298 := splitOut cur_170_31_9_278 1 665
private def cur_170_31_9_299 := splitIn cur_170_31_9_298 2 665
private def sub_170_31_9_300 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_300 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_299 sub_170_31_9_300 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_302 := splitOut cur_170_31_9_298 2 665
private def cur_170_31_9_303 := splitIn cur_170_31_9_302 0 4505
private def cur_170_31_9_304 := splitIn cur_170_31_9_303 3 12691
private def cur_170_31_9_305 := splitIn cur_170_31_9_304 1 17
private def sub_170_31_9_306 : I2Cert := (S 2 17 (S 4 24 (L 15) (S 4 2 (L 15) (S 3 97 (L 15) (L 11)))) (S 4 24 (L 13) (S 2 2 (L 15) (S 4 2 (L 15) (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (L 15) (L 15))) (L 13))))))
private theorem ok_sub_170_31_9_306 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_305 sub_170_31_9_306 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_308 := splitOut cur_170_31_9_304 1 17
private def sub_170_31_9_309 : I2Cert := (S 2 17 (S 4 24 (L 11) (S 1 2 (S 4 2 (L 15) (S 3 97 (L 15) (L 11))) (S 4 2 (L 15) (S 3 97 (L 15) (L 11))))) (S 4 24 (L 15) (S 1 2 (S 2 2 (L 15) (L 15)) (S 2 2 (L 15) (S 4 2 (L 15) (S 3 97 (L 15) (L 15)))))))
private theorem ok_sub_170_31_9_309 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_308 sub_170_31_9_309 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_311 := splitOut cur_170_31_9_303 3 12691
private def cur_170_31_9_312 := splitIn cur_170_31_9_311 1 17
private def sub_170_31_9_313 : I2Cert := (S 2 17 (S 4 24 (L 11) (S 3 98 (S 4 2 (L 11) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (L 11) (L 15)))) (L 11))) (S 4 24 (L 13) (S 2 2 (L 15) (S 3 98 (S 4 2 (L 13) (S 0 13 (L 13) (S 4 1 (L 13) (L 15)))) (L 13)))))
private theorem ok_sub_170_31_9_313 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_312 sub_170_31_9_313 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_315 := splitOut cur_170_31_9_311 1 17
private def sub_170_31_9_316 : I2Cert := (S 2 17 (S 4 24 (L 11) (S 1 2 (S 3 98 (S 4 2 (L 11) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (L 11) (L 15)))) (L 11)) (S 3 98 (S 4 2 (L 11) (S 0 13 (L 11) (S 4 1 (L 11) (L 15)))) (L 11)))) (S 4 24 (L 15) (S 1 2 (S 2 2 (L 15) (L 15)) (S 2 2 (L 15) (S 3 98 (S 4 2 (L 15) (S 0 13 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,95,95]) (S 4 1 (L 15) (L 15)))) (L 15))))))
private theorem ok_sub_170_31_9_316 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_315 sub_170_31_9_316 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_318 := splitOut cur_170_31_9_302 0 4505
private def cur_170_31_9_319 := splitIn cur_170_31_9_318 3 12691
private def sub_170_31_9_320 : I2Cert := (S 1 17 (S 2 17 (S 4 24 (L 15) (L 15)) (S 4 24 (L 15) (S 0 97 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))) (L 15)))) (S 2 17 (S 4 24 (L 15) (L 15)) (S 4 24 (L 15) (S 0 97 (S 1 2 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63])) (S 2 2 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]) (S 4 2 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]) (S 3 97 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]))))) (L 15)))))
private theorem ok_sub_170_31_9_320 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_319 sub_170_31_9_320 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_322 := splitOut cur_170_31_9_318 3 12691
private def sub_170_31_9_323 : I2Cert := (S 1 17 (S 2 17 (L 15) (L 15)) (S 2 17 (L 15) (L 15)))
private theorem ok_sub_170_31_9_323 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_322 sub_170_31_9_323 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_325 := splitOut cur_170_31_9_277 4 1329
private def cur_170_31_9_326 := splitIn cur_170_31_9_325 4 11
private def cur_170_31_9_327 := splitIn cur_170_31_9_326 1 665
private def cur_170_31_9_328 := splitIn cur_170_31_9_327 2 665
private def sub_170_31_9_329 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_329 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_328 sub_170_31_9_329 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_331 := splitOut cur_170_31_9_327 2 665
private def cur_170_31_9_332 := splitIn cur_170_31_9_331 0 4505
private def cur_170_31_9_333 := splitIn cur_170_31_9_332 3 12691
private def cur_170_31_9_334 := splitIn cur_170_31_9_333 2 17
private def sub_170_31_9_335 : I2Cert := (S 1 3 (S 4 1 (S 3 97 (L 15) (L 11)) (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11))) (L 15))) (S 4 1 (S 3 97 (L 15) (L 11)) (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11))) (L 15))))
private theorem ok_sub_170_31_9_335 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_334 sub_170_31_9_335 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_337 := splitOut cur_170_31_9_333 2 17
private def sub_170_31_9_338 : I2Cert := (S 1 3 (S 2 2 (L 15) (S 4 1 (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (L 15) (L 13))) (L 13)) (L 15))) (S 2 2 (L 15) (S 4 1 (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (L 15) (L 15))) (L 15)) (L 15))))
private theorem ok_sub_170_31_9_338 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_337 sub_170_31_9_338 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_340 := splitOut cur_170_31_9_332 3 12691
private def cur_170_31_9_341 := splitIn cur_170_31_9_340 2 17
private def sub_170_31_9_342 : I2Cert := (S 1 3 (S 3 98 (S 4 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 11) (L 11))) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11)))) (L 15)) (S 3 98 (S 4 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11))) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11)))) (L 15)))
private theorem ok_sub_170_31_9_342 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_341 sub_170_31_9_342 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_344 := splitOut cur_170_31_9_340 2 17
private def sub_170_31_9_345 : I2Cert := (S 1 3 (S 2 2 (L 15) (S 3 98 (S 4 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (L 13) (L 13))) (L 15)) (L 13))) (S 2 2 (L 15) (S 3 98 (S 4 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (L 15) (L 15))) (L 15)) (L 15))))
private theorem ok_sub_170_31_9_345 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_344 sub_170_31_9_345 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_347 := splitOut cur_170_31_9_331 0 4505
private def cur_170_31_9_348 := splitIn cur_170_31_9_347 3 12691
private def sub_170_31_9_349 : I2Cert := (S 2 17 (S 0 97 (S 1 3 (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))) (L 15)) (S 0 97 (S 1 3 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [63,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]))) (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63])))) (L 15)))
private theorem ok_sub_170_31_9_349 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_348 sub_170_31_9_349 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_351 := splitOut cur_170_31_9_347 3 12691
private def sub_170_31_9_352 : I2Cert := (S 2 17 (L 15) (S 0 97 (S 1 3 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63])) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63])) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))) (L 15)))
private theorem ok_sub_170_31_9_352 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_351 sub_170_31_9_352 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_354 := splitOut cur_170_31_9_326 1 665
private def cur_170_31_9_355 := splitIn cur_170_31_9_354 2 665
private def sub_170_31_9_356 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_356 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_355 sub_170_31_9_356 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_358 := splitOut cur_170_31_9_354 2 665
private def cur_170_31_9_359 := splitIn cur_170_31_9_358 0 4505
private def cur_170_31_9_360 := splitIn cur_170_31_9_359 3 12691
private def cur_170_31_9_361 := splitIn cur_170_31_9_360 1 17
private def sub_170_31_9_362 : I2Cert := (S 2 17 (S 4 1 (S 3 97 (L 15) (L 11)) (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11))) (L 15))) (S 2 2 (L 15) (S 4 1 (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (L 15) (L 15))) (L 13)) (L 15))))
private theorem ok_sub_170_31_9_362 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_361 sub_170_31_9_362 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_364 := splitOut cur_170_31_9_360 1 17
private def sub_170_31_9_365 : I2Cert := (S 2 17 (S 1 2 (S 4 1 (S 3 97 (L 15) (L 11)) (S 3 97 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11))) (L 15))) (S 4 1 (S 3 97 (L 15) (L 11)) (S 3 97 (L 15) (L 15)))) (S 1 2 (S 2 2 (L 15) (L 15)) (S 2 2 (L 15) (S 4 1 (S 3 97 (L 15) (L 15)) (L 15)))))
private theorem ok_sub_170_31_9_365 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_364 sub_170_31_9_365 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_367 := splitOut cur_170_31_9_359 3 12691
private def cur_170_31_9_368 := splitIn cur_170_31_9_367 1 17
private def sub_170_31_9_369 : I2Cert := (S 2 17 (S 3 98 (S 4 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 13) (L 11))) (S 0 13 (L 15) (S 2 1 (L 15) (L 11)))) (L 15)) (S 2 2 (L 15) (S 3 98 (S 4 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 2 (L 13) (L 13))) (L 15)) (L 15))))
private theorem ok_sub_170_31_9_369 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_368 sub_170_31_9_369 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_371 := splitOut cur_170_31_9_367 1 17
private def cur_170_31_9_372 := splitIn cur_170_31_9_371 2 17
private def sub_170_31_9_373 : I2Cert := (S 1 2 (S 3 98 (S 4 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 11) (L 11))) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (L 15) (L 11)))) (L 15)) (S 3 98 (S 4 1 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 1 2 (L 11) (S 2 1 (L 11) (L 11)))) (S 0 13 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,95]) (S 1 2 (L 15) (S 2 1 (L 15) (L 11))))) (L 15)))
private theorem ok_sub_170_31_9_373 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_372 sub_170_31_9_373 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_375 := splitOut cur_170_31_9_371 2 17
private def sub_170_31_9_376 : I2Cert := (S 1 2 (S 2 2 (L 15) (L 15)) (S 2 2 (L 15) (S 3 98 (S 4 1 (S 0 13 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,95,95]) (S 1 2 (L 15) (S 2 2 (L 15) (L 15)))) (L 15)) (L 15))))
private theorem ok_sub_170_31_9_376 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_375 sub_170_31_9_376 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_378 := splitOut cur_170_31_9_358 0 4505
private def cur_170_31_9_379 := splitIn cur_170_31_9_378 3 12691
private def cur_170_31_9_380 := splitIn cur_170_31_9_379 1 17
private def sub_170_31_9_381 : I2Cert := (S 2 17 (S 0 97 (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (L 15)) (S 0 97 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 4 1 (L 15) (E [63,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,95]))) (L 15)))
private theorem ok_sub_170_31_9_381 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_380 sub_170_31_9_381 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_383 := splitOut cur_170_31_9_379 1 17
private def sub_170_31_9_384 : I2Cert := (S 2 17 (S 0 97 (S 1 2 (S 4 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (S 4 1 (L 15) (S 3 97 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63])))) (L 15)) (S 0 97 (S 1 2 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63])) (S 2 2 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]) (S 4 1 (E [63,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,95,95]) (E [63,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63])))) (L 15)))
private theorem ok_sub_170_31_9_384 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_383 sub_170_31_9_384 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_386 := splitOut cur_170_31_9_378 3 12691
private def sub_170_31_9_387 : I2Cert := (S 1 17 (S 2 17 (L 15) (S 0 97 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 3 98 (S 4 1 (L 15) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,95])) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (L 15))) (S 2 17 (L 15) (S 0 97 (S 1 2 (S 2 2 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63])) (S 2 2 (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63]) (S 3 98 (S 4 1 (E [63,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,95,95]) (E [63,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63])) (E [31,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,31,31,63,63])))) (L 15))))
private theorem ok_sub_170_31_9_387 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_386 sub_170_31_9_387 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_389 := splitOut cur_170_31_9_325 4 11
private def cur_170_31_9_390 := splitIn cur_170_31_9_389 1 665
private def cur_170_31_9_391 := splitIn cur_170_31_9_390 2 665
private def sub_170_31_9_392 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_392 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_391 sub_170_31_9_392 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_394 := splitOut cur_170_31_9_390 2 665
private def cur_170_31_9_395 := splitIn cur_170_31_9_394 0 4505
private def cur_170_31_9_396 := splitIn cur_170_31_9_395 3 12691
private def cur_170_31_9_397 := splitIn cur_170_31_9_396 4 4
private def sub_170_31_9_398 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_398 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_397 sub_170_31_9_398 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_400 := splitOut cur_170_31_9_396 4 4
private def cur_170_31_9_401 := splitIn cur_170_31_9_400 2 17
private def sub_170_31_9_402 : I2Cert := (S 1 3 (S 3 97 (S 0 13 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 0 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63])))) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (S 4 2 (L 15) (L 15)))) (S 3 97 (S 0 13 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 0 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63])))) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (S 4 2 (L 15) (L 15)))))
private theorem ok_sub_170_31_9_402 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_401 sub_170_31_9_402 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_404 := splitOut cur_170_31_9_400 2 17
private def sub_170_31_9_405 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_405 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_404 sub_170_31_9_405 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_407 := splitOut cur_170_31_9_395 3 12691
private def sub_170_31_9_408 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 1 3 (S 3 98 (S 0 13 (L 15) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (L 15)) (S 3 98 (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (L 15))) (L 15)))
private theorem ok_sub_170_31_9_408 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_407 sub_170_31_9_408 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_410 := splitOut cur_170_31_9_394 0 4505
private def cur_170_31_9_411 := splitIn cur_170_31_9_410 3 12691
private def sub_170_31_9_412 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 0 97 (S 1 3 (S 3 97 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91])) (S 3 97 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]))) (S 1 3 (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 3 97 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])))) (L 15)))
private theorem ok_sub_170_31_9_412 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_411 sub_170_31_9_412 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_414 := splitOut cur_170_31_9_410 3 12691
private def sub_170_31_9_415 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 0 97 (S 1 3 (S 3 98 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 3 98 (S 4 2 (E [31,31,31,31,31,63,31,63,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (L 15)) (L 15)))
private theorem ok_sub_170_31_9_415 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_414 sub_170_31_9_415 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_417 := splitOut cur_170_31_9_389 1 665
private def cur_170_31_9_418 := splitIn cur_170_31_9_417 2 665
private def sub_170_31_9_419 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_419 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_418 sub_170_31_9_419 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_421 := splitOut cur_170_31_9_417 2 665
private def cur_170_31_9_422 := splitIn cur_170_31_9_421 0 4505
private def cur_170_31_9_423 := splitIn cur_170_31_9_422 3 12691
private def cur_170_31_9_424 := splitIn cur_170_31_9_423 4 4
private def sub_170_31_9_425 : I2Cert := (L 15)
private theorem ok_sub_170_31_9_425 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_424 sub_170_31_9_425 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_427 := splitOut cur_170_31_9_423 4 4
private def cur_170_31_9_428 := splitIn cur_170_31_9_427 1 17
private def sub_170_31_9_429 : I2Cert := (S 2 17 (S 3 97 (S 0 13 (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 0 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63])))) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (S 0 13 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91]) (S 4 2 (L 15) (L 15)))) (L 15))
private theorem ok_sub_170_31_9_429 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_428 sub_170_31_9_429 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_431 := splitOut cur_170_31_9_427 1 17
private def sub_170_31_9_432 : I2Cert := (S 2 17 (S 1 2 (L 15) (S 3 97 (S 0 13 (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 1 2 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63]) (S 0 1 (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,95]) (S 2 1 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63]))))) (S 4 2 (L 15) (S 1 2 (L 15) (S 2 1 (L 15) (L 11))))) (S 0 13 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,91]) (S 4 2 (L 15) (L 15))))) (L 15))
private theorem ok_sub_170_31_9_432 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_431 sub_170_31_9_432 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_434 := splitOut cur_170_31_9_422 3 12691
private def sub_170_31_9_435 : I2Cert := (S 4 4 (L 15) (S 1 17 (S 2 17 (S 3 98 (S 0 13 (L 15) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (L 15)) (L 15)) (S 2 17 (S 1 2 (L 15) (S 3 98 (S 0 13 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,91]) (S 4 2 (L 15) (S 1 2 (S 2 1 (L 15) (L 11)) (S 2 1 (L 15) (L 11))))) (L 15))) (L 15))))
private theorem ok_sub_170_31_9_435 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_434 sub_170_31_9_435 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_437 := splitOut cur_170_31_9_421 0 4505
private def cur_170_31_9_438 := splitIn cur_170_31_9_437 3 12691
private def sub_170_31_9_439 : I2Cert := (S 4 4 (L 15) (S 1 17 (S 2 17 (S 0 97 (S 3 97 (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,91])) (S 3 97 (L 15) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95]))) (L 15)) (S 2 17 (S 0 97 (S 1 2 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63]) (S 3 97 (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 1 2 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63])))) (E [63,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,91]))) (S 1 2 (L 15) (S 3 97 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,95])))) (L 15))))
private theorem ok_sub_170_31_9_439 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_438 sub_170_31_9_439 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_9_441 := splitOut cur_170_31_9_437 3 12691
private def sub_170_31_9_442 : I2Cert := (S 4 4 (L 15) (S 1 17 (S 2 17 (S 0 97 (S 3 98 (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (L 15) (E [31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))) (L 15)) (L 15)) (L 15)) (S 2 17 (S 0 97 (S 1 2 (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63]) (S 3 98 (S 4 2 (E [31,31,31,31,31,63,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 1 2 (S 2 1 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63])) (S 2 1 (E [63,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,95]) (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63]))) (L 15)) (L 15))))
private theorem ok_sub_170_31_9_442 : checkI2Cert booksS2 bp_170_31_9 [1, 2, 4, 8, 16] cur_170_31_9_441 sub_170_31_9_442 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_9 : I2Cert := (S 4 2690591 (S 1 336271 sub_170_31_9_4 sub_170_31_9_7) (S 1 336271 (S 2 336271 sub_170_31_9_12 (S 0 66263137 (S 3 264706145 (S 0 6442 sub_170_31_9_18 sub_170_31_9_21) (S 0 6442 sub_170_31_9_25 (S 1 275 sub_170_31_9_29 (S 4 1329 sub_170_31_9_33 (S 4 11 sub_170_31_9_37 sub_170_31_9_40))))) (S 3 264706145 (S 1 275 sub_170_31_9_45 (S 3 14666 sub_170_31_9_49 (S 4 1329 sub_170_31_9_53 (S 4 11 sub_170_31_9_57 sub_170_31_9_60)))) (S 1 275 sub_170_31_9_64 (S 4 1329 (S 2 665 sub_170_31_9_69 (S 1 9 sub_170_31_9_73 (S 0 4505 (S 1 2 sub_170_31_9_78 (S 3 12691 sub_170_31_9_82 sub_170_31_9_85)) sub_170_31_9_88))) (S 4 11 (S 2 665 sub_170_31_9_93 (S 1 9 sub_170_31_9_97 (S 0 4505 sub_170_31_9_101 sub_170_31_9_104))) (S 2 665 sub_170_31_9_108 (S 1 9 sub_170_31_9_112 (S 0 4505 sub_170_31_9_116 sub_170_31_9_119))))))))) (S 2 336271 sub_170_31_9_123 (S 0 66263137 (S 3 264706145 (S 0 6442 sub_170_31_9_129 (S 3 14666 sub_170_31_9_133 (S 4 1329 sub_170_31_9_137 (S 4 11 sub_170_31_9_141 (S 1 665 sub_170_31_9_145 sub_170_31_9_148))))) (S 0 6442 sub_170_31_9_152 (S 4 1329 (S 1 665 sub_170_31_9_157 (S 2 665 sub_170_31_9_161 (S 3 12691 sub_170_31_9_165 sub_170_31_9_168))) (S 4 11 (S 1 665 (S 2 665 sub_170_31_9_174 (S 3 12691 sub_170_31_9_178 sub_170_31_9_181)) (S 2 665 sub_170_31_9_185 (S 3 12691 (S 1 17 sub_170_31_9_190 sub_170_31_9_193) sub_170_31_9_196))) (S 1 665 (S 2 665 sub_170_31_9_201 (S 3 12691 sub_170_31_9_205 sub_170_31_9_208)) (S 2 665 sub_170_31_9_212 (S 3 12691 sub_170_31_9_216 sub_170_31_9_219))))))) (S 3 264706145 (S 3 14666 sub_170_31_9_224 (S 4 1329 sub_170_31_9_228 (S 4 11 (S 1 665 (S 2 665 sub_170_31_9_234 (S 0 4505 (S 2 17 sub_170_31_9_239 sub_170_31_9_242) sub_170_31_9_245)) (S 2 665 sub_170_31_9_249 (S 0 4505 (S 1 17 sub_170_31_9_254 sub_170_31_9_257) sub_170_31_9_260))) (S 1 665 sub_170_31_9_264 (S 2 665 sub_170_31_9_268 (S 0 4505 sub_170_31_9_272 sub_170_31_9_275)))))) (S 4 1329 (S 1 665 (S 2 665 sub_170_31_9_281 (S 0 4505 (S 3 12691 sub_170_31_9_286 (S 2 17 sub_170_31_9_290 sub_170_31_9_293)) sub_170_31_9_296)) (S 2 665 sub_170_31_9_300 (S 0 4505 (S 3 12691 (S 1 17 sub_170_31_9_306 sub_170_31_9_309) (S 1 17 sub_170_31_9_313 sub_170_31_9_316)) (S 3 12691 sub_170_31_9_320 sub_170_31_9_323)))) (S 4 11 (S 1 665 (S 2 665 sub_170_31_9_329 (S 0 4505 (S 3 12691 (S 2 17 sub_170_31_9_335 sub_170_31_9_338) (S 2 17 sub_170_31_9_342 sub_170_31_9_345)) (S 3 12691 sub_170_31_9_349 sub_170_31_9_352))) (S 2 665 sub_170_31_9_356 (S 0 4505 (S 3 12691 (S 1 17 sub_170_31_9_362 sub_170_31_9_365) (S 1 17 sub_170_31_9_369 (S 2 17 sub_170_31_9_373 sub_170_31_9_376))) (S 3 12691 (S 1 17 sub_170_31_9_381 sub_170_31_9_384) sub_170_31_9_387)))) (S 1 665 (S 2 665 sub_170_31_9_392 (S 0 4505 (S 3 12691 (S 4 4 sub_170_31_9_398 (S 2 17 sub_170_31_9_402 sub_170_31_9_405)) sub_170_31_9_408) (S 3 12691 sub_170_31_9_412 sub_170_31_9_415))) (S 2 665 sub_170_31_9_419 (S 0 4505 (S 3 12691 (S 4 4 sub_170_31_9_425 (S 1 17 sub_170_31_9_429 sub_170_31_9_432)) sub_170_31_9_435) (S 3 12691 sub_170_31_9_439 sub_170_31_9_442)))))))))))
private theorem ok_170_31_9 : checkEntry [1, 2, 4, 8, 16] 31 9 c_170_31_9 = true := (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_4 ok_sub_170_31_9_7) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_12 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_18 ok_sub_170_31_9_21) (checkI2Cert_S ok_sub_170_31_9_25 (checkI2Cert_S ok_sub_170_31_9_29 (checkI2Cert_S ok_sub_170_31_9_33 (checkI2Cert_S ok_sub_170_31_9_37 ok_sub_170_31_9_40))))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_45 (checkI2Cert_S ok_sub_170_31_9_49 (checkI2Cert_S ok_sub_170_31_9_53 (checkI2Cert_S ok_sub_170_31_9_57 ok_sub_170_31_9_60)))) (checkI2Cert_S ok_sub_170_31_9_64 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_69 (checkI2Cert_S ok_sub_170_31_9_73 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_78 (checkI2Cert_S ok_sub_170_31_9_82 ok_sub_170_31_9_85)) ok_sub_170_31_9_88))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_93 (checkI2Cert_S ok_sub_170_31_9_97 (checkI2Cert_S ok_sub_170_31_9_101 ok_sub_170_31_9_104))) (checkI2Cert_S ok_sub_170_31_9_108 (checkI2Cert_S ok_sub_170_31_9_112 (checkI2Cert_S ok_sub_170_31_9_116 ok_sub_170_31_9_119))))))))) (checkI2Cert_S ok_sub_170_31_9_123 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_129 (checkI2Cert_S ok_sub_170_31_9_133 (checkI2Cert_S ok_sub_170_31_9_137 (checkI2Cert_S ok_sub_170_31_9_141 (checkI2Cert_S ok_sub_170_31_9_145 ok_sub_170_31_9_148))))) (checkI2Cert_S ok_sub_170_31_9_152 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_157 (checkI2Cert_S ok_sub_170_31_9_161 (checkI2Cert_S ok_sub_170_31_9_165 ok_sub_170_31_9_168))) (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_174 (checkI2Cert_S ok_sub_170_31_9_178 ok_sub_170_31_9_181)) (checkI2Cert_S ok_sub_170_31_9_185 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_190 ok_sub_170_31_9_193) ok_sub_170_31_9_196))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_201 (checkI2Cert_S ok_sub_170_31_9_205 ok_sub_170_31_9_208)) (checkI2Cert_S ok_sub_170_31_9_212 (checkI2Cert_S ok_sub_170_31_9_216 ok_sub_170_31_9_219))))))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_224 (checkI2Cert_S ok_sub_170_31_9_228 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_234 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_239 ok_sub_170_31_9_242) ok_sub_170_31_9_245)) (checkI2Cert_S ok_sub_170_31_9_249 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_254 ok_sub_170_31_9_257) ok_sub_170_31_9_260))) (checkI2Cert_S ok_sub_170_31_9_264 (checkI2Cert_S ok_sub_170_31_9_268 (checkI2Cert_S ok_sub_170_31_9_272 ok_sub_170_31_9_275)))))) (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_281 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_286 (checkI2Cert_S ok_sub_170_31_9_290 ok_sub_170_31_9_293)) ok_sub_170_31_9_296)) (checkI2Cert_S ok_sub_170_31_9_300 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_306 ok_sub_170_31_9_309) (checkI2Cert_S ok_sub_170_31_9_313 ok_sub_170_31_9_316)) (checkI2Cert_S ok_sub_170_31_9_320 ok_sub_170_31_9_323)))) (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_329 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_335 ok_sub_170_31_9_338) (checkI2Cert_S ok_sub_170_31_9_342 ok_sub_170_31_9_345)) (checkI2Cert_S ok_sub_170_31_9_349 ok_sub_170_31_9_352))) (checkI2Cert_S ok_sub_170_31_9_356 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_362 ok_sub_170_31_9_365) (checkI2Cert_S ok_sub_170_31_9_369 (checkI2Cert_S ok_sub_170_31_9_373 ok_sub_170_31_9_376))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_381 ok_sub_170_31_9_384) ok_sub_170_31_9_387)))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_392 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_398 (checkI2Cert_S ok_sub_170_31_9_402 ok_sub_170_31_9_405)) ok_sub_170_31_9_408) (checkI2Cert_S ok_sub_170_31_9_412 ok_sub_170_31_9_415))) (checkI2Cert_S ok_sub_170_31_9_419 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_9_425 (checkI2Cert_S ok_sub_170_31_9_429 ok_sub_170_31_9_432)) ok_sub_170_31_9_435) (checkI2Cert_S ok_sub_170_31_9_439 ok_sub_170_31_9_442)))))))))))
private def bp_170_31_10 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 10)
private def cur_170_31_10_0 := partCur [1, 2, 4, 8, 16] 31 10
private def cur_170_31_10_2 := splitIn cur_170_31_10_0 4 2690591
private def sub_170_31_10_3 : I2Cert := (L 15)
private theorem ok_sub_170_31_10_3 : checkI2Cert booksS2 bp_170_31_10 [1, 2, 4, 8, 16] cur_170_31_10_2 sub_170_31_10_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_10_5 := splitOut cur_170_31_10_0 4 2690591
private def cur_170_31_10_6 := splitIn cur_170_31_10_5 0 336271
private def sub_170_31_10_7 : I2Cert := (S 2 336271 (L 15) (S 3 264706145 (E [63,95,95,95,94]) (E [31,63,31,95,31,95,63,63,31,94])))
private theorem ok_sub_170_31_10_7 : checkI2Cert booksS2 bp_170_31_10 [1, 2, 4, 8, 16] cur_170_31_10_6 sub_170_31_10_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_10_9 := splitOut cur_170_31_10_5 0 336271
private def cur_170_31_10_10 := splitIn cur_170_31_10_9 2 336271
private def sub_170_31_10_11 : I2Cert := (S 3 264706145 (E [63,95,95,95,91]) (E [31,63,31,95,31,95,63,63,31,91]))
private theorem ok_sub_170_31_10_11 : checkI2Cert booksS2 bp_170_31_10 [1, 2, 4, 8, 16] cur_170_31_10_10 sub_170_31_10_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_10_13 := splitOut cur_170_31_10_9 2 336271
private def cur_170_31_10_14 := splitIn cur_170_31_10_13 3 264706145
private def sub_170_31_10_15 : I2Cert := (S 1 130488417 (S 3 14666 (S 1 6504 (S 4 1329 (E [63,63,95,63,79]) (S 3 104 (E [63,63,63,63,95]) (E [63,63,63,63,63,63,63,63,63,95]))) (L 15)) (E [31,63,63,63,31,63,63,63,31,95])) (S 3 14666 (S 4 1329 (E [31,63,31,63,31,63,31,63,31,79]) (S 3 104 (E [31,63,31,31,31,63,31,63,31,63]) (L 15))) (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,95])))
private theorem ok_sub_170_31_10_15 : checkI2Cert booksS2 bp_170_31_10 [1, 2, 4, 8, 16] cur_170_31_10_14 sub_170_31_10_15 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_10_17 := splitOut cur_170_31_10_13 3 264706145
private def cur_170_31_10_18 := splitIn cur_170_31_10_17 1 130488417
private def sub_170_31_10_19 : I2Cert := (S 1 6504 (S 4 1329 (E [31,63,31,63,31,63,63,63,31,79]) (S 1 56 (S 1 4 (E [31,63,31,63,31,63,31,31,31,63]) (L 15)) (S 4 11 (E [31,31,63,31,31,63,31,31,63,31,63,63,31,31,95]) (S 0 651 (E [31,31,63,31,31,63,31,31,63,31,63,63,31,31,94]) (S 2 665 (L 15) (S 3 12691 (S 4 4 (E [31,63,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,63]) (S 2 17 (L 15) (E [31,63,31,63,31,31,31,31,31,63,31,31,31,31,63,31,31,31,31,63]))) (E [31,31,63,31,31,63,31,31,63,31,63,63,31,31,94]))))))) (L 15))
private theorem ok_sub_170_31_10_19 : checkI2Cert booksS2 bp_170_31_10 [1, 2, 4, 8, 16] cur_170_31_10_18 sub_170_31_10_19 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_10_21 := splitOut cur_170_31_10_17 1 130488417
private def sub_170_31_10_22 : I2Cert := (S 4 1329 (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,79]) (S 4 11 (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,95]) (S 0 651 (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,94]) (S 2 665 (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,95]) (S 1 12691 (S 3 12691 (S 4 4 (E [31,63,31,31,63,31,31,31,31,63,31,31,31,31,63,31,31,31,31,63]) (S 2 17 (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,95]) (E [31,63,31,63,63,31,31,31,31,63,31,31,31,31,63,31,31,31,31,63]))) (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,94])) (S 3 12691 (S 4 4 (E [31,63,31,31,63,31,31,31,31,63,31,31,31,31,63,31,31,31,31,63]) (S 2 17 (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,95]) (L 15))) (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,94])))))))
private theorem ok_sub_170_31_10_22 : checkI2Cert booksS2 bp_170_31_10 [1, 2, 4, 8, 16] cur_170_31_10_21 sub_170_31_10_22 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_10 : I2Cert := (S 4 2690591 sub_170_31_10_3 (S 0 336271 sub_170_31_10_7 (S 2 336271 sub_170_31_10_11 (S 3 264706145 sub_170_31_10_15 (S 1 130488417 sub_170_31_10_19 sub_170_31_10_22)))))
private theorem ok_170_31_10 : checkEntry [1, 2, 4, 8, 16] 31 10 c_170_31_10 = true := (checkI2Cert_S ok_sub_170_31_10_3 (checkI2Cert_S ok_sub_170_31_10_7 (checkI2Cert_S ok_sub_170_31_10_11 (checkI2Cert_S ok_sub_170_31_10_15 (checkI2Cert_S ok_sub_170_31_10_19 ok_sub_170_31_10_22)))))
private def bp_170_31_11 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 11)
private def cur_170_31_11_0 := partCur [1, 2, 4, 8, 16] 31 11
private def cur_170_31_11_2 := splitIn cur_170_31_11_0 4 2690591
private def sub_170_31_11_3 : I2Cert := (S 2 336271 (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 4 1063 (E [63,63,59,63,47]) (S 0 6442 (L 11) (S 2 275 (S 3 14666 (E [63,63,63,63,59]) (E [63,63,63,63,63,95,63,63,59,91])) (S 3 14666 (E [63,63,63,63,47]) (E [63,63,63,63,63,95,63,63,59,91]))))) (E [31,63,63,63,31,63,31,63,31,47])) (S 1 130488417 (S 4 1063 (E [31,63,31,63,31,63,63,63,31,59]) (L 11)) (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,59]))) (S 3 264706145 (L 11) (L 11))) (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 4 1063 (E [63,63,47,63,47]) (S 0 6442 (E [63,95,95,95,79]) (E [63,63,63,95,63,95,63,95,47,79]))) (E [31,63,63,63,31,63,31,63,31,47])) (S 1 130488417 (S 4 1063 (E [31,63,31,63,31,63,63,63,31,47]) (S 0 6442 (E [31,63,31,63,31,63,63,63,31,79]) (E [31,63,63,31,63,63,31,63,63,63,63,63,31,47,79]))) (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,47]))) (S 3 264706145 (L 15) (L 15))))
private theorem ok_sub_170_31_11_3 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_2 sub_170_31_11_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_5 := splitOut cur_170_31_11_0 4 2690591
private def cur_170_31_11_6 := splitIn cur_170_31_11_5 2 336271
private def sub_170_31_11_7 : I2Cert := (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 0 6442 (S 2 275 (L 11) (S 3 14666 (L 11) (L 11))) (S 2 275 (E [63,63,63,63,63,95,63,63,63,91]) (S 3 14666 (E [63,63,63,63,63,95,63,63,63,91]) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,91])))) (S 0 6442 (S 2 275 (L 11) (S 3 14666 (L 11) (L 11))) (S 2 275 (E [31,63,63,63,63,63,31,63,63,31,63,63,31,63,59]) (S 3 14666 (E [31,63,31,63,63,31,31,63,63,31,63,63,31,63,59]) (E [31,63,31,31,63,31,31,31,31,63,63,63,31,31,63,31,31,31,31,59]))))) (S 1 130488417 (S 0 6442 (L 15) (E [63,31,63,63,31,63,63,31,63,63,63,63,63,31,91])) (L 15))) (S 3 264706145 (S 1 130488417 (S 2 275 (L 11) (S 3 14666 (L 11) (L 11))) (S 2 275 (L 11) (S 3 14666 (L 11) (L 11)))) (L 15)))
private theorem ok_sub_170_31_11_7 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_6 sub_170_31_11_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_9 := splitOut cur_170_31_11_5 2 336271
private def cur_170_31_11_10 := splitIn cur_170_31_11_9 0 66263137
private def cur_170_31_11_11 := splitIn cur_170_31_11_10 3 264706145
private def cur_170_31_11_12 := splitIn cur_170_31_11_11 1 130488417
private def cur_170_31_11_13 := splitIn cur_170_31_11_12 0 6442
private def sub_170_31_11_14 : I2Cert := (S 3 14666 (S 1 6504 (S 0 56 (S 4 1329 (S 3 104 (L 7) (L 15)) (S 3 104 (L 7) (L 15))) (E [63,31,63,63,63,95,63,95,31,95])) (L 15)) (S 1 6504 (S 0 56 (S 4 1329 (S 1 56 (S 0 4 (L 15) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 0 4 (L 15) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]))) (S 1 56 (S 0 4 (L 15) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 0 4 (L 15) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95])))) (E [63,31,31,63,31,63,63,31,63,31,63,31,31,31,95])) (L 15)))
private theorem ok_sub_170_31_11_14 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_13 sub_170_31_11_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_16 := splitOut cur_170_31_11_12 0 6442
private def sub_170_31_11_17 : I2Cert := (S 3 14666 (S 1 6504 (S 4 1329 (S 3 104 (E [63,31,31,63,31,63,63,63,31,95]) (E [63,31,31,63,63,63,31,63,63,31,63,31,31,31,95])) (S 3 104 (E [63,31,63,63,31,63,63,63,31,95]) (E [63,63,31,63,63,63,31,63,63,31,63,31,31,63,95]))) (E [31,31,31,31,63,31,31,63,63,63,63,63,31,31,63])) (S 1 6504 (S 4 1329 (E [63,31,63,63,63,63,31,31,63,31,63,63,31,31,95]) (S 1 56 (S 1 4 (E [31,31,31,31,31,31,31,31,63,31,31,31,31,31,63]) (L 15)) (S 4 11 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 2 665 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,59]) (S 4 4 (E [31,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]) (S 2 17 (S 3 41 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 1 4 (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63]) (S 4 2 (E [31,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))))) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63])) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))))))) (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,31,31,31,31,31,63])))
private theorem ok_sub_170_31_11_17 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_16 sub_170_31_11_17 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_19 := splitOut cur_170_31_11_11 1 130488417
private def cur_170_31_11_20 := splitIn cur_170_31_11_19 0 6442
private def sub_170_31_11_21 : I2Cert := (S 3 14666 (S 0 56 (S 4 1329 (S 3 104 (L 7) (L 15)) (S 3 104 (L 7) (L 15))) (E [31,63,31,31,31,31,31,63,63,31,63,63,31,31,95])) (S 0 56 (S 4 1329 (S 0 4 (L 15) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,95])) (S 0 4 (L 15) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,95]))) (E [31,63,31,31,31,31,31,31,31,63,31,63,31,31,31,31,31,31,31,95])))
private theorem ok_sub_170_31_11_21 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_20 sub_170_31_11_21 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_23 := splitOut cur_170_31_11_19 0 6442
private def cur_170_31_11_24 := splitIn cur_170_31_11_23 3 14666
private def sub_170_31_11_25 : I2Cert := (S 4 1329 (S 3 104 (E [31,31,31,31,31,31,31,31,63,31,63,63,31,31,63]) (E [31,31,31,31,31,63,31,31,31,31,63,63,31,31,63,31,31,31,31,63])) (S 3 104 (E [31,31,31,31,31,31,31,31,63,31,63,63,31,31,63]) (E [31,31,31,31,31,63,31,31,31,31,63,63,31,31,63,31,31,31,31,63])))
private theorem ok_sub_170_31_11_25 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_24 sub_170_31_11_25 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_27 := splitOut cur_170_31_11_23 3 14666
private def cur_170_31_11_28 := splitIn cur_170_31_11_27 4 1329
private def sub_170_31_11_29 : I2Cert := (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])
private theorem ok_sub_170_31_11_29 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_28 sub_170_31_11_29 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_31 := splitOut cur_170_31_11_27 4 1329
private def cur_170_31_11_32 := splitIn cur_170_31_11_31 4 11
private def sub_170_31_11_33 : I2Cert := (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])
private theorem ok_sub_170_31_11_33 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_32 sub_170_31_11_33 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_35 := splitOut cur_170_31_11_31 4 11
private def cur_170_31_11_36 := splitIn cur_170_31_11_35 2 665
private def sub_170_31_11_37 : I2Cert := (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,59])
private theorem ok_sub_170_31_11_37 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_36 sub_170_31_11_37 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_39 := splitOut cur_170_31_11_35 2 665
private def cur_170_31_11_40 := splitIn cur_170_31_11_39 1 12691
private def sub_170_31_11_41 : I2Cert := (S 4 4 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]) (S 2 17 (S 1 97 (S 3 41 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 1 4 (S 4 2 (E [31,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]) (S 2 1 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63]) (E [31,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,59])) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))
private theorem ok_sub_170_31_11_41 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_40 sub_170_31_11_41 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_43 := splitOut cur_170_31_11_39 1 12691
private def sub_170_31_11_44 : I2Cert := (S 4 4 (E [31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]) (S 2 17 (S 1 98 (S 3 41 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 2 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63])))) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,63])) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))
private theorem ok_sub_170_31_11_44 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_43 sub_170_31_11_44 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_46 := splitOut cur_170_31_11_10 3 264706145
private def cur_170_31_11_47 := splitIn cur_170_31_11_46 1 130488417
private def cur_170_31_11_48 := splitIn cur_170_31_11_47 0 6442
private def sub_170_31_11_49 : I2Cert := (S 1 6504 (S 0 56 (S 4 1329 (S 1 56 (S 0 4 (L 15) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 0 4 (L 15) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (S 1 56 (S 0 4 (L 15) (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,95])) (S 0 4 (L 15) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95])))) (E [63,31,31,63,31,63,63,31,95,31,31,31,31,31,95])) (L 15))
private theorem ok_sub_170_31_11_49 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_48 sub_170_31_11_49 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_51 := splitOut cur_170_31_11_47 0 6442
private def cur_170_31_11_52 := splitIn cur_170_31_11_51 1 6504
private def cur_170_31_11_53 := splitIn cur_170_31_11_52 4 1329
private def sub_170_31_11_54 : I2Cert := (S 1 56 (S 1 4 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,63]) (L 15)) (S 2 665 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,59]) (S 3 12691 (S 2 17 (S 4 24 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (S 4 24 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (S 2 17 (S 4 24 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,47])))))
private theorem ok_sub_170_31_11_54 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_53 sub_170_31_11_54 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_56 := splitOut cur_170_31_11_52 4 1329
private def cur_170_31_11_57 := splitIn cur_170_31_11_56 1 56
private def sub_170_31_11_58 : I2Cert := (S 1 4 (E [31,31,31,31,31,63,31,31,63,31,31,31,31,31,63]) (L 15))
private theorem ok_sub_170_31_11_58 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_57 sub_170_31_11_58 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_60 := splitOut cur_170_31_11_56 1 56
private def cur_170_31_11_61 := splitIn cur_170_31_11_60 4 11
private def sub_170_31_11_62 : I2Cert := (S 2 665 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,59]) (S 3 12691 (S 2 17 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 3 97 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63])))) (S 2 2 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 0 37 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 1 (S 3 97 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))))) (S 2 17 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 2 2 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 98 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))))))
private theorem ok_sub_170_31_11_62 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_61 sub_170_31_11_62 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_64 := splitOut cur_170_31_11_60 4 11
private def sub_170_31_11_65 : I2Cert := (S 2 665 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,59]) (S 3 12691 (S 4 4 (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 17 (S 0 37 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 3 97 (S 1 4 (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63]) (S 4 2 (E [31,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))) (S 4 4 (E [31,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 17 (S 3 98 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 1 4 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63]) (S 4 2 (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,59]) (E [31,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))))) (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))))
private theorem ok_sub_170_31_11_65 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_64 sub_170_31_11_65 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_67 := splitOut cur_170_31_11_51 1 6504
private def sub_170_31_11_68 : I2Cert := (E [31,31,31,31,31,63,31,31,31,63,31,63,31,31,63,31,31,31,31,63])
private theorem ok_sub_170_31_11_68 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_67 sub_170_31_11_68 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_70 := splitOut cur_170_31_11_46 1 130488417
private def cur_170_31_11_71 := splitIn cur_170_31_11_70 0 6442
private def sub_170_31_11_72 : I2Cert := (S 0 56 (S 4 1329 (S 0 4 (L 15) (L 15)) (S 0 4 (L 15) (L 15))) (E [31,63,31,31,63,31,31,31,31,63,31,63,31,31,63,31,31,31,31,95]))
private theorem ok_sub_170_31_11_72 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_71 sub_170_31_11_72 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_74 := splitOut cur_170_31_11_70 0 6442
private def cur_170_31_11_75 := splitIn cur_170_31_11_74 4 1329
private def sub_170_31_11_76 : I2Cert := (S 2 665 (L 15) (S 1 12691 (S 3 12691 (S 2 17 (S 4 24 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (S 4 24 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (S 2 17 (S 4 24 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (S 4 24 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 1 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))))) (S 3 12691 (S 2 17 (S 4 24 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (S 4 24 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (S 2 17 (S 4 24 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,47])))))
private theorem ok_sub_170_31_11_76 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_75 sub_170_31_11_76 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_78 := splitOut cur_170_31_11_74 4 1329
private def cur_170_31_11_79 := splitIn cur_170_31_11_78 4 11
private def cur_170_31_11_80 := splitIn cur_170_31_11_79 2 665
private def sub_170_31_11_81 : I2Cert := (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,59])
private theorem ok_sub_170_31_11_81 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_80 sub_170_31_11_81 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_83 := splitOut cur_170_31_11_79 2 665
private def cur_170_31_11_84 := splitIn cur_170_31_11_83 1 12691
private def cur_170_31_11_85 := splitIn cur_170_31_11_84 3 12691
private def sub_170_31_11_86 : I2Cert := (S 2 17 (S 1 97 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 97 (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (S 1 97 (S 2 2 (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 1 (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))) (S 2 2 (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))))))
private theorem ok_sub_170_31_11_86 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_85 sub_170_31_11_86 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_88 := splitOut cur_170_31_11_84 3 12691
private def sub_170_31_11_89 : I2Cert := (S 2 17 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 1 97 (S 2 2 (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 98 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))) (S 2 2 (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 98 (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])))))
private theorem ok_sub_170_31_11_89 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_88 sub_170_31_11_89 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_91 := splitOut cur_170_31_11_83 1 12691
private def cur_170_31_11_92 := splitIn cur_170_31_11_91 3 12691
private def sub_170_31_11_93 : I2Cert := (S 2 17 (S 1 98 (S 0 37 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])))) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (S 2 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 1 98 (S 0 37 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 1 (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))))
private theorem ok_sub_170_31_11_93 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_92 sub_170_31_11_93 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_95 := splitOut cur_170_31_11_91 3 12691
private def sub_170_31_11_96 : I2Cert := (S 2 17 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 2 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 1 98 (S 3 98 (S 0 37 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))))
private theorem ok_sub_170_31_11_96 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_95 sub_170_31_11_96 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_98 := splitOut cur_170_31_11_78 4 11
private def cur_170_31_11_99 := splitIn cur_170_31_11_98 2 665
private def sub_170_31_11_100 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_100 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_99 sub_170_31_11_100 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_102 := splitOut cur_170_31_11_98 2 665
private def cur_170_31_11_103 := splitIn cur_170_31_11_102 1 12691
private def cur_170_31_11_104 := splitIn cur_170_31_11_103 3 12691
private def sub_170_31_11_105 : I2Cert := (S 4 4 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 17 (S 1 97 (S 0 37 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 3 97 (S 1 4 (S 4 2 (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (S 0 37 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 3 97 (S 4 2 (E [31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])))) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))
private theorem ok_sub_170_31_11_105 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_104 sub_170_31_11_105 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_107 := splitOut cur_170_31_11_103 3 12691
private def sub_170_31_11_108 : I2Cert := (S 4 4 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 17 (S 1 97 (S 3 98 (S 0 37 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 1 4 (S 4 2 (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,59]) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,59])) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))
private theorem ok_sub_170_31_11_108 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_107 sub_170_31_11_108 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_110 := splitOut cur_170_31_11_102 1 12691
private def cur_170_31_11_111 := splitIn cur_170_31_11_110 3 12691
private def sub_170_31_11_112 : I2Cert := (S 4 4 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 17 (S 1 98 (S 0 37 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 3 97 (S 4 2 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (S 0 37 (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 3 97 (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [31,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])))) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))
private theorem ok_sub_170_31_11_112 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_111 sub_170_31_11_112 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_114 := splitOut cur_170_31_11_110 3 12691
private def sub_170_31_11_115 : I2Cert := (S 4 4 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 17 (S 1 98 (S 3 98 (S 0 37 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 4 2 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,59]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,59])) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))
private theorem ok_sub_170_31_11_115 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_114 sub_170_31_11_115 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_117 := splitOut cur_170_31_11_9 0 66263137
private def cur_170_31_11_118 := splitIn cur_170_31_11_117 3 264706145
private def cur_170_31_11_119 := splitIn cur_170_31_11_118 1 130488417
private def cur_170_31_11_120 := splitIn cur_170_31_11_119 3 14666
private def sub_170_31_11_121 : I2Cert := (S 1 6504 (S 4 1329 (S 3 104 (L 7) (L 15)) (S 3 104 (L 7) (L 15))) (L 15))
private theorem ok_sub_170_31_11_121 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_120 sub_170_31_11_121 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_123 := splitOut cur_170_31_11_119 3 14666
private def cur_170_31_11_124 := splitIn cur_170_31_11_123 1 6504
private def cur_170_31_11_125 := splitIn cur_170_31_11_124 4 1329
private def sub_170_31_11_126 : I2Cert := (S 1 56 (S 1 4 (L 13) (L 15)) (S 2 665 (L 15) (S 0 4505 (S 2 17 (L 11) (S 4 24 (L 15) (L 15))) (L 15))))
private theorem ok_sub_170_31_11_126 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_125 sub_170_31_11_126 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_128 := splitOut cur_170_31_11_124 4 1329
private def sub_170_31_11_129 : I2Cert := (S 1 56 (S 1 4 (L 13) (L 15)) (S 4 11 (L 15) (S 2 665 (L 15) (S 0 4505 (S 4 4 (L 15) (S 2 17 (S 3 41 (S 0 13 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,91]) (S 1 4 (L 13) (S 4 2 (L 15) (S 2 1 (L 15) (L 11))))) (L 15)) (L 15))) (S 4 4 (L 15) (S 2 17 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (L 15)))))))
private theorem ok_sub_170_31_11_129 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_128 sub_170_31_11_129 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_131 := splitOut cur_170_31_11_123 1 6504
private def sub_170_31_11_132 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_132 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_131 sub_170_31_11_132 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_134 := splitOut cur_170_31_11_118 1 130488417
private def cur_170_31_11_135 := splitIn cur_170_31_11_134 3 14666
private def sub_170_31_11_136 : I2Cert := (S 4 1329 (S 3 104 (L 7) (L 15)) (S 3 104 (L 7) (L 15)))
private theorem ok_sub_170_31_11_136 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_135 sub_170_31_11_136 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_138 := splitOut cur_170_31_11_134 3 14666
private def cur_170_31_11_139 := splitIn cur_170_31_11_138 4 1329
private def sub_170_31_11_140 : I2Cert := (S 2 665 (L 15) (S 1 12691 (S 0 4505 (S 2 17 (L 15) (S 4 24 (L 15) (L 15))) (L 15)) (S 0 4505 (S 2 17 (L 15) (S 4 24 (L 15) (L 15))) (L 15))))
private theorem ok_sub_170_31_11_140 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_139 sub_170_31_11_140 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_142 := splitOut cur_170_31_11_138 4 1329
private def cur_170_31_11_143 := splitIn cur_170_31_11_142 4 11
private def sub_170_31_11_144 : I2Cert := (S 2 665 (L 15) (S 1 12691 (S 0 4505 (S 2 17 (S 1 97 (L 15) (L 15)) (S 1 97 (S 2 2 (L 15) (S 3 41 (S 4 1 (L 15) (L 15)) (L 15))) (L 15))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (S 0 4505 (S 2 17 (L 15) (S 2 2 (L 15) (S 1 98 (S 3 41 (S 4 1 (L 15) (L 15)) (L 15)) (L 15)))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))))
private theorem ok_sub_170_31_11_144 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_143 sub_170_31_11_144 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_146 := splitOut cur_170_31_11_142 4 11
private def cur_170_31_11_147 := splitIn cur_170_31_11_146 2 665
private def sub_170_31_11_148 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_148 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_147 sub_170_31_11_148 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_150 := splitOut cur_170_31_11_146 2 665
private def cur_170_31_11_151 := splitIn cur_170_31_11_150 1 12691
private def sub_170_31_11_152 : I2Cert := (S 0 4505 (S 4 4 (L 15) (S 2 17 (S 1 97 (S 3 41 (S 0 13 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,91]) (S 1 4 (S 4 2 (L 15) (S 2 1 (L 15) (L 11))) (L 15))) (L 15)) (L 15)) (L 15))) (S 4 4 (L 15) (S 2 17 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (L 15))))
private theorem ok_sub_170_31_11_152 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_151 sub_170_31_11_152 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_154 := splitOut cur_170_31_11_150 1 12691
private def sub_170_31_11_155 : I2Cert := (S 0 4505 (S 4 4 (L 15) (S 2 17 (S 1 98 (S 3 41 (S 0 13 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,91]) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (L 15)) (L 15)) (L 15))) (S 4 4 (L 15) (S 2 17 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (L 15))))
private theorem ok_sub_170_31_11_155 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_154 sub_170_31_11_155 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_157 := splitOut cur_170_31_11_117 3 264706145
private def cur_170_31_11_158 := splitIn cur_170_31_11_157 1 130488417
private def cur_170_31_11_159 := splitIn cur_170_31_11_158 1 6504
private def cur_170_31_11_160 := splitIn cur_170_31_11_159 4 1329
private def cur_170_31_11_161 := splitIn cur_170_31_11_160 1 56
private def sub_170_31_11_162 : I2Cert := (S 1 4 (L 13) (L 15))
private theorem ok_sub_170_31_11_162 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_161 sub_170_31_11_162 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_164 := splitOut cur_170_31_11_160 1 56
private def cur_170_31_11_165 := splitIn cur_170_31_11_164 2 665
private def sub_170_31_11_166 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_166 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_165 sub_170_31_11_166 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_168 := splitOut cur_170_31_11_164 2 665
private def cur_170_31_11_169 := splitIn cur_170_31_11_168 0 4505
private def sub_170_31_11_170 : I2Cert := (S 3 12691 (S 2 17 (S 4 24 (L 11) (L 15)) (S 4 24 (L 15) (S 2 2 (L 15) (S 4 2 (L 15) (S 3 97 (L 15) (L 15)))))) (S 2 17 (S 4 24 (L 11) (L 11)) (L 15)))
private theorem ok_sub_170_31_11_170 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_169 sub_170_31_11_170 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_172 := splitOut cur_170_31_11_168 0 4505
private def sub_170_31_11_173 : I2Cert := (S 3 12691 (S 2 17 (S 4 24 (L 11) (L 15)) (S 4 24 (L 15) (S 0 97 (S 2 2 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 4 2 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 97 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63])))) (L 15)))) (S 2 17 (L 11) (L 15)))
private theorem ok_sub_170_31_11_173 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_172 sub_170_31_11_173 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_175 := splitOut cur_170_31_11_159 4 1329
private def cur_170_31_11_176 := splitIn cur_170_31_11_175 1 56
private def sub_170_31_11_177 : I2Cert := (S 1 4 (L 13) (L 15))
private theorem ok_sub_170_31_11_177 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_176 sub_170_31_11_177 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_179 := splitOut cur_170_31_11_175 1 56
private def cur_170_31_11_180 := splitIn cur_170_31_11_179 4 11
private def cur_170_31_11_181 := splitIn cur_170_31_11_180 2 665
private def sub_170_31_11_182 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_182 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_181 sub_170_31_11_182 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_184 := splitOut cur_170_31_11_180 2 665
private def cur_170_31_11_185 := splitIn cur_170_31_11_184 0 4505
private def sub_170_31_11_186 : I2Cert := (S 3 12691 (S 2 17 (S 4 1 (S 3 97 (L 15) (L 11)) (S 3 97 (L 15) (L 11))) (S 2 2 (L 15) (S 4 1 (S 3 97 (L 15) (L 15)) (L 15)))) (S 2 17 (L 15) (S 2 2 (L 15) (S 3 98 (S 4 1 (L 15) (L 15)) (L 15)))))
private theorem ok_sub_170_31_11_186 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_185 sub_170_31_11_186 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_188 := splitOut cur_170_31_11_184 0 4505
private def sub_170_31_11_189 : I2Cert := (S 3 12691 (S 2 17 (S 0 97 (S 4 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 3 97 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (S 0 97 (S 2 2 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 4 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (S 2 17 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 0 97 (S 2 2 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 98 (S 4 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))))
private theorem ok_sub_170_31_11_189 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_188 sub_170_31_11_189 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_191 := splitOut cur_170_31_11_179 4 11
private def cur_170_31_11_192 := splitIn cur_170_31_11_191 2 665
private def sub_170_31_11_193 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_193 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_192 sub_170_31_11_193 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_195 := splitOut cur_170_31_11_191 2 665
private def cur_170_31_11_196 := splitIn cur_170_31_11_195 0 4505
private def cur_170_31_11_197 := splitIn cur_170_31_11_196 3 12691
private def sub_170_31_11_198 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 3 97 (S 0 13 (S 1 4 (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63]) (S 4 2 (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 0 1 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 2 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))))) (S 1 4 (L 13) (S 4 2 (L 15) (S 2 1 (L 15) (L 11))))) (L 15)) (L 15)))
private theorem ok_sub_170_31_11_198 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_197 sub_170_31_11_198 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_200 := splitOut cur_170_31_11_196 3 12691
private def sub_170_31_11_201 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 3 98 (S 0 13 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,91]) (S 1 4 (L 13) (S 4 2 (L 15) (S 2 1 (L 15) (L 11))))) (L 15)) (L 15)))
private theorem ok_sub_170_31_11_201 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_200 sub_170_31_11_201 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_203 := splitOut cur_170_31_11_195 0 4505
private def cur_170_31_11_204 := splitIn cur_170_31_11_203 3 12691
private def sub_170_31_11_205 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 0 97 (S 3 97 (S 1 4 (E [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,63]) (S 4 2 (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,59])) (S 3 97 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (L 15)))
private theorem ok_sub_170_31_11_205 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_204 sub_170_31_11_205 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_207 := splitOut cur_170_31_11_203 3 12691
private def sub_170_31_11_208 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 0 97 (S 3 98 (S 1 4 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,63]) (S 4 2 (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,91])) (L 15)))
private theorem ok_sub_170_31_11_208 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_207 sub_170_31_11_208 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_210 := splitOut cur_170_31_11_158 1 6504
private def sub_170_31_11_211 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_211 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_210 sub_170_31_11_211 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_213 := splitOut cur_170_31_11_157 1 130488417
private def cur_170_31_11_214 := splitIn cur_170_31_11_213 4 1329
private def cur_170_31_11_215 := splitIn cur_170_31_11_214 2 665
private def sub_170_31_11_216 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_216 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_215 sub_170_31_11_216 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_218 := splitOut cur_170_31_11_214 2 665
private def cur_170_31_11_219 := splitIn cur_170_31_11_218 1 12691
private def cur_170_31_11_220 := splitIn cur_170_31_11_219 0 4505
private def sub_170_31_11_221 : I2Cert := (S 3 12691 (S 2 17 (S 4 24 (L 15) (S 1 97 (L 15) (L 11))) (S 4 24 (L 15) (S 1 97 (S 2 2 (L 15) (S 4 2 (L 15) (S 3 97 (L 15) (L 15)))) (S 2 2 (L 15) (S 4 2 (L 15) (S 3 97 (L 15) (L 15))))))) (S 2 17 (S 4 24 (L 11) (S 1 97 (L 15) (L 11))) (S 4 24 (L 15) (S 1 97 (L 15) (L 15)))))
private theorem ok_sub_170_31_11_221 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_220 sub_170_31_11_221 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_223 := splitOut cur_170_31_11_219 0 4505
private def sub_170_31_11_224 : I2Cert := (S 3 12691 (S 2 17 (S 4 24 (L 15) (L 15)) (S 4 24 (L 15) (S 0 97 (S 1 97 (S 2 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 4 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])))) (S 2 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 4 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))))) (L 15)))) (S 2 17 (L 15) (L 15)))
private theorem ok_sub_170_31_11_224 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_223 sub_170_31_11_224 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_226 := splitOut cur_170_31_11_218 1 12691
private def cur_170_31_11_227 := splitIn cur_170_31_11_226 0 4505
private def cur_170_31_11_228 := splitIn cur_170_31_11_227 3 12691
private def sub_170_31_11_229 : I2Cert := (S 2 17 (S 4 24 (L 11) (S 1 98 (S 4 2 (L 11) (S 3 97 (L 15) (L 11))) (L 15))) (S 4 24 (L 15) (S 2 2 (L 15) (S 1 98 (S 4 2 (L 15) (S 3 97 (S 0 13 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 4 1 (L 15) (L 15))) (L 15))) (L 15)))))
private theorem ok_sub_170_31_11_229 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_228 sub_170_31_11_229 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_231 := splitOut cur_170_31_11_227 3 12691
private def sub_170_31_11_232 : I2Cert := (S 2 17 (S 4 24 (L 11) (S 1 98 (S 3 98 (S 4 2 (L 11) (S 0 13 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 4 1 (L 11) (L 11)))) (L 11)) (L 11))) (L 15))
private theorem ok_sub_170_31_11_232 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_231 sub_170_31_11_232 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_234 := splitOut cur_170_31_11_226 0 4505
private def sub_170_31_11_235 : I2Cert := (S 3 12691 (S 2 17 (S 4 24 (L 11) (L 15)) (S 4 24 (L 15) (S 0 97 (S 2 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 1 98 (S 4 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))) (L 15)))) (S 2 17 (L 15) (L 15)))
private theorem ok_sub_170_31_11_235 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_234 sub_170_31_11_235 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_237 := splitOut cur_170_31_11_213 4 1329
private def cur_170_31_11_238 := splitIn cur_170_31_11_237 4 11
private def cur_170_31_11_239 := splitIn cur_170_31_11_238 2 665
private def sub_170_31_11_240 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_240 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_239 sub_170_31_11_240 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_242 := splitOut cur_170_31_11_238 2 665
private def cur_170_31_11_243 := splitIn cur_170_31_11_242 1 12691
private def cur_170_31_11_244 := splitIn cur_170_31_11_243 0 4505
private def cur_170_31_11_245 := splitIn cur_170_31_11_244 3 12691
private def sub_170_31_11_246 : I2Cert := (S 2 17 (S 1 97 (S 4 1 (L 15) (S 3 97 (L 15) (L 15))) (L 15)) (S 1 97 (S 2 2 (L 15) (S 4 1 (S 3 97 (L 15) (L 15)) (L 15))) (S 2 2 (L 15) (S 4 1 (L 15) (L 15)))))
private theorem ok_sub_170_31_11_246 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_245 sub_170_31_11_246 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_248 := splitOut cur_170_31_11_244 3 12691
private def sub_170_31_11_249 : I2Cert := (S 2 17 (S 1 97 (S 3 98 (S 4 1 (L 15) (S 0 13 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 1 4 (S 2 1 (L 15) (L 11)) (L 15)))) (L 15)) (L 15)) (S 1 97 (S 2 2 (L 15) (S 3 98 (S 4 1 (L 15) (L 15)) (L 15))) (S 2 2 (L 15) (S 3 98 (S 4 1 (L 15) (L 15)) (L 15)))))
private theorem ok_sub_170_31_11_249 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_248 sub_170_31_11_249 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_251 := splitOut cur_170_31_11_243 0 4505
private def cur_170_31_11_252 := splitIn cur_170_31_11_251 3 12691
private def sub_170_31_11_253 : I2Cert := (S 2 17 (S 0 97 (S 1 97 (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (S 0 97 (S 1 97 (S 2 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))) (S 2 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])))
private theorem ok_sub_170_31_11_253 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_252 sub_170_31_11_253 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_255 := splitOut cur_170_31_11_251 3 12691
private def sub_170_31_11_256 : I2Cert := (S 2 17 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 0 97 (S 1 97 (S 2 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 98 (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))) (S 2 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 3 98 (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])))
private theorem ok_sub_170_31_11_256 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_255 sub_170_31_11_256 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_258 := splitOut cur_170_31_11_242 1 12691
private def cur_170_31_11_259 := splitIn cur_170_31_11_258 0 4505
private def cur_170_31_11_260 := splitIn cur_170_31_11_259 3 12691
private def sub_170_31_11_261 : I2Cert := (S 2 17 (S 1 98 (S 4 1 (S 3 97 (L 15) (L 11)) (S 3 97 (S 0 13 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 2 1 (L 15) (L 11))) (L 15))) (L 15)) (S 2 2 (L 15) (S 1 98 (S 4 1 (S 3 97 (S 0 13 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 2 2 (L 15) (L 15))) (L 15)) (L 15)) (L 15))))
private theorem ok_sub_170_31_11_261 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_260 sub_170_31_11_261 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_263 := splitOut cur_170_31_11_259 3 12691
private def sub_170_31_11_264 : I2Cert := (S 2 17 (S 1 98 (S 3 98 (S 4 1 (L 11) (S 0 13 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 2 1 (L 15) (L 11)))) (L 15)) (L 15)) (S 2 2 (L 15) (S 1 98 (S 3 98 (S 4 1 (L 15) (L 15)) (L 15)) (L 15))))
private theorem ok_sub_170_31_11_264 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_263 sub_170_31_11_264 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_266 := splitOut cur_170_31_11_258 0 4505
private def sub_170_31_11_267 : I2Cert := (S 3 12691 (S 2 17 (S 0 97 (S 1 98 (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (S 0 97 (S 2 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 1 98 (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]))) (S 2 17 (L 15) (S 0 97 (S 2 2 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (S 1 98 (S 3 98 (S 4 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))) (L 15))))
private theorem ok_sub_170_31_11_267 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_266 sub_170_31_11_267 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_269 := splitOut cur_170_31_11_237 4 11
private def cur_170_31_11_270 := splitIn cur_170_31_11_269 2 665
private def sub_170_31_11_271 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_271 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_270 sub_170_31_11_271 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_273 := splitOut cur_170_31_11_269 2 665
private def cur_170_31_11_274 := splitIn cur_170_31_11_273 1 12691
private def cur_170_31_11_275 := splitIn cur_170_31_11_274 0 4505
private def cur_170_31_11_276 := splitIn cur_170_31_11_275 3 12691
private def cur_170_31_11_277 := splitIn cur_170_31_11_276 4 4
private def sub_170_31_11_278 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_278 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_277 sub_170_31_11_278 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_280 := splitOut cur_170_31_11_276 4 4
private def cur_170_31_11_281 := splitIn cur_170_31_11_280 2 17
private def cur_170_31_11_282 := splitIn cur_170_31_11_281 1 97
private def sub_170_31_11_283 : I2Cert := (S 3 97 (S 0 13 (S 1 4 (S 4 2 (E [31,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 0 1 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 2 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [31,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (S 1 4 (S 4 2 (L 15) (S 2 1 (L 15) (L 11))) (L 15))) (S 0 13 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,91]) (S 1 4 (S 4 2 (L 15) (L 15)) (L 15))))
private theorem ok_sub_170_31_11_283 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_282 sub_170_31_11_283 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_285 := splitOut cur_170_31_11_281 1 97
private def sub_170_31_11_286 : I2Cert := (S 3 97 (S 0 13 (S 4 2 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 0 1 (E [31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 2 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63])))) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (L 15))
private theorem ok_sub_170_31_11_286 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_285 sub_170_31_11_286 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_288 := splitOut cur_170_31_11_280 2 17
private def sub_170_31_11_289 : I2Cert := (L 15)
private theorem ok_sub_170_31_11_289 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_288 sub_170_31_11_289 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_291 := splitOut cur_170_31_11_275 3 12691
private def sub_170_31_11_292 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 1 97 (S 3 98 (S 0 13 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,91]) (S 1 4 (S 4 2 (L 15) (S 2 1 (L 15) (L 11))) (L 15))) (L 15)) (L 15)) (L 15)))
private theorem ok_sub_170_31_11_292 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_291 sub_170_31_11_292 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_294 := splitOut cur_170_31_11_274 0 4505
private def cur_170_31_11_295 := splitIn cur_170_31_11_294 3 12691
private def sub_170_31_11_296 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 0 97 (S 1 97 (S 3 97 (S 1 4 (S 4 2 (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,91])) (S 3 97 (S 4 2 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,59]))) (S 1 97 (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])))) (L 15)))
private theorem ok_sub_170_31_11_296 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_295 sub_170_31_11_296 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_298 := splitOut cur_170_31_11_294 3 12691
private def sub_170_31_11_299 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 0 97 (S 1 97 (S 3 98 (S 1 4 (S 4 2 (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63]))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,59])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,91])) (L 15)))
private theorem ok_sub_170_31_11_299 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_298 sub_170_31_11_299 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_301 := splitOut cur_170_31_11_273 1 12691
private def cur_170_31_11_302 := splitIn cur_170_31_11_301 0 4505
private def cur_170_31_11_303 := splitIn cur_170_31_11_302 3 12691
private def sub_170_31_11_304 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 1 98 (S 3 97 (S 0 13 (S 4 2 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 0 1 (E [63,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,31,31,95]) (S 2 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63])))) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (L 15)) (S 3 97 (L 15) (L 15))) (L 15)))
private theorem ok_sub_170_31_11_304 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_303 sub_170_31_11_304 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_306 := splitOut cur_170_31_11_302 3 12691
private def sub_170_31_11_307 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 1 98 (S 3 98 (S 0 13 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,91]) (S 4 2 (L 15) (S 2 1 (L 15) (L 11)))) (L 15)) (L 15)) (L 15)))
private theorem ok_sub_170_31_11_307 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_306 sub_170_31_11_307 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_309 := splitOut cur_170_31_11_301 0 4505
private def cur_170_31_11_310 := splitIn cur_170_31_11_309 3 12691
private def sub_170_31_11_311 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 0 97 (S 1 98 (S 3 97 (S 4 2 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,59])) (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63]))) (S 1 98 (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95])) (S 3 97 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,31,31,63]) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])))) (L 15)))
private theorem ok_sub_170_31_11_311 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_310 sub_170_31_11_311 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_11_313 := splitOut cur_170_31_11_309 3 12691
private def sub_170_31_11_314 : I2Cert := (S 4 4 (L 15) (S 2 17 (S 0 97 (S 1 98 (S 3 98 (S 4 2 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]) (S 2 1 (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,95]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,63])) (E [63,31,31,31,31,63,31,31,31,31,31,63,31,31,63,31,31,31,31,59])) (L 15)) (L 15)))
private theorem ok_sub_170_31_11_314 : checkI2Cert booksS2 bp_170_31_11 [1, 2, 4, 8, 16] cur_170_31_11_313 sub_170_31_11_314 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_11 : I2Cert := (S 4 2690591 sub_170_31_11_3 (S 2 336271 sub_170_31_11_7 (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 0 6442 sub_170_31_11_14 sub_170_31_11_17) (S 0 6442 sub_170_31_11_21 (S 3 14666 sub_170_31_11_25 (S 4 1329 sub_170_31_11_29 (S 4 11 sub_170_31_11_33 (S 2 665 sub_170_31_11_37 (S 1 12691 sub_170_31_11_41 sub_170_31_11_44))))))) (S 1 130488417 (S 0 6442 sub_170_31_11_49 (S 1 6504 (S 4 1329 sub_170_31_11_54 (S 1 56 sub_170_31_11_58 (S 4 11 sub_170_31_11_62 sub_170_31_11_65))) sub_170_31_11_68)) (S 0 6442 sub_170_31_11_72 (S 4 1329 sub_170_31_11_76 (S 4 11 (S 2 665 sub_170_31_11_81 (S 1 12691 (S 3 12691 sub_170_31_11_86 sub_170_31_11_89) (S 3 12691 sub_170_31_11_93 sub_170_31_11_96))) (S 2 665 sub_170_31_11_100 (S 1 12691 (S 3 12691 sub_170_31_11_105 sub_170_31_11_108) (S 3 12691 sub_170_31_11_112 sub_170_31_11_115)))))))) (S 3 264706145 (S 1 130488417 (S 3 14666 sub_170_31_11_121 (S 1 6504 (S 4 1329 sub_170_31_11_126 sub_170_31_11_129) sub_170_31_11_132)) (S 3 14666 sub_170_31_11_136 (S 4 1329 sub_170_31_11_140 (S 4 11 sub_170_31_11_144 (S 2 665 sub_170_31_11_148 (S 1 12691 sub_170_31_11_152 sub_170_31_11_155)))))) (S 1 130488417 (S 1 6504 (S 4 1329 (S 1 56 sub_170_31_11_162 (S 2 665 sub_170_31_11_166 (S 0 4505 sub_170_31_11_170 sub_170_31_11_173))) (S 1 56 sub_170_31_11_177 (S 4 11 (S 2 665 sub_170_31_11_182 (S 0 4505 sub_170_31_11_186 sub_170_31_11_189)) (S 2 665 sub_170_31_11_193 (S 0 4505 (S 3 12691 sub_170_31_11_198 sub_170_31_11_201) (S 3 12691 sub_170_31_11_205 sub_170_31_11_208)))))) sub_170_31_11_211) (S 4 1329 (S 2 665 sub_170_31_11_216 (S 1 12691 (S 0 4505 sub_170_31_11_221 sub_170_31_11_224) (S 0 4505 (S 3 12691 sub_170_31_11_229 sub_170_31_11_232) sub_170_31_11_235))) (S 4 11 (S 2 665 sub_170_31_11_240 (S 1 12691 (S 0 4505 (S 3 12691 sub_170_31_11_246 sub_170_31_11_249) (S 3 12691 sub_170_31_11_253 sub_170_31_11_256)) (S 0 4505 (S 3 12691 sub_170_31_11_261 sub_170_31_11_264) sub_170_31_11_267))) (S 2 665 sub_170_31_11_271 (S 1 12691 (S 0 4505 (S 3 12691 (S 4 4 sub_170_31_11_278 (S 2 17 (S 1 97 sub_170_31_11_283 sub_170_31_11_286) sub_170_31_11_289)) sub_170_31_11_292) (S 3 12691 sub_170_31_11_296 sub_170_31_11_299)) (S 0 4505 (S 3 12691 sub_170_31_11_304 sub_170_31_11_307) (S 3 12691 sub_170_31_11_311 sub_170_31_11_314)))))))))))
private theorem ok_170_31_11 : checkEntry [1, 2, 4, 8, 16] 31 11 c_170_31_11 = true := (checkI2Cert_S ok_sub_170_31_11_3 (checkI2Cert_S ok_sub_170_31_11_7 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_14 ok_sub_170_31_11_17) (checkI2Cert_S ok_sub_170_31_11_21 (checkI2Cert_S ok_sub_170_31_11_25 (checkI2Cert_S ok_sub_170_31_11_29 (checkI2Cert_S ok_sub_170_31_11_33 (checkI2Cert_S ok_sub_170_31_11_37 (checkI2Cert_S ok_sub_170_31_11_41 ok_sub_170_31_11_44))))))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_49 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_54 (checkI2Cert_S ok_sub_170_31_11_58 (checkI2Cert_S ok_sub_170_31_11_62 ok_sub_170_31_11_65))) ok_sub_170_31_11_68)) (checkI2Cert_S ok_sub_170_31_11_72 (checkI2Cert_S ok_sub_170_31_11_76 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_81 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_86 ok_sub_170_31_11_89) (checkI2Cert_S ok_sub_170_31_11_93 ok_sub_170_31_11_96))) (checkI2Cert_S ok_sub_170_31_11_100 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_105 ok_sub_170_31_11_108) (checkI2Cert_S ok_sub_170_31_11_112 ok_sub_170_31_11_115)))))))) (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_121 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_126 ok_sub_170_31_11_129) ok_sub_170_31_11_132)) (checkI2Cert_S ok_sub_170_31_11_136 (checkI2Cert_S ok_sub_170_31_11_140 (checkI2Cert_S ok_sub_170_31_11_144 (checkI2Cert_S ok_sub_170_31_11_148 (checkI2Cert_S ok_sub_170_31_11_152 ok_sub_170_31_11_155)))))) (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_162 (checkI2Cert_S ok_sub_170_31_11_166 (checkI2Cert_S ok_sub_170_31_11_170 ok_sub_170_31_11_173))) (checkI2Cert_S ok_sub_170_31_11_177 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_182 (checkI2Cert_S ok_sub_170_31_11_186 ok_sub_170_31_11_189)) (checkI2Cert_S ok_sub_170_31_11_193 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_198 ok_sub_170_31_11_201) (checkI2Cert_S ok_sub_170_31_11_205 ok_sub_170_31_11_208)))))) ok_sub_170_31_11_211) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_216 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_221 ok_sub_170_31_11_224) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_229 ok_sub_170_31_11_232) ok_sub_170_31_11_235))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_240 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_246 ok_sub_170_31_11_249) (checkI2Cert_S ok_sub_170_31_11_253 ok_sub_170_31_11_256)) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_261 ok_sub_170_31_11_264) ok_sub_170_31_11_267))) (checkI2Cert_S ok_sub_170_31_11_271 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_278 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_283 ok_sub_170_31_11_286) ok_sub_170_31_11_289)) ok_sub_170_31_11_292) (checkI2Cert_S ok_sub_170_31_11_296 ok_sub_170_31_11_299)) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_11_304 ok_sub_170_31_11_307) (checkI2Cert_S ok_sub_170_31_11_311 ok_sub_170_31_11_314)))))))))))
private def bp_170_31_12 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 12)
private def cur_170_31_12_0 := partCur [1, 2, 4, 8, 16] 31 12
private def cur_170_31_12_2 := splitIn cur_170_31_12_0 4 2690591
private def sub_170_31_12_3 : I2Cert := (L 15)
private theorem ok_sub_170_31_12_3 : checkI2Cert booksS2 bp_170_31_12 [1, 2, 4, 8, 16] cur_170_31_12_2 sub_170_31_12_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_12_5 := splitOut cur_170_31_12_0 4 2690591
private def cur_170_31_12_6 := splitIn cur_170_31_12_5 0 336271
private def sub_170_31_12_7 : I2Cert := (S 1 336271 (S 3 264706145 (S 2 264706145 (S 1 275 (S 3 14666 (E [63,95,95,95,94]) (E [63,63,95,95,95,63,95,63,63,94])) (S 3 14666 (E [63,95,95,95,94]) (E [63,63,95,95,95,95,95,63,63,94]))) (L 15)) (L 15)) (S 3 264706145 (S 2 264706145 (S 3 14666 (E [63,95,95,95,94]) (E [63,63,63,95,63,95,63,63,63,94])) (L 15)) (L 15)))
private theorem ok_sub_170_31_12_7 : checkI2Cert booksS2 bp_170_31_12 [1, 2, 4, 8, 16] cur_170_31_12_6 sub_170_31_12_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_12_9 := splitOut cur_170_31_12_5 0 336271
private def cur_170_31_12_10 := splitIn cur_170_31_12_9 1 336271
private def sub_170_31_12_11 : I2Cert := (S 3 264706145 (S 2 264706145 (S 1 275 (S 3 14666 (S 2 13130 (E [63,63,63,63,95]) (L 13)) (S 2 13130 (L 13) (L 13))) (S 3 14666 (S 2 13130 (E [63,63,63,63,95]) (E [31,63,63,95,31,63,31,63,31,95])) (S 2 13130 (L 15) (L 15)))) (S 1 275 (S 3 14666 (L 13) (L 13)) (S 3 14666 (L 15) (L 15)))) (S 2 264706145 (S 1 275 (S 2 13130 (L 13) (L 13)) (S 2 13130 (L 15) (E [31,31,63,95,31,63,63,31,63,31,63,63,31,31,95]))) (L 15)))
private theorem ok_sub_170_31_12_11 : checkI2Cert booksS2 bp_170_31_12 [1, 2, 4, 8, 16] cur_170_31_12_10 sub_170_31_12_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_12_13 := splitOut cur_170_31_12_9 1 336271
private def sub_170_31_12_14 : I2Cert := (S 3 264706145 (S 2 264706145 (S 3 14666 (S 2 13130 (E [63,95,95,63,95]) (E [31,63,31,95,31,63,31,95,31,95])) (S 2 13130 (L 15) (E [31,31,63,31,31,63,31,31,63,31,31,63,31,31,95]))) (S 3 14666 (L 15) (L 15))) (S 2 264706145 (S 2 13130 (E [31,63,31,95,31,95,31,63,31,95]) (E [31,31,63,31,31,95,63,31,63,31,63,63,31,31,95])) (L 15)))
private theorem ok_sub_170_31_12_14 : checkI2Cert booksS2 bp_170_31_12 [1, 2, 4, 8, 16] cur_170_31_12_13 sub_170_31_12_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_12 : I2Cert := (S 4 2690591 sub_170_31_12_3 (S 0 336271 sub_170_31_12_7 (S 1 336271 sub_170_31_12_11 sub_170_31_12_14)))
private theorem ok_170_31_12 : checkEntry [1, 2, 4, 8, 16] 31 12 c_170_31_12 = true := (checkI2Cert_S ok_sub_170_31_12_3 (checkI2Cert_S ok_sub_170_31_12_7 (checkI2Cert_S ok_sub_170_31_12_11 ok_sub_170_31_12_14)))
private def bp_170_31_13 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 13)
private def cur_170_31_13_0 := partCur [1, 2, 4, 8, 16] 31 13
private def cur_170_31_13_2 := splitIn cur_170_31_13_0 4 2690591
private def sub_170_31_13_3 : I2Cert := (S 1 336271 (S 0 66263137 (S 3 264706145 (S 2 264706145 (S 0 4904 (E [77,93,93,93,77]) (L 13)) (L 13)) (L 15)) (S 0 15 (L 13) (L 13))) (S 0 66263137 (S 3 264706145 (S 2 264706145 (S 0 4904 (L 15) (L 15)) (L 15)) (L 15)) (S 0 15 (L 15) (L 15))))
private theorem ok_sub_170_31_13_3 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_2 sub_170_31_13_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_5 := splitOut cur_170_31_13_0 4 2690591
private def cur_170_31_13_6 := splitIn cur_170_31_13_5 1 336271
private def cur_170_31_13_7 := splitIn cur_170_31_13_6 0 66263137
private def cur_170_31_13_8 := splitIn cur_170_31_13_7 3 264706145
private def cur_170_31_13_9 := splitIn cur_170_31_13_8 2 264706145
private def cur_170_31_13_10 := splitIn cur_170_31_13_9 0 6442
private def sub_170_31_13_11 : I2Cert := (S 1 275 (S 3 14666 (S 2 13130 (S 0 56 (S 4 1329 (L 13) (S 3 104 (L 7) (L 13))) (E [63,31,63,63,63,63,63,63,31,95])) (S 0 56 (S 4 1329 (L 13) (S 3 104 (L 7) (L 13))) (E [31,63,31,63,63,63,31,31,31,31,63,63,31,31,95]))) (S 2 13130 (L 13) (L 13))) (S 3 14666 (S 2 13130 (S 0 56 (S 4 1329 (L 13) (S 3 104 (L 7) (L 15))) (E [63,31,63,63,63,63,63,63,31,95])) (S 0 56 (S 4 1329 (L 13) (S 3 104 (L 7) (L 15))) (E [31,63,31,63,63,95,31,31,31,31,63,63,31,31,95]))) (S 2 13130 (L 15) (L 15))))
private theorem ok_sub_170_31_13_11 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_10 sub_170_31_13_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_13 := splitOut cur_170_31_13_9 0 6442
private def sub_170_31_13_14 : I2Cert := (S 1 275 (S 3 14666 (S 2 13130 (E [63,31,63,63,63,63,63,63,63,95]) (S 4 1329 (E [31,63,31,63,63,63,63,63,31,31,63,63,31,63,95]) (E [31,63,63,63,63,63,63,63,63,31,63,63,31,63,95]))) (S 2 13130 (E [63,31,31,63,63,63,63,63,63,31,63,31,31,31,95]) (E [63,63,63,31,63,63,63,63,31,63,63,31,31,63,63,31,31,63,63,95]))) (S 3 14666 (S 2 13130 (E [63,63,63,63,63,63,63,63,63,95]) (S 4 1329 (E [31,63,63,63,63,63,63,63,63,31,63,63,31,63,95]) (E [31,63,63,63,63,63,63,63,63,31,63,63,31,63,95]))) (S 2 13130 (E [63,63,31,63,63,63,63,63,63,63,63,31,63,63,95]) (E [63,63,63,31,63,95,63,63,63,63,63,31,63,63,63,31,63,63,63,95]))))
private theorem ok_sub_170_31_13_14 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_13 sub_170_31_13_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_16 := splitOut cur_170_31_13_8 2 264706145
private def cur_170_31_13_17 := splitIn cur_170_31_13_16 0 6442
private def sub_170_31_13_18 : I2Cert := (S 1 275 (S 3 14666 (S 0 56 (S 4 1329 (L 13) (S 3 104 (L 7) (L 13))) (L 13)) (S 0 56 (S 4 1329 (L 13) (S 0 4 (L 13) (L 13))) (L 13))) (S 3 14666 (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (L 15)) (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (L 15))) (L 15))))
private theorem ok_sub_170_31_13_18 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_17 sub_170_31_13_18 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_20 := splitOut cur_170_31_13_16 0 6442
private def sub_170_31_13_21 : I2Cert := (S 1 275 (S 3 14666 (S 4 1329 (L 13) (S 3 104 (L 7) (L 13))) (L 13)) (S 3 14666 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (L 15)))
private theorem ok_sub_170_31_13_21 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_20 sub_170_31_13_21 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_23 := splitOut cur_170_31_13_7 3 264706145
private def cur_170_31_13_24 := splitIn cur_170_31_13_23 2 264706145
private def sub_170_31_13_25 : I2Cert := (S 0 6442 (S 1 275 (S 2 13130 (S 0 56 (S 4 1329 (L 13) (S 2 104 (L 11) (L 13))) (E [63,31,31,63,31,63,63,31,63,31,31,31,31,31,95])) (S 0 56 (S 4 1329 (L 13) (S 0 4 (L 13) (L 13))) (E [63,31,31,31,63,95,31,63,31,63,31,31,31,31,63,31,31,31,31,95]))) (S 2 13130 (S 0 56 (S 4 1329 (L 13) (S 2 104 (L 11) (L 15))) (E [63,31,31,63,31,63,63,31,63,31,31,31,31,31,95])) (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (L 15))) (E [63,31,31,31,63,95,31,63,31,63,31,31,31,31,63,31,31,31,31,95])))) (S 1 275 (S 2 13130 (L 13) (E [63,63,31,63,63,95,31,63,63,63,31,63,63,63,63,63,63,63,31,95])) (S 2 13130 (L 15) (E [63,63,31,63,63,95,31,63,63,63,31,63,63,63,63,63,63,63,31,95]))))
private theorem ok_sub_170_31_13_25 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_24 sub_170_31_13_25 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_27 := splitOut cur_170_31_13_23 2 264706145
private def cur_170_31_13_28 := splitIn cur_170_31_13_27 0 6442
private def sub_170_31_13_29 : I2Cert := (S 1 275 (S 0 56 (S 4 1329 (L 13) (S 0 4 (L 13) (L 13))) (L 13)) (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (L 15))) (L 15)))
private theorem ok_sub_170_31_13_29 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_28 sub_170_31_13_29 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_31 := splitOut cur_170_31_13_27 0 6442
private def sub_170_31_13_32 : I2Cert := (S 1 275 (S 4 1329 (L 13) (S 4 11 (L 13) (S 1 5 (L 13) (S 3 12691 (S 2 14611 (L 13) (L 13)) (L 13))))) (S 4 1329 (L 15) (S 4 11 (L 15) (S 1 9 (S 3 12691 (S 2 14611 (L 15) (L 15)) (L 15)) (S 1 2 (S 3 12691 (S 2 14611 (E [63,31,31,31,63,31,31,63,31,63,31,31,31,31,63,31,31,31,31,95]) (L 13)) (L 13)) (S 3 12691 (S 2 14611 (E [63,31,31,63,63,31,31,63,63,63,31,63,63,31,63,63,63,31,31,95]) (L 15)) (L 15)))))))
private theorem ok_sub_170_31_13_32 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_31 sub_170_31_13_32 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_34 := splitOut cur_170_31_13_6 0 66263137
private def cur_170_31_13_35 := splitIn cur_170_31_13_34 3 264706145
private def cur_170_31_13_36 := splitIn cur_170_31_13_35 2 264706145
private def sub_170_31_13_37 : I2Cert := (S 1 275 (S 3 14666 (S 2 13130 (S 4 1329 (L 13) (S 3 104 (L 7) (L 13))) (S 4 1329 (L 13) (S 3 104 (L 7) (L 13)))) (S 2 13130 (L 13) (L 13))) (S 3 14666 (S 2 13130 (S 4 1329 (L 13) (S 3 104 (L 7) (L 15))) (S 4 1329 (L 13) (S 3 104 (L 7) (L 15)))) (S 2 13130 (L 15) (L 15))))
private theorem ok_sub_170_31_13_37 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_36 sub_170_31_13_37 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_39 := splitOut cur_170_31_13_35 2 264706145
private def cur_170_31_13_40 := splitIn cur_170_31_13_39 1 275
private def sub_170_31_13_41 : I2Cert := (S 3 14666 (S 4 1329 (L 13) (S 3 104 (L 7) (L 13))) (S 4 1329 (L 13) (S 4 11 (L 13) (S 1 5 (L 13) (S 0 4505 (S 2 14611 (L 13) (L 13)) (L 13))))))
private theorem ok_sub_170_31_13_41 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_40 sub_170_31_13_41 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_43 := splitOut cur_170_31_13_39 1 275
private def sub_170_31_13_44 : I2Cert := (S 3 14666 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (S 4 1329 (L 15) (S 4 11 (L 15) (S 1 9 (S 0 4505 (S 2 14611 (L 13) (L 13)) (L 15)) (S 0 4505 (S 1 2 (S 2 14611 (L 13) (L 13)) (S 2 14611 (L 15) (L 15))) (L 15))))))
private theorem ok_sub_170_31_13_44 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_43 sub_170_31_13_44 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_46 := splitOut cur_170_31_13_34 3 264706145
private def cur_170_31_13_47 := splitIn cur_170_31_13_46 2 264706145
private def cur_170_31_13_48 := splitIn cur_170_31_13_47 1 275
private def sub_170_31_13_49 : I2Cert := (S 2 13130 (L 13) (S 4 1329 (L 13) (S 4 11 (L 13) (S 1 5 (L 13) (S 0 4505 (S 3 12691 (S 4 4 (L 13) (S 1 1 (L 13) (L 13))) (L 13)) (L 13))))))
private theorem ok_sub_170_31_13_49 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_48 sub_170_31_13_49 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_51 := splitOut cur_170_31_13_47 1 275
private def cur_170_31_13_52 := splitIn cur_170_31_13_51 2 13130
private def sub_170_31_13_53 : I2Cert := (L 15)
private theorem ok_sub_170_31_13_53 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_52 sub_170_31_13_53 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_55 := splitOut cur_170_31_13_51 2 13130
private def cur_170_31_13_56 := splitIn cur_170_31_13_55 4 1329
private def sub_170_31_13_57 : I2Cert := (L 15)
private theorem ok_sub_170_31_13_57 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_56 sub_170_31_13_57 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_59 := splitOut cur_170_31_13_55 4 1329
private def sub_170_31_13_60 : I2Cert := (S 4 11 (L 15) (S 1 9 (S 0 4505 (S 3 12691 (S 4 4 (L 13) (S 3 97 (L 15) (L 13))) (L 13)) (L 15)) (S 0 4505 (S 1 2 (S 3 12691 (S 4 4 (L 13) (S 3 97 (L 13) (L 13))) (L 13)) (S 3 12691 (S 4 4 (L 15) (S 1 1 (S 3 97 (L 15) (L 15)) (S 3 97 (L 13) (L 13)))) (L 15))) (L 15))))
private theorem ok_sub_170_31_13_60 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_59 sub_170_31_13_60 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_62 := splitOut cur_170_31_13_46 2 264706145
private def cur_170_31_13_63 := splitIn cur_170_31_13_62 1 275
private def cur_170_31_13_64 := splitIn cur_170_31_13_63 4 1329
private def sub_170_31_13_65 : I2Cert := (L 13)
private theorem ok_sub_170_31_13_65 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_64 sub_170_31_13_65 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_67 := splitOut cur_170_31_13_63 4 1329
private def cur_170_31_13_68 := splitIn cur_170_31_13_67 4 11
private def sub_170_31_13_69 : I2Cert := (L 13)
private theorem ok_sub_170_31_13_69 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_68 sub_170_31_13_69 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_71 := splitOut cur_170_31_13_67 4 11
private def sub_170_31_13_72 : I2Cert := (S 1 5 (L 13) (S 0 4505 (S 3 12691 (S 2 14611 (S 4 4 (L 13) (L 13)) (S 4 4 (L 13) (S 1 1 (L 13) (L 13)))) (S 2 14611 (S 4 4 (L 13) (S 1 1 (L 13) (L 13))) (S 4 4 (L 13) (S 1 1 (L 13) (L 13))))) (S 3 12691 (S 2 14611 (L 13) (S 4 4 (L 13) (L 13))) (S 2 14611 (L 13) (L 13)))))
private theorem ok_sub_170_31_13_72 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_71 sub_170_31_13_72 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_74 := splitOut cur_170_31_13_62 1 275
private def cur_170_31_13_75 := splitIn cur_170_31_13_74 4 1329
private def sub_170_31_13_76 : I2Cert := (L 15)
private theorem ok_sub_170_31_13_76 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_75 sub_170_31_13_76 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_78 := splitOut cur_170_31_13_74 4 1329
private def cur_170_31_13_79 := splitIn cur_170_31_13_78 4 11
private def sub_170_31_13_80 : I2Cert := (L 15)
private theorem ok_sub_170_31_13_80 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_79 sub_170_31_13_80 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_82 := splitOut cur_170_31_13_78 4 11
private def cur_170_31_13_83 := splitIn cur_170_31_13_82 1 9
private def cur_170_31_13_84 := splitIn cur_170_31_13_83 0 4505
private def cur_170_31_13_85 := splitIn cur_170_31_13_84 3 12691
private def sub_170_31_13_86 : I2Cert := (S 2 14611 (S 4 4 (L 13) (L 15)) (S 4 4 (L 13) (S 2 84 (S 3 97 (L 13) (L 13)) (S 3 97 (L 13) (L 13)))))
private theorem ok_sub_170_31_13_86 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_85 sub_170_31_13_86 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_88 := splitOut cur_170_31_13_84 3 12691
private def sub_170_31_13_89 : I2Cert := (S 2 14611 (S 4 4 (L 13) (S 2 97 (S 3 98 (S 0 13 (L 13) (S 1 1 (L 13) (S 4 2 (L 13) (L 13)))) (L 13)) (L 13))) (S 4 4 (L 13) (S 3 98 (S 2 84 (S 0 13 (L 13) (S 1 1 (L 13) (S 4 2 (L 13) (L 13)))) (L 13)) (L 13))))
private theorem ok_sub_170_31_13_89 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_88 sub_170_31_13_89 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_91 := splitOut cur_170_31_13_83 0 4505
private def sub_170_31_13_92 : I2Cert := (S 3 12691 (S 2 14611 (L 15) (S 4 4 (L 13) (L 13))) (S 2 14611 (L 15) (L 13)))
private theorem ok_sub_170_31_13_92 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_91 sub_170_31_13_92 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_94 := splitOut cur_170_31_13_82 1 9
private def cur_170_31_13_95 := splitIn cur_170_31_13_94 0 4505
private def cur_170_31_13_96 := splitIn cur_170_31_13_95 1 2
private def sub_170_31_13_97 : I2Cert := (S 3 12691 (S 2 14611 (S 4 4 (L 13) (L 13)) (S 4 4 (L 13) (S 2 84 (S 3 97 (L 13) (L 13)) (L 13)))) (S 2 14611 (S 4 4 (L 13) (S 2 97 (S 3 98 (S 0 13 (E [63,31,31,31,31,31,31,63,31,63,31,31,31,31,63,31,31,31,31,95]) (S 4 2 (L 13) (L 13))) (L 13)) (L 13))) (L 13)))
private theorem ok_sub_170_31_13_97 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_96 sub_170_31_13_97 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_99 := splitOut cur_170_31_13_95 1 2
private def cur_170_31_13_100 := splitIn cur_170_31_13_99 3 12691
private def sub_170_31_13_101 : I2Cert := (S 2 14611 (S 4 4 (L 15) (L 15)) (S 4 4 (L 15) (S 1 1 (S 2 84 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15))) (S 2 84 (S 3 97 (L 13) (L 13)) (L 13)))))
private theorem ok_sub_170_31_13_101 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_100 sub_170_31_13_101 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_103 := splitOut cur_170_31_13_99 3 12691
private def sub_170_31_13_104 : I2Cert := (S 2 14611 (S 4 4 (L 15) (S 2 97 (S 3 98 (S 1 1 (S 0 13 (E [63,31,31,31,31,31,31,63,31,63,31,31,31,31,63,31,31,31,31,95]) (S 4 2 (L 15) (L 15))) (S 0 13 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95]) (S 4 2 (L 13) (L 13)))) (L 15)) (L 15))) (S 4 4 (L 15) (S 3 98 (S 1 1 (S 2 84 (S 0 13 (L 15) (S 4 2 (L 15) (L 15))) (L 15)) (S 2 84 (L 13) (L 13))) (L 15))))
private theorem ok_sub_170_31_13_104 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_103 sub_170_31_13_104 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_106 := splitOut cur_170_31_13_94 0 4505
private def sub_170_31_13_107 : I2Cert := (S 1 2 (S 3 12691 (S 2 14611 (L 13) (S 4 4 (L 13) (L 13))) (S 2 14611 (L 13) (L 13))) (S 3 12691 (S 2 14611 (L 15) (S 4 4 (L 15) (L 15))) (S 2 14611 (L 15) (L 15))))
private theorem ok_sub_170_31_13_107 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_106 sub_170_31_13_107 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_109 := splitOut cur_170_31_13_5 1 336271
private def cur_170_31_13_110 := splitIn cur_170_31_13_109 0 66263137
private def cur_170_31_13_111 := splitIn cur_170_31_13_110 3 264706145
private def cur_170_31_13_112 := splitIn cur_170_31_13_111 2 264706145
private def sub_170_31_13_113 : I2Cert := (S 0 6442 (S 3 14666 (S 2 13130 (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (E [63,31,63,95,63,95,63,63,31,95])) (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (E [31,63,31,31,63,95,31,31,31,31,63,95,31,31,95]))) (S 2 13130 (L 15) (L 15))) (S 3 14666 (S 2 13130 (E [63,63,31,95,63,95,63,63,31,95]) (S 4 1329 (E [31,63,63,31,31,95,63,31,63,31,63,63,31,31,95]) (E [31,63,63,31,31,95,63,31,63,31,63,95,31,31,95]))) (S 2 13130 (E [63,31,63,31,31,63,63,63,63,31,63,63,31,31,95]) (E [63,31,31,63,31,31,31,63,31,63,31,63,31,31,63,63,31,31,31,95]))))
private theorem ok_sub_170_31_13_113 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_112 sub_170_31_13_113 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_115 := splitOut cur_170_31_13_111 2 264706145
private def sub_170_31_13_116 : I2Cert := (S 0 6442 (S 3 14666 (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (L 15)) (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (L 15))) (L 15))) (S 3 14666 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (L 15)))
private theorem ok_sub_170_31_13_116 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_115 sub_170_31_13_116 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_118 := splitOut cur_170_31_13_110 3 264706145
private def cur_170_31_13_119 := splitIn cur_170_31_13_118 2 264706145
private def sub_170_31_13_120 : I2Cert := (S 0 6442 (S 2 13130 (S 0 56 (S 4 1329 (L 15) (S 2 104 (L 11) (L 15))) (E [63,31,31,63,31,95,63,31,95,31,31,31,31,31,95])) (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (L 15))) (E [63,31,31,31,63,31,31,95,31,63,31,31,31,31,63,31,31,31,31,95]))) (S 2 13130 (E [63,31,63,31,31,95,63,31,95,31,63,63,31,31,95]) (E [63,31,31,63,31,31,31,95,31,63,31,63,31,31,63,63,31,31,31,95])))
private theorem ok_sub_170_31_13_120 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_119 sub_170_31_13_120 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_122 := splitOut cur_170_31_13_118 2 264706145
private def sub_170_31_13_123 : I2Cert := (S 0 6442 (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (L 15))) (L 15)) (S 4 1329 (L 15) (S 4 11 (L 15) (S 1 665 (S 3 12691 (S 2 14611 (E [63,31,31,63,31,31,31,95,31,63,31,63,31,31,63,63,31,31,31,95]) (L 15)) (L 15)) (S 3 12691 (S 2 14611 (E [63,31,31,63,31,31,31,95,31,63,31,63,31,31,63,63,31,31,31,95]) (L 15)) (L 15))))))
private theorem ok_sub_170_31_13_123 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_122 sub_170_31_13_123 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_125 := splitOut cur_170_31_13_109 0 66263137
private def cur_170_31_13_126 := splitIn cur_170_31_13_125 3 264706145
private def sub_170_31_13_127 : I2Cert := (S 2 264706145 (S 3 14666 (S 2 13130 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (S 4 1329 (L 15) (S 3 104 (L 7) (L 15)))) (S 2 13130 (L 15) (L 15))) (S 3 14666 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (S 4 1329 (L 15) (S 4 11 (L 15) (S 1 665 (S 0 4505 (S 2 14611 (L 15) (L 15)) (L 15)) (S 0 4505 (S 2 14611 (L 15) (L 15)) (L 15)))))))
private theorem ok_sub_170_31_13_127 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_126 sub_170_31_13_127 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_129 := splitOut cur_170_31_13_125 3 264706145
private def cur_170_31_13_130 := splitIn cur_170_31_13_129 2 264706145
private def cur_170_31_13_131 := splitIn cur_170_31_13_130 2 13130
private def sub_170_31_13_132 : I2Cert := (L 15)
private theorem ok_sub_170_31_13_132 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_131 sub_170_31_13_132 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_134 := splitOut cur_170_31_13_130 2 13130
private def cur_170_31_13_135 := splitIn cur_170_31_13_134 4 1329
private def sub_170_31_13_136 : I2Cert := (L 15)
private theorem ok_sub_170_31_13_136 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_135 sub_170_31_13_136 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_138 := splitOut cur_170_31_13_134 4 1329
private def sub_170_31_13_139 : I2Cert := (S 4 11 (L 15) (S 1 665 (S 0 4505 (S 3 12691 (S 4 4 (L 15) (S 1 3 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15)))) (L 15)) (L 15)) (S 0 4505 (S 3 12691 (S 4 4 (L 15) (S 1 17 (S 3 97 (L 15) (L 15)) (S 1 2 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15))))) (L 15)) (L 15))))
private theorem ok_sub_170_31_13_139 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_138 sub_170_31_13_139 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_141 := splitOut cur_170_31_13_129 2 264706145
private def cur_170_31_13_142 := splitIn cur_170_31_13_141 4 1329
private def sub_170_31_13_143 : I2Cert := (L 15)
private theorem ok_sub_170_31_13_143 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_142 sub_170_31_13_143 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_145 := splitOut cur_170_31_13_141 4 1329
private def cur_170_31_13_146 := splitIn cur_170_31_13_145 4 11
private def sub_170_31_13_147 : I2Cert := (L 15)
private theorem ok_sub_170_31_13_147 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_146 sub_170_31_13_147 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_149 := splitOut cur_170_31_13_145 4 11
private def cur_170_31_13_150 := splitIn cur_170_31_13_149 1 665
private def cur_170_31_13_151 := splitIn cur_170_31_13_150 0 4505
private def cur_170_31_13_152 := splitIn cur_170_31_13_151 3 12691
private def sub_170_31_13_153 : I2Cert := (S 2 14611 (S 4 4 (L 15) (L 15)) (S 4 4 (L 15) (S 1 3 (S 2 84 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15))) (S 2 84 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15))))))
private theorem ok_sub_170_31_13_153 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_152 sub_170_31_13_153 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_155 := splitOut cur_170_31_13_151 3 12691
private def cur_170_31_13_156 := splitIn cur_170_31_13_155 2 14611
private def sub_170_31_13_157 : I2Cert := (S 4 4 (L 15) (S 1 3 (S 2 97 (S 3 98 (S 0 13 (E [63,31,31,63,31,31,31,63,31,63,31,63,31,31,63,63,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15)) (S 2 97 (S 3 98 (S 0 13 (E [63,31,31,31,31,31,31,63,31,63,31,31,31,31,63,31,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15))))
private theorem ok_sub_170_31_13_157 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_156 sub_170_31_13_157 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_159 := splitOut cur_170_31_13_155 2 14611
private def sub_170_31_13_160 : I2Cert := (S 4 4 (L 15) (S 1 3 (S 3 98 (S 2 84 (S 0 13 (E [63,31,31,63,31,31,31,63,31,63,31,63,31,31,63,63,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15)) (S 3 98 (S 2 84 (S 0 13 (E [63,31,31,31,31,31,31,63,31,63,31,31,31,31,63,31,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15))))
private theorem ok_sub_170_31_13_160 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_159 sub_170_31_13_160 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_162 := splitOut cur_170_31_13_150 0 4505
private def sub_170_31_13_163 : I2Cert := (S 3 12691 (S 2 14611 (L 15) (S 4 4 (L 15) (L 15))) (S 2 14611 (L 15) (L 15)))
private theorem ok_sub_170_31_13_163 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_162 sub_170_31_13_163 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_165 := splitOut cur_170_31_13_149 1 665
private def cur_170_31_13_166 := splitIn cur_170_31_13_165 0 4505
private def cur_170_31_13_167 := splitIn cur_170_31_13_166 3 12691
private def sub_170_31_13_168 : I2Cert := (S 2 14611 (S 4 4 (L 15) (L 15)) (S 4 4 (L 15) (S 1 17 (S 2 84 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15))) (S 1 2 (S 2 84 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15))) (S 2 84 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15)))))))
private theorem ok_sub_170_31_13_168 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_167 sub_170_31_13_168 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_170 := splitOut cur_170_31_13_166 3 12691
private def cur_170_31_13_171 := splitIn cur_170_31_13_170 2 14611
private def cur_170_31_13_172 := splitIn cur_170_31_13_171 4 4
private def sub_170_31_13_173 : I2Cert := (L 15)
private theorem ok_sub_170_31_13_173 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_172 sub_170_31_13_173 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_175 := splitOut cur_170_31_13_171 4 4
private def sub_170_31_13_176 : I2Cert := (S 1 17 (S 2 97 (S 3 98 (S 0 13 (E [63,31,31,63,31,31,31,63,31,63,31,63,31,31,63,63,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15)) (S 1 2 (S 2 97 (S 3 98 (S 0 13 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15)) (S 2 97 (S 3 98 (S 0 13 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15))))
private theorem ok_sub_170_31_13_176 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_175 sub_170_31_13_176 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_178 := splitOut cur_170_31_13_170 2 14611
private def cur_170_31_13_179 := splitIn cur_170_31_13_178 4 4
private def sub_170_31_13_180 : I2Cert := (L 15)
private theorem ok_sub_170_31_13_180 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_179 sub_170_31_13_180 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_182 := splitOut cur_170_31_13_178 4 4
private def sub_170_31_13_183 : I2Cert := (S 1 17 (S 3 98 (S 2 84 (S 0 13 (E [63,31,31,63,31,31,31,63,31,63,31,63,31,31,63,63,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15)) (S 1 2 (S 3 98 (S 2 84 (S 0 13 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15)) (S 3 98 (S 2 84 (S 0 13 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15))))
private theorem ok_sub_170_31_13_183 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_182 sub_170_31_13_183 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_13_185 := splitOut cur_170_31_13_165 0 4505
private def sub_170_31_13_186 : I2Cert := (S 3 12691 (S 2 14611 (L 15) (S 4 4 (L 15) (L 15))) (S 2 14611 (L 15) (L 15)))
private theorem ok_sub_170_31_13_186 : checkI2Cert booksS2 bp_170_31_13 [1, 2, 4, 8, 16] cur_170_31_13_185 sub_170_31_13_186 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_13 : I2Cert := (S 4 2690591 sub_170_31_13_3 (S 1 336271 (S 0 66263137 (S 3 264706145 (S 2 264706145 (S 0 6442 sub_170_31_13_11 sub_170_31_13_14) (S 0 6442 sub_170_31_13_18 sub_170_31_13_21)) (S 2 264706145 sub_170_31_13_25 (S 0 6442 sub_170_31_13_29 sub_170_31_13_32))) (S 3 264706145 (S 2 264706145 sub_170_31_13_37 (S 1 275 sub_170_31_13_41 sub_170_31_13_44)) (S 2 264706145 (S 1 275 sub_170_31_13_49 (S 2 13130 sub_170_31_13_53 (S 4 1329 sub_170_31_13_57 sub_170_31_13_60))) (S 1 275 (S 4 1329 sub_170_31_13_65 (S 4 11 sub_170_31_13_69 sub_170_31_13_72)) (S 4 1329 sub_170_31_13_76 (S 4 11 sub_170_31_13_80 (S 1 9 (S 0 4505 (S 3 12691 sub_170_31_13_86 sub_170_31_13_89) sub_170_31_13_92) (S 0 4505 (S 1 2 sub_170_31_13_97 (S 3 12691 sub_170_31_13_101 sub_170_31_13_104)) sub_170_31_13_107)))))))) (S 0 66263137 (S 3 264706145 (S 2 264706145 sub_170_31_13_113 sub_170_31_13_116) (S 2 264706145 sub_170_31_13_120 sub_170_31_13_123)) (S 3 264706145 sub_170_31_13_127 (S 2 264706145 (S 2 13130 sub_170_31_13_132 (S 4 1329 sub_170_31_13_136 sub_170_31_13_139)) (S 4 1329 sub_170_31_13_143 (S 4 11 sub_170_31_13_147 (S 1 665 (S 0 4505 (S 3 12691 sub_170_31_13_153 (S 2 14611 sub_170_31_13_157 sub_170_31_13_160)) sub_170_31_13_163) (S 0 4505 (S 3 12691 sub_170_31_13_168 (S 2 14611 (S 4 4 sub_170_31_13_173 sub_170_31_13_176) (S 4 4 sub_170_31_13_180 sub_170_31_13_183))) sub_170_31_13_186)))))))))
private theorem ok_170_31_13 : checkEntry [1, 2, 4, 8, 16] 31 13 c_170_31_13 = true := (checkI2Cert_S ok_sub_170_31_13_3 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_13_11 ok_sub_170_31_13_14) (checkI2Cert_S ok_sub_170_31_13_18 ok_sub_170_31_13_21)) (checkI2Cert_S ok_sub_170_31_13_25 (checkI2Cert_S ok_sub_170_31_13_29 ok_sub_170_31_13_32))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_13_37 (checkI2Cert_S ok_sub_170_31_13_41 ok_sub_170_31_13_44)) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_13_49 (checkI2Cert_S ok_sub_170_31_13_53 (checkI2Cert_S ok_sub_170_31_13_57 ok_sub_170_31_13_60))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_13_65 (checkI2Cert_S ok_sub_170_31_13_69 ok_sub_170_31_13_72)) (checkI2Cert_S ok_sub_170_31_13_76 (checkI2Cert_S ok_sub_170_31_13_80 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_13_86 ok_sub_170_31_13_89) ok_sub_170_31_13_92) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_13_97 (checkI2Cert_S ok_sub_170_31_13_101 ok_sub_170_31_13_104)) ok_sub_170_31_13_107)))))))) (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_13_113 ok_sub_170_31_13_116) (checkI2Cert_S ok_sub_170_31_13_120 ok_sub_170_31_13_123)) (checkI2Cert_S ok_sub_170_31_13_127 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_13_132 (checkI2Cert_S ok_sub_170_31_13_136 ok_sub_170_31_13_139)) (checkI2Cert_S ok_sub_170_31_13_143 (checkI2Cert_S ok_sub_170_31_13_147 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_13_153 (checkI2Cert_S ok_sub_170_31_13_157 ok_sub_170_31_13_160)) ok_sub_170_31_13_163) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_13_168 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_13_173 ok_sub_170_31_13_176) (checkI2Cert_S ok_sub_170_31_13_180 ok_sub_170_31_13_183))) ok_sub_170_31_13_186)))))))))
private def bp_170_31_14 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 14)
private def cur_170_31_14_0 := partCur [1, 2, 4, 8, 16] 31 14
private def cur_170_31_14_2 := splitIn cur_170_31_14_0 4 2690591
private def sub_170_31_14_3 : I2Cert := (L 15)
private theorem ok_sub_170_31_14_3 : checkI2Cert booksS2 bp_170_31_14 [1, 2, 4, 8, 16] cur_170_31_14_2 sub_170_31_14_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_14_5 := splitOut cur_170_31_14_0 4 2690591
private def cur_170_31_14_6 := splitIn cur_170_31_14_5 0 336271
private def sub_170_31_14_7 : I2Cert := (S 3 264706145 (S 1 130488417 (S 2 264706145 (S 3 14666 (E [63,95,95,95,94]) (E [63,63,95,95,95,95,95,63,63,94])) (L 15)) (S 2 264706145 (S 3 14666 (E [31,63,63,63,31,63,31,95,31,94]) (E [31,63,63,63,63,63,31,63,63,31,63,63,31,63,94])) (L 15))) (L 15))
private theorem ok_sub_170_31_14_7 : checkI2Cert booksS2 bp_170_31_14 [1, 2, 4, 8, 16] cur_170_31_14_6 sub_170_31_14_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_14_9 := splitOut cur_170_31_14_5 0 336271
private def cur_170_31_14_10 := splitIn cur_170_31_14_9 3 264706145
private def sub_170_31_14_11 : I2Cert := (S 1 130488417 (S 2 264706145 (S 3 14666 (S 1 6504 (S 2 13130 (E [63,63,95,95,95]) (E [31,63,31,63,63,63,31,95,31,95])) (S 2 13130 (L 15) (E [31,63,63,31,63,63,31,63,63,31,63,63,31,63,95]))) (S 1 6504 (S 2 13130 (E [63,63,63,63,95,63,63,63,63,95]) (E [31,63,63,31,63,63,63,63,63,31,63,63,31,63,95])) (S 2 13130 (E [63,31,63,63,31,31,63,63,63,31,63,31,31,31,63]) (L 15)))) (S 3 14666 (L 15) (L 15))) (S 2 264706145 (S 3 14666 (S 2 13130 (E [31,63,63,63,31,63,31,63,31,95]) (E [31,31,63,63,31,63,31,63,63,31,31,63,31,31,95])) (S 2 13130 (E [31,31,63,63,31,63,31,63,63,31,63,63,31,31,95]) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,95]))) (S 3 14666 (L 15) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,95]))))
private theorem ok_sub_170_31_14_11 : checkI2Cert booksS2 bp_170_31_14 [1, 2, 4, 8, 16] cur_170_31_14_10 sub_170_31_14_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_14_13 := splitOut cur_170_31_14_9 3 264706145
private def sub_170_31_14_14 : I2Cert := (S 1 130488417 (S 2 264706145 (S 1 6504 (S 2 13130 (E [31,63,31,63,31,95,63,63,31,95]) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,95])) (S 2 13130 (L 15) (E [63,31,31,63,63,31,31,63,63,63,31,63,63,31,63,63,63,31,31,95]))) (L 15)) (S 2 264706145 (S 2 13130 (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,95]) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,95])) (L 15)))
private theorem ok_sub_170_31_14_14 : checkI2Cert booksS2 bp_170_31_14 [1, 2, 4, 8, 16] cur_170_31_14_13 sub_170_31_14_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_14 : I2Cert := (S 4 2690591 sub_170_31_14_3 (S 0 336271 sub_170_31_14_7 (S 3 264706145 sub_170_31_14_11 sub_170_31_14_14)))
private theorem ok_170_31_14 : checkEntry [1, 2, 4, 8, 16] 31 14 c_170_31_14 = true := (checkI2Cert_S ok_sub_170_31_14_3 (checkI2Cert_S ok_sub_170_31_14_7 (checkI2Cert_S ok_sub_170_31_14_11 ok_sub_170_31_14_14)))
private def bp_170_31_15 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 15)
private def cur_170_31_15_0 := partCur [1, 2, 4, 8, 16] 31 15
private def cur_170_31_15_2 := splitIn cur_170_31_15_0 4 2690591
private def sub_170_31_15_3 : I2Cert := (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 2 264706145 (S 0 4904 (E [77,93,93,93,77]) (L 15)) (L 15)) (S 2 264706145 (S 0 4904 (E [93,62,93,93,93,93,93,93,93,77]) (L 15)) (L 15))) (L 15)) (S 0 15 (L 15) (L 15)))
private theorem ok_sub_170_31_15_3 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_2 sub_170_31_15_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_5 := splitOut cur_170_31_15_0 4 2690591
private def cur_170_31_15_6 := splitIn cur_170_31_15_5 0 66263137
private def cur_170_31_15_7 := splitIn cur_170_31_15_6 3 264706145
private def cur_170_31_15_8 := splitIn cur_170_31_15_7 1 130488417
private def cur_170_31_15_9 := splitIn cur_170_31_15_8 2 264706145
private def cur_170_31_15_10 := splitIn cur_170_31_15_9 0 6442
private def sub_170_31_15_11 : I2Cert := (S 3 14666 (S 1 6504 (S 2 13130 (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (E [63,31,63,63,63,95,63,95,31,95])) (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (E [31,63,63,31,63,63,31,63,63,31,63,95,31,63,95]))) (S 2 13130 (S 0 56 (S 4 1329 (L 15) (L 15)) (E [63,31,31,31,63,31,63,63,63,63,63,63,31,31,95])) (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (E [31,63,31,31,31,31,63,31,31,31,31,31,31,63,63,63,31,31,31,95])))) (S 1 6504 (S 2 13130 (L 15) (L 15)) (S 2 13130 (L 15) (L 15))))
private theorem ok_sub_170_31_15_11 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_10 sub_170_31_15_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_13 := splitOut cur_170_31_15_9 0 6442
private def sub_170_31_15_14 : I2Cert := (S 3 14666 (S 1 6504 (S 2 13130 (E [63,63,63,63,63,95,63,95,63,95]) (S 4 1329 (E [31,63,63,31,63,63,63,63,63,31,63,95,31,63,95]) (E [31,63,63,31,63,63,63,63,63,31,63,95,31,63,95]))) (S 2 13130 (E [63,31,31,31,63,31,63,63,63,63,63,63,31,31,95]) (S 4 1329 (E [31,63,31,31,31,31,63,31,31,31,31,31,31,63,63,63,31,31,31,63]) (E [31,63,31,31,31,31,63,31,31,31,31,31,31,63,63,63,31,31,31,95])))) (S 1 6504 (S 2 13130 (E [63,63,63,63,63,63,63,95,63,63,63,63,63,63,95]) (E [63,31,63,63,63,31,63,63,63,63,63,63,63,31,63,63,63,31,63,95])) (S 2 13130 (E [63,31,31,31,31,63,31,31,63,63,63,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63]))))
private theorem ok_sub_170_31_15_14 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_13 sub_170_31_15_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_16 := splitOut cur_170_31_15_8 2 264706145
private def cur_170_31_15_17 := splitIn cur_170_31_15_16 0 6442
private def sub_170_31_15_18 : I2Cert := (S 3 14666 (S 1 6504 (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (L 15)) (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (L 15))) (S 1 6504 (S 0 56 (S 4 1329 (L 15) (S 1 56 (S 0 4 (L 15) (L 15)) (S 0 4 (L 15) (L 15)))) (E [63,31,63,63,63,31,63,63,63,63,63,63,63,31,63,63,63,31,63,95])) (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (L 15))) (L 15))))
private theorem ok_sub_170_31_15_18 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_17 sub_170_31_15_18 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_20 := splitOut cur_170_31_15_16 0 6442
private def sub_170_31_15_21 : I2Cert := (S 3 14666 (S 1 6504 (S 4 1329 (L 15) (S 3 104 (E [31,63,63,31,63,63,63,63,63,31,63,63,31,63,95]) (E [63,31,63,63,63,31,63,63,63,63,63,63,63,31,63,63,63,31,63,95]))) (S 4 1329 (L 15) (S 3 104 (L 7) (L 15)))) (L 15))
private theorem ok_sub_170_31_15_21 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_20 sub_170_31_15_21 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_23 := splitOut cur_170_31_15_7 1 130488417
private def cur_170_31_15_24 := splitIn cur_170_31_15_23 2 264706145
private def sub_170_31_15_25 : I2Cert := (S 0 6442 (S 3 14666 (S 2 13130 (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (E [31,63,31,31,31,31,31,63,63,31,63,63,31,31,95])) (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (E [31,31,63,31,63,31,31,31,31,31,31,31,31,31,63,63,31,31,31,95]))) (S 2 13130 (L 15) (L 15))) (S 3 14666 (S 2 13130 (E [31,63,63,63,63,63,31,63,63,31,63,63,31,63,95]) (S 4 1329 (E [31,31,63,63,63,31,63,63,31,63,63,63,31,31,63,63,31,31,63,95]) (E [31,31,63,63,63,31,63,63,31,63,63,63,31,31,63,63,31,31,63,95]))) (S 2 13130 (E [31,63,63,31,63,31,63,31,31,63,63,63,31,31,63,31,31,31,63,95]) (E [63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,95]))))
private theorem ok_sub_170_31_15_25 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_24 sub_170_31_15_25 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_27 := splitOut cur_170_31_15_23 2 264706145
private def sub_170_31_15_28 : I2Cert := (S 0 6442 (S 3 14666 (S 0 56 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (L 15)) (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (L 15))) (L 15))) (S 3 14666 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,95])))
private theorem ok_sub_170_31_15_28 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_27 sub_170_31_15_28 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_30 := splitOut cur_170_31_15_6 3 264706145
private def cur_170_31_15_31 := splitIn cur_170_31_15_30 1 130488417
private def cur_170_31_15_32 := splitIn cur_170_31_15_31 2 264706145
private def sub_170_31_15_33 : I2Cert := (S 0 6442 (S 1 6504 (S 2 13130 (S 0 56 (S 4 1329 (L 15) (S 2 104 (L 11) (L 15))) (E [63,31,31,63,31,63,63,31,95,31,63,31,31,31,95])) (S 0 56 (S 4 1329 (L 15) (S 1 56 (S 0 4 (L 15) (E [63,31,31,31,63,31,31,63,31,31,31,31,31,31,63,31,31,31,31,95])) (S 0 4 (L 15) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95])))) (E [63,31,31,63,63,31,31,63,63,63,31,63,63,31,63,63,63,31,31,95]))) (S 2 13130 (L 15) (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (E [31,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95]))) (E [63,31,31,31,31,31,63,31,31,31,31,31,31,31,31,31,31,31,63,31,31,31,31,31,95])))) (S 1 6504 (S 2 13130 (E [63,31,63,63,31,63,63,31,95,63,63,63,63,31,95]) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,95])) (S 2 13130 (E [63,31,31,31,31,63,31,31,63,63,31,63,31,31,63,31,31,31,31,63]) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95]))))
private theorem ok_sub_170_31_15_33 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_32 sub_170_31_15_33 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_35 := splitOut cur_170_31_15_31 2 264706145
private def cur_170_31_15_36 := splitIn cur_170_31_15_35 0 6442
private def sub_170_31_15_37 : I2Cert := (S 1 6504 (S 0 56 (S 4 1329 (L 15) (S 1 56 (S 0 4 (L 15) (L 15)) (S 0 4 (L 15) (L 15)))) (L 15)) (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (L 15))) (L 15)))
private theorem ok_sub_170_31_15_37 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_36 sub_170_31_15_37 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_39 := splitOut cur_170_31_15_35 0 6442
private def sub_170_31_15_40 : I2Cert := (S 1 6504 (S 4 1329 (L 15) (S 1 56 (S 1 4 (L 13) (S 4 11 (L 15) (S 3 12691 (S 2 14611 (L 15) (L 15)) (L 15)))) (S 4 11 (L 15) (S 3 12691 (S 2 14611 (E [63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,95]) (L 15)) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,95]))))) (S 4 1329 (L 15) (S 4 11 (L 15) (S 3 12691 (S 2 14611 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95]) (L 15)) (L 15)))))
private theorem ok_sub_170_31_15_40 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_39 sub_170_31_15_40 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_42 := splitOut cur_170_31_15_30 1 130488417
private def cur_170_31_15_43 := splitIn cur_170_31_15_42 2 264706145
private def sub_170_31_15_44 : I2Cert := (S 0 6442 (S 2 13130 (S 0 56 (S 4 1329 (L 15) (S 2 104 (L 11) (L 15))) (E [31,63,31,31,63,31,31,31,31,63,31,63,31,31,63,31,31,31,31,95])) (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (L 15))) (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95]))) (S 2 13130 (E [31,63,31,63,63,63,31,63,31,63,31,63,31,63,63,63,31,63,31,95]) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,95])))
private theorem ok_sub_170_31_15_44 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_43 sub_170_31_15_44 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_46 := splitOut cur_170_31_15_42 2 264706145
private def sub_170_31_15_47 : I2Cert := (S 0 6442 (S 0 56 (S 4 1329 (L 15) (S 0 4 (L 15) (L 15))) (L 15)) (S 4 1329 (L 15) (S 4 11 (L 15) (S 1 12691 (S 3 12691 (S 2 14611 (E [63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,95]) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,95])) (L 15)) (S 3 12691 (S 2 14611 (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,95]) (L 15)) (L 15))))))
private theorem ok_sub_170_31_15_47 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_46 sub_170_31_15_47 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_49 := splitOut cur_170_31_15_5 0 66263137
private def cur_170_31_15_50 := splitIn cur_170_31_15_49 3 264706145
private def cur_170_31_15_51 := splitIn cur_170_31_15_50 1 130488417
private def cur_170_31_15_52 := splitIn cur_170_31_15_51 2 264706145
private def sub_170_31_15_53 : I2Cert := (S 3 14666 (S 1 6504 (S 2 13130 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (S 4 1329 (L 15) (S 3 104 (L 7) (L 15)))) (S 2 13130 (S 4 1329 (L 15) (L 15)) (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))))) (S 1 6504 (S 2 13130 (L 15) (L 15)) (S 2 13130 (L 15) (L 15))))
private theorem ok_sub_170_31_15_53 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_52 sub_170_31_15_53 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_55 := splitOut cur_170_31_15_51 2 264706145
private def cur_170_31_15_56 := splitIn cur_170_31_15_55 3 14666
private def sub_170_31_15_57 : I2Cert := (S 1 6504 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))))
private theorem ok_sub_170_31_15_57 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_56 sub_170_31_15_57 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_59 := splitOut cur_170_31_15_55 3 14666
private def sub_170_31_15_60 : I2Cert := (S 1 6504 (S 4 1329 (L 15) (S 1 56 (S 1 4 (L 13) (L 15)) (S 4 11 (L 15) (S 0 4505 (S 2 14611 (L 15) (L 15)) (L 15))))) (S 4 1329 (L 15) (S 4 11 (L 15) (S 0 4505 (S 2 14611 (L 15) (L 15)) (L 15)))))
private theorem ok_sub_170_31_15_60 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_59 sub_170_31_15_60 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_62 := splitOut cur_170_31_15_50 1 130488417
private def cur_170_31_15_63 := splitIn cur_170_31_15_62 2 264706145
private def sub_170_31_15_64 : I2Cert := (S 3 14666 (S 2 13130 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (S 4 1329 (L 15) (S 3 104 (L 7) (L 15)))) (S 2 13130 (L 15) (L 15)))
private theorem ok_sub_170_31_15_64 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_63 sub_170_31_15_64 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_66 := splitOut cur_170_31_15_62 2 264706145
private def sub_170_31_15_67 : I2Cert := (S 3 14666 (S 4 1329 (L 15) (S 3 104 (L 7) (L 15))) (S 4 1329 (L 15) (S 4 11 (L 15) (S 1 12691 (S 0 4505 (S 2 14611 (L 15) (L 15)) (L 15)) (S 0 4505 (S 2 14611 (L 15) (L 15)) (L 15))))))
private theorem ok_sub_170_31_15_67 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_66 sub_170_31_15_67 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_69 := splitOut cur_170_31_15_49 3 264706145
private def cur_170_31_15_70 := splitIn cur_170_31_15_69 1 130488417
private def cur_170_31_15_71 := splitIn cur_170_31_15_70 2 264706145
private def cur_170_31_15_72 := splitIn cur_170_31_15_71 1 6504
private def sub_170_31_15_73 : I2Cert := (S 2 13130 (L 15) (S 4 1329 (L 15) (S 1 56 (S 1 4 (L 13) (L 15)) (S 4 11 (L 15) (S 0 4505 (S 3 12691 (S 4 4 (L 15) (S 3 97 (L 15) (L 15))) (L 15)) (L 15))))))
private theorem ok_sub_170_31_15_73 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_72 sub_170_31_15_73 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_75 := splitOut cur_170_31_15_71 1 6504
private def sub_170_31_15_76 : I2Cert := (S 2 13130 (L 15) (S 4 1329 (L 15) (S 4 11 (L 15) (S 0 4505 (S 3 12691 (L 15) (L 15)) (L 15)))))
private theorem ok_sub_170_31_15_76 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_75 sub_170_31_15_76 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_78 := splitOut cur_170_31_15_70 2 264706145
private def cur_170_31_15_79 := splitIn cur_170_31_15_78 1 6504
private def cur_170_31_15_80 := splitIn cur_170_31_15_79 4 1329
private def sub_170_31_15_81 : I2Cert := (L 15)
private theorem ok_sub_170_31_15_81 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_80 sub_170_31_15_81 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_83 := splitOut cur_170_31_15_79 4 1329
private def cur_170_31_15_84 := splitIn cur_170_31_15_83 1 56
private def sub_170_31_15_85 : I2Cert := (S 1 4 (L 13) (S 4 11 (L 15) (S 0 4505 (S 3 12691 (S 2 14611 (L 15) (S 4 4 (L 15) (L 15))) (S 2 14611 (L 15) (L 15))) (S 3 12691 (S 2 14611 (L 15) (S 4 4 (L 15) (L 15))) (S 2 14611 (L 15) (L 15))))))
private theorem ok_sub_170_31_15_85 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_84 sub_170_31_15_85 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_87 := splitOut cur_170_31_15_83 1 56
private def cur_170_31_15_88 := splitIn cur_170_31_15_87 4 11
private def sub_170_31_15_89 : I2Cert := (L 15)
private theorem ok_sub_170_31_15_89 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_88 sub_170_31_15_89 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_91 := splitOut cur_170_31_15_87 4 11
private def cur_170_31_15_92 := splitIn cur_170_31_15_91 0 4505
private def cur_170_31_15_93 := splitIn cur_170_31_15_92 3 12691
private def sub_170_31_15_94 : I2Cert := (S 2 14611 (S 4 4 (L 15) (L 15)) (S 4 4 (L 15) (S 2 84 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15)))))
private theorem ok_sub_170_31_15_94 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_93 sub_170_31_15_94 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_96 := splitOut cur_170_31_15_92 3 12691
private def sub_170_31_15_97 : I2Cert := (S 2 14611 (S 4 4 (L 15) (S 2 97 (S 3 98 (S 0 13 (E [63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,95]) (S 1 4 (L 15) (S 4 2 (L 15) (L 15)))) (L 15)) (L 15))) (S 4 4 (L 15) (S 3 98 (S 2 84 (S 0 13 (E [63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,95]) (S 1 4 (L 15) (S 4 2 (L 15) (L 15)))) (L 15)) (L 15))))
private theorem ok_sub_170_31_15_97 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_96 sub_170_31_15_97 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_99 := splitOut cur_170_31_15_91 0 4505
private def sub_170_31_15_100 : I2Cert := (S 3 12691 (S 2 14611 (L 15) (S 4 4 (L 15) (L 15))) (S 2 14611 (L 15) (L 15)))
private theorem ok_sub_170_31_15_100 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_99 sub_170_31_15_100 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_102 := splitOut cur_170_31_15_78 1 6504
private def cur_170_31_15_103 := splitIn cur_170_31_15_102 4 1329
private def sub_170_31_15_104 : I2Cert := (L 15)
private theorem ok_sub_170_31_15_104 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_103 sub_170_31_15_104 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_106 := splitOut cur_170_31_15_102 4 1329
private def cur_170_31_15_107 := splitIn cur_170_31_15_106 4 11
private def sub_170_31_15_108 : I2Cert := (L 15)
private theorem ok_sub_170_31_15_108 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_107 sub_170_31_15_108 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_110 := splitOut cur_170_31_15_106 4 11
private def cur_170_31_15_111 := splitIn cur_170_31_15_110 0 4505
private def sub_170_31_15_112 : I2Cert := (S 3 12691 (S 2 14611 (S 4 4 (L 15) (L 15)) (S 4 4 (L 15) (S 1 42 (L 15) (S 2 84 (L 15) (S 3 97 (L 15) (L 15)))))) (S 2 14611 (L 15) (S 4 4 (L 15) (L 15))))
private theorem ok_sub_170_31_15_112 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_111 sub_170_31_15_112 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_114 := splitOut cur_170_31_15_110 0 4505
private def sub_170_31_15_115 : I2Cert := (S 3 12691 (S 2 14611 (L 15) (S 4 4 (L 15) (L 15))) (S 2 14611 (L 15) (L 15)))
private theorem ok_sub_170_31_15_115 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_114 sub_170_31_15_115 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_117 := splitOut cur_170_31_15_69 1 130488417
private def cur_170_31_15_118 := splitIn cur_170_31_15_117 2 264706145
private def cur_170_31_15_119 := splitIn cur_170_31_15_118 2 13130
private def sub_170_31_15_120 : I2Cert := (L 15)
private theorem ok_sub_170_31_15_120 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_119 sub_170_31_15_120 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_122 := splitOut cur_170_31_15_118 2 13130
private def cur_170_31_15_123 := splitIn cur_170_31_15_122 4 1329
private def sub_170_31_15_124 : I2Cert := (L 15)
private theorem ok_sub_170_31_15_124 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_123 sub_170_31_15_124 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_126 := splitOut cur_170_31_15_122 4 1329
private def cur_170_31_15_127 := splitIn cur_170_31_15_126 4 11
private def sub_170_31_15_128 : I2Cert := (L 15)
private theorem ok_sub_170_31_15_128 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_127 sub_170_31_15_128 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_130 := splitOut cur_170_31_15_126 4 11
private def sub_170_31_15_131 : I2Cert := (S 1 12691 (S 0 4505 (S 3 12691 (S 4 4 (L 15) (S 1 97 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15)))) (L 15)) (L 15)) (S 0 4505 (S 3 12691 (S 4 4 (L 15) (S 1 98 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15)))) (L 15)) (L 15)))
private theorem ok_sub_170_31_15_131 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_130 sub_170_31_15_131 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_133 := splitOut cur_170_31_15_117 2 264706145
private def cur_170_31_15_134 := splitIn cur_170_31_15_133 4 1329
private def sub_170_31_15_135 : I2Cert := (L 15)
private theorem ok_sub_170_31_15_135 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_134 sub_170_31_15_135 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_137 := splitOut cur_170_31_15_133 4 1329
private def cur_170_31_15_138 := splitIn cur_170_31_15_137 4 11
private def sub_170_31_15_139 : I2Cert := (L 15)
private theorem ok_sub_170_31_15_139 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_138 sub_170_31_15_139 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_141 := splitOut cur_170_31_15_137 4 11
private def cur_170_31_15_142 := splitIn cur_170_31_15_141 1 12691
private def cur_170_31_15_143 := splitIn cur_170_31_15_142 0 4505
private def cur_170_31_15_144 := splitIn cur_170_31_15_143 3 12691
private def sub_170_31_15_145 : I2Cert := (S 2 14611 (S 4 4 (L 15) (L 15)) (S 4 4 (L 15) (S 1 97 (S 2 84 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15))) (S 2 84 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15))))))
private theorem ok_sub_170_31_15_145 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_144 sub_170_31_15_145 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_147 := splitOut cur_170_31_15_143 3 12691
private def cur_170_31_15_148 := splitIn cur_170_31_15_147 2 14611
private def sub_170_31_15_149 : I2Cert := (S 4 4 (L 15) (S 1 97 (S 2 97 (S 3 98 (S 0 13 (E [63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,95]) (S 1 4 (S 4 2 (L 15) (L 15)) (S 4 2 (L 15) (L 15)))) (L 15)) (L 15)) (S 2 97 (S 3 98 (S 0 13 (E [63,31,63,63,31,31,63,63,63,31,31,31,63,63,31,31,31,63,63,31,31,31,63,63,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15))))
private theorem ok_sub_170_31_15_149 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_148 sub_170_31_15_149 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_151 := splitOut cur_170_31_15_147 2 14611
private def sub_170_31_15_152 : I2Cert := (S 4 4 (L 15) (S 1 97 (S 3 98 (S 2 84 (S 0 13 (E [63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,95]) (S 1 4 (S 4 2 (L 15) (L 15)) (S 4 2 (L 15) (L 15)))) (L 15)) (L 15)) (S 3 98 (S 2 84 (S 0 13 (E [63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15))))
private theorem ok_sub_170_31_15_152 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_151 sub_170_31_15_152 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_154 := splitOut cur_170_31_15_142 0 4505
private def sub_170_31_15_155 : I2Cert := (S 3 12691 (S 2 14611 (L 15) (S 4 4 (L 15) (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,95]))) (S 2 14611 (L 15) (L 15)))
private theorem ok_sub_170_31_15_155 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_154 sub_170_31_15_155 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_157 := splitOut cur_170_31_15_141 1 12691
private def cur_170_31_15_158 := splitIn cur_170_31_15_157 0 4505
private def cur_170_31_15_159 := splitIn cur_170_31_15_158 3 12691
private def sub_170_31_15_160 : I2Cert := (S 2 14611 (S 4 4 (L 15) (L 15)) (S 4 4 (L 15) (S 1 98 (S 2 84 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15))) (S 2 84 (S 3 97 (L 15) (L 15)) (S 3 97 (L 15) (L 15))))))
private theorem ok_sub_170_31_15_160 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_159 sub_170_31_15_160 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_162 := splitOut cur_170_31_15_158 3 12691
private def cur_170_31_15_163 := splitIn cur_170_31_15_162 2 14611
private def sub_170_31_15_164 : I2Cert := (S 4 4 (L 15) (S 1 98 (S 2 97 (S 3 98 (S 0 13 (E [63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15)) (S 2 97 (S 3 98 (S 0 13 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15))))
private theorem ok_sub_170_31_15_164 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_163 sub_170_31_15_164 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_166 := splitOut cur_170_31_15_162 2 14611
private def sub_170_31_15_167 : I2Cert := (S 4 4 (L 15) (S 1 98 (S 3 98 (S 2 84 (S 0 13 (E [63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,31,63,63,63,63,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15)) (S 3 98 (S 2 84 (S 0 13 (E [63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,63,31,31,31,31,31,95]) (S 4 2 (L 15) (L 15))) (L 15)) (L 15))))
private theorem ok_sub_170_31_15_167 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_166 sub_170_31_15_167 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_15_169 := splitOut cur_170_31_15_157 0 4505
private def sub_170_31_15_170 : I2Cert := (S 3 12691 (S 2 14611 (L 15) (S 4 4 (L 15) (L 15))) (S 2 14611 (L 15) (L 15)))
private theorem ok_sub_170_31_15_170 : checkI2Cert booksS2 bp_170_31_15 [1, 2, 4, 8, 16] cur_170_31_15_169 sub_170_31_15_170 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_15 : I2Cert := (S 4 2690591 sub_170_31_15_3 (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 2 264706145 (S 0 6442 sub_170_31_15_11 sub_170_31_15_14) (S 0 6442 sub_170_31_15_18 sub_170_31_15_21)) (S 2 264706145 sub_170_31_15_25 sub_170_31_15_28)) (S 1 130488417 (S 2 264706145 sub_170_31_15_33 (S 0 6442 sub_170_31_15_37 sub_170_31_15_40)) (S 2 264706145 sub_170_31_15_44 sub_170_31_15_47))) (S 3 264706145 (S 1 130488417 (S 2 264706145 sub_170_31_15_53 (S 3 14666 sub_170_31_15_57 sub_170_31_15_60)) (S 2 264706145 sub_170_31_15_64 sub_170_31_15_67)) (S 1 130488417 (S 2 264706145 (S 1 6504 sub_170_31_15_73 sub_170_31_15_76) (S 1 6504 (S 4 1329 sub_170_31_15_81 (S 1 56 sub_170_31_15_85 (S 4 11 sub_170_31_15_89 (S 0 4505 (S 3 12691 sub_170_31_15_94 sub_170_31_15_97) sub_170_31_15_100)))) (S 4 1329 sub_170_31_15_104 (S 4 11 sub_170_31_15_108 (S 0 4505 sub_170_31_15_112 sub_170_31_15_115))))) (S 2 264706145 (S 2 13130 sub_170_31_15_120 (S 4 1329 sub_170_31_15_124 (S 4 11 sub_170_31_15_128 sub_170_31_15_131))) (S 4 1329 sub_170_31_15_135 (S 4 11 sub_170_31_15_139 (S 1 12691 (S 0 4505 (S 3 12691 sub_170_31_15_145 (S 2 14611 sub_170_31_15_149 sub_170_31_15_152)) sub_170_31_15_155) (S 0 4505 (S 3 12691 sub_170_31_15_160 (S 2 14611 sub_170_31_15_164 sub_170_31_15_167)) sub_170_31_15_170)))))))))
private theorem ok_170_31_15 : checkEntry [1, 2, 4, 8, 16] 31 15 c_170_31_15 = true := (checkI2Cert_S ok_sub_170_31_15_3 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_15_11 ok_sub_170_31_15_14) (checkI2Cert_S ok_sub_170_31_15_18 ok_sub_170_31_15_21)) (checkI2Cert_S ok_sub_170_31_15_25 ok_sub_170_31_15_28)) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_15_33 (checkI2Cert_S ok_sub_170_31_15_37 ok_sub_170_31_15_40)) (checkI2Cert_S ok_sub_170_31_15_44 ok_sub_170_31_15_47))) (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_15_53 (checkI2Cert_S ok_sub_170_31_15_57 ok_sub_170_31_15_60)) (checkI2Cert_S ok_sub_170_31_15_64 ok_sub_170_31_15_67)) (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_15_73 ok_sub_170_31_15_76) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_15_81 (checkI2Cert_S ok_sub_170_31_15_85 (checkI2Cert_S ok_sub_170_31_15_89 (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_15_94 ok_sub_170_31_15_97) ok_sub_170_31_15_100)))) (checkI2Cert_S ok_sub_170_31_15_104 (checkI2Cert_S ok_sub_170_31_15_108 (checkI2Cert_S ok_sub_170_31_15_112 ok_sub_170_31_15_115))))) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_15_120 (checkI2Cert_S ok_sub_170_31_15_124 (checkI2Cert_S ok_sub_170_31_15_128 ok_sub_170_31_15_131))) (checkI2Cert_S ok_sub_170_31_15_135 (checkI2Cert_S ok_sub_170_31_15_139 (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_15_145 (checkI2Cert_S ok_sub_170_31_15_149 ok_sub_170_31_15_152)) ok_sub_170_31_15_155) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_15_160 (checkI2Cert_S ok_sub_170_31_15_164 ok_sub_170_31_15_167)) ok_sub_170_31_15_170)))))))))
private def c_170_31_16 : I2Cert := (L 31)
private theorem ok_170_31_16 : checkEntry [1, 2, 4, 8, 16] 31 16 c_170_31_16 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_31_17 : I2Cert := (S 4 17591767073024 (S 3 336271 (E [63,63,63,63,63]) (S 1 336271 (E [63,63,63,63,63]) (S 2 336271 (E [63,63,63,63,63]) (S 0 66263137 (S 4 4190224 (E [63,63,63,63,63]) (S 0 6442 (L 31) (L 31))) (L 31))))) (S 3 336271 (L 23) (L 62)))
private theorem ok_170_31_17 : checkEntry [1, 2, 4, 8, 16] 31 17 c_170_31_17 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_31_18 : I2Cert := (L 62)
private theorem ok_170_31_18 : checkEntry [1, 2, 4, 8, 16] 31 18 c_170_31_18 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_31_19 : I2Cert := (S 4 17591767073024 (S 3 336271 (S 2 336271 (L 23) (L 23)) (S 2 336271 (S 0 66263137 (L 58) (L 58)) (S 0 66263137 (S 1 130488417 (S 4 4190224 (L 62) (S 0 6442 (L 62) (L 62))) (E [31,63,63,63,31,63,31,63,31,63])) (L 62)))) (S 3 336271 (L 23) (L 62)))
private theorem ok_170_31_19 : checkEntry [1, 2, 4, 8, 16] 31 19 c_170_31_19 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_31_20 : I2Cert := (S 4 17591767073024 (L 62) (L 62))
private theorem ok_170_31_20 : checkEntry [1, 2, 4, 8, 16] 31 20 c_170_31_20 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_31_21 : I2Cert := (S 4 17591767073024 (S 3 336271 (S 1 336271 (S 0 66263137 (L 23) (L 23)) (S 0 66263137 (L 23) (L 23))) (S 1 336271 (S 0 66263137 (S 2 264706145 (S 4 4190224 (S 0 6442 (L 60) (E [63,63,95,95,63,95,63,95,63,63])) (S 0 6442 (L 60) (L 60))) (L 60)) (S 2 264706145 (L 60) (L 60))) (S 0 66263137 (S 2 264706145 (S 4 4190224 (S 0 6442 (L 62) (E [63,63,63,95,63,95,63,95,63,95])) (S 0 6442 (L 62) (L 62))) (L 62)) (S 2 264706145 (L 62) (L 62))))) (S 3 336271 (L 23) (L 62)))
private theorem ok_170_31_21 : checkEntry [1, 2, 4, 8, 16] 31 21 c_170_31_21 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_31_22 : I2Cert := (S 4 17591767073024 (L 62) (L 62))
private theorem ok_170_31_22 : checkEntry [1, 2, 4, 8, 16] 31 22 c_170_31_22 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_31_23 : I2Cert := (S 4 17591767073024 (S 3 336271 (S 0 66263137 (L 23) (L 23)) (S 0 66263137 (S 1 130488417 (S 2 264706145 (S 4 4190224 (S 0 6442 (L 62) (E [63,95,95,95,95,95,63,95,63,95])) (S 0 6442 (L 62) (L 62))) (L 62)) (S 2 264706145 (S 4 4190224 (S 0 6442 (L 31) (E [31,63,63,63,63,63,31,63,95,31,63,95,31,63,63])) (S 0 6442 (L 62) (L 62))) (L 62))) (S 1 130488417 (S 2 264706145 (L 62) (L 62)) (S 2 264706145 (L 62) (L 62))))) (S 3 336271 (L 23) (L 62)))
private theorem ok_170_31_23 : checkEntry [1, 2, 4, 8, 16] 31 23 c_170_31_23 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_170_31_24 : I2Cert := (S 4 17591767073024 (S 0 336271 (L 30) (S 1 336271 (S 2 336271 (L 27) (S 3 264706145 (E [63,95,95,95,95]) (L 29))) (S 2 336271 (L 27) (S 3 264706145 (E [63,95,95,95,95]) (E [31,63,31,95,31,95,31,63,31,95]))))) (S 0 336271 (L 30) (L 31)))
private theorem ok_170_31_24 : checkEntry [1, 2, 4, 8, 16] 31 24 c_170_31_24 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_31_25 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 25)
private def cur_170_31_25_0 := partCur [1, 2, 4, 8, 16] 31 25
private def cur_170_31_25_2 := splitIn cur_170_31_25_0 4 17591767073024
private def cur_170_31_25_3 := splitIn cur_170_31_25_2 1 336271
private def cur_170_31_25_4 := splitIn cur_170_31_25_3 2 336271
private def sub_170_31_25_5 : I2Cert := (S 0 66263137 (S 3 264706145 (S 4 4190224 (S 0 6442 (E [63,95,95,63,63]) (S 2 275 (E [63,95,59,63,63]) (S 1 275 (S 0 1 (E [93,93,93,93,93,93,93,93,93,93]) (L 27)) (S 3 14666 (E [63,63,63,63,63]) (E [63,63,63,95,63,95,63,63,63,63]))))) (S 0 6442 (L 27) (L 27))) (E [31,63,31,63,31,63,63,63,31,63])) (S 3 264706145 (L 27) (L 27)))
private theorem ok_sub_170_31_25_5 : checkI2Cert booksS2 bp_170_31_25 [1, 2, 4, 8, 16] cur_170_31_25_4 sub_170_31_25_5 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_25_7 := splitOut cur_170_31_25_3 2 336271
private def sub_170_31_25_8 : I2Cert := (S 0 66263137 (S 3 264706145 (S 4 4190224 (S 0 6442 (S 1 275 (S 3 14666 (E [63,63,63,63,63]) (L 29)) (S 3 14666 (E [63,63,63,63,63]) (L 29))) (S 1 275 (S 3 14666 (L 29) (E [63,31,31,63,63,63,31,63,31,31,31,63,63,63,63])) (S 3 14666 (E [63,63,63,63,63,63,63,63,63,63]) (E [63,31,63,63,63,63,31,63,63,31,31,63,63,63,63])))) (S 0 6442 (S 1 275 (S 3 14666 (L 29) (L 29)) (S 3 14666 (L 29) (L 29))) (S 1 275 (S 3 14666 (L 29) (L 29)) (S 3 14666 (L 29) (L 29))))) (E [31,63,31,63,31,63,63,63,31,63])) (S 3 264706145 (S 4 4190224 (S 1 275 (S 3 14666 (L 29) (L 29)) (S 3 14666 (L 29) (L 29))) (S 1 275 (S 3 14666 (L 29) (L 29)) (S 3 14666 (L 29) (L 29)))) (L 29)))
private theorem ok_sub_170_31_25_8 : checkI2Cert booksS2 bp_170_31_25 [1, 2, 4, 8, 16] cur_170_31_25_7 sub_170_31_25_8 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_25_10 := splitOut cur_170_31_25_2 1 336271
private def sub_170_31_25_11 : I2Cert := (S 2 336271 (S 0 66263137 (S 3 264706145 (S 4 4190224 (S 0 6442 (E [63,95,95,95,63]) (E [63,63,63,95,63,95,63,95,63,63])) (S 0 6442 (L 27) (E [63,63,63,95,63,95,63,95,63,95]))) (E [31,63,31,63,31,63,63,63,31,63])) (S 3 264706145 (L 27) (L 27))) (S 0 66263137 (S 3 264706145 (S 4 4190224 (S 0 6442 (S 3 14666 (E [63,95,95,63,63]) (E [63,63,63,31,63,31,63,63,63,63])) (S 3 14666 (E [63,63,31,95,31,95,63,63,63,63]) (E [63,63,31,31,63,31,31,63,31,31,63,63,31,63,63]))) (S 0 6442 (S 3 14666 (L 31) (L 31)) (S 3 14666 (E [63,63,31,95,31,95,63,95,31,95]) (E [31,31,63,31,31,63,31,31,63,31,31,63,31,31,95])))) (S 4 4190224 (S 0 6442 (E [31,63,31,95,31,95,31,63,31,63]) (E [31,63,63,31,31,95,31,31,95,63,31,63,31,63,63])) (S 0 6442 (L 31) (E [31,31,63,31,31,95,31,31,95,31,63,63,31,31,95])))) (S 3 264706145 (S 4 4190224 (S 3 14666 (L 31) (L 31)) (S 3 14666 (L 31) (L 31))) (L 31))))
private theorem ok_sub_170_31_25_11 : checkI2Cert booksS2 bp_170_31_25 [1, 2, 4, 8, 16] cur_170_31_25_10 sub_170_31_25_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_25_13 := splitOut cur_170_31_25_0 4 17591767073024
private def cur_170_31_25_14 := splitIn cur_170_31_25_13 1 336271
private def sub_170_31_25_15 : I2Cert := (S 2 336271 (S 0 66263137 (L 27) (S 3 264706145 (L 27) (S 2 275 (L 27) (S 1 275 (S 2 9 (L 25) (S 4 1622983 (L 27) (L 27))) (S 2 9 (L 27) (S 1 9 (S 4 1622983 (L 27) (L 27)) (S 4 1622983 (L 27) (L 27)))))))) (L 29))
private theorem ok_sub_170_31_25_15 : checkI2Cert booksS2 bp_170_31_25 [1, 2, 4, 8, 16] cur_170_31_25_14 sub_170_31_25_15 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_25_17 := splitOut cur_170_31_25_13 1 336271
private def sub_170_31_25_18 : I2Cert := (S 2 336271 (S 0 66263137 (L 27) (S 3 264706145 (L 27) (S 2 275 (L 27) (S 1 665 (S 2 9 (L 27) (S 4 1622983 (L 27) (L 27))) (S 2 9 (L 27) (S 4 1622983 (L 27) (L 27))))))) (S 0 66263137 (S 3 264706145 (L 31) (L 31)) (L 31)))
private theorem ok_sub_170_31_25_18 : checkI2Cert booksS2 bp_170_31_25 [1, 2, 4, 8, 16] cur_170_31_25_17 sub_170_31_25_18 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_25 : I2Cert := (S 4 17591767073024 (S 1 336271 (S 2 336271 sub_170_31_25_5 sub_170_31_25_8) sub_170_31_25_11) (S 1 336271 sub_170_31_25_15 sub_170_31_25_18))
private theorem ok_170_31_25 : checkEntry [1, 2, 4, 8, 16] 31 25 c_170_31_25 = true := (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_25_5 ok_sub_170_31_25_8) ok_sub_170_31_25_11) (checkI2Cert_S ok_sub_170_31_25_15 ok_sub_170_31_25_18))
private def c_170_31_26 : I2Cert := (S 4 17591767073024 (S 0 336271 (L 30) (S 2 336271 (L 27) (S 3 264706145 (E [63,95,95,95,95]) (L 31)))) (S 0 336271 (L 30) (L 31)))
private theorem ok_170_31_26 : checkEntry [1, 2, 4, 8, 16] 31 26 c_170_31_26 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_31_27 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 27)
private def cur_170_31_27_0 := partCur [1, 2, 4, 8, 16] 31 27
private def cur_170_31_27_2 := splitIn cur_170_31_27_0 4 17591767073024
private def cur_170_31_27_3 := splitIn cur_170_31_27_2 2 336271
private def sub_170_31_27_4 : I2Cert := (S 0 66263137 (S 3 264706145 (S 1 130488417 (S 4 4190224 (S 0 4904 (E [62,93,93,93,93]) (L 27)) (S 0 6442 (L 27) (L 27))) (E [31,63,63,63,31,62,31,63,31,59])) (S 1 130488417 (S 4 4190224 (E [31,63,31,63,31,95,63,63,31,63]) (S 0 6442 (L 27) (L 27))) (E [31,31,63,63,31,63,31,31,63,31,63,63,31,31,63]))) (S 3 264706145 (L 27) (L 27)))
private theorem ok_sub_170_31_27_4 : checkI2Cert booksS2 bp_170_31_27 [1, 2, 4, 8, 16] cur_170_31_27_3 sub_170_31_27_4 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_27_6 := splitOut cur_170_31_27_2 2 336271
private def cur_170_31_27_7 := splitIn cur_170_31_27_6 0 66263137
private def sub_170_31_27_8 : I2Cert := (S 3 264706145 (S 1 130488417 (S 4 4190224 (S 0 6442 (S 3 14666 (E [63,63,95,95,63]) (E [63,63,63,63,95,63,63,63,63,63])) (S 3 14666 (E [63,63,63,63,63,95,63,95,63,63]) (E [63,63,63,63,63,63,63,95,63,63,63,63,63,63,63]))) (S 0 6442 (S 3 14666 (L 31) (L 31)) (S 3 14666 (E [63,63,63,63,63,95,63,95,63,95]) (L 31)))) (S 4 4190224 (S 0 6442 (S 3 14666 (E [31,63,31,63,31,63,31,63,31,63]) (E [31,63,63,63,63,63,31,63,63,31,63,63,31,63,63])) (S 3 14666 (E [31,63,63,63,63,63,31,63,63,31,63,63,31,63,63]) (E [31,63,31,63,63,63,31,63,31,63,63,63,31,63,31,63,31,63,63,63]))) (S 0 6442 (S 3 14666 (L 31) (L 31)) (S 3 14666 (L 31) (L 31))))) (S 1 130488417 (S 4 4190224 (S 0 6442 (E [31,63,31,63,31,95,63,63,31,63]) (E [31,63,63,31,63,63,31,63,95,63,63,63,31,63,63])) (S 0 6442 (L 31) (L 31))) (L 31)))
private theorem ok_sub_170_31_27_8 : checkI2Cert booksS2 bp_170_31_27 [1, 2, 4, 8, 16] cur_170_31_27_7 sub_170_31_27_8 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_27_10 := splitOut cur_170_31_27_6 0 66263137
private def sub_170_31_27_11 : I2Cert := (S 3 264706145 (S 1 130488417 (S 4 4190224 (S 3 14666 (L 31) (L 31)) (S 3 14666 (L 31) (L 31))) (S 4 4190224 (S 3 14666 (L 31) (L 31)) (S 3 14666 (L 31) (L 31)))) (L 31))
private theorem ok_sub_170_31_27_11 : checkI2Cert booksS2 bp_170_31_27 [1, 2, 4, 8, 16] cur_170_31_27_10 sub_170_31_27_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_27_13 := splitOut cur_170_31_27_0 4 17591767073024
private def sub_170_31_27_14 : I2Cert := (S 2 336271 (S 0 66263137 (L 27) (S 3 264706145 (L 27) (S 1 130488417 (L 27) (S 2 275 (L 27) (S 2 9 (L 27) (S 4 1622983 (L 27) (L 27))))))) (S 0 66263137 (S 3 264706145 (L 31) (L 31)) (L 31)))
private theorem ok_sub_170_31_27_14 : checkI2Cert booksS2 bp_170_31_27 [1, 2, 4, 8, 16] cur_170_31_27_13 sub_170_31_27_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_27 : I2Cert := (S 4 17591767073024 (S 2 336271 sub_170_31_27_4 (S 0 66263137 sub_170_31_27_8 sub_170_31_27_11)) sub_170_31_27_14)
private theorem ok_170_31_27 : checkEntry [1, 2, 4, 8, 16] 31 27 c_170_31_27 = true := (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_27_4 (checkI2Cert_S ok_sub_170_31_27_8 ok_sub_170_31_27_11)) ok_sub_170_31_27_14)
private def c_170_31_28 : I2Cert := (S 4 17591767073024 (S 0 336271 (L 30) (S 1 336271 (S 3 264706145 (S 2 264706145 (S 4 4190224 (S 1 275 (E [63,95,95,95,95]) (S 3 14666 (E [63,95,95,95,63]) (E [63,95,95,95,95,95,63,95,63,95]))) (S 1 275 (S 3 14666 (E [63,95,95,95,95]) (E [63,63,95,95,95,95,95,63,63,95])) (S 3 14666 (E [63,95,95,95,95]) (E [63,63,95,95,95,95,95,63,63,95])))) (L 29)) (L 29)) (S 3 264706145 (S 2 264706145 (S 4 4190224 (S 3 14666 (E [63,95,95,95,95]) (E [63,63,95,63,95,95,63,95,63,95])) (S 3 14666 (E [63,95,95,95,95]) (E [31,63,31,95,63,95,63,63,31,95]))) (L 31)) (L 31)))) (L 31))
private theorem ok_170_31_28 : checkEntry [1, 2, 4, 8, 16] 31 28 c_170_31_28 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_31_29 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 29)
private def cur_170_31_29_0 := partCur [1, 2, 4, 8, 16] 31 29
private def cur_170_31_29_2 := splitIn cur_170_31_29_0 4 17591767073024
private def cur_170_31_29_3 := splitIn cur_170_31_29_2 1 336271
private def cur_170_31_29_4 := splitIn cur_170_31_29_3 0 66263137
private def cur_170_31_29_5 := splitIn cur_170_31_29_4 3 264706145
private def sub_170_31_29_6 : I2Cert := (S 2 264706145 (S 4 4190224 (S 0 6442 (S 1 275 (S 3 14666 (E [63,95,95,95,63]) (S 2 13130 (L 29) (L 29))) (S 3 14666 (E [63,95,95,95,63]) (S 2 13130 (L 29) (L 29)))) (S 1 275 (S 3 14666 (S 2 13130 (E [63,63,63,63,63]) (E [31,63,63,63,63,63,31,63,31,63])) (E [63,63,95,95,63,95,63,95,63,95])) (S 3 14666 (S 2 13130 (E [63,63,63,63,63]) (E [31,63,63,95,63,63,31,63,31,63])) (E [63,95,95,95,95,95,63,95,63,95])))) (S 0 6442 (S 1 275 (S 3 14666 (S 2 13130 (L 29) (L 29)) (L 29)) (S 3 14666 (S 2 13130 (L 29) (L 29)) (L 29))) (S 1 275 (S 3 14666 (L 29) (L 29)) (S 3 14666 (L 29) (L 29))))) (S 4 4190224 (L 29) (S 0 6442 (S 1 275 (S 3 14666 (L 29) (L 29)) (S 3 14666 (L 29) (L 29))) (L 29))))
private theorem ok_sub_170_31_29_6 : checkI2Cert booksS2 bp_170_31_29 [1, 2, 4, 8, 16] cur_170_31_29_5 sub_170_31_29_6 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_29_8 := splitOut cur_170_31_29_4 3 264706145
private def sub_170_31_29_9 : I2Cert := (S 2 264706145 (S 4 4190224 (E [31,63,31,95,31,95,63,63,31,63]) (S 0 6442 (S 1 275 (S 2 13130 (L 29) (L 29)) (S 2 13130 (L 29) (L 29))) (L 29))) (S 4 4190224 (L 29) (S 0 6442 (L 29) (L 29))))
private theorem ok_sub_170_31_29_9 : checkI2Cert booksS2 bp_170_31_29 [1, 2, 4, 8, 16] cur_170_31_29_8 sub_170_31_29_9 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_29_11 := splitOut cur_170_31_29_3 0 66263137
private def cur_170_31_29_12 := splitIn cur_170_31_29_11 3 264706145
private def sub_170_31_29_13 : I2Cert := (S 2 264706145 (S 4 4190224 (S 1 275 (S 3 14666 (L 29) (S 2 13130 (L 29) (L 29))) (S 3 14666 (L 29) (S 2 13130 (L 29) (L 29)))) (S 1 275 (S 3 14666 (S 2 13130 (L 29) (L 29)) (L 29)) (S 3 14666 (S 2 13130 (L 29) (L 29)) (L 29)))) (S 4 4190224 (L 29) (S 1 275 (S 3 14666 (L 29) (L 29)) (S 3 14666 (L 29) (L 29)))))
private theorem ok_sub_170_31_29_13 : checkI2Cert booksS2 bp_170_31_29 [1, 2, 4, 8, 16] cur_170_31_29_12 sub_170_31_29_13 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_29_15 := splitOut cur_170_31_29_11 3 264706145
private def sub_170_31_29_16 : I2Cert := (S 2 264706145 (S 4 4190224 (L 29) (S 1 275 (S 2 13130 (L 29) (L 29)) (S 2 13130 (L 29) (L 29)))) (L 29))
private theorem ok_sub_170_31_29_16 : checkI2Cert booksS2 bp_170_31_29 [1, 2, 4, 8, 16] cur_170_31_29_15 sub_170_31_29_16 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_29_18 := splitOut cur_170_31_29_2 1 336271
private def cur_170_31_29_19 := splitIn cur_170_31_29_18 0 66263137
private def sub_170_31_29_20 : I2Cert := (S 3 264706145 (S 2 264706145 (S 4 4190224 (S 0 6442 (S 3 14666 (E [63,95,95,95,95]) (S 2 13130 (E [63,63,63,63,63,95,63,63,63,63]) (E [31,63,63,31,95,63,63,63,63,31,63,63,31,63,63]))) (S 3 14666 (S 2 13130 (E [63,63,63,95,63,95,63,95,63,63]) (E [31,63,63,31,63,95,63,63,63,31,63,95,31,63,63])) (E [63,63,63,63,95,63,63,95,95,63,63,95,63,63,95]))) (S 0 6442 (S 3 14666 (S 2 13130 (L 31) (L 31)) (L 31)) (S 3 14666 (E [63,63,63,95,63,95,63,95,63,95]) (E [63,63,63,63,63,95,63,63,95,63,63,63,63,63,95])))) (S 4 4190224 (L 31) (S 0 6442 (S 3 14666 (L 31) (L 31)) (L 31)))) (S 2 264706145 (S 4 4190224 (L 31) (S 0 6442 (S 2 13130 (L 31) (L 31)) (L 31))) (S 4 4190224 (L 31) (S 0 6442 (L 31) (L 31)))))
private theorem ok_sub_170_31_29_20 : checkI2Cert booksS2 bp_170_31_29 [1, 2, 4, 8, 16] cur_170_31_29_19 sub_170_31_29_20 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_29_22 := splitOut cur_170_31_29_18 0 66263137
private def sub_170_31_29_23 : I2Cert := (S 3 264706145 (S 2 264706145 (S 4 4190224 (S 3 14666 (L 31) (S 2 13130 (L 31) (L 31))) (S 3 14666 (S 2 13130 (L 31) (L 31)) (L 31))) (S 4 4190224 (L 31) (S 3 14666 (L 31) (L 31)))) (S 2 264706145 (S 4 4190224 (L 31) (S 2 13130 (L 31) (L 31))) (L 31)))
private theorem ok_sub_170_31_29_23 : checkI2Cert booksS2 bp_170_31_29 [1, 2, 4, 8, 16] cur_170_31_29_22 sub_170_31_29_23 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_29_25 := splitOut cur_170_31_29_0 4 17591767073024
private def cur_170_31_29_26 := splitIn cur_170_31_29_25 1 336271
private def cur_170_31_29_27 := splitIn cur_170_31_29_26 0 66263137
private def sub_170_31_29_28 : I2Cert := (S 3 264706145 (S 2 264706145 (L 29) (L 29)) (S 2 264706145 (L 29) (S 0 6442 (L 29) (S 1 275 (S 4 1622983 (L 29) (L 29)) (S 1 9 (S 4 1622983 (L 29) (L 29)) (S 4 1622983 (L 29) (L 29)))))))
private theorem ok_sub_170_31_29_28 : checkI2Cert booksS2 bp_170_31_29 [1, 2, 4, 8, 16] cur_170_31_29_27 sub_170_31_29_28 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_29_30 := splitOut cur_170_31_29_26 0 66263137
private def sub_170_31_29_31 : I2Cert := (S 3 264706145 (S 2 264706145 (L 29) (L 29)) (S 2 264706145 (S 1 275 (S 2 13130 (L 29) (L 29)) (S 2 13130 (L 29) (L 29))) (S 1 275 (S 4 1622983 (L 29) (L 29)) (S 1 9 (S 4 1622983 (L 29) (L 29)) (S 4 1622983 (L 29) (L 29))))))
private theorem ok_sub_170_31_29_31 : checkI2Cert booksS2 bp_170_31_29 [1, 2, 4, 8, 16] cur_170_31_29_30 sub_170_31_29_31 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_29_33 := splitOut cur_170_31_29_25 1 336271
private def sub_170_31_29_34 : I2Cert := (S 0 66263137 (S 3 264706145 (S 2 264706145 (L 31) (L 31)) (S 2 264706145 (L 31) (S 0 6442 (L 31) (S 1 665 (S 4 1622983 (L 31) (L 31)) (S 4 1622983 (L 31) (L 31)))))) (S 3 264706145 (S 2 264706145 (L 31) (L 31)) (S 2 264706145 (S 2 13130 (L 31) (L 31)) (S 1 665 (S 4 1622983 (L 31) (L 31)) (S 4 1622983 (L 31) (L 31))))))
private theorem ok_sub_170_31_29_34 : checkI2Cert booksS2 bp_170_31_29 [1, 2, 4, 8, 16] cur_170_31_29_33 sub_170_31_29_34 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_29 : I2Cert := (S 4 17591767073024 (S 1 336271 (S 0 66263137 (S 3 264706145 sub_170_31_29_6 sub_170_31_29_9) (S 3 264706145 sub_170_31_29_13 sub_170_31_29_16)) (S 0 66263137 sub_170_31_29_20 sub_170_31_29_23)) (S 1 336271 (S 0 66263137 sub_170_31_29_28 sub_170_31_29_31) sub_170_31_29_34))
private theorem ok_170_31_29 : checkEntry [1, 2, 4, 8, 16] 31 29 c_170_31_29 = true := (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_29_6 ok_sub_170_31_29_9) (checkI2Cert_S ok_sub_170_31_29_13 ok_sub_170_31_29_16)) (checkI2Cert_S ok_sub_170_31_29_20 ok_sub_170_31_29_23)) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_29_28 ok_sub_170_31_29_31) ok_sub_170_31_29_34))
private def c_170_31_30 : I2Cert := (S 4 17591767073024 (S 0 336271 (L 30) (S 3 264706145 (S 1 130488417 (S 2 264706145 (S 4 4190224 (S 3 14666 (E [63,95,95,95,95]) (E [63,95,95,95,95,95,63,95,63,95])) (S 3 14666 (E [63,95,95,95,95]) (E [63,63,95,95,95,95,95,63,63,95]))) (L 31)) (S 2 264706145 (S 4 4190224 (E [31,63,63,63,31,95,31,95,31,95]) (S 3 14666 (E [31,63,63,63,31,95,31,95,31,95]) (E [31,63,63,63,63,63,31,63,63,31,63,63,31,63,95]))) (L 31))) (L 31))) (L 31))
private theorem ok_170_31_30 : checkEntry [1, 2, 4, 8, 16] 31 30 c_170_31_30 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_170_31_31 := fastProfs (nonaffMask [1, 2, 4, 8, 16]) (slotsMaskOf [1, 2, 4, 8, 16] 31) (slotsMaskOf [1, 2, 4, 8, 16] 31)
private def cur_170_31_31_0 := partCur [1, 2, 4, 8, 16] 31 31
private def cur_170_31_31_2 := splitIn cur_170_31_31_0 4 17591767073024
private def cur_170_31_31_3 := splitIn cur_170_31_31_2 0 66263137
private def cur_170_31_31_4 := splitIn cur_170_31_31_3 3 264706145
private def cur_170_31_31_5 := splitIn cur_170_31_31_4 1 130488417
private def sub_170_31_31_6 : I2Cert := (S 2 264706145 (S 4 4190224 (S 0 6442 (S 3 14666 (E [63,95,95,95,95]) (S 1 6504 (S 2 13130 (L 31) (L 31)) (L 31))) (S 3 14666 (S 1 6504 (S 2 13130 (E [63,63,95,95,63]) (E [31,63,31,63,63,63,31,95,31,63])) (E [63,63,63,95,63,95,63,95,63,63])) (E [63,95,95,95,95,95,63,95,63,95]))) (S 0 6442 (S 3 14666 (S 1 6504 (S 2 13130 (L 31) (L 31)) (L 31)) (L 31)) (S 3 14666 (L 31) (L 31)))) (S 4 4190224 (L 31) (S 0 6442 (S 3 14666 (L 31) (L 31)) (L 31))))
private theorem ok_sub_170_31_31_6 : checkI2Cert booksS2 bp_170_31_31 [1, 2, 4, 8, 16] cur_170_31_31_5 sub_170_31_31_6 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_31_8 := splitOut cur_170_31_31_4 1 130488417
private def sub_170_31_31_9 : I2Cert := (S 2 264706145 (S 4 4190224 (S 0 6442 (S 3 14666 (E [31,63,63,63,31,95,31,95,31,63]) (S 2 13130 (L 31) (L 31))) (S 3 14666 (S 2 13130 (E [31,63,63,63,31,63,31,63,31,63]) (E [31,31,63,63,31,63,31,63,63,31,31,63,31,31,63])) (E [63,63,63,63,63,63,63,63,95,63,63,95,63,63,95]))) (S 0 6442 (S 3 14666 (S 2 13130 (L 31) (L 31)) (L 31)) (S 3 14666 (L 31) (L 31)))) (S 4 4190224 (L 31) (S 0 6442 (S 3 14666 (L 31) (L 31)) (L 31))))
private theorem ok_sub_170_31_31_9 : checkI2Cert booksS2 bp_170_31_31 [1, 2, 4, 8, 16] cur_170_31_31_8 sub_170_31_31_9 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_31_11 := splitOut cur_170_31_31_3 3 264706145
private def sub_170_31_31_12 : I2Cert := (S 1 130488417 (S 2 264706145 (S 4 4190224 (E [63,63,63,95,63,95,63,63,63,95]) (S 0 6442 (S 1 6504 (S 2 13130 (L 31) (L 31)) (L 31)) (L 31))) (S 4 4190224 (L 31) (S 0 6442 (L 31) (L 31)))) (S 2 264706145 (S 4 4190224 (E [63,63,63,63,63,63,63,63,63,63,63,63,63,63,63]) (S 0 6442 (S 2 13130 (L 31) (L 31)) (L 31))) (L 31)))
private theorem ok_sub_170_31_31_12 : checkI2Cert booksS2 bp_170_31_31 [1, 2, 4, 8, 16] cur_170_31_31_11 sub_170_31_31_12 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_31_14 := splitOut cur_170_31_31_2 0 66263137
private def cur_170_31_31_15 := splitIn cur_170_31_31_14 3 264706145
private def sub_170_31_31_16 : I2Cert := (S 1 130488417 (S 2 264706145 (S 4 4190224 (S 3 14666 (L 31) (S 1 6504 (S 2 13130 (L 31) (L 31)) (L 31))) (S 3 14666 (S 1 6504 (S 2 13130 (L 31) (L 31)) (L 31)) (L 31))) (S 4 4190224 (L 31) (S 3 14666 (L 31) (L 31)))) (S 2 264706145 (S 4 4190224 (S 3 14666 (L 31) (S 2 13130 (L 31) (L 31))) (S 3 14666 (S 2 13130 (L 31) (L 31)) (L 31))) (S 4 4190224 (L 31) (S 3 14666 (L 31) (L 31)))))
private theorem ok_sub_170_31_31_16 : checkI2Cert booksS2 bp_170_31_31 [1, 2, 4, 8, 16] cur_170_31_31_15 sub_170_31_31_16 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_31_18 := splitOut cur_170_31_31_14 3 264706145
private def sub_170_31_31_19 : I2Cert := (S 1 130488417 (S 2 264706145 (S 4 4190224 (L 31) (S 1 6504 (S 2 13130 (L 31) (L 31)) (L 31))) (L 31)) (S 2 264706145 (S 4 4190224 (L 31) (S 2 13130 (L 31) (L 31))) (L 31)))
private theorem ok_sub_170_31_31_19 : checkI2Cert booksS2 bp_170_31_31 [1, 2, 4, 8, 16] cur_170_31_31_18 sub_170_31_31_19 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_31_21 := splitOut cur_170_31_31_0 4 17591767073024
private def cur_170_31_31_22 := splitIn cur_170_31_31_21 0 66263137
private def cur_170_31_31_23 := splitIn cur_170_31_31_22 3 264706145
private def sub_170_31_31_24 : I2Cert := (S 1 130488417 (S 2 264706145 (L 31) (L 31)) (S 2 264706145 (L 31) (L 31)))
private theorem ok_sub_170_31_31_24 : checkI2Cert booksS2 bp_170_31_31 [1, 2, 4, 8, 16] cur_170_31_31_23 sub_170_31_31_24 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_31_26 := splitOut cur_170_31_31_22 3 264706145
private def sub_170_31_31_27 : I2Cert := (S 1 130488417 (S 2 264706145 (L 31) (S 0 6442 (L 31) (S 1 6504 (S 1 56 (S 1 4 (L 29) (S 4 1622983 (L 31) (L 31))) (S 4 1622983 (L 31) (L 31))) (S 4 1622983 (L 31) (L 31))))) (S 2 264706145 (L 31) (S 0 6442 (L 31) (S 4 1622983 (L 31) (L 31)))))
private theorem ok_sub_170_31_31_27 : checkI2Cert booksS2 bp_170_31_31 [1, 2, 4, 8, 16] cur_170_31_31_26 sub_170_31_31_27 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_31_29 := splitOut cur_170_31_31_21 0 66263137
private def cur_170_31_31_30 := splitIn cur_170_31_31_29 3 264706145
private def sub_170_31_31_31 : I2Cert := (S 1 130488417 (S 2 264706145 (L 31) (L 31)) (S 2 264706145 (L 31) (L 31)))
private theorem ok_sub_170_31_31_31 : checkI2Cert booksS2 bp_170_31_31 [1, 2, 4, 8, 16] cur_170_31_31_30 sub_170_31_31_31 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_170_31_31_33 := splitOut cur_170_31_31_29 3 264706145
private def sub_170_31_31_34 : I2Cert := (S 1 130488417 (S 2 264706145 (S 1 6504 (S 2 13130 (L 31) (L 31)) (L 31)) (S 1 6504 (S 1 56 (S 1 4 (L 29) (S 4 1622983 (L 31) (L 31))) (S 4 1622983 (L 31) (L 31))) (S 4 1622983 (L 31) (L 31)))) (S 2 264706145 (S 2 13130 (L 31) (L 31)) (S 4 1622983 (L 31) (L 31))))
private theorem ok_sub_170_31_31_34 : checkI2Cert booksS2 bp_170_31_31 [1, 2, 4, 8, 16] cur_170_31_31_33 sub_170_31_31_34 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_170_31_31 : I2Cert := (S 4 17591767073024 (S 0 66263137 (S 3 264706145 (S 1 130488417 sub_170_31_31_6 sub_170_31_31_9) sub_170_31_31_12) (S 3 264706145 sub_170_31_31_16 sub_170_31_31_19)) (S 0 66263137 (S 3 264706145 sub_170_31_31_24 sub_170_31_31_27) (S 3 264706145 sub_170_31_31_31 sub_170_31_31_34)))
private theorem ok_170_31_31 : checkEntry [1, 2, 4, 8, 16] 31 31 c_170_31_31 = true := (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_31_6 ok_sub_170_31_31_9) ok_sub_170_31_31_12) (checkI2Cert_S ok_sub_170_31_31_16 ok_sub_170_31_31_19)) (checkI2Cert_S (checkI2Cert_S ok_sub_170_31_31_24 ok_sub_170_31_31_27) (checkI2Cert_S ok_sub_170_31_31_31 ok_sub_170_31_31_34)))
def certList_170 : List (Nat × Nat × I2Cert) := [(0,0,c_170_0_0),(1,0,c_170_1_0),(1,1,c_170_1_1),(2,0,c_170_2_0),(2,2,c_170_2_2),(3,0,c_170_3_0),(3,1,c_170_3_1),(3,2,c_170_3_2),(3,3,c_170_3_3),(4,0,c_170_4_0),(4,4,c_170_4_4),(5,0,c_170_5_0),(5,1,c_170_5_1),(5,4,c_170_5_4),(5,5,c_170_5_5),(6,0,c_170_6_0),(6,2,c_170_6_2),(6,4,c_170_6_4),(6,6,c_170_6_6),(7,0,c_170_7_0),(7,1,c_170_7_1),(7,2,c_170_7_2),(7,3,c_170_7_3),(7,4,c_170_7_4),(7,5,c_170_7_5),(7,6,c_170_7_6),(7,7,c_170_7_7),(8,0,c_170_8_0),(8,8,c_170_8_8),(9,0,c_170_9_0),(9,1,c_170_9_1),(9,8,c_170_9_8),(9,9,c_170_9_9),(10,0,c_170_10_0),(10,2,c_170_10_2),(10,8,c_170_10_8),(10,10,c_170_10_10),(11,0,c_170_11_0),(11,1,c_170_11_1),(11,2,c_170_11_2),(11,3,c_170_11_3),(11,8,c_170_11_8),(11,9,c_170_11_9),(11,10,c_170_11_10),(11,11,c_170_11_11),(12,0,c_170_12_0),(12,4,c_170_12_4),(12,8,c_170_12_8),(12,12,c_170_12_12),(13,0,c_170_13_0),(13,1,c_170_13_1),(13,4,c_170_13_4),(13,5,c_170_13_5),(13,8,c_170_13_8),(13,9,c_170_13_9),(13,12,c_170_13_12),(13,13,c_170_13_13),(14,0,c_170_14_0),(14,2,c_170_14_2),(14,4,c_170_14_4),(14,6,c_170_14_6),(14,8,c_170_14_8),(14,10,c_170_14_10),(14,12,c_170_14_12),(14,14,c_170_14_14),(15,0,c_170_15_0),(15,1,c_170_15_1),(15,2,c_170_15_2),(15,3,c_170_15_3),(15,4,c_170_15_4),(15,5,c_170_15_5),(15,6,c_170_15_6),(15,7,c_170_15_7),(15,8,c_170_15_8),(15,9,c_170_15_9),(15,10,c_170_15_10),(15,11,c_170_15_11),(15,12,c_170_15_12),(15,13,c_170_15_13),(15,14,c_170_15_14),(15,15,c_170_15_15),(16,0,c_170_16_0),(16,16,c_170_16_16),(17,0,c_170_17_0),(17,1,c_170_17_1),(17,16,c_170_17_16),(17,17,c_170_17_17),(18,0,c_170_18_0),(18,2,c_170_18_2),(18,16,c_170_18_16),(18,18,c_170_18_18),(19,0,c_170_19_0),(19,1,c_170_19_1),(19,2,c_170_19_2),(19,3,c_170_19_3),(19,16,c_170_19_16),(19,17,c_170_19_17),(19,18,c_170_19_18),(19,19,c_170_19_19),(20,0,c_170_20_0),(20,4,c_170_20_4),(20,16,c_170_20_16),(20,20,c_170_20_20),(21,0,c_170_21_0),(21,1,c_170_21_1),(21,4,c_170_21_4),(21,5,c_170_21_5),(21,16,c_170_21_16),(21,17,c_170_21_17),(21,20,c_170_21_20),(21,21,c_170_21_21),(22,0,c_170_22_0),(22,2,c_170_22_2),(22,4,c_170_22_4),(22,6,c_170_22_6),(22,16,c_170_22_16),(22,18,c_170_22_18),(22,20,c_170_22_20),(22,22,c_170_22_22),(23,0,c_170_23_0),(23,1,c_170_23_1),(23,2,c_170_23_2),(23,3,c_170_23_3),(23,4,c_170_23_4),(23,5,c_170_23_5),(23,6,c_170_23_6),(23,7,c_170_23_7),(23,16,c_170_23_16),(23,17,c_170_23_17),(23,18,c_170_23_18),(23,19,c_170_23_19),(23,20,c_170_23_20),(23,21,c_170_23_21),(23,22,c_170_23_22),(23,23,c_170_23_23),(24,0,c_170_24_0),(24,8,c_170_24_8),(24,16,c_170_24_16),(24,24,c_170_24_24),(25,0,c_170_25_0),(25,1,c_170_25_1),(25,8,c_170_25_8),(25,9,c_170_25_9),(25,16,c_170_25_16),(25,17,c_170_25_17),(25,24,c_170_25_24),(25,25,c_170_25_25),(26,0,c_170_26_0),(26,2,c_170_26_2),(26,8,c_170_26_8),(26,10,c_170_26_10),(26,16,c_170_26_16),(26,18,c_170_26_18),(26,24,c_170_26_24),(26,26,c_170_26_26),(27,0,c_170_27_0),(27,1,c_170_27_1),(27,2,c_170_27_2),(27,3,c_170_27_3),(27,8,c_170_27_8),(27,9,c_170_27_9),(27,10,c_170_27_10),(27,11,c_170_27_11),(27,16,c_170_27_16),(27,17,c_170_27_17),(27,18,c_170_27_18),(27,19,c_170_27_19),(27,24,c_170_27_24),(27,25,c_170_27_25),(27,26,c_170_27_26),(27,27,c_170_27_27),(28,0,c_170_28_0),(28,4,c_170_28_4),(28,8,c_170_28_8),(28,12,c_170_28_12),(28,16,c_170_28_16),(28,20,c_170_28_20),(28,24,c_170_28_24),(28,28,c_170_28_28),(29,0,c_170_29_0),(29,1,c_170_29_1),(29,4,c_170_29_4),(29,5,c_170_29_5),(29,8,c_170_29_8),(29,9,c_170_29_9),(29,12,c_170_29_12),(29,13,c_170_29_13),(29,16,c_170_29_16),(29,17,c_170_29_17),(29,20,c_170_29_20),(29,21,c_170_29_21),(29,24,c_170_29_24),(29,25,c_170_29_25),(29,28,c_170_29_28),(29,29,c_170_29_29),(30,0,c_170_30_0),(30,2,c_170_30_2),(30,4,c_170_30_4),(30,6,c_170_30_6),(30,8,c_170_30_8),(30,10,c_170_30_10),(30,12,c_170_30_12),(30,14,c_170_30_14),(30,16,c_170_30_16),(30,18,c_170_30_18),(30,20,c_170_30_20),(30,22,c_170_30_22),(30,24,c_170_30_24),(30,26,c_170_30_26),(30,28,c_170_30_28),(30,30,c_170_30_30),(31,0,c_170_31_0),(31,1,c_170_31_1),(31,2,c_170_31_2),(31,3,c_170_31_3),(31,4,c_170_31_4),(31,5,c_170_31_5),(31,6,c_170_31_6),(31,7,c_170_31_7),(31,8,c_170_31_8),(31,9,c_170_31_9),(31,10,c_170_31_10),(31,11,c_170_31_11),(31,12,c_170_31_12),(31,13,c_170_31_13),(31,14,c_170_31_14),(31,15,c_170_31_15),(31,16,c_170_31_16),(31,17,c_170_31_17),(31,18,c_170_31_18),(31,19,c_170_31_19),(31,20,c_170_31_20),(31,21,c_170_31_21),(31,22,c_170_31_22),(31,23,c_170_31_23),(31,24,c_170_31_24),(31,25,c_170_31_25),(31,26,c_170_31_26),(31,27,c_170_31_27),(31,28,c_170_31_28),(31,29,c_170_31_29),(31,30,c_170_31_30),(31,31,c_170_31_31)]
theorem part_170_ok : checkPartCerts [1, 2, 4, 8, 16] certList_170 = true := checkPartCerts_of_all [1, 2, 4, 8, 16] certList_170 (by decide +kernel) (A ok_170_0_0 (A ok_170_1_0 (A ok_170_1_1 (A ok_170_2_0 (A ok_170_2_2 (A ok_170_3_0 (A ok_170_3_1 (A ok_170_3_2 (A ok_170_3_3 (A ok_170_4_0 (A ok_170_4_4 (A ok_170_5_0 (A ok_170_5_1 (A ok_170_5_4 (A ok_170_5_5 (A ok_170_6_0 (A ok_170_6_2 (A ok_170_6_4 (A ok_170_6_6 (A ok_170_7_0 (A ok_170_7_1 (A ok_170_7_2 (A ok_170_7_3 (A ok_170_7_4 (A ok_170_7_5 (A ok_170_7_6 (A ok_170_7_7 (A ok_170_8_0 (A ok_170_8_8 (A ok_170_9_0 (A ok_170_9_1 (A ok_170_9_8 (A ok_170_9_9 (A ok_170_10_0 (A ok_170_10_2 (A ok_170_10_8 (A ok_170_10_10 (A ok_170_11_0 (A ok_170_11_1 (A ok_170_11_2 (A ok_170_11_3 (A ok_170_11_8 (A ok_170_11_9 (A ok_170_11_10 (A ok_170_11_11 (A ok_170_12_0 (A ok_170_12_4 (A ok_170_12_8 (A ok_170_12_12 (A ok_170_13_0 (A ok_170_13_1 (A ok_170_13_4 (A ok_170_13_5 (A ok_170_13_8 (A ok_170_13_9 (A ok_170_13_12 (A ok_170_13_13 (A ok_170_14_0 (A ok_170_14_2 (A ok_170_14_4 (A ok_170_14_6 (A ok_170_14_8 (A ok_170_14_10 (A ok_170_14_12 (A ok_170_14_14 (A ok_170_15_0 (A ok_170_15_1 (A ok_170_15_2 (A ok_170_15_3 (A ok_170_15_4 (A ok_170_15_5 (A ok_170_15_6 (A ok_170_15_7 (A ok_170_15_8 (A ok_170_15_9 (A ok_170_15_10 (A ok_170_15_11 (A ok_170_15_12 (A ok_170_15_13 (A ok_170_15_14 (A ok_170_15_15 (A ok_170_16_0 (A ok_170_16_16 (A ok_170_17_0 (A ok_170_17_1 (A ok_170_17_16 (A ok_170_17_17 (A ok_170_18_0 (A ok_170_18_2 (A ok_170_18_16 (A ok_170_18_18 (A ok_170_19_0 (A ok_170_19_1 (A ok_170_19_2 (A ok_170_19_3 (A ok_170_19_16 (A ok_170_19_17 (A ok_170_19_18 (A ok_170_19_19 (A ok_170_20_0 (A ok_170_20_4 (A ok_170_20_16 (A ok_170_20_20 (A ok_170_21_0 (A ok_170_21_1 (A ok_170_21_4 (A ok_170_21_5 (A ok_170_21_16 (A ok_170_21_17 (A ok_170_21_20 (A ok_170_21_21 (A ok_170_22_0 (A ok_170_22_2 (A ok_170_22_4 (A ok_170_22_6 (A ok_170_22_16 (A ok_170_22_18 (A ok_170_22_20 (A ok_170_22_22 (A ok_170_23_0 (A ok_170_23_1 (A ok_170_23_2 (A ok_170_23_3 (A ok_170_23_4 (A ok_170_23_5 (A ok_170_23_6 (A ok_170_23_7 (A ok_170_23_16 (A ok_170_23_17 (A ok_170_23_18 (A ok_170_23_19 (A ok_170_23_20 (A ok_170_23_21 (A ok_170_23_22 (A ok_170_23_23 (A ok_170_24_0 (A ok_170_24_8 (A ok_170_24_16 (A ok_170_24_24 (A ok_170_25_0 (A ok_170_25_1 (A ok_170_25_8 (A ok_170_25_9 (A ok_170_25_16 (A ok_170_25_17 (A ok_170_25_24 (A ok_170_25_25 (A ok_170_26_0 (A ok_170_26_2 (A ok_170_26_8 (A ok_170_26_10 (A ok_170_26_16 (A ok_170_26_18 (A ok_170_26_24 (A ok_170_26_26 (A ok_170_27_0 (A ok_170_27_1 (A ok_170_27_2 (A ok_170_27_3 (A ok_170_27_8 (A ok_170_27_9 (A ok_170_27_10 (A ok_170_27_11 (A ok_170_27_16 (A ok_170_27_17 (A ok_170_27_18 (A ok_170_27_19 (A ok_170_27_24 (A ok_170_27_25 (A ok_170_27_26 (A ok_170_27_27 (A ok_170_28_0 (A ok_170_28_4 (A ok_170_28_8 (A ok_170_28_12 (A ok_170_28_16 (A ok_170_28_20 (A ok_170_28_24 (A ok_170_28_28 (A ok_170_29_0 (A ok_170_29_1 (A ok_170_29_4 (A ok_170_29_5 (A ok_170_29_8 (A ok_170_29_9 (A ok_170_29_12 (A ok_170_29_13 (A ok_170_29_16 (A ok_170_29_17 (A ok_170_29_20 (A ok_170_29_21 (A ok_170_29_24 (A ok_170_29_25 (A ok_170_29_28 (A ok_170_29_29 (A ok_170_30_0 (A ok_170_30_2 (A ok_170_30_4 (A ok_170_30_6 (A ok_170_30_8 (A ok_170_30_10 (A ok_170_30_12 (A ok_170_30_14 (A ok_170_30_16 (A ok_170_30_18 (A ok_170_30_20 (A ok_170_30_22 (A ok_170_30_24 (A ok_170_30_26 (A ok_170_30_28 (A ok_170_30_30 (A ok_170_31_0 (A ok_170_31_1 (A ok_170_31_2 (A ok_170_31_3 (A ok_170_31_4 (A ok_170_31_5 (A ok_170_31_6 (A ok_170_31_7 (A ok_170_31_8 (A ok_170_31_9 (A ok_170_31_10 (A ok_170_31_11 (A ok_170_31_12 (A ok_170_31_13 (A ok_170_31_14 (A ok_170_31_15 (A ok_170_31_16 (A ok_170_31_17 (A ok_170_31_18 (A ok_170_31_19 (A ok_170_31_20 (A ok_170_31_21 (A ok_170_31_22 (A ok_170_31_23 (A ok_170_31_24 (A ok_170_31_25 (A ok_170_31_26 (A ok_170_31_27 (A ok_170_31_28 (A ok_170_31_29 (A ok_170_31_30 (A ok_170_31_31 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end
end Koala6978.Band78A1.CaseI2Certs1
