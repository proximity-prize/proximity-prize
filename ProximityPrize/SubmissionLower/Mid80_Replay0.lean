import ProximityPrize.SubmissionLower.Band78A1_CaseI2Data
import ProximityPrize.SubmissionLower.Band78_Mid82CertDecode


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.CaseI2Certs0
noncomputable section

open Koala6978.Band78.Mid82CaseI2Core
open Koala6978.Band78.Mid82CertDecode
open Koala6978.Band78A1.CaseI2Data

private abbrev L := I2Cert.L
private abbrev S := I2Cert.S
private abbrev A := @all_cons_ok
private abbrev E := I2Cert.E
def certList_0 : List (Nat × Nat × I2Cert) := [(0,0,(L 33)),(1,0,(S 0 511 (L 1) (S 0 31 (L 1) (L 1)))),(1,1,(L 1)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(E [99,99]))]
theorem part_0_ok : checkPartCerts [8, 16] certList_0 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_1 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_1_ok : checkPartCerts [4, 16] certList_1 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_2 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 99))]
theorem part_2_ok : checkPartCerts [12, 16] certList_2 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_3 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_3_ok : checkPartCerts [4, 8] certList_3 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_4 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 99))]
theorem part_4_ok : checkPartCerts [20, 8] certList_4 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_5 : List (Nat × Nat × I2Cert) := [(0,0,(L 32)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 35)),(3,0,(E [99,131])),(3,1,(E [3,35])),(3,2,(L 35)),(3,3,(E [99,131]))]
theorem part_5_ok : checkPartCerts [4, 24] certList_5 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_6 : List (Nat × Nat × I2Cert) := [(0,0,(L 67)),(1,0,(L 35)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(E [7,35])),(3,0,(L 3)),(3,1,(L 3)),(3,2,(E [3, 3])),(3,3,(L 35)),(4,0,(S 2 2047 (L 37) (L 36))),(4,4,(E [7,7])),(5,0,(L 37)),(5,1,(L 5)),(5,4,(E [5, 5])),(5,5,(L 37)),(6,0,(E [6, 6])),(6,2,(E [7,38])),(6,4,(E [7,7])),(6,6,(E [7,7,39])),(7,0,(E [103,103,103])),(7,1,(E [39,39,39])),(7,2,(E [7,7,39])),(7,3,(S 2 2690591 (E [39,39,39]) (S 1 264706145 (E [39,39,39]) (E [7,39,7,7,7,39])))),(7,4,(E [7,7,39])),(7,5,(E [39,39,39])),(7,6,(E [7,7,39])),(7,7,(S 2 17591767073024 (E [135,135,135]) (E [135,103,135,103,103,135])))]
theorem part_6_ok : checkPartCerts [4, 8, 16] certList_6 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_7 : List (Nat × Nat × I2Cert) := [(0,0,(L 33)),(1,0,(L 1)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_7_ok : checkPartCerts [2, 16] certList_7 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_8 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 99))]
theorem part_8_ok : checkPartCerts [10, 16] certList_8 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_9 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_9_ok : checkPartCerts [2, 8] certList_9 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_10 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 99))]
theorem part_10_ok : checkPartCerts [18, 8] certList_10 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_11 : List (Nat × Nat × I2Cert) := [(0,0,(L 33)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 35)),(2,2,(L 35)),(3,0,(L 99)),(3,1,(L 35)),(3,2,(L 35)),(3,3,(L 195))]
theorem part_11_ok : checkPartCerts [2, 24] certList_11 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_12 : List (Nat × Nat × I2Cert) := [(0,0,(S 1 341 (L 37) (S 2 341 (L 35) (E [39,35])))),(1,0,(L 1)),(1,1,(E [7,35])),(2,0,(L 35)),(2,2,(E [7,35])),(3,0,(L 35)),(3,1,(L 3)),(3,2,(E [7,35])),(3,3,(E [71,71,35])),(4,0,(S 2 2690591 (L 37) (E [7,7]))),(4,4,(E [7,7])),(5,0,(E [7,37])),(5,1,(E [7,37])),(5,4,(E [39,7])),(5,5,(E [39,39,39])),(6,0,(E [7,39])),(6,2,(E [7,39])),(6,4,(E [39,7])),(6,6,(E [7,7,7])),(7,0,(E [71,71,71])),(7,1,(E [7,7,7])),(7,2,(E [7,7,39])),(7,3,(E [39,39,71])),(7,4,(E [7,7,39])),(7,5,(E [39,39,39])),(7,6,(E [7,7,7])),(7,7,(S 2 17591767073024 (E [167,167,167]) (E [103,103,103,103,103,135])))]
theorem part_12_ok : checkPartCerts [2, 8, 16] certList_12 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_13 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_13_ok : checkPartCerts [6, 16] certList_13 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_14 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 195))]
theorem part_14_ok : checkPartCerts [14, 16] certList_14 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_15 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_15_ok : checkPartCerts [6, 8] certList_15 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_16 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 195))]
theorem part_16_ok : checkPartCerts [22, 8] certList_16 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_17 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 3)),(3,0,(E [67,67])),(3,1,(L 33)),(3,2,(L 3)),(3,3,(L 323))]
theorem part_17_ok : checkPartCerts [6, 24] certList_17 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_18 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 5)),(1,1,(L 37)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 37)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 37)),(6,0,(E [6, 6])),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [71,71,71])),(7,1,(E [7,7,39])),(7,2,(E [7,7,7])),(7,3,(E [7,7,39])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [199,199,327]))]
theorem part_18_ok : checkPartCerts [6, 8, 16] certList_18 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_19 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_19_ok : checkPartCerts [2, 4] certList_19 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_20 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_20_ok : checkPartCerts [18, 4] certList_20 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_21 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_21_ok : checkPartCerts [2, 20] certList_21 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_22 : List (Nat × Nat × I2Cert) := [(0,0,(L 71)),(1,0,(L 39)),(1,1,(L 39)),(2,0,(L 39)),(2,2,(L 7)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 39)),(5,1,(L 7)),(5,4,(L 7)),(5,5,(L 39)),(6,0,(L 39)),(6,2,(L 7)),(6,4,(L 7)),(6,6,(L 39)),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(L 39)),(7,5,(L 39)),(7,6,(L 39)),(7,7,(L 71))]
theorem part_22_ok : checkPartCerts [2, 4, 16] certList_22 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_23 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_23_ok : checkPartCerts [10, 4] certList_23 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_24 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 1)),(1,1,(L 3)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(E [67,67])),(3,1,(L 35)),(3,2,(E [67,3])),(3,3,(L 323))]
theorem part_24_ok : checkPartCerts [26, 4] certList_24 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_25 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 195))]
theorem part_25_ok : checkPartCerts [10, 20] certList_25 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_26 : List (Nat × Nat × I2Cert) := [(0,0,(L 32)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 3)),(2,2,(L 35)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 37)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 5)),(6,0,(L 38)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [71,71,71])),(7,1,(E [7,7,7])),(7,2,(E [7,7,39])),(7,3,(E [7,7,39])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [199,199,327]))]
theorem part_26_ok : checkPartCerts [10, 4, 16] certList_26 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_27 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_27_ok : checkPartCerts [2, 12] certList_27 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_28 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 195))]
theorem part_28_ok : checkPartCerts [18, 12] certList_28 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_29 : List (Nat × Nat × I2Cert) := [(0,0,(L 67)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 35)),(2,2,(L 35)),(3,0,(L 131)),(3,1,(L 67)),(3,2,(L 67)),(3,3,(L 355))]
theorem part_29_ok : checkPartCerts [2, 28] certList_29 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_30 : List (Nat × Nat × I2Cert) := [(0,0,(L 71)),(1,0,(L 7)),(1,1,(L 7)),(2,0,(L 39)),(2,2,(L 39)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 71)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 39)),(5,1,(L 7)),(5,4,(L 7)),(5,5,(L 71)),(6,0,(L 39)),(6,2,(L 39)),(6,4,(L 7)),(6,6,(L 39)),(7,0,(L 135)),(7,1,(L 71)),(7,2,(L 39)),(7,3,(L 71)),(7,4,(L 39)),(7,5,(L 39)),(7,6,(L 71)),(7,7,(L 359))]
theorem part_30_ok : checkPartCerts [2, 12, 16] certList_30 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_31 : List (Nat × Nat × I2Cert) := [(0,0,(L 71)),(1,0,(L 39)),(1,1,(L 39)),(2,0,(L 39)),(2,2,(L 7)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(L 39)),(4,4,(L 7)),(5,0,(L 39)),(5,1,(L 7)),(5,4,(L 7)),(5,5,(L 39)),(6,0,(L 39)),(6,2,(L 7)),(6,4,(L 7)),(6,6,(L 7)),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(L 39)),(7,5,(L 39)),(7,6,(L 39)),(7,7,(L 103))]
theorem part_31_ok : checkPartCerts [2, 4, 8] certList_31 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_32 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 38)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 37)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(E [5, 5, 5])),(6,0,(L 38)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [71,71,71])),(7,1,(E [7,7,7])),(7,2,(E [39,7,7])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(S 0 168143 (E [39,7,7]) (S 2 264706145 (E [39,7,7]) (E [7,7,7,7,7,7])))),(7,7,(E [327,199,199]))]
theorem part_32_ok : checkPartCerts [18, 4, 8] certList_32 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_33 : List (Nat × Nat × I2Cert) := [(0,0,(L 71)),(1,0,(L 7)),(1,1,(L 7)),(2,0,(L 39)),(2,2,(L 39)),(3,0,(L 71)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 71)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 39)),(5,1,(L 7)),(5,4,(L 7)),(5,5,(L 39)),(6,0,(L 39)),(6,2,(L 7)),(6,4,(L 7)),(6,6,(L 39)),(7,0,(L 135)),(7,1,(L 71)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(L 39)),(7,5,(L 39)),(7,6,(L 71)),(7,7,(L 359))]
theorem part_33_ok : checkPartCerts [2, 20, 8] certList_33 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_34 : List (Nat × Nat × I2Cert) := [(0,0,(L 32)),(1,0,(L 0)),(1,1,(L 0)),(2,0,(L 3)),(2,2,(L 35)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67)),(4,0,(L 37)),(4,4,(L 39)),(5,0,(L 69)),(5,1,(L 5)),(5,4,(L 7)),(5,5,(L 39)),(6,0,(E [7,39])),(6,2,(E [7,39])),(6,4,(L 7)),(6,6,(E [7,7,39])),(7,0,(E [71,71,135])),(7,1,(E [7,7,71])),(7,2,(E [7,7,71])),(7,3,(E [39,39,71])),(7,4,(L 39)),(7,5,(L 71)),(7,6,(E [7,7,71])),(7,7,(E [199,199,359]))]
theorem part_34_ok : checkPartCerts [2, 4, 24] certList_34 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_35_0_0 : I2Cert := (L 71)
private theorem ok_35_0_0 : checkEntry [2, 4, 8, 16] 0 0 c_35_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_1_0 : I2Cert := (L 7)
private theorem ok_35_1_0 : checkEntry [2, 4, 8, 16] 1 0 c_35_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_1_1 : I2Cert := (L 7)
private theorem ok_35_1_1 : checkEntry [2, 4, 8, 16] 1 1 c_35_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_2_0 : I2Cert := (L 39)
private theorem ok_35_2_0 : checkEntry [2, 4, 8, 16] 2 0 c_35_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_2_2 : I2Cert := (L 39)
private theorem ok_35_2_2 : checkEntry [2, 4, 8, 16] 2 2 c_35_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_3_0 : I2Cert := (L 39)
private theorem ok_35_3_0 : checkEntry [2, 4, 8, 16] 3 0 c_35_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_3_1 : I2Cert := (L 39)
private theorem ok_35_3_1 : checkEntry [2, 4, 8, 16] 3 1 c_35_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_3_2 : I2Cert := (L 7)
private theorem ok_35_3_2 : checkEntry [2, 4, 8, 16] 3 2 c_35_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_3_3 : I2Cert := (L 71)
private theorem ok_35_3_3 : checkEntry [2, 4, 8, 16] 3 3 c_35_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_4_0 : I2Cert := (L 39)
private theorem ok_35_4_0 : checkEntry [2, 4, 8, 16] 4 0 c_35_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_4_4 : I2Cert := (E [47,39])
private theorem ok_35_4_4 : checkEntry [2, 4, 8, 16] 4 4 c_35_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_5_0 : I2Cert := (L 39)
private theorem ok_35_5_0 : checkEntry [2, 4, 8, 16] 5 0 c_35_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_5_1 : I2Cert := (L 7)
private theorem ok_35_5_1 : checkEntry [2, 4, 8, 16] 5 1 c_35_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_5_4 : I2Cert := (E [15,7])
private theorem ok_35_5_4 : checkEntry [2, 4, 8, 16] 5 4 c_35_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_5_5 : I2Cert := (E [47,47,39])
private theorem ok_35_5_5 : checkEntry [2, 4, 8, 16] 5 5 c_35_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_6_0 : I2Cert := (L 39)
private theorem ok_35_6_0 : checkEntry [2, 4, 8, 16] 6 0 c_35_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_6_2 : I2Cert := (L 7)
private theorem ok_35_6_2 : checkEntry [2, 4, 8, 16] 6 2 c_35_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_6_4 : I2Cert := (E [7, 38])
private theorem ok_35_6_4 : checkEntry [2, 4, 8, 16] 6 4 c_35_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_6_6 : I2Cert := (L 39)
private theorem ok_35_6_6 : checkEntry [2, 4, 8, 16] 6 6 c_35_6_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_7_0 : I2Cert := (L 39)
private theorem ok_35_7_0 : checkEntry [2, 4, 8, 16] 7 0 c_35_7_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_7_1 : I2Cert := (L 7)
private theorem ok_35_7_1 : checkEntry [2, 4, 8, 16] 7 1 c_35_7_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_7_2 : I2Cert := (L 39)
private theorem ok_35_7_2 : checkEntry [2, 4, 8, 16] 7 2 c_35_7_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_7_3 : I2Cert := (L 39)
private theorem ok_35_7_3 : checkEntry [2, 4, 8, 16] 7 3 c_35_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_7_4 : I2Cert := (E [38, 38, 38])
private theorem ok_35_7_4 : checkEntry [2, 4, 8, 16] 7 4 c_35_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_7_5 : I2Cert := (E [38, 38, 38])
private theorem ok_35_7_5 : checkEntry [2, 4, 8, 16] 7 5 c_35_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_7_6 : I2Cert := (L 7)
private theorem ok_35_7_6 : checkEntry [2, 4, 8, 16] 7 6 c_35_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_7_7 : I2Cert := (L 71)
private theorem ok_35_7_7 : checkEntry [2, 4, 8, 16] 7 7 c_35_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_8_0 : I2Cert := (S 3 2047 (L 42) (L 40))
private theorem ok_35_8_0 : checkEntry [2, 4, 8, 16] 8 0 c_35_8_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_8_8 : I2Cert := (E [47,15])
private theorem ok_35_8_8 : checkEntry [2, 4, 8, 16] 8 8 c_35_8_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_9_0 : I2Cert := (S 3 2047 (L 42) (L 40))
private theorem ok_35_9_0 : checkEntry [2, 4, 8, 16] 9 0 c_35_9_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_9_1 : I2Cert := (S 0 8191 (S 3 2047 (L 10) (L 8)) (S 3 2047 (L 10) (L 8)))
private theorem ok_35_9_1 : checkEntry [2, 4, 8, 16] 9 1 c_35_9_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_9_8 : I2Cert := (E [15,15])
private theorem ok_35_9_8 : checkEntry [2, 4, 8, 16] 9 8 c_35_9_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_9_9 : I2Cert := (E [47,79,79])
private theorem ok_35_9_9 : checkEntry [2, 4, 8, 16] 9 9 c_35_9_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_10_0 : I2Cert := (L 43)
private theorem ok_35_10_0 : checkEntry [2, 4, 8, 16] 10 0 c_35_10_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_10_2 : I2Cert := (L 11)
private theorem ok_35_10_2 : checkEntry [2, 4, 8, 16] 10 2 c_35_10_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_10_8 : I2Cert := (E [42, 42])
private theorem ok_35_10_8 : checkEntry [2, 4, 8, 16] 10 8 c_35_10_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_10_10 : I2Cert := (L 43)
private theorem ok_35_10_10 : checkEntry [2, 4, 8, 16] 10 10 c_35_10_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_0 : I2Cert := (L 75)
private theorem ok_35_11_0 : checkEntry [2, 4, 8, 16] 11 0 c_35_11_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_1 : I2Cert := (L 11)
private theorem ok_35_11_1 : checkEntry [2, 4, 8, 16] 11 1 c_35_11_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_2 : I2Cert := (L 11)
private theorem ok_35_11_2 : checkEntry [2, 4, 8, 16] 11 2 c_35_11_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_3 : I2Cert := (L 43)
private theorem ok_35_11_3 : checkEntry [2, 4, 8, 16] 11 3 c_35_11_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_8 : I2Cert := (E [11, 11, 42])
private theorem ok_35_11_8 : checkEntry [2, 4, 8, 16] 11 8 c_35_11_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_9 : I2Cert := (E [42, 42, 42])
private theorem ok_35_11_9 : checkEntry [2, 4, 8, 16] 11 9 c_35_11_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_10 : I2Cert := (L 11)
private theorem ok_35_11_10 : checkEntry [2, 4, 8, 16] 11 10 c_35_11_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_11 : I2Cert := (L 75)
private theorem ok_35_11_11 : checkEntry [2, 4, 8, 16] 11 11 c_35_11_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_12_0 : I2Cert := (E [44, 44])
private theorem ok_35_12_0 : checkEntry [2, 4, 8, 16] 12 0 c_35_12_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_12_4 : I2Cert := (E [15,45])
private theorem ok_35_12_4 : checkEntry [2, 4, 8, 16] 12 4 c_35_12_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_12_8 : I2Cert := (E [47,47])
private theorem ok_35_12_8 : checkEntry [2, 4, 8, 16] 12 8 c_35_12_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_12_12 : I2Cert := (E [47,47,47])
private theorem ok_35_12_12 : checkEntry [2, 4, 8, 16] 12 12 c_35_12_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_0 : I2Cert := (E [45, 45, 76])
private theorem ok_35_13_0 : checkEntry [2, 4, 8, 16] 13 0 c_35_13_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_1 : I2Cert := (E [6, 12, 12])
private theorem ok_35_13_1 : checkEntry [2, 4, 8, 16] 13 1 c_35_13_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_4 : I2Cert := (E [47,47,45])
private theorem ok_35_13_4 : checkEntry [2, 4, 8, 16] 13 4 c_35_13_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_5 : I2Cert := (E [47,47,45])
private theorem ok_35_13_5 : checkEntry [2, 4, 8, 16] 13 5 c_35_13_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_8 : I2Cert := (E [47,47,47])
private theorem ok_35_13_8 : checkEntry [2, 4, 8, 16] 13 8 c_35_13_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_9 : I2Cert := (E [47,47,47])
private theorem ok_35_13_9 : checkEntry [2, 4, 8, 16] 13 9 c_35_13_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_12 : I2Cert := (E [15,15,15])
private theorem ok_35_13_12 : checkEntry [2, 4, 8, 16] 13 12 c_35_13_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_13 : I2Cert := (E [47,47,47,47])
private theorem ok_35_13_13 : checkEntry [2, 4, 8, 16] 13 13 c_35_13_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_0 : I2Cert := (E [47,47,47])
private theorem ok_35_14_0 : checkEntry [2, 4, 8, 16] 14 0 c_35_14_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_2 : I2Cert := (E [47,47,47])
private theorem ok_35_14_2 : checkEntry [2, 4, 8, 16] 14 2 c_35_14_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_4 : I2Cert := (E [15,15,47])
private theorem ok_35_14_4 : checkEntry [2, 4, 8, 16] 14 4 c_35_14_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_6 : I2Cert := (S 3 2690591 (E [47,47,47]) (S 2 264706145 (E [47,47,47,47]) (E [47,47,15,47,47,15,15,47])))
private theorem ok_35_14_6 : checkEntry [2, 4, 8, 16] 14 6 c_35_14_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_8 : I2Cert := (E [15,15,15])
private theorem ok_35_14_8 : checkEntry [2, 4, 8, 16] 14 8 c_35_14_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_10 : I2Cert := (E [15,15,15])
private theorem ok_35_14_10 : checkEntry [2, 4, 8, 16] 14 10 c_35_14_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_12 : I2Cert := (E [15,15,15])
private theorem ok_35_14_12 : checkEntry [2, 4, 8, 16] 14 12 c_35_14_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_14 : I2Cert := (S 3 17591767073024 (E [47,47,47,47]) (E [47,47,47,15,47,15,15,47]))
private theorem ok_35_14_14 : checkEntry [2, 4, 8, 16] 14 14 c_35_14_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_0 : I2Cert := (E [111,111,111,143])
private theorem ok_35_15_0 : checkEntry [2, 4, 8, 16] 15 0 c_35_15_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_1 : I2Cert := (E [47,79,79,79])
private theorem ok_35_15_1 : checkEntry [2, 4, 8, 16] 15 1 c_35_15_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_2 : I2Cert := (E [79,79,79,79])
private theorem ok_35_15_2 : checkEntry [2, 4, 8, 16] 15 2 c_35_15_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_3 : I2Cert := (E [79,79,79,79])
private theorem ok_35_15_3 : checkEntry [2, 4, 8, 16] 15 3 c_35_15_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_4 : I2Cert := (E [47,47,47,79])
private theorem ok_35_15_4 : checkEntry [2, 4, 8, 16] 15 4 c_35_15_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_5 : I2Cert := (E [47,47,47,79])
private theorem ok_35_15_5 : checkEntry [2, 4, 8, 16] 15 5 c_35_15_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_6 : I2Cert := (S 3 2690591 (E [47,47,47,47]) (S 0 336271 (S 2 264706145 (E [47,47,47,47]) (E [15,47,15,47,15,15,15,47])) (S 2 264706145 (E [47,47,47,47]) (E [15,47,15,47,15,15,15,47]))))
private theorem ok_35_15_6 : checkEntry [2, 4, 8, 16] 15 6 c_35_15_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_7 : I2Cert := (S 3 2690591 (E [79,79,79,79]) (S 2 264706145 (E [79,79,79,79]) (E [15,79,15,79,47,79,15,79])))
private theorem ok_35_15_7 : checkEntry [2, 4, 8, 16] 15 7 c_35_15_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_8 : I2Cert := (E [47,47,47,47])
private theorem ok_35_15_8 : checkEntry [2, 4, 8, 16] 15 8 c_35_15_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_9 : I2Cert := (E [47,47,47,47])
private theorem ok_35_15_9 : checkEntry [2, 4, 8, 16] 15 9 c_35_15_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_10 : I2Cert := (E [47,47,47,47])
private theorem ok_35_15_10 : checkEntry [2, 4, 8, 16] 15 10 c_35_15_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_11 : I2Cert := (E [47,47,47,47])
private theorem ok_35_15_11 : checkEntry [2, 4, 8, 16] 15 11 c_35_15_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_12 : I2Cert := (E [47,47,47,47])
private theorem ok_35_15_12 : checkEntry [2, 4, 8, 16] 15 12 c_35_15_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_13 : I2Cert := (E [79,79,79,79])
private theorem ok_35_15_13 : checkEntry [2, 4, 8, 16] 15 13 c_35_15_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_14 : I2Cert := (S 3 17591767073024 (E [79,79,79,79]) (E [79,79,79,15,79,15,47,79]))
private theorem ok_35_15_14 : checkEntry [2, 4, 8, 16] 15 14 c_35_15_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_15 : I2Cert := (S 3 17591767073024 (E [367,367,367,367]) (E [367,207,367,207,367,207,367,367]))
private theorem ok_35_15_15 : checkEntry [2, 4, 8, 16] 15 15 c_35_15_15 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_35 : List (Nat × Nat × I2Cert) := [(0,0,c_35_0_0),(1,0,c_35_1_0),(1,1,c_35_1_1),(2,0,c_35_2_0),(2,2,c_35_2_2),(3,0,c_35_3_0),(3,1,c_35_3_1),(3,2,c_35_3_2),(3,3,c_35_3_3),(4,0,c_35_4_0),(4,4,c_35_4_4),(5,0,c_35_5_0),(5,1,c_35_5_1),(5,4,c_35_5_4),(5,5,c_35_5_5),(6,0,c_35_6_0),(6,2,c_35_6_2),(6,4,c_35_6_4),(6,6,c_35_6_6),(7,0,c_35_7_0),(7,1,c_35_7_1),(7,2,c_35_7_2),(7,3,c_35_7_3),(7,4,c_35_7_4),(7,5,c_35_7_5),(7,6,c_35_7_6),(7,7,c_35_7_7),(8,0,c_35_8_0),(8,8,c_35_8_8),(9,0,c_35_9_0),(9,1,c_35_9_1),(9,8,c_35_9_8),(9,9,c_35_9_9),(10,0,c_35_10_0),(10,2,c_35_10_2),(10,8,c_35_10_8),(10,10,c_35_10_10),(11,0,c_35_11_0),(11,1,c_35_11_1),(11,2,c_35_11_2),(11,3,c_35_11_3),(11,8,c_35_11_8),(11,9,c_35_11_9),(11,10,c_35_11_10),(11,11,c_35_11_11),(12,0,c_35_12_0),(12,4,c_35_12_4),(12,8,c_35_12_8),(12,12,c_35_12_12),(13,0,c_35_13_0),(13,1,c_35_13_1),(13,4,c_35_13_4),(13,5,c_35_13_5),(13,8,c_35_13_8),(13,9,c_35_13_9),(13,12,c_35_13_12),(13,13,c_35_13_13),(14,0,c_35_14_0),(14,2,c_35_14_2),(14,4,c_35_14_4),(14,6,c_35_14_6),(14,8,c_35_14_8),(14,10,c_35_14_10),(14,12,c_35_14_12),(14,14,c_35_14_14),(15,0,c_35_15_0),(15,1,c_35_15_1),(15,2,c_35_15_2),(15,3,c_35_15_3),(15,4,c_35_15_4),(15,5,c_35_15_5),(15,6,c_35_15_6),(15,7,c_35_15_7),(15,8,c_35_15_8),(15,9,c_35_15_9),(15,10,c_35_15_10),(15,11,c_35_15_11),(15,12,c_35_15_12),(15,13,c_35_15_13),(15,14,c_35_15_14),(15,15,c_35_15_15)]
theorem part_35_ok : checkPartCerts [2, 4, 8, 16] certList_35 = true := checkPartCerts_of_all [2, 4, 8, 16] certList_35 (by decide +kernel) (A ok_35_0_0 (A ok_35_1_0 (A ok_35_1_1 (A ok_35_2_0 (A ok_35_2_2 (A ok_35_3_0 (A ok_35_3_1 (A ok_35_3_2 (A ok_35_3_3 (A ok_35_4_0 (A ok_35_4_4 (A ok_35_5_0 (A ok_35_5_1 (A ok_35_5_4 (A ok_35_5_5 (A ok_35_6_0 (A ok_35_6_2 (A ok_35_6_4 (A ok_35_6_6 (A ok_35_7_0 (A ok_35_7_1 (A ok_35_7_2 (A ok_35_7_3 (A ok_35_7_4 (A ok_35_7_5 (A ok_35_7_6 (A ok_35_7_7 (A ok_35_8_0 (A ok_35_8_8 (A ok_35_9_0 (A ok_35_9_1 (A ok_35_9_8 (A ok_35_9_9 (A ok_35_10_0 (A ok_35_10_2 (A ok_35_10_8 (A ok_35_10_10 (A ok_35_11_0 (A ok_35_11_1 (A ok_35_11_2 (A ok_35_11_3 (A ok_35_11_8 (A ok_35_11_9 (A ok_35_11_10 (A ok_35_11_11 (A ok_35_12_0 (A ok_35_12_4 (A ok_35_12_8 (A ok_35_12_12 (A ok_35_13_0 (A ok_35_13_1 (A ok_35_13_4 (A ok_35_13_5 (A ok_35_13_8 (A ok_35_13_9 (A ok_35_13_12 (A ok_35_13_13 (A ok_35_14_0 (A ok_35_14_2 (A ok_35_14_4 (A ok_35_14_6 (A ok_35_14_8 (A ok_35_14_10 (A ok_35_14_12 (A ok_35_14_14 (A ok_35_15_0 (A ok_35_15_1 (A ok_35_15_2 (A ok_35_15_3 (A ok_35_15_4 (A ok_35_15_5 (A ok_35_15_6 (A ok_35_15_7 (A ok_35_15_8 (A ok_35_15_9 (A ok_35_15_10 (A ok_35_15_11 (A ok_35_15_12 (A ok_35_15_13 (A ok_35_15_14 (A ok_35_15_15 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def certList_36 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 1)),(1,1,(E [3,1])),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(E [3,3])),(3,2,(L 3)),(3,3,(S 1 17591767073024 (E [67,67]) (E [67,67,67,67])))]
theorem part_36_ok : checkPartCerts [1, 16] certList_36 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_37 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 99))]
theorem part_37_ok : checkPartCerts [9, 16] certList_37 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_38 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(E [3,3])),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(E [3,3])),(3,2,(E [3,3])),(3,3,(S 0 66263137 (S 1 264706145 (E [35,35]) (E [35,35,35,35])) (E [35,35,35,35])))]
theorem part_38_ok : checkPartCerts [1, 8] certList_38 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_39 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 99))]
theorem part_39_ok : checkPartCerts [17, 8] certList_39 = true := by rw [checkPartCertsF_eq]; decide +kernel
end
end Koala6978.Band78A1.CaseI2Certs0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.CaseI2Certs0
noncomputable section

open Koala6978.Band78.Mid82CaseI2Core
open Koala6978.Band78.Mid82CertDecode
open Koala6978.Band78A1.CaseI2Data

def certList_40 : List (Nat × Nat × I2Cert) := [(0,0,(L 33)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(E [67,67])),(3,1,(S 1 168143 (E [3,1]) (S 0 66263137 (S 0 6442 (E [3,3]) (E [3,3,3,3])) (E [3,3,3,3])))),(3,2,(E [3,3])),(3,3,(S 1 35131774469891 (E [99,99]) (S 0 66263137 (E [99,99]) (E [99,99,99,99]))))]
theorem part_40_ok : checkPartCerts [1, 24] certList_40 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_41 : List (Nat × Nat × I2Cert) := [(0,0,(S 0 341 (L 34) (S 1 341 (S 2 31 (L 32) (S 0 3 (L 32) (L 33))) (S 2 31 (E [34, 33]) (S 0 3 (E [34, 33]) (E [34, 35])))))),(1,0,(S 0 336271 (S 0 275 (S 1 341 (L 5) (E [3,5])) (S 1 341 (L 5) (E [3,5]))) (E [7,5]))),(1,1,(S 0 66263137 (S 0 6442 (E [7,1]) (S 1 341 (E [7,1]) (S 2 341 (E [7,3]) (E [7,7,3])))) (S 1 341 (E [7,1]) (S 2 341 (E [7,3]) (E [7,7,3]))))),(2,0,(L 2)),(2,2,(E [7,3])),(3,0,(E [3,3])),(3,1,(S 1 336271 (S 0 66263137 (S 0 6442 (E [7,3]) (S 1 275 (S 2 341 (L 3) (E [7,7,7])) (S 2 341 (L 3) (E [7,7,3])))) (E [7,7,7,3])) (E [7,7,3]))),(3,2,(S 0 336271 (S 1 264706145 (E [7,3]) (E [7,7,3,7])) (E [7,7,3]))),(3,3,(S 0 66263137 (S 1 264706145 (S 1 127 (S 0 63 (E [3, 3, 3, 3, 3, 3]) (S 2 31 (E [3, 3, 3]) (S 0 7 (E [3, 3, 3, 3, 3, 3]) (E [3, 3, 3])))) (E [3, 7, 3])) (E [7,7,7,7,3,3])) (E [7,7,7,7,3,3]))),(4,0,(S 2 2690591 (S 2 31 (L 4) (S 0 31 (L 4) (E [4, 4]))) (E [7,7]))),(4,4,(E [7,7])),(5,0,(E [7,5])),(5,1,(S 2 2690591 (S 0 66263137 (S 2 1063 (S 0 6442 (E [7,5]) (S 1 341 (E [7,5]) (E [7,7,7]))) (S 0 6442 (E [7,5]) (S 1 341 (E [7,5]) (E [7,7,7])))) (S 0 63 (E [1, 1, 1, 5]) (S 2 31 (E [1, 1, 1, 5]) (E [3, 5, 1, 5])))) (E [7,7,7]))),(5,4,(E [7,7])),(5,5,(S 2 17591767073024 (E [7,7,7]) (E [7,7,7,7,7,7]))),(6,0,(E [7,6])),(6,2,(S 1 16383 (E [6, 6]) (S 2 2047 (E [6, 6]) (E [6, 6])))),(6,4,(E [7,7])),(6,6,(E [7,7,7])),(7,0,(E [71,71,71])),(7,1,(S 2 2690591 (E [7,7,7]) (S 1 336271 (E [7,7,7]) (S 0 66263137 (E [7,7,7]) (E [7,7,7,7,7,7]))))),(7,2,(E [7,7,7])),(7,3,(S 2 2690591 (S 0 66263137 (S 1 264706145 (S 2 1063 (S 0 6442 (E [7,7,7]) (S 1 14666 (E [7,7,7]) (E [7,7,7,7,7,7]))) (S 0 6442 (E [7,7,7]) (S 1 14666 (E [7,7,7]) (E [7,7,7,7,7,7])))) (E [7,7,7,7,7,7])) (S 1 264706145 (E [7,7,7,7,7,7]) (E [7,7,7,7,7,7,7,7,7]))) (S 0 66263137 (S 1 264706145 (S 0 6442 (S 1 14666 (E [7,7,7]) (E [7,7,7,7,7,7])) (E [7,7,7,7,7,7])) (S 0 6442 (E [7,7,7,7,7,7]) (E [7,7,7,7,7,7,7,7,7]))) (S 1 264706145 (S 1 14666 (E [7,7,7,7,7,7]) (E [7,7,7,7,7,7,7,7,7])) (E [7,7,7,7,7,7,7,7,7]))))),(7,4,(E [7,7,7])),(7,5,(S 2 17591767073024 (E [7,7,7]) (E [7,7,7,7,7,7]))),(7,6,(E [7,7,7])),(7,7,(S 2 17591767073024 (S 0 66263137 (S 1 264706145 (E [103,103,103]) (E [103,103,103,103,103,103])) (E [103,103,103,103,103,103])) (E [103,103,103,103,103,103])))]
theorem part_41_ok : checkPartCerts [1, 8, 16] certList_41 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_42 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_42_ok : checkPartCerts [5, 16] certList_42 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_43 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 99))]
theorem part_43_ok : checkPartCerts [13, 16] certList_43 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_44 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_44_ok : checkPartCerts [5, 8] certList_44 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_45 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 99))]
theorem part_45_ok : checkPartCerts [21, 8] certList_45 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_46 : List (Nat × Nat × I2Cert) := [(0,0,(L 66)),(1,0,(L 35)),(1,1,(L 1)),(2,0,(L 35)),(2,2,(L 3)),(3,0,(L 131)),(3,1,(L 35)),(3,2,(L 35)),(3,3,(L 131))]
theorem part_46_ok : checkPartCerts [5, 24] certList_46 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_47 : List (Nat × Nat × I2Cert) := [(0,0,(L 70)),(1,0,(L 37)),(1,1,(L 37)),(2,0,(L 6)),(2,2,(L 38)),(3,0,(L 3)),(3,1,(L 35)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 38)),(5,0,(L 37)),(5,1,(L 37)),(5,4,(L 5)),(5,5,(L 37)),(6,0,(L 6)),(6,2,(L 38)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [103,103,103])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,39])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [103,103,135]))]
theorem part_47_ok : checkPartCerts [5, 8, 16] certList_47 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_48 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(E [3,3])),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(E [35,35]))]
theorem part_48_ok : checkPartCerts [1, 4] certList_48 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_49 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_49_ok : checkPartCerts [17, 4] certList_49 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_50 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 35)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_50_ok : checkPartCerts [1, 20] certList_50 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_51 : List (Nat × Nat × I2Cert) := [(0,0,(L 67)),(1,0,(L 33)),(1,1,(S 0 66263137 (S 0 6442 (E [7,35]) (S 2 341 (L 35) (S 1 341 (E [39,37]) (E [39,39,39])))) (S 2 341 (E [39,35]) (S 1 341 (E [39,37]) (E [39,39,35]))))),(2,0,(L 35)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 38)),(4,4,(E [7,7])),(5,0,(E [7,39])),(5,1,(S 2 2690591 (S 0 66263137 (S 2 1063 (E [7,37]) (S 0 6442 (E [7,37]) (S 1 341 (L 37) (E [7,7,39])))) (E [7,7,7,37])) (E [39,39,39]))),(5,4,(E [39,7])),(5,5,(E [39,39,39])),(6,0,(L 38)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [39,39,39])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(S 2 2690591 (E [39,39,39]) (S 0 66263137 (E [39,39,39]) (E [39,39,7,39,7,39])))),(7,4,(E [7,7,39])),(7,5,(E [39,39,39])),(7,6,(E [39,39,39])),(7,7,(E [39,39,39]))]
theorem part_51_ok : checkPartCerts [1, 4, 16] certList_51 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_52 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_52_ok : checkPartCerts [9, 4] certList_52 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_53 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 35)),(1,1,(L 3)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 131)),(3,1,(L 35)),(3,2,(L 34)),(3,3,(L 131))]
theorem part_53_ok : checkPartCerts [25, 4] certList_53 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_54 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 99))]
theorem part_54_ok : checkPartCerts [9, 20] certList_54 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_55 : List (Nat × Nat × I2Cert) := [(0,0,(L 70)),(1,0,(L 5)),(1,1,(L 37)),(2,0,(L 38)),(2,2,(L 38)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 38)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 37)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [103,103,103])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,39])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [103,103,135]))]
theorem part_55_ok : checkPartCerts [9, 4, 16] certList_55 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_56 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 35)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 35)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_56_ok : checkPartCerts [1, 12] certList_56 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_57 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 99))]
theorem part_57_ok : checkPartCerts [17, 12] certList_57 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_58 : List (Nat × Nat × I2Cert) := [(0,0,(L 66)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 34)),(2,2,(L 2)),(3,0,(L 129)),(3,1,(L 33)),(3,2,(L 35)),(3,3,(E [99,131]))]
theorem part_58_ok : checkPartCerts [1, 28] certList_58 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_59 : List (Nat × Nat × I2Cert) := [(0,0,(L 70)),(1,0,(L 37)),(1,1,(E [7,37])),(2,0,(L 6)),(2,2,(L 38)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 38)),(5,0,(L 37)),(5,1,(E [7,37])),(5,4,(L 37)),(5,5,(E [7,7,7])),(6,0,(L 38)),(6,2,(L 38)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [103,103,103])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,39])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [103,103,135]))]
theorem part_59_ok : checkPartCerts [1, 12, 16] certList_59 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_60_0_0 : I2Cert := (S 0 341 (L 70) (S 2 341 (L 67) (E [64, 64])))
private theorem ok_60_0_0 : checkEntry [1, 4, 8] 0 0 c_60_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_1_0 : I2Cert := (S 0 336271 (S 0 275 (S 2 341 (L 35) (E [38,37])) (S 2 341 (L 35) (E [37,37]))) (E [7,37]))
private theorem ok_60_1_0 : checkEntry [1, 4, 8] 1 0 c_60_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_1_1 : I2Cert := (S 0 66263137 (S 0 6442 (S 0 56 (S 0 4 (E [1, 33]) (S 2 341 (L 35) (S 1 341 (L 37) (E [7,39,39])))) (E [7, 33])) (S 2 341 (E [39,35]) (S 1 341 (E [39,37]) (E [39,39,39])))) (S 2 341 (E [39,35]) (S 1 341 (E [39,37]) (S 0 4505 (E [39,37,35]) (E [39,7,7,39,7,39])))))
private theorem ok_60_1_1 : checkEntry [1, 4, 8] 1 1 c_60_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_2_0 : I2Cert := (L 38)
private theorem ok_60_2_0 : checkEntry [1, 4, 8] 2 0 c_60_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_2_2 : I2Cert := (L 6)
private theorem ok_60_2_2 : checkEntry [1, 4, 8] 2 2 c_60_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_3_0 : I2Cert := (L 35)
private theorem ok_60_3_0 : checkEntry [1, 4, 8] 3 0 c_60_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_3_1 : I2Cert := (E [7,3])
private theorem ok_60_3_1 : checkEntry [1, 4, 8] 3 1 c_60_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_3_2 : I2Cert := (L 3)
private theorem ok_60_3_2 : checkEntry [1, 4, 8] 3 2 c_60_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_3_3 : I2Cert := (E [35,35,35])
private theorem ok_60_3_3 : checkEntry [1, 4, 8] 3 3 c_60_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_4_0 : I2Cert := (S 2 336271 (S 2 275 (S 0 341 (L 38) (E [32, 32])) (S 0 31 (L 36) (E [36, 36]))) (E [38,7]))
private theorem ok_60_4_0 : checkEntry [1, 4, 8] 4 0 c_60_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_4_4 : I2Cert := (E [38,39])
private theorem ok_60_4_4 : checkEntry [1, 4, 8] 4 4 c_60_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_5_0 : I2Cert := (E [37,37])
private theorem ok_60_5_0 : checkEntry [1, 4, 8] 5 0 c_60_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_5_1 : I2Cert := (S 2 336271 (S 0 66263137 (S 0 6442 (S 1 31 (E [5, 37]) (E [7, 7, 7])) (S 2 275 (S 1 341 (L 37) (E [7,39,39])) (S 1 341 (L 37) (E [37, 37, 37])))) (S 2 275 (S 0 63 (E [5, 3, 5, 33]) (S 1 31 (E [7, 1, 7, 37]) (E [7, 3, 3, 5, 3, 7]))) (E [39,7,39,37]))) (S 0 66263137 (S 0 6442 (E [7,39,39]) (E [7,7,39,7,7,7])) (E [39,7,39,7,7,7])))
private theorem ok_60_5_1 : checkEntry [1, 4, 8] 5 1 c_60_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_5_4 : I2Cert := (S 2 16383 (E [5, 5]) (S 0 511 (E [5, 5]) (E [5, 5])))
private theorem ok_60_5_4 : checkEntry [1, 4, 8] 5 4 c_60_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_5_5 : I2Cert := (S 0 66263137 (S 2 264706145 (S 0 6442 (E [37,37,39]) (S 2 14666 (S 2 104 (E [7,7,7]) (E [7,7,7,7,7,7])) (E [7,7,39,39,7,39]))) (E [39,7,37,37,7,37])) (S 2 264706145 (S 2 14666 (E [39,7,39,39,7,7]) (S 1 341 (E [37, 5, 5, 5, 5, 5]) (S 0 4505 (E [39,7,37,37,7,39]) (E [39,7,7,39,7,7])))) (S 1 341 (E [37,7,5,5,7,37]) (S 0 4505 (S 2 12691 (E [39,7,37,37,7,39]) (E [39,7,37,7,7,39])) (S 2 12691 (E [39,7,7,37,7,39]) (E [39,7,7,7,7,7,7,7,39]))))))
private theorem ok_60_5_5 : checkEntry [1, 4, 8] 5 5 c_60_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_6_0 : I2Cert := (L 38)
private theorem ok_60_6_0 : checkEntry [1, 4, 8] 6 0 c_60_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_6_2 : I2Cert := (L 6)
private theorem ok_60_6_2 : checkEntry [1, 4, 8] 6 2 c_60_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_6_4 : I2Cert := (L 6)
private theorem ok_60_6_4 : checkEntry [1, 4, 8] 6 4 c_60_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_6_6 : I2Cert := (E [38,38,38])
private theorem ok_60_6_6 : checkEntry [1, 4, 8] 6 6 c_60_6_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_0 : I2Cert := (E [39,39,39])
private theorem ok_60_7_0 : checkEntry [1, 4, 8] 7 0 c_60_7_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_1 : I2Cert := (S 2 336271 (E [39,39,39]) (S 1 336271 (E [39,39,39]) (S 0 66263137 (E [39,39,39]) (E [39,7,7,39,7,39]))))
private theorem ok_60_7_1 : checkEntry [1, 4, 8] 7 1 c_60_7_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_2 : I2Cert := (E [7,7,7])
private theorem ok_60_7_2 : checkEntry [1, 4, 8] 7 2 c_60_7_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_3 : I2Cert := (S 2 336271 (E [3,3,3]) (S 0 66263137 (S 1 264706145 (S 0 6442 (E [7,7,7]) (E [7,7,7,7,7,7])) (E [7,7,7,7,7,7])) (E [7,7,7,7,7,7])))
private theorem ok_60_7_3 : checkEntry [1, 4, 8] 7 3 c_60_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_4 : I2Cert := (E [39,39,39])
private theorem ok_60_7_4 : checkEntry [1, 4, 8] 7 4 c_60_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_5 : I2Cert := (S 1 336271 (S 0 66263137 (S 2 264706145 (S 0 6442 (E [39,39,39]) (S 1 275 (E [37, 37, 37]) (S 2 14666 (E [39,39,39]) (E [39,7,39,39,7,39])))) (E [39,7,39,7,7,39])) (E [39,7,7,39,7,39])) (S 0 66263137 (S 2 264706145 (S 0 6442 (E [39,39,39]) (E [39,7,7,39,39,39])) (E [39,7,39,7,7,39])) (S 2 264706145 (E [39,7,7,39,7,39]) (E [39,7,7,7,39,7,7,7,39]))))
private theorem ok_60_7_5 : checkEntry [1, 4, 8] 7 5 c_60_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_6 : I2Cert := (S 0 336271 (E [38,38,38]) (S 2 264706145 (S 1 264706145 (S 2 14666 (E [39,39,39]) (E [39,7,39,39,7,39])) (E [7,39,39,7,7,39])) (E [39, 7, 39, 7, 38, 38])))
private theorem ok_60_7_6 : checkEntry [1, 4, 8] 7 6 c_60_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_7 : I2Cert := (S 0 66263137 (S 2 264706145 (S 1 264706145 (S 0 6442 (S 2 14666 (E [71,71,71]) (S 1 13130 (E [71,71,71]) (E [39,71,71,71,39,71]))) (S 2 14666 (S 1 13130 (E [71,71,71]) (E [71,71,71,71,71,71])) (E [71,71,71,71,71,71]))) (E [71,71,71,71,71,71])) (S 1 264706145 (E [71,71,71,71,71,71]) (E [71,71,71,71,71,71,71,71,71]))) (S 2 264706145 (S 1 264706145 (E [71,71,71,71,71,71]) (E [71,71,71,71,71,71,71,71,71])) (E [71,71,71,71,71,71,71,71,71])))
private theorem ok_60_7_7 : checkEntry [1, 4, 8] 7 7 c_60_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_60 : List (Nat × Nat × I2Cert) := [(0,0,c_60_0_0),(1,0,c_60_1_0),(1,1,c_60_1_1),(2,0,c_60_2_0),(2,2,c_60_2_2),(3,0,c_60_3_0),(3,1,c_60_3_1),(3,2,c_60_3_2),(3,3,c_60_3_3),(4,0,c_60_4_0),(4,4,c_60_4_4),(5,0,c_60_5_0),(5,1,c_60_5_1),(5,4,c_60_5_4),(5,5,c_60_5_5),(6,0,c_60_6_0),(6,2,c_60_6_2),(6,4,c_60_6_4),(6,6,c_60_6_6),(7,0,c_60_7_0),(7,1,c_60_7_1),(7,2,c_60_7_2),(7,3,c_60_7_3),(7,4,c_60_7_4),(7,5,c_60_7_5),(7,6,c_60_7_6),(7,7,c_60_7_7)]
theorem part_60_ok : checkPartCerts [1, 4, 8] certList_60 = true := checkPartCerts_of_all [1, 4, 8] certList_60 (by decide +kernel) (A ok_60_0_0 (A ok_60_1_0 (A ok_60_1_1 (A ok_60_2_0 (A ok_60_2_2 (A ok_60_3_0 (A ok_60_3_1 (A ok_60_3_2 (A ok_60_3_3 (A ok_60_4_0 (A ok_60_4_4 (A ok_60_5_0 (A ok_60_5_1 (A ok_60_5_4 (A ok_60_5_5 (A ok_60_6_0 (A ok_60_6_2 (A ok_60_6_4 (A ok_60_6_6 (A ok_60_7_0 (A ok_60_7_1 (A ok_60_7_2 (A ok_60_7_3 (A ok_60_7_4 (A ok_60_7_5 (A ok_60_7_6 (A ok_60_7_7 rfl)))))))))))))))))))))))))))
def certList_61 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 37)),(2,0,(L 38)),(2,2,(L 38)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 38)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 37)),(5,5,(L 37)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [103,103,103])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [39,7,7])),(7,7,(E [135,103,103]))]
theorem part_61_ok : checkPartCerts [17, 4, 8] certList_61 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_62 : List (Nat × Nat × I2Cert) := [(0,0,(L 70)),(1,0,(L 5)),(1,1,(E [7,5])),(2,0,(L 6)),(2,2,(L 39)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 7)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 38)),(5,0,(L 5)),(5,1,(L 37)),(5,4,(L 37)),(5,5,(E [39,5,39])),(6,0,(L 38)),(6,2,(L 7)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [103,103,103])),(7,1,(E [7,7,7])),(7,2,(L 39)),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,39,7])),(7,6,(E [7,7,7])),(7,7,(E [103,135,103]))]
theorem part_62_ok : checkPartCerts [1, 20, 8] certList_62 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_63_0_0 : I2Cert := (L 67)
private theorem ok_63_0_0 : checkEntry [1, 4, 24] 0 0 c_63_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_1_0 : I2Cert := (L 3)
private theorem ok_63_1_0 : checkEntry [1, 4, 24] 1 0 c_63_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_1_1 : I2Cert := (E [3, 3])
private theorem ok_63_1_1 : checkEntry [1, 4, 24] 1 1 c_63_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_2_0 : I2Cert := (L 35)
private theorem ok_63_2_0 : checkEntry [1, 4, 24] 2 0 c_63_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_2_2 : I2Cert := (L 35)
private theorem ok_63_2_2 : checkEntry [1, 4, 24] 2 2 c_63_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_3_0 : I2Cert := (L 3)
private theorem ok_63_3_0 : checkEntry [1, 4, 24] 3 0 c_63_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_3_1 : I2Cert := (L 35)
private theorem ok_63_3_1 : checkEntry [1, 4, 24] 3 1 c_63_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_3_2 : I2Cert := (L 3)
private theorem ok_63_3_2 : checkEntry [1, 4, 24] 3 2 c_63_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_3_3 : I2Cert := (L 35)
private theorem ok_63_3_3 : checkEntry [1, 4, 24] 3 3 c_63_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_4_0 : I2Cert := (S 2 168143 (L 35) (E [7,38]))
private theorem ok_63_4_0 : checkEntry [1, 4, 24] 4 0 c_63_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_4_4 : I2Cert := (L 36)
private theorem ok_63_4_4 : checkEntry [1, 4, 24] 4 4 c_63_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_5_0 : I2Cert := (E [7,37])
private theorem ok_63_5_0 : checkEntry [1, 4, 24] 5 0 c_63_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_5_1 : I2Cert := (S 2 168143 (E [7,33]) (S 0 66263137 (S 0 6442 (S 2 332 (E [7,7,5]) (S 0 56 (S 2 5 (E [7,7,37]) (S 0 4 (E [7,7,5]) (E [7,7,7,7,7,5]))) (E [7,7,7,7,7,5]))) (E [7,7,7,7,7,37])) (E [7,7,7,7,7,37])))
private theorem ok_63_5_1 : checkEntry [1, 4, 24] 5 1 c_63_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_5_4 : I2Cert := (E [7,5])
private theorem ok_63_5_4 : checkEntry [1, 4, 24] 5 4 c_63_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_5_5 : I2Cert := (S 2 35131774469891 (S 2 4180112 (L 5) (S 0 66263137 (E [7,7,37]) (E [7,7,7,7,7,5]))) (S 0 66263137 (S 2 6406387 (E [7,7,37]) (E [7,7,7,7,7,5])) (E [7,7,7,7,7,37])))
private theorem ok_63_5_5 : checkEntry [1, 4, 24] 5 5 c_63_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_6_0 : I2Cert := (E [7,38])
private theorem ok_63_6_0 : checkEntry [1, 4, 24] 6 0 c_63_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_6_2 : I2Cert := (S 2 168143 (L 35) (E [7,7,38]))
private theorem ok_63_6_2 : checkEntry [1, 4, 24] 6 2 c_63_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_6_4 : I2Cert := (E [7,6])
private theorem ok_63_6_4 : checkEntry [1, 4, 24] 6 4 c_63_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_6_6 : I2Cert := (E [7,7,38])
private theorem ok_63_6_6 : checkEntry [1, 4, 24] 6 6 c_63_6_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_0 : I2Cert := (E [103,103,131])
private theorem ok_63_7_0 : checkEntry [1, 4, 24] 7 0 c_63_7_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_1 : I2Cert := (S 2 168143 (L 35) (S 1 336271 (S 0 66263137 (S 0 6442 (S 1 15 (E [5, 5, 35]) (S 2 15 (E [5, 5, 35]) (E [5, 5, 37]))) (E [7,7,7,7,7,37])) (E [7,7,7,7,7,37])) (S 0 66263137 (S 0 6442 (S 1 31 (E [7, 7, 35]) (S 2 15 (E [7, 7, 35]) (S 0 7 (E [3, 3, 3, 3, 3, 35]) (S 1 3 (E [7, 7, 35]) (S 2 3 (S 0 1 (E [3, 3, 1, 3, 1, 35]) (S 1 1 (E [3, 5, 35]) (E [3, 3, 3, 3, 3, 35]))) (E [7, 7, 35])))))) (S 2 332 (L 35) (S 2 5 (E [7,7,7,7,7,35]) (S 1 665 (E [7,7,7,7,7,37]) (S 2 4 (E [7,7,7,7,7,7,7,7,39]) (S 1 17 (S 0 37 (E [7,7,7,7,7,39]) (S 1 1 (E [7,7,7,7,7,37]) (E [7,7,7,7,7,7,7,7,39]))) (S 0 7 (E [3, 3, 3, 3, 3, 35]) (S 0 3 (S 1 1 (S 0 1 (E [3, 3, 3, 3, 3, 35]) (S 2 1 (E [3, 3, 3, 7, 3, 35]) (E [3, 3, 3, 3, 3, 3, 3, 3, 35]))) (S 0 1 (E [3, 3, 3, 3, 3, 35]) (S 1 1 (E [3, 3, 3, 7, 3, 37]) (E [3, 3, 3, 3, 3, 3, 3, 3, 35])))) (E [3, 3, 3, 7, 3, 35]))))))))) (S 2 332 (E [7,7,7,7,7,35]) (S 2 5 (E [7,7,7,7,7,35]) (S 1 665 (S 0 63 (E [3, 3, 1, 5, 1, 35]) (S 0 7 (E [3, 3, 1, 5, 1, 35]) (S 1 3 (E [3, 3, 1, 5, 1, 35]) (S 0 3 (E [3, 3, 3, 7, 3, 35]) (E [3, 3, 3, 7, 3, 37]))))) (S 0 63 (E [3, 3, 3, 7, 3, 35]) (S 0 7 (E [3, 3, 3, 7, 3, 35]) (S 1 3 (E [3, 3, 3, 7, 3, 35]) (S 0 3 (E [3, 3, 3, 7, 3, 35]) (S 1 1 (E [3, 3, 3, 7, 3, 35]) (E [3, 3, 3, 3, 3, 3, 3, 3, 35]))))))))))))
private theorem ok_63_7_1 : checkEntry [1, 4, 24] 7 1 c_63_7_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_2 : I2Cert := (E [7,7,35])
private theorem ok_63_7_2 : checkEntry [1, 4, 24] 7 2 c_63_7_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_3 : I2Cert := (S 2 168143 (L 35) (S 0 66263137 (S 1 264706145 (S 0 6442 (E [7,7,35]) (E [7,7,7,7,7,35])) (S 1 127 (E [3, 7, 7, 7, 3, 35]) (S 0 63 (E [3, 7, 3, 7, 3, 35]) (S 2 15 (E [7, 7, 7, 7, 7, 35]) (S 0 7 (E [7, 7, 7, 7, 7, 7, 7, 7, 35]) (E [3, 7, 7, 7, 3, 35])))))) (S 1 16383 (E [7, 7, 3, 7, 3, 35]) (S 1 127 (E [7, 3, 7, 3, 7, 7, 3, 3, 35]) (S 0 63 (E [7, 7, 3, 7, 3, 35]) (S 2 15 (E [7, 7, 3, 7, 3, 35]) (S 0 7 (E [7, 7, 3, 7, 3, 35]) (S 1 7 (E [7, 7, 7, 7, 7, 7, 7, 7, 35]) (E [7, 7, 3, 7, 3, 35])))))))))
private theorem ok_63_7_3 : checkEntry [1, 4, 24] 7 3 c_63_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_4 : I2Cert := (E [7,7,38])
private theorem ok_63_7_4 : checkEntry [1, 4, 24] 7 4 c_63_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_5 : I2Cert := (S 2 35131774469891 (S 2 4180112 (L 39) (S 1 336271 (S 0 66263137 (E [7,7,37]) (E [7,7,7,7,7,39])) (S 0 66263137 (E [7,7,7,7,7,37]) (E [7,7,7,7,7,7,7,7,39])))) (S 1 336271 (S 0 66263137 (S 2 6406387 (E [7,7,37]) (E [7,7,7,7,7,39])) (E [7,7,7,7,7,37])) (S 0 66263137 (S 2 6406387 (S 0 6442 (S 0 56 (S 0 4 (E [7,7,39]) (E [7,7,7,7,7,39])) (E [7,7,7,7,7,39])) (S 2 665 (S 1 665 (E [7,7,7,7,7,39]) (E [7,7,7,7,7,7,7,7,39])) (E [7,7,7,7,7,7,7,7,39]))) (E [7,7,7,7,7,39])) (S 2 6406387 (S 2 665 (S 1 665 (E [7,7,7,7,7,37]) (E [7,7,7,7,7,7,7,7,39])) (E [7,7,7,7,7,7,7,7,39])) (E [7,7,7,7,7,7,7,7,39])))))
private theorem ok_63_7_5 : checkEntry [1, 4, 24] 7 5 c_63_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_6 : I2Cert := (S 2 35131774469891 (S 2 4180112 (L 39) (S 0 336271 (E [7,7,38]) (E [7,7,7,7,7,39]))) (S 0 336271 (E [7,7,38]) (S 1 264706145 (S 2 6406387 (S 1 13130 (E [7,7,39]) (E [7,7,7,7,7,39])) (E [7,7,7,7,7,39])) (E [7,7,7,7,7,39]))))
private theorem ok_63_7_6 : checkEntry [1, 4, 24] 7 6 c_63_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_7 : I2Cert := (S 2 35131774469891 (S 2 4180112 (E [103,103,103]) (S 0 66263137 (S 1 264706145 (S 0 6442 (S 1 13130 (E [103,103,135]) (E [103,103,103,103,103,135])) (S 1 13130 (E [103,103,103,103,103,135]) (E [103,103,103,103,103,103,103,103,135]))) (S 0 6442 (E [103,103,103,103,103,135]) (E [103,103,103,103,103,103,103,103,135]))) (S 1 264706145 (S 1 13130 (E [103,103,103,103,103,135]) (E [103,103,103,103,103,103,103,103,135])) (E [103,103,103,103,103,103,103,103,135])))) (S 0 66263137 (S 1 264706145 (S 2 6406387 (S 0 6442 (S 1 13130 (E [103,103,135]) (E [103,103,103,103,103,135])) (S 1 13130 (E [103,103,103,103,103,135]) (E [103,103,103,103,103,103,103,103,135]))) (E [103,103,103,103,103,135])) (S 2 6406387 (S 0 6442 (E [103,103,103,103,103,135]) (E [103,103,103,103,103,103,103,103,135])) (E [103,103,103,103,103,103,103,103,135]))) (S 1 264706145 (S 2 6406387 (S 1 13130 (E [103,103,103,103,103,135]) (E [103,103,103,103,103,103,103,103,135])) (E [103,103,103,103,103,103,103,103,135])) (S 2 6406387 (E [103,103,103,103,103,103,103,103,135]) (S 2 2823 (E [103,103,103,103,103,103,103,103,135]) (E [103,103,103,103,103,103,103,103,135]))))))
private theorem ok_63_7_7 : checkEntry [1, 4, 24] 7 7 c_63_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_63 : List (Nat × Nat × I2Cert) := [(0,0,c_63_0_0),(1,0,c_63_1_0),(1,1,c_63_1_1),(2,0,c_63_2_0),(2,2,c_63_2_2),(3,0,c_63_3_0),(3,1,c_63_3_1),(3,2,c_63_3_2),(3,3,c_63_3_3),(4,0,c_63_4_0),(4,4,c_63_4_4),(5,0,c_63_5_0),(5,1,c_63_5_1),(5,4,c_63_5_4),(5,5,c_63_5_5),(6,0,c_63_6_0),(6,2,c_63_6_2),(6,4,c_63_6_4),(6,6,c_63_6_6),(7,0,c_63_7_0),(7,1,c_63_7_1),(7,2,c_63_7_2),(7,3,c_63_7_3),(7,4,c_63_7_4),(7,5,c_63_7_5),(7,6,c_63_7_6),(7,7,c_63_7_7)]
theorem part_63_ok : checkPartCerts [1, 4, 24] certList_63 = true := checkPartCerts_of_all [1, 4, 24] certList_63 (by decide +kernel) (A ok_63_0_0 (A ok_63_1_0 (A ok_63_1_1 (A ok_63_2_0 (A ok_63_2_2 (A ok_63_3_0 (A ok_63_3_1 (A ok_63_3_2 (A ok_63_3_3 (A ok_63_4_0 (A ok_63_4_4 (A ok_63_5_0 (A ok_63_5_1 (A ok_63_5_4 (A ok_63_5_5 (A ok_63_6_0 (A ok_63_6_2 (A ok_63_6_4 (A ok_63_6_6 (A ok_63_7_0 (A ok_63_7_1 (A ok_63_7_2 (A ok_63_7_3 (A ok_63_7_4 (A ok_63_7_5 (A ok_63_7_6 (A ok_63_7_7 rfl)))))))))))))))))))))))))))
private def c_64_0_0 : I2Cert := (S 0 341 (L 70) (S 2 341 (L 67) (S 3 341 (L 70) (E [68, 65, 65]))))
private theorem ok_64_0_0 : checkEntry [1, 4, 8, 16] 0 0 c_64_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_1_0 : I2Cert := (S 0 336271 (S 0 275 (S 2 341 (S 1 31 (L 33) (L 35)) (S 1 31 (E [37, 33]) (E [34, 35]))) (S 2 341 (L 33) (E [37, 35]))) (S 2 341 (E [1, 33]) (S 3 341 (E [1, 33]) (E [7, 33, 33]))))
private theorem ok_64_1_0 : checkEntry [1, 4, 8, 16] 1 0 c_64_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_1_1 : I2Cert := (S 0 66263137 (S 0 6442 (S 0 56 (S 0 4 (S 1 31 (E [3, 33]) (E [3, 39])) (S 2 341 (E [3, 33]) (S 3 341 (E [15,39]) (E [15,45,39])))) (S 2 341 (E [15,41]) (S 3 341 (E [15,39]) (E [47,45,39])))) (S 2 341 (S 3 341 (L 35) (S 1 341 (E [47,41]) (E [47,43,35]))) (S 3 341 (S 1 341 (L 37) (E [47,39,39])) (S 1 341 (E [47,45,37]) (E [45,45,45,39]))))) (S 2 341 (S 3 341 (E [45,35]) (S 1 341 (E [45,41]) (E [43,43,35]))) (S 3 341 (S 1 341 (E [45,37]) (E [35, 35, 35])) (S 1 341 (E [45,45,37]) (S 0 4505 (E [45,45,43,39]) (E [15,15,15,47,15,47,15,39]))))))
private theorem ok_64_1_1 : checkEntry [1, 4, 8, 16] 1 1 c_64_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_2_0 : I2Cert := (L 34)
private theorem ok_64_2_0 : checkEntry [1, 4, 8, 16] 2 0 c_64_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_2_2 : I2Cert := (E [34, 34])
private theorem ok_64_2_2 : checkEntry [1, 4, 8, 16] 2 2 c_64_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_3_0 : I2Cert := (L 35)
private theorem ok_64_3_0 : checkEntry [1, 4, 8, 16] 3 0 c_64_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_3_1 : I2Cert := (S 1 336271 (S 0 66263137 (E [47,35]) (E [47,15,43,39])) (E [43,43,39]))
private theorem ok_64_3_1 : checkEntry [1, 4, 8, 16] 3 1 c_64_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_3_2 : I2Cert := (L 3)
private theorem ok_64_3_2 : checkEntry [1, 4, 8, 16] 3 2 c_64_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_3_3 : I2Cert := (E [43,43,35])
private theorem ok_64_3_3 : checkEntry [1, 4, 8, 16] 3 3 c_64_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_4_0 : I2Cert := (S 2 336271 (S 2 275 (S 0 341 (L 38) (E [39,39])) (S 0 341 (L 38) (E [39,39]))) (E [15,39]))
private theorem ok_64_4_0 : checkEntry [1, 4, 8, 16] 4 0 c_64_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_4_4 : I2Cert := (S 2 264706145 (S 2 14666 (S 2 104 (E [15,44]) (S 0 341 (L 38) (S 3 341 (L 38) (E [46,15,45])))) (S 0 341 (L 38) (S 3 341 (L 38) (E [46,47,39])))) (S 0 341 (E [14,38]) (S 3 341 (E [46,38]) (E [46,46,39]))))
private theorem ok_64_4_4 : checkEntry [1, 4, 8, 16] 4 4 c_64_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_5_0 : I2Cert := (S 0 336271 (E [39,39]) (S 2 336271 (E [15,39]) (E [47,47,45])))
private theorem ok_64_5_0 : checkEntry [1, 4, 8, 16] 5 0 c_64_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_5_1 : I2Cert := (S 2 336271 (S 0 66263137 (S 0 6442 (S 2 275 (S 0 56 (S 0 4 (E [15,39]) (S 3 341 (E [15,39]) (E [15,45,39]))) (S 3 341 (L 37) (E [15,45,45]))) (S 0 56 (S 0 4 (E [15,39]) (S 3 341 (E [15,39]) (E [15,45,39]))) (S 3 341 (L 37) (E [7, 37, 37])))) (S 2 275 (S 3 341 (E [47,37]) (S 1 31 (E [13, 45, 37]) (S 0 7 (E [7, 7, 37]) (E [5, 5, 3, 7, 7, 37])))) (S 3 341 (E [47,37]) (S 1 341 (E [13, 37, 37]) (E [45,45,45,39]))))) (S 2 275 (S 3 341 (E [47,15,7,39]) (E [47,15,13,45,39,39])) (S 3 341 (E [47,15,7,39]) (E [47,15,13,45,39,39])))) (S 0 66263137 (S 0 6442 (E [47,45,39]) (E [47,15,15,47,39,39])) (E [45,15,15,47,39,39])))
private theorem ok_64_5_1 : checkEntry [1, 4, 8, 16] 5 1 c_64_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_5_4 : I2Cert := (S 0 336271 (S 2 264706145 (S 2 14666 (S 0 275 (S 2 104 (E [15,39]) (S 3 341 (L 37) (E [46,15,45]))) (S 2 104 (E [15,39]) (S 3 341 (L 37) (E [45,15,45])))) (S 0 275 (S 3 341 (L 37) (E [46,47,39])) (S 3 341 (L 37) (E [45,47,39])))) (S 0 275 (S 3 341 (E [15,15,7,45]) (E [46,47,15,47,45,45])) (S 3 341 (E [15,47,39,45]) (E [45,47,15,47,45,45])))) (E [45,45,39]))
private theorem ok_64_5_4 : checkEntry [1, 4, 8, 16] 5 4 c_64_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_5_5 : I2Cert := (S 0 66263137 (S 2 264706145 (S 0 6442 (S 2 14666 (E [45,45,39]) (S 0 56 (S 0 4 (E [47,15,39]) (E [7, 5, 5, 37, 37, 37])) (E [47,15,15,15,45,39]))) (S 2 14666 (S 2 104 (E [47,45,39]) (E [47,15,15,47,39,39])) (S 3 341 (E [45,15,15,45,39,39]) (S 1 341 (E [13, 5, 5, 13, 37, 37]) (E [45,15,45,45,15,45,39,39]))))) (S 0 6442 (E [45,15,15,45,39,39]) (S 3 341 (E [45,15,15,45,39,39]) (S 1 341 (E [13,15,15,45,37,37]) (S 2 12691 (E [45,15,45,45,15,45,39,39]) (E [15,45,15,45,47,15,15,39])))))) (S 2 264706145 (S 2 14666 (S 0 63 (E [7, 5, 5, 7, 37, 37]) (E [39, 5, 5, 37, 39, 39])) (S 3 341 (E [45,15,15,45,39,39]) (S 1 341 (E [45,15,15,13,37,37]) (E [45,15,45,45,15,45,39,39])))) (S 3 341 (E [39,15,15,45,39,39]) (S 1 341 (E [45,15,15,45,37,37]) (S 0 4505 (E [45,15,45,45,15,45,39,39]) (E [47,15,15,45,15,45,15,39]))))))
private theorem ok_64_5_5 : checkEntry [1, 4, 8, 16] 5 5 c_64_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_6_0 : I2Cert := (L 38)
private theorem ok_64_6_0 : checkEntry [1, 4, 8, 16] 6 0 c_64_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_6_2 : I2Cert := (L 6)
private theorem ok_64_6_2 : checkEntry [1, 4, 8, 16] 6 2 c_64_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_6_4 : I2Cert := (E [14,6])
private theorem ok_64_6_4 : checkEntry [1, 4, 8, 16] 6 4 c_64_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_6_6 : I2Cert := (E [46,46,38])
private theorem ok_64_6_6 : checkEntry [1, 4, 8, 16] 6 6 c_64_6_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_0 : I2Cert := (E [39,39,39])
private theorem ok_64_7_0 : checkEntry [1, 4, 8, 16] 7 0 c_64_7_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_1 : I2Cert := (E [7,7,7])
private theorem ok_64_7_1 : checkEntry [1, 4, 8, 16] 7 1 c_64_7_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_2 : I2Cert := (E [7,7,7])
private theorem ok_64_7_2 : checkEntry [1, 4, 8, 16] 7 2 c_64_7_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_3 : I2Cert := (S 2 336271 (S 0 66263137 (E [43,43,39]) (E [47,47,15,43,39,39])) (S 0 66263137 (E [39,39,39,39]) (E [47,47,47,39,47,39,39,39])))
private theorem ok_64_7_3 : checkEntry [1, 4, 8, 16] 7 3 c_64_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_4 : I2Cert := (E [7,7,7])
private theorem ok_64_7_4 : checkEntry [1, 4, 8, 16] 7 4 c_64_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_5 : I2Cert := (S 1 336271 (S 0 66263137 (S 2 264706145 (S 0 6442 (E [45,47,39]) (S 1 275 (E [45,45,39]) (S 2 14666 (E [45,45,39]) (E [47,15,15,47,39,39])))) (E [45,15,47,47,39,39])) (E [47,47,15,39,39,39])) (S 0 66263137 (S 2 264706145 (S 0 6442 (E [39,39,39,39]) (E [39,47,47,39,39,47,39,39])) (E [39,15,39,15,47,47,39,39])) (E [39,47,15,39,15,39,39,39])))
private theorem ok_64_7_5 : checkEntry [1, 4, 8, 16] 7 5 c_64_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_6 : I2Cert := (S 0 336271 (S 1 16383 (E [38, 38, 38]) (E [38, 38, 39])) (S 2 264706145 (E [39,39,39,39]) (E [39,15,46,15,47,47,39,39])))
private theorem ok_64_7_6 : checkEntry [1, 4, 8, 16] 7 6 c_64_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_7 : I2Cert := (S 0 66263137 (S 2 264706145 (S 1 264706145 (S 0 6442 (E [39,39,39,39]) (S 2 14666 (E [39,39,39,39]) (E [39,47,39,39,47,39,39,39]))) (E [47,39,39,47,47,39,39,39])) (E [39,47,39,47,47,39,39,39])) (S 2 264706145 (E [39,47,47,39,47,39,39,39]) (E [39,47,47,47,39,47,47,47,39,39,39,39])))
private theorem ok_64_7_7 : checkEntry [1, 4, 8, 16] 7 7 c_64_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_8_0 : I2Cert := (S 3 2690591 (S 3 1063 (S 0 341 (L 40) (S 1 31 (E [34, 43]) (E [40, 33]))) (S 0 341 (L 44) (S 2 341 (L 42) (E [47,47,46])))) (E [46,47]))
private theorem ok_64_8_0 : checkEntry [1, 4, 8, 16] 8 0 c_64_8_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_8_8 : I2Cert := (E [46,47])
private theorem ok_64_8_8 : checkEntry [1, 4, 8, 16] 8 8 c_64_8_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_9_0 : I2Cert := (S 3 2690591 (S 0 336271 (S 3 1063 (S 0 275 (E [46,45]) (S 1 31 (E [41, 41]) (E [11, 9, 35]))) (S 0 275 (E [46,45]) (S 2 341 (L 41) (E [47,47,45])))) (S 3 1063 (S 2 341 (L 41) (E [9, 9, 37])) (S 2 341 (L 41) (E [9, 9, 41])))) (E [45,47]))
private theorem ok_64_9_0 : checkEntry [1, 4, 8, 16] 9 0 c_64_9_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_9_1 : I2Cert := (S 3 2690591 (S 0 66263137 (S 3 1063 (S 0 6442 (S 0 56 (S 0 4 (E [15,45]) (S 2 341 (E [15,41]) (E [15,45,45]))) (S 2 341 (E [3, 33]) (E [15,13,45]))) (S 2 341 (S 1 341 (L 41) (E [15,45,43])) (S 1 341 (E [15,13,45]) (E [15,47,47,45])))) (S 0 6442 (S 0 56 (S 0 4 (E [15,45]) (S 2 341 (E [15,41]) (E [15,45,45]))) (S 2 341 (E [15,43]) (E [15,13,45]))) (S 2 341 (S 1 341 (L 41) (E [15,45,43])) (S 1 341 (E [15,13,45]) (E [15,47,47,45]))))) (S 3 1063 (S 2 341 (E [15,15,45,41]) (E [15,15,45,45,15,45])) (S 2 341 (E [15,15,45,41]) (E [15,15,45,45,15,45])))) (S 0 66263137 (S 0 63 (E [9, 9, 9, 9, 7, 11]) (S 3 31 (E [11, 43, 43]) (E [11, 43, 43]))) (E [15,15,45,45,15,45])))
private theorem ok_64_9_1 : checkEntry [1, 4, 8, 16] 9 1 c_64_9_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_9_8 : I2Cert := (S 3 4194303 (E [41, 11]) (S 3 2047 (S 0 511 (E [41, 11]) (E [43, 11])) (E [41, 9])))
private theorem ok_64_9_8 : checkEntry [1, 4, 8, 16] 9 8 c_64_9_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_9_9 : I2Cert := (S 3 17591767073024 (S 0 66263137 (S 3 4190224 (S 0 6442 (E [15,45,15]) (S 3 1864 (E [15,45,15]) (E [15,15,45,45,15,15]))) (S 0 6442 (E [15,45,15]) (E [11, 9, 41, 41, 9, 15]))) (E [15,15,45,45,15,15])) (S 0 66263137 (S 0 6442 (E [11, 9, 11, 41, 9, 41]) (S 2 341 (E [9, 9, 9, 9, 9, 41]) (S 1 341 (E [9, 9, 9, 9, 9, 41]) (S 3 1622983 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,47]))))) (S 2 341 (E [15,15,45,45,15,43]) (S 1 341 (E [15,15,13,13,15,45]) (S 3 1622983 (S 0 63 (E [9, 9, 9, 9, 9, 9, 9, 43]) (E [11, 9, 9, 9, 9, 9, 9, 43])) (E [15,15,15,15,15,15,15,45]))))))
private theorem ok_64_9_9 : checkEntry [1, 4, 8, 16] 9 9 c_64_9_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_10_0 : I2Cert := (E [46,42])
private theorem ok_64_10_0 : checkEntry [1, 4, 8, 16] 10 0 c_64_10_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_10_2 : I2Cert := (S 1 16383 (E [10, 10]) (S 3 2047 (E [10, 10]) (S 1 127 (E [10, 10]) (E [10, 42]))))
private theorem ok_64_10_2 : checkEntry [1, 4, 8, 16] 10 2 c_64_10_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_10_8 : I2Cert := (E [14,15])
private theorem ok_64_10_8 : checkEntry [1, 4, 8, 16] 10 8 c_64_10_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_10_10 : I2Cert := (E [47,46,46])
private theorem ok_64_10_10 : checkEntry [1, 4, 8, 16] 10 10 c_64_10_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_0 : I2Cert := (E [43,43,43])
private theorem ok_64_11_0 : checkEntry [1, 4, 8, 16] 11 0 c_64_11_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_1 : I2Cert := (S 3 2690591 (E [15,11,11]) (E [15,11,11]))
private theorem ok_64_11_1 : checkEntry [1, 4, 8, 16] 11 1 c_64_11_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_2 : I2Cert := (E [15,11,11])
private theorem ok_64_11_2 : checkEntry [1, 4, 8, 16] 11 2 c_64_11_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_3 : I2Cert := (S 3 2690591 (S 0 66263137 (S 1 264706145 (E [47,47,43]) (E [15,47,47,15,47,43])) (E [47,15,15,47,47,43])) (S 0 66263137 (S 1 264706145 (E [47,47,43,43]) (E [15,47,47,15,47,47,15,43])) (E [47,47,15,47,47,47,15,43])))
private theorem ok_64_11_3 : checkEntry [1, 4, 8, 16] 11 3 c_64_11_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_8 : I2Cert := (E [11,11,11])
private theorem ok_64_11_8 : checkEntry [1, 4, 8, 16] 11 8 c_64_11_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_9 : I2Cert := (S 3 4194303 (E [11, 11, 11]) (E [11, 11, 11]))
private theorem ok_64_11_9 : checkEntry [1, 4, 8, 16] 11 9 c_64_11_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_10 : I2Cert := (E [15,11,11])
private theorem ok_64_11_10 : checkEntry [1, 4, 8, 16] 11 10 c_64_11_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_11 : I2Cert := (S 3 17591767073024 (E [43,43,43,43]) (E [47,15,47,15,43,47,47,43]))
private theorem ok_64_11_11 : checkEntry [1, 4, 8, 16] 11 11 c_64_11_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_12_0 : I2Cert := (S 3 2047 (E [44, 44]) (S 2 511 (E [44, 44]) (S 3 31 (E [44, 13]) (E [44, 44]))))
private theorem ok_64_12_0 : checkEntry [1, 4, 8, 16] 12 0 c_64_12_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_12_4 : I2Cert := (S 3 2690591 (S 2 264706145 (S 3 1063 (S 2 14666 (S 0 31 (E [5, 44]) (E [12, 6, 37])) (S 0 341 (E [15,44]) (E [14,15,45]))) (S 2 14666 (S 0 31 (E [12, 44]) (E [12, 12, 44])) (S 0 341 (E [12, 44]) (E [14,15,45])))) (S 3 1063 (S 0 341 (E [15,15,14,46]) (E [14,14,15,15,15,45])) (S 2 127 (E [7, 5, 12, 44]) (S 0 31 (E [6, 5, 12, 44]) (E [5, 12, 7, 6, 5, 44]))))) (E [46,47,46]))
private theorem ok_64_12_4 : checkEntry [1, 4, 8, 16] 12 4 c_64_12_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_12_8 : I2Cert := (E [46,47])
private theorem ok_64_12_8 : checkEntry [1, 4, 8, 16] 12 8 c_64_12_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_12_12 : I2Cert := (E [46,47,46])
private theorem ok_64_12_12 : checkEntry [1, 4, 8, 16] 12 12 c_64_12_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_0 : I2Cert := (E [13,13,45])
private theorem ok_64_13_0 : checkEntry [1, 4, 8, 16] 13 0 c_64_13_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_1 : I2Cert := (S 3 2690591 (S 2 336271 (S 0 66263137 (S 3 1063 (S 0 6442 (E [15,13,45]) (S 2 275 (S 1 341 (E [5, 13, 37]) (E [15,15,15,45])) (S 1 31 (E [13, 45, 45]) (E [13, 13, 15, 39])))) (S 0 63 (E [13, 13, 45]) (S 1 31 (E [13, 45, 45]) (E [13, 13, 45, 45])))) (E [13, 13, 13, 45, 13, 45])) (S 0 66263137 (S 3 1063 (S 0 6442 (E [15,15,45]) (E [15,15,15,15,45,45])) (S 0 6442 (E [15,15,45]) (E [15,15,15,15,45,45]))) (E [15,15,15,15,15,45]))) (S 2 336271 (S 0 66263137 (E [15,45,45]) (E [13, 13, 13, 45, 11, 45])) (S 0 66263137 (S 0 6442 (E [15,15,15,45]) (E [15,15,15,15,15,15,15,45])) (E [15,15,15,15,15,15,15,45]))))
private theorem ok_64_13_1 : checkEntry [1, 4, 8, 16] 13 1 c_64_13_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_4 : I2Cert := (S 3 2690591 (S 0 336271 (E [45,47,45]) (S 2 264706145 (E [47,15,45]) (E [15,15,15,15,15,45]))) (S 0 336271 (E [45,47,45]) (S 2 264706145 (E [47,47,15,45]) (E [15,15,15,15,15,15,15,13]))))
private theorem ok_64_13_4 : checkEntry [1, 4, 8, 16] 13 4 c_64_13_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_5 : I2Cert := (S 3 2690591 (S 0 66263137 (S 2 264706145 (S 3 1063 (S 0 6442 (S 2 14666 (E [15,15,45]) (S 0 56 (S 0 4 (E [15,15,45]) (E [15,15,15,15,45,45])) (E [15,15,15,15,45,45]))) (S 2 14666 (S 2 104 (E [15,15,45]) (E [15,15,15,15,45,45])) (S 1 341 (E [15,15,15,15,45,45]) (E [15,15,47,47,15,15,45,45])))) (S 0 6442 (S 2 14666 (E [15,15,45]) (S 0 56 (S 0 4 (E [15,15,45]) (E [15,15,15,15,45,45])) (E [15,15,15,15,45,45]))) (S 2 14666 (S 2 104 (E [15,15,45]) (E [15,15,15,15,45,45])) (S 1 341 (E [15,15,15,15,45,45]) (E [15,15,47,47,15,15,45,45]))))) (S 3 1063 (S 0 6442 (E [15,15,15,15,15,45]) (S 1 341 (E [15,15,15,15,15,45]) (E [5, 39, 13, 13, 13, 7, 5, 39]))) (S 0 6442 (E [15,15,15,15,15,45]) (S 1 341 (E [15,15,15,15,15,45]) (E [15,47,15,45,15,15,15,45]))))) (S 2 264706145 (S 3 1063 (S 2 14666 (E [15,15,15,15,15,45]) (S 1 341 (E [15,15,15,15,15,45]) (E [15,15,15,13,15,15,15,45]))) (S 2 14666 (E [15,15,15,15,15,45]) (S 1 341 (E [15,15,15,15,15,45]) (E [13, 13, 13, 13, 7, 13, 7, 45])))) (S 2 127 (E [13, 5, 7, 5, 13, 7, 13, 13, 45]) (S 0 63 (E [13, 7, 13, 5, 13, 13, 13, 13, 45]) (S 3 31 (E [13, 7, 5, 7, 13, 5, 13, 13, 45]) (E [13, 7, 13, 7, 13, 13, 13, 13, 45])))))) (S 0 66263137 (S 2 264706145 (S 0 6442 (S 2 14666 (E [47,47,47,45]) (E [47,15,47,15,15,15,15,45])) (S 2 14666 (E [15,15,47,47,47,15,15,45]) (E [15,15,15,15,15,15,15,15,15,15,15,45]))) (S 0 6442 (E [15,47,15,47,15,15,15,45]) (E [15,15,15,47,47,15,15,47,15,15,15,45]))) (S 2 264706145 (S 2 14666 (E [15,15,15,47,15,15,15,45]) (E [47,15,15,47,47,15,15,15,15,15,15,45])) (E [47,15,15,47,47,47,15,47,15,15,15,45]))))
private theorem ok_64_13_5 : checkEntry [1, 4, 8, 16] 13 5 c_64_13_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_8 : I2Cert := (E [45,45,45])
private theorem ok_64_13_8 : checkEntry [1, 4, 8, 16] 13 8 c_64_13_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_9 : I2Cert := (S 3 17591767073024 (S 2 336271 (S 0 66263137 (S 3 4190224 (S 0 63 (E [13, 45, 13]) (S 3 31 (E [13, 15, 45, 45, 13, 13]) (E [15, 45, 13]))) (S 0 6442 (E [47,45,47]) (E [15,15,45,45,15,15]))) (E [15,15,15,45,15,47])) (E [45,45,45,45])) (E [47,15,45,45,15,45]))
private theorem ok_64_13_9 : checkEntry [1, 4, 8, 16] 13 9 c_64_13_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_12 : I2Cert := (E [45,45,45])
private theorem ok_64_13_12 : checkEntry [1, 4, 8, 16] 13 12 c_64_13_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_13 : I2Cert := (S 3 17591767073024 (S 0 66263137 (S 2 264706145 (S 3 4190224 (E [45,45,45,47]) (S 0 6442 (E [45,45,47,45]) (E [47,15,45,45,47,47,15,45]))) (E [15,45,47,45,47,15,15,45])) (S 2 16383 (E [13, 13, 13, 45, 13, 45, 13, 45]) (E [45, 15, 13, 45, 13, 45, 13, 45]))) (S 0 66263137 (E [45,15,45,47,45,15,15,45]) (S 2 264706145 (E [15,15,15,47,15,47,15,15,15,15,15,45]) (S 1 341 (E [47,15,15,47,47,47,15,15,15,15,15,45]) (S 3 1622983 (E [47,15,15,47,47,47,15,47,15,15,15,45]) (E [15,15,15,15,15,15,15,15,15,15,15,45]))))))
private theorem ok_64_13_13 : checkEntry [1, 4, 8, 16] 13 13 c_64_13_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_0 : I2Cert := (E [46,46,46])
private theorem ok_64_14_0 : checkEntry [1, 4, 8, 16] 14 0 c_64_14_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_2 : I2Cert := (E [47,46,46])
private theorem ok_64_14_2 : checkEntry [1, 4, 8, 16] 14 2 c_64_14_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_4 : I2Cert := (E [14,15,14])
private theorem ok_64_14_4 : checkEntry [1, 4, 8, 16] 14 4 c_64_14_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_6 : I2Cert := (S 3 2690591 (S 2 264706145 (S 1 264706145 (E [47,47,46]) (E [47,15,15,47,47,46])) (E [15,47,47,15,47,46])) (S 2 264706145 (S 1 264706145 (E [46,47,47,46]) (E [47,47,47,15,15,47,15,46])) (E [47,47,15,47,47,15,15,46])))
private theorem ok_64_14_6 : checkEntry [1, 4, 8, 16] 14 6 c_64_14_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_8 : I2Cert := (E [46, 46, 46])
private theorem ok_64_14_8 : checkEntry [1, 4, 8, 16] 14 8 c_64_14_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_10 : I2Cert := (E [15,14,14])
private theorem ok_64_14_10 : checkEntry [1, 4, 8, 16] 14 10 c_64_14_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_12 : I2Cert := (E [46,46,46])
private theorem ok_64_14_12 : checkEntry [1, 4, 8, 16] 14 12 c_64_14_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_14 : I2Cert := (S 3 17591767073024 (E [46,46,46,46]) (E [46,47,46,15,46,15,15,46]))
private theorem ok_64_14_14 : checkEntry [1, 4, 8, 16] 14 14 c_64_14_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_0 : I2Cert := (S 3 2690591 (E [111,111,111,143]) (E [143,143,143,143]))
private theorem ok_64_15_0 : checkEntry [1, 4, 8, 16] 15 0 c_64_15_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_64_15_1 := fastProfs (nonaffMask [1, 4, 8, 16]) (slotsMaskOf [1, 4, 8, 16] 15) (slotsMaskOf [1, 4, 8, 16] 1)
private def cur_64_15_1_0 := partCur [1, 4, 8, 16] 15 1
private def cur_64_15_1_2 := splitIn cur_64_15_1_0 3 2690591
private def sub_64_15_1_3 : I2Cert := (S 2 336271 (S 1 336271 (E [47,47,47,45]) (S 0 66263137 (E [47,47,47,43]) (E [15,15,15,15,15,15,15,47]))) (S 1 336271 (S 0 66263137 (E [47,47,47,45]) (E [15,15,15,15,15,15,15,47])) (S 0 66263137 (S 0 63 (E [39, 39, 39, 39]) (S 3 31 (E [39, 39, 39, 39]) (S 1 31 (E [15, 39, 39, 39]) (E [15, 39, 39, 39])))) (E [15,15,15,47,15,47,15,39]))))
private theorem ok_sub_64_15_1_3 : checkI2Cert booksS2 bp_64_15_1 [1, 4, 8, 16] cur_64_15_1_2 sub_64_15_1_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_1_5 := splitOut cur_64_15_1_0 3 2690591
private def cur_64_15_1_6 := splitIn cur_64_15_1_5 2 336271
private def sub_64_15_1_7 : I2Cert := (S 1 336271 (S 0 66263137 (E [47,47,47,45]) (E [15,15,15,15,15,15,15,47])) (S 0 66263137 (S 0 6442 (E [47,47,47,43]) (E [15,15,15,47,15,47,15,47])) (E [15,15,15,47,15,47,15,43])))
private theorem ok_sub_64_15_1_7 : checkI2Cert booksS2 bp_64_15_1 [1, 4, 8, 16] cur_64_15_1_6 sub_64_15_1_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_1_9 := splitOut cur_64_15_1_5 2 336271
private def cur_64_15_1_10 := splitIn cur_64_15_1_9 1 336271
private def sub_64_15_1_11 : I2Cert := (S 0 66263137 (S 0 6442 (E [47,47,47,45]) (E [15,15,15,47,15,47,15,47])) (E [15,15,15,47,15,47,15,45]))
private theorem ok_sub_64_15_1_11 : checkI2Cert booksS2 bp_64_15_1 [1, 4, 8, 16] cur_64_15_1_10 sub_64_15_1_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_1_13 := splitOut cur_64_15_1_9 1 336271
private def cur_64_15_1_14 := splitIn cur_64_15_1_13 0 66263137
private def sub_64_15_1_15 : I2Cert := (S 0 6442 (S 0 56 (S 3 1329 (S 0 4 (E [15,15,15,47]) (E [15,15,15,15,15,15,15,47])) (S 0 4 (E [15,15,15,47]) (E [15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,47])) (S 3 1329 (E [15,15,15,47,15,47,15,47]) (S 3 11 (E [15,15,15,47,15,47,15,47]) (S 2 665 (E [15,15,15,15,15,15,15,43]) (S 1 665 (E [13, 15, 7, 15, 7, 15, 7, 45]) (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (S 2 17 (E [15,15,15,47,15,47,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47]))))))))
private theorem ok_sub_64_15_1_15 : checkI2Cert booksS2 bp_64_15_1 [1, 4, 8, 16] cur_64_15_1_14 sub_64_15_1_15 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_1_17 := splitOut cur_64_15_1_13 0 66263137
private def sub_64_15_1_18 : I2Cert := (S 3 1329 (S 2 665 (E [15,15,15,47,15,47,15,43]) (S 1 665 (E [15,15,15,47,15,47,15,47]) (S 0 4505 (S 2 17 (E [15,15,15,47,15,47,15,47]) (S 1 17 (E [15,15,15,15,15,15,15,47]) (S 0 7 (E [7, 15, 7, 15, 7, 15, 7, 39]) (S 3 3 (E [7, 15, 7, 15, 7, 15, 7, 39]) (E [7, 15, 7, 15, 7, 15, 7, 47]))))) (E [15,15,15,15,15,15,15,47])))) (S 3 11 (S 2 665 (E [15, 15, 7, 39, 7, 39, 7, 43]) (S 1 665 (E [15,15,15,15,15,15,15,47]) (S 0 4505 (S 2 17 (E [15, 15, 7, 39, 7, 39, 7, 47]) (S 1 17 (E [15,15,15,15,15,15,15,47]) (S 1 2 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,47,47])))) (E [15,15,15,15,15,15,15,47])))) (S 2 665 (E [15,15,15,47,15,47,15,43]) (S 1 665 (E [15,15,15,47,15,47,15,45]) (S 0 4505 (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (S 2 17 (S 1 17 (E [15,15,15,47,15,47,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (S 2 17 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47]))))))))
private theorem ok_sub_64_15_1_18 : checkI2Cert booksS2 bp_64_15_1 [1, 4, 8, 16] cur_64_15_1_17 sub_64_15_1_18 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_64_15_1 : I2Cert := (S 3 2690591 sub_64_15_1_3 (S 2 336271 sub_64_15_1_7 (S 1 336271 sub_64_15_1_11 (S 0 66263137 sub_64_15_1_15 sub_64_15_1_18))))
private theorem ok_64_15_1 : checkEntry [1, 4, 8, 16] 15 1 c_64_15_1 = true := (checkI2Cert_S ok_sub_64_15_1_3 (checkI2Cert_S ok_sub_64_15_1_7 (checkI2Cert_S ok_sub_64_15_1_11 (checkI2Cert_S ok_sub_64_15_1_15 ok_sub_64_15_1_18))))
private def c_64_15_2 : I2Cert := (S 3 2690591 (E [47,47,47,39]) (S 0 336271 (E [47,47,47,46]) (S 2 336271 (E [47,47,47,43]) (S 1 264706145 (S 1 13130 (E [47,47,47,47]) (E [15,47,15,15,15,47,15,47])) (E [15,47,15,15,15,47,15,47])))))
private theorem ok_64_15_2 : checkEntry [1, 4, 8, 16] 15 2 c_64_15_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_3 : I2Cert := (S 3 2690591 (E [39,39,39,39]) (S 2 336271 (S 0 66263137 (S 1 264706145 (S 0 6442 (E [47,47,47,43]) (E [47,15,47,47,47,47,15,43])) (E [15,47,15,15,15,47,15,43])) (E [47,47,15,47,15,47,15,43])) (S 0 66263137 (S 1 264706145 (S 0 6442 (S 1 13130 (E [47,47,47,47]) (E [15,47,15,15,15,47,15,47])) (S 1 13130 (E [15,15,15,47,15,47,15,47]) (E [15,15,15,15,15,15,15,15,47,15,15,47]))) (S 0 6442 (E [15,47,15,15,15,47,15,43]) (E [15,15,15,15,47,15,15,15,47,15,15,47]))) (S 1 264706145 (S 1 13130 (E [15,15,15,47,15,47,15,47]) (E [47,15,15,15,15,15,15,15,47,15,15,47])) (E [47,15,15,15,47,15,15,15,47,15,15,43])))))
private theorem ok_64_15_3 : checkEntry [1, 4, 8, 16] 15 3 c_64_15_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_4 : I2Cert := (S 3 2690591 (E [47,47,47,39]) (S 0 336271 (S 1 336271 (E [47,47,47,46]) (S 2 264706145 (E [47,47,47,46]) (E [15,15,15,15,15,15,15,46]))) (S 1 336271 (S 2 264706145 (E [47,47,47,45]) (E [15,15,15,15,15,15,15,45])) (S 2 264706145 (S 2 14666 (S 3 1329 (E [47,47,15,39]) (S 2 104 (E [15,15,15,47]) (E [15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,47])) (S 3 1329 (E [15,47,15,47,15,15,15,39]) (S 3 11 (E [15,15,15,15,15,15,15,47]) (S 0 651 (E [15,47,15,47,15,15,15,46]) (S 1 665 (E [15,15,15,15,15,15,15,47]) (S 2 12691 (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (S 1 17 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,46]))))))))))
private theorem ok_64_15_4 : checkEntry [1, 4, 8, 16] 15 4 c_64_15_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_64_15_5 := fastProfs (nonaffMask [1, 4, 8, 16]) (slotsMaskOf [1, 4, 8, 16] 15) (slotsMaskOf [1, 4, 8, 16] 5)
private def cur_64_15_5_0 := partCur [1, 4, 8, 16] 15 5
private def cur_64_15_5_2 := splitIn cur_64_15_5_0 3 2690591
private def sub_64_15_5_3 : I2Cert := (S 1 336271 (S 0 66263137 (S 2 264706145 (S 3 1063 (E [47,45,47,39]) (S 0 6442 (E [47,47,47,45]) (S 1 275 (S 2 14666 (E [47,47,47,45]) (E [47,15,47,47,15,15,45,45])) (S 2 14666 (S 2 104 (E [15, 39, 39, 39]) (E [15,15,47,47,15,15,45,47])) (E [47,15,47,47,15,47,45,45]))))) (S 3 1063 (E [15,47,15,47,15,15,15,45]) (E [15,47,15,47,15,15,15,45]))) (S 2 264706145 (E [15,15,15,47,15,47,15,45]) (E [15,15,15,15,15,47,15,15,15,15,15,45]))) (S 0 66263137 (S 2 264706145 (S 3 1063 (E [47,39,47,39]) (S 0 6442 (E [47,47,47,39]) (S 2 14666 (E [47,15,15,47,47,47,39,39]) (E [15,15,15,15,15,15,15,15,15,45,47,45])))) (S 3 1063 (E [15,47,15,47,15,15,15,39]) (S 0 6442 (E [15,47,15,47,15,15,15,39]) (E [15,15,15,15,15,47,15,15,15,15,39,39])))) (S 2 264706145 (E [15,15,15,47,15,47,15,39]) (E [15,15,15,15,15,47,15,15,15,15,15,39]))))
private theorem ok_sub_64_15_5_3 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_2 sub_64_15_5_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_5 := splitOut cur_64_15_5_0 3 2690591
private def cur_64_15_5_6 := splitIn cur_64_15_5_5 1 336271
private def sub_64_15_5_7 : I2Cert := (S 0 66263137 (S 2 264706145 (S 0 6442 (S 1 275 (E [47,47,47,45]) (S 2 14666 (E [47,47,47,45]) (E [47,47,47,47,15,15,15,45]))) (S 1 275 (E [47,15,47,47,47,47,15,45]) (S 2 14666 (E [47,15,47,47,47,47,15,45]) (E [15,15,15,47,47,15,15,15,15,15,15,45])))) (S 0 6442 (E [15,47,15,47,15,15,15,45]) (E [15,15,15,47,15,47,15,15,15,15,15,45]))) (S 2 264706145 (S 1 275 (E [15,15,15,47,15,47,15,45]) (S 2 14666 (E [15,15,15,47,15,47,15,45]) (E [15,15,15,15,47,47,15,15,15,15,15,45]))) (E [15,15,15,15,15,47,15,15,15,15,15,45])))
private theorem ok_sub_64_15_5_7 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_6 sub_64_15_5_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_9 := splitOut cur_64_15_5_5 1 336271
private def cur_64_15_5_10 := splitIn cur_64_15_5_9 0 66263137
private def cur_64_15_5_11 := splitIn cur_64_15_5_10 2 264706145
private def sub_64_15_5_12 : I2Cert := (S 0 6442 (S 2 14666 (S 0 56 (S 3 1329 (S 2 104 (E [15,15,15,47]) (E [15,15,15,15,15,15,15,47])) (S 2 104 (E [15,15,15,47]) (E [15,15,47,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,47])) (S 0 56 (S 3 1329 (S 0 4 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (S 0 4 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (S 2 14666 (S 3 1329 (S 2 104 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (S 2 104 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (S 3 1329 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 3 11 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 1 665 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 17 (S 2 41 (S 0 37 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))))))))
private theorem ok_sub_64_15_5_12 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_11 sub_64_15_5_12 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_14 := splitOut cur_64_15_5_10 2 264706145
private def cur_64_15_5_15 := splitIn cur_64_15_5_14 0 6442
private def sub_64_15_5_16 : I2Cert := (S 0 56 (S 3 1329 (S 0 4 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (S 0 4 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,15,15,15,15,47]))
private theorem ok_sub_64_15_5_16 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_15 sub_64_15_5_16 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_18 := splitOut cur_64_15_5_14 0 6442
private def cur_64_15_5_19 := splitIn cur_64_15_5_18 3 1329
private def sub_64_15_5_20 : I2Cert := (S 1 665 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (S 2 12691 (S 1 17 (S 3 24 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,47])) (S 3 24 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,47]))) (S 1 17 (S 3 24 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (S 3 24 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 2 98 (S 0 37 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 1 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))) (E [15,15,15,15,15,15,15,15,15,15,15,47])))))))
private theorem ok_sub_64_15_5_20 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_19 sub_64_15_5_20 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_22 := splitOut cur_64_15_5_18 3 1329
private def cur_64_15_5_23 := splitIn cur_64_15_5_22 3 11
private def sub_64_15_5_24 : I2Cert := (S 1 665 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (S 2 12691 (S 1 17 (S 0 37 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 1 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 2 97 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])))) (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 0 37 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 1 (S 2 97 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))))) (S 1 17 (E [15, 7, 15, 7, 7, 39, 7, 15, 15, 7, 7, 47]) (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 2 98 (S 0 37 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 1 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,15,15,15,15,47]))))))
private theorem ok_sub_64_15_5_24 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_23 sub_64_15_5_24 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_26 := splitOut cur_64_15_5_22 3 11
private def sub_64_15_5_27 : I2Cert := (S 1 665 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (S 2 12691 (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 17 (S 0 37 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 2 97 (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,47])) (E [15, 15, 15, 15, 15, 39, 15, 15, 15, 15, 15, 47]))) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 17 (S 2 98 (S 0 37 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))))
private theorem ok_sub_64_15_5_27 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_26 sub_64_15_5_27 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_29 := splitOut cur_64_15_5_9 0 66263137
private def cur_64_15_5_30 := splitIn cur_64_15_5_29 2 264706145
private def cur_64_15_5_31 := splitIn cur_64_15_5_30 2 14666
private def sub_64_15_5_32 : I2Cert := (S 3 1329 (S 2 104 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (S 2 104 (E [15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])))
private theorem ok_sub_64_15_5_32 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_31 sub_64_15_5_32 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_34 := splitOut cur_64_15_5_30 2 14666
private def cur_64_15_5_35 := splitIn cur_64_15_5_34 3 1329
private def sub_64_15_5_36 : I2Cert := (S 1 665 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (S 0 4505 (S 1 17 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 3 24 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,47]))) (E [15,15,15,15,15,47,15,15,15,15,15,47])))
private theorem ok_sub_64_15_5_36 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_35 sub_64_15_5_36 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_38 := splitOut cur_64_15_5_34 3 1329
private def sub_64_15_5_39 : I2Cert := (S 3 11 (S 1 665 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (S 0 4505 (S 1 17 (S 2 41 (S 3 1 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 0 13 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 2 41 (S 3 1 (S 0 13 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 0 1 (E [7, 7, 7, 7, 7, 15, 7, 7, 7, 7, 7, 39]) (E [15, 7, 15, 7, 7, 15, 7, 15, 15, 7, 7, 45])))) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,15,15,15,15,15,15,47])))) (E [15,15,15,15,15,47,15,15,15,15,15,47]))) (S 1 665 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (S 0 4505 (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 17 (S 2 41 (S 0 13 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 17 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))))))
private theorem ok_sub_64_15_5_39 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_38 sub_64_15_5_39 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_41 := splitOut cur_64_15_5_29 2 264706145
private def cur_64_15_5_42 := splitIn cur_64_15_5_41 3 1329
private def cur_64_15_5_43 := splitIn cur_64_15_5_42 1 665
private def sub_64_15_5_44 : I2Cert := (E [15,15,15,15,15,47,15,15,15,15,15,45])
private theorem ok_sub_64_15_5_44 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_43 sub_64_15_5_44 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_46 := splitOut cur_64_15_5_42 1 665
private def cur_64_15_5_47 := splitIn cur_64_15_5_46 0 4505
private def sub_64_15_5_48 : I2Cert := (S 2 12691 (S 1 17 (S 3 24 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 2 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 2 97 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])))) (S 3 24 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 2 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 2 97 (S 0 13 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 1 (E [15, 7, 15, 7, 7, 39, 7, 15, 15, 7, 7, 39]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,47,15,15,15,15,15,47])))))) (S 1 17 (S 3 24 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 2 98 (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 0 13 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 1 (E [15,15,15,15,15,47,15,15,15,15,15,39]) (E [15,15,15,15,15,15,15,15,15,15,15,47])))) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (S 3 24 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 2 98 (S 3 2 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 0 13 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 3 1 (E [15,15,15,15,15,47,15,15,15,15,15,39]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))) (E [15,15,15,15,15,15,15,15,15,15,15,47]))))))
private theorem ok_sub_64_15_5_48 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_47 sub_64_15_5_48 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_50 := splitOut cur_64_15_5_46 0 4505
private def sub_64_15_5_51 : I2Cert := (S 2 12691 (S 1 17 (S 3 24 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,47])) (S 3 24 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 0 97 (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 2 97 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])))) (E [15,15,15,15,15,15,15,15,15,15,15,47])))) (S 1 17 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 0 7 (E [15, 7, 15, 7, 7, 15, 7, 15, 15, 7, 7, 39]) (S 2 7 (E [15, 7, 15, 7, 7, 15, 7, 15, 15, 7, 7, 39]) (E [15, 7, 15, 7, 7, 15, 7, 15, 15, 7, 7, 47])))))
private theorem ok_sub_64_15_5_51 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_50 sub_64_15_5_51 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_53 := splitOut cur_64_15_5_41 3 1329
private def cur_64_15_5_54 := splitIn cur_64_15_5_53 3 11
private def cur_64_15_5_55 := splitIn cur_64_15_5_54 1 665
private def sub_64_15_5_56 : I2Cert := (E [15,15,15,15,15,47,15,15,15,15,15,45])
private theorem ok_sub_64_15_5_56 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_55 sub_64_15_5_56 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_58 := splitOut cur_64_15_5_54 1 665
private def cur_64_15_5_59 := splitIn cur_64_15_5_58 0 4505
private def sub_64_15_5_60 : I2Cert := (S 2 12691 (S 1 17 (S 3 1 (S 2 97 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,47])) (S 2 97 (S 0 13 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,47,15,15,15,15,15,45]))) (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 1 (S 2 97 (S 0 13 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,47]))) (E [15,15,15,15,15,47,15,15,15,15,15,47])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))) (S 1 17 (S 2 98 (S 3 1 (S 0 13 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (S 0 13 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 2 98 (S 3 1 (S 0 13 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 0 1 (E [7, 7, 7, 7, 7, 15, 7, 7, 7, 7, 7, 39]) (E [15, 7, 15, 7, 7, 15, 7, 15, 15, 7, 7, 39])))) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,15,15,15,15,15,15,47])))))
private theorem ok_sub_64_15_5_60 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_59 sub_64_15_5_60 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_62 := splitOut cur_64_15_5_58 0 4505
private def sub_64_15_5_63 : I2Cert := (S 2 12691 (S 1 17 (S 0 97 (S 3 1 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 2 97 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (S 0 97 (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 3 1 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,47,15,15,15,15,15,47]))) (S 1 17 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (S 0 97 (S 1 2 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 2 98 (S 3 1 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,47,15,15,15,15,15,47]))))
private theorem ok_sub_64_15_5_63 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_62 sub_64_15_5_63 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_65 := splitOut cur_64_15_5_53 3 11
private def cur_64_15_5_66 := splitIn cur_64_15_5_65 1 665
private def sub_64_15_5_67 : I2Cert := (E [15,15,15,15,15,47,15,15,15,15,15,45])
private theorem ok_sub_64_15_5_67 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_66 sub_64_15_5_67 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_69 := splitOut cur_64_15_5_65 1 665
private def cur_64_15_5_70 := splitIn cur_64_15_5_69 0 4505
private def sub_64_15_5_71 : I2Cert := (S 2 12691 (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 17 (S 2 97 (S 0 13 (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 0 1 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))) (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))) (S 0 13 (E [15,15,15,15,15,15,15,15,15,15,15,45]) (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,45])))) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 17 (S 2 98 (S 0 13 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))) (E [15,15,15,15,15,15,15,15,15,15,15,45])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))))
private theorem ok_sub_64_15_5_71 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_70 sub_64_15_5_71 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_73 := splitOut cur_64_15_5_69 0 4505
private def sub_64_15_5_74 : I2Cert := (S 2 12691 (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 17 (S 0 97 (S 2 97 (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,47,15,15,15,15,15,45])) (S 2 97 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 17 (S 0 97 (S 2 98 (S 3 2 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 1 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,47,15,15,15,15,15,45])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))))
private theorem ok_sub_64_15_5_74 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_73 sub_64_15_5_74 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_64_15_5 : I2Cert := (S 3 2690591 sub_64_15_5_3 (S 1 336271 sub_64_15_5_7 (S 0 66263137 (S 2 264706145 sub_64_15_5_12 (S 0 6442 sub_64_15_5_16 (S 3 1329 sub_64_15_5_20 (S 3 11 sub_64_15_5_24 sub_64_15_5_27)))) (S 2 264706145 (S 2 14666 sub_64_15_5_32 (S 3 1329 sub_64_15_5_36 sub_64_15_5_39)) (S 3 1329 (S 1 665 sub_64_15_5_44 (S 0 4505 sub_64_15_5_48 sub_64_15_5_51)) (S 3 11 (S 1 665 sub_64_15_5_56 (S 0 4505 sub_64_15_5_60 sub_64_15_5_63)) (S 1 665 sub_64_15_5_67 (S 0 4505 sub_64_15_5_71 sub_64_15_5_74))))))))
private theorem ok_64_15_5 : checkEntry [1, 4, 8, 16] 15 5 c_64_15_5 = true := (checkI2Cert_S ok_sub_64_15_5_3 (checkI2Cert_S ok_sub_64_15_5_7 (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_5_12 (checkI2Cert_S ok_sub_64_15_5_16 (checkI2Cert_S ok_sub_64_15_5_20 (checkI2Cert_S ok_sub_64_15_5_24 ok_sub_64_15_5_27)))) (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_5_32 (checkI2Cert_S ok_sub_64_15_5_36 ok_sub_64_15_5_39)) (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_5_44 (checkI2Cert_S ok_sub_64_15_5_48 ok_sub_64_15_5_51)) (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_5_56 (checkI2Cert_S ok_sub_64_15_5_60 ok_sub_64_15_5_63)) (checkI2Cert_S ok_sub_64_15_5_67 (checkI2Cert_S ok_sub_64_15_5_71 ok_sub_64_15_5_74))))))))
private def c_64_15_6 : I2Cert := (S 3 2690591 (E [39,46,46,39]) (S 0 336271 (S 2 264706145 (S 1 264706145 (S 2 14666 (E [47,47,47,46]) (E [47,47,47,47,47,15,15,46])) (E [15,47,15,15,15,47,15,46])) (E [15,47,15,47,15,15,15,46])) (S 2 264706145 (S 1 264706145 (S 2 14666 (S 1 13130 (E [47,47,47,47]) (E [15,47,15,15,15,47,15,47])) (S 1 13130 (E [15,47,15,47,15,15,15,47]) (E [15,15,47,15,15,15,15,15,15,15,15,47]))) (S 2 14666 (E [15,47,15,15,15,47,15,46]) (E [15,15,47,15,15,15,15,15,15,15,15,47]))) (S 1 264706145 (S 1 13130 (E [15,47,15,47,15,15,15,47]) (E [15,15,47,15,15,15,15,15,15,15,15,47])) (E [15,15,47,15,15,15,15,47,15,15,15,47])))))
private theorem ok_64_15_6 : checkEntry [1, 4, 8, 16] 15 6 c_64_15_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_64_15_7 := fastProfs (nonaffMask [1, 4, 8, 16]) (slotsMaskOf [1, 4, 8, 16] 15) (slotsMaskOf [1, 4, 8, 16] 7)
private def cur_64_15_7_0 := partCur [1, 4, 8, 16] 15 7
private def cur_64_15_7_2 := splitIn cur_64_15_7_0 3 2690591
private def sub_64_15_7_3 : I2Cert := (S 0 66263137 (S 2 264706145 (S 1 264706145 (S 1 127 (E [39, 39, 39, 39]) (E [39, 39, 39, 39])) (E [15,47,47,47,15,47,15,39])) (E [15,39,15,39,47,47,15,39])) (E [47,47,15,39,15,39,15,39]))
private theorem ok_sub_64_15_7_3 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_2 sub_64_15_7_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_5 := splitOut cur_64_15_7_0 3 2690591
private def cur_64_15_7_6 := splitIn cur_64_15_7_5 0 66263137
private def cur_64_15_7_7 := splitIn cur_64_15_7_6 2 264706145
private def sub_64_15_7_8 : I2Cert := (S 1 264706145 (S 0 6442 (S 2 14666 (S 1 13130 (S 0 56 (S 3 1329 (E [47,47,47,47]) (S 2 104 (E [15,15,47,47]) (E [15,15,47,47,47,15,15,47]))) (E [15,15,15,15,15,15,15,47])) (S 0 56 (S 3 1329 (E [15,47,15,15,15,47,15,39]) (S 2 104 (E [15,15,15,15,15,47,15,47]) (E [15,15,15,15,15,15,15,47,15,15,15,47]))) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (S 1 13130 (E [47,47,47,47,47,15,15,47]) (E [15,47,47,15,15,15,15,47,15,15,15,47]))) (S 2 14666 (S 1 13130 (E [47,15,47,47,47,47,15,47]) (S 3 1329 (E [15,47,15,15,15,15,15,47,47,15,15,47]) (E [15,47,15,15,15,15,15,47,47,15,15,47]))) (S 1 13130 (E [47,15,15,47,47,47,15,47,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])))) (S 0 6442 (S 2 14666 (S 0 56 (S 3 1329 (E [15,47,15,15,15,47,15,39]) (S 2 104 (E [15,15,15,15,15,47,15,47]) (E [15,15,15,15,15,15,15,47,15,15,15,47]))) (E [15,47,15,15,15,15,15,47,47,15,15,47])) (S 0 56 (S 3 1329 (E [15,47,47,47,15,15,15,47,15,15,15,47]) (S 0 4 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47]))) (S 2 14666 (S 3 1329 (E [15,47,15,47,15,15,15,47,47,15,15,47]) (S 2 104 (E [15,15,15,15,15,15,15,47,47,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))))
private theorem ok_sub_64_15_7_8 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_7 sub_64_15_7_8 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_10 := splitOut cur_64_15_7_6 2 264706145
private def sub_64_15_7_11 : I2Cert := (S 1 264706145 (S 0 6442 (S 1 13130 (S 0 56 (S 3 1329 (E [15,47,15,47,15,15,15,47]) (S 1 104 (E [15,15,15,47,15,15,15,47]) (E [15,15,15,47,15,15,15,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (S 0 56 (S 3 1329 (E [15,15,47,15,15,15,15,47,15,15,15,47]) (S 0 4 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,47,15,15,15,15,47]))) (E [15,15,15,15,15,15,15,15,15,15,47,15,15,15,15,47]))) (S 1 13130 (E [47,15,15,47,15,47,15,15,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))) (S 0 6442 (S 0 56 (S 3 1329 (E [15,15,47,47,15,15,15,47,15,15,15,39]) (S 0 4 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])) (S 3 1329 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 3 11 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 2 12691 (S 1 14611 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))))))
private theorem ok_sub_64_15_7_11 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_10 sub_64_15_7_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_13 := splitOut cur_64_15_7_5 0 66263137
private def cur_64_15_7_14 := splitIn cur_64_15_7_13 2 264706145
private def sub_64_15_7_15 : I2Cert := (S 1 264706145 (S 2 14666 (S 1 13130 (S 3 1329 (E [15,15,15,47,15,47,15,47]) (S 2 104 (E [15,15,15,15,15,47,15,47]) (E [15,15,15,15,47,47,15,15,15,15,15,47]))) (S 3 1329 (E [47,15,15,15,15,15,15,15,47,15,15,47]) (S 2 104 (E [15,15,15,15,15,15,15,15,47,15,15,47]) (E [47,15,15,15,15,15,15,15,15,15,47,15,15,15,15,47])))) (S 1 13130 (E [47,15,15,15,47,47,15,47,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))) (S 2 14666 (S 3 1329 (E [47,15,15,15,47,15,15,15,47,15,15,39]) (S 2 104 (E [15,15,15,15,15,15,15,15,47,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))) (S 3 1329 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 3 11 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 0 4505 (S 1 14611 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))))))
private theorem ok_sub_64_15_7_15 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_14 sub_64_15_7_15 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_17 := splitOut cur_64_15_7_13 2 264706145
private def cur_64_15_7_18 := splitIn cur_64_15_7_17 1 264706145
private def sub_64_15_7_19 : I2Cert := (S 1 13130 (E [47,15,15,15,15,47,15,47,15,15,15,47]) (S 3 1329 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 3 11 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 0 4505 (S 2 12691 (S 3 4 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 2 97 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])))))
private theorem ok_sub_64_15_7_19 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_18 sub_64_15_7_19 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_21 := splitOut cur_64_15_7_17 1 264706145
private def cur_64_15_7_22 := splitIn cur_64_15_7_21 3 1329
private def sub_64_15_7_23 : I2Cert := (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,39])
private theorem ok_sub_64_15_7_23 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_22 sub_64_15_7_23 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_25 := splitOut cur_64_15_7_21 3 1329
private def cur_64_15_7_26 := splitIn cur_64_15_7_25 3 11
private def sub_64_15_7_27 : I2Cert := (S 1 127 (E [39, 15, 15, 15, 15, 39, 15, 15, 15, 15, 39, 15, 15, 15, 15, 39]) (S 2 127 (E [39, 15, 15, 15, 15, 39, 15, 15, 15, 15, 39, 15, 15, 15, 15, 39]) (E [39, 15, 15, 15, 15, 39, 15, 15, 15, 15, 39, 15, 15, 15, 15, 47])))
private theorem ok_sub_64_15_7_27 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_26 sub_64_15_7_27 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_29 := splitOut cur_64_15_7_25 3 11
private def cur_64_15_7_30 := splitIn cur_64_15_7_29 0 4505
private def sub_64_15_7_31 : I2Cert := (S 2 12691 (S 1 14611 (S 3 4 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])) (S 3 4 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 1 84 (S 2 97 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])) (S 2 97 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))))) (S 1 14611 (S 3 4 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 1 97 (S 2 98 (S 0 13 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 3 2 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))) (S 3 4 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 2 98 (S 1 84 (S 0 13 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 3 2 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])))))
private theorem ok_sub_64_15_7_31 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_30 sub_64_15_7_31 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_33 := splitOut cur_64_15_7_29 0 4505
private def sub_64_15_7_34 : I2Cert := (S 2 12691 (S 1 14611 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (S 3 4 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]))) (S 1 14611 (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47]) (E [47,15,15,15,15,47,15,15,15,15,47,15,15,15,15,47])))
private theorem ok_sub_64_15_7_34 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_33 sub_64_15_7_34 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_64_15_7 : I2Cert := (S 3 2690591 sub_64_15_7_3 (S 0 66263137 (S 2 264706145 sub_64_15_7_8 sub_64_15_7_11) (S 2 264706145 sub_64_15_7_15 (S 1 264706145 sub_64_15_7_19 (S 3 1329 sub_64_15_7_23 (S 3 11 sub_64_15_7_27 (S 0 4505 sub_64_15_7_31 sub_64_15_7_34)))))))
private theorem ok_64_15_7 : checkEntry [1, 4, 8, 16] 15 7 c_64_15_7 = true := (checkI2Cert_S ok_sub_64_15_7_3 (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_7_8 ok_sub_64_15_7_11) (checkI2Cert_S ok_sub_64_15_7_15 (checkI2Cert_S ok_sub_64_15_7_19 (checkI2Cert_S ok_sub_64_15_7_23 (checkI2Cert_S ok_sub_64_15_7_27 (checkI2Cert_S ok_sub_64_15_7_31 ok_sub_64_15_7_34)))))))
private def c_64_15_8 : I2Cert := (E [47,47,47,47])
private theorem ok_64_15_8 : checkEntry [1, 4, 8, 16] 15 8 c_64_15_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_9 : I2Cert := (S 3 17591767073024 (S 2 336271 (S 1 336271 (E [47,47,47,47]) (S 0 8191 (E [43, 43, 43, 43]) (E [43, 43, 47, 43]))) (S 1 336271 (S 0 66263137 (E [47,47,47,47]) (E [15,15,15,47,15,47,15,47])) (S 0 66263137 (S 3 4190224 (E [47,47,47,47]) (S 0 6442 (E [47,47,47,47]) (E [15,15,15,47,15,47,15,47]))) (E [15,15,15,47,15,47,15,47])))) (S 2 336271 (E [47,15,47,47,47,47,15,43]) (E [47,15,47,15,47,15,15,47])))
private theorem ok_64_15_9 : checkEntry [1, 4, 8, 16] 15 9 c_64_15_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_10 : I2Cert := (S 3 17591767073024 (E [47,47,47,47]) (E [47,47,47,15,47,47,15,47]))
private theorem ok_64_15_10 : checkEntry [1, 4, 8, 16] 15 10 c_64_15_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_11 : I2Cert := (S 3 17591767073024 (S 2 336271 (S 0 66263137 (E [43,43,43,43]) (E [47,47,15,47,15,47,15,47])) (S 0 66263137 (S 1 264706145 (S 3 4190224 (S 0 6442 (E [47,47,47,47]) (E [47,47,47,47,47,47,47,47])) (S 0 6442 (E [47,47,47,47]) (E [47,47,47,47,47,47,47,47]))) (E [15,47,47,47,15,47,15,47])) (S 1 264706145 (E [47,47,15,47,15,47,15,47]) (E [47,15,47,15,47,47,15,15,47,15,15,47])))) (S 2 336271 (E [47,47,47,47,47,47,47,47]) (E [47,15,47,15,47,15,47,47])))
private theorem ok_64_15_11 : checkEntry [1, 4, 8, 16] 15 11 c_64_15_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_12 : I2Cert := (S 3 17591767073024 (S 0 336271 (E [47,47,47,47]) (S 1 336271 (E [47,47,47,47]) (S 2 264706145 (E [47,47,47,47]) (E [15,47,15,47,15,15,15,47])))) (S 0 336271 (E [47,47,47,47,15,15,15,47]) (E [47,15,47,15,47,15,15,47])))
private theorem ok_64_15_12 : checkEntry [1, 4, 8, 16] 15 12 c_64_15_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_64_15_13 := fastProfs (nonaffMask [1, 4, 8, 16]) (slotsMaskOf [1, 4, 8, 16] 15) (slotsMaskOf [1, 4, 8, 16] 13)
private def cur_64_15_13_0 := partCur [1, 4, 8, 16] 15 13
private def cur_64_15_13_2 := splitIn cur_64_15_13_0 3 17591767073024
private def sub_64_15_13_3 : I2Cert := (S 1 336271 (S 0 66263137 (S 2 264706145 (S 3 4190224 (S 0 6442 (E [47,47,47,47]) (S 1 275 (E [45,45,47,47]) (S 2 14666 (E [47,47,47,47]) (E [47,15,47,47,15,47,15,15])))) (S 0 6442 (E [45,45,47,45]) (E [47,15,47,47,47,47,15,47]))) (S 3 4190224 (E [15,47,15,47,15,15,15,47]) (S 0 6442 (E [15,47,15,47,15,15,15,47]) (E [15,15,15,47,15,47,15,15,15,15,15,47])))) (S 2 264706145 (E [15,15,15,45,15,47,15,45]) (E [15,15,15,15,15,47,15,15,15,15,15,47]))) (S 0 66263137 (S 2 264706145 (S 3 4190224 (S 0 6442 (S 2 14666 (E [47,47,47,15]) (E [47,47,47,15,15,47,15,15])) (S 2 14666 (E [47,15,15,47,47,47,15,15]) (E [47,15,15,15,47,15,15,15,15,15,15,15]))) (S 0 6442 (S 2 14666 (E [47,47,47,47]) (E [15,47,15,47,15,15,15,47])) (S 2 14666 (E [15,15,15,47,15,47,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,47])))) (S 3 4190224 (S 0 6442 (E [15,47,15,47,15,15,15,15]) (E [15,47,15,15,15,47,15,15,15,15,15,15])) (S 0 6442 (E [15,47,15,47,15,15,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,47])))) (S 2 264706145 (S 3 4190224 (S 2 14666 (E [15,15,15,47,15,47,15,15]) (E [15,15,15,15,47,15,15,15,47,15,15,15])) (S 2 14666 (E [15,15,15,47,15,47,15,47]) (E [15,15,15,15,15,47,15,15,15,15,15,47]))) (E [47,15,15,15,15,47,15,15,15,15,15,47]))))
private theorem ok_sub_64_15_13_3 : checkI2Cert booksS2 bp_64_15_13 [1, 4, 8, 16] cur_64_15_13_2 sub_64_15_13_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_13_5 := splitOut cur_64_15_13_0 3 17591767073024
private def sub_64_15_13_6 : I2Cert := (S 1 336271 (S 0 66263137 (E [47,15,47,47,47,15,15,45]) (S 2 264706145 (E [15,15,15,15,47,47,15,15,15,15,15,45]) (S 1 275 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (S 1 9 (E [15,15,15,15,15,47,15,15,15,15,15,45]) (S 3 1622983 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,47])))))) (S 0 66263137 (S 2 264706145 (E [47,15,47,15,47,15,15,47]) (E [47,15,15,47,15,15,15,15,15,15,15,47])) (E [15,15,15,15,47,15,15,47,15,15,15,47])))
private theorem ok_sub_64_15_13_6 : checkI2Cert booksS2 bp_64_15_13 [1, 4, 8, 16] cur_64_15_13_5 sub_64_15_13_6 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_64_15_13 : I2Cert := (S 3 17591767073024 sub_64_15_13_3 sub_64_15_13_6)
private theorem ok_64_15_13 : checkEntry [1, 4, 8, 16] 15 13 c_64_15_13 = true := (checkI2Cert_S ok_sub_64_15_13_3 ok_sub_64_15_13_6)
private def c_64_15_14 : I2Cert := (S 3 17591767073024 (S 0 336271 (E [46,46,46,46]) (S 2 264706145 (S 1 264706145 (S 3 4190224 (S 2 14666 (E [47,47,47,47]) (E [47,15,47,47,15,47,47,47])) (S 2 14666 (E [47,47,47,47]) (E [15,47,47,47,47,15,15,47]))) (E [15,47,15,15,15,47,15,47])) (E [15,47,15,47,47,47,15,47]))) (E [47,47,47,15,47,15,47,47]))
private theorem ok_64_15_14 : checkEntry [1, 4, 8, 16] 15 14 c_64_15_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_64_15_15 := fastProfs (nonaffMask [1, 4, 8, 16]) (slotsMaskOf [1, 4, 8, 16] 15) (slotsMaskOf [1, 4, 8, 16] 15)
private def cur_64_15_15_0 := partCur [1, 4, 8, 16] 15 15
private def cur_64_15_15_2 := splitIn cur_64_15_15_0 3 17591767073024
private def cur_64_15_15_3 := splitIn cur_64_15_15_2 0 66263137
private def cur_64_15_15_4 := splitIn cur_64_15_15_3 2 264706145
private def sub_64_15_15_5 : I2Cert := (S 1 264706145 (S 3 4190224 (S 0 6442 (S 2 14666 (E [143,143,143,143]) (S 1 13130 (E [143,143,143,143]) (E [111,143,111,143,111,143,111,143]))) (S 2 14666 (S 1 13130 (E [143,143,143,143]) (E [111,143,111,143,111,143,111,143])) (E [143,143,143,143,143,143,143,143]))) (S 0 6442 (S 2 14666 (S 1 13130 (E [143,143,143,143]) (E [111,143,111,111,111,143,111,143])) (E [143,143,143,143,143,143,143,143])) (S 2 14666 (E [143,143,143,143,143,143,143,143]) (E [143,143,143,143,143,143,143,143,143,143,143,143])))) (S 3 4190224 (S 0 6442 (E [111,143,143,143,111,143,111,143]) (S 2 14666 (E [111,143,143,143,111,143,111,143]) (E [111,143,143,143,143,143,111,143,143,111,143,143]))) (S 0 6442 (S 2 14666 (E [111,143,111,111,111,143,111,143]) (E [111,143,143,143,111,111,111,143,111,111,111,143])) (E [111,143,143,143,143,143,111,143,143,111,143,143]))))
private theorem ok_sub_64_15_15_5 : checkI2Cert booksS2 bp_64_15_15 [1, 4, 8, 16] cur_64_15_15_4 sub_64_15_15_5 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_15_7 := splitOut cur_64_15_15_3 2 264706145
private def sub_64_15_15_8 : I2Cert := (S 1 264706145 (S 3 4190224 (S 0 6442 (E [111,143,111,143,143,143,111,143]) (S 1 13130 (E [111,143,111,143,111,111,111,143]) (E [111,111,143,143,111,143,111,143,143,111,111,143]))) (S 0 6442 (S 1 13130 (E [111,143,111,143,111,111,111,143]) (E [111,111,143,111,111,111,111,143,111,111,111,143])) (E [143,111,143,143,111,143,143,143,143,143,111,143]))) (S 3 4190224 (E [111,111,143,143,111,143,111,143,143,111,111,143]) (S 0 6442 (E [111,111,143,143,111,111,111,143,111,111,111,143]) (E [143,143,143,143,143,143,143,143,143,143,143,143,143,143,143,143]))))
private theorem ok_sub_64_15_15_8 : checkI2Cert booksS2 bp_64_15_15 [1, 4, 8, 16] cur_64_15_15_7 sub_64_15_15_8 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_15_10 := splitOut cur_64_15_15_2 0 66263137
private def sub_64_15_15_11 : I2Cert := (S 2 264706145 (S 1 264706145 (S 3 4190224 (S 2 14666 (E [143,143,111,143,111,143,111,143]) (S 1 13130 (E [111,111,111,143,111,143,111,143]) (E [143,111,143,111,143,143,111,111,143,111,111,143]))) (S 2 14666 (S 1 13130 (E [111,111,111,143,111,143,111,143]) (E [143,111,111,111,111,111,111,111,143,111,111,143])) (E [143,143,143,111,143,143,111,143,143,111,143,143]))) (S 3 4190224 (E [143,111,143,111,143,143,111,111,143,111,111,143]) (S 2 14666 (E [143,111,111,111,143,111,111,111,143,111,111,143]) (E [143,111,111,111,111,143,111,111,111,111,143,111,111,111,111,143])))) (S 1 264706145 (S 3 4190224 (E [143,111,143,111,111,143,111,143,143,111,111,143]) (S 1 13130 (E [143,111,111,111,111,143,111,143,111,111,111,143]) (E [143,111,111,111,111,143,111,111,111,111,143,111,111,111,111,143]))) (E [143, 111, 111, 143, 111, 143, 111, 143, 111, 111, 143, 143, 111, 111, 111, 143])))
private theorem ok_sub_64_15_15_11 : checkI2Cert booksS2 bp_64_15_15 [1, 4, 8, 16] cur_64_15_15_10 sub_64_15_15_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_15_13 := splitOut cur_64_15_15_0 3 17591767073024
private def sub_64_15_15_14 : I2Cert := (S 0 66263137 (S 2 264706145 (S 1 264706145 (E [143,111,143,111,143,111,143,143]) (E [111,143,111,143,143,111,111,143,111,111,143,143])) (S 1 264706145 (E [143,111,111,143,111,111,143,143,111,143,111,143]) (S 0 6442 (E [143,111,111,111,111,143,111,111,111,111,143,111,111,111,111,143]) (S 3 1622983 (E [143,111,111,111,111,143,111,111,111,111,143,111,111,111,111,143]) (E [143,111,111,111,111,143,111,111,111,111,143,111,111,111,111,143]))))) (S 2 264706145 (S 1 264706145 (E [143,143,111,111,143,111,111,143,111,111,143,143]) (E [143,111,111,111,111,143,111,111,111,111,143,111,111,111,111,143])) (S 1 264706145 (S 1 13130 (E [143,111,111,111,111,111,111,111,111,111,143,111,111,111,111,143]) (S 3 2047 (E [143, 111, 111, 111, 111, 143, 111, 111, 111, 111, 143, 111, 111, 111, 111, 143]) (S 2 127 (E [143, 111, 111, 111, 111, 143, 111, 111, 111, 111, 143, 111, 111, 111, 111, 143]) (E [143, 111, 111, 111, 111, 143, 111, 111, 111, 111, 143, 111, 111, 111, 111, 143])))) (S 3 1622983 (E [143,111,111,111,111,143,111,111,111,111,143,111,111,111,111,143]) (E [143,111,111,111,111,143,111,111,111,111,143,111,111,111,111,143])))))
private theorem ok_sub_64_15_15_14 : checkI2Cert booksS2 bp_64_15_15 [1, 4, 8, 16] cur_64_15_15_13 sub_64_15_15_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_64_15_15 : I2Cert := (S 3 17591767073024 (S 0 66263137 (S 2 264706145 sub_64_15_15_5 sub_64_15_15_8) sub_64_15_15_11) sub_64_15_15_14)
private theorem ok_64_15_15 : checkEntry [1, 4, 8, 16] 15 15 c_64_15_15 = true := (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_15_5 ok_sub_64_15_15_8) ok_sub_64_15_15_11) ok_sub_64_15_15_14)
def certList_64 : List (Nat × Nat × I2Cert) := [(0,0,c_64_0_0),(1,0,c_64_1_0),(1,1,c_64_1_1),(2,0,c_64_2_0),(2,2,c_64_2_2),(3,0,c_64_3_0),(3,1,c_64_3_1),(3,2,c_64_3_2),(3,3,c_64_3_3),(4,0,c_64_4_0),(4,4,c_64_4_4),(5,0,c_64_5_0),(5,1,c_64_5_1),(5,4,c_64_5_4),(5,5,c_64_5_5),(6,0,c_64_6_0),(6,2,c_64_6_2),(6,4,c_64_6_4),(6,6,c_64_6_6),(7,0,c_64_7_0),(7,1,c_64_7_1),(7,2,c_64_7_2),(7,3,c_64_7_3),(7,4,c_64_7_4),(7,5,c_64_7_5),(7,6,c_64_7_6),(7,7,c_64_7_7),(8,0,c_64_8_0),(8,8,c_64_8_8),(9,0,c_64_9_0),(9,1,c_64_9_1),(9,8,c_64_9_8),(9,9,c_64_9_9),(10,0,c_64_10_0),(10,2,c_64_10_2),(10,8,c_64_10_8),(10,10,c_64_10_10),(11,0,c_64_11_0),(11,1,c_64_11_1),(11,2,c_64_11_2),(11,3,c_64_11_3),(11,8,c_64_11_8),(11,9,c_64_11_9),(11,10,c_64_11_10),(11,11,c_64_11_11),(12,0,c_64_12_0),(12,4,c_64_12_4),(12,8,c_64_12_8),(12,12,c_64_12_12),(13,0,c_64_13_0),(13,1,c_64_13_1),(13,4,c_64_13_4),(13,5,c_64_13_5),(13,8,c_64_13_8),(13,9,c_64_13_9),(13,12,c_64_13_12),(13,13,c_64_13_13),(14,0,c_64_14_0),(14,2,c_64_14_2),(14,4,c_64_14_4),(14,6,c_64_14_6),(14,8,c_64_14_8),(14,10,c_64_14_10),(14,12,c_64_14_12),(14,14,c_64_14_14),(15,0,c_64_15_0),(15,1,c_64_15_1),(15,2,c_64_15_2),(15,3,c_64_15_3),(15,4,c_64_15_4),(15,5,c_64_15_5),(15,6,c_64_15_6),(15,7,c_64_15_7),(15,8,c_64_15_8),(15,9,c_64_15_9),(15,10,c_64_15_10),(15,11,c_64_15_11),(15,12,c_64_15_12),(15,13,c_64_15_13),(15,14,c_64_15_14),(15,15,c_64_15_15)]
theorem part_64_ok : checkPartCerts [1, 4, 8, 16] certList_64 = true := checkPartCerts_of_all [1, 4, 8, 16] certList_64 (by decide +kernel) (A ok_64_0_0 (A ok_64_1_0 (A ok_64_1_1 (A ok_64_2_0 (A ok_64_2_2 (A ok_64_3_0 (A ok_64_3_1 (A ok_64_3_2 (A ok_64_3_3 (A ok_64_4_0 (A ok_64_4_4 (A ok_64_5_0 (A ok_64_5_1 (A ok_64_5_4 (A ok_64_5_5 (A ok_64_6_0 (A ok_64_6_2 (A ok_64_6_4 (A ok_64_6_6 (A ok_64_7_0 (A ok_64_7_1 (A ok_64_7_2 (A ok_64_7_3 (A ok_64_7_4 (A ok_64_7_5 (A ok_64_7_6 (A ok_64_7_7 (A ok_64_8_0 (A ok_64_8_8 (A ok_64_9_0 (A ok_64_9_1 (A ok_64_9_8 (A ok_64_9_9 (A ok_64_10_0 (A ok_64_10_2 (A ok_64_10_8 (A ok_64_10_10 (A ok_64_11_0 (A ok_64_11_1 (A ok_64_11_2 (A ok_64_11_3 (A ok_64_11_8 (A ok_64_11_9 (A ok_64_11_10 (A ok_64_11_11 (A ok_64_12_0 (A ok_64_12_4 (A ok_64_12_8 (A ok_64_12_12 (A ok_64_13_0 (A ok_64_13_1 (A ok_64_13_4 (A ok_64_13_5 (A ok_64_13_8 (A ok_64_13_9 (A ok_64_13_12 (A ok_64_13_13 (A ok_64_14_0 (A ok_64_14_2 (A ok_64_14_4 (A ok_64_14_6 (A ok_64_14_8 (A ok_64_14_10 (A ok_64_14_12 (A ok_64_14_14 (A ok_64_15_0 (A ok_64_15_1 (A ok_64_15_2 (A ok_64_15_3 (A ok_64_15_4 (A ok_64_15_5 (A ok_64_15_6 (A ok_64_15_7 (A ok_64_15_8 (A ok_64_15_9 (A ok_64_15_10 (A ok_64_15_11 (A ok_64_15_12 (A ok_64_15_13 (A ok_64_15_14 (A ok_64_15_15 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def certList_65 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_65_ok : checkPartCerts [3, 16] certList_65 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_66 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_66_ok : checkPartCerts [11, 16] certList_66 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_67 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_67_ok : checkPartCerts [3, 8] certList_67 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_68 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_68_ok : checkPartCerts [19, 8] certList_68 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_69 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(E [1, 1])),(3,2,(L 3)),(3,3,(E [67,67]))]
theorem part_69_ok : checkPartCerts [3, 24] certList_69 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_70 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(E [5, 5])),(5,4,(L 5)),(5,5,(E [5, 5, 5])),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [39,39,39])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [71,71,103]))]
theorem part_70_ok : checkPartCerts [3, 8, 16] certList_70 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_71 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_71_ok : checkPartCerts [7, 16] certList_71 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_72_0_0 : I2Cert := (L 2)
private theorem ok_72_0_0 : checkEntry [15, 16] 0 0 c_72_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_1_0 : I2Cert := (L 2)
private theorem ok_72_1_0 : checkEntry [15, 16] 1 0 c_72_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_1_1 : I2Cert := (S 0 8793950782968 (L 3) (S 0 4078092 (L 3) (S 0 1187 (L 3) (S 0 56 (L 3) (S 1 341 (S 1 3 (L 0) (S 0 1 (L 0) (S 1 1 (S 0 1 (L 0) (L 1)) (L 0)))) (S 0 1 (L 2) (S 1 3 (S 1 1 (S 0 1 (L 0) (L 3)) (S 0 1 (L 0) (L 3))) (S 1 4 (S 0 1 (L 0) (L 3)) (S 1 2 (S 0 1 (L 0) (L 3)) (S 0 1 (L 0) (L 3)))))))))))
private theorem ok_72_1_1 : checkEntry [15, 16] 1 1 c_72_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_2_0 : I2Cert := (L 2)
private theorem ok_72_2_0 : checkEntry [15, 16] 2 0 c_72_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_2_2 : I2Cert := (L 2)
private theorem ok_72_2_2 : checkEntry [15, 16] 2 2 c_72_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_3_0 : I2Cert := (L 2)
private theorem ok_72_3_0 : checkEntry [15, 16] 3 0 c_72_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_3_1 : I2Cert := (S 0 8793950782968 (L 3) (S 0 4078092 (L 3) (S 1 2690591 (S 0 1187 (L 3) (S 0 56 (L 3) (S 1 1063 (S 1 9 (S 0 1 (L 2) (S 1 1 (L 0) (S 0 1 (L 2) (L 3)))) (S 0 1 (L 2) (S 1 1 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3)))))) (S 1 21 (S 0 1 (L 2) (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))))) (S 0 1 (L 2) (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 1 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))))))))) (S 0 1187 (L 3) (S 0 56 (L 3) (S 1 1329 (S 0 1 (L 2) (S 1 24 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (S 1 1 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3)))))) (S 1 11 (S 0 1 (L 2) (S 1 1 (S 0 1 (L 2) (L 3)) (S 1 1 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))))) (S 1 4 (S 0 1 (L 2) (S 0 1 (L 2) (L 3))) (S 0 1 (L 2) (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))))))))))))
private theorem ok_72_3_1 : checkEntry [15, 16] 3 1 c_72_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_3_2 : I2Cert := (L 2)
private theorem ok_72_3_2 : checkEntry [15, 16] 3 2 c_72_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_3_3 : I2Cert := (S 0 8793950782968 (L 3) (S 0 4078092 (L 3) (S 1 17591767073024 (S 0 1187 (L 3) (S 1 4190224 (S 0 56 (L 3) (E [2,3,3,3])) (S 0 56 (L 3) (S 0 1 (L 2) (S 1 1812 (S 1 17 (S 1 2 (L 2) (E [2, 2, 2, 3])) (S 1 1 (S 0 1 (L 2) (L 3)) (E [2,3,3,3]))) (S 1 49 (S 1 4 (L 2) (S 1 1 (E [2, 2, 2, 3]) (L 2))) (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (L 2))))))))) (S 0 1187 (L 3) (S 0 56 (L 3) (S 1 1622983 (S 0 1 (L 2) (S 1 1585 (S 1 3 (S 0 1 (L 2) (L 3)) (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (E [3,3,3,3])))) (S 1 49 (S 1 1 (E [2, 2, 2, 3]) (S 1 1 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3)))) (S 1 2 (S 0 1 (L 2) (L 3)) (S 1 1 (E [2, 2, 2, 3]) (S 0 1 (L 2) (L 3))))))) (S 0 1 (L 2) (S 1 1609 (S 1 12 (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))) (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 1 (E [3,3,3,3]) (S 0 1 (L 2) (L 3))))) (S 1 21 (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3)))) (S 1 1 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3)))))))))))))
private theorem ok_72_3_3 : checkEntry [15, 16] 3 3 c_72_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_72 : List (Nat × Nat × I2Cert) := [(0,0,c_72_0_0),(1,0,c_72_1_0),(1,1,c_72_1_1),(2,0,c_72_2_0),(2,2,c_72_2_2),(3,0,c_72_3_0),(3,1,c_72_3_1),(3,2,c_72_3_2),(3,3,c_72_3_3)]
theorem part_72_ok : checkPartCerts [15, 16] certList_72 = true := checkPartCerts_of_all [15, 16] certList_72 (by decide +kernel) (A ok_72_0_0 (A ok_72_1_0 (A ok_72_1_1 (A ok_72_2_0 (A ok_72_2_2 (A ok_72_3_0 (A ok_72_3_1 (A ok_72_3_2 (A ok_72_3_3 rfl)))))))))
def certList_73 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 163))]
theorem part_73_ok : checkPartCerts [7, 8] certList_73 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_74 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_74_ok : checkPartCerts [23, 8] certList_74 = true := by rw [checkPartCertsF_eq]; decide +kernel
end
end Koala6978.Band78A1.CaseI2Certs0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.CaseI2Certs0
noncomputable section

open Koala6978.Band78.Mid82CaseI2Core
open Koala6978.Band78.Mid82CertDecode
open Koala6978.Band78A1.CaseI2Data

def certList_75 : List (Nat × Nat × I2Cert) := [(0,0,(L 2)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 1)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_75_ok : checkPartCerts [7, 24] certList_75 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_76 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [7,7,7]))]
theorem part_76_ok : checkPartCerts [7, 8, 16] certList_76 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_77 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(E [67,67]))]
theorem part_77_ok : checkPartCerts [3, 4] certList_77 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_78 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_78_ok : checkPartCerts [19, 4] certList_78 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_79 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_79_ok : checkPartCerts [3, 20] certList_79 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_80 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 3)),(2,2,(L 35)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [39,39,39])),(7,1,(E [7,7,7])),(7,2,(E [7,7,71])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [71,71,135]))]
theorem part_80_ok : checkPartCerts [3, 4, 16] certList_80 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_81 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 163))]
theorem part_81_ok : checkPartCerts [11, 4] certList_81 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_82 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 2)),(3,3,(L 3))]
theorem part_82_ok : checkPartCerts [27, 4] certList_82 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_83 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_83_ok : checkPartCerts [11, 20] certList_83 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_84 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 7)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 70)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [7,7,7]))]
theorem part_84_ok : checkPartCerts [11, 4, 16] certList_84 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_85 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 163))]
theorem part_85_ok : checkPartCerts [3, 12] certList_85 = true := by rw [checkPartCertsF_eq]; decide +kernel
end
end Koala6978.Band78A1.CaseI2Certs0
