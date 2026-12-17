-- Adapted replay proofs using RKursatV PR #811 frontier equivalence.
import ProximityPrize.SubmissionLower.Band78A1_CaseI2Data
import ProximityPrize.SubmissionLower.Band78_CertDecode


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.CaseI2Certs0
noncomputable section

open Koala6978.Band78.CaseI2Core
open Koala6978.Band78.CertDecode
open Koala6978.Band78A1.CaseI2Data

private abbrev L := I2Cert.L
private abbrev S := I2Cert.S
private abbrev A := @all_cons_ok
private abbrev E := I2Cert.E
def certList_0 : List (Nat × Nat × I2Cert) := [(0,0,(L 33)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(S 1 17566315314400 (L 99) (S 0 63 (E [99,65,35,65]) (L 129))))]
theorem part_0_ok : checkPartCerts [8, 16] certList_0 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_1 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(S 1 13323224358719 (L 0) (L 2))),(3,0,(L 35)),(3,1,(L 3)),(3,2,(S 1 13323224358719 (L 0) (L 2))),(3,3,(S 1 13323224358719 (E [67,65]) (L 35)))]
theorem part_1_ok : checkPartCerts [4, 16] certList_1 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_2 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 131))]
theorem part_2_ok : checkPartCerts [12, 16] certList_2 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_3 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 32)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 32)),(3,3,(S 0 264107996 (L 65) (S 0 31 (E [34,65]) (L 64))))]
theorem part_3_ok : checkPartCerts [4, 8] certList_3 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_4 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 131))]
theorem part_4_ok : checkPartCerts [20, 8] certList_4 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_5 : List (Nat × Nat × I2Cert) := [(0,0,(L 66)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(S 1 1023 (L 0) (L 2))),(3,0,(E [99,131])),(3,1,(E [3,35])),(3,2,(S 1 1023 (L 32) (L 34))),(3,3,(S 1 449567082413055 (E [131,129]) (L 99)))]
theorem part_5_ok : checkPartCerts [4, 24] certList_5 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_6 : List (Nat × Nat × I2Cert) := [(0,0,(L 67)),(1,0,(L 35)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(E [7,35])),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 37)),(4,4,(E [7,7])),(5,0,(L 37)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(E [37,37,37])),(6,0,(L 6)),(6,2,(S 0 7 (E [39,38]) (E [39,39,39]))),(6,4,(L 36)),(6,6,(S 2 17566315183328 (L 6) (S 1 262143 (E [2,2,6,2,2,2]) (L 2)))),(7,0,(E [103,103,103])),(7,1,(E [39,39,39])),(7,2,(L 66)),(7,3,(S 2 2690591 (E [39,39,39]) (S 1 264706145 (S 0 2047 (E [35,35,3,35,3,35]) (E [35,35,35])) (L 35)))),(7,4,(S 2 31 (L 32) (L 68))),(7,5,(S 2 17566315314401 (L 37) (S 0 63 (E [37,33,5,33,5,33]) (L 33)))),(7,6,(S 2 17566315183328 (L 38) (S 1 262143 (E [6,34,38,34,6,34]) (L 34)))),(7,7,(S 2 17591767073024 (S 2 3151981 (S 1 264107998 (S 2 127 (L 131) (L 135)) (S 0 262143 (E [131,129,129,129,129,129]) (L 129))) (S 0 71436321 (L 134) (L 135))) (S 2 831 (S 0 214042624 (S 0 7 (E [134,131,134,131,134,131]) (E [103,131,135,131,135,131])) (S 2 223 (E [135,135,131,135,135,131,135,135,131]) (E [135,135,135,135,135,135,135,135,135]))) (S 0 71436321 (L 134) (L 135)))))]
theorem part_6_ok : checkPartCerts [4, 8, 16] certList_6 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_7 : List (Nat × Nat × I2Cert) := [(0,0,(L 33)),(1,0,(L 1)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(S 1 13323224358719 (L 0) (L 2))),(3,0,(L 35)),(3,1,(L 3)),(3,2,(S 1 13323224358719 (L 0) (L 2))),(3,3,(S 1 13323224358719 (L 33) (L 35)))]
theorem part_7_ok : checkPartCerts [2, 16] certList_7 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_8 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 131))]
theorem part_8_ok : checkPartCerts [10, 16] certList_8 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_9 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(S 1 214309103 (L 32) (L 34))),(3,0,(L 35)),(3,1,(L 3)),(3,2,(S 1 214309103 (L 32) (L 34))),(3,3,(S 1 214309103 (E [34,65]) (S 1 3 (S 0 12991487 (E [34,34,34,67]) (S 0 1 (L 65) (L 67))) (E [34,34,34,67]))))]
theorem part_9_ok : checkPartCerts [2, 8] certList_9 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_10 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 131))]
theorem part_10_ok : checkPartCerts [18, 8] certList_10 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_11 : List (Nat × Nat × I2Cert) := [(0,0,(L 33)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 35)),(2,2,(L 2)),(3,0,(L 99)),(3,1,(L 35)),(3,2,(L 66)),(3,3,(S 0 4327457 (L 130) (L 163)))]
theorem part_11_ok : checkPartCerts [2, 24] certList_11 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_12 : List (Nat × Nat × I2Cert) := [(0,0,(S 1 341 (L 37) (S 2 341 (L 35) (E [39,35])))),(1,0,(L 1)),(1,1,(E [7,35])),(2,0,(L 35)),(2,2,(S 0 63 (E [7,3]) (S 0 3 (E [7,3]) (E [7,2])))),(3,0,(L 35)),(3,1,(L 3)),(3,2,(E [7,3])),(3,3,(E [71,71,35])),(4,0,(S 2 2690591 (L 37) (E [7,7]))),(4,4,(E [7,7])),(5,0,(E [7,37])),(5,1,(E [7,37])),(5,4,(E [39,7])),(5,5,(E [39,39,39])),(6,0,(E [7,39])),(6,2,(S 0 682 (E [6,6,6]) (E [6,6]))),(6,4,(L 4)),(6,6,(S 1 262143 (E [6,6,6]) (L 6))),(7,0,(E [71,71,71])),(7,1,(E [7,7,7])),(7,2,(L 66)),(7,3,(E [39,39,39])),(7,4,(E [7,7,39])),(7,5,(E [39,39,39])),(7,6,(S 1 262143 (E [6,70,70]) (L 70))),(7,7,(S 2 17591767073024 (S 2 3151981 (E [131,131,131]) (S 0 31 (L 135) (L 167))) (S 1 214042624 (E [135,103,135,103,167,135]) (S 2 31 (E [103,103,131,103,103,131,103,103,131]) (E [135,135,135,135,135,135,135,135,167])))))]
theorem part_12_ok : checkPartCerts [2, 8, 16] certList_12 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_13 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 66)),(3,3,(S 0 79824896 (E [34,35]) (E [35,35,35,35])))]
theorem part_13_ok : checkPartCerts [6, 16] certList_13 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_14 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 195))]
theorem part_14_ok : checkPartCerts [14, 16] certList_14 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_15 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 32)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 64)),(3,3,(L 161))]
theorem part_15_ok : checkPartCerts [6, 8] certList_15 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_16 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 195))]
theorem part_16_ok : checkPartCerts [22, 8] certList_16 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_17 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 3)),(3,0,(E [67,67])),(3,1,(L 33)),(3,2,(L 3)),(3,3,(E [163,291]))]
theorem part_17_ok : checkPartCerts [6, 24] certList_17 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_18 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 5)),(1,1,(L 37)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 37)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 37)),(6,0,(L 38)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(E [6,6,6])),(7,0,(E [71,71,71])),(7,1,(E [7,7,39])),(7,2,(E [7,7,7])),(7,3,(L 35)),(7,4,(E [7,7,7])),(7,5,(L 69)),(7,6,(E [6,70,70])),(7,7,(S 2 13220010394399 (S 0 3 (L 258) (E [259,291,227])) (S 0 3 (L 230) (L 263))))]
theorem part_18_ok : checkPartCerts [6, 8, 16] certList_18 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_19 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 32)),(2,0,(L 3)),(2,2,(L 32)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 32)),(3,3,(E [34,65]))]
theorem part_19_ok : checkPartCerts [2, 4] certList_19 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_20 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 65)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 65)),(3,2,(L 3)),(3,3,(S 0 15 (L 34) (L 129)))]
theorem part_20_ok : checkPartCerts [18, 4] certList_20 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_21 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 66)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 66)),(3,3,(L 98))]
theorem part_21_ok : checkPartCerts [2, 20] certList_21 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_22 : List (Nat × Nat × I2Cert) := [(0,0,(L 71)),(1,0,(L 39)),(1,1,(L 39)),(2,0,(L 39)),(2,2,(L 7)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(L 39)),(4,4,(L 68)),(5,0,(L 39)),(5,1,(L 7)),(5,4,(S 0 520127 (L 36) (E [4,4,4,4,4,37]))),(5,5,(S 2 13323224358719 (L 32) (L 36))),(6,0,(L 39)),(6,2,(L 7)),(6,4,(S 2 13323224358719 (L 0) (L 4))),(6,6,(S 2 13323224358719 (E [38,70,66]) (L 38))),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(S 2 13323224358719 (L 32) (L 4))),(7,5,(S 2 13323224358719 (L 32) (L 36))),(7,6,(S 2 13323224358719 (E [38,70,66]) (L 38))),(7,7,(S 2 13323224358719 (E [70,102,98]) (L 70)))]
theorem part_22_ok : checkPartCerts [2, 4, 16] certList_22 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_23 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 129))]
theorem part_23_ok : checkPartCerts [10, 4] certList_23 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_24 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 1)),(1,1,(L 3)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(E [67,67])),(3,1,(L 35)),(3,2,(E [67,3])),(3,3,(L 259))]
theorem part_24_ok : checkPartCerts [26, 4] certList_24 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_25 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 195))]
theorem part_25_ok : checkPartCerts [10, 20] certList_25 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_26 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 3)),(2,2,(L 35)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 37)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 69)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(E [6,6,6])),(7,0,(E [71,71,71])),(7,1,(E [7,7,7])),(7,2,(E [7,7,39])),(7,3,(L 35)),(7,4,(E [7,7,7])),(7,5,(L 37)),(7,6,(E [70,70,102])),(7,7,(S 0 79824896 (L 389) (E [231,389,231,389,231,389])))]
theorem part_26_ok : checkPartCerts [10, 4, 16] certList_26 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_27 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(S 1 255 (L 0) (L 2))),(3,0,(L 35)),(3,1,(L 3)),(3,2,(S 1 255 (L 32) (L 34))),(3,3,(S 1 255 (L 96) (L 98)))]
theorem part_27_ok : checkPartCerts [2, 12] certList_27 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_28 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 195))]
theorem part_28_ok : checkPartCerts [18, 12] certList_28 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_29 : List (Nat × Nat × I2Cert) := [(0,0,(L 67)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 35)),(2,2,(L 35)),(3,0,(L 131)),(3,1,(L 67)),(3,2,(L 67)),(3,3,(L 355))]
theorem part_29_ok : checkPartCerts [2, 28] certList_29 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_30 : List (Nat × Nat × I2Cert) := [(0,0,(L 71)),(1,0,(L 7)),(1,1,(L 7)),(2,0,(L 39)),(2,2,(L 39)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 71)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 39)),(5,1,(L 7)),(5,4,(L 7)),(5,5,(L 71)),(6,0,(L 39)),(6,2,(L 39)),(6,4,(L 7)),(6,6,(L 39)),(7,0,(L 135)),(7,1,(L 71)),(7,2,(L 39)),(7,3,(L 71)),(7,4,(L 39)),(7,5,(L 39)),(7,6,(L 71)),(7,7,(L 359))]
theorem part_30_ok : checkPartCerts [2, 12, 16] certList_30 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_31 : List (Nat × Nat × I2Cert) := [(0,0,(L 71)),(1,0,(L 39)),(1,1,(L 39)),(2,0,(L 39)),(2,2,(L 7)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(L 39)),(4,4,(L 32)),(5,0,(L 39)),(5,1,(L 7)),(5,4,(S 2 15 (L 32) (L 68))),(5,5,(S 2 214309103 (E [36,36,65]) (L 36))),(6,0,(L 39)),(6,2,(L 7)),(6,4,(L 32)),(6,6,(E [36,36,66])),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(L 64)),(7,5,(S 2 214309103 (E [36,36,65]) (L 36))),(7,6,(E [68,68,98])),(7,7,(S 2 214046831 (S 0 63 (E [102,129,102,129,102,129]) (L 129)) (E [133,133,133,133,133,133])))]
theorem part_31_ok : checkPartCerts [2, 4, 8] certList_31 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_32 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 38)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 37)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(E [7,7,7])),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [71,71,71])),(7,1,(E [7,7,7])),(7,2,(E [39,7,7])),(7,3,(L 67)),(7,4,(E [7,7,7])),(7,5,(L 37)),(7,6,(S 0 168143 (E [39,7,7]) (S 2 264706145 (L 70) (E [7,7,7,7,7,7])))),(7,7,(S 0 63 (E [263,389,231,263,231,263]) (L 389)))]
theorem part_32_ok : checkPartCerts [18, 4, 8] certList_32 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_33 : List (Nat × Nat × I2Cert) := [(0,0,(L 71)),(1,0,(L 7)),(1,1,(L 7)),(2,0,(L 39)),(2,2,(L 39)),(3,0,(L 71)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 71)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 39)),(5,1,(L 7)),(5,4,(L 7)),(5,5,(L 39)),(6,0,(L 39)),(6,2,(L 7)),(6,4,(L 7)),(6,6,(L 39)),(7,0,(L 135)),(7,1,(L 71)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(L 39)),(7,5,(L 39)),(7,6,(L 71)),(7,7,(L 359))]
theorem part_33_ok : checkPartCerts [2, 20, 8] certList_33 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_34 : List (Nat × Nat × I2Cert) := [(0,0,(L 69)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 3)),(2,2,(L 35)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67)),(4,0,(L 37)),(4,4,(L 4)),(5,0,(L 69)),(5,1,(L 5)),(5,4,(L 36)),(5,5,(S 0 4095 (E [5,5,69]) (L 69))),(6,0,(E [7,39])),(6,2,(E [7,39])),(6,4,(S 1 520127 (L 36) (E [4,4,4,4,4,6]))),(6,6,(S 2 1023 (L 64) (L 68))),(7,0,(E [71,71,135])),(7,1,(E [7,7,71])),(7,2,(E [7,7,71])),(7,3,(E [39,39,71])),(7,4,(S 2 1023 (L 0) (L 36))),(7,5,(S 2 1023 (L 33) (L 68))),(7,6,(S 2 1023 (L 96) (L 100))),(7,7,(S 2 449567082413055 (L 385) (L 358)))]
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
private def c_35_6_4 : I2Cert := (L 39)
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
private def c_35_7_4 : I2Cert := (L 39)
private theorem ok_35_7_4 : checkEntry [2, 4, 8, 16] 7 4 c_35_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_7_5 : I2Cert := (L 39)
private theorem ok_35_7_5 : checkEntry [2, 4, 8, 16] 7 5 c_35_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_7_6 : I2Cert := (L 7)
private theorem ok_35_7_6 : checkEntry [2, 4, 8, 16] 7 6 c_35_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_7_7 : I2Cert := (L 71)
private theorem ok_35_7_7 : checkEntry [2, 4, 8, 16] 7 7 c_35_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_8_0 : I2Cert := (L 43)
private theorem ok_35_8_0 : checkEntry [2, 4, 8, 16] 8 0 c_35_8_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_8_8 : I2Cert := (E [47,15])
private theorem ok_35_8_8 : checkEntry [2, 4, 8, 16] 8 8 c_35_8_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_9_0 : I2Cert := (L 43)
private theorem ok_35_9_0 : checkEntry [2, 4, 8, 16] 9 0 c_35_9_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_9_1 : I2Cert := (L 11)
private theorem ok_35_9_1 : checkEntry [2, 4, 8, 16] 9 1 c_35_9_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_9_8 : I2Cert := (E [15,15])
private theorem ok_35_9_8 : checkEntry [2, 4, 8, 16] 9 8 c_35_9_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_9_9 : I2Cert := (E [47,79,79])
private theorem ok_35_9_9 : checkEntry [2, 4, 8, 16] 9 9 c_35_9_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_10_0 : I2Cert := (L 43)
private theorem ok_35_10_0 : checkEntry [2, 4, 8, 16] 10 0 c_35_10_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_10_2 : I2Cert := (L 11)
private theorem ok_35_10_2 : checkEntry [2, 4, 8, 16] 10 2 c_35_10_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_10_8 : I2Cert := (L 43)
private theorem ok_35_10_8 : checkEntry [2, 4, 8, 16] 10 8 c_35_10_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_10_10 : I2Cert := (E [42,10,42])
private theorem ok_35_10_10 : checkEntry [2, 4, 8, 16] 10 10 c_35_10_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_0 : I2Cert := (L 75)
private theorem ok_35_11_0 : checkEntry [2, 4, 8, 16] 11 0 c_35_11_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_1 : I2Cert := (L 11)
private theorem ok_35_11_1 : checkEntry [2, 4, 8, 16] 11 1 c_35_11_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_2 : I2Cert := (L 11)
private theorem ok_35_11_2 : checkEntry [2, 4, 8, 16] 11 2 c_35_11_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_3 : I2Cert := (L 43)
private theorem ok_35_11_3 : checkEntry [2, 4, 8, 16] 11 3 c_35_11_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_8 : I2Cert := (L 43)
private theorem ok_35_11_8 : checkEntry [2, 4, 8, 16] 11 8 c_35_11_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_9 : I2Cert := (L 43)
private theorem ok_35_11_9 : checkEntry [2, 4, 8, 16] 11 9 c_35_11_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_10 : I2Cert := (E [10,10,10])
private theorem ok_35_11_10 : checkEntry [2, 4, 8, 16] 11 10 c_35_11_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_11_11 : I2Cert := (E [74,74,74,74])
private theorem ok_35_11_11 : checkEntry [2, 4, 8, 16] 11 11 c_35_11_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_12_0 : I2Cert := (L 45)
private theorem ok_35_12_0 : checkEntry [2, 4, 8, 16] 12 0 c_35_12_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_12_4 : I2Cert := (S 1 7 (E [46,44]) (E [46,46,46]))
private theorem ok_35_12_4 : checkEntry [2, 4, 8, 16] 12 4 c_35_12_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_12_8 : I2Cert := (L 8)
private theorem ok_35_12_8 : checkEntry [2, 4, 8, 16] 12 8 c_35_12_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_12_12 : I2Cert := (S 2 262143 (E [12,12,12]) (L 12))
private theorem ok_35_12_12 : checkEntry [2, 4, 8, 16] 12 12 c_35_12_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_0 : I2Cert := (L 77)
private theorem ok_35_13_0 : checkEntry [2, 4, 8, 16] 13 0 c_35_13_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_1 : I2Cert := (L 13)
private theorem ok_35_13_1 : checkEntry [2, 4, 8, 16] 13 1 c_35_13_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_4 : I2Cert := (S 1 7 (E [46,46,44]) (E [46,46,46,46]))
private theorem ok_35_13_4 : checkEntry [2, 4, 8, 16] 13 4 c_35_13_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_5 : I2Cert := (S 1 7 (E [46,46,44]) (E [46,46,46,46]))
private theorem ok_35_13_5 : checkEntry [2, 4, 8, 16] 13 5 c_35_13_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_8 : I2Cert := (L 8)
private theorem ok_35_13_8 : checkEntry [2, 4, 8, 16] 13 8 c_35_13_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_9 : I2Cert := (L 72)
private theorem ok_35_13_9 : checkEntry [2, 4, 8, 16] 13 9 c_35_13_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_12 : I2Cert := (S 2 71436321 (L 40) (L 44))
private theorem ok_35_13_12 : checkEntry [2, 4, 8, 16] 13 12 c_35_13_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_13_13 : I2Cert := (S 3 17566315183328 (L 44) (S 0 4095 (E [44,69,44,69,44,69,44,69]) (L 69)))
private theorem ok_35_13_13 : checkEntry [2, 4, 8, 16] 13 13 c_35_13_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_0 : I2Cert := (E [47,47,47])
private theorem ok_35_14_0 : checkEntry [2, 4, 8, 16] 14 0 c_35_14_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_2 : I2Cert := (E [47,47,47])
private theorem ok_35_14_2 : checkEntry [2, 4, 8, 16] 14 2 c_35_14_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_4 : I2Cert := (E [15,15,47])
private theorem ok_35_14_4 : checkEntry [2, 4, 8, 16] 14 4 c_35_14_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_6 : I2Cert := (S 3 2690591 (E [47,47,47]) (S 2 264706145 (L 68) (L 6)))
private theorem ok_35_14_6 : checkEntry [2, 4, 8, 16] 14 6 c_35_14_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_8 : I2Cert := (L 40)
private theorem ok_35_14_8 : checkEntry [2, 4, 8, 16] 14 8 c_35_14_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_10 : I2Cert := (S 3 17566315314401 (L 10) (S 1 63 (E [10,2,2,2,2,2]) (L 2)))
private theorem ok_35_14_10 : checkEntry [2, 4, 8, 16] 14 10 c_35_14_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_12 : I2Cert := (S 3 17566315183328 (L 12) (S 2 262143 (E [4,4,12,4,4,4]) (L 4)))
private theorem ok_35_14_12 : checkEntry [2, 4, 8, 16] 14 12 c_35_14_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_14_14 : I2Cert := (S 3 17591767073024 (S 3 1054829 (L 68) (S 1 71436321 (L 44) (L 46))) (S 3 1083167 (S 2 4194303 (E [76,68,76,68,76,68,76,68]) (E [76,68,76,68,14,68,76,68])) (S 2 71436321 (L 42) (L 76))))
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
private def c_35_15_6 : I2Cert := (S 3 2690591 (E [47,47,47,47]) (S 0 336271 (S 2 264706145 (L 100) (L 38)) (S 2 264706145 (L 100) (L 38))))
private theorem ok_35_15_6 : checkEntry [2, 4, 8, 16] 15 6 c_35_15_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_7 : I2Cert := (S 3 2690591 (E [79,79,79,79]) (S 2 264706145 (S 0 4327457 (L 100) (L 101)) (L 70)))
private theorem ok_35_15_7 : checkEntry [2, 4, 8, 16] 15 7 c_35_15_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_8 : I2Cert := (L 72)
private theorem ok_35_15_8 : checkEntry [2, 4, 8, 16] 15 8 c_35_15_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_9 : I2Cert := (S 3 31 (L 32) (L 72))
private theorem ok_35_15_9 : checkEntry [2, 4, 8, 16] 15 9 c_35_15_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_10 : I2Cert := (S 3 17566315314401 (L 42) (S 1 63 (E [10,2,42,2,10,2,10,2]) (L 34)))
private theorem ok_35_15_10 : checkEntry [2, 4, 8, 16] 15 10 c_35_15_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_11 : I2Cert := (S 3 17566315314401 (L 42) (S 1 63 (E [34,34,42,34,34,34,34,34]) (L 34)))
private theorem ok_35_15_11 : checkEntry [2, 4, 8, 16] 15 11 c_35_15_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_12 : I2Cert := (S 3 17566315183328 (L 44) (S 2 262143 (E [12,36,12,36,12,36,12,36]) (L 36)))
private theorem ok_35_15_12 : checkEntry [2, 4, 8, 16] 15 12 c_35_15_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_13 : I2Cert := (S 3 17566315183328 (L 76) (S 2 262143 (E [68,68,68,37,76,37,68,37]) (L 68)))
private theorem ok_35_15_13 : checkEntry [2, 4, 8, 16] 15 13 c_35_15_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_14 : I2Cert := (S 3 17591767073024 (S 3 3151981 (S 2 31 (L 100) (L 100)) (S 1 71436321 (L 76) (L 78))) (S 3 1083167 (S 2 231086113 (E [108,46,78,46,108,46,108,70]) (L 100)) (S 2 71436321 (L 74) (L 108))))
private theorem ok_35_15_14 : checkEntry [2, 4, 8, 16] 15 14 c_35_15_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_35_15_15 : I2Cert := (S 3 17591767073024 (S 3 3151981 (S 2 264107998 (S 3 127 (L 358) (L 366)) (S 0 63 (E [354,385,231,385,231,385,231,385]) (L 385))) (S 1 71436321 (L 364) (L 366))) (S 3 831 (S 1 214042624 (S 1 7 (E [364,327,364,327,364,327,364,327]) (E [366,358,366,358,366,358,366,358])) (S 3 223 (E [366,366,358,366,366,358,366,366,358,366,366,358]) (E [366,366,366,366,366,366,366,366,366,366,366,366]))) (S 1 71436321 (L 364) (L 366))))
private theorem ok_35_15_15 : checkEntry [2, 4, 8, 16] 15 15 c_35_15_15 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_35 : List (Nat × Nat × I2Cert) := [(0,0,c_35_0_0),(1,0,c_35_1_0),(1,1,c_35_1_1),(2,0,c_35_2_0),(2,2,c_35_2_2),(3,0,c_35_3_0),(3,1,c_35_3_1),(3,2,c_35_3_2),(3,3,c_35_3_3),(4,0,c_35_4_0),(4,4,c_35_4_4),(5,0,c_35_5_0),(5,1,c_35_5_1),(5,4,c_35_5_4),(5,5,c_35_5_5),(6,0,c_35_6_0),(6,2,c_35_6_2),(6,4,c_35_6_4),(6,6,c_35_6_6),(7,0,c_35_7_0),(7,1,c_35_7_1),(7,2,c_35_7_2),(7,3,c_35_7_3),(7,4,c_35_7_4),(7,5,c_35_7_5),(7,6,c_35_7_6),(7,7,c_35_7_7),(8,0,c_35_8_0),(8,8,c_35_8_8),(9,0,c_35_9_0),(9,1,c_35_9_1),(9,8,c_35_9_8),(9,9,c_35_9_9),(10,0,c_35_10_0),(10,2,c_35_10_2),(10,8,c_35_10_8),(10,10,c_35_10_10),(11,0,c_35_11_0),(11,1,c_35_11_1),(11,2,c_35_11_2),(11,3,c_35_11_3),(11,8,c_35_11_8),(11,9,c_35_11_9),(11,10,c_35_11_10),(11,11,c_35_11_11),(12,0,c_35_12_0),(12,4,c_35_12_4),(12,8,c_35_12_8),(12,12,c_35_12_12),(13,0,c_35_13_0),(13,1,c_35_13_1),(13,4,c_35_13_4),(13,5,c_35_13_5),(13,8,c_35_13_8),(13,9,c_35_13_9),(13,12,c_35_13_12),(13,13,c_35_13_13),(14,0,c_35_14_0),(14,2,c_35_14_2),(14,4,c_35_14_4),(14,6,c_35_14_6),(14,8,c_35_14_8),(14,10,c_35_14_10),(14,12,c_35_14_12),(14,14,c_35_14_14),(15,0,c_35_15_0),(15,1,c_35_15_1),(15,2,c_35_15_2),(15,3,c_35_15_3),(15,4,c_35_15_4),(15,5,c_35_15_5),(15,6,c_35_15_6),(15,7,c_35_15_7),(15,8,c_35_15_8),(15,9,c_35_15_9),(15,10,c_35_15_10),(15,11,c_35_15_11),(15,12,c_35_15_12),(15,13,c_35_15_13),(15,14,c_35_15_14),(15,15,c_35_15_15)]
theorem part_35_ok : checkPartCerts [2, 4, 8, 16] certList_35 = true := checkPartCerts_of_all [2, 4, 8, 16] certList_35 (by decide +kernel) (A ok_35_0_0 (A ok_35_1_0 (A ok_35_1_1 (A ok_35_2_0 (A ok_35_2_2 (A ok_35_3_0 (A ok_35_3_1 (A ok_35_3_2 (A ok_35_3_3 (A ok_35_4_0 (A ok_35_4_4 (A ok_35_5_0 (A ok_35_5_1 (A ok_35_5_4 (A ok_35_5_5 (A ok_35_6_0 (A ok_35_6_2 (A ok_35_6_4 (A ok_35_6_6 (A ok_35_7_0 (A ok_35_7_1 (A ok_35_7_2 (A ok_35_7_3 (A ok_35_7_4 (A ok_35_7_5 (A ok_35_7_6 (A ok_35_7_7 (A ok_35_8_0 (A ok_35_8_8 (A ok_35_9_0 (A ok_35_9_1 (A ok_35_9_8 (A ok_35_9_9 (A ok_35_10_0 (A ok_35_10_2 (A ok_35_10_8 (A ok_35_10_10 (A ok_35_11_0 (A ok_35_11_1 (A ok_35_11_2 (A ok_35_11_3 (A ok_35_11_8 (A ok_35_11_9 (A ok_35_11_10 (A ok_35_11_11 (A ok_35_12_0 (A ok_35_12_4 (A ok_35_12_8 (A ok_35_12_12 (A ok_35_13_0 (A ok_35_13_1 (A ok_35_13_4 (A ok_35_13_5 (A ok_35_13_8 (A ok_35_13_9 (A ok_35_13_12 (A ok_35_13_13 (A ok_35_14_0 (A ok_35_14_2 (A ok_35_14_4 (A ok_35_14_6 (A ok_35_14_8 (A ok_35_14_10 (A ok_35_14_12 (A ok_35_14_14 (A ok_35_15_0 (A ok_35_15_1 (A ok_35_15_2 (A ok_35_15_3 (A ok_35_15_4 (A ok_35_15_5 (A ok_35_15_6 (A ok_35_15_7 (A ok_35_15_8 (A ok_35_15_9 (A ok_35_15_10 (A ok_35_15_11 (A ok_35_15_12 (A ok_35_15_13 (A ok_35_15_14 (A ok_35_15_15 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def certList_36 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(E [3,1])),(2,0,(L 3)),(2,2,(S 1 13323224358719 (L 0) (L 2))),(3,0,(L 35)),(3,1,(E [3,3])),(3,2,(S 1 13323224358719 (L 32) (L 2))),(3,3,(S 1 17591767073024 (S 1 3176557 (L 96) (L 98)) (S 1 1085247 (L 96) (L 98))))]
theorem part_36_ok : checkPartCerts [1, 16] certList_36 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_37 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(E [99,131]))]
theorem part_37_ok : checkPartCerts [9, 16] certList_37 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_38 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(E [3,3])),(2,0,(L 3)),(2,2,(S 1 214309103 (L 0) (S 1 1 (L 2) (L 2)))),(3,0,(L 35)),(3,1,(S 0 4261923 (L 0) (L 1))),(3,2,(S 1 214309103 (L 32) (S 1 1 (L 34) (L 34)))),(3,3,(S 0 66263137 (S 1 264706145 (S 1 4959 (L 64) (L 66)) (S 1 23 (L 64) (S 1 1 (L 66) (L 66)))) (S 1 214309103 (L 64) (S 1 1 (L 66) (L 66)))))]
theorem part_38_ok : checkPartCerts [1, 8] certList_38 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_39 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 67)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(E [131,99]))]
theorem part_39_ok : checkPartCerts [17, 8] certList_39 = true := by rw [checkPartCertsF_eq]; decide +kernel
end
end Koala6978.Band78A1.CaseI2Certs0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.CaseI2Certs0
noncomputable section

open Koala6978.Band78.CaseI2Core
open Koala6978.Band78.CertDecode
open Koala6978.Band78A1.CaseI2Data

def certList_40 : List (Nat × Nat × I2Cert) := [(0,0,(L 33)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(S 1 449579971509247 (L 0) (L 2))),(3,0,(E [67,67])),(3,1,(S 1 168143 (E [3,1]) (S 0 66263137 (S 0 6442 (E [3,3]) (E [3,3,3,3])) (L 1)))),(3,2,(S 1 449579971509247 (L 32) (L 2))),(3,3,(S 1 35131774469891 (S 1 3268335 (L 160) (L 162)) (S 0 66263137 (L 162) (L 162))))]
theorem part_40_ok : checkPartCerts [1, 24] certList_40 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_41 : List (Nat × Nat × I2Cert) := [(0,0,(S 0 341 (L 34) (S 1 341 (L 33) (E [35,35])))),(1,0,(S 0 336271 (S 0 275 (S 1 341 (L 5) (E [3,5])) (S 1 341 (L 5) (E [3,5]))) (E [7,5]))),(1,1,(S 0 66263137 (S 0 6442 (E [7,1]) (S 1 341 (E [7,1]) (S 2 341 (E [7,3]) (E [7,7,3])))) (S 1 341 (E [7,1]) (S 2 341 (E [7,3]) (E [7,7,3]))))),(2,0,(L 2)),(2,2,(E [7,3])),(3,0,(E [3,3])),(3,1,(S 1 336271 (S 0 66263137 (S 0 6442 (E [7,3]) (S 1 275 (S 2 341 (L 3) (E [7,7,7])) (S 2 341 (L 3) (E [7,7,3])))) (L 1)) (E [7,7,3]))),(3,2,(S 0 336271 (S 1 264706145 (E [7,3]) (E [7,7,3,7])) (E [7,7,3]))),(3,3,(S 0 66263137 (S 1 264706145 (L 34) (E [7,7,7,7,3,3])) (L 3))),(4,0,(S 2 2690591 (L 4) (E [7,7]))),(4,4,(E [7,7])),(5,0,(E [7,5])),(5,1,(S 2 2690591 (S 0 66263137 (S 2 1063 (S 0 6442 (E [7,5]) (S 1 341 (E [7,5]) (E [7,7,7]))) (S 0 6442 (E [7,5]) (S 1 341 (E [7,5]) (E [7,7,7])))) (L 1)) (E [7,7,7]))),(5,4,(E [7,7])),(5,5,(S 2 17591767073024 (L 36) (L 36))),(6,0,(E [7,6])),(6,2,(E [7,6])),(6,4,(E [7,7])),(6,6,(S 2 17566315314400 (L 6) (S 1 63 (E [2,2,6,2,2,2]) (L 34)))),(7,0,(E [71,71,71])),(7,1,(S 2 2690591 (E [7,7,7]) (S 1 336271 (E [7,7,7]) (S 0 66263137 (L 1) (L 1))))),(7,2,(E [7,7,7])),(7,3,(S 2 2690591 (S 0 66263137 (S 1 264706145 (S 2 1063 (S 0 6442 (L 66) (S 1 14666 (L 66) (E [7,7,7,7,7,7]))) (S 0 6442 (L 66) (S 1 14666 (L 66) (E [7,7,7,7,7,7])))) (E [7,7,7,7,7,7])) (S 1 264706145 (L 3) (L 3))) (S 0 66263137 (S 1 264706145 (S 0 6442 (S 1 14666 (L 66) (L 66)) (L 66)) (S 0 6442 (L 35) (L 3))) (S 1 264706145 (S 1 14666 (L 3) (L 3)) (L 3))))),(7,4,(S 2 13220010394399 (L 0) (L 4))),(7,5,(S 2 17591767073024 (L 36) (S 2 287 (L 32) (L 36)))),(7,6,(S 2 17566315314400 (L 38) (S 1 63 (E [2,2,6,2,2,2]) (L 34)))),(7,7,(S 2 17591767073024 (S 0 66263137 (S 1 264706145 (S 1 13128 (E [166,166,166]) (E [166,166,166,166,166,166])) (L 166)) (S 1 214042624 (E [166,166,166]) (E [166,166,166,166,166,166]))) (S 1 231086113 (E [166,166,166,166,166,166]) (L 166))))]
theorem part_41_ok : checkPartCerts [1, 8, 16] certList_41 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_42 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(S 1 15386690854671 (L 34) (L 34))),(3,0,(L 35)),(3,1,(L 33)),(3,2,(L 34)),(3,3,(S 0 39913472 (E [34,35]) (E [35,35,35,35])))]
theorem part_42_ok : checkPartCerts [5, 16] certList_42 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_43 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 131))]
theorem part_43_ok : checkPartCerts [13, 16] certList_43 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_44 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 64)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 64)),(3,3,(L 161))]
theorem part_44_ok : checkPartCerts [5, 8] certList_44 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_45 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 131))]
theorem part_45_ok : checkPartCerts [21, 8] certList_45 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_46 : List (Nat × Nat × I2Cert) := [(0,0,(L 66)),(1,0,(L 35)),(1,1,(L 1)),(2,0,(L 35)),(2,2,(L 3)),(3,0,(L 131)),(3,1,(L 35)),(3,2,(L 35)),(3,3,(S 0 63 (E [99,99,35,131]) (L 131)))]
theorem part_46_ok : checkPartCerts [5, 24] certList_46 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_47 : List (Nat × Nat × I2Cert) := [(0,0,(L 70)),(1,0,(L 37)),(1,1,(L 37)),(2,0,(L 6)),(2,2,(L 38)),(3,0,(L 3)),(3,1,(L 35)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 38)),(5,0,(L 37)),(5,1,(L 37)),(5,4,(L 5)),(5,5,(L 37)),(6,0,(L 6)),(6,2,(L 38)),(6,4,(L 6)),(6,6,(S 2 13219943022592 (L 2) (E [6,6,6,6,6,38]))),(7,0,(E [103,103,103])),(7,1,(L 33)),(7,2,(E [7,7,7])),(7,3,(L 35)),(7,4,(L 36)),(7,5,(E [37,37,37])),(7,6,(S 2 13219943022592 (L 34) (E [6,6,6,6,6,38]))),(7,7,(S 2 13220010394399 (S 0 39913472 (E [131,131,131]) (E [131,131,131,131,131,131])) (S 0 31 (E [135,135,135,135,135,135,135,135,103]) (L 135))))]
theorem part_47_ok : checkPartCerts [5, 8, 16] certList_47 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_48 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 32)),(2,0,(L 3)),(2,2,(L 32)),(3,0,(L 35)),(3,1,(L 32)),(3,2,(L 32)),(3,3,(L 64))]
theorem part_48_ok : checkPartCerts [1, 4] certList_48 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_49 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(S 0 15 (L 32) (L 33))),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(S 0 15 (L 32) (L 33))),(3,2,(L 3)),(3,3,(S 0 40048879 (L 34) (L 35)))]
theorem part_49_ok : checkPartCerts [17, 4] certList_49 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_50 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 35)),(2,0,(L 3)),(2,2,(S 1 31 (L 32) (L 34))),(3,0,(L 35)),(3,1,(L 3)),(3,2,(S 1 214317551 (L 32) (L 2))),(3,3,(S 1 259780145 (L 66) (S 0 131071 (E [35,33,33,33]) (L 33))))]
theorem part_50_ok : checkPartCerts [1, 20] certList_50 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_51 : List (Nat × Nat × I2Cert) := [(0,0,(L 67)),(1,0,(L 35)),(1,1,(S 0 66263137 (S 0 6442 (E [7,35]) (S 2 341 (L 35) (S 1 341 (E [39,37]) (E [39,39,39])))) (S 2 341 (E [39,35]) (S 1 341 (E [39,37]) (E [39,39,35]))))),(2,0,(L 35)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 38)),(4,4,(S 2 13323224358719 (L 0) (L 4))),(5,0,(E [7,39])),(5,1,(S 2 2690591 (S 0 66263137 (S 2 1063 (E [7,37]) (S 0 6442 (E [7,37]) (S 1 341 (L 37) (E [7,7,39])))) (L 1)) (E [39,39,39]))),(5,4,(S 2 13323224358719 (L 32) (L 4))),(5,5,(S 2 13323224358719 (L 64) (L 68))),(6,0,(L 38)),(6,2,(L 6)),(6,4,(S 2 13323224358719 (L 0) (L 4))),(6,6,(S 2 13323224358719 (E [34,38,34]) (L 38))),(7,0,(E [39,39,39])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(S 2 2690591 (E [39,39,39]) (S 0 66263137 (S 0 1576 (E [35,35,35,35,35,35]) (E [35,35,35,35,35,35])) (L 35)))),(7,4,(S 2 17592051294663 (L 36) (S 0 223167 (S 1 511 (L 32) (E [4,4,4,4,4,34])) (E [4,4,4,4,4,33])))),(7,5,(S 2 8778711032259 (L 68) (S 2 15671 (L 64) (S 0 80183295 (E [37,5,37,5,37,33]) (S 0 1 (L 33) (L 33)))))),(7,6,(S 2 8770087411904 (L 38) (S 1 205520896 (L 34) (E [38,38,38,38,38,66])))),(7,7,(S 2 13220145143615 (S 2 1984512 (S 1 268302302 (S 0 79759360 (L 35) (E [39,35,35,35,35,35])) (E [35,33,33])) (S 1 214319103 (E [70,35,70,35,70,35]) (S 0 96671777 (E [39,39,35,39,35,35,39,39,35]) (L 35)))) (S 1 71436321 (L 68) (L 70))))]
theorem part_51_ok : checkPartCerts [1, 4, 16] certList_51 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_52 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 128)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 96)),(3,2,(L 3)),(3,3,(S 0 67104657 (L 193) (E [66,67,66,67])))]
theorem part_52_ok : checkPartCerts [9, 4] certList_52 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_53 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 35)),(1,1,(L 3)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 131)),(3,1,(L 35)),(3,2,(L 34)),(3,3,(S 0 15 (L 130) (L 131)))]
theorem part_53_ok : checkPartCerts [25, 4] certList_53 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_54 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 131))]
theorem part_54_ok : checkPartCerts [9, 20] certList_54 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_55 : List (Nat × Nat × I2Cert) := [(0,0,(L 70)),(1,0,(L 5)),(1,1,(L 37)),(2,0,(L 38)),(2,2,(L 38)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 38)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(S 0 65535 (E [37,5,5]) (E [5,5,37]))),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [103,103,103])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(L 35)),(7,4,(L 36)),(7,5,(S 0 39913472 (E [37,37,37]) (E [37,5,5,5,5,37]))),(7,6,(E [38,38,38])),(7,7,(S 2 13220010394399 (S 0 39913472 (E [131,131,131]) (E [131,131,131,131,131,131])) (S 0 31 (E [135,135,135,135,135,135,135,135,103]) (L 135))))]
theorem part_55_ok : checkPartCerts [9, 4, 16] certList_55 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_56 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 35)),(2,0,(L 3)),(2,2,(S 1 214309103 (L 0) (L 34))),(3,0,(L 35)),(3,1,(L 35)),(3,2,(S 1 214309103 (L 32) (L 34))),(3,3,(S 1 214309103 (L 128) (S 1 1 (L 130) (L 130))))]
theorem part_56_ok : checkPartCerts [1, 12] certList_56 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_57 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 131))]
theorem part_57_ok : checkPartCerts [17, 12] certList_57 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_58 : List (Nat × Nat × I2Cert) := [(0,0,(L 66)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 34)),(2,2,(L 34)),(3,0,(L 129)),(3,1,(L 33)),(3,2,(S 1 2047 (L 32) (L 34))),(3,3,(S 1 112394992876543 (L 129) (L 131)))]
theorem part_58_ok : checkPartCerts [1, 28] certList_58 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_59 : List (Nat × Nat × I2Cert) := [(0,0,(L 70)),(1,0,(L 37)),(1,1,(E [7,37])),(2,0,(L 6)),(2,2,(L 38)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 38)),(5,0,(L 37)),(5,1,(E [7,37])),(5,4,(L 5)),(5,5,(L 68)),(6,0,(L 6)),(6,2,(L 38)),(6,4,(L 6)),(6,6,(L 70)),(7,0,(E [103,103,103])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(L 35)),(7,4,(L 36)),(7,5,(S 0 131071 (E [68,37,37]) (L 37))),(7,6,(S 1 63 (E [6,6,38,6,6,38]) (L 38))),(7,7,(S 2 17566315314400 (L 166) (S 0 131071 (E [166,131,131,131,131,131]) (L 131))))]
theorem part_59_ok : checkPartCerts [1, 12, 16] certList_59 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_60_0_0 : I2Cert := (S 0 341 (L 70) (S 2 341 (L 67) (E [70,70])))
private theorem ok_60_0_0 : checkEntry [1, 4, 8] 0 0 c_60_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_1_0 : I2Cert := (S 0 336271 (S 0 275 (S 2 341 (L 35) (E [38,37])) (S 2 341 (L 35) (E [37,37]))) (E [7,37]))
private theorem ok_60_1_0 : checkEntry [1, 4, 8] 1 0 c_60_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_1_1 : I2Cert := (S 0 66263137 (S 0 6442 (S 0 56 (S 0 4 (L 33) (S 2 341 (L 35) (S 1 341 (L 37) (L 1)))) (E [7,37])) (S 2 341 (E [39,35]) (S 1 341 (E [39,37]) (E [39,39,39])))) (S 2 341 (E [39,35]) (S 1 341 (E [39,37]) (S 0 4505 (E [39,37,35]) (L 1)))))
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
private def c_60_3_3 : I2Cert := (L 64)
private theorem ok_60_3_3 : checkEntry [1, 4, 8] 3 3 c_60_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_4_0 : I2Cert := (S 2 336271 (S 2 275 (S 0 341 (L 38) (E [39,39])) (L 38)) (E [38,7]))
private theorem ok_60_4_0 : checkEntry [1, 4, 8] 4 0 c_60_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_4_4 : I2Cert := (L 64)
private theorem ok_60_4_4 : checkEntry [1, 4, 8] 4 4 c_60_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_5_0 : I2Cert := (E [37,37])
private theorem ok_60_5_0 : checkEntry [1, 4, 8] 5 0 c_60_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_5_1 : I2Cert := (S 2 336271 (S 0 66263137 (S 0 6442 (E [7,37]) (S 2 275 (S 1 341 (L 37) (E [7,39,39])) (S 1 341 (L 37) (E [7,39,39])))) (S 2 275 (L 1) (L 33))) (S 0 66263137 (S 0 6442 (L 33) (L 33)) (L 64)))
private theorem ok_60_5_1 : checkEntry [1, 4, 8] 5 1 c_60_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_5_4 : I2Cert := (L 32)
private theorem ok_60_5_4 : checkEntry [1, 4, 8] 5 4 c_60_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_5_5 : I2Cert := (S 0 66263137 (S 2 264706145 (S 0 6442 (L 128) (S 2 14666 (S 2 104 (L 64) (L 68)) (L 128))) (L 128)) (S 2 264706145 (S 2 14666 (L 68) (S 1 341 (L 68) (S 0 4505 (L 128) (L 97)))) (S 1 341 (L 128) (S 0 4505 (S 2 12691 (L 128) (L 128)) (S 2 12691 (L 97) (L 97))))))
private theorem ok_60_5_5 : checkEntry [1, 4, 8] 5 5 c_60_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_6_0 : I2Cert := (L 38)
private theorem ok_60_6_0 : checkEntry [1, 4, 8] 6 0 c_60_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_6_2 : I2Cert := (L 6)
private theorem ok_60_6_2 : checkEntry [1, 4, 8] 6 2 c_60_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_6_4 : I2Cert := (L 32)
private theorem ok_60_6_4 : checkEntry [1, 4, 8] 6 4 c_60_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_6_6 : I2Cert := (S 1 264107996 (L 66) (S 1 31 (E [36,36,66]) (L 64)))
private theorem ok_60_6_6 : checkEntry [1, 4, 8] 6 6 c_60_6_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_0 : I2Cert := (E [39,39,39])
private theorem ok_60_7_0 : checkEntry [1, 4, 8] 7 0 c_60_7_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_1 : I2Cert := (S 2 336271 (L 65) (S 1 336271 (L 65) (S 0 66263137 (L 96) (L 96))))
private theorem ok_60_7_1 : checkEntry [1, 4, 8] 7 1 c_60_7_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_2 : I2Cert := (S 1 3 (L 0) (L 2))
private theorem ok_60_7_2 : checkEntry [1, 4, 8] 7 2 c_60_7_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_3 : I2Cert := (S 2 336271 (S 1 264107996 (L 34) (S 0 4095 (E [34,1,1,1,1,1]) (L 1))) (S 0 66263137 (S 1 264706145 (S 0 6442 (S 1 16052 (L 34) (E [3,1,1,1,1,1])) (S 1 16052 (L 34) (S 0 1 (L 0) (L 1)))) (S 1 1 (E [1,34,1,34,1,34]) (L 34))) (S 1 264107996 (L 34) (S 0 1 (E [2,1,1,1,1,1]) (L 1)))))
private theorem ok_60_7_3 : checkEntry [1, 4, 8] 7 3 c_60_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_4 : I2Cert := (L 64)
private theorem ok_60_7_4 : checkEntry [1, 4, 8] 7 4 c_60_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_5 : I2Cert := (S 1 336271 (S 0 66263137 (S 2 264706145 (S 0 6442 (L 96) (S 1 275 (L 96) (S 2 14666 (L 68) (L 96)))) (L 96)) (L 96)) (S 0 66263137 (S 2 264706145 (S 0 6442 (L 96) (L 96)) (L 96)) (S 2 264706145 (L 96) (L 96))))
private theorem ok_60_7_5 : checkEntry [1, 4, 8] 7 5 c_60_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_6 : I2Cert := (S 0 336271 (E [66,100,66]) (S 2 264706145 (S 1 264706145 (S 2 14666 (S 1 13128 (L 66) (E [66,66,100,66,66,66])) (E [66,66,100,100,66,66])) (E [66,66,100,66,66,66])) (E [66,66,100,66,66,66])))
private theorem ok_60_7_6 : checkEntry [1, 4, 8] 7 6 c_60_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_60_7_7 : I2Cert := (S 0 66263137 (S 2 264706145 (S 1 264706145 (S 0 6442 (S 2 14666 (S 2 7 (L 224) (L 228)) (S 1 13130 (S 1 15 (E [132,132,163,132,132,163,132,132,163]) (L 258)) (S 1 1 (E [132,132,132,132,132,132,132,132,161]) (L 258)))) (S 2 14666 (S 1 13130 (S 2 7 (L 224) (L 228)) (S 1 1 (E [69,258,69,258,69,258]) (L 258))) (S 1 511 (E [228,163,228,163,228,163]) (L 258)))) (S 1 1 (E [228,258,228,258,228,258]) (L 258))) (S 1 264706145 (S 1 511 (E [228,258,228,258,228,258]) (L 258)) (S 1 1 (E [134,228,163,134,228,163,134,228,163]) (L 258)))) (S 2 264706145 (S 1 264706145 (S 1 16052 (L 258) (S 0 1 (E [102,161,102,161,102,161]) (L 161))) (S 1 1 (E [228,258,228,258,228,258]) (L 258))) (S 1 71436323 (E [228,163,228,163,228,163]) (L 258))))
private theorem ok_60_7_7 : checkEntry [1, 4, 8] 7 7 c_60_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_60 : List (Nat × Nat × I2Cert) := [(0,0,c_60_0_0),(1,0,c_60_1_0),(1,1,c_60_1_1),(2,0,c_60_2_0),(2,2,c_60_2_2),(3,0,c_60_3_0),(3,1,c_60_3_1),(3,2,c_60_3_2),(3,3,c_60_3_3),(4,0,c_60_4_0),(4,4,c_60_4_4),(5,0,c_60_5_0),(5,1,c_60_5_1),(5,4,c_60_5_4),(5,5,c_60_5_5),(6,0,c_60_6_0),(6,2,c_60_6_2),(6,4,c_60_6_4),(6,6,c_60_6_6),(7,0,c_60_7_0),(7,1,c_60_7_1),(7,2,c_60_7_2),(7,3,c_60_7_3),(7,4,c_60_7_4),(7,5,c_60_7_5),(7,6,c_60_7_6),(7,7,c_60_7_7)]
theorem part_60_ok : checkPartCerts [1, 4, 8] certList_60 = true := checkPartCerts_of_all [1, 4, 8] certList_60 (by decide +kernel) (A ok_60_0_0 (A ok_60_1_0 (A ok_60_1_1 (A ok_60_2_0 (A ok_60_2_2 (A ok_60_3_0 (A ok_60_3_1 (A ok_60_3_2 (A ok_60_3_3 (A ok_60_4_0 (A ok_60_4_4 (A ok_60_5_0 (A ok_60_5_1 (A ok_60_5_4 (A ok_60_5_5 (A ok_60_6_0 (A ok_60_6_2 (A ok_60_6_4 (A ok_60_6_6 (A ok_60_7_0 (A ok_60_7_1 (A ok_60_7_2 (A ok_60_7_3 (A ok_60_7_4 (A ok_60_7_5 (A ok_60_7_6 (A ok_60_7_7 rfl)))))))))))))))))))))))))))
def certList_61 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 37)),(2,0,(L 38)),(2,2,(L 38)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 38)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 37)),(5,5,(S 0 3 (L 4) (E [5,5,5]))),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [103,103,103])),(7,1,(L 33)),(7,2,(E [7,7,7])),(7,3,(E [35,35,35])),(7,4,(E [7,7,7])),(7,5,(S 0 3 (L 36) (E [37,37,37]))),(7,6,(L 38)),(7,7,(S 0 35719203 (S 0 3 (E [134,134,103,135,103,135]) (E [134,134,134])) (S 0 31 (L 135) (L 135))))]
theorem part_61_ok : checkPartCerts [17, 4, 8] certList_61 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_62 : List (Nat × Nat × I2Cert) := [(0,0,(L 70)),(1,0,(L 5)),(1,1,(E [7,5])),(2,0,(L 6)),(2,2,(L 39)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 7)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 38)),(5,0,(L 5)),(5,1,(L 37)),(5,4,(L 37)),(5,5,(E [39,5,39])),(6,0,(L 6)),(6,2,(L 7)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [103,103,103])),(7,1,(E [7,7,7])),(7,2,(L 39)),(7,3,(E [35,35,35])),(7,4,(E [7,7,7])),(7,5,(L 68)),(7,6,(E [38,38,38])),(7,7,(S 1 214042624 (E [164,164,166]) (E [135,166,166,166,135,166])))]
theorem part_62_ok : checkPartCerts [1, 20, 8] certList_62 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_63_0_0 : I2Cert := (L 67)
private theorem ok_63_0_0 : checkEntry [1, 4, 24] 0 0 c_63_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_1_0 : I2Cert := (L 3)
private theorem ok_63_1_0 : checkEntry [1, 4, 24] 1 0 c_63_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_1_1 : I2Cert := (L 35)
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
private def c_63_4_4 : I2Cert := (S 2 1023 (L 0) (L 4))
private theorem ok_63_4_4 : checkEntry [1, 4, 24] 4 4 c_63_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_5_0 : I2Cert := (E [7,37])
private theorem ok_63_5_0 : checkEntry [1, 4, 24] 5 0 c_63_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_5_1 : I2Cert := (S 2 168143 (E [7,33]) (S 0 66263137 (S 0 6442 (S 2 332 (E [7,7,5]) (S 0 56 (S 2 5 (L 1) (S 0 4 (L 1) (E [7,7,7,7,7,5]))) (E [7,7,7,7,7,5]))) (E [7,7,7,7,7,37])) (L 1)))
private theorem ok_63_5_1 : checkEntry [1, 4, 24] 5 1 c_63_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_5_4 : I2Cert := (S 2 1023 (L 0) (L 36))
private theorem ok_63_5_4 : checkEntry [1, 4, 24] 5 4 c_63_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_5_5 : I2Cert := (S 2 35131774469891 (S 2 4180112 (L 68) (S 0 66263137 (L 68) (L 68))) (S 0 66263137 (S 2 6406387 (L 68) (L 68)) (L 37)))
private theorem ok_63_5_5 : checkEntry [1, 4, 24] 5 5 c_63_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_6_0 : I2Cert := (E [7,38])
private theorem ok_63_6_0 : checkEntry [1, 4, 24] 6 0 c_63_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_6_2 : I2Cert := (S 2 168143 (L 35) (E [7,7,38]))
private theorem ok_63_6_2 : checkEntry [1, 4, 24] 6 2 c_63_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_6_4 : I2Cert := (S 2 1023 (L 32) (L 36))
private theorem ok_63_6_4 : checkEntry [1, 4, 24] 6 4 c_63_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_6_6 : I2Cert := (S 2 449567082413055 (E [38,38,34]) (L 6))
private theorem ok_63_6_6 : checkEntry [1, 4, 24] 6 6 c_63_6_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_0 : I2Cert := (E [103,103,131])
private theorem ok_63_7_0 : checkEntry [1, 4, 24] 7 0 c_63_7_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_1 : I2Cert := (S 2 168143 (L 35) (S 1 336271 (S 0 66263137 (S 0 6442 (E [7,7,35]) (E [7,7,7,7,7,37])) (L 1)) (S 0 66263137 (S 0 6442 (E [7,7,35]) (S 2 332 (L 35) (S 2 5 (E [7,7,7,7,7,35]) (S 1 665 (E [7,7,7,7,7,37]) (S 2 4 (E [7,7,7,7,7,7,7,7,39]) (S 1 17 (S 0 37 (E [7,7,7,7,7,39]) (S 1 1 (E [7,7,7,7,7,37]) (E [7,7,7,7,7,7,7,7,39]))) (E [7,7,7,7,7,35]))))))) (S 2 332 (L 1) (S 2 5 (L 1) (S 1 665 (L 1) (L 1)))))))
private theorem ok_63_7_1 : checkEntry [1, 4, 24] 7 1 c_63_7_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_2 : I2Cert := (E [7,7,35])
private theorem ok_63_7_2 : checkEntry [1, 4, 24] 7 2 c_63_7_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_3 : I2Cert := (S 2 168143 (L 35) (S 0 66263137 (S 1 264706145 (S 0 6442 (L 35) (L 35)) (L 35)) (L 35)))
private theorem ok_63_7_3 : checkEntry [1, 4, 24] 7 3 c_63_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_4 : I2Cert := (S 2 449567082413055 (L 32) (L 4))
private theorem ok_63_7_4 : checkEntry [1, 4, 24] 7 4 c_63_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_5 : I2Cert := (S 2 35131774469891 (S 2 4180112 (L 68) (S 1 336271 (S 0 66263137 (S 2 15 (L 64) (L 68)) (S 2 15 (L 33) (L 37))) (S 0 66263137 (S 2 15 (L 64) (L 68)) (S 2 15 (L 33) (L 37))))) (S 1 336271 (S 0 66263137 (S 2 6406387 (L 68) (L 68)) (L 37)) (S 0 66263137 (S 2 6406387 (S 0 6442 (S 0 56 (S 0 4 (S 1 667 (L 37) (E [5,5,5,5,5,5,5,5,70])) (S 1 667 (L 37) (E [5,5,5,5,5,5,5,5,70]))) (E [7,7,7,7,7,39])) (S 2 665 (S 1 665 (E [7,7,7,7,7,39]) (E [7,7,7,7,7,7,7,7,39])) (L 68))) (L 68)) (S 2 6406387 (S 2 665 (S 1 665 (E [7,7,7,7,7,37]) (L 37)) (L 68)) (L 37)))))
private theorem ok_63_7_5 : checkEntry [1, 4, 24] 7 5 c_63_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_6 : I2Cert := (S 2 35131774469891 (S 2 4180112 (E [38,38,38]) (S 0 336271 (S 2 15 (E [6,6,6,6,6,34]) (E [6,6,6,6,6,38])) (S 2 447 (E [6,6,6,6,6,34]) (L 6)))) (S 0 336271 (S 1 262143 (E [6,38,38]) (L 38)) (S 1 264706145 (S 2 6406387 (S 1 13130 (S 1 15 (E [4,6,4,6,4,38]) (L 38)) (S 1 1 (E [4,4,4,4,4,38]) (L 38))) (S 1 127 (E [6,38,38]) (L 38))) (L 38))))
private theorem ok_63_7_6 : checkEntry [1, 4, 24] 7 6 c_63_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_63_7_7 : I2Cert := (S 2 35131774469891 (S 2 4180112 (S 1 262143 (E [166,166,166,166,166,166]) (L 166)) (S 0 66263137 (S 1 264706145 (S 0 6442 (S 1 13130 (S 2 447 (E [135,103,133,103,133,131]) (L 135)) (S 2 447 (E [135,135,135,135,103,135,135,135,131]) (L 135))) (S 1 13130 (S 2 15 (E [133,103,133,103,133,131]) (E [133,103,133,103,133,135])) (S 2 447 (E [135,103,135,135,103,135,135,103,131]) (L 135)))) (S 0 6442 (S 2 447 (E [135,135,135,135,103,135,135,135,131]) (L 135)) (S 2 447 (E [103,103,135,135,103,135,135,103,131]) (L 135)))) (S 1 264706145 (S 1 13130 (S 2 31 (E [103,103,133,103,133,131]) (E [103,103,133,103,133,135])) (S 2 447 (E [103,135,135,135,103,135,135,135,131]) (L 135))) (S 2 959 (L 131) (L 103))))) (S 0 66263137 (S 1 264706145 (S 2 6406387 (S 0 6442 (S 1 13130 (S 2 127 (E [133,103,133,103,133,131]) (L 166)) (S 2 127 (E [135,135,131,135,103,131,135,135,131]) (L 166))) (S 1 13130 (S 1 32 (L 133) (E [135,103,135,103,135,135])) (S 2 127 (E [103,103,131,103,103,131,103,103,131]) (L 166)))) (S 2 1023 (E [135,131,135,131,135,131]) (E [166,166,166]))) (S 2 6406387 (S 0 6442 (S 2 127 (L 131) (L 135)) (S 2 127 (L 131) (L 135))) (S 0 555 (L 134) (L 135)))) (S 1 264706145 (S 2 6406387 (S 1 13130 (S 1 15 (E [101,103,101,133,101,166]) (L 135)) (S 2 127 (L 131) (L 135))) (S 1 4427 (L 133) (L 135))) (S 2 6406387 (S 2 127 (L 131) (L 135)) (S 2 2823 (L 99) (L 135))))))
private theorem ok_63_7_7 : checkEntry [1, 4, 24] 7 7 c_63_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_63 : List (Nat × Nat × I2Cert) := [(0,0,c_63_0_0),(1,0,c_63_1_0),(1,1,c_63_1_1),(2,0,c_63_2_0),(2,2,c_63_2_2),(3,0,c_63_3_0),(3,1,c_63_3_1),(3,2,c_63_3_2),(3,3,c_63_3_3),(4,0,c_63_4_0),(4,4,c_63_4_4),(5,0,c_63_5_0),(5,1,c_63_5_1),(5,4,c_63_5_4),(5,5,c_63_5_5),(6,0,c_63_6_0),(6,2,c_63_6_2),(6,4,c_63_6_4),(6,6,c_63_6_6),(7,0,c_63_7_0),(7,1,c_63_7_1),(7,2,c_63_7_2),(7,3,c_63_7_3),(7,4,c_63_7_4),(7,5,c_63_7_5),(7,6,c_63_7_6),(7,7,c_63_7_7)]
theorem part_63_ok : checkPartCerts [1, 4, 24] certList_63 = true := checkPartCerts_of_all [1, 4, 24] certList_63 (by decide +kernel) (A ok_63_0_0 (A ok_63_1_0 (A ok_63_1_1 (A ok_63_2_0 (A ok_63_2_2 (A ok_63_3_0 (A ok_63_3_1 (A ok_63_3_2 (A ok_63_3_3 (A ok_63_4_0 (A ok_63_4_4 (A ok_63_5_0 (A ok_63_5_1 (A ok_63_5_4 (A ok_63_5_5 (A ok_63_6_0 (A ok_63_6_2 (A ok_63_6_4 (A ok_63_6_6 (A ok_63_7_0 (A ok_63_7_1 (A ok_63_7_2 (A ok_63_7_3 (A ok_63_7_4 (A ok_63_7_5 (A ok_63_7_6 (A ok_63_7_7 rfl)))))))))))))))))))))))))))
private def c_64_0_0 : I2Cert := (S 0 341 (L 70) (S 2 341 (L 67) (S 3 341 (L 70) (E [78,78,77]))))
private theorem ok_64_0_0 : checkEntry [1, 4, 8, 16] 0 0 c_64_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_1_0 : I2Cert := (S 0 336271 (S 0 275 (S 2 341 (L 33) (E [37,37])) (S 2 341 (L 33) (E [39,37]))) (S 2 341 (L 33) (S 3 341 (L 33) (E [15,45,45]))))
private theorem ok_64_1_0 : checkEntry [1, 4, 8, 16] 1 0 c_64_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_1_1 : I2Cert := (S 0 66263137 (S 0 6442 (S 0 56 (S 0 4 (L 1) (S 2 341 (L 1) (S 3 341 (L 1) (L 1)))) (S 2 341 (E [15,41]) (S 3 341 (E [15,39]) (E [47,45,39])))) (S 2 341 (S 3 341 (L 35) (S 1 341 (E [47,41]) (E [47,43,35]))) (S 3 341 (S 1 341 (L 37) (E [47,39,39])) (S 1 341 (E [47,45,37]) (E [45,45,45,39]))))) (S 2 341 (S 3 341 (E [45,35]) (S 1 341 (E [45,41]) (E [43,43,35]))) (S 3 341 (S 1 341 (E [45,37]) (E [43,39,39])) (S 1 341 (E [45,45,37]) (S 0 4505 (E [45,45,43,39]) (L 1))))))
private theorem ok_64_1_1 : checkEntry [1, 4, 8, 16] 1 1 c_64_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_2_0 : I2Cert := (L 38)
private theorem ok_64_2_0 : checkEntry [1, 4, 8, 16] 2 0 c_64_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_2_2 : I2Cert := (L 38)
private theorem ok_64_2_2 : checkEntry [1, 4, 8, 16] 2 2 c_64_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_3_0 : I2Cert := (L 35)
private theorem ok_64_3_0 : checkEntry [1, 4, 8, 16] 3 0 c_64_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_3_1 : I2Cert := (S 1 336271 (S 0 66263137 (E [47,35]) (L 1)) (E [43,43,39]))
private theorem ok_64_3_1 : checkEntry [1, 4, 8, 16] 3 1 c_64_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_3_2 : I2Cert := (L 3)
private theorem ok_64_3_2 : checkEntry [1, 4, 8, 16] 3 2 c_64_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_3_3 : I2Cert := (E [43,43,35])
private theorem ok_64_3_3 : checkEntry [1, 4, 8, 16] 3 3 c_64_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_4_0 : I2Cert := (S 2 336271 (S 2 275 (S 0 341 (L 38) (E [39,39])) (S 0 341 (L 38) (E [39,39]))) (E [15,39]))
private theorem ok_64_4_0 : checkEntry [1, 4, 8, 16] 4 0 c_64_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_4_4 : I2Cert := (S 2 264706145 (S 2 14666 (S 2 104 (E [15,44]) (S 0 341 (L 38) (S 3 341 (L 38) (E [46,15,45])))) (S 0 341 (E [46,36]) (S 3 341 (E [39,36]) (E [46,47,39])))) (S 0 341 (E [14,38]) (S 3 341 (E [46,38]) (E [46,46,39]))))
private theorem ok_64_4_4 : checkEntry [1, 4, 8, 16] 4 4 c_64_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_5_0 : I2Cert := (S 0 336271 (E [39,39]) (S 2 336271 (E [15,39]) (E [47,47,45])))
private theorem ok_64_5_0 : checkEntry [1, 4, 8, 16] 5 0 c_64_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_5_1 : I2Cert := (S 2 336271 (S 0 66263137 (S 0 6442 (S 2 275 (S 0 56 (S 0 4 (L 1) (S 3 341 (L 1) (L 1))) (S 3 341 (L 37) (E [15,45,45]))) (S 0 56 (S 0 4 (L 1) (S 3 341 (L 1) (L 1))) (S 3 341 (L 37) (E [15,45,45])))) (S 2 275 (S 3 341 (E [47,37]) (E [47,45,39])) (S 3 341 (E [47,37]) (S 1 341 (E [47,45,45]) (E [45,45,45,39]))))) (S 2 275 (S 3 341 (L 1) (L 1)) (S 3 341 (L 1) (L 1)))) (S 0 66263137 (S 0 6442 (E [47,45,39]) (E [47,15,15,47,39,39])) (L 1)))
private theorem ok_64_5_1 : checkEntry [1, 4, 8, 16] 5 1 c_64_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_5_4 : I2Cert := (S 0 336271 (S 2 264706145 (S 2 14666 (S 0 275 (S 2 104 (E [15,39]) (S 3 341 (L 37) (E [46,15,45]))) (S 2 104 (E [15,39]) (S 3 341 (L 37) (E [45,15,45])))) (S 0 275 (S 3 341 (L 37) (E [46,47,39])) (S 3 341 (L 37) (E [45,47,39])))) (S 0 275 (S 3 341 (E [15,15,7,45]) (E [46,47,15,47,45,45])) (S 3 341 (E [15,47,39,45]) (E [45,47,15,47,45,45])))) (E [45,45,39]))
private theorem ok_64_5_4 : checkEntry [1, 4, 8, 16] 5 4 c_64_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_5_5 : I2Cert := (S 0 66263137 (S 2 264706145 (S 0 6442 (S 2 14666 (L 68) (S 0 56 (S 0 4 (L 5) (E [15,15,15,47,39,39])) (E [47,15,15,15,45,39]))) (S 2 14666 (S 2 104 (E [47,45,39]) (E [47,15,15,47,39,39])) (S 3 341 (E [45,15,15,45,39,39]) (S 1 341 (E [13,15,15,13,37,5]) (E [45,15,45,45,15,45,39,39]))))) (S 0 6442 (E [45,15,15,45,39,39]) (S 3 341 (E [45,15,15,45,39,39]) (S 1 341 (E [13,15,15,45,37,37]) (S 2 12691 (E [45,15,45,45,15,45,39,39]) (E [15,45,15,45,47,15,15,39])))))) (S 2 264706145 (S 2 14666 (L 5) (S 3 341 (L 5) (S 1 341 (L 5) (L 5)))) (S 3 341 (E [39,15,15,45,39,39]) (S 1 341 (E [45,15,15,45,37,37]) (S 0 4505 (E [45,15,45,45,15,45,39,39]) (E [47,15,15,45,15,45,15,39]))))))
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
private def c_64_7_3 : I2Cert := (S 2 336271 (S 0 66263137 (E [43,43,39]) (L 35)) (S 0 66263137 (S 0 1576 (E [34,3,35,35,34,3,34,3]) (E [35,35,35,35,35,35,35,35])) (L 35)))
private theorem ok_64_7_3 : checkEntry [1, 4, 8, 16] 7 3 c_64_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_4 : I2Cert := (E [7,7,7])
private theorem ok_64_7_4 : checkEntry [1, 4, 8, 16] 7 4 c_64_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_5 : I2Cert := (S 1 336271 (S 0 66263137 (S 2 264706145 (S 0 6442 (E [45,47,39]) (S 1 275 (E [45,45,39]) (S 2 14666 (E [45,45,39]) (E [47,15,15,47,39,39])))) (E [45,15,47,47,39,39])) (L 5)) (S 0 66263137 (S 2 264706145 (S 0 6442 (S 0 7 (E [36,5,37,5]) (L 37)) (S 0 31 (E [37,5,5,5,5,37,5,5]) (L 37))) (L 37)) (L 37)))
private theorem ok_64_7_5 : checkEntry [1, 4, 8, 16] 7 5 c_64_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_6 : I2Cert := (S 0 336271 (E [39,39,39]) (S 2 264706145 (E [39,39,39,39]) (L 38)))
private theorem ok_64_7_6 : checkEntry [1, 4, 8, 16] 7 6 c_64_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_7_7 : I2Cert := (S 0 66263137 (S 2 264706145 (S 1 264706145 (S 0 6442 (S 2 16308 (S 1 16052 (L 39) (E [39,37,98,37,37,37,98,37])) (E [68,35,68,68,68,35,68,35])) (S 2 14666 (S 2 7 (E [39,35,39,35,68,35,68,35]) (L 68)) (S 1 511 (E [68,39,68,39,68,39,68,39]) (L 39)))) (S 0 555 (L 38) (L 39))) (L 68)) (S 2 264706145 (S 1 71436321 (L 37) (L 39)) (L 39)))
private theorem ok_64_7_7 : checkEntry [1, 4, 8, 16] 7 7 c_64_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_8_0 : I2Cert := (S 3 2690591 (S 3 1063 (S 0 341 (L 44) (E [46,43])) (S 0 341 (L 44) (S 2 341 (L 42) (E [47,47,46])))) (E [46,47]))
private theorem ok_64_8_0 : checkEntry [1, 4, 8, 16] 8 0 c_64_8_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_8_8 : I2Cert := (E [46,47])
private theorem ok_64_8_8 : checkEntry [1, 4, 8, 16] 8 8 c_64_8_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_9_0 : I2Cert := (S 3 2690591 (S 0 336271 (S 3 1063 (S 0 275 (E [46,45]) (E [45,43])) (S 0 275 (E [46,45]) (S 2 341 (L 41) (E [47,47,45])))) (S 3 1063 (S 2 341 (L 41) (E [15,13,45])) (S 2 341 (L 41) (E [15,13,45])))) (E [45,47]))
private theorem ok_64_9_0 : checkEntry [1, 4, 8, 16] 9 0 c_64_9_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_9_1 : I2Cert := (S 3 2690591 (S 0 66263137 (S 3 1063 (S 0 6442 (S 0 56 (S 0 4 (L 1) (S 2 341 (L 1) (L 1))) (S 2 341 (L 41) (E [15,13,45]))) (S 2 341 (S 1 341 (L 41) (E [15,45,43])) (S 1 341 (E [15,13,45]) (E [15,47,47,45])))) (S 0 6442 (S 0 56 (S 0 4 (L 1) (S 2 341 (L 1) (L 1))) (S 2 341 (E [15,43]) (E [15,13,45]))) (S 2 341 (S 1 341 (L 41) (E [15,45,43])) (S 1 341 (E [15,13,45]) (E [15,47,47,45]))))) (S 3 1063 (S 2 341 (L 1) (L 1)) (S 2 341 (L 1) (L 1)))) (S 0 66263137 (L 1) (L 1)))
private theorem ok_64_9_1 : checkEntry [1, 4, 8, 16] 9 1 c_64_9_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_9_8 : I2Cert := (E [41,47])
private theorem ok_64_9_8 : checkEntry [1, 4, 8, 16] 9 8 c_64_9_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_9_9 : I2Cert := (S 3 17591767073024 (S 0 66263137 (S 3 4190224 (S 0 6442 (L 72) (S 3 1864 (L 9) (E [15,15,45,45,15,15]))) (S 0 6442 (L 72) (L 72))) (L 9)) (S 0 66263137 (S 0 6442 (L 72) (S 2 341 (E [15,15,45,45,15,47]) (S 1 341 (E [15,15,13,13,15,47]) (S 3 1622983 (E [15,15,15,15,15,15,15,47]) (L 72))))) (S 2 341 (E [15,15,45,45,15,43]) (S 1 341 (E [15,15,13,13,15,45]) (S 3 1622983 (E [15,15,15,15,15,15,15,43]) (L 41))))))
private theorem ok_64_9_9 : checkEntry [1, 4, 8, 16] 9 9 c_64_9_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_10_0 : I2Cert := (E [46,42])
private theorem ok_64_10_0 : checkEntry [1, 4, 8, 16] 10 0 c_64_10_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_10_2 : I2Cert := (E [15,42])
private theorem ok_64_10_2 : checkEntry [1, 4, 8, 16] 10 2 c_64_10_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_10_8 : I2Cert := (E [14,15])
private theorem ok_64_10_8 : checkEntry [1, 4, 8, 16] 10 8 c_64_10_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_10_10 : I2Cert := (S 1 131071 (E [42,42,42]) (E [42,42,42]))
private theorem ok_64_10_10 : checkEntry [1, 4, 8, 16] 10 10 c_64_10_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_0 : I2Cert := (E [43,43,43])
private theorem ok_64_11_0 : checkEntry [1, 4, 8, 16] 11 0 c_64_11_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_1 : I2Cert := (S 3 2690591 (E [15,11,11]) (E [15,11,11]))
private theorem ok_64_11_1 : checkEntry [1, 4, 8, 16] 11 1 c_64_11_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_2 : I2Cert := (E [15,11,11])
private theorem ok_64_11_2 : checkEntry [1, 4, 8, 16] 11 2 c_64_11_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_3 : I2Cert := (S 3 2690591 (S 0 66263137 (S 1 264706145 (E [47,47,43]) (L 35)) (L 35)) (S 0 66263137 (S 1 264706145 (E [35,35,35,35,35,35,35,35]) (L 35)) (L 35)))
private theorem ok_64_11_3 : checkEntry [1, 4, 8, 16] 11 3 c_64_11_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_8 : I2Cert := (L 40)
private theorem ok_64_11_8 : checkEntry [1, 4, 8, 16] 11 8 c_64_11_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_9 : I2Cert := (S 3 17574938803683 (L 40) (S 0 131071 (E [9,1,1,1,1,1]) (L 1)))
private theorem ok_64_11_9 : checkEntry [1, 4, 8, 16] 11 9 c_64_11_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_10 : I2Cert := (S 3 17566315314400 (L 42) (S 1 63 (E [10,2,2,2,2,2]) (L 34)))
private theorem ok_64_11_10 : checkEntry [1, 4, 8, 16] 11 10 c_64_11_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_11_11 : I2Cert := (S 3 17591767073024 (S 3 4188050 (S 0 4261921 (L 74) (L 43)) (S 0 2097151 (E [106,35,43,67,106,35,106,35]) (S 0 2 (L 34) (L 35)))) (S 3 799 (S 0 79759360 (E [43,35,43,35,106,35,106,35]) (E [43,43,35,43,43,35,43,43,35,43,43,35])) (S 1 71436321 (L 41) (L 106))))
private theorem ok_64_11_11 : checkEntry [1, 4, 8, 16] 11 11 c_64_11_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_12_0 : I2Cert := (E [46,44])
private theorem ok_64_12_0 : checkEntry [1, 4, 8, 16] 12 0 c_64_12_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_12_4 : I2Cert := (S 3 2690591 (S 2 264706145 (S 3 1063 (S 2 14666 (S 0 7 (E [46,46]) (E [46,47,45])) (S 0 341 (E [15,44]) (E [14,15,45]))) (S 2 14666 (S 0 7 (E [46,44]) (E [46,47,45])) (S 0 341 (E [46,44]) (E [14,15,45])))) (S 3 1063 (S 0 341 (E [15,15,14,46]) (E [14,14,15,15,15,45])) (S 0 7 (E [47,46,44,46]) (E [47,46,47,47,47,45])))) (E [46,47,46]))
private theorem ok_64_12_4 : checkEntry [1, 4, 8, 16] 12 4 c_64_12_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_12_8 : I2Cert := (E [46,47])
private theorem ok_64_12_8 : checkEntry [1, 4, 8, 16] 12 8 c_64_12_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_12_12 : I2Cert := (S 1 255 (S 1 15 (S 3 17566315183328 (L 12) (S 2 4095 (E [4,4,12,4,4,4]) (L 36))) (S 0 63 (S 3 17566315183328 (L 12) (S 2 65535 (E [4,4,12,4,4,4]) (L 36))) (S 3 17566315183328 (L 12) (S 2 4095 (E [4,4,4,4,12,4,4,4]) (L 36))))) (S 3 17566315314400 (L 44) (S 2 2047 (E [4,4,12,4,4,4]) (L 36))))
private theorem ok_64_12_12 : checkEntry [1, 4, 8, 16] 12 12 c_64_12_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_0 : I2Cert := (E [13,13,45])
private theorem ok_64_13_0 : checkEntry [1, 4, 8, 16] 13 0 c_64_13_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_1 : I2Cert := (S 3 2690591 (S 2 336271 (S 0 66263137 (S 3 1063 (S 0 6442 (E [15,13,45]) (S 2 275 (S 1 341 (E [15,13,13]) (E [15,15,15,45])) (E [15,45,45]))) (E [15,45,45])) (L 1)) (S 0 66263137 (S 3 1063 (S 0 6442 (E [15,15,45]) (E [15,15,15,15,45,45])) (S 0 6442 (E [15,15,45]) (E [15,15,15,15,45,45]))) (L 1))) (S 2 336271 (S 0 66263137 (L 1) (L 1)) (S 0 66263137 (S 0 6442 (L 33) (L 1)) (L 1))))
private theorem ok_64_13_1 : checkEntry [1, 4, 8, 16] 13 1 c_64_13_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_4 : I2Cert := (S 3 2690591 (S 0 336271 (E [45,47,45]) (S 2 264706145 (E [47,15,45]) (E [15,15,15,15,15,45]))) (S 0 336271 (E [45,47,45]) (S 2 264706145 (E [47,47,15,45]) (L 4))))
private theorem ok_64_13_4 : checkEntry [1, 4, 8, 16] 13 4 c_64_13_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_5 : I2Cert := (S 3 2690591 (S 0 66263137 (S 2 264706145 (S 3 1063 (S 0 6442 (S 2 14666 (L 100) (S 0 56 (S 0 4 (L 5) (E [15,15,15,15,45,45])) (E [15,15,15,15,45,45]))) (S 2 14666 (S 2 104 (L 5) (E [15,15,15,15,45,45])) (S 1 341 (E [15,15,15,15,45,45]) (E [15,15,47,47,15,15,45,45])))) (S 0 6442 (S 2 14666 (L 100) (S 0 56 (S 0 4 (L 5) (E [15,15,15,15,45,45])) (E [15,15,15,15,45,45]))) (S 2 14666 (S 2 104 (L 5) (E [15,15,15,15,45,45])) (S 1 341 (E [15,15,15,15,45,45]) (E [15,15,47,47,15,15,45,45]))))) (S 3 1063 (S 0 6442 (E [15,15,15,15,15,45]) (S 1 341 (E [15,15,15,15,15,45]) (E [15,15,15,13,15,15,15,45]))) (S 0 6442 (L 5) (S 1 341 (E [15,15,15,15,15,45]) (E [15,47,15,45,15,15,15,45]))))) (S 2 264706145 (S 3 1063 (S 2 14666 (L 5) (S 1 341 (L 5) (L 5))) (S 2 14666 (L 5) (S 1 341 (L 5) (L 5)))) (L 5))) (S 0 66263137 (S 2 264706145 (S 0 6442 (S 2 14666 (S 2 1 (L 96) (L 100)) (L 100)) (S 2 14666 (S 2 1 (L 96) (L 100)) (L 100))) (S 0 6442 (L 100) (L 37))) (S 2 264706145 (S 2 14666 (L 69) (L 5)) (L 5))))
private theorem ok_64_13_5 : checkEntry [1, 4, 8, 16] 13 5 c_64_13_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_8 : I2Cert := (S 3 13220010394399 (L 32) (L 8))
private theorem ok_64_13_8 : checkEntry [1, 4, 8, 16] 13 8 c_64_13_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_9 : I2Cert := (S 3 17591767073024 (S 2 336271 (S 0 66263137 (S 3 4190224 (L 104) (S 0 6442 (L 104) (L 104))) (L 41)) (S 2 955 (L 104) (E [9,104,9,104,9,104,9,108]))) (S 3 4194019 (L 104) (S 0 8388607 (E [41,9,9,9,9,65]) (L 33))))
private theorem ok_64_13_9 : checkEntry [1, 4, 8, 16] 13 9 c_64_13_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_12 : I2Cert := (S 3 17566315183328 (L 76) (S 2 262143 (E [12,4,12,4,12,4]) (L 68)))
private theorem ok_64_13_12 : checkEntry [1, 4, 8, 16] 13 12 c_64_13_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_13_13 : I2Cert := (S 3 17591767073024 (S 0 66263137 (S 2 264706145 (S 3 4190224 (S 2 13128 (E [76,76,76,76]) (E [76,76,76,76,76,76,76,76])) (S 0 6442 (S 2 127 (E [76,76,76,76,76,76,76,76,76,76,76,76]) (L 76)) (S 2 127 (E [76,76,76,76,76,76,76,76]) (L 76)))) (L 76)) (S 3 1054829 (L 68) (L 76))) (S 0 66263137 (S 3 287 (E [76,68,76,68,76,68,76,68]) (L 76)) (S 2 264706145 (S 2 511 (E [76,76,76,76,76,76,76,76]) (L 76)) (S 1 341 (L 76) (S 3 1622983 (L 76) (S 2 15 (L 76) (L 76)))))))
private theorem ok_64_13_13 : checkEntry [1, 4, 8, 16] 13 13 c_64_13_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_0 : I2Cert := (E [46,46,46])
private theorem ok_64_14_0 : checkEntry [1, 4, 8, 16] 14 0 c_64_14_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_2 : I2Cert := (E [47,46,46])
private theorem ok_64_14_2 : checkEntry [1, 4, 8, 16] 14 2 c_64_14_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_4 : I2Cert := (E [14,15,14])
private theorem ok_64_14_4 : checkEntry [1, 4, 8, 16] 14 4 c_64_14_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_6 : I2Cert := (S 3 2690591 (S 2 264706145 (S 1 264706145 (E [47,47,46]) (E [47,15,15,47,47,46])) (L 38)) (S 2 264706145 (S 1 264706145 (E [46,47,47,46]) (L 38)) (L 38)))
private theorem ok_64_14_6 : checkEntry [1, 4, 8, 16] 14 6 c_64_14_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_8 : I2Cert := (S 1 520127 (L 72) (E [8,10,8,10,8,42]))
private theorem ok_64_14_8 : checkEntry [1, 4, 8, 16] 14 8 c_64_14_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_10 : I2Cert := (S 3 17566315314401 (L 42) (S 1 63 (E [10,2,2,2,2,2]) (L 34)))
private theorem ok_64_14_10 : checkEntry [1, 4, 8, 16] 14 10 c_64_14_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_12 : I2Cert := (S 3 17566315183328 (L 44) (S 2 262143 (E [12,36,44,36,12,36]) (L 36)))
private theorem ok_64_14_12 : checkEntry [1, 4, 8, 16] 14 12 c_64_14_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_14_14 : I2Cert := (S 3 17591767073024 (S 3 3151981 (S 2 264107998 (S 1 31 (L 38) (L 70)) (S 1 262143 (E [34,34,38,34,34,34,34,34]) (L 34))) (S 2 264107998 (L 78) (S 1 3 (L 40) (L 74)))) (S 3 799 (S 1 214042624 (S 1 7 (E [44,38,44,38,44,38,44,38]) (E [46,38,14,38,46,38,46,38])) (E [46,46,70,46,46,70,46,46,70,46,46,70])) (S 2 71436321 (L 74) (S 1 31 (L 46) (L 46)))))
private theorem ok_64_14_14 : checkEntry [1, 4, 8, 16] 14 14 c_64_14_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_0 : I2Cert := (S 3 2690591 (E [111,111,111,143]) (E [143,143,143,143]))
private theorem ok_64_15_0 : checkEntry [1, 4, 8, 16] 15 0 c_64_15_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_64_15_1 := fastProfs (nonaffMask [1, 4, 8, 16]) (slotsMaskOf [1, 4, 8, 16] 15) (slotsMaskOf [1, 4, 8, 16] 1)
private def cur_64_15_1_0 := partCur [1, 4, 8, 16] 15 1
private def cur_64_15_1_2 := splitIn cur_64_15_1_0 3 2690591
private def sub_64_15_1_3 : I2Cert := (S 2 336271 (S 1 336271 (E [47,47,47,45]) (S 0 66263137 (E [47,47,47,43]) (L 1))) (S 1 336271 (S 0 66263137 (E [47,47,47,45]) (L 1)) (S 0 66263137 (E [47,47,47,39]) (L 1))))
private theorem ok_sub_64_15_1_3 : checkI2Cert booksS2 bp_64_15_1 [1, 4, 8, 16] cur_64_15_1_2 sub_64_15_1_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_1_5 := splitOut cur_64_15_1_0 3 2690591
private def cur_64_15_1_6 := splitIn cur_64_15_1_5 2 336271
private def sub_64_15_1_7 : I2Cert := (S 1 336271 (S 0 66263137 (L 33) (L 1)) (S 0 66263137 (S 0 6442 (L 33) (L 33)) (L 1)))
private theorem ok_sub_64_15_1_7 : checkI2Cert booksS2 bp_64_15_1 [1, 4, 8, 16] cur_64_15_1_6 sub_64_15_1_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_1_9 := splitOut cur_64_15_1_5 2 336271
private def cur_64_15_1_10 := splitIn cur_64_15_1_9 1 336271
private def sub_64_15_1_11 : I2Cert := (S 0 66263137 (S 0 6442 (L 33) (L 33)) (L 1))
private theorem ok_sub_64_15_1_11 : checkI2Cert booksS2 bp_64_15_1 [1, 4, 8, 16] cur_64_15_1_10 sub_64_15_1_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_1_13 := splitOut cur_64_15_1_9 1 336271
private def cur_64_15_1_14 := splitIn cur_64_15_1_13 0 66263137
private def sub_64_15_1_15 : I2Cert := (S 0 6442 (S 0 56 (S 3 1329 (S 0 4 (L 1) (L 1)) (S 0 4 (L 1) (L 1))) (L 32)) (S 3 1329 (L 33) (S 3 11 (L 33) (S 2 665 (L 33) (S 1 665 (L 33) (S 3 4 (L 33) (S 2 17 (L 33) (L 33))))))))
private theorem ok_sub_64_15_1_15 : checkI2Cert booksS2 bp_64_15_1 [1, 4, 8, 16] cur_64_15_1_14 sub_64_15_1_15 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_1_17 := splitOut cur_64_15_1_13 0 66263137
private def sub_64_15_1_18 : I2Cert := (S 3 1329 (S 2 665 (L 1) (S 1 665 (L 1) (S 0 4505 (S 2 17 (L 1) (S 1 17 (L 1) (L 1))) (L 1)))) (S 3 11 (S 2 665 (L 1) (S 1 665 (L 1) (S 0 4505 (S 2 17 (L 1) (S 1 17 (L 1) (S 1 2 (L 1) (L 1)))) (L 1)))) (S 2 665 (L 1) (S 1 665 (L 1) (S 0 4505 (S 3 4 (L 1) (S 2 17 (S 1 17 (E [15,15,15,47,15,47,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (L 1))) (S 3 4 (L 1) (S 2 17 (E [15,15,15,15,15,15,15,47]) (L 1))))))))
private theorem ok_sub_64_15_1_18 : checkI2Cert booksS2 bp_64_15_1 [1, 4, 8, 16] cur_64_15_1_17 sub_64_15_1_18 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_64_15_1 : I2Cert := (S 3 2690591 sub_64_15_1_3 (S 2 336271 sub_64_15_1_7 (S 1 336271 sub_64_15_1_11 (S 0 66263137 sub_64_15_1_15 sub_64_15_1_18))))
private theorem ok_64_15_1 : checkEntry [1, 4, 8, 16] 15 1 c_64_15_1 = true := (checkI2Cert_S ok_sub_64_15_1_3 (checkI2Cert_S ok_sub_64_15_1_7 (checkI2Cert_S ok_sub_64_15_1_11 (checkI2Cert_S ok_sub_64_15_1_15 ok_sub_64_15_1_18))))
private def c_64_15_2 : I2Cert := (S 3 2690591 (E [47,47,47,39]) (S 0 336271 (E [47,47,47,46]) (S 2 336271 (E [47,47,47,43]) (S 1 264706145 (S 1 13130 (E [47,47,47,47]) (L 34)) (L 2)))))
private theorem ok_64_15_2 : checkEntry [1, 4, 8, 16] 15 2 c_64_15_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_3 : I2Cert := (S 3 2690591 (S 0 4261921 (L 34) (L 35)) (S 2 336271 (S 0 66263137 (S 1 264706145 (S 0 6442 (S 0 1 (L 34) (E [35,35,35,35,35,35,35,35])) (S 0 1 (L 34) (L 35))) (L 35)) (L 35)) (S 0 66263137 (S 1 264706145 (S 0 6442 (S 1 13130 (S 0 7 (E [34,33,35,33,34,33,34,33]) (L 35)) (E [35,35,35,35,35,35,35,35,35,35,35,35])) (S 1 13130 (S 0 7 (E [34,35,3,35,3,35,3,35]) (L 35)) (E [35,35,35,35,35,35,35,35,35,35,35,35]))) (S 0 6442 (L 35) (L 35))) (S 1 264706145 (S 1 13130 (L 35) (L 35)) (L 35)))))
private theorem ok_64_15_3 : checkEntry [1, 4, 8, 16] 15 3 c_64_15_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_4 : I2Cert := (S 3 2690591 (E [47,47,47,39]) (S 0 336271 (S 1 336271 (E [47,47,47,46]) (S 2 264706145 (E [47,47,47,46]) (L 4))) (S 1 336271 (S 2 264706145 (E [47,47,47,45]) (L 4)) (S 2 264706145 (S 2 14666 (S 3 1329 (L 36) (S 2 104 (L 4) (L 36))) (L 36)) (S 3 1329 (L 4) (S 3 11 (L 4) (S 0 651 (E [15,47,15,47,15,15,15,46]) (S 1 665 (E [15,15,15,15,15,15,15,47]) (S 2 12691 (S 3 4 (L 4) (S 1 17 (L 4) (L 4))) (L 4))))))))))
private theorem ok_64_15_4 : checkEntry [1, 4, 8, 16] 15 4 c_64_15_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_64_15_5 := fastProfs (nonaffMask [1, 4, 8, 16]) (slotsMaskOf [1, 4, 8, 16] 15) (slotsMaskOf [1, 4, 8, 16] 5)
private def cur_64_15_5_0 := partCur [1, 4, 8, 16] 15 5
private def cur_64_15_5_2 := splitIn cur_64_15_5_0 3 2690591
private def sub_64_15_5_3 : I2Cert := (S 1 336271 (S 0 66263137 (S 2 264706145 (S 3 1063 (E [47,45,47,39]) (S 0 6442 (L 96) (S 1 275 (S 2 14666 (E [47,47,47,45]) (E [47,15,47,47,15,15,45,45])) (S 2 14666 (S 2 104 (L 37) (L 68)) (E [47,15,47,47,15,47,45,45]))))) (S 3 1063 (E [15,47,15,47,15,15,15,45]) (L 37))) (S 2 264706145 (L 37) (L 5))) (S 0 66263137 (S 2 264706145 (S 3 1063 (S 1 667 (L 96) (E [98,37,98,37,98,37,98,37])) (S 0 6442 (S 0 7 (E [36,36,37,36]) (L 37)) (S 2 14666 (S 0 31 (E [37,37,37,37,37,37,37,37]) (L 37)) (E [37,5,5,37,5,5,37,5,37,37,5,5])))) (S 3 1063 (L 37) (S 0 6442 (L 37) (L 37)))) (S 2 264706145 (L 37) (L 5))))
private theorem ok_sub_64_15_5_3 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_2 sub_64_15_5_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_5 := splitOut cur_64_15_5_0 3 2690591
private def cur_64_15_5_6 := splitIn cur_64_15_5_5 1 336271
private def sub_64_15_5_7 : I2Cert := (S 0 66263137 (S 2 264706145 (S 0 6442 (S 1 275 (S 0 7 (E [36,5,5,5,37,5,5,5]) (L 37)) (S 2 14666 (S 0 7 (E [36,5,36,5,37,37,36,5]) (L 37)) (E [37,37,5,37,37,5,37,37,5,37,37,5]))) (S 1 275 (S 0 1 (L 36) (L 37)) (S 2 14666 (S 0 31 (E [37,37,37,37,37,37,37,37]) (L 37)) (E [37,5,5,37,5,5,37,37,5,37,5,5])))) (S 0 6442 (L 37) (L 37))) (S 2 264706145 (S 1 275 (L 37) (S 2 14666 (L 37) (L 37))) (L 5)))
private theorem ok_sub_64_15_5_7 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_6 sub_64_15_5_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_9 := splitOut cur_64_15_5_5 1 336271
private def cur_64_15_5_10 := splitIn cur_64_15_5_9 0 66263137
private def cur_64_15_5_11 := splitIn cur_64_15_5_10 2 264706145
private def sub_64_15_5_12 : I2Cert := (S 0 6442 (S 2 14666 (S 0 56 (S 3 1329 (S 2 104 (L 5) (L 37)) (S 2 104 (L 37) (L 37))) (S 2 7 (E [4,1,1,4,1,1,4,1,1,4,1,1]) (L 36))) (S 0 56 (S 3 1329 (S 0 4 (L 37) (L 37)) (S 0 4 (L 37) (L 37))) (E [36,5,5,5,5,5,5,37,5,5,5,5]))) (S 2 14666 (S 3 1329 (S 2 104 (L 37) (E [37,37,5,37,37,5,37,37,5,37,37,5])) (S 2 104 (S 0 1 (L 36) (L 37)) (S 0 109 (E [68,37,5,37,37,5,37,37,5,37,37,5]) (L 37)))) (S 3 1329 (E [37,37,5,37,37,5,37,37,5,37,37,5]) (S 3 11 (E [37,37,5,37,37,5,37,37,5,37,37,5]) (S 1 665 (E [37,5,5,37,5,5,37,37,5,37,5,5]) (S 3 4 (E [37,5,37,5,37,5,37,5,37,5,37,5,37,5,37,5]) (S 1 17 (S 2 41 (S 0 37 (E [37,5,5,37,5,5,37,13,5,37,5,5]) (S 3 2 (L 37) (S 1 1 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (L 37)))) (L 37)) (E [37,5,37,5,37,5,37,5,37,5,37,5,37,5,37,5]))))))))
private theorem ok_sub_64_15_5_12 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_11 sub_64_15_5_12 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_14 := splitOut cur_64_15_5_10 2 264706145
private def cur_64_15_5_15 := splitIn cur_64_15_5_14 0 6442
private def sub_64_15_5_16 : I2Cert := (S 0 56 (S 3 1329 (S 0 4 (L 5) (L 5)) (S 0 4 (L 5) (L 5))) (L 36))
private theorem ok_sub_64_15_5_16 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_15 sub_64_15_5_16 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_18 := splitOut cur_64_15_5_14 0 6442
private def cur_64_15_5_19 := splitIn cur_64_15_5_18 3 1329
private def sub_64_15_5_20 : I2Cert := (S 1 665 (L 37) (S 2 12691 (S 1 17 (S 3 24 (L 37) (L 37)) (S 3 24 (L 37) (L 37))) (S 1 17 (S 3 24 (L 37) (L 37)) (S 3 24 (L 37) (S 1 2 (L 37) (S 2 98 (S 0 37 (L 36) (S 3 2 (L 5) (S 3 1 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (L 5)))) (L 37)))))))
private theorem ok_sub_64_15_5_20 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_19 sub_64_15_5_20 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_22 := splitOut cur_64_15_5_18 3 1329
private def cur_64_15_5_23 := splitIn cur_64_15_5_22 3 11
private def sub_64_15_5_24 : I2Cert := (S 1 665 (L 37) (S 2 12691 (S 1 17 (S 0 37 (L 36) (S 3 1 (L 5) (S 2 97 (L 5) (L 5)))) (S 1 2 (L 37) (S 0 37 (L 37) (S 3 1 (S 2 97 (L 5) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (L 5))))) (S 1 17 (L 37) (S 1 2 (L 37) (S 2 98 (S 0 37 (L 36) (S 3 1 (L 5) (L 5))) (L 37))))))
private theorem ok_sub_64_15_5_24 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_23 sub_64_15_5_24 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_26 := splitOut cur_64_15_5_22 3 11
private def sub_64_15_5_27 : I2Cert := (S 1 665 (L 37) (S 2 12691 (S 3 4 (L 37) (S 1 17 (S 0 37 (L 37) (S 2 97 (S 3 2 (L 5) (L 5)) (L 5))) (L 37))) (S 3 4 (L 37) (S 1 17 (S 2 98 (S 0 37 (L 37) (S 3 2 (L 5) (S 1 1 (L 5) (L 5)))) (L 37)) (L 37)))))
private theorem ok_sub_64_15_5_27 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_26 sub_64_15_5_27 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_29 := splitOut cur_64_15_5_9 0 66263137
private def cur_64_15_5_30 := splitIn cur_64_15_5_29 2 264706145
private def cur_64_15_5_31 := splitIn cur_64_15_5_30 2 14666
private def sub_64_15_5_32 : I2Cert := (S 3 1329 (S 2 104 (L 5) (L 37)) (S 2 104 (L 37) (L 37)))
private theorem ok_sub_64_15_5_32 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_31 sub_64_15_5_32 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_34 := splitOut cur_64_15_5_30 2 14666
private def cur_64_15_5_35 := splitIn cur_64_15_5_34 3 1329
private def sub_64_15_5_36 : I2Cert := (S 1 665 (L 37) (S 0 4505 (S 1 17 (L 37) (S 3 24 (L 37) (L 37))) (L 37)))
private theorem ok_sub_64_15_5_36 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_35 sub_64_15_5_36 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_38 := splitOut cur_64_15_5_34 3 1329
private def sub_64_15_5_39 : I2Cert := (S 3 11 (S 1 665 (L 37) (S 0 4505 (S 1 17 (S 2 41 (S 3 1 (L 37) (S 0 13 (L 37) (S 1 1 (L 37) (L 37)))) (L 5)) (S 1 2 (L 37) (S 2 41 (S 3 1 (S 0 13 (E [15,15,15,15,15,15,15,15,15,15,15,47]) (S 1 2 (L 37) (L 37))) (L 37)) (L 5)))) (L 37))) (S 1 665 (L 37) (S 0 4505 (S 3 4 (L 37) (S 1 17 (S 2 41 (S 0 13 (L 37) (S 3 2 (L 37) (S 1 1 (L 37) (L 37)))) (L 5)) (L 37))) (S 3 4 (L 37) (S 1 17 (L 37) (L 37))))))
private theorem ok_sub_64_15_5_39 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_38 sub_64_15_5_39 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_41 := splitOut cur_64_15_5_29 2 264706145
private def cur_64_15_5_42 := splitIn cur_64_15_5_41 3 1329
private def cur_64_15_5_43 := splitIn cur_64_15_5_42 1 665
private def sub_64_15_5_44 : I2Cert := (L 5)
private theorem ok_sub_64_15_5_44 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_43 sub_64_15_5_44 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_46 := splitOut cur_64_15_5_42 1 665
private def cur_64_15_5_47 := splitIn cur_64_15_5_46 0 4505
private def sub_64_15_5_48 : I2Cert := (S 2 12691 (S 1 17 (S 3 24 (L 5) (S 3 2 (L 5) (S 2 97 (L 5) (L 5)))) (S 3 24 (L 5) (S 1 2 (L 5) (S 3 2 (L 5) (S 2 97 (S 0 13 (L 5) (S 3 1 (L 5) (L 5))) (L 5)))))) (S 1 17 (S 3 24 (L 5) (S 2 98 (S 3 2 (L 5) (S 0 13 (L 5) (S 3 1 (L 5) (L 5)))) (L 5))) (S 3 24 (L 5) (S 1 2 (L 5) (S 2 98 (S 3 2 (L 5) (S 0 13 (L 5) (S 3 1 (L 5) (L 5)))) (L 5))))))
private theorem ok_sub_64_15_5_48 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_47 sub_64_15_5_48 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_50 := splitOut cur_64_15_5_46 0 4505
private def sub_64_15_5_51 : I2Cert := (S 2 12691 (S 1 17 (S 3 24 (L 5) (L 5)) (S 3 24 (L 5) (S 0 97 (S 1 2 (L 5) (S 3 2 (L 5) (S 2 97 (L 5) (L 5)))) (L 5)))) (S 1 17 (L 5) (L 5)))
private theorem ok_sub_64_15_5_51 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_50 sub_64_15_5_51 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_53 := splitOut cur_64_15_5_41 3 1329
private def cur_64_15_5_54 := splitIn cur_64_15_5_53 3 11
private def cur_64_15_5_55 := splitIn cur_64_15_5_54 1 665
private def sub_64_15_5_56 : I2Cert := (L 5)
private theorem ok_sub_64_15_5_56 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_55 sub_64_15_5_56 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_58 := splitOut cur_64_15_5_54 1 665
private def cur_64_15_5_59 := splitIn cur_64_15_5_58 0 4505
private def sub_64_15_5_60 : I2Cert := (S 2 12691 (S 1 17 (S 3 1 (S 2 97 (L 5) (L 5)) (S 2 97 (S 0 13 (L 5) (S 1 1 (L 5) (L 5))) (L 5))) (S 1 2 (L 5) (S 3 1 (S 2 97 (S 0 13 (L 5) (S 1 2 (L 5) (L 5))) (L 5)) (L 5)))) (S 1 17 (S 2 98 (S 3 1 (S 0 13 (L 5) (S 1 1 (E [15,15,15,15,15,47,15,15,15,15,15,47]) (L 5))) (S 0 13 (L 5) (S 1 1 (L 5) (L 5)))) (L 5)) (S 1 2 (L 5) (S 2 98 (S 3 1 (S 0 13 (L 5) (S 1 2 (L 5) (L 5))) (L 5)) (L 5)))))
private theorem ok_sub_64_15_5_60 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_59 sub_64_15_5_60 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_62 := splitOut cur_64_15_5_58 0 4505
private def sub_64_15_5_63 : I2Cert := (S 2 12691 (S 1 17 (S 0 97 (S 3 1 (L 5) (S 2 97 (L 5) (L 5))) (L 5)) (S 0 97 (S 1 2 (L 5) (S 3 1 (L 5) (L 5))) (L 5))) (S 1 17 (L 5) (S 0 97 (S 1 2 (L 5) (S 2 98 (S 3 1 (L 5) (L 5)) (L 5))) (L 5))))
private theorem ok_sub_64_15_5_63 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_62 sub_64_15_5_63 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_65 := splitOut cur_64_15_5_53 3 11
private def cur_64_15_5_66 := splitIn cur_64_15_5_65 1 665
private def sub_64_15_5_67 : I2Cert := (L 5)
private theorem ok_sub_64_15_5_67 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_66 sub_64_15_5_67 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_69 := splitOut cur_64_15_5_65 1 665
private def cur_64_15_5_70 := splitIn cur_64_15_5_69 0 4505
private def sub_64_15_5_71 : I2Cert := (S 2 12691 (S 3 4 (L 5) (S 1 17 (S 2 97 (S 0 13 (S 3 2 (L 5) (S 0 1 (L 5) (S 1 1 (L 5) (L 5)))) (S 3 2 (L 5) (S 1 1 (L 5) (L 5)))) (S 0 13 (L 5) (S 3 2 (L 5) (L 5)))) (L 5))) (S 3 4 (L 5) (S 1 17 (S 2 98 (S 0 13 (L 5) (S 3 2 (L 5) (S 1 1 (L 5) (L 5)))) (L 5)) (L 5))))
private theorem ok_sub_64_15_5_71 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_70 sub_64_15_5_71 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_5_73 := splitOut cur_64_15_5_69 0 4505
private def sub_64_15_5_74 : I2Cert := (S 2 12691 (S 3 4 (L 5) (S 1 17 (S 0 97 (S 2 97 (S 3 2 (L 5) (S 1 1 (L 5) (L 5))) (L 5)) (S 2 97 (L 5) (L 5))) (L 5))) (S 3 4 (L 5) (S 1 17 (S 0 97 (S 2 98 (S 3 2 (L 5) (S 1 1 (L 5) (L 5))) (L 5)) (L 5)) (L 5))))
private theorem ok_sub_64_15_5_74 : checkI2Cert booksS2 bp_64_15_5 [1, 4, 8, 16] cur_64_15_5_73 sub_64_15_5_74 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_64_15_5 : I2Cert := (S 3 2690591 sub_64_15_5_3 (S 1 336271 sub_64_15_5_7 (S 0 66263137 (S 2 264706145 sub_64_15_5_12 (S 0 6442 sub_64_15_5_16 (S 3 1329 sub_64_15_5_20 (S 3 11 sub_64_15_5_24 sub_64_15_5_27)))) (S 2 264706145 (S 2 14666 sub_64_15_5_32 (S 3 1329 sub_64_15_5_36 sub_64_15_5_39)) (S 3 1329 (S 1 665 sub_64_15_5_44 (S 0 4505 sub_64_15_5_48 sub_64_15_5_51)) (S 3 11 (S 1 665 sub_64_15_5_56 (S 0 4505 sub_64_15_5_60 sub_64_15_5_63)) (S 1 665 sub_64_15_5_67 (S 0 4505 sub_64_15_5_71 sub_64_15_5_74))))))))
private theorem ok_64_15_5 : checkEntry [1, 4, 8, 16] 15 5 c_64_15_5 = true := (checkI2Cert_S ok_sub_64_15_5_3 (checkI2Cert_S ok_sub_64_15_5_7 (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_5_12 (checkI2Cert_S ok_sub_64_15_5_16 (checkI2Cert_S ok_sub_64_15_5_20 (checkI2Cert_S ok_sub_64_15_5_24 ok_sub_64_15_5_27)))) (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_5_32 (checkI2Cert_S ok_sub_64_15_5_36 ok_sub_64_15_5_39)) (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_5_44 (checkI2Cert_S ok_sub_64_15_5_48 ok_sub_64_15_5_51)) (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_5_56 (checkI2Cert_S ok_sub_64_15_5_60 ok_sub_64_15_5_63)) (checkI2Cert_S ok_sub_64_15_5_67 (checkI2Cert_S ok_sub_64_15_5_71 ok_sub_64_15_5_74))))))))
private def c_64_15_6 : I2Cert := (S 3 2690591 (S 1 71436321 (L 36) (L 38)) (S 0 336271 (S 2 264706145 (S 1 264706145 (S 2 14666 (S 1 13128 (E [38,38,38,38]) (E [38,38,38,38,38,38,38,38])) (E [38,38,38,38,38,38,38,38])) (L 38)) (L 38)) (S 2 264706145 (S 1 264706145 (S 2 14666 (S 1 13130 (S 1 7 (E [36,36,36,36,38,38,36,36]) (L 38)) (S 0 955 (E [38,38,38,38,38,38,38,38]) (E [38,38,38,38,38,38,38,38,39,38,38,38]))) (S 1 13130 (S 0 667 (E [38,38,38,38,38,38,38,38]) (E [38,38,39,38,39,38,38,38])) (E [38,38,38,38,38,38,38,38,38,38,38,38]))) (S 2 14666 (L 38) (L 38))) (S 1 264706145 (S 1 13130 (L 38) (L 38)) (L 6)))))
private theorem ok_64_15_6 : checkEntry [1, 4, 8, 16] 15 6 c_64_15_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_64_15_7 := fastProfs (nonaffMask [1, 4, 8, 16]) (slotsMaskOf [1, 4, 8, 16] 15) (slotsMaskOf [1, 4, 8, 16] 7)
private def cur_64_15_7_0 := partCur [1, 4, 8, 16] 15 7
private def cur_64_15_7_2 := splitIn cur_64_15_7_0 3 2690591
private def sub_64_15_7_3 : I2Cert := (S 0 66263137 (S 2 264706145 (S 1 264706145 (S 0 4904 (S 2 16052 (L 68) (S 2 15 (S 1 511 (E [39,35,68,35,68,35,68,35]) (L 35)) (L 64))) (S 2 16052 (L 68) (S 0 3 (E [34,35,7,35,7,35,7,35]) (L 35)))) (S 2 16052 (L 39) (S 0 3 (L 34) (L 35)))) (L 68)) (S 0 15 (S 1 71436321 (L 37) (L 39)) (S 2 264107998 (L 39) (S 0 15 (L 35) (L 35)))))
private theorem ok_sub_64_15_7_3 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_2 sub_64_15_7_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_5 := splitOut cur_64_15_7_0 3 2690591
private def cur_64_15_7_6 := splitIn cur_64_15_7_5 0 66263137
private def cur_64_15_7_7 := splitIn cur_64_15_7_6 2 264706145
private def sub_64_15_7_8 : I2Cert := (S 1 264706145 (S 0 6442 (S 2 14666 (S 1 13130 (S 0 56 (S 3 1329 (S 2 7 (L 35) (L 39)) (S 2 104 (S 1 1 (L 37) (L 39)) (S 1 15 (E [7,37,39,37,39,37,39,37,39,37,39,37,39,37,39,37]) (L 39)))) (S 1 15 (E [38,37,37,37,37,37,38,37,37,37,37,37]) (S 0 1 (E [38,39,7,38,7,39,7,39]) (L 38)))) (S 0 56 (S 3 1329 (S 1 1 (L 37) (L 39)) (S 2 104 (L 39) (S 1 1 (E [7,37,37,37,37,37,37,37,37,37,39,37,37,37,37,37]) (L 39)))) (S 2 31 (E [38,39,39,38,38,39,39,38,38,39,39,38,38,39,39,38]) (L 38)))) (S 1 13130 (S 2 7 (E [68,39,39,68,39,39,68,39,39,68,39,39]) (S 1 7 (E [39,37,39,37,39,37,39,37,39,37,7,37,39,37,39,37]) (L 39))) (S 2 1 (E [39,39,35,35,39,39,35,35,39,39,35,35,39,39,35,35]) (S 0 7 (E [38,39,39,38,38,39,39,38,38,39,7,38,38,39,39,38]) (L 39))))) (S 2 14666 (S 1 13130 (S 2 7 (E [39,35,35,68,39,39,68,35,35,68,35,35]) (S 2 5 (S 0 31 (E [35,35,7,35,7,35,7,35]) (L 35)) (S 0 33 (L 38) (L 39)))) (S 3 1329 (S 2 15 (S 0 31 (E [39,35,35,7,35,35,35,7,35,35,35,7,35,35,35,7]) (E [35,35,7,35,35,7,35,35,7,35,35,7])) (L 68)) (S 2 7 (E [39,39,35,35,39,39,35,35,39,39,35,35,39,39,35,35]) (S 0 33 (S 0 1 (E [38,39,39,38,39,39,38,39,38,38,39,39]) (L 38)) (L 39))))) (S 1 13130 (S 2 7 (E [68,35,39,68,35,39,68,35,39,68,35,39]) (S 0 33 (L 38) (L 39))) (S 2 33 (E [39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39]) (S 0 33 (L 38) (L 39)))))) (S 0 6442 (S 2 14666 (S 0 56 (S 3 1329 (L 39) (S 2 104 (L 39) (L 39))) (S 2 7 (L 34) (L 38))) (S 0 56 (S 3 1329 (L 39) (S 0 4 (L 39) (L 39))) (E [38,38,38,38,38,7,38,38,38,38,39,38,38,38,38,38]))) (S 2 14666 (S 3 1329 (S 0 33 (L 38) (L 39)) (S 2 104 (S 0 1 (L 38) (L 39)) (S 0 33 (E [38,38,38,38,38,38,38,38,38,38,39,38,38,38,38,38]) (L 39)))) (S 0 33 (L 38) (L 39)))))
private theorem ok_sub_64_15_7_8 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_7 sub_64_15_7_8 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_10 := splitOut cur_64_15_7_6 2 264706145
private def sub_64_15_7_11 : I2Cert := (S 1 264706145 (S 0 6442 (S 1 13130 (S 0 56 (S 3 1329 (L 39) (S 1 104 (L 39) (L 37))) (S 1 7 (L 36) (L 38))) (S 0 56 (S 3 1329 (L 39) (S 0 4 (L 39) (L 39))) (E [38,39,39,38,38,39,39,38,38,39,38,38,38,39,39,38]))) (S 1 13130 (S 1 7 (E [39,37,37,7,39,37,37,7,39,37,7,7,39,37,37,7]) (S 0 1 (L 38) (L 39))) (S 0 33 (L 38) (L 39)))) (S 0 6442 (S 0 56 (S 3 1329 (L 39) (S 0 4 (L 39) (L 39))) (L 38)) (S 3 1329 (L 39) (S 3 11 (L 39) (S 2 12691 (S 1 14611 (L 39) (L 39)) (L 39))))))
private theorem ok_sub_64_15_7_11 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_10 sub_64_15_7_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_13 := splitOut cur_64_15_7_5 0 66263137
private def cur_64_15_7_14 := splitIn cur_64_15_7_13 2 264706145
private def sub_64_15_7_15 : I2Cert := (S 1 264706145 (S 2 14666 (S 1 13130 (S 3 1329 (S 2 7 (L 35) (L 39)) (S 2 104 (S 0 1 (L 39) (L 39)) (S 2 7 (S 1 3 (L 33) (L 35)) (L 39)))) (S 3 1329 (S 1 1 (L 37) (L 39)) (S 2 104 (L 39) (S 1 1 (S 0 1 (L 37) (L 37)) (L 39))))) (S 1 13130 (S 2 1 (L 35) (L 39)) (S 1 1 (L 37) (L 39)))) (S 2 14666 (S 3 1329 (L 39) (S 2 104 (L 39) (L 39))) (S 3 1329 (L 39) (S 3 11 (L 39) (S 0 4505 (S 1 14611 (L 39) (L 39)) (L 39))))))
private theorem ok_sub_64_15_7_15 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_14 sub_64_15_7_15 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_17 := splitOut cur_64_15_7_13 2 264706145
private def cur_64_15_7_18 := splitIn cur_64_15_7_17 1 264706145
private def sub_64_15_7_19 : I2Cert := (S 1 13130 (L 39) (S 3 1329 (L 39) (S 3 11 (L 39) (S 0 4505 (S 2 12691 (S 3 4 (L 39) (S 2 97 (L 39) (L 39))) (L 39)) (L 39)))))
private theorem ok_sub_64_15_7_19 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_18 sub_64_15_7_19 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_21 := splitOut cur_64_15_7_17 1 264706145
private def cur_64_15_7_22 := splitIn cur_64_15_7_21 3 1329
private def sub_64_15_7_23 : I2Cert := (L 39)
private theorem ok_sub_64_15_7_23 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_22 sub_64_15_7_23 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_25 := splitOut cur_64_15_7_21 3 1329
private def cur_64_15_7_26 := splitIn cur_64_15_7_25 3 11
private def sub_64_15_7_27 : I2Cert := (L 39)
private theorem ok_sub_64_15_7_27 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_26 sub_64_15_7_27 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_29 := splitOut cur_64_15_7_25 3 11
private def cur_64_15_7_30 := splitIn cur_64_15_7_29 0 4505
private def sub_64_15_7_31 : I2Cert := (S 2 12691 (S 1 14611 (S 3 4 (L 39) (L 39)) (S 3 4 (L 39) (S 1 84 (S 2 97 (L 39) (L 7)) (S 2 97 (L 39) (L 7))))) (S 1 14611 (S 3 4 (L 39) (S 1 97 (S 2 98 (S 0 13 (L 39) (S 3 2 (L 39) (L 39))) (L 39)) (L 39))) (S 3 4 (L 39) (S 2 98 (S 1 84 (S 0 13 (L 7) (S 3 2 (L 7) (L 7))) (L 39)) (L 39)))))
private theorem ok_sub_64_15_7_31 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_30 sub_64_15_7_31 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_7_33 := splitOut cur_64_15_7_29 0 4505
private def sub_64_15_7_34 : I2Cert := (S 2 12691 (S 1 14611 (L 39) (S 3 4 (L 39) (L 39))) (S 1 14611 (L 39) (L 39)))
private theorem ok_sub_64_15_7_34 : checkI2Cert booksS2 bp_64_15_7 [1, 4, 8, 16] cur_64_15_7_33 sub_64_15_7_34 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_64_15_7 : I2Cert := (S 3 2690591 sub_64_15_7_3 (S 0 66263137 (S 2 264706145 sub_64_15_7_8 sub_64_15_7_11) (S 2 264706145 sub_64_15_7_15 (S 1 264706145 sub_64_15_7_19 (S 3 1329 sub_64_15_7_23 (S 3 11 sub_64_15_7_27 (S 0 4505 sub_64_15_7_31 sub_64_15_7_34)))))))
private theorem ok_64_15_7 : checkEntry [1, 4, 8, 16] 15 7 c_64_15_7 = true := (checkI2Cert_S ok_sub_64_15_7_3 (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_7_8 ok_sub_64_15_7_11) (checkI2Cert_S ok_sub_64_15_7_15 (checkI2Cert_S ok_sub_64_15_7_19 (checkI2Cert_S ok_sub_64_15_7_23 (checkI2Cert_S ok_sub_64_15_7_27 (checkI2Cert_S ok_sub_64_15_7_31 ok_sub_64_15_7_34)))))))
private def c_64_15_8 : I2Cert := (S 3 13220010394399 (L 32) (L 8))
private theorem ok_64_15_8 : checkEntry [1, 4, 8, 16] 15 8 c_64_15_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_9 : I2Cert := (S 3 17591767073024 (S 2 336271 (S 1 336271 (L 72) (S 3 3151916 (L 64) (E [72,41,41,41,41,41,41,41]))) (S 1 336271 (S 0 66263137 (S 3 3147776 (L 64) (E [41,41,41,41,41,41,41,41])) (L 41)) (S 0 66263137 (S 3 4190224 (S 3 2045 (L 72) (E [41,33,41,33,41,33,41,33])) (S 0 6442 (S 3 1085 (E [41,33,41,33,41,33,41,33]) (L 41)) (S 3 1045 (L 33) (S 0 109 (E [41,9,41,41,9,41,41,9,41,41,9,41]) (L 41))))) (S 0 15 (L 41) (L 41))))) (S 2 336271 (S 3 287 (E [41,33,41,33,41,33,41,33]) (L 41)) (S 3 287 (S 0 96671777 (E [41,33,41,33,41,33,41,33]) (L 33)) (L 72))))
private theorem ok_64_15_9 : checkEntry [1, 4, 8, 16] 15 9 c_64_15_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_10 : I2Cert := (S 3 17591767073024 (S 1 264107998 (L 42) (S 3 3147776 (L 32) (E [40,42,40,42,40,42,40,42]))) (S 3 287 (E [42,34,42,34,42,34,42,34]) (L 42)))
private theorem ok_64_15_10 : checkEntry [1, 4, 8, 16] 15 10 c_64_15_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_11 : I2Cert := (S 3 17591767073024 (S 2 336271 (S 0 66263137 (S 3 1054829 (S 1 230553566 (L 35) (S 3 160 (S 0 63 (E [34,35,34,35,34,35,34,35]) (L 35)) (E [43,35,43,35,74,35,74,35]))) (S 1 264107998 (L 43) (S 0 3 (L 40) (L 41)))) (S 1 71436321 (L 41) (L 43))) (S 0 66263137 (S 1 264706145 (S 3 4190224 (S 0 6442 (S 1 16052 (S 3 2045 (L 43) (S 0 7 (L 34) (L 35))) (S 3 511 (E [43,41,43,43,41,43,43,41,43,43,41,43]) (E [35,41,35,41,35,41,35,41]))) (S 3 2045 (S 0 33 (S 1 3 (L 40) (L 42)) (L 43)) (S 1 12544 (E [43,35,35,43,35,35,43,35,35,43,35,35]) (E [43,35,35,43,43,35,43,35,35,43,35,35])))) (S 0 6442 (S 3 1085 (S 1 12544 (S 0 7 (E [42,35,35,35,35,35,35,35]) (L 35)) (E [43,43,35,43,43,35,43,43,35,43,43,35])) (S 1 16052 (L 43) (E [43,41,43,43,41,43,43,41,43,43,41,41]))) (S 1 95 (S 3 1085 (E [11,35,35,41,35,35,11,35,35,11,35,35]) (S 0 109 (E [43,41,43,43,41,43,43,41,43,43,41,11]) (L 41))) (S 3 1085 (S 0 15 (E [43,35,35,35,35,35,35,35]) (L 35)) (L 43))))) (S 3 4188050 (S 0 3 (L 42) (L 43)) (S 0 63 (E [35,42,35,11,35,35,35,35,35,35,35,35]) (L 35)))) (S 1 264706145 (S 3 4188050 (S 0 1 (L 43) (L 43)) (S 1 4427 (L 33) (L 35))) (S 1 255 (L 43) (L 43))))) (S 2 336271 (S 3 1083199 (S 1 75772894 (E [74,35,43,35,74,35,74,35]) (S 0 8600575 (E [43,43,35,43,43,35,43,43,35,43,43,35]) (S 3 95 (S 0 1152 (E [43,35,43,35,43,35,43,35]) (E [11,43,35,43,43,35,43,43,35,43,43,35])) (L 43)))) (S 0 4261921 (S 0 3 (E [42,42,42,42,43,42,42,42,42,42,42,11]) (L 42)) (L 43))) (S 3 1083199 (S 1 227309534 (S 3 95 (E [74,35,43,35,74,35,74,35]) (L 74)) (S 1 7 (E [43,35,41,35,41,35,41,35]) (S 3 95 (S 0 8880127 (E [43,43,35,43,43,35,43,43,35,43,43,35]) (S 1 36 (E [41,11,35,41,35,35,41,35,35,41,35,35]) (S 0 144 (L 35) (L 35)))) (S 0 4261921 (L 42) (L 43))))) (S 1 264107998 (S 0 4261921 (L 42) (L 43)) (S 0 131071 (E [43,41,41,41,41,41,41,41,41,41,41,41]) (L 41))))))
private theorem ok_64_15_11 : checkEntry [1, 4, 8, 16] 15 11 c_64_15_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_64_15_12 : I2Cert := (S 3 17591767073024 (S 0 336271 (S 2 264107998 (L 44) (S 3 2047 (E [8,12,8,12,8,12,8,12]) (L 40))) (S 1 336271 (S 2 264107998 (L 44) (S 3 2047 (E [8,12,8,12,8,12,8,12]) (L 40))) (S 2 264706145 (S 3 4188050 (S 2 3 (L 40) (L 44)) (S 2 127 (E [12,4,12,4,44,4,12,4]) (L 36))) (S 3 3151980 (L 36) (L 44))))) (S 0 336271 (S 3 287 (E [12,36,12,36,12,36,12,36]) (L 44)) (S 3 287 (S 0 667 (E [12,36,12,36,44,36,12,36]) (E [12,37,12,37,44,37,12,37])) (S 2 214304800 (L 44) (L 44)))))
private theorem ok_64_15_12 : checkEntry [1, 4, 8, 16] 15 12 c_64_15_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_64_15_13 := fastProfs (nonaffMask [1, 4, 8, 16]) (slotsMaskOf [1, 4, 8, 16] 15) (slotsMaskOf [1, 4, 8, 16] 13)
private def cur_64_15_13_0 := partCur [1, 4, 8, 16] 15 13
private def cur_64_15_13_2 := splitIn cur_64_15_13_0 3 17591767073024
private def sub_64_15_13_3 : I2Cert := (S 1 336271 (S 0 66263137 (S 2 264706145 (S 3 4190224 (S 0 6442 (S 3 1538 (E [68,68,76,68]) (L 76)) (S 1 275 (S 2 13128 (E [76,76,76,76]) (E [76,76,76,76,45,76,76,76])) (S 2 14666 (S 3 1538 (E [68,68,76,68]) (L 76)) (S 2 1 (L 72) (L 76))))) (S 0 6442 (S 3 1045 (L 68) (S 2 14299 (E [76,76,76,76,76,76,76,76]) (L 76))) (S 3 1045 (L 68) (S 2 14299 (E [76,45,76,45,76,45,76,45]) (L 76))))) (S 3 4190224 (L 76) (S 0 6442 (L 76) (L 76)))) (S 2 264706145 (S 3 4188050 (L 45) (S 2 7 (E [5,5,5,5,41,5,5,5]) (L 68))) (L 76))) (S 0 66263137 (S 2 264706145 (S 3 4190224 (S 0 6442 (S 2 14666 (S 3 2045 (S 2 1 (L 72) (L 76)) (S 1 667 (E [68,68,68,68,76,76,68,68]) (E [70,45,70,70,45,70,76,76,78,70,45,70]))) (S 2 1 (E [41,72,41,72,41,72,41,76]) (L 76))) (S 2 14666 (S 3 2045 (S 2 1 (L 72) (L 76)) (S 1 667 (E [68,13,45,68,13,45,76,45,45,68,13,68]) (E [70,45,70,70,45,70,76,45,78,70,45,70]))) (S 2 1 (E [41,72,45,41,72,45,41,72,45,41,76,45]) (L 76)))) (S 0 6442 (S 2 14666 (S 2 7 (E [72,45,76,72,45,76,72,72,76,72,45,76]) (S 3 1085 (L 68) (L 76))) (S 3 1085 (E [45,45,37,45,45,37,45,45,37,45,45,37]) (L 76))) (S 2 14666 (S 2 7 (E [41,76,45,41,76,45,41,76,45,41,76,45]) (S 3 1085 (L 68) (L 76))) (S 3 1085 (E [45,68,37,45,68,37,45,68,37,45,68,37]) (L 76))))) (S 3 4190224 (S 0 6442 (S 1 955 (L 76) (E [76,76,76,76,76,76,76,45,76,76,76,78])) (S 1 955 (L 76) (E [45,76,76,45,76,76,45,45,76,45,76,78]))) (S 0 6442 (S 3 1084 (L 68) (L 76)) (S 3 1084 (L 68) (L 76))))) (S 2 264706145 (S 3 4190224 (S 2 14666 (S 3 2045 (S 0 15 (L 45) (L 45)) (S 1 667 (E [37,37,68,68,76,76,68,68]) (E [45,70,76,70,76,78,76,70]))) (S 2 1 (E [41,41,41,72,41,72,41,76]) (L 76))) (S 2 14666 (S 2 7 (E [41,76,72,76,72,76,72,76]) (S 3 1085 (L 37) (L 45))) (S 3 1085 (E [37,37,68,68,76,68,68,68]) (L 76)))) (S 3 3151980 (L 37) (L 76)))))
private theorem ok_sub_64_15_13_3 : checkI2Cert booksS2 bp_64_15_13 [1, 4, 8, 16] cur_64_15_13_2 sub_64_15_13_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_13_5 := splitOut cur_64_15_13_0 3 17591767073024
private def sub_64_15_13_6 : I2Cert := (S 1 336271 (S 0 66263137 (S 3 287 (E [76,68,76,68,76,68,76,68]) (L 76)) (S 2 264706145 (S 3 287 (E [45,68,76,68,76,68,76,68]) (L 76)) (S 1 275 (S 2 2047 (L 76) (L 76)) (S 1 9 (S 3 31 (L 37) (L 76)) (S 3 1622983 (S 2 255 (L 76) (L 76)) (S 3 3 (L 37) (L 13))))))) (S 0 66263137 (S 2 264706145 (S 3 287 (S 2 511 (E [76,68,76,68,76,68,76,68]) (L 68)) (S 2 3 (L 72) (L 76))) (S 3 287 (L 68) (L 76))) (S 3 287 (S 2 71437375 (E [76,68,76,68,76,68,76,68]) (L 37)) (S 2 71436321 (L 41) (L 45)))))
private theorem ok_sub_64_15_13_6 : checkI2Cert booksS2 bp_64_15_13 [1, 4, 8, 16] cur_64_15_13_5 sub_64_15_13_6 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_64_15_13 : I2Cert := (S 3 17591767073024 sub_64_15_13_3 sub_64_15_13_6)
private theorem ok_64_15_13 : checkEntry [1, 4, 8, 16] 15 13 c_64_15_13 = true := (checkI2Cert_S ok_sub_64_15_13_3 ok_sub_64_15_13_6)
private def c_64_15_14 : I2Cert := (S 3 17591767073024 (S 0 336271 (S 3 3151981 (S 2 228456414 (L 38) (S 1 264107998 (S 1 15 (L 38) (L 38)) (S 1 15 (E [36,38,36,38,36,38,36,38]) (L 36)))) (S 1 264107998 (L 46) (S 1 3 (E [44,46,44,44,46,44,44,46,44,44,46,14]) (L 44)))) (S 2 264706145 (S 1 264706145 (S 3 4190224 (S 2 14666 (S 3 2045 (S 1 16052 (L 46) (S 2 7 (L 40) (L 44))) (S 1 16052 (S 2 7 (L 34) (L 38)) (E [44,38,44,38,44,38,44,38]))) (S 1 16052 (S 3 2045 (L 46) (S 1 1 (L 38) (L 38))) (S 3 511 (E [44,46,46,44,46,46,44,46,46,44,46,46]) (L 44)))) (S 2 14666 (S 3 1085 (S 2 7 (E [38,38,46,38,42,38,38,38]) (S 1 16052 (L 38) (S 1 3 (E [14,38,44,38,14,38,14,38]) (L 36)))) (S 1 16052 (L 46) (S 2 7 (L 40) (L 44)))) (S 3 1085 (S 1 12544 (E [46,38,38,38,46,38,46,38]) (E [46,38,38,46,38,38,46,46,38,46,38,38])) (S 1 16052 (L 46) (E [44,44,46,44,44,46,44,46,46,44,44,14]))))) (S 3 4188050 (S 1 255 (L 46) (L 46)) (S 2 127 (E [38,38,38,14,38,38,38,46,38,38,38,38]) (L 38)))) (S 3 4188050 (S 1 214304800 (L 46) (L 46)) (S 1 262143 (E [38,38,38,46,38,38,38,14,38,38,38,38]) (L 38))))) (S 3 831 (S 1 214042624 (S 2 230819873 (E [46,38,46,38,46,38,46,38]) (S 3 223 (E [46,46,38,46,46,38,46,14,38,46,46,38]) (L 46))) (S 3 95 (S 1 114687 (E [46,46,38,46,46,38,46,46,38,46,46,38]) (S 2 231086113 (E [46,46,38,14,46,38,46,46,38,46,46,38]) (L 38))) (S 1 2047 (S 1 31 (E [46,46,46,46,46,46,46,46,46,46,46,46]) (E [46,46,46,46,46,46,46,46,46,46,46,46])) (L 46)))) (S 2 71436321 (S 1 71436321 (L 40) (L 42)) (S 1 71436321 (L 44) (L 46)))))
private theorem ok_64_15_14 : checkEntry [1, 4, 8, 16] 15 14 c_64_15_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_64_15_15 := fastProfs (nonaffMask [1, 4, 8, 16]) (slotsMaskOf [1, 4, 8, 16] 15) (slotsMaskOf [1, 4, 8, 16] 15)
private def cur_64_15_15_0 := partCur [1, 4, 8, 16] 15 15
private def cur_64_15_15_2 := splitIn cur_64_15_15_0 3 17591767073024
private def cur_64_15_15_3 := splitIn cur_64_15_15_2 0 66263137
private def cur_64_15_15_4 := splitIn cur_64_15_15_3 2 264706145
private def sub_64_15_15_5 : I2Cert := (S 1 264706145 (S 3 4190224 (S 0 6442 (S 2 14666 (S 3 2045 (S 1 16052 (S 2 7 (L 170) (L 174)) (S 2 15 (S 0 7 (E [142,137,139,137,139,137,110,137]) (L 137)) (L 172))) (S 2 15 (S 1 63 (E [135,135,131,131,135,143,131,131,135,135,131,131,135,135,131,131]) (E [174,139,135,174,139,135,174,139,135,174,139,135])) (S 1 16052 (L 166) (E [166,141,135,166,141,135,135,133,133,166,141,135])))) (S 1 13130 (S 1 15 (S 3 1548 (E [174,141,174,174,141,174,174,141,174,172,141,174]) (S 2 118 (E [174,141,174,174,174,141,174,174,174,141,141,174,174,141,174,174]) (E [174,141,174,174,174,141,174,174,174,141,174,174,174,141,174,174]))) (S 3 2045 (L 174) (E [166,174,135,135,135,135,166,174,135,166,174,135]))) (S 3 512 (E [135,135,135,135,135,135,135,135,135,135,135,135]) (S 3 766 (S 1 63 (S 3 134 (E [174,174,174,174,174,174,174,174,174,174,174,174,174,174,174,143]) (S 2 113 (S 0 23 (E [174,174,174,174,174,143,174,174,174,174,143,174,174,174,174,143]) (S 1 22 (E [143,174,174,174,174,143,174,174,174,174,174,174,174,174,174,174]) (S 3 1 (E [135,135,135,135,135,143,135,135,135,135,143,135,135,135,135,135]) (S 1 1 (L 141) (L 143))))) (S 3 1 (E [143,174,166,135,166,174,166,135,166,174,135,135,166,174,166,135]) (L 174)))) (S 3 1 (S 0 7 (E [134,135,135,134,134,111,135,134,134,135,135,134,134,135,135,134]) (L 135)) (L 174))) (S 1 1 (E [172,141,174,174,172,141,174,174,172,141,174,174,172,141,174,141]) (S 2 1 (L 170) (L 174))))))) (S 2 14666 (S 1 13130 (S 3 1538 (S 2 7 (S 1 15 (E [141,131,141,131,141,131,164,131]) (E [135,131,135,131,135,131,135,131])) (S 1 15 (S 0 33 (S 0 1 (E [134,133,133,133,133,133,133,133]) (L 132)) (L 133)) (L 166))) (S 1 15 (S 2 7 (E [141,139,139,172,139,139,172,139,139,172,139,111]) (S 0 33 (L 140) (L 141))) (S 0 33 (L 142) (L 143)))) (S 3 1538 (S 2 7 (E [135,135,135,135,166,135,135,166,139,135,166,135]) (S 1 7 (S 3 1 (E [135,174,135,141,174,135,135,135,135,135,174,135]) (E [135,174,141,174,135,135,135,174])) (S 0 33 (L 134) (L 135)))) (S 2 15 (S 1 1 (E [137,139,139,137,139,139,137,139,139,137,139,111]) (L 170)) (S 1 1 (L 141) (L 174))))) (S 1 16052 (S 3 2045 (S 2 1 (L 139) (L 174)) (S 2 1 (E [166,131,135,135,131,131,166,131,135,166,131,135]) (L 135))) (S 3 511 (S 1 25 (S 2 97 (E [172,141,141,172,141,141,172,143,141,172,141,141]) (E [172,174,174,172,174,174,172,141,174,172,174,141])) (E [174,141,174,174,174,141,174,174,174,141,174,174,174,141,174,174])) (E [172,135,172,135,172,135,141,135]))))) (S 0 6442 (S 2 14666 (S 1 13130 (S 3 1085 (S 1 3 (E [174,141,135,174,141,135,174,174,135,174,141,135]) (S 2 7 (E [174,139,135,174,139,135,174,139,135,174,139,135]) (S 1 3 (S 0 7 (E [134,133,134,133,111,133,134,133]) (L 133)) (L 166)))) (S 2 15 (S 1 104 (S 0 7 (E [142,139,139,139,139,139,142,139,139,142,139,111]) (L 139)) (E [143,141,139,174,170,141,139,174,170,141,139,174,170,141,139,139])) (S 1 7 (L 172) (L 174)))) (S 3 1085 (S 2 47 (S 2 7 (E [143,139,135,135,139,135,135,135,139,139,139,135,139,139,135,135]) (E [135,139,131,135,139,131,135,139,131,135,139,131])) (S 0 7 (E [142,135,135,135,135,135,135,135,134,135,135,135]) (L 135))) (S 2 15 (S 1 1 (E [139,139,139,139,139,141,139,139,139,139,139,139,139,139,139,137]) (L 170)) (S 1 1 (L 141) (L 174))))) (S 3 1085 (S 1 12544 (S 1 1 (E [135,133,133,133,133,133,133,135,133,133,133,133]) (E [174,174,135,135,135,135,174,174,135,174,174,135])) (S 2 97 (S 1 3 (E [135,133,135,133,135,133,135,133,135,133,135,133,135,133,135,133]) (E [174,174,174,135,174,174,174,135,174,174,174,135,174,174,174,135])) (S 1 3 (E [135,133,135,133,135,133,135,133,135,133,133,133,135,133,135,133]) (E [174,174,174,135,174,174,174,135,174,174,135,135,174,174,174,135])))) (S 1 16052 (S 2 1 (L 170) (L 174)) (S 2 1 (E [139,141,139,139,139,141,139,139,139,141,139,139,139,141,139,137]) (L 172))))) (S 2 14666 (S 3 1085 (S 1 95 (S 2 47 (E [131,162,139,162,131,162,131,162]) (S 0 32 (E [110,134,140,134,110,134,110,134]) (E [135,135,135,135,141,135,135,135,135,135,135,135]))) (S 2 7 (S 0 32 (L 130) (E [174,139,135,135,135,135,174,139,135,174,139,135])) (S 0 33 (S 1 68 (L 132) (L 134)) (L 135)))) (S 1 16052 (S 2 7 (L 170) (L 174)) (S 2 7 (E [141,139,139,172,139,139,172,139,139,172,139,137]) (S 0 33 (L 140) (L 141))))) (S 3 1085 (S 1 12544 (S 1 3 (E [133,133,133,133,133,133,133,133]) (S 0 31 (E [135,135,135,135,135,135,135,135,135,135,135,135]) (L 135))) (S 3 35 (E [135,135,166,135,135,166,135,135,166,135,135,166]) (S 2 118 (E [174,174,135,135,174,143,135,135,174,174,135,135,174,174,135,135]) (E [174,174,174,135,174,174,174,135,174,174,143,135,174,174,174,135])))) (S 1 16052 (S 2 1 (L 139) (L 174)) (S 0 33 (E [140,141,141,140,141,141,140,141,141,140,141,140]) (L 141))))))) (S 3 4190224 (S 0 6442 (S 3 2045 (S 2 4427 (L 170) (L 174)) (S 2 16052 (L 166) (E [143,139,139,135,139,131,139,135,139,139,139,135,139,139,139,135]))) (S 2 14666 (S 3 2045 (S 2 7 (L 170) (L 174)) (S 2 15 (E [135,139,131,131,139,131,135,139,131,135,139,131]) (L 135))) (S 3 1026 (S 0 33 (E [135,135,134,134,135,134,135,135,134,135,135,134]) (L 135)) (S 2 1 (L 139) (L 174))))) (S 0 6442 (S 2 14666 (S 3 1085 (S 2 15 (S 0 7 (E [134,131,131,131,103,131,131,131,131,131,131,131]) (L 131)) (L 166)) (S 2 7 (L 170) (L 174))) (S 3 1085 (S 1 255 (E [166,174,174,135,166,135,174,135,166,174,174,135,166,174,174,135]) (E [174,174,174,135,174,135,174,135,174,174,174,135,174,174,174,135])) (S 2 1 (L 170) (L 174)))) (S 3 1085 (S 2 16052 (L 166) (S 0 32 (L 130) (E [135,135,131,135,131,131,135,135,131,135,135,131]))) (S 2 4427 (L 170) (L 174))))))
private theorem ok_sub_64_15_15_5 : checkI2Cert booksS2 bp_64_15_15 [1, 4, 8, 16] cur_64_15_15_4 sub_64_15_15_5 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_15_7 := splitOut cur_64_15_15_3 2 264706145
private def sub_64_15_15_8 : I2Cert := (S 1 264706145 (S 3 4190224 (S 0 6442 (S 3 2045 (S 1 4427 (L 172) (L 174)) (S 1 16052 (L 166) (E [135,141,135,135,135,141,135,135,135,141,133,135,135,141,135,135]))) (S 1 13130 (S 3 2045 (S 1 7 (L 172) (L 174)) (S 0 33 (E [142,134,135,142,134,135,142,103,135,142,134,135]) (L 135))) (S 3 2045 (S 1 1 (L 141) (L 174)) (S 0 33 (E [134,142,142,134,134,135,142,134,134,142,134,134,134,142,142,134]) (L 135))))) (S 0 6442 (S 1 13130 (S 3 1085 (S 1 104 (S 0 7 (E [142,135,135,135,135,135,142,111,135,142,135,135]) (L 135)) (E [143,141,174,135,166,141,174,135,166,141,135,135,166,141,174,135])) (S 1 7 (L 172) (L 174))) (S 3 1085 (S 1 1 (E [135,133,135,133,135,133,135,133,135,133,133,133,135,133,135,133]) (L 166)) (S 1 1 (L 172) (L 174)))) (S 3 1085 (S 1 95 (E [135,135,135,141,135,135,135,135,135,135,135,135]) (S 0 33 (L 134) (L 135))) (S 1 4427 (L 172) (L 174))))) (S 3 4190224 (S 3 1538 (L 166) (L 174)) (S 0 6442 (S 3 1085 (L 166) (L 174)) (S 3 1085 (L 166) (L 174)))))
private theorem ok_sub_64_15_15_8 : checkI2Cert booksS2 bp_64_15_15 [1, 4, 8, 16] cur_64_15_15_7 sub_64_15_15_8 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_15_10 := splitOut cur_64_15_15_2 0 66263137
private def sub_64_15_15_11 : I2Cert := (S 2 264706145 (S 1 264706145 (S 3 4190224 (S 2 14666 (S 1 4427 (S 3 2045 (S 2 1 (L 137) (L 141)) (S 2 7 (E [133,133,133,133,137,133,133,133]) (L 133))) (S 2 47 (S 3 1538 (L 131) (L 139)) (S 3 1538 (L 135) (L 143)))) (S 1 13130 (S 1 15 (S 3 3 (S 0 8191 (E [141,141,174,174,174,141,174,174,174,141,174,174,174,141,174,174]) (E [141,141,141,141,174,174,141,174,174,141,174,174])) (L 141)) (S 2 1 (L 139) (L 174))) (S 3 512 (L 135) (S 3 766 (S 1 63 (S 3 134 (E [174,174,174,174,174,174,174,174,174,174,174,174]) (S 2 113 (S 1 22 (E [174,143,143,143,174,174,174,174,174,174,174,174]) (S 3 1 (E [135,135,135,135,174,135,135,174,135,135,174,135]) (S 1 1 (L 141) (L 143)))) (S 1 3 (E [141,174,174,141,174,174,141,141,174,141,174,174]) (L 174)))) (S 3 1 (L 135) (L 174))) (S 2 1 (L 139) (S 1 1 (L 141) (L 143))))))) (S 2 14666 (S 1 13130 (S 3 1085 (S 1 15 (S 2 7 (E [107,133,131,133,131,133,131,133]) (S 0 15 (L 133) (L 133))) (L 135)) (S 1 15 (S 2 7 (L 137) (L 141)) (S 2 1 (L 139) (L 174)))) (S 3 1045 (S 1 1 (E [133,133,133,166,133,135,133,166]) (L 135)) (S 2 47 (S 3 6 (E [135,131,135,135,139,135,135,139,135,135,139,135]) (S 1 1 (L 137) (L 139))) (S 3 6 (L 135) (S 1 1 (L 141) (L 143)))))) (S 3 1085 (S 1 16052 (S 0 15 (L 135) (L 135)) (S 0 8191 (E [133,135,133,135,135,133,135,135,133,135,135,133]) (E [133,133,135,133,135,133,135,133]))) (S 1 4427 (S 1 3 (E [141,174,174,141,174,174,141,174,174,141,174,141]) (L 141)) (S 2 1 (L 139) (L 174)))))) (S 3 4190224 (S 2 4427 (S 3 1538 (L 131) (L 139)) (S 3 1538 (L 135) (L 174))) (S 2 14666 (S 3 1085 (S 2 3 (L 131) (L 135)) (S 2 7 (L 139) (L 174))) (S 3 1085 (S 0 15 (L 135) (L 135)) (S 2 1 (L 139) (L 174)))))) (S 1 264706145 (S 3 4190224 (S 1 4427 (S 3 1538 (L 133) (L 141)) (S 3 1538 (L 135) (L 174))) (S 1 13130 (S 3 1085 (S 1 1 (L 133) (L 135)) (S 1 7 (L 141) (L 174))) (S 3 1085 (S 0 15 (L 135) (L 135)) (S 1 1 (L 141) (L 174))))) (S 3 1054829 (L 135) (L 174))))
private theorem ok_sub_64_15_15_11 : checkI2Cert booksS2 bp_64_15_15 [1, 4, 8, 16] cur_64_15_15_10 sub_64_15_15_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_64_15_15_13 := splitOut cur_64_15_15_0 3 17591767073024
private def sub_64_15_15_14 : I2Cert := (S 0 66263137 (S 2 264706145 (S 1 264706145 (S 3 287 (S 2 13128 (S 1 13128 (S 1 7 (S 0 512 (E [140,103,140,103,140,103,140,103]) (E [172,141,135,172,141,135,174,141,135,172,141,135])) (E [174,135,174,135,174,135,174,135])) (S 2 23 (E [174,170,135,143,170,135,174,170,135,174,170,135]) (S 1 3 (E [135,166,135,141,166,135,135,135,135,135,166,135]) (L 166)))) (S 1 4427 (E [172,174,135,172,174,135,172,174,135,172,174,135]) (S 2 3 (E [174,139,135,139,139,135,174,139,135,174,139,135]) (S 0 555 (S 1 191 (E [142,142,135,142,142,135,142,135,135,142,142,135]) (S 2 31 (L 134) (S 3 31 (E [142,142,142,135,142,135,142,135,142,142,135,135,142,142,142,135]) (L 134)))) (L 135))))) (S 2 16052 (S 1 4427 (L 172) (L 174)) (S 1 16052 (L 170) (S 1 15 (E [139,170,139,141,170,139,139,170,139,139,170,139]) (L 168))))) (S 3 1048863 (S 2 4427 (E [174,170,135,135,170,135,174,170,135,174,170,135]) (S 0 555 (S 2 187 (E [135,142,135,135,142,135,135,142,135,135,142,135]) (S 1 3071 (L 134) (S 1 3 (L 134) (S 3 31 (L 134) (E [142,142,142,135,142,135,142,135,142,142,135,135,142,142,142,135]))))) (L 135))) (S 2 4427 (L 170) (L 174)))) (S 1 264706145 (S 3 1048863 (S 1 4427 (E [172,174,135,172,174,135,172,135,135,172,174,135]) (S 0 555 (S 1 187 (E [142,135,135,142,135,135,142,135,135,142,135,135]) (S 2 1023 (L 134) (S 2 7 (L 134) (S 3 67 (L 142) (S 1 1 (L 134) (E [142,142,142,135,142,135,142,135,142,142,135,135,142,142,142,135])))))) (L 135))) (S 1 4427 (L 172) (L 174))) (S 0 6442 (S 3 287 (S 0 7 (S 1 3071 (E [142,142,142,135,142,135,142,135,142,142,135,135,142,142,142,135]) (S 2 255 (L 134) (E [142,142,142,135,135,135,142,135,135,142,135,135,135,142,142,135]))) (L 135)) (L 174)) (S 3 1622983 (S 3 39 (S 0 33 (L 134) (L 135)) (L 174)) (S 3 3 (S 0 33 (L 134) (L 135)) (L 174)))))) (S 2 264706145 (S 1 264706145 (S 3 287 (S 2 4427 (S 1 4427 (E [137,131,137,131,137,131,137,131]) (S 1 144 (L 131) (E [174,139,135,135,170,135,174,170,135,174,170,135]))) (S 1 16052 (L 135) (S 1 3 (E [141,141,135,141,174,135,141,135,135,141,174,135]) (L 133)))) (S 2 4427 (S 1 4427 (L 137) (L 139)) (S 1 4427 (L 141) (L 174)))) (S 3 287 (S 2 4427 (E [174,139,135,135,170,135,174,170,135,174,170,135]) (L 135)) (S 2 4427 (L 139) (L 174)))) (S 1 264706145 (S 1 13130 (S 3 799 (S 1 3 (E [135,174,135,172,174,135,172,135,135,172,174,135]) (E [174,174,135,174,174,135,174,135,135,174,174,135])) (S 1 7 (L 141) (L 174))) (S 3 287 (S 1 1 (L 133) (L 135)) (S 1 1 (L 141) (L 174)))) (S 3 1622983 (S 3 39 (L 135) (L 174)) (S 3 3 (L 135) (L 174))))))
private theorem ok_sub_64_15_15_14 : checkI2Cert booksS2 bp_64_15_15 [1, 4, 8, 16] cur_64_15_15_13 sub_64_15_15_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_64_15_15 : I2Cert := (S 3 17591767073024 (S 0 66263137 (S 2 264706145 sub_64_15_15_5 sub_64_15_15_8) sub_64_15_15_11) sub_64_15_15_14)
private theorem ok_64_15_15 : checkEntry [1, 4, 8, 16] 15 15 c_64_15_15 = true := (checkI2Cert_S (checkI2Cert_S (checkI2Cert_S ok_sub_64_15_15_5 ok_sub_64_15_15_8) ok_sub_64_15_15_11) ok_sub_64_15_15_14)
def certList_64 : List (Nat × Nat × I2Cert) := [(0,0,c_64_0_0),(1,0,c_64_1_0),(1,1,c_64_1_1),(2,0,c_64_2_0),(2,2,c_64_2_2),(3,0,c_64_3_0),(3,1,c_64_3_1),(3,2,c_64_3_2),(3,3,c_64_3_3),(4,0,c_64_4_0),(4,4,c_64_4_4),(5,0,c_64_5_0),(5,1,c_64_5_1),(5,4,c_64_5_4),(5,5,c_64_5_5),(6,0,c_64_6_0),(6,2,c_64_6_2),(6,4,c_64_6_4),(6,6,c_64_6_6),(7,0,c_64_7_0),(7,1,c_64_7_1),(7,2,c_64_7_2),(7,3,c_64_7_3),(7,4,c_64_7_4),(7,5,c_64_7_5),(7,6,c_64_7_6),(7,7,c_64_7_7),(8,0,c_64_8_0),(8,8,c_64_8_8),(9,0,c_64_9_0),(9,1,c_64_9_1),(9,8,c_64_9_8),(9,9,c_64_9_9),(10,0,c_64_10_0),(10,2,c_64_10_2),(10,8,c_64_10_8),(10,10,c_64_10_10),(11,0,c_64_11_0),(11,1,c_64_11_1),(11,2,c_64_11_2),(11,3,c_64_11_3),(11,8,c_64_11_8),(11,9,c_64_11_9),(11,10,c_64_11_10),(11,11,c_64_11_11),(12,0,c_64_12_0),(12,4,c_64_12_4),(12,8,c_64_12_8),(12,12,c_64_12_12),(13,0,c_64_13_0),(13,1,c_64_13_1),(13,4,c_64_13_4),(13,5,c_64_13_5),(13,8,c_64_13_8),(13,9,c_64_13_9),(13,12,c_64_13_12),(13,13,c_64_13_13),(14,0,c_64_14_0),(14,2,c_64_14_2),(14,4,c_64_14_4),(14,6,c_64_14_6),(14,8,c_64_14_8),(14,10,c_64_14_10),(14,12,c_64_14_12),(14,14,c_64_14_14),(15,0,c_64_15_0),(15,1,c_64_15_1),(15,2,c_64_15_2),(15,3,c_64_15_3),(15,4,c_64_15_4),(15,5,c_64_15_5),(15,6,c_64_15_6),(15,7,c_64_15_7),(15,8,c_64_15_8),(15,9,c_64_15_9),(15,10,c_64_15_10),(15,11,c_64_15_11),(15,12,c_64_15_12),(15,13,c_64_15_13),(15,14,c_64_15_14),(15,15,c_64_15_15)]
theorem part_64_ok : checkPartCerts [1, 4, 8, 16] certList_64 = true := checkPartCerts_of_all [1, 4, 8, 16] certList_64 (by decide +kernel) (A ok_64_0_0 (A ok_64_1_0 (A ok_64_1_1 (A ok_64_2_0 (A ok_64_2_2 (A ok_64_3_0 (A ok_64_3_1 (A ok_64_3_2 (A ok_64_3_3 (A ok_64_4_0 (A ok_64_4_4 (A ok_64_5_0 (A ok_64_5_1 (A ok_64_5_4 (A ok_64_5_5 (A ok_64_6_0 (A ok_64_6_2 (A ok_64_6_4 (A ok_64_6_6 (A ok_64_7_0 (A ok_64_7_1 (A ok_64_7_2 (A ok_64_7_3 (A ok_64_7_4 (A ok_64_7_5 (A ok_64_7_6 (A ok_64_7_7 (A ok_64_8_0 (A ok_64_8_8 (A ok_64_9_0 (A ok_64_9_1 (A ok_64_9_8 (A ok_64_9_9 (A ok_64_10_0 (A ok_64_10_2 (A ok_64_10_8 (A ok_64_10_10 (A ok_64_11_0 (A ok_64_11_1 (A ok_64_11_2 (A ok_64_11_3 (A ok_64_11_8 (A ok_64_11_9 (A ok_64_11_10 (A ok_64_11_11 (A ok_64_12_0 (A ok_64_12_4 (A ok_64_12_8 (A ok_64_12_12 (A ok_64_13_0 (A ok_64_13_1 (A ok_64_13_4 (A ok_64_13_5 (A ok_64_13_8 (A ok_64_13_9 (A ok_64_13_12 (A ok_64_13_13 (A ok_64_14_0 (A ok_64_14_2 (A ok_64_14_4 (A ok_64_14_6 (A ok_64_14_8 (A ok_64_14_10 (A ok_64_14_12 (A ok_64_14_14 (A ok_64_15_0 (A ok_64_15_1 (A ok_64_15_2 (A ok_64_15_3 (A ok_64_15_4 (A ok_64_15_5 (A ok_64_15_6 (A ok_64_15_7 (A ok_64_15_8 (A ok_64_15_9 (A ok_64_15_10 (A ok_64_15_11 (A ok_64_15_12 (A ok_64_15_13 (A ok_64_15_14 (A ok_64_15_15 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def certList_65 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(S 0 520127 (L 2) (E [2,2,2,3]))),(3,3,(S 1 13323224358719 (L 33) (L 35)))]
theorem part_65_ok : checkPartCerts [3, 16] certList_65 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_66 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_66_ok : checkPartCerts [11, 16] certList_66 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_67 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(S 1 214309103 (L 0) (L 2))),(3,0,(L 35)),(3,1,(L 3)),(3,2,(S 1 214309103 (L 0) (L 2))),(3,3,(S 1 231095295 (S 1 912623 (S 0 31 (E [35,33,33,33]) (L 97)) (S 0 6504447 (S 1 1 (E [35,35,35,99]) (E [35,35,35,35])) (S 1 1 (S 0 3 (L 99) (L 99)) (L 99)))) (E [99,35,35,99])))]
theorem part_67_ok : checkPartCerts [3, 8] certList_67 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_68 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_68_ok : checkPartCerts [19, 8] certList_68 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_69 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 1)),(3,2,(L 3)),(3,3,(S 1 449567082413055 (L 65) (L 67)))]
theorem part_69_ok : checkPartCerts [3, 24] certList_69 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_70 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 37)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(E [6,6,6])),(7,0,(E [39,39,39])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(S 1 31 (E [6,6,6,6,6,6]) (E [6,6,70]))),(7,7,(S 2 13220010394399 (S 0 39913472 (E [67,67,67]) (E [67,67,67,67,67,67])) (S 0 63 (E [71,71,71,71,71,71,71,71,71]) (L 71))))]
theorem part_70_ok : checkPartCerts [3, 8, 16] certList_70 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_71 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(S 1 8770087542976 (L 163) (S 0 524287 (E [67,67,67,161]) (E [163,161]))))]
theorem part_71_ok : checkPartCerts [7, 16] certList_71 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_72_0_0 : I2Cert := (L 2)
private theorem ok_72_0_0 : checkEntry [15, 16] 0 0 c_72_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_1_0 : I2Cert := (L 2)
private theorem ok_72_1_0 : checkEntry [15, 16] 1 0 c_72_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_1_1 : I2Cert := (S 0 8793950782968 (S 0 4095 (L 0) (L 1)) (S 0 4078092 (L 3) (S 0 1187 (L 3) (S 0 56 (L 3) (S 1 341 (L 1) (S 0 1 (L 2) (S 1 3 (S 1 1 (S 0 1 (L 0) (L 3)) (S 0 1 (L 0) (L 3))) (S 1 4 (S 0 1 (L 0) (L 3)) (S 1 2 (S 0 1 (L 0) (L 3)) (S 0 1 (L 0) (L 3)))))))))))
private theorem ok_72_1_1 : checkEntry [15, 16] 1 1 c_72_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_2_0 : I2Cert := (L 2)
private theorem ok_72_2_0 : checkEntry [15, 16] 2 0 c_72_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_2_2 : I2Cert := (L 2)
private theorem ok_72_2_2 : checkEntry [15, 16] 2 2 c_72_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_3_0 : I2Cert := (L 2)
private theorem ok_72_3_0 : checkEntry [15, 16] 3 0 c_72_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_3_1 : I2Cert := (S 0 8793950782968 (S 0 1306143 (L 0) (L 1)) (S 0 4078092 (L 3) (S 1 2690591 (S 0 1187 (L 3) (S 0 56 (L 3) (S 1 1063 (S 1 9 (S 0 1 (L 2) (S 1 1 (L 1) (S 0 1 (L 2) (L 3)))) (S 0 1 (L 2) (S 1 1 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3)))))) (S 1 21 (S 0 1 (L 2) (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))))) (S 0 1 (L 2) (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 1 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))))))))) (S 0 1187 (L 3) (S 0 56 (L 3) (S 1 1329 (S 0 1 (L 2) (S 1 24 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (S 1 1 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3)))))) (S 1 11 (S 0 1 (L 2) (S 1 1 (S 0 1 (L 2) (L 3)) (S 1 1 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))))) (S 1 4 (S 0 1 (L 2) (S 0 1 (L 2) (L 3))) (S 0 1 (L 2) (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))))))))))))
private theorem ok_72_3_1 : checkEntry [15, 16] 3 1 c_72_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_3_2 : I2Cert := (L 2)
private theorem ok_72_3_2 : checkEntry [15, 16] 3 2 c_72_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_72_3_3 : I2Cert := (S 0 8793950782968 (S 0 1864015 (L 3) (S 1 17566315314401 (L 2) (S 0 63 (E [2,1,2,1]) (L 0)))) (S 0 4078092 (L 2) (S 1 17591767073024 (S 0 1187 (L 3) (S 1 4190224 (S 0 56 (L 3) (S 0 3 (L 2) (L 3))) (S 0 56 (L 3) (S 0 1 (L 2) (S 1 1812 (S 1 17 (S 1 2 (L 1) (L 1)) (S 1 1 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3)))) (S 1 49 (S 1 4 (L 3) (S 1 1 (L 1) (L 3))) (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (L 3))))))))) (S 0 1187 (L 3) (S 0 56 (L 3) (S 1 1622983 (S 0 1 (L 2) (S 1 1585 (S 1 3 (S 0 1 (L 2) (L 3)) (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))))) (S 1 49 (S 1 1 (L 1) (S 1 1 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3)))) (S 1 2 (S 0 1 (L 2) (L 3)) (S 1 1 (L 1) (S 0 1 (L 2) (L 3))))))) (S 0 1 (L 2) (S 1 1609 (S 1 12 (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))) (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 1 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3))))) (S 1 21 (S 1 4 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3)))) (S 1 1 (S 0 1 (L 2) (L 3)) (S 1 2 (S 0 1 (L 2) (L 3)) (S 0 1 (L 2) (L 3)))))))))))))
private theorem ok_72_3_3 : checkEntry [15, 16] 3 3 c_72_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_72 : List (Nat × Nat × I2Cert) := [(0,0,c_72_0_0),(1,0,c_72_1_0),(1,1,c_72_1_1),(2,0,c_72_2_0),(2,2,c_72_2_2),(3,0,c_72_3_0),(3,1,c_72_3_1),(3,2,c_72_3_2),(3,3,c_72_3_3)]
theorem part_72_ok : checkPartCerts [15, 16] certList_72 = true := checkPartCerts_of_all [15, 16] certList_72 (by decide +kernel) (A ok_72_0_0 (A ok_72_1_0 (A ok_72_1_1 (A ok_72_2_0 (A ok_72_2_2 (A ok_72_3_0 (A ok_72_3_1 (A ok_72_3_2 (A ok_72_3_3 rfl)))))))))
def certList_73 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 64)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 96)),(3,3,(L 353))]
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

open Koala6978.Band78.CaseI2Core
open Koala6978.Band78.CertDecode
open Koala6978.Band78A1.CaseI2Data

def certList_75 : List (Nat × Nat × I2Cert) := [(0,0,(L 2)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 1)),(3,2,(L 3)),(3,3,(S 1 562948878662719 (L 3) (E [3,1,3,1])))]
theorem part_75_ok : checkPartCerts [7, 24] certList_75 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_76 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(S 0 262143 (L 3) (E [3,3,3]))),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(S 0 39913472 (L 4) (E [5,5,5,5,5,5]))),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(S 0 39913472 (L 2) (E [3,3,3,3,3,3]))),(7,4,(E [7,7,7])),(7,5,(S 2 17566315183328 (L 5) (S 0 35651584 (L 0) (E [5,1,5,1,5,1])))),(7,6,(E [7,7,7])),(7,7,(S 2 17566315183328 (S 1 264107998 (S 0 65535 (L 7) (L 7)) (S 0 40044544 (L 4) (E [7,5,5,5,5,5]))) (S 0 39917671 (S 1 262143 (E [2,2,6,2,2,2]) (L 2)) (S 1 1048575 (E [7,7,3,7,7,3,7,7,3]) (S 0 1274 (L 3) (E [7,3,7,3,7,3]))))))]
theorem part_76_ok : checkPartCerts [7, 8, 16] certList_76 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_77 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(S 0 15 (L 32) (L 65))),(2,0,(L 3)),(2,2,(L 32)),(3,0,(L 35)),(3,1,(S 0 15 (L 32) (L 33))),(3,2,(L 32)),(3,3,(S 0 15 (L 128) (L 129)))]
theorem part_77_ok : checkPartCerts [3, 4] certList_77 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_78 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(S 0 31 (L 192) (L 193)))]
theorem part_78_ok : checkPartCerts [19, 4] certList_78 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_79 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 34)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(S 0 520127 (L 34) (E [2,2,2,35]))),(3,3,(S 1 214309103 (L 161) (L 67)))]
theorem part_79_ok : checkPartCerts [3, 20] certList_79 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_80 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 3)),(2,2,(L 35)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 97)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(S 2 13323224358719 (E [5,1,1]) (L 5))),(6,0,(L 6)),(6,2,(L 6)),(6,4,(S 2 13323224358719 (L 0) (L 4))),(6,6,(S 2 13323224358719 (L 64) (L 6))),(7,0,(E [39,39,39])),(7,1,(E [7,7,7])),(7,2,(E [7,7,71])),(7,3,(E [7,7,7])),(7,4,(S 2 13323224358719 (L 0) (L 4))),(7,5,(S 2 8770087411904 (L 5) (S 0 131071 (E [5,1,5,1,5,1]) (L 1)))),(7,6,(S 2 13323224358719 (L 96) (L 6))),(7,7,(S 2 13220145143615 (S 2 2021447 (L 193) (S 0 2097151 (E [197,71,167,71,197,163]) (E [71,71,167,71,197,163]))) (S 0 39917671 (S 0 511 (E [166,71,196,71,166,71]) (L 167)) (S 1 231086113 (E [71,167,71,71,167,71,71,167,71]) (L 167)))))]
theorem part_80_ok : checkPartCerts [3, 4, 16] certList_80 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_81 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 289))]
theorem part_81_ok : checkPartCerts [11, 4] certList_81 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_82 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 2)),(3,3,(L 3))]
theorem part_82_ok : checkPartCerts [27, 4] certList_82 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_83 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_83_ok : checkPartCerts [11, 20] certList_83 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_84 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 7)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 38)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(S 0 2047 (E [7,101,7,7,7,101]) (L 101)))]
theorem part_84_ok : checkPartCerts [11, 4, 16] certList_84 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_85 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(S 1 255 (L 0) (L 2))),(3,0,(L 99)),(3,1,(L 3)),(3,2,(S 1 214309103 (L 0) (L 2))),(3,3,(S 1 214309103 (S 0 3 (L 96) (L 129)) (S 1 1 (S 0 48726015 (E [99,99,99,163]) (L 131)) (E [131,99,99,163]))))]
theorem part_85_ok : checkPartCerts [3, 12] certList_85 = true := by rw [checkPartCertsF_eq]; decide +kernel
end
end Koala6978.Band78A1.CaseI2Certs0
