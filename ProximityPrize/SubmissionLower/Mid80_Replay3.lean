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
def certList_86 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_86_ok : checkPartCerts [19, 12] certList_86 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_87 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 0)),(2,2,(S 1 448809034316287 (L 0) (L 2))),(3,0,(L 1)),(3,1,(L 1)),(3,2,(S 1 448809034316287 (L 1) (L 2))),(3,3,(S 1 448809034316287 (L 1) (E [3,3,3,3])))]
theorem part_87_ok : checkPartCerts [3, 28] certList_87 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_88 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 7)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [7,7,7]))]
theorem part_88_ok : checkPartCerts [3, 12, 16] certList_88 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_89 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(E [1,2])),(3,1,(E [1,3])),(3,2,(S 0 520079 (L 34) (E [3,2,2,2,2,2]))),(3,3,(E [3,3,3])),(4,0,(L 4)),(4,4,(L 4)),(5,0,(E [1,4])),(5,1,(L 33)),(5,4,(S 0 63 (L 4) (E [5,4]))),(5,5,(E [5,5,5])),(6,0,(E [2,4])),(6,2,(S 1 31 (L 2) (E [2,6]))),(6,4,(E [6,4])),(6,6,(S 1 71303168 (L 4) (L 6))),(7,0,(E [97,98,100])),(7,1,(S 0 35719201 (E [1,35,35]) (E [1,1,1,3,1,35]))),(7,2,(S 1 71303168 (E [1,1,3]) (S 0 336256 (L 38) (S 1 30277632 (E [38,2,35]) (S 2 270720 (L 3) (S 0 10240 (E [2,2,2,2,3,35]) (S 0 4047 (S 2 8320 (L 35) (S 2 5120 (E [38,3,2,2,2,2]) (S 0 32 (L 38) (S 0 1 (E [2,2,6]) (S 2 1 (E [3,2,2]) (S 1 597247 (S 0 15 (S 2 7 (E [34,2,2]) (E [6,6,2,2,2,38])) (E [35,2,2,2,3,35])) (S 0 15 (E [2,6,2,2,2,35]) (E [2,35,2,2,2,3])))))))) (S 1 31 (E [6,2,2,2,3,35]) (E [6,2,2,2,6,3]))))))))),(7,3,(S 2 336271 (S 1 31 (E [3,3,3,3,3,3]) (E [3,3,3])) (S 0 65214563 (S 1 264706145 (S 2 952 (E [3,3,3]) (E [3,3,3,3,3,3])) (S 0 3 (E [3,2,3,3,2,3,3,2,3]) (E [3,3,3,3,3,3]))) (S 1 214304800 (E [3,3,3,3,3,3]) (E [3,3,3,3,3,3,3,3,3]))))),(7,4,(S 2 205654049 (S 0 127 (E [5,5,4]) (E [5,5,4])) (E [6,4,5,4,4,4]))),(7,5,(S 1 336271 (E [5,5,5]) (S 0 65214563 (S 2 214042624 (E [5,5,5]) (E [5,5,5,5,5,5])) (S 1 127 (E [5,5,5,7,5,5]) (L 5))))),(7,6,(S 0 336271 (S 1 214042624 (S 1 20 (L 4) (E [6,6,6])) (E [6,6,6,6,6,6])) (S 2 264706145 (S 1 264706145 (S 2 14666 (S 0 952 (E [6,6,6]) (E [6,6,6,6,6,6])) (S 0 952 (E [6,6,6,6,6,6]) (E [6,6,6,6,6,6]))) (S 0 952 (E [6,6,6,6,6,6]) (E [6,6,6,6,6,6,6,6,6]))) (S 0 923 (E [6,6,6,6,6,6]) (S 0 1 (E [6,6,6,6,6,6,6,6,6]) (E [7,6,6,6,6,6])))))),(7,7,(S 0 65214563 (S 2 264706145 (S 1 264706145 (S 0 6484 (S 2 14666 (S 0 44 (E [102,103,103]) (E [103,103,167])) (S 1 13130 (S 0 15 (E [135,39,103,103,39,103]) (E [103,103,103])) (S 0 15 (E [135,39,39,39,39,39,39,39,103]) (E [39,135,39,39,39,103])))) (S 2 14666 (S 0 7 (E [39,71,39,103,39,135]) (E [103,103,135])) (S 0 3 (E [71,102,102,103,102,135]) (E [103,103,135,103,103,135])))) (S 0 4944 (S 0 1 (E [102,103,39,71,102,103]) (E [103,134,39,71,103,103])) (E [103,103,103,103,71,103,103,103,135]))) (S 1 264706145 (S 0 7871 (S 0 15 (E [103,103,103,103,103,103,103,103,103]) (E [135,103,135,103,103,103])) (E [102,102,103,102,71,102])) (S 0 4416 (E [102,102,102,39,39,102,39,102,103]) (E [103,103,103,103,103,103,103,103,103])))) (S 2 264706145 (S 1 264706145 (S 1 55 (E [103,103,103,103,103,103,103,103,167]) (S 1 136 (L 101) (E [71,103,103,103,103,135]))) (S 2 16126 (E [103,103,103,103,103,103,103,103,135]) (S 2 1 (S 0 7 (E [39,99,99,99,39,99,99,99,135]) (E [39,99,99,99,71,99,99,99,167])) (L 67)))) (S 0 3464 (E [103,103,103,103,135,103,103,103,135]) (E [103,103,103,103,167,103,103,103,135])))))]
theorem part_89_ok : checkPartCerts [3, 4, 8] certList_89 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_90 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 0)),(1,1,(L 1)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 1)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 1)),(5,4,(L 5)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(E [1,3,3])),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(L 6)),(7,7,(S 0 39913472 (E [6,6,6]) (E [7,7,7,7,7,7])))]
theorem part_90_ok : checkPartCerts [19, 4, 8] certList_90 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_91 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 0)),(2,2,(L 2)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 37)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(E [3,2,3])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [6,6,6])),(7,7,(S 0 2047 (E [7,7,7,7,7,7]) (E [7,7,7])))]
theorem part_91_ok : checkPartCerts [3, 20, 8] certList_91 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_92 : List (Nat × Nat × I2Cert) := [(0,0,(L 4)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 4)),(4,4,(S 2 127 (L 0) (L 4))),(5,0,(L 1)),(5,1,(L 1)),(5,4,(S 2 53927869479039 (L 1) (L 4))),(5,5,(S 2 53927869479039 (L 1) (L 37))),(6,0,(L 2)),(6,2,(S 2 168143 (L 35) (L 2))),(6,4,(S 2 53927869479039 (L 2) (L 6))),(6,6,(S 2 53927869479039 (L 2) (E [6,6,6]))),(7,0,(L 3)),(7,1,(E [7,7,3])),(7,2,(E [7,7,67])),(7,3,(S 2 168143 (L 3) (S 0 65214563 (E [7,7,3]) (E [7,7,7,7,7,3])))),(7,4,(S 2 53927869479039 (L 3) (E [5,4,5,4,4,4]))),(7,5,(S 2 35131774469891 (S 2 4180112 (E [5,5,5]) (S 1 336271 (S 2 1091 (E [5,5,3]) (E [5,5,5,5,5,5])) (S 2 1091 (E [3,5,3,5,3,3]) (E [5,5,5,5,5,5])))) (S 1 336271 (E [5,5,3]) (S 0 65214563 (E [5,5,3]) (E [5,5,5,5,5,3]))))),(7,6,(S 2 35131774469891 (S 2 4180112 (E [6,6,6]) (S 0 336271 (S 2 67 (L 2) (E [6,6,6,6,6,6])) (S 2 67 (L 3) (E [6,6,6,6,6,6])))) (S 0 336271 (S 2 15173599 (L 2) (L 6)) (S 1 264706145 (S 2 6406387 (S 1 13130 (S 2 1975 (L 3) (L 6)) (S 2 1975 (L 3) (L 6))) (S 2 1023 (E [3,3,3,3,3,3]) (L 6))) (S 2 15173599 (L 3) (L 6)))))),(7,7,(S 2 35131774469891 (S 2 4180112 (S 0 2047 (E [7,7,7,7,7,7]) (E [7,7,7])) (S 0 65214563 (S 1 264706145 (S 0 6484 (S 1 13130 (S 2 1091 (E [5,7,3]) (E [5,5,7,5,5,5])) (S 2 1091 (E [3,7,3,7,3,3]) (E [7,7,7,7,7,7,7,7,7]))) (S 2 1091 (E [3,7,3,7,3,3]) (E [7,7,7,7,7,7]))) (S 0 6484 (S 2 1091 (E [3,7,3,7,3,3]) (E [7,7,7,7,7,7,7,7,7])) (S 2 1091 (E [3,3,7,3,3,7,3,3,3]) (E [7,7,7,7,7,7,7,7,7])))) (S 1 264706145 (S 1 13130 (S 2 67 (L 3) (E [5,5,5,5,7,5,5,5,5])) (S 2 67 (L 3) (E [7,7,7,7,7,7,7,7,7]))) (S 2 67 (L 3) (E [7,7,7,7,7,7,7,7,7]))))) (S 0 65214563 (S 1 264706145 (S 2 6406387 (S 0 6484 (S 1 13130 (E [5,7,3]) (E [3,7,3,7,3,3])) (S 1 13130 (E [3,5,3,7,3,3]) (E [3,3,7,3,3,7,3,3,3]))) (E [7,7,3])) (S 2 6406387 (S 0 6484 (E [3,7,3,7,3,3]) (E [3,3,7,3,3,7,3,3,3])) (S 0 3 (L 3) (E [7,7,7,7,7,3])))) (S 1 264706145 (S 2 6406387 (S 1 13130 (E [3,5,3,7,3,3]) (S 2 1975 (L 3) (L 7))) (S 1 12544 (E [5,5,5,5,5,3]) (E [7,7,7,7,7,7,7,7,3]))) (S 2 6406387 (S 2 1975 (L 3) (L 7)) (S 2 1023 (L 3) (L 7)))))))]
theorem part_92_ok : checkPartCerts [3, 4, 24] certList_92 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_93_0_0 : I2Cert := (L 6)
private theorem ok_93_0_0 : checkEntry [3, 4, 8, 16] 0 0 c_93_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_1_0 : I2Cert := (L 9)
private theorem ok_93_1_0 : checkEntry [3, 4, 8, 16] 1 0 c_93_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_1_1 : I2Cert := (L 5)
private theorem ok_93_1_1 : checkEntry [3, 4, 8, 16] 1 1 c_93_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_2_0 : I2Cert := (L 38)
private theorem ok_93_2_0 : checkEntry [3, 4, 8, 16] 2 0 c_93_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_2_2 : I2Cert := (L 38)
private theorem ok_93_2_2 : checkEntry [3, 4, 8, 16] 2 2 c_93_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_3_0 : I2Cert := (L 3)
private theorem ok_93_3_0 : checkEntry [3, 4, 8, 16] 3 0 c_93_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_3_1 : I2Cert := (L 3)
private theorem ok_93_3_1 : checkEntry [3, 4, 8, 16] 3 1 c_93_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_3_2 : I2Cert := (L 35)
private theorem ok_93_3_2 : checkEntry [3, 4, 8, 16] 3 2 c_93_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_3_3 : I2Cert := (E [11,11,3])
private theorem ok_93_3_3 : checkEntry [3, 4, 8, 16] 3 3 c_93_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_4_0 : I2Cert := (L 6)
private theorem ok_93_4_0 : checkEntry [3, 4, 8, 16] 4 0 c_93_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_4_4 : I2Cert := (L 4)
private theorem ok_93_4_4 : checkEntry [3, 4, 8, 16] 4 4 c_93_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_5_0 : I2Cert := (L 5)
private theorem ok_93_5_0 : checkEntry [3, 4, 8, 16] 5 0 c_93_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_5_1 : I2Cert := (L 5)
private theorem ok_93_5_1 : checkEntry [3, 4, 8, 16] 5 1 c_93_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_5_4 : I2Cert := (L 5)
private theorem ok_93_5_4 : checkEntry [3, 4, 8, 16] 5 4 c_93_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_5_5 : I2Cert := (E [45,45,5])
private theorem ok_93_5_5 : checkEntry [3, 4, 8, 16] 5 5 c_93_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_6_0 : I2Cert := (L 6)
private theorem ok_93_6_0 : checkEntry [3, 4, 8, 16] 6 0 c_93_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_6_2 : I2Cert := (L 38)
private theorem ok_93_6_2 : checkEntry [3, 4, 8, 16] 6 2 c_93_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_6_4 : I2Cert := (E [14,6])
private theorem ok_93_6_4 : checkEntry [3, 4, 8, 16] 6 4 c_93_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_6_6 : I2Cert := (L 6)
private theorem ok_93_6_6 : checkEntry [3, 4, 8, 16] 6 6 c_93_6_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_0 : I2Cert := (E [7,7,7])
private theorem ok_93_7_0 : checkEntry [3, 4, 8, 16] 7 0 c_93_7_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_1 : I2Cert := (E [7,7,7])
private theorem ok_93_7_1 : checkEntry [3, 4, 8, 16] 7 1 c_93_7_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_2 : I2Cert := (E [7,7,7])
private theorem ok_93_7_2 : checkEntry [3, 4, 8, 16] 7 2 c_93_7_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_3 : I2Cert := (S 2 336271 (E [7,7,7]) (E [3,3,3,3]))
private theorem ok_93_7_3 : checkEntry [3, 4, 8, 16] 7 3 c_93_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_4 : I2Cert := (E [7,7,7])
private theorem ok_93_7_4 : checkEntry [3, 4, 8, 16] 7 4 c_93_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_5 : I2Cert := (S 1 336271 (E [7,13,7]) (E [7,7,7,7]))
private theorem ok_93_7_5 : checkEntry [3, 4, 8, 16] 7 5 c_93_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_6 : I2Cert := (S 0 336271 (S 2 264706145 (E [6,6,6]) (L 6)) (S 2 264706145 (S 0 3 (E [6,6,6,6,6,6,6,6]) (E [7,6,6,6])) (E [7,15,7,15,15,15,7,7])))
private theorem ok_93_7_6 : checkEntry [3, 4, 8, 16] 7 6 c_93_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_7 : I2Cert := (S 0 65214563 (S 2 264706145 (S 1 264706145 (S 0 6484 (E [7,7,7,7]) (S 2 14666 (E [7,7,7,7]) (E [7,7,7,7,7,7,7,7]))) (E [7,7,7,7,7,7,7,7])) (E [7,15,7,15,15,15,7,7])) (S 2 264706145 (E [7,15,15,7,15,7,7,7]) (E [7,15,15,15,7,15,15,15,7,7,7,7])))
private theorem ok_93_7_7 : checkEntry [3, 4, 8, 16] 7 7 c_93_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_8_0 : I2Cert := (L 12)
private theorem ok_93_8_0 : checkEntry [3, 4, 8, 16] 8 0 c_93_8_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_8_8 : I2Cert := (L 8)
private theorem ok_93_8_8 : checkEntry [3, 4, 8, 16] 8 8 c_93_8_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_9_0 : I2Cert := (L 9)
private theorem ok_93_9_0 : checkEntry [3, 4, 8, 16] 9 0 c_93_9_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_9_1 : I2Cert := (L 9)
private theorem ok_93_9_1 : checkEntry [3, 4, 8, 16] 9 1 c_93_9_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_9_8 : I2Cert := (L 9)
private theorem ok_93_9_8 : checkEntry [3, 4, 8, 16] 9 8 c_93_9_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_9_9 : I2Cert := (L 9)
private theorem ok_93_9_9 : checkEntry [3, 4, 8, 16] 9 9 c_93_9_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_10_0 : I2Cert := (L 10)
private theorem ok_93_10_0 : checkEntry [3, 4, 8, 16] 10 0 c_93_10_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_10_2 : I2Cert := (L 2)
private theorem ok_93_10_2 : checkEntry [3, 4, 8, 16] 10 2 c_93_10_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_10_8 : I2Cert := (L 10)
private theorem ok_93_10_8 : checkEntry [3, 4, 8, 16] 10 8 c_93_10_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_10_10 : I2Cert := (L 10)
private theorem ok_93_10_10 : checkEntry [3, 4, 8, 16] 10 10 c_93_10_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_0 : I2Cert := (L 3)
private theorem ok_93_11_0 : checkEntry [3, 4, 8, 16] 11 0 c_93_11_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_1 : I2Cert := (E [15,11,11])
private theorem ok_93_11_1 : checkEntry [3, 4, 8, 16] 11 1 c_93_11_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_2 : I2Cert := (L 3)
private theorem ok_93_11_2 : checkEntry [3, 4, 8, 16] 11 2 c_93_11_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_3 : I2Cert := (S 3 2690591 (S 0 65214563 (L 3) (E [15,15,15,15,15,11])) (S 0 65214563 (L 35) (L 3)))
private theorem ok_93_11_3 : checkEntry [3, 4, 8, 16] 11 3 c_93_11_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_8 : I2Cert := (E [11,11,15])
private theorem ok_93_11_8 : checkEntry [3, 4, 8, 16] 11 8 c_93_11_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_9 : I2Cert := (E [9,11,9])
private theorem ok_93_11_9 : checkEntry [3, 4, 8, 16] 11 9 c_93_11_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_10 : I2Cert := (S 0 63 (L 10) (E [10,11,10]))
private theorem ok_93_11_10 : checkEntry [3, 4, 8, 16] 11 10 c_93_11_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_11 : I2Cert := (S 3 17591767073024 (E [75,43,11,11]) (E [11,11,11,11,11,11,11,11]))
private theorem ok_93_11_11 : checkEntry [3, 4, 8, 16] 11 11 c_93_11_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_12_0 : I2Cert := (L 12)
private theorem ok_93_12_0 : checkEntry [3, 4, 8, 16] 12 0 c_93_12_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_12_4 : I2Cert := (L 4)
private theorem ok_93_12_4 : checkEntry [3, 4, 8, 16] 12 4 c_93_12_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_12_8 : I2Cert := (L 12)
private theorem ok_93_12_8 : checkEntry [3, 4, 8, 16] 12 8 c_93_12_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_12_12 : I2Cert := (L 12)
private theorem ok_93_12_12 : checkEntry [3, 4, 8, 16] 12 12 c_93_12_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_0 : I2Cert := (L 5)
private theorem ok_93_13_0 : checkEntry [3, 4, 8, 16] 13 0 c_93_13_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_1 : I2Cert := (E [15,13,13])
private theorem ok_93_13_1 : checkEntry [3, 4, 8, 16] 13 1 c_93_13_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_4 : I2Cert := (L 69)
private theorem ok_93_13_4 : checkEntry [3, 4, 8, 16] 13 4 c_93_13_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_5 : I2Cert := (S 3 2690591 (S 0 65214563 (L 5) (E [15,15,15,15,15,13])) (S 0 65214563 (L 5) (L 5)))
private theorem ok_93_13_5 : checkEntry [3, 4, 8, 16] 13 5 c_93_13_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_8 : I2Cert := (E [13,13,15])
private theorem ok_93_13_8 : checkEntry [3, 4, 8, 16] 13 8 c_93_13_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_9 : I2Cert := (E [9,13,9])
private theorem ok_93_13_9 : checkEntry [3, 4, 8, 16] 13 9 c_93_13_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_12 : I2Cert := (S 0 63 (L 12) (E [13,12,12]))
private theorem ok_93_13_12 : checkEntry [3, 4, 8, 16] 13 12 c_93_13_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_13 : I2Cert := (S 3 17591767073024 (E [45,13,13,13]) (E [13,13,13,13,13,13,13,13]))
private theorem ok_93_13_13 : checkEntry [3, 4, 8, 16] 13 13 c_93_13_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_0 : I2Cert := (E [14,14,14])
private theorem ok_93_14_0 : checkEntry [3, 4, 8, 16] 14 0 c_93_14_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_2 : I2Cert := (L 6)
private theorem ok_93_14_2 : checkEntry [3, 4, 8, 16] 14 2 c_93_14_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_4 : I2Cert := (L 6)
private theorem ok_93_14_4 : checkEntry [3, 4, 8, 16] 14 4 c_93_14_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_6 : I2Cert := (S 3 2690591 (S 2 264706145 (S 1 264706145 (L 6) (L 6)) (L 6)) (S 2 264706145 (S 1 264706145 (S 2 14666 (L 6) (L 6)) (L 6)) (L 6)))
private theorem ok_93_14_6 : checkEntry [3, 4, 8, 16] 14 6 c_93_14_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_8 : I2Cert := (E [14,14,14])
private theorem ok_93_14_8 : checkEntry [3, 4, 8, 16] 14 8 c_93_14_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_10 : I2Cert := (S 1 31 (L 14) (E [10,14,10]))
private theorem ok_93_14_10 : checkEntry [3, 4, 8, 16] 14 10 c_93_14_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_12 : I2Cert := (E [14,14,14])
private theorem ok_93_14_12 : checkEntry [3, 4, 8, 16] 14 12 c_93_14_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_14 : I2Cert := (S 3 17591767073024 (S 1 214042624 (E [14,14,14,14]) (E [14,14,14,14,14,14,14,14])) (E [14,14,14,14,14,14,14,14]))
private theorem ok_93_14_14 : checkEntry [3, 4, 8, 16] 14 14 c_93_14_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_0 : I2Cert := (E [3,3,5,3])
private theorem ok_93_15_0 : checkEntry [3, 4, 8, 16] 15 0 c_93_15_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_1 : I2Cert := (S 3 2690591 (E [1,3,5,1]) (S 2 336271 (E [1,3,3,1]) (S 1 336271 (E [1,3,5,1]) (S 0 65214563 (E [15,15,15,13]) (E [15,15,15,15,15,15,15,15])))))
private theorem ok_93_15_1 : checkEntry [3, 4, 8, 16] 15 1 c_93_15_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_2 : I2Cert := (S 3 2690591 (E [3,3,6,3]) (S 0 336271 (E [3,3,6,3]) (S 2 336271 (E [3,3,3,2]) (S 1 264706145 (S 1 13130 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (E [2,3,2,3,2,6,2,3])))))
private theorem ok_93_15_2 : checkEntry [3, 4, 8, 16] 15 2 c_93_15_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_3 : I2Cert := (S 3 2690591 (S 0 31 (E [3,3,3,3,3,3,3,3]) (E [3,3,7,3])) (S 2 336271 (S 0 65214563 (S 1 264706145 (E [3,3,3,3]) (L 3)) (E [3,3,3,3,3,3,3,3])) (S 0 65214563 (S 1 264706145 (S 0 6484 (S 1 13130 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,11])) (E [3,3,3,3,3,7,3,3])) (S 1 264706145 (S 1 13130 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,11])))))
private theorem ok_93_15_3 : checkEntry [3, 4, 8, 16] 15 3 c_93_15_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_4 : I2Cert := (S 3 2690591 (E [5,6,5,5]) (S 0 336271 (E [5,6,5,4]) (S 1 336271 (E [5,5,5,4]) (S 2 264706145 (S 2 14666 (E [5,6,5,5]) (E [15,15,15,15,15,15,15,15])) (E [4,5,4,6,4,5,4,5])))))
private theorem ok_93_15_4 : checkEntry [3, 4, 8, 16] 15 4 c_93_15_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_5 : I2Cert := (S 3 2690591 (E [5,7,5,5]) (S 1 336271 (S 0 65214563 (S 2 264706145 (E [5,5,5,5]) (E [15,15,15,15,15,15,15,13])) (L 5)) (S 0 65214563 (S 2 264706145 (S 0 6484 (S 2 14666 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,13])) (E [5,5,5,7,5,5,5,5])) (S 2 264706145 (S 2 14666 (E [15,15,15,15,15,15,15,13]) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,15])))))
private theorem ok_93_15_5 : checkEntry [3, 4, 8, 16] 15 5 c_93_15_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_6 : I2Cert := (S 3 2690591 (S 0 518079 (E [6,6,6,6]) (E [7,6,6,6])) (S 0 336271 (S 2 264706145 (S 1 264706145 (S 2 14666 (E [6,6,6,6]) (E [6,6,6,6,6,6,6,6])) (L 6)) (L 6)) (S 2 264706145 (S 1 264706145 (S 2 14666 (S 1 13130 (E [7,6,6,6]) (E [6,7,6,6,6,6,6,6])) (S 1 13130 (E [15,15,15,15,15,15,15,79]) (E [15,15,15,15,15,15,15,15,15,15,15,79]))) (S 2 14666 (E [6,7,6,6,6,6,6,6]) (E [6,6,7,6,6,6,6,6,6,6,6,6]))) (S 1 264706145 (S 1 13130 (E [6,7,6,6,6,6,6,6]) (E [6,6,7,6,6,6,6,6,6,6,6,6])) (L 7)))))
private theorem ok_93_15_6 : checkEntry [3, 4, 8, 16] 15 6 c_93_15_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_93_15_7 := fastProfs (nonaffMask [3, 4, 8, 16]) (slotsMaskOf [3, 4, 8, 16] 15) (slotsMaskOf [3, 4, 8, 16] 7)
private def cur_93_15_7_0 := partCur [3, 4, 8, 16] 15 7
private def cur_93_15_7_2 := splitIn cur_93_15_7_0 3 2690591
private def sub_93_15_7_3 : I2Cert := (S 0 65214563 (S 2 264706145 (S 0 1 (E [7,6,6,6,6,6,6,6]) (E [7,7,7,7])) (E [7,7,7,7,7,7,7,7])) (E [15,15,15,7,15,7,15,7]))
private theorem ok_sub_93_15_7_3 : checkI2Cert booksS2 bp_93_15_7 [3, 4, 8, 16] cur_93_15_7_2 sub_93_15_7_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_93_15_7_5 := splitOut cur_93_15_7_0 3 2690591
private def cur_93_15_7_6 := splitIn cur_93_15_7_5 0 65214563
private def sub_93_15_7_7 : I2Cert := (S 2 264706145 (S 1 264706145 (S 0 6484 (S 2 14666 (S 1 13130 (S 0 44 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (S 0 44 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15]))) (S 1 13130 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15]))) (S 2 14666 (S 1 13130 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (S 1 13130 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])))) (S 0 6484 (S 2 14666 (S 0 44 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (S 0 44 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))) (S 2 14666 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])))) (S 1 264706145 (S 0 6484 (S 1 13130 (E [15,15,15,15,15,15,15,15]) (S 0 44 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))) (S 1 13130 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))) (S 0 6484 (S 0 44 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))))
private theorem ok_sub_93_15_7_7 : checkI2Cert booksS2 bp_93_15_7 [3, 4, 8, 16] cur_93_15_7_6 sub_93_15_7_7 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_93_15_7_9 := splitOut cur_93_15_7_5 0 65214563
private def cur_93_15_7_10 := splitIn cur_93_15_7_9 2 264706145
private def sub_93_15_7_11 : I2Cert := (S 1 264706145 (S 2 14666 (S 1 13130 (E [15,15,15,15,15,15,15,15]) (S 3 1329 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (S 2 104 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])))) (S 1 13130 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))) (S 2 14666 (S 3 1329 (E [15,15,15,15,15,15,15,15,15,15,15,7]) (S 2 104 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))) (S 3 1329 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))))
private theorem ok_sub_93_15_7_11 : checkI2Cert booksS2 bp_93_15_7 [3, 4, 8, 16] cur_93_15_7_10 sub_93_15_7_11 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_93_15_7_13 := splitOut cur_93_15_7_9 2 264706145
private def sub_93_15_7_14 : I2Cert := (S 1 264706145 (S 1 13130 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (S 3 1329 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))) (S 3 1329 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (S 3 11 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,7]) (S 0 4301 (S 2 12691 (S 1 14611 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (S 1 84 (S 0 44 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])))) (S 1 14611 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))) (S 2 12691 (S 1 14611 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))))))
private theorem ok_sub_93_15_7_14 : checkI2Cert booksS2 bp_93_15_7 [3, 4, 8, 16] cur_93_15_7_13 sub_93_15_7_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_93_15_7 : I2Cert := (S 3 2690591 sub_93_15_7_3 (S 0 65214563 sub_93_15_7_7 (S 2 264706145 sub_93_15_7_11 sub_93_15_7_14)))
private theorem ok_93_15_7 : checkEntry [3, 4, 8, 16] 15 7 c_93_15_7 = true := (checkI2Cert_S ok_sub_93_15_7_3 (checkI2Cert_S ok_sub_93_15_7_7 (checkI2Cert_S ok_sub_93_15_7_11 ok_sub_93_15_7_14)))
private def c_93_15_8 : I2Cert := (E [9,10,11,9])
private theorem ok_93_15_8 : checkEntry [3, 4, 8, 16] 15 8 c_93_15_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_9 : I2Cert := (S 3 17591767073024 (S 0 31 (E [9,9,11,11,11,11,9,9]) (E [9,11,43,9])) (E [9,9,11,11,11,11,9,9]))
private theorem ok_93_15_9 : checkEntry [3, 4, 8, 16] 15 9 c_93_15_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_10 : I2Cert := (S 3 17591767073024 (S 1 2047 (E [11,11,10,10,11,11,10,10]) (E [14,10,11,10])) (E [14,14,10,10,11,11,10,10]))
private theorem ok_93_15_10 : checkEntry [3, 4, 8, 16] 15 10 c_93_15_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_11 : I2Cert := (S 3 17591767073024 (S 2 336271 (S 0 1 (E [11,10,10,10,11,10,10,10]) (E [11,11,11,11])) (S 0 65214563 (S 1 264706145 (S 3 4190224 (E [11,11,11,11]) (S 0 6484 (E [11,11,11,11]) (E [15,15,15,15,15,15,15,15]))) (E [11,11,11,11,11,11,11,11])) (S 0 127 (E [11,11,11,11,11,11,11,11]) (E [11,11,11,11,11,11,11,11])))) (S 0 2047 (E [11,11,11,11,11,11,11,11,11,11,11,11]) (E [11,11,11,11,11,11,11,11])))
private theorem ok_93_15_11 : checkEntry [3, 4, 8, 16] 15 11 c_93_15_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_12 : I2Cert := (S 3 17591767073024 (S 2 2047 (E [13,13,13,13,12,12,12,12]) (E [14,13,12,12])) (E [14,14,13,13,12,12,12,12]))
private theorem ok_93_15_12 : checkEntry [3, 4, 8, 16] 15 12 c_93_15_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_13 : I2Cert := (S 3 17591767073024 (S 1 336271 (E [13,13,13,13]) (S 0 65214563 (S 2 264706145 (E [13,13,13,13]) (E [13,13,13,13,13,13,13,13])) (S 0 127 (E [13,13,13,13,13,13,13,13]) (E [13,13,13,13,13,13,13,13])))) (S 0 31 (E [13,13,13,13,13,13,13,13,13,13,13,13]) (E [13,13,13,13,13,13,13,13])))
private theorem ok_93_15_13 : checkEntry [3, 4, 8, 16] 15 13 c_93_15_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_14 : I2Cert := (S 3 17591767073024 (S 0 336271 (S 1 214042624 (E [14,14,14,14]) (E [14,14,14,14,14,14,14,14])) (S 2 264706145 (S 1 264706145 (S 3 4190224 (S 2 14666 (E [14,14,14,14]) (E [14,14,14,14,14,14,14,14])) (S 2 14666 (S 0 648 (E [14,14,14,14]) (E [14,14,14,14,14,14,14,14])) (E [14,14,14,14,14,14,14,14]))) (S 0 952 (E [14,14,14,14,14,14,14,14]) (E [14,14,14,14,14,14,14,14,14,14,14,14]))) (S 0 155 (E [14,14,14,14,14,14,14,14]) (S 3 3144164 (E [15,14,14,14,14,14,14,14,14,14,14,14]) (S 1 196866016 (L 14) (S 0 26 (E [14,14,14,14,14,14,14,14]) (E [14,14,14,14,14,14,14,14,14,14,14,14]))))))) (S 0 336271 (E [14,14,14,14,14,14,14,14]) (S 1 230819840 (E [14,14,14,14,14,14,14,14]) (S 0 952 (E [14,14,14,14,14,14,14,14,14,14,14,14]) (E [14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14])))))
private theorem ok_93_15_14 : checkEntry [3, 4, 8, 16] 15 14 c_93_15_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_93_15_15 := fastProfs (nonaffMask [3, 4, 8, 16]) (slotsMaskOf [3, 4, 8, 16] 15) (slotsMaskOf [3, 4, 8, 16] 15)
private def cur_93_15_15_0 := partCur [3, 4, 8, 16] 15 15
private def cur_93_15_15_2 := splitIn cur_93_15_15_0 3 17591767073024
private def sub_93_15_15_3 : I2Cert := (S 0 65214563 (S 2 264706145 (S 1 264706145 (S 3 4190224 (S 0 6484 (S 2 14666 (E [15,15,15,15]) (S 1 13130 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15]))) (S 2 14666 (S 1 13130 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (S 0 15 (E [15,14,14,15,14,15,14,15]) (E [15,15,15,15,15,15,15,15])))) (S 0 6484 (S 2 14666 (S 0 3 (E [15,14,15,15,15,15,14,14]) (E [15,15,15,15])) (S 0 3 (E [15,14,14,14,14,15,14,14,14,14,14,14]) (E [15,15,15,15,15,15,15,15]))) (S 2 14666 (S 0 3 (E [15,14,14,15,14,15,14,14]) (E [15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,15])))) (S 3 4190224 (S 0 6484 (S 1 255 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (S 2 14666 (S 0 3 (E [15,14,14,14,14,14,14,14,15,14,14,14]) (E [15,15,15,15,15,15,15,15])) (S 0 1 (E [15,14,14,14,14,14,14,14,14,14,14,14]) (E [15,15,15,15,15,15,15,15,15,15,15,15])))) (S 0 6484 (S 0 40 (L 14) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (S 0 3 (E [15,14,14,14,14,14,14,14,15,14,14,14]) (E [15,15,15,15,15,15,15,15,15,15,15,15]))))) (S 1 264706145 (S 3 4190224 (S 0 6484 (S 0 3 (E [14,15,14,15,14,14,14,14]) (E [15,15,15,15,15,15,15,15])) (S 1 13130 (E [15,15,15,15,15,15,15,15]) (S 0 1 (E [15,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14]) (E [15,15,15,15,15,15,15,15,15,15,15,15])))) (S 0 6484 (S 0 40 (L 14) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (S 0 3 (E [15,14,14,14,14,15,14,14,14,14,14,14]) (E [15,15,15,15,15,15,15,15,15,15,15,15])))) (S 3 2047 (L 15) (E [15,15,15,15,15,15,15,15,15,15,15,15])))) (S 2 264706145 (S 1 264706145 (S 3 4190224 (S 1 13128 (E [13,13,13,15,13,15,13,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (S 2 14666 (S 1 13130 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (S 0 7 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15])))) (S 3 3151908 (E [7,7,7,7,7,7,7,7,7,7,7,7]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))) (S 1 264706145 (S 1 13128 (E [13,13,13,13,13,15,13,13,13,13,13,13]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))))
private theorem ok_sub_93_15_15_3 : checkI2Cert booksS2 bp_93_15_15 [3, 4, 8, 16] cur_93_15_15_2 sub_93_15_15_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_93_15_15_5 := splitOut cur_93_15_15_0 3 17591767073024
private def sub_93_15_15_6 : I2Cert := (S 0 65214563 (S 2 264706145 (S 1 264706145 (S 0 4944 (E [15,14,15,14,15,14,14,14]) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (S 0 4944 (E [14,15,14,14,14,14,14,15,14,14,14,14]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))) (S 1 214042624 (E [15,13,13,15,13,13,13,13,13,13,13,13]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))) (S 2 264706145 (S 1 214042624 (E [13,13,13,13,15,13,13,15,13,13,13,13]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])) (S 1 264706145 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (S 3 1622983 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])))))
private theorem ok_sub_93_15_15_6 : checkI2Cert booksS2 bp_93_15_15 [3, 4, 8, 16] cur_93_15_15_5 sub_93_15_15_6 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_93_15_15 : I2Cert := (S 3 17591767073024 sub_93_15_15_3 sub_93_15_15_6)
private theorem ok_93_15_15 : checkEntry [3, 4, 8, 16] 15 15 c_93_15_15 = true := (checkI2Cert_S ok_sub_93_15_15_3 ok_sub_93_15_15_6)
def certList_93 : List (Nat × Nat × I2Cert) := [(0,0,c_93_0_0),(1,0,c_93_1_0),(1,1,c_93_1_1),(2,0,c_93_2_0),(2,2,c_93_2_2),(3,0,c_93_3_0),(3,1,c_93_3_1),(3,2,c_93_3_2),(3,3,c_93_3_3),(4,0,c_93_4_0),(4,4,c_93_4_4),(5,0,c_93_5_0),(5,1,c_93_5_1),(5,4,c_93_5_4),(5,5,c_93_5_5),(6,0,c_93_6_0),(6,2,c_93_6_2),(6,4,c_93_6_4),(6,6,c_93_6_6),(7,0,c_93_7_0),(7,1,c_93_7_1),(7,2,c_93_7_2),(7,3,c_93_7_3),(7,4,c_93_7_4),(7,5,c_93_7_5),(7,6,c_93_7_6),(7,7,c_93_7_7),(8,0,c_93_8_0),(8,8,c_93_8_8),(9,0,c_93_9_0),(9,1,c_93_9_1),(9,8,c_93_9_8),(9,9,c_93_9_9),(10,0,c_93_10_0),(10,2,c_93_10_2),(10,8,c_93_10_8),(10,10,c_93_10_10),(11,0,c_93_11_0),(11,1,c_93_11_1),(11,2,c_93_11_2),(11,3,c_93_11_3),(11,8,c_93_11_8),(11,9,c_93_11_9),(11,10,c_93_11_10),(11,11,c_93_11_11),(12,0,c_93_12_0),(12,4,c_93_12_4),(12,8,c_93_12_8),(12,12,c_93_12_12),(13,0,c_93_13_0),(13,1,c_93_13_1),(13,4,c_93_13_4),(13,5,c_93_13_5),(13,8,c_93_13_8),(13,9,c_93_13_9),(13,12,c_93_13_12),(13,13,c_93_13_13),(14,0,c_93_14_0),(14,2,c_93_14_2),(14,4,c_93_14_4),(14,6,c_93_14_6),(14,8,c_93_14_8),(14,10,c_93_14_10),(14,12,c_93_14_12),(14,14,c_93_14_14),(15,0,c_93_15_0),(15,1,c_93_15_1),(15,2,c_93_15_2),(15,3,c_93_15_3),(15,4,c_93_15_4),(15,5,c_93_15_5),(15,6,c_93_15_6),(15,7,c_93_15_7),(15,8,c_93_15_8),(15,9,c_93_15_9),(15,10,c_93_15_10),(15,11,c_93_15_11),(15,12,c_93_15_12),(15,13,c_93_15_13),(15,14,c_93_15_14),(15,15,c_93_15_15)]
theorem part_93_ok : checkPartCerts [3, 4, 8, 16] certList_93 = true := checkPartCerts_of_all [3, 4, 8, 16] certList_93 (by decide +kernel) (A ok_93_0_0 (A ok_93_1_0 (A ok_93_1_1 (A ok_93_2_0 (A ok_93_2_2 (A ok_93_3_0 (A ok_93_3_1 (A ok_93_3_2 (A ok_93_3_3 (A ok_93_4_0 (A ok_93_4_4 (A ok_93_5_0 (A ok_93_5_1 (A ok_93_5_4 (A ok_93_5_5 (A ok_93_6_0 (A ok_93_6_2 (A ok_93_6_4 (A ok_93_6_6 (A ok_93_7_0 (A ok_93_7_1 (A ok_93_7_2 (A ok_93_7_3 (A ok_93_7_4 (A ok_93_7_5 (A ok_93_7_6 (A ok_93_7_7 (A ok_93_8_0 (A ok_93_8_8 (A ok_93_9_0 (A ok_93_9_1 (A ok_93_9_8 (A ok_93_9_9 (A ok_93_10_0 (A ok_93_10_2 (A ok_93_10_8 (A ok_93_10_10 (A ok_93_11_0 (A ok_93_11_1 (A ok_93_11_2 (A ok_93_11_3 (A ok_93_11_8 (A ok_93_11_9 (A ok_93_11_10 (A ok_93_11_11 (A ok_93_12_0 (A ok_93_12_4 (A ok_93_12_8 (A ok_93_12_12 (A ok_93_13_0 (A ok_93_13_1 (A ok_93_13_4 (A ok_93_13_5 (A ok_93_13_8 (A ok_93_13_9 (A ok_93_13_12 (A ok_93_13_13 (A ok_93_14_0 (A ok_93_14_2 (A ok_93_14_4 (A ok_93_14_6 (A ok_93_14_8 (A ok_93_14_10 (A ok_93_14_12 (A ok_93_14_14 (A ok_93_15_0 (A ok_93_15_1 (A ok_93_15_2 (A ok_93_15_3 (A ok_93_15_4 (A ok_93_15_5 (A ok_93_15_6 (A ok_93_15_7 (A ok_93_15_8 (A ok_93_15_9 (A ok_93_15_10 (A ok_93_15_11 (A ok_93_15_12 (A ok_93_15_13 (A ok_93_15_14 (A ok_93_15_15 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def certList_94 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 66)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_94_ok : checkPartCerts [1, 2] certList_94 = true := by rw [checkPartCertsF_eq]; decide +kernel
end
end Koala6978.Band78A1.CaseI2Certs1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.CaseI2Certs1
noncomputable section

open Koala6978.Band78.CaseI2Core
open Koala6978.Band78.CertDecode
open Koala6978.Band78A1.CaseI2Data

def certList_95 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_95_ok : checkPartCerts [17, 2] certList_95 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_96 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_96_ok : checkPartCerts [1, 18] certList_96 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_97 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(S 0 66263137 (S 0 6442 (E [7,3]) (E [7,3])) (E [7,3]))),(2,0,(L 35)),(2,2,(L 39)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(S 2 2690591 (L 4) (L 0))),(4,4,(L 4)),(5,0,(L 1)),(5,1,(S 2 2690591 (S 0 66263137 (S 2 1063 (E [7,5]) (S 0 6442 (E [7,5]) (S 1 341 (L 5) (E [7,7,7])))) (E [7,7,7,5])) (L 1))),(5,4,(E [5,4])),(5,5,(E [5,5,5])),(6,0,(L 39)),(6,2,(L 7)),(6,4,(L 6)),(6,6,(L 39)),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(L 38)),(7,5,(L 38)),(7,6,(L 39)),(7,7,(L 71))]
theorem part_97_ok : checkPartCerts [1, 2, 16] certList_97 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_98 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 65)),(3,1,(E [1,1])),(3,2,(L 34)),(3,3,(E [35,35]))]
theorem part_98_ok : checkPartCerts [9, 2] certList_98 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_99 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 0)),(1,1,(E [1,1])),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 2)),(3,1,(S 0 39913571 (L 2) (E [1,1,1,1]))),(3,2,(L 2)),(3,3,(S 0 40048871 (L 66) (L 193)))]
theorem part_99_ok : checkPartCerts [25, 2] certList_99 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_100 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_100_ok : checkPartCerts [9, 18] certList_100 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_101 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 1)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 3)),(3,0,(L 1)),(3,1,(L 3)),(3,2,(L 2)),(3,3,(L 3)),(4,0,(L 0)),(4,4,(L 39)),(5,0,(L 1)),(5,1,(L 1)),(5,4,(L 39)),(5,5,(L 39)),(6,0,(L 2)),(6,2,(L 2)),(6,4,(L 39)),(6,6,(L 71)),(7,0,(L 35)),(7,1,(L 3)),(7,2,(L 3)),(7,3,(L 3)),(7,4,(L 71)),(7,5,(L 71)),(7,6,(L 71)),(7,7,(L 199))]
theorem part_101_ok : checkPartCerts [9, 2, 16] certList_101 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_102 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 33)),(3,1,(L 1)),(3,2,(L 2)),(3,3,(L 66))]
theorem part_102_ok : checkPartCerts [1, 10] certList_102 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_103 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_103_ok : checkPartCerts [17, 10] certList_103 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_104 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 35)),(2,2,(L 2)),(3,0,(L 1)),(3,1,(L 35)),(3,2,(L 34)),(3,3,(L 131))]
theorem part_104_ok : checkPartCerts [1, 26] certList_104 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_105 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 3)),(2,0,(L 39)),(2,2,(L 39)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(E [7,7,7])),(6,0,(L 39)),(6,2,(L 71)),(6,4,(L 7)),(6,6,(L 39)),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 71)),(7,3,(L 39)),(7,4,(L 39)),(7,5,(L 39)),(7,6,(L 39)),(7,7,(L 135))]
theorem part_105_ok : checkPartCerts [1, 10, 16] certList_105 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_106 : List (Nat × Nat × I2Cert) := [(0,0,(S 0 341 (L 0) (S 2 341 (L 1) (E [38,37])))),(1,0,(S 0 336271 (S 0 275 (S 2 341 (L 0) (E [6,5])) (S 2 341 (L 0) (E [5,5]))) (L 1))),(1,1,(S 0 66263137 (S 0 6442 (S 0 56 (S 0 4 (L 0) (S 2 341 (L 1) (S 1 341 (L 1) (L 1)))) (E [7,5])) (S 2 341 (E [7,3]) (S 1 341 (E [7,5]) (L 1)))) (S 2 341 (L 1) (S 1 341 (L 1) (E [7,5,3]))))),(2,0,(S 1 336271 (S 1 275 (S 0 341 (L 0) (E [39,3])) (L 39)) (L 2))),(2,2,(L 2)),(3,0,(L 34)),(3,1,(S 1 336271 (S 0 66263137 (L 1) (L 1)) (E [39,39,39]))),(3,2,(L 2)),(3,3,(L 34)),(4,0,(S 2 336271 (S 2 275 (S 0 341 (L 0) (E [6,5])) (S 0 341 (L 0) (E [6,5]))) (L 4))),(4,4,(L 4)),(5,0,(E [1,4])),(5,1,(S 2 336271 (S 0 66263137 (S 0 6442 (L 1) (S 2 275 (S 1 341 (L 5) (L 1)) (S 1 341 (L 5) (L 1)))) (L 1)) (S 0 66263137 (E [1,1,5]) (E [1,1,1,1,1,5])))),(5,4,(S 0 518023 (L 4) (E [5,4,4]))),(5,5,(S 0 66263137 (S 2 264706145 (S 0 6442 (E [5,5,5]) (S 2 14666 (S 0 1 (E [5,4,4,4,4,4]) (L 5)) (E [5,5,5,5,5,5]))) (S 2 7 (E [5,5,5,5,5,5]) (E [5,5,5,5,5,5]))) (S 2 264706145 (E [5,5,5,5,5,5]) (S 1 341 (S 2 207 (E [5,5,5,5,5,5]) (S 0 255 (E [5,5,5,5,5,5]) (E [5,5,5,5,5,5]))) (S 0 4505 (S 2 12691 (S 0 53 (E [5,5,5,5,5,5]) (S 1 1 (E [5,5,5,5,5,5]) (E [5,5,5,5,5,5,5,5,5]))) (S 0 53 (S 2 1 (E [5,5,5,5,5,5]) (E [5,5,5,5,5,5])) (S 2 1 (E [5,5,5,5,5,5,5,5,5]) (E [5,5,5,5,5,5,5,5,5])))) (S 2 7 (S 0 3 (E [5,5,5,5,5,5]) (E [5,5,5,5,5,5])) (E [5,5,5,5,5,5,5,5,5]))))))),(6,0,(L 34)),(6,2,(L 2)),(6,4,(E [7,7])),(6,6,(S 1 31 (L 38) (E [6,38,38]))),(7,0,(L 66)),(7,1,(L 34)),(7,2,(L 34)),(7,3,(L 34)),(7,4,(E [39,39,39])),(7,5,(E [39,39,39])),(7,6,(S 1 31 (L 38) (E [38,38,38]))),(7,7,(S 1 31 (L 70) (E [70,70,70])))]
theorem part_106_ok : checkPartCerts [1, 2, 8] certList_106 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_107 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 0)),(1,1,(L 1)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 2)),(3,1,(L 3)),(3,2,(L 2)),(3,3,(L 35)),(4,0,(L 2)),(4,4,(L 6)),(5,0,(L 4)),(5,1,(L 5)),(5,4,(L 4)),(5,5,(E [5,5,5])),(6,0,(L 2)),(6,2,(L 2)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(L 35)),(7,1,(E [1,3,3])),(7,2,(L 6)),(7,3,(E [3,3,3])),(7,4,(L 6)),(7,5,(E [5,5,5])),(7,6,(L 6)),(7,7,(S 0 39913472 (E [70,70,70]) (E [71,71,71,71,71,71])))]
theorem part_107_ok : checkPartCerts [17, 2, 8] certList_107 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_108 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 39)),(2,2,(L 39)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(E [7,5,7])),(6,0,(L 39)),(6,2,(L 7)),(6,4,(L 71)),(6,6,(L 39)),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(L 71)),(7,5,(L 71)),(7,6,(L 39)),(7,7,(L 135))]
theorem part_108_ok : checkPartCerts [1, 18, 8] certList_108 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_109 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(S 2 168143 (L 35) (L 0))),(4,4,(S 2 53927869675775 (L 3) (L 4))),(5,0,(L 1)),(5,1,(S 2 168143 (E [7,1]) (S 0 66263137 (S 0 6442 (S 2 332 (L 1) (L 1)) (L 1)) (L 1)))),(5,4,(S 2 53927869675775 (L 1) (E [5,4,4,4]))),(5,5,(S 2 35131774469891 (S 2 4180112 (S 2 15 (E [5,5,5,5,5,5]) (L 5)) (S 2 67 (L 1) (E [5,5,5,5,5,5]))) (S 0 66263137 (S 2 15179775 (L 3) (L 5)) (S 2 15179775 (L 1) (L 5))))),(6,0,(L 2)),(6,2,(S 2 168143 (L 35) (L 2))),(6,4,(S 2 53927869544703 (L 2) (E [4,4,4,36]))),(6,6,(S 2 53927869675775 (L 2) (E [6,6,38]))),(7,0,(L 35)),(7,1,(L 3)),(7,2,(S 2 168143 (L 35) (S 0 336271 (L 2) (S 1 130488417 (L 3) (L 3))))),(7,3,(S 2 168143 (L 35) (S 0 66263137 (S 1 130488417 (L 3) (L 3)) (S 1 130488417 (L 3) (L 3))))),(7,4,(S 2 53927869544703 (L 3) (E [5,4,5,4,4,36]))),(7,5,(S 2 53927869544703 (L 3) (E [5,5,5,5,5,36]))),(7,6,(S 2 53927869675775 (L 34) (E [7,6,6,6,6,38]))),(7,7,(S 2 53927869675775 (L 130) (E [71,71,134])))]
theorem part_109_ok : checkPartCerts [1, 2, 24] certList_109 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_110_0_0 : I2Cert := (S 0 341 (S 2 341 (L 42) (S 3 341 (L 38) (E [46,44]))) (S 2 341 (S 3 341 (L 38) (L 32)) (S 3 341 (E [39,39]) (L 32))))
private theorem ok_110_0_0 : checkEntry [1, 2, 8, 16] 0 0 c_110_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_1_0 : I2Cert := (S 0 336271 (S 0 275 (S 2 341 (L 1) (E [7,5])) (S 2 341 (L 3) (L 0))) (L 1))
private theorem ok_110_1_0 : checkEntry [1, 2, 8, 16] 1 0 c_110_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_1_1 : I2Cert := (S 0 66263137 (S 0 6442 (S 0 56 (S 0 4 (E [15,7]) (S 2 341 (E [15,3]) (S 3 341 (E [15,7]) (E [15,13,7])))) (S 2 341 (L 1) (S 3 341 (L 1) (E [15,13,7])))) (S 2 341 (S 3 341 (L 3) (S 1 341 (L 1) (L 1))) (S 3 341 (S 1 341 (L 5) (L 1)) (S 1 341 (L 1) (L 1))))) (S 2 341 (S 3 341 (E [13,3]) (S 1 341 (E [13,9]) (E [13,11,3]))) (S 3 341 (S 1 341 (E [13,5]) (E [13,7,7])) (S 1 341 (E [13,13,5]) (E [13,13,13,7])))))
private theorem ok_110_1_1 : checkEntry [1, 2, 8, 16] 1 1 c_110_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_2_0 : I2Cert := (S 1 336271 (S 1 275 (S 0 341 (L 6) (E [7,7])) (S 0 341 (L 6) (E [7,7]))) (E [15,35]))
private theorem ok_110_2_0 : checkEntry [1, 2, 8, 16] 2 0 c_110_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_2_2 : I2Cert := (E [47,39])
private theorem ok_110_2_2 : checkEntry [1, 2, 8, 16] 2 2 c_110_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_3_0 : I2Cert := (E [3,3])
private theorem ok_110_3_0 : checkEntry [1, 2, 8, 16] 3 0 c_110_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_3_1 : I2Cert := (S 1 336271 (S 0 66263137 (S 0 6442 (S 1 275 (S 0 56 (S 0 4 (L 3) (S 2 341 (L 3) (E [15,7,11]))) (E [15,7])) (S 0 56 (S 0 4 (L 3) (S 2 341 (L 3) (E [15,7,11]))) (E [15,7]))) (S 1 275 (S 2 341 (L 35) (E [15,7,7])) (S 2 341 (L 3) (L 1)))) (S 1 275 (S 2 341 (L 35) (E [15,15,47,7,47,11])) (S 2 341 (L 35) (E [15,15,47,7,11,11])))) (E [47,47,7]))
private theorem ok_110_3_1 : checkEntry [1, 2, 8, 16] 3 1 c_110_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_3_2 : I2Cert := (E [47,39])
private theorem ok_110_3_2 : checkEntry [1, 2, 8, 16] 3 2 c_110_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_3_3 : I2Cert := (E [47,47,39])
private theorem ok_110_3_3 : checkEntry [1, 2, 8, 16] 3 3 c_110_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_4_0 : I2Cert := (S 2 336271 (S 2 275 (S 0 341 (L 4) (E [6,5])) (S 0 341 (L 6) (E [6,5]))) (L 4))
private theorem ok_110_4_0 : checkEntry [1, 2, 8, 16] 4 0 c_110_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_4_4 : I2Cert := (S 2 264706145 (S 2 14666 (S 2 104 (E [15,7]) (S 0 341 (L 4) (S 3 341 (L 4) (L 4)))) (S 0 341 (L 4) (S 3 341 (L 4) (L 4)))) (S 0 341 (E [14,6]) (S 3 341 (E [14,6]) (S 1 341 (E [14,14,12]) (E [14,47,14,7])))))
private theorem ok_110_4_4 : checkEntry [1, 2, 8, 16] 4 4 c_110_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_5_0 : I2Cert := (S 0 336271 (L 4) (S 2 336271 (L 1) (L 5)))
private theorem ok_110_5_0 : checkEntry [1, 2, 8, 16] 5 0 c_110_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_5_1 : I2Cert := (S 2 336271 (S 0 66263137 (S 0 6442 (S 2 275 (S 0 56 (S 0 4 (E [15,7]) (S 3 341 (E [15,7]) (E [15,13,7]))) (L 1)) (S 0 56 (S 0 4 (E [15,7]) (S 3 341 (E [15,7]) (E [15,13,7]))) (S 3 341 (L 5) (E [15,13,13])))) (S 2 275 (S 3 341 (L 1) (L 1)) (S 3 341 (L 1) (S 1 341 (L 1) (L 1))))) (S 2 275 (S 3 341 (L 1) (L 1)) (S 3 341 (L 1) (E [15,15,47,13,7,7])))) (S 0 66263137 (S 0 6442 (L 5) (L 5)) (L 5)))
private theorem ok_110_5_1 : checkEntry [1, 2, 8, 16] 5 1 c_110_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_5_4 : I2Cert := (S 0 336271 (S 2 264706145 (S 2 14666 (S 0 275 (S 2 104 (E [15,7]) (S 3 341 (L 5) (L 4))) (S 2 104 (E [15,7]) (S 3 341 (L 5) (L 4)))) (S 0 275 (S 3 341 (L 5) (L 4)) (S 3 341 (L 5) (L 4)))) (S 0 275 (S 3 341 (E [15,15,7,13]) (L 4)) (S 3 341 (L 4) (L 4)))) (E [13,13,7]))
private theorem ok_110_5_4 : checkEntry [1, 2, 8, 16] 5 4 c_110_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_5_5 : I2Cert := (S 0 66263137 (S 2 264706145 (S 0 6442 (S 2 14666 (E [13,13,7]) (S 0 56 (S 0 4 (E [15,15,13]) (E [15,15,15,15,7,7])) (E [15,15,15,15,13,13]))) (S 2 14666 (S 2 104 (E [15,13,7]) (L 5)) (E [13,15,15,13,5,5]))) (S 0 6442 (E [13,15,15,13,7,7]) (S 3 341 (E [13,15,15,13,7,7]) (S 1 341 (E [13,15,15,13,5,5]) (E [13,15,13,13,15,13,7,7]))))) (S 2 264706145 (S 2 14666 (E [13,15,15,13,7,7]) (S 3 341 (E [13,15,15,13,7,7]) (S 1 341 (E [13,15,15,13,7,7]) (E [13,15,13,13,15,13,7,7])))) (S 3 341 (E [13,15,15,13,7,7]) (S 1 341 (E [13,15,15,13,5,5]) (E [13,15,13,13,15,13,7,7])))))
private theorem ok_110_5_5 : checkEntry [1, 2, 8, 16] 5 5 c_110_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_6_0 : I2Cert := (E [39,39])
private theorem ok_110_6_0 : checkEntry [1, 2, 8, 16] 6 0 c_110_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_6_2 : I2Cert := (L 7)
private theorem ok_110_6_2 : checkEntry [1, 2, 8, 16] 6 2 c_110_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_6_4 : I2Cert := (S 1 336271 (S 2 264706145 (S 1 275 (L 4) (S 2 14666 (E [15,39]) (S 0 341 (L 6) (L 4)))) (E [15,15,39,47])) (E [47,47,7]))
private theorem ok_110_6_4 : checkEntry [1, 2, 8, 16] 6 4 c_110_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_6_6 : I2Cert := (E [39,39,39])
private theorem ok_110_6_6 : checkEntry [1, 2, 8, 16] 6 6 c_110_6_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_7_0 : I2Cert := (E [47,7,7])
private theorem ok_110_7_0 : checkEntry [1, 2, 8, 16] 7 0 c_110_7_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_7_1 : I2Cert := (E [15,7,7])
private theorem ok_110_7_1 : checkEntry [1, 2, 8, 16] 7 1 c_110_7_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_7_2 : I2Cert := (L 7)
private theorem ok_110_7_2 : checkEntry [1, 2, 8, 16] 7 2 c_110_7_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_7_3 : I2Cert := (L 39)
private theorem ok_110_7_3 : checkEntry [1, 2, 8, 16] 7 3 c_110_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_7_4 : I2Cert := (E [47,7,7])
private theorem ok_110_7_4 : checkEntry [1, 2, 8, 16] 7 4 c_110_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_7_5 : I2Cert := (S 1 336271 (S 0 66263137 (S 2 264706145 (S 0 6442 (E [47,47,7]) (S 1 275 (E [47,47,39]) (S 2 14666 (E [47,47,7]) (E [47,15,15,47,7,7])))) (E [47,15,15,47,7,47])) (E [47,15,15,47,47,7])) (E [47,47,47,7]))
private theorem ok_110_7_5 : checkEntry [1, 2, 8, 16] 7 5 c_110_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_7_6 : I2Cert := (E [7,7,7])
private theorem ok_110_7_6 : checkEntry [1, 2, 8, 16] 7 6 c_110_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_7_7 : I2Cert := (E [47,39,39,39])
private theorem ok_110_7_7 : checkEntry [1, 2, 8, 16] 7 7 c_110_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_8_0 : I2Cert := (S 3 2690591 (S 3 1063 (S 0 341 (L 8) (S 2 341 (L 8) (L 0))) (S 0 341 (L 8) (S 2 341 (L 8) (L 0)))) (L 0))
private theorem ok_110_8_0 : checkEntry [1, 2, 8, 16] 8 0 c_110_8_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_8_8 : I2Cert := (S 3 17591767073024 (S 3 4190224 (S 3 1864 (L 8) (L 8)) (S 0 341 (L 10) (S 2 341 (L 10) (L 8)))) (L 8))
private theorem ok_110_8_8 : checkEntry [1, 2, 8, 16] 8 8 c_110_8_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_9_0 : I2Cert := (S 3 2690591 (S 0 336271 (S 3 1063 (S 0 275 (L 0) (L 0)) (S 0 275 (L 0) (S 2 341 (L 9) (L 1)))) (S 3 1063 (S 2 341 (L 9) (L 1)) (S 2 341 (L 9) (L 1)))) (L 1))
private theorem ok_110_9_0 : checkEntry [1, 2, 8, 16] 9 0 c_110_9_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_9_1 : I2Cert := (S 3 2690591 (S 0 66263137 (S 3 1063 (S 0 6442 (S 0 56 (S 0 4 (E [15,13]) (S 2 341 (E [15,9]) (E [15,13,13]))) (S 2 341 (L 9) (E [15,13,13]))) (S 2 341 (E [15,9]) (S 1 341 (E [15,13,13]) (L 1)))) (S 0 6442 (S 0 56 (S 0 4 (E [15,13]) (S 2 341 (E [15,9]) (E [15,13,13]))) (S 2 341 (L 1) (E [15,13,13]))) (S 2 341 (S 1 341 (L 9) (E [15,13,11])) (S 1 341 (E [15,13,13]) (L 1))))) (S 3 1063 (S 2 341 (L 1) (E [15,15,13,13,15,13])) (S 2 341 (E [15,15,13,9]) (L 1)))) (S 0 66263137 (L 1) (E [15,15,13,13,15,13])))
private theorem ok_110_9_1 : checkEntry [1, 2, 8, 16] 9 1 c_110_9_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_9_8 : I2Cert := (E [9,15])
private theorem ok_110_9_8 : checkEntry [1, 2, 8, 16] 9 8 c_110_9_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_9_9 : I2Cert := (S 3 17591767073024 (S 0 66263137 (S 3 4190224 (S 0 6442 (E [15,13,15]) (S 3 1864 (E [15,13,15]) (E [15,15,13,13,15,15]))) (S 0 6442 (L 9) (E [15,15,13,13,15,15]))) (E [15,15,13,13,15,15])) (E [15,15,13,13,15,11]))
private theorem ok_110_9_9 : checkEntry [1, 2, 8, 16] 9 9 c_110_9_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_10_0 : I2Cert := (E [47,43])
private theorem ok_110_10_0 : checkEntry [1, 2, 8, 16] 10 0 c_110_10_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_10_2 : I2Cert := (E [15,11])
private theorem ok_110_10_2 : checkEntry [1, 2, 8, 16] 10 2 c_110_10_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_10_8 : I2Cert := (E [15,15])
private theorem ok_110_10_8 : checkEntry [1, 2, 8, 16] 10 8 c_110_10_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_10_10 : I2Cert := (E [47,47,47])
private theorem ok_110_10_10 : checkEntry [1, 2, 8, 16] 10 10 c_110_10_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_11_0 : I2Cert := (E [47,47,11])
private theorem ok_110_11_0 : checkEntry [1, 2, 8, 16] 11 0 c_110_11_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_11_1 : I2Cert := (E [15,15,11])
private theorem ok_110_11_1 : checkEntry [1, 2, 8, 16] 11 1 c_110_11_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_11_2 : I2Cert := (E [15,15,11])
private theorem ok_110_11_2 : checkEntry [1, 2, 8, 16] 11 2 c_110_11_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_11_3 : I2Cert := (E [47,47,43])
private theorem ok_110_11_3 : checkEntry [1, 2, 8, 16] 11 3 c_110_11_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_11_8 : I2Cert := (E [47,47,47])
private theorem ok_110_11_8 : checkEntry [1, 2, 8, 16] 11 8 c_110_11_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_11_9 : I2Cert := (E [15,15,15])
private theorem ok_110_11_9 : checkEntry [1, 2, 8, 16] 11 9 c_110_11_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_11_10 : I2Cert := (E [15,15,15])
private theorem ok_110_11_10 : checkEntry [1, 2, 8, 16] 11 10 c_110_11_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_11_11 : I2Cert := (E [47,47,47,47])
private theorem ok_110_11_11 : checkEntry [1, 2, 8, 16] 11 11 c_110_11_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_12_0 : I2Cert := (S 3 2690591 (S 2 336271 (S 3 1063 (L 0) (S 2 275 (L 0) (S 0 341 (L 0) (L 1)))) (S 3 1063 (S 0 341 (L 4) (L 4)) (S 0 341 (L 4) (L 4)))) (L 4))
private theorem ok_110_12_0 : checkEntry [1, 2, 8, 16] 12 0 c_110_12_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_12_4 : I2Cert := (S 3 2690591 (S 2 264706145 (S 3 1063 (S 2 14666 (S 2 104 (L 0) (S 0 341 (L 12) (L 4))) (S 0 341 (L 4) (L 4))) (S 2 14666 (S 2 104 (L 0) (S 0 341 (E [15,46]) (L 4))) (S 0 341 (L 4) (L 4)))) (S 3 1063 (S 0 341 (L 4) (L 4)) (S 0 341 (L 4) (L 4)))) (L 4))
private theorem ok_110_12_4 : checkEntry [1, 2, 8, 16] 12 4 c_110_12_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_12_8 : I2Cert := (E [12,15])
private theorem ok_110_12_8 : checkEntry [1, 2, 8, 16] 12 8 c_110_12_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_12_12 : I2Cert := (S 3 17591767073024 (L 12) (L 12))
private theorem ok_110_12_12 : checkEntry [1, 2, 8, 16] 12 12 c_110_12_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_0 : I2Cert := (L 5)
private theorem ok_110_13_0 : checkEntry [1, 2, 8, 16] 13 0 c_110_13_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_1 : I2Cert := (S 3 2690591 (S 2 336271 (S 0 66263137 (L 1) (L 1)) (S 0 66263137 (S 3 1063 (L 5) (L 5)) (L 5))) (S 2 336271 (S 0 66263137 (L 5) (L 3)) (S 0 66263137 (L 5) (L 5))))
private theorem ok_110_13_1 : checkEntry [1, 2, 8, 16] 13 1 c_110_13_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_4 : I2Cert := (S 3 2690591 (S 0 336271 (L 4) (S 2 264706145 (L 5) (L 5))) (S 0 336271 (L 5) (S 2 264706145 (L 5) (L 5))))
private theorem ok_110_13_4 : checkEntry [1, 2, 8, 16] 13 4 c_110_13_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_5 : I2Cert := (S 3 2690591 (S 0 66263137 (S 2 264706145 (S 3 1063 (S 0 6442 (S 2 14666 (E [15,15,13]) (S 0 56 (S 0 4 (E [15,15,47]) (E [15,15,15,15,13,13])) (L 5))) (S 2 14666 (S 2 104 (L 1) (E [15,15,15,15,13,13])) (L 5))) (S 0 6442 (S 2 14666 (E [15,15,13]) (S 0 56 (S 0 4 (E [15,15,47]) (E [15,15,15,15,13,13])) (L 5))) (S 2 14666 (S 2 104 (L 1) (E [15,15,15,15,13,13])) (S 1 341 (L 5) (L 5))))) (S 3 1063 (S 0 6442 (E [15,15,15,15,15,13]) (S 1 341 (L 5) (L 5))) (S 0 6442 (E [15,15,15,15,15,13]) (S 1 341 (L 5) (L 5))))) (S 2 264706145 (S 3 1063 (S 2 14666 (L 5) (S 1 341 (L 5) (L 5))) (S 2 14666 (L 5) (S 1 341 (L 5) (L 5)))) (L 5))) (S 0 66263137 (S 2 264706145 (S 0 6442 (S 2 14666 (L 5) (E [15,15,15,15,15,15,15,13])) (S 2 14666 (E [15,15,15,15,15,15,15,13]) (E [15,15,15,15,15,15,15,15,15,15,15,13]))) (S 0 6442 (L 5) (L 5))) (S 2 264706145 (S 2 14666 (L 5) (L 5)) (L 5))))
private theorem ok_110_13_5 : checkEntry [1, 2, 8, 16] 13 5 c_110_13_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_8 : I2Cert := (E [13,13,13])
private theorem ok_110_13_8 : checkEntry [1, 2, 8, 16] 13 8 c_110_13_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_9 : I2Cert := (S 3 17591767073024 (S 2 336271 (L 9) (S 0 31 (L 13) (E [9,9,13,9]))) (E [9,9,13,13,9,9]))
private theorem ok_110_13_9 : checkEntry [1, 2, 8, 16] 13 9 c_110_13_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_12 : I2Cert := (S 2 2047 (L 13) (E [13,12,12]))
private theorem ok_110_13_12 : checkEntry [1, 2, 8, 16] 13 12 c_110_13_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_13 : I2Cert := (S 3 17591767073024 (S 0 66263137 (S 2 264706145 (E [13,13,13,13]) (L 13)) (L 13)) (S 0 66263137 (E [13,13,13,13,13,13,13,13]) (L 13)))
private theorem ok_110_13_13 : checkEntry [1, 2, 8, 16] 13 13 c_110_13_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_0 : I2Cert := (E [47,47,47])
private theorem ok_110_14_0 : checkEntry [1, 2, 8, 16] 14 0 c_110_14_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_2 : I2Cert := (E [47,47,47])
private theorem ok_110_14_2 : checkEntry [1, 2, 8, 16] 14 2 c_110_14_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_4 : I2Cert := (S 3 2690591 (E [79,79,79]) (S 1 336271 (E [79,79,79]) (S 2 264706145 (L 6) (L 6))))
private theorem ok_110_14_4 : checkEntry [1, 2, 8, 16] 14 4 c_110_14_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_6 : I2Cert := (S 3 2690591 (S 2 264706145 (S 1 130488417 (E [79,79,79]) (L 6)) (E [15,79,47,15,79,79])) (S 2 264706145 (S 1 130488417 (S 2 14666 (E [79,79,79,79]) (L 70)) (L 70)) (E [79,79,15,79,79,15,15,79])))
private theorem ok_110_14_6 : checkEntry [1, 2, 8, 16] 14 6 c_110_14_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_8 : I2Cert := (E [15,15,15])
private theorem ok_110_14_8 : checkEntry [1, 2, 8, 16] 14 8 c_110_14_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_10 : I2Cert := (E [15,15,15])
private theorem ok_110_14_10 : checkEntry [1, 2, 8, 16] 14 10 c_110_14_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_12 : I2Cert := (E [47,47,14])
private theorem ok_110_14_12 : checkEntry [1, 2, 8, 16] 14 12 c_110_14_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_14 : I2Cert := (S 3 17591767073024 (E [47,79,79,79]) (L 78))
private theorem ok_110_14_14 : checkEntry [1, 2, 8, 16] 14 14 c_110_14_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_0 : I2Cert := (L 70)
private theorem ok_110_15_0 : checkEntry [1, 2, 8, 16] 15 0 c_110_15_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_1 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_1 : checkEntry [1, 2, 8, 16] 15 1 c_110_15_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_2 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_2 : checkEntry [1, 2, 8, 16] 15 2 c_110_15_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_3 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_3 : checkEntry [1, 2, 8, 16] 15 3 c_110_15_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_4 : I2Cert := (S 3 2690591 (E [79,79,79,79]) (S 0 336271 (S 1 336271 (E [79,79,79,79]) (S 2 264706145 (L 6) (L 6))) (S 1 336271 (E [79,79,79,79]) (S 2 264706145 (L 70) (L 7)))))
private theorem ok_110_15_4 : checkEntry [1, 2, 8, 16] 15 4 c_110_15_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_5 : I2Cert := (S 3 2690591 (E [79,79,79,79]) (S 1 336271 (E [79,79,79,79]) (S 0 66263137 (S 2 264706145 (E [79,79,79,79]) (E [15,79,15,79,15,15,15,79])) (S 2 264706145 (E [47,15,15,79,15,79,15,79]) (E [47,15,15,15,15,79,15,47,15,15,15,79])))))
private theorem ok_110_15_5 : checkEntry [1, 2, 8, 16] 15 5 c_110_15_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_6 : I2Cert := (S 3 2690591 (S 0 336271 (S 2 264706145 (L 70) (E [15,79,15,79,47,15,15,79])) (S 2 264706145 (S 1 130488417 (E [79,79,79,79]) (E [15,79,15,15,15,79,15,79])) (E [15,79,15,79,47,15,15,79]))) (S 0 336271 (S 2 264706145 (S 1 130488417 (S 2 14666 (E [79,79,79,79]) (L 70)) (E [15,79,15,15,15,79,15,79])) (E [15,79,15,79,47,47,15,79])) (S 2 264706145 (S 1 130488417 (S 2 14666 (E [79,79,79,79]) (E [15,79,47,79,47,15,15,79])) (E [15,79,47,15,15,79,15,79])) (E [15,79,15,79,47,47,15,79]))))
private theorem ok_110_15_6 : checkEntry [1, 2, 8, 16] 15 6 c_110_15_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_7 : I2Cert := (S 3 2690591 (S 0 66263137 (S 2 264706145 (S 1 130488417 (E [47,47,47,47]) (E [15,47,15,15,15,47,15,47])) (E [15,47,15,47,15,15,15,47])) (S 2 264706145 (S 1 130488417 (E [15,15,15,47,15,47,15,47]) (L 38)) (E [15,15,15,15,15,47,15,15,15,15,15,47]))) (S 0 66263137 (S 2 264706145 (S 1 130488417 (S 0 6442 (S 2 14666 (E [47,15,47,47]) (E [47,47,15,15,15,15,15,47])) (S 2 14666 (E [47,15,15,15,47,47,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,47,15,15,15,47,15,47])) (E [15,47,15,47,15,15,15,47])) (S 2 264706145 (S 1 130488417 (S 2 14666 (E [15,15,15,47,15,47,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (L 38)) (E [15,15,15,15,15,47,15,15,15,15,15,47]))))
private theorem ok_110_15_7 : checkEntry [1, 2, 8, 16] 15 7 c_110_15_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_8 : I2Cert := (L 42)
private theorem ok_110_15_8 : checkEntry [1, 2, 8, 16] 15 8 c_110_15_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_9 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_9 : checkEntry [1, 2, 8, 16] 15 9 c_110_15_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_10 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_10 : checkEntry [1, 2, 8, 16] 15 10 c_110_15_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_11 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_11 : checkEntry [1, 2, 8, 16] 15 11 c_110_15_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_12 : I2Cert := (S 3 17591767073024 (E [47,47,47,47]) (L 44))
private theorem ok_110_15_12 : checkEntry [1, 2, 8, 16] 15 12 c_110_15_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_13 : I2Cert := (S 3 17591767073024 (E [47,47,47,47]) (L 44))
private theorem ok_110_15_13 : checkEntry [1, 2, 8, 16] 15 13 c_110_15_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_14 : I2Cert := (S 3 17591767073024 (E [47,79,79,79]) (L 78))
private theorem ok_110_15_14 : checkEntry [1, 2, 8, 16] 15 14 c_110_15_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_15 : I2Cert := (S 3 17591767073024 (E [143,175,175,175]) (E [143,79,143,79,143,79,143,143]))
private theorem ok_110_15_15 : checkEntry [1, 2, 8, 16] 15 15 c_110_15_15 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_110 : List (Nat × Nat × I2Cert) := [(0,0,c_110_0_0),(1,0,c_110_1_0),(1,1,c_110_1_1),(2,0,c_110_2_0),(2,2,c_110_2_2),(3,0,c_110_3_0),(3,1,c_110_3_1),(3,2,c_110_3_2),(3,3,c_110_3_3),(4,0,c_110_4_0),(4,4,c_110_4_4),(5,0,c_110_5_0),(5,1,c_110_5_1),(5,4,c_110_5_4),(5,5,c_110_5_5),(6,0,c_110_6_0),(6,2,c_110_6_2),(6,4,c_110_6_4),(6,6,c_110_6_6),(7,0,c_110_7_0),(7,1,c_110_7_1),(7,2,c_110_7_2),(7,3,c_110_7_3),(7,4,c_110_7_4),(7,5,c_110_7_5),(7,6,c_110_7_6),(7,7,c_110_7_7),(8,0,c_110_8_0),(8,8,c_110_8_8),(9,0,c_110_9_0),(9,1,c_110_9_1),(9,8,c_110_9_8),(9,9,c_110_9_9),(10,0,c_110_10_0),(10,2,c_110_10_2),(10,8,c_110_10_8),(10,10,c_110_10_10),(11,0,c_110_11_0),(11,1,c_110_11_1),(11,2,c_110_11_2),(11,3,c_110_11_3),(11,8,c_110_11_8),(11,9,c_110_11_9),(11,10,c_110_11_10),(11,11,c_110_11_11),(12,0,c_110_12_0),(12,4,c_110_12_4),(12,8,c_110_12_8),(12,12,c_110_12_12),(13,0,c_110_13_0),(13,1,c_110_13_1),(13,4,c_110_13_4),(13,5,c_110_13_5),(13,8,c_110_13_8),(13,9,c_110_13_9),(13,12,c_110_13_12),(13,13,c_110_13_13),(14,0,c_110_14_0),(14,2,c_110_14_2),(14,4,c_110_14_4),(14,6,c_110_14_6),(14,8,c_110_14_8),(14,10,c_110_14_10),(14,12,c_110_14_12),(14,14,c_110_14_14),(15,0,c_110_15_0),(15,1,c_110_15_1),(15,2,c_110_15_2),(15,3,c_110_15_3),(15,4,c_110_15_4),(15,5,c_110_15_5),(15,6,c_110_15_6),(15,7,c_110_15_7),(15,8,c_110_15_8),(15,9,c_110_15_9),(15,10,c_110_15_10),(15,11,c_110_15_11),(15,12,c_110_15_12),(15,13,c_110_15_13),(15,14,c_110_15_14),(15,15,c_110_15_15)]
theorem part_110_ok : checkPartCerts [1, 2, 8, 16] certList_110 = true := checkPartCerts_of_all [1, 2, 8, 16] certList_110 (by decide +kernel) (A ok_110_0_0 (A ok_110_1_0 (A ok_110_1_1 (A ok_110_2_0 (A ok_110_2_2 (A ok_110_3_0 (A ok_110_3_1 (A ok_110_3_2 (A ok_110_3_3 (A ok_110_4_0 (A ok_110_4_4 (A ok_110_5_0 (A ok_110_5_1 (A ok_110_5_4 (A ok_110_5_5 (A ok_110_6_0 (A ok_110_6_2 (A ok_110_6_4 (A ok_110_6_6 (A ok_110_7_0 (A ok_110_7_1 (A ok_110_7_2 (A ok_110_7_3 (A ok_110_7_4 (A ok_110_7_5 (A ok_110_7_6 (A ok_110_7_7 (A ok_110_8_0 (A ok_110_8_8 (A ok_110_9_0 (A ok_110_9_1 (A ok_110_9_8 (A ok_110_9_9 (A ok_110_10_0 (A ok_110_10_2 (A ok_110_10_8 (A ok_110_10_10 (A ok_110_11_0 (A ok_110_11_1 (A ok_110_11_2 (A ok_110_11_3 (A ok_110_11_8 (A ok_110_11_9 (A ok_110_11_10 (A ok_110_11_11 (A ok_110_12_0 (A ok_110_12_4 (A ok_110_12_8 (A ok_110_12_12 (A ok_110_13_0 (A ok_110_13_1 (A ok_110_13_4 (A ok_110_13_5 (A ok_110_13_8 (A ok_110_13_9 (A ok_110_13_12 (A ok_110_13_13 (A ok_110_14_0 (A ok_110_14_2 (A ok_110_14_4 (A ok_110_14_6 (A ok_110_14_8 (A ok_110_14_10 (A ok_110_14_12 (A ok_110_14_14 (A ok_110_15_0 (A ok_110_15_1 (A ok_110_15_2 (A ok_110_15_3 (A ok_110_15_4 (A ok_110_15_5 (A ok_110_15_6 (A ok_110_15_7 (A ok_110_15_8 (A ok_110_15_9 (A ok_110_15_10 (A ok_110_15_11 (A ok_110_15_12 (A ok_110_15_13 (A ok_110_15_14 (A ok_110_15_15 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def certList_111 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 65)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_111_ok : checkPartCerts [5, 2] certList_111 = true := by rw [checkPartCertsF_eq]; decide +kernel
end
end Koala6978.Band78A1.CaseI2Certs1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.CaseI2Certs1
noncomputable section

open Koala6978.Band78.CaseI2Core
open Koala6978.Band78.CertDecode
open Koala6978.Band78A1.CaseI2Data

def certList_112 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_112_ok : checkPartCerts [21, 2] certList_112 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_113 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_113_ok : checkPartCerts [5, 18] certList_113 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_114 : List (Nat × Nat × I2Cert) := [(0,0,(L 71)),(1,0,(L 39)),(1,1,(L 39)),(2,0,(L 71)),(2,2,(L 71)),(3,0,(L 71)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 71)),(4,0,(L 39)),(4,4,(L 4)),(5,0,(L 39)),(5,1,(L 39)),(5,4,(E [5,4])),(5,5,(L 39)),(6,0,(L 71)),(6,2,(L 7)),(6,4,(L 4)),(6,6,(L 68)),(7,0,(L 103)),(7,1,(L 71)),(7,2,(L 71)),(7,3,(L 71)),(7,4,(E [5,5,5])),(7,5,(L 71)),(7,6,(E [6,6,6])),(7,7,(L 135))]
theorem part_114_ok : checkPartCerts [5, 2, 16] certList_114 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_115 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 1)),(2,2,(L 2)),(3,0,(L 97)),(3,1,(L 65)),(3,2,(L 2)),(3,3,(L 225))]
theorem part_115_ok : checkPartCerts [13, 2] certList_115 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_116 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 0)),(1,1,(S 0 10506556406271 (L 32) (L 1))),(2,0,(L 0)),(2,2,(L 2)),(3,0,(L 0)),(3,1,(S 0 10506556406271 (L 2) (L 1))),(3,2,(L 2)),(3,3,(S 0 10506556406271 (L 2) (L 65)))]
theorem part_116_ok : checkPartCerts [29, 2] certList_116 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_117 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_117_ok : checkPartCerts [13, 18] certList_117 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_118 : List (Nat × Nat × I2Cert) := [(0,0,(L 39)),(1,0,(L 39)),(1,1,(L 71)),(2,0,(L 71)),(2,2,(L 71)),(3,0,(L 71)),(3,1,(L 71)),(3,2,(L 39)),(3,3,(L 71)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 71)),(5,1,(L 71)),(5,4,(L 39)),(5,5,(L 39)),(6,0,(L 71)),(6,2,(L 71)),(6,4,(L 7)),(6,6,(L 71)),(7,0,(L 71)),(7,1,(L 71)),(7,2,(L 71)),(7,3,(L 71)),(7,4,(L 7)),(7,5,(L 71)),(7,6,(L 71)),(7,7,(L 71))]
theorem part_118_ok : checkPartCerts [13, 2, 16] certList_118 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_119 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 1)),(2,2,(L 2)),(3,0,(L 97)),(3,1,(E [1,1])),(3,2,(L 34)),(3,3,(E [99,99]))]
theorem part_119_ok : checkPartCerts [5, 10] certList_119 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_120 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_120_ok : checkPartCerts [21, 10] certList_120 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_121 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 0)),(1,1,(L 1)),(2,0,(L 0)),(2,2,(L 2)),(3,0,(L 0)),(3,1,(L 1)),(3,2,(S 0 260047 (E [2,34]) (E [2,2,2,34]))),(3,3,(S 1 79829223 (L 1) (E [3,3,3,3])))]
theorem part_121_ok : checkPartCerts [5, 26] certList_121 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_122 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(L 7)),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [7,7,7]))]
theorem part_122_ok : checkPartCerts [5, 10, 16] certList_122 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_123 : List (Nat × Nat × I2Cert) := [(0,0,(L 32)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 65)),(3,1,(L 1)),(3,2,(L 1)),(3,3,(L 65)),(4,0,(L 4)),(4,4,(L 4)),(5,0,(E [1,4])),(5,1,(E [1,1])),(5,4,(S 0 260047 (L 4) (E [5,4,4,4,4,4]))),(5,5,(S 0 39913472 (L 69) (E [37,5,5,5,5,5]))),(6,0,(L 68)),(6,2,(L 36)),(6,4,(L 4)),(6,6,(L 68)),(7,0,(E [97,98,100])),(7,1,(E [65,65,65])),(7,2,(E [65,2,65])),(7,3,(E [65,65,65])),(7,4,(S 0 260047 (L 68) (E [5,4,5,5,4,4]))),(7,5,(S 0 39913472 (L 101) (E [69,5,69,69,5,69]))),(7,6,(S 0 260047 (L 68) (E [38,6,6,68,6,68]))),(7,7,(S 0 39913472 (L 293) (E [229,229,103,229,103,229])))]
theorem part_123_ok : checkPartCerts [5, 2, 8] certList_123 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_124 : List (Nat × Nat × I2Cert) := [(0,0,(L 39)),(1,0,(L 0)),(1,1,(L 1)),(2,0,(L 71)),(2,2,(L 71)),(3,0,(L 7)),(3,1,(L 1)),(3,2,(L 39)),(3,3,(L 103)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 71)),(5,1,(L 71)),(5,4,(L 71)),(5,5,(L 39)),(6,0,(L 71)),(6,2,(L 39)),(6,4,(L 71)),(6,6,(L 71)),(7,0,(L 71)),(7,1,(L 3)),(7,2,(L 71)),(7,3,(L 71)),(7,4,(L 71)),(7,5,(L 71)),(7,6,(L 71)),(7,7,(L 71))]
theorem part_124_ok : checkPartCerts [21, 2, 8] certList_124 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_125 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 1)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(E [3,3,3])),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 34)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(E [3,2,3])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(S 0 2047 (E [7,7,7,7,7,7]) (E [7,7,7])))]
theorem part_125_ok : checkPartCerts [5, 18, 8] certList_125 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_126 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 0)),(1,1,(L 3)),(2,0,(L 1)),(2,2,(L 2)),(3,0,(L 1)),(3,1,(L 3)),(3,2,(L 2)),(3,3,(L 3)),(4,0,(L 0)),(4,4,(S 2 127 (L 0) (E [4,4]))),(5,0,(L 1)),(5,1,(L 1)),(5,4,(S 2 53927869479039 (L 1) (L 36))),(5,5,(S 2 53927869479039 (L 1) (L 37))),(6,0,(L 2)),(6,2,(L 2)),(6,4,(S 2 53927869479039 (L 0) (L 4))),(6,6,(S 2 53927869479039 (L 2) (L 38))),(7,0,(L 2)),(7,1,(L 3)),(7,2,(L 3)),(7,3,(L 3)),(7,4,(S 2 53927869479039 (L 3) (L 68))),(7,5,(S 2 53927869479039 (L 3) (L 69))),(7,6,(S 2 53927869479039 (L 3) (L 68))),(7,7,(S 2 53927869479039 (L 3) (L 69)))]
theorem part_126_ok : checkPartCerts [5, 2, 24] certList_126 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_127_0_0 : I2Cert := (L 46)
private theorem ok_127_0_0 : checkEntry [5, 2, 8, 16] 0 0 c_127_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_1_0 : I2Cert := (L 43)
private theorem ok_127_1_0 : checkEntry [5, 2, 8, 16] 1 0 c_127_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_1_1 : I2Cert := (L 43)
private theorem ok_127_1_1 : checkEntry [5, 2, 8, 16] 1 1 c_127_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_2_0 : I2Cert := (L 78)
private theorem ok_127_2_0 : checkEntry [5, 2, 8, 16] 2 0 c_127_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_2_2 : I2Cert := (L 78)
private theorem ok_127_2_2 : checkEntry [5, 2, 8, 16] 2 2 c_127_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_3_0 : I2Cert := (L 75)
private theorem ok_127_3_0 : checkEntry [5, 2, 8, 16] 3 0 c_127_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_3_1 : I2Cert := (L 43)
private theorem ok_127_3_1 : checkEntry [5, 2, 8, 16] 3 1 c_127_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_3_2 : I2Cert := (L 43)
private theorem ok_127_3_2 : checkEntry [5, 2, 8, 16] 3 2 c_127_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_3_3 : I2Cert := (L 75)
private theorem ok_127_3_3 : checkEntry [5, 2, 8, 16] 3 3 c_127_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_4_0 : I2Cert := (L 4)
private theorem ok_127_4_0 : checkEntry [5, 2, 8, 16] 4 0 c_127_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_4_4 : I2Cert := (L 4)
private theorem ok_127_4_4 : checkEntry [5, 2, 8, 16] 4 4 c_127_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_5_0 : I2Cert := (L 39)
private theorem ok_127_5_0 : checkEntry [5, 2, 8, 16] 5 0 c_127_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_5_1 : I2Cert := (L 39)
private theorem ok_127_5_1 : checkEntry [5, 2, 8, 16] 5 1 c_127_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_5_4 : I2Cert := (L 39)
private theorem ok_127_5_4 : checkEntry [5, 2, 8, 16] 5 4 c_127_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_5_5 : I2Cert := (L 71)
private theorem ok_127_5_5 : checkEntry [5, 2, 8, 16] 5 5 c_127_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_6_0 : I2Cert := (L 3)
private theorem ok_127_6_0 : checkEntry [5, 2, 8, 16] 6 0 c_127_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_6_2 : I2Cert := (L 2)
private theorem ok_127_6_2 : checkEntry [5, 2, 8, 16] 6 2 c_127_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_6_4 : I2Cert := (L 6)
private theorem ok_127_6_4 : checkEntry [5, 2, 8, 16] 6 4 c_127_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_6_6 : I2Cert := (L 6)
private theorem ok_127_6_6 : checkEntry [5, 2, 8, 16] 6 6 c_127_6_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_7_0 : I2Cert := (L 71)
private theorem ok_127_7_0 : checkEntry [5, 2, 8, 16] 7 0 c_127_7_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_7_1 : I2Cert := (L 71)
private theorem ok_127_7_1 : checkEntry [5, 2, 8, 16] 7 1 c_127_7_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_7_2 : I2Cert := (L 39)
private theorem ok_127_7_2 : checkEntry [5, 2, 8, 16] 7 2 c_127_7_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_7_3 : I2Cert := (L 71)
private theorem ok_127_7_3 : checkEntry [5, 2, 8, 16] 7 3 c_127_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_7_4 : I2Cert := (L 71)
private theorem ok_127_7_4 : checkEntry [5, 2, 8, 16] 7 4 c_127_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_7_5 : I2Cert := (L 71)
private theorem ok_127_7_5 : checkEntry [5, 2, 8, 16] 7 5 c_127_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_7_6 : I2Cert := (L 71)
private theorem ok_127_7_6 : checkEntry [5, 2, 8, 16] 7 6 c_127_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_7_7 : I2Cert := (L 71)
private theorem ok_127_7_7 : checkEntry [5, 2, 8, 16] 7 7 c_127_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_8_0 : I2Cert := (L 46)
private theorem ok_127_8_0 : checkEntry [5, 2, 8, 16] 8 0 c_127_8_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_8_8 : I2Cert := (L 46)
private theorem ok_127_8_8 : checkEntry [5, 2, 8, 16] 8 8 c_127_8_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_9_0 : I2Cert := (L 43)
private theorem ok_127_9_0 : checkEntry [5, 2, 8, 16] 9 0 c_127_9_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_9_1 : I2Cert := (L 43)
private theorem ok_127_9_1 : checkEntry [5, 2, 8, 16] 9 1 c_127_9_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_9_8 : I2Cert := (L 43)
private theorem ok_127_9_8 : checkEntry [5, 2, 8, 16] 9 8 c_127_9_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_9_9 : I2Cert := (L 43)
private theorem ok_127_9_9 : checkEntry [5, 2, 8, 16] 9 9 c_127_9_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_10_0 : I2Cert := (L 78)
private theorem ok_127_10_0 : checkEntry [5, 2, 8, 16] 10 0 c_127_10_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_10_2 : I2Cert := (L 78)
private theorem ok_127_10_2 : checkEntry [5, 2, 8, 16] 10 2 c_127_10_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_10_8 : I2Cert := (L 14)
private theorem ok_127_10_8 : checkEntry [5, 2, 8, 16] 10 8 c_127_10_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_10_10 : I2Cert := (L 78)
private theorem ok_127_10_10 : checkEntry [5, 2, 8, 16] 10 10 c_127_10_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_11_0 : I2Cert := (L 75)
private theorem ok_127_11_0 : checkEntry [5, 2, 8, 16] 11 0 c_127_11_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_11_1 : I2Cert := (L 75)
private theorem ok_127_11_1 : checkEntry [5, 2, 8, 16] 11 1 c_127_11_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_11_2 : I2Cert := (L 43)
private theorem ok_127_11_2 : checkEntry [5, 2, 8, 16] 11 2 c_127_11_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_11_3 : I2Cert := (L 75)
private theorem ok_127_11_3 : checkEntry [5, 2, 8, 16] 11 3 c_127_11_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_11_8 : I2Cert := (L 75)
private theorem ok_127_11_8 : checkEntry [5, 2, 8, 16] 11 8 c_127_11_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_11_9 : I2Cert := (L 75)
private theorem ok_127_11_9 : checkEntry [5, 2, 8, 16] 11 9 c_127_11_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_11_10 : I2Cert := (L 75)
private theorem ok_127_11_10 : checkEntry [5, 2, 8, 16] 11 10 c_127_11_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_11_11 : I2Cert := (L 107)
private theorem ok_127_11_11 : checkEntry [5, 2, 8, 16] 11 11 c_127_11_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_12_0 : I2Cert := (L 78)
private theorem ok_127_12_0 : checkEntry [5, 2, 8, 16] 12 0 c_127_12_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_12_4 : I2Cert := (L 4)
private theorem ok_127_12_4 : checkEntry [5, 2, 8, 16] 12 4 c_127_12_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_12_8 : I2Cert := (L 46)
private theorem ok_127_12_8 : checkEntry [5, 2, 8, 16] 12 8 c_127_12_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_12_12 : I2Cert := (L 46)
private theorem ok_127_12_12 : checkEntry [5, 2, 8, 16] 12 12 c_127_12_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_0 : I2Cert := (L 5)
private theorem ok_127_13_0 : checkEntry [5, 2, 8, 16] 13 0 c_127_13_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_1 : I2Cert := (L 69)
private theorem ok_127_13_1 : checkEntry [5, 2, 8, 16] 13 1 c_127_13_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_4 : I2Cert := (L 5)
private theorem ok_127_13_4 : checkEntry [5, 2, 8, 16] 13 4 c_127_13_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_5 : I2Cert := (E [79,79,79])
private theorem ok_127_13_5 : checkEntry [5, 2, 8, 16] 13 5 c_127_13_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_8 : I2Cert := (E [47,47,15])
private theorem ok_127_13_8 : checkEntry [5, 2, 8, 16] 13 8 c_127_13_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_9 : I2Cert := (E [9,73,9])
private theorem ok_127_13_9 : checkEntry [5, 2, 8, 16] 13 9 c_127_13_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_12 : I2Cert := (E [45,12,12])
private theorem ok_127_13_12 : checkEntry [5, 2, 8, 16] 13 12 c_127_13_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_13 : I2Cert := (S 0 1023 (E [13,13,13,13,13,13,13,13]) (E [45,13,13,13]))
private theorem ok_127_13_13 : checkEntry [5, 2, 8, 16] 13 13 c_127_13_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_0 : I2Cert := (L 78)
private theorem ok_127_14_0 : checkEntry [5, 2, 8, 16] 14 0 c_127_14_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_2 : I2Cert := (L 78)
private theorem ok_127_14_2 : checkEntry [5, 2, 8, 16] 14 2 c_127_14_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_4 : I2Cert := (L 6)
private theorem ok_127_14_4 : checkEntry [5, 2, 8, 16] 14 4 c_127_14_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_6 : I2Cert := (L 38)
private theorem ok_127_14_6 : checkEntry [5, 2, 8, 16] 14 6 c_127_14_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_8 : I2Cert := (L 78)
private theorem ok_127_14_8 : checkEntry [5, 2, 8, 16] 14 8 c_127_14_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_10 : I2Cert := (L 78)
private theorem ok_127_14_10 : checkEntry [5, 2, 8, 16] 14 10 c_127_14_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_12 : I2Cert := (L 14)
private theorem ok_127_14_12 : checkEntry [5, 2, 8, 16] 14 12 c_127_14_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_14 : I2Cert := (L 78)
private theorem ok_127_14_14 : checkEntry [5, 2, 8, 16] 14 14 c_127_14_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_0 : I2Cert := (L 69)
private theorem ok_127_15_0 : checkEntry [5, 2, 8, 16] 15 0 c_127_15_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_1 : I2Cert := (L 69)
private theorem ok_127_15_1 : checkEntry [5, 2, 8, 16] 15 1 c_127_15_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_2 : I2Cert := (L 69)
private theorem ok_127_15_2 : checkEntry [5, 2, 8, 16] 15 2 c_127_15_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_3 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_3 : checkEntry [5, 2, 8, 16] 15 3 c_127_15_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_4 : I2Cert := (L 69)
private theorem ok_127_15_4 : checkEntry [5, 2, 8, 16] 15 4 c_127_15_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_5 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_5 : checkEntry [5, 2, 8, 16] 15 5 c_127_15_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_6 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_6 : checkEntry [5, 2, 8, 16] 15 6 c_127_15_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_7 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_7 : checkEntry [5, 2, 8, 16] 15 7 c_127_15_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_8 : I2Cert := (E [9,10,11,9])
private theorem ok_127_15_8 : checkEntry [5, 2, 8, 16] 15 8 c_127_15_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_9 : I2Cert := (E [73,11,73,9])
private theorem ok_127_15_9 : checkEntry [5, 2, 8, 16] 15 9 c_127_15_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_10 : I2Cert := (E [73,10,76,10])
private theorem ok_127_15_10 : checkEntry [5, 2, 8, 16] 15 10 c_127_15_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_11 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_11 : checkEntry [5, 2, 8, 16] 15 11 c_127_15_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_12 : I2Cert := (E [77,14,12,12])
private theorem ok_127_15_12 : checkEntry [5, 2, 8, 16] 15 12 c_127_15_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_13 : I2Cert := (S 0 1023 (E [77,13,13,15,13,77,13,13]) (E [77,77,77,13]))
private theorem ok_127_15_13 : checkEntry [5, 2, 8, 16] 15 13 c_127_15_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_14 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_14 : checkEntry [5, 2, 8, 16] 15 14 c_127_15_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_15 : I2Cert := (S 0 1023 (E [77,77,15,77,15,77,15,77]) (E [77,77,77,77]))
private theorem ok_127_15_15 : checkEntry [5, 2, 8, 16] 15 15 c_127_15_15 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_127 : List (Nat × Nat × I2Cert) := [(0,0,c_127_0_0),(1,0,c_127_1_0),(1,1,c_127_1_1),(2,0,c_127_2_0),(2,2,c_127_2_2),(3,0,c_127_3_0),(3,1,c_127_3_1),(3,2,c_127_3_2),(3,3,c_127_3_3),(4,0,c_127_4_0),(4,4,c_127_4_4),(5,0,c_127_5_0),(5,1,c_127_5_1),(5,4,c_127_5_4),(5,5,c_127_5_5),(6,0,c_127_6_0),(6,2,c_127_6_2),(6,4,c_127_6_4),(6,6,c_127_6_6),(7,0,c_127_7_0),(7,1,c_127_7_1),(7,2,c_127_7_2),(7,3,c_127_7_3),(7,4,c_127_7_4),(7,5,c_127_7_5),(7,6,c_127_7_6),(7,7,c_127_7_7),(8,0,c_127_8_0),(8,8,c_127_8_8),(9,0,c_127_9_0),(9,1,c_127_9_1),(9,8,c_127_9_8),(9,9,c_127_9_9),(10,0,c_127_10_0),(10,2,c_127_10_2),(10,8,c_127_10_8),(10,10,c_127_10_10),(11,0,c_127_11_0),(11,1,c_127_11_1),(11,2,c_127_11_2),(11,3,c_127_11_3),(11,8,c_127_11_8),(11,9,c_127_11_9),(11,10,c_127_11_10),(11,11,c_127_11_11),(12,0,c_127_12_0),(12,4,c_127_12_4),(12,8,c_127_12_8),(12,12,c_127_12_12),(13,0,c_127_13_0),(13,1,c_127_13_1),(13,4,c_127_13_4),(13,5,c_127_13_5),(13,8,c_127_13_8),(13,9,c_127_13_9),(13,12,c_127_13_12),(13,13,c_127_13_13),(14,0,c_127_14_0),(14,2,c_127_14_2),(14,4,c_127_14_4),(14,6,c_127_14_6),(14,8,c_127_14_8),(14,10,c_127_14_10),(14,12,c_127_14_12),(14,14,c_127_14_14),(15,0,c_127_15_0),(15,1,c_127_15_1),(15,2,c_127_15_2),(15,3,c_127_15_3),(15,4,c_127_15_4),(15,5,c_127_15_5),(15,6,c_127_15_6),(15,7,c_127_15_7),(15,8,c_127_15_8),(15,9,c_127_15_9),(15,10,c_127_15_10),(15,11,c_127_15_11),(15,12,c_127_15_12),(15,13,c_127_15_13),(15,14,c_127_15_14),(15,15,c_127_15_15)]
theorem part_127_ok : checkPartCerts [5, 2, 8, 16] certList_127 = true := checkPartCerts_of_all [5, 2, 8, 16] certList_127 (by decide +kernel) (A ok_127_0_0 (A ok_127_1_0 (A ok_127_1_1 (A ok_127_2_0 (A ok_127_2_2 (A ok_127_3_0 (A ok_127_3_1 (A ok_127_3_2 (A ok_127_3_3 (A ok_127_4_0 (A ok_127_4_4 (A ok_127_5_0 (A ok_127_5_1 (A ok_127_5_4 (A ok_127_5_5 (A ok_127_6_0 (A ok_127_6_2 (A ok_127_6_4 (A ok_127_6_6 (A ok_127_7_0 (A ok_127_7_1 (A ok_127_7_2 (A ok_127_7_3 (A ok_127_7_4 (A ok_127_7_5 (A ok_127_7_6 (A ok_127_7_7 (A ok_127_8_0 (A ok_127_8_8 (A ok_127_9_0 (A ok_127_9_1 (A ok_127_9_8 (A ok_127_9_9 (A ok_127_10_0 (A ok_127_10_2 (A ok_127_10_8 (A ok_127_10_10 (A ok_127_11_0 (A ok_127_11_1 (A ok_127_11_2 (A ok_127_11_3 (A ok_127_11_8 (A ok_127_11_9 (A ok_127_11_10 (A ok_127_11_11 (A ok_127_12_0 (A ok_127_12_4 (A ok_127_12_8 (A ok_127_12_12 (A ok_127_13_0 (A ok_127_13_1 (A ok_127_13_4 (A ok_127_13_5 (A ok_127_13_8 (A ok_127_13_9 (A ok_127_13_12 (A ok_127_13_13 (A ok_127_14_0 (A ok_127_14_2 (A ok_127_14_4 (A ok_127_14_6 (A ok_127_14_8 (A ok_127_14_10 (A ok_127_14_12 (A ok_127_14_14 (A ok_127_15_0 (A ok_127_15_1 (A ok_127_15_2 (A ok_127_15_3 (A ok_127_15_4 (A ok_127_15_5 (A ok_127_15_6 (A ok_127_15_7 (A ok_127_15_8 (A ok_127_15_9 (A ok_127_15_10 (A ok_127_15_11 (A ok_127_15_12 (A ok_127_15_13 (A ok_127_15_14 (A ok_127_15_15 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def certList_128 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 3)),(3,0,(L 96)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_128_ok : checkPartCerts [1, 6] certList_128 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_129 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_129_ok : checkPartCerts [17, 6] certList_129 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_130 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_130_ok : checkPartCerts [1, 22] certList_130 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_131 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 3)),(2,0,(L 39)),(2,2,(L 39)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(L 6)),(4,4,(L 4)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(E [5,4])),(5,5,(E [5,5,5])),(6,0,(L 39)),(6,2,(L 7)),(6,4,(L 7)),(6,6,(L 39)),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(L 39)),(7,5,(L 39)),(7,6,(L 39)),(7,7,(L 103))]
theorem part_131_ok : checkPartCerts [1, 6, 16] certList_131 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_132 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 1)),(2,2,(L 2)),(3,0,(L 97)),(3,1,(E [1,1])),(3,2,(L 2)),(3,3,(E [99,99]))]
theorem part_132_ok : checkPartCerts [9, 6] certList_132 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_133 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 0)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 0)),(3,1,(S 0 3 (L 2) (E [1,1]))),(3,2,(L 2)),(3,3,(S 0 39913571 (L 2) (E [3,3,3,3])))]
theorem part_133_ok : checkPartCerts [25, 6] certList_133 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_134 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_134_ok : checkPartCerts [9, 22] certList_134 = true := by rw [checkPartCertsF_eq]; decide +kernel
end
end Koala6978.Band78A1.CaseI2Certs1
