import ProximityPrize.SubmissionLower.Band78A1_CaseI2Data
import ProximityPrize.SubmissionLower.Band78_Mid82CertDecode


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.CaseI2Certs1
noncomputable section

open Koala6978.Band78.Mid82CaseI2Core
open Koala6978.Band78.Mid82CertDecode
open Koala6978.Band78A1.CaseI2Data

private abbrev L := I2Cert.L
private abbrev S := I2Cert.S
private abbrev A := @all_cons_ok
private abbrev E := I2Cert.E
def certList_86 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_86_ok : checkPartCerts [19, 12] certList_86 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_87 : List (Nat × Nat × I2Cert) := [(0,0,(L 2)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 1)),(3,1,(L 1)),(3,2,(L 67)),(3,3,(E [3,3]))]
theorem part_87_ok : checkPartCerts [3, 28] certList_87 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_88 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 7)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [7,7,7]))]
theorem part_88_ok : checkPartCerts [3, 12, 16] certList_88 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_89 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 38)),(3,0,(L 3)),(3,1,(E [3, 3])),(3,2,(L 3)),(3,3,(E [3,3,3])),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(E [7,5,7])),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(E [6,6,6])),(7,0,(E [103,103,103])),(7,1,(S 0 8191 (E [7, 7, 7]) (E [7, 7, 7]))),(7,2,(E [71,71,71])),(7,3,(S 2 336271 (E [3,3,3]) (S 0 65214563 (S 1 264706145 (E [7,7,7]) (E [7,7,7,7,7,7])) (E [7,7,7,7,7,7])))),(7,4,(E [7,7,7])),(7,5,(S 1 336271 (E [5,5,5]) (S 0 65214563 (E [7,7,7]) (E [7,7,7,7,7,7])))),(7,6,(S 0 336271 (E [70,70,70]) (S 2 264706145 (S 1 264706145 (S 2 14666 (E [7,7,7]) (E [7,7,7,7,7,7])) (E [7,7,7,7,7,7])) (E [71,7,7,7,7,7])))),(7,7,(S 0 65214563 (S 2 264706145 (S 1 264706145 (S 0 6484 (S 2 14666 (E [167,167,167]) (S 1 13130 (E [167,167,167]) (E [167,167,167,167,167,167]))) (S 2 14666 (E [167,167,167]) (E [167,167,167,167,167,167]))) (E [167,167,167,167,167,167])) (S 1 264706145 (E [167,167,167,167,167,167]) (E [167,167,167,167,167,167,167,167,167]))) (S 2 264706145 (S 1 264706145 (E [167,167,167,167,167,167]) (E [167,167,167,167,167,167,167,167,167])) (E [167,167,167,167,167,167,167,167,167]))))]
theorem part_89_ok : checkPartCerts [3, 4, 8] certList_89 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_90 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 7)),(1,1,(L 7)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 7)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 7)),(5,4,(L 5)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(L 7)),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [7,7,7]))]
theorem part_90_ok : checkPartCerts [19, 4, 8] certList_90 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_91 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 7)),(2,2,(L 71)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 7)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(L 71)),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [7,7,7]))]
theorem part_91_ok : checkPartCerts [3, 20, 8] certList_91 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_92 : List (Nat × Nat × I2Cert) := [(0,0,(L 0)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 4)),(4,4,(L 4)),(5,0,(E [7,5])),(5,1,(E [7,5])),(5,4,(L 5)),(5,5,(E [7,7,5])),(6,0,(E [7,6])),(6,2,(S 2 168143 (L 35) (E [7,7,38]))),(6,4,(E [7,6])),(6,6,(E [7,7,38])),(7,0,(E [7,7,6])),(7,1,(S 0 8191 (E [3, 3, 3]) (S 1 511 (E [3, 3, 3]) (E [3, 3, 3])))),(7,2,(E [7,7,67])),(7,3,(S 2 168143 (L 3) (S 0 65214563 (E [7,7,3]) (E [7,7,7,7,7,3])))),(7,4,(E [7,7,7])),(7,5,(S 2 35131774469891 (S 2 4180112 (L 7) (S 1 336271 (E [7,7,5]) (E [7,7,7,7,7,7]))) (S 1 336271 (E [7,7,5]) (S 0 65214563 (E [7,7,7]) (E [7,7,7,7,7,7]))))),(7,6,(S 2 35131774469891 (S 2 4180112 (L 7) (S 0 336271 (E [6, 6, 70]) (E [7,7,7,7,7,71]))) (S 0 336271 (E [7,7,70]) (S 1 264706145 (S 2 6406387 (S 1 13130 (E [7,7,7]) (E [7,7,7,7,7,71])) (E [7,7,7,7,7,7])) (E [7,7,7,7,7,71]))))),(7,7,(S 2 35131774469891 (S 2 4180112 (E [7,7,7]) (S 0 65214563 (S 1 264706145 (S 0 6484 (S 1 13130 (E [7,7,7]) (E [7,7,7,7,7,7])) (E [7,7,7,7,7,7])) (S 0 6484 (E [7,7,7,7,7,7]) (E [7,7,7,7,7,7,7,7,7]))) (S 1 264706145 (S 1 13130 (E [7,7,7,7,7,7]) (E [7,7,7,7,7,7,7,7,7])) (E [7,7,7,7,7,7,7,7,7])))) (S 0 65214563 (S 1 264706145 (S 2 6406387 (S 0 6484 (S 1 13130 (E [7,7,7]) (E [7,7,7,7,7,7])) (S 1 13130 (E [7,7,7,7,7,7]) (E [7,7,7,7,7,7,7,7,7]))) (E [7,7,7,7,7,7])) (S 2 6406387 (S 0 6484 (E [7,7,7,7,7,7]) (E [7,7,7,7,7,7,7,7,7])) (E [7,7,7,7,7,7,7,7,7]))) (S 1 264706145 (S 2 6406387 (S 1 13130 (E [7,7,7,7,7,7]) (E [7,7,7,7,7,7,7,7,7])) (E [7,7,7,7,7,7,7,7,7])) (S 2 6406387 (E [7,7,7,7,7,7,7,7,7]) (E [7,7,7,7,7,7,7,7,7]))))))]
theorem part_92_ok : checkPartCerts [3, 4, 24] certList_92 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_93_0_0 : I2Cert := (L 6)
private theorem ok_93_0_0 : checkEntry [3, 4, 8, 16] 0 0 c_93_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_1_0 : I2Cert := (L 9)
private theorem ok_93_1_0 : checkEntry [3, 4, 8, 16] 1 0 c_93_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_1_1 : I2Cert := (L 5)
private theorem ok_93_1_1 : checkEntry [3, 4, 8, 16] 1 1 c_93_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_2_0 : I2Cert := (L 34)
private theorem ok_93_2_0 : checkEntry [3, 4, 8, 16] 2 0 c_93_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_2_2 : I2Cert := (E [3, 34])
private theorem ok_93_2_2 : checkEntry [3, 4, 8, 16] 2 2 c_93_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_3_0 : I2Cert := (L 3)
private theorem ok_93_3_0 : checkEntry [3, 4, 8, 16] 3 0 c_93_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_3_1 : I2Cert := (E [3, 3])
private theorem ok_93_3_1 : checkEntry [3, 4, 8, 16] 3 1 c_93_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_3_2 : I2Cert := (L 35)
private theorem ok_93_3_2 : checkEntry [3, 4, 8, 16] 3 2 c_93_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_3_3 : I2Cert := (E [11,11,3])
private theorem ok_93_3_3 : checkEntry [3, 4, 8, 16] 3 3 c_93_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_4_0 : I2Cert := (L 6)
private theorem ok_93_4_0 : checkEntry [3, 4, 8, 16] 4 0 c_93_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_4_4 : I2Cert := (E [15,6])
private theorem ok_93_4_4 : checkEntry [3, 4, 8, 16] 4 4 c_93_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_5_0 : I2Cert := (L 5)
private theorem ok_93_5_0 : checkEntry [3, 4, 8, 16] 5 0 c_93_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_5_1 : I2Cert := (E [5, 5])
private theorem ok_93_5_1 : checkEntry [3, 4, 8, 16] 5 1 c_93_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_5_4 : I2Cert := (L 5)
private theorem ok_93_5_4 : checkEntry [3, 4, 8, 16] 5 4 c_93_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_5_5 : I2Cert := (E [45,45,5])
private theorem ok_93_5_5 : checkEntry [3, 4, 8, 16] 5 5 c_93_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_6_0 : I2Cert := (L 6)
private theorem ok_93_6_0 : checkEntry [3, 4, 8, 16] 6 0 c_93_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_6_2 : I2Cert := (L 38)
private theorem ok_93_6_2 : checkEntry [3, 4, 8, 16] 6 2 c_93_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_6_4 : I2Cert := (E [6, 38])
private theorem ok_93_6_4 : checkEntry [3, 4, 8, 16] 6 4 c_93_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_6_6 : I2Cert := (E [78,78,70])
private theorem ok_93_6_6 : checkEntry [3, 4, 8, 16] 6 6 c_93_6_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_0 : I2Cert := (E [7,7,7])
private theorem ok_93_7_0 : checkEntry [3, 4, 8, 16] 7 0 c_93_7_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_1 : I2Cert := (E [7,7,7])
private theorem ok_93_7_1 : checkEntry [3, 4, 8, 16] 7 1 c_93_7_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_2 : I2Cert := (E [7,7,7])
private theorem ok_93_7_2 : checkEntry [3, 4, 8, 16] 7 2 c_93_7_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_3 : I2Cert := (S 2 336271 (S 1 16383 (E [3, 3, 7]) (E [3, 3, 7])) (E [7,7,7,7]))
private theorem ok_93_7_3 : checkEntry [3, 4, 8, 16] 7 3 c_93_7_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_4 : I2Cert := (E [7,7,7])
private theorem ok_93_7_4 : checkEntry [3, 4, 8, 16] 7 4 c_93_7_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_5 : I2Cert := (S 1 336271 (E [7,13,7]) (E [7,7,7,7]))
private theorem ok_93_7_5 : checkEntry [3, 4, 8, 16] 7 5 c_93_7_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_6 : I2Cert := (S 0 336271 (S 2 264706145 (E [78,14,71]) (E [7, 6, 6, 6, 7, 6])) (S 2 264706145 (E [71,71,7,7]) (E [7,15,7,15,15,15,7,7])))
private theorem ok_93_7_6 : checkEntry [3, 4, 8, 16] 7 6 c_93_7_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_7_7 : I2Cert := (S 0 65214563 (S 2 264706145 (S 1 264706145 (S 0 6484 (E [7,7,7,7]) (S 2 14666 (E [7, 7, 7, 7]) (E [7,15,15,15,15,15,7,7]))) (E [15,7,15,15,15,15,7,7])) (E [7,15,7,15,15,15,7,7])) (S 2 264706145 (E [7,15,15,7,15,7,7,7]) (E [7,15,15,15,7,15,15,15,7,7,7,7])))
private theorem ok_93_7_7 : checkEntry [3, 4, 8, 16] 7 7 c_93_7_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_8_0 : I2Cert := (S 3 2047 (L 10) (L 8))
private theorem ok_93_8_0 : checkEntry [3, 4, 8, 16] 8 0 c_93_8_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_8_8 : I2Cert := (E [14,15])
private theorem ok_93_8_8 : checkEntry [3, 4, 8, 16] 8 8 c_93_8_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_9_0 : I2Cert := (L 9)
private theorem ok_93_9_0 : checkEntry [3, 4, 8, 16] 9 0 c_93_9_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_9_1 : I2Cert := (E [7, 9])
private theorem ok_93_9_1 : checkEntry [3, 4, 8, 16] 9 1 c_93_9_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_9_8 : I2Cert := (L 9)
private theorem ok_93_9_8 : checkEntry [3, 4, 8, 16] 9 8 c_93_9_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_9_9 : I2Cert := (E [15,13,13])
private theorem ok_93_9_9 : checkEntry [3, 4, 8, 16] 9 9 c_93_9_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_10_0 : I2Cert := (E [10, 10])
private theorem ok_93_10_0 : checkEntry [3, 4, 8, 16] 10 0 c_93_10_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_10_2 : I2Cert := (S 1 16383 (E [10, 42]) (S 3 2047 (E [10, 42]) (S 1 127 (E [10, 42]) (E [10, 74]))))
private theorem ok_93_10_2 : checkEntry [3, 4, 8, 16] 10 2 c_93_10_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_10_8 : I2Cert := (E [14,15])
private theorem ok_93_10_8 : checkEntry [3, 4, 8, 16] 10 8 c_93_10_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_10_10 : I2Cert := (E [14, 74, 74])
private theorem ok_93_10_10 : checkEntry [3, 4, 8, 16] 10 10 c_93_10_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_0 : I2Cert := (E [15,15,11])
private theorem ok_93_11_0 : checkEntry [3, 4, 8, 16] 11 0 c_93_11_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_1 : I2Cert := (E [15,11,11])
private theorem ok_93_11_1 : checkEntry [3, 4, 8, 16] 11 1 c_93_11_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_2 : I2Cert := (E [15,11,75])
private theorem ok_93_11_2 : checkEntry [3, 4, 8, 16] 11 2 c_93_11_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_3 : I2Cert := (S 3 2690591 (S 0 65214563 (E [15,15,11]) (E [15,15,15,15,15,11])) (S 0 65214563 (E [79,15,79,11]) (E [15,15,15,15,15,15,15,11])))
private theorem ok_93_11_3 : checkEntry [3, 4, 8, 16] 11 3 c_93_11_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_8 : I2Cert := (E [11,11,15])
private theorem ok_93_11_8 : checkEntry [3, 4, 8, 16] 11 8 c_93_11_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_9 : I2Cert := (E [15,11,11])
private theorem ok_93_11_9 : checkEntry [3, 4, 8, 16] 11 9 c_93_11_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_10 : I2Cert := (E [15,11,11])
private theorem ok_93_11_10 : checkEntry [3, 4, 8, 16] 11 10 c_93_11_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_11_11 : I2Cert := (S 3 17591767073024 (E [43,43,11,107]) (E [111,15,111,15,11,47,15,11]))
private theorem ok_93_11_11 : checkEntry [3, 4, 8, 16] 11 11 c_93_11_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_12_0 : I2Cert := (E [12, 12])
private theorem ok_93_12_0 : checkEntry [3, 4, 8, 16] 12 0 c_93_12_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_12_4 : I2Cert := (E [15,12])
private theorem ok_93_12_4 : checkEntry [3, 4, 8, 16] 12 4 c_93_12_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_12_8 : I2Cert := (E [14,15])
private theorem ok_93_12_8 : checkEntry [3, 4, 8, 16] 12 8 c_93_12_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_12_12 : I2Cert := (E [14,15,14])
private theorem ok_93_12_12 : checkEntry [3, 4, 8, 16] 12 12 c_93_12_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_0 : I2Cert := (E [15,15,13])
private theorem ok_93_13_0 : checkEntry [3, 4, 8, 16] 13 0 c_93_13_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_1 : I2Cert := (E [15,13,13])
private theorem ok_93_13_1 : checkEntry [3, 4, 8, 16] 13 1 c_93_13_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_4 : I2Cert := (E [13,47,45])
private theorem ok_93_13_4 : checkEntry [3, 4, 8, 16] 13 4 c_93_13_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_5 : I2Cert := (S 3 2690591 (S 0 65214563 (E [15,15,13]) (E [15,15,15,15,15,13])) (S 0 65214563 (E [15,15,15,13]) (E [15,15,15,15,15,15,15,13])))
private theorem ok_93_13_5 : checkEntry [3, 4, 8, 16] 13 5 c_93_13_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_8 : I2Cert := (E [13,13,15])
private theorem ok_93_13_8 : checkEntry [3, 4, 8, 16] 13 8 c_93_13_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_9 : I2Cert := (E [15,13,13])
private theorem ok_93_13_9 : checkEntry [3, 4, 8, 16] 13 9 c_93_13_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_12 : I2Cert := (E [13,15,13])
private theorem ok_93_13_12 : checkEntry [3, 4, 8, 16] 13 12 c_93_13_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_13_13 : I2Cert := (S 3 17591767073024 (E [13,13,13,13]) (E [15,15,15,15,15,15,15,15]))
private theorem ok_93_13_13 : checkEntry [3, 4, 8, 16] 13 13 c_93_13_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_0 : I2Cert := (E [14,14,14])
private theorem ok_93_14_0 : checkEntry [3, 4, 8, 16] 14 0 c_93_14_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_2 : I2Cert := (E [15,14,46])
private theorem ok_93_14_2 : checkEntry [3, 4, 8, 16] 14 2 c_93_14_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_4 : I2Cert := (E [14,15,14])
private theorem ok_93_14_4 : checkEntry [3, 4, 8, 16] 14 4 c_93_14_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_6 : I2Cert := (S 3 2690591 (S 2 264706145 (S 1 264706145 (E [15,47,46]) (E [15,15,15,15,15,14])) (E [15,15,15,15,15,46])) (S 2 264706145 (S 1 264706145 (S 2 14666 (E [47,15,47,46]) (E [47,15,15,15,15,15,15,14])) (E [15,47,15,15,15,15,15,46])) (E [15,47,15,47,15,15,15,46])))
private theorem ok_93_14_6 : checkEntry [3, 4, 8, 16] 14 6 c_93_14_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_8 : I2Cert := (E [14,14,14])
private theorem ok_93_14_8 : checkEntry [3, 4, 8, 16] 14 8 c_93_14_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_10 : I2Cert := (E [47,46,46])
private theorem ok_93_14_10 : checkEntry [3, 4, 8, 16] 14 10 c_93_14_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_12 : I2Cert := (E [14,14,14])
private theorem ok_93_14_12 : checkEntry [3, 4, 8, 16] 14 12 c_93_14_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_14_14 : I2Cert := (S 3 17591767073024 (E [14,46,46,46]) (E [14, 14, 14, 14, 14, 14, 14, 46]))
private theorem ok_93_14_14 : checkEntry [3, 4, 8, 16] 14 14 c_93_14_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_0 : I2Cert := (E [15,15,15,15])
private theorem ok_93_15_0 : checkEntry [3, 4, 8, 16] 15 0 c_93_15_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_1 : I2Cert := (S 3 2690591 (E [15,15,15,7]) (S 2 336271 (E [15,15,15,11]) (S 1 336271 (E [15,15,15,13]) (S 0 65214563 (E [15,15,15,13]) (E [15,15,15,15,15,15,15,15])))))
private theorem ok_93_15_1 : checkEntry [3, 4, 8, 16] 15 1 c_93_15_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_2 : I2Cert := (S 3 2690591 (E [15,15,15,7]) (S 0 336271 (E [15,15,15,78]) (S 2 336271 (E [15,15,15,75]) (S 1 264706145 (S 1 13130 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,79])))))
private theorem ok_93_15_2 : checkEntry [3, 4, 8, 16] 15 2 c_93_15_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_3 : I2Cert := (S 3 2690591 (E [11,11,7,7]) (S 2 336271 (S 0 65214563 (S 1 264706145 (E [15,15,15,11]) (E [15,15,15,15,15,15,15,11])) (E [15,15,15,15,15,15,15,11])) (S 0 65214563 (S 1 264706145 (S 0 6484 (S 1 13130 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,11])) (E [15,15,15,15,15,15,15,11])) (S 1 264706145 (S 1 13130 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,11])))))
private theorem ok_93_15_3 : checkEntry [3, 4, 8, 16] 15 3 c_93_15_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_4 : I2Cert := (S 3 2690591 (E [15,15,15,7]) (S 0 336271 (E [15,15,15,14]) (S 1 336271 (E [15,15,15,13]) (S 2 264706145 (S 2 14666 (E [15,15,15,14]) (E [15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,14])))))
private theorem ok_93_15_4 : checkEntry [3, 4, 8, 16] 15 4 c_93_15_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_5 : I2Cert := (S 3 2690591 (E [13,7,13,7]) (S 1 336271 (S 0 65214563 (S 2 264706145 (E [15,15,15,13]) (E [15,15,15,15,15,15,15,13])) (E [15,15,15,15,15,15,15,13])) (S 0 65214563 (S 2 264706145 (S 0 6484 (S 2 14666 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,13])) (E [15,15,15,15,15,15,15,13])) (S 2 264706145 (S 2 14666 (E [15,15,15,15,15,15,15,13]) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,15])))))
private theorem ok_93_15_5 : checkEntry [3, 4, 8, 16] 15 5 c_93_15_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_6 : I2Cert := (S 3 2690591 (E [71,78,78,71]) (S 0 336271 (S 2 264706145 (S 1 264706145 (S 2 14666 (E [15,15,15,78]) (E [15,15,15,15,15,15,15,78])) (E [15,15,15,15,15,15,15,78])) (E [15,79,15,15,15,15,15,78])) (S 2 264706145 (S 1 264706145 (S 2 14666 (S 1 13130 (E [15,15,15,79]) (E [15,15,15,15,15,15,15,79])) (S 1 13130 (E [15,15,15,15,15,15,15,79]) (E [15,15,15,15,15,15,15,15,15,15,15,79]))) (S 2 14666 (E [15,15,15,15,15,15,15,78]) (E [15,15,15,15,15,15,15,15,15,15,15,79]))) (S 1 264706145 (S 1 13130 (E [15,15,15,15,15,15,15,79]) (E [15,15,15,15,15,15,15,15,15,15,15,79])) (E [15,15,15,15,15,15,15,15,15,15,15,78])))))
private theorem ok_93_15_6 : checkEntry [3, 4, 8, 16] 15 6 c_93_15_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_93_15_7 := fastProfs (nonaffMask [3, 4, 8, 16]) (slotsMaskOf [3, 4, 8, 16] 15) (slotsMaskOf [3, 4, 8, 16] 7)
private def cur_93_15_7_0 := partCur [3, 4, 8, 16] 15 7
private def cur_93_15_7_2 := splitIn cur_93_15_7_0 3 2690591
private def sub_93_15_7_3 : I2Cert := (S 0 65214563 (S 2 264706145 (E [7,7,7,7]) (E [15,7,15,15,15,15,15,7])) (E [15,15,15,7,15,7,15,7]))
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
private def sub_93_15_7_14 : I2Cert := (S 1 264706145 (S 1 13130 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (S 3 1329 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (S 2 127 (E [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 15]) (E [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 15])))) (S 3 1329 (E [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]) (S 3 11 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,7]) (S 0 4301 (S 2 12691 (S 1 14611 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (S 3 4 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (S 1 84 (S 0 44 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])))) (S 1 14611 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))) (S 2 12691 (S 1 14611 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))))))
private theorem ok_sub_93_15_7_14 : checkI2Cert booksS2 bp_93_15_7 [3, 4, 8, 16] cur_93_15_7_13 sub_93_15_7_14 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_93_15_7 : I2Cert := (S 3 2690591 sub_93_15_7_3 (S 0 65214563 sub_93_15_7_7 (S 2 264706145 sub_93_15_7_11 sub_93_15_7_14)))
private theorem ok_93_15_7 : checkEntry [3, 4, 8, 16] 15 7 c_93_15_7 = true := (checkI2Cert_S ok_sub_93_15_7_3 (checkI2Cert_S ok_sub_93_15_7_7 (checkI2Cert_S ok_sub_93_15_7_11 ok_sub_93_15_7_14)))
private def c_93_15_8 : I2Cert := (E [15,15,15,15])
private theorem ok_93_15_8 : checkEntry [3, 4, 8, 16] 15 8 c_93_15_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_9 : I2Cert := (S 3 17591767073024 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15]))
private theorem ok_93_15_9 : checkEntry [3, 4, 8, 16] 15 9 c_93_15_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_10 : I2Cert := (S 3 17591767073024 (E [79,15,79,79]) (E [15,15,15,15,15,15,15,79]))
private theorem ok_93_15_10 : checkEntry [3, 4, 8, 16] 15 10 c_93_15_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_11 : I2Cert := (S 3 17591767073024 (S 2 336271 (E [11,11,11,11]) (S 0 65214563 (S 1 264706145 (S 3 4190224 (E [15,15,15,15]) (S 0 6484 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15]))) (E [15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15]))) (E [15,15,15,15,15,15,15,15]))
private theorem ok_93_15_11 : checkEntry [3, 4, 8, 16] 15 11 c_93_15_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_12 : I2Cert := (S 3 17591767073024 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15]))
private theorem ok_93_15_12 : checkEntry [3, 4, 8, 16] 15 12 c_93_15_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_13 : I2Cert := (S 3 17591767073024 (S 1 336271 (E [13,13,13,13]) (S 0 65214563 (S 2 264706145 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15]))) (E [15,15,15,15,15,15,15,15]))
private theorem ok_93_15_13 : checkEntry [3, 4, 8, 16] 15 13 c_93_15_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_93_15_14 : I2Cert := (S 3 17591767073024 (S 0 336271 (E [78,78,78,78]) (S 2 264706145 (S 1 264706145 (S 3 4190224 (S 2 14666 (E [79,15,79,15]) (E [15,15,15,15,15,15,15,15])) (S 2 14666 (E [79,15,79,79]) (E [15,79,15,15,15,15,15,79]))) (E [15,79,15,15,15,15,15,79])) (E [15,79,15,79,15,15,15,79]))) (S 0 336271 (E [79,15,15,15,79,15,15,79]) (E [79,15,79,15,79,15,15,15])))
private theorem ok_93_15_14 : checkEntry [3, 4, 8, 16] 15 14 c_93_15_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def bp_93_15_15 := fastProfs (nonaffMask [3, 4, 8, 16]) (slotsMaskOf [3, 4, 8, 16] 15) (slotsMaskOf [3, 4, 8, 16] 15)
private def cur_93_15_15_0 := partCur [3, 4, 8, 16] 15 15
private def cur_93_15_15_2 := splitIn cur_93_15_15_0 3 17591767073024
private def sub_93_15_15_3 : I2Cert := (S 0 65214563 (S 2 264706145 (S 1 264706145 (S 3 4190224 (S 0 6484 (S 2 14666 (E [15,15,15,15]) (S 1 13130 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15]))) (S 2 14666 (S 1 13130 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15]))) (S 0 6484 (S 2 14666 (E [15,15,15,15]) (E [15,15,15,15,15,15,15,15])) (S 2 14666 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15])))) (S 3 4190224 (S 0 6484 (E [15,15,15,15,15,15,15,15]) (S 2 14666 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15]))) (S 0 6484 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15])))) (S 1 264706145 (S 3 4190224 (S 0 6484 (E [15,15,15,15,15,15,15,15]) (S 1 13130 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15]))) (S 0 6484 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15]))) (E [15,15,15,15,15,15,15,15,15,15,15,15]))) (S 2 264706145 (S 1 264706145 (S 3 4190224 (E [15,15,15,15,15,15,15,15]) (S 2 14666 (S 1 13130 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,15]))) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (S 1 264706145 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]))))
private theorem ok_sub_93_15_15_3 : checkI2Cert booksS2 bp_93_15_15 [3, 4, 8, 16] cur_93_15_15_2 sub_93_15_15_3 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def cur_93_15_15_5 := splitOut cur_93_15_15_0 3 17591767073024
private def sub_93_15_15_6 : I2Cert := (S 0 65214563 (S 2 264706145 (S 1 264706145 (E [15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (E [15,15,15,15,15,15,15,15,15,15,15,15])) (S 2 264706145 (E [15,15,15,15,15,15,15,15,15,15,15,15]) (S 1 264706145 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (S 3 1622983 (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15]) (E [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15])))))
private theorem ok_sub_93_15_15_6 : checkI2Cert booksS2 bp_93_15_15 [3, 4, 8, 16] cur_93_15_15_5 sub_93_15_15_6 = true := by rw [← checkI2CertF_eq]; decide +kernel
private def c_93_15_15 : I2Cert := (S 3 17591767073024 sub_93_15_15_3 sub_93_15_15_6)
private theorem ok_93_15_15 : checkEntry [3, 4, 8, 16] 15 15 c_93_15_15 = true := (checkI2Cert_S ok_sub_93_15_15_3 ok_sub_93_15_15_6)
def certList_93 : List (Nat × Nat × I2Cert) := [(0,0,c_93_0_0),(1,0,c_93_1_0),(1,1,c_93_1_1),(2,0,c_93_2_0),(2,2,c_93_2_2),(3,0,c_93_3_0),(3,1,c_93_3_1),(3,2,c_93_3_2),(3,3,c_93_3_3),(4,0,c_93_4_0),(4,4,c_93_4_4),(5,0,c_93_5_0),(5,1,c_93_5_1),(5,4,c_93_5_4),(5,5,c_93_5_5),(6,0,c_93_6_0),(6,2,c_93_6_2),(6,4,c_93_6_4),(6,6,c_93_6_6),(7,0,c_93_7_0),(7,1,c_93_7_1),(7,2,c_93_7_2),(7,3,c_93_7_3),(7,4,c_93_7_4),(7,5,c_93_7_5),(7,6,c_93_7_6),(7,7,c_93_7_7),(8,0,c_93_8_0),(8,8,c_93_8_8),(9,0,c_93_9_0),(9,1,c_93_9_1),(9,8,c_93_9_8),(9,9,c_93_9_9),(10,0,c_93_10_0),(10,2,c_93_10_2),(10,8,c_93_10_8),(10,10,c_93_10_10),(11,0,c_93_11_0),(11,1,c_93_11_1),(11,2,c_93_11_2),(11,3,c_93_11_3),(11,8,c_93_11_8),(11,9,c_93_11_9),(11,10,c_93_11_10),(11,11,c_93_11_11),(12,0,c_93_12_0),(12,4,c_93_12_4),(12,8,c_93_12_8),(12,12,c_93_12_12),(13,0,c_93_13_0),(13,1,c_93_13_1),(13,4,c_93_13_4),(13,5,c_93_13_5),(13,8,c_93_13_8),(13,9,c_93_13_9),(13,12,c_93_13_12),(13,13,c_93_13_13),(14,0,c_93_14_0),(14,2,c_93_14_2),(14,4,c_93_14_4),(14,6,c_93_14_6),(14,8,c_93_14_8),(14,10,c_93_14_10),(14,12,c_93_14_12),(14,14,c_93_14_14),(15,0,c_93_15_0),(15,1,c_93_15_1),(15,2,c_93_15_2),(15,3,c_93_15_3),(15,4,c_93_15_4),(15,5,c_93_15_5),(15,6,c_93_15_6),(15,7,c_93_15_7),(15,8,c_93_15_8),(15,9,c_93_15_9),(15,10,c_93_15_10),(15,11,c_93_15_11),(15,12,c_93_15_12),(15,13,c_93_15_13),(15,14,c_93_15_14),(15,15,c_93_15_15)]
theorem part_93_ok : checkPartCerts [3, 4, 8, 16] certList_93 = true := checkPartCerts_of_all [3, 4, 8, 16] certList_93 (by decide +kernel) (A ok_93_0_0 (A ok_93_1_0 (A ok_93_1_1 (A ok_93_2_0 (A ok_93_2_2 (A ok_93_3_0 (A ok_93_3_1 (A ok_93_3_2 (A ok_93_3_3 (A ok_93_4_0 (A ok_93_4_4 (A ok_93_5_0 (A ok_93_5_1 (A ok_93_5_4 (A ok_93_5_5 (A ok_93_6_0 (A ok_93_6_2 (A ok_93_6_4 (A ok_93_6_6 (A ok_93_7_0 (A ok_93_7_1 (A ok_93_7_2 (A ok_93_7_3 (A ok_93_7_4 (A ok_93_7_5 (A ok_93_7_6 (A ok_93_7_7 (A ok_93_8_0 (A ok_93_8_8 (A ok_93_9_0 (A ok_93_9_1 (A ok_93_9_8 (A ok_93_9_9 (A ok_93_10_0 (A ok_93_10_2 (A ok_93_10_8 (A ok_93_10_10 (A ok_93_11_0 (A ok_93_11_1 (A ok_93_11_2 (A ok_93_11_3 (A ok_93_11_8 (A ok_93_11_9 (A ok_93_11_10 (A ok_93_11_11 (A ok_93_12_0 (A ok_93_12_4 (A ok_93_12_8 (A ok_93_12_12 (A ok_93_13_0 (A ok_93_13_1 (A ok_93_13_4 (A ok_93_13_5 (A ok_93_13_8 (A ok_93_13_9 (A ok_93_13_12 (A ok_93_13_13 (A ok_93_14_0 (A ok_93_14_2 (A ok_93_14_4 (A ok_93_14_6 (A ok_93_14_8 (A ok_93_14_10 (A ok_93_14_12 (A ok_93_14_14 (A ok_93_15_0 (A ok_93_15_1 (A ok_93_15_2 (A ok_93_15_3 (A ok_93_15_4 (A ok_93_15_5 (A ok_93_15_6 (A ok_93_15_7 (A ok_93_15_8 (A ok_93_15_9 (A ok_93_15_10 (A ok_93_15_11 (A ok_93_15_12 (A ok_93_15_13 (A ok_93_15_14 (A ok_93_15_15 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def certList_94 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 3)),(1,1,(E [3,3])),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_94_ok : checkPartCerts [1, 2] certList_94 = true := by rw [checkPartCertsF_eq]; decide +kernel
end
end Koala6978.Band78A1.CaseI2Certs1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.CaseI2Certs1
noncomputable section

open Koala6978.Band78.Mid82CaseI2Core
open Koala6978.Band78.Mid82CertDecode
open Koala6978.Band78A1.CaseI2Data

def certList_95 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_95_ok : checkPartCerts [17, 2] certList_95 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_96 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_96_ok : checkPartCerts [1, 18] certList_96 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_97 : List (Nat × Nat × I2Cert) := [(0,0,(S 0 31 (L 34) (S 1 31 (L 33) (L 35)))),(1,0,(L 3)),(1,1,(S 0 66263137 (S 0 6442 (E [7,3]) (S 1 31 (E [1, 3]) (S 2 31 (E [1, 3]) (E [3, 1, 1])))) (E [7,3]))),(2,0,(L 35)),(2,2,(L 39)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(S 2 2690591 (L 4) (E [7,7]))),(4,4,(E [7,7])),(5,0,(E [7,7])),(5,1,(S 2 2690591 (S 0 66263137 (S 2 1063 (E [7,5]) (S 0 6442 (E [7,5]) (S 1 341 (L 5) (E [7,7,7])))) (E [7,7,7,5])) (E [7,7,7]))),(5,4,(E [7,7])),(5,5,(E [7,7,7])),(6,0,(L 39)),(6,2,(L 7)),(6,4,(E [7,7])),(6,6,(L 39)),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(L 39)),(7,7,(L 71))]
theorem part_97_ok : checkPartCerts [1, 2, 16] certList_97 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_98 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_98_ok : checkPartCerts [9, 2] certList_98 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_99 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 67)),(3,3,(L 195))]
theorem part_99_ok : checkPartCerts [25, 2] certList_99 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_100 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_100_ok : checkPartCerts [9, 18] certList_100 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_101 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 39)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 3)),(3,0,(L 71)),(3,1,(L 3)),(3,2,(L 39)),(3,3,(L 3)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 39)),(5,1,(L 39)),(5,4,(L 39)),(5,5,(L 39)),(6,0,(L 71)),(6,2,(L 39)),(6,4,(L 39)),(6,6,(L 71)),(7,0,(L 103)),(7,1,(L 103)),(7,2,(L 71)),(7,3,(L 71)),(7,4,(L 71)),(7,5,(L 71)),(7,6,(L 71)),(7,7,(L 199))]
theorem part_101_ok : checkPartCerts [9, 2, 16] certList_101 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_102 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_102_ok : checkPartCerts [1, 10] certList_102 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_103 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_103_ok : checkPartCerts [17, 10] certList_103 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_104 : List (Nat × Nat × I2Cert) := [(0,0,(L 34)),(1,0,(L 1)),(1,1,(L 1)),(2,0,(L 35)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 35)),(3,2,(L 3)),(3,3,(L 131))]
theorem part_104_ok : checkPartCerts [1, 26] certList_104 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_105 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 3)),(2,0,(L 39)),(2,2,(L 39)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(E [7,7,7])),(6,0,(L 39)),(6,2,(L 71)),(6,4,(L 7)),(6,6,(L 39)),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 71)),(7,3,(L 39)),(7,4,(L 39)),(7,5,(L 39)),(7,6,(L 39)),(7,7,(L 135))]
theorem part_105_ok : checkPartCerts [1, 10, 16] certList_105 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_106 : List (Nat × Nat × I2Cert) := [(0,0,(S 0 341 (L 38) (S 2 341 (L 35) (E [38,37])))),(1,0,(S 0 336271 (S 0 275 (S 2 341 (L 3) (E [6,5])) (S 2 341 (L 3) (E [5,5]))) (E [7,5]))),(1,1,(S 0 66263137 (S 0 6442 (S 0 56 (S 0 4 (L 1) (S 2 341 (L 3) (S 1 341 (L 5) (E [7,7,7])))) (E [7,5])) (S 2 341 (E [7,3]) (S 1 341 (E [7,5]) (E [7,7,7])))) (S 2 341 (E [7,3]) (S 1 341 (E [7,5]) (S 0 63 (E [3, 3, 3]) (E [1, 1, 1, 1, 1, 1])))))),(2,0,(S 1 336271 (S 1 275 (S 0 341 (L 6) (E [39,3])) (S 0 31 (S 2 31 (L 34) (L 38)) (E [2, 3]))) (E [7,39]))),(2,2,(L 39)),(3,0,(E [39,3])),(3,1,(S 1 336271 (S 0 66263137 (E [7,3]) (E [7,7,7,3])) (E [39,39,39]))),(3,2,(L 7)),(3,3,(L 39)),(4,0,(S 2 336271 (S 2 275 (S 0 341 (L 6) (E [6,5])) (S 0 341 (L 6) (E [6,5]))) (S 0 31 (E [4, 4]) (E [5, 4])))),(4,4,(S 2 16383 (E [5, 4]) (E [4, 4]))),(5,0,(E [5,5])),(5,1,(S 2 336271 (S 0 66263137 (S 0 6442 (E [7,5]) (S 2 275 (S 1 341 (L 5) (E [7,7,7])) (S 1 341 (L 5) (E [7,7,7])))) (E [7,7,7,5])) (S 0 66263137 (E [7,5,5]) (E [7,7,7,7,7,7])))),(5,4,(S 2 16383 (E [5, 5]) (S 0 511 (E [5, 5]) (E [5, 5])))),(5,5,(S 0 66263137 (S 2 264706145 (S 0 6442 (E [5,5,7]) (S 2 14666 (E [7,5,5]) (E [7,7,7,7,7,7]))) (E [7,7,5,5,7,5])) (S 2 264706145 (E [5,7,5,5,7,7]) (S 1 341 (E [5,7,5,5,7,5]) (S 0 4505 (S 2 12691 (E [7,7,5,5,7,7]) (E [7,7,5,7,7,7])) (E [7,7,7,5,7,5])))))),(6,0,(L 39)),(6,2,(L 7)),(6,4,(E [7,7])),(6,6,(E [39,39,39])),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(E [39,39,39])),(7,5,(E [39,39,39])),(7,6,(E [39,39,39])),(7,7,(E [71,71,71]))]
theorem part_106_ok : checkPartCerts [1, 2, 8] certList_106 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_107 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 39)),(1,1,(L 39)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 71)),(3,1,(L 39)),(3,2,(L 39)),(3,3,(L 71)),(4,0,(L 39)),(4,4,(L 6)),(5,0,(L 39)),(5,1,(L 39)),(5,4,(L 39)),(5,5,(L 39)),(6,0,(L 71)),(6,2,(L 39)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(L 103)),(7,1,(L 71)),(7,2,(L 71)),(7,3,(L 71)),(7,4,(L 103)),(7,5,(L 71)),(7,6,(L 103)),(7,7,(L 199))]
theorem part_107_ok : checkPartCerts [17, 2, 8] certList_107 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_108 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 39)),(2,2,(L 39)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(E [7,5,7])),(6,0,(L 39)),(6,2,(L 7)),(6,4,(L 71)),(6,6,(L 39)),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(L 71)),(7,5,(L 71)),(7,6,(L 39)),(7,7,(L 135))]
theorem part_108_ok : checkPartCerts [1, 18, 8] certList_108 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_109 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35)),(4,0,(S 2 168143 (L 35) (E [7,39]))),(4,4,(L 4)),(5,0,(E [7,5])),(5,1,(S 2 168143 (E [7,1]) (S 0 66263137 (S 0 6442 (S 2 332 (E [7,7,5]) (E [7,7,5])) (E [7,7,7,7,7,5])) (E [7,7,7,7,7,5])))),(5,4,(E [7,39])),(5,5,(S 2 35131774469891 (S 2 4180112 (L 39) (S 0 8191 (E [5, 5, 5, 5, 5, 5]) (E [5, 5, 5]))) (S 0 66263137 (E [7,7,5]) (E [5, 5, 5, 5, 5, 5])))),(6,0,(E [7,39])),(6,2,(S 2 168143 (L 35) (E [7,7,71]))),(6,4,(E [6, 6])),(6,6,(E [6, 6, 70])),(7,0,(E [39,39,71])),(7,1,(E [7,7,39])),(7,2,(S 2 168143 (L 35) (S 0 336271 (E [7,7,71]) (S 1 130488417 (E [7,7,39]) (E [7,7,7,7,7,39]))))),(7,3,(S 2 168143 (L 35) (S 0 66263137 (S 1 130488417 (E [7,7,39]) (E [7,7,7,7,7,39])) (S 1 130488417 (E [7,7,7,7,7,39]) (E [7,7,7,7,7,7,7,7,39]))))),(7,4,(E [7,7,39])),(7,5,(E [7,7,39])),(7,6,(E [7,7,71])),(7,7,(E [71,71,167]))]
theorem part_109_ok : checkPartCerts [1, 2, 24] certList_109 = true := by rw [checkPartCertsF_eq]; decide +kernel
private def c_110_0_0 : I2Cert := (S 0 341 (S 2 341 (L 42) (S 3 341 (L 38) (E [32, 32]))) (S 2 341 (S 3 341 (L 32) (E [43,35])) (S 3 341 (E [39,39]) (E [46,46,39]))))
private theorem ok_110_0_0 : checkEntry [1, 2, 8, 16] 0 0 c_110_0_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_1_0 : I2Cert := (S 0 336271 (S 0 275 (S 2 341 (L 1) (E [5, 3])) (S 2 341 (L 1) (E [5, 3]))) (S 0 31 (E [1, 1]) (E [1, 3])))
private theorem ok_110_1_0 : checkEntry [1, 2, 8, 16] 1 0 c_110_1_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_1_1 : I2Cert := (S 0 66263137 (S 0 6442 (S 0 56 (S 0 4 (E [1, 3]) (S 2 341 (E [15,3]) (S 3 341 (E [15,7]) (E [15,13,7])))) (S 2 341 (E [1, 1]) (S 3 341 (E [1, 1]) (E [15,13,7])))) (S 2 341 (S 3 341 (L 3) (S 1 341 (E [15,9]) (E [15,11,11]))) (S 3 341 (S 1 341 (L 5) (E [15,7,7])) (S 1 341 (E [5, 1, 5]) (E [15,13,13,7]))))) (S 2 341 (S 3 341 (E [13,3]) (S 1 341 (E [13,9]) (E [13,11,3]))) (S 3 341 (S 1 341 (E [13,5]) (E [13,7,7])) (S 1 341 (E [13,13,5]) (E [13,13,13,7])))))
private theorem ok_110_1_1 : checkEntry [1, 2, 8, 16] 1 1 c_110_1_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_2_0 : I2Cert := (S 1 336271 (S 1 275 (S 0 341 (L 6) (E [2, 3])) (S 0 341 (L 6) (E [2, 3]))) (E [15,35]))
private theorem ok_110_2_0 : checkEntry [1, 2, 8, 16] 2 0 c_110_2_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_2_2 : I2Cert := (E [47,39])
private theorem ok_110_2_2 : checkEntry [1, 2, 8, 16] 2 2 c_110_2_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_3_0 : I2Cert := (E [3,3])
private theorem ok_110_3_0 : checkEntry [1, 2, 8, 16] 3 0 c_110_3_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_3_1 : I2Cert := (S 1 336271 (S 0 66263137 (S 0 6442 (S 1 275 (S 0 56 (S 0 4 (E [1, 1]) (S 2 341 (L 3) (E [15,7,11]))) (E [15,7])) (S 0 56 (S 0 4 (L 3) (S 2 341 (L 3) (E [15,7,11]))) (E [15,7]))) (S 1 275 (S 2 341 (L 35) (E [15,7,7])) (S 2 341 (L 34) (E [15,7,7])))) (S 1 275 (S 2 341 (L 35) (E [15,15,47,7,47,11])) (S 2 341 (L 35) (E [15,15,47,7,11,11])))) (E [47,47,7]))
private theorem ok_110_3_1 : checkEntry [1, 2, 8, 16] 3 1 c_110_3_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_3_2 : I2Cert := (E [47,39])
private theorem ok_110_3_2 : checkEntry [1, 2, 8, 16] 3 2 c_110_3_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_3_3 : I2Cert := (E [47,47,39])
private theorem ok_110_3_3 : checkEntry [1, 2, 8, 16] 3 3 c_110_3_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_4_0 : I2Cert := (S 2 336271 (S 2 275 (S 0 341 (L 4) (S 1 31 (E [4, 5]) (E [6, 2]))) (S 0 341 (L 4) (S 1 31 (E [4, 5]) (E [6, 4])))) (S 0 31 (E [4, 4]) (S 1 31 (E [4, 4]) (E [4, 4, 4]))))
private theorem ok_110_4_0 : checkEntry [1, 2, 8, 16] 4 0 c_110_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_4_4 : I2Cert := (S 2 264706145 (S 2 14666 (S 2 104 (E [15,7]) (S 0 341 (E [4, 4]) (S 3 341 (E [4, 4]) (E [14,15,7])))) (S 0 341 (E [15,6]) (S 3 341 (E [15,6]) (E [14,15,7])))) (S 0 341 (E [14,6]) (S 3 341 (E [14,6]) (S 1 341 (E [14,14,12]) (E [14,47,14,7])))))
private theorem ok_110_4_4 : checkEntry [1, 2, 8, 16] 4 4 c_110_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_5_0 : I2Cert := (S 0 336271 (E [7,7]) (S 2 336271 (E [15,7]) (E [15,15,13])))
private theorem ok_110_5_0 : checkEntry [1, 2, 8, 16] 5 0 c_110_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_5_1 : I2Cert := (S 2 336271 (S 0 66263137 (S 0 6442 (S 2 275 (S 0 56 (S 0 4 (E [15,7]) (S 3 341 (E [15,7]) (E [15,13,7]))) (E [15,7])) (S 0 56 (S 0 4 (E [15,7]) (S 3 341 (E [15,7]) (E [15,13,7]))) (S 3 341 (L 5) (E [15,13,13])))) (S 2 275 (S 3 341 (E [15,5]) (E [15,13,7])) (S 3 341 (E [15,5]) (S 1 341 (E [15,13,13]) (E [15,13,13,7]))))) (S 2 275 (S 3 341 (E [15,15,7,7]) (E [15,15,15,13,7,7])) (S 3 341 (E [15,15,7,7]) (E [15,15,47,13,7,7])))) (S 0 66263137 (S 0 6442 (E [15,13,7]) (E [15,15,15,15,7,7])) (E [13,15,15,15,7,7])))
private theorem ok_110_5_1 : checkEntry [1, 2, 8, 16] 5 1 c_110_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_5_4 : I2Cert := (S 0 336271 (S 2 264706145 (S 2 14666 (S 0 275 (S 2 104 (E [15,7]) (S 3 341 (L 5) (E [14,15,13]))) (S 2 104 (E [15,7]) (S 3 341 (L 5) (E [13,15,13])))) (S 0 275 (S 3 341 (L 5) (E [14,15,7])) (S 3 341 (L 5) (E [13,15,7])))) (S 0 275 (S 3 341 (E [15,15,7,13]) (E [14,15,15,15,13,13])) (S 3 341 (E [15,15,7,13]) (E [13,15,15,15,13,13])))) (E [13,13,7]))
private theorem ok_110_5_4 : checkEntry [1, 2, 8, 16] 5 4 c_110_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_5_5 : I2Cert := (S 0 66263137 (S 2 264706145 (S 0 6442 (S 2 14666 (E [13,13,7]) (S 0 56 (S 0 4 (E [5, 5, 5]) (E [15,15,15,15,7,7])) (E [15,15,15,15,13,13]))) (S 2 14666 (S 2 104 (E [15,13,7]) (E [15,15,15,15,7,7])) (S 1 31 (E [5, 5, 5, 5, 5, 5]) (S 3 31 (E [5, 5, 5, 5, 5, 5]) (E [5, 5, 5, 5, 5, 5, 5, 5]))))) (S 0 6442 (E [13,15,15,13,7,7]) (S 3 341 (E [13,15,15,13,7,7]) (S 1 341 (E [13,15,15,13,5,5]) (E [13,15,13,13,15,13,7,7]))))) (S 2 264706145 (S 2 14666 (E [13,15,15,13,7,7]) (S 3 341 (E [13,15,15,13,7,7]) (S 1 341 (E [5, 5, 5, 5, 5, 5]) (E [13,15,13,13,15,13,7,7])))) (S 3 341 (E [13,15,15,13,7,7]) (S 1 341 (E [13,15,15,13,5,5]) (E [13,15,13,13,15,13,7,7])))))
private theorem ok_110_5_5 : checkEntry [1, 2, 8, 16] 5 5 c_110_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_6_0 : I2Cert := (E [39,39])
private theorem ok_110_6_0 : checkEntry [1, 2, 8, 16] 6 0 c_110_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_6_2 : I2Cert := (L 7)
private theorem ok_110_6_2 : checkEntry [1, 2, 8, 16] 6 2 c_110_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_6_4 : I2Cert := (S 1 336271 (S 2 264706145 (S 1 275 (E [15,39]) (S 2 14666 (E [15,39]) (S 0 341 (L 6) (E [15,7,7])))) (E [15,15,39,47])) (E [47,47,7]))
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
private def c_110_8_0 : I2Cert := (S 3 2690591 (S 3 1063 (S 0 341 (S 1 31 (L 8) (E [0, 2])) (S 2 341 (E [0, 1]) (E [15,15,14]))) (S 0 341 (S 1 31 (L 8) (E [8, 8])) (S 2 341 (E [8, 8]) (E [15,15,14])))) (E [14,15]))
private theorem ok_110_8_0 : checkEntry [1, 2, 8, 16] 8 0 c_110_8_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_8_8 : I2Cert := (S 3 17591767073024 (S 3 4190224 (S 3 1864 (E [8, 8]) (S 0 31 (E [10, 8]) (S 1 31 (E [10, 8]) (E [8, 8, 8])))) (S 0 341 (E [8, 8]) (S 2 341 (E [8, 8]) (E [47,47,15])))) (E [14,15]))
private theorem ok_110_8_8 : checkEntry [1, 2, 8, 16] 8 8 c_110_8_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_9_0 : I2Cert := (S 3 2690591 (S 0 336271 (S 3 1063 (S 0 275 (E [14,13]) (S 1 31 (E [9, 9]) (E [3, 1, 3]))) (S 0 275 (E [14,13]) (S 2 341 (L 9) (E [15,15,13])))) (S 3 1063 (S 2 341 (L 9) (E [15,47,13])) (S 2 341 (L 9) (E [15,47,13])))) (E [13,15]))
private theorem ok_110_9_0 : checkEntry [1, 2, 8, 16] 9 0 c_110_9_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_9_1 : I2Cert := (S 3 2690591 (S 0 66263137 (S 3 1063 (S 0 6442 (S 0 56 (S 0 4 (E [15,13]) (S 2 341 (E [15,9]) (E [15,13,13]))) (S 2 341 (L 9) (E [15,13,13]))) (S 2 341 (S 1 31 (E [1, 9]) (E [1, 1, 3])) (S 1 341 (E [15,13,13]) (E [15,15,15,13])))) (S 0 6442 (S 0 56 (S 0 4 (E [15,13]) (S 2 341 (E [15,9]) (E [15,13,13]))) (S 2 341 (E [15,11]) (E [15,13,13]))) (S 2 341 (S 1 341 (L 9) (E [15,13,11])) (S 1 341 (E [15,13,13]) (E [15,15,15,13]))))) (S 3 1063 (S 2 341 (E [15,15,13,11]) (E [15,15,13,13,15,13])) (S 2 341 (E [15,15,13,9]) (E [15,15,13,13,15,13])))) (S 0 66263137 (E [15,13,13]) (E [15,15,13,13,15,13])))
private theorem ok_110_9_1 : checkEntry [1, 2, 8, 16] 9 1 c_110_9_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_9_8 : I2Cert := (S 3 4194303 (E [9, 9]) (S 3 2047 (S 0 511 (E [9, 9]) (E [9, 9])) (E [9, 9])))
private theorem ok_110_9_8 : checkEntry [1, 2, 8, 16] 9 8 c_110_9_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_9_9 : I2Cert := (S 3 17591767073024 (S 0 66263137 (S 3 4190224 (S 0 6442 (E [15,13,15]) (S 3 1864 (E [15,13,15]) (E [15,15,13,13,15,15]))) (S 0 6442 (E [15,13,15]) (E [15,15,13,13,15,15]))) (E [15,15,13,13,15,15])) (S 0 8191 (E [9, 9, 9, 9, 9, 11]) (E [9, 9, 9, 9, 9, 11])))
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
private def c_110_12_0 : I2Cert := (S 3 2690591 (S 2 336271 (S 3 1063 (S 0 31 (E [12, 12]) (E [4, 5, 5])) (S 2 275 (E [47,14]) (S 0 341 (L 46) (E [15,15,47])))) (S 3 1063 (S 0 341 (L 46) (E [47,15,47])) (S 0 341 (L 46) (E [47,15,47])))) (E [47,15]))
private theorem ok_110_12_0 : checkEntry [1, 2, 8, 16] 12 0 c_110_12_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_12_4 : I2Cert := (S 3 2690591 (S 2 264706145 (S 3 1063 (S 2 14666 (S 2 104 (E [15,47]) (S 0 341 (L 12) (E [47,15,47]))) (S 0 341 (E [15,46]) (E [47,15,47]))) (S 2 14666 (S 2 104 (E [15,47]) (S 0 341 (E [15,46]) (E [47,15,47]))) (S 0 341 (E [15,46]) (E [47,15,47])))) (S 3 1063 (S 0 341 (E [15,15,47,14]) (E [47,47,15,15,15,47])) (S 0 341 (E [15,15,47,14]) (E [47,47,15,15,15,47])))) (E [47,15,14]))
private theorem ok_110_12_4 : checkEntry [1, 2, 8, 16] 12 4 c_110_12_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_12_8 : I2Cert := (S 3 4194303 (E [12, 12]) (E [12, 12]))
private theorem ok_110_12_8 : checkEntry [1, 2, 8, 16] 12 8 c_110_12_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_12_12 : I2Cert := (S 3 17591767073024 (E [14,14,14]) (E [47,47,15,15,15,14]))
private theorem ok_110_12_12 : checkEntry [1, 2, 8, 16] 12 12 c_110_12_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_0 : I2Cert := (E [47,47,47])
private theorem ok_110_13_0 : checkEntry [1, 2, 8, 16] 13 0 c_110_13_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_1 : I2Cert := (S 3 2690591 (S 2 336271 (S 0 66263137 (S 0 63 (E [5, 13, 13]) (S 3 31 (E [5, 13, 13]) (E [11, 13, 13]))) (E [15,15,15,47,15,13])) (S 0 66263137 (S 3 1063 (E [15,15,13]) (S 0 63 (E [7, 7, 13]) (S 1 31 (E [5, 13, 13]) (E [7, 13, 13, 13])))) (E [15,15,15,15,15,13]))) (S 2 336271 (S 0 66263137 (E [15,13,13]) (E [15,15,15,47,15,13])) (S 0 66263137 (E [15,47,13,13]) (E [15,15,15,15,15,15,15,13]))))
private theorem ok_110_13_1 : checkEntry [1, 2, 8, 16] 13 1 c_110_13_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_4 : I2Cert := (S 3 2690591 (S 0 336271 (E [47,15,13]) (S 2 264706145 (E [15,15,13]) (E [15,15,15,15,15,47]))) (S 0 336271 (E [47,15,13]) (S 2 264706145 (E [15,15,15,13]) (E [15,15,15,15,15,15,15,47]))))
private theorem ok_110_13_4 : checkEntry [1, 2, 8, 16] 13 4 c_110_13_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_5 : I2Cert := (S 3 2690591 (S 0 66263137 (S 2 264706145 (S 3 1063 (S 0 6442 (S 2 14666 (E [15,15,13]) (S 0 56 (S 0 4 (E [15,15,47]) (E [15,15,15,15,13,13])) (E [15,15,15,15,47,47]))) (S 2 14666 (S 2 104 (E [15,15,13]) (E [15,15,15,15,13,13])) (S 1 31 (E [5, 5, 5, 5, 13, 13]) (E [5, 5, 5, 5, 5, 5, 7, 7])))) (S 0 6442 (S 2 14666 (E [15,15,13]) (S 0 56 (S 0 4 (E [15,15,47]) (E [15,15,15,15,13,13])) (E [15,15,15,15,47,47]))) (S 2 14666 (S 2 104 (E [15,15,13]) (E [15,15,15,15,13,13])) (S 1 341 (E [15,15,15,15,13,13]) (E [15,15,15,15,15,15,13,13]))))) (S 3 1063 (S 0 6442 (E [15,15,15,15,15,13]) (S 1 341 (E [15,15,15,15,15,13]) (E [15,15,15,47,15,15,15,13]))) (S 0 6442 (E [15,15,15,15,15,13]) (S 1 341 (E [15,15,15,15,15,13]) (E [15,15,15,47,15,15,15,13]))))) (S 2 264706145 (S 3 1063 (S 2 14666 (E [15,15,15,15,15,13]) (S 1 341 (E [15,15,15,15,15,13]) (E [15,15,15,15,15,15,15,13]))) (S 2 14666 (E [15,15,15,15,15,13]) (S 1 341 (E [15,15,15,15,15,13]) (E [15,15,15,47,15,15,15,13])))) (E [15,15,15,15,15,15,15,15,13]))) (S 0 66263137 (S 2 264706145 (S 0 6442 (S 2 14666 (E [15,15,15,13]) (E [15,15,15,15,15,15,15,13])) (S 2 14666 (E [15,15,15,15,15,15,15,13]) (E [15,15,15,15,15,15,15,15,15,15,15,13]))) (S 0 6442 (E [15,15,15,15,15,15,15,13]) (E [15,15,15,15,15,15,15,15,15,15,15,13]))) (S 2 264706145 (S 2 14666 (E [15,15,15,15,15,15,15,13]) (E [15,15,15,15,15,15,15,15,15,15,15,13])) (E [15,15,15,15,15,15,15,15,15,15,15,13]))))
private theorem ok_110_13_5 : checkEntry [1, 2, 8, 16] 13 5 c_110_13_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_8 : I2Cert := (E [13,13,13])
private theorem ok_110_13_8 : checkEntry [1, 2, 8, 16] 13 8 c_110_13_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_9 : I2Cert := (S 3 17591767073024 (S 2 336271 (E [13,13,13]) (E [13,13,13,13])) (E [15,15,13,13,15,13]))
private theorem ok_110_13_9 : checkEntry [1, 2, 8, 16] 13 9 c_110_13_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_12 : I2Cert := (E [13,13,13])
private theorem ok_110_13_12 : checkEntry [1, 2, 8, 16] 13 12 c_110_13_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_13_13 : I2Cert := (S 3 17591767073024 (S 0 66263137 (S 2 264706145 (E [13,13,13,13]) (E [15,15,15,13,15,15,15,13])) (E [15,15,15,13,15,13,15,13])) (S 0 66263137 (E [15,15,47,15,13,15,15,13]) (E [15,15,15,15,15,15,15,15,15,15,15,13])))
private theorem ok_110_13_13 : checkEntry [1, 2, 8, 16] 13 13 c_110_13_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_0 : I2Cert := (E [47,47,47])
private theorem ok_110_14_0 : checkEntry [1, 2, 8, 16] 14 0 c_110_14_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_2 : I2Cert := (E [47,47,47])
private theorem ok_110_14_2 : checkEntry [1, 2, 8, 16] 14 2 c_110_14_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_4 : I2Cert := (S 3 2690591 (E [79,79,79]) (S 1 336271 (E [79,79,79]) (S 2 264706145 (E [79,79,47,79]) (E [15,47,15,47,15,15,15,79]))))
private theorem ok_110_14_4 : checkEntry [1, 2, 8, 16] 14 4 c_110_14_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_6 : I2Cert := (S 3 2690591 (S 2 264706145 (S 1 130488417 (E [79,79,79]) (E [47,15,15,47,47,79])) (E [15,79,47,15,79,79])) (S 2 264706145 (S 1 130488417 (S 2 14666 (E [79,79,79,79]) (E [79,79,79,47,79,15,15,79])) (E [79,79,47,15,15,79,15,79])) (E [79,79,15,79,79,15,15,79])))
private theorem ok_110_14_6 : checkEntry [1, 2, 8, 16] 14 6 c_110_14_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_8 : I2Cert := (E [15,15,15])
private theorem ok_110_14_8 : checkEntry [1, 2, 8, 16] 14 8 c_110_14_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_10 : I2Cert := (E [15,15,15])
private theorem ok_110_14_10 : checkEntry [1, 2, 8, 16] 14 10 c_110_14_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_12 : I2Cert := (E [47,47,14])
private theorem ok_110_14_12 : checkEntry [1, 2, 8, 16] 14 12 c_110_14_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_14_14 : I2Cert := (S 3 17591767073024 (E [47,79,79,79]) (E [47,15,47,15,47,15,15,47]))
private theorem ok_110_14_14 : checkEntry [1, 2, 8, 16] 14 14 c_110_14_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_0 : I2Cert := (E [47,47,47,79])
private theorem ok_110_15_0 : checkEntry [1, 2, 8, 16] 15 0 c_110_15_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_1 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_1 : checkEntry [1, 2, 8, 16] 15 1 c_110_15_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_2 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_2 : checkEntry [1, 2, 8, 16] 15 2 c_110_15_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_3 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_3 : checkEntry [1, 2, 8, 16] 15 3 c_110_15_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_4 : I2Cert := (S 3 2690591 (E [79,79,79,79]) (S 0 336271 (S 1 336271 (E [79,79,79,79]) (S 2 264706145 (E [79,79,47,79]) (E [15,47,15,47,15,15,15,79]))) (S 1 336271 (E [79,79,79,79]) (S 2 264706145 (E [79,79,47,79]) (E [15,47,15,47,15,15,15,79])))))
private theorem ok_110_15_4 : checkEntry [1, 2, 8, 16] 15 4 c_110_15_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_5 : I2Cert := (S 3 2690591 (E [79,79,79,79]) (S 1 336271 (E [79,79,79,79]) (S 0 66263137 (S 2 264706145 (E [79,79,79,79]) (E [15,79,15,79,15,15,15,79])) (S 2 264706145 (E [47,15,15,79,15,79,15,79]) (E [47,15,15,15,15,79,15,47,15,15,15,79])))))
private theorem ok_110_15_5 : checkEntry [1, 2, 8, 16] 15 5 c_110_15_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_6 : I2Cert := (S 3 2690591 (S 0 336271 (S 2 264706145 (E [79,79,79,111]) (E [15,79,15,79,47,15,15,79])) (S 2 264706145 (S 1 130488417 (E [79,79,79,79]) (E [15,79,15,15,15,79,15,79])) (E [15,79,15,79,47,15,15,79]))) (S 0 336271 (S 2 264706145 (S 1 130488417 (S 2 14666 (E [79,79,79,79]) (E [70, 70, 70, 47, 70, 15, 15, 78])) (E [15,79,15,15,15,79,15,79])) (E [15,79,15,79,47,47,15,79])) (S 2 264706145 (S 1 130488417 (S 2 14666 (E [79,79,79,79]) (E [15,79,47,79,47,15,15,79])) (E [15,79,47,15,15,79,15,79])) (E [15,79,15,79,47,47,15,79]))))
private theorem ok_110_15_6 : checkEntry [1, 2, 8, 16] 15 6 c_110_15_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_7 : I2Cert := (S 3 2690591 (S 0 66263137 (S 2 264706145 (S 1 130488417 (E [47,47,47,47]) (E [15,47,15,15,15,47,15,47])) (E [15,47,15,47,15,15,15,47])) (S 2 264706145 (S 1 130488417 (E [15,15,15,47,15,47,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,47,15,15,15,15,15,47]))) (S 0 66263137 (S 2 264706145 (S 1 130488417 (S 0 6442 (S 2 14666 (E [38, 46, 46, 46]) (E [47,47,15,15,15,15,15,47])) (S 2 14666 (E [47,15,15,15,47,47,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47]))) (E [15,47,15,15,15,47,15,47])) (E [15,47,15,47,15,15,15,47])) (S 2 264706145 (S 1 130488417 (S 2 14666 (E [15,15,15,47,15,47,15,47]) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,15,15,15,15,15,15,47])) (E [15,15,15,15,15,47,15,15,15,15,15,47]))))
private theorem ok_110_15_7 : checkEntry [1, 2, 8, 16] 15 7 c_110_15_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_8 : I2Cert := (E [15,15,15,47])
private theorem ok_110_15_8 : checkEntry [1, 2, 8, 16] 15 8 c_110_15_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_9 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_9 : checkEntry [1, 2, 8, 16] 15 9 c_110_15_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_10 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_10 : checkEntry [1, 2, 8, 16] 15 10 c_110_15_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_11 : I2Cert := (E [47,47,47,47])
private theorem ok_110_15_11 : checkEntry [1, 2, 8, 16] 15 11 c_110_15_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_12 : I2Cert := (S 3 17591767073024 (E [47,47,47,47]) (E [15,15,15,15,15,15,15,47]))
private theorem ok_110_15_12 : checkEntry [1, 2, 8, 16] 15 12 c_110_15_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_13 : I2Cert := (S 3 17591767073024 (E [47,47,47,47]) (E [47,15,47,47,47,15,15,47]))
private theorem ok_110_15_13 : checkEntry [1, 2, 8, 16] 15 13 c_110_15_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_14 : I2Cert := (S 3 17591767073024 (E [47,79,79,79]) (E [47,47,47,15,47,15,15,47]))
private theorem ok_110_15_14 : checkEntry [1, 2, 8, 16] 15 14 c_110_15_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_110_15_15 : I2Cert := (S 3 17591767073024 (E [143,175,175,175]) (E [143,79,143,79,143,79,143,143]))
private theorem ok_110_15_15 : checkEntry [1, 2, 8, 16] 15 15 c_110_15_15 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_110 : List (Nat × Nat × I2Cert) := [(0,0,c_110_0_0),(1,0,c_110_1_0),(1,1,c_110_1_1),(2,0,c_110_2_0),(2,2,c_110_2_2),(3,0,c_110_3_0),(3,1,c_110_3_1),(3,2,c_110_3_2),(3,3,c_110_3_3),(4,0,c_110_4_0),(4,4,c_110_4_4),(5,0,c_110_5_0),(5,1,c_110_5_1),(5,4,c_110_5_4),(5,5,c_110_5_5),(6,0,c_110_6_0),(6,2,c_110_6_2),(6,4,c_110_6_4),(6,6,c_110_6_6),(7,0,c_110_7_0),(7,1,c_110_7_1),(7,2,c_110_7_2),(7,3,c_110_7_3),(7,4,c_110_7_4),(7,5,c_110_7_5),(7,6,c_110_7_6),(7,7,c_110_7_7),(8,0,c_110_8_0),(8,8,c_110_8_8),(9,0,c_110_9_0),(9,1,c_110_9_1),(9,8,c_110_9_8),(9,9,c_110_9_9),(10,0,c_110_10_0),(10,2,c_110_10_2),(10,8,c_110_10_8),(10,10,c_110_10_10),(11,0,c_110_11_0),(11,1,c_110_11_1),(11,2,c_110_11_2),(11,3,c_110_11_3),(11,8,c_110_11_8),(11,9,c_110_11_9),(11,10,c_110_11_10),(11,11,c_110_11_11),(12,0,c_110_12_0),(12,4,c_110_12_4),(12,8,c_110_12_8),(12,12,c_110_12_12),(13,0,c_110_13_0),(13,1,c_110_13_1),(13,4,c_110_13_4),(13,5,c_110_13_5),(13,8,c_110_13_8),(13,9,c_110_13_9),(13,12,c_110_13_12),(13,13,c_110_13_13),(14,0,c_110_14_0),(14,2,c_110_14_2),(14,4,c_110_14_4),(14,6,c_110_14_6),(14,8,c_110_14_8),(14,10,c_110_14_10),(14,12,c_110_14_12),(14,14,c_110_14_14),(15,0,c_110_15_0),(15,1,c_110_15_1),(15,2,c_110_15_2),(15,3,c_110_15_3),(15,4,c_110_15_4),(15,5,c_110_15_5),(15,6,c_110_15_6),(15,7,c_110_15_7),(15,8,c_110_15_8),(15,9,c_110_15_9),(15,10,c_110_15_10),(15,11,c_110_15_11),(15,12,c_110_15_12),(15,13,c_110_15_13),(15,14,c_110_15_14),(15,15,c_110_15_15)]
theorem part_110_ok : checkPartCerts [1, 2, 8, 16] certList_110 = true := checkPartCerts_of_all [1, 2, 8, 16] certList_110 (by decide +kernel) (A ok_110_0_0 (A ok_110_1_0 (A ok_110_1_1 (A ok_110_2_0 (A ok_110_2_2 (A ok_110_3_0 (A ok_110_3_1 (A ok_110_3_2 (A ok_110_3_3 (A ok_110_4_0 (A ok_110_4_4 (A ok_110_5_0 (A ok_110_5_1 (A ok_110_5_4 (A ok_110_5_5 (A ok_110_6_0 (A ok_110_6_2 (A ok_110_6_4 (A ok_110_6_6 (A ok_110_7_0 (A ok_110_7_1 (A ok_110_7_2 (A ok_110_7_3 (A ok_110_7_4 (A ok_110_7_5 (A ok_110_7_6 (A ok_110_7_7 (A ok_110_8_0 (A ok_110_8_8 (A ok_110_9_0 (A ok_110_9_1 (A ok_110_9_8 (A ok_110_9_9 (A ok_110_10_0 (A ok_110_10_2 (A ok_110_10_8 (A ok_110_10_10 (A ok_110_11_0 (A ok_110_11_1 (A ok_110_11_2 (A ok_110_11_3 (A ok_110_11_8 (A ok_110_11_9 (A ok_110_11_10 (A ok_110_11_11 (A ok_110_12_0 (A ok_110_12_4 (A ok_110_12_8 (A ok_110_12_12 (A ok_110_13_0 (A ok_110_13_1 (A ok_110_13_4 (A ok_110_13_5 (A ok_110_13_8 (A ok_110_13_9 (A ok_110_13_12 (A ok_110_13_13 (A ok_110_14_0 (A ok_110_14_2 (A ok_110_14_4 (A ok_110_14_6 (A ok_110_14_8 (A ok_110_14_10 (A ok_110_14_12 (A ok_110_14_14 (A ok_110_15_0 (A ok_110_15_1 (A ok_110_15_2 (A ok_110_15_3 (A ok_110_15_4 (A ok_110_15_5 (A ok_110_15_6 (A ok_110_15_7 (A ok_110_15_8 (A ok_110_15_9 (A ok_110_15_10 (A ok_110_15_11 (A ok_110_15_12 (A ok_110_15_13 (A ok_110_15_14 (A ok_110_15_15 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def certList_111 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_111_ok : checkPartCerts [5, 2] certList_111 = true := by rw [checkPartCertsF_eq]; decide +kernel
end
end Koala6978.Band78A1.CaseI2Certs1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.CaseI2Certs1
noncomputable section

open Koala6978.Band78.Mid82CaseI2Core
open Koala6978.Band78.Mid82CertDecode
open Koala6978.Band78A1.CaseI2Data

def certList_112 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_112_ok : checkPartCerts [21, 2] certList_112 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_113 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_113_ok : checkPartCerts [5, 18] certList_113 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_114 : List (Nat × Nat × I2Cert) := [(0,0,(L 71)),(1,0,(L 39)),(1,1,(L 39)),(2,0,(L 71)),(2,2,(L 71)),(3,0,(L 71)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 71)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 39)),(5,1,(L 39)),(5,4,(L 7)),(5,5,(L 39)),(6,0,(L 71)),(6,2,(L 7)),(6,4,(L 7)),(6,6,(L 71)),(7,0,(L 103)),(7,1,(L 71)),(7,2,(L 71)),(7,3,(L 71)),(7,4,(L 71)),(7,5,(L 71)),(7,6,(L 71)),(7,7,(L 135))]
theorem part_114_ok : checkPartCerts [5, 2, 16] certList_114 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_115 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 163))]
theorem part_115_ok : checkPartCerts [13, 2] certList_115 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_116 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 67)),(1,1,(L 35)),(2,0,(L 67)),(2,2,(L 67)),(3,0,(L 67)),(3,1,(L 67)),(3,2,(L 67)),(3,3,(L 67))]
theorem part_116_ok : checkPartCerts [29, 2] certList_116 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_117 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_117_ok : checkPartCerts [13, 18] certList_117 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_118 : List (Nat × Nat × I2Cert) := [(0,0,(L 39)),(1,0,(L 39)),(1,1,(L 71)),(2,0,(L 71)),(2,2,(L 71)),(3,0,(L 71)),(3,1,(L 71)),(3,2,(L 39)),(3,3,(L 71)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 71)),(5,1,(L 71)),(5,4,(L 39)),(5,5,(L 39)),(6,0,(L 71)),(6,2,(L 71)),(6,4,(L 7)),(6,6,(L 71)),(7,0,(L 71)),(7,1,(L 71)),(7,2,(L 71)),(7,3,(L 71)),(7,4,(L 7)),(7,5,(L 71)),(7,6,(L 71)),(7,7,(L 71))]
theorem part_118_ok : checkPartCerts [13, 2, 16] certList_118 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_119 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 163))]
theorem part_119_ok : checkPartCerts [5, 10] certList_119 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_120 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_120_ok : checkPartCerts [21, 10] certList_120 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_121 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 1)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 67)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_121_ok : checkPartCerts [5, 26] certList_121 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_122 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(E [7,7,7])),(7,3,(E [7,7,7])),(7,4,(L 7)),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [7,7,7]))]
theorem part_122_ok : checkPartCerts [5, 10, 16] certList_122 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_123 : List (Nat × Nat × I2Cert) := [(0,0,(L 71)),(1,0,(L 39)),(1,1,(L 39)),(2,0,(L 71)),(2,2,(L 71)),(3,0,(L 71)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 71)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 39)),(5,1,(L 7)),(5,4,(L 7)),(5,5,(L 39)),(6,0,(L 71)),(6,2,(L 39)),(6,4,(L 7)),(6,6,(L 71)),(7,0,(L 167)),(7,1,(L 71)),(7,2,(L 71)),(7,3,(L 71)),(7,4,(L 71)),(7,5,(L 71)),(7,6,(L 71)),(7,7,(L 231))]
theorem part_123_ok : checkPartCerts [5, 2, 8] certList_123 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_124 : List (Nat × Nat × I2Cert) := [(0,0,(L 39)),(1,0,(L 7)),(1,1,(L 7)),(2,0,(L 71)),(2,2,(L 71)),(3,0,(L 7)),(3,1,(L 7)),(3,2,(L 39)),(3,3,(L 103)),(4,0,(L 39)),(4,4,(L 39)),(5,0,(L 71)),(5,1,(L 71)),(5,4,(L 71)),(5,5,(L 39)),(6,0,(L 71)),(6,2,(L 39)),(6,4,(L 71)),(6,6,(L 71)),(7,0,(L 71)),(7,1,(L 7)),(7,2,(L 71)),(7,3,(L 71)),(7,4,(L 71)),(7,5,(L 71)),(7,6,(L 71)),(7,7,(L 71))]
theorem part_124_ok : checkPartCerts [21, 2, 8] certList_124 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_125 : List (Nat × Nat × I2Cert) := [(0,0,(L 6)),(1,0,(L 5)),(1,1,(L 5)),(2,0,(L 6)),(2,2,(L 6)),(3,0,(L 7)),(3,1,(L 3)),(3,2,(L 7)),(3,3,(L 3)),(4,0,(L 6)),(4,4,(L 6)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(L 5)),(6,0,(L 6)),(6,2,(L 6)),(6,4,(L 6)),(6,6,(L 6)),(7,0,(E [7,7,7])),(7,1,(E [7,7,7])),(7,2,(L 7)),(7,3,(E [7,7,7])),(7,4,(E [7,7,7])),(7,5,(E [7,7,7])),(7,6,(E [7,7,7])),(7,7,(E [7,7,7]))]
theorem part_125_ok : checkPartCerts [5, 18, 8] certList_125 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_126 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 39)),(1,1,(L 3)),(2,0,(L 70)),(2,2,(L 70)),(3,0,(L 71)),(3,1,(L 3)),(3,2,(L 39)),(3,3,(L 3)),(4,0,(L 71)),(4,4,(L 39)),(5,0,(L 71)),(5,1,(L 71)),(5,4,(L 39)),(5,5,(L 39)),(6,0,(L 71)),(6,2,(L 71)),(6,4,(L 7)),(6,6,(L 71)),(7,0,(L 71)),(7,1,(L 71)),(7,2,(L 71)),(7,3,(L 71)),(7,4,(L 71)),(7,5,(L 71)),(7,6,(L 71)),(7,7,(L 71))]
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
private def c_127_4_0 : I2Cert := (L 46)
private theorem ok_127_4_0 : checkEntry [5, 2, 8, 16] 4 0 c_127_4_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_4_4 : I2Cert := (L 46)
private theorem ok_127_4_4 : checkEntry [5, 2, 8, 16] 4 4 c_127_4_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_5_0 : I2Cert := (L 39)
private theorem ok_127_5_0 : checkEntry [5, 2, 8, 16] 5 0 c_127_5_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_5_1 : I2Cert := (L 39)
private theorem ok_127_5_1 : checkEntry [5, 2, 8, 16] 5 1 c_127_5_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_5_4 : I2Cert := (L 39)
private theorem ok_127_5_4 : checkEntry [5, 2, 8, 16] 5 4 c_127_5_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_5_5 : I2Cert := (L 71)
private theorem ok_127_5_5 : checkEntry [5, 2, 8, 16] 5 5 c_127_5_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_6_0 : I2Cert := (L 78)
private theorem ok_127_6_0 : checkEntry [5, 2, 8, 16] 6 0 c_127_6_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_6_2 : I2Cert := (L 46)
private theorem ok_127_6_2 : checkEntry [5, 2, 8, 16] 6 2 c_127_6_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_6_4 : I2Cert := (L 78)
private theorem ok_127_6_4 : checkEntry [5, 2, 8, 16] 6 4 c_127_6_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_6_6 : I2Cert := (L 78)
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
private def c_127_12_4 : I2Cert := (L 46)
private theorem ok_127_12_4 : checkEntry [5, 2, 8, 16] 12 4 c_127_12_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_12_8 : I2Cert := (L 46)
private theorem ok_127_12_8 : checkEntry [5, 2, 8, 16] 12 8 c_127_12_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_12_12 : I2Cert := (L 46)
private theorem ok_127_12_12 : checkEntry [5, 2, 8, 16] 12 12 c_127_12_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_0 : I2Cert := (E [15,15,79])
private theorem ok_127_13_0 : checkEntry [5, 2, 8, 16] 13 0 c_127_13_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_1 : I2Cert := (E [15,79,79])
private theorem ok_127_13_1 : checkEntry [5, 2, 8, 16] 13 1 c_127_13_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_4 : I2Cert := (E [79,15,79])
private theorem ok_127_13_4 : checkEntry [5, 2, 8, 16] 13 4 c_127_13_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_5 : I2Cert := (E [79,79,79])
private theorem ok_127_13_5 : checkEntry [5, 2, 8, 16] 13 5 c_127_13_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_8 : I2Cert := (E [47,47,15])
private theorem ok_127_13_8 : checkEntry [5, 2, 8, 16] 13 8 c_127_13_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_9 : I2Cert := (E [15,79,79])
private theorem ok_127_13_9 : checkEntry [5, 2, 8, 16] 13 9 c_127_13_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_12 : I2Cert := (E [47,15,47])
private theorem ok_127_13_12 : checkEntry [5, 2, 8, 16] 13 12 c_127_13_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_13_13 : I2Cert := (E [47,47,47,47])
private theorem ok_127_13_13 : checkEntry [5, 2, 8, 16] 13 13 c_127_13_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_0 : I2Cert := (L 78)
private theorem ok_127_14_0 : checkEntry [5, 2, 8, 16] 14 0 c_127_14_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_2 : I2Cert := (L 78)
private theorem ok_127_14_2 : checkEntry [5, 2, 8, 16] 14 2 c_127_14_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_4 : I2Cert := (L 78)
private theorem ok_127_14_4 : checkEntry [5, 2, 8, 16] 14 4 c_127_14_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_6 : I2Cert := (L 78)
private theorem ok_127_14_6 : checkEntry [5, 2, 8, 16] 14 6 c_127_14_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_8 : I2Cert := (L 78)
private theorem ok_127_14_8 : checkEntry [5, 2, 8, 16] 14 8 c_127_14_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_10 : I2Cert := (L 78)
private theorem ok_127_14_10 : checkEntry [5, 2, 8, 16] 14 10 c_127_14_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_12 : I2Cert := (L 14)
private theorem ok_127_14_12 : checkEntry [5, 2, 8, 16] 14 12 c_127_14_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_14_14 : I2Cert := (L 78)
private theorem ok_127_14_14 : checkEntry [5, 2, 8, 16] 14 14 c_127_14_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_0 : I2Cert := (E [15,15,15,15])
private theorem ok_127_15_0 : checkEntry [5, 2, 8, 16] 15 0 c_127_15_0 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_1 : I2Cert := (E [15,15,15,79])
private theorem ok_127_15_1 : checkEntry [5, 2, 8, 16] 15 1 c_127_15_1 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_2 : I2Cert := (E [15,15,15,79])
private theorem ok_127_15_2 : checkEntry [5, 2, 8, 16] 15 2 c_127_15_2 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_3 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_3 : checkEntry [5, 2, 8, 16] 15 3 c_127_15_3 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_4 : I2Cert := (E [15,15,15,79])
private theorem ok_127_15_4 : checkEntry [5, 2, 8, 16] 15 4 c_127_15_4 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_5 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_5 : checkEntry [5, 2, 8, 16] 15 5 c_127_15_5 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_6 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_6 : checkEntry [5, 2, 8, 16] 15 6 c_127_15_6 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_7 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_7 : checkEntry [5, 2, 8, 16] 15 7 c_127_15_7 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_8 : I2Cert := (E [15,15,15,15])
private theorem ok_127_15_8 : checkEntry [5, 2, 8, 16] 15 8 c_127_15_8 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_9 : I2Cert := (E [15,15,15,79])
private theorem ok_127_15_9 : checkEntry [5, 2, 8, 16] 15 9 c_127_15_9 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_10 : I2Cert := (E [79,15,79,79])
private theorem ok_127_15_10 : checkEntry [5, 2, 8, 16] 15 10 c_127_15_10 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_11 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_11 : checkEntry [5, 2, 8, 16] 15 11 c_127_15_11 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_12 : I2Cert := (E [15,15,15,79])
private theorem ok_127_15_12 : checkEntry [5, 2, 8, 16] 15 12 c_127_15_12 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_13 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_13 : checkEntry [5, 2, 8, 16] 15 13 c_127_15_13 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_14 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_14 : checkEntry [5, 2, 8, 16] 15 14 c_127_15_14 = true := by rw [checkEntryF_eq]; decide +kernel
private def c_127_15_15 : I2Cert := (E [79,79,79,79])
private theorem ok_127_15_15 : checkEntry [5, 2, 8, 16] 15 15 c_127_15_15 = true := by rw [checkEntryF_eq]; decide +kernel
def certList_127 : List (Nat × Nat × I2Cert) := [(0,0,c_127_0_0),(1,0,c_127_1_0),(1,1,c_127_1_1),(2,0,c_127_2_0),(2,2,c_127_2_2),(3,0,c_127_3_0),(3,1,c_127_3_1),(3,2,c_127_3_2),(3,3,c_127_3_3),(4,0,c_127_4_0),(4,4,c_127_4_4),(5,0,c_127_5_0),(5,1,c_127_5_1),(5,4,c_127_5_4),(5,5,c_127_5_5),(6,0,c_127_6_0),(6,2,c_127_6_2),(6,4,c_127_6_4),(6,6,c_127_6_6),(7,0,c_127_7_0),(7,1,c_127_7_1),(7,2,c_127_7_2),(7,3,c_127_7_3),(7,4,c_127_7_4),(7,5,c_127_7_5),(7,6,c_127_7_6),(7,7,c_127_7_7),(8,0,c_127_8_0),(8,8,c_127_8_8),(9,0,c_127_9_0),(9,1,c_127_9_1),(9,8,c_127_9_8),(9,9,c_127_9_9),(10,0,c_127_10_0),(10,2,c_127_10_2),(10,8,c_127_10_8),(10,10,c_127_10_10),(11,0,c_127_11_0),(11,1,c_127_11_1),(11,2,c_127_11_2),(11,3,c_127_11_3),(11,8,c_127_11_8),(11,9,c_127_11_9),(11,10,c_127_11_10),(11,11,c_127_11_11),(12,0,c_127_12_0),(12,4,c_127_12_4),(12,8,c_127_12_8),(12,12,c_127_12_12),(13,0,c_127_13_0),(13,1,c_127_13_1),(13,4,c_127_13_4),(13,5,c_127_13_5),(13,8,c_127_13_8),(13,9,c_127_13_9),(13,12,c_127_13_12),(13,13,c_127_13_13),(14,0,c_127_14_0),(14,2,c_127_14_2),(14,4,c_127_14_4),(14,6,c_127_14_6),(14,8,c_127_14_8),(14,10,c_127_14_10),(14,12,c_127_14_12),(14,14,c_127_14_14),(15,0,c_127_15_0),(15,1,c_127_15_1),(15,2,c_127_15_2),(15,3,c_127_15_3),(15,4,c_127_15_4),(15,5,c_127_15_5),(15,6,c_127_15_6),(15,7,c_127_15_7),(15,8,c_127_15_8),(15,9,c_127_15_9),(15,10,c_127_15_10),(15,11,c_127_15_11),(15,12,c_127_15_12),(15,13,c_127_15_13),(15,14,c_127_15_14),(15,15,c_127_15_15)]
theorem part_127_ok : checkPartCerts [5, 2, 8, 16] certList_127 = true := checkPartCerts_of_all [5, 2, 8, 16] certList_127 (by decide +kernel) (A ok_127_0_0 (A ok_127_1_0 (A ok_127_1_1 (A ok_127_2_0 (A ok_127_2_2 (A ok_127_3_0 (A ok_127_3_1 (A ok_127_3_2 (A ok_127_3_3 (A ok_127_4_0 (A ok_127_4_4 (A ok_127_5_0 (A ok_127_5_1 (A ok_127_5_4 (A ok_127_5_5 (A ok_127_6_0 (A ok_127_6_2 (A ok_127_6_4 (A ok_127_6_6 (A ok_127_7_0 (A ok_127_7_1 (A ok_127_7_2 (A ok_127_7_3 (A ok_127_7_4 (A ok_127_7_5 (A ok_127_7_6 (A ok_127_7_7 (A ok_127_8_0 (A ok_127_8_8 (A ok_127_9_0 (A ok_127_9_1 (A ok_127_9_8 (A ok_127_9_9 (A ok_127_10_0 (A ok_127_10_2 (A ok_127_10_8 (A ok_127_10_10 (A ok_127_11_0 (A ok_127_11_1 (A ok_127_11_2 (A ok_127_11_3 (A ok_127_11_8 (A ok_127_11_9 (A ok_127_11_10 (A ok_127_11_11 (A ok_127_12_0 (A ok_127_12_4 (A ok_127_12_8 (A ok_127_12_12 (A ok_127_13_0 (A ok_127_13_1 (A ok_127_13_4 (A ok_127_13_5 (A ok_127_13_8 (A ok_127_13_9 (A ok_127_13_12 (A ok_127_13_13 (A ok_127_14_0 (A ok_127_14_2 (A ok_127_14_4 (A ok_127_14_6 (A ok_127_14_8 (A ok_127_14_10 (A ok_127_14_12 (A ok_127_14_14 (A ok_127_15_0 (A ok_127_15_1 (A ok_127_15_2 (A ok_127_15_3 (A ok_127_15_4 (A ok_127_15_5 (A ok_127_15_6 (A ok_127_15_7 (A ok_127_15_8 (A ok_127_15_9 (A ok_127_15_10 (A ok_127_15_11 (A ok_127_15_12 (A ok_127_15_13 (A ok_127_15_14 (A ok_127_15_15 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def certList_128 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 35))]
theorem part_128_ok : checkPartCerts [1, 6] certList_128 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_129 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_129_ok : checkPartCerts [17, 6] certList_129 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_130 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 35)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 67))]
theorem part_130_ok : checkPartCerts [1, 22] certList_130 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_131 : List (Nat × Nat × I2Cert) := [(0,0,(L 38)),(1,0,(L 5)),(1,1,(L 3)),(2,0,(L 39)),(2,2,(L 39)),(3,0,(L 39)),(3,1,(L 7)),(3,2,(L 7)),(3,3,(L 39)),(4,0,(L 6)),(4,4,(L 4)),(5,0,(L 5)),(5,1,(L 5)),(5,4,(L 5)),(5,5,(E [7,7,7])),(6,0,(L 39)),(6,2,(L 7)),(6,4,(L 7)),(6,6,(L 39)),(7,0,(L 71)),(7,1,(L 39)),(7,2,(L 39)),(7,3,(L 39)),(7,4,(L 39)),(7,5,(L 39)),(7,6,(L 39)),(7,7,(L 103))]
theorem part_131_ok : checkPartCerts [1, 6, 16] certList_131 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_132 : List (Nat × Nat × I2Cert) := [(0,0,(L 35)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 99)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 163))]
theorem part_132_ok : checkPartCerts [9, 6] certList_132 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_133 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 2)),(2,2,(L 2)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 2)),(3,3,(L 3))]
theorem part_133_ok : checkPartCerts [25, 6] certList_133 = true := by rw [checkPartCertsF_eq]; decide +kernel
def certList_134 : List (Nat × Nat × I2Cert) := [(0,0,(L 3)),(1,0,(L 3)),(1,1,(L 3)),(2,0,(L 3)),(2,2,(L 3)),(3,0,(L 3)),(3,1,(L 3)),(3,2,(L 3)),(3,3,(L 3))]
theorem part_134_ok : checkPartCerts [9, 22] certList_134 = true := by rw [checkPartCertsF_eq]; decide +kernel
end
end Koala6978.Band78A1.CaseI2Certs1
