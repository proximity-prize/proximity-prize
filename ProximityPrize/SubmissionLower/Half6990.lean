import ProximityPrize.SubmissionLower.ScalarAxis6990
namespace Research6966.Half6990
open K1_14 (Equation Jet)
open PadeNativeQuotient (axis)
open KoalaRect (axisDegree)
open ScalarAxis6990 (Valid)
variable {P : Jet} {H : Equation}
set_option maxHeartbeats 4000000
def Segment (P : Jet) (H : Equation) (l w r c start : ℕ) : Prop :=
  ∀ i, start ≤ i → i ≤ w → ∃ d e x q, Valid P H d e x q ∧
    d ≤ i ∧ e ≤ l-i ∧ x+900*i+q*r*i < q*(c+1)
theorem step {l w r c start d e x q : ℕ} (stop : ℕ) (row : Valid P H d e x q)
    (ok : d ≤ start ∧ e ≤ l-stop ∧ x+900*stop+q*r*stop < q*(c+1))
    (tail : Segment P H l w r c (stop+1)) : Segment P H l w r c start := by
  intro i lo hi
  by_cases h : i ≤ stop
  · exact ⟨d,e,x,q,row,ok.1.trans lo,ok.2.1.trans (Nat.sub_le_sub_left h l),
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 900 h) x)
        (Nat.mul_le_mul_left (q*r) h)).trans_lt ok.2.2⟩
  exact tail i (by omega) hi
theorem stop_segment {l w r c start : ℕ} (h : w < start) :
    Segment P H l w r c start := by
  intro i lo hi
  omega
theorem directional {l w r c : ℕ} (lower : l ≤ K1_14_2_2_2_1.seedDegree P)
    (upper : ∀ z, axis P z ≤ w) (cert : Segment P H l w r c (l-w))
    (z : Fin 2) : axisDegree H z + r * axis P z ≤ c := by
  have sum : l ≤ axis P z + axis P (1-z) := by
    have h := lower.trans (Gate6990.seedDegree_le_axis_sum P)
    fin_cases z
    · exact h
    · exact h.trans_eq (Nat.add_comm _ _)
  have other := upper (1-z)
  obtain ⟨d,e,x,q,h,hd,he,fee⟩ := cert _ (by omega) (upper z)
  have lt := (Nat.add_le_add_right (h z hd (he.trans (by omega))) (q*r*axis P z)).trans_lt fee
  rw [Nat.mul_assoc q r, ← Nat.mul_add] at lt
  by_contra! big
  exact (not_le_of_gt lt) (Nat.mul_le_mul_left q big)
theorem surface {l w r c : ℕ} (lower : l ≤ K1_14_2_2_2_1.seedDegree P)
    (upper : ∀ z, axis P z ≤ w) (cert : Segment P H l w r c (l-w)) :
    K1_14_4.seedDegree H + r * K1_14_2_2_2_1.seedDegree P ≤ 2*c := by
  have h := Nat.mul_le_mul_left r (Gate6990.seedDegree_le_axis_sum P)
  rw [Nat.mul_add] at h
  have a := directional lower upper cert 0
  have b := directional lower upper cert 1
  have t := ScalarAxis6990.seedDegree_le_sum_axisDegree H
  omega

structure Bank2 (P : Jet) (H : Equation) : Prop where
  r0 : Valid P H 0 33 52000 33
  r1 : Valid P H 24 23 8875 16
  r2 : Valid P H 34 0 9500 55
  r3 : Valid P H 7 33 54000 35
  r4 : Valid P H 24 30 8625 16
  r5 : Valid P H 27 18 9250 30
  r6 : Valid P H 39 7 10250 70
structure Bank3 (P : Jet) (H : Equation) : Prop where
  r0 : Valid P H 0 35 40000 36
  r1 : Valid P H 22 33 38000 37
  r2 : Valid P H 24 27 9500 22
  r3 : Valid P H 30 0 9875 46
  r4 : Valid P H 74 0 14125 130
  r5 : Valid P H 19 33 34000 33
  r6 : Valid P H 24 29 9375 22
  r7 : Valid P H 28 21 9625 39
  r8 : Valid P H 36 19 10875 66
structure Bank4 (P : Jet) (H : Equation) : Prop where
  r0 : Valid P H 0 34 44000 40
  r1 : Valid P H 21 32 36000 37
  r2 : Valid P H 23 23 9500 23
  r3 : Valid P H 32 0 10250 57
  r4 : Valid P H 94 0 15000 148
  r5 : Valid P H 19 34 38000 43
  r6 : Valid P H 23 32 10000 24
  r7 : Valid P H 25 28 9625 32
  r8 : Valid P H 29 22 10375 48
  r9 : Valid P H 35 19 10250 66
structure Bank5 (P : Jet) (H : Equation) : Prop where
  r0 : Valid P H 0 28 54000 31
  r1 : Valid P H 21 2 11125 22
  r2 : Valid P H 47 0 12250 97
  r3 : Valid P H 5 32 40000 38
  r4 : Valid P H 21 23 11125 23
  r5 : Valid P H 30 5 10750 56
  r6 : Valid P H 15 33 36000 42
  r7 : Valid P H 20 32 32000 39
  r8 : Valid P H 21 31 10750 23
  r9 : Valid P H 22 29 10500 27
  r10 : Valid P H 24 25 10375 35
  r11 : Valid P H 28 20 10875 50
  r12 : Valid P H 33 17 10750 65
  r13 : Valid P H 36 16 10875 73
  r14 : Valid P H 37 15 10750 75
  r15 : Valid P H 19 32 34000 40
  r16 : Valid P H 24 26 10375 35
  r17 : Valid P H 27 23 10375 46
  r18 : Valid P H 30 21 10500 56
  r19 : Valid P H 32 20 10625 62
  r20 : Valid P H 26 26 10625 43
structure Bank6 (P : Jet) (H : Equation) : Prop where
  r0 : Valid P H 0 29 42000 35
  r1 : Valid P H 15 14 27000 33
  r2 : Valid P H 30 0 11750 62
  r3 : Valid P H 101 0 17000 156
  r4 : Valid P H 22 25 13375 39
  r5 : Valid P H 23 24 12125 41
  r6 : Valid P H 24 23 11750 44
  r7 : Valid P H 25 22 11500 47
theorem rule2_39 (b : Bank2 P H) : Segment P H 56 71 0 2430 (56-71) := by
  refine step 23 b.r0 (by decide) ?_
  refine step 33 b.r1 (by decide) ?_
  refine step 71 b.r2 (by decide) ?_
  exact stop_segment (by decide)
theorem rule2_53 (b : Bank2 P H) : Segment P H 56 49 49 3380 (56-49) := by
  refine step 23 b.r3 (by decide) ?_
  refine step 26 b.r4 (by decide) ?_
  refine step 38 b.r5 (by decide) ?_
  refine step 49 b.r6 (by decide) ?_
  exact stop_segment (by decide)
theorem rule3_39 (b : Bank3 P H) : Segment P H 56 85 0 1650 (56-85) := by
  refine step 21 b.r0 (by decide) ?_
  refine step 23 b.r1 (by decide) ?_
  refine step 29 b.r2 (by decide) ?_
  refine step 73 b.r3 (by decide) ?_
  refine step 85 b.r4 (by decide) ?_
  exact stop_segment (by decide)
theorem rule3_64 (b : Bank3 P H) : Segment P H 56 37 68 3450 (56-37) := by
  refine step 23 b.r5 (by decide) ?_
  refine step 27 b.r6 (by decide) ?_
  refine step 35 b.r7 (by decide) ?_
  refine step 37 b.r8 (by decide) ?_
  exact stop_segment (by decide)
theorem rule4_39 (b : Bank4 P H) : Segment P H 54 101 0 1650 (54-101) := by
  refine step 20 b.r0 (by decide) ?_
  refine step 22 b.r1 (by decide) ?_
  refine step 31 b.r2 (by decide) ?_
  refine step 93 b.r3 (by decide) ?_
  refine step 101 b.r4 (by decide) ?_
  exact stop_segment (by decide)
theorem rule4_64 (b : Bank4 P H) : Segment P H 56 37 45 2410 (56-37) := by
  refine step 22 b.r5 (by decide) ?_
  refine step 24 b.r6 (by decide) ?_
  refine step 28 b.r7 (by decide) ?_
  refine step 34 b.r8 (by decide) ?_
  refine step 37 b.r9 (by decide) ?_
  exact stop_segment (by decide)
theorem rule5_39 (b : Bank5 P H) : Segment P H 48 119 0 2430 (48-119) := by
  refine step 20 b.r0 (by decide) ?_
  refine step 46 b.r1 (by decide) ?_
  refine step 119 b.r2 (by decide) ?_
  exact stop_segment (by decide)
theorem rule5_53 (b : Bank5 P H) : Segment P H 52 47 0 1650 (52-47) := by
  refine step 20 b.r3 (by decide) ?_
  refine step 29 b.r4 (by decide) ?_
  refine step 47 b.r5 (by decide) ?_
  exact stop_segment (by decide)
theorem rule5_64 (b : Bank5 P H) : Segment P H 52 37 43 2192 (52-37) := by
  refine step 19 b.r6 (by decide) ?_
  refine step 20 b.r7 (by decide) ?_
  refine step 21 b.r8 (by decide) ?_
  refine step 23 b.r9 (by decide) ?_
  refine step 27 b.r10 (by decide) ?_
  refine step 32 b.r11 (by decide) ?_
  refine step 35 b.r12 (by decide) ?_
  refine step 36 b.r13 (by decide) ?_
  refine step 37 b.r14 (by decide) ?_
  exact stop_segment (by decide)
theorem rule5_72 (b : Bank5 P H) : Segment P H 52 33 60 2620 (52-33) := by
  refine step 20 b.r15 (by decide) ?_
  refine step 21 b.r8 (by decide) ?_
  refine step 23 b.r9 (by decide) ?_
  refine step 26 b.r16 (by decide) ?_
  refine step 29 b.r17 (by decide) ?_
  refine step 31 b.r18 (by decide) ?_
  refine step 32 b.r19 (by decide) ?_
  refine step 33 b.r12 (by decide) ?_
  exact stop_segment (by decide)
theorem rule6_39 (b : Bank6 P H) : Segment P H 43 141 0 1650 (43-141) := by
  refine step 14 b.r0 (by decide) ?_
  refine step 29 b.r1 (by decide) ?_
  refine step 100 b.r2 (by decide) ?_
  refine step 141 b.r3 (by decide) ?_
  exact stop_segment (by decide)
theorem rule6_64 (b : Bank6 P H) : Segment P H 47 25 0 965 (47-25) := by
  refine step 22 b.r4 (by decide) ?_
  refine step 23 b.r5 (by decide) ?_
  refine step 24 b.r6 (by decide) ?_
  refine step 25 b.r7 (by decide) ?_
  exact stop_segment (by decide)
theorem rule5_106 (b : Bank5 P H) : Segment P H 52 26 0 1002 (52-26) := by
  refine step 26 b.r20 (by decide) ?_
  exact stop_segment (by decide)
theorem rule5_85 (b : Bank5 P H) : Segment P H 52 32 60 2568 (52-32) := by
  refine step 20 b.r15 (by decide) ?_
  refine step 21 b.r8 (by decide) ?_
  refine step 23 b.r9 (by decide) ?_
  refine step 26 b.r16 (by decide) ?_
  refine step 29 b.r17 (by decide) ?_
  refine step 31 b.r18 (by decide) ?_
  refine step 32 b.r19 (by decide) ?_
  exact stop_segment (by decide)
#print axioms surface
#print axioms rule6_39
end Research6966.Half6990
