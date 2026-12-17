import ProximityPrize.SubmissionLower.AxisTicket92

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

private def tableRayZ6N60E1220T50 : List (ℕ×ℕ) := [(12,890),(14,878),(15,910),(16,878),(17,845),(18,811),(19,775),(20,738),(22,725),(24,643),(26,552),(28,480),(30,427),(31,371),(32,355),(33,340),(34,325),(35,311),(36,297),(37,282),(39,280),(41,248),(44,225),(48,179),(51,78)]

theorem solveRayZ6N60E1220T50 : Outer92 6 60 50 1220 0 := by
  intro x y v w le low high small ad rev
  have h0:y<81 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 81 0 0 472000 19000 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<58 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 58 80 80 473200 17700 77 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<53 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 53 57 57 473700 17300 64 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<52 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 52 52 52 473700 17300 60 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<52:=by omega
  have xs:x<52:=by omega
  have ticket (a d u:ℕ) (ca:a<52) (cd:d<52) (s:50≤a+d) (h:Admissible 6 60 a d u) :
      Panel92 tableRayZ6N60E1220T50 d u := by
    by_cases q0:d≤12
    · exact ⟨(12,890),by decide,q0,clip92 h 890 (deposit 38 0 51 12 14200 41200 30 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤14
    · exact ⟨(14,878),by decide,q1,clip92 h 878 (deposit 36 13 51 14 15800 37800 28 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤15
    · exact ⟨(15,910),by decide,q2,clip92 h 910 (deposit 35 15 51 15 454000 37000 6 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤16
    · exact ⟨(16,878),by decide,q3,clip92 h 878 (deposit 34 16 51 16 456300 34700 6 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤17
    · exact ⟨(17,845),by decide,q4,clip92 h 845 (deposit 33 17 51 17 458600 32400 7 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤18
    · exact ⟨(18,811),by decide,q5,clip92 h 811 (deposit 32 18 51 18 461000 30000 7 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤19
    · exact ⟨(19,775),by decide,q6,clip92 h 775 (deposit 31 19 51 19 463500 27500 8 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤20
    · exact ⟨(20,738),by decide,q7,clip92 h 738 (deposit 30 20 51 20 465800 25200 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤22
    · exact ⟨(22,725),by decide,q8,clip92 h 725 (deposit 28 21 51 22 468000 23000 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤24
    · exact ⟨(24,643),by decide,q9,clip92 h 643 (deposit 26 23 51 24 473200 17800 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤26
    · exact ⟨(26,552),by decide,q10,clip92 h 552 (deposit 24 25 51 26 476900 14100 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤28
    · exact ⟨(28,480),by decide,q11,clip92 h 480 (deposit 22 27 51 28 477600 13400 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤30
    · exact ⟨(30,427),by decide,q12,clip92 h 427 (deposit 20 29 51 30 477700 13300 24 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤31
    · exact ⟨(31,371),by decide,q13,clip92 h 371 (deposit 19 31 51 31 477500 13500 26 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤32
    · exact ⟨(32,355),by decide,q14,clip92 h 355 (deposit 18 32 51 32 477500 13500 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤33
    · exact ⟨(33,340),by decide,q15,clip92 h 340 (deposit 17 33 51 33 477300 13700 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤34
    · exact ⟨(34,325),by decide,q16,clip92 h 325 (deposit 16 34 51 34 477100 13900 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤35
    · exact ⟨(35,311),by decide,q17,clip92 h 311 (deposit 15 35 51 35 476900 14100 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤36
    · exact ⟨(36,297),by decide,q18,clip92 h 297 (deposit 14 36 51 36 476700 14300 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q19:d≤37
    · exact ⟨(37,282),by decide,q19,clip92 h 282 (deposit 13 37 51 37 476500 14500 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q20:d≤39
    · exact ⟨(39,280),by decide,q20,clip92 h 280 (deposit 11 38 51 39 476200 14800 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q21:d≤41
    · exact ⟨(41,248),by decide,q21,clip92 h 248 (deposit 9 40 51 41 475700 15300 39 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q22:d≤44
    · exact ⟨(44,225),by decide,q22,clip92 h 225 (deposit 6 42 51 44 475300 15700 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q23:d≤48
    · exact ⟨(48,179),by decide,q23,clip92 h 179 (deposit 2 45 51 48 474700 16300 48 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q24:d≤51
    · exact ⟨(51,78),by decide,q24,clip92 h 78 (deposit 0 49 51 51 474000 17000 55 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

private def tableRayZ6N61E701T68 : List (ℕ×ℕ) := [(22,578),(23,586),(24,548),(25,510),(26,475),(27,446),(28,420),(30,415),(32,375),(34,342),(36,311),(38,280),(40,246),(41,197),(42,178),(43,158),(44,137),(45,116),(46,93),(48,80),(50,29)]

theorem solveRayZ6N61E701T68 : Outer92 6 61 68 701 0 := by
  intro x y v w le low high small ad rev
  have h0:y<78 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 78 0 0 472300 18700 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<57 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 57 77 77 473200 17600 74 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<52 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 52 56 56 473600 17200 63 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<51 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 51 51 51 473800 17200 59 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<51:=by omega
  have xs:x<51:=by omega
  have ticket (a d u:ℕ) (ca:a<51) (cd:d<51) (s:68≤a+d) (h:Admissible 6 61 a d u) :
      Panel92 tableRayZ6N61E701T68 d u := by
    by_cases q0:d≤22
    · exact ⟨(22,578),by decide,q0,clip92 h 578 (deposit 46 18 50 22 17200 39400 40 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤23
    · exact ⟨(23,586),by decide,q1,clip92 h 586 (deposit 45 23 50 23 472800 18200 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤24
    · exact ⟨(24,548),by decide,q2,clip92 h 548 (deposit 44 24 50 24 475400 15600 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤25
    · exact ⟨(25,510),by decide,q3,clip92 h 510 (deposit 43 25 50 25 476600 14400 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤26
    · exact ⟨(26,475),by decide,q4,clip92 h 475 (deposit 42 26 50 26 477100 13900 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤27
    · exact ⟨(27,446),by decide,q5,clip92 h 446 (deposit 41 27 50 27 477300 13600 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤28
    · exact ⟨(28,420),by decide,q6,clip92 h 420 (deposit 40 28 50 28 477500 13500 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤30
    · exact ⟨(30,415),by decide,q7,clip92 h 415 (deposit 38 29 50 30 477300 13600 23 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤32
    · exact ⟨(32,375),by decide,q8,clip92 h 375 (deposit 36 31 50 32 477300 13700 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤34
    · exact ⟨(34,342),by decide,q9,clip92 h 342 (deposit 34 33 50 34 477000 14000 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤36
    · exact ⟨(36,311),by decide,q10,clip92 h 311 (deposit 32 35 50 36 476600 14400 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤38
    · exact ⟨(38,280),by decide,q11,clip92 h 280 (deposit 30 37 50 38 476100 14900 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤40
    · exact ⟨(40,246),by decide,q12,clip92 h 246 (deposit 28 39 50 40 475600 15400 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤41
    · exact ⟨(41,197),by decide,q13,clip92 h 197 (deposit 27 41 50 41 475100 15900 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤42
    · exact ⟨(42,178),by decide,q14,clip92 h 178 (deposit 26 42 50 42 475000 16000 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤43
    · exact ⟨(43,158),by decide,q15,clip92 h 158 (deposit 25 43 50 43 474600 16400 44 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤44
    · exact ⟨(44,137),by decide,q16,clip92 h 137 (deposit 24 44 50 44 474400 16600 46 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤45
    · exact ⟨(45,116),by decide,q17,clip92 h 116 (deposit 23 45 50 45 474400 16600 48 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤46
    · exact ⟨(46,93),by decide,q18,clip92 h 93 (deposit 22 46 50 46 474100 16900 50 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q19:d≤48
    · exact ⟨(48,80),by decide,q19,clip92 h 80 (deposit 20 47 50 48 474000 17000 52 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q20:d≤50
    · exact ⟨(50,29),by decide,q20,clip92 h 29 (deposit 18 49 50 50 473900 17100 57 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

private def tableRayZ5N58E700T70 : List (ℕ×ℕ) := [(24,588),(25,612),(26,592),(27,534),(28,489),(29,452),(30,421),(32,411),(34,365),(36,325),(38,285),(40,243),(41,184),(42,160),(43,135),(44,109),(45,82),(46,53),(48,34)]

theorem solveRayZ5N58E700T70 : Outer92 5 58 70 700 0 := by
  intro x y v w le low high small ad rev
  have h0:y<73 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 73 0 0 473800 17200 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<54 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 54 72 72 475100 15900 68 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<50 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 50 53 53 475400 15600 56 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<49 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 49 49 49 475500 15500 52 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<49:=by omega
  have xs:x<49:=by omega
  have ticket (a d u:ℕ) (ca:a<49) (cd:d<49) (s:70≤a+d) (h:Admissible 5 58 a d u) :
      Panel92 tableRayZ5N58E700T70 d u := by
    by_cases q0:d≤24
    · exact ⟨(24,588),by decide,q0,clip92 h 588 (deposit 46 22 48 24 15900 50500 38 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤25
    · exact ⟨(25,612),by decide,q1,clip92 h 612 (deposit 45 25 48 25 16100 40500 37 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤26
    · exact ⟨(26,592),by decide,q2,clip92 h 592 (deposit 44 26 48 26 479200 11800 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤27
    · exact ⟨(27,534),by decide,q3,clip92 h 534 (deposit 43 27 48 27 479200 11800 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤28
    · exact ⟨(28,489),by decide,q4,clip92 h 489 (deposit 42 28 48 28 479000 11900 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤29
    · exact ⟨(29,452),by decide,q5,clip92 h 452 (deposit 41 29 48 29 479000 12000 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤30
    · exact ⟨(30,421),by decide,q6,clip92 h 421 (deposit 40 30 48 30 478900 12100 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤32
    · exact ⟨(32,411),by decide,q7,clip92 h 411 (deposit 38 31 48 32 478800 12200 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤34
    · exact ⟨(34,365),by decide,q8,clip92 h 365 (deposit 36 33 48 34 478400 12600 25 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤36
    · exact ⟨(36,325),by decide,q9,clip92 h 325 (deposit 34 35 48 36 478000 13000 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤38
    · exact ⟨(38,285),by decide,q10,clip92 h 285 (deposit 32 37 48 38 477500 13500 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤40
    · exact ⟨(40,243),by decide,q11,clip92 h 243 (deposit 30 39 48 40 477200 13800 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤41
    · exact ⟨(41,184),by decide,q12,clip92 h 184 (deposit 29 41 48 41 476500 14300 37 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤42
    · exact ⟨(42,160),by decide,q13,clip92 h 160 (deposit 28 42 48 42 476500 14400 39 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤43
    · exact ⟨(43,135),by decide,q14,clip92 h 135 (deposit 27 43 48 43 476000 14700 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤44
    · exact ⟨(44,109),by decide,q15,clip92 h 109 (deposit 26 44 48 44 476000 15000 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤45
    · exact ⟨(45,82),by decide,q16,clip92 h 82 (deposit 25 45 48 45 475900 15100 45 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤46
    · exact ⟨(46,53),by decide,q17,clip92 h 53 (deposit 24 46 48 46 475700 15300 47 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤48
    · exact ⟨(48,34),by decide,q18,clip92 h 34 (deposit 22 47 48 48 475600 15400 50 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

private def tableRayZ5N58E1302T58 : List (ℕ×ℕ) := [(20,995),(21,935),(22,1007),(23,971),(24,799),(26,717),(30,617),(33,434),(34,335),(35,316),(36,296),(37,277),(38,256),(40,248),(43,216),(47,152),(48,0)]

theorem solveRayZ5N58E1302T58 : Outer92 5 58 58 1302 0 := by
  intro x y v w le low high small ad rev
  have h0:y<73 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 73 0 0 473800 17200 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<54 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 54 72 72 475100 15900 68 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<50 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 50 53 53 475400 15600 56 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<49 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 49 49 49 475500 15500 52 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<49:=by omega
  have xs:x<49:=by omega
  have ticket (a d u:ℕ) (ca:a<49) (cd:d<49) (s:58≤a+d) (h:Admissible 5 58 a d u) :
      Panel92 tableRayZ5N58E1302T58 d u := by
    by_cases q0:d≤20
    · exact ⟨(20,995),by decide,q0,clip92 h 995 (deposit 38 10 48 20 13600 43600 29 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤21
    · exact ⟨(21,935),by decide,q1,clip92 h 935 (deposit 37 21 48 21 14900 37900 27 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤22
    · exact ⟨(22,1007),by decide,q2,clip92 h 1007 (deposit 36 22 48 22 14900 38500 27 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤23
    · exact ⟨(23,971),by decide,q3,clip92 h 971 (deposit 35 23 48 23 479200 11800 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤24
    · exact ⟨(24,799),by decide,q4,clip92 h 799 (deposit 34 24 48 24 479300 11700 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤26
    · exact ⟨(26,717),by decide,q5,clip92 h 717 (deposit 32 25 48 26 479300 11700 12 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤30
    · exact ⟨(30,617),by decide,q6,clip92 h 617 (deposit 28 27 48 30 479200 11800 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤33
    · exact ⟨(33,434),by decide,q7,clip92 h 434 (deposit 25 31 48 33 478800 12200 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤34
    · exact ⟨(34,335),by decide,q8,clip92 h 335 (deposit 24 34 48 34 478300 12700 26 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤35
    · exact ⟨(35,316),by decide,q9,clip92 h 316 (deposit 23 35 48 35 478100 12900 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤36
    · exact ⟨(36,296),by decide,q10,clip92 h 296 (deposit 22 36 48 36 477900 13100 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤37
    · exact ⟨(37,277),by decide,q11,clip92 h 277 (deposit 21 37 48 37 477500 13500 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤38
    · exact ⟨(38,256),by decide,q12,clip92 h 256 (deposit 20 38 48 38 477400 13600 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤40
    · exact ⟨(40,248),by decide,q13,clip92 h 248 (deposit 18 39 48 40 477200 13800 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤43
    · exact ⟨(43,216),by decide,q14,clip92 h 216 (deposit 15 41 48 43 476900 14100 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤47
    · exact ⟨(47,152),by decide,q15,clip92 h 152 (deposit 11 44 48 47 476100 14600 44 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤48
    · exact ⟨(48,0),by decide,q16,clip92 h 0 (deposit 10 48 48 48 475500 15500 52 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

private def tableRayZ5N55E1440T57 : List (ℕ×ℕ) := [(19,1051),(21,1044),(22,1109),(23,980),(25,845),(29,695),(33,492),(34,349),(35,332),(36,316),(37,300),(39,296),(42,274),(46,228),(51,152)]

theorem solveRayZ5N55E1440T57 : Outer92 5 55 57 1440 0 := by
  intro x y v w le low high small ad rev
  have h0:y<81 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 81 0 0 472900 18100 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<58 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 58 80 80 474600 16400 74 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<53 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 53 57 57 475000 16000 60 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<52 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 52 52 52 475200 15800 56 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<52:=by omega
  have xs:x<52:=by omega
  have ticket (a d u:ℕ) (ca:a<52) (cd:d<52) (s:57≤a+d) (h:Admissible 5 55 a d u) :
      Panel92 tableRayZ5N55E1440T57 d u := by
    by_cases q0:d≤19
    · exact ⟨(19,1051),by decide,q0,clip92 h 1051 (deposit 38 6 51 19 13400 44300 29 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤21
    · exact ⟨(21,1044),by decide,q1,clip92 h 1044 (deposit 36 20 51 21 14500 38900 27 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤22
    · exact ⟨(22,1109),by decide,q2,clip92 h 1109 (deposit 35 22 51 22 14700 38700 26 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤23
    · exact ⟨(23,980),by decide,q3,clip92 h 980 (deposit 34 23 51 23 479200 11800 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤25
    · exact ⟨(25,845),by decide,q4,clip92 h 845 (deposit 32 24 51 25 479300 11700 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤29
    · exact ⟨(29,695),by decide,q5,clip92 h 695 (deposit 28 26 51 29 479300 11700 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤33
    · exact ⟨(33,492),by decide,q6,clip92 h 492 (deposit 24 30 51 33 479000 12000 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤34
    · exact ⟨(34,349),by decide,q7,clip92 h 349 (deposit 23 34 51 34 478400 12500 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤35
    · exact ⟨(35,332),by decide,q8,clip92 h 332 (deposit 22 35 51 35 478300 12700 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤36
    · exact ⟨(36,316),by decide,q9,clip92 h 316 (deposit 21 36 51 36 478100 12900 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤37
    · exact ⟨(37,300),by decide,q10,clip92 h 300 (deposit 20 37 51 37 477800 13200 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤39
    · exact ⟨(39,296),by decide,q11,clip92 h 296 (deposit 18 38 51 39 477600 13400 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤42
    · exact ⟨(42,274),by decide,q12,clip92 h 274 (deposit 15 40 51 42 477300 13700 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤46
    · exact ⟨(46,228),by decide,q13,clip92 h 228 (deposit 11 43 51 46 476600 14400 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤51
    · exact ⟨(51,152),by decide,q14,clip92 h 152 (deposit 6 47 51 51 475900 15100 48 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

private def tableRayZ6N79E626T59 : List (ℕ×ℕ) := [(22,576),(23,545),(24,510),(25,471),(26,433),(27,398),(28,364),(29,331),(30,296),(31,260),(32,222),(33,182),(34,141),(35,96),(36,49),(37,0)]

theorem solveRayZ6N79E626T59 : Outer92 6 79 59 626 0 := by
  intro x y v w le low high small ad rev
  have h0:y<52 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 52 0 0 475000 16000 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<40 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 40 51 51 474600 16000 49 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<38 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 38 39 39 474600 16100 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<38:=by omega
  have xs:x<38:=by omega
  have ticket (a d u:ℕ) (ca:a<38) (cd:d<38) (s:59≤a+d) (h:Admissible 6 79 a d u) :
      Panel92 tableRayZ6N79E626T59 d u := by
    by_cases q0:d≤22
    · exact ⟨(22,576),by decide,q0,clip92 h 576 (deposit 37 22 37 22 464800 26200 10 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤23
    · exact ⟨(23,545),by decide,q1,clip92 h 545 (deposit 36 23 37 23 468300 22700 11 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤24
    · exact ⟨(24,510),by decide,q2,clip92 h 510 (deposit 35 24 37 24 472400 18600 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤25
    · exact ⟨(25,471),by decide,q3,clip92 h 471 (deposit 34 25 37 25 475600 15400 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤26
    · exact ⟨(26,433),by decide,q4,clip92 h 433 (deposit 33 26 37 26 476200 14700 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤27
    · exact ⟨(27,398),by decide,q5,clip92 h 398 (deposit 32 27 37 27 476400 14600 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤28
    · exact ⟨(28,364),by decide,q6,clip92 h 364 (deposit 31 28 37 28 476200 14700 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤29
    · exact ⟨(29,331),by decide,q7,clip92 h 331 (deposit 30 29 37 29 475800 15100 21 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤30
    · exact ⟨(30,296),by decide,q8,clip92 h 296 (deposit 29 30 37 30 475500 15300 23 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤31
    · exact ⟨(31,260),by decide,q9,clip92 h 260 (deposit 28 31 37 31 475400 15600 25 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤32
    · exact ⟨(32,222),by decide,q10,clip92 h 222 (deposit 27 32 37 32 475200 15800 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤33
    · exact ⟨(33,182),by decide,q11,clip92 h 182 (deposit 26 33 37 33 475000 16000 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤34
    · exact ⟨(34,141),by decide,q12,clip92 h 141 (deposit 25 34 37 34 474600 16100 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤35
    · exact ⟨(35,96),by decide,q13,clip92 h 96 (deposit 24 35 37 35 474400 16400 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤36
    · exact ⟨(36,49),by decide,q14,clip92 h 49 (deposit 23 36 37 36 474300 16500 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤37
    · exact ⟨(37,0),by decide,q15,clip92 h 0 (deposit 22 37 37 37 474400 16600 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

private def tableRayZ2N38E1206T67 : List (ℕ×ℕ) := [(26,980),(27,978),(28,778),(30,686),(34,577),(38,403),(39,253),(40,229),(41,204),(43,193),(45,142),(48,101)]

theorem solveRayZ2N38E1206T67 : Outer92 2 38 67 1206 0 := by
  intro x y v w le low high small ad rev
  have h0:y<84 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 84 0 0 475100 15900 0 true bank2868 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<58 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 58 83 83 477200 13800 60 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<52 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 52 57 57 477900 13100 41 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<50 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 50 51 51 478200 12800 35 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h4:y<49 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 49 49 49 478200 12700 33 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<49:=by omega
  have xs:x<49:=by omega
  have ticket (a d u:ℕ) (ca:a<49) (cd:d<49) (s:67≤a+d) (h:Admissible 2 38 a d u) :
      Panel92 tableRayZ2N38E1206T67 d u := by
    by_cases q0:d≤26
    · exact ⟨(26,980),by decide,q0,clip92 h 980 (deposit 41 19 48 26 12200 47400 24 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤27
    · exact ⟨(27,978),by decide,q1,clip92 h 978 (deposit 40 27 48 27 481400 9600 5 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤28
    · exact ⟨(28,778),by decide,q2,clip92 h 778 (deposit 39 28 48 28 481200 9800 6 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤30
    · exact ⟨(30,686),by decide,q3,clip92 h 686 (deposit 37 29 48 30 481100 9900 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤34
    · exact ⟨(34,577),by decide,q4,clip92 h 577 (deposit 33 31 48 34 480900 10100 12 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤38
    · exact ⟨(38,403),by decide,q5,clip92 h 403 (deposit 29 35 48 38 480200 10800 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤39
    · exact ⟨(39,253),by decide,q6,clip92 h 253 (deposit 28 39 48 39 479500 11500 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤40
    · exact ⟨(40,229),by decide,q7,clip92 h 229 (deposit 27 40 48 40 479500 11500 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤41
    · exact ⟨(41,204),by decide,q8,clip92 h 204 (deposit 26 41 48 41 479400 11600 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤43
    · exact ⟨(43,193),by decide,q9,clip92 h 193 (deposit 24 42 48 43 478800 11800 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤45
    · exact ⟨(45,142),by decide,q10,clip92 h 142 (deposit 22 44 48 45 479000 12000 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤48
    · exact ⟨(48,101),by decide,q11,clip92 h 101 (deposit 19 46 48 48 478500 12500 29 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

private def tableRayZ5N72E1171T57 : List (ℕ×ℕ) := [(21,933),(22,973),(23,946),(24,773),(26,688),(29,558),(31,397),(33,322),(34,226),(35,184),(36,139),(38,107),(39,0)]

theorem solveRayZ5N72E1171T57 : Outer92 5 72 57 1171 0 := by
  intro x y v w le low high small ad rev
  have h0:y<54 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 54 0 0 475800 15200 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<42 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 42 53 53 476600 14400 49 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<40 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 40 41 41 476700 14300 40 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<40:=by omega
  have xs:x<40:=by omega
  have ticket (a d u:ℕ) (ca:a<40) (cd:d<40) (s:57≤a+d) (h:Admissible 5 72 a d u) :
      Panel92 tableRayZ5N72E1171T57 d u := by
    by_cases q0:d≤21
    · exact ⟨(21,933),by decide,q0,clip92 h 933 (deposit 36 18 39 21 14500 47100 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤22
    · exact ⟨(22,973),by decide,q1,clip92 h 973 (deposit 35 22 39 22 14900 41200 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤23
    · exact ⟨(23,946),by decide,q2,clip92 h 946 (deposit 34 23 39 23 478600 11800 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤24
    · exact ⟨(24,773),by decide,q3,clip92 h 773 (deposit 33 24 39 24 479200 11800 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤26
    · exact ⟨(26,688),by decide,q4,clip92 h 688 (deposit 31 25 39 26 479200 11800 12 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤29
    · exact ⟨(29,558),by decide,q5,clip92 h 558 (deposit 28 27 39 29 479100 11900 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤31
    · exact ⟨(31,397),by decide,q6,clip92 h 397 (deposit 26 30 39 31 478600 12300 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤33
    · exact ⟨(33,322),by decide,q7,clip92 h 322 (deposit 24 32 39 33 478100 12700 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤34
    · exact ⟨(34,226),by decide,q8,clip92 h 226 (deposit 23 34 39 34 477300 13300 27 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤35
    · exact ⟨(35,184),by decide,q9,clip92 h 184 (deposit 22 35 39 35 477300 13500 29 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤36
    · exact ⟨(36,139),by decide,q10,clip92 h 139 (deposit 21 36 39 36 477300 13700 31 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤38
    · exact ⟨(38,107),by decide,q11,clip92 h 107 (deposit 19 37 39 38 477100 13900 34 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤39
    · exact ⟨(39,0),by decide,q12,clip92 h 0 (deposit 18 39 39 39 476500 14300 39 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

private def tableRayZ6N63E245T85 : List (ℕ×ℕ) := [(37,240),(38,220),(39,200),(40,179),(41,158),(42,135),(43,111),(44,86),(45,60),(46,32),(47,3),(48,0)]

theorem solveRayZ6N63E245T85 : Outer92 6 63 85 245 0 := by
  intro x y v w le low high small ad rev
  have h0:y<73 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 73 0 0 472700 18300 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<54 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 54 72 72 473800 17200 70 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<50 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 50 53 53 473800 17100 59 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<49 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 49 49 49 473600 17000 56 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<49:=by omega
  have xs:x<49:=by omega
  have ticket (a d u:ℕ) (ca:a<49) (cd:d<49) (s:85≤a+d) (h:Admissible 6 63 a d u) :
      Panel92 tableRayZ6N63E245T85 d u := by
    by_cases q0:d≤37
    · exact ⟨(37,240),by decide,q0,clip92 h 240 (deposit 48 37 48 37 475500 15500 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤38
    · exact ⟨(38,220),by decide,q1,clip92 h 220 (deposit 47 38 48 38 475200 15800 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤39
    · exact ⟨(39,200),by decide,q2,clip92 h 200 (deposit 46 39 48 39 475100 15900 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤40
    · exact ⟨(40,179),by decide,q3,clip92 h 179 (deposit 45 40 48 40 474500 16100 40 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤41
    · exact ⟨(41,158),by decide,q4,clip92 h 158 (deposit 44 41 48 41 474700 16300 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤42
    · exact ⟨(42,135),by decide,q5,clip92 h 135 (deposit 43 42 48 42 474300 16500 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤43
    · exact ⟨(43,111),by decide,q6,clip92 h 111 (deposit 42 43 48 43 474200 16800 45 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤44
    · exact ⟨(44,86),by decide,q7,clip92 h 86 (deposit 41 44 48 44 474200 16800 48 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤45
    · exact ⟨(45,60),by decide,q8,clip92 h 60 (deposit 40 45 48 45 473800 17000 50 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤46
    · exact ⟨(46,32),by decide,q9,clip92 h 32 (deposit 39 46 48 46 473800 17200 52 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤47
    · exact ⟨(47,3),by decide,q10,clip92 h 3 (deposit 38 47 48 47 473800 17200 54 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤48
    · exact ⟨(48,0),by decide,q11,clip92 h 0 (deposit 37 48 48 48 473600 17400 54 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

theorem solveRayZ5N76E0T75 : Outer92 5 76 75 0 0 := by
  intro x y v w le low high small ad rev
  have h0:y<50 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 50 0 0 476200 14800 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<40 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 40 49 49 476900 14100 45 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<38 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 38 39 39 477000 14000 38 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  omega

end Research6966.AxisWitness89.Ray90
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

theorem solveRayZ5N138E0T55 : Outer92 5 138 55 0 0 := by
  intro x y v w le low high small ad rev
  have h0:y<32 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 32 0 0 478300 12700 0 true bank2868 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<28 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 28 31 31 478200 12800 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  omega

end Research6966.AxisWitness89.Ray90
end
