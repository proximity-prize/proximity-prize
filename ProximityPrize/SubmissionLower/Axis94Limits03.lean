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

private def tableRayZ6N63E509T73 : List (ℕ×ℕ) := [(26,469),(27,437),(28,412),(29,389),(30,369),(31,351),(32,333),(33,317),(34,300),(35,282),(36,264),(37,246),(38,227),(39,207),(40,186),(41,165),(42,142),(43,118),(44,94),(45,68),(46,40),(48,23)]

theorem solveRayZ6N63E509T73 : Outer92 6 63 73 509 0 := by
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
  have ticket (a d u:ℕ) (ca:a<49) (cd:d<49) (s:73≤a+d) (h:Admissible 6 63 a d u) :
      Panel92 tableRayZ6N63E509T73 d u := by
    by_cases q0:d≤26
    · exact ⟨(26,469),by decide,q0,clip92 h 469 (deposit 47 25 48 26 17800 103400 47 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤27
    · exact ⟨(27,437),by decide,q1,clip92 h 437 (deposit 46 27 48 27 477200 13800 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤28
    · exact ⟨(28,412),by decide,q2,clip92 h 412 (deposit 45 28 48 28 477200 13700 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤29
    · exact ⟨(29,389),by decide,q3,clip92 h 389 (deposit 44 29 48 29 477200 13800 23 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤30
    · exact ⟨(30,369),by decide,q4,clip92 h 369 (deposit 43 30 48 30 477200 13800 24 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤31
    · exact ⟨(31,351),by decide,q5,clip92 h 351 (deposit 42 31 48 31 477100 13900 26 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤32
    · exact ⟨(32,333),by decide,q6,clip92 h 333 (deposit 41 32 48 32 476900 14100 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤33
    · exact ⟨(33,317),by decide,q7,clip92 h 317 (deposit 40 33 48 33 476800 14200 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤34
    · exact ⟨(34,300),by decide,q8,clip92 h 300 (deposit 39 34 48 34 476500 14500 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤35
    · exact ⟨(35,282),by decide,q9,clip92 h 282 (deposit 38 35 48 35 476200 14800 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤36
    · exact ⟨(36,264),by decide,q10,clip92 h 264 (deposit 37 36 48 36 476000 15000 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤37
    · exact ⟨(37,246),by decide,q11,clip92 h 246 (deposit 36 37 48 37 475800 15200 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤38
    · exact ⟨(38,227),by decide,q12,clip92 h 227 (deposit 35 38 48 38 475500 15500 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤39
    · exact ⟨(39,207),by decide,q13,clip92 h 207 (deposit 34 39 48 39 475300 15700 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤40
    · exact ⟨(40,186),by decide,q14,clip92 h 186 (deposit 33 40 48 40 475100 15900 40 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤41
    · exact ⟨(41,165),by decide,q15,clip92 h 165 (deposit 32 41 48 41 474900 16100 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤42
    · exact ⟨(42,142),by decide,q16,clip92 h 142 (deposit 31 42 48 42 474600 16400 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤43
    · exact ⟨(43,118),by decide,q17,clip92 h 118 (deposit 30 43 48 43 474500 16500 45 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤44
    · exact ⟨(44,94),by decide,q18,clip92 h 94 (deposit 29 44 48 44 474200 16800 47 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q19:d≤45
    · exact ⟨(45,68),by decide,q19,clip92 h 68 (deposit 28 45 48 45 474000 16900 49 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q20:d≤46
    · exact ⟨(46,40),by decide,q20,clip92 h 40 (deposit 27 46 48 46 473900 17100 51 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q21:d≤48
    · exact ⟨(48,23),by decide,q21,clip92 h 23 (deposit 25 47 48 48 473800 17100 54 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ6N79E968T50 : List (ℕ×ℕ) := [(15,806),(16,772),(17,747),(18,720),(19,692),(20,662),(21,631),(22,598),(23,562),(24,523),(25,481),(26,441),(27,405),(28,371),(29,338),(30,304),(31,268),(32,230),(33,191),(34,150),(36,122),(37,8)]

theorem solveRayZ6N79E968T50 : Outer92 6 79 50 968 0 := by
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
  have ticket (a d u:ℕ) (ca:a<38) (cd:d<38) (s:50≤a+d) (h:Admissible 6 79 a d u) :
      Panel92 tableRayZ6N79E968T50 d u := by
    by_cases q0:d≤15
    · exact ⟨(15,806),by decide,q0,clip92 h 806 (deposit 35 13 37 15 16500 48900 24 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤16
    · exact ⟨(16,772),by decide,q1,clip92 h 772 (deposit 34 16 37 16 446300 44700 5 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤17
    · exact ⟨(17,747),by decide,q2,clip92 h 747 (deposit 33 17 37 17 449400 41500 6 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤18
    · exact ⟨(18,720),by decide,q3,clip92 h 720 (deposit 32 18 37 18 452900 38100 6 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤19
    · exact ⟨(19,692),by decide,q4,clip92 h 692 (deposit 31 19 37 19 456300 34700 7 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤20
    · exact ⟨(20,662),by decide,q5,clip92 h 662 (deposit 30 20 37 20 459700 31300 8 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤21
    · exact ⟨(21,631),by decide,q6,clip92 h 631 (deposit 29 21 37 21 462900 28100 9 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤22
    · exact ⟨(22,598),by decide,q7,clip92 h 598 (deposit 28 22 37 22 466500 24400 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤23
    · exact ⟨(23,562),by decide,q8,clip92 h 562 (deposit 27 23 37 23 470100 20900 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤24
    · exact ⟨(24,523),by decide,q9,clip92 h 523 (deposit 26 24 37 24 473400 17600 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤25
    · exact ⟨(25,481),by decide,q10,clip92 h 481 (deposit 25 25 37 25 476000 15000 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤26
    · exact ⟨(26,441),by decide,q11,clip92 h 441 (deposit 24 26 37 26 476500 14500 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤27
    · exact ⟨(27,405),by decide,q12,clip92 h 405 (deposit 23 27 37 27 476600 14300 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤28
    · exact ⟨(28,371),by decide,q13,clip92 h 371 (deposit 22 28 37 28 476500 14400 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤29
    · exact ⟨(29,338),by decide,q14,clip92 h 338 (deposit 21 29 37 29 476200 14700 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤30
    · exact ⟨(30,304),by decide,q15,clip92 h 304 (deposit 20 30 37 30 476000 15000 23 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤31
    · exact ⟨(31,268),by decide,q16,clip92 h 268 (deposit 19 31 37 31 475700 15300 25 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤32
    · exact ⟨(32,230),by decide,q17,clip92 h 230 (deposit 18 32 37 32 475200 15600 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤33
    · exact ⟨(33,191),by decide,q18,clip92 h 191 (deposit 17 33 37 33 475200 15800 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q19:d≤34
    · exact ⟨(34,150),by decide,q19,clip92 h 150 (deposit 16 34 37 34 474800 16000 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q20:d≤36
    · exact ⟨(36,122),by decide,q20,clip92 h 122 (deposit 14 35 37 36 474700 16100 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q21:d≤37
    · exact ⟨(37,8),by decide,q21,clip92 h 8 (deposit 13 37 37 37 474400 16400 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ6N63E769T64 : List (ℕ×ℕ) := [(20,603),(21,604),(22,623),(23,587),(24,548),(25,508),(26,473),(28,461),(30,411),(32,370),(34,335),(36,300),(38,263),(39,212),(40,191),(41,170),(42,147),(43,124),(45,111),(48,69)]

theorem solveRayZ6N63E769T64 : Outer92 6 63 64 769 0 := by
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
  have ticket (a d u:ℕ) (ca:a<49) (cd:d<49) (s:64≤a+d) (h:Admissible 6 63 a d u) :
      Panel92 tableRayZ6N63E769T64 d u := by
    by_cases q0:d≤20
    · exact ⟨(20,603),by decide,q0,clip92 h 603 (deposit 44 16 48 20 17000 40000 37 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤21
    · exact ⟨(21,604),by decide,q1,clip92 h 604 (deposit 43 21 48 21 18000 36600 35 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤22
    · exact ⟨(22,623),by decide,q2,clip92 h 623 (deposit 42 22 48 22 470100 20900 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤23
    · exact ⟨(23,587),by decide,q3,clip92 h 587 (deposit 41 23 48 23 472700 18300 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤24
    · exact ⟨(24,548),by decide,q4,clip92 h 548 (deposit 40 24 48 24 475200 15800 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤25
    · exact ⟨(25,508),by decide,q5,clip92 h 508 (deposit 39 25 48 25 476600 14400 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤26
    · exact ⟨(26,473),by decide,q6,clip92 h 473 (deposit 38 26 48 26 477000 13900 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤28
    · exact ⟨(28,461),by decide,q7,clip92 h 461 (deposit 36 27 48 28 477300 13700 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤30
    · exact ⟨(30,411),by decide,q8,clip92 h 411 (deposit 34 29 48 30 477200 13700 23 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤32
    · exact ⟨(32,370),by decide,q9,clip92 h 370 (deposit 32 31 48 32 477200 13800 26 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤34
    · exact ⟨(34,335),by decide,q10,clip92 h 335 (deposit 30 33 48 34 476800 14100 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤36
    · exact ⟨(36,300),by decide,q11,clip92 h 300 (deposit 28 35 48 36 476400 14600 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤38
    · exact ⟨(38,263),by decide,q12,clip92 h 263 (deposit 26 37 48 38 475900 15100 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤39
    · exact ⟨(39,212),by decide,q13,clip92 h 212 (deposit 25 39 48 39 475300 15700 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤40
    · exact ⟨(40,191),by decide,q14,clip92 h 191 (deposit 24 40 48 40 475100 15900 39 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤41
    · exact ⟨(41,170),by decide,q15,clip92 h 170 (deposit 23 41 48 41 474900 16100 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤42
    · exact ⟨(42,147),by decide,q16,clip92 h 147 (deposit 22 42 48 42 474800 16200 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤43
    · exact ⟨(43,124),by decide,q17,clip92 h 124 (deposit 21 43 48 43 474300 16500 45 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤45
    · exact ⟨(45,111),by decide,q18,clip92 h 111 (deposit 19 44 48 45 473800 16600 47 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q19:d≤48
    · exact ⟨(48,69),by decide,q19,clip92 h 69 (deposit 16 46 48 48 473700 16900 52 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ6N63E429T77 : List (ℕ×ℕ) := [(29,387),(30,367),(31,349),(32,332),(33,315),(34,298),(35,281),(36,263),(37,244),(38,225),(39,205),(40,184),(41,162),(42,140),(43,116),(44,91),(45,65),(46,38),(48,20)]

theorem solveRayZ6N63E429T77 : Outer92 6 63 77 429 0 := by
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
  have ticket (a d u:ℕ) (ca:a<49) (cd:d<49) (s:77≤a+d) (h:Admissible 6 63 a d u) :
      Panel92 tableRayZ6N63E429T77 d u := by
    by_cases q0:d≤29
    · exact ⟨(29,387),by decide,q0,clip92 h 387 (deposit 48 29 48 29 477200 13800 23 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤30
    · exact ⟨(30,367),by decide,q1,clip92 h 367 (deposit 47 30 48 30 477000 13900 24 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤31
    · exact ⟨(31,349),by decide,q2,clip92 h 349 (deposit 46 31 48 31 477000 14000 26 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤32
    · exact ⟨(32,332),by decide,q3,clip92 h 332 (deposit 45 32 48 32 476900 14100 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤33
    · exact ⟨(33,315),by decide,q4,clip92 h 315 (deposit 44 33 48 33 476700 14300 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤34
    · exact ⟨(34,298),by decide,q5,clip92 h 298 (deposit 43 34 48 34 476400 14600 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤35
    · exact ⟨(35,281),by decide,q6,clip92 h 281 (deposit 42 35 48 35 476200 14800 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤36
    · exact ⟨(36,263),by decide,q7,clip92 h 263 (deposit 41 36 48 36 475900 15100 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤37
    · exact ⟨(37,244),by decide,q8,clip92 h 244 (deposit 40 37 48 37 475500 15300 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤38
    · exact ⟨(38,225),by decide,q9,clip92 h 225 (deposit 39 38 48 38 475400 15600 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤39
    · exact ⟨(39,205),by decide,q10,clip92 h 205 (deposit 38 39 48 39 475100 15900 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤40
    · exact ⟨(40,184),by decide,q11,clip92 h 184 (deposit 37 40 48 40 474900 16100 40 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤41
    · exact ⟨(41,162),by decide,q12,clip92 h 162 (deposit 36 41 48 41 474700 16300 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤42
    · exact ⟨(42,140),by decide,q13,clip92 h 140 (deposit 35 42 48 42 474500 16500 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤43
    · exact ⟨(43,116),by decide,q14,clip92 h 116 (deposit 34 43 48 43 473700 16700 45 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤44
    · exact ⟨(44,91),by decide,q15,clip92 h 91 (deposit 33 44 48 44 474200 16800 47 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤45
    · exact ⟨(45,65),by decide,q16,clip92 h 65 (deposit 32 45 48 45 474000 17000 49 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤46
    · exact ⟨(46,38),by decide,q17,clip92 h 38 (deposit 31 46 48 46 473900 17100 51 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤48
    · exact ⟨(48,20),by decide,q18,clip92 h 20 (deposit 29 47 48 48 473800 17200 54 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N60E1482T56 : List (ℕ×ℕ) := [(20,1136),(21,1065),(22,1157),(23,972),(25,836),(29,684),(32,459),(33,347),(34,326),(35,304),(36,282),(38,273),(41,238),(45,170),(46,6)]

theorem solveRayZ5N60E1482T56 : Outer92 5 60 56 1482 0 := by
  intro x y v w le low high small ad rev
  have h0:y<69 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 69 0 0 474100 16900 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<51 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 51 68 68 475400 15600 64 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<48 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 48 50 50 475600 15400 52 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<47 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 47 47 47 475800 15200 50 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<47:=by omega
  have xs:x<47:=by omega
  have ticket (a d u:ℕ) (ca:a<47) (cd:d<47) (s:56≤a+d) (h:Admissible 5 60 a d u) :
      Panel92 tableRayZ5N60E1482T56 d u := by
    by_cases q0:d≤20
    · exact ⟨(20,1136),by decide,q0,clip92 h 1136 (deposit 36 10 46 20 13400 47200 26 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤21
    · exact ⟨(21,1065),by decide,q1,clip92 h 1065 (deposit 35 21 46 21 14600 39400 25 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤22
    · exact ⟨(22,1157),by decide,q2,clip92 h 1157 (deposit 34 22 46 22 14700 39500 24 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤23
    · exact ⟨(23,972),by decide,q3,clip92 h 972 (deposit 33 23 46 23 479200 11800 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤25
    · exact ⟨(25,836),by decide,q4,clip92 h 836 (deposit 31 24 46 25 479200 11800 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤29
    · exact ⟨(29,684),by decide,q5,clip92 h 684 (deposit 27 26 46 29 479200 11700 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤32
    · exact ⟨(32,459),by decide,q6,clip92 h 459 (deposit 24 30 46 32 479000 12000 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤33
    · exact ⟨(33,347),by decide,q7,clip92 h 347 (deposit 23 33 46 33 478500 12500 25 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤34
    · exact ⟨(34,326),by decide,q8,clip92 h 326 (deposit 22 34 46 34 478200 12800 26 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤35
    · exact ⟨(35,304),by decide,q9,clip92 h 304 (deposit 21 35 46 35 478000 13000 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤36
    · exact ⟨(36,282),by decide,q10,clip92 h 282 (deposit 20 36 46 36 477800 13200 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤38
    · exact ⟨(38,273),by decide,q11,clip92 h 273 (deposit 18 37 46 38 477500 13500 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤41
    · exact ⟨(41,238),by decide,q12,clip92 h 238 (deposit 15 39 46 41 477200 13800 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤45
    · exact ⟨(45,170),by decide,q13,clip92 h 170 (deposit 11 42 46 45 476600 14400 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤46
    · exact ⟨(46,6),by decide,q14,clip92 h 6 (deposit 10 46 46 46 475800 15200 49 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N59E907T65 : List (ℕ×ℕ) := [(23,738),(24,737),(25,674),(26,595),(28,560),(30,472),(33,427),(36,357),(38,278),(39,220),(40,196),(41,171),(42,145),(44,131),(47,84)]

theorem solveRayZ5N59E907T65 : Outer92 5 59 65 907 0 := by
  intro x y v w le low high small ad rev
  have h0:y<71 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 71 0 0 474000 17000 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<53 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 53 70 70 475200 15800 66 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<49 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 49 52 52 475500 15500 54 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<48 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 48 48 48 475600 15400 51 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<48:=by omega
  have xs:x<48:=by omega
  have ticket (a d u:ℕ) (ca:a<48) (cd:d<48) (s:65≤a+d) (h:Admissible 5 59 a d u) :
      Panel92 tableRayZ5N59E907T65 d u := by
    by_cases q0:d≤23
    · exact ⟨(23,738),by decide,q0,clip92 h 738 (deposit 42 18 47 23 15100 41500 33 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤24
    · exact ⟨(24,737),by decide,q1,clip92 h 737 (deposit 41 24 47 24 15700 38100 32 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤25
    · exact ⟨(25,674),by decide,q2,clip92 h 674 (deposit 40 25 47 25 479300 11700 12 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤26
    · exact ⟨(26,595),by decide,q3,clip92 h 595 (deposit 39 26 47 26 479200 11800 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤28
    · exact ⟨(28,560),by decide,q4,clip92 h 560 (deposit 37 27 47 28 479200 11800 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤30
    · exact ⟨(30,472),by decide,q5,clip92 h 472 (deposit 35 29 47 30 479000 12000 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤33
    · exact ⟨(33,427),by decide,q6,clip92 h 427 (deposit 32 31 47 33 478800 12200 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤36
    · exact ⟨(36,357),by decide,q7,clip92 h 357 (deposit 29 34 47 36 478200 12800 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤38
    · exact ⟨(38,278),by decide,q8,clip92 h 278 (deposit 27 37 47 38 477500 13500 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤39
    · exact ⟨(39,220),by decide,q9,clip92 h 220 (deposit 26 39 47 39 477200 13800 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤40
    · exact ⟨(40,196),by decide,q10,clip92 h 196 (deposit 25 40 47 40 476900 14100 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤41
    · exact ⟨(41,171),by decide,q11,clip92 h 171 (deposit 24 41 47 41 476500 14300 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤42
    · exact ⟨(42,145),by decide,q12,clip92 h 145 (deposit 23 42 47 42 476400 14600 39 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤44
    · exact ⟨(44,131),by decide,q13,clip92 h 131 (deposit 21 43 47 44 476300 14700 42 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤47
    · exact ⟨(47,84),by decide,q14,clip92 h 84 (deposit 18 45 47 47 475900 15100 47 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N65E1406T56 : List (ℕ×ℕ) := [(20,1029),(21,1022),(22,1114),(23,962),(25,826),(28,645),(31,479),(33,364),(34,293),(35,264),(37,249),(40,198),(42,75)]

theorem solveRayZ5N65E1406T56 : Outer92 5 65 56 1406 0 := by
  intro x y v w le low high small ad rev
  have h0:y<61 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 61 0 0 475100 15900 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<47 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 47 60 60 475900 15100 56 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<44 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 44 46 46 476100 14900 47 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<43 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 43 43 43 476300 14700 45 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<43:=by omega
  have xs:x<43:=by omega
  have ticket (a d u:ℕ) (ca:a<43) (cd:d<43) (s:56≤a+d) (h:Admissible 5 65 a d u) :
      Panel92 tableRayZ5N65E1406T56 d u := by
    by_cases q0:d≤20
    · exact ⟨(20,1029),by decide,q0,clip92 h 1029 (deposit 36 14 42 20 13800 44500 25 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤21
    · exact ⟨(21,1022),by decide,q1,clip92 h 1022 (deposit 35 21 42 21 14700 40500 24 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤22
    · exact ⟨(22,1114),by decide,q2,clip92 h 1114 (deposit 34 22 42 22 14700 40300 23 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤23
    · exact ⟨(23,962),by decide,q3,clip92 h 962 (deposit 33 23 42 23 479200 11800 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤25
    · exact ⟨(25,826),by decide,q4,clip92 h 826 (deposit 31 24 42 25 479200 11800 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤28
    · exact ⟨(28,645),by decide,q5,clip92 h 645 (deposit 28 26 42 28 479200 11800 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤31
    · exact ⟨(31,479),by decide,q6,clip92 h 479 (deposit 25 29 42 31 479000 12000 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤33
    · exact ⟨(33,364),by decide,q7,clip92 h 364 (deposit 23 32 42 33 478300 12500 24 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤34
    · exact ⟨(34,293),by decide,q8,clip92 h 293 (deposit 22 34 42 34 478000 13000 26 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤35
    · exact ⟨(35,264),by decide,q9,clip92 h 264 (deposit 21 35 42 35 477800 13200 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤37
    · exact ⟨(37,249),by decide,q10,clip92 h 249 (deposit 19 36 42 37 477400 13600 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤40
    · exact ⟨(40,198),by decide,q11,clip92 h 198 (deposit 16 38 42 40 477100 13900 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤42
    · exact ⟨(42,75),by decide,q12,clip92 h 75 (deposit 14 41 42 42 476500 14500 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N67E1375T56 : List (ℕ×ℕ) := [(21,1108),(22,1100),(23,958),(25,822),(28,641),(31,473),(33,354),(34,276),(35,244),(37,226),(40,168),(41,13)]

theorem solveRayZ5N67E1375T56 : Outer92 5 67 56 1375 0 := by
  intro x y v w le low high small ad rev
  have h0:y<59 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 59 0 0 475200 15800 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<45 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 45 58 58 476200 14800 54 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<43 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 43 44 44 476000 14700 44 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<42 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 42 42 42 476600 14400 43 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<42:=by omega
  have xs:x<42:=by omega
  have ticket (a d u:ℕ) (ca:a<42) (cd:d<42) (s:56≤a+d) (h:Admissible 5 67 a d u) :
      Panel92 tableRayZ5N67E1375T56 d u := by
    by_cases q0:d≤21
    · exact ⟨(21,1108),by decide,q0,clip92 h 1108 (deposit 35 15 41 21 13800 45900 24 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤22
    · exact ⟨(22,1100),by decide,q1,clip92 h 1100 (deposit 34 22 41 22 14700 41100 23 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤23
    · exact ⟨(23,958),by decide,q2,clip92 h 958 (deposit 33 23 41 23 479200 11800 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤25
    · exact ⟨(25,822),by decide,q3,clip92 h 822 (deposit 31 24 41 25 479200 11800 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤28
    · exact ⟨(28,641),by decide,q4,clip92 h 641 (deposit 28 26 41 28 479200 11800 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤31
    · exact ⟨(31,473),by decide,q5,clip92 h 473 (deposit 25 29 41 31 479000 12000 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤33
    · exact ⟨(33,354),by decide,q6,clip92 h 354 (deposit 23 32 41 33 478400 12600 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤34
    · exact ⟨(34,276),by decide,q7,clip92 h 276 (deposit 22 34 41 34 477900 13100 26 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤35
    · exact ⟨(35,244),by decide,q8,clip92 h 244 (deposit 21 35 41 35 477600 13400 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤37
    · exact ⟨(37,226),by decide,q9,clip92 h 226 (deposit 19 36 41 37 477400 13600 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤40
    · exact ⟨(40,168),by decide,q10,clip92 h 168 (deposit 16 38 41 40 476800 13900 35 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤41
    · exact ⟨(41,13),by decide,q11,clip92 h 13 (deposit 15 41 41 41 476100 14500 42 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N85E1022T56 : List (ℕ×ℕ) := [(22,848),(23,925),(24,749),(25,630),(27,569),(29,436),(31,316),(32,169),(33,98),(34,20)]

theorem solveRayZ5N85E1022T56 : Outer92 5 85 56 1022 0 := by
  intro x y v w le low high small ad rev
  have h0:y<45 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 45 0 0 476800 14200 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<37 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 37 44 44 477200 13800 38 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<35 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 35 36 36 477400 13600 33 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<35:=by omega
  have xs:x<35:=by omega
  have ticket (a d u:ℕ) (ca:a<35) (cd:d<35) (s:56≤a+d) (h:Admissible 5 85 a d u) :
      Panel92 tableRayZ5N85E1022T56 d u := by
    by_cases q0:d≤22
    · exact ⟨(22,848),by decide,q0,clip92 h 848 (deposit 34 22 34 22 14100 102200 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤23
    · exact ⟨(23,925),by decide,q1,clip92 h 925 (deposit 33 23 34 23 478600 11800 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤24
    · exact ⟨(24,749),by decide,q2,clip92 h 749 (deposit 32 24 34 24 479200 11800 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤25
    · exact ⟨(25,630),by decide,q3,clip92 h 630 (deposit 31 25 34 25 479200 11800 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤27
    · exact ⟨(27,569),by decide,q4,clip92 h 569 (deposit 29 26 34 27 479000 11900 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤29
    · exact ⟨(29,436),by decide,q5,clip92 h 436 (deposit 27 28 34 29 478800 12200 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤31
    · exact ⟨(31,316),by decide,q6,clip92 h 316 (deposit 25 30 34 31 478200 12800 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤32
    · exact ⟨(32,169),by decide,q7,clip92 h 169 (deposit 24 32 34 32 477700 13300 24 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤33
    · exact ⟨(33,98),by decide,q8,clip92 h 98 (deposit 23 33 34 33 477500 13500 27 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤34
    · exact ⟨(34,20),by decide,q9,clip92 h 20 (deposit 22 34 34 34 477300 13700 30 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ6N68E93T83 : List (ℕ×ℕ) := [(40,94),(41,62),(42,28),(43,0)]

theorem solveRayZ6N68E93T83 : Outer92 6 68 83 93 0 := by
  intro x y v w le low high small ad rev
  have h0:y<64 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 64 0 0 473600 17400 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<48 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 48 63 63 473600 16700 62 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<45 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 45 47 47 474400 16600 52 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<44 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 44 44 44 473800 16600 50 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<44:=by omega
  have xs:x<44:=by omega
  have ticket (a d u:ℕ) (ca:a<44) (cd:d<44) (s:83≤a+d) (h:Admissible 6 68 a d u) :
      Panel92 tableRayZ6N68E93T83 d u := by
    by_cases q0:d≤40
    · exact ⟨(40,94),by decide,q0,clip92 h 94 (deposit 43 40 43 40 474400 16600 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤41
    · exact ⟨(41,62),by decide,q1,clip92 h 62 (deposit 42 41 43 41 474200 16800 44 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤42
    · exact ⟨(42,28),by decide,q2,clip92 h 28 (deposit 41 42 43 42 473800 17000 46 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤43
    · exact ⟨(43,0),by decide,q3,clip92 h 0 (deposit 40 43 43 43 473800 17000 48 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
