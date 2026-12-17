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

private def tableRayZ6N68E791T60 : List (ℕ×ℕ) := [(19,627),(20,649),(21,649),(22,615),(23,579),(24,540),(25,500),(26,463),(27,432),(28,404),(30,396),(32,351),(33,292),(34,269),(35,245),(36,221),(37,195),(38,168),(39,140),(40,111),(42,92),(43,11)]

theorem solveRayZ6N68E791T60 : Outer92 6 68 60 791 0 := by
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
  have ticket (a d u:ℕ) (ca:a<44) (cd:d<44) (s:60≤a+d) (h:Admissible 6 68 a d u) :
      Panel92 tableRayZ6N68E791T60 d u := by
    by_cases q0:d≤19
    · exact ⟨(19,627),by decide,q0,clip92 h 627 (deposit 41 17 43 19 17000 43800 33 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤20
    · exact ⟨(20,649),by decide,q1,clip92 h 649 (deposit 40 20 43 20 17800 40400 31 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤21
    · exact ⟨(21,649),by decide,q2,clip92 h 649 (deposit 39 21 43 21 466400 24400 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤22
    · exact ⟨(22,615),by decide,q3,clip92 h 615 (deposit 38 22 43 22 469200 21700 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤23
    · exact ⟨(23,579),by decide,q4,clip92 h 579 (deposit 37 23 43 23 472000 19000 12 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤24
    · exact ⟨(24,540),by decide,q5,clip92 h 540 (deposit 36 24 43 24 475000 16000 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤25
    · exact ⟨(25,500),by decide,q6,clip92 h 500 (deposit 35 25 43 25 476500 14500 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤26
    · exact ⟨(26,463),by decide,q7,clip92 h 463 (deposit 34 26 43 26 476900 14000 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤27
    · exact ⟨(27,432),by decide,q8,clip92 h 432 (deposit 33 27 43 27 477200 13800 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤28
    · exact ⟨(28,404),by decide,q9,clip92 h 404 (deposit 32 28 43 28 477200 13800 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤30
    · exact ⟨(30,396),by decide,q10,clip92 h 396 (deposit 30 29 43 30 477200 13800 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤32
    · exact ⟨(32,351),by decide,q11,clip92 h 351 (deposit 28 31 43 32 476900 14100 26 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤33
    · exact ⟨(33,292),by decide,q12,clip92 h 292 (deposit 27 33 43 33 476300 14700 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤34
    · exact ⟨(34,269),by decide,q13,clip92 h 269 (deposit 26 34 43 34 476000 15000 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤35
    · exact ⟨(35,245),by decide,q14,clip92 h 245 (deposit 25 35 43 35 475800 15200 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤36
    · exact ⟨(36,221),by decide,q15,clip92 h 221 (deposit 24 36 43 36 475600 15400 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤37
    · exact ⟨(37,195),by decide,q16,clip92 h 195 (deposit 23 37 43 37 475400 15600 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤38
    · exact ⟨(38,168),by decide,q17,clip92 h 168 (deposit 22 38 43 38 475000 15800 37 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤39
    · exact ⟨(39,140),by decide,q18,clip92 h 140 (deposit 21 39 43 39 474900 16100 39 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q19:d≤40
    · exact ⟨(40,111),by decide,q19,clip92 h 111 (deposit 20 40 43 40 474700 16300 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q20:d≤42
    · exact ⟨(42,92),by decide,q20,clip92 h 92 (deposit 18 41 43 42 474700 16300 44 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q21:d≤43
    · exact ⟨(43,11),by decide,q21,clip92 h 11 (deposit 17 43 43 43 474300 16700 48 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ6N68E956T55 : List (ℕ×ℕ) := [(17,774),(18,759),(19,728),(20,695),(21,661),(22,625),(23,587),(24,546),(25,504),(27,488),(29,425),(31,376),(32,317),(33,295),(34,272),(35,248),(36,224),(37,198),(38,172),(40,157),(43,108)]

theorem solveRayZ6N68E956T55 : Outer92 6 68 55 956 0 := by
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
  have ticket (a d u:ℕ) (ca:a<44) (cd:d<44) (s:55≤a+d) (h:Admissible 6 68 a d u) :
      Panel92 tableRayZ6N68E956T55 d u := by
    by_cases q0:d≤17
    · exact ⟨(17,774),by decide,q0,clip92 h 774 (deposit 38 12 43 17 16100 42300 29 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤18
    · exact ⟨(18,759),by decide,q1,clip92 h 759 (deposit 37 18 43 18 458600 32300 7 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤19
    · exact ⟨(19,728),by decide,q2,clip92 h 728 (deposit 36 19 43 19 461400 29600 8 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤20
    · exact ⟨(20,695),by decide,q3,clip92 h 695 (deposit 35 20 43 20 464100 26900 8 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤21
    · exact ⟨(21,661),by decide,q4,clip92 h 661 (deposit 34 21 43 21 466800 24200 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤22
    · exact ⟨(22,625),by decide,q5,clip92 h 625 (deposit 33 22 43 22 469500 21400 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤23
    · exact ⟨(23,587),by decide,q6,clip92 h 587 (deposit 32 23 43 23 472300 18700 12 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤24
    · exact ⟨(24,546),by decide,q7,clip92 h 546 (deposit 31 24 43 24 475200 15800 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤25
    · exact ⟨(25,504),by decide,q8,clip92 h 504 (deposit 30 25 43 25 476600 14400 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤27
    · exact ⟨(27,488),by decide,q9,clip92 h 488 (deposit 28 26 43 27 477000 14000 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤29
    · exact ⟨(29,425),by decide,q10,clip92 h 425 (deposit 26 28 43 29 477200 13700 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤31
    · exact ⟨(31,376),by decide,q11,clip92 h 376 (deposit 24 30 43 31 477000 13900 24 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤32
    · exact ⟨(32,317),by decide,q12,clip92 h 317 (deposit 23 32 43 32 476500 14300 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤33
    · exact ⟨(33,295),by decide,q13,clip92 h 295 (deposit 22 33 43 33 476400 14600 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤34
    · exact ⟨(34,272),by decide,q14,clip92 h 272 (deposit 21 34 43 34 476100 14900 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤35
    · exact ⟨(35,248),by decide,q15,clip92 h 248 (deposit 20 35 43 35 475900 15100 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤36
    · exact ⟨(36,224),by decide,q16,clip92 h 224 (deposit 19 36 43 36 475300 15400 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤37
    · exact ⟨(37,198),by decide,q17,clip92 h 198 (deposit 18 37 43 37 475500 15500 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤38
    · exact ⟨(38,172),by decide,q18,clip92 h 172 (deposit 17 38 43 38 475200 15800 37 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q19:d≤40
    · exact ⟨(40,157),by decide,q19,clip92 h 157 (deposit 15 39 43 40 475100 15900 39 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q20:d≤43
    · exact ⟨(43,108),by decide,q20,clip92 h 108 (deposit 12 41 43 43 474700 16300 44 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ6N79E894T52 : List (ℕ×ℕ) := [(16,728),(17,738),(18,712),(19,685),(20,656),(21,625),(22,593),(23,558),(24,520),(25,479),(26,439),(27,403),(28,370),(29,337),(30,302),(31,266),(32,229),(33,189),(34,148),(35,104),(37,72)]

theorem solveRayZ6N79E894T52 : Outer92 6 79 52 894 0 := by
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
  have ticket (a d u:ℕ) (ca:a<38) (cd:d<38) (s:52≤a+d) (h:Admissible 6 79 a d u) :
      Panel92 tableRayZ6N79E894T52 d u := by
    by_cases q0:d≤16
    · exact ⟨(16,728),by decide,q0,clip92 h 728 (deposit 36 15 37 16 17000 56200 26 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤17
    · exact ⟨(17,738),by decide,q1,clip92 h 738 (deposit 35 17 37 17 448600 42400 5 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤18
    · exact ⟨(18,712),by decide,q2,clip92 h 712 (deposit 34 18 37 18 452500 38500 6 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤19
    · exact ⟨(19,685),by decide,q3,clip92 h 685 (deposit 33 19 37 19 455700 35300 7 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤20
    · exact ⟨(20,656),by decide,q4,clip92 h 656 (deposit 32 20 37 20 459100 31900 8 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤21
    · exact ⟨(21,625),by decide,q5,clip92 h 625 (deposit 31 21 37 21 462600 28400 9 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤22
    · exact ⟨(22,593),by decide,q6,clip92 h 593 (deposit 30 22 37 22 466100 24900 10 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤23
    · exact ⟨(23,558),by decide,q7,clip92 h 558 (deposit 29 23 37 23 469900 21100 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤24
    · exact ⟨(24,520),by decide,q8,clip92 h 520 (deposit 28 24 37 24 473300 17700 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤25
    · exact ⟨(25,479),by decide,q9,clip92 h 479 (deposit 27 25 37 25 475900 15100 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤26
    · exact ⟨(26,439),by decide,q10,clip92 h 439 (deposit 26 26 37 26 476400 14500 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤27
    · exact ⟨(27,403),by decide,q11,clip92 h 403 (deposit 25 27 37 27 476600 14400 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤28
    · exact ⟨(28,370),by decide,q12,clip92 h 370 (deposit 24 28 37 28 476500 14500 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤29
    · exact ⟨(29,337),by decide,q13,clip92 h 337 (deposit 23 29 37 29 475400 14800 21 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤30
    · exact ⟨(30,302),by decide,q14,clip92 h 302 (deposit 22 30 37 30 475900 15100 23 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤31
    · exact ⟨(31,266),by decide,q15,clip92 h 266 (deposit 21 31 37 31 475600 15400 25 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤32
    · exact ⟨(32,229),by decide,q16,clip92 h 229 (deposit 20 32 37 32 475200 15600 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤33
    · exact ⟨(33,189),by decide,q17,clip92 h 189 (deposit 19 33 37 33 475200 15800 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤34
    · exact ⟨(34,148),by decide,q18,clip92 h 148 (deposit 18 34 37 34 475000 16000 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q19:d≤35
    · exact ⟨(35,104),by decide,q19,clip92 h 104 (deposit 17 35 37 35 474800 16200 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q20:d≤37
    · exact ⟨(37,72),by decide,q20,clip92 h 72 (deposit 15 36 37 37 474400 16200 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ4N57E589T71 : List (ℕ×ℕ) := [(27,515),(28,556),(29,499),(30,453),(31,415),(32,383),(33,353),(34,325),(35,297),(36,269),(37,239),(38,208),(39,177),(40,144),(41,109),(42,73),(43,34),(44,0)]

theorem solveRayZ4N57E589T71 : Outer92 4 57 71 589 0 := by
  intro x y v w le low high small ad rev
  have h0:y<65 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 65 0 0 475400 15600 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<49 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 49 64 64 476600 14300 56 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<46 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 46 48 48 477000 14000 45 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<45 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 45 45 45 477100 13900 42 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<45:=by omega
  have xs:x<45:=by omega
  have ticket (a d u:ℕ) (ca:a<45) (cd:d<45) (s:71≤a+d) (h:Admissible 4 57 a d u) :
      Panel92 tableRayZ4N57E589T71 d u := by
    by_cases q0:d≤27
    · exact ⟨(27,515),by decide,q0,clip92 h 515 (deposit 44 27 44 27 14200 102600 36 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤28
    · exact ⟨(28,556),by decide,q1,clip92 h 556 (deposit 43 28 44 28 480000 11000 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤29
    · exact ⟨(29,499),by decide,q2,clip92 h 499 (deposit 42 29 44 29 479900 11100 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤30
    · exact ⟨(30,453),by decide,q3,clip92 h 453 (deposit 41 30 44 30 479700 11300 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤31
    · exact ⟨(31,415),by decide,q4,clip92 h 415 (deposit 40 31 44 31 479600 11400 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤32
    · exact ⟨(32,383),by decide,q5,clip92 h 383 (deposit 39 32 44 32 479400 11600 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤33
    · exact ⟨(33,353),by decide,q6,clip92 h 353 (deposit 38 33 44 33 479300 11700 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤34
    · exact ⟨(34,325),by decide,q7,clip92 h 325 (deposit 37 34 44 34 479000 12000 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤35
    · exact ⟨(35,297),by decide,q8,clip92 h 297 (deposit 36 35 44 35 478900 12100 24 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤36
    · exact ⟨(36,269),by decide,q9,clip92 h 269 (deposit 35 36 44 36 478700 12300 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤37
    · exact ⟨(37,239),by decide,q10,clip92 h 239 (deposit 34 37 44 37 478500 12500 27 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤38
    · exact ⟨(38,208),by decide,q11,clip92 h 208 (deposit 33 38 44 38 478200 12800 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤39
    · exact ⟨(39,177),by decide,q12,clip92 h 177 (deposit 32 39 44 39 478100 12900 30 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤40
    · exact ⟨(40,144),by decide,q13,clip92 h 144 (deposit 31 40 44 40 477900 13100 32 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤41
    · exact ⟨(41,109),by decide,q14,clip92 h 109 (deposit 30 41 44 41 477600 13400 34 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤42
    · exact ⟨(42,73),by decide,q15,clip92 h 73 (deposit 29 42 44 42 477400 13600 37 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤43
    · exact ⟨(43,34),by decide,q16,clip92 h 34 (deposit 28 43 44 43 477200 13800 39 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤44
    · exact ⟨(44,0),by decide,q17,clip92 h 0 (deposit 27 44 44 44 477100 13900 42 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N60E451T76 : List (ℕ×ℕ) := [(30,412),(31,385),(32,361),(33,339),(34,317),(35,295),(36,273),(37,250),(38,226),(39,201),(40,175),(41,149),(42,120),(43,91),(44,60),(45,27),(46,0)]

theorem solveRayZ5N60E451T76 : Outer92 5 60 76 451 0 := by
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
  have ticket (a d u:ℕ) (ca:a<47) (cd:d<47) (s:76≤a+d) (h:Admissible 5 60 a d u) :
      Panel92 tableRayZ5N60E451T76 d u := by
    by_cases q0:d≤30
    · exact ⟨(30,412),by decide,q0,clip92 h 412 (deposit 46 30 46 30 478800 12200 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤31
    · exact ⟨(31,385),by decide,q1,clip92 h 385 (deposit 45 31 46 31 478700 12300 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤32
    · exact ⟨(32,361),by decide,q2,clip92 h 361 (deposit 44 32 46 32 478500 12500 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤33
    · exact ⟨(33,339),by decide,q3,clip92 h 339 (deposit 43 33 46 33 478300 12700 25 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤34
    · exact ⟨(34,317),by decide,q4,clip92 h 317 (deposit 42 34 46 34 478100 12900 26 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤35
    · exact ⟨(35,295),by decide,q5,clip92 h 295 (deposit 41 35 46 35 477800 13200 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤36
    · exact ⟨(36,273),by decide,q6,clip92 h 273 (deposit 40 36 46 36 477600 13400 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤37
    · exact ⟨(37,250),by decide,q7,clip92 h 250 (deposit 39 37 46 37 477400 13600 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤38
    · exact ⟨(38,226),by decide,q8,clip92 h 226 (deposit 38 38 46 38 477100 13900 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤39
    · exact ⟨(39,201),by decide,q9,clip92 h 201 (deposit 37 39 46 39 477000 14000 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤40
    · exact ⟨(40,175),by decide,q10,clip92 h 175 (deposit 36 40 46 40 476700 14300 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤41
    · exact ⟨(41,149),by decide,q11,clip92 h 149 (deposit 35 41 46 41 476500 14500 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤42
    · exact ⟨(42,120),by decide,q12,clip92 h 120 (deposit 34 42 46 42 476100 14600 40 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤43
    · exact ⟨(43,91),by decide,q13,clip92 h 91 (deposit 33 43 46 43 476000 15000 42 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤44
    · exact ⟨(44,60),by decide,q14,clip92 h 60 (deposit 32 44 46 44 476000 15000 45 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤45
    · exact ⟨(45,27),by decide,q15,clip92 h 27 (deposit 31 45 46 45 475800 15200 47 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤46
    · exact ⟨(46,0),by decide,q16,clip92 h 0 (deposit 30 46 46 46 475600 15400 49 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N77E867T59 : List (ℕ×ℕ) := [(22,617),(23,824),(24,759),(25,644),(26,560),(27,495),(28,442),(30,414),(31,307),(32,260),(33,211),(34,160),(35,104),(36,44),(37,0)]

theorem solveRayZ5N77E867T59 : Outer92 5 77 59 867 0 := by
  intro x y v w le low high small ad rev
  have h0:y<50 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 50 0 0 476300 14700 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<40 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 40 49 49 476900 14100 44 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<38 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 38 39 39 476700 13900 37 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<38:=by omega
  have xs:x<38:=by omega
  have ticket (a d u:ℕ) (ca:a<38) (cd:d<38) (s:59≤a+d) (h:Admissible 5 77 a d u) :
      Panel92 tableRayZ5N77E867T59 d u := by
    by_cases q0:d≤22
    · exact ⟨(22,617),by decide,q0,clip92 h 617 (deposit 37 22 37 22 14500 105700 30 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤23
    · exact ⟨(23,824),by decide,q1,clip92 h 824 (deposit 36 23 37 23 14500 105100 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤24
    · exact ⟨(24,759),by decide,q2,clip92 h 759 (deposit 35 24 37 24 479200 11800 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤25
    · exact ⟨(25,644),by decide,q3,clip92 h 644 (deposit 34 25 37 25 479200 11800 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤26
    · exact ⟨(26,560),by decide,q4,clip92 h 560 (deposit 33 26 37 26 479200 11800 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤27
    · exact ⟨(27,495),by decide,q5,clip92 h 495 (deposit 32 27 37 27 479100 11900 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤28
    · exact ⟨(28,442),by decide,q6,clip92 h 442 (deposit 31 28 37 28 478800 12100 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤30
    · exact ⟨(30,414),by decide,q7,clip92 h 414 (deposit 29 29 37 30 478800 12200 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤31
    · exact ⟨(31,307),by decide,q8,clip92 h 307 (deposit 28 31 37 31 478200 12800 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤32
    · exact ⟨(32,260),by decide,q9,clip92 h 260 (deposit 27 32 37 32 478000 13000 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤33
    · exact ⟨(33,211),by decide,q10,clip92 h 211 (deposit 26 33 37 33 477700 13300 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤34
    · exact ⟨(34,160),by decide,q11,clip92 h 160 (deposit 25 34 37 34 477300 13500 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤35
    · exact ⟨(35,104),by decide,q12,clip92 h 104 (deposit 24 35 37 35 477300 13700 30 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤36
    · exact ⟨(36,44),by decide,q13,clip92 h 44 (deposit 23 36 37 36 477100 13900 33 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤37
    · exact ⟨(37,0),by decide,q14,clip92 h 0 (deposit 22 37 37 37 477000 14000 36 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N72E599T64 : List (ℕ×ℕ) := [(25,562),(26,566),(27,504),(28,454),(29,412),(30,374),(31,337),(32,300),(33,261),(34,221),(35,178),(36,133),(37,85),(38,34),(39,0)]

theorem solveRayZ5N72E599T64 : Outer92 5 72 64 599 0 := by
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
  have ticket (a d u:ℕ) (ca:a<40) (cd:d<40) (s:64≤a+d) (h:Admissible 5 72 a d u) :
      Panel92 tableRayZ5N72E599T64 d u := by
    by_cases q0:d≤25
    · exact ⟨(25,562),by decide,q0,clip92 h 562 (deposit 39 25 39 25 14700 105500 34 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤26
    · exact ⟨(26,566),by decide,q1,clip92 h 566 (deposit 38 26 39 26 479200 11800 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤27
    · exact ⟨(27,504),by decide,q2,clip92 h 504 (deposit 37 27 39 27 479100 11900 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤28
    · exact ⟨(28,454),by decide,q3,clip92 h 454 (deposit 36 28 39 28 479000 12000 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤29
    · exact ⟨(29,412),by decide,q4,clip92 h 412 (deposit 35 29 39 29 478800 12200 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤30
    · exact ⟨(30,374),by decide,q5,clip92 h 374 (deposit 34 30 39 30 478600 12400 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤31
    · exact ⟨(31,337),by decide,q6,clip92 h 337 (deposit 33 31 39 31 478400 12600 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤32
    · exact ⟨(32,300),by decide,q7,clip92 h 300 (deposit 32 32 39 32 478100 12900 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤33
    · exact ⟨(33,261),by decide,q8,clip92 h 261 (deposit 31 33 39 33 477900 13100 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤34
    · exact ⟨(34,221),by decide,q9,clip92 h 221 (deposit 30 34 39 34 477600 13400 27 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤35
    · exact ⟨(35,178),by decide,q10,clip92 h 178 (deposit 29 35 39 35 477400 13600 29 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤36
    · exact ⟨(36,133),by decide,q11,clip92 h 133 (deposit 28 36 39 36 477200 13800 31 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤37
    · exact ⟨(37,85),by decide,q12,clip92 h 85 (deposit 27 37 39 37 476800 14000 34 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤38
    · exact ⟨(38,34),by decide,q13,clip92 h 34 (deposit 26 38 39 38 476800 14200 37 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤39
    · exact ⟨(39,0),by decide,q14,clip92 h 0 (deposit 25 39 39 39 476500 14300 39 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ3N51E442T75 : List (ℕ×ℕ) := [(32,404),(33,369),(34,336),(35,304),(36,272),(37,238),(38,205),(39,170),(40,134),(41,96),(42,57),(43,16)]

theorem solveRayZ3N51E442T75 : Outer92 3 51 75 442 0 := by
  intro x y v w le low high small ad rev
  have h0:y<66 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 66 0 0 475500 14900 0 true bank2868 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<49 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 49 65 65 477500 13500 52 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<45 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 45 48 48 478000 13000 40 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<44 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 44 44 44 478200 12800 36 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<44:=by omega
  have xs:x<44:=by omega
  have ticket (a d u:ℕ) (ca:a<44) (cd:d<44) (s:75≤a+d) (h:Admissible 3 51 a d u) :
      Panel92 tableRayZ3N51E442T75 d u := by
    by_cases q0:d≤32
    · exact ⟨(32,404),by decide,q0,clip92 h 404 (deposit 43 32 43 32 480100 10900 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤33
    · exact ⟨(33,369),by decide,q1,clip92 h 369 (deposit 42 33 43 33 479900 11100 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤34
    · exact ⟨(34,336),by decide,q2,clip92 h 336 (deposit 41 34 43 34 479800 11200 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤35
    · exact ⟨(35,304),by decide,q3,clip92 h 304 (deposit 40 35 43 35 479600 11400 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤36
    · exact ⟨(36,272),by decide,q4,clip92 h 272 (deposit 39 36 43 36 479200 11800 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤37
    · exact ⟨(37,238),by decide,q5,clip92 h 238 (deposit 38 37 43 37 479200 11800 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤38
    · exact ⟨(38,205),by decide,q6,clip92 h 205 (deposit 37 38 43 38 479000 12000 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤39
    · exact ⟨(39,170),by decide,q7,clip92 h 170 (deposit 36 39 43 39 478800 12200 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤40
    · exact ⟨(40,134),by decide,q8,clip92 h 134 (deposit 35 40 43 40 478700 12300 27 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤41
    · exact ⟨(41,96),by decide,q9,clip92 h 96 (deposit 34 41 43 41 478400 12500 29 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤42
    · exact ⟨(42,57),by decide,q10,clip92 h 57 (deposit 33 42 43 42 478200 12800 31 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤43
    · exact ⟨(43,16),by decide,q11,clip92 h 16 (deposit 32 43 43 43 478200 12800 34 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N95E727T56 : List (ℕ×ℕ) := [(24,728),(25,606),(26,513),(27,435),(28,359),(29,279),(30,193),(31,101),(32,0)]

theorem solveRayZ5N95E727T56 : Outer92 5 95 56 727 0 := by
  intro x y v w le low high small ad rev
  have h0:y<41 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 41 0 0 477300 13700 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<34 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 34 40 40 477400 13400 33 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<33 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 33 33 33 477600 13300 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<33:=by omega
  have xs:x<33:=by omega
  have ticket (a d u:ℕ) (ca:a<33) (cd:d<33) (s:56≤a+d) (h:Admissible 5 95 a d u) :
      Panel92 tableRayZ5N95E727T56 d u := by
    by_cases q0:d≤24
    · exact ⟨(24,728),by decide,q0,clip92 h 728 (deposit 32 24 32 24 478400 11900 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤25
    · exact ⟨(25,606),by decide,q1,clip92 h 606 (deposit 31 25 32 25 479100 11900 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤26
    · exact ⟨(26,513),by decide,q2,clip92 h 513 (deposit 30 26 32 26 479000 12000 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤27
    · exact ⟨(27,435),by decide,q3,clip92 h 435 (deposit 29 27 32 27 478800 12200 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤28
    · exact ⟨(28,359),by decide,q4,clip92 h 359 (deposit 28 28 32 28 478500 12500 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤29
    · exact ⟨(29,279),by decide,q5,clip92 h 279 (deposit 27 29 32 29 478200 12800 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤30
    · exact ⟨(30,193),by decide,q6,clip92 h 193 (deposit 26 30 32 30 477900 13100 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤31
    · exact ⟨(31,101),by decide,q7,clip92 h 101 (deposit 25 31 32 31 477700 13200 24 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤32
    · exact ⟨(32,0),by decide,q8,clip92 h 0 (deposit 24 32 32 32 477500 13500 27 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N58E174T89 : List (ℕ×ℕ) := [(41,175),(42,150),(43,125),(44,98),(45,71),(46,41),(47,10),(48,0)]

theorem solveRayZ5N58E174T89 : Outer92 5 58 89 174 0 := by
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
  have ticket (a d u:ℕ) (ca:a<49) (cd:d<49) (s:89≤a+d) (h:Admissible 5 58 a d u) :
      Panel92 tableRayZ5N58E174T89 d u := by
    by_cases q0:d≤41
    · exact ⟨(41,175),by decide,q0,clip92 h 175 (deposit 48 41 48 41 476400 14500 37 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤42
    · exact ⟨(42,150),by decide,q1,clip92 h 150 (deposit 47 42 48 42 476200 14600 40 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤43
    · exact ⟨(43,125),by decide,q2,clip92 h 125 (deposit 46 43 48 43 476000 15000 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤44
    · exact ⟨(44,98),by decide,q3,clip92 h 98 (deposit 45 44 48 44 476000 15000 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤45
    · exact ⟨(45,71),by decide,q4,clip92 h 71 (deposit 44 45 48 45 475800 15200 46 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤46
    · exact ⟨(46,41),by decide,q5,clip92 h 41 (deposit 43 46 48 46 475600 15400 48 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤47
    · exact ⟨(47,10),by decide,q6,clip92 h 10 (deposit 42 47 48 47 475400 15600 50 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤48
    · exact ⟨(48,0),by decide,q7,clip92 h 0 (deposit 41 48 48 48 475200 15500 51 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
