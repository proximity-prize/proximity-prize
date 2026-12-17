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

private def tableRayZ6N62E1077T54 : List (ℕ×ℕ) := [(15,821),(16,759),(17,814),(18,789),(19,755),(20,720),(21,684),(22,645),(24,631),(26,543),(28,472),(30,419),(32,378),(33,330),(34,314),(35,298),(36,281),(37,264),(38,247),(39,229),(41,222),(44,194),(48,137),(49,0)]

theorem solveRayZ6N62E1077T54 : Outer92 6 62 54 1077 0 := by
  intro x y v w le low high small ad rev
  have h0:y<76 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 76 0 0 472500 18500 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<55 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 55 75 75 473700 17300 73 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<51 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 51 54 54 473800 17200 60 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<50 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 50 50 50 473900 17100 57 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<50:=by omega
  have xs:x<50:=by omega
  have ticket (a d u:ℕ) (ca:a<50) (cd:d<50) (s:54≤a+d) (h:Admissible 6 62 a d u) :
      Panel92 tableRayZ6N62E1077T54 d u := by
    by_cases q0:d≤15
    · exact ⟨(15,821),by decide,q0,clip92 h 821 (deposit 39 5 49 15 14700 40400 31 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤16
    · exact ⟨(16,759),by decide,q1,clip92 h 759 (deposit 38 16 49 16 16700 35600 29 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤17
    · exact ⟨(17,814),by decide,q2,clip92 h 814 (deposit 37 17 49 17 17000 36400 29 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤18
    · exact ⟨(18,789),by decide,q3,clip92 h 789 (deposit 36 18 49 18 460600 30400 7 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤19
    · exact ⟨(19,755),by decide,q4,clip92 h 755 (deposit 35 19 49 19 463100 27900 8 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤20
    · exact ⟨(20,720),by decide,q5,clip92 h 720 (deposit 34 20 49 20 465400 25600 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤21
    · exact ⟨(21,684),by decide,q6,clip92 h 684 (deposit 33 21 49 21 467900 23000 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤22
    · exact ⟨(22,645),by decide,q7,clip92 h 645 (deposit 32 22 49 22 470600 20400 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤24
    · exact ⟨(24,631),by decide,q8,clip92 h 631 (deposit 30 23 49 24 472800 18200 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤26
    · exact ⟨(26,543),by decide,q9,clip92 h 543 (deposit 28 25 49 26 476800 14200 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤28
    · exact ⟨(28,472),by decide,q10,clip92 h 472 (deposit 26 27 49 28 477400 13600 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤30
    · exact ⟨(30,419),by decide,q11,clip92 h 419 (deposit 24 29 49 30 477600 13400 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤32
    · exact ⟨(32,378),by decide,q12,clip92 h 378 (deposit 22 31 49 32 477400 13600 26 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤33
    · exact ⟨(33,330),by decide,q13,clip92 h 330 (deposit 21 33 49 33 477100 13900 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤34
    · exact ⟨(34,314),by decide,q14,clip92 h 314 (deposit 20 34 49 34 476900 14100 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤35
    · exact ⟨(35,298),by decide,q15,clip92 h 298 (deposit 19 35 49 35 476700 14300 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤36
    · exact ⟨(36,281),by decide,q16,clip92 h 281 (deposit 18 36 49 36 476400 14600 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤37
    · exact ⟨(37,264),by decide,q17,clip92 h 264 (deposit 17 37 49 37 476100 14900 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤38
    · exact ⟨(38,247),by decide,q18,clip92 h 247 (deposit 16 38 49 38 475900 15100 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q19:d≤39
    · exact ⟨(39,229),by decide,q19,clip92 h 229 (deposit 15 39 49 39 475600 15400 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q20:d≤41
    · exact ⟨(41,222),by decide,q20,clip92 h 222 (deposit 13 40 49 41 475500 15500 40 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q21:d≤44
    · exact ⟨(44,194),by decide,q21,clip92 h 194 (deposit 10 42 49 44 475000 16000 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q22:d≤48
    · exact ⟨(48,137),by decide,q22,clip92 h 137 (deposit 6 45 49 48 473400 16500 49 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q23:d≤49
    · exact ⟨(49,0),by decide,q23,clip92 h 0 (deposit 5 49 49 49 473900 17100 57 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ6N62E932T59 : List (ℕ×ℕ) := [(17,681),(19,706),(20,707),(21,672),(22,636),(23,597),(24,556),(26,538),(28,468),(31,433),(33,358),(35,325),(36,279),(37,262),(38,244),(39,226),(40,207),(41,187),(43,179),(46,146),(49,71)]

theorem solveRayZ6N62E932T59 : Outer92 6 62 59 932 0 := by
  intro x y v w le low high small ad rev
  have h0:y<76 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 76 0 0 472500 18500 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<55 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 55 75 75 473700 17300 73 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<51 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 51 54 54 473800 17200 60 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<50 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 50 50 50 473900 17100 57 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<50:=by omega
  have xs:x<50:=by omega
  have ticket (a d u:ℕ) (ca:a<50) (cd:d<50) (s:59≤a+d) (h:Admissible 6 62 a d u) :
      Panel92 tableRayZ6N62E932T59 d u := by
    by_cases q0:d≤17
    · exact ⟨(17,681),by decide,q0,clip92 h 681 (deposit 42 10 49 17 15900 39300 34 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤19
    · exact ⟨(19,706),by decide,q1,clip92 h 706 (deposit 40 18 49 19 17100 35900 32 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤20
    · exact ⟨(20,707),by decide,q2,clip92 h 707 (deposit 39 20 49 20 465300 25700 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤21
    · exact ⟨(21,672),by decide,q3,clip92 h 672 (deposit 38 21 49 21 467700 23200 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤22
    · exact ⟨(22,636),by decide,q4,clip92 h 636 (deposit 37 22 49 22 470400 20600 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤23
    · exact ⟨(23,597),by decide,q5,clip92 h 597 (deposit 36 23 49 23 473000 18000 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤24
    · exact ⟨(24,556),by decide,q6,clip92 h 556 (deposit 35 24 49 24 475600 15400 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤26
    · exact ⟨(26,538),by decide,q7,clip92 h 538 (deposit 33 25 49 26 476600 14300 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤28
    · exact ⟨(28,468),by decide,q8,clip92 h 468 (deposit 31 27 49 28 477400 13600 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤31
    · exact ⟨(31,433),by decide,q9,clip92 h 433 (deposit 28 29 49 31 477400 13600 24 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤33
    · exact ⟨(33,358),by decide,q10,clip92 h 358 (deposit 26 32 49 33 477200 13800 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤35
    · exact ⟨(35,325),by decide,q11,clip92 h 325 (deposit 24 34 49 35 476800 14100 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤36
    · exact ⟨(36,279),by decide,q12,clip92 h 279 (deposit 23 36 49 36 476300 14700 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤37
    · exact ⟨(37,262),by decide,q13,clip92 h 262 (deposit 22 37 49 37 476100 14900 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤38
    · exact ⟨(38,244),by decide,q14,clip92 h 244 (deposit 21 38 49 38 475700 15300 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤39
    · exact ⟨(39,226),by decide,q15,clip92 h 226 (deposit 20 39 49 39 475600 15400 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤40
    · exact ⟨(40,207),by decide,q16,clip92 h 207 (deposit 19 40 49 40 475400 15600 39 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤41
    · exact ⟨(41,187),by decide,q17,clip92 h 187 (deposit 18 41 49 41 475100 15900 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤43
    · exact ⟨(43,179),by decide,q18,clip92 h 179 (deposit 16 42 49 43 475000 16000 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q19:d≤46
    · exact ⟨(46,146),by decide,q19,clip92 h 146 (deposit 13 44 49 46 474600 16400 47 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q20:d≤49
    · exact ⟨(49,71),by decide,q20,clip92 h 71 (deposit 10 47 49 49 473800 16900 53 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ6N68E552T67 : List (ℕ×ℕ) := [(24,475),(25,493),(26,458),(27,427),(28,400),(29,376),(30,353),(31,332),(32,310),(33,288),(34,265),(35,241),(36,216),(37,191),(38,164),(39,135),(40,106),(41,74),(42,41),(43,5)]

theorem solveRayZ6N68E552T67 : Outer92 6 68 67 552 0 := by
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
  have ticket (a d u:ℕ) (ca:a<44) (cd:d<44) (s:67≤a+d) (h:Admissible 6 68 a d u) :
      Panel92 tableRayZ6N68E552T67 d u := by
    by_cases q0:d≤24
    · exact ⟨(24,475),by decide,q0,clip92 h 475 (deposit 43 24 43 24 17400 104900 42 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤25
    · exact ⟨(25,493),by decide,q1,clip92 h 493 (deposit 42 25 43 25 476300 14700 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤26
    · exact ⟨(26,458),by decide,q2,clip92 h 458 (deposit 41 26 43 26 476800 14100 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤27
    · exact ⟨(27,427),by decide,q3,clip92 h 427 (deposit 40 27 43 27 477000 14000 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤28
    · exact ⟨(28,400),by decide,q4,clip92 h 400 (deposit 39 28 43 28 477100 13800 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤29
    · exact ⟨(29,376),by decide,q5,clip92 h 376 (deposit 38 29 43 29 477000 14000 22 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤30
    · exact ⟨(30,353),by decide,q6,clip92 h 353 (deposit 37 30 43 30 476900 14100 24 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤31
    · exact ⟨(31,332),by decide,q7,clip92 h 332 (deposit 36 31 43 31 476600 14300 25 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤32
    · exact ⟨(32,310),by decide,q8,clip92 h 310 (deposit 35 32 43 32 476300 14500 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤33
    · exact ⟨(33,288),by decide,q9,clip92 h 288 (deposit 34 33 43 33 476200 14800 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤34
    · exact ⟨(34,265),by decide,q10,clip92 h 265 (deposit 33 34 43 34 475900 15100 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤35
    · exact ⟨(35,241),by decide,q11,clip92 h 241 (deposit 32 35 43 35 475500 15300 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤36
    · exact ⟨(36,216),by decide,q12,clip92 h 216 (deposit 31 36 43 36 475400 15600 33 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤37
    · exact ⟨(37,191),by decide,q13,clip92 h 191 (deposit 30 37 43 37 475300 15700 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤38
    · exact ⟨(38,164),by decide,q14,clip92 h 164 (deposit 29 38 43 38 474900 16100 37 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤39
    · exact ⟨(39,135),by decide,q15,clip92 h 135 (deposit 28 39 43 39 474500 16100 39 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤40
    · exact ⟨(40,106),by decide,q16,clip92 h 106 (deposit 27 40 43 40 474700 16300 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q17:d≤41
    · exact ⟨(41,74),by decide,q17,clip92 h 74 (deposit 26 41 43 41 474400 16600 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q18:d≤42
    · exact ⟨(42,41),by decide,q18,clip92 h 41 (deposit 25 42 43 42 474100 16700 46 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q19:d≤43
    · exact ⟨(43,5),by decide,q19,clip92 h 5 (deposit 24 43 43 43 474000 16800 48 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N58E1063T62 : List (ℕ×ℕ) := [(21,798),(22,779),(23,831),(24,791),(25,680),(27,628),(30,537),(34,449),(36,329),(37,275),(38,254),(39,233),(40,211),(42,200),(44,152),(47,110),(48,0)]

theorem solveRayZ5N58E1063T62 : Outer92 5 58 62 1063 0 := by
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
  have ticket (a d u:ℕ) (ca:a<49) (cd:d<49) (s:62≤a+d) (h:Admissible 5 58 a d u) :
      Panel92 tableRayZ5N58E1063T62 d u := by
    by_cases q0:d≤21
    · exact ⟨(21,798),by decide,q0,clip92 h 798 (deposit 41 14 48 21 14500 41100 32 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤22
    · exact ⟨(22,779),by decide,q1,clip92 h 779 (deposit 40 22 48 22 15400 37600 31 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤23
    · exact ⟨(23,831),by decide,q2,clip92 h 831 (deposit 39 23 48 23 15500 37100 30 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤24
    · exact ⟨(24,791),by decide,q3,clip92 h 791 (deposit 38 24 48 24 479200 11800 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤25
    · exact ⟨(25,680),by decide,q4,clip92 h 680 (deposit 37 25 48 25 479300 11700 12 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤27
    · exact ⟨(27,628),by decide,q5,clip92 h 628 (deposit 35 26 48 27 479200 11800 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤30
    · exact ⟨(30,537),by decide,q6,clip92 h 537 (deposit 32 28 48 30 479100 11900 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤34
    · exact ⟨(34,449),by decide,q7,clip92 h 449 (deposit 28 31 48 34 478800 12200 24 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤36
    · exact ⟨(36,329),by decide,q8,clip92 h 329 (deposit 26 35 48 36 478100 12900 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤37
    · exact ⟨(37,275),by decide,q9,clip92 h 275 (deposit 25 37 48 37 477500 13500 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤38
    · exact ⟨(38,254),by decide,q10,clip92 h 254 (deposit 24 38 48 38 477400 13600 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤39
    · exact ⟨(39,233),by decide,q11,clip92 h 233 (deposit 23 39 48 39 477200 13800 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤40
    · exact ⟨(40,211),by decide,q12,clip92 h 211 (deposit 22 40 48 40 476900 14100 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤42
    · exact ⟨(42,200),by decide,q13,clip92 h 200 (deposit 20 41 48 42 476700 14300 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤44
    · exact ⟨(44,152),by decide,q14,clip92 h 152 (deposit 18 43 48 44 476000 14700 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q15:d≤47
    · exact ⟨(47,110),by decide,q15,clip92 h 110 (deposit 15 45 48 47 476200 14800 46 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q16:d≤48
    · exact ⟨(48,0),by decide,q16,clip92 h 0 (deposit 14 48 48 48 475500 15500 52 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N57E1523T56 : List (ℕ×ℕ) := [(19,1099),(21,1109),(22,1183),(23,979),(25,843),(29,691),(32,468),(33,360),(34,341),(35,322),(36,304),(38,299),(41,273),(45,221),(49,121)]

theorem solveRayZ5N57E1523T56 : Outer92 5 57 56 1523 0 := by
  intro x y v w le low high small ad rev
  have h0:y<76 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 76 0 0 473400 17600 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<55 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 55 75 75 475000 16000 70 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<51 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 51 54 54 475300 15700 57 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<50 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 50 50 50 475400 15600 54 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<50:=by omega
  have xs:x<50:=by omega
  have ticket (a d u:ℕ) (ca:a<50) (cd:d<50) (s:56≤a+d) (h:Admissible 5 57 a d u) :
      Panel92 tableRayZ5N57E1523T56 d u := by
    by_cases q0:d≤19
    · exact ⟨(19,1099),by decide,q0,clip92 h 1099 (deposit 37 7 49 19 13200 46200 28 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤21
    · exact ⟨(21,1109),by decide,q1,clip92 h 1109 (deposit 35 20 49 21 14400 39600 25 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤22
    · exact ⟨(22,1183),by decide,q2,clip92 h 1183 (deposit 34 22 49 22 14600 39400 24 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤23
    · exact ⟨(23,979),by decide,q3,clip92 h 979 (deposit 33 23 49 23 479200 11800 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤25
    · exact ⟨(25,843),by decide,q4,clip92 h 843 (deposit 31 24 49 25 479300 11700 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤29
    · exact ⟨(29,691),by decide,q5,clip92 h 691 (deposit 27 26 49 29 479300 11700 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤32
    · exact ⟨(32,468),by decide,q6,clip92 h 468 (deposit 24 30 49 32 479000 12000 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤33
    · exact ⟨(33,360),by decide,q7,clip92 h 360 (deposit 23 33 49 33 478400 12400 25 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤34
    · exact ⟨(34,341),by decide,q8,clip92 h 341 (deposit 22 34 49 34 478400 12600 26 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤35
    · exact ⟨(35,322),by decide,q9,clip92 h 322 (deposit 21 35 49 35 478200 12800 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤36
    · exact ⟨(36,304),by decide,q10,clip92 h 304 (deposit 20 36 49 36 477900 13100 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤38
    · exact ⟨(38,299),by decide,q11,clip92 h 299 (deposit 18 37 49 38 477800 13200 31 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤41
    · exact ⟨(41,273),by decide,q12,clip92 h 273 (deposit 15 39 49 41 477200 13800 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤45
    · exact ⟨(45,221),by decide,q13,clip92 h 221 (deposit 11 42 49 45 476600 14400 40 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤49
    · exact ⟨(49,121),by decide,q14,clip92 h 121 (deposit 7 46 49 49 476100 14900 48 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N58E1218T60 : List (ℕ×ℕ) := [(21,925),(22,880),(23,943),(24,795),(26,714),(29,591),(33,481),(35,349),(36,296),(37,276),(38,255),(40,246),(42,202),(45,165),(48,82)]

theorem solveRayZ5N58E1218T60 : Outer92 5 58 60 1218 0 := by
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
  have ticket (a d u:ℕ) (ca:a<49) (cd:d<49) (s:60≤a+d) (h:Admissible 5 58 a d u) :
      Panel92 tableRayZ5N58E1218T60 d u := by
    by_cases q0:d≤21
    · exact ⟨(21,925),by decide,q0,clip92 h 925 (deposit 39 12 48 21 14000 42100 30 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤22
    · exact ⟨(22,880),by decide,q1,clip92 h 880 (deposit 38 22 48 22 15100 37700 29 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤23
    · exact ⟨(23,943),by decide,q2,clip92 h 943 (deposit 37 23 48 23 15200 37800 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤24
    · exact ⟨(24,795),by decide,q3,clip92 h 795 (deposit 36 24 48 24 479200 11800 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤26
    · exact ⟨(26,714),by decide,q4,clip92 h 714 (deposit 34 25 48 26 479300 11700 12 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤29
    · exact ⟨(29,591),by decide,q5,clip92 h 591 (deposit 31 27 48 29 479200 11800 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤33
    · exact ⟨(33,481),by decide,q6,clip92 h 481 (deposit 27 30 48 33 479000 12000 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤35
    · exact ⟨(35,349),by decide,q7,clip92 h 349 (deposit 25 34 48 35 478300 12700 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤36
    · exact ⟨(36,296),by decide,q8,clip92 h 296 (deposit 24 36 48 36 477900 13100 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤37
    · exact ⟨(37,276),by decide,q9,clip92 h 276 (deposit 23 37 48 37 477500 13500 30 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤38
    · exact ⟨(38,255),by decide,q10,clip92 h 255 (deposit 22 38 48 38 477400 13600 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤40
    · exact ⟨(40,246),by decide,q11,clip92 h 246 (deposit 20 39 48 40 477200 13800 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤42
    · exact ⟨(42,202),by decide,q12,clip92 h 202 (deposit 18 41 48 42 476700 14300 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤45
    · exact ⟨(45,165),by decide,q13,clip92 h 165 (deposit 15 43 48 45 476300 14700 42 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q14:d≤48
    · exact ⟨(48,82),by decide,q14,clip92 h 82 (deposit 12 46 48 48 475800 15200 48 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ4N54E1131T64 : List (ℕ×ℕ) := [(24,902),(25,910),(26,751),(28,675),(31,558),(35,452),(37,312),(38,248),(39,222),(40,196),(42,182),(45,135),(46,11)]

theorem solveRayZ4N54E1131T64 : Outer92 4 54 64 1131 0 := by
  intro x y v w le low high small ad rev
  have h0:y<71 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 71 0 0 474800 16200 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<52 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 52 70 70 476000 14600 62 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<48 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 48 51 51 476800 14200 49 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<47 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 47 47 47 476600 14000 45 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<47:=by omega
  have xs:x<47:=by omega
  have ticket (a d u:ℕ) (ca:a<47) (cd:d<47) (s:64≤a+d) (h:Admissible 4 54 a d u) :
      Panel92 tableRayZ4N54E1131T64 d u := by
    by_cases q0:d≤24
    · exact ⟨(24,902),by decide,q0,clip92 h 902 (deposit 40 18 46 24 13500 43500 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤25
    · exact ⟨(25,910),by decide,q1,clip92 h 910 (deposit 39 25 46 25 480400 10600 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤26
    · exact ⟨(26,751),by decide,q2,clip92 h 751 (deposit 38 26 46 26 480300 10700 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤28
    · exact ⟨(28,675),by decide,q3,clip92 h 675 (deposit 36 27 46 28 480100 10900 12 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤31
    · exact ⟨(31,558),by decide,q4,clip92 h 558 (deposit 33 29 46 31 479900 11100 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤35
    · exact ⟨(35,452),by decide,q5,clip92 h 452 (deposit 29 32 46 35 479500 11500 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤37
    · exact ⟨(37,312),by decide,q6,clip92 h 312 (deposit 27 36 46 37 478800 12200 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤38
    · exact ⟨(38,248),by decide,q7,clip92 h 248 (deposit 26 38 46 38 478300 12500 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤39
    · exact ⟨(39,222),by decide,q8,clip92 h 222 (deposit 25 39 46 39 478100 12900 29 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤40
    · exact ⟨(40,196),by decide,q9,clip92 h 196 (deposit 24 40 46 40 478100 12900 31 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤42
    · exact ⟨(42,182),by decide,q10,clip92 h 182 (deposit 22 41 46 42 477800 13200 34 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤45
    · exact ⟨(45,135),by decide,q11,clip92 h 135 (deposit 19 43 46 45 477500 13500 38 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤46
    · exact ⟨(46,11),by decide,q12,clip92 h 11 (deposit 18 46 46 46 476900 14100 44 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ4N69E666T64 : List (ℕ×ℕ) := [(26,667),(27,608),(28,529),(29,466),(30,414),(31,366),(32,319),(33,270),(34,219),(35,166),(36,110),(37,50),(38,0)]

theorem solveRayZ4N69E666T64 : Outer92 4 69 64 666 0 := by
  intro x y v w le low high small ad rev
  have h0:y<52 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 52 0 0 476800 14200 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<41 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 41 51 51 477800 13200 43 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<39 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 39 40 40 478100 12900 35 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<39:=by omega
  have xs:x<39:=by omega
  have ticket (a d u:ℕ) (ca:a<39) (cd:d<39) (s:64≤a+d) (h:Admissible 4 69 a d u) :
      Panel92 tableRayZ4N69E666T64 d u := by
    by_cases q0:d≤26
    · exact ⟨(26,667),by decide,q0,clip92 h 667 (deposit 38 26 38 26 13400 105300 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤27
    · exact ⟨(27,608),by decide,q1,clip92 h 608 (deposit 37 27 38 27 480100 10900 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤28
    · exact ⟨(28,529),by decide,q2,clip92 h 529 (deposit 36 28 38 28 480000 11000 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤29
    · exact ⟨(29,466),by decide,q3,clip92 h 466 (deposit 35 29 38 29 479900 11100 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤30
    · exact ⟨(30,414),by decide,q4,clip92 h 414 (deposit 34 30 38 30 479700 11300 16 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤31
    · exact ⟨(31,366),by decide,q5,clip92 h 366 (deposit 33 31 38 31 479500 11500 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤32
    · exact ⟨(32,319),by decide,q6,clip92 h 319 (deposit 32 32 38 32 479200 11800 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤33
    · exact ⟨(33,270),by decide,q7,clip92 h 270 (deposit 31 33 38 33 479000 12000 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤34
    · exact ⟨(34,219),by decide,q8,clip92 h 219 (deposit 30 34 38 34 478800 12200 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤35
    · exact ⟨(35,166),by decide,q9,clip92 h 166 (deposit 29 35 38 35 478600 12400 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤36
    · exact ⟨(36,110),by decide,q10,clip92 h 110 (deposit 28 36 38 36 478300 12700 27 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤37
    · exact ⟨(37,50),by decide,q11,clip92 h 50 (deposit 27 37 38 37 478200 12800 30 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤38
    · exact ⟨(38,0),by decide,q12,clip92 h 0 (deposit 26 38 38 38 477900 13100 33 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ5N70E1328T56 : List (ℕ×ℕ) := [(21,1070),(22,1081),(23,953),(25,816),(28,634),(31,464),(32,319),(33,285),(34,248),(35,210),(37,186),(40,114)]

theorem solveRayZ5N70E1328T56 : Outer92 5 70 56 1328 0 := by
  intro x y v w le low high small ad rev
  have h0:y<56 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 56 0 0 475600 15400 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<43 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 43 55 55 476000 14600 51 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<41 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 41 42 42 476500 14500 42 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<41:=by omega
  have xs:x<41:=by omega
  have ticket (a d u:ℕ) (ca:a<41) (cd:d<41) (s:56≤a+d) (h:Admissible 5 70 a d u) :
      Panel92 tableRayZ5N70E1328T56 d u := by
    by_cases q0:d≤21
    · exact ⟨(21,1070),by decide,q0,clip92 h 1070 (deposit 35 16 40 21 14000 46800 24 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤22
    · exact ⟨(22,1081),by decide,q1,clip92 h 1081 (deposit 34 22 40 22 14800 40100 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤23
    · exact ⟨(23,953),by decide,q2,clip92 h 953 (deposit 33 23 40 23 479200 11800 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤25
    · exact ⟨(25,816),by decide,q3,clip92 h 816 (deposit 31 24 40 25 479200 11800 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤28
    · exact ⟨(28,634),by decide,q4,clip92 h 634 (deposit 28 26 40 28 479200 11800 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤31
    · exact ⟨(31,464),by decide,q5,clip92 h 464 (deposit 25 29 40 31 478800 12100 19 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤32
    · exact ⟨(32,319),by decide,q6,clip92 h 319 (deposit 24 32 40 32 478300 12700 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤33
    · exact ⟨(33,285),by decide,q7,clip92 h 285 (deposit 23 33 40 33 478100 12900 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤34
    · exact ⟨(34,248),by decide,q8,clip92 h 248 (deposit 22 34 40 34 477800 13200 26 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤35
    · exact ⟨(35,210),by decide,q9,clip92 h 210 (deposit 21 35 40 35 477600 13400 28 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤37
    · exact ⟨(37,186),by decide,q10,clip92 h 186 (deposit 19 36 40 37 477400 13600 31 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤40
    · exact ⟨(40,114),by decide,q11,clip92 h 114 (deposit 16 38 40 40 476600 14000 36 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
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

private def tableRayZ6N63E0T95 : List (ℕ×ℕ) := [(47,0),(48,0)]

theorem solveRayZ6N63E0T95 : Outer92 6 63 95 0 0 := by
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
  have ticket (a d u:ℕ) (ca:a<49) (cd:d<49) (s:95≤a+d) (h:Admissible 6 63 a d u) :
      Panel92 tableRayZ6N63E0T95 d u := by
    by_cases q0:d≤47
    · exact ⟨(47,0),by decide,q0,clip92 h 0 (deposit 48 47 48 47 473600 17400 54 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤48
    · exact ⟨(48,0),by decide,q1,clip92 h 0 (deposit 47 48 48 48 473600 17400 54 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
