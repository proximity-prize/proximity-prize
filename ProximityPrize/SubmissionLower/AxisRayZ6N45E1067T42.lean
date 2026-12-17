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

private def tableRayZ6N45E1067T42 : List (ℕ×ℕ) := [(7,700),(11,669),(15,621),(19,566),(23,502),(28,439),(34,370),(43,343),(54,294),(65,195)]

theorem solveRayZ6N45E1067T42 : Outer92 6 45 42 1067 0 := by
  intro x y v w le low high small ad rev
  have h0:y<129 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 129 0 0 467200 23800 0 true bank2916 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<84 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 84 128 128 468000 20700 117 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<72 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 72 83 83 469900 20000 97 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<68 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 68 71 71 471300 19700 89 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h4:y<66 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 66 67 67 471400 19600 86 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<66:=by omega
  have xs:x<66:=by omega
  have ticket (a d u:ℕ) (ca:a<66) (cd:d<66) (s:42≤a+d) (h:Admissible 6 45 a d u) :
      Panel92 tableRayZ6N45E1067T42 d u := by
    by_cases q0:d≤7
    · exact ⟨(7,700),by decide,q0,clip92 h 700 (deposit 35 0 65 7 14100 32900 34 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤11
    · exact ⟨(11,669),by decide,q1,clip92 h 669 (deposit 31 8 65 11 449800 41200 8 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤15
    · exact ⟨(15,621),by decide,q2,clip92 h 621 (deposit 27 12 65 15 455900 35100 10 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤19
    · exact ⟨(19,566),by decide,q3,clip92 h 566 (deposit 23 16 65 19 462500 28500 13 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤23
    · exact ⟨(23,502),by decide,q4,clip92 h 502 (deposit 19 20 65 23 469600 21400 17 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤28
    · exact ⟨(28,439),by decide,q5,clip92 h 439 (deposit 14 24 65 28 476600 14400 25 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤34
    · exact ⟨(34,370),by decide,q6,clip92 h 370 (deposit 8 29 65 34 477700 13300 35 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤43
    · exact ⟨(43,343),by decide,q7,clip92 h 343 (deposit 0 35 65 43 476500 13900 46 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤54
    · exact ⟨(54,294),by decide,q8,clip92 h 294 (deposit 0 44 65 54 475300 15700 58 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤65
    · exact ⟨(65,195),by decide,q9,clip92 h 195 (deposit 0 55 65 65 473200 17800 72 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
