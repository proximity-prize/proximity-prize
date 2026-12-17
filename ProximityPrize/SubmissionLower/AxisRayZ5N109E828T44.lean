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

private def tableRayZ5N109E828T44 : List (ℕ×ℕ) := [(19,829),(20,635),(21,494),(22,372),(23,246),(24,109),(25,0)]

theorem solveRayZ5N109E828T44 : Outer92 5 109 44 828 0 := by
  intro x y v w le low high small ad rev
  have h0:y<31 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 31 0 0 478100 12900 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<26 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 26 30 30 477800 13200 24 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<26:=by omega
  have xs:x<26:=by omega
  have ticket (a d u:ℕ) (ca:a<26) (cd:d<26) (s:44≤a+d) (h:Admissible 5 109 a d u) :
      Panel92 tableRayZ5N109E828T44 d u := by
    by_cases q0:d≤19
    · exact ⟨(19,829),by decide,q0,clip92 h 829 (deposit 25 19 25 19 476600 14400 6 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤20
    · exact ⟨(20,635),by decide,q1,clip92 h 635 (deposit 24 20 25 20 478000 13000 7 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤21
    · exact ⟨(21,494),by decide,q2,clip92 h 494 (deposit 23 21 25 21 478300 12700 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤22
    · exact ⟨(22,372),by decide,q3,clip92 h 372 (deposit 22 22 25 22 478000 13000 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤23
    · exact ⟨(23,246),by decide,q4,clip92 h 246 (deposit 21 23 25 23 477600 13300 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤24
    · exact ⟨(24,109),by decide,q5,clip92 h 109 (deposit 20 24 25 24 477400 13600 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤25
    · exact ⟨(25,0),by decide,q6,clip92 h 0 (deposit 19 25 25 25 477400 13600 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
