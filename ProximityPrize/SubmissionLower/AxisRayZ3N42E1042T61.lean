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

private def tableRayZ3N42E1042T61 : List (ℕ×ℕ) := [(24,773),(28,605),(35,438),(41,241),(43,39)]

theorem solveRayZ3N42E1042T61 : Outer92 3 42 61 1042 0 := by
  intro x y v w le low high small ad rev
  have h0:y<72 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 72 0 0 475300 15700 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<50 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 50 71 71 477200 13800 67 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<45 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 45 49 49 478000 13000 49 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<44 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 44 44 44 477900 13100 43 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<44:=by omega
  have xs:x<44:=by omega
  have ticket (a d u:ℕ) (ca:a<44) (cd:d<44) (s:61≤a+d) (h:Admissible 3 42 a d u) :
      Panel92 tableRayZ3N42E1042T61 d u := by
    by_cases q0:d≤24
    · exact ⟨(24,773),by decide,q0,clip92 h 773 (deposit 37 18 43 24 12600 40900 29 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤28
    · exact ⟨(28,605),by decide,q1,clip92 h 605 (deposit 33 25 43 28 481000 10000 12 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤35
    · exact ⟨(35,438),by decide,q2,clip92 h 438 (deposit 26 29 43 35 480400 10600 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤41
    · exact ⟨(41,241),by decide,q3,clip92 h 241 (deposit 20 36 43 41 478400 11800 31 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤43
    · exact ⟨(43,39),by decide,q4,clip92 h 39 (deposit 18 42 43 43 478200 12800 41 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
