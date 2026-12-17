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

private def tableRayZ4N45E1325T52 : List (ℕ×ℕ) := [(18,974),(20,997),(21,965),(23,776),(27,599),(30,384),(34,329),(39,271),(46,201)]

theorem solveRayZ4N45E1325T52 : Outer92 4 45 52 1325 0 := by
  intro x y v w le low high small ad rev
  have h0:y<78 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 78 0 0 473900 17100 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<54 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 54 77 77 475800 15200 77 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<49 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 49 53 53 476400 14600 60 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<47 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 47 48 48 476400 14600 55 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<47:=by omega
  have xs:x<47:=by omega
  have ticket (a d u:ℕ) (ca:a<47) (cd:d<47) (s:52≤a+d) (h:Admissible 4 45 a d u) :
      Panel92 tableRayZ4N45E1325T52 d u := by
    by_cases q0:d≤18
    · exact ⟨(18,974),by decide,q0,clip92 h 974 (deposit 34 6 46 18 12100 42700 28 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤20
    · exact ⟨(20,997),by decide,q1,clip92 h 997 (deposit 32 19 46 20 13100 37900 26 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤21
    · exact ⟨(21,965),by decide,q2,clip92 h 965 (deposit 31 21 46 21 480700 10300 6 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤23
    · exact ⟨(23,776),by decide,q3,clip92 h 776 (deposit 29 22 46 23 480600 10400 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤27
    · exact ⟨(27,599),by decide,q4,clip92 h 599 (deposit 25 24 46 27 480500 10500 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤30
    · exact ⟨(30,384),by decide,q5,clip92 h 384 (deposit 22 28 46 30 480000 11000 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤34
    · exact ⟨(34,329),by decide,q6,clip92 h 329 (deposit 18 31 46 34 479500 11500 27 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤39
    · exact ⟨(39,271),by decide,q7,clip92 h 271 (deposit 13 35 46 39 478700 12200 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤46
    · exact ⟨(46,201),by decide,q8,clip92 h 201 (deposit 6 40 46 46 477700 13300 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
