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

private def tableRayZ5N59E684T56 : List (ℕ×ℕ) := [(20,598),(21,590),(22,509),(23,449),(25,424),(27,353),(29,299),(31,250),(33,197),(34,126),(35,95),(36,63),(38,41)]

theorem solveRayZ5N59E684T56 : Outer92 5 59 56 684 0 := by
  intro x y v w le low high small ad rev
  have h0:y<57 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 57 0 0 475200 15800 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<42 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 42 56 56 476100 14900 61 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<39 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 39 41 41 476300 14700 49 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<39:=by omega
  have xs:x<39:=by omega
  have ticket (a d u:ℕ) (ca:a<39) (cd:d<39) (s:56≤a+d) (h:Admissible 5 59 a d u) :
      Panel92 tableRayZ5N59E684T56 d u := by
    by_cases q0:d≤20
    · exact ⟨(20,598),by decide,q0,clip92 h 598 (deposit 36 18 38 20 15200 41400 32 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤21
    · exact ⟨(21,590),by decide,q1,clip92 h 590 (deposit 35 21 38 21 478900 12100 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤22
    · exact ⟨(22,509),by decide,q2,clip92 h 509 (deposit 34 22 38 22 479100 11900 13 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤23
    · exact ⟨(23,449),by decide,q3,clip92 h 449 (deposit 33 23 38 23 479200 11800 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤25
    · exact ⟨(25,424),by decide,q4,clip92 h 424 (deposit 31 24 38 25 479200 11800 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤27
    · exact ⟨(27,353),by decide,q5,clip92 h 353 (deposit 29 26 38 27 479000 12000 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤29
    · exact ⟨(29,299),by decide,q6,clip92 h 299 (deposit 27 28 38 29 478600 12400 24 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤31
    · exact ⟨(31,250),by decide,q7,clip92 h 250 (deposit 25 30 38 31 478000 13000 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤33
    · exact ⟨(33,197),by decide,q8,clip92 h 197 (deposit 23 32 38 33 477500 13500 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤34
    · exact ⟨(34,126),by decide,q9,clip92 h 126 (deposit 22 34 38 34 477000 14000 36 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤35
    · exact ⟨(35,95),by decide,q10,clip92 h 95 (deposit 21 35 38 35 476800 14200 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤36
    · exact ⟨(36,63),by decide,q11,clip92 h 63 (deposit 20 36 38 36 476500 14500 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤38
    · exact ⟨(38,41),by decide,q12,clip92 h 41 (deposit 18 37 38 38 476200 14600 44 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
