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

private def tableRayZ5N51E1807T43 : List (ℕ×ℕ) := [(14,1398),(16,1387),(17,1443),(18,1200),(20,996),(23,691),(25,452),(26,365),(27,341),(29,335),(32,311),(36,275),(41,218),(45,104)]

theorem solveRayZ5N51E1807T43 : Outer92 5 51 43 1807 0 := by
  intro x y v w le low high small ad rev
  have h0:y<73 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 73 0 0 473400 17600 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<52 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 52 72 72 474900 16100 77 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<47 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 47 51 51 475400 15600 63 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<46 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 46 46 46 475500 15500 58 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<46:=by omega
  have xs:x<46:=by omega
  have ticket (a d u:ℕ) (ca:a<46) (cd:d<46) (s:43≤a+d) (h:Admissible 5 51 a d u) :
      Panel92 tableRayZ5N51E1807T43 d u := by
    by_cases q0:d≤14
    · exact ⟨(14,1398),by decide,q0,clip92 h 1398 (deposit 29 0 45 14 12200 49400 24 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤16
    · exact ⟨(16,1387),by decide,q1,clip92 h 1387 (deposit 27 15 45 16 14000 41400 20 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤17
    · exact ⟨(17,1443),by decide,q2,clip92 h 1443 (deposit 26 17 45 17 466500 24500 4 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤18
    · exact ⟨(18,1200),by decide,q3,clip92 h 1200 (deposit 25 18 45 18 472300 18700 5 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤20
    · exact ⟨(20,996),by decide,q4,clip92 h 996 (deposit 23 19 45 20 477400 13500 7 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤23
    · exact ⟨(23,691),by decide,q5,clip92 h 691 (deposit 20 21 45 23 479100 11900 12 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤25
    · exact ⟨(25,452),by decide,q6,clip92 h 452 (deposit 18 24 45 25 479400 11600 18 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤26
    · exact ⟨(26,365),by decide,q7,clip92 h 365 (deposit 17 26 45 26 479300 11700 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤27
    · exact ⟨(27,341),by decide,q8,clip92 h 341 (deposit 16 27 45 27 479000 11800 23 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤29
    · exact ⟨(29,335),by decide,q9,clip92 h 335 (deposit 14 28 45 29 479000 12000 25 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤32
    · exact ⟨(32,311),by decide,q10,clip92 h 311 (deposit 11 30 45 32 478800 12200 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤36
    · exact ⟨(36,275),by decide,q11,clip92 h 275 (deposit 7 33 45 36 478100 12900 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤41
    · exact ⟨(41,218),by decide,q12,clip92 h 218 (deposit 2 37 45 41 477200 13800 41 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q13:d≤45
    · exact ⟨(45,104),by decide,q13,clip92 h 104 (deposit 0 42 45 45 476100 14900 51 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
