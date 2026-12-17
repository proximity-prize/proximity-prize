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

private def tableRayZ5N26E2247T42 : List (ℕ×ℕ) := [(14,1785),(16,1781),(17,1555),(19,1348),(22,890),(24,553),(26,467),(29,432),(34,410),(42,394),(55,397),(73,403),(80,327)]

theorem solveRayZ5N26E2247T42 : Outer92 5 26 42 2247 80 := by
  intro x y v w le low high small ad rev
  have ys:y<81:=by omega
  have xs:x<81:=by omega
  have ticket (a d u:ℕ) (ca:a<81) (cd:d<81) (s:42≤a+d) (h:Admissible 5 26 a d u) :
      Panel92 tableRayZ5N26E2247T42 d u := by
    by_cases q0:d≤14
    · exact ⟨(14,1785),by decide,q0,clip92 h 1785 (deposit 28 0 80 14 12000 50300 26 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤16
    · exact ⟨(16,1781),by decide,q1,clip92 h 1781 (deposit 26 15 80 16 13700 42700 22 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤17
    · exact ⟨(17,1555),by decide,q2,clip92 h 1555 (deposit 25 17 80 17 467400 23600 4 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤19
    · exact ⟨(19,1348),by decide,q3,clip92 h 1348 (deposit 23 18 80 19 472600 18400 5 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤22
    · exact ⟨(22,890),by decide,q4,clip92 h 890 (deposit 20 20 80 22 478800 12200 10 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤24
    · exact ⟨(24,553),by decide,q5,clip92 h 553 (deposit 18 23 80 24 479600 11400 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤26
    · exact ⟨(26,467),by decide,q6,clip92 h 467 (deposit 16 25 80 26 479700 11300 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤29
    · exact ⟨(29,432),by decide,q7,clip92 h 432 (deposit 13 27 80 29 479600 11400 27 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤34
    · exact ⟨(34,410),by decide,q8,clip92 h 410 (deposit 8 30 80 34 479300 11700 34 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤42
    · exact ⟨(42,394),by decide,q9,clip92 h 394 (deposit 0 35 80 42 478700 12300 44 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤55
    · exact ⟨(55,397),by decide,q10,clip92 h 397 (deposit 0 43 80 55 477800 13200 58 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤73
    · exact ⟨(73,403),by decide,q11,clip92 h 403 (deposit 0 56 80 73 476000 15000 73 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤80
    · exact ⟨(80,327),by decide,q12,clip92 h 327 (deposit 0 74 80 80 474000 17000 79 false bank2928 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
