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

private def tableRayZ6N53E1023T38 : List (ℕ×ℕ) := [(5,692),(9,639),(13,602),(16,538),(19,501),(22,458),(26,422),(31,361),(38,315),(47,237)]

theorem solveRayZ6N53E1023T38 : Outer92 6 53 38 1023 0 := by
  intro x y v w le low high small ad rev
  have h0:y<81 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 81 0 0 471600 19400 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<57 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 57 80 80 472200 18200 87 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<51 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 51 56 56 472000 18000 71 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<49 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 49 50 50 472000 18000 66 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h4:y<48 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 48 48 48 472500 17900 65 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<48:=by omega
  have xs:x<48:=by omega
  have ticket (a d u:ℕ) (ca:a<48) (cd:d<48) (s:38≤a+d) (h:Admissible 6 53 a d u) :
      Panel92 tableRayZ6N53E1023T38 d u := by
    by_cases q0:d≤5
    · exact ⟨(5,692),by decide,q0,clip92 h 692 (deposit 33 0 47 5 14300 36200 29 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤9
    · exact ⟨(9,639),by decide,q1,clip92 h 639 (deposit 29 6 47 9 441000 50000 5 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤13
    · exact ⟨(13,602),by decide,q2,clip92 h 602 (deposit 25 10 47 13 447900 43100 7 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤16
    · exact ⟨(16,538),by decide,q3,clip92 h 538 (deposit 22 14 47 16 455800 35200 9 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤19
    · exact ⟨(19,501),by decide,q4,clip92 h 501 (deposit 19 17 47 19 461700 29300 12 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤22
    · exact ⟨(22,458),by decide,q5,clip92 h 458 (deposit 16 20 47 22 467800 23200 15 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤26
    · exact ⟨(26,422),by decide,q6,clip92 h 422 (deposit 12 23 47 26 473800 17200 21 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤31
    · exact ⟨(31,361),by decide,q7,clip92 h 361 (deposit 7 27 47 31 477200 13800 29 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤38
    · exact ⟨(38,315),by decide,q8,clip92 h 315 (deposit 0 32 47 38 476800 14200 38 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤47
    · exact ⟨(47,237),by decide,q9,clip92 h 237 (deposit 0 39 47 47 474900 16100 50 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
