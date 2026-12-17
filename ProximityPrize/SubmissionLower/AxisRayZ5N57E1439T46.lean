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

private def tableRayZ5N57E1439T46 : List (ℕ×ℕ) := [(16,1107),(17,1030),(18,1143),(19,920),(21,772),(25,605),(27,364),(28,297),(29,275),(31,267),(34,235),(38,170),(39,13)]

theorem solveRayZ5N57E1439T46 : Outer92 5 57 46 1439 0 := by
  intro x y v w le low high small ad rev
  have h0:y<60 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 60 0 0 474900 16100 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<44 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 44 59 59 475800 15200 65 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<41 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 41 43 43 476200 14800 52 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<40 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 40 40 40 476300 14700 49 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<40:=by omega
  have xs:x<40:=by omega
  have ticket (a d u:ℕ) (ca:a<40) (cd:d<40) (s:46≤a+d) (h:Admissible 5 57 a d u) :
      Panel92 tableRayZ5N57E1439T46 d u := by
    by_cases q0:d≤16
    · exact ⟨(16,1107),by decide,q0,clip92 h 1107 (deposit 30 7 39 16 13000 46000 24 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤17
    · exact ⟨(17,1030),by decide,q1,clip92 h 1030 (deposit 29 17 39 17 14600 38400 22 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤18
    · exact ⟨(18,1143),by decide,q2,clip92 h 1143 (deposit 28 18 39 18 14800 39200 21 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤19
    · exact ⟨(19,920),by decide,q3,clip92 h 920 (deposit 27 19 39 19 477400 13600 6 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤21
    · exact ⟨(21,772),by decide,q4,clip92 h 772 (deposit 25 20 39 21 478600 12400 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤25
    · exact ⟨(25,605),by decide,q5,clip92 h 605 (deposit 21 22 39 25 479200 11800 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤27
    · exact ⟨(27,364),by decide,q6,clip92 h 364 (deposit 19 26 39 27 479100 11800 21 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤28
    · exact ⟨(28,297),by decide,q7,clip92 h 297 (deposit 18 28 39 28 478800 12200 24 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤29
    · exact ⟨(29,275),by decide,q8,clip92 h 275 (deposit 17 29 39 29 478600 12400 25 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤31
    · exact ⟨(31,267),by decide,q9,clip92 h 267 (deposit 15 30 39 31 478300 12700 28 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤34
    · exact ⟨(34,235),by decide,q10,clip92 h 235 (deposit 12 32 39 34 477800 13200 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤38
    · exact ⟨(38,170),by decide,q11,clip92 h 170 (deposit 8 35 39 38 477100 13900 39 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q12:d≤39
    · exact ⟨(39,13),by decide,q12,clip92 h 13 (deposit 7 39 39 39 476300 14700 48 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
