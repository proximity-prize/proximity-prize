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

private def tableRayZ4N55E426T65 : List (ℕ×ℕ) := [(29,326),(30,250),(31,220),(32,189),(33,157),(34,123),(36,101),(37,11)]

theorem solveRayZ4N55E426T65 : Outer92 4 55 65 426 0 := by
  intro x y v w le low high small ad rev
  have h0:y<56 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 56 0 0 476200 14800 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<42 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 42 55 55 477400 13600 56 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<39 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 39 41 41 477600 13400 44 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<38 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 38 38 38 477900 13100 41 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<38:=by omega
  have xs:x<38:=by omega
  have ticket (a d u:ℕ) (ca:a<38) (cd:d<38) (s:65≤a+d) (h:Admissible 4 55 a d u) :
      Panel92 tableRayZ4N55E426T65 d u := by
    by_cases q0:d≤29
    · exact ⟨(29,326),by decide,q0,clip92 h 326 (deposit 36 28 37 29 479800 11200 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤30
    · exact ⟨(30,250),by decide,q1,clip92 h 250 (deposit 35 30 37 30 479400 11600 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤31
    · exact ⟨(31,220),by decide,q2,clip92 h 220 (deposit 34 31 37 31 479100 11900 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤32
    · exact ⟨(32,189),by decide,q3,clip92 h 189 (deposit 33 32 37 32 478800 12200 27 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤33
    · exact ⟨(33,157),by decide,q4,clip92 h 157 (deposit 32 33 37 33 478200 12400 29 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤34
    · exact ⟨(34,123),by decide,q5,clip92 h 123 (deposit 31 34 37 34 478400 12600 31 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤36
    · exact ⟨(36,101),by decide,q6,clip92 h 101 (deposit 29 35 37 36 478200 12800 34 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤37
    · exact ⟨(37,11),by decide,q7,clip92 h 11 (deposit 28 37 37 37 477800 13200 40 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
