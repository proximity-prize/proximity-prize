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

private def tableRayZ4N91E444T51 : List (ℕ×ℕ) := [(24,387),(25,280),(26,165),(27,40)]

theorem solveRayZ4N91E444T51 : Outer92 4 91 51 444 0 := by
  intro x y v w le low high small ad rev
  have h0:y<34 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 34 0 0 478900 12100 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<29 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 29 33 33 479200 11800 26 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<28 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 28 28 28 479300 11700 22 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<28:=by omega
  have xs:x<28:=by omega
  have ticket (a d u:ℕ) (ca:a<28) (cd:d<28) (s:51≤a+d) (h:Admissible 4 91 a d u) :
      Panel92 tableRayZ4N91E444T51 d u := by
    by_cases q0:d≤24
    · exact ⟨(24,387),by decide,q0,clip92 h 387 (deposit 27 24 27 24 480100 10900 11 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤25
    · exact ⟨(25,280),by decide,q1,clip92 h 280 (deposit 26 25 27 25 479800 11200 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤26
    · exact ⟨(26,165),by decide,q2,clip92 h 165 (deposit 25 26 27 26 479600 11400 17 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤27
    · exact ⟨(27,40),by decide,q3,clip92 h 40 (deposit 24 27 27 27 479300 11700 20 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
