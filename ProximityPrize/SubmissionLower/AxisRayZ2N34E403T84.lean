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

private def tableRayZ2N34E403T84 : List (ℕ×ℕ) := [(45,202)]

theorem solveRayZ2N34E403T84 : Outer92 2 34 84 403 0 := by
  intro x y v w le low high small ad rev
  have h0:y<83 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 83 0 0 475100 15900 0 true bank2868 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<55 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 55 82 82 477200 13800 69 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<48 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 48 54 54 478100 12900 46 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<46 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 46 47 47 478400 12600 38 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<46:=by omega
  have xs:x<46:=by omega
  have ticket (a d u:ℕ) (ca:a<46) (cd:d<46) (s:84≤a+d) (h:Admissible 2 34 a d u) :
      Panel92 tableRayZ2N34E403T84 d u := by
    by_cases q0:d≤45
    · exact ⟨(45,202),by decide,q0,clip92 h 202 (deposit 39 39 45 45 479200 11800 29 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
