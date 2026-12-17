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

private def tableRayZ5N44E1264T51 : List (ℕ×ℕ) := [(16,909),(19,932),(21,789),(25,628),(30,449),(34,333),(40,310),(48,268),(56,169)]

theorem solveRayZ5N44E1264T51 : Outer92 5 44 51 1264 0 := by
  intro x y v w le low high small ad rev
  have h0:y<104 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 104 0 0 470500 20500 0 true bank2892 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<69 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 69 103 103 471400 18200 100 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<61 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 61 68 68 473800 17200 81 false bank2904 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<58 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 58 60 60 474200 16800 75 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h4:y<57 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 57 57 57 474100 16900 72 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<57:=by omega
  have xs:x<57:=by omega
  have ticket (a d u:ℕ) (ca:a<57) (cd:d<57) (s:51≤a+d) (h:Admissible 5 44 a d u) :
      Panel92 tableRayZ5N44E1264T51 d u := by
    by_cases q0:d≤16
    · exact ⟨(16,909),by decide,q0,clip92 h 909 (deposit 35 0 56 16 12800 40400 34 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤19
    · exact ⟨(19,932),by decide,q1,clip92 h 932 (deposit 32 17 56 19 14500 34400 30 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤21
    · exact ⟨(21,789),by decide,q2,clip92 h 789 (deposit 30 20 56 21 478600 12400 9 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤25
    · exact ⟨(25,628),by decide,q3,clip92 h 628 (deposit 26 22 56 25 479200 11800 15 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤30
    · exact ⟨(30,449),by decide,q4,clip92 h 449 (deposit 21 26 56 30 479300 11700 24 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤34
    · exact ⟨(34,333),by decide,q5,clip92 h 333 (deposit 17 31 56 34 478800 12200 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤40
    · exact ⟨(40,310),by decide,q6,clip92 h 310 (deposit 11 35 56 40 478200 12800 39 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤48
    · exact ⟨(48,268),by decide,q7,clip92 h 268 (deposit 3 41 56 48 476900 14100 49 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤56
    · exact ⟨(56,169),by decide,q8,clip92 h 169 (deposit 0 49 56 56 475200 15800 61 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
