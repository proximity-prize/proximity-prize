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

private def tableRayZ4N28E1953T50 : List (ℕ×ℕ) := [(18,1536),(20,1480),(22,1112),(27,804),(30,450),(35,418),(44,404),(59,399),(78,375),(100,341),(125,275),(129,32)]

theorem solveRayZ4N28E1953T50 : Outer92 4 28 50 1953 0 := by
  intro x y v w le low high small ad rev
  have h0:y<514 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 514 0 0 449000 42000 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<285 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 285 513 513 459400 31600 190 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<206 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 206 284 284 462800 28200 162 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<170 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 170 205 205 465000 26000 144 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h4:y<152 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 152 169 169 466200 24600 132 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h5:y<142 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 142 151 151 467300 23700 125 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h6:y<136 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 136 141 141 466800 24200 120 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h7:y<133 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 133 135 135 467400 23400 118 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h8:y<131 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 131 132 132 467300 23300 117 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h9:y<130 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 130 130 130 468400 22600 116 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<130:=by omega
  have xs:x<130:=by omega
  have ticket (a d u:ℕ) (ca:a<130) (cd:d<130) (s:50≤a+d) (h:Admissible 4 28 a d u) :
      Panel92 tableRayZ4N28E1953T50 d u := by
    by_cases q0:d≤18
    · exact ⟨(18,1536),by decide,q0,clip92 h 1536 (deposit 32 0 129 18 11400 48200 33 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤20
    · exact ⟨(20,1480),by decide,q1,clip92 h 1480 (deposit 30 19 129 20 12200 42800 30 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤22
    · exact ⟨(22,1112),by decide,q2,clip92 h 1112 (deposit 28 21 129 22 480700 10300 8 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤27
    · exact ⟨(27,804),by decide,q3,clip92 h 804 (deposit 23 23 129 27 480600 10400 14 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤30
    · exact ⟨(30,450),by decide,q4,clip92 h 450 (deposit 20 28 129 30 480300 10700 25 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q5:d≤35
    · exact ⟨(35,418),by decide,q5,clip92 h 418 (deposit 15 31 129 35 479800 11200 32 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q6:d≤44
    · exact ⟨(44,404),by decide,q6,clip92 h 404 (deposit 6 36 129 44 479200 11800 43 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q7:d≤59
    · exact ⟨(59,399),by decide,q7,clip92 h 399 (deposit 0 45 129 59 478000 13000 57 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q8:d≤78
    · exact ⟨(78,375),by decide,q8,clip92 h 375 (deposit 0 60 129 78 475900 15100 73 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q9:d≤100
    · exact ⟨(100,341),by decide,q9,clip92 h 341 (deposit 0 79 129 100 473400 17600 87 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q10:d≤125
    · exact ⟨(125,275),by decide,q10,clip92 h 275 (deposit 0 101 129 125 470700 20300 102 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q11:d≤129
    · exact ⟨(129,32),by decide,q11,clip92 h 32 (deposit 0 126 129 129 468200 22800 114 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
