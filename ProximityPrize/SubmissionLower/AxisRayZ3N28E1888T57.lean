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

private def tableRayZ3N28E1888T57 : List (ℕ×ℕ) := [(22,1297),(27,1003),(37,592),(61,520),(78,256)]

theorem solveRayZ3N28E1888T57 : Outer92 3 28 57 1888 0 := by
  intro x y v w le low high small ad rev
  have h0:y<224 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 224 0 0 464100 26900 0 true bank2880 (by decide) (by omega) (by omega) (by simp) (by decide +kernel))
  have h1:y<128 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 128 223 223 469500 21500 139 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h2:y<99 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 99 127 127 471800 19200 108 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h3:y<88 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 88 98 98 472700 18300 91 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h4:y<83 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 83 87 87 473000 18000 83 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h5:y<81 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 81 82 82 473600 17400 79 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h6:y<80 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 80 80 80 473500 17500 77 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have h7:y<79 := by
    by_contra ng
    exact ad 0 (Nat.zero_le _) (deposit 0 79 79 79 473700 17300 77 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))
  have ys:y<79:=by omega
  have xs:x<79:=by omega
  have ticket (a d u:ℕ) (ca:a<79) (cd:d<79) (s:57≤a+d) (h:Admissible 3 28 a d u) :
      Panel92 tableRayZ3N28E1888T57 d u := by
    by_cases q0:d≤22
    · exact ⟨(22,1297),by decide,q0,clip92 h 1297 (deposit 35 0 78 22 11200 46600 33 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q1:d≤27
    · exact ⟨(27,1003),by decide,q1,clip92 h 1003 (deposit 30 23 78 27 481300 9700 9 false bank2868 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q2:d≤37
    · exact ⟨(37,592),by decide,q2,clip92 h 592 (deposit 20 28 78 37 480700 10300 23 false bank2880 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q3:d≤61
    · exact ⟨(61,520),by decide,q3,clip92 h 520 (deposit 0 38 78 61 479300 11700 45 false bank2892 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    by_cases q4:d≤78
    · exact ⟨(78,256),by decide,q4,clip92 h 256 (deposit 0 62 78 78 475700 15300 65 false bank2916 (by decide) (by omega) (by omega) (by intro _;constructor <;>omega) (by decide +kernel))⟩
    omega
  exact pair92 (ticket _ _ _ ys xs (by omega) rev) (ticket _ _ _ xs ys low ad) low high (by decide +kernel)

end Research6966.AxisWitness89.Ray90
end
