import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

set_option maxHeartbeats 42000000

theorem g_bound47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6)) : 72*(x 4+x 5)+100*x 6 ≤ 507000 := by
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> linarith

theorem g_wide47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) : 286000 ≤ z := by
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> linarith

theorem terminal_leading_cap47 (input : NativeInputs A r) (zero : A.secondPhi B = 0)
    (short39 : 1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ)) ≤ 299825000+1195*(D.n3:ℤ))
    (tight42 : 1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ)) ≤ 301000000+1142*(D.n3:ℤ)) :
    terminalPrices (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) ∨
      (((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ) ≤ 306000) ∧ D.n0+D.n1 ≤ 7152 ∧ D.n3 ≤ 5070 ∧
       286000 ≤ (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree) := by
  rcases terminal_leading_reduction47 input zero short39 tight42 with price|branch
  · exact Or.inl price
  by_cases cheap : 277188 ≤ evenObjective47 (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ)
  · exact Or.inl (Or.inr (Or.inr cheap))
  right
  obtain ⟨ri,cor,le,proof⟩ := branch
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have bound := g_bound47 rows hz hshort htight ri cor le proof
  have intbound : 72*((D.n0:ℤ)+(D.n1:ℤ))+100*(D.n3:ℤ) ≤ 507000 := by
    apply (Int.cast_le (R:=ℚ)).mp
    simp only [terminalCoordinates] at bound
    push_cast at bound ⊢
    exact bound
  have w := g_wide47 rows hz hshort htight ri cor le proof (lt_of_not_ge cheap)
  refine ⟨by omega, by omega, by omega, ?_⟩
  exact_mod_cast w

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
