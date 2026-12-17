import ProximityPrize.SubmissionBinaryLower.G48NTime
import ProximityPrize.SubmissionBinaryLower.G48NLow
import ProximityPrize.SubmissionBinaryLower.G48NHigh
import ProximityPrize.SubmissionBinaryLower.G48NDen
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

theorem core_leading48 (input : NativeInputs A r) (zero : A.secondPhi B = 0)
    (short39 : 1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ)) ≤ 301747000+1195*(D.n3:ℤ))
    (tight42 : 1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ)) ≤ 303021000+1142*(D.n3:ℤ)) 
    (no:¬terminalPrices (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ)) :
    Core48 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) ∧
    Core48.still (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) := by
  obtain ⟨cor,proof⟩:=(terminal_leading_reduction47 input zero short39 tight42).resolve_left no
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 301747000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 303021000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  exact ⟨⟨rows,hz,hshort,htight,cor,
    lt_of_not_ge (fun h=>no (Or.inr (Or.inr h))),lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
    lt_of_not_ge (fun h=>no (Or.inl h))⟩,proof⟩

theorem terminal_leading_cap47 (input : NativeInputs A r) (zero : A.secondPhi B = 0)
    (short39 : 1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ)) ≤ 301747000+1195*(D.n3:ℤ))
    (tight42 : 1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ)) ≤ 303021000+1142*(D.n3:ℤ)) :
    terminalPrices (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ) ∨
      (((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ) ≤ 309000) ∧ D.n0+D.n1 ≤ 7200 ∧ D.n3 ≤ 6100 ∧
       265000 ≤ (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree) := by
  by_cases price:terminalPrices (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ)
  · exact Or.inl price
  obtain ⟨c,u⟩:=core_leading48 input zero short39 tight42 price
  have t:=c.Time u
  have lo:=c.Low u
  have hi:=c.High u
  have den:=c.Den u
  simp only [terminalCoordinates] at t lo hi
  right
  refine ⟨?_,?_,?_,by exact_mod_cast den⟩
  · apply (Int.cast_le (R:=ℚ)).mp
    push_cast at t ⊢
    exact t
  · exact (show D.n0+D.n1≤7200 by exact_mod_cast lo).trans (by decide)
  · exact (show D.n3≤6100 by exact_mod_cast hi).trans (by decide)

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
