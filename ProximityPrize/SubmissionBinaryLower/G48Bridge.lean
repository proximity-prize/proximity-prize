import ProximityPrize.SubmissionBinaryLower.G48Ledger
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.GInput47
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

open B6407ScaledShearPullback (denominator)
open B6407Prefix.Sphere47 (Tloss47 Tloss47_n Tloss47_t)
set_option maxHeartbeats 42000000

open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
theorem move_core_cap48 (cut T₀ U:K[X]) (cn:cut≠0) (tn:T₀≠0) (un:U≠0)
    (input:NativeInputs A r)
    (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤300469000+1195*(D.n3:ℤ))
    (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤301644000+1142*(D.n3:ℤ))
    (bad:¬CrossObjective6430 D) (zero:A.secondPhi B=0) (moved:∀data:A.TerminalData B r,ChargeSupport47 data cut (T₀^2*U))
    (ix sl : ℕ) (e:JetRoof48 D ix) (si:sl ≤ ix) (es:sl=HeightSlack47 D ix)
    (ht : (denominator (D.gj 2)).natDegree+4*T₀.natDegree ≤ (D.gj 2).natDegree)
    (ha : (D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
    (hb : (D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F)
    (hm : spatialDegree (nativeDeterminantValue p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874))
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 278192000000)
    (small:D.n0+D.n1+D.n3+B6407H16Total.nativeExceptional D≤57222) :
    Ledger48 D T₀ cut.natDegree U.natDegree ix := by
  have no : ¬ terminalPrices (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) := by
    intro obj
    apply bad
    unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂ | h₃
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_move_reduction47 cut (T₀^2*U) cn (mul_ne_zero (pow_ne_zero _ tn) un) moved input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277832 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 300469000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301644000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  rw [natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at proof
  push_cast at proof
  have core:Core48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ):=
    ⟨rows,hz,hshort,htight,ri,cor,le,cheap,lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
      lt_of_not_ge (fun h=>no (Or.inl h))⟩
  have ta:Core48.tail (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree:ℚ) (B6407H16Total.nativeExceptional D):=by
    refine ⟨by positivity,?_⟩
    have c := Int.cast_lt (R:=ℚ).mpr tail
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have mv:Move48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
      (B6407H16Total.nativeExceptional D) cut.natDegree T₀.natDegree U.natDegree ix sl:=
    ⟨core,ta,native_roof_rows48 e data input,by positivity,by positivity,by positivity,
      by positivity,by exact_mod_cast si,
      by simp only [terminalCoordinates];exact_mod_cast ht,
      by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only [xx],
      by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only [xx],
      by simp only [terminalCoordinates];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx,
      proof⟩
  rw [es] at mv
  exact Move48.ledger (by simp [terminalCoordinates]) (by simp [terminalCoordinates]) (by simp [terminalCoordinates]) (by simp [terminalCoordinates]) mv tn (small.trans (by decide))

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
