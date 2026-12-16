import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430
import ProximityPrize.SubmissionBinaryLower.GroupOfGGlobal45
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
import ProximityPrize.SubmissionBinaryLower.GroupOfE45Psi128Big
import ProximityPrize.SubmissionBinaryLower.GroupOfEAccount45

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

attribute [local irreducible] Ndom

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_terminal_wall1_rows_global_6436
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 471100)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
    (hdr : rationalDerivative root ≠ 0)
    (hRn : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom ≠ 0) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nOne : ℚ := (D.n1 : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    WallRows45 (B6407LowTangent.nativeDegreeOne D) degR zDen degK degU degY nLow nOne nThree := by
  have all (t : Point39.Window) (range : t.bound ((2^j:ℕ):ℤ))
      (tnsp : t≠.sp)
      (hrange : t=.h512 → ((2^j:ℕ):ℤ)=512 ∨ 1024≤((2^j:ℕ):ℤ)) :
      let degR : ℚ := spatialDegree R
      let zDen : ℚ := (B.den.natDegree : ℤ)
      let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
      let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
      let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
      let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
      let nOne : ℚ := (D.n1 : ℤ)
      let nThree : ℚ := (D.n3 : ℤ)
      WallRows45 (B6407LowTangent.nativeDegreeOne D) degR zDen degK degU degY nLow nOne nThree := by
    unfold WallRows45
    by_cases g45 : FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root
    · by_cases s45 : FifthJet.Trial.ZeroE45 (J.map jK) (e.map jK) root
      · rcases native_terminal_wall1_window_global_E45 Point39.checkedBookE45
          data 1 1 one_ne_zero one_ne_zero (freeSupport48 data) p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en df gPow dPow
          C₄ root cPow ratioPow hdr hRn t range tnsp hrange s45 with hp48|hg48
        · exact Or.inr (Or.inr hp48)
        · left; simpa only [Polynomial.natDegree_one,Nat.cast_zero] using (GrowsMove48.pe hg48)
      rcases native_terminal_wall1_window_global_P45 data 1 1 one_ne_zero one_ne_zero (freeSupport48 data) p0 bn qn p2 q2 r2 Tn norm
        width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
        t range tnsp hrange g45 s45 with hp48|hg48
      · exact Or.inr (Or.inl hp48)
      · left; simpa only [Polynomial.natDegree_one,Nat.cast_zero] using (GrowsMove48.pe hg48)
    exact Or.inl (native_terminal_wall1_window_global_G45 data p0 bn qn p2 q2 r2 Tn norm
      width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
      t range tnsp hrange g45)
  by_cases hj4 : j=4
  · subst j
    exact all .h16 (by simp [Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
  by_cases hj5 : j=5
  · subst j
    exact all .h32 (by simp [Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
  by_cases hj6 : j=6
  · subst j
    exact all .h64 (by simp [Point39.Window.bound]) (fun h => by cases h) (fun h => by cases h)
  by_cases mid : j≤8
  · have range : Point39.Window.h128.bound ((2^j:ℕ):ℤ) := by
      have h : j=7 ∨ j=8 := by omega
      rcases h with rfl|rfl <;> simp [Point39.Window.bound]
    exact all _ range (fun h => by cases h) (fun h => by cases h)
  have h9 : 9 ≤ j := by omega
  have h512 : (512:ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) h9
  have range : Point39.Window.h512.bound ((2^j : ℕ) : ℤ) := by
    unfold Point39.Window.bound
    exact_mod_cast h512
  refine all _ range (fun h => by cases h) ?_
  intro _
  by_cases hj9 : j=9
  · left; subst j; norm_num
  right
  have h1024 : (1024:ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10≤ j)
  exact_mod_cast h1024

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
