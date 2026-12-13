import ProximityPrize.SubmissionBinaryLower.TerminalCycleLocator6437
import ProximityPrize.SubmissionBinaryLower.AlphaWallGlobal6436
import ProximityPrize.SubmissionBinaryLower.Terminal512Cut6436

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
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 445000)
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
    WallRows6436 degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree : ℚ) - ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℚ)) := by
  have all := native_terminal_wall1_window_global_6436 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn
  have hj := A.locator_height_le_6422 B bn width j J e gPow dPow
  obtain ⟨low, high, ld, _, split⟩ := native_locator_exact_split j hj
  have deg := A.locator_degree_exact_6422 B j J e gPow dPow low high ld split
  have lb : 2 * 2^j + 4 * B.den.natDegree ≤ (alphaY (C A.eta) B.num B.den).natDegree := by
    rw [deg]
    exact le_max_left _ _
  unfold WallRows6436
  by_cases lo : j ≤ 7
  · have range : Window6436.low.bound ((2^j : ℕ) : ℤ) := by
      have js : j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
      rcases js with rfl|rfl|rfl|rfl <;> simp [Window6436.bound]
    refine Or.inl ⟨?_, all _ range (fun h => by cases h)⟩
    have h16 : (16:ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) level
    have lim : 4 * B.den.natDegree + 32 ≤ (alphaY (C A.eta) B.num B.den).natDegree := by omega
    exact_mod_cast lim
  by_cases eq : j = 8
  · subst j
    have hg : Window6436.fallback.bound ((2^8 : ℕ) : ℤ) := by simp [Window6436.bound]
    have hs : Window6436.sharp.bound ((2^8 : ℕ) : ℤ) := by simp [Window6436.bound]
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, all _ hg (fun h => by cases h),
      all _ hs (fun h => by cases h)⟩))
    · have lim : 4 * B.den.natDegree + 512 ≤ (alphaY (C A.eta) B.num B.den).natDegree := by
        norm_num at lb
        omega
      exact_mod_cast lim
    · by_cases hi : 1024 ≤ (alphaY (C A.eta) B.num B.den).natDegree
      · right
        exact_mod_cast hi
      left
      have dend : B.den.natDegree = 256 * e.natDegree := by rw [dPow,natDegree_pow]; rfl
      rw [dend, show (2:ℕ)^(8+2) = 1024 by decide, show 2 * (2:ℕ)^8 = 512 by decide] at deg
      have l := le_trans (le_max_left _ _) (le_of_eq deg.symm)
      have r := le_trans (le_max_right _ _) (le_of_eq deg.symm)
      have d0 : B.den.natDegree = 0 := by omega
      have yd : (alphaY (C A.eta) B.num B.den).natDegree = 512 := by omega
      exact ⟨by exact_mod_cast d0,by exact_mod_cast yd⟩
  have h9 : 9 ≤ j := by omega
  have h512 : (512:ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) h9
  by_cases hi : 2048 ≤ (alphaY (C A.eta) B.num B.den).natDegree
  · have range : Window6436.high.bound ((2^j : ℕ) : ℤ) := by
      unfold Window6436.bound
      exact_mod_cast h512
    refine Or.inr (Or.inl ⟨?_, ?_, all _ range (fun h => by cases h)⟩)
    · have lim : 4 * B.den.natDegree + 1024 ≤ (alphaY (C A.eta) B.num B.den).natDegree := by omega
      exact_mod_cast lim
    · exact_mod_cast hi
  have eq : j=9 := by
    by_contra bad
    have h10 : 10 ≤ j := by omega
    have h1024 : (1024:ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) h10
    omega
  subst j
  obtain ⟨ed, yd, cut⟩ := A.terminal_locator_512_cut B J e gPow dPow (by omega)
  have d0 : B.den.natDegree=0 := by rw [dPow, natDegree_pow, ed, Nat.mul_zero]
  let Y₂ := alphaY (C A.eta) B.num B.den
  have src : Ndom * e^2048 = C (A.gamma^4) * Y₂ + J^2048 := by
    have loc : Ndom * B.den ^ 4 = (C A.gamma)^4 * Y₂ + (A.secondG B)^4 := B.locator
    rw [gPow,dPow,← pow_mul,← pow_mul] at loc
    rw [map_pow]
    exact loc
  have cut' := Cycle.locator J Y₂ e (A.gamma^4) src yd (pow_ne_zero 4 A.gamma_ne) en ed cut
  refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, all .special (by simp [Window6436.bound])
    (fun _ => ⟨d0,cut'⟩)⟩))
  · exact_mod_cast d0
  · exact_mod_cast yd

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
