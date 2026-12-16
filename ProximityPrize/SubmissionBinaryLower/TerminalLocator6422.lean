import ProximityPrize.SubmissionBinaryLower.LocatorSpectrum6422
import ProximityPrize.SubmissionBinaryLower.NativeAlphaDerivativeCap6407
import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogCoordinates6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6422Locator
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

theorem vanishing_between_powers (h : K[X]) (j i : ℕ)
    (hi : 0 < i) (hlt : i < 2^j) : (h^(2^j)).coeff i = 0 := by
  have eq : h = ∑ n ∈ h.support, monomial n (h.coeff n) := h.sum_monomial_eq.symm
  rw [eq, sum_pow_char_pow, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n _
  have ne : n * 2^j ≠ i := by
    by_cases z : n=0
    · simpa [z] using hi.ne
    have := Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero z)
    omega
  rw [monomial_pow, coeff_monomial]
  simp [Ne.symm ne]

private theorem low_degree (f low high : K[X]) (j : ℕ) (hj : j ≤ 19)
    (spec : allCoeffs f) (lin : IsLinearized f)
    (small : 0 < low.natDegree ∧ low.natDegree < 2^(j+2))
    (split : f = low+high^(2^(j+2))) : low.natDegree = 2^(j+1) := by
  have hc (i : ℕ) (hi : 0 < i) (hlt : i < 2^(j+2)) : f.coeff i = low.coeff i := by
    rw [split, coeff_add, vanishing_between_powers _ _ _ hi hlt, add_zero]
  apply le_antisymm
  · have nz : f.coeff low.natDegree ≠ 0 := by
      rw [hc _ small.1 small.2]
      exact leadingCoeff_ne_zero.mpr (fun z => small.1.ne' (by rw [z, natDegree_zero]))
    obtain ⟨n, hn⟩ := lin _ nz
    have ht := small.2
    rw [hn] at ht ⊢
    have hle := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp ht
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have nz := spec (j+1) (by omega)
    rw [hc _ (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega))] at nz
    exact le_natDegree_of_ne_zero nz

theorem native_locator_exact_split (j : ℕ) (hj : j ≤ 19) : ∃ low high : K[X],
    low.natDegree = 2^(j+1) ∧ high.derivative.natDegree ≤ 0 ∧ Ndom=low+high^(2^(j+2)) := by
  obtain ⟨low, high, lo, hi, d, split⟩ := native_locator_power_split (j+2) (by omega)
  have lin : IsLinearized Ndom := Eq.mp (congrArg IsLinearized subDomPoly_21)
    (subDomPoly_linearized_and_coeff1 21 le_rfl).1
  exact ⟨low, high, low_degree Ndom low high j hj locator_coeff_ne lin ⟨lo, hi⟩ split, d, split⟩

private theorem source_exact (j : ℕ) (M low high a e source : K[X]) (en : e≠0)
    (ld : low.natDegree = 2^(j+1)) (split : M=low+high^(2^(j+2)))
    (eq : source=M*e^(2^(j+2))+a^(2^(j+2))) :
    source.natDegree = max (2^(j+1)+2^(j+2)*e.natDegree)
      (2^(j+2)*(a+high*e).natDegree) := by
  let u := low*e^(2^(j+2))
  let v := (a+high*e)^(2^(j+2))
  have lt : (2:ℕ)^(j+1) < 2^(j+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0 < (2:ℕ)^(j+1) := by positivity
  have ln : low ≠ 0 := fun z => pos.ne (by rw [← ld, z, natDegree_zero])
  have du : u.natDegree=2^(j+1)+2^(j+2)*e.natDegree := by
    unfold u
    rw [natDegree_mul ln (pow_ne_zero _ en), natDegree_pow, ld]
  have dv : v.natDegree=2^(j+2)*(a+high*e).natDegree := natDegree_pow _ _
  have form : source=u+v := by
    rw [eq,split]
    unfold u v
    rw [add_pow_char_pow _ _ 2 (j+2), mul_pow]
    ring
  have diff : u.natDegree≠v.natDegree := by
    intro h
    have he := congrArg (fun n : ℕ => n%(2^(j+2))) h
    rw [du,dv,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,Nat.mul_mod_right] at he
    exact pos.ne' he
  rw [form, ← du, ← dv]
  rcases lt_or_gt_of_ne diff with h|h
  · rw [natDegree_add_eq_right_of_natDegree_lt h, max_eq_right h.le]
  · rw [natDegree_add_eq_left_of_natDegree_lt h, max_eq_left h.le]

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem locator_height_le_6422 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (bn : D.gj 1≠0) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<447200)
    (j : ℕ) (a e : K[X]) (gd : A.secondG B = a ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j)) :
    j ≤ 19 := by
  have dg := (A.second_G_degree B bn width).2
  rw [gd, ed, natDegree_pow, natDegree_pow] at dg
  have hf : 2^j * (a.natDegree-e.natDegree) = 524288 := by
    rw [Nat.mul_sub, dg]
    omega
  have bound : (2:ℕ)^j ≤ 2^19 :=
    Nat.le_of_dvd (by decide : 0 < 524288) ⟨_,hf.symm⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp bound

theorem locator_degree_exact_6422 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (a e : K[X]) (gd : A.secondG B = a ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j))
    (low high : K[X]) (ld : low.natDegree = 2^(j+1)) (split : Ndom=low+high^(2^(j+2))) :
    (alphaY (C A.eta) B.num B.den).natDegree =
      max (2 * 2^j + 4 * B.den.natDegree) (2^(j+2)*(a+high*e).natDegree) := by
  let H := (2 : ℕ) ^ j
  let Y₁ := alphaY (C A.eta) B.num B.den
  let source := (C A.gamma) ^ 4 * Y₁
  have en : e ≠ 0 := fun z => B.den_ne (by rw [ed, z, zero_pow (by positivity)])
  have Y_ne : Y₁ ≠ 0 := (alphaY_separable (c := C A.eta) B.coprime).ne_zero
  have sd : source.natDegree = Y₁.natDegree := by
    unfold source
    rw [natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne, natDegree_pow, natDegree_C]
    omega
  have powEq : (2 : ℕ) ^ (j + 2) = H * 4 := by
    unfold H
    rw [pow_add]
    rfl
  have eq : source = Ndom * e ^ (2 ^ (j + 2)) + a ^ (2 ^ (j + 2)) := by
    have loc : Ndom * B.den ^ 4 = source + (A.secondG B) ^ 4 := B.locator
    rw [gd, ed, ← pow_mul, ← pow_mul, ← powEq] at loc
    linear_combination -loc - (a ^ (2 ^ (j + 2))) * CharTwo.two_eq_zero (R := K[X])
  have deg := source_exact j Ndom low high a e source en ld split eq
  have de : 2^(j+1)+2^(j+2)*e.natDegree = 2*2^j + 4*B.den.natDegree := by
    rw [ed, natDegree_pow, pow_succ, powEq]
    unfold H
    ring
  rw [sd, de] at deg
  exact deg

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 500000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem terminal_locator_height_6422 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (bn : D.gj 1 ≠ 0)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 447200)
    (j : ℕ) (a e : K[X]) (gd : A.secondG B = a ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j)) :
    2 * terminalCoordinates A B r 18 + 2 * (2:ℚ)^j ≤ terminalCoordinates A B r 15 := by
  have hj := A.locator_height_le_6422 B bn width j a e gd ed
  obtain ⟨low, high, ld, _, split⟩ := native_locator_exact_split j hj
  have deg := A.locator_degree_exact_6422 B j a e gd ed low high ld split
  have lb : 2 * 2^j + 4 * B.den.natDegree ≤ (alphaY (C A.eta) B.num B.den).natDegree := by
    rw [deg]
    exact le_max_left _ _
  have odd := congrArg spatialDegree B.odd_eq
  have dn : planeMap B.den ≠ 0 :=
    (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at odd
  have o := congrArg (fun n : ℤ => (n : ℚ)) odd
  have y := congrArg (fun n : ℤ => (n : ℚ)) (A.second_layer_degree_eq B)
  have lower : 2 * (2:ℚ)^j + 4 * (B.den.natDegree : ℚ) ≤
      ((alphaY (C A.eta) B.num B.den).natDegree : ℚ) := by exact_mod_cast lb
  change 2 * (spatialDegree (rationalOdd A.layer.next) : ℚ) + 2 * (2:ℚ)^j ≤
    (spatialDegree A.layer.next : ℚ)
  push_cast at o y
  linarith only [lower, o, y]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
