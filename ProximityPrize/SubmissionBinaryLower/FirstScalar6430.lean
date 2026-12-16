import ProximityPrize.SubmissionBinaryLower.FlatProjection6430
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
set_option Elab.async false

/- The odd-order argument and 3/11 bound are retained from AlphaDiscBreaker6419.
   The second estimate below uses a different combination of the same two payers. -/
namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430

open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

section GenericOddOrder

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)

/-- In characteristic 2 over a perfect field, if `ord x f` is odd then `rationalOdd f ≠ 0`
and `ord x (rationalOdd f) = ord x f / 2` exactly. -/
theorem alpha_odd_order_exact (x : F) {f : E} (fn : f ≠ 0) (hodd : ord x f % 2 ≠ 0) :
    rationalOdd f ≠ 0 ∧ ord x (rationalOdd f) = ord x f / 2 := by
  let U := rationalOdd f
  let ev := rationalEven f
  have un : U ≠ 0 := by
    intro z
    have hf : f = ev ^ 2 := by
      have h := rational_even_add_odd f
      change f = ev ^ 2 + ι (Polynomial.X : F[X]) * U ^ 2 at h
      rw [z, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at h
      exact h
    have evn : ev ≠ 0 := fun e => fn (by rw [hf, e, zero_pow (by decide : (2 : ℕ) ≠ 0)])
    have ho : ord x f = 2 * ord x ev := by rw [hf, ord_pow x evn 2]; norm_num
    omega
  refine ⟨un, ?_⟩
  let s : F := (frobeniusEquiv F 2).symm x
  have hs : s ^ 2 = x := by
    have h := frobenius_apply_frobeniusEquiv_symm F 2 x
    rw [frobenius_def] at h
    exact h
  let E₁ : E := ev + ι (Polynomial.C s) * U
  let Xx : F[X] := Polynomial.X - Polynomial.C x
  have hXx_ne : Xx ≠ 0 := Polynomial.X_sub_C_ne_zero x
  have hXx_ord : ord x (ι Xx) = 1 := by
    rw [ord_algebraMap]
    change (Polynomial.rootMultiplicity x (Polynomial.X - Polynomial.C x) : ℤ) = 1
    rw [Polynomial.rootMultiplicity_X_sub_C]
    simp
  have hιXx_ne : ι Xx ≠ 0 := fun z => hXx_ne
    ((IsFractionRing.injective F[X] E) (by simpa using z))
  let T₁ : E := ι Xx * U ^ 2
  have hT₁_ne : T₁ ≠ 0 := mul_ne_zero hιXx_ne (pow_ne_zero 2 un)
  have hT₁_ord : ord x T₁ = 1 + 2 * ord x U := by
    rw [ord_mul x hιXx_ne (pow_ne_zero 2 un), hXx_ord, ord_pow x un 2]; norm_num
  have hX_split : (Polynomial.X : F[X]) = Xx + Polynomial.C s ^ 2 := by
    dsimp only [Xx]
    rw [← Polynomial.C_pow, hs]
    ring
  have hf_eq : f = E₁ ^ 2 + T₁ := by
    have h := rational_even_add_odd f
    change f = ev ^ 2 + ι (Polynomial.X : F[X]) * U ^ 2 at h
    rw [hX_split, map_add, map_pow] at h
    have hsq : E₁ ^ 2 = ev ^ 2 + (ι (Polynomial.C s)) ^ 2 * U ^ 2 := by
      dsimp only [E₁]
      rw [add_pow_char _ _ 2, mul_pow]
    dsimp only [T₁]
    linear_combination h - hsq
  change ord x U = ord x f / 2
  by_cases hE : E₁ = 0
  · have hft : f = T₁ := by rw [hf_eq, hE, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    rw [hft, hT₁_ord]
    omega
  · have hE2_ne : E₁ ^ 2 ≠ 0 := pow_ne_zero 2 hE
    have hE2_ord : ord x (E₁ ^ 2) = 2 * ord x E₁ := by rw [ord_pow x hE 2]; norm_num
    rcases lt_or_gt_of_ne (show ord x (E₁ ^ 2) ≠ ord x T₁ by omega) with hlt | hgt
    · have ha := (ord_add_of_lt x hE2_ne hT₁_ne hlt).2
      rw [← hf_eq, hE2_ord] at ha
      omega
    · have ha := (ord_add_of_lt x hT₁_ne hE2_ne hgt).2
      rw [add_comm, ← hf_eq, hT₁_ord] at ha
      omega

/-- Exact characteristic-2 identity `γ² P + yd² Q = U G²` yields
`min (ord x P) (ord x Q) ≤ ord x f / 2 + 2 * ord x G` whenever `ord x f` is odd. -/
theorem alpha_odd_order_min_le (x : F) {f V P Q yn yd nu gamma G : E}
    (fn : f ≠ 0) (pn : P ≠ 0) (qn : Q ≠ 0) (gn : gamma ≠ 0) (Gn : G ≠ 0)
    (g0 : ord x gamma = 0) (dy : 0 ≤ ord x yd)
    (Peq : P = rationalOdd f * yn ^ 2 + V * yd ^ 2)
    (Qeq : Q = gamma ^ 2 * V + nu ^ 2 * rationalOdd f)
    (Geq : G = gamma * yn + nu * yd)
    (hodd : ord x f % 2 ≠ 0) :
    min (ord x P) (ord x Q) ≤ ord x f / 2 + 2 * ord x G := by
  obtain ⟨un, hu⟩ := alpha_odd_order_exact x fn hodd
  have hid : rationalOdd f * G ^ 2 = gamma ^ 2 * P + yd ^ 2 * Q := by
    rw [Peq, Qeq, Geq, add_pow_char _ _ 2, mul_pow, mul_pow]
    linear_combination -(gamma ^ 2 * V * yd ^ 2) * CharTwo.two_eq_zero (R := E)
  have hUG_ne : rationalOdd f * G ^ 2 ≠ 0 := mul_ne_zero un (pow_ne_zero 2 Gn)
  have h1 : gamma ^ 2 * P = 0 ∨ ord x P ≤ ord x (gamma ^ 2 * P) := by
    right
    rw [ord_mul x (pow_ne_zero 2 gn) pn, ord_pow x gn, g0]
    omega
  have h2 : yd ^ 2 * Q = 0 ∨ ord x Q ≤ ord x (yd ^ 2 * Q) := by
    by_cases hyn : yd = 0
    · left; rw [hyn, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
    · right
      rw [ord_mul x (pow_ne_zero 2 hyn) qn, ord_pow x hyn]
      omega
  have hlo := general_ord_add_lower x (hid ▸ hUG_ne) h1 h2
  rw [← hid, ord_mul x un (pow_ne_zero 2 Gn), ord_pow x Gn, hu] at hlo
  exact hlo

end GenericOddOrder

section Scalar311

private theorem penalty_bound_311 (x h : ℤ) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    (max 0 (x - h) + 1) / 2 ≤ x := by
  rcases le_total 0 (x - h) with h₁ | h₁
  · rw [max_eq_right h₁]; omega
  · rw [max_eq_left h₁]; omega




end Scalar311

section NativeGlobal311

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p ≠ 0) : planeMap p ≠ 0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom ≠ 0 := nz _ (fun z => by
  have h := locator_degree
  rw [z, natDegree_zero] at h
  omega)

private noncomputable def support311 (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset ∪ (ratModel u).denom.roots.toFinset

private theorem sum_extension311 (u : E) (un : u ≠ 0) (s : Finset L) (h : support311 (ext u) ⊆ s) :
    (∑ x ∈ s, ord x (ext u)) = spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

/-- Native odd-order minimum bound on `NativeAlphaData`:
when `ord x (ext A.layer.next)` is odd,
`min (ord x (ext A.P)) (ord x (ext A.Q)) ≤ ord x (ext A.layer.next)/2 + 2 * ord x (ext (planeMap A.G))`. -/
theorem native_odd_order_min_le {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (qn : q ≠ 0) (Cn : A.discriminant ≠ 0) (x : L)
    (hodd : ord x (ext A.layer.next) % 2 ≠ 0) :
    min (ord x (ext A.P)) (ord x (ext A.Q)) ≤
      ord x (ext A.layer.next) / 2 + 2 * ord x (ext (planeMap A.G)) := by
  let V := rationalEven A.layer.next + planeMap (C A.eta) * planeMap (X : K[X]) * rationalOdd A.layer.next
  let f := ext A.layer.next
  let v := ext V
  let γ := ext (planeMap (C A.gamma))
  let y := ext (planeMap A.layer.num)
  let d := ext (planeMap A.layer.den)
  let nu := ext (planeMap A.nu)
  let g := ext (planeMap A.G)
  have fn : f ≠ 0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  obtain ⟨pn, Qn, _, _, _, _⟩ := A.discriminant_payer_orders Cn x
  have gn : γ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
  have go : ord x γ = 0 := extended_constant_order x _
  have dy : 0 ≤ ord x d := by rw [extended_polynomial_order]; positivity
  have qN : ext (planeMap q) ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have hGdef : A.G = C A.gamma * A.layer.num + A.nu * A.layer.den := by
    unfold NativeAlphaData.G alphaG; exact add_comm _ _
  have Gn : g ≠ 0 := by
    intro z
    have hq : ext (planeMap q) = f * g ^ 2 := by
      have hw : planeMap q = A.layer.next * (planeMap A.G) ^ 2 := A.layer.wronskian
      simpa only [f, g, map_mul, map_pow] using congrArg ext hw
    rw [z, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hq
    exact qN hq
  have Peq : ext A.P = rationalOdd f * y ^ 2 + v * d ^ 2 := by
    have h : A.P = rationalOdd A.layer.next * (planeMap A.layer.num) ^ 2 + V * (planeMap A.layer.den) ^ 2 :=
      odd_mul_alphaY _ _ _ _
    rw [h, map_add, map_mul, map_mul, map_pow, map_pow]
    change ext (rationalOdd A.layer.next) * y ^ 2 + v * d ^ 2 = _
    rw [← rationalOdd_extend]
  have Qeq : ext A.Q = γ ^ 2 * v + nu ^ 2 * rationalOdd f := by
    have h : A.Q = (planeMap (C A.gamma)) ^ 2 * V + (planeMap A.nu) ^ 2 * rationalOdd A.layer.next :=
      alpha_locator_odd A.loc A.layer.next
    rw [h, map_add, map_mul, map_mul, map_pow, map_pow]
    change γ ^ 2 * v + nu ^ 2 * ext (rationalOdd A.layer.next) = _
    rw [← rationalOdd_extend]
  have Geq : g = γ * y + nu * d := by
    simpa only [g, γ, y, nu, d, map_add, map_mul] using congrArg (fun u => ext (planeMap u)) hGdef
  exact alpha_odd_order_min_le x fn pn Qn gn Gn go dy Peq Qeq Geq hodd

end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
