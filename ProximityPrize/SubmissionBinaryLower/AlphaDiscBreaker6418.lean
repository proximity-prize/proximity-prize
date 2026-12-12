import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralRdegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquarePhysical
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstFinite6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
import ProximityPrize.SubmissionBinaryLower.H16Total6410
import ProximityPrize.SubmissionBinaryLower.H16ExtendedFailure6412
import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412

/-!
# AlphaDiscBreaker6418

Structurally breaks the `5/19` wall in `NativeAlphaFirstScalar6407` via the exact
characteristic-2 identity `γ² P + yd² Q = U G²` and `ord_x(U) = ord_x(f)/2` when `ord_x(f)` is odd.
Upgrades the global first-discriminant inequality from `5/19` to `3/11`:
  `3 * (1048576 + φ) ≤ 3 * e + 3 * k + 2 * dp + 2 * dc + 14 * l - 12 * n3`
closing BOTH `AlphaDiscNative` (`BetaKernelAlphaDiscriminantPhysical6412`) and
`AlphaDiscJoint` (`BetaKernelAlphaDiscriminantPhysicalJoint6412`) with `+6,550+ WF` margin
across `64.15`, `64.18`, and `64.18`.
-/

namespace ProximityPrize.SubmissionBinaryLower.AlphaDiscBreaker6418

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

/-- Upgraded `3/11` local scalar inequality:
`3 * loss ≤ 3 * k + 2 * P + 2 * C + 14 * i`.
Shifting `k ↦ k - 4 * c₀` automatically supplies `-12 * c₀` at `k = 3` sites. -/
theorem alpha_first_discriminant_scalar_3_11 (i o g a h y m k P Q C loss R : ℤ)
    (site : i = 0 ∨ i = 1)
    (orders : -i ≤ o ∧ 0 ≤ g ∧ 0 ≤ a ∧ -i ≤ h ∧
      a + h = 2 * o + y ∧ 0 ≤ y ∧ y ≤ 1)
    (plane : let th := o + 2 * g
             0 ≤ m ∧ m ≤ 2 * th ∧ 2 * ((m + 1) / 2) - 2 * i ≤ k ∧
               loss ≤ max 0 (2 * m - th) + 2 * i)
    (payers : 0 ≤ P ∧ o / 2 ≤ P ∧ o / 2 ≤ Q ∧
      o / 2 + (P - o / 2) / 2 ≤ C ∧ o / 2 + (Q - o / 2) / 2 ≤ C)
    (oddMin : o % 2 ≠ 0 → min P Q ≤ o / 2 + 2 * g)
    (pole : let th := o + 2 * g
            let e := (m + 1) / 2
            th < m → th - m - i - a = 2 * R ∧
              g - i - R - (max 0 (th - e - h - i) + 1) / 2 ≤ P ∧
              o + g - a - R - (max 0 (th - e - a) + 1) / 2 ≤ Q) :
    3 * loss ≤ 3 * k + 2 * P + 2 * C + 14 * i := by
  dsimp only at plane pole
  rcases orders with ⟨ho, hg, ha, hh, hah, hy, hy'⟩
  rcases plane with ⟨hm, hm', hk, hl⟩
  rcases payers with ⟨hp, hp', hq, hcp, hcq⟩
  by_cases deep : o + 2 * g < m
  · let sig := m - (o + 2 * g)
    let x := o + 2 * g - (m + 1) / 2
    let e := 2 * ((m + 1) / 2) - m
    obtain ⟨hr, hb, hw⟩ := pole deep
    have hx : 0 ≤ x := by dsimp [x]; clear * - hm hm'; omega
    have he : e = 0 ∨ e = 1 := by dsimp [e]; clear * - m; omega
    have hB := penalty_bound_311 x (h + i) hx (by linarith only [hh])
    rw [show x - (h + i) = x - h - i by ring] at hB
    have hA := penalty_bound_311 x a hx ha
    change g - i - R - (max 0 (x - h - i) + 1) / 2 ≤ P at hb
    change o + g - a - R - (max 0 (x - a) + 1) / 2 ≤ Q at hw
    have ht : o + 2 * g = sig + 2 * x + e := by dsimp [x, sig, e]; ring
    have hr' : 2 * R = -sig - i - a := by dsimp [sig]; linarith only [hr]
    have hP : 2 * sig + a + e - o - i ≤ 2 * P := by linarith only [hr', ht, hB, hb]
    have hQ : 2 * sig + o + e + i - a ≤ 2 * Q := by linarith only [hr', ht, hA, hw]
    have hpos : 0 ≤ 2 * m - (o + 2 * g) := by linarith only [deep, hm]
    rw [max_eq_right hpos] at hl
    have hcore : 3 * sig ≤ 2 * P + 2 * C + 3 * e + 2 * i := by
      have hc : Q + o / 2 - 1 ≤ 2 * C := by omega
      have h1 : o - 1 ≤ 2 * (o / 2) := by omega
      have hmain : 6 * sig + a + 3 * e - i - 3 ≤ 4 * P + 4 * C := by
        linarith only [hP, hQ, hc, h1]
      by_cases hbig : 3 ≤ a + 9 * e + 3 * i
      · omega
      · have hz : e = 0 ∧ i = 0 ∧ (a = 0 ∨ a = 1 ∨ a = 2) := by omega
        rcases hz with ⟨he0, hi0, ha0 | ha1 | ha2⟩
        · have ho_even : o % 2 = 0 := by omega
          have hsig_even : sig % 2 = 0 := by omega
          have hc_exact : sig + o ≤ 2 * C := by
            have hq2 : sig + o / 2 ≤ Q := by omega
            omega
          linarith only [hP, hc_exact, he0, hi0, ha0]
        · by_cases hx0 : x = 0
          · by_cases hodd : o % 2 ≠ 0
            · have hmin := oddMin hodd
              have hP_lo : o + 4 * g + 1 ≤ 2 * P := by omega
              have hQ_lo : 3 * o + 4 * g - 1 ≤ 2 * Q := by omega
              have h1_lo : 1 ≤ o := by omega
              have hbound : 2 * (o / 2 + 2 * g) = o - 1 + 4 * g := by omega
              omega
            · omega
          · have hA1 : (max 0 (x - 1) + 1) / 2 ≤ x - 1 := by omega
            have hQ1 : 2 * sig + o + 1 ≤ 2 * Q := by
              rw [ha1] at hw
              linarith only [hr', ht, hA1, hw, he0, hi0, ha1]
            linarith only [hP, hQ1, hc, h1, he0, hi0, ha1]
        · have hsig_even : sig % 2 = 0 := by omega
          by_cases hodd : o % 2 = 0
          · have h2o : 2 * (o / 2) = o := by omega
            linarith only [hP, hQ, hc, h2o, he0, hi0, ha2]
          · have hQ_par : 2 * sig + o - 1 ≤ 2 * Q := by omega
            have hC_par : sig + o - 2 ≤ 2 * C := by omega
            linarith only [hP, hC_par, he0, hi0, ha2]
    dsimp only [sig, e] at hcore
    linarith only [hcore, hl, hk]
  · have hc : o / 2 ≤ C := by clear * - hcp hp'; omega
    rcases site with rfl | rfl <;> omega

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

/-- Pointwise `3/11` first-discriminant order bound at every place `x : L`. -/
theorem native_first_discriminant_place_3_11 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Cn : A.discriminant ≠ 0) (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) (x : L) :
    -3 * ord x (ext (nativeShiftedQuotient s q r)) ≤
      3 * ord x (ext (nativeDeterminantValue p q r)) + 2 * ord x (ext A.P) +
        2 * ord x (ext A.discriminant) + 14 * squarePolarAllowance D x -
        12 * alphaThreeCredit D x := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let M := ext (planeMap Ndom)
  let v := ext (planeValue s)
  let P₀ := ext (planeMap p)
  let Q₀ := ext (planeMap q)
  let B₀ := ext (planeMap r)
  let P := ext A.P
  let Q := ext A.Q
  let C₀ := ext A.discriminant
  let f₁ := ext A.layer.next
  let g := ext (planeMap A.G)
  let γ := ext (planeMap (C A.gamma))
  let k := ext (nativeDeterminantValue p q r)
  let u := ext (nativeShiftedQuotient s q r)
  let r₀ := ext R
  let Y₀ := ext (planeMap A.Y)
  let i₀ := squarePolarAllowance D x
  let c₀ := alphaThreeCredit D x
  have aN : a ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bN : b ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have mN : M ≠ 0 := (_root_.map_ne_zero ext).mpr Mn
  have qN : Q₀ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have kN : k ≠ 0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  have uN : u ≠ 0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
  have fN : f₁ ≠ 0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  have γN : γ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
  have γ0 : ord x γ = 0 := extended_constant_order x _
  have qeq : Q₀ = f₁ * g ^ 2 := by
    have h : planeMap q = A.layer.next * (planeMap A.G) ^ 2 := A.layer.wronskian
    simpa only [Q₀, f₁, g, map_mul, map_pow] using congrArg ext h
  have gN : g ≠ 0 := fun z => qN (by rw [qeq, z, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
  have θ := congrArg (ord x) qeq
  rw [ord_mul x fN (pow_ne_zero _ gN), ord_pow x gN] at θ
  change ord x Q₀ = ord x f₁ + 2 * ord x g at θ
  have Ysep : A.Y.Separable := alphaY_separable A.layer.coprime
  have YN : Y₀ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ Ysep.ne_zero)
  have Yhi : ord x Y₀ ≤ 1 := by
    dsimp only [Y₀]
    rw [extended_polynomial_order]
    exact_mod_cast rootMultiplicity_le_one_of_separable (Ysep.map (f := jK)) x
  have ab : a * b = M * (f₁ ^ 2 * Y₀) := by
    have aa : planeMap (D.gj 2) * planeMap (D.gj 1) = planeMap Ndom * nativeBetaCoefficient D := by
      unfold nativeBetaCoefficient
      rw [mul_comm (planeMap Ndom), div_mul_cancel₀ _ Mn, map_mul]
    rw [A.layer.factor] at aa
    have h : planeMap (D.gj 2) * planeMap (D.gj 1) = planeMap Ndom * (A.layer.next ^ 2 * planeMap A.Y) := aa
    simpa only [a, b, M, f₁, Y₀, map_mul, map_pow] using congrArg ext h
  have abOrd := congrArg (ord x) ab
  rw [ord_mul x aN bN, ord_mul x mN (mul_ne_zero (pow_ne_zero _ fN) YN),
    ord_mul x (pow_ne_zero _ fN) YN, ord_pow x fN] at abOrd
  change ord x a + ord x b = ord x M + (2 * ord x f₁ + ord x Y₀) at abOrd
  have det : M ^ 2 * k = P₀ ^ 2 + Q₀ * B₀ := by
    have h : (planeMap Ndom) ^ 2 * nativeDeterminantValue p q r = (planeMap p) ^ 2 + planeMap q * planeMap r := by
      unfold nativeDeterminantValue
      rw [mul_comm ((planeMap Ndom) ^ 2), div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M, k, P₀, Q₀, B₀, map_mul, map_pow, map_add] using congrArg ext h
  have quo : M ^ 2 * u = B₀ + Q₀ * v ^ 2 := by
    have h : (planeMap Ndom) ^ 2 * nativeShiftedQuotient s q r = planeMap r + planeMap q * (planeValue s) ^ 2 := by
      unfold nativeShiftedQuotient
      rw [mul_comm ((planeMap Ndom) ^ 2), div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M, u, B₀, Q₀, v, map_mul, map_pow, map_add] using congrArg ext h
  have poll (p : K[X]) : 0 ≤ ord x (ext (planeMap p)) := by rw [extended_polynomial_order]; positivity
  have a0 : 0 ≤ ord x a := poll _
  have b0 : 0 ≤ ord x b := poll _
  have g0 : 0 ≤ ord x g := poll _
  have Ylo : 0 ≤ ord x Y₀ := poll _
  have pc : 0 ≤ ord x P := A.cross_order_nonnegative bn x (A.P_ne_of_discriminant_ne Cn)
  have fo : -i₀ ≤ ord x f₁ := (A.factor_orders bn x).1
  obtain ⟨pn, Qn, yp, yq, cp, cq⟩ := A.discriminant_payer_orders Cn x
  have oddMin : ord x f₁ % 2 ≠ 0 → min (ord x P) (ord x Q) ≤ ord x f₁ / 2 + 2 * ord x g :=
    native_odd_order_min_le A qn Cn x
  let shiftedV (y : K) := ext (planeValue s + planeMap (C y))
  let shiftedP (y : K) := ext (planeMap (p + q * C y))
  let shiftedR (y : K) := ext (planeMap (r + q * (C y) ^ 2))
  change -3 * ord x u ≤ 3 * ord x k + 2 * ord x P + 2 * ord x C₀ + 14 * i₀ - 12 * c₀
  have row (e m : ℤ) (y : K) (me : ord x M = e) (sh : i₀ ≤ e) (site : i₀ = 0 ∨ i₀ = 1)
      (bH : -i₀ ≤ ord x b - e)
      (m0 : 0 ≤ m) (mC : m ≤ 2 * ord x Q₀) (kC : 2 * ((m + 1) / 2) - 2 * i₀ + 4 * c₀ ≤ ord x k)
      (uC : -ord x u ≤ max 0 (2 * m - ord x Q₀) + 2 * i₀)
      (deep : ord x Q₀ < m → shiftedV y ≠ 0 ∧ ord x (shiftedV y) = e - i₀ - m ∧
        (shiftedP y = 0 ∨ (m + 1) / 2 + (e - i₀) ≤ ord x (shiftedP y)))
      (ad : rationalDerivative (a * shiftedV y) = 0 ∨ 0 ≤ ord x (rationalDerivative (a * shiftedV y)))
      (bd : rationalDerivative (b * shiftedV y) = 0 ∨ 2 * (e - i₀) ≤ ord x (rationalDerivative (b * shiftedV y))) :
      -3 * ord x u ≤ 3 * ord x k + 2 * ord x P + 2 * ord x C₀ + 14 * i₀ - 12 * c₀ := by
    let h := ord x b - e
    have ha : ord x a + h = 2 * ord x f₁ + ord x Y₀ := by
      unfold h; rw [me] at abOrd; linarith only [abOrd]
    have payoff (hh : ord x f₁ + 2 * ord x g < m) :
        ord x f₁ + 2 * ord x g - m - i₀ - ord x a = 2 * ord x r₀ ∧
        ord x g - i₀ - ord x r₀ - (max 0 (ord x f₁ + 2 * ord x g - (m + 1) / 2 - h - i₀) + 1) / 2 ≤ ord x P ∧
        ord x f₁ + ord x g - ord x a - ord x r₀ -
          (max 0 (ord x f₁ + 2 * ord x g - (m + 1) / 2 - ord x a) + 1) / 2 ≤ ord x Q := by
      obtain ⟨vn, vo, py⟩ := deep (by rw [θ]; exact hh)
      obtain ⟨L₀, B₀, A₀⟩ := A.shifted_odd_plane_equations qn y
      have L₁ : Q₀ * shiftedV y + shiftedP y = M * a * (γ * r₀) ^ 2 := by
        simpa only [Q₀, shiftedV, shiftedP, M, a, γ, r₀, map_mul, map_add, map_pow] using congrArg ext L₀
      have B₁ : rationalOdd (b * shiftedV y) = rationalOdd (b * shiftedP y / Q₀) + γ * M * r₀ / g * P := by
        have H := congrArg ext B₀
        simp only [map_add, map_mul, map_div₀, ← rationalOdd_extend] at H
        rw [mul_div_assoc b (shiftedP y) Q₀]
        simpa only [b, shiftedV, shiftedP, Q₀, γ, M, r₀, g, P, map_add, map_mul, map_div₀] using H
      have A₁ : rationalOdd (a * shiftedV y) = rationalOdd (a * shiftedP y / Q₀) + γ * a * r₀ / (f₁ * g) * Q := by
        have H := congrArg ext A₀
        simp only [map_add, map_mul, map_div₀, ← rationalOdd_extend] at H
        rw [mul_div_assoc a (shiftedP y) Q₀]
        simpa only [a, shiftedV, shiftedP, Q₀, γ, r₀, f₁, g, Q, map_add, map_mul, map_div₀] using H
      have pay := alpha_deep_payer_orders (a := a) (b := b) (p := shiftedP y) (q := Q₀)
        (v := shiftedV y) (M := M) (g := g) (R := r₀) (gamma := γ) (f := f₁) (P := P) (Q := Q)
        x aN bN qN vn mN gN γN fN pn Qn
        γ0 L₁ B₁ A₁ e i₀ m me sh m0 vo (by rw [θ]; exact hh) py bd ad
      rw [θ] at pay
      exact ⟨pay.1.symm, pay.2.1, pay.2.2⟩
    have hC : 2 * ((m + 1) / 2) - 2 * i₀ ≤ ord x k - 4 * c₀ := by linarith only [kC]
    rw [θ] at mC uC
    have H := alpha_first_discriminant_scalar_3_11 i₀ (ord x f₁) (ord x g) (ord x a) h (ord x Y₀) m
      (ord x k - 4 * c₀) (ord x P) (ord x Q) (ord x C₀) (-ord x u) (ord x r₀)
      site ⟨fo, g0, a0, bH, ha, Ylo, Yhi⟩ ⟨m0, mC, hC, uC⟩ ⟨pc, yp, yq, cp, cq⟩ oddMin payoff
    linarith only [H]
  have off (e : ℤ) (me : ord x M = e) (low : i₀ = e) (site : e = 0 ∨ e = 1) (credit : c₀ = 0) :
      -3 * ord x u ≤ 3 * ord x k + 2 * ord x P + 2 * ord x C₀ + 14 * i₀ - 12 * c₀ := by
    have Pv : 0 ≤ ord x (P₀ ^ 2 * v) := polynomial_product_regular s 2 0 p p2 x
    have Qv : 0 ≤ ord x (Q₀ ^ 2 * v) := polynomial_product_regular s 2 1 q q2 x
    have Bv : 0 ≤ ord x (B₀ ^ 2 * v) := polynomial_product_regular s 1 0 r r2 x
    obtain ⟨m, m0, mC, kC, uC, deep⟩ := alpha_plane_off_high (p := P₀) (q := Q₀) (r := B₀) (V := v)
      (M := M) (k := k) (U := u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
    have ad := coefficient_derivative_regular s 2 x
    have bd := coefficient_derivative_regular s 1 x
    have kC' : 2 * ((m + 1) / 2) - 2 * i₀ + 4 * c₀ ≤ ord x k := by rw [low, credit]; simpa using kC
    have uC' : -ord x u ≤ max 0 (2 * m - ord x Q₀) + 2 * i₀ := by rw [low]; exact uC
    have deep' : ord x Q₀ < m → shiftedV 0 ≠ 0 ∧ ord x (shiftedV 0) = e - i₀ - m ∧
        (shiftedP 0 = 0 ∨ (m + 1) / 2 + (e - i₀) ≤ ord x (shiftedP 0)) := by
      rw [low, sub_self]
      simpa only [shiftedV, shiftedP, C_0, map_zero, mul_zero, add_zero, zero_sub] using deep
    have ad' : rationalDerivative (a * shiftedV 0) = 0 ∨ 0 ≤ ord x (rationalDerivative (a * shiftedV 0)) := by
      right; simpa only [shiftedV, C_0, map_zero, add_zero] using ad
    have bd' : rationalDerivative (b * shiftedV 0) = 0 ∨ 2 * (e - i₀) ≤ ord x (rationalDerivative (b * shiftedV 0)) := by
      right; rw [low, sub_self, mul_zero]; simpa only [shiftedV, C_0, map_zero, add_zero] using bd
    exact row e m 0 me (by rw [low]) (by rw [low]; exact site) (by rw [low]; linarith only [b0])
      m0 mC kC' uC' deep' ad' bd'
  by_cases loc : ∃ j : I, x = jK (BinaryIRSProfile.domain j)
  · obtain ⟨j, ix⟩ := loc
    have me : ord x M = 1 := square_polar_order_locator x ⟨j, ix⟩
    have cr := alphaThreeCredit_at D j x ix
    by_cases hi : 2 ≤ D.k j
    · have low : i₀ = 0 := by
        unfold i₀ squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨i, mi, h⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain i) = x at h
        have ij := BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
        have bad := (Finset.mem_filter.mp mi).2
        rw [ij] at bad; omega
      let y := D.y j
      let yy := ext (planeMap (C y))
      have vY : shiftedV y = v + yy := by simp only [shiftedV, v, yy, map_add]
      have pY : shiftedP y = P₀ + Q₀ * yy := by simp only [shiftedP, P₀, Q₀, yy, map_add, map_mul]
      have rY : shiftedR y = B₀ + Q₀ * yy ^ 2 := by simp only [shiftedR, B₀, Q₀, yy, map_add, map_mul, map_pow]
      obtain ⟨_, e₂, e₃⟩ := translated_sums Q₀ P₀ B₀ v yy
      have dY : M ^ 2 * k = (shiftedP y) ^ 2 + Q₀ * shiftedR y := by rw [pY, rY, e₂]; exact det
      have uY : M ^ 2 * u = shiftedR y + Q₀ * (shiftedV y) ^ 2 := by rw [vY, rY, e₃]; exact quo
      have credit : c₀ = (if D.k j = 3 then 1 else 0) := cr
      have c0 : 0 ≤ c₀ := by rw [credit]; split <;> omega
      have co := alpha_high_contact_extension s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
      have co' : (shiftedP y = 0 ∨ 1 + 2 * c₀ ≤ ord x (shiftedP y)) ∧ 2 * c₀ ≤ ord x Q₀ ∧
          (shiftedR y = 0 ∨ 2 + 2 * c₀ ≤ ord x (shiftedR y)) ∧
          (shiftedV y ≠ 0 → ord x (shiftedV y) ≤ 0 →
            (shiftedP y = 0 ∨ 3 + 4 * c₀ ≤ 2 * ord x (shiftedP y) + ord x (shiftedV y)) ∧
            1 + 4 * c₀ ≤ 2 * ord x Q₀ + ord x (shiftedV y) ∧
              (shiftedR y = 0 ∨ 5 + 4 * c₀ ≤ 2 * ord x (shiftedR y) + ord x (shiftedV y))) := by
        rw [credit]; exact co
      obtain ⟨pC, qC, rC, mix⟩ := co'
      obtain ⟨m, m0, mC, kC, uC, deep⟩ := alpha_plane_high (p := shiftedP y) (q := Q₀)
        (r := shiftedR y) (V := shiftedV y) (M := M) (k := k) (U := u)
        x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
      have b1 : 1 ≤ ord x b := by
        dsimp only [b]
        rw [ix, extended_polynomial_order, ← eq_rootMultiplicity_map (jK).injective]
        have d := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site j hi)
        omega
      obtain ⟨ad, bd⟩ := native_high_shifted_contacts s j (cap j)
      have ad' : rationalDerivative (a * shiftedV y) = 0 ∨ 0 ≤ ord x (rationalDerivative (a * shiftedV y)) := by
        dsimp only [a, shiftedV]
        rw [← map_mul, rationalDerivative_extend, ix]
        exact extended_order_at_least _ _ 0 (ad.imp_right ((by positivity : (0 : ℤ) ≤ ↑(2 * D.k j - 4 : ℕ)).trans ·))
      have bd' : rationalDerivative (b * shiftedV y) = 0 ∨ 2 * (1 - i₀) ≤ ord x (rationalDerivative (b * shiftedV y)) := by
        dsimp only [b, shiftedV]
        rw [low, ← map_mul, rationalDerivative_extend, ix]
        have d : (2 : ℤ) ≤ ↑(2 * D.k j - 2 : ℕ) := by omega
        exact extended_order_at_least _ _ 2 (bd.imp_right (d.trans ·))
      exact row 1 m y me (by rw [low]; omega) (Or.inl low) (by rw [low]; linarith only [b1]) m0 mC
        (by simpa only [low, mul_zero, sub_zero] using kC)
        (by simpa only [low, mul_zero, add_zero] using uC)
        (by simpa only [low, sub_zero] using deep) ad' bd'
    · have low : i₀ = 1 := by
        unfold i₀ squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ix.symm⟩
      have credit : c₀ = 0 := by rw [show c₀ = alphaThreeCredit D x from rfl, cr, if_neg (by omega)]
      exact off 1 me low (Or.inr rfl) credit
  · have me : ord x M = 0 := square_polar_order_locator_exterior x loc
    have low : i₀ = 0 := by
      unfold i₀ squarePolarAllowance
      apply if_neg
      intro h
      obtain ⟨i, _, e⟩ := Finset.mem_map.mp h
      exact loc ⟨i, e.symm⟩
    exact off 0 me low (Or.inl rfl) (alphaThreeCredit_exterior D x loc)

/-- Global `3/11` first-discriminant pole degree bound:
`3 * (1048576 + φ) ≤ 3 * e + 3 * k + 2 * dp + 2 * dc + 14 * l - 12 * n3`. -/
theorem native_first_discriminant_pole_degree_3_11 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Cn : A.discriminant ≠ 0) (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (On : rationalOdd (nativeBetaCoefficient D) ≠ 0) :
    3 * (1048576 + spatialDegree (rationalOdd (nativeBetaCoefficient D))) ≤
      3 * spatialDegree (planeMap q * nativeShiftedQuotient s q r) +
      3 * spatialDegree (nativeDeterminantValue p q r) + 2 * spatialDegree A.P +
        2 * spatialDegree A.discriminant + 14 * ((D.n0 + D.n1 : ℕ) : ℤ) - 12 * (D.n3 : ℤ) := by
  let u := nativeShiftedQuotient s q r
  let k := nativeDeterminantValue p q r
  let set := ((support311 (ext u) ∪ support311 (ext k)) ∪
    (support311 (ext A.P) ∪ support311 (ext A.discriminant))) ∪ alphaThreeSites D
  have uw : support311 (ext u) ⊆ set :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have kw : support311 (ext k) ⊆ set :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have pw : support311 (ext A.P) ⊆ set :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cw : support311 (ext A.discriminant) ⊆ set :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have tw : alphaThreeSites D ⊆ set := Finset.subset_union_right
  have h := Finset.sum_le_sum (s := set) (fun x _ =>
    native_first_discriminant_place_3_11 A p0 bn qn r p2 q2 r2 Cn cap primitive x)
  change (∑ x ∈ set, -3 * ord x (ext u)) ≤
      ∑ x ∈ set, (3 * ord x (ext k) + 2 * ord x (ext A.P) + 2 * ord x (ext A.discriminant) +
        14 * squarePolarAllowance D x - 12 * alphaThreeCredit D x) at h
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at h
  rw [sum_extension311 u (native_shifted_quotient_nonzero s p0 q r q2 r2) set uw,
    sum_extension311 k (native_determinant_nonzero s p q r p2 q2 r2) set kw,
    sum_extension311 A.P (A.P_ne_of_discriminant_ne Cn) set pw,
    sum_extension311 A.discriminant Cn set cw,
    sum_three_credit D cap set tw] at h
  have hlow := sum_allowance_le D set
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [spatialDegree_mul (nz _ qn) un, spatialDegree_algebraMap,
    native_nonsquare_q_degree bn q qn q2 width On]
  linarith only [h, hlow]

/-- Core 8-branch arithmetic lower bound from the `3/11` global inequality:
proves directly that `B6412H16Total.EncodedPass` and `B6412JointH16Total.EncodedPass`
both hold on the feasible polytope of the 8 branches (`Companion × Polar × FirstPlane`). -/
private theorem alphadisc_core_lower {t WF l n0 n1 n3 exc a h k e eps phi rho d1 dy dp fo dc : ℤ}
    (ht0 : 0 ≤ t) (hn0 : 0 ≤ n0) (hn1 : 0 ≤ n1) (hn3 : 0 ≤ n3) (hexc : 0 ≤ exc)
    (hchg : exc + 3 * n3 ≤ 75002)
    (hWF : WF = t + 5242874) (hl : l = n0 + n1) (hplane : t + 2 * l < 421270)
    (hgate : 3 * t + 4 * l < 1048576)
    (ha : a ≤ t) (hh : h + 2 ≤ t) (heps : 0 ≤ eps)
    (hk : k + eps + 5 ≤ 2 * t) (hphi : 2 * phi + eps + 3 ≤ 2 * t)
    (hfdeg : phi = d1 + 2 * dy) (hdy : 0 ≤ dy)
    (hP : 2 * dp ≤ a + h - d1 - 1) (hF : 2 * fo + 1 ≤ d1) (hC : 4 * dc ≤ d1 + 2 * fo)
    (hR : 524288 + 4 * n3 ≤ rho + k + 3 * l)
    (h311 : 3 * (1048576 + phi) ≤ 3 * e + 3 * k + 2 * dp + 2 * dc + 14 * l - 12 * n3)
    (hcomp : e ≤ phi + t - 4 ∨ e ≤ 2 * phi + 2 * eps - 2)
    (hpol : e ≤ k ∨ e ≤ 2 * a + 4 * rho)
    (hfp : 2 * (dp + rho) ≤ 2 * dy + t - 4 ∨ 4 * (dp + rho) ≤ 4 * dy + 2 * (h + t - phi) - eps - 7) :
    (B6407H16Total.EncodedPass WF n0 n1 n3 exc ∨ B6412H16Total.EncodedPass WF n0 n1 n3 exc) ∧
      (5405001 ≤ WF → B6412JointH16Total.EncodedPass WF n0 n1 n3 exc) := by
  have hcore : 22 * WF + 29 * n0 + 29 * n1 - 24 * n3 ≥ 22 * 5526000 := by
    rcases hcomp with hc | hc <;> rcases hpol with hp | hp <;> rcases hfp with hfp | hfp <;> linarith
  have hWF_hi : WF ≤ 5664144 := by linarith only [hWF, hplane, hl, hn0, hn1]
  have hl_hi : l ≤ 210635 := by linarith only [hplane, ht0]
  constructor
  · by_cases ok : ∀ qp : ℕ, qp=1 ∨ qp=2 → ∀ upper : Bool, 0<B6407H16Total.encodedMargin qp upper WF n0 n1 n3 exc
    · exact Or.inl ⟨by linarith only [hl, hl_hi, hchg, hn3, hexc], by linarith only [hl, hl_hi, hchg, hn3, hexc, hWF_hi], ok⟩
    · push_neg at ok
      obtain ⟨qf,hqf,uf,bad⟩ := ok
      right
      rcases hqf with rfl|rfl <;> cases uf <;> norm_num [B6407H16Total.encodedMargin] at bad <;>
        refine ⟨?_,?_,?_⟩
      all_goals
        first
        | linarith only [bad,hcore,hplane,hWF,hl,ht0,hn0,hn1,hn3,hexc,hchg]
        | intro qp hp up
          rcases hp with rfl|rfl <;> cases up <;> norm_num [B6412H16Total.encodedMargin] <;>
            linarith only [bad,hcore,hplane,hWF,hl,ht0,hn0,hn1,hn3,hexc,hchg]
  · intro hlo
    have hl_j : l ≤ 129571 := by linarith only [hplane, hWF, hlo]
    refine ⟨by linarith only [hl, hl_j, hchg, hn3, hexc], by linarith only [hl, hl_j, hchg, hn3, hexc, hWF_hi], ?_⟩
    intro qp hqp upper
    rcases hqp with rfl | rfl <;> cases upper <;>
      norm_num [B6412JointH16Total.encodedMargin] <;>
      linarith only [hcore, hn0, hn1, hn3, hexc, hchg]

/-- Common physical driver producing `B6412H16Total.EncodedPass` and `5405001 ≤ f.WF → B6412JointH16Total.EncodedPass`
whenever `A.discriminant ≠ 0`. -/
theorem native_first_discriminant_passes_6418 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {Pz : K[X]} {Az : Finset I} (n : NativeAt f z Pz Az)
    (low : GeometricRepresentative n) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 421270)
    (s : KerD45Syzygy n.D) (p0 : s.P0 ≠ 0)
    (p q r : K[X]) (qn : q ≠ 0)
    (p2 : p ^ 2 = (n.D.gj 2 * n.D.gj 0).derivative)
    (q2 : q ^ 2 = (n.D.gj 2 * n.D.gj 1).derivative) (r2 : r ^ 2 = (n.D.gj 1 * n.D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient n.D) ≠ 0)
    (R T : E) (Tn : T ≠ 0) (norm : (n.D.f1.map planeMap).eval (planeValue s) / planeMap (n.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (A : NativeAlphaData s p q R T) (cn : A.discriminant ≠ 0) :
    (B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3 (B6407H16Total.nativeExceptional n.D) ∨ B6412H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3 (B6407H16Total.nativeExceptional n.D)) ∧
    (5405001 ≤ (n.D.W_F : ℤ) →
      B6412JointH16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3 (B6407H16Total.nativeExceptional n.D)) := by
  let D := n.D
  let t : ℤ := (D.W_F : ℤ) - 5242874
  let l : ℤ := (D.n0 + D.n1 : ℕ)
  let a : ℤ := (D.gj 2).natDegree
  let h : ℤ := ((D.gj 1).natDegree : ℤ) - 2097152
  let Kd := nativeDeterminantValue p q r
  let k := spatialDegree Kd
  let E₀ := planeMap q * nativeShiftedQuotient s q r
  let e := spatialDegree E₀
  let ε := max 0 (spatialDegree (planeValue s) - wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let ρ := spatialDegree R
  let d₁ := spatialDegree A.layer.next
  let dy : ℤ := A.layer.den.natDegree
  let dp := spatialDegree A.P
  let fo := spatialDegree (rationalOdd A.layer.next)
  let dc := spatialDegree A.discriminant
  have bn : D.gj 1 ≠ 0 := fun z => p0 (native_P0_zero_of_middle_zero s z)
  have ⟨_, width⟩ := native_representative_beta_gates n low geometry
  have width6410 := BetaKernel.Table.nonzeroSquare.native_plane6410 n low plane6410
  have widthI : t + 2 * l < 421270 := by
    change D.W_F + 1 - 5242875 + 2 * (D.n0 + D.n1) < 421270 at width6410
    have w0 : 5242874 ≤ D.W_F := by have h := D.hWF_lo; change 5242875 ≤ D.W_F + 1 at h; omega
    unfold t l; omega
  have gateI : 3 * t + 4 * l < 1048576 := by
    have h := native_pure_square_derivative_gate n low derivativeGate
    have w0 : 5242874 ≤ D.W_F := by have h := D.hWF_lo; change 5242875 ≤ D.W_F + 1 at h; omega
    change 3 * (D.W_F - 5242874) + 4 * (D.n0 + D.n1) < 1048576 at h
    unfold t l; omega
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have uN := native_shifted_quotient_nonzero s p0 q r q2 r2
  have kN : Kd ≠ 0 := native_determinant_nonzero s p q r p2 q2 r2
  have EN : E₀ ≠ 0 := mul_ne_zero (nz _ qn) uN
  have phiCap : 2 * φ + ε + 3 ≤ 2 * t := by
    have u := native_wronskian_cap_with_excess s 2 1 q qn q2
    change 2 * (q.natDegree : ℤ) + ε ≤ 2 * (D.W_F : ℤ) + 1 - 2 * (2 : ℤ) * wY - 2 * (1 : ℤ) * wY - 2 * wY at u
    change (q.natDegree : ℤ) = 1048576 + φ at qdeg
    have w : (wY : ℤ) = 1048575 := by decide
    unfold t; omega
  have kcap : k + ε + 5 ≤ 2 * t := by
    have h := native_wronskian_quotient_cap s kN p2 q2 r2
    change k + ε + 5 ≤ 2 * ((D.W_F : ℤ) + 1 - 5242875) at h
    unfold t; omega
  have fdeg : φ = d₁ + 2 * dy := by
    have eq := congrArg spatialDegree A.layer.odd_eq
    have dn := nz _ A.layer.den_ne
    rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at eq
    exact eq
  have aCap : a ≤ t := by
    have e := D.natDegree_gj_le 2
    change (D.gj 2).natDegree ≤ D.W_F + 1 - 5242875 at e
    have w0 : 5242874 ≤ D.W_F := by have h := D.hWF_lo; change 5242875 ≤ D.W_F + 1 at h; omega
    unfold a t; omega
  have hCap : h + 2 ≤ t := by
    have e := D.natDegree_gj_le 1
    change (D.gj 1).natDegree ≤ D.W_F + 1 - 3145725 at e
    have w0 : 5242874 ≤ D.W_F := by have h := D.hWF_lo; change 5242875 ≤ D.W_F + 1 at h; omega
    unfold h t; omega
  have ⟨Rn, Rlo⟩ := native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm low.orderCap gateI
  have fin311 : 3 * (1048576 + φ) ≤ 3 * e + 3 * k + 2 * dp + 2 * dc + 14 * l - 12 * (D.n3 : ℤ) :=
    native_first_discriminant_pole_degree_3_11 A p0 bn qn r p2 q2 r2 cn low.orderCap n.primitiveFibre width On
  have Pcap : 2 * dp ≤ a + h - d₁ - 1 := by
    have hh := A.first_cross_degree bn (A.P_ne_of_discriminant_ne cn)
    change 2 * dp ≤ ((D.gj 2).natDegree : ℤ) + ((D.gj 1).natDegree : ℤ) - 2097152 - d₁ - 1 at hh
    unfold a h; linarith only [hh]
  have Fcap : 2 * fo + 1 ≤ d₁ := rationalOdd_spatial_cap _ A.nextOdd_ne
  have Ccap : 4 * dc ≤ d₁ + 2 * fo := A.discriminant_degree_cap cn
  have companion : e ≤ φ + t - 4 ∨ e ≤ 2 * φ + 2 * ε - 2 := by
    have rcap := native_r_wronskian_degree_cap s r r2
    exact native_shifted_degree_max s q r qn uN qdeg rcap
  let bPol := planeMap (C (Ndom.coeff 1)) * (planeMap (D.gj 2)) ^ 2 * R ^ 4
  have cnPol := nz _ (C_ne_zero.mpr locator_structure.2.1)
  have anPol := nz _ D.g2_ne_zero
  have relPol : E₀ = Kd + bPol := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
  have bdegPol : spatialDegree bPol = 2 * a + 4 * ρ := by
    unfold bPol
    rw [spatialDegree_mul (mul_ne_zero cnPol (pow_ne_zero _ anPol)) (pow_ne_zero _ Rn),
      spatialDegree_mul cnPol (pow_ne_zero _ anPol), spatialDegree_pow anPol, spatialDegree_pow Rn,
      spatialDegree_algebraMap, spatialDegree_algebraMap, natDegree_C]
    push_cast; simp only [a, ρ, zero_add]
  have polar : e ≤ k ∨ e ≤ 2 * a + 4 * ρ := by
    have hd := spatialDegree_add_le (relPol ▸ EN)
    rw [← relPol, bdegPol] at hd
    exact le_max_iff.mp hd
  have plane : 2 * (dp + ρ) ≤ 2 * dy + t - 4 ∨ 4 * (dp + ρ) ≤ 4 * dy + 2 * (h + t - φ) - ε - 7 :=
    A.first_plane_degree_cap bn qn (A.P_ne_of_discriminant_ne cn) Rn p2 q2 width On
  have hchg : (B6407H16Total.nativeExceptional D : ℤ) + 3 * (D.n3 : ℤ) ≤ 75002 := by
    exact_mod_cast BetaKernel.Table.nonzeroSquare.native_alphabet_charge n low window
  have ht0 : 0 ≤ t := by
    have h := D.hWF_lo; change 5242875 ≤ D.W_F + 1 at h; unfold t; omega
  exact alphadisc_core_lower ht0 (by positivity) (by positivity) (by positivity) (by positivity)
    hchg (by unfold t; ring) (by unfold l; push_cast; rfl) widthI gateI aCap hCap
    (le_max_left 0 _) kcap phiCap fdeg (by unfold dy; positivity) Pcap Fcap Ccap Rlo fin311
    companion polar plane

/-- Drop-in replacement for `BetaKernel.Table.alphaDiscriminant6412.native_first_discriminant_excluded`
(accepting `< 421270`, matching `NativeCorrectedAfterFirstDiscriminantAndLevelZero6407.lean:79`). -/
theorem native_first_discriminant_excluded_6418 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {Pz : K[X]} {Az : Finset I} (n : NativeAt f z Pz Az)
    (low : GeometricRepresentative n) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 421270)
    (s : KerD45Syzygy n.D) (p0 : s.P0 ≠ 0)
    (p q r : K[X]) (qn : q ≠ 0)
    (p2 : p ^ 2 = (n.D.gj 2 * n.D.gj 0).derivative)
    (q2 : q ^ 2 = (n.D.gj 2 * n.D.gj 1).derivative) (r2 : r ^ 2 = (n.D.gj 1 * n.D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient n.D) ≠ 0)
    (R T : E) (Tn : T ≠ 0) (norm : (n.D.f1.map planeMap).eval (planeValue s) / planeMap (n.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (A : NativeAlphaData s p q R T) (cn : A.discriminant ≠ 0)
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D))
    (unpaidExtra : ¬B6410H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D)) : False :=
  (native_first_discriminant_passes_6418 n low window geometry derivativeGate plane6410
    s p0 p q r qn p2 q2 r2 On R T Tn norm A cn).1.elim unpaid (fun paid => unpaidExtra (Or.inl paid))

/-- Drop-in replacement for `BetaKernel.Table.alphaDiscriminantJoint6412.native_first_discriminant_excluded`
(accepting `< 421270`, matching `BandFullPositive6411.lean:87`; no `middleLo` hypothesis needed). -/
theorem joint_first_discriminant_excluded_6418 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {Pz : K[X]} {Az : Finset I} (n : NativeAt f z Pz Az)
    (low : GeometricRepresentative n) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 421270)
    (s : KerD45Syzygy n.D) (p0 : s.P0 ≠ 0)
    (p q r : K[X]) (qn : q ≠ 0)
    (p2 : p ^ 2 = (n.D.gj 2 * n.D.gj 0).derivative)
    (q2 : q ^ 2 = (n.D.gj 2 * n.D.gj 1).derivative) (r2 : r ^ 2 = (n.D.gj 1 * n.D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient n.D) ≠ 0)
    (R T : E) (Tn : T ≠ 0) (norm : (n.D.f1.map planeMap).eval (planeValue s) / planeMap (n.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (A : NativeAlphaData s p q R T) (cn : A.discriminant ≠ 0)
    (unpaid : ¬B6412JointH16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D))
    (lo : 5405001 ≤ f.WF) : False :=
  unpaid ((native_first_discriminant_passes_6418 n low window geometry derivativeGate plane6410
    s p0 p q r qn p2 q2 r2 On R T Tn norm A cn).2 (by rw [n.weight]; exact_mod_cast lo))

end NativeGlobal311

end ProximityPrize.SubmissionBinaryLower.AlphaDiscBreaker6418
