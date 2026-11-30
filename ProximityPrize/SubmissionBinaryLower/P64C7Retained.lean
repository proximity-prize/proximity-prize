import ProximityPrize.SubmissionBinaryLower.P64C7Step
import ProximityPrize.SubmissionBinaryLower.P64C6Bessel
set_option Elab.async false

-- merged module P64C7Scale
section Merged_P64C7Scale
set_option Elab.async false

/-!
# Integral scaling of the residual auxiliary dimension

The local rank bound has an explicit quadratic leading term and a linear
remainder. A positive leading surplus supplies arbitrarily large valid scales.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Scale

open P64C6Boxes

def quadraticCost (h q d μ E σ : ℕ) : ℕ :=
  σ * (h - μ) * E + (d - q * μ) * σ * σ

def linearCost (h q μ ν E σ : ℕ) : ℕ :=
  σ * (h + q * μ * ν + q * μ * μ) + μ * μ * E

theorem upper_scaled (T h q d μ ν E σ : ℕ) :
    P64C7Counts.upper (T * σ) h q d μ ν (T * E) =
      T ^ 2 * quadraticCost h q d μ E σ + T * linearCost h q μ ν E σ := by
  unfold P64C7Counts.upper quadraticCost linearCost
  ring

theorem exists_dimension_scale (D q d h μ ν U E σ T₀ : ℕ)
    (hU : 0 < U) (hE : 0 < E) (hσ : 0 < σ)
    (hlead : quadraticCost h q d μ E σ < h * U * E) :
    ∃ T : ℕ, T₀ ≤ T ∧ 0 < T ∧ μ ≤ T * σ ∧ ν ≤ T * σ ∧
      P64C7Counts.upper (T * σ) h q d μ ν (T * E) <
        (auxiliary D (T * U) q (T * E) h).card := by
  let A := quadraticCost h q d μ E σ
  let B := linearCost h q μ ν E σ
  let L := h * U * E
  let K := h * h * (D * E + q * U)
  have hAL : (A : ℤ) < L := by exact_mod_cast hlead
  obtain ⟨T, hT, hTpos, hgap⟩ := P64C6Scale.exists_large_scale A L (B + K) 0
    (T₀ + h * D + q * h + μ + ν + 1) hAL
  have hTU : h * D ≤ T * U := by
    have hm := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hU)
    omega
  have hTE : q * h ≤ T * E := by
    have hm := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hE)
    omega
  have hTs : T ≤ T * σ := by simpa using Nat.mul_le_mul_left T (Nat.succ_le_of_lt hσ)
  have hrect : (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) =
      (T : ℤ) ^ 2 * L - T * K + q * (h : ℤ) ^ 3 * D := by
    rw [Nat.cast_sub hTU, Nat.cast_sub hTE]
    dsimp [L, K]
    push_cast
    ring
  have hnum : (P64C7Counts.upper (T * σ) h q d μ ν (T * E) : ℤ) <
      (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) := by
    rw [upper_scaled, hrect]
    have hp : (0 : ℤ) ≤ q * (h : ℤ) ^ 3 * D := by positivity
    push_cast at hgap ⊢
    change (T : ℤ) ^ 2 * A + T * B < _
    nlinarith
  refine ⟨T, by omega, hTpos, by omega, by omega, ?_⟩
  have hl : (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) ≤
      (auxiliary D (T * U) q (T * E) h).card := by
    exact_mod_cast auxiliary_lower D (T * U) q (T * E) h
  exact_mod_cast hnum.trans_le hl

end P64C7Scale
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Scale

-- merged module P64C7Bessel
section Merged_P64C7Bessel
set_option Elab.async false

/-!
# An integral weighted order bound for residual auxiliaries

The denominator-clearing constant is symbolic. Arbitrarily large integral
scales remove the fixed resultant cost by a finite contradiction.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Bessel

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Finite P64C6Bessel
  P64C7Scale BCHKSSubstitutionVanish

variable {F ι : Type*} [Field F] [Fintype ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

theorem weighted_orders_le (R : Tri) (hirr : Irreducible R)
    (D w q d U E σ C ν : ℕ) (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (ω : ι ↪ F) (y : ι → F[X]) (i : ι) (hy : (y i).natDegree ≤ q)
    (R'' : Polynomial (Polynomial F))
    (hR0 : (lineShift R (ω i) (y i)).map (Polynomial.constantCoeff (R := Polynomial F)) =
      Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) (hμh : lineOrd R (ω i) (y i) ≤ R.natDegree)
    (hqd : q * lineOrd R (ω i) (y i) ≤ d)
    (hU : 0 < U) (hE : 0 < E) (hC : 0 < C) (hσU : U < σ)
    (hlead : quadraticCost R.natDegree q d (lineOrd R (ω i) (y i)) E σ <
      R.natDegree * U * E)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (a : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hμ : ∀ z ∈ S, ∀ j ∈ A z, 1 ≤ lineOrd R (ω j) (y j))
    (hmatch : ∀ z ∈ S, ∀ j ∈ A z, (P z).eval (ω j) = (y j).eval z)
    (hmiss : ∀ z ∈ S, (P z).eval (ω i) ≠ (y i).eval z)
    (hslope : ∀ z ∈ S, 2 * (a z : ℤ) * normalDefect R ω y (A z) w D ≤ C * ((σ : ℤ) - U)) :
    ∑ z ∈ S, a z ≤ R.natDegree * C * E := by
  classical
  let μ := lineOrd R (ω i) (y i)
  have hscaled : quadraticCost R.natDegree q d μ (C * E) (C * σ) <
      R.natDegree * (C * U) * (C * E) := by
    have he : quadraticCost R.natDegree q d μ (C * E) (C * σ) =
        C ^ 2 * quadraticCost R.natDegree q d μ E σ := by
      unfold quadraticCost
      ring
    rw [he]
    have hh := Nat.mul_lt_mul_of_pos_left hlead (show 0 < C ^ 2 by positivity)
    convert hh using 1 <;> ring
  let B := (R.natDegree - 1) * d
  obtain ⟨T, hTB, hT, hμs, hνs, hdim⟩ := exists_dimension_scale D q d R.natDegree μ ν
    (C * U) (C * E) (C * σ) (B + 1) (Nat.mul_pos hC hU) (Nat.mul_pos hC hE)
    (Nat.mul_pos hC (by omega)) hscaled
  let m := T * ∑ z ∈ S, a z
  have hN : ∀ z ∈ S, 0 ≤ normalDefect R ω y (A z) w D := by
    intro z hz
    exact normal_defect_nonneg R (P z) z D w hRw (hP z hz) (hderiv z hz) ω y (A z)
      (fun j => lineOrd R (ω j) (y j)) (fun j _ => ordGE_lineOrd R (ω j) (y j)) (hmatch z hz)
  have hc := P64C7Step.forced_orders_of_dimension R hirr D w (T * (C * U)) q (T * (C * E)) d m
    (T * (C * σ)) ν hRw hRyz ω y i hy R'' hR0 hu hμh hμs hνs hqd hdim S P A
    (fun z => T * a z) hP hcurve hderiv (fun z hz => ?_) hμ hmatch hmiss (fun z hz ρ hρ => ?_)
  · rw [← Finset.mul_sum] at hc
    change T * (∑ z ∈ S, a z) ≤ B + R.natDegree * (T * (C * E)) at hc
    rw [show R.natDegree * (T * (C * E)) = T * (R.natDegree * C * E) by ring] at hc
    by_contra hn
    have hstep : R.natDegree * C * E + 1 ≤ ∑ z ∈ S, a z := by omega
    have hmul := Nat.mul_le_mul_left T hstep
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · have hsingle : a z ≤ ∑ z ∈ S, a z := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz
    have hh := Nat.mul_le_mul_left T hsingle
    dsimp [m]
    omega
  · have he : ((T * (C * σ) : ℕ) : ℤ) - (T * (C * U) : ℕ) =
        (T : ℤ) * C * ((σ : ℤ) - U) := by push_cast; ring
    rw [he]
    exact scaled_forcing (normalDefect R ω y (A z) w D) ((σ : ℤ) - U)
      C T (a z) ρ (hN z hz) (sub_pos.mpr (by exact_mod_cast hσU))
      hC hT (hslope z hz) hρ

end P64C7Bessel
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Bessel

-- merged module P64C7Slice
section Merged_P64C7Slice
set_option Elab.async false

/-!
# The local slice at an irreducible factor

The slice is nonzero at every horizontal coordinate. Removing its lowest
power of the vertical variable gives the hypotheses used by DLT.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Slice

open Polynomial P64LineOrder P64C7Auxiliary

variable {F : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

theorem exists_slice (R : Tri) (hirr : Irreducible R) (hh : 1 ≤ R.natDegree)
    (x : F) (y : F[X]) :
    ∃ (ν : ℕ) (R'' : Polynomial (Polynomial F)), ν ≤ R.natDegree ∧
      (lineShift R x y).map (Polynomial.constantCoeff (R := Polynomial F)) =
        Polynomial.X ^ ν * R'' ∧ R''.coeff 0 ≠ 0 := by
  let Q := (lineShift R x y).map (Polynomial.constantCoeff (R := Polynomial F))
  have heq : Q = (evalXAt R x).comp (Polynomial.X + Polynomial.C y) := by
    refine Polynomial.ext_iff.2 fun b => ?_
    simpa [Q, Polynomial.coeff_zero_eq_eval_zero] using lineShift_coeff_zero R x y b
  have hQ : Q ≠ 0 := by
    rw [heq]
    exact comp_X_add_C_ne_zero_iff.mpr (evalXAt_ne_zero_of_irreducible hirr hh x)
  have hd : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr (fun _ hj => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj)
  obtain ⟨R'', hR''⟩ := hd
  refine ⟨Q.natTrailingDegree, R'', ?_, hR'', ?_⟩
  · exact Q.natTrailingDegree_le_natDegree.trans
      (Polynomial.natDegree_map_le.trans (lineShift_degree_le R x y))
  · have hc := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ
    have he := congrArg (fun G : Polynomial (Polynomial F) => G.coeff Q.natTrailingDegree) hR''
    simp only [Polynomial.coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at he
    rwa [← he]

end P64C7Slice
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Slice

-- merged module P64C7Parameters
section Merged_P64C7Parameters
set_option Elab.async false

/-!
# Integer choices for the two single-line bounds

Using `d` in place of `d-q*mu` absorbs rounding and includes the zero-defect
case. Each side costs at most `5*C*h^2*d` after clearing `2*N` denominators.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Parameters

def negativeParameter (h d μ : ℕ) : ℕ := 4 * h * d / μ + 1

def positiveParameter (h q d μ : ℕ) : ℕ := 2 * h * d / (h - μ) + 2 * q * h + 1

lemma negative_above (h d μ : ℕ) (hμ : 0 < μ) :
    4 * h * d < μ * negativeParameter h d μ := by
  exact Nat.lt_mul_div_succ _ hμ

lemma positive_above (h q d μ : ℕ) (hμ : μ < h) :
    2 * h * d < (h - μ) * positiveParameter h q d μ := by
  have hh := Nat.lt_mul_div_succ (2 * h * d) (Nat.sub_pos_of_lt hμ)
  exact hh.trans_le (Nat.mul_le_mul_left _ (by unfold positiveParameter; omega))

lemma positive_weight (h q d μ : ℕ) : q * (2 * h) < positiveParameter h q d μ := by
  calc q * (2 * h) = 2 * q * h := by ring
    _ ≤ 2 * h * d / (h - μ) + 2 * q * h := Nat.le_add_left _ _
    _ < positiveParameter h q d μ := Nat.lt_succ_self _

theorem negative_leading (h q d μ : ℕ) (hh : 0 < h) (hμ : 0 < μ) (hμh : μ ≤ h) :
    P64C7Scale.quadraticCost h q d μ (negativeParameter h d μ) (2 * h) <
      h * (2 * h - μ) * negativeParameter h d μ := by
  have he := negative_above h d μ hμ
  have hm := Nat.sub_add_cancel hμh
  have hu : 2 * h - μ + μ = 2 * h := Nat.sub_add_cancel (by omega)
  have hq : d - q * μ ≤ d := Nat.sub_le _ _
  have hdiff : P64C7Scale.quadraticCost h q d μ (negativeParameter h d μ) (2 * h) +
      h * μ * negativeParameter h d μ =
      h * (2 * h - μ) * negativeParameter h d μ + 4 * h * h * (d - q * μ) := by
    unfold P64C7Scale.quadraticCost
    nlinarith only [congrArg (fun t : ℕ => 2 * h * t * negativeParameter h d μ) hm,
      congrArg (fun t : ℕ => h * t * negativeParameter h d μ) hu]
  have heh := Nat.mul_lt_mul_of_pos_left he hh
  have hqh := Nat.mul_le_mul_left (4 * h * h) hq
  nlinarith

theorem positive_leading (h q d μ : ℕ) (hh : 0 < h) (hμ : μ < h) :
    P64C6Scale.quadraticCost q d (positiveParameter h q d μ) (2 * h) μ <
      6 * (h : ℤ) * (h + μ) * positiveParameter h q d μ := by
  have he : 2 * (h : ℤ) * d < ((h : ℤ) - μ) * positiveParameter h q d μ := by
    have hn := positive_above h q d μ hμ
    zify [hμ.le] at hn
    exact hn
  have hm := mul_lt_mul_of_pos_left he (show 0 < 6 * (h : ℤ) by positivity)
  unfold P64C6Scale.quadraticCost
  push_cast
  have hp : (0 : ℤ) ≤ 12 * h ^ 2 * q * μ := by positivity
  nlinarith

theorem negative_numerical (h d μ : ℕ) (hμh : μ ≤ h) (hd : 1 ≤ d) :
    μ * negativeParameter h d μ ≤ 5 * h * d := by
  have he := Nat.mul_div_le (4 * h * d) μ
  have hm := Nat.mul_le_mul_left h hd
  unfold negativeParameter
  rw [Nat.mul_add, Nat.mul_one]
  nlinarith only [he, hm, hμh]

theorem positive_numerical (h q d μ : ℕ) (hqh : q * h ≤ d) (hd : 1 ≤ d) :
    (h - μ) * positiveParameter h q d μ ≤ 5 * h * d := by
  have he := Nat.mul_div_le (2 * h * d) (h - μ)
  have ht : h - μ ≤ h := Nat.sub_le _ _
  have hm := Nat.mul_le_mul ht hqh
  have hd' := Nat.mul_le_mul_left h hd
  unfold positiveParameter
  nlinarith

end P64C7Parameters
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Parameters

-- merged module P64C7SingleLine
section Merged_P64C7SingleLine
set_option Elab.async false

/-!
# The two single-line weighted estimates

Matched curves use the flat auxiliary and missing curves use the residual
auxiliary. The weights clear `2*N` symbolically, including all rounding costs.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7SingleLine

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Bessel
  P64C7Parameters BCHKSSubstitutionVanish

variable {F ι : Type*} [Field F] [Fintype ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

theorem missing_bound (R : Tri) (hirr : Irreducible R) (hh : 1 ≤ R.natDegree)
    (D w q d C : ℕ) (hd : 1 ≤ d) (hqh : q * R.natDegree ≤ d) (hC : 0 < C)
    (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (ω : ι ↪ F) (y : ι → F[X]) (i : ι) (hy : (y i).natDegree ≤ q)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (τ : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hμ : ∀ z ∈ S, ∀ j ∈ A z, 1 ≤ lineOrd R (ω j) (y j))
    (hmatch : ∀ z ∈ S, ∀ j ∈ A z, (P z).eval (ω j) = (y j).eval z)
    (hmiss : ∀ z ∈ S, (P z).eval (ω i) ≠ (y i).eval z)
    (hτ : ∀ z ∈ S, 2 * (τ z : ℤ) * normalDefect R ω y (A z) w D ≤ C) :
    ∑ z ∈ S, τ z * lineOrd R (ω i) (y i) ^ 2 ≤ 5 * C * R.natDegree ^ 2 * d := by
  classical
  let h := R.natDegree
  let μ := lineOrd R (ω i) (y i)
  change ∑ z ∈ S, τ z * μ ^ 2 ≤ 5 * C * h ^ 2 * d
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  have hμpos : 0 < μ := Nat.pos_of_ne_zero hμ0
  have hμh : μ ≤ h := lineOrd_le_natDegree_of_irreducible hirr hh (ω i) (y i)
  have hqd : q * μ ≤ d := (Nat.mul_le_mul_left q hμh).trans hqh
  obtain ⟨ν, R'', _, hR0, hu⟩ := P64C7Slice.exists_slice R hirr hh (ω i) (y i)
  let E := negativeParameter h d μ
  have hc := P64C7Bessel.weighted_orders_le R hirr D w q d (2 * h - μ) E (2 * h) (C * μ) ν
    hRw hRyz ω y i hy R'' hR0 hu hμh hqd (by omega) (by exact Nat.succ_pos _)
    (Nat.mul_pos hC hμpos) (by omega) (negative_leading h q d μ (by omega) hμpos hμh)
    S P A (fun z => τ z * μ ^ 2) hP hcurve hderiv hμ hmatch hmiss (fun z hz => ?_)
  · have hn := negative_numerical h d μ hμh hd
    apply hc.trans
    calc h * (C * μ) * E = (C * h) * (μ * E) := by ring
      _ ≤ (C * h) * (5 * h * d) := Nat.mul_le_mul_left _ hn
      _ = _ := by ring
  · have he : ((2 * h : ℕ) : ℤ) - (2 * h - μ : ℕ) = μ := by
      rw [Nat.cast_sub (by omega : μ ≤ 2 * h)]
      omega
    rw [he]
    have ht := mul_le_mul_of_nonneg_right (hτ z hz) (show 0 ≤ (μ : ℤ) ^ 2 by positivity)
    push_cast
    nlinarith only [ht]

theorem matched_bound (R : Tri) (hirr : Irreducible R) (hh : 1 ≤ R.natDegree)
    (D w q d C : ℕ) (hd : 1 ≤ d) (hqh : q * R.natDegree ≤ d) (hC : 0 < C)
    (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ j, (y j).natDegree ≤ q) (i : ι)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (τ : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hμ : ∀ z ∈ S, ∀ j ∈ A z, 1 ≤ lineOrd R (ω j) (y j))
    (hmatch : ∀ z ∈ S, ∀ j ∈ A z, (P z).eval (ω j) = (y j).eval z)
    (hi : ∀ z ∈ S, i ∈ A z)
    (hτ : ∀ z ∈ S, 2 * (τ z : ℤ) * normalDefect R ω y (A z) w D ≤ C) :
    ∑ z ∈ S, τ z * (R.natDegree - lineOrd R (ω i) (y i)) ^ 2 ≤
      5 * C * R.natDegree ^ 2 * d := by
  classical
  let h := R.natDegree
  let μ := lineOrd R (ω i) (y i)
  change ∑ z ∈ S, τ z * (h - μ) ^ 2 ≤ 5 * C * h ^ 2 * d
  have hμh : μ ≤ h := lineOrd_le_natDegree_of_irreducible hirr hh (ω i) (y i)
  by_cases hfull : μ = h
  · simp [hfull]
  have hμlt : μ < h := by omega
  let σ : ι → ℕ := fun j => if j = i then 2 * h else 0
  let U := h + μ
  let E := positiveParameter h q d μ
  have hσ : ∀ j, q * σ j < E := by
    intro j
    by_cases hj : j = i
    · simpa [σ, hj] using positive_weight h q d μ
    · simp only [σ, if_neg hj, Nat.mul_zero]
      exact Nat.succ_pos _
  have hlead : (∑ j, P64C6Scale.quadraticCost q d E (σ j) (lineOrd R (ω j) (y j))) <
      6 * (h : ℤ) * U * E := by
    have he : (∑ j, P64C6Scale.quadraticCost q d E (σ j) (lineOrd R (ω j) (y j))) =
        P64C6Scale.quadraticCost q d E (2 * h) μ := by
      have ht : ∀ j, P64C6Scale.quadraticCost q d E (σ j) (lineOrd R (ω j) (y j)) =
          if j = i then P64C6Scale.quadraticCost q d E (2 * h) μ else 0 := by
        intro j
        by_cases hj : j = i <;> simp [σ, hj, μ, P64C6Scale.quadraticCost]
      simp_rw [ht]
      simp
    rw [he]
    exact positive_leading h q d μ (by omega) hμlt
  have hb : ∀ z ∈ S, bias σ (A z) U = (h - μ : ℕ) := by
    intro z hz
    have hs : ∑ j ∈ A z, σ j = 2 * h := by simp [σ, hi z hz]
    have hs' : ∑ j ∈ A z, (σ j : ℤ) = 2 * h := by exact_mod_cast hs
    unfold bias
    rw [hs', Nat.cast_sub hμh]
    dsimp [U]
    push_cast
    ring
  have hc := P64C6Bessel.weighted_orders_le R hirr D w q d U E (C * (h - μ)) hRw hRyz
    ω y hy σ (by dsimp [U, h]; omega) (by exact Nat.succ_pos _)
    (Nat.mul_pos hC (Nat.sub_pos_of_lt hμlt)) hσ hlead S P A
    (fun z => τ z * (h - μ) ^ 2) hP hcurve hderiv hμ hmatch (fun z hz => ?_) (fun z hz => ?_)
  · have hn := positive_numerical h q d μ hqh hd
    apply hc.trans
    calc h * (C * (h - μ)) * E = (C * h) * ((h - μ) * E) := by ring
      _ ≤ (C * h) * (5 * h * d) := Nat.mul_le_mul_left _ hn
      _ = _ := by ring
  · rw [hb z hz]
    exact_mod_cast Nat.sub_pos_of_lt hμlt
  · rw [hb z hz]
    have ht := mul_le_mul_of_nonneg_right (hτ z hz)
      (show 0 ≤ ((h - μ : ℕ) : ℤ) ^ 2 by positivity)
    push_cast
    nlinarith only [ht]

end P64C7SingleLine
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7SingleLine

-- merged module P64C7Aggregate
section Merged_P64C7Aggregate
set_option Elab.async false

/-!
# Summing the single-line estimates

The mass is the sum of squared deviations of line orders from agreement.
Matched and missing curves partition each single-line contribution.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Aggregate

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Bessel
  P64C7SingleLine BCHKSSubstitutionVanish

variable {F ι : Type*} [Field F] [Fintype ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

noncomputable def mass (h : ℕ) (μ : ι → ℕ) (A : Finset ι) : ℕ := by
  classical
  exact ∑ i, if i ∈ A then (h - μ i) ^ 2 else μ i ^ 2

theorem weighted_mass_le (R : Tri) (hirr : Irreducible R) (hh : 1 ≤ R.natDegree)
    (D w q d C : ℕ) (hd : 1 ≤ d) (hqh : q * R.natDegree ≤ d) (hC : 0 < C)
    (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ j, (y j).natDegree ≤ q)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (τ : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hμ : ∀ z ∈ S, ∀ j ∈ A z, 1 ≤ lineOrd R (ω j) (y j))
    (hmatch : ∀ z ∈ S, ∀ j, j ∈ A z ↔ (P z).eval (ω j) = (y j).eval z)
    (hτ : ∀ z ∈ S, 2 * (τ z : ℤ) * normalDefect R ω y (A z) w D ≤ C) :
    ∑ z ∈ S, τ z * mass R.natDegree (fun i => lineOrd R (ω i) (y i)) (A z) ≤
      10 * C * R.natDegree ^ 2 * Fintype.card ι * d := by
  classical
  let μ : ι → ℕ := fun i => lineOrd R (ω i) (y i)
  have hline : ∀ i, (∑ z ∈ S, τ z *
      (if i ∈ A z then (R.natDegree - μ i) ^ 2 else μ i ^ 2)) ≤
        10 * C * R.natDegree ^ 2 * d := by
    intro i
    let Sm := S.filter fun z => i ∈ A z
    let Su := S.filter fun z => i ∉ A z
    have hm := matched_bound R hirr hh D w q d C hd hqh hC hRw hRyz ω y hy i
      Sm P A τ (fun z hz => hP z (Finset.mem_filter.mp hz).1)
      (fun z hz => hcurve z (Finset.mem_filter.mp hz).1)
      (fun z hz => hderiv z (Finset.mem_filter.mp hz).1)
      (fun z hz => hμ z (Finset.mem_filter.mp hz).1)
      (fun z hz j hj => (hmatch z (Finset.mem_filter.mp hz).1 j).mp hj)
      (fun _ hz => (Finset.mem_filter.mp hz).2)
      (fun z hz => hτ z (Finset.mem_filter.mp hz).1)
    have hu := missing_bound R hirr hh D w q d C hd hqh hC hRw hRyz ω y i (hy i)
      Su P A τ (fun z hz => hP z (Finset.mem_filter.mp hz).1)
      (fun z hz => hcurve z (Finset.mem_filter.mp hz).1)
      (fun z hz => hderiv z (Finset.mem_filter.mp hz).1)
      (fun z hz => hμ z (Finset.mem_filter.mp hz).1)
      (fun z hz j hj => (hmatch z (Finset.mem_filter.mp hz).1 j).mp hj)
      (fun z hz he => (Finset.mem_filter.mp hz).2 ((hmatch z (Finset.mem_filter.mp hz).1 i).mpr he))
      (fun z hz => hτ z (Finset.mem_filter.mp hz).1)
    have he : (∑ z ∈ S, τ z * (if i ∈ A z then (R.natDegree - μ i) ^ 2 else μ i ^ 2)) =
        (∑ z ∈ Sm, τ z * (R.natDegree - μ i) ^ 2) + (∑ z ∈ Su, τ z * μ i ^ 2) := by
      simp only [Sm, Su, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp_all
    rw [he]
    dsimp only [μ]
    nlinarith only [hm, hu]
  simp only [mass, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _ : ι, 10 * C * R.natDegree ^ 2 * d := Finset.sum_le_sum (fun i _ => hline i)
    _ = _ := by simp; ring

/-- A matched nonfull line makes the normal defect strictly positive. -/
theorem positive_defect (R : Tri) (hirr : Irreducible R) (hh : 1 ≤ R.natDegree)
    (D w q d : ℕ) (hd : 1 ≤ d) (hqh : q * R.natDegree ≤ d)
    (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ j, (y j).natDegree ≤ q)
    (z : F) (P : F[X]) (A : Finset ι) (hP : P.natDegree ≤ D)
    (hcurve : triEval R z P = 0) (hderiv : derivativeAlong R P z ≠ 0)
    (hμ : ∀ j ∈ A, 1 ≤ lineOrd R (ω j) (y j))
    (hmatch : ∀ j ∈ A, P.eval (ω j) = (y j).eval z)
    (i : ι) (hi : i ∈ A) (hnotfull : lineOrd R (ω i) (y i) < R.natDegree) :
    0 < normalDefect R ω y A w D := by
  classical
  by_contra hn
  have hn' : normalDefect R ω y A w D ≤ 0 := le_of_not_gt hn
  let M := 5 * R.natDegree ^ 2 * d + 1
  have hc := matched_bound R hirr hh D w q d 1 hd hqh (by norm_num) hRw hRyz ω y hy i
    ({z} : Finset F) (fun _ => P) (fun _ => A) (fun _ => M)
    (fun _ _ => hP) (fun v hv => by simpa [Finset.mem_singleton.mp hv] using hcurve)
    (fun v hv => by simpa [Finset.mem_singleton.mp hv] using hderiv) (fun _ _ => hμ)
    (fun v hv => by simpa [Finset.mem_singleton.mp hv] using hmatch)
    (fun _ _ => hi) (fun _ _ => ?_)
  · simp only [Finset.sum_singleton, mul_one] at hc
    have ht : 1 ≤ (R.natDegree - lineOrd R (ω i) (y i)) ^ 2 := by
      have hs := Nat.sub_pos_of_lt hnotfull
      nlinarith
    have hm := Nat.mul_le_mul_left M ht
    dsimp [M] at hc hm
    nlinarith
  · have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * (M : ℤ) by positivity) hn'
    omega

end P64C7Aggregate
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Aggregate

-- merged module P64C7Mass
section Merged_P64C7Mass
set_option Elab.async false

/-!
# The mass identity and its lower bound

The profile hypothesis is homogeneous in the factor and line orders. This
allows the same statement to be retained through Frobenius descent.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Mass

open P64C7Aggregate

variable {ι : Type*} [Fintype ι]

theorem mass_identity (h : ℕ) (μ : ι → ℕ) (A : Finset ι) (hμ : ∀ i, μ i ≤ h) :
    (mass h μ A : ℤ) = (h : ℤ) ^ 2 * A.card - 2 * h * (∑ i ∈ A, (μ i : ℤ)) +
      ∑ i, (μ i : ℤ) ^ 2 := by
  classical
  have ht : ∀ i, ((if i ∈ A then (h - μ i) ^ 2 else μ i ^ 2 : ℕ) : ℤ) =
      (if i ∈ A then (h : ℤ) ^ 2 - 2 * h * μ i else 0) + (μ i : ℤ) ^ 2 := by
    intro i
    by_cases hi : i ∈ A
    · simp only [if_pos hi, Nat.cast_pow, Nat.cast_sub (hμ i)]
      ring
    · simp [hi]
  simp only [mass, Nat.cast_sum, ht, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem defect_identity (μ : ι → ℕ) (A : Finset ι) (w D : ℕ)
    (hμ : ∀ i ∈ A, 1 ≤ μ i) :
    (w : ℤ) - D - ∑ i ∈ A, ((μ i - 1 : ℕ) : ℤ) =
      (w : ℤ) - D - (∑ i ∈ A, (μ i : ℤ)) + A.card := by
  have he : (∑ i ∈ A, ((μ i - 1 : ℕ) : ℤ)) = (∑ i ∈ A, (μ i : ℤ)) - A.card := by
    calc _ = ∑ i ∈ A, ((μ i : ℤ) - 1) := Finset.sum_congr rfl (fun i hi => by
          simp [Nat.cast_sub (hμ i hi)])
      _ = _ := by simp [Finset.sum_sub_distrib]
  rw [he]
  ring

/-- The protected profile bound leaves a factor of two in the mass per normal defect. -/
theorem mass_lower (h w N : ℕ) (μ : ι → ℕ) (A : Finset ι)
    (hh : 3 ≤ h) (hμh : ∀ i, μ i ≤ h) (hμ : ∀ i ∈ A, 1 ≤ μ i)
    (hcard : 1482911 ≤ A.card) (hsupport : w < ∑ i ∈ A, μ i)
    (hN : (N : ℤ) = (w : ℤ) - 1048575 - ∑ i ∈ A, ((μ i - 1 : ℕ) : ℤ))
    (hprofile : 2 * (h : ℤ) * w - h ^ 2 * 1048575 - (∑ i, (μ i : ℤ) ^ 2) ≤
      65536 * h ^ 2) :
    h ^ 2 * (2 * N) ≤ 4 * mass h μ A := by
  have hm := mass_identity h μ A hμh
  have hN' : (N : ℤ) = (w : ℤ) - 1048575 - (∑ i ∈ A, (μ i : ℤ)) + A.card :=
    hN.trans (by simpa only [Nat.cast_ofNat] using defect_identity μ A w 1048575 hμ)
  have hs : (w : ℤ) < ∑ i ∈ A, (μ i : ℤ) := by exact_mod_cast hsupport
  have ha : (1482911 : ℤ) ≤ A.card := by exact_mod_cast hcard
  have hh' : (3 : ℤ) ≤ h := by exact_mod_cast hh
  have hn : (N : ℤ) ≤ (A.card : ℤ) - 1048575 := by omega
  have hcoeff : (0 : ℤ) ≤ 3 * h ^ 2 - 8 * h := by nlinarith
  have h1 := mul_nonneg hcoeff (sub_nonneg.mpr hn)
  have h2 := mul_le_mul_of_nonneg_left (show (262144 : ℤ) ≤ (A.card : ℤ) - 1048575 by omega)
    (sq_nonneg (h : ℤ))
  have h3 : (0 : ℤ) ≤ h ^ 2 * N := by positivity
  have he : (mass h μ A : ℤ) =
      ((h : ℤ) ^ 2 - 2 * h) * ((A.card : ℤ) - 1048575) + 2 * h * N -
        (2 * h * w - h ^ 2 * 1048575 - (∑ i, (μ i : ℤ) ^ 2)) := by
    nlinarith only [hm, congrArg (fun t : ℤ => 2 * h * t) hN']
  have ht : (h : ℤ) ^ 2 * (2 * N) ≤ 4 * mass h μ A := by nlinarith only [he, h1, h2, h3, hprofile]
  exact_mod_cast ht

end P64C7Mass
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Mass

-- merged module P64C7Retained
section Merged_P64C7Retained
set_option Elab.async false

/-!
# Counting retained curves from their profile

Every retained curve has positive normal defect. Clearing all `2*N`
denominators by a finite product combines the mass bounds over the field.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Retained

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Bessel
  P64C7Aggregate BCHKSSubstitutionVanish

variable {F ι : Type*} [Field F] [Fintype ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

theorem card_le (R : Tri) (hirr : Irreducible R) (hh : 3 ≤ R.natDegree)
    (w q d : ℕ) (hd : 1 ≤ d) (hqh : q * R.natDegree ≤ d)
    (hRw : wd R 1048575 ≤ w) (hRyz : WtLE 0 q 1 d R)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ j, (y j).natDegree ≤ q)
    (hprofile : 2 * (R.natDegree : ℤ) * w - R.natDegree ^ 2 * 1048575 -
      (∑ i, (lineOrd R (ω i) (y i) : ℤ) ^ 2) ≤ 65536 * R.natDegree ^ 2)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ 1048575)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hμ : ∀ z ∈ S, ∀ j ∈ A z, 1 ≤ lineOrd R (ω j) (y j))
    (hmatch : ∀ z ∈ S, ∀ j, j ∈ A z ↔ (P z).eval (ω j) = (y j).eval z)
    (hproper : ∀ z ∈ S, ∃ i ∈ A z, lineOrd R (ω i) (y i) < R.natDegree)
    (hcard : ∀ z ∈ S, 1482911 ≤ (A z).card)
    (hsupport : ∀ z ∈ S, w < ∑ i ∈ A z, lineOrd R (ω i) (y i)) :
    S.card ≤ 40 * Fintype.card ι * d := by
  classical
  let h := R.natDegree
  let μ : ι → ℕ := fun i => lineOrd R (ω i) (y i)
  let N : F → ℕ := fun z => (normalDefect R ω y (A z) w 1048575).toNat
  have hN : ∀ z ∈ S, 0 < normalDefect R ω y (A z) w 1048575 := by
    intro z hz
    obtain ⟨i, hi, hin⟩ := hproper z hz
    exact positive_defect R hirr (by omega) 1048575 w q d hd hqh hRw hRyz ω y hy z (P z) (A z)
      (hP z hz) (hcurve z hz) (hderiv z hz) (hμ z hz)
      (fun j hj => (hmatch z hz j).mp hj) i hi hin
  have hNeq : ∀ z ∈ S, (N z : ℤ) = normalDefect R ω y (A z) w 1048575 :=
    fun z hz => Int.toNat_of_nonneg (hN z hz).le
  have hNp : ∀ z ∈ S, 0 < N z := by
    intro z hz
    have he := hNeq z hz
    have hp := hN z hz
    omega
  let C := ∏ z ∈ S, (2 * N z)
  let τ : F → ℕ := fun z => C / (2 * N z)
  have hC : 0 < C := Finset.prod_pos (fun z hz => Nat.mul_pos (by norm_num) (hNp z hz))
  have hτeq : ∀ z ∈ S, 2 * τ z * N z = C := by
    intro z hz
    have hdvd : 2 * N z ∣ C := Finset.dvd_prod_of_mem (fun z => 2 * N z) hz
    have he := Nat.mul_div_cancel' hdvd
    change 2 * (C / (2 * N z)) * N z = C
    nlinarith only [he]
  have hτ : ∀ z ∈ S, 2 * (τ z : ℤ) * normalDefect R ω y (A z) w 1048575 ≤ C := by
    intro z hz
    rw [← hNeq z hz]
    exact_mod_cast (hτeq z hz).le
  have hc := weighted_mass_le R hirr (by omega) 1048575 w q d C hd hqh hC hRw hRyz
    ω y hy S P A τ hP hcurve hderiv hμ hmatch hτ
  have hμh : ∀ i, μ i ≤ h := fun i => lineOrd_le_natDegree_of_irreducible hirr (by omega) (ω i) (y i)
  have hpoint : ∀ z ∈ S, C * h ^ 2 ≤ 4 * (τ z * mass h μ (A z)) := by
    intro z hz
    have hl := P64C7Mass.mass_lower h w (N z) μ (A z) hh hμh (hμ z hz) (hcard z hz)
      (hsupport z hz) (hNeq z hz) hprofile
    have hm := Nat.mul_le_mul_left (τ z) hl
    have he := congrArg (fun k : ℕ => k * h ^ 2) (hτeq z hz)
    nlinarith only [hm, he]
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hf : (C * h ^ 2) * S.card ≤ (C * h ^ 2) * (40 * Fintype.card ι * d) := by
    change _ ≤ 10 * C * h ^ 2 * Fintype.card ι * d at hc
    nlinarith only [hc, hs]
  exact Nat.le_of_mul_le_mul_left hf (Nat.mul_pos hC (pow_pos (by dsimp [h]; omega) 2))

end P64C7Retained
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C7Retained
