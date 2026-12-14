import ProximityPrize.SubmissionBinaryLower.P64Strip41
import ProximityPrize.SubmissionBinaryLower.P64C7Retained
set_option Elab.async false
set_option autoImplicit false

/-!
The strip proof supplies the only changed local input, namely the missing-line
dimension estimate. This file carries the bound through the existing C7
residual, forcing and scaling arguments. The ordinary matched-line estimate
uses the original interpolation.
-/

namespace ProximityPrize.SubmissionBinaryLower.P64Strip41
open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Count P64C6Line
  P64C6Finite P64C6Boxes P64C7Auxiliary P64C7Residual BCHKSSubstitutionVanish
  P64C7Truncation P64C7Boxes P64C7Rank Module P64C6Weights P64C6Bessel

variable {F ι : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree
theorem exists_auxiliary (R : Tri) (x : F) (y : F[X]) (D W q e h d s μ ν : ℕ)
    (R'' : Polynomial (Polynomial F)) (hy : y.natDegree ≤ q)
    (hRμ : OrdGE R x y μ)
    (hR0 : (lineShift R x y).map (Polynomial.constantCoeff (R := Polynomial F)) =
      Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) (hY : R.natDegree ≤ h) (hW : WtLE 0 q 1 d R)
    (hμh : μ ≤ h) (hμs : μ ≤ s) (_hνs : ν ≤ s) (_hqd : q * μ ≤ d)
    (hdim : upper s h d μ e < (auxiliary D W q e h).card) :
    ∃ H : Tri, H ≠ 0 ∧ P64Caps.Weighted.weightedSupportDegree H D ≤ W ∧
      H.natDegree < h ∧ WtLE 0 q 1 e H ∧ Residual R H x y s := by
  classical
  let S := lineShift R x y
  let f := (phi S s h q e).comp (restriction x y D W q e h s)
  have hr := rank_upper S s μ h q d e hRμ (by rw [hR0]; exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (by intro h; simp [h] at hu))
    ((lineShift_degree_le R x y).trans hY) (lineShift_weight R x y q d hW hy)
    hμh hμs
  have hf : finrank F (LinearMap.range f) ≤ upper s h d μ e :=
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans hr
  have hk : LinearMap.ker f ≠ ⊥ := by
    intro hz
    have he := f.finrank_range_add_finrank_ker
    rw [hz, finrank_bot, add_zero, finrank_supp] at he
    omega
  obtain ⟨H, hH, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hn' : H.1 ≠ 0 := fun hz => hn (Subtype.ext hz)
  have hc := auxiliary_caps D W q e h hn' H.2
  refine ⟨H.1, hn', hc.1, hc.2.1, hc.2.2, residual_of_mem R H.1 x y s ?_⟩
  have hm : (Polynomial.X : Tri) ^ s * cut (inputBox s h q e) (lineShift H.1 x y) ∈
      residualIdeal s S := by
    change Ideal.Quotient.mkₐ F _ _ = 0 at hH
    rw [Ideal.Quotient.mkₐ_eq_mk] at hH
    exact Ideal.Quotient.eq_zero_iff_mem.mp hH
  obtain ⟨A, hA⟩ := U_pow_dvd_sub_cut s (inputBox s h q e) (lineShift H.1 x y)
    (shift_covered x y D W q e h s hy H.1 H.2)
  have hd : lineShift H.1 x y - cut (inputBox s h q e) (lineShift H.1 x y) ∈
      residualIdeal s S := by
    rw [hA]
    exact Ideal.mul_mem_right _ _ (residual_U_mem s S)
  have ht := add_mem (Ideal.mul_mem_left _ ((Polynomial.X : Tri) ^ s) hd) hm
  simpa only [mul_sub, sub_add_cancel] using ht

theorem forced_orders_of_dimension (R : Tri) (hirr : Irreducible R)
    (D w W q e d m s ν : ℕ) (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (ω : ι ↪ F) (y : ι → F[X]) (i : ι) (hy : (y i).natDegree ≤ q)
    (R'' : Polynomial (Polynomial F))
    (hR0 : (lineShift R (ω i) (y i)).map (Polynomial.constantCoeff (R := Polynomial F)) =
      Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) (hμh : lineOrd R (ω i) (y i) ≤ R.natDegree)
    (hμs : lineOrd R (ω i) (y i) ≤ s) (hνs : ν ≤ s)
    (hqd : q * lineOrd R (ω i) (y i) ≤ d)
    (hdim : upper s R.natDegree d (lineOrd R (ω i) (y i)) e <
      (auxiliary D W q e R.natDegree).card)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (r : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hr : ∀ z ∈ S, r z ≤ m + 1)
    (hμ : ∀ z ∈ S, ∀ j ∈ A z, 1 ≤ lineOrd R (ω j) (y j))
    (hmatch : ∀ z ∈ S, ∀ j ∈ A z, (P z).eval (ω j) = (y j).eval z)
    (hmiss : ∀ z ∈ S, (P z).eval (ω i) ≠ (y i).eval z)
    (hb : ∀ z ∈ S, ∀ ρ < r z,
      2 * (ρ : ℤ) * ((w : ℤ) - D - ∑ j ∈ A z, ((lineOrd R (ω j) (y j) - 1 : ℕ) : ℤ)) <
        (s : ℤ) - W) :
    ∑ z ∈ S, r z ≤ (R.natDegree - 1) * d + R.natDegree * e := by
  obtain ⟨H, hH, hHw, hHdeg, hHyz, hflat⟩ := P64Strip41.exists_auxiliary
    R (ω i) (y i) D W q e R.natDegree d s (lineOrd R (ω i) (y i)) ν R'' hy
    (ordGE_lineOrd R (ω i) (y i)) hR0 hu le_rfl hRyz hμh hμs hνs hqd hdim
  have hc := P64C7Step.sum_forced_orders_le R H hirr hH hHdeg D w W d e m s hRw hHw
    (coefficient_parameter_degree R q d hRyz) (coefficient_parameter_degree H q e hHyz)
    ω y (fun j => lineOrd R (ω j) (y j)) i hflat S P A r hP hcurve hderiv hr hμ
    (fun _ _ j _ => ordGE_lineOrd R (ω j) (y j)) hmatch hmiss hb
  exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _)


def quad (h d μ E σ : ℕ) := 2*σ*(h-μ)*E+d*σ*σ
def linear (h d μ E σ : ℕ) := 2*(σ*(h+μ*d)+μ*μ*E)

theorem upper_scaled (T h d μ E σ : ℕ) :
    2*upper (T*σ) h d μ (T*E) ≤ T^2*quad h d μ E σ + T*linear h d μ E σ := by
  have he := Nat.mul_le_mul_right d (Nat.mul_div_le ((T*σ)*(T*σ)) 2)
  unfold upper quad linear
  nlinarith only [he]

theorem exists_dimension_scale (D q d h μ ν U E σ T₀ : ℕ)
    (hU : 0 < U) (hE : 0 < E) (hσ : 0 < σ)
    (hlead : quad h d μ E σ < 2 * h * U * E) :
    ∃ T : ℕ, T₀ ≤ T ∧ 0 < T ∧ μ ≤ T * σ ∧ ν ≤ T * σ ∧
      upper (T * σ) h d μ (T * E) <
        (auxiliary D (T * U) q (T * E) h).card := by
  let A := quad h d μ E σ
  let B := linear h d μ E σ
  let L := 2 * h * U * E
  let K := 2 * h * h * (D * E + q * U)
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
  have hrect : 2 * (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) =
      (T : ℤ) ^ 2 * L - T * K + 2 * q * (h : ℤ) ^ 3 * D := by
    rw [Nat.cast_sub hTU, Nat.cast_sub hTE]
    dsimp [L, K]
    push_cast
    ring
  have hnum : (upper (T * σ) h d μ (T * E) : ℤ) <
      (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) := by
    have hu := upper_scaled T h d μ E σ
    have hw : (2:ℤ)*upper (T * σ) h d μ (T * E) ≤ (T : ℤ)^2*A+T*B := by exact_mod_cast hu
    have hp : (0 : ℤ) ≤ q * (h : ℤ) ^ 3 * D := by positivity
    push_cast at hgap
    nlinarith only [hw,hrect,hgap,hp]
  refine ⟨T, by omega, hTpos, by omega, by omega, ?_⟩
  have hl : (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) ≤
      (auxiliary D (T * U) q (T * E) h).card := by
    exact_mod_cast auxiliary_lower D (T * U) q (T * E) h
  exact_mod_cast hnum.trans_le hl

theorem weighted_orders_le (R : Tri) (hirr : Irreducible R)
    (D w q d U E σ C ν : ℕ) (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (ω : ι ↪ F) (y : ι → F[X]) (i : ι) (hy : (y i).natDegree ≤ q)
    (R'' : Polynomial (Polynomial F))
    (hR0 : (lineShift R (ω i) (y i)).map (Polynomial.constantCoeff (R := Polynomial F)) =
      Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) (hμh : lineOrd R (ω i) (y i) ≤ R.natDegree)
    (hqd : q * lineOrd R (ω i) (y i) ≤ d)
    (hU : 0 < U) (hE : 0 < E) (hC : 0 < C) (hσU : U < σ)
    (hlead : quad R.natDegree d (lineOrd R (ω i) (y i)) E σ <
      2 * R.natDegree * U * E)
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
  have hscaled : quad R.natDegree d μ (C * E) (C * σ) <
      2 * R.natDegree * (C * U) * (C * E) := by
    have he : quad R.natDegree d μ (C * E) (C * σ) =
        C ^ 2 * quad R.natDegree d μ E σ := by
      unfold quad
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
  have hc := P64Strip41.forced_orders_of_dimension R hirr D w (T * (C * U)) q (T * (C * E)) d m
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


def missingE (h d μ : ℕ) := 2*h*d/μ+1

theorem leading (h d μ : ℕ) (hh : 0 < h) (hμ : 0 < μ) (hμh : μ ≤ h) :
    quad h d μ (missingE h d μ) (2*h) < 2*h*(2*h-μ)*missingE h d μ := by
  have he : 2*h*d < μ*missingE h d μ := Nat.lt_mul_div_succ _ hμ
  have hm := Nat.mul_lt_mul_of_pos_left he hh
  have ht := congrArg (fun x => h*x*missingE h d μ) (Nat.sub_add_cancel hμh)
  have hu := congrArg (fun x => h*x*missingE h d μ) (Nat.sub_add_cancel (by omega : μ ≤ 2*h))
  unfold quad
  nlinarith only [hm,ht,hu]

end ProximityPrize.SubmissionBinaryLower.P64Strip41
