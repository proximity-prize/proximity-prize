import ProximityPrize.SubmissionBinaryLower.P64C6Weights
import ProximityPrize.SubmissionBinaryLower.P64AffineSum
set_option Elab.async false

-- merged module P64C6Counts
section Merged_P64C6Counts
set_option Elab.async false

/-!
# Closed counts for the flat interpolation equations

All sums are proved symbolically. No finite box is enumerated by the kernel.
Multiplying by six keeps the exact formula and its upper bound integral.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Counts

open P64C6Boxes

theorem six_card_conditions (s q e : ℕ) (he : q * s ≤ e) :
    6 * ((conditions s q e).card : ℤ) =
      3 * s * (s + 1) * (e + 1) - q * s * (s - 1) * (s + 1) := by
  rw [card_conditions, Nat.cast_sum]
  have ht : ∀ b ∈ Finset.range s,
      (((s - b) * (e + 1 - q * b) : ℕ) : ℤ) =
        ((s : ℤ) - 1 * b) * ((e : ℤ) + 1 - q * b) := by
    intro b hb
    have hbs : b ≤ s := Nat.le_of_lt (Finset.mem_range.mp hb)
    have hqb : q * b ≤ e + 1 := (Nat.mul_le_mul_left q hbs).trans (by omega)
    rw [Nat.cast_mul, Nat.cast_sub hbs, Nat.cast_sub hqb]
    push_cast
    ring
  rw [Finset.sum_congr rfl ht, P64Interp.six_mul_sum_range]
  ring

/-- Six times the upper bound for the number of conditions after local cofactors. -/
def netUpper6 (s q d μ e : ℕ) : ℤ :=
  6 * μ * s * e + 3 * ((d : ℤ) - q * μ) * s ^ 2 +
    6 * μ * s + 3 * d * s + 3 * d * μ ^ 2 + 3 * q * s * μ ^ 2

theorem net_count_le (s q d μ e : ℕ) (hμ : μ ≤ s) (he : q * s + d ≤ e) :
    6 * ((conditions s q e).card : ℤ) -
      6 * ((conditions (s - μ) q (e - d)).card : ℤ) ≤ netUpper6 s q d μ e := by
  have hd : d ≤ e := by omega
  have he' : q * (s - μ) ≤ e - d := by
    have hmul := Nat.mul_le_mul_left q (Nat.sub_le s μ)
    omega
  rw [six_card_conditions s q e (by omega), six_card_conditions (s - μ) q (e - d) he']
  rw [Nat.cast_sub hμ, Nat.cast_sub hd]
  have hm : (0 : ℤ) ≤ (μ : ℤ) * (μ - 1) := by
    cases μ with
    | zero => norm_num
    | succ μ =>
        rw [Nat.cast_succ, add_sub_cancel_right]
        positivity
  have hp : (0 : ℤ) ≤ (μ : ℤ) * (μ - 1) * (3 * (e + 1) + q * (μ + 1)) :=
    mul_nonneg hm (by positivity)
  have hn : (0 : ℤ) ≤ 6 * (d : ℤ) * s * μ + 3 * d * μ +
      (μ : ℤ) * (μ - 1) * (3 * (e + 1) + q * (μ + 1)) := by positivity
  apply le_of_sub_nonneg
  convert hn using 1 <;> unfold netUpper6 <;> ring

end P64C6Counts
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Counts

-- merged module P64C6Auxiliary
section Merged_P64C6Auxiliary
set_option Elab.async false

/-!
# Constructing a flat auxiliary with the required degree caps

The exact coefficient boxes instantiate the kernel. The returned cofactors
are in the original coordinates, using the kernel's additive convention.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Auxiliary

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Boxes P64C6Weights
  P64C6Flat P64C6Counts

variable {F ι : Type*} [Field F] [Fintype ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

theorem exists_auxiliary (R : Tri) (hR : R ≠ 0) (D W q e h d : ℕ)
    (hRw : WtLE 0 q 1 d R) (hde : d ≤ e)
    (x : ι → F) (y : ι → F[X]) (hy : ∀ i, (y i).natDegree ≤ q) (s : ι → ℕ)
    (hdim : (∑ i, (conditions (s i) q e).card) < (auxiliary D W q e h).card +
      ∑ i, (conditions (s i - lineOrd R (x i) (y i)) q (e - d)).card) :
    ∃ (H : Tri) (G : ι → Tri), H ≠ 0 ∧
      P64Caps.Weighted.weightedSupportDegree H D ≤ W ∧ H.natDegree < h ∧
      WtLE 0 q 1 e H ∧ ∀ i, OrdGE (H + R * G i) (x i) (y i) (s i) := by
  classical
  let C : ι → Finset (ℕ × ℕ × ℕ) := fun i =>
    conditions (s i - lineOrd R (x i) (y i)) q (e - d)
  let T : ι → Finset (ℕ × ℕ × ℕ) := fun i => conditions (s i) q e
  have hshift : ∀ i, WtLE 0 q 1 d (lineShift R (x i) (y i)) :=
    fun i => lineShift_weight R (x i) (y i) q d hRw (hy i)
  have huniq : ∀ i (c : C i → F),
      extr3 (T i) (lineShift R (x i) (y i) * comb3 (C i) c) = 0 → c = 0 := by
    intro i c hc
    apply cofactor_unique (lineShift R (x i) (y i))
      ((lineShift_eq_zero_iff R (x i) (y i)).not.mpr hR) (s i) q d (e - d)
      (hshift i) (C i) (T i) ?_ ?_ ?_ c hc
    · rintro ⟨a, b, l⟩ hp
      exact ((mem_conditions _ q (e - d) a b l).mp hp).1
    · rintro ⟨a, b, l⟩ hp
      exact ((mem_conditions _ q (e - d) a b l).mp hp).2
    · intro a b l hab hbl
      apply (mem_conditions (s i) q e a b l).mpr
      exact ⟨hab, by simpa [Nat.add_sub_of_le hde] using hbl⟩
  obtain ⟨c, g, hc, hg⟩ := exists_flat_coefficients R (auxiliary D W q e h) C T x y hdim huniq
  let H := comb3 (auxiliary D W q e h) c
  let G₀ : ι → Tri := fun i => comb3 (C i) (g i)
  let G : ι → Tri := fun i => shiftHom (-(Polynomial.C (x i))) (-(y i)) (G₀ i)
  have hH : H ≠ 0 := by
    intro hz
    apply hc
    apply comb3_injective (auxiliary D W q e h)
    simpa [H] using hz
  have hcaps := auxiliary_caps D W q e h hH (comb3_mem_supp (auxiliary D W q e h) c)
  refine ⟨H, G, hH, hcaps.1, hcaps.2.1, hcaps.2.2, ?_⟩
  intro i
  have hG₀w : WtLE 0 q 1 (e - d) (G₀ i) := by
    apply weight_of_supp (comb3_mem_supp (C i) (g i))
    rintro ⟨a, b, l⟩ hp
    simpa using ((mem_conditions _ q (e - d) a b l).mp hp).2
  have hpw : WtLE 0 q 1 e (lineShift R (x i) (y i) * G₀ i) := by
    simpa [Nat.add_sub_of_le hde] using (hshift i).mul hG₀w
  have hh := order_of_constraints (lineShift H (x i) (y i) + lineShift R (x i) (y i) * G₀ i)
    (s i) q e (weight_add (lineShift_weight H (x i) (y i) q e hcaps.2.2 (hy i)) hpw) (hg i)
  have hGshift : lineShift (G i) (x i) (y i) = G₀ i :=
    shiftHom_inverse (Polynomial.C (x i)) (y i) (G₀ i)
  have heq : lineShift (H + R * G i) (x i) (y i) =
      lineShift H (x i) (y i) + lineShift R (x i) (y i) * G₀ i := by
    rw [show lineShift (H + R * G i) (x i) (y i) =
      lineShift H (x i) (y i) + lineShift (R * G i) (x i) (y i) from
      (shiftHom (Polynomial.C (x i)) (y i)).map_add H (R * G i)]
    rw [lineShift_mul, hGshift]
  intro a b hab
  rw [heq]
  exact hh a b hab


end P64C6Auxiliary
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Auxiliary

-- merged module P64C6Finite
section Merged_P64C6Finite
set_option Elab.async false

/-!
# Finite Stepanov bound from the coefficient-count inequality

This theorem constructs the auxiliary internally. Its remaining numerical
hypotheses are the strict dimension inequality and the forced-order inequalities.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Finite

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Degree P64C6Boxes
  P64C6Weights P64C6Auxiliary BCHKSSubstitutionVanish

variable {F ι : Type*} [Field F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

lemma coefficient_parameter_degree (R : Tri) (q e : ℕ) (hR : WtLE 0 q 1 e R) (j a : ℕ) :
    ((R.coeff j).coeff a).natDegree ≤ e := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have h := hR a j l hn
  omega

/-- The nonzero derivative along a bad curve pays for all its line-order defects. -/
theorem normal_defect_nonneg (R : Tri) (P : F[X]) (z : F) (D w : ℕ)
    (hR : wd R D ≤ w) (hP : P.natDegree ≤ D) (hs : derivativeAlong R P z ≠ 0)
    (ω : ι ↪ F) (y : ι → F[X]) (A : Finset ι) (μ : ι → ℕ)
    (hord : ∀ i ∈ A, OrdGE R (ω i) (y i) (μ i))
    (hmatch : ∀ i ∈ A, P.eval (ω i) = (y i).eval z) :
    0 ≤ (w : ℤ) - D - ∑ i ∈ A, ((μ i - 1 : ℕ) : ℤ) := by
  classical
  have hdeg := (derivativeAlong_degree R P z D w hR hP).resolve_left hs
  have hloc : ∀ i ∈ A, μ i - 1 ≤ (derivativeAlong R P z).rootMultiplicity (ω i) := by
    intro i hi
    apply le_rootMultiplicity_triEval (Polynomial.derivative R) (ω i) z (y i) P (μ i - 1)
    · exact ordGE_derivative R (ω i) (y i) (μ i) (hord i hi)
    · exact hmatch i hi
    · exact hs
  have hn : ∑ i ∈ A, (μ i - 1) ≤ (derivativeAlong R P z).natDegree := by
    calc _ ≤ ∑ i ∈ A, (derivativeAlong R P z).rootMultiplicity (ω i) := Finset.sum_le_sum hloc
      _ ≤ _ := P64Cofactor.sum_rootMultiplicity_le_natDegree _ ω A
  have hn' : ∑ i ∈ A, ((μ i - 1 : ℕ) : ℤ) ≤ (derivativeAlong R P z).natDegree := by
    exact_mod_cast hn
  omega

variable [Fintype ι]

theorem forced_orders_of_dimension (R : Tri) (hirr : Irreducible R)
    (D w W q e d m : ℕ) (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R) (hde : d ≤ e)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ i, (y i).natDegree ≤ q) (s : ι → ℕ)
    (hdim : (∑ i, (conditions (s i) q e).card) < (auxiliary D W q e R.natDegree).card +
      ∑ i, (conditions (s i - lineOrd R (ω i) (y i)) q (e - d)).card)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (r : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hr : ∀ z ∈ S, r z ≤ m + 1)
    (hμ : ∀ z ∈ S, ∀ i ∈ A z, 1 ≤ lineOrd R (ω i) (y i))
    (hmatch : ∀ z ∈ S, ∀ i ∈ A z, (P z).eval (ω i) = (y i).eval z)
    (hb : ∀ z ∈ S, ∀ ρ < r z,
      2 * (ρ : ℤ) * ((w : ℤ) - D - ∑ i ∈ A z, ((lineOrd R (ω i) (y i) - 1 : ℕ) : ℤ)) <
        (∑ i ∈ A z, (s i : ℤ)) - W) :
    ∑ z ∈ S, r z ≤ (R.natDegree - 1) * d + R.natDegree * e := by
  obtain ⟨H, G, hH, hHw, hHdeg, hHyz, hflat⟩ :=
    exists_auxiliary R hirr.ne_zero D W q e R.natDegree d hRyz hde ω y hy s hdim
  have hc := P64C6Step.sum_forced_orders_le R H hirr hH hHdeg D w W d e m hRw hHw
    (coefficient_parameter_degree R q d hRyz) (coefficient_parameter_degree H q e hHyz)
    ω y (fun i => lineOrd R (ω i) (y i)) s G S P A r hP hcurve hderiv hr hμ
    (fun _ _ i _ => ordGE_lineOrd R (ω i) (y i))
    (fun _ _ i _ => hflat i) hmatch hb
  exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _)

end P64C6Finite
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Finite
