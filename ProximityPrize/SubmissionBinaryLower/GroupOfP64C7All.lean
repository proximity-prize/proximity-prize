import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7Residual
import ProximityPrize.SubmissionBinaryLower.P64AffineSum
import ProximityPrize.SubmissionBinaryLower.GroupOfP64Light
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarSecant6407

-- Source unit P64C6Finite.lean
section UnitOfP64C6Finite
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
end UnitOfP64C6Finite

-- Source unit P64C7Step.lean
section UnitOfP64C7Step
set_option Elab.async false

/-!
# The finite count for a residual auxiliary

Matched points contribute their usual flow orders. The missing point adds
the residual order, and the resultant pays for the resulting vanishing.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Step

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Count P64C6Line
  P64C6Finite P64C6Boxes P64C7Auxiliary P64C7Residual BCHKSSubstitutionVanish

variable {F ι : Type*} [Field F]

noncomputable local instance : CommRing (Polynomial F) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial F)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial F))) := AddMonoidAlgebra.commRing

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

theorem sum_forced_orders_le (R H : Tri) (hirr : Irreducible R)
    (hH : H ≠ 0) (hsmall : H.natDegree < R.natDegree)
    (D w W d e m s : ℕ) (hRw : wd R D ≤ w) (hHw : wd H D ≤ W)
    (hRdeg : ∀ j a, ((R.coeff j).coeff a).natDegree ≤ d)
    (hHdeg : ∀ j a, ((H.coeff j).coeff a).natDegree ≤ e)
    (ω : ι ↪ F) (y : ι → F[X]) (μ : ι → ℕ) (i : ι)
    (hflat : Residual R H (ω i) (y i) s)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (r : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hr : ∀ z ∈ S, r z ≤ m + 1)
    (hμ : ∀ z ∈ S, ∀ j ∈ A z, 1 ≤ μ j)
    (hRord : ∀ z ∈ S, ∀ j ∈ A z, OrdGE R (ω j) (y j) (μ j))
    (hmatch : ∀ z ∈ S, ∀ j ∈ A z, (P z).eval (ω j) = (y j).eval z)
    (hmiss : ∀ z ∈ S, (P z).eval (ω i) ≠ (y i).eval z)
    (hb : ∀ z ∈ S, ∀ ρ < r z,
      2 * (ρ : ℤ) * ((w : ℤ) - D - ∑ j ∈ A z, ((μ j - 1 : ℕ) : ℤ)) < (s : ℤ) - W) :
    ∑ z ∈ S, r z ≤ H.natDegree * d + R.natDegree * e := by
  classical
  apply sum_theta_orders_le R H hirr hH hsmall d e hRdeg hHdeg S P r m hcurve hderiv hr
  intro z hz ρ hρ
  have hρm : ρ ≤ m := by have := hr z hz; omega
  have hi : i ∉ A z := fun hi => hmiss z hz (hmatch z hz i hi)
  let orders : ι → ℕ := fun j => if j = i then s else 2 * ρ * (μ j - 1)
  apply coeff_theta_eq_zero_of_orders R H (P z) z D w W m ρ hRw hHw (hP z hz)
    ω (insert i (A z)) orders
  · intro j hj
    rcases Finset.mem_insert.mp hj with he | hj
    · subst j
      simp only [orders, if_true]
      exact theta_residual_order R H (ω i) z (P z) (y i) s m ρ hflat (hmiss z hz)
        (hcurve z hz) hρm
    · have hji : j ≠ i := fun he => hi (he ▸ hj)
      simp only [orders, if_neg hji]
      simpa only [zero_add] using theta_order R H (ω j) z (P z) (y j) (μ j) 0 m ρ
        (hμ z hz j hj) hρm (hRord z hz j hj) (fun a b hab => by omega)
        (hmatch z hz j hj) (hcurve z hz) (hderiv z hz)
  · rw [Finset.sum_insert hi]
    have he : ∑ j ∈ A z, (orders j : ℤ) =
        ∑ j ∈ A z, (2 * (ρ : ℤ) * ((μ j - 1 : ℕ) : ℤ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      simp [orders, hji]
    rw [he, ← Finset.mul_sum]
    simp only [orders, if_true]
    have hh := hb z hz ρ hρ
    nlinarith

theorem forced_orders_of_dimension (R : Tri) (hirr : Irreducible R)
    (D w W q e d m s ν : ℕ) (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (ω : ι ↪ F) (y : ι → F[X]) (i : ι) (hy : (y i).natDegree ≤ q)
    (R'' : Polynomial (Polynomial F))
    (hR0 : (lineShift R (ω i) (y i)).map (Polynomial.constantCoeff (R := Polynomial F)) =
      Polynomial.X ^ ν * R'')
    (hu : R''.coeff 0 ≠ 0) (hμh : lineOrd R (ω i) (y i) ≤ R.natDegree)
    (hμs : lineOrd R (ω i) (y i) ≤ s) (hνs : ν ≤ s)
    (hqd : q * lineOrd R (ω i) (y i) ≤ d)
    (hdim : P64C7Counts.upper s R.natDegree q d (lineOrd R (ω i) (y i)) ν e <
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
  obtain ⟨H, hH, hHw, hHdeg, hHyz, hflat⟩ := P64C7Auxiliary.exists_auxiliary
    R (ω i) (y i) D W q e R.natDegree d s (lineOrd R (ω i) (y i)) ν R'' hy
    (ordGE_lineOrd R (ω i) (y i)) hR0 hu le_rfl hRyz hμh hμs hνs hqd hdim
  have hc := sum_forced_orders_le R H hirr hH hHdeg D w W d e m s hRw hHw
    (coefficient_parameter_degree R q d hRyz) (coefficient_parameter_degree H q e hHyz)
    ω y (fun j => lineOrd R (ω j) (y j)) i hflat S P A r hP hcurve hderiv hr hμ
    (fun _ _ j _ => ordGE_lineOrd R (ω j) (y j)) hmatch hmiss hb
  exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _)

end P64C7Step
end ProximityPrize.SubmissionBinaryLower
end UnitOfP64C7Step

-- Source unit P64C6Bessel.lean
section UnitOfP64C6Bessel
set_option Elab.async false

-- merged module P64C6Scale
section Merged_P64C6Scale
set_option Elab.async false

/-!
# Integer scaling for the auxiliary count

These lemmas separate the leading quadratic term from the finite lower-order
costs. They also allow zero line weights, used for a single-line application.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Scale

open P64C6Boxes P64C6Counts

theorem net_count_le_all (s q d μ e : ℕ) (he : q * s + d ≤ e) :
    6 * ((conditions s q e).card : ℤ) -
      6 * ((conditions (s - μ) q (e - d)).card : ℤ) ≤ netUpper6 s q d μ e := by
  by_cases hμ : μ ≤ s
  · exact net_count_le s q d μ e hμ he
  have hsm : s ≤ μ := by omega
  have hb := net_count_le s q d s e le_rfl he
  have hzero : (conditions (s - μ) q (e - d)).card = 0 := by
    simp [conditions, box, Nat.sub_eq_zero_of_le hsm]
  have hz : (conditions (s - s) q (e - d)).card = 0 := by simp [conditions, box]
  rw [hzero, Nat.cast_zero, mul_zero, sub_zero]
  rw [hz, Nat.cast_zero, mul_zero, sub_zero] at hb
  apply hb.trans
  apply le_of_sub_nonneg
  have hp : (0 : ℤ) ≤ ((μ : ℤ) - s) *
      (6 * s * e + 3 * d * (μ + s) + 3 * q * s * μ + 6 * s) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hsm)) (by positivity)
  convert hp using 1 <;> unfold netUpper6 <;> ring

def quadraticCost (q d E σ μ : ℕ) : ℤ :=
  6 * μ * σ * E + 3 * ((d : ℤ) - q * μ) * σ ^ 2

def linearCost (q d σ μ : ℕ) : ℕ :=
  6 * μ * σ + 3 * d * σ + 3 * q * σ * μ ^ 2

def constantCost (d μ : ℕ) : ℕ := 3 * d * μ ^ 2

theorem netUpper6_scaled (T q d E σ μ : ℕ) :
    netUpper6 (T * σ) q d μ (T * E) =
      (T : ℤ) ^ 2 * quadraticCost q d E σ μ + T * linearCost q d σ μ + constantCost d μ := by
  unfold netUpper6 quadraticCost linearCost constantCost
  push_cast
  ring

/-- An integral positive leading gap dominates every fixed linear and constant cost. -/
theorem exists_large_scale (A : ℤ) (L B C T₀ : ℕ) (hAL : A < L) :
    ∃ T : ℕ, T₀ ≤ T ∧ 0 < T ∧
      (T : ℤ) ^ 2 * A + T * B + C < (T : ℤ) ^ 2 * L := by
  let T := T₀ + B + C + 1
  have hT : (0 : ℤ) < T := by dsimp [T]; positivity
  have hBC : (B : ℤ) + C < T := by dsimp [T]; push_cast; omega
  have hC : (C : ℤ) ≤ T * C := by
    have hone : (1 : ℤ) ≤ T := by omega
    simpa using mul_le_mul_of_nonneg_right hone (Nat.cast_nonneg C)
  have hlower : (T : ℤ) * B + C < T ^ 2 := by
    have hm := mul_lt_mul_of_pos_left hBC hT
    nlinarith
  have hlead : A + 1 ≤ (L : ℤ) := by omega
  refine ⟨T, by dsimp [T]; omega, by dsimp [T]; omega, ?_⟩
  calc (T : ℤ) ^ 2 * A + T * B + C < T ^ 2 * A + T ^ 2 := by linarith
    _ = T ^ 2 * (A + 1) := by ring
    _ ≤ T ^ 2 * L := mul_le_mul_of_nonneg_left hlead (sq_nonneg _)

/-- A positive leading dimension surplus gives arbitrarily large valid integral scales. -/
theorem exists_dimension_scale {ι : Type*} [Fintype ι]
    (D q d h U E T₀ : ℕ) (σ μ : ι → ℕ) (hU : 0 < U) (hE : 0 < E)
    (hσ : ∀ i, q * σ i < E)
    (hlead : (∑ i, quadraticCost q d E (σ i) (μ i)) < 6 * (h : ℤ) * U * E) :
    ∃ T : ℕ, T₀ ≤ T ∧ 0 < T ∧ d ≤ T * E ∧
      (∑ i, (conditions (T * σ i) q (T * E)).card) <
        (auxiliary D (T * U) q (T * E) h).card +
          ∑ i, (conditions (T * σ i - μ i) q (T * E - d)).card := by
  classical
  let A : ℤ := ∑ i, quadraticCost q d E (σ i) (μ i)
  let L : ℕ := 6 * h * U * E
  let B : ℕ := ∑ i, linearCost q d (σ i) (μ i)
  let C : ℕ := ∑ i, constantCost d (μ i)
  let K : ℕ := 6 * h * h * (D * E + q * U)
  have hAL : A < (L : ℤ) := by simpa [A, L] using hlead
  obtain ⟨T, hT, hTpos, hgap⟩ := exists_large_scale A L (B + K) C
    (T₀ + h * D + q * h + d + 1) hAL
  have hTU : h * D ≤ T * U := by
    have hm := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hU)
    omega
  have hTE : q * h ≤ T * E := by
    have hm := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hE)
    omega
  have hde : d ≤ T * E := by
    have hm := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hE)
    omega
  have he : ∀ i, q * (T * σ i) + d ≤ T * E := by
    intro i
    calc q * (T * σ i) + d ≤ q * (T * σ i) + T := Nat.add_le_add_left (by omega) _
      _ = T * (q * σ i + 1) := by ring
      _ ≤ T * E := Nat.mul_le_mul_left T (Nat.succ_le_of_lt (hσ i))
  have hsum : (∑ i, netUpper6 (T * σ i) q d (μ i) (T * E)) =
      (T : ℤ) ^ 2 * A + T * B + C := by
    simp only [netUpper6_scaled, Finset.sum_add_distrib, ← Finset.mul_sum, A, B, C,
      Nat.cast_sum]
  have hrect : 6 * (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) =
      (T : ℤ) ^ 2 * L - T * K + 6 * q * (h : ℤ) ^ 3 * D := by
    rw [Nat.cast_sub hTU, Nat.cast_sub hTE]
    dsimp [L, K]
    push_cast
    ring
  have hnum : (∑ i, netUpper6 (T * σ i) q d (μ i) (T * E)) <
      6 * (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) := by
    rw [hsum, hrect]
    have hp : (0 : ℤ) ≤ 6 * q * (h : ℤ) ^ 3 * D := by positivity
    push_cast at hgap
    nlinarith
  refine ⟨T, by omega, hTpos, hde, ?_⟩
  have hn := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    net_count_le_all (T * σ i) q d (μ i) (T * E) (he i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hn
  have hl : (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) ≤
      (auxiliary D (T * U) q (T * E) h).card := by
    exact_mod_cast auxiliary_lower D (T * U) q (T * E) h
  have hx : (∑ i, ((conditions (T * σ i) q (T * E)).card : ℤ)) <
      (auxiliary D (T * U) q (T * E) h).card +
        ∑ i, ((conditions (T * σ i - μ i) q (T * E - d)).card : ℤ) := by
    linarith
  exact_mod_cast hx

end P64C6Scale
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Scale

-- merged module P64C6Bessel
section Merged_P64C6Bessel
set_option Elab.async false

/-!
# An integral weighted order bound

Clearing denominators in the line weights and forced orders turns the final
comparison into a finite integer contradiction. No analytic limit is needed.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Bessel

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Finite P64C6Scale
  BCHKSSubstitutionVanish

lemma scaled_forcing (n b : ℤ) (C T a ρ : ℕ) (hn : 0 ≤ n) (hb : 0 < b)
    (hC : 0 < C) (hT : 0 < T) (ha : 2 * (a : ℤ) * n ≤ C * b) (hρ : ρ < T * a) :
    2 * (ρ : ℤ) * n < T * C * b := by
  by_cases hn0 : n = 0
  · rw [hn0, mul_zero]
    positivity
  have hn' : 0 < n := by omega
  have hρ' : (ρ : ℤ) < T * a := by exact_mod_cast hρ
  have hm := mul_lt_mul_of_pos_right hρ' (show 0 < 2 * n by positivity)
  have hl := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg T)
  nlinarith

variable {F ι : Type*} [Field F] [Fintype ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

noncomputable def normalDefect (R : Tri) (ω : ι ↪ F) (y : ι → F[X])
    (A : Finset ι) (w D : ℕ) : ℤ :=
  (w : ℤ) - D - ∑ i ∈ A, ((lineOrd R (ω i) (y i) - 1 : ℕ) : ℤ)

def bias (σ : ι → ℕ) (A : Finset ι) (U : ℕ) : ℤ := (∑ i ∈ A, (σ i : ℤ)) - U

/-- Integer weights whose order slopes fit the biases have bounded total weight. -/
theorem weighted_orders_le (R : Tri) (hirr : Irreducible R)
    (D w q d U E C : ℕ) (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ i, (y i).natDegree ≤ q) (σ : ι → ℕ)
    (hU : 0 < U) (hE : 0 < E) (hC : 0 < C) (hσ : ∀ i, q * σ i < E)
    (hlead : (∑ i, quadraticCost q d E (σ i) (lineOrd R (ω i) (y i))) <
      6 * (R.natDegree : ℤ) * U * E)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (a : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hμ : ∀ z ∈ S, ∀ i ∈ A z, 1 ≤ lineOrd R (ω i) (y i))
    (hmatch : ∀ z ∈ S, ∀ i ∈ A z, (P z).eval (ω i) = (y i).eval z)
    (hb : ∀ z ∈ S, 0 < bias σ (A z) U)
    (hslope : ∀ z ∈ S, 2 * (a z : ℤ) * normalDefect R ω y (A z) w D ≤
      C * bias σ (A z) U) :
    ∑ z ∈ S, a z ≤ R.natDegree * C * E := by
  classical
  let μ : ι → ℕ := fun i => lineOrd R (ω i) (y i)
  have hqC : ∀ i, q * (C * σ i) < C * E := by
    intro i
    simpa [Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left (hσ i) hC
  have hscaled : (∑ i, quadraticCost q d (C * E) (C * σ i) (μ i)) <
      6 * (R.natDegree : ℤ) * (C * U) * (C * E) := by
    have heq : ∀ i, quadraticCost q d (C * E) (C * σ i) (μ i) =
        (C : ℤ) ^ 2 * quadraticCost q d E (σ i) (μ i) := by
      intro i
      unfold quadraticCost
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun i _ => heq i), ← Finset.mul_sum]
    have hh := mul_lt_mul_of_pos_left hlead (show 0 < (C : ℤ) ^ 2 by positivity)
    convert hh using 1 <;> push_cast <;> ring
  let B := (R.natDegree - 1) * d
  obtain ⟨T, hTB, hT, hde, hdim⟩ := exists_dimension_scale D q d R.natDegree
    (C * U) (C * E) (B + 1) (fun i => C * σ i) μ
    (Nat.mul_pos hC hU) (Nat.mul_pos hC hE) hqC hscaled
  let m := T * ∑ z ∈ S, a z
  have hN : ∀ z ∈ S, 0 ≤ normalDefect R ω y (A z) w D := by
    intro z hz
    exact normal_defect_nonneg R (P z) z D w hRw (hP z hz) (hderiv z hz) ω y (A z) μ
      (fun i _ => ordGE_lineOrd R (ω i) (y i)) (hmatch z hz)
  have hc := forced_orders_of_dimension R hirr D w (T * (C * U)) q (T * (C * E)) d m
    hRw hRyz hde ω y hy (fun i => T * (C * σ i)) hdim S P A (fun z => T * a z)
    hP hcurve hderiv (fun z hz => ?_) hμ hmatch (fun z hz ρ hρ => ?_)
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
  · have heq : (∑ i ∈ A z, ((T * (C * σ i) : ℕ) : ℤ)) - (T * (C * U) : ℕ) =
        (T : ℤ) * C * bias σ (A z) U := by
      unfold bias
      simp only [Nat.cast_mul, ← Finset.mul_sum]
      ring
    rw [heq]
    exact scaled_forcing (normalDefect R ω y (A z) w D) (bias σ (A z) U)
      C T (a z) ρ (hN z hz) (hb z hz) hC hT (hslope z hz) hρ

end P64C6Bessel
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Bessel
end UnitOfP64C6Bessel

-- Source unit P64C7Retained.lean
section UnitOfP64C7Retained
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
end UnitOfP64C7Retained

-- Source unit P64C6Retained.lean
section UnitOfP64C6Retained
set_option Elab.async false

-- merged module P64C6Uniform
section Merged_P64C6Uniform
set_option Elab.async false

/-!
# Uniform line weights for the positive-bias class

Weights `4h` and spatial coefficient `4*sum(mu)+beta` give an integral
parameter choice. A coarse numerical bound leaves ample room in the ledger.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Uniform

open P64C6Scale

def parameter (h q Q β : ℕ) : ℕ := 8 * h * Q / β + 4 * q * h + 1

lemma parameter_pos (h q Q β : ℕ) : 0 < parameter h q Q β := by
  exact Nat.succ_pos _

lemma parameter_weight (h q Q β : ℕ) : q * (4 * h) < parameter h q Q β := by
  calc q * (4 * h) = 4 * q * h := by ring
    _ ≤ 8 * h * Q / β + 4 * q * h := Nat.le_add_left _ _
    _ < parameter h q Q β := Nat.lt_succ_self _

lemma parameter_above (h q Q β : ℕ) (hβ : 0 < β) : 8 * h * Q < β * parameter h q Q β := by
  have hm := Nat.mod_lt (8 * h * Q) hβ
  calc 8 * h * Q = β * (8 * h * Q / β) + (8 * h * Q) % β := (Nat.div_add_mod _ _).symm
    _ < β * (8 * h * Q / β) + β := Nat.add_lt_add_left hm _
    _ = β * (8 * h * Q / β + 1) := by ring
    _ ≤ β * parameter h q Q β := Nat.mul_le_mul_left β (by unfold parameter; omega)

theorem leading_positive {ι : Type*} [Fintype ι] (h q d Q β : ℕ) (μ : ι → ℕ)
    (hh : 0 < h) (hβ : 0 < β)
    (hQ : (Q : ℤ) = ∑ i, ((d : ℤ) - q * μ i)) :
    (∑ i, quadraticCost q d (parameter h q Q β) (4 * h) (μ i)) <
      6 * (h : ℤ) * (4 * (∑ i, μ i) + β) * parameter h q Q β := by
  let E := parameter h q Q β
  have heq : ∀ i, quadraticCost q d E (4 * h) (μ i) =
      24 * (h : ℤ) * E * μ i + 48 * (h : ℤ) ^ 2 * ((d : ℤ) - q * μ i) := by
    intro i
    unfold quadraticCost
    push_cast
    ring
  change (∑ i, quadraticCost q d E (4 * h) (μ i)) < _
  rw [Finset.sum_congr rfl (fun i _ => heq i), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← hQ]
  have hp : 8 * (h : ℤ) * Q < β * E := by exact_mod_cast parameter_above h q Q β hβ
  have hmul := mul_lt_mul_of_pos_left hp (show 0 < 6 * (h : ℤ) by positivity)
  push_cast
  nlinarith

/-- The retained slopes fit a `16*n*d` charge at the protected radius. -/
theorem retained_numerical (h q d Q β n N c : ℕ)
    (hh : 0 < h) (hβ : 1000 * h ≤ β) (hd : 1 ≤ d) (hqh : q * h ≤ d)
    (hQ : Q ≤ n * d) (hn : 625 ≤ n) (hN : N ≤ 500000)
    (hc : c * β ≤ h * (2 * N) * parameter h q Q β) : c ≤ 16 * n * d := by
  let k := 8 * h * Q / β
  let E := parameter h q Q β
  have hk : 1000 * k ≤ 8 * Q := by
    apply le_of_mul_le_mul_left (a := h) ?_ hh
    calc h * (1000 * k) = (1000 * h) * k := by ring
      _ ≤ β * k := Nat.mul_le_mul_right k hβ
      _ ≤ 8 * h * Q := Nat.mul_div_le _ _
      _ = h * (8 * Q) := by ring
  have hE : 1000 * E ≤ 8 * Q + 1000 * (4 * q * h + 1) := by
    change 1000 * (k + 4 * q * h + 1) ≤ _
    omega
  have hcard : 1000 * c ≤ 2 * N * E := by
    apply le_of_mul_le_mul_left (a := h) ?_ hh
    calc h * (1000 * c) = c * (1000 * h) := by ring
      _ ≤ c * β := Nat.mul_le_mul_left c hβ
      _ ≤ h * (2 * N) * E := hc
      _ = h * (2 * N * E) := by ring
  have hinside : 8 * Q + 1000 * (4 * q * h + 1) ≤ 16 * n * d := by
    have h1 := Nat.mul_le_mul_left 8 hQ
    have h2 : 1000 * (4 * q * h + 1) ≤ 5000 * d := by nlinarith
    have h3 : 5000 * d ≤ 8 * n * d := Nat.mul_le_mul_right d (by omega)
    nlinarith
  have htotal : 1000000 * c ≤ 1000000 * (16 * n * d) := by
    calc 1000000 * c = 1000 * (1000 * c) := by ring
      _ ≤ 1000 * (2 * N * E) := Nat.mul_le_mul_left 1000 hcard
      _ = (2 * N) * (1000 * E) := by ring
      _ ≤ (2 * N) * (8 * Q + 1000 * (4 * q * h + 1)) := Nat.mul_le_mul_left _ hE
      _ ≤ _ := Nat.mul_le_mul (by omega) hinside
  exact le_of_mul_le_mul_left htotal (by norm_num)

end P64C6Uniform
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Uniform

-- merged module P64C6Retained
section Merged_P64C6Retained
set_option Elab.async false

/-!
# Retained curves in the positive-bias class

This statement allows arbitrary polynomial lines of parameter degree at most
`q`. The excess-agreement variable accounts for the Frobenius-twisted case.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Retained

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Bessel P64C6Uniform
  BCHKSSubstitutionVanish

variable {F ι : Type*} [Field F] [Fintype ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

lemma outer_weight_le (R : Tri) (hR : R ≠ 0) (q d : ℕ) (hw : WtLE 0 q 1 d R) :
    q * R.natDegree ≤ d := by
  have hb : R.coeff R.natDegree ≠ 0 := by simpa using Polynomial.leadingCoeff_ne_zero.mpr hR
  obtain ⟨a, ha⟩ := Polynomial.nonempty_support_iff.mpr hb
  obtain ⟨l, hl⟩ := Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp ha)
  have h := hw a R.natDegree l (Polynomial.mem_support_iff.mp hl)
  omega

theorem card_le (R : Tri) (hirr : Irreducible R) (hh : 1 ≤ R.natDegree)
    (D w q d n N β : ℕ) (hq : 0 < q) (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (hlines : Fintype.card ι ≤ n) (hn : 625 ≤ n) (hN : 0 < N) (hNcap : N ≤ 500000)
    (hβ : 1000 * R.natDegree ≤ β) (hβN : β ≤ 4 * R.natDegree * N)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ i, (y i).natDegree ≤ q)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (excess : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hμ : ∀ z ∈ S, ∀ i ∈ A z, 1 ≤ lineOrd R (ω i) (y i))
    (hmatch : ∀ z ∈ S, ∀ i ∈ A z, (P z).eval (ω i) = (y i).eval z)
    (hdefect : ∀ z ∈ S, normalDefect R ω y (A z) w D ≤ N + excess z)
    (hbias : ∀ z ∈ S, (β : ℤ) + 4 * R.natDegree * excess z ≤
      bias (fun _ => 4 * R.natDegree) (A z) (4 * (∑ i, lineOrd R (ω i) (y i)) + β)) :
    S.card ≤ 16 * n * d := by
  classical
  let h := R.natDegree
  let μ : ι → ℕ := fun i => lineOrd R (ω i) (y i)
  let Q := ∑ i, (d - q * μ i)
  let U := 4 * (∑ i, μ i) + β
  let E := parameter h q Q β
  have hqh : q * h ≤ d := outer_weight_le R hirr.ne_zero q d hRyz
  have hqd : ∀ i, q * μ i ≤ d := fun i =>
    (Nat.mul_le_mul_left q (lineOrd_le_natDegree_of_irreducible hirr hh (ω i) (y i))).trans hqh
  have hQ : (Q : ℤ) = ∑ i, ((d : ℤ) - q * μ i) := by
    dsimp only [Q]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_sub (hqd i), Nat.cast_mul]
  have hQle : Q ≤ n * d := by
    calc Q ≤ ∑ _ : ι, d := Finset.sum_le_sum fun i _ => Nat.sub_le _ _
      _ = Fintype.card ι * d := by simp
      _ ≤ n * d := Nat.mul_le_mul_right d hlines
  have hβpos : 0 < β := by dsimp [h] at *; omega
  have hU : 0 < U := by dsimp [U]; omega
  have hb : ∀ z ∈ S, 0 < bias (fun _ => 4 * h) (A z) U := by
    intro z hz
    have hb0 := hbias z hz
    have hx : (0 : ℤ) ≤ 4 * R.natDegree * excess z := by positivity
    have hβ0 : (0 : ℤ) < β := by exact_mod_cast hβpos
    change 0 < bias (fun _ => 4 * R.natDegree) (A z) U
    dsimp [U, μ]
    linarith
  have hslope : ∀ z ∈ S, 2 * (β : ℤ) * normalDefect R ω y (A z) w D ≤
      (2 * N : ℕ) * bias (fun _ => 4 * h) (A z) U := by
    intro z hz
    have hn0 := hdefect z hz
    have hb0 := hbias z hz
    have hβN' : (β : ℤ) ≤ 4 * R.natDegree * N := by exact_mod_cast hβN
    have h1 := mul_le_mul_of_nonneg_left hn0 (show 0 ≤ 2 * (β : ℤ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hβN' (Nat.cast_nonneg (excess z))
    have h3 := mul_le_mul_of_nonneg_left hb0 (show 0 ≤ 2 * (N : ℤ) by positivity)
    dsimp [h, U, μ]
    push_cast
    nlinarith
  have hc := weighted_orders_le R hirr D w q d U E (2 * N) hRw hRyz ω y hy
    (fun _ => 4 * h) hU (parameter_pos h q Q β) (by positivity)
    (fun _ => parameter_weight h q Q β)
    (leading_positive h q d Q β μ (by dsimp [h]; omega) hβpos hQ)
    S P A (fun _ => β) hP hcurve hderiv hμ hmatch hb hslope
  have hc' : S.card * β ≤ h * (2 * N) * E := by simpa using hc
  have hd : 1 ≤ d := by
    have hp : 0 < q * h := Nat.mul_pos hq (by dsimp [h]; omega)
    omega
  exact retained_numerical h q d Q β n N S.card (by dsimp [h]; omega) hβ hd hqh
    hQle hn hNcap hc'

end P64C6Retained
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Retained
end UnitOfP64C6Retained

-- Source unit P64C6Incidence.lean
section UnitOfP64C6Incidence
set_option Elab.async false

/-!
# Missing agreement positions for weighted polynomial lines
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Incidence

open Polynomial P64Found P64LineOrder P64Incidence P64C6Weights P64C6Finite
  BCHKSSubstitutionVanish

variable {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

lemma lineEval_degree (R : Tri) (x : F) (y : F[X]) (q d : ℕ)
    (hR : WtLE 0 q 1 d R) (hy : y.natDegree ≤ q) : (lineEval R x y).natDegree ≤ d := by
  rw [lineEval_eq_coeff]
  exact coefficient_parameter_degree _ q d (lineShift_weight R x y q d hR hy) 0 0

theorem card_missing_le (R : Tri) (hR : R ≠ 0) (q d n : ℕ) (hw : WtLE 0 q 1 d R)
    (hn : Fintype.card ι ≤ n) (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ i, (y i).natDegree ≤ q)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hmatch : ∀ z ∈ S, ∀ i ∈ A z, (P z).eval (ω i) = (y i).eval z) :
    (S.filter fun z => ¬ A z ⊆ lam ω y R).card ≤ n * d := by
  classical
  have hsum := sum_card_sdiff_le_of_degree ω y R hR d
    (fun i => lineEval_degree R (ω i) (y i) q d hw (hy i)) S P A hcurve hmatch
  have hcard : (S.filter fun z => ¬ A z ⊆ lam ω y R).card ≤
      ∑ z ∈ S, (A z \ lam ω y R).card := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : A z ⊆ lam ω y R
    · simp [hz]
    · have hne : (A z \ lam ω y R).Nonempty := Finset.sdiff_nonempty.mpr hz
      simpa [hz] using (Finset.card_pos.mpr hne : 0 < (A z \ lam ω y R).card)
  have hlines : (Finset.univ \ lam ω y R).card ≤ n := (Finset.card_le_univ _).trans hn
  exact hcard.trans (hsum.trans (Nat.mul_le_mul_right d hlines))

end P64C6Incidence
end ProximityPrize.SubmissionBinaryLower
end UnitOfP64C6Incidence

-- Source unit P64C6Geometry.lean
section UnitOfP64C6Geometry
set_option Elab.async false

/-!
# Integer profile identities for the positive-bias application

All agreement positions retained here lie on positive-order lines. Missing
positions will be charged separately by the incidence bound.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Geometry

variable {ι : Type*} [Fintype ι]

lemma sum_sub_one (μ : ι → ℕ) (A : Finset ι) (hμ : ∀ i ∈ A, 1 ≤ μ i) :
    (∑ i ∈ A, ((μ i - 1 : ℕ) : ℤ)) = (∑ i ∈ A, (μ i : ℤ)) - A.card := by
  have ht : ∀ i ∈ A, ((μ i - 1 : ℕ) : ℤ) = (μ i : ℤ) - 1 := by
    intro i hi
    rw [Nat.cast_sub (hμ i hi), Nat.cast_one]
  rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib]
  simp

lemma normal_le_excess (μ : ι → ℕ) (A : Finset ι) (w D N : ℕ)
    (hμ : ∀ i ∈ A, 1 ≤ μ i) (hA : D + N ≤ A.card) (hsupport : w < ∑ i ∈ A, μ i) :
    (w : ℤ) - D - (∑ i ∈ A, ((μ i - 1 : ℕ) : ℤ)) ≤
      N + ((A.card - (D + N) : ℕ) : ℤ) := by
  rw [sum_sub_one μ A hμ]
  have hsum : (w : ℤ) < ∑ i ∈ A, (μ i : ℤ) := by exact_mod_cast hsupport
  rw [Nat.cast_sub hA, Nat.cast_add]
  omega

lemma bias_leading (μ : ι → ℕ) (A : Finset ι) (h D N β : ℕ)
    (hA : D + N ≤ A.card) (hβ : (∑ i, μ i) + β = h * (D + N)) :
    (β : ℤ) + 4 * h * ((A.card - (D + N) : ℕ) : ℤ) ≤
      P64C6Bessel.bias (fun _ => 4 * h) A (4 * (∑ i, μ i) + β) := by
  have he : (∑ i, (μ i : ℤ)) + β = (h : ℤ) * (D + N) := by exact_mod_cast hβ
  unfold P64C6Bessel.bias
  rw [Nat.cast_sub hA]
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sum]
  nlinarith

/-- A dangerous curve forces the total line order above the spatial weight. -/
lemma beta_lt (μ : ι → ℕ) (A : Finset ι) (h D N w β : ℕ)
    (hw : h * D ≤ w) (hsupport : w < ∑ i ∈ A, μ i)
    (hβ : (∑ i, μ i) + β = h * (D + N)) : β < h * N := by
  classical
  have hsum : (∑ i ∈ A, μ i) ≤ ∑ i, μ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
  nlinarith

end P64C6Geometry
end ProximityPrize.SubmissionBinaryLower
end UnitOfP64C6Geometry

-- Source unit P64C6Exceptional.lean
section UnitOfP64C6Exceptional
set_option Elab.async false

/-!
# Curves on which the outer derivative vanishes
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Exceptional

open Polynomial P64Found P64C6Coordinates P64C6Finite P64Resultant
  BCHKSSubstitutionVanish

variable {F : Type} [Field F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

lemma derivative_parameter_weight (R : Tri) (q d : ℕ) (hR : WtLE 0 q 1 d R) :
    WtLE 0 q 1 d (Polynomial.derivative R) := by
  intro a b l hn
  have he : c3 (Polynomial.derivative R) a b l = c3 R a (b + 1) l * ((b : F) + 1) := by
    unfold c3
    rw [Polynomial.coeff_derivative]
    rw [show ((b : Polynomial (Polynomial F)) + 1) =
      Polynomial.C (Polynomial.C ((b : F) + 1)) by simp]
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
  rw [he] at hn
  have h := hR a (b + 1) l (left_ne_zero_of_mul hn)
  nlinarith

lemma derivative_X_cap (R : Tri) (w : ℕ) (hR : ∀ j, (R.coeff j).natDegree ≤ w) (j : ℕ) :
    ((Polynomial.derivative R).coeff j).natDegree ≤ w := by
  rw [Polynomial.coeff_derivative]
  calc (R.coeff (j + 1) * ((j : Polynomial (Polynomial F)) + 1)).natDegree ≤
        (R.coeff (j + 1)).natDegree + ((j : Polynomial (Polynomial F)) + 1).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ w + 0 := by
      apply Nat.add_le_add (hR (j + 1))
      rw [show ((j : Polynomial (Polynomial F)) + 1) =
        Polynomial.C ((j : Polynomial F) + 1) by simp]
      simp
    _ = w := by omega

variable [Fintype F] [DecidableEq F]

theorem card_derivative_zero_le (R : Tri) (hirr : Irreducible R) (hh : 0 < R.natDegree)
    (hsep : Polynomial.derivative R ≠ 0) (D w q d : ℕ)
    (hRw : P64Caps.Weighted.weightedSupportDegree R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (hF : 2 * R.natDegree * w < Fintype.card F)
    (S : Finset F) (P : F → F[X]) (hcurve : ∀ z ∈ S, triEval R z (P z) = 0) :
    (S.filter fun z => derivativeAlong R (P z) z = 0).card ≤ 2 * R.natDegree * d := by
  have hdeg : (Polynomial.derivative R).natDegree < R.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega)
  have hndvd : ¬ R ∣ Polynomial.derivative R := by
    intro hd
    have hle := Polynomial.natDegree_le_of_dvd hd hsep
    omega
  have hX : ∀ j, (R.coeff j).natDegree ≤ w :=
    fun j => (coeff_natDegree_le_weighted R D j).trans hRw
  have hc := card_common_le R (Polynomial.derivative R) hirr hh hndvd d d w
    (coefficient_parameter_degree R q d hRyz)
    (coefficient_parameter_degree _ q d (derivative_parameter_weight R q d hRyz))
    hX (derivative_X_cap R w hX) ?_
    (S.filter fun z => derivativeAlong R (P z) z = 0) P (fun z hz => ?_)
  · calc _ ≤ (Polynomial.derivative R).natDegree * d + R.natDegree * d := hc
      _ ≤ R.natDegree * d + R.natDegree * d :=
        Nat.add_le_add_right (Nat.mul_le_mul_right d (Nat.le_of_lt hdeg)) _
      _ = _ := by ring
  · calc ((Polynomial.derivative R).natDegree + R.natDegree) * w ≤ (2 * R.natDegree) * w :=
        Nat.mul_le_mul_right w (by omega)
      _ < _ := hF
  · obtain ⟨hz, hzero⟩ := Finset.mem_filter.mp hz
    exact ⟨hcurve z hz, hzero⟩

end P64C6Exceptional
end ProximityPrize.SubmissionBinaryLower
end UnitOfP64C6Exceptional

-- Source unit P64C7Case.lean
section UnitOfP64C7Case
set_option Elab.async false

/-!
# Class 7 for a factor separable in the outer variable

Discarding zero-order agreement positions and derivative-zero curves leaves
exactly the hypotheses of the retained-curve estimate.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Case

open Polynomial P64Found P64LineOrder P64Incidence P64C6Coordinates
  P64C6Incidence P64C6Exceptional BCHKSSubstitutionVanish

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

noncomputable def fullLines (R : Tri) (ω : ι ↪ F) (y : ι → F[X]) : Finset ι :=
  Finset.univ.filter fun i => lineOrd R (ω i) (y i) = R.natDegree

theorem separable_card_le (R : Tri) (hirr : Irreducible R) (hh : 3 ≤ R.natDegree)
    (hsep : Polynomial.derivative R ≠ 0) (w q d n : ℕ) (hq : 0 < q)
    (hRw : wd R 1048575 ≤ w) (hRyz : WtLE 0 q 1 d R)
    (hn : Fintype.card ι ≤ n) (hF : 2 * R.natDegree * w < Fintype.card F)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ i, (y i).natDegree ≤ q)
    (hprofile : 2 * (R.natDegree : ℤ) * w - R.natDegree ^ 2 * 1048575 -
      (∑ i, (lineOrd R (ω i) (y i) : ℤ) ^ 2) ≤ 65536 * R.natDegree ^ 2)
    (hfull : (fullLines R ω y).card < 1482911)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ 1048575)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hcard : ∀ z ∈ S, 1482911 ≤ (A z).card)
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ A z ↔ (P z).eval (ω i) = (y i).eval z)
    (hsupport : ∀ z ∈ S, w < ∑ i ∈ A z, lineOrd R (ω i) (y i)) :
    S.card ≤ 41 * n * d + 2 * R.natDegree * d := by
  classical
  let good := S.filter fun z => A z ⊆ lam ω y R ∧ derivativeAlong R (P z) z ≠ 0
  let missing := S.filter fun z => ¬ A z ⊆ lam ω y R
  let dead := S.filter fun z => derivativeAlong R (P z) z = 0
  have hqh := P64C6Retained.outer_weight_le R hirr.ne_zero q d hRyz
  have hd : 1 ≤ d := by
    have hp := Nat.mul_pos hq (show 0 < R.natDegree by omega)
    omega
  have hμgood : ∀ z ∈ good, ∀ i ∈ A z, 1 ≤ lineOrd R (ω i) (y i) := by
    intro z hz i hi
    have hline := (Finset.mem_filter.mp hz).2.1 hi
    have hp := (Finset.mem_filter.mp hline).2
    omega
  have hproper : ∀ z ∈ good, ∃ i ∈ A z, lineOrd R (ω i) (y i) < R.natDegree := by
    intro z hz
    by_contra hn
    push_neg at hn
    have hsub : A z ⊆ fullLines R ω y := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, le_antisymm ?_ (hn i hi)⟩
      exact lineOrd_le_natDegree_of_irreducible hirr (by omega) (ω i) (y i)
    have hc := (Finset.card_le_card hsub).trans_lt hfull
    have ha := hcard z (Finset.mem_filter.mp hz).1
    omega
  have hgood : good.card ≤ 40 * n * d := by
    have hc := P64C7Retained.card_le R hirr hh w q d hd hqh hRw hRyz ω y hy hprofile
      good P A (fun z hz => hP z (Finset.mem_filter.mp hz).1)
      (fun z hz => hcurve z (Finset.mem_filter.mp hz).1)
      (fun _ hz => (Finset.mem_filter.mp hz).2.2) hμgood
      (fun z hz => hmatch z (Finset.mem_filter.mp hz).1) hproper
      (fun z hz => hcard z (Finset.mem_filter.mp hz).1)
      (fun z hz => hsupport z (Finset.mem_filter.mp hz).1)
    exact hc.trans (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 40 hn))
  have hmissing : missing.card ≤ n * d := card_missing_le R hirr.ne_zero q d n hRyz hn ω y hy
    S P A hcurve (fun z hz i hi => (hmatch z hz i).mp hi)
  have hdead : dead.card ≤ 2 * R.natDegree * d :=
    card_derivative_zero_le R hirr (by omega) hsep 1048575 w q d hRw hRyz hF S P hcurve
  have hcover : S ⊆ good ∪ missing ∪ dead := by
    intro z hz
    by_cases ha : A z ⊆ lam ω y R
    · by_cases hd : derivativeAlong R (P z) z = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hd⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hz, ha, hd⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, ha⟩))
  calc S.card ≤ (good ∪ missing ∪ dead).card := Finset.card_le_card hcover
    _ ≤ (good ∪ missing).card + dead.card := Finset.card_union_le _ _
    _ ≤ good.card + missing.card + dead.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 40 * n * d + n * d + 2 * R.natDegree * d :=
      Nat.add_le_add (Nat.add_le_add hgood hmissing) hdead
    _ = _ := by ring

end P64C7Case
end ProximityPrize.SubmissionBinaryLower
end UnitOfP64C7Case

-- Source unit P64C6Case.lean
section UnitOfP64C6Case
set_option Elab.async false

/-!
# Positive-bias bound for an outer-separable factor

Missing agreement positions cost `n*d`, derivative-zero curves cost `2h*d`,
and the remaining curves cost `16n*d`.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Case

open Polynomial P64Found P64LineOrder P64Incidence P64Cofactor P64C6Coordinates
  P64C6Geometry P64C6Incidence P64C6Exceptional BCHKSSubstitutionVanish

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

theorem separable_card_le (R : Tri) (hirr : Irreducible R) (hh : 1 ≤ R.natDegree)
    (hsep : Polynomial.derivative R ≠ 0) (D w q d n N β : ℕ) (hq : 0 < q)
    (hRw : P64Caps.Weighted.weightedSupportDegree R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (hn : Fintype.card ι ≤ n) (hnlarge : 625 ≤ n) (hN : 0 < N) (hNcap : N ≤ 500000)
    (hβ : 1000 * R.natDegree ≤ β)
    (hF : 2 * R.natDegree * w < Fintype.card F)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ i, (y i).natDegree ≤ q)
    (hβeq : (∑ i, lineOrd R (ω i) (y i)) + β = R.natDegree * (D + N))
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hcard : ∀ z ∈ S, D + N ≤ (A z).card)
    (hmatch : ∀ z ∈ S, ∀ i ∈ A z, (P z).eval (ω i) = (y i).eval z)
    (hsupport : ∀ z ∈ S, w < ∑ i ∈ A z, lineOrd R (ω i) (y i)) :
    S.card ≤ 17 * n * d + 2 * R.natDegree * d := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hS
    let good := S.filter fun z => A z ⊆ lam ω y R ∧ derivativeAlong R (P z) z ≠ 0
    let missing := S.filter fun z => ¬ A z ⊆ lam ω y R
    let dead := S.filter fun z => derivativeAlong R (P z) z = 0
    have hwlow : R.natDegree * D ≤ w := by
      have h := natDegree_mul_le_weightedSupportDegree R hirr.ne_zero D
      nlinarith
    have hβlt := beta_lt (fun i => lineOrd R (ω i) (y i)) (A z₀) R.natDegree D N w β
      hwlow (hsupport z₀ hz₀) hβeq
    have hβN : β ≤ 4 * R.natDegree * N := by nlinarith
    have hμgood : ∀ z ∈ good, ∀ i ∈ A z, 1 ≤ lineOrd R (ω i) (y i) := by
      intro z hz i hi
      have hline := (Finset.mem_filter.mp hz).2.1 hi
      have hp := (Finset.mem_filter.mp hline).2
      omega
    have hgood : good.card ≤ 16 * n * d := by
      apply P64C6Retained.card_le R hirr hh D w q d n N β hq hRw hRyz hn hnlarge hN hNcap
        hβ hβN ω y hy good P A (fun z => (A z).card - (D + N))
        (fun z hz => hP z (Finset.mem_filter.mp hz).1)
        (fun z hz => hcurve z (Finset.mem_filter.mp hz).1)
        (fun _ hz => (Finset.mem_filter.mp hz).2.2) hμgood
        (fun z hz => hmatch z (Finset.mem_filter.mp hz).1)
      · intro z hz
        exact normal_le_excess (fun i => lineOrd R (ω i) (y i)) (A z) w D N
          (hμgood z hz) (hcard z (Finset.mem_filter.mp hz).1)
          (hsupport z (Finset.mem_filter.mp hz).1)
      · intro z hz
        exact bias_leading (fun i => lineOrd R (ω i) (y i)) (A z) R.natDegree D N β
          (hcard z (Finset.mem_filter.mp hz).1) hβeq
    have hmissing : missing.card ≤ n * d :=
      card_missing_le R hirr.ne_zero q d n hRyz hn ω y hy S P A hcurve hmatch
    have hdead : dead.card ≤ 2 * R.natDegree * d :=
      card_derivative_zero_le R hirr (by omega) hsep D w q d hRw hRyz hF S P hcurve
    have hcover : S ⊆ good ∪ missing ∪ dead := by
      intro z hz
      by_cases ha : A z ⊆ lam ω y R
      · by_cases hd : derivativeAlong R (P z) z = 0
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hd⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hz, ha, hd⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, ha⟩))
    calc S.card ≤ (good ∪ missing ∪ dead).card := Finset.card_le_card hcover
      _ ≤ (good ∪ missing).card + dead.card := Finset.card_union_le _ _
      _ ≤ good.card + missing.card + dead.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 16 * n * d + n * d + 2 * R.natDegree * d :=
        Nat.add_le_add (Nat.add_le_add hgood hmissing) hdead
      _ = _ := by ring
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [he]

end P64C6Case
end ProximityPrize.SubmissionBinaryLower
end UnitOfP64C6Case

-- Source unit P64C6All.lean
section UnitOfP64C6All
set_option Elab.async false

-- merged module P64C6TwistTransfer
section Merged_P64C6TwistTransfer
set_option Elab.async false

/-!
# Degree and line-order transfers for Frobenius descent
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6TwistTransfer

open Polynomial P64Found P64LineOrder P64Cofactor

section CoefficientMap

variable {A B : Type*} [CommRing A] [CommRing B]

lemma weighted_map (f : A →+* B) (hf : Function.Injective f)
    (R : Polynomial (Polynomial A)) (D : ℕ) :
    P64Caps.Weighted.weightedSupportDegree (R.map (Polynomial.mapRingHom f)) D =
      P64Caps.Weighted.weightedSupportDegree R D := by
  unfold P64Caps.Weighted.weightedSupportDegree
  rw [Polynomial.support_map_of_injective R (Polynomial.map_injective _ hf)]
  apply Finset.sup_congr rfl
  intro j _
  rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom,
    Polynomial.natDegree_map_eq_of_injective hf]

lemma tord_map (f : A →+* B) (hf : Function.Injective f)
    (R : Polynomial (Polynomial A)) (hR : R ≠ 0) :
    tord (R.map (Polynomial.mapRingHom f)) = tord R := by
  have hmap : R.map (Polynomial.mapRingHom f) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ hf)).mpr hR
  apply le_antisymm
  · apply (le_tord_iff hR).mpr
    intro a b hab
    have hz := (le_tord_iff hmap).mp le_rfl a b hab
    simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom] at hz
    apply hf
    simpa using hz
  · apply (le_tord_iff hmap).mpr
    intro a b hab
    have hz := (le_tord_iff hR).mp le_rfl a b hab
    simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, hz, map_zero]

lemma shift_map (f : A →+* B) (R : Polynomial (Polynomial A)) (x y : A) :
    (Polynomial.Bivariate.shift R x y).map (Polynomial.mapRingHom f) =
      Polynomial.Bivariate.shift (R.map (Polynomial.mapRingHom f)) (f x) (f y) := by
  have hp : ∀ p : Polynomial A, (p.comp (Polynomial.X + Polynomial.C x)).map f =
      (p.map f).comp (Polynomial.X + Polynomial.C (f x)) := by
    intro p
    rw [Polynomial.map_comp]
    simp
  induction R using Polynomial.induction_on' with
  | add R S hR hS =>
      simpa [Polynomial.Bivariate.shift] using congrArg₂ (· + ·) hR hS
  | monomial j p =>
      simp [Polynomial.Bivariate.shift, Polynomial.monomial_comp, hp]

end CoefficientMap

section Frobenius

variable {F : Type} [Field F] [CharP F 2] [PerfectRing F 2]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

noncomputable def paramSquare : Tri →+* Tri :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.expand F 2).toRingHom)

theorem paramSquare_frobLift (R : Tri) : paramSquare (frobLift R) = R ^ 2 := by
  have hh : paramSquare.comp frobLift = frobenius Tri 2 := by
    ext c <;> simp [paramSquare, frobLift, frobenius_def]
  simpa [frobenius_def] using RingHom.congr_fun hh R

lemma frobLift_ne_zero {R : Tri} (hR : R ≠ 0) : frobLift R ≠ 0 := by
  intro hz
  have h := paramSquare_frobLift R
  rw [hz, map_zero] at h
  exact pow_ne_zero 2 hR h.symm

theorem spatial_weight_frobLift (R : Tri) (hR : R ≠ 0) (D : ℕ) :
    P64Caps.Weighted.weightedSupportDegree (frobLift R) D =
      2 * P64Caps.Weighted.weightedSupportDegree R D := by
  have hi : Function.Injective ((Polynomial.expand F 2).toRingHom : F[X] → F[X]) :=
    Polynomial.expand_injective (by norm_num)
  rw [← weighted_map (Polynomial.expand F 2).toRingHom hi (frobLift R) D]
  change P64Caps.Weighted.weightedSupportDegree (paramSquare (frobLift R)) D = _
  rw [paramSquare_frobLift, weightedSupportDegree_pow R hR D 2]

theorem parameter_weight_transfer (R : Tri) (q d : ℕ)
    (hw : WtLE 0 q 1 d (frobLift R)) : WtLE 0 (2 * q) 1 d R := by
  intro a b l hn
  have hn' : c3 (frobLift R) (a * 2) (b * 2) l ≠ 0 := by
    unfold c3
    rw [coeff_coeff_frobLift, Polynomial.coeff_map]
    exact fun hz => hn (by simpa [c3] using hz)
  have h := hw (a * 2) (b * 2) l hn'
  nlinarith

theorem lineOrd_frobLift (R : Tri) (hR : R ≠ 0) (x : F) (y : F[X]) :
    lineOrd (frobLift R) x y = 2 * lineOrd R x (Polynomial.expand F 2 y) := by
  let f : F[X] →+* F[X] := (Polynomial.expand F 2).toRingHom
  have hf : Function.Injective f := Polynomial.expand_injective (by norm_num)
  have heq : (lineShift (frobLift R) x y).map (Polynomial.mapRingHom f) =
      lineShift (R ^ 2) x (Polynomial.expand F 2 y) := by
    change (Polynomial.Bivariate.shift (frobLift R) (Polynomial.C x) y).map
      (Polynomial.mapRingHom f) = _
    rw [shift_map]
    have hx : f (Polynomial.C x) = Polynomial.C x := by simp [f]
    rw [hx]
    change lineShift (paramSquare (frobLift R)) x (Polynomial.expand F 2 y) = _
    rw [paramSquare_frobLift]
  have ht := tord_map f hf (lineShift (frobLift R) x y)
    ((lineShift_eq_zero_iff _ x y).not.mpr (frobLift_ne_zero hR))
  rw [heq] at ht
  change lineOrd (R ^ 2) x (Polynomial.expand F 2 y) = lineOrd (frobLift R) x y at ht
  rw [lineOrd_pow hR] at ht
  exact ht.symm

end Frobenius

end P64C6TwistTransfer
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6TwistTransfer

-- merged module P64C6All
section Merged_P64C6All
set_option Elab.async false

/-!
# Positive-bias factors, including Frobenius descent
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6All

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Finite P64C6Retained
  P64C6TwistTransfer

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [PerfectRing F 2]
  [Fintype ι] [DecidableEq ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree
local notation "ev" => BCHKSSubstitutionVanish.triEval

noncomputable def gap (R : Tri) (ω : ι ↪ F) (y : ι → F[X]) (D N : ℕ) : ℕ :=
  R.natDegree * (D + N) - ∑ i, lineOrd R (ω i) (y i)

lemma gap_frobLift (R : Tri) (hR : R ≠ 0) (ω : ι ↪ F) (y : ι → F[X]) (D N : ℕ) :
    gap (frobLift R) ω y D N = 2 * gap R ω (fun i => Polynomial.expand F 2 (y i)) D N := by
  unfold gap
  rw [natDegree_frobLift]
  simp_rw [lineOrd_frobLift R hR]
  rw [← Finset.mul_sum]
  rw [show R.natDegree * 2 * (D + N) = 2 * (R.natDegree * (D + N)) by ring]
  omega

lemma yz_le_twice (R : Tri) (hR : R ≠ 0) (q d : ℕ) (hq : 0 < q)
    (hw : WtLE 0 q 1 d R) : P64Caps.YZ.yzSupportDegree R 1 ≤ 2 * d := by
  have hqh := outer_weight_le R hR q d hw
  have hh : R.natDegree ≤ d := by
    have hm := Nat.mul_le_mul_right R.natDegree (Nat.succ_le_of_lt hq)
    nlinarith
  unfold P64Caps.YZ.yzSupportDegree
  apply Finset.sup_le
  intro j hj
  have hjh : j ≤ R.natDegree := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
  have hcoef : Polynomial.Bivariate.degreeX (R.coeff j) ≤ d := by
    unfold Polynomial.Bivariate.degreeX
    apply Finset.sup_le
    intro a _
    exact coefficient_parameter_degree R q d hw j a
  omega

theorem card_le (R : Tri) (hirr : Irreducible R) (hh : 1 ≤ R.natDegree)
    (D q d n N : ℕ) (hq : 0 < q) (hRyz : WtLE 0 q 1 d R)
    (hn : Fintype.card ι ≤ n) (hnlarge : 625 ≤ n) (hN : 0 < N) (hNcap : N ≤ 500000)
    (hF : 2 * R.natDegree * wd R D < Fintype.card F)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ i, (y i).natDegree ≤ q)
    (hβ : 1000 * R.natDegree ≤ gap R ω y D N)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, ev R z (P z) = 0)
    (hcard : ∀ z ∈ S, D + N ≤ (A z).card)
    (hmatch : ∀ z ∈ S, ∀ i ∈ A z, (P z).eval (ω i) = (y i).eval z)
    (hsupport : ∀ z ∈ S, wd R D < ∑ i ∈ A z, lineOrd R (ω i) (y i)) :
    S.card ≤ 17 * n * d + 4 * R.natDegree * d := by
  classical
  generalize heq : R.natDegree = h
  induction h using Nat.strong_induction_on generalizing R q y S P A with
  | ind h ih =>
    rw [← heq]
    by_cases hY : Polynomial.derivative R = 0
    · by_cases hX : P64Incidence.dXPoly R = 0
      · let T := twistPoly R
        have hback : frobLift T = R := frobLift_twistPoly R hY hX
        have hTi : Irreducible T := irreducible_twistPoly R hirr hY hX
        have hdeg : R.natDegree = T.natDegree * 2 := by rw [← hback, natDegree_frobLift]
        have hTpos : 1 ≤ T.natDegree := by omega
        have hTlt : T.natDegree < h := by omega
        have hspace : wd R D = 2 * wd T D := by
          rw [← hback, spatial_weight_frobLift T hTi.ne_zero D]
        let y' : ι → F[X] := fun i => Polynomial.expand F 2 (y i)
        let S' := S.image (sqrtF : F → F)
        let P' : F → F[X] := fun t => P (t ^ 2)
        let A' : F → Finset ι := fun t => A (t ^ 2)
        have hSq : ∀ t ∈ S', t ^ 2 ∈ S := by
          intro t ht
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
          simpa using hz
        have hScard : S'.card = S.card := Finset.card_image_of_injective S sqrtF_injective
        have hwt : WtLE 0 (2 * q) 1 d T := by
          apply parameter_weight_transfer T q d
          rwa [hback]
        have hy' : ∀ i, (y' i).natDegree ≤ 2 * q := by
          intro i
          dsimp [y']
          rw [Polynomial.natDegree_expand]
          simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 (hy i)
        have hF' : 2 * T.natDegree * wd T D < Fintype.card F := by
          calc _ ≤ 2 * R.natDegree * wd R D :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
            _ < _ := hF
        have hβ' : 1000 * T.natDegree ≤ gap T ω y' D N := by
          have hg : gap R ω y D N = 2 * gap T ω y' D N := by
            rw [← hback, gap_frobLift T hTi.ne_zero]
          rw [hg, hdeg] at hβ
          omega
        have hP' : ∀ t ∈ S', (P' t).natDegree ≤ D := fun t ht => hP _ (hSq t ht)
        have hcurve' : ∀ t ∈ S', ev T t (P' t) = 0 := by
          intro t ht
          have hc := hcurve _ (hSq t ht)
          rw [← hback] at hc
          have he : ev (frobLift T) (t ^ 2) (P' t) = (ev T t (P' t)) ^ 2 :=
            triEval_frobLift T t (P' t)
          have hp : (ev T t (P' t)) ^ 2 = 0 := he.symm.trans hc
          exact eq_zero_of_pow_eq_zero hp
        have hcard' : ∀ t ∈ S', D + N ≤ (A' t).card := fun t ht => hcard _ (hSq t ht)
        have hmatch' : ∀ t ∈ S', ∀ i ∈ A' t, (P' t).eval (ω i) = (y' i).eval t := by
          intro t ht i hi
          simpa [P', y', Polynomial.expand_eval] using hmatch _ (hSq t ht) i hi
        have hsupp' : ∀ t ∈ S', wd T D < ∑ i ∈ A' t, lineOrd T (ω i) (y' i) := by
          intro t ht
          have hs := hsupport _ (hSq t ht)
          have hm : ∀ i, lineOrd R (ω i) (y i) = 2 * lineOrd T (ω i) (y' i) := by
            intro i
            rw [← hback, lineOrd_frobLift T hTi.ne_zero]
          simp_rw [hm] at hs
          rw [← Finset.mul_sum, hspace] at hs
          change wd T D < ∑ i ∈ A (t ^ 2), lineOrd T (ω i) (y' i)
          exact (by omega)
        have hbT : S'.card ≤ 17 * n * d + 4 * T.natDegree * d := by
          exact ih T.natDegree hTlt (R := T) (hirr := hTi) (hh := hTpos)
            (q := 2 * q) (hq := by omega) (hRyz := hwt) (hF := hF')
            (y := y') (hy := hy') (hβ := hβ') (S := S') (P := P') (A := A')
            (hP := hP') (hcurve := hcurve') (hcard := hcard') (hmatch := hmatch')
            (hsupport := hsupp') (heq := rfl)
        rw [hScard] at hbT
        exact hbT.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d
          (Nat.mul_le_mul_left 4 (by omega))) _)
      · have hc := P64Incidence.card_le_of_inseparable R hirr (by omega) hY hX (wd R D)
          (P64Resultant.coeff_natDegree_le_weighted R D) hF S P hcurve
        have hyz := yz_le_twice R hirr.ne_zero q d hq hRyz
        have hm := Nat.mul_le_mul_left (2 * R.natDegree) hyz
        nlinarith
    · let β := gap R ω y D N
      have hβpos : 0 < β := by dsimp [β]; omega
      have hsum : (∑ i, lineOrd R (ω i) (y i)) ≤ R.natDegree * (D + N) := by
        dsimp [β, gap] at hβpos
        omega
      have hβeq : (∑ i, lineOrd R (ω i) (y i)) + β = R.natDegree * (D + N) := by
        dsimp [β, gap]
        omega
      have hc := P64C6Case.separable_card_le R hirr hh hY D (wd R D) q d n N β hq le_rfl
        hRyz hn hnlarge hN hNcap hβ hF ω y hy hβeq S P A hP hcurve hcard hmatch hsupport
      nlinarith

end P64C6All
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6All
end UnitOfP64C6All

-- Source unit P64C7All.lean
section UnitOfP64C7All
set_option Elab.async false

/-!
# The low-bias bound with Frobenius descent

The profile inequality, low-bias condition, and full-line count are all
preserved when the two spatial variables descend through Frobenius.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7All

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6TwistTransfer P64C7Case

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [PerfectRing F 2]
  [Fintype ι] [DecidableEq ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree
local notation "ev" => BCHKSSubstitutionVanish.triEval

lemma degree_ge_three (R : Tri) (hirr : Irreducible R) (hh : 1 ≤ R.natDegree)
    (hn : Fintype.card ι ≤ 2097152) (ω : ι ↪ F) (y : ι → F[X])
    (hfull : (fullLines R ω y).card < 208984)
    (hβ : R.natDegree * 1481911 < ∑ i, lineOrd R (ω i) (y i)) : 3 ≤ R.natDegree := by
  have ht : ∀ i, lineOrd R (ω i) (y i) ≤ R.natDegree - 1 + if i ∈ fullLines R ω y then 1 else 0 := by
    intro i
    have hm := lineOrd_le_natDegree_of_irreducible hirr hh (ω i) (y i)
    split_ifs with hi
    · omega
    · have he : lineOrd R (ω i) (y i) ≠ R.natDegree := by simpa [fullLines] using hi
      omega
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => ht i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const_zero, add_zero, mul_one] at hs
  have hm := Nat.mul_le_mul_right (R.natDegree - 1) hn
  omega

lemma fullLines_frobLift (R : Tri) (hR : R ≠ 0) (ω : ι ↪ F) (y : ι → F[X]) :
    fullLines (frobLift R) ω y = fullLines R ω (fun i => Polynomial.expand F 2 (y i)) := by
  ext i
  simp only [fullLines, Finset.mem_filter, Finset.mem_univ, true_and,
    natDegree_frobLift, lineOrd_frobLift R hR]
  omega

theorem card_le (R : Tri) (hirr : Irreducible R) (hh : 1 ≤ R.natDegree)
    (q d : ℕ) (hq : 0 < q) (hRyz : WtLE 0 q 1 d R)
    (hn : Fintype.card ι ≤ 2097152)
    (hF : 2 * R.natDegree * wd R 1048575 < Fintype.card F)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ i, (y i).natDegree ≤ q)
    (hβ : R.natDegree * 1481911 < ∑ i, lineOrd R (ω i) (y i))
    (hfull : (fullLines R ω y).card < 208984)
    (hprofile : 2 * (R.natDegree : ℤ) * wd R 1048575 - R.natDegree ^ 2 * 1048575 -
      (∑ i, (lineOrd R (ω i) (y i) : ℤ) ^ 2) ≤ 65536 * R.natDegree ^ 2)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ 1048575)
    (hcurve : ∀ z ∈ S, ev R z (P z) = 0)
    (hcard : ∀ z ∈ S, 1482911 ≤ (A z).card)
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ A z ↔ (P z).eval (ω i) = (y i).eval z)
    (hsupport : ∀ z ∈ S, wd R 1048575 < ∑ i ∈ A z, lineOrd R (ω i) (y i)) :
    S.card ≤ 41 * 2097152 * d + 4 * R.natDegree * d := by
  classical
  generalize heq : R.natDegree = h
  induction h using Nat.strong_induction_on generalizing R q y S P A with
  | ind h ih =>
    rw [← heq]
    have hthree := degree_ge_three R hirr hh hn ω y hfull hβ
    by_cases hY : Polynomial.derivative R = 0
    · by_cases hX : P64Incidence.dXPoly R = 0
      · let T := twistPoly R
        have hback : frobLift T = R := frobLift_twistPoly R hY hX
        have hTi : Irreducible T := irreducible_twistPoly R hirr hY hX
        have hdeg : R.natDegree = T.natDegree * 2 := by rw [← hback, natDegree_frobLift]
        have hTpos : 1 ≤ T.natDegree := by omega
        have hTlt : T.natDegree < h := by omega
        have hspace : wd R 1048575 = 2 * wd T 1048575 := by
          rw [← hback, spatial_weight_frobLift T hTi.ne_zero 1048575]
        let y' : ι → F[X] := fun i => Polynomial.expand F 2 (y i)
        let S' := S.image (sqrtF : F → F)
        let P' : F → F[X] := fun t => P (t ^ 2)
        let A' : F → Finset ι := fun t => A (t ^ 2)
        have hSq : ∀ t ∈ S', t ^ 2 ∈ S := by
          intro t ht
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
          simpa using hz
        have hScard : S'.card = S.card := Finset.card_image_of_injective S sqrtF_injective
        have hwt : WtLE 0 (2 * q) 1 d T := by
          apply parameter_weight_transfer T q d
          rwa [hback]
        have hy' : ∀ i, (y' i).natDegree ≤ 2 * q := by
          intro i
          dsimp [y']
          rw [Polynomial.natDegree_expand]
          simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 (hy i)
        have hF' : 2 * T.natDegree * wd T 1048575 < Fintype.card F := by
          calc _ ≤ 2 * R.natDegree * wd R 1048575 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
            _ < _ := hF
        have hm : ∀ i, lineOrd R (ω i) (y i) = 2 * lineOrd T (ω i) (y' i) := by
          intro i
          rw [← hback, lineOrd_frobLift T hTi.ne_zero]
        have hβ' : T.natDegree * 1481911 < ∑ i, lineOrd T (ω i) (y' i) := by
          simp_rw [hm] at hβ
          rw [← Finset.mul_sum, hdeg] at hβ
          apply Nat.lt_of_mul_lt_mul_left (a := 2)
          convert hβ using 1 <;> ring
        have hfull' : (fullLines T ω y').card < 208984 := by
          rwa [← hback, fullLines_frobLift T hTi.ne_zero] at hfull
        have hprofile' : 2 * (T.natDegree : ℤ) * wd T 1048575 - T.natDegree ^ 2 * 1048575 -
            (∑ i, (lineOrd T (ω i) (y' i) : ℤ) ^ 2) ≤ 65536 * T.natDegree ^ 2 := by
          rw [hdeg, hspace] at hprofile
          simp_rw [hm, Nat.cast_mul, Nat.cast_ofNat, mul_pow] at hprofile
          rw [← Finset.mul_sum] at hprofile
          nlinarith only [hprofile]
        have hP' : ∀ t ∈ S', (P' t).natDegree ≤ 1048575 := fun t ht => hP _ (hSq t ht)
        have hcurve' : ∀ t ∈ S', ev T t (P' t) = 0 := by
          intro t ht
          have hc := hcurve _ (hSq t ht)
          rw [← hback] at hc
          have he : ev (frobLift T) (t ^ 2) (P' t) = (ev T t (P' t)) ^ 2 :=
            triEval_frobLift T t (P' t)
          exact eq_zero_of_pow_eq_zero (he.symm.trans hc)
        have hcard' : ∀ t ∈ S', 1482911 ≤ (A' t).card := fun t ht => hcard _ (hSq t ht)
        have hmatch' : ∀ t ∈ S', ∀ i, i ∈ A' t ↔ (P' t).eval (ω i) = (y' i).eval t := by
          intro t ht i
          simpa [P', y', Polynomial.expand_eval] using hmatch _ (hSq t ht) i
        have hsupp' : ∀ t ∈ S', wd T 1048575 < ∑ i ∈ A' t, lineOrd T (ω i) (y' i) := by
          intro t ht
          have hs := hsupport _ (hSq t ht)
          simp_rw [hm] at hs
          rw [← Finset.mul_sum, hspace] at hs
          change wd T 1048575 < ∑ i ∈ A (t ^ 2), lineOrd T (ω i) (y' i)
          omega
        have hbT : S'.card ≤ 41 * 2097152 * d + 4 * T.natDegree * d := by
          exact ih T.natDegree hTlt (R := T) (hirr := hTi) (hh := hTpos)
            (q := 2 * q) (hq := by omega) (hRyz := hwt) (hF := hF')
            (y := y') (hy := hy') (hβ := hβ') (hfull := hfull') (hprofile := hprofile')
            (S := S') (P := P') (A := A') (hP := hP') (hcurve := hcurve')
            (hcard := hcard') (hmatch := hmatch') (hsupport := hsupp') (heq := rfl)
        rw [hScard] at hbT
        exact hbT.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d
          (Nat.mul_le_mul_left 4 (by omega))) _)
      · have hc := P64Incidence.card_le_of_inseparable R hirr (by omega) hY hX (wd R 1048575)
          (P64Resultant.coeff_natDegree_le_weighted R 1048575) hF S P hcurve
        have hyz := P64C6All.yz_le_twice R hirr.ne_zero q d hq hRyz
        have hm := Nat.mul_le_mul_left (2 * R.natDegree) hyz
        nlinarith
    · have hc := separable_card_le R hirr hthree hY (wd R 1048575) q d 2097152 hq le_rfl hRyz
        hn hF ω y hy hprofile (by omega) S P A hP hcurve hcard hmatch hsupport
      nlinarith

end P64C7All
end ProximityPrize.SubmissionBinaryLower
end UnitOfP64C7All
