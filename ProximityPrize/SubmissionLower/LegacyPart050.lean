-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart048
import ProximityPrize.SubmissionLower.LegacyPart049
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace los
set_option autoImplicit false
noncomputable section
open IsLocalRing k4t gfm gfq ljF lln
section LaurEmbed
variable {C K : Type*} [Field C] [Field K] [Algebra C K]
private def lpn {S : k6J C K} (π : ljD S) :
    Multiplicative (ℤ × ℤ) →* K where
  toFun p := π.u ^ (Multiplicative.toAdd p).1 * π.v ^ (Multiplicative.toAdd p).2
  map_one' := by simp
  map_mul' p q := by
    change π.u ^ ((Multiplicative.toAdd p).1 + (Multiplicative.toAdd q).1) *
        π.v ^ ((Multiplicative.toAdd p).2 + (Multiplicative.toAdd q).2) = _
    rw [zpow_add₀ π.lkG, zpow_add₀ π.lkH]; ring
def lpa {S : k6J C K} (π : ljD S) : llb C →ₐ[C] K :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId C K) (lpn π) fun _ _ => Algebra.commutes _ _
lemma lpm {S : k6J C K} (π : ljD S) (p : ℤ × ℤ) (c : C) :
    lpa π (AddMonoidAlgebra.single p c) = algebraMap C K c * (π.u ^ p.1 * π.v ^ p.2) := by
  change AddMonoidAlgebra.liftNC (Algebra.ofId C K).toRingHom (lpn π) (AddMonoidAlgebra.single p c) = _
  rw [AddMonoidAlgebra.liftNC_single]; rfl
lemma lpl {S : k6J C K} (π : ljD S) (i j : ℤ) :
    lpa π (mon C i j) = π.u ^ i * π.v ^ j := by
  unfold mon; rw [lpm, map_one, one_mul]
lemma lpi {S : k6J C K} (π : ljD S) (f : llb C) :
    lpa π f = ∑ p ∈ f.coeff.support, algebraMap C K (f.coeff p) * (π.u ^ p.1 * π.v ^ p.2) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => lpm π p (f.coeff p)
lemma lpj {S : k6J C K} (π : ljD S) :
    Function.Injective (lpa π) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  classical
  let N : ℕ := f.coeff.support.sup fun p => max (-p.1).toNat (-p.2).toNat
  let g : llb C := mon C (N : ℤ) (N : ℤ) * f
  have hg_nonneg : ∀ p ∈ g.coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2 := fun p hp => by
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [lnv] at h1
    have hmem := Finsupp.mem_support_iff.mpr h1
    have hle : max (-(p.1 - (N : ℤ))).toNat (-(p.2 - (N : ℤ))).toNat ≤ N :=
      Finset.le_sup (f := fun q : ℤ × ℤ => max (-q.1).toNat (-q.2).toNat) hmem
    omega
  have hg_ev0 : lpa π g = 0 := by
    rw [map_mul, hf, mul_zero]
  let P : MvPolynomial (Fin 2) C :=
    ∑ p ∈ g.coeff.support,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![p.1.toNat, p.2.toNat]) (g.coeff p)
  have hP_ev : MvPolynomial.aeval (![π.u, π.v] : Fin 2 → K) P = 0 := by
    rw [← hg_ev0, lpi, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := hg_nonneg p hp
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    have h0 : (Finsupp.equivFunOnFinite.symm ![p.1.toNat, p.2.toNat]) 0 = p.1.toNat := rfl
    have h1 : (Finsupp.equivFunOnFinite.symm ![p.1.toNat, p.2.toNat]) 1 = p.2.toNat := rfl
    rw [h0, h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← zpow_natCast π.u, ← zpow_natCast π.v, Int.toNat_of_nonneg hp1, Int.toNat_of_nonneg hp2]
  have hP0 : P = 0 := (algebraicIndependent_iff.mp π.ljH) P hP_ev
  have hg0 : g = 0 := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hp : p ∈ g.coeff.support
    · obtain ⟨hp1, hp2⟩ := hg_nonneg p hp
      let e : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![p.1.toNat, p.2.toNat]
      have hce : P.coeff e = 0 := by rw [hP0]; simp
      rw [MvPolynomial.coeff_sum] at hce
      rw [Finset.sum_eq_single p
        (fun q hq hne => by
          rw [MvPolynomial.coeff_monomial]
          have hne' : Finsupp.equivFunOnFinite.symm ![q.1.toNat, q.2.toNat] ≠ e := by
            intro heq; apply hne
            obtain ⟨hq1, hq2⟩ := hg_nonneg q hq
            have h0 : q.1.toNat = p.1.toNat := congr_arg (fun v => v 0) heq
            have h1 : q.2.toNat = p.2.toNat := congr_arg (fun v => v 1) heq
            ext <;> omega
          simp [hne'])
        (fun h => absurd hp h), MvPolynomial.coeff_monomial] at hce
      simpa [e] using hce
    · exact Finsupp.notMem_support_iff.mp hp
  have hf_eq : f = mon C (-(N : ℤ)) (-(N : ℤ)) * g := by
    dsimp only [g]; rw [← mul_assoc, lnr]; simp [lnu]
  rw [hf_eq, hg0, mul_zero]
lemma lpd {S : k6J C K} (π : ljD S) {a : llb C} (ha : a ∈ A0 C) :
    lpa π a ∈ π.P 0 := by
  rw [lkK] at ha
  refine Algebra.adjoin_induction ?_ (fun c => by rw [AlgHom.commutes]; exact (π.P 0).algebraMap_mem c)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact (π.P 0).add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact (π.P 0).mul_mem h1 h2) ha
  rintro _ (rfl | rfl)
  · rw [lpl, zpow_one, zpow_zero, mul_one]; exact π.lkA 0 1
  · rw [lpl, zpow_zero, zpow_one, one_mul]; exact π.lkA 0 2
lemma lpf {S : k6J C K} (π : ljD S) {a : llb C} (ha : a ∈ A1 C) :
    lpa π a ∈ π.P 1 := by
  rw [lkN] at ha
  refine Algebra.adjoin_induction ?_ (fun c => by rw [AlgHom.commutes]; exact (π.P 1).algebraMap_mem c)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact (π.P 1).add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact (π.P 1).mul_mem h1 h2) ha
  rintro _ (rfl | rfl)
  · rw [lpl, zpow_neg_one, zpow_zero, mul_one]
    change (π.y 1 / π.y 0)⁻¹ ∈ π.P 1; rw [inv_div]; exact π.lkA 1 0
  · rw [lpl, zpow_neg_one, zpow_one]
    have hvu : π.u⁻¹ * π.v = π.y 2 / π.y 1 := by
      change (π.y 1 / π.y 0)⁻¹ * (π.y 2 / π.y 0) = π.y 2 / π.y 1
      field_simp [π.lkI 0, π.lkI 1]
    rw [hvu]; exact π.lkA 1 2
lemma lpg {S : k6J C K} (π : ljD S) {a : llb C} (ha : a ∈ A2 C) :
    lpa π a ∈ π.P 2 := by
  rw [lkQ] at ha
  refine Algebra.adjoin_induction ?_ (fun c => by rw [AlgHom.commutes]; exact (π.P 2).algebraMap_mem c)
    (fun _ _ _ _ h1 h2 => by rw [map_add]; exact (π.P 2).add_mem h1 h2)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact (π.P 2).mul_mem h1 h2) ha
  rintro _ (rfl | rfl)
  · rw [lpl, zpow_zero, zpow_neg_one, one_mul]
    change (π.y 2 / π.y 0)⁻¹ ∈ π.P 2; rw [inv_div]; exact π.lkA 2 0
  · rw [lpl, zpow_one, zpow_neg_one]
    have huv : π.u * π.v⁻¹ = π.y 1 / π.y 2 := by
      change (π.y 1 / π.y 0) * (π.y 2 / π.y 0)⁻¹ = π.y 1 / π.y 2
      field_simp [π.lkI 0, π.lkI 2]
    rw [huv]; exact π.lkA 2 1
lemma lpq {S : k6J C K} (π : ljD S) {x : K} (hx : x ∈ π.P 0) :
    ∃ a : A0 C, lpa π a.1 = x := by
  refine Algebra.adjoin_induction ?_
    (fun c => ⟨algebraMap C (A0 C) c, by rw [Subalgebra.coe_algebraMap, AlgHom.commutes]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [Subalgebra.coe_add, map_add, ha, hb]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [Subalgebra.coe_mul, map_mul, ha, hb]⟩) hx
  rintro _ ⟨b, rfl⟩
  fin_cases b
  · exact ⟨1, by rw [OneMemClass.coe_one, map_one]; exact (div_self (π.lkI 0)).symm⟩
  · exact ⟨uA0, by change lpa π (mon C 1 0) = π.y 1 / π.y 0; rw [lpl, zpow_one, zpow_zero, mul_one]; rfl⟩
  · exact ⟨vA0, by change lpa π (mon C 0 1) = π.y 2 / π.y 0; rw [lpl, zpow_zero, zpow_one, one_mul]; rfl⟩
lemma lpr {S : k6J C K} (π : ljD S) {x : K} (hx : x ∈ π.P 1) :
    ∃ a : A1 C, lpa π a.1 = x := by
  refine Algebra.adjoin_induction ?_
    (fun c => ⟨algebraMap C (A1 C) c, by rw [Subalgebra.coe_algebraMap, AlgHom.commutes]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [Subalgebra.coe_add, map_add, ha, hb]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [Subalgebra.coe_mul, map_mul, ha, hb]⟩) hx
  rintro _ ⟨b, rfl⟩
  fin_cases b
  · refine ⟨ln2, ?_⟩
    change lpa π (mon C (-1) 0) = π.y 0 / π.y 1
    rw [lpl, zpow_neg_one, zpow_zero, mul_one]; change (π.y 1 / π.y 0)⁻¹ = _; rw [inv_div]
  · exact ⟨1, by rw [OneMemClass.coe_one, map_one]; exact (div_self (π.lkI 1)).symm⟩
  · refine ⟨lob, ?_⟩
    change lpa π (mon C (-1) 1) = π.y 2 / π.y 1
    rw [lpl, zpow_neg_one, zpow_one]
    change (π.y 1 / π.y 0)⁻¹ * (π.y 2 / π.y 0) = π.y 2 / π.y 1
    field_simp [π.lkI 0, π.lkI 1]
lemma lps {S : k6J C K} (π : ljD S) {x : K} (hx : x ∈ π.P 2) :
    ∃ a : A2 C, lpa π a.1 = x := by
  refine Algebra.adjoin_induction ?_
    (fun c => ⟨algebraMap C (A2 C) c, by rw [Subalgebra.coe_algebraMap, AlgHom.commutes]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [Subalgebra.coe_add, map_add, ha, hb]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [Subalgebra.coe_mul, map_mul, ha, hb]⟩) hx
  rintro _ ⟨b, rfl⟩
  fin_cases b
  · refine ⟨ln8, ?_⟩
    change lpa π (mon C 0 (-1)) = π.y 0 / π.y 2
    rw [lpl, zpow_zero, zpow_neg_one, one_mul]; change (π.y 2 / π.y 0)⁻¹ = _; rw [inv_div]
  · refine ⟨ln6, ?_⟩
    change lpa π (mon C 1 (-1)) = π.y 1 / π.y 2
    rw [lpl, zpow_one, zpow_neg_one]
    change (π.y 1 / π.y 0) * (π.y 2 / π.y 0)⁻¹ = π.y 1 / π.y 2
    field_simp [π.lkI 0, π.lkI 2]
  · exact ⟨1, by rw [OneMemClass.coe_one, map_one]; exact (div_self (π.lkI 2)).symm⟩
def loV {S : k6J C K} (π : ljD S) : A0 C ≃ₐ[C] π.P 0 :=
  AlgEquiv.ofBijective
    ((lpa π).comp (A0 C).val |>.codRestrict (π.P 0) fun a => lpd π a.2)
    ⟨fun _ _ h => Subtype.ext (lpj π (congr_arg Subtype.val h)),
     fun y => let ⟨a, ha⟩ := lpq π y.2; ⟨a, Subtype.ext ha⟩⟩
def loW {S : k6J C K} (π : ljD S) : A1 C ≃ₐ[C] π.P 1 :=
  AlgEquiv.ofBijective
    ((lpa π).comp (A1 C).val |>.codRestrict (π.P 1) fun a => lpf π a.2)
    ⟨fun _ _ h => Subtype.ext (lpj π (congr_arg Subtype.val h)),
     fun y => let ⟨a, ha⟩ := lpr π y.2; ⟨a, Subtype.ext ha⟩⟩
def loY {S : k6J C K} (π : ljD S) : A2 C ≃ₐ[C] π.P 2 :=
  AlgEquiv.ofBijective
    ((lpa π).comp (A2 C).val |>.codRestrict (π.P 2) fun a => lpg π a.2)
    ⟨fun _ _ h => Subtype.ext (lpj π (congr_arg Subtype.val h)),
     fun y => let ⟨a, ha⟩ := lps π y.2; ⟨a, Subtype.ext ha⟩⟩
lemma lpb {S : k6J C K} (π : ljD S) {D : S.toProjModel.gfg}
    (h0 : π.B 0 ≤ D.1) (h1 : π.B 1 ≤ D.1) {a : llb C} (ha : a ∈ A01 C) :
    lpa π a ∈ D.1 := by
  rw [lpi]
  refine D.1.sum_mem fun p hp => D.1.mul_mem (D.1.algebraMap_mem _) ?_
  have hp2 : 0 ≤ p.2 := ha p hp
  have hu : π.u ∈ D.1 := h0 (π.ljE 0 (π.lkA 0 1))
  have huinv : π.u⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 1 ∈ D.1 := h1 (π.ljE 1 (π.lkA 1 0))
    change (π.y 1 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hv : π.v ∈ D.1 := h0 (π.ljE 0 (π.lkA 0 2))
  have hupow : π.u ^ p.1 ∈ D.1 := by
    cases p.1 with
    | ofNat n => change π.u ^ (n : ℤ) ∈ D.1; rw [zpow_natCast]; exact D.1.toSubring.pow_mem hu n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact D.1.toSubring.pow_mem huinv (n + 1)
  have hvpow : π.v ^ p.2 ∈ D.1 := by
    rw [← Int.toNat_of_nonneg hp2, zpow_natCast]; exact D.1.toSubring.pow_mem hv p.2.toNat
  exact D.1.mul_mem hupow hvpow
lemma lpc {S : k6J C K} (π : ljD S) {D : S.toProjModel.gfg}
    (h0 : π.B 0 ≤ D.1) (h2 : π.B 2 ≤ D.1) {a : llb C} (ha : a ∈ A02 C) :
    lpa π a ∈ D.1 := by
  rw [lpi]
  refine D.1.sum_mem fun p hp => D.1.mul_mem (D.1.algebraMap_mem _) ?_
  have hp1 : 0 ≤ p.1 := ha p hp
  have hu : π.u ∈ D.1 := h0 (π.ljE 0 (π.lkA 0 1))
  have hv : π.v ∈ D.1 := h0 (π.ljE 0 (π.lkA 0 2))
  have hvinv : π.v⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 2 ∈ D.1 := h2 (π.ljE 2 (π.lkA 2 0))
    change (π.y 2 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hupow : π.u ^ p.1 ∈ D.1 := by
    rw [← Int.toNat_of_nonneg hp1, zpow_natCast]; exact D.1.toSubring.pow_mem hu p.1.toNat
  have hvpow : π.v ^ p.2 ∈ D.1 := by
    cases p.2 with
    | ofNat n => change π.v ^ (n : ℤ) ∈ D.1; rw [zpow_natCast]; exact D.1.toSubring.pow_mem hv n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact D.1.toSubring.pow_mem hvinv (n + 1)
  exact D.1.mul_mem hupow hvpow
lemma lpe {S : k6J C K} (π : ljD S) {D : S.toProjModel.gfg}
    (h1 : π.B 1 ≤ D.1) (h2 : π.B 2 ≤ D.1) {a : llb C} (ha : a ∈ A12 C) :
    lpa π a ∈ D.1 := by
  rw [lpi]
  refine D.1.sum_mem fun p hp => D.1.mul_mem (D.1.algebraMap_mem _) ?_
  have hsum : p.1 + p.2 ≤ 0 := ha p hp
  have huinv : π.u⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 1 ∈ D.1 := h1 (π.ljE 1 (π.lkA 1 0))
    change (π.y 1 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hvinv : π.v⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 2 ∈ D.1 := h2 (π.ljE 2 (π.lkA 2 0))
    change (π.y 2 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hvu : π.u⁻¹ * π.v ∈ D.1 := by
    have : π.y 2 / π.y 1 ∈ D.1 := h1 (π.ljE 1 (π.lkA 1 2))
    rwa [show π.y 2 / π.y 1 = π.u⁻¹ * π.v from by
      change π.y 2 / π.y 1 = (π.y 1 / π.y 0)⁻¹ * (π.y 2 / π.y 0); field_simp [π.lkI 0, π.lkI 1]] at this
  have huv : π.u * π.v⁻¹ ∈ D.1 := by
    have : π.y 1 / π.y 2 ∈ D.1 := h2 (π.ljE 2 (π.lkA 2 1))
    rwa [show π.y 1 / π.y 2 = π.u * π.v⁻¹ from by
      change π.y 1 / π.y 2 = (π.y 1 / π.y 0) * (π.y 2 / π.y 0)⁻¹; field_simp [π.lkI 0, π.lkI 2]] at this
  by_cases hp2 : 0 ≤ p.2
  · let a' := (-(p.1 + p.2)).toNat
    let b' := p.2.toNat
    have hEq : π.u ^ p.1 * π.v ^ p.2 = (π.u⁻¹) ^ a' * (π.u⁻¹ * π.v) ^ b' := by
      rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, inv_zpow, inv_zpow,
        ← zpow_neg, ← zpow_neg, ← mul_assoc, ← zpow_add₀ π.lkG]
      congr 1
      · congr 1; simp only [a', b', Int.toNat_of_nonneg (show 0 ≤ -(p.1 + p.2) by omega),
          Int.toNat_of_nonneg hp2]; omega
      · congr 1; exact (Int.toNat_of_nonneg hp2).symm
    rw [hEq]; exact D.1.mul_mem (D.1.toSubring.pow_mem huinv a') (D.1.toSubring.pow_mem hvu b')
  · by_cases hp1 : 0 ≤ p.1
    · let a' := (-(p.1 + p.2)).toNat
      let b' := p.1.toNat
      have hEq : π.u ^ p.1 * π.v ^ p.2 = (π.v⁻¹) ^ a' * (π.u * π.v⁻¹) ^ b' := by
        rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, inv_zpow, inv_zpow,
          ← zpow_neg, ← zpow_neg, mul_comm (π.v ^ (-(a' : ℤ))), mul_assoc, mul_comm (π.v ^ (-(b' : ℤ))),
          ← zpow_add₀ π.lkH]
        congr 1
        · congr 1; exact (Int.toNat_of_nonneg hp1).symm
        · congr 1; simp only [a', b', Int.toNat_of_nonneg (show 0 ≤ -(p.1 + p.2) by omega),
            Int.toNat_of_nonneg hp1]; omega
      rw [hEq]; exact D.1.mul_mem (D.1.toSubring.pow_mem hvinv a') (D.1.toSubring.pow_mem huv b')
    · have hp1' : 0 ≤ -p.1 := by omega
      have hp2' : 0 ≤ -p.2 := by omega
      have hEq : π.u ^ p.1 * π.v ^ p.2 = (π.u⁻¹) ^ (-p.1).toNat * (π.v⁻¹) ^ (-p.2).toNat := by
        rw [← zpow_natCast, ← zpow_natCast, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg,
          Int.toNat_of_nonneg hp1', Int.toNat_of_nonneg hp2', neg_neg, neg_neg]
      rw [hEq]; exact D.1.mul_mem (D.1.toSubring.pow_mem huinv _) (D.1.toSubring.pow_mem hvinv _)
lemma lph {S : k6J C K} (π : ljD S) {D : S.toProjModel.gfg}
    (h0 : π.B 0 ≤ D.1) (h1 : π.B 1 ≤ D.1) (h2 : π.B 2 ≤ D.1) (a : llb C) :
    lpa π a ∈ D.1 := by
  rw [lpi]
  refine D.1.sum_mem fun p _ => D.1.mul_mem (D.1.algebraMap_mem _) ?_
  have hu : π.u ∈ D.1 := h0 (π.ljE 0 (π.lkA 0 1))
  have huinv : π.u⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 1 ∈ D.1 := h1 (π.ljE 1 (π.lkA 1 0))
    change (π.y 1 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hv : π.v ∈ D.1 := h0 (π.ljE 0 (π.lkA 0 2))
  have hvinv : π.v⁻¹ ∈ D.1 := by
    have : π.y 0 / π.y 2 ∈ D.1 := h2 (π.ljE 2 (π.lkA 2 0))
    change (π.y 2 / π.y 0)⁻¹ ∈ D.1; rwa [inv_div]
  have hupow : π.u ^ p.1 ∈ D.1 := by
    cases p.1 with
    | ofNat n => change π.u ^ (n : ℤ) ∈ D.1; rw [zpow_natCast]; exact D.1.toSubring.pow_mem hu n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact D.1.toSubring.pow_mem huinv (n + 1)
  have hvpow : π.v ^ p.2 ∈ D.1 := by
    cases p.2 with
    | ofNat n => change π.v ^ (n : ℤ) ∈ D.1; rw [zpow_natCast]; exact D.1.toSubring.pow_mem hv n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact D.1.toSubring.pow_mem hvinv (n + 1)
  exact D.1.mul_mem hupow hvpow
structure loj {S : k6J C K} (π : ljD S) where
  val : K
namespace loj
variable {S : k6J C K} {π : ljD S}
@[ext] lemma ext {x y : loj π} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr
instance : AddCommGroup (loj π) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul ℕ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul ℤ _)
  zsmul_succ' n x := ext (by change ((n : ℤ) + 1) • x.val = (n : ℤ) • x.val + x.val; rw [add_smul, one_smul])
  zsmul_neg' n x := ext (by change (Int.negSucc n) • x.val = -((n + 1 : ℤ) • x.val); rw [Int.negSucc_eq, neg_smul])
instance : Module C (loj π) where
  smul c x := ⟨algebraMap C K c * x.val⟩
  one_smul x := ext (by change algebraMap C K 1 * x.val = x.val; rw [map_one, one_mul])
  mul_smul c d x := ext (by change algebraMap C K (c * d) * x.val = algebraMap C K c * (algebraMap C K d * x.val); rw [map_mul, mul_assoc])
  smul_zero c := ext (mul_zero _)
  smul_add c x y := ext (mul_add _ _ _)
  add_smul c d x := ext (by change algebraMap C K (c + d) * x.val = algebraMap C K c * x.val + algebraMap C K d * x.val; rw [map_add, add_mul])
  zero_smul x := ext (by change algebraMap C K 0 * x.val = 0; rw [map_zero, zero_mul])
instance : Module (llb C) (loj π) where
  smul f x := ⟨lpa π f * x.val⟩
  one_smul x := ext (by change lpa π 1 * x.val = x.val; rw [map_one, one_mul])
  mul_smul f g x := ext (by change lpa π (f * g) * x.val = lpa π f * (lpa π g * x.val); rw [map_mul, mul_assoc])
  smul_zero f := ext (mul_zero _)
  smul_add f x y := ext (mul_add _ _ _)
  add_smul f g x := ext (by change lpa π (f + g) * x.val = lpa π f * x.val + lpa π g * x.val; rw [map_add, add_mul])
  zero_smul x := ext (by change lpa π 0 * x.val = 0; rw [map_zero, zero_mul])
instance : IsScalarTower C (llb C) (loj π) where
  smul_assoc c f x := ext (by
    change lpa π (c • f) * x.val = algebraMap C K c * (lpa π f * x.val)
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc])
@[simp] lemma val_zero : (0 : loj π).val = 0 := rfl
@[simp] lemma val_add (x y : loj π) : (x + y).val = x.val + y.val := rfl
@[simp] lemma val_sub (x y : loj π) : (x - y).val = x.val - y.val := rfl
@[simp] lemma val_neg (x : loj π) : (-x).val = -x.val := rfl
@[simp] lemma lpF (c : C) (x : loj π) : (c • x).val = algebraMap C K c * x.val := rfl
@[simp] lemma lpG (f : llb C) (x : loj π) : (f • x).val = lpa π f * x.val := rfl
@[simp] lemma lpH {A : Subalgebra C (llb C)} (a : A) (x : loj π) :
    (a • x).val = lpa π a.1 * x.val := rfl
end loj
end LaurEmbed
section OrdValHelpers
variable {C K : Type*} [Field C] [Field K] [Algebra C K]
lemma lcq (S : k6J C K) (D : S.toProjModel.gfg) : S.k7P D 1 = 0 :=
  k66 D.1
lemma lco (S : k6J C K) (D : S.toProjModel.gfg) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    S.k7P D (f * g) = S.k7P D f + S.k7P D g :=
  k63 D.1 hf hg
lemma lcj (S : k6J C K) (D : S.toProjModel.gfg) (f : K) :
    S.k7P D f⁻¹ = -S.k7P D f :=
  k62 D.1 f
lemma lcr (S : k6J C K) (D : S.toProjModel.gfg) {f : K} (hf : f ≠ 0) (n : ℕ) :
    S.k7P D (f ^ n) = (n : ℤ) * S.k7P D f := by
  induction n with
  | zero => simp [lcq]
  | succ n ih =>
    rw [pow_succ, lco S D (pow_ne_zero n hf) hf, ih]; push_cast; ring
lemma ljh (S : k6J C K) (D : S.toProjModel.gfg) {f : K} (hf : f ≠ 0) (n : ℤ) :
    S.k7P D (f ^ n) = n * S.k7P D f := by
  cases n with
  | ofNat m => change S.k7P D (f ^ (m : ℤ)) = (m : ℤ) * S.k7P D f; rw [zpow_natCast, lcr S D hf m]
  | negSucc m =>
    rw [zpow_negSucc, lcj, lcr S D hf (m + 1), Int.negSucc_eq]; push_cast; ring
lemma lpv (S : k6J C K) (D : S.toProjModel.gfg)
    {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (S.k7P D f) (S.k7P D g) ≤ S.k7P D (f + g) :=
  k6Y D.1 hf hg hfg
lemma lpy (S : k6J C K) (D : S.toProjModel.gfg) {f : K} (hf : f ≠ 0) :
    0 ≤ S.k7P D f ↔ f ∈ D.1 :=
  k64 D.1 hf
lemma lpw (S : k6J C K) (D : S.toProjModel.gfg) {f : K} (hf : f ≠ 0) :
    S.k7P D f = 0 ↔ ∃ h : f ∈ D.1, IsUnit (⟨f, h⟩ : D.1) :=
  k61 D.1 hf
lemma lpx (S : k6J C K) (D : S.toProjModel.gfg)
    {ϖ : D.1} (hϖ : Irreducible ϖ) : S.k7P D ϖ.1 = 1 := by
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  change k6Q D.1 ϖ.1 = 1
  rw [k65 D.1 hϖ0]
  have hnat : k6R ϖ = 1 := by
    set ϖ₀ := (IsDiscreteValuationRing.exists_irreducible D.1).choose
    have hϖ₀ : Irreducible ϖ₀ := (IsDiscreteValuationRing.exists_irreducible D.1).choose_spec
    obtain ⟨u, hu⟩ := k6X hϖ0
    have hpos : 1 ≤ k6R ϖ := (k6W hϖ0).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
    have hle1 : k6R ϖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hsplit : ϖ = ((u : D.1) * ϖ₀) * ϖ₀ ^ (k6R ϖ - 1) := by
        conv_lhs => rw [hu]
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]
      rcases hϖ.isUnit_or_isUnit hsplit with hu1 | hu2
      · exact hϖ₀.not_isUnit (isUnit_of_mul_isUnit_right hu1)
      · exact hϖ₀.not_isUnit ((isUnit_pow_iff (by omega : k6R ϖ - 1 ≠ 0)).mp hu2)
    omega
  exact_mod_cast hnat
end OrdValHelpers
section OSheafDef
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
def lov (S : k6J C K) (E : S.Div) : Submodule C K where
  carrier := {x : K | x = 0 ∨ ∀ D : S.toProjModel.gfg, -E D ≤ S.k7P D x}
  zero_mem' := Or.inl rfl
  add_mem' := fun {x y} hx hy => by
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    · right; intro D
      by_cases hx0 : x = 0
      · have hy0 : y ≠ 0 := fun h0 => hxy (by rw [hx0, h0, add_zero])
        rw [hx0, zero_add]; exact hy.resolve_left hy0 D
      · by_cases hy0 : y = 0
        · rw [hy0, add_zero]; exact hx.resolve_left hx0 D
        · exact le_trans (le_min (hx.resolve_left hx0 D) (hy.resolve_left hy0 D))
            (lpv S D hx0 hy0 hxy)
  smul_mem' := fun c {x} hx => by
    by_cases hc : c = 0
    · left; rw [hc, zero_smul]
    · by_cases hx0 : x = 0
      · left; rw [hx0, smul_zero]
      · right; intro D
        have hcK : algebraMap C K c ≠ 0 := (map_ne_zero _).mpr hc
        have hord_c : S.k7P D (algebraMap C K c) = 0 := by
          refine (lpw S D hcK).mpr ⟨D.1.algebraMap_mem c, ?_⟩
          exact isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C K c⁻¹, D.1.algebraMap_mem c⁻¹⟩,
            Subtype.ext (by change algebraMap C K c * algebraMap C K c⁻¹ = 1; rw [← map_mul, mul_inv_cancel₀ hc, map_one])⟩
        rw [Algebra.smul_def, lco S D hcK hx0, hord_c, zero_add]
        exact hx.resolve_left hx0 D
omit [IsAlgClosed C] in
lemma lpt {S : k6J C K} {E : S.Div} {x : K} :
    x ∈ lov S E ↔ x = 0 ∨ ∀ D : S.toProjModel.gfg, -E D ≤ S.k7P D x := Iff.rfl
def lpA {S : k6J C K} (π : ljD S) (A : Subalgebra C (llb C))
    (U : S.toProjModel.gfg → Prop)
    (hAU : ∀ D : S.toProjModel.gfg, U D → ∀ a ∈ A, lpa π a ∈ D.1)
    (E : S.Div) : Submodule A (loj π) where
  carrier := {x : loj π | x.val = 0 ∨ ∀ D : S.toProjModel.gfg, U D → -E D ≤ S.k7P D x.val}
  zero_mem' := Or.inl rfl
  add_mem' := fun {x y} hx hy => by
    by_cases hxy : (x + y).val = 0
    · exact Or.inl hxy
    · right; intro D hUD
      by_cases hx0 : x.val = 0
      · have hy0 : y.val ≠ 0 := fun h0 => hxy (by simp [hx0, h0])
        rw [loj.val_add, hx0, zero_add]; exact hy.resolve_left hy0 D hUD
      · by_cases hy0 : y.val = 0
        · rw [loj.val_add, hy0, add_zero]; exact hx.resolve_left hx0 D hUD
        · exact le_trans (le_min (hx.resolve_left hx0 D hUD) (hy.resolve_left hy0 D hUD))
            (lpv S D hx0 hy0 hxy)
  smul_mem' := fun a {x} hx => by
    by_cases hax : (a • x).val = 0
    · exact Or.inl hax
    · right; intro D hUD
      have hax' : lpa π a.1 * x.val ≠ 0 := hax
      have ha0 : lpa π a.1 ≠ 0 := left_ne_zero_of_mul hax'
      have hx0 : x.val ≠ 0 := right_ne_zero_of_mul hax'
      have ha_nn : 0 ≤ S.k7P D (lpa π a.1) :=
        (lpy S D ha0).mpr (hAU D hUD a.1 a.2)
      change -E D ≤ S.k7P D (lpa π a.1 * x.val)
      rw [lco S D ha0 hx0]
      have hx_ge := hx.resolve_left hx0 D hUD
      omega
def lpB {S : k6J C K} (π : ljD S) (E : S.Div) :
    Submodule (llb C) (loj π) where
  carrier := {x : loj π | x.val = 0 ∨ ∀ D : S.toProjModel.gfg,
    π.B 0 ≤ D.1 → π.B 1 ≤ D.1 → π.B 2 ≤ D.1 → -E D ≤ S.k7P D x.val}
  zero_mem' := Or.inl rfl
  add_mem' := fun {x y} hx hy => by
    by_cases hxy : (x + y).val = 0
    · exact Or.inl hxy
    · right; intro D h0 h1 h2
      by_cases hx0 : x.val = 0
      · have hy0 : y.val ≠ 0 := fun h => hxy (by simp [hx0, h])
        rw [loj.val_add, hx0, zero_add]; exact hy.resolve_left hy0 D h0 h1 h2
      · by_cases hy0 : y.val = 0
        · rw [loj.val_add, hy0, add_zero]; exact hx.resolve_left hx0 D h0 h1 h2
        · exact le_trans (le_min (hx.resolve_left hx0 D h0 h1 h2) (hy.resolve_left hy0 D h0 h1 h2))
            (lpv S D hx0 hy0 hxy)
  smul_mem' := fun a {x} hx => by
    by_cases hax : (a • x).val = 0
    · exact Or.inl hax
    · right; intro D h0 h1 h2
      have hax' : lpa π a * x.val ≠ 0 := hax
      have ha0 : lpa π a ≠ 0 := left_ne_zero_of_mul hax'
      have hx0 : x.val ≠ 0 := right_ne_zero_of_mul hax'
      have ha_nn : 0 ≤ S.k7P D (lpa π a) :=
        (lpy S D ha0).mpr (lph π h0 h1 h2 a)
      change -E D ≤ S.k7P D (lpa π a * x.val)
      rw [lco S D ha0 hx0]
      have hx_ge := hx.resolve_left hx0 D h0 h1 h2
      omega
private lemma lpC {S : k6J C K} (π : ljD S)
    {A B : Subalgebra C (llb C)} (hAB : A ≤ B)
    {U V : S.toProjModel.gfg → Prop}
    {hAU : ∀ D, U D → ∀ f ∈ A, lpa π f ∈ D.1}
    {hBV : ∀ D, V D → ∀ f ∈ B, lpa π f ∈ D.1}
    (hVU : ∀ D, V D → U D) (E : S.Div)
    (a b : Fin 3) (hUa : ∀ D, U D → π.B a ≤ D.1)
    (hVb : ∀ D, U D → π.B b ≤ D.1 → V D)
    (s : A) (hs : lpa π s.1 = π.y b / π.y a) :
    lla (Subalgebra.inclusion hAB).toRingHom s
      (fun x : lpA π A U hAU E =>
        (⟨x.1, x.2.imp id fun h D hV => h D (hVU D hV)⟩ : lpA π B V hBV E)) := by
  classical
  refine ⟨fun _ _ => rfl, fun y => ?_, fun x hx => ⟨0, by
    rw [pow_zero, one_smul]
    exact Subtype.ext (congr_arg (Subtype.val : lpA π B V hBV E → loj π) hx)⟩⟩
  by_cases hy0 : y.1.val = 0
  · refine ⟨0, 0, Subtype.ext (loj.ext ?_)⟩
    rw [pow_zero, one_smul]; exact hy0.symm
  · have hs0 : lpa π s.1 ≠ 0 := by rw [hs]; exact div_ne_zero (π.lkI b) (π.lkI a)
    let F : Finset S.toProjModel.gfg := (S.k3D y.1.val).support ∪ E.support
    let n : ℕ := F.sup fun D => (-E D - S.k7P D y.1.val).toNat
    have hmem : ((s : A).1 ^ n • y.1 : loj π) ∈ lpA π A U hAU E := by
      right; intro D hUD
      rw [loj.lpG, map_pow]
      rw [lco S D (pow_ne_zero n hs0) hy0, lcr S D hs0 n]
      have hs_nn : 0 ≤ S.k7P D (lpa π s.1) :=
        (lpy S D hs0).mpr (hAU D hUD s.1 s.2)
      by_cases hDb : π.B b ≤ D.1
      · have hyD := y.2.resolve_left hy0 D (hVb D hUD hDb)
        have hmul_nn : 0 ≤ (n : ℤ) * S.k7P D (lpa π s.1) := mul_nonneg (Nat.cast_nonneg n) hs_nn
        omega
      · have hHa : π.lka a D = 0 := (π.lkd a D).mpr (hUa D hUD)
        have hHb_ne : π.lka b D ≠ 0 := fun h0 => hDb ((π.lkd b D).mp h0)
        have hHb_nn : 0 ≤ π.lka b D := π.lke b D
        have hs_pos : 1 ≤ S.k7P D (lpa π s.1) := by
          have hlin := congr_arg (fun div : S.Div => div D) (π.lkc a b)
          rw [Finsupp.add_apply, hHa, zero_add, S.k3E (div_ne_zero (π.lkI b) (π.lkI a))] at hlin
          rw [hs, ← hlin]; omega
        by_cases hDF : D ∈ F
        · have hle : (-E D - S.k7P D y.1.val).toNat ≤ n :=
            Finset.le_sup (f := fun D' => (-E D' - S.k7P D' y.1.val).toNat) hDF
          have h1 : (n : ℤ) ≤ (n : ℤ) * S.k7P D (lpa π s.1) := by
            calc (n : ℤ) = (n : ℤ) * 1 := (mul_one _).symm
              _ ≤ (n : ℤ) * S.k7P D (lpa π s.1) := mul_le_mul_of_nonneg_left hs_pos (Nat.cast_nonneg n)
          omega
        · have hD1 : S.k7P D y.1.val = 0 := by
            have hnot : D ∉ (S.k3D y.1.val).support := fun h => hDF (Finset.mem_union_left _ h)
            have h0 := Finsupp.notMem_support_iff.mp hnot
            rwa [S.k3E hy0] at h0
          have hD2 : E D = 0 := Finsupp.notMem_support_iff.mp (fun h => hDF (Finset.mem_union_right _ h))
          have hmul_nn : 0 ≤ (n : ℤ) * S.k7P D (lpa π s.1) := mul_nonneg (Nat.cast_nonneg n) hs_nn
          omega
    refine ⟨n, ⟨(s : A).1 ^ n • y.1, hmem⟩, Subtype.ext (loj.ext ?_)⟩
    change lpa π (s.1 ^ n) * y.1.val = lpa π (s.1 ^ n) * y.1.val
    rfl
private lemma lpD {S : k6J C K} (π : ljD S)
    {A : Subalgebra C (llb C)}
    {U : S.toProjModel.gfg → Prop}
    {hAU : ∀ D, U D → ∀ f ∈ A, lpa π f ∈ D.1}
    (hVU : ∀ D, π.B 0 ≤ D.1 → π.B 1 ≤ D.1 → π.B 2 ≤ D.1 → U D) (E : S.Div)
    (a b : Fin 3) (hUa : ∀ D, U D → π.B a ≤ D.1)
    (hVb : ∀ D, U D → π.B b ≤ D.1 → π.B 0 ≤ D.1 ∧ π.B 1 ≤ D.1 ∧ π.B 2 ≤ D.1)
    (s : A) (hs : lpa π s.1 = π.y b / π.y a) :
    lla A.val.toRingHom s
      (fun x : lpA π A U hAU E =>
        (⟨x.1, x.2.imp id fun h D h0 h1 h2 => h D (hVU D h0 h1 h2)⟩ : lpB π E)) := by
  classical
  refine ⟨fun _ _ => rfl, fun y => ?_, fun x hx => ⟨0, by
    rw [pow_zero, one_smul]
    exact Subtype.ext (congr_arg (Subtype.val : lpB π E → loj π) hx)⟩⟩
  by_cases hy0 : y.1.val = 0
  · refine ⟨0, 0, Subtype.ext (loj.ext ?_)⟩
    rw [pow_zero, one_smul]; exact hy0.symm
  · have hs0 : lpa π s.1 ≠ 0 := by rw [hs]; exact div_ne_zero (π.lkI b) (π.lkI a)
    let F : Finset S.toProjModel.gfg := (S.k3D y.1.val).support ∪ E.support
    let n : ℕ := F.sup fun D => (-E D - S.k7P D y.1.val).toNat
    have hmem : (s.1 ^ n • y.1 : loj π) ∈ lpA π A U hAU E := by
      right; intro D hUD
      rw [loj.lpG, map_pow]
      rw [lco S D (pow_ne_zero n hs0) hy0, lcr S D hs0 n]
      have hs_nn : 0 ≤ S.k7P D (lpa π s.1) :=
        (lpy S D hs0).mpr (hAU D hUD s.1 s.2)
      by_cases hDb : π.B b ≤ D.1
      · obtain ⟨h0, h1, h2⟩ := hVb D hUD hDb
        have hyD := y.2.resolve_left hy0 D h0 h1 h2
        have hmul_nn : 0 ≤ (n : ℤ) * S.k7P D (lpa π s.1) := mul_nonneg (Nat.cast_nonneg n) hs_nn
        omega
      · have hHa : π.lka a D = 0 := (π.lkd a D).mpr (hUa D hUD)
        have hHb_ne : π.lka b D ≠ 0 := fun h0 => hDb ((π.lkd b D).mp h0)
        have hHb_nn : 0 ≤ π.lka b D := π.lke b D
        have hs_pos : 1 ≤ S.k7P D (lpa π s.1) := by
          have hlin := congr_arg (fun div : S.Div => div D) (π.lkc a b)
          rw [Finsupp.add_apply, hHa, zero_add, S.k3E (div_ne_zero (π.lkI b) (π.lkI a))] at hlin
          rw [hs, ← hlin]; omega
        by_cases hDF : D ∈ F
        · have hle : (-E D - S.k7P D y.1.val).toNat ≤ n :=
            Finset.le_sup (f := fun D' => (-E D' - S.k7P D' y.1.val).toNat) hDF
          have h1 : (n : ℤ) ≤ (n : ℤ) * S.k7P D (lpa π s.1) := by
            calc (n : ℤ) = (n : ℤ) * 1 := (mul_one _).symm
              _ ≤ (n : ℤ) * S.k7P D (lpa π s.1) := mul_le_mul_of_nonneg_left hs_pos (Nat.cast_nonneg n)
          omega
        · have hD1 : S.k7P D y.1.val = 0 := by
            have hnot : D ∉ (S.k3D y.1.val).support := fun h => hDF (Finset.mem_union_left _ h)
            have h0 := Finsupp.notMem_support_iff.mp hnot
            rwa [S.k3E hy0] at h0
          have hD2 : E D = 0 := Finsupp.notMem_support_iff.mp (fun h => hDF (Finset.mem_union_right _ h))
          have hmul_nn : 0 ≤ (n : ℤ) * S.k7P D (lpa π s.1) := mul_nonneg (Nat.cast_nonneg n) hs_nn
          omega
    refine ⟨n, ⟨s.1 ^ n • y.1, hmem⟩, Subtype.ext (loj.ext ?_)⟩
    change lpa π (s.1 ^ n) * y.1.val = lpa π (s.1 ^ n) * y.1.val
    rfl
omit [IsAlgClosed C] in
lemma lo1 {S : k6J C K} (π : ljD S) (a : Fin 3) (E : S.Div) :
    ∃ t : π.B a, t.1 ≠ 0 ∧ ∀ D : S.toProjModel.gfg, π.B a ≤ D.1 → E D ≤ S.k7P D t.1 := by
  classical
  have : IsFractionRing (π.B a) K := π.ljA a
  have hex_r : ∀ D : S.toProjModel.gfg, π.B a ≤ D.1 → ∃ r : π.B a, r.1 ≠ 0 ∧ 1 ≤ S.k7P D r.1 := by
    intro D hBa
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D.1
    have hϖ0 : ϖ.1 ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    obtain ⟨r, s, hs, hEq⟩ := IsFractionRing.div_surjective (A := π.B a) ϖ.1
    have hs0 : s.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
    have hr_eq : r.1 = ϖ.1 * s.1 := by
      have h1 : r.1 / s.1 = ϖ.1 := hEq
      rw [div_eq_iff hs0] at h1; exact h1
    have hr0 : r.1 ≠ 0 := by rw [hr_eq]; exact mul_ne_zero hϖ0 hs0
    have hϖ_ord : S.k7P D ϖ.1 = 1 := lpx S D hϖ
    have hs_nn : 0 ≤ S.k7P D s.1 := (lpy S D hs0).mpr (hBa s.2)
    refine ⟨r, hr0, ?_⟩
    rw [hr_eq, lco S D hϖ0 hs0, hϖ_ord]; omega
  let S_pos : Finset S.toProjModel.gfg := E.support.filter fun D => π.B a ≤ D.1
  let r_of : S.toProjModel.gfg → π.B a := fun D =>
    if h : π.B a ≤ D.1 then (hex_r D h).choose else 1
  have hr_ne0 : ∀ D, (r_of D).1 ≠ 0 := fun D => by
    dsimp only [r_of]; split_ifs with h
    · exact (hex_r D h).choose_spec.1
    · exact one_ne_zero
  let t : π.B a := ∏ D ∈ S_pos, (r_of D) ^ (E D).toNat
  have ht_val : t.1 = ∏ D ∈ S_pos, (r_of D).1 ^ (E D).toNat := by
    change (π.B a).val (∏ D ∈ S_pos, (r_of D) ^ (E D).toNat) = _
    rw [map_prod (π.B a).val]; exact Finset.prod_congr rfl fun D _ => map_pow (π.B a).val _ _
  have ht0 : t.1 ≠ 0 := by
    rw [ht_val]; exact Finset.prod_ne_zero_iff.mpr fun D _ => pow_ne_zero _ (hr_ne0 D)
  refine ⟨t, ht0, fun D hBa => ?_⟩
  by_cases hED : E D ≤ 0
  · exact le_trans hED ((lpy S D ht0).mpr (hBa t.2))
  · have hD_mem : D ∈ S_pos := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), hBa⟩
    have hprod_ord : ∀ s : Finset S.toProjModel.gfg,
        S.k7P D (∏ D' ∈ s, (r_of D').1 ^ (E D').toNat) =
          ∑ D' ∈ s, ((E D').toNat : ℤ) * S.k7P D (r_of D').1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [lcq]
      | insert D' s hD' ih =>
        rw [Finset.prod_insert hD', Finset.sum_insert hD']
        have h1 : (r_of D').1 ^ (E D').toNat ≠ 0 := pow_ne_zero _ (hr_ne0 D')
        have h2 : (∏ D'' ∈ s, (r_of D'').1 ^ (E D'').toNat) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun D'' _ => pow_ne_zero _ (hr_ne0 D'')
        rw [lco S D h1 h2, lcr S D (hr_ne0 D')]; exact congr_arg (_ + ·) ih
    rw [ht_val, hprod_ord S_pos]
    have hnn_all : ∀ D' ∈ S_pos, 0 ≤ ((E D').toNat : ℤ) * S.k7P D (r_of D').1 := fun D' _ =>
      mul_nonneg (Nat.cast_nonneg _) ((lpy S D (hr_ne0 D')).mpr (hBa (r_of D').2))
    have hterm : E D ≤ ((E D).toNat : ℤ) * S.k7P D (r_of D).1 := by
      have h1 : 1 ≤ S.k7P D (r_of D).1 := by
        simp only [r_of, hBa, ↓reduceDIte]; exact (hex_r D hBa).choose_spec.2
      have h2 : ((E D).toNat : ℤ) = E D := Int.toNat_of_nonneg (by omega)
      rw [h2]; calc E D = E D * 1 := (mul_one _).symm
        _ ≤ E D * S.k7P D (r_of D).1 := mul_le_mul_of_nonneg_left h1 (by omega)
    exact le_trans hterm (Finset.single_le_sum hnn_all hD_mem)
private lemma lpE {S : k6J C K} (π : ljD S) (a : Fin 3)
    (A : Subalgebra C (llb C)) [IsNoetherianRing A]
    (hAU : ∀ D : S.toProjModel.gfg, π.B a ≤ D.1 → ∀ f ∈ A, lpa π f ∈ D.1)
    (eP : A ≃ₐ[C] π.P a) (heP : ∀ r : A, (eP r).1 = lpa π r.1) (E : S.Div) :
    Module.Finite A (lpA π A (fun D => π.B a ≤ D.1) hAU E) := by
  obtain ⟨t, ht0, ht_ord⟩ := lo1 π a E
  let _ : Algebra (π.P a) (π.B a) := π.lkf a
  let _ : Module A (π.B a) := Module.compHom (π.B a) eP.toRingHom
  have hfinB : Module.Finite A (π.B a) := by
    have hfinP : Module.Finite (π.P a) (π.B a) := π.ljz a
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := π.P a) (M := π.B a)
    refine Module.Finite.of_surjective
      ({ toFun := fun (c : Fin n → A) => ∑ i, c i • g i
         map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
         map_smul' := fun r c => by
           dsimp only [RingHom.id_apply]; rw [Finset.smul_sum]
           refine Finset.sum_congr rfl fun i _ => ?_
           change (r * c i) • g i = r • (c i • g i); exact mul_smul _ _ _ } :
        (Fin n → A) →ₗ[A] π.B a) ?_
    intro b
    have hb : b ∈ Submodule.span (π.P a) (Set.range g) := by rw [hg]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hb
    obtain ⟨c, hc⟩ := hb
    refine ⟨fun i => eP.symm (c i), ?_⟩
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hc, Finsupp.sum_fintype c (fun i a => a • g i) (fun _ => zero_smul _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change eP (eP.symm (c i)) • g i = c i • g i
    rw [AlgEquiv.apply_symm_apply]
  have hnoethB : IsNoetherian A (π.B a) := isNoetherian_of_isNoetherianRing_of_finite A (π.B a)
  let φ : lpA π A (fun D => π.B a ≤ D.1) hAU E →ₗ[A] π.B a :=
    { toFun := fun x => ⟨t.1 * x.1.val, (π.lkv a _).mpr fun D hBa => by
        by_cases hx0 : x.1.val = 0
        · rw [hx0, mul_zero]; exact D.1.zero_mem
        · refine (lpy S D (mul_ne_zero ht0 hx0)).mp ?_
          rw [lco S D ht0 hx0]
          have h1 := ht_ord D hBa
          have h2 := x.2.resolve_left hx0 D hBa
          omega⟩
      map_add' := fun x y => Subtype.ext (mul_add _ _ _)
      map_smul' := fun r x => Subtype.ext (by
        change t.1 * (lpa π r.1 * x.1.val) = (eP r).1 * (t.1 * x.1.val)
        rw [heP]; ring) }
  have hφ_inj : Function.Injective φ := fun x y h =>
    Subtype.ext (loj.ext (mul_left_cancel₀ ht0 (congr_arg Subtype.val h)))
  have hfin_rg : Module.Finite A (LinearMap.range φ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range φ))
  exact Module.Finite.of_injective (LinearMap.rangeRestrict φ) fun x y h =>
    hφ_inj (congr_arg Subtype.val h)
private abbrev lok {S : k6J C K} (π : ljD S) (E : S.Div) :=
  lpA π (A0 C) (fun D => π.B 0 ≤ D.1) (fun _ h0 _ ha => h0 (π.ljE 0 (lpd π ha))) E
private abbrev lon {S : k6J C K} (π : ljD S) (E : S.Div) :=
  lpA π (A1 C) (fun D => π.B 1 ≤ D.1) (fun _ h1 _ ha => h1 (π.ljE 1 (lpf π ha))) E
private abbrev lop {S : k6J C K} (π : ljD S) (E : S.Div) :=
  lpA π (A2 C) (fun D => π.B 2 ≤ D.1) (fun _ h2 _ ha => h2 (π.ljE 2 (lpg π ha))) E
private abbrev lol {S : k6J C K} (π : ljD S) (E : S.Div) :=
  lpA π (A01 C) (fun D => π.B 0 ≤ D.1 ∧ π.B 1 ≤ D.1)
    (fun _ h _ ha => lpb π h.1 h.2 ha) E
private abbrev lom {S : k6J C K} (π : ljD S) (E : S.Div) :=
  lpA π (A02 C) (fun D => π.B 0 ≤ D.1 ∧ π.B 2 ≤ D.1)
    (fun _ h _ ha => lpc π h.1 h.2 ha) E
private abbrev loo {S : k6J C K} (π : ljD S) (E : S.Div) :=
  lpA π (A12 C) (fun D => π.B 1 ≤ D.1 ∧ π.B 2 ≤ D.1)
    (fun _ h _ ha => lpe π h.1 h.2 ha) E
def loq {S : k6J C K} (π : ljD S) (E : S.Div) : llo C where
  M0 := lok π E
  M1 := lon π E
  M2 := lop π E
  M01 := lol π E
  M02 := lom π E
  M12 := loo π E
  llc := lpB π E
  lmd := lpE π 0 (A0 C) _ (loV π) (fun _ => rfl) E
  lme := lpE π 1 (A1 C) _ (loW π) (fun _ => rfl) E
  lmf := lpE π 2 (A2 C) _ (loY π) (fun _ => rfl) E
  lnz :=   { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnC :=   { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnA :=   { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnE :=   { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnD :=   { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnF :=   { toFun := fun x => ⟨x.1, x.2.imp id fun h D hV => h D hV.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnx :=     { toFun := fun x => ⟨x.1, x.2.imp id fun h D h0 h1 _ => h D ⟨h0, h1⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lny :=     { toFun := fun x => ⟨x.1, x.2.imp id fun h D h0 _ h2 => h D ⟨h0, h2⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lnB :=     { toFun := fun x => ⟨x.1, x.2.imp id fun h D _ h1 h2 => h D ⟨h1, h2⟩⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  lmZ := lpC π lkL (fun _ h => h.1) E 0 1 (fun _ h => h) (fun _ h0 h1 => ⟨h0, h1⟩) uA0 (by
    change lpa π (mon C 1 0) = π.y 1 / π.y 0; rw [lpl, zpow_one, zpow_zero, mul_one]; rfl)
  lm2 := lpC π lkO (fun _ h => h.2) E 1 0 (fun _ h => h) (fun _ h1 h0 => ⟨h0, h1⟩) ln2 (by
    change lpa π (mon C (-1) 0) = π.y 0 / π.y 1
    rw [lpl, zpow_neg_one, zpow_zero, mul_one]; change (π.y 1 / π.y 0)⁻¹ = _; rw [inv_div])
  lm0 := lpC π lkM (fun _ h => h.1) E 0 2 (fun _ h => h) (fun _ h0 h2 => ⟨h0, h2⟩) vA0 (by
    change lpa π (mon C 0 1) = π.y 2 / π.y 0; rw [lpl, zpow_zero, zpow_one, one_mul]; rfl)
  lm4 := lpC π lkR (fun _ h => h.2) E 2 0 (fun _ h => h) (fun _ h2 h0 => ⟨h0, h2⟩) ln8 (by
    change lpa π (mon C 0 (-1)) = π.y 0 / π.y 2
    rw [lpl, zpow_zero, zpow_neg_one, one_mul]; change (π.y 2 / π.y 0)⁻¹ = _; rw [inv_div])
  lm3 := lpC π lkP (fun _ h => h.1) E 1 2 (fun _ h => h) (fun _ h1 h2 => ⟨h1, h2⟩) lob (by
    change lpa π (mon C (-1) 1) = π.y 2 / π.y 1
    rw [lpl, zpow_neg_one, zpow_one]
    change (π.y 1 / π.y 0)⁻¹ * (π.y 2 / π.y 0) = π.y 2 / π.y 1; field_simp [π.lkI 0, π.lkI 1])
  lm5 := lpC π lkS (fun _ h => h.2) E 2 1 (fun _ h => h) (fun _ h2 h1 => ⟨h1, h2⟩) ln6 (by
    change lpa π (mon C 1 (-1)) = π.y 1 / π.y 2
    rw [lpl, zpow_one, zpow_neg_one]
    change (π.y 1 / π.y 0) * (π.y 2 / π.y 0)⁻¹ = π.y 1 / π.y 2; field_simp [π.lkI 0, π.lkI 2])
  lmX := lpD π (fun _ h0 h1 _ => ⟨h0, h1⟩) E 0 2 (fun _ h => h.1) (fun _ h h2 => ⟨h.1, h.2, h2⟩) ln7 (by
    change lpa π (mon C 0 1) = π.y 2 / π.y 0; rw [lpl, zpow_zero, zpow_one, one_mul]; rfl)
  lmY := lpD π (fun _ h0 _ h2 => ⟨h0, h2⟩) E 0 1 (fun _ h => h.1) (fun _ h h1 => ⟨h.1, h1, h.2⟩) ln1 (by
    change lpa π (mon C 1 0) = π.y 1 / π.y 0; rw [lpl, zpow_one, zpow_zero, mul_one]; rfl)
  lm1 := lpD π (fun _ _ h1 h2 => ⟨h1, h2⟩) E 1 0 (fun _ h => h.1) (fun _ h h0 => ⟨h0, h.1, h.2⟩) ln3 (by
    change lpa π (mon C (-1) 0) = π.y 0 / π.y 1
    rw [lpl, zpow_neg_one, zpow_zero, mul_one]; change (π.y 1 / π.y 0)⁻¹ = _; rw [inv_div])
  llx := fun _ => rfl
  llC := fun _ => rfl
  llG := fun _ => rfl
def loi {S : k6J C K} (π : ljD S) (E : S.Div) :
    llo.H0 (loq π E) ≃ₗ[C] lov S E where
  toFun s := ⟨(s.1.1 : lok π E).1.val, by
    have hker := LinearMap.mem_ker.mp s.2
    have h01 : (s.1.2.1 : lon π E).1.val = (s.1.1 : lok π E).1.val :=
      sub_eq_zero.mp (congr_arg (fun z : lol π E => z.1.val) (congr_arg Prod.fst hker))
    have h02 : (s.1.2.2 : lop π E).1.val = (s.1.1 : lok π E).1.val :=
      sub_eq_zero.mp (congr_arg (fun z : lom π E => z.1.val) (congr_arg (fun p => p.2.1) hker))
    by_cases hx0 : (s.1.1 : lok π E).1.val = 0
    · exact Or.inl hx0
    · right; intro D
      obtain ⟨a, ha⟩ := π.ljN D
      fin_cases a
      · exact (s.1.1 : lok π E).2.resolve_left hx0 D ha
      · rw [← h01]; exact (s.1.2.1 : lon π E).2.resolve_left (by rwa [h01]) D ha
      · rw [← h02]; exact (s.1.2.2 : lop π E).2.resolve_left (by rwa [h02]) D ha⟩
  invFun f := ⟨(⟨⟨f.1⟩, f.2.imp id fun h D _ => h D⟩,
                ⟨⟨f.1⟩, f.2.imp id fun h D _ => h D⟩,
                ⟨⟨f.1⟩, f.2.imp id fun h D _ => h D⟩),
    LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
  map_add' _ _ := rfl
  map_smul' c s := Subtype.ext (by
    change algebraMap C K c * (s.1.1 : lok π E).1.val = c • (s.1.1 : lok π E).1.val
    exact (Algebra.smul_def c _).symm)
  left_inv s := by
    have hker := LinearMap.mem_ker.mp s.2
    have h01 : (s.1.2.1 : lon π E).1.val = (s.1.1 : lok π E).1.val :=
      sub_eq_zero.mp (congr_arg (fun z : lol π E => z.1.val) (congr_arg Prod.fst hker))
    have h02 : (s.1.2.2 : lop π E).1.val = (s.1.1 : lok π E).1.val :=
      sub_eq_zero.mp (congr_arg (fun z : lom π E => z.1.val) (congr_arg (fun p => p.2.1) hker))
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (loj.ext rfl))
      (Prod.ext (Subtype.ext (loj.ext h01.symm)) (Subtype.ext (loj.ext h02.symm)))
  right_inv _ := rfl
theorem lo5 {S : k6J C K} (π : ljD S) (E : S.Div) :
    FiniteDimensional C (lov S E) := by
  have := lln.lmh (loq π E)
  exact Module.Finite.of_surjective (loi π E).toLinearMap
    (loi π E).surjective
lemma lo6 {S : k6J C K} (π : ljD S) (E : S.Div) :
    Module.finrank C (llo.H0 (loq π E)) = Module.finrank C (lov S E) :=
  LinearEquiv.finrank_eq (loi π E)
private def mulHom {S : k6J C K} (π : ljD S) (E : S.Div)
    {g : K} (hg : g ≠ 0) :
    llo.Hom (loq π (E + S.k3D g)) (loq π E) := by
  have hord_shift : ∀ {U : S.toProjModel.gfg → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -(E + S.k3D g) D ≤ S.k7P D x) →
      (g * x = 0 ∨ ∀ D, U D → -E D ≤ S.k7P D (g * x)) := fun {U x} hx => by
    by_cases hx0 : x = 0
    · left; rw [hx0, mul_zero]
    · right; intro D hUD
      have h1 := hx.resolve_left hx0 D hUD
      rw [Finsupp.add_apply, S.k3E hg] at h1
      rw [lco S D hg hx0]
      omega
  refine
    { f0 := { toFun := fun x => (⟨⟨g * (x : lok π _).1.val⟩, hord_shift (x : lok π _).2⟩ : lok π E)
              map_add' := fun x y => Subtype.ext (loj.ext (mul_add _ _ _))
              map_smul' := fun r x => Subtype.ext (loj.ext (by
                change g * (lpa π r.1 * (x : lok π _).1.val) = lpa π r.1 * (g * (x : lok π _).1.val); ring)) }
      f1 := { toFun := fun x => (⟨⟨g * (x : lon π _).1.val⟩, hord_shift (x : lon π _).2⟩ : lon π E)
              map_add' := fun x y => Subtype.ext (loj.ext (mul_add _ _ _))
              map_smul' := fun r x => Subtype.ext (loj.ext (by
                change g * (lpa π r.1 * (x : lon π _).1.val) = lpa π r.1 * (g * (x : lon π _).1.val); ring)) }
      f2 := { toFun := fun x => (⟨⟨g * (x : lop π _).1.val⟩, hord_shift (x : lop π _).2⟩ : lop π E)
              map_add' := fun x y => Subtype.ext (loj.ext (mul_add _ _ _))
              map_smul' := fun r x => Subtype.ext (loj.ext (by
                change g * (lpa π r.1 * (x : lop π _).1.val) = lpa π r.1 * (g * (x : lop π _).1.val); ring)) }
      f01 := { toFun := fun x => (⟨⟨g * (x : lol π _).1.val⟩, hord_shift (x : lol π _).2⟩ : lol π E)
               map_add' := fun x y => Subtype.ext (loj.ext (mul_add _ _ _))
               map_smul' := fun r x => Subtype.ext (loj.ext (by
                 change g * (lpa π r.1 * (x : lol π _).1.val) = lpa π r.1 * (g * (x : lol π _).1.val); ring)) }
      f02 := { toFun := fun x => (⟨⟨g * (x : lom π _).1.val⟩, hord_shift (x : lom π _).2⟩ : lom π E)
               map_add' := fun x y => Subtype.ext (loj.ext (mul_add _ _ _))
               map_smul' := fun r x => Subtype.ext (loj.ext (by
                 change g * (lpa π r.1 * (x : lom π _).1.val) = lpa π r.1 * (g * (x : lom π _).1.val); ring)) }
      f12 := { toFun := fun x => (⟨⟨g * (x : loo π _).1.val⟩, hord_shift (x : loo π _).2⟩ : loo π E)
               map_add' := fun x y => Subtype.ext (loj.ext (mul_add _ _ _))
               map_smul' := fun r x => Subtype.ext (loj.ext (by
                 change g * (lpa π r.1 * (x : loo π _).1.val) = lpa π r.1 * (g * (x : loo π _).1.val); ring)) }
      lmc :=  { toFun := fun x => (⟨⟨g * (x : lpB π _).1.val⟩, by
                  have hx := (x : lpB π _).2
                  by_cases hx0 : (x : lpB π _).1.val = 0
                  · left; rw [hx0, mul_zero]
                  · right; intro D h0 h1 h2
                    have h := hx.resolve_left hx0 D h0 h1 h2
                    rw [Finsupp.add_apply, S.k3E hg] at h
                    rw [lco S D hg hx0]
                    omega⟩ : lpB π E)
                map_add' := fun x y => Subtype.ext (loj.ext (mul_add _ _ _))
                map_smul' := fun r x => Subtype.ext (loj.ext (by
                  change g * (lpa π r * (x : lpB π _).1.val) = lpa π r * (g * (x : lpB π _).1.val); ring)) }
      llA := fun _ => rfl
      llE := fun _ => rfl
      llB := fun _ => rfl
      llH := fun _ => rfl
      llF := fun _ => rfl
      llI := fun _ => rfl
      lly := fun _ => rfl
      llz := fun _ => rfl
      llD := fun _ => rfl }
theorem lou {S : k6J C K} (π : ljD S) (E : S.Div)
    {g : K} (hg : g ≠ 0) :
    llo.chi (loq π (E + S.k3D g)) = llo.chi (loq π E) := by
  let φ := mulHom π E hg
  have hsurj : φ.Surjective := by
    refine φ.lnT ?_ ?_ ?_
    · intro y
      have hmem : (⟨g⁻¹ * (y : lok π E).1.val⟩ : loj π) ∈ lok π (E + S.k3D g) := by
        by_cases hy0 : (y : lok π E).1.val = 0
        · left; rw [hy0, mul_zero]
        · right; intro D hD
          rw [Finsupp.add_apply, S.k3E hg, lco S D (inv_ne_zero hg) hy0, lcj S D g]
          have h := (y : lok π E).2.resolve_left hy0 D hD; omega
      exact ⟨(⟨⟨g⁻¹ * (y : lok π E).1.val⟩, hmem⟩ : lok π _), Subtype.ext (loj.ext (mul_inv_cancel_left₀ hg _))⟩
    · intro y
      have hmem : (⟨g⁻¹ * (y : lon π E).1.val⟩ : loj π) ∈ lon π (E + S.k3D g) := by
        by_cases hy0 : (y : lon π E).1.val = 0
        · left; rw [hy0, mul_zero]
        · right; intro D hD
          rw [Finsupp.add_apply, S.k3E hg, lco S D (inv_ne_zero hg) hy0, lcj S D g]
          have h := (y : lon π E).2.resolve_left hy0 D hD; omega
      exact ⟨(⟨⟨g⁻¹ * (y : lon π E).1.val⟩, hmem⟩ : lon π _), Subtype.ext (loj.ext (mul_inv_cancel_left₀ hg _))⟩
    · intro y
      have hmem : (⟨g⁻¹ * (y : lop π E).1.val⟩ : loj π) ∈ lop π (E + S.k3D g) := by
        by_cases hy0 : (y : lop π E).1.val = 0
        · left; rw [hy0, mul_zero]
        · right; intro D hD
          rw [Finsupp.add_apply, S.k3E hg, lco S D (inv_ne_zero hg) hy0, lcj S D g]
          have h := (y : lop π E).2.resolve_left hy0 D hD; omega
      exact ⟨(⟨⟨g⁻¹ * (y : lop π E).1.val⟩, hmem⟩ : lop π _), Subtype.ext (loj.ext (mul_inv_cancel_left₀ hg _))⟩
  let E_ses := llo.lnI φ hsurj
  have hchi := lln.llw E_ses
  have hker0 : llo.chi (llo.lmO φ) = 0 := by
    have hker_m0 : ∀ z : (llo.lmO φ).M0, z = 0 := fun z => by
      have h0 : φ.f0 z.1 = 0 := z.2
      have hv : g * (z.1 : lok π _).1.val = 0 := congr_arg (fun w : lok π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (loj.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m1 : ∀ z : (llo.lmO φ).M1, z = 0 := fun z => by
      have h0 : φ.f1 z.1 = 0 := z.2
      have hv : g * (z.1 : lon π _).1.val = 0 := congr_arg (fun w : lon π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (loj.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m2 : ∀ z : (llo.lmO φ).M2, z = 0 := fun z => by
      have h0 : φ.f2 z.1 = 0 := z.2
      have hv : g * (z.1 : lop π _).1.val = 0 := congr_arg (fun w : lop π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (loj.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m01 : ∀ z : (llo.lmO φ).M01, z = 0 := fun z => by
      have h0 : φ.f01 z.1 = 0 := z.2
      have hv : g * (z.1 : lol π _).1.val = 0 := congr_arg (fun w : lol π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (loj.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m02 : ∀ z : (llo.lmO φ).M02, z = 0 := fun z => by
      have h0 : φ.f02 z.1 = 0 := z.2
      have hv : g * (z.1 : lom π _).1.val = 0 := congr_arg (fun w : lom π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (loj.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m12 : ∀ z : (llo.lmO φ).M12, z = 0 := fun z => by
      have h0 : φ.f12 z.1 = 0 := z.2
      have hv : g * (z.1 : loo π _).1.val = 0 := congr_arg (fun w : loo π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (loj.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hker_m012 : ∀ z : (llo.lmO φ).llc, z = 0 := fun z => by
      have h0 : φ.lmc z.1 = 0 := z.2
      have hv : g * (z.1 : lpB π _).1.val = 0 := congr_arg (fun w : lpB π E => w.1.val) h0
      exact Subtype.ext (Subtype.ext (loj.ext ((mul_eq_zero.mp hv).resolve_left hg)))
    have hs0 : Subsingleton (llo.H0 (llo.lmO φ)) := ⟨fun a b => Subtype.ext (by
      have hzero : ∀ z : llo.H0 (llo.lmO φ), z.1 = 0 := fun z =>
        Prod.ext (hker_m0 z.1.1) (Prod.ext (hker_m1 z.1.2.1) (hker_m2 z.1.2.2))
      rw [hzero a, hzero b])⟩
    have hs1 : Subsingleton (llo.H1 (llo.lmO φ)) := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      congr 1; apply Subtype.ext
      have hzero : ∀ z : llo.C1 (llo.lmO φ), z = 0 := fun z =>
        Prod.ext (hker_m01 z.1) (Prod.ext (hker_m02 z.2.1) (hker_m12 z.2.2))
      rw [hzero x.1, hzero y.1]⟩
    have hs2 : Subsingleton (llo.H2 (llo.lmO φ)) := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      congr 1; rw [hker_m012 x, hker_m012 y]⟩
    unfold llo.chi
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton,
      Module.finrank_zero_of_subsingleton]; simp
  rw [hker0, zero_add] at hchi
  exact hchi
end OSheafDef
section ChartPrimeLoc
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
lemma lpp {S : k6J C K} (π : ljD S) (a : Fin 3)
    (D : S.toProjModel.gfg) (hBa : π.B a ≤ D.1) :
    let q_D : Ideal (π.B a) := (maximalIdeal D.1).comap (Subalgebra.inclusion hBa).toRingHom
    q_D.IsPrime ∧ q_D.height = 1 ∧ D.1 = k7A (π.B a) q_D := by
  intro q_D
  have hq_prime : q_D.IsPrime := Ideal.IsPrime.comap _
  have : IsFractionRing (π.B a) K := π.ljA a
  have hq_ne_bot : q_D ≠ ⊥ := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D.1
    have hϖ0 : ϖ.1 ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    obtain ⟨r, s, hs, hEq⟩ := IsFractionRing.div_surjective (A := π.B a) ϖ.1
    have hs0 : s.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
    have hr_eq : r.1 = ϖ.1 * s.1 := by
      have h1 : r.1 / s.1 = ϖ.1 := hEq; rw [div_eq_iff hs0] at h1; exact h1
    have hr0 : r ≠ 0 := fun h0 => mul_ne_zero hϖ0 hs0 (by rw [← hr_eq, h0]; rfl)
    have hr_in : r ∈ q_D := by
      change (⟨r.1, hBa r.2⟩ : D.1) ∈ maximalIdeal D.1
      have : (⟨r.1, hBa r.2⟩ : D.1) = ϖ * ⟨s.1, hBa s.2⟩ := Subtype.ext hr_eq
      rw [this]
      exact (maximalIdeal D.1).mul_mem_right _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
    intro hbot; rw [hbot] at hr_in; exact hr0 hr_in
  have hq_nmax : ¬ q_D.IsMaximal := by
    intro hmax
    have : Algebra.FiniteType C (π.B a) := π.ljy a
    have : IsLocalRing (k7A (π.B a) q_D) := k7G (π.B a) q_D
    have hsurjC : Function.Surjective (algebraMap C (IsLocalRing.ResidueField (k7A (π.B a) q_D))) :=
      (ProjModel.k7v (π.B a) q_D).mp hmax
    have hB_res : ∀ b : π.B a, ∃ c : C,
        IsLocalRing.residue D.1 ⟨b.1, hBa b.2⟩ = algebraMap C (IsLocalRing.ResidueField D.1) c := by
      intro b
      obtain ⟨c, hc⟩ := hsurjC (IsLocalRing.residue (k7A (π.B a) q_D)
        ⟨b.1, ⟨b, 1, hq_prime.one_notMem, by simp⟩⟩)
      refine ⟨c, ?_⟩
      have hdiff : (⟨b.1 - algebraMap C K c, (k7A (π.B a) q_D).sub_mem
          ⟨b, 1, hq_prime.one_notMem, by simp⟩ ((k7A (π.B a) q_D).algebraMap_mem c)⟩ :
          k7A (π.B a) q_D) ∈ maximalIdeal (k7A (π.B a) q_D) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change IsLocalRing.residue _ _ = 0
        rw [show (⟨b.1 - algebraMap C K c, _⟩ : k7A (π.B a) q_D) =
          ⟨b.1, ⟨b, 1, hq_prime.one_notMem, by simp⟩⟩ - algebraMap C _ c from Subtype.ext rfl,
          map_sub, ← hc]
        exact sub_self _
      have hbc_qD : b - algebraMap C (π.B a) c ∈ q_D := by
        by_contra hnot
        have hunit : IsUnit (⟨b.1 - algebraMap C K c, (k7A (π.B a) q_D).sub_mem
            ⟨b, 1, hq_prime.one_notMem, by simp⟩ ((k7A (π.B a) q_D).algebraMap_mem c)⟩ :
            k7A (π.B a) q_D) := isUnit_iff_exists_inv.mpr
          ⟨⟨(b.1 - algebraMap C K c)⁻¹, ⟨1, b - algebraMap C (π.B a) c, hnot, by simp⟩⟩,
            Subtype.ext (mul_inv_cancel₀ fun h0 => hnot (by
              have : b - algebraMap C (π.B a) c = 0 := Subtype.ext h0
              rw [this]; exact q_D.zero_mem))⟩
        exact (IsLocalRing.mem_maximalIdeal _).mp hdiff hunit
      have hbc_mD : (⟨b.1, hBa b.2⟩ : D.1) - algebraMap C D.1 c ∈ maximalIdeal D.1 := hbc_qD
      have h0 : IsLocalRing.residue D.1 ((⟨b.1, hBa b.2⟩ : D.1) - algebraMap C D.1 c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hbc_mD
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨j₀, q₀, hq₀_p, _, hq₀_nmax, hD_eq⟩ := D.2
    have hAj₀_le : S.k6K j₀ ≤ D.1 := by
      rw [hD_eq]; exact fun x hx => ⟨⟨x, hx⟩, 1, hq₀_p.one_notMem, by simp⟩
    have hA_res : ∀ x : S.k6K j₀, ∃ c : C,
        IsLocalRing.residue D.1 ⟨x.1, hAj₀_le x.2⟩ = algebraMap C (IsLocalRing.ResidueField D.1) c := by
      obtain ⟨c₀, hc₀⟩ := hB_res ⟨S.coords j₀ / π.y a, π.lkz a j₀⟩
      have hc₀_ne : c₀ ≠ 0 := by
        intro h0; rw [h0, map_zero] at hc₀
        have hmem : (⟨S.coords j₀ / π.y a, hBa (π.lkz a j₀)⟩ : D.1) ∈ maximalIdeal D.1 :=
          Ideal.Quotient.eq_zero_iff_mem.mp hc₀
        have hy_in : π.y a / S.coords j₀ ∈ D.1 := hAj₀_le (lkq S.toProjModel (π.coeff a) j₀)
        have h1 : (1 : D.1) = ⟨S.coords j₀ / π.y a, hBa (π.lkz a j₀)⟩ * ⟨π.y a / S.coords j₀, hy_in⟩ :=
          Subtype.ext (by change 1 = (S.coords j₀ / π.y a) * (π.y a / S.coords j₀); field_simp [S.k6P j₀, π.lkI a])
        have h1m : (1 : D.1) ∈ maximalIdeal D.1 := by rw [h1]; exact (maximalIdeal D.1).mul_mem_right _ hmem
        exact (maximalIdeal.isMaximal D.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      have hall : ∀ y (hy : y ∈ S.k6K j₀), ∃ c : C,
          IsLocalRing.residue D.1 ⟨y, hAj₀_le hy⟩ = algebraMap C (IsLocalRing.ResidueField D.1) c := by
        intro y hy
        refine Algebra.adjoin_induction
          (p := fun z hz => ∃ c : C, IsLocalRing.residue D.1 ⟨z, hAj₀_le hz⟩ = algebraMap C _ c)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨i, rfl⟩
          obtain ⟨ci, hci⟩ := hB_res ⟨S.coords i / π.y a, π.lkz a i⟩
          refine ⟨ci / c₀, ?_⟩
          have hmul : (⟨S.coords i / S.coords j₀, hAj₀_le (S.toProjModel.k7X i j₀)⟩ : D.1) *
              ⟨S.coords j₀ / π.y a, hBa (π.lkz a j₀)⟩ =
              ⟨S.coords i / π.y a, hBa (π.lkz a i)⟩ := Subtype.ext (by
            change (S.coords i / S.coords j₀) * (S.coords j₀ / π.y a) = S.coords i / π.y a
            field_simp [S.k6P j₀, π.lkI a])
          have hres_mul := congr_arg (IsLocalRing.residue D.1) hmul
          rw [map_mul, hc₀, hci] at hres_mul
          have hc₀_L : algebraMap C (IsLocalRing.ResidueField D.1) c₀ ≠ 0 := (map_ne_zero _).mpr hc₀_ne
          apply mul_right_cancel₀ hc₀_L
          rw [hres_mul, ← map_mul, div_mul_cancel₀ _ hc₀_ne]
        · intro c; exact ⟨c, rfl⟩
        · rintro u v hu hv ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
          refine ⟨c₁ + c₂, ?_⟩
          have : (⟨u + v, hAj₀_le ((S.k6K j₀).add_mem hu hv)⟩ : D.1) = ⟨u, hAj₀_le hu⟩ + ⟨v, hAj₀_le hv⟩ := rfl
          rw [this, map_add, h₁, h₂, map_add]
        · rintro u v hu hv ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
          refine ⟨c₁ * c₂, ?_⟩
          have : (⟨u * v, hAj₀_le ((S.k6K j₀).mul_mem hu hv)⟩ : D.1) = ⟨u, hAj₀_le hu⟩ * ⟨v, hAj₀_le hv⟩ := rfl
          rw [this, map_mul, h₁, h₂, map_mul]
      intro x; exact hall x.1 x.2
    have hsurj_D : Function.Surjective (algebraMap C (IsLocalRing.ResidueField D.1)) := by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy_mem : y.1 ∈ k7A (S.k6K j₀) q₀ := hD_eq ▸ y.2
      obtain ⟨r, s, hs, hy_eq⟩ := hy_mem
      obtain ⟨cr, hcr⟩ := hA_res r
      obtain ⟨cs, hcs⟩ := hA_res s
      have hcs_ne : cs ≠ 0 := by
        intro h0; rw [h0, map_zero] at hcs
        have hs_m : (⟨s.1, hAj₀_le s.2⟩ : D.1) ∈ maximalIdeal D.1 := Ideal.Quotient.eq_zero_iff_mem.mp hcs
        have hsinv : s.1⁻¹ ∈ D.1 := by rw [hD_eq]; exact ⟨1, s, hs, by simp⟩
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q₀.zero_mem)
        have h1 : (1 : D.1) = ⟨s.1, hAj₀_le s.2⟩ * ⟨s.1⁻¹, hsinv⟩ := Subtype.ext (mul_inv_cancel₀ hs0).symm
        exact (maximalIdeal.isMaximal D.1).ne_top (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ (maximalIdeal D.1).mul_mem_right _ hs_m) isUnit_one)
      refine ⟨cr / cs, ?_⟩
      have hys : y * ⟨s.1, hAj₀_le s.2⟩ = ⟨r.1, hAj₀_le r.2⟩ := Subtype.ext (by
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q₀.zero_mem)
        change y.1 * s.1 = r.1; rw [hy_eq, div_mul_cancel₀ _ hs0])
      have hres := congr_arg (IsLocalRing.residue D.1) hys
      rw [map_mul, hcs, hcr] at hres
      have hcs_L : algebraMap C (IsLocalRing.ResidueField D.1) cs ≠ 0 := (map_ne_zero _).mpr hcs_ne
      apply mul_right_cancel₀ hcs_L
      rw [← map_mul, div_mul_cancel₀ _ hcs_ne, ← hres]; rfl
    exact hq₀_nmax (by
      have : Algebra.FiniteType C (S.k6K j₀) := S.toProjModel.k6L j₀
      rw [ProjModel.k7v (S.k6K j₀) q₀]
      have : IsLocalRing (k7A (S.k6K j₀) q₀) := k7G (S.k6K j₀) q₀
      let e : D.1 ≃ₐ[C] k7A (S.k6K j₀) q₀ := Subalgebra.equivOfEq _ _ hD_eq
      intro z
      obtain ⟨c, hc⟩ := hsurj_D ((IsLocalRing.ResidueField.mapEquiv e.toRingEquiv).symm z)
      refine ⟨c, ?_⟩
      have h1 := congr_arg (IsLocalRing.ResidueField.mapEquiv e.toRingEquiv) hc
      rw [RingEquiv.apply_symm_apply] at h1
      rw [← h1]
      exact (gfm.k7Z e c).symm)
  obtain ⟨m, hm_max, hq_le_m⟩ := Ideal.exists_le_maximal q_D hq_prime.ne_top
  have hq_lt_m : q_D < m := lt_of_le_of_ne hq_le_m fun h => hq_nmax (h ▸ hm_max)
  have hq_ht : q_D.height = 1 := by
    obtain ⟨P, hP⟩ := π.ljJ a m hm_max
    have : k4s P.1 := S.k71 P
    have hdim2 : ringKrullDim (k7A (π.B a) m) = 2 := by
      rw [← hP]; exact k4s.k4Q (R := P.1)
    let _ : Algebra (π.B a) (k7A (π.B a) m) :=
      (Subalgebra.inclusion (show π.B a ≤ k7A (π.B a) m from
        fun x hx => ⟨⟨x, hx⟩, 1, hm_max.isPrime.one_notMem, by simp⟩)).toAlgebra
    have : IsLocalization.AtPrime (k7A (π.B a) m) m := k7H (π.B a) m
    let eM : Localization.AtPrime m ≃+* k7A (π.B a) m :=
      (IsLocalization.algEquiv m.primeCompl (Localization.AtPrime m) (k7A (π.B a) m)).toRingEquiv
    have hm_ht : m.height = 2 := by
      have h := IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
      rw [ringKrullDim_eq_of_ringEquiv eM, hdim2] at h
      exact WithBot.coe_injective h.symm
    have hq_ge1 : 1 ≤ q_D.height := by
      have : (⊥ : Ideal (π.B a)).IsPrime := Ideal.isPrime_bot
      have hlt : (⊥ : Ideal (π.B a)) < q_D := lt_of_le_of_ne bot_le hq_ne_bot.symm
      calc (1 : ℕ∞) = 0 + 1 := (zero_add 1).symm
        _ ≤ (⊥ : Ideal (π.B a)).height + 1 := add_le_add zero_le le_rfl
        _ ≤ q_D.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have hq_le1 : q_D.height ≤ 1 := by
      have : m.IsPrime := hm_max.isPrime
      have hlt2 : q_D.height + 1 ≤ m.height := Ideal.height_add_one_le_of_lt_of_isPrime hq_lt_m
      rw [hm_ht] at hlt2
      cases hq : q_D.height with
      | top => rw [hq] at hlt2; simp at hlt2
      | coe k =>
        rw [hq] at hlt2
        have hk : k + 1 ≤ 2 := by exact_mod_cast hlt2
        exact_mod_cast (show k ≤ 1 by omega)
    exact le_antisymm hq_le1 hq_ge1
  obtain ⟨D₀, hD₀⟩ := π.lkx a q_D hq_ht
  have hD₀_le : D₀.1 ≤ D.1 := by
    rw [hD₀]
    rintro x ⟨r, s, hs, rfl⟩
    have hs_u : IsUnit (⟨s.1, hBa s.2⟩ : D.1) := by
      by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨u, hu⟩ := hs_u
    have hsinv : s.1⁻¹ ∈ D.1 := by
      have h1 : s.1 * (u⁻¹ : (D.1)ˣ).1.1 = 1 := by
        have := congr_arg Subtype.val u.mul_inv
        change u.1.1 * (u⁻¹ : (D.1)ˣ).1.1 = 1 at this
        rwa [← congr_arg Subtype.val hu]
      rw [inv_eq_of_mul_eq_one_right h1]; exact (u⁻¹ : (D.1)ˣ).1.2
    rw [div_eq_mul_inv]; exact D.1.mul_mem (hBa r.2) hsinv
  have hD₀_m : ∀ x : D₀.1, x ∈ maximalIdeal D₀.1 → (⟨x.1, hD₀_le x.2⟩ : D.1) ∈ maximalIdeal D.1 := by
    intro x hx
    have hx_mem : x.1 ∈ k7A (π.B a) q_D := hD₀ ▸ x.2
    obtain ⟨r, s, hs, hEq⟩ := hx_mem
    have hr_qD : r ∈ q_D := by
      by_contra hr_not
      have hxu : IsUnit x := isUnit_iff_exists_inv.mpr ⟨⟨s.1 / r.1, hD₀.symm ▸ ⟨s, r, hr_not, rfl⟩⟩, Subtype.ext (by
        have hr0 : r.1 ≠ 0 := fun h0 => hr_not (by rw [show r = 0 from Subtype.ext h0]; exact q_D.zero_mem)
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact q_D.zero_mem)
        change x.1 * (s.1 / r.1) = 1; rw [hEq]; field_simp [hr0, hs0])⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hx hxu
    have hs_u : IsUnit (⟨s.1, hBa s.2⟩ : D.1) := by
      by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨u, hu⟩ := hs_u
    have hsinv : s.1⁻¹ ∈ D.1 := by
      have h1 : s.1 * (u⁻¹ : (D.1)ˣ).1.1 = 1 := by
        have := congr_arg Subtype.val u.mul_inv
        change u.1.1 * (u⁻¹ : (D.1)ˣ).1.1 = 1 at this
        rwa [← congr_arg Subtype.val hu]
      rw [inv_eq_of_mul_eq_one_right h1]; exact (u⁻¹ : (D.1)ˣ).1.2
    have hmul : (⟨x.1, hD₀_le x.2⟩ : D.1) = ⟨r.1, hBa r.2⟩ * ⟨s.1⁻¹, hsinv⟩ := Subtype.ext (by
      change x.1 = r.1 * s.1⁻¹; rw [hEq, div_eq_mul_inv])
    rw [hmul]; exact (maximalIdeal D.1).mul_mem_right _ hr_qD
  have hD_eq_D₀ : D.1 = D₀.1 := by
    refine le_antisymm (fun x hx => ?_) hD₀_le
    by_contra hx_not
    have hxinv : x⁻¹ ∈ k69 D₀.1 := (k69 D₀.1).mem_or_inv_mem x |>.resolve_left hx_not
    have hxm0 : (⟨x⁻¹, hxinv⟩ : D₀.1) ∈ maximalIdeal D₀.1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨u, hu'⟩ := hu
      have hx_in : x ∈ D₀.1 := by
        have h1 : x⁻¹ * (u⁻¹ : (D₀.1)ˣ).1.1 = 1 := by
          have := congr_arg Subtype.val u.mul_inv
          change u.1.1 * (u⁻¹ : (D₀.1)ˣ).1.1 = 1 at this
          have hu_val : u.1.1 = x⁻¹ := congr_arg Subtype.val hu'
          rwa [← hu_val]
        have hx0 : x ≠ 0 := fun h0 => hx_not (h0 ▸ D₀.1.zero_mem)
        have heq : (u⁻¹ : (D₀.1)ˣ).1.1 = x := by
          have := congr_arg (x * ·) h1
          rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul, mul_one] at this; exact this
        exact heq ▸ (u⁻¹ : (D₀.1)ˣ).1.2
      exact hx_not hx_in
    have hxmD := hD₀_m ⟨x⁻¹, hxinv⟩ hxm0
    have hx0 : x ≠ 0 := fun h0 => hx_not (h0 ▸ D₀.1.zero_mem)
    have h1 : (1 : D.1) = ⟨x, hx⟩ * ⟨x⁻¹, hD₀_le hxinv⟩ := Subtype.ext (mul_inv_cancel₀ hx0).symm
    exact (maximalIdeal.isMaximal D.1).ne_top (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ (maximalIdeal D.1).mul_mem_left _ hxmD) isUnit_one)
  exact ⟨hq_prime, hq_ht, hD_eq_D₀.trans hD₀⟩
lemma lo0 {S : k6J C K} (π : ljD S) (a : Fin 3)
    (E : S.Div) (D : S.toProjModel.gfg) (hBa : π.B a ≤ D.1) :
    ∃ x : K, x ≠ 0 ∧ S.k7P D x = -E D ∧
      ∀ D' : S.toProjModel.gfg, π.B a ≤ D'.1 → -E D' ≤ S.k7P D' x := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D.1
  have hϖ0 : ϖ.1 ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hϖ_ord : S.k7P D ϖ.1 = 1 := lpx S D hϖ
  let x₀ : K := ϖ.1 ^ (-E D)
  have hx₀0 : x₀ ≠ 0 := zpow_ne_zero _ hϖ0
  have hx₀_ordD : S.k7P D x₀ = -E D := by
    rw [ljh S D hϖ0 (-E D), hϖ_ord, mul_one]
  let q_D : Ideal (π.B a) := (maximalIdeal D.1).comap (Subalgebra.inclusion hBa).toRingHom
  obtain ⟨hqD_prime, _, hD_loc⟩ := lpp π a D hBa
  have hex_sep : ∀ D' : S.toProjModel.gfg, D' ≠ D → π.B a ≤ D'.1 →
      ∃ s : π.B a, s ∉ q_D ∧ 1 ≤ S.k7P D' s.1 := by
    intro D' hne hBa'
    let q_D' : Ideal (π.B a) := (maximalIdeal D'.1).comap (Subalgebra.inclusion hBa').toRingHom
    obtain ⟨hqD'_p, hqD'_ht, hD'_loc⟩ := lpp π a D' hBa'
    have hnot_le : ¬ q_D' ≤ q_D := by
      intro hle
      have hq_eq : q_D' = q_D := by
        by_contra hqne
        have hlt : q_D' < q_D := lt_of_le_of_ne hle hqne
        have hht_le : q_D'.height + 1 ≤ q_D.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
        have hqD_ht : q_D.height = 1 := (lpp π a D hBa).2.1
        rw [hqD'_ht, hqD_ht] at hht_le
        have h21 : (2 : ℕ) ≤ 1 := by exact_mod_cast hht_le
        omega
      have hD_eq : D'.1 = D.1 := by
        rw [hD'_loc, hD_loc]
        ext x
        change (∃ r s : π.B a, s ∉ q_D' ∧ x = r.1 / s.1) ↔ (∃ r s : π.B a, s ∉ q_D ∧ x = r.1 / s.1)
        rw [hq_eq]
      exact hne (Subtype.ext hD_eq)
    have ⟨s, hs_in, hs_not⟩ : ∃ s, s ∈ q_D' ∧ s ∉ q_D := by
      by_contra hall; push Not at hall; exact hnot_le hall
    have hs0 : s.1 ≠ 0 := fun h0 => hs_not (by rw [show s = 0 from Subtype.ext h0]; exact q_D.zero_mem)
    have hord_pos : 1 ≤ S.k7P D' s.1 := by
      have hnn := (lpy S D' hs0).mpr (hBa' s.2)
      have hne0 : S.k7P D' s.1 ≠ 0 := fun h0 => by
        obtain ⟨_, hu⟩ := (lpw S D' hs0).mp h0
        exact (IsLocalRing.mem_maximalIdeal _).mp hs_in hu
      omega
    exact ⟨s, hs_not, hord_pos⟩
  let S_bad : Finset S.toProjModel.gfg :=
    (((S.k3D x₀).support ∪ E.support).erase D).filter fun D' => π.B a ≤ D'.1
  let s_of : S.toProjModel.gfg → π.B a := fun D' =>
    if h : D' ≠ D ∧ π.B a ≤ D'.1 then (hex_sep D' h.1 h.2).choose else 1
  have hs_not_qD : ∀ D', s_of D' ∉ q_D := fun D' => by
    dsimp only [s_of]; split_ifs with h
    · exact (hex_sep D' h.1 h.2).choose_spec.1
    · exact hqD_prime.one_notMem
  have hs_ne0 : ∀ D', (s_of D').1 ≠ 0 := fun D' h0 =>
    hs_not_qD D' (by rw [show s_of D' = 0 from Subtype.ext h0]; exact q_D.zero_mem)
  let s_prod : π.B a := ∏ D' ∈ S_bad, (s_of D') ^ (-E D' - S.k7P D' x₀).toNat
  have hs_prod_not_qD : s_prod ∉ q_D := by
    have hprod_not : ∀ T : Finset S.toProjModel.gfg,
        (∏ D' ∈ T, (s_of D') ^ (-E D' - S.k7P D' x₀).toNat) ∉ q_D := fun T => by
      induction T using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact hqD_prime.one_notMem
      | insert D' T hD' ih =>
        rw [Finset.prod_insert hD']
        exact fun hmem => (hqD_prime.mem_or_mem hmem).elim
          (fun hp => hs_not_qD D' (hqD_prime.mem_of_pow_mem _ hp)) ih
    exact hprod_not S_bad
  have hs_prod_val : s_prod.1 = ∏ D' ∈ S_bad, (s_of D').1 ^ (-E D' - S.k7P D' x₀).toNat := by
    change (π.B a).val _ = _
    rw [map_prod (π.B a).val]; exact Finset.prod_congr rfl fun D' _ => map_pow (π.B a).val _ _
  have hs_prod_ne0 : s_prod.1 ≠ 0 := fun h0 =>
    hs_prod_not_qD (by rw [show s_prod = 0 from Subtype.ext h0]; exact q_D.zero_mem)
  have hs_prod_ordD : S.k7P D s_prod.1 = 0 := by
    refine (lpw S D hs_prod_ne0).mpr ⟨hBa s_prod.2, ?_⟩
    by_contra hnu; exact hs_prod_not_qD ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  refine ⟨s_prod.1 * x₀, mul_ne_zero hs_prod_ne0 hx₀0, ?_, fun D' hBa' => ?_⟩
  · rw [lco S D hs_prod_ne0 hx₀0, hs_prod_ordD, hx₀_ordD, zero_add]
  · rw [lco S D' hs_prod_ne0 hx₀0]
    by_cases hEqD : D' = D
    · subst hEqD; rw [hs_prod_ordD, hx₀_ordD, zero_add]
    · by_cases hmem : D' ∈ S_bad
      · have hprod_ord : ∀ T : Finset S.toProjModel.gfg,
            S.k7P D' (∏ D'' ∈ T, (s_of D'').1 ^ (-E D'' - S.k7P D'' x₀).toNat) =
              ∑ D'' ∈ T, ((-E D'' - S.k7P D'' x₀).toNat : ℤ) * S.k7P D' (s_of D'').1 := fun T => by
          induction T using Finset.induction_on with
          | empty => simp [lcq]
          | insert D'' T hD'' ih =>
            rw [Finset.prod_insert hD'', Finset.sum_insert hD'']
            have h1 := pow_ne_zero (-E D'' - S.k7P D'' x₀).toNat (hs_ne0 D'')
            have h2 : (∏ D₃ ∈ T, (s_of D₃).1 ^ (-E D₃ - S.k7P D₃ x₀).toNat) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun D₃ _ => pow_ne_zero (-E D₃ - S.k7P D₃ x₀).toNat (hs_ne0 D₃)
            rw [lco S D' h1 h2, lcr S D' (hs_ne0 D'')]; exact congr_arg (_ + ·) ih
        have hnn : ∀ D'' ∈ S_bad, 0 ≤ ((-E D'' - S.k7P D'' x₀).toNat : ℤ) * S.k7P D' (s_of D'').1 := fun D'' _ =>
          mul_nonneg (Nat.cast_nonneg _) ((lpy S D' (hs_ne0 D'')).mpr (hBa' (s_of D'').2))
        have hsD'_pos : 1 ≤ S.k7P D' (s_of D').1 := by
          dsimp only [s_of]; split_ifs with h
          · exact (hex_sep D' hEqD hBa').choose_spec.2
          · exact absurd ⟨hEqD, hBa'⟩ h
        have hterm : -E D' - S.k7P D' x₀ ≤ ((-E D' - S.k7P D' x₀).toNat : ℤ) * S.k7P D' (s_of D').1 := by
          calc -E D' - S.k7P D' x₀ ≤ ((-E D' - S.k7P D' x₀).toNat : ℤ) := Int.self_le_toNat _
            _ = ((-E D' - S.k7P D' x₀).toNat : ℤ) * 1 := (mul_one _).symm
            _ ≤ ((-E D' - S.k7P D' x₀).toNat : ℤ) * S.k7P D' (s_of D').1 :=
              mul_le_mul_of_nonneg_left hsD'_pos (Nat.cast_nonneg _)
        have hge : -E D' - S.k7P D' x₀ ≤ S.k7P D' s_prod.1 := by
          rw [hs_prod_val, hprod_ord S_bad]; exact le_trans hterm (Finset.single_le_sum hnn hmem)
        omega
      · have hnot_in : D' ∉ (S.k3D x₀).support ∪ E.support := fun hu =>
          hmem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hEqD, hu⟩, hBa'⟩)
        have hord0 : S.k7P D' x₀ = 0 := by
          have h0 := Finsupp.notMem_support_iff.mp (fun h => hnot_in (Finset.mem_union_left _ h))
          rwa [S.k3E hx₀0] at h0
        have hE0 : E D' = 0 := Finsupp.notMem_support_iff.mp (fun h => hnot_in (Finset.mem_union_right _ h))
        have hsnn : 0 ≤ S.k7P D' s_prod.1 := (lpy S D' hs_prod_ne0).mpr (hBa' s_prod.2)
        omega
end ChartPrimeLoc
section LaurentDualityBase
variable {C K : Type*} [Field C] [Field K] [Algebra C K]
def F0 {S : k6J C K} (π : ljD S) : IntermediateField C K :=
  IntermediateField.adjoin C ({π.u, π.v} : Set K)
lemma lpk {S : k6J C K} (π : ljD S) (f : llb C) :
    lpa π f ∈ F0 π := by
  rw [lpi]
  refine (F0 π).sum_mem fun p _ => (F0 π).mul_mem ((F0 π).algebraMap_mem _) ?_
  have hu : π.u ∈ F0 π := IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  have hv : π.v ∈ F0 π := IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
  exact (F0 π).mul_mem ((F0 π).toSubfield.zpow_mem hu p.1) ((F0 π).toSubfield.zpow_mem hv p.2)
lemma lot {S : k6J C K} (π : ljD S) (a : Fin 3) :
    π.P a ≤ (F0 π).toSubalgebra := by
  intro x hx
  fin_cases a
  · obtain ⟨f, rfl⟩ := lpq π hx; exact lpk π f.1
  · obtain ⟨f, rfl⟩ := lpr π hx; exact lpk π f.1
  · obtain ⟨f, rfl⟩ := lps π hx; exact lpk π f.1
private lemma lo3 {S : k6J C K} (π : ljD S) (a : Fin 3)
    (q : π.B a) (hq : q ≠ 0) :
    ∃ (c : π.P a) (d : π.B a), c ≠ 0 ∧ q.1 * d.1 = c.1 := by
  let _ : Algebra (π.P a) (π.B a) := π.lkf a
  have hfin : Module.Finite (π.P a) (π.B a) := π.ljz a
  have hint : IsIntegral (π.P a) q := (Algebra.IsIntegral.of_finite (π.P a) (π.B a)).1 q
  have hex : ∃ n : ℕ, ∃ p : Polynomial (π.P a), p ≠ 0 ∧ p.natDegree = n ∧
      Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p = 0 := by
    obtain ⟨p, hp_mon, hp_ev⟩ := hint
    exact ⟨p.natDegree, p, hp_mon.ne_zero, rfl, hp_ev⟩
  classical
  let n := Nat.find hex
  obtain ⟨p, hp0, hp_deg, hp_ev⟩ := Nat.find_spec hex
  have hc0_ne : p.coeff 0 ≠ 0 := by
    intro hc0
    have hX_dvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨p₁, hp₁⟩ := hX_dvd
    have hp₁_ne : p₁ ≠ 0 := fun h0 => hp0 (by rw [hp₁, h0, mul_zero])
    have hp₁_ev : Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p₁ = 0 := by
      have hmul : q * Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p₁ = 0 := by
        have h1 := Polynomial.eval₂_mul (algebraMap (π.P a) (π.B a)) q (p := Polynomial.X) (q := p₁)
        rw [Polynomial.eval₂_X, ← hp₁, hp_ev] at h1
        exact h1.symm
      exact (mul_eq_zero.mp hmul).resolve_left hq
    have hdeg_lt : p₁.natDegree < n := by
      change p₁.natDegree < Nat.find hex
      rw [← hp_deg, hp₁, Polynomial.natDegree_X_mul hp₁_ne]; omega
    exact Nat.find_min hex hdeg_lt ⟨p₁, hp₁_ne, rfl, hp₁_ev⟩
  have hdecomp : p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
    ext k; cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul]
  have hev' : algebraMap (π.P a) (π.B a) (p.coeff 0) + q * Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p.divX = 0 := by
    have h := hp_ev
    conv_lhs at h => rw [hdecomp]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X] at h
    exact h
  refine ⟨p.coeff 0, -(Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p.divX), hc0_ne, ?_⟩
  have h1 : q * -(Polynomial.eval₂ (algebraMap (π.P a) (π.B a)) q p.divX) = algebraMap (π.P a) (π.B a) (p.coeff 0) := by
    rw [mul_neg]; exact eq_neg_of_add_eq_zero_right (by rw [add_comm]; exact hev') |>.symm
  exact congr_arg Subtype.val h1
theorem lo4 {S : k6J C K} (π : ljD S) :
    FiniteDimensional (F0 π) K := by
  let _ : Algebra (π.P 0) (π.B 0) := π.lkf 0
  have hfin : Module.Finite (π.P 0) (π.B 0) := π.ljz 0
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := π.P 0) (M := π.B 0)
  have hspan_B : ∀ b : π.B 0, b.1 ∈ Submodule.span (F0 π) (Set.range fun i => (g i).1) := fun b => by
    have hb : b ∈ Submodule.span (π.P 0) (Set.range g) := by rw [hg]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hb
    obtain ⟨c, hc⟩ := hb
    have hval : b.1 = ∑ i : Fin n, (c i).1 * (g i).1 := by
      rw [← hc, Finsupp.sum_fintype c (fun i a => a • g i) (fun _ => zero_smul _ _)]
      change (π.B 0).val (∑ i, _) = _
      rw [map_sum (π.B 0).val]; rfl
    rw [hval]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hci : (c i).1 ∈ F0 π := lot π 0 (c i).2
    change (⟨(c i).1, hci⟩ : F0 π) • (g i).1 ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have htop : Submodule.span (F0 π) (Set.range fun i => (g i).1) = ⊤ := top_unique fun z _ => by
    have : IsFractionRing (π.B 0) K := π.ljA 0
    obtain ⟨r, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := π.B 0) z
    obtain ⟨c, d, hc0, hqd⟩ := lo3 π 0 q (nonZeroDivisors.ne_zero hq)
    have hqK : q.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hq (Subtype.ext h0)
    have hcK : c.1 ≠ 0 := fun h0 => hc0 (Subtype.ext h0)
    have hdK : d.1 ≠ 0 := fun h0 => hcK (by rw [← hqd, h0, mul_zero])
    have hz_eq : r.1 / q.1 = c.1⁻¹ * (r * d).1 := by
      change r.1 / q.1 = c.1⁻¹ * (r.1 * d.1)
      rw [← hqd]; field_simp [hqK, hdK]
    change r.1 / q.1 ∈ _
    rw [hz_eq]
    have hcinv : c.1⁻¹ ∈ F0 π := (F0 π).inv_mem (lot π 0 c.2)
    exact Submodule.smul_mem _ (⟨c.1⁻¹, hcinv⟩ : F0 π) (hspan_B (r * d))
  change Module.Finite (F0 π) K
  rw [Module.finite_def, ← htop]
  exact Submodule.fg_span (Set.finite_range _)
end LaurentDualityBase
section LaurentDuality
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
private structure loe {S : k6J C K} (π : ljD S) where
  τ : K →ₗ[F0 π] F0 π
  pairEquiv : K ≃ₗ[F0 π] Module.Dual (F0 π) K
  pairEquiv_apply : ∀ w z : K, pairEquiv w z = τ (w * z)
  r : ℕ
  loS : Fin 3 → Module.Basis (Fin r) (F0 π) K
  lo9 : ∀ (a : Fin 3) (t : Fin r), loS a t ∈ π.B a
  loT : Fin 3 → Fin r → K
  lo8 : ∀ (a : Fin 3) (z : K), z = ∑ t : Fin r, (τ (z * loS a t)).1 * loT a t
  M : S.Div
  lo7 : ∀ (a : Fin 3) (t : Fin r) (D : S.toProjModel.gfg),
    loT a t ≠ 0 → -M D ≤ S.k7P D (loT a t)
private def lpz {S : k6J C K} {ι : Type*} [Fintype ι] (f : ι → K) :
    { M : S.Div // ∀ (i : ι) (D : S.toProjModel.gfg), f i ≠ 0 → -M D ≤ S.k7P D (f i) } := by
  classical
  let suppM : Finset S.toProjModel.gfg :=
    Finset.univ.biUnion fun i => (S.k3D (f i)).support
  let supVal (D : S.toProjModel.gfg) : ℕ :=
    Finset.univ.sup fun i => (-S.k7P D (f i)).toNat
  let M : S.Div := Finsupp.onFinset suppM (fun D => (supVal D : ℤ)) (fun D hD => by
    by_contra hnot
    have hall0 : ∀ i : ι, (-S.k7P D (f i)).toNat = 0 := fun i => by
      by_cases hf0 : f i = 0
      · simp [hf0, k6J.k7P, k6Q]
      · have hnot' : D ∉ (S.k3D (f i)).support := fun hm =>
          hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)
        have h0 := Finsupp.notMem_support_iff.mp hnot'
        rw [S.k3E hf0] at h0; simp [h0]
    have hsup0 : supVal D = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => le_of_eq (hall0 i))
    rw [hsup0, Nat.cast_zero] at hD; exact hD rfl)
  refine ⟨M, fun i D _ => ?_⟩
  have hM_val : M D = (supVal D : ℤ) := Finsupp.onFinset_apply
  have hle : (-S.k7P D (f i)).toNat ≤ supVal D :=
    Finset.le_sup (f := fun j : ι => (-S.k7P D (f j)).toNat) (Finset.mem_univ i)
  calc -M D = -(supVal D : ℤ) := by rw [hM_val]
    _ ≤ -((-S.k7P D (f i)).toNat : ℤ) := neg_le_neg (Int.ofNat_le.mpr hle)
    _ ≤ -(-S.k7P D (f i)) := neg_le_neg (Int.self_le_toNat _)
    _ = S.k7P D (f i) := neg_neg _
private def lpu {S : k6J C K} (π : ljD S) : loe π := by
  classical
  have : FiniteDimensional (F0 π) K := lo4 π
  have hτ_ex := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (F0 π) K)
    (LinearMap.ker_eq_bot.mpr (algebraMap (F0 π) K).injective)
  let τ : K →ₗ[F0 π] F0 π := hτ_ex.choose
  have hτ1 : τ 1 = 1 := by
    have h := LinearMap.congr_fun hτ_ex.choose_spec 1
    simpa using h
  let pair : K →ₗ[F0 π] Module.Dual (F0 π) K :=
    { toFun := fun w =>
        { toFun := fun z => τ (w * z)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun c x => by
            change τ (w * (c.1 * x)) = c * τ (w * x)
            rw [show w * (c.1 * x) = c • (w * x) from by change w * (c.1 * x) = c.1 * (w * x); ring, map_smul]; rfl }
      map_add' := fun w₁ w₂ => LinearMap.ext fun z => by
        change τ ((w₁ + w₂) * z) = τ (w₁ * z) + τ (w₂ * z); rw [add_mul, map_add]
      map_smul' := fun c w => LinearMap.ext fun z => by
        change τ ((c.1 * w) * z) = c * τ (w * z)
        rw [show (c.1 * w) * z = c • (w * z) from by change (c.1 * w) * z = c.1 * (w * z); ring, map_smul]; rfl }
  have hpair_inj : Function.Injective pair := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hw0
    have h1 := LinearMap.congr_fun hw w⁻¹
    change τ (w * w⁻¹) = 0 at h1
    rw [mul_inv_cancel₀ hw0, hτ1] at h1
    exact one_ne_zero h1
  have hpair_bij : Function.Bijective pair :=
    ⟨hpair_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := F0 π) (V := K)).symm).mp hpair_inj⟩
  let pairEquiv : K ≃ₗ[F0 π] Module.Dual (F0 π) K := LinearEquiv.ofBijective pair hpair_bij
  let r := Module.finrank (F0 π) K
  let b0 : Module.Basis (Fin r) (F0 π) K := Module.finBasis (F0 π) K
  have hscale : ∀ (a : Fin 3) (t : Fin r), ∃ c : π.P a, c ≠ 0 ∧ c.1 * b0 t ∈ π.B a := by
    intro a t
    have : IsFractionRing (π.B a) K := π.ljA a
    obtain ⟨p, q, hq, hb_eq⟩ := IsFractionRing.div_surjective (A := π.B a) (b0 t)
    obtain ⟨c, d, hc0, hqd⟩ := lo3 π a q (nonZeroDivisors.ne_zero hq)
    refine ⟨c, hc0, ?_⟩
    have hqK : q.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hq (Subtype.ext h0)
    have heq : c.1 * b0 t = (p * d).1 := by
      rw [← hb_eq]; change c.1 * (p.1 / q.1) = p.1 * d.1
      rw [← hqd]; field_simp [hqK]
    rw [heq]; exact (p * d).2
  let cScale (a : Fin 3) (t : Fin r) : (F0 π)ˣ :=
    Units.mk0 ⟨(hscale a t).choose.1, lot π a (hscale a t).choose.2⟩
      (fun h0 => (hscale a t).choose_spec.1 (Subtype.ext (congr_arg (fun x : F0 π => x.1) h0)))
  let loS (a : Fin 3) : Module.Basis (Fin r) (F0 π) K := b0.unitsSMul (cScale a)
  have lo9 : ∀ (a : Fin 3) (t : Fin r), loS a t ∈ π.B a := fun a t => by
    dsimp only [loS]; rw [Module.Basis.unitsSMul_apply]
    change (cScale a t : F0 π).1 * b0 t ∈ π.B a
    exact (hscale a t).choose_spec.2
  let loT (a : Fin 3) (t : Fin r) : K := pairEquiv.symm ((loS a).dualBasis t)
  have lo8 : ∀ (a : Fin 3) (z : K),
      z = ∑ t : Fin r, (τ (z * loS a t)).1 * loT a t := fun a z => by
    apply hpair_inj
    apply (loS a).ext; intro s
    change τ (z * loS a s) = τ ((∑ t : Fin r, (τ (z * loS a t)).1 * loT a t) * loS a s)
    rw [Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single s
      (fun t _ hne => by
        have hsm : ((τ (z * loS a t)).1 * loT a t) * loS a s =
            (τ (z * loS a t)) • (loT a t * loS a s) := by
          change ((τ (z * loS a t)).1 * loT a t) * loS a s = (τ (z * loS a t)).1 * (loT a t * loS a s); ring
        rw [hsm, map_smul]
        have hpair_st : τ (loT a t * loS a s) = 0 := by
          have h := LinearMap.congr_fun (pairEquiv.apply_symm_apply ((loS a).dualBasis t)) (loS a s)
          change τ (loT a t * loS a s) = (loS a).dualBasis t (loS a s) at h
          rw [h, (loS a).dualBasis_apply_self]; simp [hne.symm]
        rw [hpair_st, smul_zero])
      (fun h => absurd (Finset.mem_univ s) h)]
    have hsm : ((τ (z * loS a s)).1 * loT a s) * loS a s =
        (τ (z * loS a s)) • (loT a s * loS a s) := by
      change ((τ (z * loS a s)).1 * loT a s) * loS a s = (τ (z * loS a s)).1 * (loT a s * loS a s); ring
    rw [hsm, map_smul]
    have hpair_ss : τ (loT a s * loS a s) = 1 := by
      have h := LinearMap.congr_fun (pairEquiv.apply_symm_apply ((loS a).dualBasis s)) (loS a s)
      change τ (loT a s * loS a s) = (loS a).dualBasis s (loS a s) at h
      rw [h, (loS a).dualBasis_apply_self]; simp
    rw [hpair_ss, smul_eq_mul, mul_one]
  let pb := lpz (S := S) (fun p : Fin 3 × Fin r => loT p.1 p.2)
  exact ⟨τ, pairEquiv, fun _ _ => rfl, r, loS, lo9, loT, lo8,
    pb.1, fun a t D hne => pb.2 (a, t) D hne⟩
private def lox {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) : (loq π E).llc →ₗ[C] C :=
  lam.comp (Submodule.mkQ (LinearMap.range (llo.d1 (loq π E))))
private lemma loy {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (y : (loq π E).M01) :
    lox π E lam ((loq π E).lnx y) = 0 := by
  change lam (Submodule.Quotient.mk ((loq π E).lnx y)) = 0
  have hmem : (loq π E).lnx y ∈ LinearMap.range (llo.d1 (loq π E)) :=
    ⟨(y, 0, 0), by change (loq π E).lnB 0 - (loq π E).lny 0 + (loq π E).lnx y = _; simp⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
private lemma loz {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (y : (loq π E).M02) :
    lox π E lam ((loq π E).lny y) = 0 := by
  change lam (Submodule.Quotient.mk ((loq π E).lny y)) = 0
  have hmem : (loq π E).lny y ∈ LinearMap.range (llo.d1 (loq π E)) :=
    ⟨(0, -y, 0), by change (loq π E).lnB 0 - (loq π E).lny (-y) + (loq π E).lnx 0 = _; simp⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
private lemma loA {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (y : (loq π E).M12) :
    lox π E lam ((loq π E).lnB y) = 0 := by
  change lam (Submodule.Quotient.mk ((loq π E).lnB y)) = 0
  have hmem : (loq π E).lnB y ∈ LinearMap.range (llo.d1 (loq π E)) :=
    ⟨(0, 0, y), by change (loq π E).lnB y - (loq π E).lny 0 + (loq π E).lnx 0 = _; simp⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
private def loP {S : k6J C K} (π : ljD S) (E : S.Div) :
    (loq π E).M0 →ₗ[C] (loq π E).llc :=
  (loq π E).lnx.comp (loq π E).lnz
private lemma loR {S : k6J C K} (π : ljD S) (E : S.Div)
    (x : (loq π E).M0) :
    ∃ N : ℕ, ∀ lam (i j : ℕ), N ≤ i + j + 2 →
      lox π E lam (mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • loP π E x) = 0 := by
  obtain ⟨N, y12, hy12⟩ := (loq π E).lm1.surj (loP π E x)
  refine ⟨N, fun lam i j hij => ?_⟩
  have hcoeff_mem : mon C ((N : ℤ) - 1 - (i : ℤ)) (-1 - (j : ℤ)) ∈ A12 C := fun p hp => by
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]; dsimp; omega
  have hEq : mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • loP π E x =
      (loq π E).lnB ((⟨mon C ((N : ℤ) - 1 - (i : ℤ)) (-1 - (j : ℤ)), hcoeff_mem⟩ : A12 C) • y12) := by
    rw [(loq π E).lm1.map_smul, hy12, smul_smul]
    congr 1
    change mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) =
      mon C ((N : ℤ) - 1 - (i : ℤ)) (-1 - (j : ℤ)) * (mon C (-1) 0) ^ N
    rw [lnt, lnr]; congr 1 <;> ring
  rw [hEq]; exact loA π E lam _
private def loB {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (x : (loq π E).M0) : A0 C :=
  let N := (loR π E x).choose
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    ⟨AddMonoidAlgebra.single ((i : ℤ), (j : ℤ))
      (lox π E lam (mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • loP π E x)), fun p hp => by
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp); rw [this]
      exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩⟩
private lemma loD {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (x : (loq π E).M0) (p : ℤ × ℤ) :
    (loB π E lam x).1.coeff p =
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then lox π E lam (mon C (-1 - p.1) (-1 - p.2) • loP π E x) else 0 := by
  let N := (loR π E x).choose
  have hval : (loB π E lam x).1 = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      AddMonoidAlgebra.single ((i : ℤ), (j : ℤ)) (lox π E lam (mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • loP π E x)) := by
    dsimp only [loB]
    change (A0 C).val _ = _
    rw [map_sum (A0 C).val]; refine Finset.sum_congr rfl fun i _ => map_sum (A0 C).val _ _
  rw [hval, AddMonoidAlgebra.coeff_sum]
  have hsum1 : (∑ i ∈ Finset.range N, (∑ j ∈ Finset.range N,
      AddMonoidAlgebra.single ((i : ℤ), (j : ℤ)) (lox π E lam (mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • loP π E x))).coeff) p =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (AddMonoidAlgebra.single ((i : ℤ), (j : ℤ)) (lox π E lam (mon C (-1 - (i : ℤ)) (-1 - (j : ℤ)) • loP π E x))).coeff p := by
    let ev : (ℤ × ℤ →₀ C) →+ C := Finsupp.applyAddHom p
    change ev _ = _
    rw [map_sum ev]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddMonoidAlgebra.coeff_sum]
    exact map_sum ev _ _
  rw [hsum1]
  split_ifs with hp
  · by_cases hlt : p.1.toNat < N ∧ p.2.toNat < N
    · rw [Finset.sum_eq_single p.1.toNat
        (fun i _ hne => Finset.sum_eq_zero fun j _ => by
          change (Finsupp.single ((i : ℤ), (j : ℤ)) _) p = 0
          have hne' : ((i : ℤ), (j : ℤ)) ≠ p := fun h => hne (by
            have := congr_arg Prod.fst h; omega)
          rw [Finsupp.single_apply]; simp only [hne', ↓reduceIte])
        (fun h => absurd (Finset.mem_range.mpr hlt.1) h)]
      rw [Finset.sum_eq_single p.2.toNat
        (fun j _ hne => by
          change (Finsupp.single ((p.1.toNat : ℤ), (j : ℤ)) _) p = 0
          have hne' : ((p.1.toNat : ℤ), (j : ℤ)) ≠ p := fun h => hne (by
            have := congr_arg Prod.snd h; omega)
          rw [Finsupp.single_apply]; simp only [hne', ↓reduceIte])
        (fun h => absurd (Finset.mem_range.mpr hlt.2) h)]
      have hp_eq : ((p.1.toNat : ℤ), (p.2.toNat : ℤ)) = p :=
        Prod.ext (Int.toNat_of_nonneg hp.1) (Int.toNat_of_nonneg hp.2)
      change (Finsupp.single ((p.1.toNat : ℤ), (p.2.toNat : ℤ)) _) p = _
      rw [hp_eq, Finsupp.single_eq_same, Int.toNat_of_nonneg hp.1, Int.toNat_of_nonneg hp.2]
    · have hge : N ≤ p.1.toNat + p.2.toNat + 2 := by omega
      have hv0 := (loR π E x).choose_spec lam p.1.toNat p.2.toNat hge
      rw [Int.toNat_of_nonneg hp.1, Int.toNat_of_nonneg hp.2] at hv0
      rw [hv0]
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      change (Finsupp.single ((i : ℤ), (j : ℤ)) _) p = 0
      rw [Finsupp.single_apply]
      have hne : ((i : ℤ), (j : ℤ)) ≠ p := fun h => hlt ⟨by
        have := congr_arg Prod.fst h; have := Finset.mem_range.mp hi; omega, by
        have := congr_arg Prod.snd h; have := Finset.mem_range.mp hj; omega⟩
      simp [hne]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    change (Finsupp.single ((i : ℤ), (j : ℤ)) _) p = 0
    rw [Finsupp.single_apply]
    have hne : ((i : ℤ), (j : ℤ)) ≠ p := fun h => hp ⟨by rw [← congr_arg Prod.fst h]; exact Nat.cast_nonneg _,
      by rw [← congr_arg Prod.snd h]; exact Nat.cast_nonneg _⟩
    simp [hne]
private lemma loC {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (x y : (loq π E).M0) :
    loB π E lam (x + y) = loB π E lam x + loB π E lam y := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change (loB π E lam (x + y)).1.coeff p = (loB π E lam x).1.coeff p + (loB π E lam y).1.coeff p
  rw [loD, loD, loD]
  split_ifs
  · rw [map_add, smul_add, map_add]
  · rw [add_zero]
private lemma loF {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (c : C) (x : (loq π E).M0) :
    loB π E lam (c • x) = c • loB π E lam x := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change (loB π E lam (c • x)).1.coeff p = c * (loB π E lam x).1.coeff p
  rw [loD, loD]
  split_ifs
  · rw [LinearMap.map_smul (loP π E), smul_comm, LinearMap.map_smul (lox π E lam), smul_eq_mul]
  · rw [mul_zero]
private lemma loG {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (x : (loq π E).M0) :
    loB π E lam ((uA0 (C := C)) • x) = (uA0 (C := C)) * loB π E lam x := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change (loB π E lam ((uA0 (C := C)) • x)).1.coeff p = (mon C 1 0 * (loB π E lam x).1).coeff p
  rw [loD, lnv, loD]
  have hto012 : loP π E ((uA0 (C := C)) • x) = mon C 1 0 • loP π E x := by
    dsimp only [loP]; rw [LinearMap.comp_apply, (loq π E).lmZ.map_smul, (loq π E).lmX.map_smul]; rfl
  by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
  · by_cases hp1 : p.1 = 0
    · have hnot : ¬ (0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 0) := by omega
      simp only [hp, and_self, ↓reduceIte, hnot]
      rw [hto012, smul_smul, lnr, show -1 - p.1 + 1 = 0 by omega, show -1 - p.2 + 0 = -1 - p.2 by omega]
      have hm02 : mon C 0 (-1 - p.2) ∈ A02 C := fun q hq => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq); rw [this]
      have hEq : mon C 0 (-1 - p.2) • loP π E x =
          (loq π E).lny ((⟨mon C 0 (-1 - p.2), hm02⟩ : A02 C) • (loq π E).lnA x) := by
        rw [(loq π E).lmY.map_smul, ← (loq π E).llx]; rfl
      rw [hEq]; exact loz π E lam _
    · have hpos : 0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 0 := ⟨by omega, by omega⟩
      simp only [hp, hpos, and_self, ↓reduceIte]
      rw [hto012, smul_smul, lnr, show -1 - p.1 + 1 = -1 - (p.1 - 1) by omega,
        show -1 - p.2 + 0 = -1 - (p.2 - 0) by omega]
  · have hnot : ¬ (0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 0) := by omega
    simp only [hp, hnot, ↓reduceIte]
private lemma loH {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (x : (loq π E).M0) :
    loB π E lam ((vA0 (C := C)) • x) = (vA0 (C := C)) * loB π E lam x := by
  apply Subtype.ext; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
  change (loB π E lam ((vA0 (C := C)) • x)).1.coeff p = (mon C 0 1 * (loB π E lam x).1).coeff p
  rw [loD, lnv, loD]
  have hto012 : loP π E ((vA0 (C := C)) • x) = mon C 0 1 • loP π E x := by
    dsimp only [loP]; rw [LinearMap.comp_apply, (loq π E).lmZ.map_smul, (loq π E).lmX.map_smul]; rfl
  by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
  · by_cases hp2 : p.2 = 0
    · have hnot : ¬ (0 ≤ p.1 - 0 ∧ 0 ≤ p.2 - 1) := by omega
      simp only [hp, and_self, ↓reduceIte, hnot]
      rw [hto012, smul_smul, lnr, show -1 - p.1 + 0 = -1 - p.1 by omega, show -1 - p.2 + 1 = 0 by omega]
      have hm01 : mon C (-1 - p.1) 0 ∈ A01 C := fun q hq => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq); rw [this]
      have hEq : mon C (-1 - p.1) 0 • loP π E x =
          (loq π E).lnx ((⟨mon C (-1 - p.1) 0, hm01⟩ : A01 C) • (loq π E).lnz x) := by
        rw [(loq π E).lmX.map_smul]; rfl
      rw [hEq]; exact loy π E lam _
    · have hpos : 0 ≤ p.1 - 0 ∧ 0 ≤ p.2 - 1 := ⟨by omega, by omega⟩
      simp only [hp, hpos, and_self, ↓reduceIte]
      rw [hto012, smul_smul, lnr, show -1 - p.1 + 0 = -1 - (p.1 - 0) by omega,
        show -1 - p.2 + 1 = -1 - (p.2 - 1) by omega]
  · have hnot : ¬ (0 ≤ p.1 - 0 ∧ 0 ≤ p.2 - 1) := by omega
    simp only [hp, hnot, ↓reduceIte]
private lemma loE {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (a : A0 C) (x : (loq π E).M0) :
    loB π E lam (a • x) = a * loB π E lam x := by
  have ha_mem : a.1 ∈ Algebra.adjoin C ({mon C 1 0, mon C 0 1} : Set (llb C)) := lkK (C := C) ▸ a.2
  refine Algebra.adjoin_induction
    (p := fun f hf => ∀ y : (loq π E).M0,
      loB π E lam ((⟨f, lkK (C := C) ▸ hf⟩ : A0 C) • y) =
        ⟨f, lkK (C := C) ▸ hf⟩ * loB π E lam y)
    ?_ ?_ ?_ ?_ ha_mem x
  · rintro _ (rfl | rfl) y
    · exact loG π E lam y
    · exact loH π E lam y
  · intro c y
    have h1 : (⟨algebraMap C (llb C) c, (A0 C).algebraMap_mem c⟩ : A0 C) • y = c • y := by
      apply Subtype.ext; apply loj.ext; change lpa π (algebraMap C (llb C) c) * _ = algebraMap C K c * _
      rw [AlgHom.commutes]
    have h2 : (⟨algebraMap C (llb C) c, (A0 C).algebraMap_mem c⟩ : A0 C) * loB π E lam y = c • loB π E lam y := by
      apply Subtype.ext; exact (Algebra.smul_def c _).symm
    rw [h1, h2]; exact loF π E lam c y
  · intro f g hf hg hMf hMg y
    let fa : A0 C := ⟨f, lkK (C := C) ▸ hf⟩
    let ga : A0 C := ⟨g, lkK (C := C) ▸ hg⟩
    have hfg_eq : (⟨f + g, lkK (C := C) ▸ (Algebra.adjoin C _).add_mem hf hg⟩ : A0 C) = fa + ga := rfl
    rw [hfg_eq, add_smul, loC, hMf y, hMg y, add_mul]
  · intro f g hf hg hMf hMg y
    let fa : A0 C := ⟨f, lkK (C := C) ▸ hf⟩
    let ga : A0 C := ⟨g, lkK (C := C) ▸ hg⟩
    have hfg_eq : (⟨f * g, lkK (C := C) ▸ (Algebra.adjoin C _).mul_mem hf hg⟩ : A0 C) = fa * ga := rfl
    rw [hfg_eq, mul_smul, hMf, hMg, mul_assoc]
private lemma loQ {S : k6J C K} (π : ljD S) (E : S.Div) (z : K) :
    ∃ (a : A0 C) (x : (loq π E).M0), a ≠ 0 ∧ (x : lok π E).1.val = lpa π a.1 * z := by
  obtain ⟨tE, htE0, htE_ord⟩ := lo1 π 0 (-E)
  have : IsFractionRing (π.B 0) K := π.ljA 0
  obtain ⟨p, q, hq, hz_eq⟩ := IsFractionRing.div_surjective (A := π.B 0) z
  obtain ⟨c1, d1, hc1, hqd⟩ := lo3 π 0 q (nonZeroDivisors.ne_zero hq)
  obtain ⟨c2, d2, hc2, htd⟩ := lo3 π 0 tE (fun h0 => htE0 (congr_arg Subtype.val h0))
  have hc12_mem : c1.1 * c2.1 ∈ π.P 0 := (π.P 0).mul_mem c1.2 c2.2
  obtain ⟨a, ha_eq⟩ := lpq π hc12_mem
  have ha0 : a ≠ 0 := fun h0 => by
    rw [h0, ZeroMemClass.coe_zero, map_zero] at ha_eq
    have h1 : c1.1 ≠ 0 := fun h => hc1 (Subtype.ext h)
    have h2 : c2.1 ≠ 0 := fun h => hc2 (Subtype.ext h)
    exact mul_ne_zero h1 h2 ha_eq.symm
  have hqK : q.1 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hq (Subtype.ext h0)
  have hval_eq : lpa π a.1 * z = tE.1 * (p * d1 * d2).1 := by
    rw [ha_eq, ← hz_eq, ← hqd, ← htd]
    change (q.1 * d1.1) * (tE.1 * d2.1) * (p.1 / q.1) = tE.1 * (p.1 * d1.1 * d2.1)
    field_simp [hqK]
  have hmem : (⟨lpa π a.1 * z⟩ : loj π) ∈ lok π E := by
    rw [hval_eq]
    by_cases hpd0 : (p * d1 * d2).1 = 0
    · left; rw [hpd0, mul_zero]
    · right; intro D hD
      rw [lco S D htE0 hpd0]
      have h1 := htE_ord D hD; rw [Finsupp.neg_apply] at h1
      have h2 : 0 ≤ S.k7P D (p * d1 * d2).1 := (lpy S D hpd0).mpr (hD (p * d1 * d2).2)
      omega
  exact ⟨a, ⟨⟨lpa π a.1 * z⟩, hmem⟩, ha0, rfl⟩
private def loK {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (z : K) : F0 π :=
  let a := (loQ π E z).choose
  let x := (loQ π E z).choose_spec.choose
  ⟨lpa π (loB π E lam x).1 / lpa π a.1,
    (F0 π).div_mem (lpk π _) (lpk π _)⟩
private lemma loL {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (z : K) (a : A0 C) (x : (loq π E).M0)
    (ha0 : a ≠ 0) (hxz : (x : lok π E).1.val = lpa π a.1 * z) :
    (loK π E lam z).1 = lpa π (loB π E lam x).1 / lpa π a.1 := by
  let a₀ := (loQ π E z).choose
  let x₀ := (loQ π E z).choose_spec.choose
  have ha₀0 : a₀ ≠ 0 := (loQ π E z).choose_spec.choose_spec.1
  have hx₀z : (x₀ : lok π E).1.val = lpa π a₀.1 * z := (loQ π E z).choose_spec.choose_spec.2
  have hax : a • x₀ = a₀ • x := Subtype.ext (loj.ext (by
    change lpa π a.1 * (x₀ : lok π E).1.val = lpa π a₀.1 * (x : lok π E).1.val
    rw [hx₀z, hxz]; ring))
  have hPhi_eq : a * loB π E lam x₀ = a₀ * loB π E lam x := by
    rw [← loE, ← loE, hax]
  have hK_eq : lpa π a.1 * lpa π (loB π E lam x₀).1 =
      lpa π a₀.1 * lpa π (loB π E lam x).1 := by
    rw [← map_mul, ← map_mul]; exact congr_arg (fun u : A0 C => lpa π u.1) hPhi_eq
  have haK : lpa π a.1 ≠ 0 := fun h0 => ha0 (Subtype.ext (lpj π (by simpa using h0)))
  have ha₀K : lpa π a₀.1 ≠ 0 := fun h0 => ha₀0 (Subtype.ext (lpj π (by simpa using h0)))
  change lpa π (loB π E lam x₀).1 / lpa π a₀.1 = lpa π (loB π E lam x).1 / lpa π a.1
  rw [div_eq_div_iff ha₀K haK]; linear_combination hK_eq
omit [IsAlgClosed C] in
private lemma loh {S : k6J C K} (π : ljD S) (c : F0 π) :
    ∃ p q : A0 C, q ≠ 0 ∧ c.1 = lpa π p.1 / lpa π q.1 := by
  let R : Subfield K :=
    { carrier := {y : K | ∃ p q : A0 C, q ≠ 0 ∧ y = lpa π p.1 / lpa π q.1}
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by
          rw [Subalgebra.coe_mul, Subalgebra.coe_mul, map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        have h1 : lpa π q₁.1 ≠ 0 := fun h => hq₁ (Subtype.ext (lpj π (by simpa using h)))
        have h2 : lpa π q₂.1 ≠ 0 := fun h => hq₂ (Subtype.ext (lpj π (by simpa using h)))
        exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, by
          rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
            map_add, map_mul, map_mul, map_mul]; field_simp [h1, h2]⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        exact ⟨-p, q, hq, by rw [Subalgebra.coe_neg, map_neg, neg_div]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp0 : p = 0
        · exact ⟨0, 1, one_ne_zero, by simp [hp0]⟩
        · exact ⟨q, p, hp0, by rw [inv_div]⟩ }
  have hmemC : ∀ k : C, algebraMap C K k ∈ R := fun k =>
    ⟨algebraMap C (A0 C) k, 1, one_ne_zero, by rw [OneMemClass.coe_one, map_one, div_one, Subalgebra.coe_algebraMap, AlgHom.commutes]⟩
  let Ralg : Subalgebra C K := { R.toSubring with algebraMap_mem' := hmemC }
  have hle : F0 π ≤ IntermediateField.mk Ralg (fun x hx => R.inv_mem hx) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ (rfl | rfl)
    · exact ⟨uA0, 1, one_ne_zero, by
        change π.u = lpa π (mon C 1 0) / lpa π 1; rw [lpl, map_one]; simp⟩
    · exact ⟨vA0, 1, one_ne_zero, by
        change π.v = lpa π (mon C 0 1) / lpa π 1; rw [lpl, map_one]; simp⟩
  exact hle c.2
private def loI {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) : Module.Dual (F0 π) K where
  toFun := loK π E lam
  map_add' z₁ z₂ := Subtype.ext (by
    obtain ⟨a₁, x₁, ha₁, hx₁⟩ := loQ π E z₁
    obtain ⟨a₂, x₂, ha₂, hx₂⟩ := loQ π E z₂
    have ha₁₂ : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁ ha₂
    have hx₁₂ : (a₂ • x₁ + a₁ • x₂ : lok π E).1.val = lpa π (a₁ * a₂).1 * (z₁ + z₂) := by
      change lpa π a₂.1 * (x₁ : lok π E).1.val + lpa π a₁.1 * (x₂ : lok π E).1.val = _
      rw [hx₁, hx₂, Subalgebra.coe_mul, map_mul]; ring
    change (loK π E lam (z₁ + z₂)).1 = (loK π E lam z₁).1 + (loK π E lam z₂).1
    rw [loL π E lam (z₁ + z₂) (a₁ * a₂) (a₂ • x₁ + a₁ • x₂) ha₁₂ hx₁₂,
      loL π E lam z₁ a₁ x₁ ha₁ hx₁, loL π E lam z₂ a₂ x₂ ha₂ hx₂,
      loC, loE, loE]
    have h1 : lpa π a₁.1 ≠ 0 := fun h => ha₁ (Subtype.ext (lpj π (by simpa using h)))
    have h2 : lpa π a₂.1 ≠ 0 := fun h => ha₂ (Subtype.ext (lpj π (by simpa using h)))
    change (lpa π (a₂.1 * (loB π E lam x₁).1 + a₁.1 * (loB π E lam x₂).1)) / lpa π (a₁.1 * a₂.1) = _
    rw [map_add, map_mul, map_mul, map_mul]; field_simp [h1, h2])
  map_smul' c z := Subtype.ext (by
    obtain ⟨p, q, hq0, hc_eq⟩ := loh π c
    obtain ⟨a, x, ha0, hx⟩ := loQ π E z
    have hqa0 : q * a ≠ 0 := mul_ne_zero hq0 ha0
    have hqK : lpa π q.1 ≠ 0 := fun h => hq0 (Subtype.ext (lpj π (by simpa using h)))
    have haK : lpa π a.1 ≠ 0 := fun h => ha0 (Subtype.ext (lpj π (by simpa using h)))
    have hpx : (p • x : lok π E).1.val = lpa π (q * a).1 * (c.1 * z) := by
      change lpa π p.1 * (x : lok π E).1.val = lpa π (q.1 * a.1) * (c.1 * z)
      rw [hx, hc_eq, map_mul]; field_simp [hqK]
    change (loK π E lam (c.1 * z)).1 = c.1 * (loK π E lam z).1
    rw [loL π E lam (c.1 * z) (q * a) (p • x) hqa0 hpx,
      loL π E lam z a x ha0 hx, loE]
    change lpa π (p.1 * (loB π E lam x).1) / lpa π (q.1 * a.1) =
      c.1 * (lpa π (loB π E lam x).1 / lpa π a.1)
    rw [hc_eq, map_mul, map_mul]; field_simp [haK, hqK])
private lemma loM {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (x : (loq π E).M0) :
    (loI π E lam (x : lok π E).1.val).1 ∈ π.P 0 := by
  have h1 := loL π E lam (x : lok π E).1.val 1 x one_ne_zero (by simp)
  change (loK π E lam (x : lok π E).1.val).1 ∈ π.P 0
  rw [h1, OneMemClass.coe_one, map_one, div_one]
  exact lpd π (loB π E lam x).2
private lemma loN {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (x : (loq π E).M1) :
    (loI π E lam (x : lon π E).1.val).1 ∈ π.P 1 := by
  obtain ⟨k, y0, hy0⟩ := (loq π E).lmZ.surj ((loq π E).lnC x)
  have ha0 : (uA0 (C := C)) ^ k ≠ 0 := pow_ne_zero k (fun h0 => by
    have := congr_arg (fun f : A0 C => f.1.coeff (1, 0)) h0
    simp [uA0, mon] at this)
  have hy0_val : (y0 : lok π E).1.val = lpa π ((uA0 (C := C)) ^ k).1 * (x : lon π E).1.val := by
    have h := congr_arg (fun z : lol π E => z.1.val) hy0
    change (y0 : lok π E).1.val = lpa π ((mon C 1 0) ^ k) * (x : lon π E).1.val at h
    rw [Subalgebra.coe_pow]; exact h
  have hPhi_eq : (loI π E lam (x : lon π E).1.val).1 =
      lpa π (mon C (-(k : ℤ)) 0 * (loB π E lam y0).1) := by
    have h1 := loL π E lam (x : lon π E).1.val ((uA0 (C := C)) ^ k) y0 ha0 hy0_val
    change (loK π E lam _).1 = _
    rw [h1, map_mul, lpl, zpow_neg, zpow_natCast, zpow_zero, mul_one]
    have huK : lpa π ((uA0 (C := C)) ^ k).1 = π.u ^ k := by
      rw [Subalgebra.coe_pow, map_pow]; change (lpa π (mon C 1 0)) ^ k = _
      rw [lpl, zpow_one, zpow_zero, mul_one]
    rw [huK, div_eq_inv_mul]
  rw [hPhi_eq]
  refine lpf π fun p hp => ?_
  have h1 := Finsupp.mem_support_iff.mp hp
  rw [lnv, loD] at h1
  split_ifs at h1 with hpos
  · have hp2 : 0 ≤ p.2 := by omega
    have hsum : p.1 + p.2 ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hto : loP π E y0 = mon C (k : ℤ) 0 • (loq π E).lnB ((loq π E).lnD x) :=
        Subtype.ext (loj.ext (by
          change (y0 : lok π E).1.val = lpa π (mon C (k : ℤ) 0) * (x : lon π E).1.val
          rw [hy0_val, Subalgebra.coe_pow, map_pow, lpl, zpow_natCast, zpow_zero, mul_one]
          change (lpa π (mon C 1 0)) ^ k * _ = _
          rw [lpl, zpow_one, zpow_zero, mul_one]))
      have hm12 : mon C (-1 - p.1) (-1 - p.2) ∈ A12 C := fun q hq => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq); rw [this]; dsimp; omega
      have hEq : mon C (-1 - (p.1 - (-(k : ℤ)))) (-1 - (p.2 - 0)) • loP π E y0 =
          (loq π E).lnB ((⟨mon C (-1 - p.1) (-1 - p.2), hm12⟩ : A12 C) • (loq π E).lnD x) := by
        rw [hto, smul_smul, lnr, (loq π E).lm1.map_smul]
        congr 1; change mon C _ _ = mon C (-1 - p.1) (-1 - p.2); congr 1 <;> omega
      rw [hEq] at h1
      exact h1 (loA π E lam _)
    exact ⟨hsum, hp2⟩
  · exact absurd rfl h1
private lemma loO {S : k6J C K} (π : ljD S) (E : S.Div)
    (lam : Module.Dual C (llo.H2 (loq π E))) (x : (loq π E).M2) :
    (loI π E lam (x : lop π E).1.val).1 ∈ π.P 2 := by
  obtain ⟨k, y0, hy0⟩ := (loq π E).lm0.surj ((loq π E).lnE x)
  have ha0 : (vA0 (C := C)) ^ k ≠ 0 := pow_ne_zero k (fun h0 => by
    have := congr_arg (fun f : A0 C => f.1.coeff (0, 1)) h0
    simp [vA0, mon] at this)
  have hy0_val : (y0 : lok π E).1.val = lpa π ((vA0 (C := C)) ^ k).1 * (x : lop π E).1.val := by
    have h := congr_arg (fun z : lom π E => z.1.val) hy0
    change (y0 : lok π E).1.val = lpa π ((mon C 0 1) ^ k) * (x : lop π E).1.val at h
    rw [Subalgebra.coe_pow]; exact h
  have hPhi_eq : (loI π E lam (x : lop π E).1.val).1 =
      lpa π (mon C 0 (-(k : ℤ)) * (loB π E lam y0).1) := by
    have h1 := loL π E lam (x : lop π E).1.val ((vA0 (C := C)) ^ k) y0 ha0 hy0_val
    change (loK π E lam _).1 = _
    rw [h1, map_mul, lpl, zpow_neg, zpow_natCast, zpow_zero, one_mul]
    have hvK : lpa π ((vA0 (C := C)) ^ k).1 = π.v ^ k := by
      rw [Subalgebra.coe_pow, map_pow]; change (lpa π (mon C 0 1)) ^ k = _
      rw [lpl, zpow_zero, zpow_one, one_mul]
    rw [hvK, div_eq_inv_mul]
  rw [hPhi_eq]
  refine lpg π fun p hp => ?_
  have h1 := Finsupp.mem_support_iff.mp hp
  rw [lnv, loD] at h1
  split_ifs at h1 with hpos
  · have hp1 : 0 ≤ p.1 := by omega
    have hsum : p.1 + p.2 ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hto : loP π E y0 = mon C 0 (k : ℤ) • (loq π E).lnB ((loq π E).lnF x) :=
        Subtype.ext (loj.ext (by
          change (y0 : lok π E).1.val = lpa π (mon C 0 (k : ℤ)) * (x : lop π E).1.val
          rw [hy0_val, Subalgebra.coe_pow, map_pow, lpl, zpow_natCast, zpow_zero, one_mul]
          change (lpa π (mon C 0 1)) ^ k * _ = _
          rw [lpl, zpow_zero, zpow_one, one_mul]))
      have hm12 : mon C (-1 - p.1) (-1 - p.2) ∈ A12 C := fun q hq => by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hq); rw [this]; dsimp; omega
      have hEq : mon C (-1 - (p.1 - 0)) (-1 - (p.2 - (-(k : ℤ)))) • loP π E y0 =
          (loq π E).lnB ((⟨mon C (-1 - p.1) (-1 - p.2), hm12⟩ : A12 C) • (loq π E).lnF x) := by
        rw [hto, smul_smul, lnr, (loq π E).lm1.map_smul]
        congr 1; change mon C _ _ = mon C (-1 - p.1) (-1 - p.2); congr 1 <;> omega
      rw [hEq] at h1
      exact h1 (loA π E lam _)
    exact ⟨hsum, hp1⟩
  · exact absurd rfl h1
theorem lo2 {S : k6J C K} (π : ljD S) :
    ∃ M : S.Div, ∀ E : S.Div,
      Module.finrank C (llo.H2 (loq π E)) ≤ Module.finrank C (lov S (M - E)) := by
  classical
  let DB := lpu π
  refine ⟨DB.M, fun E => ?_⟩
  have : FiniteDimensional C (llo.H2 (loq π E)) := lln.lmn (loq π E)
  have : FiniteDimensional C (lov S (DB.M - E)) := lo5 π (DB.M - E)
  let wOf (lam : Module.Dual C (llo.H2 (loq π E))) : K := DB.pairEquiv.symm (loI π E lam)
  have hw_pair : ∀ lam (z : K), DB.τ (wOf lam * z) = loI π E lam z := fun lam z => by
    rw [← DB.pairEquiv_apply]
    exact LinearMap.congr_fun (DB.pairEquiv.apply_symm_apply (loI π E lam)) z
  have hw_mem : ∀ lam, wOf lam ∈ lov S (DB.M - E) := fun lam => by
    by_cases hw0 : wOf lam = 0
    · exact Or.inl hw0
    · right; intro D
      obtain ⟨a, ha⟩ := π.ljN D
      obtain ⟨x, hx0, hx_ordD, hx_all⟩ := lo0 π a E D ha
      have hexp : wOf lam * x = ∑ t : Fin DB.r, (loI π E lam (DB.loS a t * x)).1 * DB.loT a t := by
        conv_lhs => rw [DB.lo8 a (wOf lam * x)]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show (wOf lam * x) * DB.loS a t = wOf lam * (DB.loS a t * x) by ring, hw_pair]
      have hterm_mem : ∀ t : Fin DB.r, (loI π E lam (DB.loS a t * x)).1 ∈ D.1 := fun t => by
        have het_x : ∀ D' : S.toProjModel.gfg, π.B a ≤ D'.1 →
            DB.loS a t * x = 0 ∨ -E D' ≤ S.k7P D' (DB.loS a t * x) := fun D' hD' => by
          by_cases h0 : DB.loS a t * x = 0
          · exact Or.inl h0
          · right
            have he0 : DB.loS a t ≠ 0 := left_ne_zero_of_mul h0
            rw [lco S D' he0 hx0]
            have h1 : 0 ≤ S.k7P D' (DB.loS a t) := (lpy S D' he0).mpr (hD' (DB.lo9 a t))
            have h2 := hx_all D' hD'; omega
        have hP : (loI π E lam (DB.loS a t * x)).1 ∈ π.P a := by
          fin_cases a
          · exact loM π E lam ⟨⟨DB.loS 0 t * x⟩, by
              by_cases h0 : DB.loS 0 t * x = 0; · exact Or.inl h0
              · right; intro D' hD'; exact (het_x D' hD').resolve_left h0⟩
          · exact loN π E lam ⟨⟨DB.loS 1 t * x⟩, by
              by_cases h0 : DB.loS 1 t * x = 0; · exact Or.inl h0
              · right; intro D' hD'; exact (het_x D' hD').resolve_left h0⟩
          · exact loO π E lam ⟨⟨DB.loS 2 t * x⟩, by
              by_cases h0 : DB.loS 2 t * x = 0; · exact Or.inl h0
              · right; intro D' hD'; exact (het_x D' hD').resolve_left h0⟩
        exact ha (π.ljE a hP)
      have hsum_ord : ∀ (T : Finset (Fin DB.r)) (f : Fin DB.r → K),
          (∀ t ∈ T, f t = 0 ∨ -DB.M D ≤ S.k7P D (f t)) →
          (∑ t ∈ T, f t) = 0 ∨ -DB.M D ≤ S.k7P D (∑ t ∈ T, f t) := fun T f hf => by
        induction T using Finset.induction_on with
        | empty => left; simp
        | insert t T ht ih =>
          rw [Finset.sum_insert ht]
          have h1 := hf t (Finset.mem_insert_self t T)
          have h2 := ih fun t' ht' => hf t' (Finset.mem_insert_of_mem ht')
          by_cases hsum0 : f t + ∑ t' ∈ T, f t' = 0
          · exact Or.inl hsum0
          · right
            rcases h1 with h10 | h1ge
            · rw [h10, zero_add]; exact h2.resolve_left (by simpa [h10] using hsum0)
            · rcases h2 with h20 | h2ge
              · rw [h20, add_zero]; exact h1ge
              · by_cases hft0 : f t = 0
                · rw [hft0, zero_add]; exact h2ge
                · by_cases hT0 : ∑ t' ∈ T, f t' = 0
                  · rw [hT0, add_zero]; exact h1ge
                  · exact le_trans (le_min h1ge h2ge) (lpv S D hft0 hT0 hsum0)
      have hwx_ord : -DB.M D ≤ S.k7P D (wOf lam * x) := by
        have h := hsum_ord Finset.univ (fun t => (loI π E lam (DB.loS a t * x)).1 * DB.loT a t) fun t _ => by
          by_cases h0 : (loI π E lam (DB.loS a t * x)).1 * DB.loT a t = 0
          · exact Or.inl h0
          · right
            have h1 : (loI π E lam (DB.loS a t * x)).1 ≠ 0 := left_ne_zero_of_mul h0
            have h2 : DB.loT a t ≠ 0 := right_ne_zero_of_mul h0
            rw [lco S D h1 h2]
            have ho1 : 0 ≤ S.k7P D (loI π E lam (DB.loS a t * x)).1 :=
              (lpy S D h1).mpr (hterm_mem t)
            have ho2 := DB.lo7 a t D h2; omega
        rw [← hexp] at h
        exact h.resolve_left (mul_ne_zero hw0 hx0)
      have hwx_split : S.k7P D (wOf lam * x) = S.k7P D (wOf lam) - E D := by
        rw [lco S D hw0 hx0, hx_ordD]; ring
      rw [Finsupp.sub_apply]; omega
  let embedDual : Module.Dual C (llo.H2 (loq π E)) →ₗ[C] lov S (DB.M - E) :=
    { toFun := fun lam => ⟨wOf lam, hw_mem lam⟩
      map_add' := fun l₁ l₂ => Subtype.ext (by
        apply DB.pairEquiv.injective; apply LinearMap.ext; intro z
        rw [DB.pairEquiv_apply, DB.pairEquiv_apply]
        change DB.τ (wOf (l₁ + l₂) * z) = DB.τ ((wOf l₁ + wOf l₂) * z)
        rw [add_mul, map_add, hw_pair, hw_pair, hw_pair]
        apply Subtype.ext
        obtain ⟨a, x, ha0, hx⟩ := loQ π E z
        change (loK π E (l₁ + l₂) z).1 = (loK π E l₁ z).1 + (loK π E l₂ z).1
        rw [loL π E (l₁ + l₂) z a x ha0 hx, loL π E l₁ z a x ha0 hx,
          loL π E l₂ z a x ha0 hx, ← add_div]
        congr 1; rw [← map_add]; congr 1
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
        change (loB π E (l₁ + l₂) x).1.coeff p = (loB π E l₁ x).1.coeff p + (loB π E l₂ x).1.coeff p
        rw [loD, loD, loD]
        split_ifs
        · rfl
        · rw [add_zero])
      map_smul' := fun c lam => Subtype.ext (by
        apply DB.pairEquiv.injective; apply LinearMap.ext; intro z
        rw [DB.pairEquiv_apply, DB.pairEquiv_apply]
        simp only [RingHom.id_apply, Submodule.coe_smul, Algebra.smul_def]
        have hsm : (algebraMap C K c * wOf lam) * z = algebraMap C (F0 π) c • (wOf lam * z) := by
          change (algebraMap C K c * wOf lam) * z = algebraMap C K c * (wOf lam * z); ring
        rw [hsm, map_smul, hw_pair, hw_pair]
        apply Subtype.ext
        obtain ⟨a, x, ha0, hx⟩ := loQ π E z
        change (loK π E (c • lam) z).1 = algebraMap C K c * (loK π E lam z).1
        rw [loL π E (c • lam) z a x ha0 hx, loL π E lam z a x ha0 hx, ← mul_div_assoc]
        congr 1
        rw [← AlgHom.commutes (lpa π) c, ← map_mul]; congr 1
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro p
        change (loB π E (c • lam) x).1.coeff p = (algebraMap C (llb C) c * (loB π E lam x).1).coeff p
        rw [← Algebra.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
          loD, loD]
        split_ifs
        · rfl
        · rw [mul_zero]) }
  have hembed_inj : Function.Injective embedDual := by
    rw [injective_iff_map_eq_zero]
    intro lam hlam
    have hw0 : wOf lam = 0 := congr_arg Subtype.val hlam
    have hPhi0 : ∀ x : (loq π E).M0, loB π E lam x = 0 := fun x => by
      have h1 : (loI π E lam (x : lok π E).1.val).1 = 0 := by
        rw [← hw_pair, hw0, zero_mul, map_zero]; rfl
      have h2 := loL π E lam (x : lok π E).1.val 1 x one_ne_zero (by simp)
      rw [OneMemClass.coe_one, map_one, div_one] at h2
      have h3 : lpa π (loB π E lam x).1 = 0 := h2.symm.trans h1
      exact Subtype.ext (lpj π (by simpa using h3))
    apply LinearMap.ext; intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change lox π E lam y = 0
    obtain ⟨n1, y01, hy01⟩ := (loq π E).lmX.surj y
    obtain ⟨n2, x0, hx0⟩ := (loq π E).lmZ.surj y01
    let N := max (n1 + 1) (n2 + 1)
    let x : (loq π E).M0 := ((uA0 (C := C)) ^ (N - n2) * (vA0 (C := C)) ^ (N - n1)) • x0
    have hy_eq : y = mon C (-(N : ℤ)) (-(N : ℤ)) • loP π E x := by
      apply Subtype.ext; apply loj.ext
      have h1 : (y01 : lol π E).1.val = π.v ^ n1 * (y : lpB π E).1.val := by
        have h := congr_arg (fun z : lpB π E => z.1.val) hy01
        change (y01 : lol π E).1.val = lpa π ((mon C 0 1) ^ n1) * _ at h
        rw [map_pow, lpl, zpow_zero, zpow_one, one_mul] at h; exact h
      have h2 : (x0 : lok π E).1.val = π.u ^ n2 * (y01 : lol π E).1.val := by
        have h := congr_arg (fun z : lol π E => z.1.val) hx0
        change (x0 : lok π E).1.val = lpa π ((mon C 1 0) ^ n2) * _ at h
        rw [map_pow, lpl, zpow_one, zpow_zero, mul_one] at h; exact h
      change (y : lpB π E).1.val =
        lpa π (mon C (-(N : ℤ)) (-(N : ℤ))) *
        (lpa π ((mon C 1 0) ^ (N - n2) * (mon C 0 1) ^ (N - n1)) * (x0 : lok π E).1.val)
      rw [h2, h1, map_mul, map_pow, map_pow, lpl, lpl, lpl,
        zpow_one, zpow_zero, mul_one, zpow_zero, zpow_one, one_mul, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hN1 : (N - n1) + n1 = N := Nat.sub_add_cancel (le_trans (Nat.le_succ n1) (le_max_left _ _))
      have hN2 : (N - n2) + n2 = N := Nat.sub_add_cancel (le_trans (Nat.le_succ n2) (le_max_right _ _))
      calc (y : lpB π E).1.val
          = ((π.u ^ N)⁻¹ * (π.v ^ N)⁻¹) * (π.u ^ N * π.v ^ N * (y : lpB π E).1.val) := by
            have huN : π.u ^ N ≠ 0 := pow_ne_zero N π.lkG
            have hvN : π.v ^ N ≠ 0 := pow_ne_zero N π.lkH
            field_simp [huN, hvN]
        _ = (π.u ^ N)⁻¹ * (π.v ^ N)⁻¹ * ((π.u ^ (N - n2) * π.v ^ (N - n1)) * (π.u ^ n2 * (π.v ^ n1 * (y : lpB π E).1.val))) := by
            have hu : π.u ^ N = π.u ^ (N - n2) * π.u ^ n2 := by rw [← pow_add, hN2]
            have hv : π.v ^ N = π.v ^ (N - n1) * π.v ^ n1 := by rw [← pow_add, hN1]
            rw [hu, hv]; ring
    have hcoeff := congr_arg (fun f : A0 C => f.1.coeff ((N - 1 : ℕ), (N - 1 : ℕ))) (hPhi0 x)
    rw [loD] at hcoeff; simp only [Nat.cast_nonneg, and_self, ↓reduceIte] at hcoeff
    have hN_pos : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le n1)) (le_max_left _ _)
    have hsub1 : -1 - ((N - 1 : ℕ) : ℤ) = -(N : ℤ) := by omega
    rw [hsub1, ← hy_eq] at hcoeff
    exact hcoeff
  rw [← Subspace.dual_finrank_eq (K := C) (V := llo.H2 (loq π E))]
  exact LinearMap.finrank_le_finrank_of_injective hembed_inj
end LaurentDuality
end
end los
