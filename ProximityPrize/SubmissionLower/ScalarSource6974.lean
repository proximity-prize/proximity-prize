import ProximityPrize.SubmissionLower.SymbolicEulerRank
import ProximityPrize.SubmissionLower.DdZZ6ou4c

/-!
# Zero-Receipt `69.74`-Bit Order-2 Scalar Interpolant (`ScalarSource6974.lean`)

Constructs the `69.74`-bit (`A = 179,691`) order-2 scalar differential interpolant
`small6974 = (m = 74, B = 101, J = 30, C = 15)` directly from
`SymbolicEulerRank.localContact_finrank_le_B0` and `B0_2_eq_B0Fast2O1`
with ZERO hex receipts, ZERO `native_decide`, ZERO `set_option`, and ZERO `sorry`.
-/

namespace Koala6974.ScalarSource

open Polynomial MvPolynomial PolynomialDifferential
open ProximityPrize.SubmissionLower.SymbolicEulerRank
open scoped BigOperators Polynomial

noncomputable section

abbrev A : ℕ := 179691
abbrev mSmall : ℕ := 74
abbrev BSmall : ℕ := 101
abbrev JSmall : ℕ := 30
abbrev CSmall : ℕ := 15
abbrev K := i4.K
abbrev Node := i4.Node

/-- Locked `69.74`-bit order-2 scalar source (`m = 74, B = 101, J = 30, C = 15`). -/
def small6974 : i4.Source := ⟨mSmall, BSmall, JSmall, CSmall, ∅⟩

theorem small6974_shape : i4.Rz small6974 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · change max i4.N (101 * (101 - 1)) < i4.p
    decide +kernel
  · intro j hj; simp [small6974] at hj
  · intro j hj _; simp [small6974] at hj

/-! ### 0. Fast `O(J^2)` Box Moments for `D = 2` -/

def sumSlotsD (D B J : ℕ) : ℕ := (boxExpFinset D B J).card
def sumDegD (D B J : ℕ) : ℕ := ∑ e ∈ boxExpFinset D B J, grade e
def sumIdxD (D B J : ℕ) : ℕ := ∑ e ∈ boxExpFinset D B J, jetIdx e

private def sumRangeFast (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeFast f n + f n

private theorem sumRangeFast_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeFast f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRangeFast, Finset.sum_range_succ, ih]

private theorem sum_range_id_local (n : ℕ) :
    ∑ a ∈ Finset.range n, a = n * (n - 1) / 2 := by
  exact Finset.sum_range_id n

private noncomputable def mkExp2 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c]

private theorem mkExp2_apply_0 (a b c : ℕ) : mkExp2 a b c 0 = a := by simp [mkExp2]
private theorem mkExp2_apply_1 (a b c : ℕ) : mkExp2 a b c 1 = b := by simp [mkExp2]
private theorem mkExp2_apply_2 (a b c : ℕ) : mkExp2 a b c 2 = c := by simp [mkExp2]

private theorem grade_mkExp2 (a b c : ℕ) : grade (mkExp2 a b c) = a + b + c := by
  unfold grade
  rw [Fin.sum_univ_three, mkExp2_apply_0, mkExp2_apply_1, mkExp2_apply_2]

private theorem jetIdx_mkExp2 (a b c : ℕ) : jetIdx (mkExp2 a b c) = b + 2 * c := by
  unfold jetIdx
  rw [Fin.sum_univ_three, mkExp2_apply_0, mkExp2_apply_1, mkExp2_apply_2]
  simp [Nat.mul_comm]

private theorem sum_boxExpFinset_two (B J : ℕ) (f : (Fin 3 →₀ ℕ) → ℕ) :
    ∑ e ∈ boxExpFinset 2 B J, f e =
      ∑ c ∈ Finset.range (min B (J / 2) + 1),
        ∑ b ∈ Finset.range (min (B - c) (J - 2 * c) + 1),
          ∑ a ∈ Finset.range (B - b - c + 1), f (mkExp2 a b c) := by
  classical
  let T : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (min B (J / 2) + 1)).biUnion fun c =>
      (Finset.range (min (B - c) (J - 2 * c) + 1)).biUnion fun b =>
        (Finset.range (B - b - c + 1)).image fun a => (c, b, a)
  have hsumT :
      ∑ x ∈ T, f (mkExp2 x.2.2 x.2.1 x.1) =
        ∑ c ∈ Finset.range (min B (J / 2) + 1),
          ∑ b ∈ Finset.range (min (B - c) (J - 2 * c) + 1),
            ∑ a ∈ Finset.range (B - b - c + 1), f (mkExp2 a b c) := by
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_image]
        intro a1 _ a2 _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).2
      · intro b1 _ b2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨a1, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨a2, _, h⟩
        exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    · intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨b1, _, hx1'⟩
      rcases Finset.mem_image.mp hx1' with ⟨a1, _, rfl⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨b2, _, hx2'⟩
      rcases Finset.mem_image.mp hx2' with ⟨a2, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  rw [← hsumT]
  symm
  apply Finset.sum_bij (fun x _ => mkExp2 x.2.2 x.2.1 x.1)
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hx1⟩
    rcases Finset.mem_biUnion.mp hx1 with ⟨b, hb, hx2⟩
    rcases Finset.mem_image.mp hx2 with ⟨a, ha, rfl⟩
    rw [Finset.mem_range] at hc hb ha
    dsimp only
    rw [mem_boxExpFinset_iff, grade_mkExp2, jetIdx_mkExp2]
    omega
  · intro x1 _ x2 _ h
    have h0 := congrArg (fun e : Fin 3 →₀ ℕ => e 0) h
    have h1 := congrArg (fun e : Fin 3 →₀ ℕ => e 1) h
    have h2 := congrArg (fun e : Fin 3 →₀ ℕ => e 2) h
    rw [mkExp2_apply_0, mkExp2_apply_0] at h0
    rw [mkExp2_apply_1, mkExp2_apply_1] at h1
    rw [mkExp2_apply_2, mkExp2_apply_2] at h2
    exact Prod.ext h2 (Prod.ext h1 h0)
  · intro e he
    rw [mem_boxExpFinset_iff] at he
    have hg : e 0 + e 1 + e 2 ≤ B := by
      have := he.1; unfold grade at this; rw [Fin.sum_univ_three] at this; exact this
    have hj : e 1 + 2 * e 2 ≤ J := by
      have := he.2; unfold jetIdx at this; rw [Fin.sum_univ_three] at this
      simpa [Nat.mul_comm] using this
    refine ⟨(e 2, e 1, e 0), ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨e 2, Finset.mem_range.mpr (by omega), ?_⟩
      refine Finset.mem_biUnion.mpr ⟨e 1, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_image.mpr ⟨e 0, Finset.mem_range.mpr (by omega), rfl⟩
    · ext i; fin_cases i
      · exact mkExp2_apply_0 ..
      · exact mkExp2_apply_1 ..
      · exact mkExp2_apply_2 ..
  · intro _ _; rfl

private def sumSlots2Fast (B J : ℕ) : ℕ :=
  sumRangeFast (fun c =>
    sumRangeFast (fun b => B - b - c + 1) (min (B - c) (J - 2 * c) + 1))
    (min B (J / 2) + 1)

private def sumDeg2Fast (B J : ℕ) : ℕ :=
  sumRangeFast (fun c =>
    sumRangeFast (fun b =>
      let n := B - b - c + 1
      n * (b + c) + n * (n - 1) / 2) (min (B - c) (J - 2 * c) + 1))
    (min B (J / 2) + 1)

private def sumIdx2Fast (B J : ℕ) : ℕ :=
  sumRangeFast (fun c =>
    sumRangeFast (fun b =>
      (B - b - c + 1) * (b + 2 * c)) (min (B - c) (J - 2 * c) + 1))
    (min B (J / 2) + 1)

private theorem sumSlotsD_2_eq (B J : ℕ) : sumSlotsD 2 B J = sumSlots2Fast B J := by
  unfold sumSlotsD sumSlots2Fast
  rw [Finset.card_eq_sum_ones, sum_boxExpFinset_two, sumRangeFast_eq]
  apply Finset.sum_congr rfl; intro c _
  rw [sumRangeFast_eq]
  apply Finset.sum_congr rfl; intro b _
  simp

private theorem sumDegD_2_eq (B J : ℕ) : sumDegD 2 B J = sumDeg2Fast B J := by
  unfold sumDegD sumDeg2Fast
  rw [sum_boxExpFinset_two, sumRangeFast_eq]
  apply Finset.sum_congr rfl; intro c _
  rw [sumRangeFast_eq]
  apply Finset.sum_congr rfl; intro b _
  have h1 : ∑ a ∈ Finset.range (B - b - c + 1), grade (mkExp2 a b c) =
      ∑ a ∈ Finset.range (B - b - c + 1), ((b + c) + a) := by
    apply Finset.sum_congr rfl; intro a _
    rw [grade_mkExp2]; omega
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, sum_range_id_local]

private theorem sumIdxD_2_eq (B J : ℕ) : sumIdxD 2 B J = sumIdx2Fast B J := by
  unfold sumIdxD sumIdx2Fast
  rw [sum_boxExpFinset_two, sumRangeFast_eq]
  apply Finset.sum_congr rfl; intro c _
  rw [sumRangeFast_eq]
  apply Finset.sum_congr rfl; intro b _
  have h1 : ∑ a ∈ Finset.range (B - b - c + 1), jetIdx (mkExp2 a b c) =
      ∑ _a ∈ Finset.range (B - b - c + 1), (b + 2 * c) := by
    apply Finset.sum_congr rfl; intro a _
    exact jetIdx_mkExp2 a b c
  rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem B0_2_74_101_30 : B0 2 74 101 30 = 486552 := by
  rw [B0_2_eq_B0Fast2O1]
  decide +kernel

theorem moments_101_30 :
    sumSlotsD 2 101 30 = 22272 ∧
    sumDegD 2 101 30 = 1286336 ∧
    sumIdxD 2 101 30 = 431080 := by
  rw [sumSlotsD_2_eq, sumDegD_2_eq, sumIdxD_2_eq]
  decide +kernel

/-! ### 1. Equivalence Between `JetPoly 2 F` and `DifferentialPolynomial F 2` -/

private theorem poly_ext {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  ext n; exact h n

private theorem jet_ext {R : Type*} [CommSemiring R] {P Q : JetPoly 2 R}
    (h : ∀ e a, jetCoeff P e a = jetCoeff Q e a) : P = Q := by
  apply MvPolynomial.ext
  intro e
  exact poly_ext fun a => h e a

def toDiffPoly {F : Type*} [CommSemiring F] :
    JetPoly 2 F →+* DifferentialPolynomial F 2 :=
  MvPolynomial.eval₂Hom
    (Polynomial.aeval (MvPolynomial.X (none : JetVariable 2))).toRingHom
    (fun j : Fin 3 => MvPolynomial.X (some j))

def evalJetHom {F : Type*} [CommSemiring F] (f : Polynomial F) :
    JetPoly 2 F →+* Polynomial F :=
  MvPolynomial.eval₂Hom (RingHom.id (Polynomial F))
    (fun j : Fin 3 => Polynomial.hasseDeriv j.val f)

abbrev evalJet {F : Type*} [CommSemiring F] (P : JetPoly 2 F) (f : Polynomial F) :
    Polynomial F :=
  evalJetHom f P

theorem differentialSpecialization_toDiffPoly {F : Type*} [CommSemiring F]
    (P : JetPoly 2 F) (f : Polynomial F) :
    differentialSpecialization (toDiffPoly P) f = evalJet P f := by
  have hcomp :
      (differentialSpecializationHom (d := 2) f).toRingHom.comp (toDiffPoly (F := F)) =
        evalJetHom f := by
    apply MvPolynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply]
      have hC : toDiffPoly (MvPolynomial.C p) =
          Polynomial.aeval (MvPolynomial.X (none : JetVariable 2)) p :=
        MvPolynomial.eval₂Hom_C _ _ p
      have hR : evalJetHom f (MvPolynomial.C p) = p :=
        MvPolynomial.eval₂Hom_C _ _ p
      rw [hC, hR]
      have hpoly :
          (differentialSpecializationHom (d := 2) f).comp
            (Polynomial.aeval (MvPolynomial.X (none : JetVariable 2))) =
            AlgHom.id F (Polynomial F) := by
        apply Polynomial.algHom_ext
        simp [differentialSpecializationHom]
      exact AlgHom.congr_fun hpoly p
    · intro j
      rw [RingHom.comp_apply]
      have hL : toDiffPoly (MvPolynomial.X j) = (MvPolynomial.X (some j) : DifferentialPolynomial F 2) :=
        MvPolynomial.eval₂Hom_X' _ _ j
      have hR : evalJetHom f (MvPolynomial.X j) = Polynomial.hasseDeriv j.val f :=
        MvPolynomial.eval₂Hom_X' _ _ j
      rw [hL, hR]
      simp [differentialSpecializationHom]
  exact RingHom.congr_fun hcomp P

theorem coeff_toDiffPoly {F : Type*} [CommSemiring F]
    (P : JetPoly 2 F) (u : JetVariable 2 →₀ ℕ) :
    (toDiffPoly P).coeff u = jetCoeff P u.some (u none) := by
  classical
  let eOf (d : Fin 3 →₀ ℕ) (a : ℕ) : JetVariable 2 →₀ ℕ :=
    Finsupp.single none a + d.mapDomain some
  have heOf_apply_none (d : Fin 3 →₀ ℕ) (a : ℕ) : eOf d a none = a := by
    simp [eOf, Finsupp.mapDomain_of_notMem_range]
  have heOf_apply_some (d : Fin 3 →₀ ℕ) (a : ℕ) (j : Fin 3) : eOf d a (some j) = d j := by
    simp only [eOf, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add]
    exact Finsupp.mapDomain_apply' Set.univ d (fun _ _ => Set.mem_univ _)
      (Option.some_injective (Fin 3)).injOn (Set.mem_univ j)
  have heOf_eq_iff (d : Fin 3 →₀ ℕ) (a : ℕ) :
      eOf d a = u ↔ d = u.some ∧ a = u none := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · ext j
        have := congrArg (fun f : JetVariable 2 →₀ ℕ => f (some j)) h
        simpa [heOf_apply_some] using this
      · have := congrArg (fun f : JetVariable 2 →₀ ℕ => f none) h
        simpa [heOf_apply_none] using this
    · rintro ⟨rfl, rfl⟩
      ext v
      cases v with
      | none => exact heOf_apply_none ..
      | some j => exact heOf_apply_some ..
  have hmon (d : Fin 3 →₀ ℕ) (p : Polynomial F) :
      toDiffPoly (MvPolynomial.monomial d p) =
        ∑ a ∈ p.support, MvPolynomial.monomial (eOf d a) (p.coeff a) := by
    have h1 : toDiffPoly (MvPolynomial.monomial d p) =
        Polynomial.aeval (MvPolynomial.X (none : JetVariable 2)) p *
          MvPolynomial.monomial (d.mapDomain some) 1 := by
      rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
      have hC : toDiffPoly (MvPolynomial.C p) =
          Polynomial.aeval (MvPolynomial.X (none : JetVariable 2)) p :=
        MvPolynomial.eval₂Hom_C _ _ p
      rw [hC]
      congr 1
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      apply Finset.prod_congr rfl; intro j _
      dsimp only
      rw [map_pow, toDiffPoly, MvPolynomial.eval₂Hom_X']
    rw [h1]
    conv_lhs => rw [p.as_sum_support]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
  conv_lhs => rw [P.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum]
  have hterm (d : Fin 3 →₀ ℕ) :
      (toDiffPoly (MvPolynomial.monomial d (P.coeff d))).coeff u =
        if d = u.some then (P.coeff d).coeff (u none) else 0 := by
    rw [hmon, MvPolynomial.coeff_sum]
    by_cases hdu : d = u.some
    · rw [ite_eq_left hdu]
      by_cases ha : u none ∈ (P.coeff d).support
      · rw [Finset.sum_eq_single (u none)]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left ((heOf_eq_iff d (u none)).mpr ⟨hdu, rfl⟩)]
        · intro a _ hne
          rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => hne ((heOf_eq_iff d a).mp h).2)]
        · intro h; exact absurd ha h
      · rw [Polynomial.notMem_support_iff.mp ha]
        apply Finset.sum_eq_zero; intro a ha'
        have hne : a ≠ u none := fun h => ha (h ▸ ha')
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => hne ((heOf_eq_iff d a).mp h).2)]
    · rw [ite_eq_right hdu]
      apply Finset.sum_eq_zero; intro a _
      rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h => hdu ((heOf_eq_iff d a).mp h).1)]
  simp_rw [hterm]
  by_cases hmem : u.some ∈ P.support
  · rw [Finset.sum_eq_single u.some]
    · simp [jetCoeff]
    · intro d _ hne; rw [ite_eq_right hne]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff u.some = 0 := MvPolynomial.notMem_support_iff.mp hmem
      unfold jetCoeff; rw [h0, Polynomial.coeff_zero]
    · intro d hd
      have hne : d ≠ u.some := fun h => hmem (h ▸ hd)
      rw [ite_eq_right hne]

theorem toDiffPoly_injective {F : Type*} [CommSemiring F] :
    Function.Injective (toDiffPoly (F := F)) := by
  intro P Q hPQ
  apply jet_ext
  intro d a
  let u : JetVariable 2 →₀ ℕ := Finsupp.single none a + d.mapDomain some
  have h1 := congrArg (fun R : DifferentialPolynomial F 2 => R.coeff u) hPQ
  rw [coeff_toDiffPoly, coeff_toDiffPoly] at h1
  have hu_none : u none = a := by simp [u, Finsupp.mapDomain_of_notMem_range]
  have hu_some : u.some = d := by
    ext j
    simp only [Finsupp.some_apply, u, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq,
      ↓reduceIte, zero_add]
    exact Finsupp.mapDomain_apply' Set.univ d (fun _ _ => Set.mem_univ _)
      (Option.some_injective (Fin 3)).injOn (Set.mem_univ j)
  rw [hu_none, hu_some] at h1
  exact h1

/-! ### 2. Contact Vanishing and Degree Bound for `evalJet` -/

theorem evalJet_contact {F : Type*} [CommRing F] {m : ℕ} {x r : F}
    {P : JetPoly 2 F}
    (hloc : ∀ e a, a + 3 * e 0 < m → jetCoeff (atPhysical 2 x r P) e a = 0)
    {f : Polynomial F} (hval : f.eval x = r) :
    (Polynomial.X - Polynomial.C x) ^ m ∣ evalJet P f := by
  let u : Polynomial F :=
    f - Polynomial.C r +
      ∑ j : Fin 2,
        ((-1 : Polynomial F) ^ (j.val + 1)) *
          (Polynomial.X - Polynomial.C x) ^ (j.val + 1) *
          Polynomial.hasseDeriv (j.val + 1) f
  have hu_dvd : (Polynomial.X - Polynomial.C x) ^ 3 ∣ u :=
    taylor_remainder_dvd_general 2 f x r hval
  let baseShift : Polynomial F →+* Polynomial F :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C x)
  let evalShift : JetPoly 2 F →+* Polynomial F :=
    MvPolynomial.eval₂Hom baseShift
      (fun j : Fin 3 => Fin.cases u (fun i : Fin 2 => Polynomial.hasseDeriv i.succ.val f) j)
  have hcomp : evalShift.comp (atPhysical 2 x r).toRingHom = evalJetHom f := by
    apply MvPolynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        evalJetHom, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
      have hpoly :
          (evalShift.comp (atPhysical 2 x r).toRingHom).comp MvPolynomial.C =
            RingHom.id (Polynomial F) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [evalShift, baseShift, atPhysical, rawShift, backShiftMap]
        · simp [evalShift, baseShift, atPhysical, rawShift, backShiftMap]
      exact RingHom.congr_fun hpoly p
    · intro j
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        evalJetHom, MvPolynomial.eval₂Hom_X']
      refine Fin.cases ?_ ?_ j
      · have hX0 : atPhysical 2 x r (MvPolynomial.X 0) =
            MvPolynomial.C (Polynomial.C r) + MvPolynomial.X 0 +
              ∑ i : Fin 2, MvPolynomial.C (backShiftCoeff (R := F) i.val) * MvPolynomial.X i.succ := by
          simp [atPhysical, rawShift, backShiftMap, add_assoc]
        rw [hX0, map_add, map_add, map_sum]
        have hC : evalShift (MvPolynomial.C (Polynomial.C r)) = Polynomial.C r := by
          simp [evalShift, baseShift]
        have h0 : evalShift (MvPolynomial.X 0) = u := by
          simp [evalShift]
        have hsum :
            ∑ i : Fin 2, evalShift (MvPolynomial.C (backShiftCoeff (R := F) i.val) * MvPolynomial.X i.succ) =
              ∑ i : Fin 2, (-1 : Polynomial F) ^ i.val * (Polynomial.X - Polynomial.C x) ^ (i.val + 1) *
                Polynomial.hasseDeriv (i.val + 1) f := by
          apply Finset.sum_congr rfl; intro i _
          rw [map_mul]
          have h1 : evalShift (MvPolynomial.C (backShiftCoeff (R := F) i.val)) =
              (-1 : Polynomial F) ^ i.val * (Polynomial.X - Polynomial.C x) ^ (i.val + 1) := by
            simp [evalShift, baseShift, backShiftCoeff]
          have h2 : evalShift (MvPolynomial.X i.succ) = Polynomial.hasseDeriv (i.val + 1) f := by
            simp [evalShift]
          rw [h1, h2]
        rw [hC, h0, hsum, Fin.val_zero, Polynomial.hasseDeriv_zero, LinearMap.id_apply,
          Fin.sum_univ_two]
        dsimp only [u]
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one]
        ring
      · intro i
        simp [evalShift, atPhysical, rawShift, backShiftMap]
  have heq : evalJet P f = evalShift (atPhysical 2 x r P) :=
    (RingHom.congr_fun hcomp P).symm
  rw [heq]
  set Q := atPhysical 2 x r P
  rw [Q.as_sum, map_sum]
  apply Finset.dvd_sum; intro e _
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  have hC_sum : evalShift (MvPolynomial.C (Q.coeff e)) =
      ∑ a ∈ (Q.coeff e).support,
        Polynomial.C ((Q.coeff e).coeff a) * (Polynomial.X - Polynomial.C x) ^ a := by
    conv_lhs => rw [(Q.coeff e).as_sum_support]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl; intro a _
    simp [evalShift, baseShift, Polynomial.eval₂_monomial]
  rw [hC_sum, Finset.sum_mul]
  apply Finset.dvd_sum; intro a ha
  have hge : m ≤ a + 3 * e 0 := by
    by_contra hlt
    exact (Polynomial.mem_support_iff.mp ha) (hloc e a (by omega))
  have hdvd_a : (Polynomial.X - Polynomial.C x) ^ a ∣
      Polynomial.C ((Q.coeff e).coeff a) * (Polynomial.X - Polynomial.C x) ^ a :=
    dvd_mul_left _ _
  have hdvd_u : (Polynomial.X - Polynomial.C x) ^ (3 * e 0) ∣
      e.prod (fun j k => evalShift (MvPolynomial.X j ^ k)) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ]
    refine dvd_mul_of_dvd_left ?_ _
    have hX0 : evalShift (MvPolynomial.X 0) = u := by simp [evalShift]
    rw [map_pow, hX0, pow_mul]
    exact pow_dvd_pow_of_dvd hu_dvd (e 0)
  have hmul_dvd := mul_dvd_mul hdvd_a hdvd_u
  rw [← pow_add] at hmul_dvd
  exact (pow_dvd_pow (Polynomial.X - Polynomial.C x) hge).trans hmul_dvd

private theorem hasseDeriv_natDegree_le_sub {F : Type*} [CommSemiring F] (j : ℕ) (f : Polynomial F) :
    (Polynomial.hasseDeriv j f).natDegree ≤ f.natDegree - j := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

theorem evalJet_natDegree_lt {F : Type*} [CommRing F] {W N : ℕ}
    {P : JetPoly 2 F}
    (hW : ∀ e ∈ P.support, ∀ a ∈ (P.coeff e).support, a + N * grade e < W + jetIdx e)
    {f : Polynomial F} (hf : f.natDegree ≤ N) (hN : 2 ≤ N) :
    (evalJet P f).natDegree < W ∨ evalJet P f = 0 := by
  by_cases h0 : evalJet P f = 0
  · exact Or.inr h0
  · left
    apply (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
    have hdeg_le : ∀ e ∈ P.support,
        (evalJetHom f (MvPolynomial.monomial e (P.coeff e))).degree < (W : WithBot ℕ) := by
      intro e he
      rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
      have hC : evalJetHom f (MvPolynomial.C (P.coeff e)) = P.coeff e :=
        MvPolynomial.eval₂Hom_C _ _ (P.coeff e)
      rw [hC]
      by_cases hpe : P.coeff e = 0
      · simp [hpe]
      · have hpa : (P.coeff e).natDegree + N * grade e < W + jetIdx e :=
          hW e he (P.coeff e).natDegree (Polynomial.natDegree_mem_support_of_ne_zero hpe)
        have hprod_deg :
            (e.prod (fun j k => evalJetHom f (MvPolynomial.X j ^ k))).natDegree ≤
              N * grade e - jetIdx e := by
          rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
          have h1 := Polynomial.natDegree_prod_le (Finset.univ : Finset (Fin 3))
            (fun j => evalJetHom f (MvPolynomial.X j ^ e j))
          refine h1.trans ?_
          have h2 : ∑ j : Fin 3, (evalJetHom f (MvPolynomial.X j ^ e j)).natDegree ≤
              ∑ j : Fin 3, e j * (N - j.val) := by
            apply Finset.sum_le_sum; intro j _
            have hj : evalJetHom f (MvPolynomial.X j) = Polynomial.hasseDeriv j.val f :=
              MvPolynomial.eval₂Hom_X' _ _ j
            rw [map_pow, hj]
            exact (Polynomial.natDegree_pow_le).trans
              (Nat.mul_le_mul_left _ ((hasseDeriv_natDegree_le_sub j.val f).trans (Nat.sub_le_sub_right hf _)))
          refine h2.trans ?_
          have hsum_eq : (∑ j : Fin 3, e j * (N - j.val)) + jetIdx e = N * grade e := by
            unfold jetIdx grade
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            have hjN : j.val ≤ N := by have := j.isLt; omega
            rw [Nat.mul_sub, Nat.mul_comm j.val (e j),
              Nat.sub_add_cancel (Nat.mul_le_mul_left _ hjN), mul_comm]
          omega
        have hmul_deg :
            (P.coeff e * e.prod (fun j k => evalJetHom f (MvPolynomial.X j ^ k))).natDegree < W := by
          refine Polynomial.natDegree_mul_le.trans_lt ?_
          have hj_le : jetIdx e ≤ N * grade e := by
            have h1 := jetIdx_le_mul_grade e
            have h2 := Nat.mul_le_mul_right (grade e) hN
            omega
          omega
        by_cases hprod0 : P.coeff e * e.prod (fun j k => evalJetHom f (MvPolynomial.X j ^ k)) = 0
        · rw [hprod0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe W
        · rw [Polynomial.degree_eq_natDegree hprod0]
          exact WithBot.coe_lt_coe.mpr hmul_deg
    change (evalJetHom f P).degree < (W : WithBot ℕ)
    rw [P.as_sum, map_sum]
    exact (Polynomial.degree_sum_le P.support _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe W)).mpr hdeg_le)

/-! ### 3. Polymorphic Ambient Space & Kernel Existence -/

def AmbSpace (F : Type*) [Field F] (B J W N : ℕ) : Submodule F (JetPoly 2 F) where
  carrier := {P | ∀ e a,
    ¬ (grade e ≤ B ∧ jetIdx e ≤ J ∧ a + N * grade e < W + jetIdx e) →
      jetCoeff P e a = 0}
  zero_mem' := by intro _ _ _; exact jetCoeff_zero ..
  add_mem' := by
    intro P Q hP hQ e a h
    rw [jetCoeff_add, hP e a h, hQ e a h, add_zero]
  smul_mem' := by
    intro c P hP e a h
    rw [jetCoeff_smul, hP e a h, mul_zero]

private theorem ambSpace_le_box (F : Type*) [Field F] (B J W N : ℕ) :
    AmbSpace F B J W N ≤ BoxSpace 2 B J F := by
  intro P hP e he
  by_contra hnot
  have h0 : P.coeff e = 0 := poly_ext fun a => by
    rw [Polynomial.coeff_zero]
    exact hP e a (fun h => hnot ⟨h.1, h.2.1⟩)
  exact (MvPolynomial.mem_support_iff.mp he) h0

private def ambIdx (B J W N : ℕ) : Finset ((Fin 3 →₀ ℕ) × ℕ) :=
  (boxExpFinset 2 B J).biUnion fun e =>
    (Finset.range (W + jetIdx e - N * grade e)).image fun a => (e, a)

private noncomputable def ambSpaceEquiv (F : Type*) [Field F] {B J W N : ℕ} (hNB : N * B ≤ W) :
    AmbSpace F B J W N ≃ₗ[F] (ambIdx B J W N → F) := by
  classical
  have hmem (e : Fin 3 →₀ ℕ) (a : ℕ) :
      (e, a) ∈ ambIdx B J W N ↔
        grade e ≤ B ∧ jetIdx e ≤ J ∧ a + N * grade e < W + jetIdx e := by
    simp only [ambIdx, Finset.mem_biUnion, mem_boxExpFinset_iff, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨e', ⟨hB, hJ⟩, a', ha', rfl, rfl⟩
      have hge : N * grade e' ≤ W := (Nat.mul_le_mul_left N hB).trans hNB
      exact ⟨hB, hJ, by omega⟩
    · rintro ⟨hB, hJ, hlt⟩
      exact ⟨e, ⟨hB, hJ⟩, a, by omega, rfl, rfl⟩
  let read : AmbSpace F B J W N →ₗ[F] (ambIdx B J W N → F) :=
    { toFun := fun P x => jetCoeff P.1 x.1.1 x.1.2
      map_add' := fun P Q => by funext x; exact jetCoeff_add P.1 Q.1 _ _
      map_smul' := fun c P => by funext x; exact jetCoeff_smul c P.1 _ _ }
  have hjetMon_eq (e1 e2 : Fin 3 →₀ ℕ) (a1 a2 : ℕ) :
      jetCoeff (jetMon F e1 a1) e2 a2 = if (e1, a1) = (e2, a2) then 1 else 0 := by
    unfold jetMon jetCoeff
    rw [MvPolynomial.coeff_monomial]
    by_cases h1 : e1 = e2
    · rw [ite_eq_left h1, Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases h2 : a1 = a2
      · rw [ite_eq_left h2, ite_eq_left (Prod.ext h1 h2)]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (Prod.mk.inj h).2)]
    · rw [ite_eq_right h1, Polynomial.coeff_zero, ite_eq_right (fun h => h1 (Prod.mk.inj h).1)]
  let build : (ambIdx B J W N → F) →ₗ[F] AmbSpace F B J W N :=
    { toFun := fun v =>
        ⟨∑ x : ambIdx B J W N, v x • jetMon F x.1.1 x.1.2, by
          intro e a hnot
          unfold jetCoeff
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          apply Finset.sum_eq_zero; intro x _
          change jetCoeff (v x • jetMon F x.1.1 x.1.2) e a = 0
          rw [jetCoeff_smul, hjetMon_eq]
          have hne : x.1 ≠ (e, a) := fun heq => hnot ((hmem e a).mp (heq ▸ x.2))
          rw [ite_eq_right hne, mul_zero]⟩
      map_add' := fun u v => by
        apply Subtype.ext
        change ∑ x : ambIdx B J W N, (u + v) x • jetMon F x.1.1 x.1.2 =
          (∑ x : ambIdx B J W N, u x • jetMon F x.1.1 x.1.2) +
            (∑ x : ambIdx B J W N, v x • jetMon F x.1.1 x.1.2)
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; rw [Pi.add_apply, add_smul]
      map_smul' := fun c v => by
        apply Subtype.ext
        change ∑ x : ambIdx B J W N, (c • v) x • jetMon F x.1.1 x.1.2 =
          c • ∑ x : ambIdx B J W N, v x • jetMon F x.1.1 x.1.2
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro x _; rw [Pi.smul_apply, smul_assoc] }
  have hleft : Function.LeftInverse build read := by
    intro P
    apply Subtype.ext
    apply jet_ext; intro e a
    change jetCoeff (∑ x : ambIdx B J W N, jetCoeff P.1 x.1.1 x.1.2 • jetMon F x.1.1 x.1.2) e a =
      jetCoeff P.1 e a
    unfold jetCoeff
    rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
    by_cases hin : (e, a) ∈ ambIdx B J W N
    · rw [Finset.sum_eq_single ⟨(e, a), hin⟩]
      · change jetCoeff (jetCoeff P.1 e a • jetMon F e a) e a = jetCoeff P.1 e a
        rw [jetCoeff_smul, hjetMon_eq, ite_eq_left rfl, mul_one]
      · intro x _ hne
        change jetCoeff (jetCoeff P.1 x.1.1 x.1.2 • jetMon F x.1.1 x.1.2) e a = 0
        rw [jetCoeff_smul, hjetMon_eq, ite_eq_right (fun h => hne (Subtype.ext h)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact (P.2 e a (fun h => hin ((hmem e a).mpr h))).symm
      · intro x _
        change jetCoeff (jetCoeff P.1 x.1.1 x.1.2 • jetMon F x.1.1 x.1.2) e a = 0
        rw [jetCoeff_smul, hjetMon_eq, ite_eq_right (fun (h : x.1 = (e, a)) => hin (h ▸ x.2)),
          mul_zero]
  have hright : Function.RightInverse build read := by
    intro v
    funext x
    change jetCoeff (∑ y : ambIdx B J W N, v y • jetMon F y.1.1 y.1.2) x.1.1 x.1.2 = v x
    unfold jetCoeff
    rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single x]
    · change jetCoeff (v x • jetMon F x.1.1 x.1.2) x.1.1 x.1.2 = v x
      rw [jetCoeff_smul, hjetMon_eq, ite_eq_left rfl, mul_one]
    · intro y _ hne
      change jetCoeff (v y • jetMon F y.1.1 y.1.2) x.1.1 x.1.2 = 0
      rw [jetCoeff_smul, hjetMon_eq, ite_eq_right (fun h => hne (Subtype.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact LinearEquiv.ofLinearMap read build (LinearMap.ext hright) (LinearMap.ext hleft)

private theorem card_ambIdx {B J W N : ℕ} (hNB : N * B ≤ W) :
    (ambIdx B J W N).card + N * sumDegD 2 B J = W * sumSlotsD 2 B J + sumIdxD 2 B J := by
  classical
  unfold ambIdx sumDegD sumSlotsD sumIdxD
  rw [Finset.card_biUnion]
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hconst : W * (boxExpFinset 2 B J).card = ∑ _e ∈ boxExpFinset 2 B J, W := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hconst, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e he
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
    have hB : grade e ≤ B := ((mem_boxExpFinset_iff 2 B J e).mp he).1
    have hge : N * grade e ≤ W := (Nat.mul_le_mul_left N hB).trans hNB
    omega
  · intro e1 _ e2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

private theorem finrank_inf_codim_step {F α : Type*} [Field F] [Fintype α]
    (T S : Submodule F (α → F)) (c : ℕ)
    (hcod : Module.finrank F ((α → F) ⧸ T) ≤ c) :
    Module.finrank F S ≤ Module.finrank F (T ⊓ S : Submodule F (α → F)) + c := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq T S
  have h2 : Module.finrank F (T ⊔ S : Submodule F (α → F)) ≤ Module.finrank F (α → F) :=
    Submodule.finrank_le _
  have h3 := Submodule.finrank_quotient_add_finrank T
  omega

private theorem localContact_codim_le {F α : Type*} [Field F] [Fintype α]
    (m B J : ℕ) (x r : F)
    (M : Submodule F (JetPoly 2 F)) (hM : M ≤ BoxSpace 2 B J F)
    (e : M ≃ₗ[F] (α → F)) :
    Module.finrank F
        ((α → F) ⧸ LinearMap.ker (((localContact 2 m x r).domRestrict M).comp e.symm.toLinearMap)) ≤
      B0 2 m B J := by
  let ev : M →ₗ[F] JetPoly 2 F := (localContact 2 m x r).domRestrict M
  let f : (α → F) →ₗ[F] JetPoly 2 F := ev.comp e.symm.toLinearMap
  have hq : Module.finrank F ((α → F) ⧸ LinearMap.ker f) = Module.finrank F (LinearMap.range f) :=
    f.quotKerEquivRange.finrank_eq
  have hrg : LinearMap.range f = LinearMap.range ev := by
    ext y
    simp only [LinearMap.mem_range, f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨e.symm v, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨e u, by simp⟩
  rw [hq, hrg]
  exact localContact_finrank_le_B0 2 m B J x r M hM

private theorem exists_nonzero_contact_kernel {F ι : Type*} [Field F] [Fintype ι]
    (m B J W N : ℕ) (node : ι → F) (w : ι → F)
    (hNB : N * B ≤ W)
    (hsurp : Fintype.card ι * B0 2 m B J + N * sumDegD 2 B J <
      W * sumSlotsD 2 B J + sumIdxD 2 B J) :
    ∃ P : JetPoly 2 F, P ≠ 0 ∧ P ∈ AmbSpace F B J W N ∧
      ∀ i : ι, localContact 2 m (node i) (w i) P = 0 := by
  classical
  let e : AmbSpace F B J W N ≃ₗ[F] (ambIdx B J W N → F) := ambSpaceEquiv F hNB
  let T (i : ι) : Submodule F (ambIdx B J W N → F) :=
    LinearMap.ker (((localContact 2 m (node i) (w i)).domRestrict (AmbSpace F B J W N)).comp
      e.symm.toLinearMap)
  have hcod (i : ι) : Module.finrank F ((ambIdx B J W N → F) ⧸ T i) ≤ B0 2 m B J :=
    localContact_codim_le m B J (node i) (w i) (AmbSpace F B J W N) (ambSpace_le_box F B J W N) e
  let Kset (s : Finset ι) : Submodule F (ambIdx B J W N → F) := ⨅ i ∈ s, T i
  have hbound : ∀ s : Finset ι,
      (ambIdx B J W N).card ≤ Module.finrank F (Kset s) + s.card * B0 2 m B J := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have htop : Kset ∅ = ⊤ := by simp [Kset]
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_coe, Finset.card_empty, zero_mul,
        add_zero]
    | insert i t hi ih =>
      have hins : Kset (insert i t) = T i ⊓ Kset t := by
        ext x
        simp [Kset]
      rw [hins, Finset.card_insert_of_notMem hi]
      have hs := finrank_inf_codim_step (T i) (Kset t) (B0 2 m B J) (hcod i)
      have hmul : (t.card + 1) * B0 2 m B J = t.card * B0 2 m B J + B0 2 m B J := by
        rw [Nat.add_mul, one_mul]
      omega
  have huniv := hbound Finset.univ
  rw [Finset.card_univ] at huniv
  have hcard_amb := card_ambIdx (J := J) hNB
  have hker_pos : 0 < Module.finrank F (Kset Finset.univ) := by omega
  have hnt : Nontrivial (Kset Finset.univ) :=
    Module.nontrivial_of_finrank_pos (R := F) hker_pos
  obtain ⟨⟨v, hvker⟩, hvne⟩ := exists_ne (0 : Kset Finset.univ)
  refine ⟨(e.symm v).1, fun h0 => hvne (Subtype.ext (e.symm.injective
    (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero e.symm)).symm)))),
    (e.symm v).2, fun i => ?_⟩
  simp only [Kset, Submodule.mem_iInf] at hvker
  exact LinearMap.mem_ker.mp (hvker i (Finset.mem_univ i))

private theorem lt_of_eqs {a b c d e f w a' b' c' d' e' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e')
    (h : a' * b' + f * c' < w * d' + e') :
    a * b + f * c < w * d + e := by
  subst ha hb hc hd he; exact h

/-- **Zero-Receipt `69.74`-Bit Order-2 Scalar Interpolation (`small_equation`):**
For EVERY received word `w : i4.Node → i4.K`, there exists a nonzero differential equation
`Q ∈ small6974` (`B ≤ 101, J ≤ 30, C ≤ 15`) vanishing on EVERY `f ∈ i4.close 179691 w`,
proved with ZERO hex receipts via `SymbolicEulerRank.localContact_finrank_le_B0`. -/
theorem small_equation (w : Node → K) :
    ∃ Q : P5_8.Equation, i4.ato small6974 Q ∧
      ∀ f ∈ i4.close A w, differentialSpecialization Q f = 0 := by
  have hsurp : Fintype.card Node * B0 2 mSmall BSmall JSmall + i4.N * sumDegD 2 BSmall JSmall <
      mSmall * A * sumSlotsD 2 BSmall JSmall + sumIdxD 2 BSmall JSmall :=
    lt_of_eqs ProximityPrize.Benchmark.IRSProfile.card_index B0_2_74_101_30
      moments_101_30.2.1 moments_101_30.1 moments_101_30.2.2 (by decide)
  obtain ⟨P, hP0, hPmem, hPker⟩ :=
    exists_nonzero_contact_kernel (F := K) (ι := Node)
      mSmall BSmall JSmall (mSmall * A) i4.N (fun i => i4.node i) w (by decide) hsurp
  have hsupp_of {u : JetVariable 2 →₀ ℕ} (hu : u ∈ (toDiffPoly P).support) :
      u.some ∈ P.support := by
    have hnz : jetCoeff P u.some (u none) ≠ 0 := by
      rw [← coeff_toDiffPoly]; exact MvPolynomial.mem_support_iff.mp hu
    exact MvPolynomial.mem_support_iff.mpr fun h0 =>
      hnz (by unfold jetCoeff; rw [h0, Polynomial.coeff_zero])
  refine ⟨toDiffPoly P, ?_, ?_⟩
  · refine ⟨fun h0 => hP0 (toDiffPoly_injective (h0.trans (map_zero _).symm)), ?_, ?_, ?_⟩
    · rw [jetTotalDegree_le_iff]
      intro u hu
      have hB : grade u.some ≤ BSmall := (ambSpace_le_box K BSmall JSmall (mSmall * A) i4.N hPmem _ (hsupp_of hu)).1
      rw [totalJetDegree_eq_degree_some, Finsupp.degree_eq_sum]
      exact hB
    · unfold MvPolynomial.weightedTotalDegree
      refine Finset.sup_le fun u hu => ?_
      have hJ : jetIdx u.some ≤ JSmall := (ambSpace_le_box K BSmall JSmall (mSmall * A) i4.N hPmem _ (hsupp_of hu)).2
      have hwt : u.weight i4.indexWeight = jetIdx u.some := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
          Fintype.sum_option]
        simp only [i4.indexWeight, Option.elim_none, Option.elim_some, smul_eq_mul]
        rw [Nat.mul_zero, zero_add]
        unfold jetIdx
        apply Finset.sum_congr rfl; intro j _
        rw [mul_comm]
        rfl
      rw [hwt]
      exact hJ
    · apply MvPolynomial.degreeOf_le_iff.mpr
      intro u hu
      have hJ : jetIdx u.some ≤ 30 := (ambSpace_le_box K BSmall JSmall (mSmall * A) i4.N hPmem _ (hsupp_of hu)).2
      have h2 : 2 * u (some (Fin.last 2)) ≤ jetIdx u.some := by
        unfold jetIdx
        have hle := Finset.single_le_sum (f := fun j : Fin 3 => j.val * u.some j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last 2))
        simpa using hle
      change u (some (Fin.last 2)) ≤ 15
      omega
  · intro f hf
    rw [differentialSpecialization_toDiffPoly]
    have hdeg_f : f.natDegree ≤ i4.N := by
      by_cases hf0 : f = 0
      · simp [hf0]
      · exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf.1)
    have hdeg_eval : (evalJet P f).natDegree < mSmall * A ∨ evalJet P f = 0 := by
      apply evalJet_natDegree_lt (W := mSmall * A) (N := i4.N) _ hdeg_f (by decide)
      intro e _ a ha
      by_contra hge
      exact (Polynomial.mem_support_iff.mp ha) (hPmem e a (fun h => hge h.2.2))
    rcases hdeg_eval with hlt | hzero
    · by_contra hne
      let hits := ReedSolomon.polynomialAgreementSet i4.node w f
      have hprod_dvd : (∏ i ∈ hits, (Polynomial.X - Polynomial.C (i4.node i)) ^ mSmall) ∣
          evalJet P f := by
        apply Finset.prod_dvd_of_coprime
        · intro i _ j _ hij
          have hne_node : i4.node i ≠ i4.node j := fun h => hij (i4.node.injective h)
          exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_node))).pow
        · intro i hi
          have hloc_i : localContact 2 mSmall (i4.node i) (w i) P = 0 := hPker i
          have hval_i : f.eval (i4.node i) = w i := (Finset.mem_filter.mp hi).2
          apply evalJet_contact _ hval_i
          intro e a ha
          have h0 := congrArg (fun R => jetCoeff R e a) hloc_i
          rw [jetCoeff_zero, localContact_apply, originContact_apply, jetCoeff_truncContact,
            ite_eq_left ha] at h0
          exact h0
      have hprod_deg :
          (∏ i ∈ hits, (Polynomial.X - Polynomial.C (i4.node i)) ^ mSmall).natDegree =
            hits.card * mSmall := by
        have hmonic (i : Node) : ((Polynomial.X - Polynomial.C (i4.node i)) ^ mSmall).Monic :=
          (Polynomial.monic_X_sub_C (i4.node i)).pow mSmall
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hmonic i)]
        have hdeg1 (i : Node) :
            ((Polynomial.X - Polynomial.C (i4.node i)) ^ mSmall).natDegree = mSmall := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        simp_rw [hdeg1, Finset.sum_const, smul_eq_mul]
      have hle_deg := Polynomial.natDegree_le_of_dvd hprod_dvd hne
      rw [hprod_deg] at hle_deg
      have hcard : A ≤ hits.card := hf.2
      have hmul : mSmall * A ≤ hits.card * mSmall := by
        rw [Nat.mul_comm mSmall A]
        exact Nat.mul_le_mul_right mSmall hcard
      omega
    · exact hzero

end
end Koala6974.ScalarSource
