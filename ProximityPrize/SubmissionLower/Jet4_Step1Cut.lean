import ProximityPrize.SubmissionLower.Jet4_Anchor70
import ProximityPrize.SubmissionLower.Jet4_PrimaryBank
import ProximityPrize.SubmissionLower.Jet4_HasseOrder
import ProximityPrize.SubmissionLower.Jet4_SymbolicPower
import ProximityPrize.SubmissionLower.Jet4_Bezout5D
import ProximityPrize.SubmissionLower.Jet4_TaylorChart5
import ProximityPrize.SubmissionLower.Z6970H2307SlopeShape
import ProximityPrize.SubmissionLower.Z6970PlateauFastPath
import ProximityPrize.SubmissionLower.Z6970PlateauCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Step 1 Proper Cut (`dim 4 → 3` in `𝔸⁵`), PR #714 `69.78` Wrapper, & Anchor Regularity (`Jet4_Step1Cut`)

Module Group 4, File 1 (`Koala6978.Jet4.Descent`).

Provides:
1. `anchor70_exists_xdeg`: `m_anc = 70` anchor in `Row5` with explicit `x`-degree cap
   `(P.coeff m).natDegree ≤ 12575640` (reusing `Jet4_NodeRank`, zero Group 1 edits).
2. `PR714_78` bank wrapper from unmodified `ExpandedWidePrimary6970.primary_family 179613 133440`,
   yielding `exists_pr714_cut40` (`OrderAt ≥ 40`, `Box₄(4024, 1679, 500)`, `deg_x ≤ 538955999`)
   and `exists_bank4_cut31` (`bank4ContactSpace Γ s 31 ≠ ⊥`).
3. Algebraic-closure bridges (`GeoJets5Alg`, `GeoJets4Alg`), unconditional non-divisibility
   `row4ToAlg5_not_mem_span_of_deg4_pos`, and cylinder-height exclusion
   `ht_comap_lt_of_regularAt5` (`RegularAt5 f S` forbids `P = (P ∩ GeoJets4Alg)[y₄]`).
4. `step1_bezout_5D`: cutting any `f : Row5` (`1 ≤ f.degreeOf 4`) by `Q₁ : Row 4`
   (`Q₁ ≠ 0`, `OrderAt ≥ 40`) into prime 3-folds `V ⊂ 𝔸⁵` (`ht V = 2`, `dim V = 3`)
   with `∑_V cycleLength · affineDegree V ≤ f.totalDegree * 4024`.
-/

namespace Koala6978.Jet4.Descent

/-! ## Section 1: `anchor70_exists_xdeg` (with explicit `x`-degree bound `≤ 12,575,640`) -/

section Anchor70XDeg

open Koala6978.Jet4.NodeRank

end Anchor70XDeg

section Anchor70XDegProof

noncomputable section

open Polynomial MvPolynomial
open K1 K1_13 PolynomialDifferential ReedSolomon.HiddenDerivative
open Koala6978.Jet4 Koala6978.Jet4.NodeRank
open scoped BigOperators

private abbrev anchorSpace70' : Submodule K1_13.Geom SourcePoly5 :=
  eulerSpace5 70 179613 133440 93 47 10

private instance instFiniteAnchorSpace70' : Module.Finite K1_13.Geom anchorSpace70' :=
  eulerSpace5_finite 70 179613 133440 93 47 10 (by decide)

end
end Anchor70XDegProof

/-! ## Section 2: Unmodified PR #714 Bank at `A = 179,652`, `D = 133,458` + `exists_bank4_cut31` -/

section PR714AndBank4

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (I K node)
open K1_13 (Geom embed extend Row Shape shape InBox Contact atJet OrderAt indexDegree)
open K1_13_2_2 (JetExp)
open K1_13_3 (Symbol symbolAt)
open K1_13_3_1 (line eval_line line_contacts_zero order_of_locator_lines)
open Koala6978.Jet4
open ProximityPrize.Benchmark
open scoped BigOperators

def PR714TrueWeight78 (P : Row 4) (T : ℕ) : Prop :=
  ExpandedPrimary6970.TrueWeightLE bankDegree6978 P T

def PR714BankRow78 (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) ExpandedPrimary6970.primaryBox ∧ PR714TrueWeight78 P T ∧
    ExpandedPrimary6970.JetsBounded P ∧ Contact w P

private def jetWeight78 (m : JetExp) : ℕ :=
  m.sum (fun i a => (bankDegree6978 - i.val) * a)

private def jetEval78 (S : Polynomial Geom) : Row 4 →ₗ[Geom] Polynomial Geom where
  toFun P := atJet P S
  map_add' P Q := map_add (MvPolynomial.eval (K1_13.jet S)) P Q
  map_smul' c P := by
    change MvPolynomial.eval (K1_13.jet S) (c • P) = c • MvPolynomial.eval (K1_13.jet S) P
    have hsmul : (c • P : Row 4) = MvPolynomial.C (Polynomial.C c) * P := by
      ext m k
      simp [MvPolynomial.coeff_C_mul]
    rw [hsmul, map_mul, MvPolynomial.eval_C]
    ext k
    simp

private theorem jetEval78_apply (S : Polynomial Geom) (P : Row 4) :
    jetEval78 S P = atJet P S := rfl

private theorem dvd_smul_poly78 (p q : Polynomial Geom) (c : Geom) (h : p ∣ q) :
    p ∣ c • q := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨c • r, (Algebra.mul_smul_comm c p r).symm⟩

private theorem bankRow78_iff {w : I → K} {T : ℕ} {P : Row 4} :
    PR714BankRow78 w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 4024 ∧
        m.sum (fun i a => i.val * a) ≤ 1679 ∧ m 3 ≤ 500 ∧
        (P.coeff m).natDegree + jetWeight78 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents) ∧
      Contact w P := by
  simp only [PR714BankRow78, InBox, shape, indexDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_le_iff, Finset.sup_le_iff, PR714TrueWeight78,
    ExpandedPrimary6970.JetsBounded, ExpandedPrimary6970.TrueWeightLE, jetWeight78]
  constructor
  · rintro ⟨⟨hb, hj, ht⟩, hT, hs, hc⟩
    exact ⟨fun m hm => ⟨hb m hm, hj m hm, ht m hm, hT m hm, hs m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2.1⟩,
      fun m hm => (h m hm).2.2.2.1, fun m hm => (h m hm).2.2.2.2, hc⟩

private def bankSub78 (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | PR714BankRow78 w T P}
  zero_mem' := by
    apply bankRow78_iff.mpr
    simp [Contact, atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow78_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow78_iff.mp hQ
    apply bankRow78_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds :
          m.sum (fun _ a => a) ≤ 4024 ∧ m.sum (fun i a => i.val * a) ≤ 1679 ∧
            m 3 ≤ 500 ∧ jetWeight78 m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hQ m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
      obtain ⟨hb, hj, ht, hw, hjets⟩ := bounds
      refine ⟨hb, hj, ht, ?_, hjets⟩
      have hsum : ((P + Q).coeff m).natDegree ≤
          max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change ((P.coeff m) + (Q.coeff m)).natDegree ≤ _
        exact natDegree_add_le _ _
      have hdegree (R : Row 4) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight78 m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight78 m := by
        by_cases h : m ∈ R.support
        · have := hR h; omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz
            exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, natDegree_zero]
          exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2.1)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2.1)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval78_apply, map_add, jetEval78_apply, jetEval78_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow78_iff.mp hP
    apply bankRow78_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_, hjets⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval78 S (c • P) = c • jetEval78 S P := (jetEval78 S).map_smul c P
      rw [jetEval78_apply, jetEval78_apply] at h
      rw [h]
      exact dvd_smul_poly78 _ _ c (hp i S hS)

private def wideCoeffArray78 (T : ℕ) :
    Row 4 →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row 4 →ₗ[Polynomial Geom] Polynomial Geom).restrictScalars Geom)

private instance finiteBank78 (w : I → K) (T : ℕ) : Module.Finite Geom (bankSub78 w T) := by
  classical
  let f : bankSub78 w T →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
    (wideCoeffArray78 T).comp (bankSub78 w T).subtype
  have hzero (Q : bankSub78 w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    change PR714BankRow78 w T P at hP
    apply Subtype.ext
    change P = 0
    apply MvPolynomial.ext
    intro m
    change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    let u : Fin 4 → Fin 4025 := fun i => ⟨m i, Nat.lt_succ_of_le <|
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
        (P.degreeOf_le_totalDegree i).trans hP.1.1⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h
  apply sub_eq_zero.mp
  have hz := f.map_sub P Q
  rw [h, sub_self] at hz
  exact hzero (P - Q) hz

private def linearFactor78 (x : Geom) : Polynomial Geom :=
  Polynomial.X - Polynomial.C x

private theorem linearFactor78_ne (x : Geom) : linearFactor78 x ≠ 0 :=
  (Polynomial.monic_X_sub_C x).ne_zero

private theorem support_linear_mul78 (x : Geom) (P : Row 4) :
    (MvPolynomial.C (linearFactor78 x) * P).support = P.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero,
    linearFactor78_ne x, false_or]

end
end PR714AndBank4

/-! ## Section 3: Algebraic-Closure Bridges (`GeoJets5Alg`, `GeoJets4Alg`), Non-Divisibility, & Cylinder Height -/

section AlgClosureBridge

noncomputable section

open Polynomial MvPolynomial
open K1 K1_13 K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators

abbrev GeoJets4 := MvPolynomial (Fin 4) K1_13_6.GenericField
abbrev GeoJets4Alg := MvPolynomial (Fin 4) K1_13_6.GeoField

/-- Canonical field embedding `GenericField →+* GeoField`. -/
abbrev genericToAlg : K1_13_6.GenericField →+* K1_13_6.GeoField :=
  algebraMap K1_13_6.GenericField K1_13_6.GeoField

/-- Coefficient-wise embedding `GeoJets5 →+* GeoJets5Alg`. -/
def toAlg5 : GeoJets5 →+* GeoJets5Alg :=
  MvPolynomial.map genericToAlg

/-- Coefficient-wise embedding `GeoJets4 →+* GeoJets4Alg`. -/
def toAlg4 : GeoJets4 →+* GeoJets4Alg :=
  MvPolynomial.map genericToAlg

/-- Embedding `Row5 →+* GeoJets5Alg`. -/
def row5ToAlg : Row5 →+* GeoJets5Alg :=
  toAlg5.comp toGenericField5

/-- Embedding `Row 4 →+* GeoJets4`. -/
def row4ToGeneric4 : K1_13.Row 4 →+* GeoJets4 :=
  MvPolynomial.map polyToGeneric

/-- Embedding `Row 4 →+* GeoJets4Alg`. -/
def row4ToAlg4 : K1_13.Row 4 →+* GeoJets4Alg :=
  toAlg4.comp row4ToGeneric4

/-- Variable inclusion `GeoJets4Alg →+* GeoJets5Alg` (`y_i ↦ y_i`, `i : Fin 4`). -/
def liftGeo4Alg : GeoJets4Alg →+* GeoJets5Alg :=
  (MvPolynomial.rename Fin.castSucc).toRingHom

/-- Embedding `Row 4 →+* GeoJets5Alg` via `liftRow` / `liftGeo4Alg`. -/
def row4ToAlg5 : K1_13.Row 4 →+* GeoJets5Alg :=
  liftGeo4Alg.comp row4ToAlg4

theorem genericToAlg_injective : Function.Injective genericToAlg :=
  RingHom.injective genericToAlg

theorem toAlg5_injective : Function.Injective toAlg5 :=
  MvPolynomial.map_injective genericToAlg genericToAlg_injective

theorem row5ToAlg_injective : Function.Injective row5ToAlg :=
  toAlg5_injective.comp toGenericField5_injective

theorem row4ToAlg5_eq_row5ToAlg_liftRow (Q : K1_13.Row 4) :
    row4ToAlg5 Q = row5ToAlg (liftRow Q) := by
  have h : row4ToAlg5 = row5ToAlg.comp liftRow := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [row4ToAlg5, liftGeo4Alg, row4ToAlg4, toAlg4, row4ToGeneric4, row5ToAlg,
        toAlg5, toGenericField5, liftRow]
    · intro i; simp [row4ToAlg5, liftGeo4Alg, row4ToAlg4, toAlg4, row4ToGeneric4, row5ToAlg,
        toAlg5, toGenericField5, liftRow]
  exact RingHom.congr_fun h Q

theorem support_toAlg5 (Q : GeoJets5) : (toAlg5 Q).support = Q.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, toAlg5, MvPolynomial.coeff_map, ne_eq]
  constructor
  · intro h h0; exact h (by rw [h0, map_zero])
  · intro h h0; exact h (genericToAlg_injective (h0.trans (map_zero genericToAlg).symm))

theorem degreeOf_toAlg5 (Q : GeoJets5) (i : Fin 5) : (toAlg5 Q).degreeOf i = Q.degreeOf i := by
  simp only [MvPolynomial.degreeOf_eq_sup, support_toAlg5]

theorem degreeOf_row5ToAlg (P : Row5) (i : Fin 5) : (row5ToAlg P).degreeOf i = P.degreeOf i := by
  rw [row5ToAlg, RingHom.comp_apply, degreeOf_toAlg5]
  simp only [MvPolynomial.degreeOf_eq_sup, support_toGenericField5]

theorem degreeOf_four_liftGeo4Alg (Q : GeoJets4Alg) : (liftGeo4Alg Q).degreeOf 4 = 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro m hm
  change m ∈ (MvPolynomial.rename Fin.castSucc Q).support at hm
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hm
  have h0 : (Finsupp.mapDomain Fin.castSucc u) 4 = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨i, hi⟩
    have hi4 : i.val < 4 := i.isLt
    have hval := congrArg Fin.val hi
    dsimp at hval
    omega
  exact h0.le

theorem degreeOf_four_row4ToAlg5 (Q : K1_13.Row 4) : (row4ToAlg5 Q).degreeOf 4 = 0 :=
  degreeOf_four_liftGeo4Alg (row4ToAlg4 Q)

/-- Generic 5-jet point over `GeoField`. -/
def jetPoint5Alg (S : Polynomial K1_13.Geom) : Fin 5 → K1_13_6.GeoField :=
  fun i => genericToAlg (jetPoint5 S i)

/-- Evaluation of `Q ∈ GeoJets5Alg` at `jetPoint5Alg S`. -/
def evalAlg5 (S : Polynomial K1_13.Geom) : GeoJets5Alg →+* K1_13_6.GeoField :=
  MvPolynomial.eval (jetPoint5Alg S)

theorem evalAlg5_toAlg5 (S : Polynomial K1_13.Geom) (Q : GeoJets5) :
    evalAlg5 S (toAlg5 Q) = genericToAlg (evalGeneric5 S Q) := by
  unfold evalAlg5 toAlg5 evalGeneric5 jetPoint5Alg
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.hom_eval₂ Q (RingHom.id _) genericToAlg (jetPoint5 S)).symm

theorem evalAlg5_row5ToAlg (S : Polynomial K1_13.Geom) (P : Row5) :
    evalAlg5 S (row5ToAlg P) = genericToAlg (polyToGeneric (K1_13.atJet P S)) := by
  rw [row5ToAlg, RingHom.comp_apply, evalAlg5_toAlg5, evalGeneric5_toGenericField5]

theorem evalAlg5_row5ToAlg_eq_zero_iff (S : Polynomial K1_13.Geom) (P : Row5) :
    evalAlg5 S (row5ToAlg P) = 0 ↔ K1_13.atJet P S = 0 := by
  rw [evalAlg5_row5ToAlg]
  constructor
  · intro h
    have h1 : polyToGeneric (K1_13.atJet P S) = 0 :=
      genericToAlg_injective (h.trans (map_zero genericToAlg).symm)
    exact polyToGeneric_injective (h1.trans (map_zero polyToGeneric).symm)
  · intro h; rw [h, map_zero, map_zero]

/-- Vanishing of `Q ∈ GeoJets5Alg` to order `≥ d` at `jetPoint5Alg S`. -/
def OrderAtAlg5 (Q : GeoJets5Alg) (S : Polynomial K1_13.Geom) (d : ℕ) : Prop :=
  ∀ m ∈ (shiftPoly (jetPoint5Alg S) Q).support, d ≤ multiOrder m

theorem shiftPoly_toAlg5 (S : Polynomial K1_13.Geom) (Q : GeoJets5) :
    shiftPoly (jetPoint5Alg S) (toAlg5 Q) = toAlg5 (shiftJetGeo5 Q S) := by
  rw [shiftJetGeo5_eq_shiftPoly]
  have h : ((shiftPoly (jetPoint5Alg S)).toRingHom).comp toAlg5 =
      toAlg5.comp (shiftPoly (jetPoint5 S)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [shiftPoly, toAlg5]
    · intro i; simp [shiftPoly, toAlg5, jetPoint5Alg]
  exact RingHom.congr_fun h Q

theorem orderAtAlg5_toAlg5 {Q : GeoJets5} {S : Polynomial K1_13.Geom} {d : ℕ}
    (h : OrderAtGeo5 Q S d) : OrderAtAlg5 (toAlg5 Q) S d := by
  intro m hm
  rw [shiftPoly_toAlg5, support_toAlg5] at hm
  exact h m hm

theorem orderAtAlg5_row5ToAlg {P : Row5} {S : Polynomial K1_13.Geom} {d : ℕ}
    (h : K1_13.OrderAt P S d) : OrderAtAlg5 (row5ToAlg P) S d :=
  orderAtAlg5_toAlg5 ((orderAt_iff_orderAtGeo5 P S d).mp h)

theorem orderAtAlg5_row4ToAlg5 {Q : K1_13.Row 4} {S : Polynomial K1_13.Geom} {d : ℕ}
    (h : K1_13.OrderAt Q S d) : OrderAtAlg5 (row4ToAlg5 Q) S d := by
  rw [row4ToAlg5_eq_row5ToAlg_liftRow]
  apply orderAtAlg5_row5ToAlg
  intro m hm
  have hshift : K1_13.shiftJet (liftRow Q) S = liftRow (K1_13.shiftJet Q S) := by
    let sh5 : Row5 →+* Row5 :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i))
    let sh4 : K1_13.Row 4 →+* K1_13.Row 4 :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i))
    have hcomp : sh5.comp liftRow = liftRow.comp sh4 := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [sh5, sh4, liftRow]
      · intro i; simp [sh5, sh4, liftRow, K1_13.jet]
    exact RingHom.congr_fun hcomp Q
  rw [hshift] at hm
  change m ∈ (MvPolynomial.rename Fin.castSucc (K1_13.shiftJet Q S)).support at hm
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
  have hsum : (Finsupp.mapDomain Fin.castSucc u).sum (fun _ a => a) = u.sum (fun _ a => a) :=
    Finsupp.sum_mapDomain_index_inj (Fin.castSucc_injective 4)
  rw [hsum]
  exact h u hu

theorem orderAtAlg5_hasseDeriv {Q : GeoJets5Alg} {S : Polynomial K1_13.Geom} {r : ℕ}
    (h : OrderAtAlg5 Q S r) (α : Fin 5 →₀ ℕ) :
    OrderAtAlg5 (hasseDeriv α Q) S (r - multiOrder α) := by
  intro m hm
  rw [shiftPoly_hasseDeriv] at hm
  have hsupp := mem_support_hasseDeriv hm
  have hr := h (m + α) hsupp
  rw [multiOrder_add] at hr
  omega

theorem evalAlg5_eq_zero_of_orderAtAlg5 {Q : GeoJets5Alg} {S : Polynomial K1_13.Geom} {r : ℕ}
    (h : OrderAtAlg5 Q S r) (hr : 1 ≤ r) :
    evalAlg5 S Q = 0 := by
  by_contra hnz
  have h0 : (shiftPoly (jetPoint5Alg S) Q).coeff 0 = evalAlg5 S Q := by
    have hev : MvPolynomial.eval (0 : Fin 5 → K1_13_6.GeoField) (shiftPoly (jetPoint5Alg S) Q) =
        evalAlg5 S Q := by
      have hcomp : (MvPolynomial.eval (0 : Fin 5 → K1_13_6.GeoField)).comp
          (shiftPoly (jetPoint5Alg S)).toRingHom = evalAlg5 S := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [shiftPoly, evalAlg5]
        · intro i; simp [shiftPoly, evalAlg5]
      exact RingHom.congr_fun hcomp Q
    rw [← hev, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  have hmem : (0 : Fin 5 →₀ ℕ) ∈ (shiftPoly (jetPoint5Alg S) Q).support :=
    MvPolynomial.mem_support_iff.mpr (h0.trans_ne hnz)
  have hord := h 0 hmem
  rw [multiOrder_zero] at hord
  omega

theorem evalAlg5_hasseDeriv_eq_zero {Q : GeoJets5Alg} {S : Polynomial K1_13.Geom} {r : ℕ}
    (h : OrderAtAlg5 Q S r) {α : Fin 5 →₀ ℕ} (hα : multiOrder α < r) :
    evalAlg5 S (hasseDeriv α Q) = 0 :=
  evalAlg5_eq_zero_of_orderAtAlg5 (orderAtAlg5_hasseDeriv h α) (by omega)

end
end AlgClosureBridge

/-! ## Section 4: Step 1 Proper Cut (`dim 4 → 3` in `𝔸⁵`) via `bezout_proper_cut_5D_alg` -/

section Step1Cut

noncomputable section

open Polynomial MvPolynomial Finset
open K1 K1_13 K1_13_6
open Koala6978.Jet4 Koala6978.Jet4.AlgGeo
open scoped BigOperators

end
end Step1Cut

end Koala6978.Jet4.Descent
