import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-!
# Shared Frozen Definitions for Operation Mog-6978 (`JetVariable 4`, `A = 179,652`, `h ≤ 2,387`)

Defines the common vocabulary shared across Module Groups 1–4:
- Target constants (`agreement6978 = 179613`, `heightCap6978 = 2369`, `bankDegree6978 = 133440`,
  `taylorLength6978 = 133441`, `errors6978 = 82531`, `incidenceGap6978 = 46173`).
- Order-4 jet polynomial rings `Row5 := K1_13.Row 5` and
  `GeoJets5 := MvPolynomial (Fin 5) K1_13_6.GenericField`.
- `Shape5`, `shape5`, `InBox5`, `Box5Support`, `primaryBox5 := ⟨1350, 720, 180⟩`.
- `toGenericField5`, `jetPoint5`, `evalGeneric5`, `shiftJetGeo5`, `OrderAtGeo5`,
  and `bank4ContactSpace`.
- `Messages6978` and its constructor `messages6978_of_family` from `P1.FamilyAt 179613`.
- Characteristic instance `CharP K1_13_6.GenericField K1.p`.
-/

namespace Koala6978.Jet4

noncomputable section

open Polynomial MvPolynomial Finset
open K1 K1_13 K1_13_6
open scoped BigOperators

/-! ### Target `69.78` Constants -/

abbrev bankDegree6978 : ℕ := 133440
/-! ### Order-4 Jet Rings and Generic-Point Evaluation -/

/-- Order-4 jet polynomial ring `Geom[x][y₀, y₁, y₂, y₃, y₄]`. -/
abbrev Row5 := K1_13.Row 5

/-- Order-4 jet polynomial ring over the function field `GenericField = Frac(Geom[x])`. -/
abbrev GeoJets5 := MvPolynomial (Fin 5) K1_13_6.GenericField

/-- Order-4 jet polynomial ring over the algebraically closed field `GeoField`. -/
abbrev GeoJets5Alg := MvPolynomial (Fin 5) K1_13_6.GeoField

/-- Canonical ring map `Geom[x] → GenericField`. -/
abbrev polyToGeneric : Polynomial K1_13.Geom →+* K1_13_6.GenericField :=
  algebraMap (Polynomial K1_13.Geom) K1_13_6.GenericField

/-- Coefficient-wise embedding `Row5 →+* GeoJets5`. -/
def toGenericField5 : Row5 →+* GeoJets5 :=
  MvPolynomial.map polyToGeneric

/-- Generic 5-jet point `(S, S^{[1]}, S^{[2]}, S^{[3]}, S^{[4]}) ∈ 𝔸⁵(GenericField)`. -/
def jetPoint5 (S : Polynomial K1_13.Geom) : Fin 5 → K1_13_6.GenericField :=
  fun i => polyToGeneric (K1_13.jet S i)

/-- Evaluation of `Q ∈ GeoJets5` at `jetPoint5 S`. -/
def evalGeneric5 (S : Polynomial K1_13.Geom) : GeoJets5 →+* K1_13_6.GenericField :=
  MvPolynomial.eval (jetPoint5 S)

theorem polyToGeneric_injective : Function.Injective polyToGeneric :=
  IsFractionRing.injective (Polynomial K1_13.Geom) K1_13_6.GenericField

theorem toGenericField5_injective : Function.Injective toGenericField5 :=
  MvPolynomial.map_injective polyToGeneric polyToGeneric_injective

theorem support_toGenericField5 (P : Row5) : (toGenericField5 P).support = P.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, toGenericField5, MvPolynomial.coeff_map, ne_eq]
  constructor
  · intro h hc
    exact h (by rw [hc, map_zero])
  · intro h hc
    exact h (polyToGeneric_injective (hc.trans (map_zero _).symm))

theorem totalDegree_toGenericField5 (P : Row5) :
    (toGenericField5 P).totalDegree = P.totalDegree := by
  simp only [MvPolynomial.totalDegree, support_toGenericField5]

theorem evalGeneric5_toGenericField5 (P : Row5) (S : Polynomial K1_13.Geom) :
    evalGeneric5 S (toGenericField5 P) = polyToGeneric (K1_13.atJet P S) := by
  unfold evalGeneric5 toGenericField5 K1_13.atJet jetPoint5
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.hom_eval₂ P (RingHom.id _) polyToGeneric (K1_13.jet S)).symm

theorem atJet_eq_zero_iff_evalGeneric5 (P : Row5) (S : Polynomial K1_13.Geom) :
    K1_13.atJet P S = 0 ↔ evalGeneric5 S (toGenericField5 P) = 0 := by
  rw [evalGeneric5_toGenericField5]
  constructor
  · intro h; rw [h, map_zero]
  · intro h; exact polyToGeneric_injective (h.trans (map_zero _).symm)

/-! ### Shapes, Boxes, and Degree-5 Monomial Supports -/

structure Shape5 where
  b : ℕ
  j : ℕ
  t4 : ℕ
  deriving DecidableEq

def Box5Support (B J T4 : ℕ) : Set (Fin 5 →₀ ℕ) :=
  {m | m.sum (fun _ a => a) ≤ B ∧ m.sum (fun i a => i.val * a) ≤ J ∧ m 4 ≤ T4}

def TrueWeightLE5 (D : ℕ) (P : Row5) (T : ℕ) : Prop :=
  ∀ m ∈ P.support, (P.coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ T

/-! ### Generic-Field Shifting, Vanishing Order, and Primary Contact Space -/

/-- Taylor shift of `Q ∈ GeoJets5` centered at `jetPoint5 S`. -/
def shiftJetGeo5 (Q : GeoJets5) (S : Polynomial K1_13.Geom) : GeoJets5 :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (jetPoint5 S i)) Q

/-- Vanishing of `Q ∈ GeoJets5` to order `≥ d` at `jetPoint5 S`. -/
def OrderAtGeo5 (Q : GeoJets5) (S : Polynomial K1_13.Geom) (d : ℕ) : Prop :=
  ∀ m ∈ (shiftJetGeo5 Q S).support, d ≤ m.sum (fun _ a => a)

theorem shiftJetGeo5_toGenericField5 (P : Row5) (S : Polynomial K1_13.Geom) :
    shiftJetGeo5 (toGenericField5 P) S = toGenericField5 (K1_13.shiftJet P S) := by
  unfold shiftJetGeo5 toGenericField5 K1_13.shiftJet jetPoint5
  rw [MvPolynomial.eval₂_map]
  have hmap : MvPolynomial.map polyToGeneric
      (MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (K1_13.jet S i)) P) =
      MvPolynomial.eval₂ (MvPolynomial.C.comp polyToGeneric)
        (fun i => MvPolynomial.X i + MvPolynomial.C (polyToGeneric (K1_13.jet S i))) P := by
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun c => by simp
    · funext i
      simp [MvPolynomial.map_X, MvPolynomial.map_C]
  exact hmap.symm

theorem orderAt_iff_orderAtGeo5 (P : Row5) (S : Polynomial K1_13.Geom) (d : ℕ) :
    K1_13.OrderAt P S d ↔ OrderAtGeo5 (toGenericField5 P) S d := by
  unfold K1_13.OrderAt OrderAtGeo5
  rw [shiftJetGeo5_toGenericField5, support_toGenericField5]

/-! ### Messages Structure for `A = 179,652`, `M.overhead ≤ 2,387` -/

structure Messages6978 (w : K1.I → K1.K) (Γ : Finset K1.K) (s : K1.K → Polynomial K1.K) : Prop where
  distinct : Set.InjOn s (Γ : Set K1.K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ 133440
  hits : ∀ γ ∈ Γ, ∃ T : Finset K1.I, 179613 ≤ T.card ∧
    ∀ i ∈ T, (s γ).eval (K1.node i) = w i

theorem Messages6978.mono {w Γ s} (h : Messages6978 w Γ s) {C : Finset K1.K} (sub : C ⊆ Γ) :
    Messages6978 w C s :=
  ⟨h.distinct.mono sub, fun γ hγ => h.degree γ (sub hγ), fun γ hγ => h.hits γ (sub hγ)⟩

/-! ### Characteristic `K1.p` Instances for Algebraic Geometry (Group 2) -/

instance instCharPGeom : CharP K1_13.Geom K1.p :=
  charP_of_injective_algebraMap (algebraMap K1.K K1_13.Geom).injective K1.p

instance instCharPGenericField : CharP K1_13_6.GenericField K1.p :=
  charP_of_injective_ringHom (f := polyToGeneric.comp Polynomial.C)
    (polyToGeneric_injective.comp Polynomial.C_injective) K1.p

instance instCharPGeoField : CharP K1_13_6.GeoField K1.p :=
  charP_of_injective_algebraMap (algebraMap K1_13_6.GenericField K1_13_6.GeoField).injective K1.p

end

end Koala6978.Jet4
