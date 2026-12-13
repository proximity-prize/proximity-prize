import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-!
# Shared Frozen Definitions for Operation Mog-6978 (`JetVariable 4`, `A = 179,643`, `h ≤ 2,344`)

Defines the common vocabulary shared across Module Groups 1–4:
- Target constants (`agreement6978 = 179643`, `heightCap6978 = 2344`, `bankDegree6978 = 133415`,
  `taylorLength6978 = 133459`, `errors6978 = 82501`, `incidenceGap6978 = 46228`).
- Order-4 jet polynomial rings `Row5 := K1_13.Row 5` and
  `GeoJets5 := MvPolynomial (Fin 5) K1_13_6.GenericField`.
- `Shape5`, `shape5`, `InBox5`, `Box5Support`, `primaryBox5 := ⟨1350, 720, 180⟩`.
- `toGenericField5`, `jetPoint5`, `evalGeneric5`, `shiftJetGeo5`, `OrderAtGeo5`,
  and `bank4ContactSpace`.
- `Messages6978` and its constructor `messages6978_of_family` from `P1.FamilyAt 179643`.
- Characteristic instance `CharP K1_13_6.GenericField K1.p`.
-/

namespace Koala6978.Jet4

noncomputable section

open Polynomial MvPolynomial Finset
open K1 K1_13 K1_13_6
open scoped BigOperators

/-! ### Target `69.79` Constants -/

abbrev agreement6978 : ℕ := 179643
abbrev blockLength6978 : ℕ := 262144
abbrev codeDim6978 : ℕ := 131072
abbrev heightCap6978 : ℕ := 2344
abbrev bankDegree6978 : ℕ := 133415
abbrev taylorLength6978 : ℕ := 133459
abbrev errors6978 : ℕ := 82501
abbrev incidenceGap6978 : ℕ := 46228
abbrev countBudget6978 : ℕ := 277990000000000000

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

theorem toGenericField5_eq_zero_iff (P : Row5) : toGenericField5 P = 0 ↔ P = 0 := by
  constructor
  · intro h
    exact toGenericField5_injective (h.trans (map_zero _).symm)
  · rintro rfl
    exact map_zero _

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

def shape5 (P : Row5) : Shape5 :=
  ⟨P.totalDegree, K1_13.indexDegree P, P.degreeOf 4⟩

def InBox5 (x y : Shape5) : Prop :=
  x.b ≤ y.b ∧ x.j ≤ y.j ∧ x.t4 ≤ y.t4

def Box5Support (B J T4 : ℕ) : Set (Fin 5 →₀ ℕ) :=
  {m | m.sum (fun _ a => a) ≤ B ∧ m.sum (fun i a => i.val * a) ≤ J ∧ m 4 ≤ T4}

def primaryBox5 : Shape5 := ⟨1350, 720, 180⟩

def anchorBox5 : Shape5 := ⟨93, 47, 10⟩

def TrueWeightLE5 (D : ℕ) (P : Row5) (T : ℕ) : Prop :=
  ∀ m ∈ P.support, (P.coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ T

/-! ### Generic-Field Shifting, Vanishing Order, and Primary Contact Space -/

/-- Taylor shift of `Q ∈ GeoJets5` centered at `jetPoint5 S`. -/
def shiftJetGeo5 (Q : GeoJets5) (S : Polynomial K1_13.Geom) : GeoJets5 :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (jetPoint5 S i)) Q

/-- `shiftJetGeo5` as a `GenericField`-linear endomorphism of `GeoJets5`. -/
def shiftJetGeo5Linear (S : Polynomial K1_13.Geom) : GeoJets5 →ₗ[K1_13_6.GenericField] GeoJets5 :=
  (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (jetPoint5 S i))).toLinearMap

theorem shiftJetGeo5Linear_apply (S : Polynomial K1_13.Geom) (Q : GeoJets5) :
    shiftJetGeo5Linear S Q = shiftJetGeo5 Q S := by
  rfl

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

theorem orderAtGeo5_zero (S : Polynomial K1_13.Geom) (d : ℕ) : OrderAtGeo5 0 S d := by
  intro m hm
  simp [shiftJetGeo5] at hm

theorem orderAtGeo5_add {Q₁ Q₂ : GeoJets5} {S : Polynomial K1_13.Geom} {d : ℕ}
    (h₁ : OrderAtGeo5 Q₁ S d) (h₂ : OrderAtGeo5 Q₂ S d) : OrderAtGeo5 (Q₁ + Q₂) S d := by
  intro m hm
  have hlin : shiftJetGeo5 (Q₁ + Q₂) S = shiftJetGeo5 Q₁ S + shiftJetGeo5 Q₂ S := by
    rw [← shiftJetGeo5Linear_apply, map_add, shiftJetGeo5Linear_apply, shiftJetGeo5Linear_apply]
  rw [hlin] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact h₁ m h
  · exact h₂ m h

theorem orderAtGeo5_smul (c : K1_13_6.GenericField) {Q : GeoJets5}
    {S : Polynomial K1_13.Geom} {d : ℕ} (h : OrderAtGeo5 Q S d) :
    OrderAtGeo5 (c • Q) S d := by
  intro m hm
  have hlin : shiftJetGeo5 (c • Q) S = c • shiftJetGeo5 Q S := by
    rw [← shiftJetGeo5Linear_apply, map_smul, shiftJetGeo5Linear_apply]
  rw [hlin] at hm
  exact h m (MvPolynomial.support_smul hm)

theorem orderAtGeo5_mono {Q : GeoJets5} {S : Polynomial K1_13.Geom} {d₁ d₂ : ℕ}
    (hle : d₁ ≤ d₂) (h : OrderAtGeo5 Q S d₂) : OrderAtGeo5 Q S d₁ :=
  fun m hm => hle.trans (h m hm)

/-- Submodule of `GeoJets5` vanishing to order `≥ l` at `jetPoint5 S`. -/
def orderAtGeo5Submodule (S : Polynomial K1_13.Geom) (l : ℕ) :
    Submodule K1_13_6.GenericField GeoJets5 where
  carrier := {Q | OrderAtGeo5 Q S l}
  add_mem' h₁ h₂ := orderAtGeo5_add h₁ h₂
  zero_mem' := orderAtGeo5_zero S l
  smul_mem' c _ h := orderAtGeo5_smul c h

/-- Ambient polynomial subspace `Box₅(1350, 720, 180)` inside `GeoJets5`. -/
def bank4AmbientSpace : Submodule K1_13_6.GenericField GeoJets5 :=
  MvPolynomial.restrictSupport K1_13_6.GenericField (Box5Support 1350 720 180)

/-- `m_p = 1000` (`B_p = 1350, J_p = 720, T₄ = 180`) primary bank contact space at order `l`:
all polynomials in `Box₅(1350, 720, 180)` vanishing to order `≥ l` at `jetPoint5 (extend (s γ))`
for every `γ ∈ Γ`. -/
def bank4ContactSpace (Γ : Finset K1.K) (s : K1.K → Polynomial K1.K) (l : ℕ) :
    Submodule K1_13_6.GenericField GeoJets5 :=
  bank4AmbientSpace ⊓ ⨅ γ ∈ Γ, orderAtGeo5Submodule (K1_13.extend (s γ)) l

theorem mem_bank4ContactSpace_iff {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K} {l : ℕ}
    {Q : GeoJets5} :
    Q ∈ bank4ContactSpace Γ s l ↔
      (∀ m ∈ Q.support, m ∈ Box5Support 1350 720 180) ∧
        ∀ γ ∈ Γ, OrderAtGeo5 Q (K1_13.extend (s γ)) l := by
  simp only [bank4ContactSpace, bank4AmbientSpace, Submodule.mem_inf,
    MvPolynomial.mem_restrictSupport_iff, Submodule.mem_iInf, orderAtGeo5Submodule,
    Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  rfl

theorem bank4ContactSpace_support {Γ s l} {Q : GeoJets5} (hQ : Q ∈ bank4ContactSpace Γ s l) :
    Q.totalDegree ≤ 1350 := by
  have hsup := (mem_bank4ContactSpace_iff.mp hQ).1
  rw [MvPolynomial.totalDegree]
  exact Finset.sup_le fun m hm => (hsup m hm).1

theorem bank4ContactSpace_order {Γ s l} {Q : GeoJets5} (hQ : Q ∈ bank4ContactSpace Γ s l)
    {γ : K1.K} (hγ : γ ∈ Γ) :
    OrderAtGeo5 Q (K1_13.extend (s γ)) l :=
  (mem_bank4ContactSpace_iff.mp hQ).2 γ hγ

theorem bank4ContactSpace_antitone (Γ : Finset K1.K) (s : K1.K → Polynomial K1.K) {l₁ l₂ : ℕ}
    (hle : l₁ ≤ l₂) :
    bank4ContactSpace Γ s l₂ ≤ bank4ContactSpace Γ s l₁ := by
  intro Q hQ
  rw [mem_bank4ContactSpace_iff] at hQ ⊢
  exact ⟨hQ.1, fun γ hγ => orderAtGeo5_mono hle (hQ.2 γ hγ)⟩

/-! ### Messages Structure for `A = 179,643`, `M.overhead ≤ 2,344` -/

structure Messages6978 (w : K1.I → K1.K) (Γ : Finset K1.K) (s : K1.K → Polynomial K1.K) : Prop where
  distinct : Set.InjOn s (Γ : Set K1.K)
  degree79 : ∀ γ ∈ Γ, (s γ).natDegree ≤ 133415
  hits : ∀ γ ∈ Γ, ∃ T : Finset K1.I, 179643 ≤ T.card ∧
    ∀ i ∈ T, (s γ).eval (K1.node i) = w i

/-- The original Taylor estimates also apply to the narrower degree window. -/
theorem Messages6978.degree {w Γ s} (h : Messages6978 w Γ s) (γ : K1.K) (hγ : γ ∈ Γ) :
    (s γ).natDegree ≤ 133458 :=
  (h.degree79 γ hγ).trans (by decide)

/-- Retain the original incidence budget throughout the geometric argument. -/
theorem incidence79_to_78 {l d : ℕ} (h : 46228 * l ≤ 82501 * d + 46228) :
    46194 * l ≤ 82492 * d + 46194 := by
  omega

theorem Messages6978.mono {w Γ s} (h : Messages6978 w Γ s) {C : Finset K1.K} (sub : C ⊆ Γ) :
    Messages6978 w C s :=
  ⟨h.distinct.mono sub, fun γ hγ => h.degree79 γ (sub hγ), fun γ hγ => h.hits γ (sub hγ)⟩

theorem messages6978_of_family {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179643 M Γ) (hi : M.overhead ≤ 2344) :
    Messages6978 M.word Γ F.scalar := by
  refine ⟨F.distinct, ?_, ?_⟩
  · intro γ hγ
    rcases (F.mark γ hγ).scalar_degree with z | h
    · simp [z]
    · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at h
      omega
  · intro γ hγ
    exact ⟨(F.mark γ hγ).bad.support, (F.mark γ hγ).bad.agreement, (F.mark γ hγ).scalar_hits⟩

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
