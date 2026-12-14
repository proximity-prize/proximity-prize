import ProximityPrize.SubmissionLower.Jet4_Subcase2bRoute
import ProximityPrize.SubmissionLower.Jet4_Step3BLower
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_8000
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 25000

/-!
# Bank-Agnostic Kept-Pool Routing, `Row 1/2/3`, `Γ_lead`, and Universal `Row 4` Handler (`Jet4_Subcase2bRow4`)

Module Group 4, Flat Extension of `Jet4_Subcase2bRoute.lean` (zero edits to frozen modules).

Provides:
1. **Section 1 (`BankRouting`):**
   - `Bank4Data Γ s`: bank-agnostic wrapper covering BOTH `bank8000` (`U_8000 @ s = 0`) and
     `bank24000` (`U_24000 @ s`).
   - `IsKeptSurface B ZP`, `IsKeptFactor B F`: symbolic-power persistence at shift `B.shift`.
   - `not_isKeptSurface_cut`: produces `Q_Z : Row 4` in `B.box` with `toGeneric Q_Z ∉ ZP` and
     `OrderAt Q_Z (extend (s γ)) (B.shift + 1)` via `mem_symPow_comap_of_vanishesTo` + `orderAt_hasseDeriv`.
   - `kept_pool_layers_ge`: lower bound on `∑ r, finrank (B.ambSub ⊓ symPowSubmodule (T1 ⊕ T2) r)`
     when all factors in `T1` and surfaces in `T2` are kept in `B`.
2. **Section 2 (`Row123Handlers`):**
   - `row1_bound_77`, `row2_bound_77`, `invariant_of_dvd_flowNumerator`.
   - `row3_regular_split_77`: for irreducible `q : Row 3`, extracts the unique `t = 1` irreducible
     `f₀ ∣ lowerFlow q`, proving EVERY minimal prime `ZP` of `(f₀, liftLower q)` is automatically
     `Invariant f₀ ZP`, routing non-continued kept marks into `GoodSurface2b` and bounding ALL
     non-kept marks unconditionally via `bkk_4cut_5D_gen (useEnext := false)`!
-/

namespace Koala6978.Jet4.Subcase2bRow4

noncomputable section

open Polynomial Finset MvPolynomial
open K1_13 (Geom Row Shape shape InBox extend embed OrderAt atJet indexDegree)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant intersectionIdeal
  divisorIdeal markIdeal cycleLength)
open Koala6978.Jet4.AlgGeo (hasseDeriv multiOrder orderAt_hasseDeriv mem_support_hasseDeriv
  hasseDeriv_map VanishesTo exists_minimal_proper_hasse_cut)
open Koala6978.Jet4.Descent (Messages6977 errors6977 incidenceGap6977)
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2b
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo bkk_4cut_5D_gen
  bad_pers_pow7_dvd_pr43 natDegree_le_of_dvd_row4)
open Koala6978.Jet4.Case2C (BJHCap bjhMix)
open scoped BigOperators

/-! ## Section 1: Bank-Agnostic `Bank4Data`, `IsKeptSurface`, and Symbolic-Power Cut -/

section BankRouting

/-- Bank-agnostic generic-layer data for a `Row 4` primary bank (covers `U_8000` and `U_24000` at any shift `s`). -/
structure Bank4Data (Γ : Finset K1.K) (s : K1.K → Polynomial K1.K) where
  box : Shape
  box_ch : box.j ≤ box.b
  maxOrder : ℕ
  symCount : ℕ
  layerNeed : ℕ
  cols : Finset JetExp
  hcols_box : ∀ m ∈ cols,
    m.sum (fun _ a => a) ≤ box.b ∧ m.sum (fun i a => i.val * a) ≤ box.j ∧ m 3 ≤ box.t
  d : ℕ → ℕ
  U : ℕ → Submodule GenericField GenJets
  hsum : layerNeed ≤ ∑ r ∈ Finset.Icc 1 maxOrder, d r
  hd_le : ∀ r, d r ≤ symCount
  hfin : ∀ r ∈ Finset.Icc 1 maxOrder, Module.finrank GenericField (U r) = d r
  hsupp : ∀ r ∈ Finset.Icc 1 maxOrder, ∀ P ∈ U r, P.support ⊆ cols
  hclear : ∀ r ∈ Finset.Icc 1 maxOrder, ∀ P ∈ U r, P ≠ 0 →
    ∃ Q : Row 4, Q ≠ 0 ∧ Q.support = P.support ∧
      (∃ c : Polynomial Geom, c ≠ 0 ∧
        toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) ∧
      (∀ γ ∈ Γ, OrderAt Q (extend (s γ)) r)
  shift : ℕ
  hshift_lt : shift < maxOrder

private theorem jetExp_weight_gradeWeight (m : JetExp) :
    m.weight gradeWeight = m.sum (fun _ a => a) := by
  rw [Finsupp.weight_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change m i * 1 = m i
  exact mul_one _

private theorem jetExp_weight_oldWeight (m : JetExp) :
    m.weight oldWeight = m.sum (fun i a => i.val * a) := by
  rw [Finsupp.weight_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change m i * i.val = i.val * m i
  exact mul_comm _ _

/-- Instantiate `Bank4Data` with the `m = 8000` bank (`box = (10667, 4667, 1390)`, `shift = 0`). -/
noncomputable def bank8000 {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) : Bank4Data Γ s := by
  classical
  have hex := Koala6978.Jet4.Row4Bank8000.row4_8000_generic_layers_77 hm
  let d := Classical.choose hex
  let h1 := Classical.choose_spec hex
  let U := Classical.choose h1
  let h2 := Classical.choose_spec h1
  exact {
    box := Koala6978.Jet4.Row4Bank8000.primaryBox8000
    box_ch := by decide
    maxOrder := Koala6978.Jet4.Row4Bank8000.maxOrder8000
    symCount := Koala6978.Jet4.Row4Bank8000.symCount8000
    layerNeed := Koala6978.Jet4.Row4Bank8000.layerNeed8000
    cols := Koala6978.Jet4.Row4Bank8000.jetColumns8000
    hcols_box := fun m hm => by
      have hm' : m ∈ Koala6978.Jet4.Row4Bank8000.jetExponents8000 := by
        simpa only [Koala6978.Jet4.Row4Bank8000.jetColumns8000, Set.Finite.mem_toFinset] using hm
      exact ⟨by rw [← jetExp_weight_gradeWeight]; exact hm'.1,
        by rw [← jetExp_weight_oldWeight]; exact hm'.2.1, hm'.2.2.1⟩
    d := d
    U := U
    hsum := h2.1
    hd_le := h2.2.1
    hfin := fun r hr => (h2.2.2 r hr).1
    hsupp := fun r hr => (h2.2.2 r hr).2.1
    hclear := fun r hr => (h2.2.2 r hr).2.2
    shift := 0
    hshift_lt := by decide
  }

/-- Instantiate `Bank4Data` with the `m = 24000` bank (`box = (32160, 13920, 4320)`) at any shift `s < 93362`. -/
noncomputable def bank24000 {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) (shift : ℕ) (hshift : shift < Koala6978.Jet4.Row4Bank24000.maxOrder24000) :
    Bank4Data Γ s := by
  classical
  have hex := Koala6978.Jet4.Row4Bank24000.row4_24000_generic_layers_77 hm
  let d := Classical.choose hex
  let h1 := Classical.choose_spec hex
  let U := Classical.choose h1
  let h2 := Classical.choose_spec h1
  exact {
    box := Koala6978.Jet4.Row4Bank24000.primaryBox24000
    box_ch := by decide
    maxOrder := Koala6978.Jet4.Row4Bank24000.maxOrder24000
    symCount := Koala6978.Jet4.Row4Bank24000.symCount24000
    layerNeed := Koala6978.Jet4.Row4Bank24000.layerNeed24000
    cols := Koala6978.Jet4.Row4Bank24000.jetColumns24000
    hcols_box := fun m hm => by
      have hm' : m ∈ Koala6978.Jet4.Row4Bank24000.jetExponents24000 := by
        simpa only [Koala6978.Jet4.Row4Bank24000.jetColumns24000, Set.Finite.mem_toFinset] using hm
      exact ⟨by rw [← jetExp_weight_gradeWeight]; exact hm'.1,
        by rw [← jetExp_weight_oldWeight]; exact hm'.2.1, hm'.2.2.1⟩
    d := d
    U := U
    hsum := h2.1
    hd_le := h2.2.1
    hfin := fun r hr => (h2.2.2 r hr).1
    hsupp := fun r hr => (h2.2.2 r hr).2.1
    hclear := fun r hr => (h2.2.2 r hr).2.2
    shift := shift
    hshift_lt := hshift
  }

/-- A height-2 prime `ZP : Ideal GeoJets` is **kept** in bank `B` at shift `B.shift` iff
    every `P ∈ B.U r` (`r > B.shift`) lies in the `(r - B.shift)`-th symbolic power of `ZP.comap genToGeo`. -/
def IsKeptSurface {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (B : Bank4Data Γ s) (ZP : Ideal GeoJets) : Prop :=
  ∀ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, ∀ P ∈ B.U r,
    ∀ (hP : (ZP.comap genToGeo).IsPrime), @MemSymbolicPower 4 GenericField _ (ZP.comap genToGeo) hP (r - B.shift) P

/-- A height-1 irreducible `F : GenJets` is **kept** in bank `B` at shift `B.shift` iff
    `F ^ (r - B.shift) ∣ P` for every `r > B.shift` and `P ∈ B.U r`. -/
def IsKeptFactor {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (B : Bank4Data Γ s) (F : GenJets) : Prop :=
  ∀ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, ∀ P ∈ B.U r, F ^ (r - B.shift) ∣ P

/-- Hasse derivatives never increase `K1_13.shape`! -/
theorem hasseDeriv_inBox {P : Row 4} {B : Shape} (hP : InBox (shape P) B) (α : Fin 4 →₀ ℕ) :
    InBox (shape (hasseDeriv α P)) B := by
  have hsub (m : Fin 4 →₀ ℕ) (hm : m ∈ (hasseDeriv α P).support) :
      m.sum (fun _ a => a) ≤ B.b ∧ m.sum (fun i a => i.val * a) ≤ B.j ∧ m 3 ≤ B.t := by
    have hma : m + α ∈ P.support := mem_support_hasseDeriv hm
    have hb : (m + α).sum (fun _ a => a) ≤ (shape P).b :=
      Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ a => a) hma
    have hj : (m + α).sum (fun i a => i.val * a) ≤ (shape P).j :=
      Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) hma
    have ht : (m + α) 3 ≤ (shape P).t := by
      change (m + α) 3 ≤ P.degreeOf 3
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hma
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hb
    rw [Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)] at hj
    rw [Finsupp.add_apply] at ht
    exact ⟨(Nat.le_add_right _ _).trans (hb.trans hP.1),
      (Nat.le_add_right _ _).trans (hj.trans hP.2.1),
      (Nat.le_add_right _ _).trans (ht.trans hP.2.2)⟩
  refine ⟨?_, ?_, ?_⟩
  · change (hasseDeriv α P).totalDegree ≤ B.b
    rw [MvPolynomial.totalDegree]; exact Finset.sup_le fun m hm => (hsub m hm).1
  · change indexDegree (hasseDeriv α P) ≤ B.j
    unfold indexDegree; exact Finset.sup_le fun m hm => (hsub m hm).2.1
  · change (hasseDeriv α P).degreeOf 3 ≤ B.t
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun m hm => (hsub m hm).2.2

/-- Support inclusion in `B.cols` implies `InBox (shape Q) B.box`. -/
theorem inBox_of_support_subset_cols {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (B : Bank4Data Γ s) {Q : Row 4} (hsub : Q.support ⊆ B.cols) :
    InBox (shape Q) B.box := by
  refine ⟨?_, ?_, ?_⟩
  · change Q.totalDegree ≤ B.box.b
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun m hm => (B.hcols_box m (hsub hm)).1
  · change indexDegree Q ≤ B.box.j
    unfold indexDegree
    exact Finset.sup_le fun m hm => (B.hcols_box m (hsub hm)).2.1
  · change Q.degreeOf 3 ≤ B.box.t
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => (B.hcols_box m (hsub hm)).2.2

/-- `genToGeo (toGen R) = toGeneric R`. -/
theorem genToGeo_toGen (R : Row 4) : genToGeo (toGen R) = toGeneric R := by
  change MvPolynomial.map (algebraMap GenericField GeoField)
    (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) R) =
    MvPolynomial.map K1_13_6.genericCoeffs R
  rw [MvPolynomial.map_map]; rfl

/-- Antitonicity of `cycleLength` from `(intersectionIdeal f Q₁)` to `((ZP.comap genToGeo).map genToGeo)`. -/
theorem cycleLength_comap_map_lt_p {f Q₁ : Row 4} {ZP : Ideal GeoJets}
    (hz : (intersectionIdeal f Q₁).IsMinimalPrime ZP)
    (hlen : cycleLength (intersectionIdeal f Q₁) ZP hz.isPrime < (K1.p : ℕ∞)) :
    cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hz.isPrime < (K1.p : ℕ∞) := by
  haveI : ZP.IsPrime := hz.isPrime
  have hle1 : intersectionIdeal f Q₁ ≤ (ZP.comap genToGeo).map genToGeo := by
    rw [intersectionIdeal, Ideal.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx2
    · have hfZ : toGeneric f ∈ ZP := hz.le (Ideal.subset_span (Set.mem_insert _ _))
      have hfG : toGen f ∈ ZP.comap genToGeo := by rw [Ideal.mem_comap, genToGeo_toGen]; exact hfZ
      rw [← genToGeo_toGen]; exact Ideal.mem_map_of_mem genToGeo hfG
    · rw [Set.mem_singleton_iff] at hx2; subst hx2
      have hQZ : toGeneric Q₁ ∈ ZP := hz.le (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have hQG : toGen Q₁ ∈ ZP.comap genToGeo := by rw [Ideal.mem_comap, genToGeo_toGen]; exact hQZ
      rw [← genToGeo_toGen]; exact Ideal.mem_map_of_mem genToGeo hQG
  have hlen_le : cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hz.isPrime ≤
      cycleLength (intersectionIdeal f Q₁) ZP hz.isPrime := by
    unfold cycleLength
    let L := Localization.AtPrime ZP
    let J1 := (intersectionIdeal f Q₁).map (algebraMap GeoJets L)
    let J2 := ((ZP.comap genToGeo).map genToGeo).map (algebraMap GeoJets L)
    have hJ : J1 ≤ J2 := Ideal.map_mono hle1
    exact Module.length_le_of_surjective (Submodule.factor hJ) (Submodule.factor_surjective hJ)
  exact lt_of_le_of_lt hlen_le hlen

/-- **Not-Kept Surface Cut (`not_isKeptSurface_cut`):**
    If a height-2 prime `ZP` with `cycleLength ((ZP.comap genToGeo).map genToGeo) ZP < K1.p`
    is NOT kept in bank `B` at shift `B.shift`, then there exists `Q_Z : Row 4` in `B.box`
    with `toGeneric Q_Z ∉ ZP` and `OrderAt Q_Z (extend (s γ)) (B.shift + 1)` for EVERY `γ ∈ Γ`! -/
theorem not_isKeptSurface_cut {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (B : Bank4Data Γ s) {ZP : Ideal GeoJets} (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (hlen : cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (K1.p : ℕ∞))
    (hnot : ¬ IsKeptSurface B ZP) :
    ∃ Q_Z : Row 4, InBox (shape Q_Z) B.box ∧ toGeneric Q_Z ∉ ZP ∧
      ∀ γ ∈ Γ, OrderAt Q_Z (extend (s γ)) (B.shift + 1) := by
  classical
  haveI : ZP.IsPrime := hZ
  haveI hP : (ZP.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo ZP
  unfold IsKeptSurface at hnot
  push Not at hnot
  obtain ⟨r, hr_mem, P, hPU, hP', hnot_sym⟩ := hnot
  have hnot_sym' : ¬ MemSymbolicPower (ZP.comap genToGeo) (r - B.shift) P := hnot_sym
  have hP0 : P ≠ 0 := by
    intro h0; subst h0
    apply hnot_sym'
    unfold MemSymbolicPower
    rw [map_zero]
    exact Submodule.zero_mem _
  have hr_Icc : r ∈ Finset.Icc 1 B.maxOrder := by
    have := Finset.mem_Icc.mp hr_mem; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  obtain ⟨Q, hQ0, hQsupp, ⟨c, hc0, hQeq⟩, hQord⟩ := B.hclear r hr_Icc P hPU hP0
  have hQbox : InBox (shape Q) B.box :=
    inBox_of_support_subset_cols B (hQsupp ▸ B.hsupp r hr_Icc P hPU)
  have hnot_van : ¬ VanishesTo ZP (toGeneric Q) (r - B.shift) := by
    intro hvan
    have hQgen_sym : MemSymbolicPower (ZP.comap genToGeo) (r - B.shift) (toGen Q) :=
      mem_symPow_comap_of_vanishesTo hZ hZht hlen (Q := toGen Q) (r := r - B.shift)
        ((genToGeo_toGen Q).symm ▸ hvan)
    apply hnot_sym'
    have hc_ne : algebraMap (Polynomial Geom) GenericField c ≠ 0 := fun hz =>
      hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (hz.trans (map_zero _).symm))
    have hP_eq : P = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * toGen Q := by
      rw [hQeq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
    rw [hP_eq]
    unfold MemSymbolicPower at hQgen_sym ⊢
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ hQgen_sym
  obtain ⟨α, hα_lt, hα_nmem, _, _⟩ := exists_minimal_proper_hasse_cut hnot_van
  refine ⟨hasseDeriv α Q, hasseDeriv_inBox hQbox α, ?_, fun γ hγ => ?_⟩
  · have hmap : toGeneric (hasseDeriv α Q) = hasseDeriv α (toGeneric Q) :=
      hasseDeriv_map K1_13_6.genericCoeffs α Q
    rw [hmap]; exact hα_nmem
  · have hord := orderAt_hasseDeriv (hQord γ hγ) α
    have hge : B.shift + 1 ≤ r - multiOrder α := by
      have := (Finset.mem_Icc.mp hr_mem).1; omega
    intro m hm
    exact hge.trans (hord m hm)

/-- **Unified Kept-Pool Layer Sum (`kept_pool_layers_ge`):**
    If every `F ∈ T1` is `IsKeptFactor B F` and every `ZP ∈ T2` is `IsKeptSurface B ZP`,
    then the shifted subspaces `B.U (r + B.shift)` (`1 ≤ r ≤ B.maxOrder - B.shift`) all lie inside
    `restrictSupport GenericField B.cols ⊓ symPowSubmodule (T1 ⊕ T2) P hP r`. -/
theorem kept_pool_layers_ge {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (B : Bank4Data Γ s)
    (T1 : Finset GenJets) (hT1_irred : ∀ F ∈ T1, Irreducible F)
    (hT1_kept : ∀ F ∈ T1, IsKeptFactor B F)
    (T2 : Finset (Ideal GeoJets)) (hT2_prime : ∀ ZP ∈ T2, ZP.IsPrime)
    (hT2_kept : ∀ ZP ∈ T2, IsKeptSurface B ZP) :
    let T := T1.disjSum T2
    let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
      Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
    let hP : ∀ i ∈ T, (P i).IsPrime := fun i hi => by
      rcases Finset.mem_disjSum.mp hi with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
      · exact (Ideal.span_singleton_prime (hT1_irred F hF).ne_zero).mpr
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hT1_irred F hF))
      · haveI := hT2_prime ZP hZP; exact Ideal.comap_isPrime genToGeo ZP
    B.layerNeed - B.shift * B.symCount ≤
      ∑ r ∈ Finset.Icc 1 (B.maxOrder - B.shift),
        Module.finrank GenericField
          ↥(MvPolynomial.restrictSupport GenericField (B.cols : Set JetExp) ⊓
            symPowSubmodule T P hP r) := by
  classical
  dsimp only
  let T := T1.disjSum T2
  let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
    Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
  let hP : ∀ i ∈ T, (P i).IsPrime := fun i hi => by
    rcases Finset.mem_disjSum.mp hi with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
    · exact (Ideal.span_singleton_prime (hT1_irred F hF).ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hT1_irred F hF))
    · haveI := hT2_prime ZP hZP; exact Ideal.comap_isPrime genToGeo ZP
  have hsplit_Icc : Finset.Icc 1 B.maxOrder =
      Finset.Icc 1 B.shift ∪ Finset.Icc (B.shift + 1) B.maxOrder := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; have := B.hshift_lt; omega
  have hdisj_Icc : Disjoint (Finset.Icc 1 B.shift) (Finset.Icc (B.shift + 1) B.maxOrder) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hhead_le : ∑ r ∈ Finset.Icc 1 B.shift, B.d r ≤ B.shift * B.symCount := by
    calc ∑ r ∈ Finset.Icc 1 B.shift, B.d r
        ≤ ∑ _ ∈ Finset.Icc 1 B.shift, B.symCount := Finset.sum_le_sum fun r _ => B.hd_le r
      _ = (Finset.Icc 1 B.shift).card * B.symCount := by simp
      _ = B.shift * B.symCount := by rw [Nat.card_Icc]; simp
  have htail_ge : B.layerNeed - B.shift * B.symCount ≤
      ∑ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, B.d r := by
    have hsum := B.hsum
    rw [hsplit_Icc, Finset.sum_union hdisj_Icc] at hsum
    omega
  have hreindex : ∑ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, B.d r =
      ∑ k ∈ Finset.Icc 1 (B.maxOrder - B.shift), B.d (k + B.shift) := by
    symm
    refine Finset.sum_nbij (fun k => k + B.shift) (fun k hk => by
      simp only [Finset.mem_Icc] at hk ⊢; have := B.hshift_lt; omega)
      (fun a _ b _ h => by dsimp only at h; omega) (fun r hr => by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hr
      exact ⟨r - B.shift, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩)
      (fun _ _ => rfl)
  have hle_k : ∀ k ∈ Finset.Icc 1 (B.maxOrder - B.shift),
      B.d (k + B.shift) ≤ Module.finrank GenericField
        ↥(MvPolynomial.restrictSupport GenericField (B.cols : Set JetExp) ⊓
          symPowSubmodule T P hP k) := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hr_hi : k + B.shift ∈ Finset.Icc (B.shift + 1) B.maxOrder :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hr_all : k + B.shift ∈ Finset.Icc 1 B.maxOrder :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsub : B.U (k + B.shift) ≤
        MvPolynomial.restrictSupport GenericField (B.cols : Set JetExp) ⊓
          symPowSubmodule T P hP k := by
      intro Q hQ
      refine ⟨B.hsupp (k + B.shift) hr_all Q hQ, ?_⟩
      intro i hi
      rcases Finset.mem_disjSum.mp hi with ⟨F, hF, rfl⟩ | ⟨ZP, hZP, rfl⟩
      · have hdvd : F ^ k ∣ Q := by
          have := hT1_kept F hF (k + B.shift) hr_hi Q hQ
          simpa only [Nat.add_sub_cancel] using this
        haveI : (Ideal.span ({F} : Set GenJets)).IsPrime := hP (Sum.inl F) hi
        exact (Koala6978.Jet4.Subcase2bRoute.mem_maxPow_span_irred_iff (hT1_irred F hF) k Q).mpr hdvd
      · haveI := hT2_prime ZP hZP
        have hsym := hT2_kept ZP hZP (k + B.shift) hr_hi Q hQ (hP (Sum.inr ZP) hi)
        simpa only [P, Sum.elim_inr, Nat.add_sub_cancel] using hsym
    have hfin_tgt : Module.Finite GenericField
        ↥(MvPolynomial.restrictSupport GenericField (B.cols : Set JetExp) ⊓
          symPowSubmodule T P hP k) := by
      let ev : ↥(MvPolynomial.restrictSupport GenericField (B.cols : Set JetExp) ⊓
          symPowSubmodule T P hP k) →ₗ[GenericField] (B.cols → GenericField) :=
        { toFun := fun Q m => Q.val.coeff m.val
          map_add' := fun a b => by ext m; simp
          map_smul' := fun c a => by ext m; simp }
      refine Module.Finite.of_injective ev fun a b h => Subtype.ext (MvPolynomial.ext _ _ fun m => ?_)
      by_cases hm : m ∈ B.cols
      · exact congrFun h ⟨m, hm⟩
      · have ha : a.val.coeff m = 0 := MvPolynomial.notMem_support_iff.mp fun hs => hm (a.property.1 hs)
        have hb : b.val.coeff m = 0 := MvPolynomial.notMem_support_iff.mp fun hs => hm (b.property.1 hs)
        exact ha.trans hb.symm
    haveI := hfin_tgt
    rw [← B.hfin (k + B.shift) hr_all]
    exact Submodule.finrank_mono hsub
  exact htail_ge.trans (hreindex ▸ Finset.sum_le_sum hle_k)

end BankRouting

/-! ## Section 2: `Row 1`, `Row 2`, and `Row 3` Handlers (Unconditional `bvpPoly`, ZERO `enextPoly`!) -/

section Row123Handlers

open Koala6978.Jet4.Case2C (step3B_row2_bound liftLower_box_78)
open K1_13_7_2 (liftLower lowerFlow eval_liftLower eval_lowerFlow)
open K1_13_7_2_1 (liftLower_ne_zero degreeOf_liftLower partialFlow_weight)

/-- **`Row 1` (`j = 0`) bound** (`≤ b`, wraps `subcase2c_row1_bound`). -/
theorem row1_bound_77 {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) (f : Row 4) (hf : f ≠ 0) (hj0 : (shape f).j = 0)
    (Δ : Finset K1.K) (hΔsub : Δ ⊆ Γ) (hΔon : ∀ γ ∈ Δ, atJet f (extend (s γ)) = 0) :
    Δ.card ≤ (shape f).b :=
  Koala6978.Jet4.Descent.subcase2c_row1_bound hm f hf hj0 Δ hΔsub hΔon

/-- **`Row 2` bound** (`b ≤ 98, j ≤ 61 → ≤ 5 × 10⁹`, wraps `step3B_row2_bound`). -/
theorem row2_bound_77 {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) (q : Row 2) (hq : q ≠ 0)
    (hb : q.totalDegree ≤ 98) (hj : indexDegree q ≤ 61)
    (hon : ∀ γ ∈ Γ, atJet q (extend (s γ)) = 0) :
    Γ.card ≤ 5000000000 :=
  step3B_row2_bound hm.to6978 q hq hb hj hon

/-- `OrderAt P S 1` follows immediately from `atJet P S = 0`! -/
theorem orderAt_one_of_atJet_eq_zero {P : Row 4} {S : Polynomial Geom} (h0 : atJet P S = 0) :
    OrderAt P S 1 := by
  intro m hm
  by_contra hlt
  have hm0 : m = 0 := by
    ext i; by_contra hi
    have hpos : 0 < m i := Nat.pos_of_ne_zero hi
    have hmem_s : i ∈ m.support := Finsupp.mem_support_iff.mpr hi
    have hsum : m i ≤ m.sum (fun _ a => a) :=
      Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hmem_s
    omega
  subst hm0
  have hc0 : (K1_13.shiftJet P S).coeff 0 = 0 := by
    have hev0 : MvPolynomial.eval (0 : Fin 4 → Polynomial Geom) (K1_13.shiftJet P S) =
        (K1_13.shiftJet P S).coeff 0 := by
      have := congrArg (fun f : Row 4 →+* Polynomial Geom => f (K1_13.shiftJet P S))
        (MvPolynomial.eval_zero (R := Polynomial Geom) (σ := Fin 4))
      simpa only [MvPolynomial.constantCoeff_eq] using this
    rw [← hev0]
    have hsh : ∀ P' : Row 4, MvPolynomial.eval (0 : Fin 4 → Polynomial Geom) (K1_13.shiftJet P' S) = atJet P' S := by
      intro P'; unfold K1_13.shiftJet atJet
      induction P' using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [MvPolynomial.eval₂_add, map_add, hp, hq]
      | mul_X p i hp => simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_add,
          MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, hp, zero_add]
    rw [hsh P, h0]
  exact MvPolynomial.mem_support_iff.mp hm hc0

/-- Box bound for `lowerFlow q`: `InBox (shape (lowerFlow q)) ⟨b, j + 1, 1⟩`. -/
theorem lowerFlow_box_77 {q : Row 3} {b j : ℕ} (hb1 : 1 ≤ b) (hj2 : 2 ≤ j)
    (hb : q.totalDegree ≤ b) (hj : indexDegree q ≤ j) :
    InBox (shape (lowerFlow q)) ⟨b, j + 1, 1⟩ := by
  have lift_weight (w : Fin 4 → ℕ) :
      (liftLower q).weightedTotalDegree w = q.weightedTotalDegree (w ∘ Fin.castSucc) :=
    MvPolynomial.weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)
  have hpi3 (R : Row 4) : R.weightedTotalDegree (Pi.single (3 : Fin 4) 1) = R.degreeOf 3 := by
    rw [MvPolynomial.weightedTotalDegree, MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_congr rfl fun m _ => ?_
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
    simp [Pi.single]
  refine ⟨?_, ?_, ?_⟩
  · have h := partialFlow_weight 1 b 0 (by simp) (fun _ => hb1) (liftLower q) (by
      simpa only [lift_weight, show (1 : Fin 4 → ℕ) ∘ Fin.castSucc = 1 from rfl,
        MvPolynomial.weightedTotalDegree_one] using hb)
    simpa only [shape, lowerFlow, MvPolynomial.weightedTotalDegree_one, Nat.add_zero] using h
  · have h := partialFlow_weight Fin.val j 1 (fun i => by simp [Fin.val_succ])
      (fun i => (Nat.le_of_lt_succ i.isLt).trans hj2) (liftLower q) (by
        simpa only [lift_weight, show (Fin.val : Fin 4 → ℕ) ∘ Fin.castSucc = Fin.val from rfl,
          ← K1_13_1.indexDegree_eq] using hj)
    simpa only [shape, lowerFlow, ← K1_13_1.indexDegree_eq] using h
  · let w : Fin 4 → ℕ := Pi.single 3 1
    have h := partialFlow_weight w 0 1 (fun i => by fin_cases i <;> decide)
      (fun i => by fin_cases i <;> decide) (liftLower q) (by
        rw [hpi3, degreeOf_liftLower])
    dsimp only [w] at h
    simpa only [shape, lowerFlow, hpi3] using h

private lemma flow_leibniz_ring {R : Type*} [CommRing R] (s pf pu su f u : R) :
    s * (pu * f + u * pf) - pf * (su * f + u * s) = (s * pu - pf * su) * f := by ring

private lemma sum_term_leibniz_ring {R : Type*} [CommRing R] (c pA pB A B : R) :
    c * (pA * B + A * pB) = c * pA * B + A * (c * pB) := by ring

private lemma pf_combine_ring {R : Type*} [CommRing R] (cA cB sA sB A B : R) :
    cA * B + A * cB + (sA * B + A * sB) = (cA + sA) * B + A * (cB + sB) := by ring

/-- Leibniz helper on `Row 4`: `flowNumerator f (u * f) = flowNumerator f u * f` (polymorphic `ring`, `0.01s`!). -/
private theorem flowNumerator_mul_self (f u : Row 4) :
    K1_13_6.flowNumerator f (u * f) = K1_13_6.flowNumerator f u * f := by
  have hcd_eq (P : Row 4) : K1_13_6.coefficientDerivative P = Koala6978.Jet4.AlgGeo.coeffDerivRow P := by
    apply MvPolynomial.ext; intro m
    rw [Koala6978.Jet4.AlgGeo.coeff_coeffDerivRow]
    unfold K1_13_6.coefficientDerivative
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m (fun _ _ h => ite_eq_right h) (fun h => absurd hm h), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero (fun s hs => ite_eq_right (by rintro rfl; exact hm hs)),
        MvPolynomial.notMem_support_iff.mp hm, Polynomial.derivative_zero]
  have hpf_mul (A B : Row 4) :
      K1_13_6.partialFlow (A * B) = K1_13_6.partialFlow A * B + A * K1_13_6.partialFlow B := by
    unfold K1_13_6.partialFlow
    rw [hcd_eq, hcd_eq, hcd_eq, Koala6978.Jet4.AlgGeo.coeffDerivRow_mul]
    have hsum : (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
          MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc (A * B)) =
        (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
          MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc A) * B +
        A * (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
          MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc B) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.pderiv_mul]
      exact sum_term_leibniz_ring _ _ _ A B
    rw [hsum]
    exact pf_combine_ring _ _ _ _ A B
  unfold K1_13_6.flowNumerator
  rw [hpf_mul]
  have hsep_mul : separant (u * f) = separant u * f + u * separant f := MvPolynomial.pderiv_mul
  rw [hsep_mul]
  exact flow_leibniz_ring (separant f) (K1_13_6.partialFlow f) (K1_13_6.partialFlow u) (separant u) f u

/-- General `f ∣ flowNumerator f Q → Invariant f ZP` for ANY minimal prime `ZP` of `(f, Q)` with
    `cycleLength < K1.p`, `IsRelPrime (toGeneric f) (toGeneric Q)`, and `separant f ∉ ZP`! -/
theorem invariant_of_dvd_flowNumerator {f Q : Row 4} {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hrel : IsRelPrime (toGeneric f) (toGeneric Q))
    (hfZ : toGeneric f ∈ ZP)
    (hsepZ : toGeneric (separant f) ∉ ZP)
    (hmin : (intersectionIdeal f Q).IsMinimalPrime ZP)
    (hlen : cycleLength (intersectionIdeal f Q) ZP hZ < (K1.p : ℕ∞))
    (hdvd : f ∣ K1_13_6.flowNumerator f Q) :
    Invariant f ZP := by
  haveI : ZP.IsPrime := hZ
  obtain ⟨u₀, hu₀⟩ := hdvd
  by_contra hni
  have hne_top : cycleLength (intersectionIdeal f Q) ZP hZ ≠ ⊤ := ne_top_of_lt hlen
  let v : ℕ := (cycleLength (intersectionIdeal f Q) ZP hZ).toNat
  have hlen_eq : cycleLength (intersectionIdeal f Q) ZP hZ = (v : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  have hv_lt : v < K1.p := by rw [hlen_eq] at hlen; exact ENat.natCast_lt_natCast.mp hlen
  have hv_pos : 0 < v := by
    have hpos := K1_13_6_3_6.length_pos hZ hmin.le
    rw [hlen_eq] at hpos; have h1 : 1 ≤ v := ENat.natCast_le_natCast.mp hpos; omega
  have hcon := K1_13_6_1_3_3.proof f Q ZP hmin v hlen_eq hv_lt
  have hnorm := K1_13_6_1_3_2.proof f Q ZP hmin v hrel hsepZ hv_pos hcon
  have hne := K1_13_6_1_3.tangent_proper hZ hfZ hni hv_lt hnorm
  have hiter_mul (k : ℕ) : ∀ u : Row 4,
      ∃ w : Row 4, ((K1_13_6.flowNumerator f)^[k]) (u * f) = w * f := by
    induction k with
    | zero => intro u; exact ⟨u, rfl⟩
    | succ k ih => intro u; rw [Function.iterate_succ_apply, flowNumerator_mul_self]; exact ih _
  obtain ⟨w, hw⟩ := hiter_mul (v - 1) u₀
  have htan_eq : K1_13_6_1.tangentCut f Q v = w * f := by
    unfold K1_13_6_1.tangentCut
    rw [← Nat.sub_add_cancel hv_pos, Function.iterate_succ_apply, hu₀, mul_comm f u₀, hw]
  apply hne
  rw [htan_eq]
  change MvPolynomial.map K1_13_6.genericCoeffs (w * f) ∈ ZP
  rw [map_mul]
  exact ZP.mul_mem_left _ hfZ

/-- Helper: `MvPolynomial.pderiv i.castSucc (liftLower R) = liftLower (MvPolynomial.pderiv i R)`. -/
private theorem pderiv_castSucc_liftLower (i : Fin 3) (R : Row 3) :
    MvPolynomial.pderiv i.castSucc (liftLower R) = liftLower (MvPolynomial.pderiv i R) := by
  unfold liftLower
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add,
      map_mul, map_mul, MvPolynomial.rename_X, ha]
    simp only [MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst hji; simp [Pi.single_eq_same]
    · have hne : j.castSucc ≠ i.castSucc := mt (Fin.castSucc_injective 3).eq_iff.mp hji
      simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]

/-- Helper: `MvPolynomial.pderiv 3 (liftLower R) = 0`. -/
private theorem pderiv3_liftLower (R : Row 3) : MvPolynomial.pderiv (3 : Fin 4) (liftLower R) = 0 := by
  apply MvPolynomial.ext; intro m
  rw [MvPolynomial.coeff_pderiv]
  have hnot : m + Finsupp.single (3 : Fin 4) 1 ∉ (liftLower R).support := by
    intro hm
    have hle : (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ (liftLower R).degreeOf 3 := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
    rw [degreeOf_liftLower, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]; rfl

/-- Helper: `separant (lowerFlow q) = C 3 * liftLower (pderiv 2 q)`. -/
private theorem separant_lowerFlow (q : Row 3) :
    separant (lowerFlow q) =
      MvPolynomial.C ((3 : ℕ) : Polynomial Geom) * liftLower (MvPolynomial.pderiv 2 q) := by
  unfold separant lowerFlow K1_13_6.partialFlow
  have hcd0 : MvPolynomial.pderiv (3 : Fin 4) (K1_13_6.coefficientDerivative (liftLower q)) = 0 := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_pderiv]
    have hnot : m + Finsupp.single (3 : Fin 4) 1 ∉ (liftLower q).support := by
      intro hm
      have hle : (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ (liftLower q).degreeOf 3 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
      rw [degreeOf_liftLower, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    have hcoeff : (K1_13_6.coefficientDerivative (liftLower q)).coeff (m + Finsupp.single (3 : Fin 4) 1) = 0 := by
      unfold K1_13_6.coefficientDerivative
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_zero (fun s hs => ite_eq_right (by rintro rfl; exact hnot hs))]
    rw [hcoeff, zero_mul]; rfl
  rw [map_add, hcd0, zero_add, map_sum, Finset.sum_eq_single (2 : Fin 3)]
  · rw [pderiv_castSucc_liftLower, MvPolynomial.pderiv_mul, pderiv3_liftLower, mul_zero, add_zero,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
      show (2 : Fin 3).succ = (3 : Fin 4) by decide, MvPolynomial.pderiv_X_self, mul_one,
      Polynomial.C_eq_natCast]
    rfl
  · intro i _ hi
    have hne : i.succ ≠ (3 : Fin 4) := by fin_cases i <;> simp at hi ⊢ <;> decide
    have hp0 : MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv i.castSucc (liftLower q)) = 0 := by
      rw [pderiv_castSucc_liftLower, pderiv3_liftLower]
    rw [MvPolynomial.pderiv_mul, hp0, mul_zero, add_zero, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne,
      zero_mul, mul_zero, add_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Helper: `((3 : ℕ) : Polynomial Geom) ≠ 0`. -/
private theorem three_poly_ne_zero : ((3 : ℕ) : Polynomial Geom) ≠ 0 := by
  intro h3p
  have h3g : ((3 : ℕ) : Geom) = 0 :=
    Polynomial.C_injective (by simpa only [Polynomial.C_eq_natCast, map_zero] using h3p)
  have hdvd : K1.p ∣ 3 := (CharP.cast_eq_zero_iff Geom K1.p 3).mp h3g
  have hle := Nat.le_of_dvd (by decide) hdvd
  have : 3 < K1.p := by decide
  omega

/-- Helper: `pderiv 2 q ≠ 0` whenever `0 < q.degreeOf 2 < K1.p`. -/
private theorem pderiv2_row3_ne_zero {q : Row 3} (hq : q ≠ 0)
    (hpos : 0 < q.degreeOf 2) (hlt : q.degreeOf 2 < K1.p) :
    MvPolynomial.pderiv (2 : Fin 3) q ≠ 0 := by
  have hne_q : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_sup q.support hne_q (fun s : Fin 3 →₀ ℕ => s 2)
  rw [← MvPolynomial.degreeOf_eq_sup] at hm₀_eq
  let m₁ : Fin 3 →₀ ℕ := m₀ - Finsupp.single 2 1
  have hm₁_add : m₁ + Finsupp.single 2 1 = m₀ := by
    ext i; simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hi : i = 2
    · subst hi; simp only [Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hi]
  intro hp0
  have hc : (MvPolynomial.pderiv (2 : Fin 3) q).coeff m₁ = 0 := by rw [hp0]; rfl
  rw [MvPolynomial.coeff_pderiv, hm₁_add] at hc
  have hm1_val : m₁ 2 + 1 = m₀ 2 := by
    have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hm₁_add
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using this
  have hcast_eq : ((m₁ 2 : ℕ) : Polynomial Geom) + 1 = ((m₀ 2 : ℕ) : Polynomial Geom) := by
    rw [← Nat.cast_add_one, hm1_val]
  rw [hcast_eq] at hc
  have hcast_ne : ((m₀ 2 : ℕ) : Polynomial Geom) ≠ 0 := by
    intro hcz
    have hg : ((m₀ 2 : ℕ) : Geom) = 0 :=
      Polynomial.C_injective (by simpa only [Polynomial.C_eq_natCast, map_zero] using hcz)
    have hdvd : K1.p ∣ m₀ 2 := (CharP.cast_eq_zero_iff Geom K1.p (m₀ 2)).mp hg
    have hle := Nat.le_of_dvd (by omega) hdvd; omega
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₀) hcast_ne hc

/-- **Regular `Row 3` Factor Split (`row3_regular_split_77`):**
    For an irreducible `q : Row 3` (`0 < q.degreeOf 2`, `b ≤ B_q ≤ 93`, `j ≤ J_q ≤ 47`) and bank `B`:
    extracts the unique irreducible `t = 1` factor `f₀ ∣ lowerFlow q` (`InBox (shape f₀) ⟨B_q, J_q + 1, 1⟩`),
    splits regular marks `Γ` into:
    - **Kept non-continued surfaces `S_keep ⊆ (intersectionIdeal f₀ (liftLower q)).minimalPrimesFinset`**
      where EVERY `ZP ∈ S_keep` is `IsKeptSurface B ZP` and `GoodSurface2b hm ZP (Γ_keep ZP)`!
    - **Continued marks `Γ_cont`** on `S_keep` (`membershipTest f₀ ∈ ZP ∨ ∃ C, SimpleCut f₀ ZP C ∧ C ≤ markIdeal S`),
    - **Non-kept marks `Γ_nk`**, bounded unconditionally via `bkk_4cut_5D_gen (useEnext := false)`! -/
theorem row3_regular_split_77 {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s) (B : Bank4Data Γ s)
    (q : Row 3) (hq : Irreducible q) (hpos2 : 0 < q.degreeOf 2)
    {B_q J_q : ℕ} (hB_q : q.totalDegree ≤ B_q) (hJ_q : indexDegree q ≤ J_q)
    (hB_le : B_q ≤ 93) (hJ_le : J_q ≤ 47) (hBJ : J_q + 1 ≤ B_q)
    (hreg : ∀ γ ∈ Γ, atJet q (extend (s γ)) = 0 ∧ atJet (MvPolynomial.pderiv 2 q) (extend (s γ)) ≠ 0) :
    ∃ (f₀ : Row 4) (S_keep : Finset (Ideal GeoJets)) (Γ_keep : Ideal GeoJets → Finset K1.K)
      (Γ_cont Γ_nk : Finset K1.K),
      Irreducible f₀ ∧ (shape f₀).t = 1 ∧ InBox (shape f₀) ⟨B_q, J_q + 1, 1⟩ ∧
      S_keep ⊆ (intersectionIdeal f₀ (liftLower q)).minimalPrimesFinset ∧
      (∀ ZP ∈ S_keep, IsKeptSurface B ZP ∧ Nonempty (GoodSurface2b hm ZP (Γ_keep ZP))) ∧
      Γ_cont ⊆ Γ ∧
      (∀ γ ∈ Γ_cont, ∃ ZP ∈ (intersectionIdeal f₀ (liftLower q)).minimalPrimesFinset,
        Invariant f₀ ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧ atJet (separant f₀) (extend (s γ)) ≠ 0 ∧
        (toGeneric (K1_13_6.membershipTest f₀) ∈ ZP ∨
          ∃ C : K1_13_6_3.JetIdeal, K1_13_6_3.SimpleCut f₀ ZP C ∧ C ≤ markIdeal (extend (s γ)))) ∧
      Γ_nk ⊆ Γ ∧
      (∀ γ ∈ Γ, (∃ ZP ∈ S_keep, γ ∈ Γ_keep ZP) ∨ γ ∈ Γ_cont ∨ γ ∈ Γ_nk) ∧
      let p : Shape := ⟨B_q, J_q + 1, 1⟩
      let bf' := max p.b (max (p.j + 1) 5)
      let jf' := max p.j 4
      let db := max bf' (jf' + 1)
      let dj := jf' + 1
      let c0 : BJHCap := (bf', jf', 0)
      let c1 : BJHCap := (B_q, J_q, 0)
      let c2 : BJHCap := (db, dj, 1)
      let c3 : BJHCap := (B.box.b, B.box.j, 0)
      let c4Main : BJHCap := Koala6978.Jet4.Case2C.bjhLiftedCap p 133442
      let capsMain : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4Main]
      let capsZero1 : Fin 5 → BJHCap := ![c0, c1, c2, c3, c1]
      let capsZero3 : Fin 5 → BJHCap := ![c0, c1, c2, c3, c3]
      let capsCnt  : Fin 5 → BJHCap := ![c0, c1, c2, c3, (4, 4, 1)]
      13824 * (B.shift + 1) * incidenceGap6977 * Γ_nk.card ≤
        errors6977 * bjhMix capsMain + incidenceGap6977 * bjhMix capsCnt +
        (B.shift + 1) * incidenceGap6977 * bjhMix capsZero1 +
        (B.shift + 1) * incidenceGap6977 * bjhMix capsZero3 := by
  classical
  have hJ_q2 : 2 ≤ J_q := by
    have h2 : 2 * q.degreeOf 2 ≤ indexDegree q := by
      have hview : (K1_13_5_1.view (r := 2) q).natDegree = q.degreeOf 2 := K1_13_5_1.view_degree q
      have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) q
        (K1_13_5_1.view (r := 2) q).natDegree le_rfl
      rw [← K1_13_1.indexDegree_eq] at hw
      have hlast : (Fin.last 2 : Fin 3).val = 2 := rfl
      rw [hview, hlast] at hw; omega
    omega
  have hB_q1 : 1 ≤ B_q := by omega
  have hsep_lf := separant_lowerFlow q
  have hlf_box : InBox (shape (lowerFlow q)) ⟨B_q, J_q + 1, 1⟩ :=
    lowerFlow_box_77 hB_q1 hJ_q2 hB_q hJ_q
  have hp2_ne : MvPolynomial.pderiv (2 : Fin 3) q ≠ 0 :=
    pderiv2_row3_ne_zero hq.ne_zero hpos2
      (((q.degreeOf_le_totalDegree 2).trans hB_q).trans_lt (hB_le.trans_lt (by decide)))
  have hsep_lf_ne : separant (lowerFlow q) ≠ 0 := by
    rw [hsep_lf]
    have h3 : MvPolynomial.C ((3 : ℕ) : Polynomial Geom) ≠ (0 : Row 4) := fun h => by
      have h0 := congrArg (fun P : Row 4 => P.coeff 0) h
      simp only [MvPolynomial.coeff_C, ite_true] at h0
      exact three_poly_ne_zero h0
    exact mul_ne_zero h3 (liftLower_ne_zero hp2_ne)
  have hlf_ne : lowerFlow q ≠ 0 := fun h0 => hsep_lf_ne (by rw [h0]; simp [separant])
  have hlf_t1 : (lowerFlow q).degreeOf 3 = 1 := by
    have hle1 : (lowerFlow q).degreeOf 3 ≤ 1 := hlf_box.2.2
    have hpos1 : 1 ≤ (lowerFlow q).degreeOf 3 := by
      by_contra h0
      have hd0 : (lowerFlow q).degreeOf 3 = 0 := by omega
      apply hsep_lf_ne
      unfold separant; apply MvPolynomial.ext; intro m
      rw [MvPolynomial.coeff_pderiv]
      have hnot : m + Finsupp.single (3 : Fin 4) 1 ∉ (lowerFlow q).support := by
        intro hm
        have hle : (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ (lowerFlow q).degreeOf 3 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
        rw [hd0, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]; rfl
    omega
  -- Factor `lowerFlow q` in UFD `Row 4` to extract the unique irreducible `f₀ ∣ lowerFlow q` with `f₀.degreeOf 3 = 1`!
  letI : StrongNormalizationMonoid (Row 4) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let M := UniqueFactorizationMonoid.normalizedFactors (lowerFlow q)
  have hM_prod : Associated M.prod (lowerFlow q) := UniqueFactorizationMonoid.prod_normalizedFactors hlf_ne
  have hM_sum : (M.map fun g => g.degreeOf 3).sum = 1 := by
    have hdeg_assoc : M.prod.degreeOf 3 = (lowerFlow q).degreeOf 3 := by
      obtain ⟨u, hu⟩ := hM_prod
      have hMp0 : M.prod ≠ 0 := fun h0 => hlf_ne (by rw [← hu, h0, zero_mul])
      rw [← hu, MvPolynomial.degreeOf_mul_eq hMp0 u.ne_zero]
      have hu_deg : (u : Row 4).degreeOf 3 = 0 := by
        have hmul := MvPolynomial.degreeOf_mul_eq (n := 3) u.ne_zero u⁻¹.ne_zero
        have h1 : (u : Row 4) * (u⁻¹ : (Row 4)ˣ) = 1 := Units.mul_inv u
        rw [h1, MvPolynomial.degreeOf_one] at hmul; omega
      omega
    rw [← hlf_t1, ← hdeg_assoc]
    have hsum_deg : ∀ Ms : Multiset (Row 4), (∀ g ∈ Ms, g ≠ 0) →
        (Ms.map fun g => g.degreeOf 3).sum = Ms.prod.degreeOf 3 := by
      intro Ms; induction Ms using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hne
        simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
        have ha0 : a ≠ 0 := hne a (Multiset.mem_cons_self _ _)
        have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => hne 0 (Multiset.mem_cons_of_mem h) rfl
        rw [MvPolynomial.degreeOf_mul_eq ha0 hs0, ih (fun g hg => hne g (Multiset.mem_cons_of_mem hg))]
    exact hsum_deg M (fun g hg => (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg).ne_zero)
  have hex_f0 : ∃ f₀ ∈ M, f₀.degreeOf 3 = 1 := by
    by_contra hno; push Not at hno
    have h0 : ∀ g ∈ M, g.degreeOf 3 = 0 := fun g hg => by
      have hle : g.degreeOf 3 ≤ (M.map fun x => x.degreeOf 3).sum :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hg)
      have := hno g hg; omega
    have hsum0 : (M.map fun g => g.degreeOf 3).sum = 0 :=
      Multiset.sum_eq_zero fun x hx => by obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hx; exact h0 g hg
    omega
  obtain ⟨f₀, hf₀M, hf₀_t1⟩ := hex_f0
  have hf₀_irr : Irreducible f₀ := UniqueFactorizationMonoid.irreducible_of_normalized_factor f₀ hf₀M
  have hf₀_dvd : f₀ ∣ lowerFlow q := (Multiset.dvd_prod hf₀M).trans hM_prod.dvd
  obtain ⟨c₀, hc₀_eq⟩ := hf₀_dvd
  have hc₀_ne : c₀ ≠ 0 := fun h0 => hlf_ne (by rw [hc₀_eq, h0, mul_zero])
  have hc₀_t0 : c₀.degreeOf 3 = 0 := by
    have hmul := MvPolynomial.degreeOf_mul_eq (n := 3) hf₀_irr.ne_zero hc₀_ne
    rw [← hc₀_eq, hlf_t1, hf₀_t1] at hmul; omega
  have hf₀_box : InBox (shape f₀) ⟨B_q, J_q + 1, 1⟩ := by
    have hmul := shape4_mul_eq (k := GenericField)
      (fun h0 => hf₀_irr.ne_zero (toGen_injective (h0.trans (map_zero _).symm)))
      (fun h0 => hc₀_ne (toGen_injective (h0.trans (map_zero _).symm)))
    rw [← map_mul, ← hc₀_eq, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
    exact ⟨by have := hlf_box.1; omega, by have := hlf_box.2.1; omega, hf₀_t1.le⟩
  have hsep_eq : separant (lowerFlow q) = c₀ * separant f₀ := by
    have hc₀_sep : separant c₀ = 0 := by
      unfold separant; apply MvPolynomial.ext; intro m
      rw [MvPolynomial.coeff_pderiv]
      have hnot : m + Finsupp.single (3 : Fin 4) 1 ∉ c₀.support := by
        intro hm
        have hle : (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ c₀.degreeOf 3 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
        rw [hc₀_t0, Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]; rfl
    rw [hc₀_eq]; unfold separant; rw [MvPolynomial.pderiv_mul]
    change separant f₀ * c₀ + f₀ * separant c₀ = _
    rw [hc₀_sep, mul_zero, add_zero, mul_comm]; rfl
  have hf₀_on : ∀ γ ∈ Γ, atJet f₀ (extend (s γ)) = 0 ∧ atJet (separant f₀) (extend (s γ)) ≠ 0 := by
    intro γ hγ
    have hlf_zero : atJet (lowerFlow q) (extend (s γ)) = 0 := by
      let f_aux : Row 4 := MvPolynomial.X 3 - MvPolynomial.C (Polynomial.hasseDeriv 3 (extend (s γ)))
      have haux0 : atJet f_aux (extend (s γ)) = 0 := by
        simp [f_aux, atJet, K1_13.jet]
      have haux_reg : K1_13_7.RegularAt f_aux (extend (s γ)) := by
        unfold K1_13_7.RegularAt
        have hpd : MvPolynomial.pderiv (3 : Fin 4) f_aux = 1 := by
          simp [f_aux, MvPolynomial.pderiv_X]
        rw [hpd]; simp [atJet]
      exact eval_lowerFlow (f := f_aux) haux0 haux_reg (hreg γ hγ).1
    have hsep_ne : atJet (separant (lowerFlow q)) (extend (s γ)) ≠ 0 := by
      rw [hsep_lf, atJet, map_mul, MvPolynomial.eval_C, ← atJet, eval_liftLower]
      exact mul_ne_zero three_poly_ne_zero (hreg γ hγ).2
    rw [hsep_eq, atJet, map_mul] at hsep_ne
    have hc₀_ne_S : atJet c₀ (extend (s γ)) ≠ 0 := left_ne_zero_of_mul hsep_ne
    have hsf₀_ne_S : atJet (separant f₀) (extend (s γ)) ≠ 0 := right_ne_zero_of_mul hsep_ne
    rw [hc₀_eq, atJet, map_mul] at hlf_zero
    exact ⟨(mul_eq_zero.mp hlf_zero).resolve_right hc₀_ne_S, hsf₀_ne_S⟩
  have hf₀_ndvd : ¬ f₀ ∣ liftLower q := by
    rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := fun h0 => liftLower_ne_zero hq.ne_zero (by rw [hu, h0, mul_zero])
    have hmul := MvPolynomial.degreeOf_mul_eq (n := 3) hf₀_irr.ne_zero hu0
    rw [← hu, degreeOf_liftLower, hf₀_t1] at hmul; omega
  have hrel_f0 : IsRelPrime (toGeneric f₀) (toGeneric (liftLower q)) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hf₀_irr.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hf₀_irr.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp
      rw [← he]
      exact Ideal.mem_span_singleton.mpr h
    have haf : a ∣ f₀ := had hrf
    have haq : a ∣ liftLower q := had hrq
    rcases hf₀_irr.dvd_iff.mp haf with hu | hass
    · exact ha.not_isUnit hu
    · exact hf₀_ndvd (hass.dvd.trans haq)
  -- Helper properties for every minimal prime `ZP` of `(f₀, liftLower q)` hitting a mark of `Γ`!
  have hf₀_t_pos : 0 < (shape f₀).t := by change 0 < f₀.degreeOf 3; omega
  obtain ⟨hloc, _⟩ := Koala6978.Jet4.Descent.cutCycle_bounds_77 hf₀_irr hf₀_t_pos hf₀_ndvd
  have hprod_lt : (shape f₀).b * (shape (liftLower q)).b < K1.p := by
    have h1 : (shape f₀).b ≤ 93 := hf₀_box.1.trans hB_le
    have h2 : (shape (liftLower q)).b ≤ 93 :=
      (liftLower_box_78 (db := ⟨B_q, J_q, 0⟩) ⟨hB_q, hJ_q⟩).1.trans hB_le
    have : 93 * 93 < K1.p := by decide
    nlinarith
  have hZ_ht_len (ZP : Ideal GeoJets) (hz : (intersectionIdeal f₀ (liftLower q)).IsMinimalPrime ZP) :
      ZP.height = 2 ∧ cycleLength (intersectionIdeal f₀ (liftLower q)) ZP hz.isPrime < (K1.p : ℕ∞) := by
    refine ⟨?_, lt_of_le_of_lt (hloc ZP hz).2.2 (ENat.natCast_lt_natCast.mpr hprod_lt)⟩
    exact K1_13_6_1_2.pair_height
      (fun hz0 => hf₀_irr.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
      hrel_f0 hz
  have hfn_dvd : f₀ ∣ K1_13_6.flowNumerator f₀ (liftLower q) := by
    unfold K1_13_6.flowNumerator
    rw [show separant (liftLower q) = 0 from pderiv3_liftLower q, mul_zero, sub_zero]
    change f₀ ∣ separant f₀ * lowerFlow q
    rw [hc₀_eq]
    exact ⟨separant f₀ * c₀, mul_left_comm (separant f₀) f₀ c₀⟩
  -- Define `S_keep_all` (kept minimal primes hitting `Γ`), `S_keep` (non-continued kept), `Γ_keep`, `Γ_cont`, `Γ_nk`!
  let allMin := (intersectionIdeal f₀ (liftLower q)).minimalPrimesFinset
  let S_keep_all := allMin.filter fun ZP =>
    IsKeptSurface B ZP ∧ ∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))
  let S_keep := S_keep_all.filter fun ZP => toGeneric (K1_13_6.membershipTest f₀) ∉ ZP
  let Γ_keep (ZP : Ideal GeoJets) : Finset K1.K :=
    Γ.filter fun γ => ZP ≤ markIdeal (extend (s γ)) ∧
      ∀ C : K1_13_6_3.JetIdeal, K1_13_6_3.SimpleCut f₀ ZP C → ¬ C ≤ markIdeal (extend (s γ))
  let Γ_cont := Γ.filter fun γ =>
    ∃ ZP ∈ S_keep_all, ZP ≤ markIdeal (extend (s γ)) ∧
      (toGeneric (K1_13_6.membershipTest f₀) ∈ ZP ∨
        ∃ C : K1_13_6_3.JetIdeal, K1_13_6_3.SimpleCut f₀ ZP C ∧ C ≤ markIdeal (extend (s γ)))
  let Γ_nk := Γ.filter fun γ => ∀ ZP ∈ S_keep_all, ¬ (ZP ≤ markIdeal (extend (s γ)))
  have hZ_inv (ZP : Ideal GeoJets) (hZP : ZP ∈ S_keep_all) :
      Invariant f₀ ZP ∧ toGeneric (separant f₀) ∉ ZP ∧
      (intersectionIdeal f₀ (liftLower q)).IsMinimalPrime ZP := by
    obtain ⟨hZm, _, γ₀, hγ₀, hZγ₀⟩ := Finset.mem_filter.mp hZP
    have hz : (intersectionIdeal f₀ (liftLower q)).IsMinimalPrime ZP := Ideal.mem_minimalPrimesFinset.mp hZm
    have hsepZ : toGeneric (separant f₀) ∉ ZP := fun h =>
      (hf₀_on γ₀ hγ₀).2 (K1_13_6_1.mem_markIdeal.mp (hZγ₀ h))
    have hfZ : toGeneric f₀ ∈ ZP := hz.le (Ideal.subset_span (Set.mem_insert _ _))
    exact ⟨invariant_of_dvd_flowNumerator hz.isPrime hrel_f0 hfZ hsepZ hz (hZ_ht_len ZP hz).2 hfn_dvd,
      hsepZ, hz⟩
  have hS_good : ∀ ZP ∈ S_keep, IsKeptSurface B ZP ∧ Nonempty (GoodSurface2b hm ZP (Γ_keep ZP)) := by
    intro ZP hZP
    obtain ⟨hZa, hnoncont⟩ := Finset.mem_filter.mp hZP
    obtain ⟨_, hkept, _⟩ := Finset.mem_filter.mp hZa
    obtain ⟨hinv, hsepZ, hz⟩ := hZ_inv ZP hZa
    refine ⟨hkept, ⟨{
      hZ_prime := hz.isPrime
      hZ_ht := (hZ_ht_len ZP hz).1
      hΓ_sub := Finset.filter_subset _ _
      hΓ_on := fun γ hγ => (Finset.mem_filter.mp hγ).2.1
      F := f₀
      hF_irred := hf₀_irr
      hF_t := by change 1 ≤ f₀.degreeOf 3; omega
      hF_box := ⟨hf₀_box.1.trans (hB_le.trans (by decide)),
        hf₀_box.2.1.trans (by dsimp only; omega), hf₀_box.2.2.trans (by dsimp only; omega)⟩
      hF_mem := hz.le (Ideal.subset_span (Set.mem_insert _ _))
      hF_sep := hsepZ
      hF_inv := hinv
      hF_noncont := hnoncont
      hF_reg := fun γ hγ => (hf₀_on γ (Finset.mem_filter.mp hγ).1).2
      hF_noSimple := fun γ hγ => (Finset.mem_filter.mp hγ).2.2
    }⟩⟩
  have hΓ_nk_sub : Γ_nk ⊆ Γ := Finset.filter_subset _ Γ
  have hbkk := bkk_4cut_5D_gen (hm.mono hΓ_nk_sub)
    f₀ hf₀_irr hf₀_t_pos
    (p := ⟨B_q, J_q + 1, 1⟩) ⟨by dsimp only; omega, by dsimp only; omega⟩ le_rfl hf₀_box
    (fun γ hγ => (hf₀_on γ (hΓ_nk_sub hγ)).1)
    (fun γ hγ => (hf₀_on γ (hΓ_nk_sub hγ)).2)
    (liftLower q) hf₀_ndvd
    (q₁ := ⟨B_q, J_q, 0⟩) (by dsimp only; omega)
    (liftLower_box_78 (db := ⟨B_q, J_q, 0⟩) ⟨hB_q, hJ_q⟩)
    (l₁ := 1) le_rfl
    (fun γ hγ => orderAt_one_of_atJet_eq_zero (by rw [eval_liftLower]; exact (hreg γ (hΓ_nk_sub hγ)).1))
    S_keep_all
    (fun γ hγ ZP hZP => (Finset.mem_filter.mp hγ).2 ZP hZP)
    (q₃ := B.box) B.box_ch
    (l_Z := B.shift + 1) (by omega)
    (fun ZP hZm hnotS _ => by
      have hz : (intersectionIdeal f₀ (liftLower q)).IsMinimalPrime ZP := Ideal.mem_minimalPrimesFinset.mp hZm
      obtain ⟨hZht, hlen_lt⟩ := hZ_ht_len ZP hz
      by_cases hhit : ∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))
      · have hnotK : ¬ IsKeptSurface B ZP := fun hk => hnotS (Finset.mem_filter.mpr ⟨hZm, hk, hhit⟩)
        obtain ⟨Q_Z, hQbox, hQnot, hQord⟩ := not_isKeptSurface_cut B hz.isPrime hZht
          (cycleLength_comap_map_lt_p hz hlen_lt) hnotK
        exact ⟨Q_Z, hQbox, hQnot, fun γ hγ _ => hQord γ (Finset.mem_filter.mp hγ).1⟩
      · refine ⟨1, ⟨by simp [shape], by simp [shape, indexDegree], by simp [shape]⟩, ?_, fun γ hγ hZγ => ?_⟩
        · change MvPolynomial.map K1_13_6.genericCoeffs 1 ∉ ZP
          rw [map_one]; exact Ideal.IsPrime.one_notMem hz.isPrime
        · exact (hhit ⟨γ, (Finset.mem_filter.mp hγ).1, hZγ⟩).elim)
    (denom := B.shift + 1) (by omega)
    (Or.inl fun ZP hZm _ _ => by
      intro α hα
      have hα0 : α = 0 := by
        ext i; by_contra hi
        have hmem_s : i ∈ α.support := Finsupp.mem_support_iff.mpr hi
        have hsum : α i ≤ α.sum (fun _ c => c) :=
          Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hmem_s
        have : 0 < α i := Nat.pos_of_ne_zero hi; omega
      subst hα0; rw [Koala6978.Jet4.AlgGeo.hasseDeriv_zero]
      exact (Ideal.mem_minimalPrimesFinset.mp hZm).le (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    false (fun h => by cases h)
  refine ⟨f₀, S_keep, Γ_keep, Γ_cont, Γ_nk, hf₀_irr, hf₀_t1, hf₀_box,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), hS_good,
    Finset.filter_subset _ _, fun γ hγ => ?_, Finset.filter_subset _ _, fun γ hγ => ?_, ?_⟩
  · obtain ⟨hγΓ, ZP, hZa, hZγ, hcase⟩ := Finset.mem_filter.mp hγ
    obtain ⟨hinv, _, _⟩ := hZ_inv ZP hZa
    exact ⟨ZP, (Finset.mem_filter.mp hZa).1, hinv, hZγ, (hf₀_on γ hγΓ).2, hcase⟩
  · by_cases hhit : ∃ ZP ∈ S_keep_all, ZP ≤ markIdeal (extend (s γ))
    · obtain ⟨ZP, hZa, hZγ⟩ := hhit
      by_cases hcont : toGeneric (K1_13_6.membershipTest f₀) ∈ ZP ∨
          ∃ C : K1_13_6_3.JetIdeal, K1_13_6_3.SimpleCut f₀ ZP C ∧ C ≤ markIdeal (extend (s γ))
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hγ, ZP, hZa, hZγ, hcont⟩))
      · push Not at hcont
        exact Or.inl ⟨ZP, Finset.mem_filter.mpr ⟨hZa, hcont.1⟩,
          Finset.mem_filter.mpr ⟨hγ, hZγ, hcont.2⟩⟩
    · push Not at hhit
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hγ, hhit⟩))
  · simpa only [Bool.false_eq_true, ↓reduceIte] using hbkk

end Row123Handlers

/-! ## Section 2B: General `Row 2` / Singular `Row 3` (`row2_count_77_gen`) and General Continued-Marks (`continued_marks_bound_gen_77`) -/

section Row2Gen77

open Polynomial Finset MvPolynomial UniqueFactorizationMonoid
open P3 (I K node)
open K1_13 (Geom Row embed extend atJet indexDegree taylorLength)
open K1_13_5 (RegularAt NodeCapacity NodeFamily)
open K1_13_5_3 (CenterField toCenter constants center chart plane marked toCenter_inj
  marked_injective aeval_plane plane_ne_zero plane_prime chart_degree chart_top
  degreeOf_le_index mem_capped capped_cut_card eval_at_center specialization_flatten flatten)
open PolynomialDifferential
open scoped BigOperators Polynomial

private theorem nodeFamily_count_77 {w Γ s} (C : NodeFamily w Γ s) (h : Messages6977 w Γ s) :
    incidenceGap6977 * C.labels.card ≤ errors6977 * C.totalCap + incidenceGap6977 * C.n := by
  classical
  calc
    incidenceGap6977 * C.labels.card ≤ incidenceGap6977 * ∑ i, (C.part i).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i, incidenceGap6977 * (C.part i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ i, (errors6977 * C.cap i + incidenceGap6977) :=
      Finset.sum_le_sum fun i _ =>
        Koala6978.Jet4.Descent.nodeCapacity_count_77 (h.mono (C.sub i)) (C.localCapacity i)
    _ = errors6977 * C.totalCap + incidenceGap6977 * C.n := by
      simp [NodeFamily.totalCap, Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]

abbrev firstExp77 : ℕ := 2 * taylorLength - 5

def firstChartTotal77 (B : ℕ) : ℕ := 1 + firstExp77 * (B - 1)

def firstChartTop77 (B J : ℕ) : ℕ :=
  min (firstChartTotal77 B) (firstExp77 * (J - 1) + taylorLength - 1)

def firstMixedBudget77 (B J : ℕ) : ℕ :=
  B * firstChartTop77 B J + J * (firstChartTotal77 B - firstChartTop77 B J)

private theorem exponent_sufficient_77 :
    TaylorExponentSufficient 1 taylorLength firstExp77 :=
  taylorExponentSufficient_firstOrder_tight 133671

private theorem chart_cut_agreement_77 {f : Row 2} {S : Polynomial Geom} (hS : RegularAt 1 f S)
    (hD : S.natDegree ≤ 133671) (x y : Geom) :
    MvPolynomial.aeval (marked S)
      (taylorAgreementEquation center (chart f) taylorLength firstExp77 (constants x) (constants y))
      = 0 ↔ S.eval x = y := by
  have hsol : differentialSpecialization (chart f) (S.map constants) = 0 := by
    rw [chart, ← map_differentialSpecialization, specialization_flatten, hS.1, Polynomial.map_zero]
  have hsf : differentialSpecialization (PolynomialDifferential.separant (flatten f) 1) S ≠ 0 := by
    change differentialSpecialization
      (MvPolynomial.pderiv (some 1) ((MvPolynomial.optionEquivRight Geom (Fin 2)).symm f)) S ≠ 0
    rw [← MvPolynomial.optionEquivRight_symm_pderiv]
    exact (specialization_flatten (MvPolynomial.pderiv 1 f) S).substr hS.2
  have hsep : jetEvaluation (PolynomialDifferential.separant (chart f) (Fin.last 1))
      center (marked S) ≠ 0 := by
    change jetEvaluation (PolynomialDifferential.separant (chart f) 1) center (marked S) ≠ 0
    rw [marked, ← eval_differentialSpecialization, chart, ← map_separant,
      ← map_differentialSpecialization, eval_at_center]
    exact fun he => hsf (toCenter_inj (he.trans (map_zero _).symm))
  have hdeg : (S.map constants).degree < (taylorLength : WithBot ℕ) := by
    have hb : (S.map constants).natDegree ≤ 133671 := Polynomial.natDegree_map_le.trans hD
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hb)
  have _ : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
  have _ : CharP CenterField K1.p := charP_of_injective_ringHom constants.injective K1.p
  have hpiv : ∀ i : ℕ, 1 < i → i < taylorLength → (i.choose 1 : CenterField) ≠ 0 := by
    intro i hi ht
    rw [Nat.choose_one_right]
    intro hz
    have hp := Nat.le_of_dvd (by omega : 0 < i)
      ((CharP.cast_eq_zero_iff CenterField K1.p i).mp hz)
    change 0x7f000001 ≤ i at hp
    change i < 133672 at ht
    omega
  rw [taylorAgreementEquation_eq_zero_iff center (chart f) exponent_sufficient_77 (marked S)
      (by rwa [aeval_initialJetSeparant]) (constants x) (constants y)]
  rw [marked, rationalTaylorPolynomial_polynomialJet center (chart f) (S.map constants)
    hsol hsep hdeg hpiv, Polynomial.eval_map_apply, constants.injective.eq_iff]

private theorem plane_capped_77 (f : Row 2) :
    plane f ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      f.totalDegree (indexDegree f) := by
  intro m hm
  have hf := MvPolynomial.support_map_subset toCenter f hm
  exact ⟨MvPolynomial.le_totalDegree hf,
    (MvPolynomial.monomial_le_degreeOf 1 hf).trans (degreeOf_le_index f)⟩

private def firstNodeCut77 (w : I → K) (f : Row 2) (i : I) : MvPolynomial (Fin 2) CenterField :=
  taylorAgreementEquation center (chart f) taylorLength firstExp77
    (constants (embed (node i))) (constants (embed (w i)))

private theorem firstNodeCut77_capped {B J : ℕ} (w : I → K) (f : Row 2)
    (hB : f.totalDegree ≤ B) (hJ : indexDegree f ≤ J) (i : I) :
    firstNodeCut77 w f i ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      (firstChartTotal77 B) (firstChartTop77 B J) := by
  have ht : (firstNodeCut77 w f i).totalDegree ≤ firstChartTotal77 B := by
    refine (totalDegree_taylorAgreementEquation_le center (chart f)
      exponent_sufficient_77 _ _).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_left firstExp77
      (Nat.sub_le_sub_right ((chart_degree f).trans hB) 1)) 1
  refine mem_capped _ ht (le_min ((MvPolynomial.degreeOf_le_totalDegree _ _).trans ht) ?_)
  exact degreeOf_taylorAgreementEquation_firstOrder_le center (chart f) J
    taylorLength firstExp77 exponent_sufficient_77
    ((chart_top f).trans ((degreeOf_le_index f).trans hJ)) _ _

private theorem firstNodeCut77_vanishes {w : I → K} {f : Row 2} {S : Polynomial K}
    (hreg : RegularAt 1 f (extend S)) (hD : S.natDegree ≤ Koala6978.Jet4.Descent.bankDegree6977) (i : I) :
    MvPolynomial.aeval (marked (extend S)) (firstNodeCut77 w f i) = 0 ↔
      S.eval (node i) = w i := by
  have hD' : (extend S).natDegree ≤ 133671 :=
    (Polynomial.natDegree_map_le.trans hD).trans (by decide)
  rw [firstNodeCut77, chart_cut_agreement_77 hreg hD',
    Polynomial.eval_map_apply, embed.injective.eq_iff]

private theorem first_factor_capacity_77 {B J : ℕ} {w Γ s} (h : Messages6977 w Γ s)
    (f : Row 2) (hf : Irreducible f) (hp : 0 < f.degreeOf 1)
    (hB : f.totalDegree ≤ B) (hJ : indexDegree f ≤ J)
    (hreg : ∀ γ ∈ Γ, RegularAt 1 f (extend (s γ))) :
    NodeCapacity w Γ s
      (MvPolynomial.cappedDegreeMixedVolume f.totalDegree (indexDegree f)
        (firstChartTotal77 B) (firstChartTop77 B J)) := by
  classical
  let P := Ideal.span {plane f}
  let x (γ : K) := marked (extend (s γ))
  have hx : Set.InjOn x (Γ : Set K) := fun γ hγ η hη heq =>
    h.distinct hγ hη (Polynomial.map_injective embed embed.injective (marked_injective heq))
  have hxg : ∀ γ ∈ Γ, MvPolynomial.aeval (x γ) (plane f) = 0 := fun γ hγ => by
    change MvPolynomial.aeval (marked (extend (s γ))) (plane f) = 0
    rw [aeval_plane, (hreg γ hγ).1, map_zero]
  have hxe (γ : K) (hγ : γ ∈ Γ) (i : I) :
      MvPolynomial.aeval (x γ) (firstNodeCut77 w f i) = 0 ↔ (s γ).eval (node i) = w i :=
    firstNodeCut77_vanishes (hreg γ hγ) (h.degree γ hγ) i
  have hct_pos : 0 < firstChartTotal77 B := by unfold firstChartTotal77; omega
  have htop_pos : 0 < firstChartTop77 B J := by
    unfold firstChartTop77 firstChartTotal77 firstExp77
    change 0 < min (1 + (2 * 133672 - 5) * (B - 1)) ((2 * 133672 - 5) * (J - 1) + 133672 - 1)
    omega
  refine ⟨Finset.univ.filter (fun i => firstNodeCut77 w f i ∈ P), ?_, ?_⟩
  · intro i hi γ hγ
    apply (hxe γ hγ i).mp
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Finset.mem_filter.mp hi).2
    rw [hq, map_mul, hxg γ hγ, zero_mul]
  · intro i hi
    have hi' : firstNodeCut77 w f i ∉ P := fun hh =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    let hits := Γ.filter fun γ => (s γ).eval (node i) = w i
    have hh : (hits.image x).card ≤ _ :=
      capped_cut_card hct_pos htop_pos
        (plane_ne_zero hf.ne_zero) (plane_prime hf hp)
        (plane_capped_77 f) (firstNodeCut77_capped w f hB hJ i) hi' (hits.image x) (by
          intro z hz
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hγ
          exact ⟨hxg γ hm, (hxe γ hm i).mpr hh⟩)
    rwa [Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hh

private def firstView77 : Row 2 ≃ₐ[Polynomial Geom] Polynomial (Row 1) :=
  (renameEquiv (Polynomial Geom) finSuccEquivLast).trans (optionEquivLeft (Polynomial Geom) (Fin 1))

private abbrev valueView77 : Row 1 ≃ₐ[Polynomial Geom] Polynomial (Polynomial Geom) :=
  uniqueAlgEquiv (Polynomial Geom) (Fin 1)

private theorem firstView77_degree (f : Row 2) : (firstView77 f).natDegree = f.degreeOf 1 := by
  change (optionEquivLeft _ _ (rename finSuccEquivLast f)).natDegree = f.degreeOf 1
  rw [natDegree_optionEquivLeft]
  exact degreeOf_rename_of_injective finSuccEquivLast.injective (Fin.last 1)

private theorem firstView77_pderiv (f : Row 2) :
    firstView77 (pderiv 1 f) = (firstView77 f).derivative := by
  change optionEquivLeft _ _ (rename finSuccEquivLast (pderiv 1 f)) =
    (optionEquivLeft _ _ (rename finSuccEquivLast f)).derivative
  rw [← pderiv_rename finSuccEquivLast.injective,
    show finSuccEquivLast (1 : Fin 2) = none from finSuccEquivLast_last,
    optionEquivLeft_pderiv_none]

private theorem valueView77_eval (g : Row 1) (S : Polynomial Geom) :
    (valueView77 g).eval S = MvPolynomial.eval (K1_13.jet S) g := by
  have h := eval₂_uniqueAlgEquiv (f := g) (φ := RingHom.id (Polynomial Geom)) (a := K1_13.jet S)
  have hzero : K1_13.jet S (default : Fin 1) = S := by
    change Polynomial.hasseDeriv 0 S = S; simp
  simpa only [Polynomial.eval₂_id, MvPolynomial.eval₂_id, hzero] using h

private theorem firstView77_eval (f : Row 2) (S : Polynomial Geom) :
    ((firstView77 f).map (MvPolynomial.eval (K1_13.jet S))).eval (K1_13.jet S (1 : Fin 2)) =
      atJet f S := by
  rw [firstView77, AlgEquiv.trans_apply, renameEquiv_apply, ← optionEquivLeft_elim_eval,
    eval_rename, atJet]
  apply congrArg (fun x : Fin 2 → Polynomial Geom => MvPolynomial.eval x f)
  funext i; fin_cases i <;> rfl

private theorem valueView77_degree_le (g : Row 1) : (valueView77 g).natDegree ≤ g.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [valueView77, coeff_uniqueAlgEquiv]
  by_contra hn
  have h := le_totalDegree (mem_support_iff.mpr hn)
  change (Finsupp.single (default : Fin 1) k).degree ≤ g.totalDegree at h
  rw [Finsupp.degree_single] at h
  exact (not_le_of_gt hk) h

private theorem firstView77_coeff_bound (f : Row 2) (k : ℕ) (hk : k ≤ f.totalDegree) :
    k + (valueView77 ((firstView77 f).coeff k)).natDegree ≤ f.totalDegree := by
  change k + (valueView77 ((optionEquivLeft _ _ (rename finSuccEquivLast f)).coeff k)).natDegree ≤ _
  have hdeg : (rename finSuccEquivLast f).totalDegree = f.totalDegree :=
    totalDegree_renameEquiv finSuccEquivLast f
  have hh := totalDegree_coeff_optionEquivLeft_add_le (Polynomial Geom) (Fin 1)
    (rename finSuccEquivLast f) k (by rw [hdeg]; exact hk)
  rw [hdeg] at hh
  exact (Nat.add_le_add_left (valueView77_degree_le _) _).trans (by simpa [add_comm] using hh)

private def eliminant77 (f : Row 2) : Polynomial (Polynomial Geom) :=
  let A := firstView77 f
  if 0 < A.natDegree then
    valueView77 (A.resultant A.derivative A.natDegree (A.natDegree - 1))
  else valueView77 (A.coeff 0)

private theorem eliminant77_spec {B : ℕ} (hB2 : 2 ≤ B) (hBp : B < K1.p)
    (f : Row 2) (hf : Irreducible f) (hb : f.totalDegree ≤ B) :
    eliminant77 f ≠ 0 ∧ (eliminant77 f).natDegree ≤ f.totalDegree * (B - 1) ∧
      ∀ S : Polynomial Geom, atJet f S = 0 → (eliminant77 f).eval S = 0 ∨
        (0 < f.degreeOf 1 ∧ RegularAt 1 f S) := by
  let A := firstView77 f
  let c := A.natDegree
  let b := f.totalDegree
  have hcb : c ≤ b := (firstView77_degree f).le.trans (f.degreeOf_le_totalDegree 1)
  have hAb : A ≠ 0 := (map_ne_zero_iff _ firstView77.injective).mpr hf.ne_zero
  by_cases hc : 0 < c
  · let R := A.resultant A.derivative c (c - 1)
    have hform : eliminant77 f = valueView77 R := ite_eq_left hc
    have hcast : (c : Row 1) ≠ 0 := by
      have _ : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
      have _ : CharP (Polynomial Geom) K1.p :=
        charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
      have _ : CharP (Row 1) K1.p :=
        charP_of_injective_ringHom (MvPolynomial.C_injective (σ := Fin 1) (R := Polynomial Geom)) K1.p
      intro h
      have hp : K1.p ∣ c := (CharP.cast_eq_zero_iff (Row 1) K1.p c).mp h
      exact (not_le_of_gt (hcb.trans_lt (hb.trans_lt hBp))) (Nat.le_of_dvd hc hp)
    have hder : A.derivative ≠ 0 := by
      intro h
      have hz := congrArg (fun P : Polynomial (Row 1) => P.coeff (c - 1)) h
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hc, Polynomial.coeff_zero] at hz
      have hnat : (((c - 1 : ℕ) : Row 1) + 1) = (c : Row 1) := calc
        _ = ((c - 1 + 1 : ℕ) : Row 1) := by rw [Nat.cast_add, Nat.cast_one]
        _ = _ := congrArg (fun k : ℕ => (k : Row 1)) (Nat.sub_add_cancel hc)
      rw [hnat] at hz
      change A.leadingCoeff * (c : Row 1) = 0 at hz
      exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hAb) hcast) hz
    have hR : R ≠ 0 :=
      Polynomial.resultant_derivative_ne_zero_of_irreducible A (hf.map firstView77) hder
    have hdeg : (valueView77 R).natDegree + c ^ 2 ≤ (2 * c - 1) * b := by
      let B' := A.map valueView77.toRingHom
      have h := Polynomial.natDegree_resultant_derivative_padded_add_sq_le B' c b (by
        intro k hk
        rw [Polynomial.coeff_map]
        exact firstView77_coeff_bound f k (hk.trans hcb))
      dsimp only [B'] at h
      rw [Polynomial.derivative_map, Polynomial.resultant_map_map] at h
      exact h
    have hbudget : (valueView77 R).natDegree ≤ b * (b - 1) := by
      have hbpos : 1 ≤ b := hc.trans_le hcb
      have hcpos : 1 ≤ 2 * c := by omega
      zify [hbpos, hcpos] at hdeg ⊢
      nlinarith [sq_nonneg ((b : ℤ) - (c : ℤ))]
    refine ⟨by rw [hform]; exact (map_ne_zero_iff _ valueView77.injective).mpr hR, ?_, ?_⟩
    · rw [hform]
      exact hbudget.trans (Nat.mul_le_mul_left b (Nat.sub_le_sub_right hb 1))
    · intro S hS
      by_cases hS' : atJet (pderiv 1 f) S = 0
      · left
        rw [hform, valueView77_eval]
        exact Polynomial.map_resultant_eq_zero_of_common_root (MvPolynomial.eval (K1_13.jet S))
          A A.derivative le_rfl (Polynomial.natDegree_derivative_le A) (Or.inl hc.ne')
          (K1_13.jet S (1 : Fin 2)) ((firstView77_eval f S).trans hS) (by
            rw [show A.derivative = firstView77 (pderiv 1 f) from (firstView77_pderiv f).symm]
            exact (firstView77_eval _ S).trans hS')
      · exact Or.inr ⟨(firstView77_degree f) ▸ hc, hS, hS'⟩
  · have hform : eliminant77 f = valueView77 (A.coeff 0) := ite_eq_right hc
    have hAc : A = Polynomial.C (A.coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero (Nat.eq_zero_of_not_pos hc).le
    have hA0 : A.coeff 0 ≠ 0 := fun h => hAb (by simpa [h] using hAc)
    refine ⟨by rw [hform]; exact (map_ne_zero_iff _ valueView77.injective).mpr hA0, ?_, ?_⟩
    · rw [hform]
      have h := firstView77_coeff_bound f 0 (Nat.zero_le _)
      exact (by simpa using h : (valueView77 (A.coeff 0)).natDegree ≤ b).trans
        (by simpa using Nat.mul_le_mul_left b (by omega : 1 ≤ B - 1))
    · intro S hS
      left
      have h := (firstView77_eval f S).trans hS
      change (A.map _).eval _ = 0 at h
      conv at h => lhs; rw [hAc]
      rw [hform, valueView77_eval]
      simpa only [Polynomial.map_C, Polynomial.eval_C] using h

private theorem roots_card_le_77 {w Γ s} (h : Messages6977 w Γ s)
    (u : Polynomial (Polynomial Geom)) (hu : u ≠ 0)
    (hr : ∀ γ ∈ Γ, u.eval (extend (s γ)) = 0) :
    Γ.card ≤ u.natDegree := by
  classical
  let a : K → Polynomial Geom := fun γ => extend (s γ)
  have hinj : Set.InjOn a (Γ : Set K) :=
    fun _ hx _ hy heq => h.distinct hx hy (Polynomial.map_injective embed embed.injective heq)
  have hb : (Γ.image a).card ≤ u.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro b hb
    change b ∈ Γ.image a at hb
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
    exact (Polynomial.mem_roots hu).mpr (hr γ hγ)
  rwa [Finset.card_image_of_injOn hinj] at hb

/-- **General `Row 2` bound for ANY `2 ≤ B < K1.p` and ANY `J` (`0` `x`-degree hypothesis!).** -/
theorem row2_count_77_gen {B J : ℕ} (hB2 : 2 ≤ B) (hBp : B < K1.p)
    {w Γ s} (h : Messages6977 w Γ s)
    (q : Row 2) (hq : q ≠ 0) (hb : q.totalDegree ≤ B) (hj : indexDegree q ≤ J)
    (hr : ∀ γ ∈ Γ, atJet q (extend (s γ)) = 0) :
    incidenceGap6977 * Γ.card ≤ errors6977 * firstMixedBudget77 B J + incidenceGap6977 * (B * B) := by
  classical
  let _ : StrongNormalizationMonoid (Row 2) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let M := normalizedFactors q
  let A := M.toFinset
  let T := A.filter fun g => 0 < g.degreeOf 1
  let n := Fintype.card ↥T
  let e : Fin n ≃ ↥T := (Fintype.equivFin ↥T).symm
  let f : Fin n → Row 2 := fun i => (e i).val
  have hA : ∀ g ∈ A, Irreducible g := fun g hg =>
    irreducible_of_normalized_factor g (Multiset.mem_toFinset.mp hg)
  have hdiv : (∏ g ∈ A, g) ∣ q :=
    (Multiset.toFinset_prod_dvd_prod M).trans (prod_normalizedFactors hq).dvd
  have hcap : (∑ g ∈ A, g.totalDegree) ≤ B := by
    have hh := sum_weightedTotalDegree_le_of_prod_dvd (1 : Fin 2 → ℕ) A id hq hdiv
    simp only [id_eq, weightedTotalDegree_one] at hh
    exact hh.trans hb
  have hfactor : ∀ i, f i ∈ A ∧ 0 < (f i).degreeOf 1 := fun i =>
    Finset.mem_filter.mp (e i).property
  have hfdiv : (∏ i, f i) ∣ q := by
    rw [show (∏ i, f i) = ∏ g : ↥T, id g.val from e.prod_comp Subtype.val,
      Finset.prod_coe_sort T id]
    exact (Finset.prod_dvd_prod_of_subset T A id (Finset.filter_subset _ _)).trans hdiv
  have hftot : (∑ i, (f i).totalDegree) ≤ B := by
    have hh := sum_weightedTotalDegree_le_of_prod_dvd (1 : Fin 2 → ℕ) Finset.univ f hq hfdiv
    simp only [weightedTotalDegree_one] at hh
    exact hh.trans hb
  have hfidx : (∑ i, indexDegree (f i)) ≤ J := by
    have hh := sum_weightedTotalDegree_le_of_prod_dvd (fun i : Fin 2 => i.val)
      Finset.univ f hq hfdiv
    simp only [← K1_13_1.indexDegree_eq] at hh
    exact hh.trans hj
  have hspec (g : Row 2) (hg : g ∈ A) :=
    eliminant77_spec hB2 hBp g (hA g hg)
      ((Finset.single_le_sum (fun x _ => Nat.zero_le x.totalDegree) hg).trans hcap)
  let u := ∏ g ∈ A, eliminant77 g
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g hg => (hspec g hg).1
  have hudeg : u.natDegree ≤ B * (B - 1) := calc
    u.natDegree ≤ ∑ g ∈ A, (eliminant77 g).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ g ∈ A, g.totalDegree * (B - 1) := Finset.sum_le_sum fun g hg => (hspec g hg).2.1
    _ ≤ B * (B - 1) := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hcap
  let ordinary := Γ.filter fun γ => u.eval (extend (s γ)) = 0
  let regular := Γ.filter fun γ => ∃ i, RegularAt 1 (f i) (extend (s γ))
  have hr₀ : ordinary.card ≤ B * (B - 1) :=
    (roots_card_le_77 (h.mono (Finset.filter_subset _ _)) u hu
      (fun _ hγ => (Finset.mem_filter.mp hγ).2)).trans hudeg
  let regSub := Finset.filter_subset (fun γ => ∃ i, RegularAt 1 (f i) (extend (s γ))) Γ
  let part (i : Fin n) := regular.filter fun γ => RegularAt 1 (f i) (extend (s γ))
  let cap (i : Fin n) := MvPolynomial.cappedDegreeMixedVolume (f i).totalDegree (indexDegree (f i))
    (firstChartTotal77 B) (firstChartTop77 B J)
  let C : NodeFamily w regular s := {
    n := n
    part := part
    cap := cap
    sub := fun _ => Finset.filter_subset _ _
    localCapacity := fun i =>
      first_factor_capacity_77 (h.mono ((Finset.filter_subset _ _).trans regSub))
        (f i) (hA _ (hfactor i).1) (hfactor i).2
        ((Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hftot)
        ((Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hfidx)
        (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  }
  have hCcov : regular ⊆ C.labels := by
    intro γ hγ
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hγ).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hγ, hi⟩⟩
  have hCn : C.n ≤ B := calc
    n = ∑ _i : Fin n, 1 := by simp
    _ ≤ ∑ i, (f i).totalDegree := Finset.sum_le_sum fun i _ =>
      (Nat.succ_le_of_lt (hfactor i).2).trans (MvPolynomial.degreeOf_le_totalDegree _ _)
    _ ≤ B := hftot
  have hCcap : C.totalCap ≤ firstMixedBudget77 B J := by
    change (∑ i, cap i) ≤ firstMixedBudget77 B J
    simp only [cap, MvPolynomial.cappedDegreeMixedVolume, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hftot) (Nat.mul_le_mul_right _ hfidx)
  have hr₁ : incidenceGap6977 * regular.card ≤
      errors6977 * firstMixedBudget77 B J + incidenceGap6977 * B := by
    have hnf := (Nat.mul_le_mul_left _ (Finset.card_le_card hCcov)).trans
      (nodeFamily_count_77 C (h.mono regSub))
    exact hnf.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hCcap) (Nat.mul_le_mul_left _ hCn))
  have covers : Γ ⊆ ordinary ∪ regular := by
    intro γ hγ
    have hroot : MvPolynomial.eval (K1_13.jet (extend (s γ))) M.prod = 0 := by
      have hd := map_dvd (MvPolynomial.eval (K1_13.jet (extend (s γ))))
        (prod_normalizedFactors hq).symm.dvd
      change atJet q (extend (s γ)) ∣ _ at hd
      rwa [hr γ hγ, zero_dvd_iff] at hd
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hroot
    obtain ⟨g, hgM, hgS⟩ := hroot
    have hgA : g ∈ A := Multiset.mem_toFinset.mpr hgM
    rcases (hspec g hgA).2.2 _ hgS with hzero | ⟨hpos, hreg⟩
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hγ, ?_⟩
      change Polynomial.evalRingHom (extend (s γ)) u = 0
      rw [show u = ∏ g ∈ A, eliminant77 g from rfl, map_prod]
      exact Finset.prod_eq_zero_iff.mpr ⟨g, hgA, hzero⟩
    · apply Finset.mem_union_right
      let j := e.symm ⟨g, Finset.mem_filter.mpr ⟨hgA, hpos⟩⟩
      have hj' : f j = g := congrArg Subtype.val (e.apply_symm_apply _)
      exact Finset.mem_filter.mpr ⟨hγ, j, hj' ▸ hreg⟩
  have htot := (Finset.card_le_card covers).trans (Finset.card_union_le _ _)
  have hBB : B * (B - 1) + B = B * B := by
    calc B * (B - 1) + B = B * (B - 1) + B * 1 := by rw [Nat.mul_one]
      _ = B * (B - 1 + 1) := by rw [← Nat.mul_add]
      _ = B * B := by rw [Nat.sub_add_cancel (by omega)]
  have h0 : incidenceGap6977 * ordinary.card ≤ incidenceGap6977 * (B * (B - 1)) :=
    Nat.mul_le_mul_left _ hr₀
  calc
    incidenceGap6977 * Γ.card ≤ incidenceGap6977 * (ordinary.card + regular.card) :=
      Nat.mul_le_mul_left _ htot
    _ = incidenceGap6977 * ordinary.card + incidenceGap6977 * regular.card := Nat.mul_add ..
    _ ≤ incidenceGap6977 * (B * (B - 1)) +
        (errors6977 * firstMixedBudget77 B J + incidenceGap6977 * B) :=
      Nat.add_le_add h0 hr₁
    _ = errors6977 * firstMixedBudget77 B J + incidenceGap6977 * (B * (B - 1) + B) := by ring
    _ = _ := by rw [hBB]

/-- **Simultaneous Singular `Row 3` Bound (`row3_singular_all_bound_77`):**
    For ANY finite set `Q_set` of irreducible `Row 3` polynomials (`0 < q.degreeOf 2`) with
    `∑ q.totalDegree ≤ B`, `∑ indexDegree q ≤ J` (`2 ≤ B * J < K1.p`), ALL singular marks
    across ALL `q ∈ Q_set` (`∃ q ∈ Q_set, atJet q S = 0 ∧ atJet (pderiv 2 q) S = 0`) vanish on
    `E_all := ∏ q ∈ Q_set, K1_13_5_1.elimination q` (`b ≤ B * J, j ≤ J * J / 2`)! -/
theorem row3_singular_all_bound_77 {B J : ℕ} (hBJ2 : 2 ≤ B * J) (hBJp : B * J < K1.p)
    (hBp : B < K1.p)
    {w Γ s} (h : Messages6977 w Γ s)
    (Q_set : Finset (Row 3))
    (hQ_irred : ∀ q ∈ Q_set, Irreducible q)
    (hQ_pos : ∀ q ∈ Q_set, 0 < q.degreeOf 2)
    (hB_sum : ∑ q ∈ Q_set, q.totalDegree ≤ B)
    (hJ_sum : ∑ q ∈ Q_set, indexDegree q ≤ J)
    (hsing : ∀ γ ∈ Γ, ∃ q ∈ Q_set,
      atJet q (extend (s γ)) = 0 ∧ atJet (MvPolynomial.pderiv 2 q) (extend (s γ)) = 0) :
    incidenceGap6977 * Γ.card ≤
      errors6977 * firstMixedBudget77 (B * J) (J * J / 2) + incidenceGap6977 * ((B * J) * (B * J)) := by
  classical
  let E : Row 2 := ∏ q ∈ Q_set, K1_13_5_1.elimination q
  have hq_deg_lt (q : Row 3) (hq : q ∈ Q_set) : (K1_13_5_1.view (r := 2) q).natDegree < K1.p := by
    rw [K1_13_5_1.view_degree]
    have hle : q.totalDegree ≤ B :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq).trans hB_sum
    exact ((q.degreeOf_le_totalDegree 2).trans hle).trans_lt hBp
  have hE_ne : E ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
    K1_13_5_1.elimination_ne_zero (hQ_irred q hq) (hq_deg_lt q hq)
  have hq_2c (q : Row 3) : 2 * q.degreeOf 2 ≤ indexDegree q := by
    have hview : (K1_13_5_1.view (r := 2) q).natDegree = q.degreeOf 2 := K1_13_5_1.view_degree q
    have hw := K1_13_5_1.view_coeff_weight (r := 2) (fun i : Fin 3 => i.val) q
      (K1_13_5_1.view (r := 2) q).natDegree le_rfl
    rw [← K1_13_1.indexDegree_eq] at hw
    have hlast : (Fin.last 2 : Fin 3).val = 2 := rfl
    rw [hview, hlast] at hw; omega
  have hE_b : E.totalDegree ≤ B * J := by
    have hprod_le : E.totalDegree ≤ ∑ q ∈ Q_set, (K1_13_5_1.elimination q).totalDegree := by
      rw [← MvPolynomial.weightedTotalDegree_one]
      have h1 := MvPolynomial.weightedTotalDegree_prod (1 : Fin 2 → ℕ) Q_set
        (fun q => K1_13_5_1.elimination q)
        (fun q hq => K1_13_5_1.elimination_ne_zero (hQ_irred q hq) (hq_deg_lt q hq))
      simpa only [MvPolynomial.weightedTotalDegree_one] using h1.le
    refine hprod_le.trans ?_
    have hterm : ∀ q ∈ Q_set, (K1_13_5_1.elimination q).totalDegree ≤ q.totalDegree * indexDegree q := by
      intro q hq
      have hcpos : 0 < (K1_13_5_1.view (r := 2) q).natDegree := by
        rw [K1_13_5_1.view_degree]; exact hQ_pos q hq
      have hw := K1_13_5_1.elimination_weight_positive (1 : Fin 3 → ℕ) q hcpos
      simp only [Pi.one_apply, MvPolynomial.weightedTotalDegree_one] at hw
      rw [show (fun _ : Fin 2 => (1 : ℕ)) = (1 : Fin 2 → ℕ) from rfl, MvPolynomial.weightedTotalDegree_one] at hw
      have h2c : 2 * (K1_13_5_1.view (r := 2) q).natDegree ≤ indexDegree q := by
        rw [K1_13_5_1.view_degree]; exact hq_2c q
      have hle1 : (K1_13_5_1.elimination q).totalDegree ≤
          (2 * (K1_13_5_1.view (r := 2) q).natDegree - 1) * q.totalDegree := by omega
      exact hle1.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
    have hsum1 : ∑ q ∈ Q_set, (K1_13_5_1.elimination q).totalDegree ≤
        ∑ q ∈ Q_set, q.totalDegree * indexDegree q := Finset.sum_le_sum hterm
    have hsum2 : ∑ q ∈ Q_set, q.totalDegree * indexDegree q ≤
        (∑ q ∈ Q_set, q.totalDegree) * (∑ q ∈ Q_set, indexDegree q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq => ?_
      exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq)
    exact (hsum1.trans hsum2).trans (Nat.mul_le_mul hB_sum hJ_sum)
  have hE_j : indexDegree E ≤ J * J / 2 := by
    have hprod_le : indexDegree E ≤ ∑ q ∈ Q_set, indexDegree (K1_13_5_1.elimination q) := by
      have h1 := MvPolynomial.weightedTotalDegree_prod (fun i : Fin 2 => i.val) Q_set
        (fun q => K1_13_5_1.elimination q)
        (fun q hq => K1_13_5_1.elimination_ne_zero (hQ_irred q hq) (hq_deg_lt q hq))
      simpa only [← K1_13_1.indexDegree_eq] using h1.le
    have h2 : 2 * indexDegree E ≤ J * J := by
      have hterm : ∀ q ∈ Q_set, 2 * indexDegree (K1_13_5_1.elimination q) ≤ indexDegree q * indexDegree q := by
        intro q hq
        have hcpos : 0 < (K1_13_5_1.view (r := 2) q).natDegree := by
          rw [K1_13_5_1.view_degree]; exact hQ_pos q hq
        have hw := K1_13_5_1.elimination_weight_positive (fun i : Fin 3 => i.val) q hcpos
        simp only [← K1_13_1.indexDegree_eq] at hw
        have hlast : (Fin.last 2 : Fin 3).val = 2 := rfl
        have hcast : (fun i : Fin 2 => (i.castSucc : Fin 3).val) = (fun i : Fin 2 => i.val) := rfl
        rw [hlast, hcast, ← K1_13_1.indexDegree_eq] at hw
        set c := (K1_13_5_1.view (r := 2) q).natDegree
        set j := indexDegree q
        have h2c : 2 * c ≤ j := by rw [show c = q.degreeOf 2 from K1_13_5_1.view_degree q]; exact hq_2c q
        zify [show 1 ≤ 2 * c by omega] at hw ⊢
        nlinarith [sq_nonneg ((j : ℤ) - 2 * (c : ℤ))]
      have hsum1 : 2 * ∑ q ∈ Q_set, indexDegree (K1_13_5_1.elimination q) ≤
          ∑ q ∈ Q_set, indexDegree q * indexDegree q := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      have hsum2 : ∑ q ∈ Q_set, indexDegree q * indexDegree q ≤
          (∑ q ∈ Q_set, indexDegree q) * (∑ q ∈ Q_set, indexDegree q) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun q hq => ?_
        exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq)
      exact (Nat.mul_le_mul_left 2 hprod_le).trans ((hsum1.trans hsum2).trans (Nat.mul_le_mul hJ_sum hJ_sum))
    omega
  have hE_on : ∀ γ ∈ Γ, atJet E (extend (s γ)) = 0 := by
    intro γ hγ
    obtain ⟨q, hq, hq0, hqp0⟩ := hsing γ hγ
    have hel0 : atJet (K1_13_5_1.elimination q) (extend (s γ)) = 0 := by
      rcases K1_13_5_1.elimination_eval q (extend (s γ)) hq0 with h0 | ⟨_, _, hreg⟩
      · exact h0
      · exact absurd hqp0 hreg
    unfold E atJet
    rw [map_prod]
    exact Finset.prod_eq_zero hq hel0
  exact row2_count_77_gen hBJ2 hBJp h E hE_ne hE_b hE_j hE_on

end Row2Gen77

/-! ## Section 2C: General Continued-Marks Bound (`continued_marks_bound_gen_77`, `TW = 1.5e9 < K1.p`) -/

section ContinuedGen77

open K1_13 (Geom Row embed extend atJet shape TrueWeightLE)
open K1_13_6 (toGeneric genericCoeffs separant flowNumerator intersectionIdeal divisorIdeal
  cycleLength Invariant markIdeal)
open MvPolynomial (affineDegree affineDegree_nonneg)
open scoped BigOperators Polynomial

private theorem simple_saturation_gen_77 (g : Row 4) (surface P : K1_13_6_3.JetIdeal)
    (hdesc : (surface.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = surface)
    (hsimple : K1_13_6_3.SimpleCut g surface P) :
    ∀ x ∈ P.comap K1_13_6_3_1.sepToGeo,
      ∃ s ∉ P.comap K1_13_6_3_1.sepToGeo,
        s * x ∈ surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)} := by
  let _ : Algebra K1_13_6_3_1.SepJets GeoJets := K1_13_6_3_1.sepToGeo.toAlgebra
  have : P.IsPrime := hsimple.minimal.isPrime
  let q := P.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have : P.LiesOver q := ⟨rfl⟩
  let A := Localization.AtPrime q
  let B := Localization.AtPrime P
  let _ : Algebra A B := Localization.AtPrime.algebraOfLiesOver q P
  have : Module.Flat K1_13_6_3_1.SepJets GeoJets := P0_9_6_3.flat_sepToGeo
  have : IsLocalHom (algebraMap A B) := by
    change IsLocalHom (Localization.localRingHom q P K1_13_6_3_1.sepToGeo rfl)
    infer_instance
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let J : Ideal K1_13_6_3_1.SepJets :=
    surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)}
  have hJ : J.map (algebraMap K1_13_6_3_1.SepJets GeoJets) =
      divisorIdeal surface (K1_13_6.membershipTest g) := by
    change (surface.comap K1_13_6_3_1.sepToGeo ⊔
      Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)}).map K1_13_6_3_1.sepToGeo = _
    rw [Ideal.map_sup, hdesc, Ideal.map_span, Set.image_singleton,
      K1_13_6_3_1.sepToGeo_rowToSep, divisorIdeal]
  have hJB : (J.map (algebraMap K1_13_6_3_1.SepJets A)).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets GeoJets B, ← Ideal.map_map, hJ]
    exact P0_9_6_3.map_eq_maximal_of_length_one _ P hsimple.one
  intro x hx
  have hxB : algebraMap A B (algebraMap K1_13_6_3_1.SepJets A x) ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets GeoJets B,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx
  rw [← hJB] at hxB
  have hxA : algebraMap K1_13_6_3_1.SepJets A x ∈ J.map (algebraMap K1_13_6_3_1.SepJets A) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B)
      (J.map (algebraMap K1_13_6_3_1.SepJets A))]
    exact hxB
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A J x).mp hxA

private theorem simpleCut_invariant_gen_77 {f Q : Row 4} {surface P : K1_13_6_3.JetIdeal}
    (hz : (intersectionIdeal f Q).IsMinimalPrime surface)
    (hlen : cycleLength (intersectionIdeal f Q) surface hz.isPrime < (K1.p : ℕ∞))
    (hsep : toGeneric (separant f) ∉ surface)
    (hI : Invariant f surface)
    (hcut : K1_13_6_3.SimpleCut f surface P) : Invariant f P := by
  let T := surface.comap K1_13_6_3_1.sepToGeo
  let q := P.comap K1_13_6_3_1.sepToGeo
  let s := K1_13_6_3_1.rowToSep (separant f)
  let e := K1_13_6_3_1.rowToSep (K1_13_6.membershipTest f)
  have : T.IsPrime := hz.isPrime.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := hcut.minimal.isPrime.comap K1_13_6_3_1.sepToGeo
  obtain ⟨D, hD, hstable⟩ := K1_13_6_3_1_2.proof f surface hz.isPrime hI
  have hle : T ≤ q := Ideal.comap_mono (le_sup_left.trans hcut.minimal.le)
  have he : e ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6.membershipTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.minimal.le (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hsat := simple_saturation_gen_77 f surface P (K1_13_6_3_1_1.proof f Q surface hz hlen) hcut
  have hs : s ∉ T := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (separant f)) ∉ surface
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hsq : s ^ 2 ∣ e := P0_9_6_3.sep_sq_dvd_jet f D hD K1_13.taylorLength (by decide)
  have hs' : s ∉ q := P0_9_6_3.nonvanishing_of_simple_cut T q hle hs hsq hsat
  have hnext : K1_13_6_3_1.rowToSep (K1_13_6.nextTest f) ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6.nextTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.next
  change K1_13_6_3_1.rowToSep (K1_13_6.jetNumerator f (K1_13.taylorLength + 1)) ∈ q at hnext
  rw [P0_9_6_3.step_in_sep f D hD K1_13.taylorLength] at hnext
  change s * D e - (↑(2 * K1_13.taylorLength) : K1_13_6_3_1.SepJets) * D s * e ∈ q at hnext
  have hDe : D e ∈ q :=
    (‹q.IsPrime›.mem_or_mem ((q.sub_mem_iff_left (q.mul_mem_left _ he)).mp hnext)).resolve_left hs'
  intro U hU
  have hU' : K1_13_6_3_1.rowToSep U ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep U) ∈ P
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hflow : D (K1_13_6_3_1.rowToSep U) ∈ q :=
    P0_9_6_3.stable_of_simple_cut T q hle D hstable he hDe hsat _ hU'
  rw [← K1_13_6_3_1.sepToGeo_rowToSep]
  change K1_13_6_3_1.rowToSep (flowNumerator f U) ∈ q
  exact (hD U) ▸ hflow

private theorem surface_boundary_degree_gen_77 : K1_13_6_3_5.c3 := by
  intro R hR hprime hhom hdim
  let _ : Algebra Geom GeoField := K1_13_6_3.geomConstants.toAlgebra
  have hdiv : K1_13_6_3_5_3.c2 :=
    K1_13_6_3_5_3_2.of_children K1_13_6_3_5_3_2_1.proof K1_13_6_3_5_3_2_2.proof
  have hproj : K1_13_6_3_5_3.c3 :=
    K1_13_6_3_5_3_3.of_children K1_13_6_3_5_3_3_1.proof K1_13_6_3_5_3_3_2.proof
      K1_13_6_3_5_3_3_3.proof K1_13_6_3_5_3_3_4.proof
  obtain ⟨D⟩ := K1_13_6_3_5_3_1.proof R hR hprime hhom hdim
  have hdivD := hdiv GeoField D.Fresh D.freshCurve
  let : CharP D.Old K1.p := charP_of_injective_ringHom
    ((algebraMap Geom D.Old).comp embed).injective K1.p
  have hdeg : D.polynomial.natDegree < K1_13.taylorLength := Nat.lt_succ_iff.mpr D.degree_le
  have hchar : D.polynomial.natDegree < K1.p := D.degree_le.trans_lt (by decide)
  let B := K1_13_6_3_5_3.factorsOfMonic D.monic hchar (by decide : 2 < K1.p)
  let z := fun i => (B.factor i).eval₂ D.includeOld D.center
  let r₃ := K1_13_6_3_5_3.ratios (D.jets (n := 3)) 0
  let r₄ := K1_13_6_3_5_3.ratios (D.jets (n := 4)) 0
  have hc₀ : K1_13_6_3.genericArgument ≠ 0 := by
    have hinj : Function.Injective genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp
        (IsFractionRing.injective (Polynomial Geom) GenericField)
    simpa only [K1_13_6_3.genericArgument, map_zero] using
      hinj.ne (show (Polynomial.X : Polynomial Geom) ≠ 0 from Polynomial.X_ne_zero)
  have hv (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :=
    K1_13_6_3_5_3_6.proof D.Old D.Fresh D.includeOld D.center D.polynomial B v.value
      K1_13.taylorLength hdeg (v.on_constants _ hc₀) D.independent (K1_13_6_3_5_3_5.proof R D v)
  have hcoeff : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients =
      ∑ i, B.multiplicity i *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.poleOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value D.coefficients =
          ∑ i, B.multiplicity i * K1_13_6_3_5_3.poleOrder v.value (z i) := (hv v).1
    unfold K1_13_6_3_5_3.tupleHeight
    simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).1)
  have hjet : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ =
      ∑ i, min (B.multiplicity i) 2 *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.zeroOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value r₃ =
          ∑ i, min (B.multiplicity i) 2 * K1_13_6_3_5_3.zeroOrder v.value (z i) := (hv v).2
    unfold K1_13_6_3_5_3.tupleHeight
    simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).2.1)
  have hmore : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ ≤
      K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ :=
    K1_13_6_3_5_3.tupleHeight_le_of_inclusion hdivD r₃ r₄ (Fin.castLE (by decide : 3 ≤ 4))
      (fun _ => rfl)
  have hcmp : 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ := by
    refine le_trans ?_ (Nat.mul_le_mul_left 133671 hmore)
    rw [hcoeff, hjet, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(hdivD (z i)).2.2.1, ← mul_assoc, ← mul_assoc]
    apply Nat.mul_le_mul_right
    have hm : B.multiplicity i ≤ 133671 := (B.le_degree i).trans D.degree_le
    omega
  let u := D.coefficients
  let v := D.jets (n := 4)
  have hcone : K1_13_6_3.extendIdeal R = K1_13_6_3_5_3.coneIdeal GeoField u := D.equation
  let i : Fin K1_13.taylorLength := ⟨D.polynomial.natDegree, hdeg⟩
  have hi : u i = 1 := by
    simp [u, i, K1_13_6_3_5_3.FreshCurve.coefficients, K1_13_6_3_5_3.coefficientTuple,
      Polynomial.coeff_natDegree, D.monic.leadingCoeff]
  have hu : K1_13_6_3_5_3.ratios u i = u := by funext j; simp [K1_13_6_3_5_3.ratios, hi]
  have hv₀ : v 0 ≠ 0 := K1_13_6_3_5_3.jet_zero_nonzero D 0 rfl
  have hgen : K1_13_6_3_5_3.ratioField GeoField u i = ⊤ := by
    rw [K1_13_6_3_5_3.ratioField, hu]
    exact D.generates
  obtain ⟨hpositive, hsource⟩ := hproj GeoField D.Fresh _ D.freshCurve hdivD u i (by simp [hi])
  have hpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u := by
    rw [← hu]
    exact hpositive.mp (by rw [hu]; exact D.nonconstant)
  have hs : (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) = affineDegree (K1_13_6_3.extendIdeal R) := by
    have h := (hsource (by simpa only [hu] using hpos)).2
    rwa [hu, hgen, IntermediateField.finrank_top, Nat.cast_one, one_mul, ← hcone] at h
  have hjpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) := by
    change 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) at hcmp
    omega
  have himage : K1_13_6_3_5_3.coneIdeal GeoField v = K1_13_6_3.freshImage R := by
    rw [K1_13_6_3.freshImage, D.equation]
    change RingHom.ker (K1_13_6_3_5_3.coneEval GeoField v) =
      (RingHom.ker (K1_13_6_3_5_3.coneEval GeoField u)).comap K1_13_6_3.freshJetMap
    rw [RingHom.comap_ker, K1_13_6_3_5_3.cone_eval_jets D]
  have hrank := K1_13_6_3_5_3_4.proof GeoField D.Fresh _ _ u i v 0 K1_13_6_3.freshJetMap (by simp [hi])
    hv₀ hgen (K1_13_6_3_5_3.cone_eval_jets D)
  rw [← hcone] at hrank
  obtain ⟨hdim', ht⟩ := (hproj GeoField D.Fresh _ D.freshCurve hdivD v 0 hv₀).2 hjpos
  rw [himage, ← hrank] at ht
  refine ⟨himage ▸ hdim', ?_⟩
  have hcmp' : 2 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) ≤
      133671 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) : ℚ) := by
    exact_mod_cast hcmp
  rw [hs, ht] at hcmp'
  simpa only [mul_assoc] using hcmp'

private theorem surface_degree_bound_gen_77 (A : K1_13_6_3.CoeffIdeal) (hA : A.IsPrime)
    (hAe : (K1_13_6_3.extendIdeal A).IsPrime) (hdim : K1_13_6_3.dimension A = 2)
    (hbir : K1_13_6_3.FreshBirational A) :
    2 * affineDegree A ≤ 133671 * affineDegree (K1_13_6_3.freshImage A) := by
  classical
  have h1 := K1_13_6_3_5_1.of_children K1_13_6_3_5_1_1.proof K1_13_6_3_5_1_2.proof
  have h2 := K1_13_6_3_5_2.proof
  have h3 := surface_boundary_degree_gen_77
  have h4 := K1_13_6_3_5_4.proof
  have h5 := K1_13_6_3_5_5.of_children K1_13_6_3_5_5_1.proof K1_13_6_3_5_5_2.proof
    K1_13_6_3_5_5_3.proof K1_13_6_3_5_5_4.proof
  let B := K1_13_6_3.extendIdeal A
  let C := K1_13_6_3.freshImage A
  let S := (K1_13_6_3_5.boundaryIdeal B).minimalPrimesFinset
  let T := (K1_13_6_3_5.boundaryIdeal C).minimalPrimesFinset
  let image (P : Ideal K1_13_6_3.FreshCoeffRing) : K1_13_6_3.JetIdeal := P.comap K1_13_6_3.freshJetMap
  let weight (P : Ideal K1_13_6_3.FreshCoeffRing) : ℕ :=
    K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal B) P
  let rank (P : Ideal K1_13_6_3.FreshCoeffRing) : ℕ := K1_13_6_3_5.residueDegree K1_13_6_3.freshJetMap P
  obtain ⟨hpoly, hdescend⟩ := h2 A hA
  have hdimB : K1_13_6_3.dimension B = 2 := (congrArg Polynomial.natDegree hpoly).trans hdim
  have hdegree : affineDegree A = affineDegree B := by
    change affineDegree A = affineDegree (K1_13_6_3.extendIdeal A)
    simp only [affineDegree, hpoly]
  have hbirB : K1_13_6_3_5.IsBirationalOn K1_13_6_3_5.freshProjection B := hbir
  obtain ⟨hdimC, hproject⟩ := h4 _ _ _ K1_13_6_3_5.freshProjection
    K1_13_6_3_5.freshProjection_linear B hAe hdimB hbirB
  have hC : C.IsPrime := by
    let _ : B.IsPrime := hAe
    exact Ideal.IsPrime.comap K1_13_6_3.freshJetMap
  have hheight (P : Ideal K1_13_6_3.FreshCoeffRing) (hP : P ∈ S) :
      K1_13_6_3.dimension (image P) = 2 ∧
      2 * affineDegree P ≤ 133671 * (rank P : ℚ) * affineDegree (image P) := by
    have hp := Ideal.mem_minimalPrimesFinset.mp hP
    obtain ⟨R, hR, rfl⟩ := hdescend P hp
    obtain ⟨hd, hhom⟩ := (h1 _ _ A hA hdim).1 R hR
    exact h3 R hR.isPrime hp.isPrime hhom hd
  have hmaps (P : Ideal K1_13_6_3.FreshCoeffRing) (hP : P ∈ S) : image P ∈ T :=
    Ideal.mem_minimalPrimesFinset.mpr
      (hproject P (Ideal.mem_minimalPrimesFinset.mp hP) (hheight P hP).1)
  have hfibre (Q : K1_13_6_3.JetIdeal) (hQ : Q ∈ T) :
      (∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P) ≤
        K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q :=
    h5 _ _ _ K1_13_6_3_5.freshProjection K1_13_6_3_5.freshProjection_linear B hAe hbirB Q
      (Ideal.mem_minimalPrimesFinset.mp hQ)
  calc
    2 * affineDegree A = 2 * ∑ P ∈ S, (weight P : ℚ) * affineDegree P := by
      rw [hdegree, (h1 _ _ B hAe hdimB).2]
    _ ≤ ∑ P ∈ S, 133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun P hP => ?_
      push_cast
      calc
        2 * ((weight P : ℚ) * affineDegree P) = (weight P : ℚ) * (2 * affineDegree P) := by ring
        _ ≤ (weight P : ℚ) * (133671 * (rank P : ℚ) * affineDegree (image P)) :=
          mul_le_mul_of_nonneg_left (hheight P hP).2 (by positivity)
        _ = _ := by ring
    _ = ∑ Q ∈ T, ∑ P ∈ S.filter (fun P => image P = Q),
        133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ Q ∈ T, 133671 *
        (K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q : ℚ) * affineDegree Q := by
      refine Finset.sum_le_sum fun Q hQ => ?_
      calc
        _ = ∑ P ∈ S.filter (fun P => image P = Q),
            133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree Q :=
          Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
        _ = 133671 * ((∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P : ℕ) : ℚ) *
            affineDegree Q := by rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hfibre Q hQ) (by positivity))
          (affineDegree_nonneg Q)
    _ = 133671 * affineDegree C := by
      rw [(h1 _ _ C hC hdimC).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

set_option maxRecDepth 200000 in
theorem integrate_FQ_gen_77 {F Q1 : Row 4}
    (hF_tw : K1_13.TrueWeightLE F 1500000000) (hQ1_tw : K1_13.TrueWeightLE Q1 1500000000)
    {P : K1_13_6_3.JetIdeal} (hp : P.IsPrime)
    (hFP : toGeneric F ∈ P) (hQ1P : toGeneric Q1 ∈ P)
    (hsepP : toGeneric (separant F) ∉ P)
    (hmemP : toGeneric (K1_13_6.membershipTest F) ∈ P) (hinvP : Invariant F P) :
    ∃ A : K1_13_6_3.CoeffIdeal,
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
      K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A ∧
      intersectionIdeal F Q1 ≤ K1_13_6_3.freshImage A ∧ K1_13_6_3.freshImage A ≤ P ∧
      toGeneric F ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant F) ∉ K1_13_6_3.freshImage A ∧
      ∀ S : Polynomial Geom, S.natDegree < K1_13.taylorLength → P ≤ markIdeal S →
        atJet (separant F) S ≠ 0 → K1_13_6_3.coeffPoint S ∈ MvPolynomial.zeroLocus Geom A := by
  let _ : P.IsPrime := hp
  let e := K1_13_6_3_2.rowAt P
  let x := K1_13_6_3_2.abscissa e
  let y := K1_13_6_3_2.jetCoordinate e 0
  let k := K1_13_6_3_2.toComponent P
  obtain ⟨D, hx, hshift, haction⟩ := K1_13_6_3_2_1.proof F P hp hFP hsepP hinvP
  have hs : e (separant F) ≠ 0 := fun hz => hsepP ((K1_13_6_3_2.rowAt_eq_zero P _).mp hz)
  have hM : ((D : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[K1_13.taylorLength]) y = 0 := by
    have hz := (K1_13_6_3_2.rowAt_eq_zero P (K1_13_6.membershipTest F)).mpr hmemP
    change e (K1_13_6.jetNumerator F K1_13.taylorLength) = 0 at hz
    rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D haction] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs)
  have hcanon : K1_13_6_3_2.chartTaylor e F = K1_13_6_3_2.differentialTaylor D x y := by
    unfold K1_13_6_3_2.chartTaylor K1_13_6_3_2.differentialTaylor
    apply congrArg (K1_13_6_3_2.fromTaylor (M := K1_13.taylorLength) x)
    funext i
    unfold K1_13_6_3_2.dividedIterate
    rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D haction,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
  have hmap : (K1_13_6_3_2.differentialTaylor D x y).map k =
      K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F := by
    rw [← hcanon]
    exact P0_9_6_3_1.chartTaylor_toComponent P F
  have hdeg : (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F).natDegree < K1_13.taylorLength := by
    rw [← hmap]
    exact Polynomial.natDegree_map_le.trans_lt
      (K1_13_6_3_2.fromTaylor_degree _ _ (by decide))
  have hinitial (i : Fin 4) : K1_13_6_3_2.dividedIterate D y i.val = K1_13_6_3_2.jetCoordinate e i :=
    P0_9_6_3_1.initial_dividedIterate e D hshift i
  have hconstants : k.comp (algebraMap Geom (K1_13_6_3_2.ContractedField P)) = K1_13_6_3.componentConstants P :=
    RingHom.ext fun a => K1_13_6_3_2.toComponent_constantsAt P a
  have htraj_of (R : Row 4) (hR_tw : K1_13.TrueWeightLE R 1500000000) (hRP : toGeneric R ∈ P) :
      K1_13_6_3.trajectory (K1_13_6_3.componentConstants P) R
        (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F) = 0 := by
    have hzero : MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom
        (fun i => K1_13_6_3_2.dividedIterate D y i.val) R = 0 := by
      simp only [hinitial]
      exact (P0_9_6_3_1.rowAt_eval P R).trans ((K1_13_6_3_2.rowAt_eq_zero P R).mpr hRP)
    have hh := congrArg (fun U : Polynomial (K1_13_6_3_2.ContractedField P) => U.map k)
      (K1_13_6_3_2_2.proof (K1_13_6_3_2.ContractedField P) D x y hx hM R 1500000000
        hR_tw (by decide) hzero)
    rw [K1_13_6_3_2.map_trajectory, hconstants, hmap, Polynomial.map_zero] at hh
    exact hh
  have htrajF := htraj_of F hF_tw hFP
  have htrajQ1 := htraj_of Q1 hQ1_tw hQ1P
  have hjet (i : Fin 4) :
      (Polynomial.hasseDeriv i.val (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F)).eval
        (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) =
        K1_13_6_3.onComponent P (MvPolynomial.X i) := by
    rw [← hmap]
    change (Polynomial.hasseDeriv i.val ((K1_13_6_3_2.differentialTaylor D x y).map k)).eval
      (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) = _
    rw [Polynomial.hasseDeriv_map, ← K1_13_6_3_2.toComponent_abscissa P]
    change ((Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).map k).eval (k x) = _
    rw [Polynomial.eval_map_apply]
    have hT := K1_13_6_3_2.fromTaylor_hasse x
      (fun j : Fin K1_13.taylorLength => K1_13_6_3_2.dividedIterate D y j.val)
      (i.castLE (by decide : 4 ≤ K1_13.taylorLength))
    change (Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).eval x =
      K1_13_6_3_2.dividedIterate D y i.val at hT
    rw [hT, hinitial]
    exact K1_13_6_3_2.toComponent_jetCoordinate P i
  let U := K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F
  let A := K1_13_6_3.coefficientKernel (K1_13_6_3.componentConstants P) U
  have hspec := K1_13_6_3_2_3.proof F P hFP hsepP
  have hint : @K1_13_6_3.Integrated F Q1 F P hp U := ⟨hdeg, hjet, htrajF, htrajQ1, htrajF, hspec⟩
  have hAprime : A.IsPrime := RingHom.ker_isPrime _
  obtain ⟨hAe, hAdim_ext, _⟩ := K1_13_6_3_3_1.proof A hAprime
  obtain ⟨hFQ_le, hfresh_le, hFA, hsepA⟩ := K1_13_6_3_3.trajectory_to_fresh hint hsepP
  have hbir : K1_13_6_3.FreshBirational A :=
    P0_9_6_3.fresh_birational K1_13_6_3_3_2.proof hAprime hAe hFA hsepA
  have hdim_eq : K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A :=
    (P0_9_6_3.dim_fresh_of_recovery K1_13_6_3_3_2.proof hAprime hAe hFA hsepA).trans hAdim_ext
  exact ⟨A, hAprime, hAe, hbir, hdim_eq, hFQ_le, hfresh_le, hFA, hsepA, hspec⟩

/-- **General Continued-Marks Bound (`continued_marks_bound_gen_77`):**
    Works for ANY `(bF, bQ1, l1)` with `bF * bQ1 < K1.p`, `1 ≤ l1`, and `TrueWeightLE _ 1500000000`
    (covers `Q_anchor`, `lowerFlow q`, `U_PR`, AND `U_8000`!). -/
theorem continued_marks_bound_gen_77 {w Γ s} (hm : Messages6977 w Γ s)
    (F Q1 : Row 4) (hF : Irreducible F) (hFt : 0 < (shape F).t)
    {bF bQ1 l1 : ℕ} (hFb : (shape F).b ≤ bF)
    (hQ1 : ¬ F ∣ Q1) (hQ1b : (shape Q1).b ≤ bQ1)
    (hprod : bF * bQ1 < K1.p) (hl1 : 1 ≤ l1)
    (hF_tw : K1_13.TrueWeightLE F 1500000000) (hQ1_tw : K1_13.TrueWeightLE Q1 1500000000)
    (Γc : Finset K1.K) (hΓc_sub : Γc ⊆ Γ)
    (hΓc : ∀ γ ∈ Γc, Koala6978.Jet4.Descent.ContinuedMark77 F Q1 l1 (extend (s γ))) :
    l1 * Γc.card ≤
      2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) +
      2 * l1 * (133671 * (bF * bQ1)) := by
  classical
  have hmc : Messages6977 w Γc s := hm.mono hΓc_sub
  have hmc78 : Messages6978 w Γc s := hmc.to6978
  obtain ⟨hloc, hwt_sum⟩ := Koala6978.Jet4.Descent.cutCycle_bounds_77 hF hFt hQ1
  have hdegΓ : ∀ γ ∈ Γc, (s γ).natDegree < K1_13.taylorLength := fun γ hγ =>
    (hmc.degree γ hγ).trans_lt (by decide : Koala6978.Jet4.Descent.bankDegree6977 < K1_13.taylorLength)
  have hinjPt : Set.InjOn (K1_13_6_3.markPoint s) (Γc : Set K1.K) :=
    P0_9_6_3.markPoint_inj hmc.distinct hdegΓ
  have hmemDeg : (toGeneric (K1_13_6.membershipTest F)).totalDegree ≤
      1 + 2 * K1_13.taylorLength * (bF - 1) := by
    have h1 : (toGeneric (K1_13_6.membershipTest F)).totalDegree ≤
        (K1_13_6.membershipTest F).totalDegree :=
      (K1_13_6_3_6.totalDegree_toGeneric _).le
    have h2 : (K1_13_6.membershipTest F).totalDegree ≤ 1 + 2 * K1_13.taylorLength * (bF - 1) :=
      P0_9_6_3.jetNumerator_degree hFb K1_13.taylorLength
    exact h1.trans h2
  have hclassify (γ : Γc) :
      ∃ A : K1_13_6_3.CoeffIdeal, A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧
        K1_13_6_3.FreshBirational A ∧
        toGeneric F ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant F) ∉ K1_13_6_3.freshImage A ∧
        γ.val ∈ K1_13_6_3.marksOn Γc s A ∧
        ((K1_13_6_3.dimension A = 1 ∧ ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
            (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
            K1_13_6_3.SimpleCut F ZP (K1_13_6_3.freshImage A)) ∨
         (K1_13_6_3.dimension A = 2 ∧ (intersectionIdeal F Q1).IsMinimalPrime (K1_13_6_3.freshImage A))) := by
    obtain ⟨ZP, hz, hl_ge, hinvZ, hZS, hsepS, hcase⟩ := hΓc γ.val γ.property
    have hlen_lt : cycleLength (intersectionIdeal F Q1) ZP hz.isPrime < (K1.p : ℕ∞) := by
      have hle := (hloc ZP hz).2.2
      have hprod' : (shape F).b * (shape Q1).b < K1.p :=
        (Nat.mul_le_mul hFb hQ1b).trans_lt hprod
      exact lt_of_le_of_lt hle (by exact_mod_cast hprod')
    have hsepZ : toGeneric (separant F) ∉ ZP := fun h =>
      hsepS (K1_13_6_1.mem_markIdeal.mp (hZS h))
    have hP_ex : ∃ (P : K1_13_6_3.JetIdeal) (hp : P.IsPrime),
        ZP ≤ P ∧ P ≤ markIdeal (extend (s γ.val)) ∧
        toGeneric (K1_13_6.membershipTest F) ∈ P ∧ Invariant F P ∧
        (P = ZP ∨ K1_13_6_3.SimpleCut F ZP P) := by
      rcases hcase with hmemZ | ⟨C, hcut, hCS⟩
      · exact ⟨ZP, hz.isPrime, le_rfl, hZS, hmemZ, hinvZ, Or.inl rfl⟩
      · have hinvC := simpleCut_invariant_gen_77 hz hlen_lt hsepZ hinvZ hcut
        have hZC : ZP ≤ C := le_sup_left.trans hcut.minimal.le
        have hmemC : toGeneric (K1_13_6.membershipTest F) ∈ C :=
          hcut.minimal.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        exact ⟨C, hcut.minimal.isPrime, hZC, hCS, hmemC, hinvC, Or.inr hcut⟩
    obtain ⟨P, hp, hZP, hPS, hmemP, hinvP, hPcase⟩ := hP_ex
    have hFP : toGeneric F ∈ P := hZP (hz.le (Ideal.subset_span (Or.inl rfl)))
    have hQ1P : toGeneric Q1 ∈ P := hZP (hz.le (Ideal.subset_span (Or.inr rfl)))
    have hsepP : toGeneric (separant F) ∉ P := fun h => hsepS (K1_13_6_1.mem_markIdeal.mp (hPS h))
    obtain ⟨A, hAp, hAe, hAbir, hAdim_eq, hFQ_le, hfresh_le, hFA, hsepA, hAspec⟩ :=
      integrate_FQ_gen_77 hF_tw hQ1_tw hp hFP hQ1P hsepP hmemP hinvP
    have hγA : γ.val ∈ K1_13_6_3.marksOn Γc s A := by
      refine K1_13_6_3.mem_marksOn.mpr ⟨γ.property, ?_⟩
      exact hAspec (extend (s γ.val)) (by rw [Polynomial.natDegree_map]; exact hdegΓ γ.val γ.property)
        hPS hsepS
    have hfp : (K1_13_6_3.freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
    letI : (K1_13_6_3.freshImage A).IsPrime := hfp
    obtain ⟨T, hT, hTA⟩ := Ideal.exists_minimalPrimes_le hFQ_le
    have hTdim : K1_13_6_3.dimension T = 2 := (hloc T hT).1
    have hAdim_le2 : K1_13_6_3.dimension A ≤ 2 := by
      rw [← hAdim_eq, ← hTdim]
      exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hTA
    have hZdim : K1_13_6_3.dimension ZP = 2 := (hloc ZP hz).1
    have hPdim : K1_13_6_3.dimension P = if P = ZP then 2 else 1 := by
      rcases hPcase with rfl | hcut
      · simp [hZdim]
      · have hne : P ≠ ZP := fun heq => hcut.proper (heq ▸ hmemP)
        rw [if_neg hne]
        let _ : ZP.IsPrime := hz.isPrime
        have hd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hcut.proper hcut.minimal
        change K1_13_6_3.dimension P + 1 = K1_13_6_3.dimension ZP at hd
        omega
    have hAdim_ge : K1_13_6_3.dimension P ≤ K1_13_6_3.dimension A := by
      rw [← hAdim_eq]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hfresh_le
    by_cases hdim2 : K1_13_6_3.dimension A = 2
    · have hTeq : T = K1_13_6_3.freshImage A := by
        by_contra hne
        have hlt := P0_9_6_3.dim_lt_of_prime_lt hT.isPrime hfp (lt_of_le_of_ne hTA hne)
        omega
      exact ⟨A, hAp, hAe, hAbir, hFA, hsepA, hγA, Or.inr ⟨hdim2, hTeq ▸ hT⟩⟩
    · rcases hPcase with rfl | hcut
      · simp at hPdim; omega
      · have hne : P ≠ ZP := fun heq => hcut.proper (heq ▸ hmemP)
        rw [if_neg hne] at hPdim
        have hdim1 : K1_13_6_3.dimension A = 1 := by omega
        have hPeq : K1_13_6_3.freshImage A = P := by
          by_contra hne'
          have hlt := P0_9_6_3.dim_lt_of_prime_lt hfp hp (lt_of_le_of_ne hfresh_le hne')
          omega
        exact ⟨A, hAp, hAe, hAbir, hFA, hsepA, hγA, Or.inl ⟨hdim1, ZP, hz, hl_ge, hPeq.symm ▸ hcut⟩⟩
  choose fA hAp hAe hAbir hFA hsepA hγA hcaseA using hclassify
  let U := Γc.attach.image fA
  let U₁ := U.filter fun A => K1_13_6_3.dimension A = 1
  let U₂ := U.filter fun A => K1_13_6_3.dimension A = 2
  have hUinfo (A : K1_13_6_3.CoeffIdeal) (hA : A ∈ U) :
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
        toGeneric F ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant F) ∉ K1_13_6_3.freshImage A ∧
        (K1_13_6_3.marksOn Γc s A).Nonempty ∧
        ((K1_13_6_3.dimension A = 1 ∧ ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
            (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
            K1_13_6_3.SimpleCut F ZP (K1_13_6_3.freshImage A)) ∨
         (K1_13_6_3.dimension A = 2 ∧ (intersectionIdeal F Q1).IsMinimalPrime (K1_13_6_3.freshImage A))) := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hAp γ, hAe γ, hAbir γ, hFA γ, hsepA γ, ⟨γ.val, hγA γ⟩, hcaseA γ⟩
  have hinjU : Set.InjOn K1_13_6_3.freshImage (U : Set K1_13_6_3.CoeffIdeal) := by
    intro A hA B hB heq
    have hAi := hUinfo A hA
    have hBi := hUinfo B hB
    exact P0_9_6_3.freshImage_injective F
      ⟨hAi.1, 0, hAi.2.2.2.1, hAi.2.2.2.2.1⟩
      ⟨hBi.1, 0, hBi.2.2.2.1, hBi.2.2.2.2.1⟩ heq
  have hcw_ge (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP)
      (hl_ge : (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime) :
      l1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal F Q1) ZP := by
    have hne : cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc ZP hz).2.2
    have hle := ENat.toNat_le_toNat hl_ge hne
    change l1 ≤ (cycleLength (intersectionIdeal F Q1) ZP hz.isPrime).toNat at hle
    simpa only [K1_13_6_3.cycleWeight, dite_eq_left hz.isPrime] using hle
  -- Piece 1: `dim A = 1` curves
  let C₁ := K1_13_6_3.piecesOf U₁ (K1_13_6_3.marksOn Γc s) (fun _ _ _ h => (K1_13_6_3.mem_marksOn.mp h).1)
  have hC₁_cap : l1 * C₁.union.card ≤ 2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) := by
    have hcurves : C₁.curves s := by
      intro i
      let A := U₁.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd1 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact K1_13_6_3.curveSections_of_prime hAi.1 hd1
        (fun γ hγ => hdegΓ γ (K1_13_6_3.mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).1)
        (fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₁.degree i := fun i =>
      let A := U₁.equivFin.symm i
      K1_13_6_3.degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.1
    have htotQ : (l1 : ℚ) * (C₁.total : ℚ) ≤
        ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) := by
      have h1_le : (C₁.total : ℚ) ≤ ∑ A ∈ U₁, affineDegree A := K1_13_6_3.piecesOf_le_degree
      have hdeg_eq : ∑ A ∈ U₁, affineDegree A = ∑ A ∈ U₁, affineDegree (K1_13_6_3.freshImage A) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        exact P0_9_6_3.curve_degree A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2 hAi.2.2.1
      have hsurf_of (A : U₁) : ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
          (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
          K1_13_6_3.SimpleCut F ZP (K1_13_6_3.freshImage A.val) := by
        have hAi := hUinfo A.val (Finset.mem_filter.mp A.property).1
        have hd1 := (Finset.mem_filter.mp A.property).2
        rcases hAi.2.2.2.2.2.2 with ⟨_, ZP, hz, hl_ge, hcut⟩ | ⟨hd2, _⟩
        · exact ⟨ZP, hz, hl_ge, hcut⟩
        · omega
      choose surfOf hSurfMin hSurfL hCutOf using hsurf_of
      let surfs := U₁.attach.image surfOf
      let allCurves := surfs.biUnion fun S => (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset
      have himg_sub : U₁.image K1_13_6_3.freshImage ⊆ allCurves := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        let A' : U₁ := ⟨A, hA⟩
        exact Finset.mem_biUnion.mpr ⟨surfOf A', Finset.mem_image.mpr ⟨A', Finset.mem_attach _ _, rfl⟩,
          Ideal.mem_minimalPrimesFinset.mpr (hCutOf A').minimal⟩
      have hsurfs_sub : surfs ⊆ (intersectionIdeal F Q1).minimalPrimesFinset := by
        intro S hS
        obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
        exact Ideal.mem_minimalPrimesFinset.mpr (hSurfMin A')
      have hbiUnion_le : ∀ T : Finset K1_13_6_3.JetIdeal,
          ∑ P ∈ T.biUnion (fun S => (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P ≤
          ∑ S ∈ T, ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset, affineDegree P := by
        classical
        intro T
        refine Finset.induction_on T (by simp) ?_
        intro S s hS ih
        rw [Finset.biUnion_insert, Finset.sum_insert hS]
        have hsu : ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset ∪
              s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P ≤
            (∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset, affineDegree P) +
            (∑ P ∈ s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P) := by
          have h := Finset.sum_union_inter (s₁ := (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset)
            (s₂ := s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset))
            (f := affineDegree)
          have hnn : 0 ≤ ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset ∩
              s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P :=
            Finset.sum_nonneg fun _ _ => affineDegree_nonneg _
          linarith
        exact hsu.trans (add_le_add le_rfl ih)
      calc
        (l1 : ℚ) * (C₁.total : ℚ) ≤ (l1 : ℚ) * ∑ A ∈ U₁, affineDegree (K1_13_6_3.freshImage A) :=
          mul_le_mul_of_nonneg_left (hdeg_eq ▸ h1_le) (by positivity)
        _ = (l1 : ℚ) * ∑ P ∈ U₁.image K1_13_6_3.freshImage, affineDegree P := by
          rw [Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))]
        _ ≤ (l1 : ℚ) * ∑ P ∈ allCurves, affineDegree P :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => affineDegree_nonneg _) (by positivity)
        _ ≤ (l1 : ℚ) * ∑ S ∈ surfs, ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset, affineDegree P :=
          mul_le_mul_of_nonneg_left (hbiUnion_le surfs) (by positivity)
        _ ≤ (l1 : ℚ) * ∑ S ∈ surfs, ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * affineDegree S := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => ?_) (by positivity)
          obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
          let _ := (hSurfMin A').isPrime
          exact MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le (hCutOf A').proper hmemDeg
        _ = ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * ∑ S ∈ surfs, (l1 : ℚ) * affineDegree S := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) *
            ∑ S ∈ surfs, (K1_13_6_3.cycleWeight (intersectionIdeal F Q1) S : ℚ) * affineDegree S := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => ?_) (by positivity)
          obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcw_ge _ (hSurfMin A') (hSurfL A'))
            (affineDegree_nonneg _)
        _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) *
            ∑ S ∈ (intersectionIdeal F Q1).minimalPrimesFinset,
              (K1_13_6_3.cycleWeight (intersectionIdeal F Q1) S : ℚ) * affineDegree S :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsurfs_sub fun _ _ _ =>
            mul_nonneg (by positivity) (affineDegree_nonneg _)) (by positivity)
        _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * (((shape F).b * (shape Q1).b : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left hwt_sum (by positivity)
        _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul hFb hQ1b) (by positivity)
    have htotN : l1 * C₁.total ≤ (1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1) := by exact_mod_cast htotQ
    have hcap := Koala6978.Jet4.Case2C.pieces_curve_capacity_integral_78 C₁ hmc78 hcurves hpos
    calc l1 * C₁.union.card ≤ l1 * (2 * C₁.total) := Nat.mul_le_mul_left l1 hcap
      _ = 2 * (l1 * C₁.total) := by ring
      _ ≤ 2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) := Nat.mul_le_mul_left 2 htotN
  -- Piece 2: `dim A = 2` surfaces
  let C₂ := K1_13_6_3.piecesOf U₂ (K1_13_6_3.marksOn Γc s) (fun _ _ _ h => (K1_13_6_3.mem_marksOn.mp h).1)
  have hC₂_cap : C₂.union.card ≤ 2 * (133671 * (bF * bQ1)) := by
    have hsurfs : C₂.surfaces s := by
      intro i
      let A := U₂.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd2 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact K1_13_6_3.surfaceSections_of_prime hAi.1 hd2
        (fun γ hγ => hdegΓ γ (K1_13_6_3.mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).1)
        (fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₂.degree i := fun i =>
      let A := U₂.equivFin.symm i
      K1_13_6_3.degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.1
    have htotQ : 2 * (C₂.total : ℚ) ≤ (133671 : ℚ) * ((bF * bQ1 : ℕ) : ℚ) := by
      have h1_le : (C₂.total : ℚ) ≤ ∑ A ∈ U₂, affineDegree A := K1_13_6_3.piecesOf_le_degree
      have himg_sub : U₂.image K1_13_6_3.freshImage ⊆ (intersectionIdeal F Q1).minimalPrimesFinset := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        have hd2 := (Finset.mem_filter.mp hA).2
        rcases hAi.2.2.2.2.2.2 with ⟨hd1, _⟩ | ⟨_, hmin⟩
        · omega
        · exact Ideal.mem_minimalPrimesFinset.mpr hmin
      calc
        2 * (C₂.total : ℚ) ≤ 2 * ∑ A ∈ U₂, affineDegree A :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = ∑ A ∈ U₂, 2 * affineDegree A := Finset.mul_sum ..
        _ ≤ ∑ A ∈ U₂, 133671 * affineDegree (K1_13_6_3.freshImage A) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAi := hUinfo A (Finset.mem_filter.mp hA).1
          exact surface_degree_bound_gen_77 A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2 hAi.2.2.1
        _ = 133671 * ∑ A ∈ U₂, affineDegree (K1_13_6_3.freshImage A) := (Finset.mul_sum ..).symm
        _ = 133671 * ∑ P ∈ U₂.image K1_13_6_3.freshImage, affineDegree P := by
          rw [Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))]
        _ ≤ 133671 * ∑ P ∈ (intersectionIdeal F Q1).minimalPrimesFinset, affineDegree P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
            fun _ _ _ => affineDegree_nonneg _) (by positivity)
        _ ≤ 133671 * ∑ P ∈ (intersectionIdeal F Q1).minimalPrimesFinset,
            (K1_13_6_3.cycleWeight (intersectionIdeal F Q1) P : ℚ) * affineDegree P := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P hP => ?_) (by positivity)
          have hz := Ideal.mem_minimalPrimesFinset.mp hP
          have hne : cycleLength (intersectionIdeal F Q1) P hz.isPrime ≠ ⊤ :=
            ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc P hz).2.2
          have h1 : 1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal F Q1) P := by
            have hle := ENat.toNat_le_toNat (hloc P hz).2.1 hne
            change 1 ≤ (cycleLength (intersectionIdeal F Q1) P hz.isPrime).toNat at hle
            simpa only [K1_13_6_3.cycleWeight, dite_eq_left hz.isPrime] using hle
          exact le_mul_of_one_le_left (affineDegree_nonneg _) (by exact_mod_cast h1)
        _ ≤ 133671 * (((shape F).b * (shape Q1).b : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left hwt_sum (by positivity)
        _ ≤ (133671 : ℚ) * ((bF * bQ1 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul hFb hQ1b) (by positivity)
    have htotN : 2 * C₂.total ≤ 133671 * (bF * bQ1) := by exact_mod_cast htotQ
    have hcap := Koala6978.Jet4.Case2C.pieces_surface_capacity_78 C₂ hmc78 hsurfs hpos
    calc C₂.union.card ≤ 4 * C₂.total := hcap
      _ = 2 * (2 * C₂.total) := by ring
      _ ≤ 2 * (133671 * (bF * bQ1)) := Nat.mul_le_mul_left 2 htotN
  have hcov : Γc ⊆ C₁.union ∪ C₂.union := by
    intro γ hγ
    let γ' : Γc := ⟨γ, hγ⟩
    have hA_mem : fA γ' ∈ U := Finset.mem_image.mpr ⟨γ', Finset.mem_attach _ _, rfl⟩
    rcases hcaseA γ' with ⟨hd1, _⟩ | ⟨hd2, _⟩
    · apply Finset.mem_union_left
      have hA1 : fA γ' ∈ U₁ := Finset.mem_filter.mpr ⟨hA_mem, hd1⟩
      exact Finset.mem_biUnion.mpr ⟨U₁.equivFin ⟨fA γ', hA1⟩, Finset.mem_univ _, by
        simpa [C₁, K1_13_6_3.piecesOf] using hγA γ'⟩
    · apply Finset.mem_union_right
      have hA2 : fA γ' ∈ U₂ := Finset.mem_filter.mpr ⟨hA_mem, hd2⟩
      exact Finset.mem_biUnion.mpr ⟨U₂.equivFin ⟨fA γ', hA2⟩, Finset.mem_univ _, by
        simpa [C₂, K1_13_6_3.piecesOf] using hγA γ'⟩
  have htot := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  calc
    l1 * Γc.card ≤ l1 * (C₁.union.card + C₂.union.card) := Nat.mul_le_mul_left l1 htot
    _ = l1 * C₁.union.card + l1 * C₂.union.card := Nat.mul_add ..
    _ ≤ 2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) +
        l1 * (2 * (133671 * (bF * bQ1))) :=
      Nat.add_le_add hC₁_cap (Nat.mul_le_mul_left l1 hC₂_cap)
    _ = 2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) +
        2 * l1 * (133671 * (bF * bQ1)) := by ring

end ContinuedGen77

/-! ## Section 3A: Unified Basis-Exposing Layer Filtrations (`U_PR`, `U_8000`) & `Q_PR(43)` + `bad_pers_pow_opt_dvd_pr43` -/

section BasisLayers77

open K1_13 (Geom Row embed extend atJet shape indexDegree OrderAt)
open P3 (I K node)
open Koala6978.Jet4.Descent (agreement6977 bankDegree6977 pr714Cutoff77 pr714Width77
  pr714LayerNeed77 pr714SourceRank77 PR714BankRow77 pr714_primary_rank_77 pr714_ceil_gt_77
  jetColumns_card_77)
open ExpandedColumns6970 (jetColumns)
open Koala6978.Jet4.Subcase2bCertBase (g0Box chShape)
open Koala6978.Jet4.Case2C (maxPersistentB liftLower_box_78)
open Koala6978.Jet4.Row4Bank8000 (primaryBox8000 symCount8000 cutoff8000 layerWidth8000
  maxOrder8000 layerNeed8000 sourceRank8000 BankRow8000 row4_8000_primary_rank_77
  jetColumns8000 jetColumns8000_card jetExponents8000 jetExponents8000_finite)
open scoped BigOperators Polynomial

/-- Unified bank-row predicate for any `Row 4` primary bank (`m = 3000` for `U_PR`, `m = 8000` for `U_8000`). -/
def GenBankRow77 (w : I → K) (m : ℕ) (box : Shape) (cols : Finset JetExp) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) box ∧
  (∀ e ∈ P.support, (P.coeff e).natDegree + e.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T) ∧
  (P.support ⊆ cols) ∧
  ∀ i : I, ∀ S : Polynomial Geom, S.eval (embed (node i)) = embed (w i) →
    (Polynomial.X - Polynomial.C (embed (node i))) ^ m ∣ atJet P S

private def genBankSub77 (w : I → K) (m : ℕ) (box : Shape) (cols : Finset JetExp) (T : ℕ) :
    Submodule Geom (Row 4) where
  carrier := { P | GenBankRow77 w m box cols T P }
  zero_mem' := by
    refine ⟨⟨by simp [shape], by simp [shape, indexDegree], by simp [shape]⟩,
      fun e he => by simp at he, fun e he => by simp at he, fun i S _ => by simp [atJet]⟩
  add_mem' {P Q} hP hQ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_add P Q).trans (max_le hP.1.1 hQ.1.1)
    · unfold shape indexDegree
      refine Finset.sup_le fun e he => ?_
      rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hp | hq
      · exact (Finset.le_sup (f := fun s : JetExp => s.sum fun i a => i.val * a) hp).trans hP.1.2.1
      · exact (Finset.le_sup (f := fun s : JetExp => s.sum fun i a => i.val * a) hq).trans hQ.1.2.1
    · exact (MvPolynomial.degreeOf_add_le 3 P Q).trans (max_le hP.1.2.2 hQ.1.2.2)
    · intro e he
      have hdeg (R : Row 4) (hR : ∀ u ∈ R.support, (R.coeff u).natDegree + u.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T) :
          (R.coeff e).natDegree + e.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T ∨ R.coeff e = 0 := by
        by_cases h : e ∈ R.support
        · exact Or.inl (hR e h)
        · exact Or.inr (MvPolynomial.notMem_support_iff.mp h)
      have hp := hdeg P hP.2.1; have hq := hdeg Q hQ.2.1
      change (P.coeff e + Q.coeff e).natDegree + e.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact (Nat.add_le_add_right (Polynomial.natDegree_add_le _ _) _).trans (by omega)
      · rw [hq, add_zero]; exact hp
      · rw [hp, zero_add]; exact hq
      · exfalso; exact (MvPolynomial.mem_support_iff.mp he) (by simp [hp, hq])
    · intro e he
      rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
      · exact hP.2.2.1 h
      · exact hQ.2.2.1 h
    · intro i S hS
      rw [atJet, map_add]; exact dvd_add (hP.2.2.2 i S hS) (hQ.2.2.2 i S hS)
  smul_mem' c P hP := by
    have hsmul : c • P = MvPolynomial.C (Polynomial.C c) * P := by
      ext e k; simp [MvPolynomial.coeff_C_mul]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact Finset.sup_le fun e he => (MvPolynomial.le_totalDegree (MvPolynomial.support_smul he)).trans hP.1.1
    · change indexDegree (c • P) ≤ box.j
      rw [K1_13_1.indexDegree_eq]
      refine Finset.sup_le fun e he => ?_
      have hP' : MvPolynomial.weightedTotalDegree (fun i : Fin 4 => i.val) P ≤ box.j := by
        rw [← K1_13_1.indexDegree_eq]; exact hP.1.2.1
      exact (MvPolynomial.le_weightedTotalDegree _ (MvPolynomial.support_smul he)).trans hP'
    · change (c • P).degreeOf 3 ≤ box.t
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.sup_le fun e he => (MvPolynomial.le_degreeOf_of_mem_support 3 (MvPolynomial.support_smul he)).trans hP.1.2.2
    · intro e he
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (P.coeff e)) _).trans
        (hP.2.1 e (MvPolynomial.support_smul he))
    · intro e he; exact hP.2.2.1 (MvPolynomial.support_smul he)
    · intro i S hS
      rw [hsmul, atJet, map_mul, MvPolynomial.eval_C]
      exact dvd_mul_of_dvd_right (hP.2.2.2 i S hS) _

private instance finiteGenBank77 (w : I → K) (m : ℕ) (box : Shape) (cols : Finset JetExp) (T : ℕ) :
    Module.Finite Geom (genBankSub77 w m box cols T) := by
  classical
  let f : genBankSub77 w m box cols T →ₗ[Geom] ((cols × Fin (T + 1)) → Geom) :=
    { toFun := fun P u => (P.val.coeff u.1.val).coeff u.2.val
      map_add' := fun a b => by ext u; simp
      map_smul' := fun c a => by ext u; simp }
  apply Module.Finite.of_injective f
  intro P Q h
  apply Subtype.ext; apply sub_eq_zero.mp
  have hz : f (P - Q) = 0 := by
    have hs : f (P - Q) = f P - f Q := map_sub f P Q
    rw [hs, h, sub_self]
  apply MvPolynomial.ext; intro e
  by_contra hnz
  have he := MvPolynomial.mem_support_iff.mpr hnz
  have hcol : e ∈ cols := (P - Q).property.2.2.1 he
  have hT : ((P - Q).val.coeff e).natDegree ≤ T :=
    (Nat.le_add_right _ _).trans ((P - Q).property.2.1 e he)
  apply hnz; apply Polynomial.ext; intro k
  change ((P - Q).val.coeff e).coeff k = ((0 : Row 4).coeff e).coeff k
  rw [show (0 : Row 4).coeff e = 0 from rfl, Polynomial.coeff_zero]
  by_cases hk : k < T + 1
  · exact congrFun hz (⟨e, hcol⟩, ⟨k, hk⟩)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem gen_order_of_contact_77 (w : I → K) (m : ℕ) (hm0 : 0 < m)
    (P : Row 4) {T : ℕ} (hT : T ≤ m * agreement6977 - 1)
    (hw : ∀ e ∈ P.support, (P.coeff e).natDegree + e.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ T)
    (hc : ∀ i : I, ∀ S : Polynomial Geom, S.eval (embed (node i)) = embed (w i) →
      (Polynomial.X - Polynomial.C (embed (node i))) ^ m ∣ atJet P S)
    {S : Polynomial Geom} (hS : S.natDegree ≤ bankDegree6977)
    {H : Finset I} (hH : agreement6977 ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    OrderAt P S ((m * agreement6977 - 1 - T) / pr714Width77 + 1) := by
  classical
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  let L : Polynomial Geom := ∏ i ∈ A, (Polynomial.X - Polynomial.C (x i))
  have hLmonic : L.Monic := Polynomial.monic_prod_of_monic A _ fun i _ => Polynomial.monic_X_sub_C (x i)
  have hLdeg : L.natDegree = A.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (x i)]
    simp [Polynomial.natDegree_X_sub_C]
  apply K1_13_3_1.order_of_locator_lines P S L hLmonic.ne_zero
  intro V hV j hj
  let U := L * V
  have hU : U.natDegree ≤ agreement6977 + 3 :=
    Polynomial.natDegree_mul_le.trans (by rw [hLdeg, hA]; exact Nat.add_le_add_left hV _)
  let Q := K1_13_3_1.line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - Polynomial.C (x i)) ^ m ∣ Q.eval (Polynomial.C c) := by
    rw [show Q = K1_13_3_1.line P S U from rfl, K1_13_3_1.eval_line]
    apply hc
    have hL0 : L.eval (x i) = 0 := by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hi (by simp)
    have hU0 : U.eval (x i) = 0 := by simp [U, hL0]
    simpa [x, Polynomial.eval_smul, hU0] using hits i (hAH hi)
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp ProximityPrize.Benchmark.IRSProfile.domain.injective
  have hj' : j ≤ (m * agreement6977 - 1 - T) / pr714Width77 := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (m * agreement6977 - 1 - T) pr714Width77
  rw [Nat.mul_comm _ pr714Width77] at hq
  have hjle : T + pr714Width77 * j ≤ m * agreement6977 - 1 := by
    calc T + pr714Width77 * j ≤ T + pr714Width77 * ((m * agreement6977 - 1 - T) / pr714Width77) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left pr714Width77 hj') T
      _ ≤ T + (m * agreement6977 - 1 - T) := Nat.add_le_add_left hq T
      _ = m * agreement6977 - 1 := Nat.add_sub_of_le hT
  have hline : (Q.coeff j).natDegree ≤ T + pr714Width77 * j := by
    dsimp only [Q]; unfold K1_13_3_1.line
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro e he
    rw [Polynomial.coeff_C_mul]
    have hprod_deg : ((∏ i : Fin 4, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
        Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ e i).coeff j).natDegree ≤
        e.sum (fun i a => (bankDegree6977 - i.val) * a) + pr714Width77 * j := by
      have hgen : ∀ (s : Finset (Fin 4)) (k : ℕ),
          ((∏ i ∈ s, (Polynomial.C (Polynomial.hasseDeriv i.val S) +
            Polynomial.C (Polynomial.hasseDeriv i.val U) * Polynomial.X) ^ e i).coeff k).natDegree ≤
          (∑ i ∈ s, (bankDegree6977 - i.val) * e i) + pr714Width77 * k := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · intro k; rw [Finset.prod_empty, Finset.sum_empty, zero_add, Polynomial.coeff_one]
          split_ifs <;> simp
        · intro a s ha ih k
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.coeff_mul]
          apply Polynomial.natDegree_sum_le_of_forall_le
          intro p hp
          have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
          have hpow : ∀ (n r : ℕ),
              (((Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X) ^ n).coeff r).natDegree ≤
              (bankDegree6977 - a.val) * n + pr714Width77 * r := by
            intro n; induction n with
            | zero => intro r; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
            | succ n ihp =>
              intro r
              let base := Polynomial.C (Polynomial.hasseDeriv a.val S) +
                Polynomial.C (Polynomial.hasseDeriv a.val U) * Polynomial.X
              have hS' : (Polynomial.hasseDeriv a.val S).natDegree ≤ bankDegree6977 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le S a.val).trans (Nat.sub_le_sub_right hS a.val)
              have hU' : (Polynomial.hasseDeriv a.val U).natDegree ≤ agreement6977 + 3 - a.val :=
                (Polynomial.natDegree_hasseDeriv_le U a.val).trans (Nat.sub_le_sub_right hU a.val)
              have hsplit : base ^ (n + 1) =
                  base ^ n * Polynomial.C (Polynomial.hasseDeriv a.val S) +
                  (base ^ n * Polynomial.X) * Polynomial.C (Polynomial.hasseDeriv a.val U) := by
                rw [pow_succ]; dsimp only [base]; ring
              rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
              · refine Polynomial.natDegree_mul_le.trans ?_
                have := ihp r; dsimp only [base] at *; rw [Nat.mul_succ]; omega
              · cases r with
                | zero => simp
                | succ r' =>
                  rw [Polynomial.coeff_mul_X]
                  refine Polynomial.natDegree_mul_le.trans ?_
                  have := ihp r'; dsimp only [base] at *
                  have hwa : agreement6977 + 3 - a.val ≤ (bankDegree6977 - a.val) + pr714Width77 := by
                    have : a.val < 4 := a.isLt; unfold pr714Width77 agreement6977 bankDegree6977; omega
                  rw [Nat.mul_succ, Nat.mul_succ]; omega
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 := hpow (e a) p.1; have h2 := ih p.2
          calc _ ≤ ((bankDegree6977 - a.val) * e a + pr714Width77 * p.1) +
                ((∑ i ∈ s, (bankDegree6977 - i.val) * e i) + pr714Width77 * p.2) := Nat.add_le_add h1 h2
            _ = ((bankDegree6977 - a.val) * e a + ∑ i ∈ s, (bankDegree6977 - i.val) * e i) +
                pr714Width77 * (p.1 + p.2) := by ring
            _ = _ := by rw [hp_eq]
      have hfin := hgen Finset.univ j
      have hsum_eq : ∑ i : Fin 4, (bankDegree6977 - i.val) * e i =
          e.sum (fun i a => (bankDegree6977 - i.val) * a) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rwa [hsum_eq] at hfin
    refine Polynomial.natDegree_mul_le.trans ?_
    have hwm := hw e he
    exact (Nat.add_le_add_left hprod_deg (P.coeff e).natDegree).trans (by omega)
  have hdegree : (Q.coeff j).natDegree < m * A.card := by
    rw [hA]
    exact (hline.trans hjle).trans_lt (Nat.sub_lt (Nat.mul_pos hm0 (by decide)) (by decide))
  exact K1_13_3_1.line_contacts_zero Q A x hx m hcontact j hdegree

private theorem linearIndependent_generic_of_symbolAt_row4 (x : Geom) {r : ℕ} (e : Fin r → Row 4)
    (hli : LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i))) :
    LinearIndependent GenericField (fun i => toGen (e i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i₁, hi₁⟩ := hne
  have hfrac (i : Fin r) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
      IsLocalization.mk' GenericField num den = c i := by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (c i)
    exact ⟨num, den, h⟩
  choose num den hden using hfrac
  let D : Polynomial Geom := ∏ i : Fin r, (den i).1
  have hDne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (den i).2
  let p (i : Fin r) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
  have hp_eq (i : Fin r) : algebraMap (Polynomial Geom) GenericField (p i) =
      algebraMap (Polynomial Geom) GenericField D * c i := by
    rw [← hden i]
    have hD_split : D = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
      (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
    have hden_ne : algebraMap (Polynomial Geom) GenericField (den i).1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
        (nonZeroDivisors.ne_zero (den i).2)
    apply mul_right_cancel₀ hden_ne
    calc algebraMap (Polynomial Geom) GenericField (p i) * algebraMap (Polynomial Geom) GenericField (den i).1
        = algebraMap (Polynomial Geom) GenericField (num i) *
            (algebraMap (Polynomial Geom) GenericField (den i).1 *
              algebraMap (Polynomial Geom) GenericField (∏ j ∈ Finset.univ.erase i, (den j).1)) := by
          simp only [p, map_mul]; ring
      _ = algebraMap (Polynomial Geom) GenericField (num i) * algebraMap (Polynomial Geom) GenericField D := by
          rw [← map_mul, ← hD_split]
      _ = algebraMap (Polynomial Geom) GenericField D * (algebraMap (Polynomial Geom) GenericField (den i).1 *
            IsLocalization.mk' GenericField (num i) (den i)) := by
          rw [IsLocalization.mk'_spec' GenericField (num i) (den i)]; ring
      _ = _ := by ring
  have hsum_row : ∑ i : Fin r, MvPolynomial.C (p i) * e i = 0 := by
    apply toGen_injective; rw [map_zero, map_sum]
    have hterm (i : Fin r) : toGen (MvPolynomial.C (p i) * e i) =
        MvPolynomial.C (algebraMap (Polynomial Geom) GenericField D) * (c i • toGen (e i)) := by
      rw [map_mul, show toGen (MvPolynomial.C (p i)) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField (p i)) from MvPolynomial.map_C _ _,
        hp_eq i, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum, hc, mul_zero]
  have hp1_ne : p i₁ ≠ 0 := by
    intro h0
    have h1 := hp_eq i₁; rw [h0, map_zero] at h1
    have hDa : algebraMap (Polynomial Geom) GenericField D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hDne
    exact hi₁ ((mul_eq_zero.mp h1.symm).resolve_left hDa)
  let linF : Polynomial Geom := Polynomial.X - Polynomial.C x
  have hlinNe : linF ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
  let nz := Finset.univ.filter fun i : Fin r => p i ≠ 0
  have hnz_ne : nz.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_ne⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image nz (fun i => (p i).rootMultiplicity x) hnz_ne
  set k := (p i₀).rootMultiplicity x
  have hdvd (i : Fin r) : linF ^ k ∣ p i := by
    by_cases h0 : p i = 0
    · rw [h0]; exact dvd_zero _
    · exact (pow_dvd_pow linF (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))).trans
        (Polynomial.pow_rootMultiplicity_dvd (p i) x)
  choose q hq using hdvd
  have hsum_q : ∑ i : Fin r, MvPolynomial.C (q i) * e i = 0 := by
    have hpow_ne : (MvPolynomial.C (linF ^ k) : Row 4) ≠ 0 := by
      simpa [MvPolynomial.C_eq_zero] using pow_ne_zero k hlinNe
    apply mul_left_cancel₀ hpow_ne
    rw [mul_zero, Finset.mul_sum]
    convert hsum_row using 2 with i
    rw [← mul_assoc, ← MvPolynomial.C_mul, ← hq i]
  have hqi0 : (q i₀).eval x ≠ 0 := by
    intro hroot
    have hpow1 : linF ^ (k + 1) ∣ p i₀ := by
      rw [hq i₀, pow_succ]; exact mul_dvd_mul_left (linF ^ k) (Polynomial.dvd_iff_isRoot.mpr hroot)
    have hle := (Polynomial.le_rootMultiplicity_iff (Finset.mem_filter.mp hi₀).2).mpr hpow1
    omega
  have hsym0 : ∑ i : Fin r, ((q i).eval x) • K1_13_3.symbolAt x (e i) = 0 := by
    have h0 := congrArg (K1_13_3.symbolAt x) hsum_q
    rw [map_zero, map_sum] at h0
    convert h0 using 2 with i
    rw [map_mul, MvPolynomial.smul_eq_C_mul]; congr 1
    simp [K1_13_3.symbolAt, MvPolynomial.map_C]
  exact hqi0 (Fintype.linearIndependent_iff.mp hli (fun i => (q i).eval x) hsym0 i₀)

/-- **Unified Basis-Exposing Layer Filtration (`generic_basis_layers_77`):**
    Produces `GenericField`-linearly independent `Row 4` basis elements `rowGen r i` at EVERY layer `r`,
    EACH directly satisfying `GenBankRow77` (`TrueWeightLE` with ZERO denominator clearing!) AND `OrderAt _ S r`! -/
theorem generic_basis_layers_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (m : ℕ) (hm0 : 0 < m) (box : Shape) (cols : Finset JetExp)
    (srcRank maxOrd need : ℕ)
    (hmaxOrd : (m * agreement6977 - 1) / pr714Width77 + 1 ≤ maxOrd)
    (hceil : pr714Width77 * (need - 1) < srcRank)
    (hrank : ∃ e : Fin srcRank → Row 4, LinearIndependent Geom e ∧
      ∀ i, GenBankRow77 w m box cols (m * agreement6977 - 1) (e i)) :
    ∃ (d : ℕ → ℕ) (rowGen : ∀ r, Fin (d r) → Row 4),
      need ≤ ∑ r ∈ Finset.Icc 1 maxOrd, d r ∧
      (∀ r, d r ≤ cols.card) ∧
      ∀ r ∈ Finset.Icc 1 maxOrd,
        LinearIndependent GenericField (fun i => toGen (rowGen r i)) ∧
        (∀ i, GenBankRow77 w m box cols (m * agreement6977 - 1 - (r - 1) * pr714Width77) (rowGen r i)) ∧
        (∀ i, ∀ γ ∈ Γ, OrderAt (rowGen r i) (extend (s γ)) r) := by
  classical
  let cut := m * agreement6977 - 1
  let used : Finset Geom := Finset.univ.image fun i : I => embed (node i)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset used
  have hx' : ∀ i : I, x ≠ embed (node i) := fun i h => hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
  let symLin : Row 4 →ₗ[Geom] K1_13_3.Symbol :=
    { toFun := K1_13_3.symbolAt x
      map_add' := map_add (K1_13_3.symbolAt x)
      map_smul' := fun c P => by
        change MvPolynomial.map (Polynomial.evalRingHom x) (c • P) =
          c • MvPolynomial.map (Polynomial.evalRingHom x) P
        ext e; simp [MvPolynomial.coeff_map, Polynomial.eval_smul] }
  let bankEval (T : ℕ) : genBankSub77 w m box cols T →ₗ[Geom] K1_13_3.Symbol :=
    symLin.comp (genBankSub77 w m box cols T).subtype
  let linF : Polynomial Geom := Polynomial.X - Polynomial.C x
  have hlinNe : linF ≠ 0 := (Polynomial.monic_X_sub_C x).ne_zero
  have hlinDeg : linF.natDegree = 1 := Polynomial.natDegree_X_sub_C x
  have hsupp (P : Row 4) : (MvPolynomial.C linF * P).support = P.support := by
    ext e; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero, hlinNe, false_or]
  have hdiv (P : Row 4) (h0 : K1_13_3.symbolAt x P = 0) : ∃ Q : Row 4, MvPolynomial.C linF * Q = P := by
    have hdvd (e : JetExp) : linF ∣ P.coeff e := by
      rw [show linF = Polynomial.X - Polynomial.C x from rfl, Polynomial.dvd_iff_isRoot]
      simpa [K1_13_3.symbolAt, MvPolynomial.coeff_map] using congrArg (fun R : K1_13_3.Symbol => R.coeff e) h0
    choose q hq using hdvd
    refine ⟨∑ e ∈ P.support, MvPolynomial.monomial e (q e), ?_⟩
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    by_cases he : e ∈ P.support
    · rw [Finset.sum_eq_single e (fun n _ hne => by simp [MvPolynomial.coeff_monomial, hne])
        (fun h' => (h' he).elim)]; simp [hq e]
    · rw [Finset.sum_eq_zero (fun n hn => by
        have hne : n ≠ e := fun h => he (h ▸ hn); simp [MvPolynomial.coeff_monomial, hne]), mul_zero]
      exact (MvPolynomial.notMem_support_iff.mp he).symm
  have hmul_iff (T : ℕ) (P : Row 4) :
      GenBankRow77 w m box cols (T + 1) (MvPolynomial.C linF * P) ↔ GenBankRow77 w m box cols T P := by
    have hshape : shape (MvPolynomial.C linF * P) = shape P := by
      unfold shape indexDegree
      simp only [MvPolynomial.totalDegree_eq, MvPolynomial.weightedTotalDegree, MvPolynomial.degreeOf_eq_sup, hsupp]
    constructor
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape ▸ hb, ?_, fun e he => hj ((hsupp P).symm ▸ he), ?_⟩
      · intro e he
        have h := hw e ((hsupp P).symm ▸ he)
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp he),
          hlinDeg] at h; omega
      · intro i S hS
        have h := hc i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C] at h
        have hcop : IsCoprime ((Polynomial.X - Polynomial.C (embed (node i))) ^ m) linF :=
          IsCoprime.pow_left (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hx' i).symm)))
        exact hcop.dvd_of_dvd_mul_left h
    · rintro ⟨hb, hw, hj, hc⟩
      refine ⟨hshape.symm ▸ hb, ?_, fun e he => hj (hsupp P ▸ he), ?_⟩
      · intro e he
        have he' : e ∈ P.support := hsupp P ▸ he
        have h := hw e he'
        rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hlinNe (MvPolynomial.mem_support_iff.mp he'),
          hlinDeg]; omega
      · intro i S hS
        rw [atJet, map_mul, MvPolynomial.eval_C]; exact dvd_mul_of_dvd_right (hc i S hS) _
  have hker0 : LinearMap.ker (bankEval 0) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro P hP
    apply Subtype.ext; apply MvPolynomial.ext; intro e
    by_contra hne
    have he := MvPolynomial.mem_support_iff.mpr hne
    have hdeg0 : (P.val.coeff e).natDegree = 0 := by have := P.property.2.1 e he; omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have h0 := congrArg (fun R : K1_13_3.Symbol => R.coeff e) (LinearMap.mem_ker.mp hP)
    simp only [bankEval, LinearMap.comp_apply, Submodule.coe_subtype, symLin, LinearMap.coe_mk,
      AddHom.coe_mk, K1_13_3.symbolAt, MvPolynomial.coeff_map, Polynomial.coe_evalRingHom] at h0
    rw [hC, Polynomial.eval_C, show (0 : K1_13_3.Symbol).coeff e = 0 from rfl] at h0
    exact hne (by rw [hC, h0, map_zero]; rfl)
  have hkerS (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval (T + 1))) =
      Module.finrank Geom (genBankSub77 w m box cols T) := by
    let φ : genBankSub77 w m box cols T →ₗ[Geom] LinearMap.ker (bankEval (T + 1)) :=
      { toFun := fun P => ⟨⟨MvPolynomial.C linF * P.val, (hmul_iff T P.val).mpr P.property⟩, by
          rw [LinearMap.mem_ker]; apply MvPolynomial.ext; intro e
          simp [bankEval, symLin, K1_13_3.symbolAt, MvPolynomial.coeff_map, linF]⟩
        map_add' := fun a b => by apply Subtype.ext; apply Subtype.ext; simp [mul_add]
        map_smul' := fun c a => by
          apply Subtype.ext; apply Subtype.ext; simp only [Submodule.coe_add, Submodule.coe_smul,
            SetLike.val_smul, RingHom.id_apply]
          rw [mul_smul_comm] }
    have hbij : Function.Bijective φ := by
      constructor
      · intro a b hab
        have h1 : MvPolynomial.C linF * a.val = MvPolynomial.C linF * b.val :=
          congrArg (fun u => u.val.val) hab
        have hlinC : (MvPolynomial.C linF : Row 4) ≠ 0 := by simpa [MvPolynomial.C_eq_zero] using hlinNe
        exact Subtype.ext (mul_left_cancel₀ hlinC h1)
      · intro ⟨P, hP⟩
        obtain ⟨Q, hQ⟩ := hdiv P.val (LinearMap.mem_ker.mp hP)
        have hQmem : GenBankRow77 w m box cols T Q := (hmul_iff T Q).mp (hQ ▸ P.property)
        exact ⟨⟨Q, hQmem⟩, Subtype.ext (Subtype.ext hQ)⟩
    exact (LinearEquiv.ofBijective φ hbij).finrank_eq.symm
  let rT (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval T))
  have hsumT : srcRank ≤ ∑ T ∈ Finset.range (cut + 1), rT T := by
    have heq (T : ℕ) : Module.finrank Geom (genBankSub77 w m box cols T) =
        ∑ V ∈ Finset.range (T + 1), rT V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := genBankSub77 w m box cols 0) (V₂ := K1_13_3.Symbol) (bankEval 0)
        rw [hker0, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := genBankSub77 w m box cols (T + 1)) (V₂ := K1_13_3.Symbol) (bankEval (T + 1))
        rw [hkerS, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]; exact h.symm
    obtain ⟨e, he, hmem⟩ := hrank
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : genBankSub77 w m box cols cut)) :=
      LinearIndependent.of_comp (genBankSub77 w m box cols cut).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  have heT (T : ℕ) : ∃ e : Fin (rT T) → Row 4,
      (∀ i, GenBankRow77 w m box cols T (e i)) ∧
      LinearIndependent Geom (fun i => K1_13_3.symbolAt x (e i)) := by
    let b := Module.finBasis Geom (LinearMap.range (bankEval T))
    choose e he using fun i : Fin (rT T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    rwa [show (fun i => K1_13_3.symbolAt x (e i).val) = fun i => (b i).val from funext he]
  have hpart_gen : ∀ (N W R : ℕ), 0 < W → N / W + 1 ≤ R →
      ∑ T ∈ Finset.range (N + 1), rT T ≤
      ∑ u ∈ Finset.range W, ∑ r ∈ Finset.Icc 1 R,
        (if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0) := by
    intro N W R hW hR
    let phi (T : ℕ) : ℕ × ℕ := ((N - T) % W, (N - T) / W + 1)
    let valG (u r : ℕ) : ℕ := if (r - 1) * W + u ≤ N then rT (N - ((r - 1) * W + u)) else 0
    have hmaps : ∀ T ∈ Finset.range (N + 1), phi T ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R) := by
      intro T hT
      have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hW),
        Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _),
          (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le N T)) 1).trans hR⟩⟩
    have hinj : Set.InjOn phi (Finset.range (N + 1) : Set ℕ) := by
      intro T1 h1 T2 h2 heq
      have h1le : T1 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h1); omega
      have h2le : T2 ≤ N := by have := Finset.mem_range.mp (Finset.mem_coe.mp h2); omega
      have hm1 : (N - T1) % W = (N - T2) % W := congrArg Prod.fst heq
      have hd1 : (N - T1) / W = (N - T2) / W := Nat.succ.inj (congrArg Prod.snd heq)
      have hsub : N - T1 = N - T2 := by
        rw [← Nat.div_add_mod (N - T1) W, ← Nat.div_add_mod (N - T2) W, hm1, hd1]
      omega
    rw [← Finset.sum_product']
    calc ∑ T ∈ Finset.range (N + 1), rT T
        = ∑ T ∈ Finset.range (N + 1), valG (phi T).1 (phi T).2 := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTle : T ≤ N := by have := Finset.mem_range.mp hT; omega
          have hrem : (phi T).2 - 1 = (N - T) / W := Nat.add_sub_cancel _ 1
          have hmul : ((phi T).2 - 1) * W + (phi T).1 = N - T := by
            rw [hrem, mul_comm]; exact Nat.div_add_mod (N - T) W
          dsimp only [valG]
          rw [ite_eq_left (by rw [hmul]; omega), hmul, Nat.sub_sub_self hTle]
      _ = ∑ p ∈ (Finset.range (N + 1)).image phi, valG p.1 p.2 :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => valG p.1 p.2) hinj).symm
      _ ≤ ∑ p ∈ (Finset.range W) ×ˢ (Finset.Icc 1 R), valG p.1 p.2 :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
  let Tof (u r : ℕ) : ℕ := cut - ((r - 1) * pr714Width77 + u)
  let val (u r : ℕ) : ℕ := if (r - 1) * pr714Width77 + u ≤ cut then rT (Tof u r) else 0
  have hpart := hpart_gen cut pr714Width77 maxOrd (by decide) hmaxOrd
  have hex_u : ∃ u ∈ Finset.range pr714Width77, need ≤ ∑ r ∈ Finset.Icc 1 maxOrd, val u r := by
    by_contra hno; push Not at hno
    have hlt : ∑ u ∈ Finset.range pr714Width77, ∑ r ∈ Finset.Icc 1 maxOrd, val u r ≤
        pr714Width77 * (need - 1) := by
      calc _ ≤ ∑ _ ∈ Finset.range pr714Width77, (need - 1) :=
            Finset.sum_le_sum fun u hu => by have := hno u hu; omega
        _ = pr714Width77 * (need - 1) := by simp
    dsimp only [val, Tof] at hlt
    omega
  obtain ⟨u₀, hu₀, hsum_u₀⟩ := hex_u
  have hu₀_lt : u₀ < pr714Width77 := Finset.mem_range.mp hu₀
  let d (r : ℕ) : ℕ := if r ∈ Finset.Icc 1 maxOrd then val u₀ r else 0
  have hd_eq (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrd)
      (hle : (r - 1) * pr714Width77 + u₀ ≤ cut) : d r = rT (Tof u₀ r) := by
    dsimp only [d, val]; rw [if_pos hr, if_pos hle]
  let rowGen (r : ℕ) : Fin (d r) → Row 4 := fun i =>
    if hr : r ∈ Finset.Icc 1 maxOrd then
      if hle : (r - 1) * pr714Width77 + u₀ ≤ cut then
        Classical.choose (heT (Tof u₀ r)) (i.cast (hd_eq r hr hle))
      else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; rw [if_pos hr, if_neg hle]); omega)
    else (by exfalso; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d]; rw [if_neg hr]); omega)
  have hrow_props (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrd) (i : Fin (d r)) :
      GenBankRow77 w m box cols (Tof u₀ r) (rowGen r i) ∧ (r - 1) * pr714Width77 + u₀ ≤ cut := by
    have hle : (r - 1) * pr714Width77 + u₀ ≤ cut := by
      by_contra h; have hi := i.isLt; have h0 : d r = 0 := (by dsimp only [d, val]; rw [if_pos hr, if_neg h]); omega
    refine ⟨?_, hle⟩
    dsimp only [rowGen]; rw [dif_pos hr, dif_pos hle]
    exact (Classical.choose_spec (heT (Tof u₀ r))).1 _
  have hrow_li (r : ℕ) (hr : r ∈ Finset.Icc 1 maxOrd) :
      LinearIndependent GenericField (fun i => toGen (rowGen r i)) := by
    by_cases hle : (r - 1) * pr714Width77 + u₀ ≤ cut
    · apply linearIndependent_generic_of_symbolAt_row4 x
      have hspec := (Classical.choose_spec (heT (Tof u₀ r))).2
      have heq : (fun i : Fin (d r) => K1_13_3.symbolAt x (rowGen r i)) =
          (fun j => K1_13_3.symbolAt x (Classical.choose (heT (Tof u₀ r)) j)) ∘ (Fin.cast (hd_eq r hr hle)) := by
        funext i; dsimp only [rowGen, Function.comp]; rw [dif_pos hr, dif_pos hle]
      rw [heq]; exact hspec.comp _ (Fin.cast_injective _)
    · have hd0 : d r = 0 := by dsimp only [d, val]; rw [if_pos hr, if_neg hle]
      rw [Fintype.linearIndependent_iff]; intro g _ i; exfalso; have := i.isLt; omega
  refine ⟨d, rowGen, ?_, ?_, fun r hr => ⟨hrow_li r hr, fun i => ?_, fun i γ hγ => ?_⟩⟩
  · exact hsum_u₀.trans (le_of_eq (Finset.sum_congr rfl fun r hr => (if_pos hr).symm))
  · intro r
    by_cases hr : r ∈ Finset.Icc 1 maxOrd
    · let W := MvPolynomial.restrictSupport GenericField (cols : Set JetExp)
      let U := Submodule.span GenericField (Set.range (fun i : Fin (d r) => toGen (rowGen r i)))
      have hleW : U ≤ W := by
        intro P hP; rw [MvPolynomial.mem_restrictSupport_iff]
        refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb e he =>
          (Finset.mem_union.mp (MvPolynomial.support_add he)).elim (ha ·) (hb ·))
          (fun c a _ ha e he => ha (MvPolynomial.support_smul he)) hP
        rintro _ ⟨i, rfl⟩ e he
        exact (hrow_props r hr i).1.2.2.1 (MvPolynomial.support_map_subset _ _ he)
      letI : Module.Finite GenericField W := MvPolynomial.restrictSupport_finite cols.finite_toSet
      have hfin := Submodule.finrank_mono hleW
      rw [MvPolynomial.finrank_restrictSupport_finset, finrank_span_eq_card (hrow_li r hr), Fintype.card_fin] at hfin
      exact hfin
    · dsimp only [d]; rw [if_neg hr]; exact Nat.zero_le _
  · obtain ⟨hbr, hle⟩ := hrow_props r hr i
    exact ⟨hbr.1, fun e he => (hbr.2.1 e he).trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) cut),
      hbr.2.2.1, hbr.2.2.2⟩
  · obtain ⟨hbr, hle⟩ := hrow_props r hr i
    obtain ⟨Tγ, hTγ_card, hTγ_hits⟩ := hm.hits γ hγ
    have hSdeg : (extend (s γ)).natDegree ≤ bankDegree6977 :=
      Polynomial.natDegree_map_le.trans (hm.degree γ hγ)
    have hhits' : ∀ j ∈ Tγ, (extend (s γ)).eval (embed (node j)) = embed (w j) := fun j hj => by
      rw [extend, Polynomial.eval_map_apply, hTγ_hits j hj]
    have hord := gen_order_of_contact_77 w m hm0 (rowGen r i) (Nat.sub_le cut _)
      hbr.2.1 hbr.2.2.2 hSdeg hTγ_card hhits'
    have hreq : (cut - Tof u₀ r) / pr714Width77 + 1 = r := by
      dsimp only [Tof]
      have hsub : cut - (cut - ((r - 1) * pr714Width77 + u₀)) = (r - 1) * pr714Width77 + u₀ := by omega
      rw [hsub, Nat.add_div_of_dvd_right (dvd_mul_left pr714Width77 (r - 1)),
        Nat.mul_div_cancel _ (by decide : 0 < pr714Width77), Nat.div_eq_of_lt hu₀_lt, add_zero]
      have hr1 := (Finset.mem_Icc.mp hr).1; omega
    rwa [hreq] at hord

/-- **PR #714 basis-exposing layer filtration** (`42.18` layers, `TrueWeightLE ≤ 540M`, `Q_PR(43)` `x`-deg `≤ 538869000`). -/
theorem pr714_basis_layers_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) :
    ∃ (d : ℕ → ℕ) (rowGen : ∀ r, Fin (d r) → Row 4),
      pr714LayerNeed77 ≤ ∑ r ∈ Finset.Icc 1 11671, d r ∧
      (∀ r, d r ≤ 427286700047) ∧
      ∀ r ∈ Finset.Icc 1 11671,
        LinearIndependent GenericField (fun i => toGen (rowGen r i)) ∧
        (∀ i, GenBankRow77 w 3000 ExpandedPrimary6970.primaryBox jetColumns
          (pr714Cutoff77 - (r - 1) * pr714Width77) (rowGen r i)) ∧
        (∀ i, ∀ γ ∈ Γ, OrderAt (rowGen r i) (extend (s γ)) r) := by
  obtain ⟨e, he, hmem⟩ := pr714_primary_rank_77 w
  obtain ⟨d, rg, hsum, hle, hrest⟩ := generic_basis_layers_77 hm 3000 (by decide)
    ExpandedPrimary6970.primaryBox jetColumns pr714SourceRank77 11671 pr714LayerNeed77
    (by decide) pr714_ceil_gt_77 ⟨e, he, fun i =>
      ⟨(hmem i).1, (hmem i).2.1, fun m hm =>
        ExpandedColumns6970.jetExponents_finite.mem_toFinset.mpr ((hmem i).2.2.1 m hm),
        (hmem i).2.2.2⟩⟩
  exact ⟨d, rg, hsum, fun r => (hle r).trans_eq jetColumns_card_77, hrest⟩

/-- **`m_p = 8000` basis-exposing layer filtration** (`120.17` layers, `TrueWeightLE ≤ 1.44B < K1.p`). -/
theorem row4_8000_basis_layers_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) :
    ∃ (d : ℕ → ℕ) (rowGen : ∀ r, Fin (d r) → Row 4),
      layerNeed8000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder8000, d r ∧
      (∀ r, d r ≤ symCount8000) ∧
      ∀ r ∈ Finset.Icc 1 maxOrder8000,
        LinearIndependent GenericField (fun i => toGen (rowGen r i)) ∧
        (∀ i, GenBankRow77 w 8000 primaryBox8000 jetColumns8000
          (cutoff8000 - (r - 1) * layerWidth8000) (rowGen r i)) ∧
        (∀ i, ∀ γ ∈ Γ, OrderAt (rowGen r i) (extend (s γ)) r) := by
  obtain ⟨e, he, hmem⟩ := row4_8000_primary_rank_77 w
  have hceil8000 : pr714Width77 * (layerNeed8000 - 1) < sourceRank8000 := by
    norm_num [pr714Width77, agreement6977, bankDegree6977, layerNeed8000, sourceRank8000]
  obtain ⟨d, rg, hsum, hle, hrest⟩ := generic_basis_layers_77 hm 8000 (by decide)
    primaryBox8000 jetColumns8000 sourceRank8000 maxOrder8000 layerNeed8000
    (by decide) hceil8000 ⟨e, he, fun i =>
      ⟨(hmem i).1, (hmem i).2.1, fun m hm =>
        jetExponents8000_finite.mem_toFinset.mpr ((hmem i).2.2.1 m hm),
        (hmem i).2.2.2⟩⟩
  exact ⟨d, rg, hsum, fun r => (hle r).trans_eq jetColumns8000_card, hrest⟩

/-- Convert `GenBankRow77` (`D = 133438`) to `K1_13.TrueWeightLE` (`D = 133671`, `+233 * b`). -/
theorem trueWeight_of_genBankRow {w : I → K} {m : ℕ} {box : Shape} {cols : Finset JetExp} {T : ℕ}
    {P : Row 4} (h : GenBankRow77 w m box cols T P) :
    K1_13.TrueWeightLE P (T + 233 * box.b) := by
  intro e he
  have hw := h.2.1 e he
  have htot : e.sum (fun _ a => a) ≤ box.b := (MvPolynomial.le_totalDegree he).trans h.1.1
  have hdiff : e.sum (fun i a => (133671 - i.val) * a) ≤
      e.sum (fun i a => (bankDegree6977 - i.val) * a) + 233 * e.sum (fun _ a => a) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp),
      Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : i.val < 4 := i.isLt
    change (133671 - i.val) * e i ≤ (133438 - i.val) * e i + 233 * e i
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hmul : 233 * e.sum (fun _ a => a) ≤ 233 * box.b := Nat.mul_le_mul_left 233 htot
  omega

/-- `hasseDeriv α` preserves `K1_13.TrueWeightLE _ B`! -/
theorem trueWeight_hasseDeriv {P : Row 4} {B : ℕ} (hP : K1_13.TrueWeightLE P B) (α : JetExp) :
    K1_13.TrueWeightLE (Koala6978.Jet4.AlgGeo.hasseDeriv α P) B := by
  intro e he
  have hadd := Koala6978.Jet4.AlgGeo.mem_support_hasseDeriv he
  have hcoeff : ((Koala6978.Jet4.AlgGeo.hasseDeriv α P).coeff e).natDegree ≤ (P.coeff (e + α)).natDegree := by
    rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv, ← Polynomial.C_eq_natCast]
    exact Polynomial.natDegree_C_mul_le _ _
  have hwt_le : e.sum (fun i a => (133671 - i.val) * a) ≤
      (e + α).sum (fun i a => (133671 - i.val) * a) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by simp)
  have h0 := hP (e + α) hadd
  omega

/-- Existence of a fixed **`Q_PR(40)`** with `x`-degree `≤ 538,869,000` (`PR #714` at layer `≥ 40`). -/
theorem exists_pr40_row {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) :
    ∃ Q_PR : Row 4, Q_PR ≠ 0 ∧ InBox (shape Q_PR) ExpandedPrimary6970.primaryBox ∧
      (∀ e ∈ Q_PR.support, (Q_PR.coeff e).natDegree ≤ 538869000) ∧
      K1_13.TrueWeightLE Q_PR 540000000 ∧
      ∀ γ ∈ Γ, OrderAt Q_PR (extend (s γ)) 40 := by
  obtain ⟨d, rg, hsum, hle, hrest⟩ := pr714_basis_layers_77 hm
  have hex : ∃ r ∈ Finset.Icc 40 11671, 0 < d r := by
    by_contra hno; push Not at hno
    have hsplit : ∑ r ∈ Finset.Icc 1 11671, d r =
        (∑ r ∈ Finset.Icc 1 39, d r) + ∑ r ∈ Finset.Icc 40 11671, d r := by
      have hu : Finset.Icc 1 11671 = Finset.Icc 1 39 ∪ Finset.Icc 40 11671 := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 => by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
    have hhi : ∑ r ∈ Finset.Icc 40 11671, d r = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
    have hlo : ∑ r ∈ Finset.Icc 1 39, d r ≤ 39 * 427286700047 := by
      calc _ ≤ ∑ _ ∈ Finset.Icc 1 39, 427286700047 := Finset.sum_le_sum fun r _ => hle r
        _ = 39 * 427286700047 := by simp
    have hbad : 39 * 427286700047 < pr714LayerNeed77 := by decide
    omega
  obtain ⟨r, hr41, hdr⟩ := hex
  have hr : r ∈ Finset.Icc 1 11671 := by
    simp only [Finset.mem_Icc] at hr41 ⊢; omega
  obtain ⟨hli, hbr, hord⟩ := hrest r hr
  let i0 : Fin (d r) := ⟨0, hdr⟩
  let Q := rg r i0
  have hQ0 : Q ≠ 0 := fun h0 => by
    have hne := hli.ne_zero i0
    exact hne (by simp only [Q] at h0; rw [h0, map_zero])
  have hT_le : pr714Cutoff77 - (r - 1) * pr714Width77 ≤ 538869000 := by
    have hr1 : 40 ≤ r := (Finset.mem_Icc.mp hr41).1
    have hm1 : 39 * pr714Width77 ≤ (r - 1) * pr714Width77 := Nat.mul_le_mul_right _ (by omega)
    have hnum : pr714Cutoff77 - 39 * pr714Width77 ≤ 538869000 := by
      norm_num [pr714Cutoff77, pr714Width77, agreement6977, bankDegree6977]
    exact (Nat.sub_le_sub_left hm1 _).trans hnum
  have htw : K1_13.TrueWeightLE Q 540000000 := by
    have h1 := trueWeight_of_genBankRow (hbr i0)
    intro e he
    have h2 := h1 e he
    have hnum : 538869000 + 233 * ExpandedPrimary6970.primaryBox.b ≤ 540000000 := by
      norm_num [ExpandedPrimary6970.primaryBox]
    dsimp only [Q] at *; omega
  refine ⟨Q, hQ0, (hbr i0).1, fun e he => ((Nat.le_add_right _ _).trans ((hbr i0).2.1 e he)).trans hT_le,
    htw, fun γ hγ => ?_⟩
  have h41 : 40 ≤ r := (Finset.mem_Icc.mp hr41).1
  intro m hm
  exact h41.trans (hord i0 γ hγ m hm)

/-- Tight per-shape `L` parameter for `bad_pers_pow_opt_dvd_pr43` (`pow_dvd = 44 - persNeedL b j t`):
    - `t = 2, j ≥ 8, b ≥ 3`: `L ∈ {15, 9, 6, 4, 3}` (`pow_dvd ∈ {29, 35, 38, 40, 41}`)
    - `t = 1, j ≥ 5, b ≥ 2`: `L = 26` (`pow_dvd = 18`)
    - all other persistent shapes: `L = 37` (`pow_dvd = 7`). -/
def persNeedL (b j t : ℕ) : ℕ :=
  if t = 2 ∧ 8 ≤ j ∧ 3 ≤ b then
    if b ≤ 3 then 14 else if b ≤ 4 then 9 else if b ≤ 5 then 7 else if b ≤ 7 then 5 else if b ≤ 9 then 4 else 3
  else if t = 1 ∧ 5 ≤ j ∧ 2 ≤ b then 23
  else 37

private def persOptCheckOne (b j t : ℕ) : Bool :=
  let L := persNeedL b j t
  let g0B := g0Box b j t
  let chR := chShape ⟨b, j, t⟩
  let chD := chShape ⟨b - 1, j - 3, t - 1⟩
  let prB : Shape := ⟨4024, 1744, 540⟩
  let lhs := 2 * Koala6978.Jet4.Subcase2bCertBase.baFast g0B chR prB +
    L * Koala6978.Jet4.Subcase2bCertBase.baFast g0B chR chD
  let rhs := 1920 * (2 * L) * capW8000 (linWeight 1 5 9 ⟨b, j, t⟩) * CAP_UNIT
  decide (lhs ≤ rhs)

private def checkPersPR_opt : Bool :=
  (List.range 3).all fun t0 =>
    let t := t0 + 1
    (List.range 11).all fun j =>
      if 3 * t ≤ j then
        (List.range (maxPersistentB j)).all fun b0 =>
          let b := b0 + 1
          if j - t ≤ 2 * b then persOptCheckOne b j t else true
      else true

private theorem checkPersPR_opt_eq_true : checkPersPR_opt = true := by decide +kernel

theorem pers_ba_pr_opt_le {b j t : ℕ}
    (ht1 : 1 ≤ t) (ht3 : t ≤ 3) (hj3 : 3 * t ≤ j) (hj10 : j ≤ 10)
    (hb1 : 1 ≤ b) (hbM : b ≤ maxPersistentB j) (hjt : j - t ≤ 2 * b) :
    let L := persNeedL b j t
    2 * Koala6978.Jet4.Subcase2bCore.B_A (g0Box b j t)
        (chShape ⟨b, j, t⟩) ⟨4024, 1744, 540⟩ +
      L * Koala6978.Jet4.Subcase2bCore.B_A (g0Box b j t)
        (chShape ⟨b, j, t⟩)
        (chShape ⟨b - 1, j - 3, t - 1⟩) ≤
      1920 * (2 * L) * capW8000 (linWeight 1 5 9 ⟨b, j, t⟩) * CAP_UNIT := by
  have h0 := checkPersPR_opt_eq_true
  unfold checkPersPR_opt at h0
  have h1 := List.all_eq_true.mp h0 (t - 1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel ht1] at h1
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (by omega))
  rw [ite_eq_left hj3] at h2
  have h3 := List.all_eq_true.mp h2 (b - 1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hb1, ite_eq_left hjt] at h3
  unfold persOptCheckOne at h3
  simp only [Koala6978.Jet4.Subcase2bCertBase.baFast_eq_B_A] at h3
  exact of_decide_eq_true h3

open scoped Classical in
/-- **Optimal `Q_PR(43)` Divisibility for `IsBadPers` (`R_row ^ (44 - persNeedL) ∣ Q_PR`):**
    Strengthens `bad_pers_pow7_dvd_pr43` from uniform `7` to `44 - persNeedL` (`21` for `t=1, j≥5`,
    `30..41` for `t=2, j≥8`) so `E_lead ≤ 0.0024e15` and `t = 2` `Γ_lead ≤ 0.0512e15`! -/
theorem bad_pers_pow_opt_dvd_pr43
    {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (T1 : Finset GenJets) (Γ₁ : GenJets → Finset K)
    (hT1_irred : ∀ F ∈ T1, Irreducible F)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    (Q₁ : Row 4) (hQ₁0 : Q₁ ≠ 0) (hQ₁box : InBox (shape Q₁) ⟨4024, 1744, 540⟩)
    (hQ₁_T1 : ∀ F ∈ T1, F ^ (44 - persNeedL (shape4 F).b (shape4 F).j (shape4 F).t) ∣ toGen Q₁)
    (hQ₁_T2 : ∀ (ZP : Ideal GeoJets) (hZP : ZP ∈ T2), @Koala6978.Jet4.Subcase2bCore.MemSymbolicPower 4 GenericField _
      (ZP.comap genToGeo) (by have := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) 43 (toGen Q₁))
    (R_row : Row 4) (hR_irr : Irreducible R_row) (hR_gen_irr : Irreducible (toGen R_row))
    (hR_pers : isPersPR714Shape2b (shape R_row).b (shape R_row).j (shape R_row).t = true)
    (hgt : capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT <
      ∑ i ∈ (T1.disjSum T2).filter (fun i => toGen R_row ∈ Sum.elim
        (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo) i),
        (Sum.elim Γ₁ Γ₂ i).card) :
    R_row ^ (44 - persNeedL (shape R_row).b (shape R_row).j (shape R_row).t) ∣ Q₁ := by
  classical
  let L := persNeedL (shape R_row).b (shape R_row).j (shape R_row).t
  have hL_le37 : L ≤ 37 := by
    dsimp only [L, persNeedL]; split_ifs <;> omega
  have hL_pos : 0 < L := by
    dsimp only [L, persNeedL]; split_ifs <;> omega
  let T := T1.disjSum T2
  let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
    Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
  let Γ_of : GenJets ⊕ Ideal GeoJets → Finset K := Sum.elim Γ₁ Γ₂
  have hp_parts : 1 ≤ (shape R_row).t ∧ (shape R_row).t ≤ 3 ∧
      3 * (shape R_row).t ≤ (shape R_row).j ∧ (shape R_row).j ≤ 10 ∧
      (shape R_row).b ≤ maxPersistentB (shape R_row).j := by
    unfold isPersPR714Shape2b at hR_pers
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hR_pers
    exact ⟨hR_pers.1.1.1.1, hR_pers.1.1.1.2, hR_pers.1.1.2, hR_pers.1.2, hR_pers.2⟩
  by_contra hnot_pow
  obtain ⟨m, H, hQeq, hndvd⟩ := Koala6978.Jet4.Subcase2bRoute.exists_pow_mul_not_dvd_row4 hR_irr hp_parts.1 hQ₁0
  have hm_lt : m < 44 - L := by
    by_contra hge
    exact hnot_pow ((pow_dvd_pow R_row (by omega : 44 - L ≤ m)).trans ⟨H, hQeq⟩)
  have hH0 : H ≠ 0 := fun h0 => hQ₁0 (by rw [hQeq, h0, mul_zero])
  have hRgen0 : toGen R_row ≠ 0 := hR_gen_irr.ne_zero
  have hHgen0 : toGen H ≠ 0 := fun h0 => hH0 (toGen_injective (h0.trans (map_zero _).symm))
  have hndvd_gen : ¬ (toGen R_row ∣ toGen H) := by
    rintro ⟨G, hG⟩
    obtain ⟨G_row, c, hc0, hG_row⟩ : ∃ (G_row : Row 4) (c : Polynomial Geom), c ≠ 0 ∧
        MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * G = toGen G_row := by
      let denOf (u : Fin 4 →₀ ℕ) : Polynomial Geom :=
        (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))).2.1
      have hden0 (u : Fin 4 →₀ ℕ) : denOf u ≠ 0 :=
        mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (IsLocalization.mk'_surjective
          (nonZeroDivisors (Polynomial Geom)) (G.coeff u))).2.2
      let c : Polynomial Geom := ∏ u ∈ G.support, denOf u
      have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden0 u
      have hnum (u : Fin 4 →₀ ℕ) (hu : u ∈ G.support) :
          ∃ a : Polynomial Geom, algebraMap (Polynomial Geom) GenericField a =
            algebraMap (Polynomial Geom) GenericField c * G.coeff u := by
        let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))
        have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))
        have hd_spec : algebraMap (Polynomial Geom) GenericField (denOf u) * G.coeff u =
            algebraMap (Polynomial Geom) GenericField pr.1 := by
          rw [← hpr]; exact IsLocalization.mk'_spec' GenericField pr.1 pr.2
        have hdiv : denOf u ∣ c := Finset.dvd_prod_of_mem denOf hu
        obtain ⟨q, hq⟩ := hdiv
        refine ⟨q * pr.1, ?_⟩
        rw [map_mul, hq, map_mul, mul_comm (algebraMap (Polynomial Geom) GenericField (denOf u)),
          mul_assoc, hd_spec]
      choose a ha using hnum
      let G_row : Row 4 := ∑ u ∈ G.support, MvPolynomial.monomial u (if h : u ∈ G.support then a u h else 0)
      refine ⟨G_row, c, hc0, ?_⟩
      apply MvPolynomial.ext; intro u
      rw [MvPolynomial.coeff_C_mul]
      change algebraMap (Polynomial Geom) GenericField c * G.coeff u =
        algebraMap (Polynomial Geom) GenericField (G_row.coeff u)
      by_cases hu : u ∈ G.support
      · have hGu : G_row.coeff u = a u hu := by
          dsimp only [G_row]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u]
          · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, dite_eq_left hu]
          · intro b _ hbu; rw [MvPolynomial.coeff_monomial, ite_eq_right hbu]
          · intro h; exact (h hu).elim
        rw [hGu, ha u hu]
      · have hGu : G_row.coeff u = 0 := by
          dsimp only [G_row]; rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun b hb => ?_
          rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (h : b = u) => hu (h ▸ hb))]
        rw [hGu, map_zero, MvPolynomial.notMem_support_iff.mp hu, mul_zero]
    have hmul_row : MvPolynomial.C c * H = R_row * G_row := by
      apply toGen_injective; rw [map_mul, map_mul, ← hG_row, hG]
      have hC : toGen (MvPolynomial.C c) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) := MvPolynomial.map_C _ _
      rw [hC]; ring
    have hRprime : Prime R_row := UniqueFactorizationMonoid.irreducible_iff_prime.mp hR_irr
    have hR_not_C : ¬ (R_row ∣ MvPolynomial.C c) := by
      intro ⟨D, hD⟩
      have hD0 : D ≠ 0 := fun h0 => hc0 (MvPolynomial.C_injective (Fin 4) (Polynomial Geom) (by rw [hD, h0, mul_zero, map_zero]))
      have hmul := shape4_mul_eq (k := GenericField) hRgen0
        (show toGen D ≠ 0 from fun h0 => hD0 (toGen_injective (h0.trans (map_zero _).symm)))
      have hshR : (shape4 (toGen R_row)).t = (shape R_row).t := by rw [shape4_toGen]
      have hshC : (shape4 (toGen (MvPolynomial.C c))).t = 0 := by
        rw [show toGen (MvPolynomial.C c) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) from MvPolynomial.map_C _ _]
        exact MvPolynomial.degreeOf_C _ _
      rw [hD, map_mul] at hshC; omega
    exact hndvd ((hRprime.dvd_or_dvd ⟨G_row, hmul_row⟩).resolve_left hR_not_C)
  have hrel_RH : IsRelPrime (toGen R_row) (toGen H) := hR_gen_irr.isRelPrime_iff_not_dvd.mpr hndvd_gen
  let T_R := T.filter fun i => toGen R_row ∈ P i
  have hno_T1 : ∀ F : GenJets, Sum.inl F ∉ T_R := by
    intro F hFT
    have hFT1 : F ∈ T1 := by
      rcases Finset.mem_disjSum.mp (Finset.mem_filter.mp hFT).1 with ⟨F', hF', hEq⟩ | ⟨_, _, hEq⟩
      · cases hEq; exact hF'
      · cases hEq
    have hF_dvd_R : F ∣ toGen R_row := Ideal.mem_span_singleton.mp (Finset.mem_filter.mp hFT).2
    have hR_dvd_F : toGen R_row ∣ F := (hT1_irred F hFT1).dvd_symm hR_gen_irr hF_dvd_R
    have hshF : shape4 F = shape R_row := by
      have hshR : shape4 (toGen R_row) = shape R_row := shape4_toGen R_row
      obtain ⟨u, hu⟩ := hR_dvd_F
      obtain ⟨v, hv⟩ := hF_dvd_R
      have hF0 : F ≠ 0 := (hT1_irred F hFT1).ne_zero
      have hu0 : u ≠ 0 := fun h0 => hF0 (by rw [hu, h0, mul_zero])
      have hv0 : v ≠ 0 := fun h0 => hRgen0 (by rw [hv, h0, mul_zero])
      have h1 := shape4_mul_eq (k := GenericField) hRgen0 hu0
      have h2 := shape4_mul_eq (k := GenericField) hF0 hv0
      rw [← hu] at h1; rw [← hv] at h2
      have hb : (shape4 F).b = (shape R_row).b := by rw [← hshR]; omega
      have hj : (shape4 F).j = (shape R_row).j := by rw [← hshR]; omega
      have ht : (shape4 F).t = (shape R_row).t := by rw [← hshR]; omega
      cases ha : shape4 F; cases hb' : shape R_row
      rw [ha, hb'] at hb hj ht; dsimp only at hb hj ht; subst hb hj ht; rfl
    have hRL : (toGen R_row) ^ (44 - L) ∣ toGen Q₁ := by
      have hq := hQ₁_T1 F hFT1
      rw [hshF] at hq
      exact (pow_dvd_pow_of_dvd hR_dvd_F (44 - L)).trans hq
    rw [hQeq, map_mul, map_pow] at hRL
    obtain ⟨U, hU⟩ := hRL
    have hR_dvd_H : toGen R_row ∣ toGen H := by
      refine ⟨(toGen R_row) ^ (44 - L - 1 - m) * U, mul_left_cancel₀ (pow_ne_zero m hRgen0) ?_⟩
      calc (toGen R_row) ^ m * toGen H = (toGen R_row) ^ (44 - L) * U := hU
        _ = (toGen R_row) ^ m * (toGen R_row * ((toGen R_row) ^ (44 - L - 1 - m) * U)) := by
            rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add, show m + 1 + (44 - L - 1 - m) = 44 - L by omega]
    exact hndvd_gen hR_dvd_H
  let S2 : Finset (Ideal GeoJets) := T2.filter fun ZP => toGen R_row ∈ ZP.comap genToGeo
  have hcard_eq : (∑ i ∈ T_R, (Γ_of i).card) = ∑ ZP ∈ S2, (Γ₂ ZP).card := by
    symm
    refine Finset.sum_nbij Sum.inr (fun ZP hZ => by
      have hf := Finset.mem_filter.mp hZ
      exact Finset.mem_filter.mpr ⟨Finset.mem_disjSum.mpr (Or.inr ⟨ZP, hf.1, rfl⟩), hf.2⟩)
      (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
    intro i hi
    rcases Finset.mem_disjSum.mp (Finset.mem_filter.mp hi).1 with ⟨F, _, rfl⟩ | ⟨ZP, hZP, rfl⟩
    · exact absurd hi (hno_T1 F)
    · exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP, (Finset.mem_filter.mp hi).2⟩, rfl⟩
  let S2_1 := S2.filter fun ZP => orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) = 1
  let S2_ge2 := S2.filter fun ZP => 2 ≤ orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row)
  have hS2_cov : S2 ⊆ S2_1 ∪ S2_ge2 := by
    intro ZP hZP
    have hZf := Finset.mem_filter.mp hZP
    haveI : (ZP.comap genToGeo).IsPrime := by have := (hgood ZP hZf.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
    have hpos : 1 ≤ orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) := by
      rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_pos_of_mem _ hZf.2 hRgen0
    by_cases h1 : orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hZP, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hZP, by omega⟩)
  have hshR : shape4 (toGen R_row) = shape R_row := shape4_toGen R_row
  have hR_b1 : 1 ≤ (shape R_row).b := by
    have := shape4_three_t_le_j (toGen R_row)
    have hjt := shape4_j_le_two_b_add_t (toGen R_row)
    rw [hshR] at this hjt; omega
  have hR_jt : (shape R_row).j - (shape R_row).t ≤ 2 * (shape R_row).b := by
    have := shape4_j_le_two_b_add_t (toGen R_row); rw [hshR] at this; omega
  let g0B : Shape := g0Box (shape R_row).b (shape R_row).j (shape R_row).t
  have hbox_g0 : InBox (shape4 (toGen R_row)) g0B := by
    rw [hshR]; unfold g0B g0Box InBox; exact ⟨le_max_left _ _, le_max_left _ _, le_rfl⟩
  have hg0_jb : g0B.j ≤ g0B.b := le_max_right _ _
  have hg0_t1 : 1 ≤ g0B.t := hp_parts.1
  have hg0_3t : 3 * g0B.t + 3 ≤ g0B.j := le_max_right _ _
  have hS2_1_le : 1920 * L * (∑ ZP ∈ S2_1, (Γ₂ ZP).card) ≤
      Koala6978.Jet4.Subcase2bCore.B_A g0B (chShape (shape R_row)) ⟨4024, 1744, 540⟩ := by
    have hbent := bent_mixed_weighted_77 hm S2_1 Γ₂
      (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hZ)))
      g0B (toGen R_row) hR_gen_irr (by rw [hshR]; exact hp_parts.1)
      (by rw [hshR]; exact hp_parts.2.1.trans_lt (by decide))
      (fun ZP hZ => (Finset.mem_filter.mp (Finset.filter_subset _ _ hZ)).2)
      hbox_g0 hg0_jb hg0_t1 hg0_3t (toGen R_row) (toGen H) hRgen0 hHgen0 hrel_RH
    have hH_box : InBox (chShape (shape4 (toGen H))) ⟨4024, 1744, 540⟩ := by
      have hHb : (shape4 (toGen H)).b ≤ (shape4 (toGen Q₁)).b := by
        by_cases hm0 : m = 0
        · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
        · have hmul := shape4_mul_eq (k := GenericField) (pow_ne_zero m hRgen0) hHgen0
          rw [hQeq, map_mul, map_pow]; omega
      have hHj : (shape4 (toGen H)).j ≤ (shape4 (toGen Q₁)).j := by
        by_cases hm0 : m = 0
        · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
        · have hmul := shape4_mul_eq (k := GenericField) (pow_ne_zero m hRgen0) hHgen0
          rw [hQeq, map_mul, map_pow]; omega
      have hHt : (shape4 (toGen H)).t ≤ (shape4 (toGen Q₁)).t := by
        by_cases hm0 : m = 0
        · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
        · have hmul := shape4_mul_eq (k := GenericField) (pow_ne_zero m hRgen0) hHgen0
          rw [hQeq, map_mul, map_pow]; omega
      rw [shape4_toGen Q₁] at hHb hHj hHt
      unfold chShape InBox
      exact ⟨max_le (hHb.trans hQ₁box.1) ((hHj.trans hQ₁box.2.1).trans (by decide)),
        hHj.trans hQ₁box.2.1, hHt.trans hQ₁box.2.2⟩
    have hchR_ok : (chShape (shape4 (toGen R_row))).j ≤
        (chShape (shape4 (toGen R_row))).b ∧
        3 * (chShape (shape4 (toGen R_row))).t ≤
        (chShape (shape4 (toGen R_row))).j := by
      unfold chShape; exact ⟨le_max_right _ _, by rw [hshR]; exact hp_parts.2.2.1⟩
    have hba_mono := Koala6978.Jet4.Subcase2bCore.B_A_mono_right hg0_jb hg0_t1 hg0_3t hchR_ok hH_box
    rw [hshR] at hba_mono
    have hsum_ge : L * (∑ ZP ∈ S2_1, (Γ₂ ZP).card) ≤
        ∑ ZP ∈ S2_1, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
          orderAtPrimeGen0 (ZP.comap genToGeo) (toGen H) * (Γ₂ ZP).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ZP hZP => ?_
      have hZ1 := Finset.mem_filter.mp hZP
      have hZ2 := Finset.mem_filter.mp hZ1.1
      haveI : (ZP.comap genToGeo).IsPrime := by have := (hgood ZP hZ2.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
      have hht2 : (ZP.comap genToGeo).height = 2 :=
        (height_comap_genToGeo_eq (hgood ZP hZ2.1).hZ_prime).trans (hgood ZP hZ2.1).hZ_ht
      have h43 : 43 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen Q₁) :=
        orderAtPrimeGen_ge_of_mem_symPow _ 43 (toGen Q₁)
          (fun h0 => hQ₁0 (toGen_injective (h0.trans (map_zero _).symm))) (hQ₁_T2 ZP hZ2.1)
      have hmul_pow : ∀ k : ℕ, orderAtPrimeGen (ZP.comap genToGeo) ((toGen R_row) ^ k) =
          k * orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) := by
        intro k; induction k with
        | zero => simp [orderAtPrimeGen_zero_of_not_mem _ (Ideal.IsPrime.one_notMem _)]
        | succ k ih => rw [pow_succ, orderAtPrimeGen_mul _ hht2 (pow_ne_zero k hRgen0) hRgen0, ih, Nat.succ_mul]
      have hvQ : orderAtPrimeGen (ZP.comap genToGeo) (toGen Q₁) =
          m * orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) + orderAtPrimeGen (ZP.comap genToGeo) (toGen H) := by
        rw [hQeq, map_mul, map_pow, orderAtPrimeGen_mul _ hht2 (pow_ne_zero m hRgen0) hHgen0, hmul_pow]
      have hvR1 : orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) = 1 := by
        have := hZ1.2; rwa [orderAtPrimeGen0_of_isPrime] at this
      rw [hvR1, mul_one] at hvQ
      have hvH : L ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen H) := by omega
      rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime, hvR1, one_mul]
      exact Nat.mul_le_mul_right _ hvH
    calc 1920 * L * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)
        = 1920 * (L * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)) := by ring
      _ ≤ 1920 * _ := Nat.mul_le_mul_left 1920 hsum_ge
      _ ≤ _ := hbent.trans (by rw [hshR]; exact hba_mono)
  have hpd_shape : InBox (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)))
      ⟨(shape R_row).b - 1, (shape R_row).j - 3, (shape R_row).t - 1⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · change (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).totalDegree ≤ (shape R_row).b - 1
      apply Finset.sup_le; intro m hm
      have hm' : m + Finsupp.single (3 : Fin 4) 1 ∈ (toGen R_row).support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        rw [MvPolynomial.coeff_pderiv] at hm; exact left_ne_zero_of_mul hm
      have hle : (m + Finsupp.single (3 : Fin 4) 1).sum (fun _ a => a) ≤ (shape4 (toGen R_row)).b :=
        MvPolynomial.le_totalDegree hm'
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, hshR] at hle; omega
    · change (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).support.sup (fun s : JetExp => s.weight oldWeight) ≤
          (shape R_row).j - 3
      apply Finset.sup_le; intro m hm
      have hm' : m + Finsupp.single (3 : Fin 4) 1 ∈ (toGen R_row).support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        rw [MvPolynomial.coeff_pderiv] at hm; exact left_ne_zero_of_mul hm
      have hle : (m + Finsupp.single (3 : Fin 4) 1).weight oldWeight ≤ (shape4 (toGen R_row)).j :=
        Finset.le_sup (f := fun s : JetExp => s.weight oldWeight) hm'
      have hw : (m + Finsupp.single (3 : Fin 4) 1).weight oldWeight = m.weight oldWeight + 3 := by
        rw [map_add]; congr 1
        rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_mul _)]; rfl
      rw [hw, hshR] at hle; omega
    · change (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).degreeOf 3 ≤ (shape R_row).t - 1
      rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro (m : JetExp) hm
      have hm' : m + Finsupp.single (3 : Fin 4) 1 ∈ (toGen R_row).support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        rw [MvPolynomial.coeff_pderiv] at hm; exact left_ne_zero_of_mul hm
      have hle : ((m + Finsupp.single (3 : Fin 4) 1 : JetExp) (3 : Fin 4)) ≤ (shape4 (toGen R_row)).t := by
        change _ ≤ (toGen R_row).degreeOf 3
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : JetExp => s 3) hm'
      rw [Finsupp.add_apply, Finsupp.single_eq_same, hshR] at hle; omega
  have hpd_ne : MvPolynomial.pderiv (3 : Fin 4) (toGen R_row) ≠ 0 := by
    have ht_pos : 0 < (toGen R_row).degreeOf 3 := by
      have : (toGen R_row).degreeOf 3 = (shape R_row).t := by rw [← hshR]; rfl
      omega
    have ht_lt : (toGen R_row).degreeOf 3 < K1.p := by
      have : (toGen R_row).degreeOf 3 = (shape R_row).t := by rw [← hshR]; rfl
      have : 3 < K1.p := by decide
      omega
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_sup (toGen R_row).support
      (MvPolynomial.support_nonempty.mpr hRgen0) (fun s : Fin 4 →₀ ℕ => s 3)
    rw [← MvPolynomial.degreeOf_eq_sup] at hm₀_eq
    let m₁ : Fin 4 →₀ ℕ := m₀ - Finsupp.single 3 1
    have hm₁_add : m₁ + Finsupp.single 3 1 = m₀ := by
      ext i; simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hi : i = 3
      · subst hi; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne hi]
    intro h0
    have hc : (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).coeff m₁ = 0 := by rw [h0]; rfl
    rw [MvPolynomial.coeff_pderiv, hm₁_add] at hc
    have hm1_val : m₁ 3 + 1 = m₀ 3 := by
      have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hm₁_add
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using this
    rw [show ((m₁ 3 : ℕ) : GenericField) + 1 = ((m₀ 3 : ℕ) : GenericField) by rw [← Nat.cast_add_one, hm1_val]] at hc
    have hcast_ne : ((m₀ 3 : ℕ) : GenericField) ≠ 0 := by
      intro hz
      have hgeom : ((m₀ 3 : ℕ) : Geom) = 0 :=
        ((IsFractionRing.injective (Polynomial Geom) GenericField).comp Polynomial.C_injective)
          (by simp only [Function.comp_apply, map_natCast, map_zero]; exact hz)
      have hle := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff Geom K1.p (m₀ 3)).mp hgeom)
      omega
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₀) hcast_ne hc
  have hrel_sep : IsRelPrime (toGen R_row) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) := by
    refine hR_gen_irr.isRelPrime_iff_not_dvd.mpr fun ⟨Q, hQ⟩ => ?_
    have hQ0 : Q ≠ 0 := fun h0 => hpd_ne (by rw [hQ, h0, mul_zero])
    have hmul := shape4_mul_eq (k := GenericField) hRgen0 hQ0
    have hpd_t : (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))).t ≤ (shape R_row).t - 1 := hpd_shape.2.2
    rw [hQ, hmul.2.2, hshR] at hpd_t; omega
  have hS2_ge2_le : 1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) ≤
      Koala6978.Jet4.Subcase2bCore.B_A g0B (chShape (shape R_row))
        (chShape ⟨(shape R_row).b - 1, (shape R_row).j - 3, (shape R_row).t - 1⟩) := by
    have hbent := bent_mixed_weighted_77 hm S2_ge2 Γ₂
      (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hZ)))
      g0B (toGen R_row) hR_gen_irr (by rw [hshR]; exact hp_parts.1)
      (by rw [hshR]; exact hp_parts.2.1.trans_lt (by decide))
      (fun ZP hZ => (Finset.mem_filter.mp (Finset.filter_subset _ _ hZ)).2)
      hbox_g0 hg0_jb hg0_t1 hg0_3t (toGen R_row) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))
      hRgen0 hpd_ne hrel_sep
    have hpd_box : InBox (chShape (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))))
        (chShape ⟨(shape R_row).b - 1, (shape R_row).j - 3, (shape R_row).t - 1⟩) := by
      unfold chShape InBox
      exact ⟨max_le (hpd_shape.1.trans (le_max_left _ _)) (hpd_shape.2.1.trans (le_max_right _ _)),
        hpd_shape.2.1, hpd_shape.2.2⟩
    have hchR_ok : (chShape (shape4 (toGen R_row))).j ≤
        (chShape (shape4 (toGen R_row))).b ∧
        3 * (chShape (shape4 (toGen R_row))).t ≤
        (chShape (shape4 (toGen R_row))).j := by
      unfold chShape; exact ⟨le_max_right _ _, by rw [hshR]; exact hp_parts.2.2.1⟩
    have hba_mono := Koala6978.Jet4.Subcase2bCore.B_A_mono_right hg0_jb hg0_t1 hg0_3t hchR_ok hpd_box
    rw [hshR] at hba_mono
    have hsum_ge : 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) ≤
        ∑ ZP ∈ S2_ge2, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
          orderAtPrimeGen0 (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) * (Γ₂ ZP).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ZP hZP => ?_
      have hZ1 := Finset.mem_filter.mp hZP
      have hZ2 := Finset.mem_filter.mp hZ1.1
      haveI : (ZP.comap genToGeo).IsPrime := by have := (hgood ZP hZ2.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
      have hv2 : 2 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) := by
        have := hZ1.2; rwa [orderAtPrimeGen0_of_isPrime] at this
      have hvpd := orderAtPrimeGen_pderiv_ge (ZP.comap genToGeo) 3 hRgen0 hpd_ne
      rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
      have hm2 : 2 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) *
          orderAtPrimeGen (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) := by
        calc 2 = 2 * 1 := (mul_one 2).symm
          _ ≤ _ := Nat.mul_le_mul hv2 (by omega)
      exact Nat.mul_le_mul_right _ hm2
    calc 1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)
        = 1920 * (2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)) := by ring
      _ ≤ 1920 * _ := Nat.mul_le_mul_left 1920 hsum_ge
      _ ≤ _ := hbent.trans (by rw [hshR]; exact hba_mono)
  have hsplit : (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤ (∑ ZP ∈ S2_1, (Γ₂ ZP).card) + ∑ ZP ∈ S2_ge2, (Γ₂ ZP).card := by
    calc ∑ ZP ∈ S2, (Γ₂ ZP).card ≤ ∑ ZP ∈ S2_1 ∪ S2_ge2, (Γ₂ ZP).card := Finset.sum_le_sum_of_subset hS2_cov
      _ ≤ (∑ ZP ∈ S2_1, (Γ₂ ZP).card) + ∑ ZP ∈ S2_ge2, (Γ₂ ZP).card := by
          have := Finset.sum_union_inter (s₁ := S2_1) (s₂ := S2_ge2) (f := fun ZP => (Γ₂ ZP).card)
          omega
  have hcomb : 1920 * (2 * L) * (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤
      1920 * (2 * L) * capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT := by
    have hba := pers_ba_pr_opt_le hp_parts.1 hp_parts.2.1 hp_parts.2.2.1 hp_parts.2.2.2.1
      hR_b1 hp_parts.2.2.2.2 hR_jt
    have h1 : 2 * (1920 * L * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)) +
        L * (1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)) =
        1920 * (2 * L) * ((∑ ZP ∈ S2_1, (Γ₂ ZP).card) + ∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) := by ring
    have h2 := Nat.add_le_add (Nat.mul_le_mul_left 2 hS2_1_le) (Nat.mul_le_mul_left L hS2_ge2_le)
    rw [h1] at h2
    exact ((Nat.mul_le_mul_left (1920 * (2 * L)) hsplit).trans h2).trans hba
  have hcomb' : (1920 * (2 * L)) * (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤
      (1920 * (2 * L)) * (capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT) := by
    calc (1920 * (2 * L)) * (∑ ZP ∈ S2, (Γ₂ ZP).card)
        ≤ 1920 * (2 * L) * capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT := hcomb
      _ = (1920 * (2 * L)) * (capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT) := by ring
  have hfin : (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤ capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT :=
    Nat.le_of_mul_le_mul_left hcomb' (by omega)
  have hgt' : capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT < ∑ ZP ∈ S2, (Γ₂ ZP).card := by
    rw [← hcard_eq]; exact hgt
  omega

end BasisLayers77

/-! ## Section 3B: Unconditional Leading-Coefficient Strip (`gamma_lead_bound_77`, `≤ 0.087e15`) -/

section GammaLead77

open K1_13 (Geom Row Shape shape InBox extend embed atJet indexDegree topLead OnFactor TrueWeightLE)
open P3 (I K node)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant intersectionIdeal
  divisorIdeal markIdeal cycleLength)
open K1_13_7_2 (liftLower lowerFlow eval_liftLower eval_lowerFlow)
open K1_13_7_2_1 (liftLower_ne_zero degreeOf_liftLower)
open Koala6978.Jet4.Subcase2bCertBase (g0Box chShape)
open Koala6978.Jet4.Case2C (maxPersistentB liftLower_box_78)
open scoped BigOperators Polynomial

/-- Leading coefficient in `y_3` of a `Row 4` polynomial, as a `Row 3` polynomial. -/
def leadRow3 (R : Row 4) : Row 3 := (K1_13_5_1.view (r := 3) R).leadingCoeff

theorem leadRow3_ne_zero {R : Row 4} (hR : R ≠ 0) : leadRow3 R ≠ 0 := by
  unfold leadRow3
  exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => hR (K1_13_5_1.view.injective (h.trans (map_zero _).symm)))

private theorem eval_view_eq_eval2 (R : Row 4) (S : Polynomial Geom) :
    MvPolynomial.eval₂ Polynomial.C
      (fun i : Fin 4 => if i = 3 then Polynomial.X else Polynomial.C (K1_13.jet S i)) R =
      (K1_13_5_1.view (r := 3) R).map (MvPolynomial.eval (K1_13.jet S)) := by
  induction R using MvPolynomial.induction_on with
  | C c =>
    have hv : K1_13_5_1.view (r := 3) (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
      simp [K1_13_5_1.view, MvPolynomial.optionEquivLeft_C]
    rw [MvPolynomial.eval₂_C, hv, Polynomial.map_C, MvPolynomial.eval_C]
  | add p q ihp ihq =>
    rw [MvPolynomial.eval₂_add, map_add, Polynomial.map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [MvPolynomial.eval₂_mul, map_mul, Polynomial.map_mul, ih]
    congr 1
    rw [MvPolynomial.eval₂_X]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h3 : (Fin.last 3 : Fin 4) = 3 := rfl
      rw [if_pos h3]
      have hv : K1_13_5_1.view (r := 3) (MvPolynomial.X (Fin.last 3) : Row 4) = Polynomial.X := by
        unfold K1_13_5_1.view
        change MvPolynomial.optionEquivLeft (Polynomial Geom) (Fin 3)
          (MvPolynomial.rename finSuccEquivLast (MvPolynomial.X (Fin.last 3))) = Polynomial.X
        rw [MvPolynomial.rename_X, finSuccEquivLast_last, MvPolynomial.optionEquivLeft_X_none]
      rw [hv, Polynomial.map_X]
    · have hne : j.castSucc ≠ (3 : Fin 4) := by
        intro h; have := congrArg Fin.val h; exact absurd this (Nat.ne_of_lt j.isLt)
      rw [if_neg hne]
      have hv : K1_13_5_1.view (r := 3) (MvPolynomial.X j.castSucc : Row 4) = Polynomial.C (MvPolynomial.X j) := by
        simp [K1_13_5_1.view, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some]
      rw [hv, Polynomial.map_C, MvPolynomial.eval_X]
      rfl

theorem atJet_leadRow3_eq_topLead (R : Row 4) (S : Polynomial Geom) :
    atJet (leadRow3 R) S = topLead R S := by
  unfold leadRow3 topLead atJet
  rw [eval_view_eq_eval2, Polynomial.coeff_map, Polynomial.leadingCoeff, K1_13_5_1.view_degree]
  rfl

theorem leadRow3_totalDegree_le (R : Row 4) :
    (leadRow3 R).totalDegree + (shape R).t ≤ (shape R).b := by
  have hw := K1_13_5_1.view_coeff_weight (r := 3) (fun _ : Fin 4 => (1 : ℕ)) R
    (K1_13_5_1.view (r := 3) R).natDegree le_rfl
  rw [show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl, show (fun _ : Fin 4 => (1 : ℕ)) = 1 from rfl,
    MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, one_mul] at hw
  have hdeg : (K1_13_5_1.view (r := 3) R).natDegree = (shape R).t := K1_13_5_1.view_degree R
  change (leadRow3 R).totalDegree + (K1_13_5_1.view (r := 3) R).natDegree ≤ (shape R).b at hw
  rwa [hdeg] at hw

theorem leadRow3_indexDegree_le (R : Row 4) :
    indexDegree (leadRow3 R) + 3 * (shape R).t ≤ (shape R).j := by
  have hw := K1_13_5_1.view_coeff_weight (r := 3) (fun i : Fin 4 => i.val) R
    (K1_13_5_1.view (r := 3) R).natDegree le_rfl
  have hdeg : (K1_13_5_1.view (r := 3) R).natDegree = (shape R).t := K1_13_5_1.view_degree R
  have h1 : ((K1_13_5_1.view (r := 3) R).coeff (K1_13_5_1.view (r := 3) R).natDegree).weightedTotalDegree
      (fun i : Fin 3 => (i.castSucc : Fin 4).val) = indexDegree (leadRow3 R) := by
    rw [K1_13_1.indexDegree_eq]; rfl
  have h2 : R.weightedTotalDegree (fun i : Fin 4 => i.val) = (shape R).j :=
    (K1_13_1.indexDegree_eq R).symm
  rw [h1, h2] at hw
  change indexDegree (leadRow3 R) + 3 * (K1_13_5_1.view (r := 3) R).natDegree ≤ (shape R).j at hw
  rwa [hdeg] at hw

theorem topLead_eq_zero_of_associated {R₁ R₂ : Row 4} (h : Associated R₁ R₂) (S : Polynomial Geom) :
    topLead R₁ S = 0 ↔ topLead R₂ S = 0 := by
  obtain ⟨u, rfl⟩ := h
  have hu_td : (u : Row 4).totalDegree = 0 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero
    have h1 : (u : Row 4) * (u⁻¹ : (Row 4)ˣ) = 1 := Units.mul_inv u
    rw [h1, MvPolynomial.totalDegree_one] at hmul; omega
  have hu_C : (u : Row 4) = MvPolynomial.C ((u : Row 4).coeff 0) := by
    apply MvPolynomial.ext; intro m
    by_cases hm0 : m = 0
    · subst hm0; simp [MvPolynomial.coeff_C]
    · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
      by_contra hne
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      have hpos : 0 < m.sum (fun _ v => v) := by
        obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
          (Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi))
      omega
  have hc_unit : IsUnit ((u : Row 4).coeff 0) := by
    have hu_inv : (u : Row 4) * (u⁻¹ : (Row 4)ˣ) = 1 := Units.mul_inv u
    have hinv_td : ((u⁻¹ : (Row 4)ˣ) : Row 4).totalDegree = 0 := by
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero
      rw [hu_inv, MvPolynomial.totalDegree_one] at hmul; omega
    have hinv_C : ((u⁻¹ : (Row 4)ˣ) : Row 4) = MvPolynomial.C (((u⁻¹ : (Row 4)ˣ) : Row 4).coeff 0) := by
      apply MvPolynomial.ext; intro m
      by_cases hm0 : m = 0
      · subst hm0; simp [MvPolynomial.coeff_C]
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
        by_contra hne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        have hpos : 0 < m.sum (fun _ v => v) := by
          obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
          exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
            (Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi))
        omega
    rw [hu_C, hinv_C, ← MvPolynomial.C_mul] at hu_inv
    have hc1 : (u : Row 4).coeff 0 * ((u⁻¹ : (Row 4)ˣ) : Row 4).coeff 0 = 1 :=
      MvPolynomial.C_injective (Fin 4) (Polynomial Geom) (hu_inv.trans (map_one _).symm)
    exact isUnit_iff_exists_inv.mpr ⟨_, hc1⟩
  have hc_ne : (u : Row 4).coeff 0 ≠ 0 := hc_unit.ne_zero
  have hsh : (shape (R₁ * (u : Row 4))).t = (shape R₁).t := by
    by_cases hR1 : R₁ = 0
    · simp [hR1]
    · have hmul := MvPolynomial.degreeOf_mul_eq (n := 3) hR1 u.ne_zero
      have hu3 : (u : Row 4).degreeOf 3 = 0 := by
        have := (u : Row 4).degreeOf_le_totalDegree 3; omega
      change (R₁ * (u : Row 4)).degreeOf 3 = R₁.degreeOf 3; omega
  have htl : topLead (R₁ * (u : Row 4)) S = topLead R₁ S * ((u : Row 4).coeff 0) := by
    have hu_eval : MvPolynomial.eval₂ Polynomial.C
        (fun i : Fin 4 => if i = 3 then Polynomial.X else Polynomial.C (K1_13.jet S i)) (u : Row 4) =
        Polynomial.C ((u : Row 4).coeff 0) := by
      conv_lhs => rw [hu_C]
      exact MvPolynomial.eval₂_C _ _ _
    unfold topLead
    rw [hsh, MvPolynomial.eval₂_mul, hu_eval, Polynomial.coeff_mul_C]
  rw [htl, mul_eq_zero]
  exact ⟨fun h => Or.inl h, fun h => h.resolve_right hc_ne⟩

private theorem coeff_optionEquivLeft_eq {r : ℕ} (P : MvPolynomial (Option (Fin r)) (Polynomial Geom))
    (k : ℕ) (e : Fin r →₀ ℕ) :
    ((MvPolynomial.optionEquivLeft (Polynomial Geom) (Fin r) P).coeff k).coeff e =
      P.coeff (Finsupp.optionElim k e) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.optionEquivLeft_monomial, Polynomial.coeff_monomial]
    by_cases hk : m none = k
    · rw [hk, Finsupp.single_eq_same, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.some m = e ↔ m = Finsupp.optionElim k e := by
        constructor
        · intro h; ext o; cases o with
          | none => simp [Finsupp.optionElim, hk]
          | some i => simpa [Finsupp.optionElim] using congrArg (fun f : Fin r →₀ ℕ => f i) h
        · intro h; ext i; simpa [Finsupp.optionElim] using congrArg (fun f : Option (Fin r) →₀ ℕ => f (some i)) h
      by_cases he : Finsupp.some m = e
      · rw [ite_eq_left he, ite_eq_left (hiff.mp he)]
      · rw [ite_eq_right he, ite_eq_right (fun h => he (hiff.mpr h))]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hk), MvPolynomial.coeff_monomial]
      have hne : m ≠ Finsupp.optionElim k e := fun h => hk (by
        have := congrArg (fun f : Option (Fin r) →₀ ℕ => f none) h; simpa [Finsupp.optionElim] using this)
      rw [ite_eq_right hne]; rfl
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add]
    change ((MvPolynomial.optionEquivLeft (Polynomial Geom) (Fin r) p).coeff k).coeff e +
        ((MvPolynomial.optionEquivLeft (Polynomial Geom) (Fin r) q).coeff k).coeff e =
      p.coeff (Finsupp.optionElim k e) + q.coeff (Finsupp.optionElim k e)
    rw [ihp, ihq]

private theorem natDegree_coeff_view_le {r : ℕ} {R : Row (r + 1)} {D_x : ℕ}
    (hdeg : ∀ e ∈ R.support, (R.coeff e).natDegree ≤ D_x) (k : ℕ) :
    ∀ e ∈ ((K1_13_5_1.view (r := r) R).coeff k).support,
      (((K1_13_5_1.view (r := r) R).coeff k).coeff e).natDegree ≤ D_x := by
  intro e he
  have hs := (MvPolynomial.mem_support_coeff_optionEquivLeft _).mp he
  have hcoeff : ((K1_13_5_1.view (r := r) R).coeff k).coeff e =
      (MvPolynomial.rename finSuccEquivLast R).coeff (Finsupp.optionElim k e) :=
    coeff_optionEquivLeft_eq (MvPolynomial.rename finSuccEquivLast R) k e
  rw [hcoeff]
  have hr_supp : Finsupp.optionElim k e ∈ (MvPolynomial.rename finSuccEquivLast R).support := hs
  rw [MvPolynomial.support_rename_of_injective finSuccEquivLast.injective, Finset.mem_image] at hr_supp
  obtain ⟨m, hm, hm_eq⟩ := hr_supp
  rw [← hm_eq, MvPolynomial.coeff_rename_mapDomain _ finSuccEquivLast.injective]
  exact hdeg m hm

private theorem natDegree_coeff_dvd_row3 {q P : Row 3} {D_x : ℕ}
    (hP0 : P ≠ 0) (hdvd : q ∣ P)
    (hPdeg : ∀ e ∈ P.support, (P.coeff e).natDegree ≤ D_x) :
    ∀ e ∈ q.support, (q.coeff e).natDegree ≤ D_x := by
  have hdvd4 : liftLower q ∣ liftLower P := by
    obtain ⟨u, rfl⟩ := hdvd; exact ⟨liftLower u, by simp [liftLower]⟩
  have hP40 : liftLower P ≠ 0 := liftLower_ne_zero hP0
  have hP4deg : ∀ e ∈ (liftLower P).support, ((liftLower P).coeff e).natDegree ≤ D_x := by
    intro e he
    rw [liftLower, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3), Finset.mem_image] at he
    obtain ⟨m, hm, rfl⟩ := he
    rw [liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)]
    exact hPdeg m hm
  have hq4 := Koala6978.Jet4.Subcase2bRoute.natDegree_le_of_dvd_row4 hP40 hdvd4 hP4deg
  intro e he
  have he4 : Finsupp.mapDomain Fin.castSucc e ∈ (liftLower q).support := by
    rw [liftLower, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3)]
    exact Finset.mem_image_of_mem _ he
  have h := hq4 _ he4
  rwa [liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)] at h

private theorem natDegree_coeff_lowerFlow_le {q : Row 3} {D_x : ℕ}
    (hq : ∀ e ∈ q.support, (q.coeff e).natDegree ≤ D_x) :
    ∀ e ∈ (lowerFlow q).support, ((lowerFlow q).coeff e).natDegree ≤ D_x := by
  have hl_deg : ∀ e : JetExp, ((liftLower q).coeff e).natDegree ≤ D_x := by
    intro e
    by_cases he : e ∈ (liftLower q).support
    · rw [liftLower, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3), Finset.mem_image] at he
      obtain ⟨m, hm, rfl⟩ := he
      rw [liftLower, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3)]
      exact hq m hm
    · rw [MvPolynomial.notMem_support_iff.mp he]; simp
  have hderiv_deg (p : Polynomial Geom) : p.derivative.natDegree ≤ p.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hcd_deg (e : JetExp) : ((K1_13_6.coefficientDerivative (liftLower q)).coeff e).natDegree ≤ D_x := by
    unfold K1_13_6.coefficientDerivative
    rw [MvPolynomial.coeff_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m _ => ?_)
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · exact (hderiv_deg _).trans (hl_deg m)
    · simp
  have hX_mul (p : Row 4) (j : Fin 4) (e : JetExp) :
      ((MvPolynomial.X j * p).coeff e).natDegree ≤ (p.coeff (e - Finsupp.single j 1)).natDegree := by
    rw [MvPolynomial.coeff_mul]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab hab => ?_)
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.coeff_X']
    split_ifs with h1
    · have hab' : Finsupp.single j 1 + ab.2 = e := by simpa [h1] using Finset.mem_antidiagonal.mp hab
      rw [one_mul, ← hab', add_tsub_cancel_left]
    · simp
  have hterm_deg (i : Fin 3) (e : JetExp) :
      ((MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.castSucc (liftLower q)).coeff e).natDegree ≤ D_x := by
    rw [mul_assoc, MvPolynomial.coeff_C_mul]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((hX_mul _ _ _).trans ?_)
    rw [MvPolynomial.coeff_pderiv]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, Polynomial.natDegree_natCast, add_zero]
    exact hl_deg _
  intro e _
  unfold lowerFlow K1_13_6.partialFlow
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (hcd_deg e) ?_)
  exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => hterm_deg i e)

/-- Weight bound on `Polynomial.resultant` over `Row r` (cloned from `K1_13_5_1.resultant_weight`). -/
private theorem resultant_weight_row {r : ℕ} (w : Fin r → ℕ) (a : ℕ)
    (P Q : Polynomial (Row r)) (m n B D : ℕ)
    (hP : ∀ i ≤ m, (P.coeff i).weightedTotalDegree w + a * i ≤ B)
    (hQ : ∀ i ≤ n, (Q.coeff i).weightedTotalDegree w + a * i ≤ D) :
    (P.resultant Q m n).weightedTotalDegree w + a * (m * n) ≤ n * B + m * D := by
  classical
  let M := Polynomial.sylvester P Q m n
  let W : Fin (m + n) → ℕ :=
    Fin.addCases (fun j : Fin m => D + a * j.val) (fun j : Fin n => B + a * j.val)
  have hentry (σ : Equiv.Perm (Fin (m + n))) (i : Fin (m + n)) (hne : M (σ i) i ≠ 0) :
      (M (σ i) i).weightedTotalDegree w + a * (σ i).val ≤ W i := by
    cases i using Fin.addCases with
    | left j =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      split_ifs at hne ⊢ with h
      · have hj : j.val ≤ (σ (j.castAdd n)).val := h.1
        have hh := hQ ((σ (j.castAdd n)).val - j.val) (by have := h.2; omega)
        simp only [W, Fin.addCases_left]
        have hid : a * ((σ (j.castAdd n)).val - j.val) + a * j.val = a * (σ (j.castAdd n)).val := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hj]
        omega
      · exact absurd rfl hne
    | right j =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      split_ifs at hne ⊢ with h
      · have hj : j.val ≤ (σ (j.natAdd m)).val := h.1
        have hh := hP ((σ (j.natAdd m)).val - j.val) (by have := h.2; omega)
        simp only [W, Fin.addCases_right]
        have hid : a * ((σ (j.natAdd m)).val - j.val) + a * j.val = a * (σ (j.natAdd m)).val := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hj]
        omega
      · exact absurd rfl hne
  let S := (∑ j : Fin m, a * j.val) + ∑ j : Fin n, a * j.val
  have hW : ∑ i, W i = m * D + n * B + S := by
    simp only [W, S, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hsum : ∑ i : Fin (m + n), a * i.val = a * (m * n) + S := by
    simp only [S, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, Nat.mul_add,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hbase : a * (m * n) ≤ n * B := by
    rw [show a * (m * n) = n * (a * m) by ring]
    exact Nat.mul_le_mul_left n ((Nat.le_add_left _ _).trans (hP m le_rfl))
  have hterm (σ : Equiv.Perm (Fin (m + n))) :
      (∏ i, M (σ i) i).weightedTotalDegree w ≤ n * B + m * D - a * (m * n) := by
    by_cases hz : ∃ i, M (σ i) i = 0
    · obtain ⟨i, hi⟩ := hz
      have hp : (∏ j, M (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hp, MvPolynomial.weightedTotalDegree_zero]; exact Nat.zero_le _
    · simp only [not_exists] at hz
      rw [MvPolynomial.weightedTotalDegree_prod _ _ _ (fun i _ => hz i)]
      have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hentry σ i (hz i))
      rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => a * i.val), hW, hsum] at h
      omega
  have hdet : M.det.weightedTotalDegree w ≤ n * B + m * D - a * (m * n) := by
    rw [Matrix.det_apply]
    refine AddMonoidAlgebra.supDegree_sum_le.trans (Finset.sup_le fun σ _ => ?_)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul]; exact hterm σ
    · have hsign : Equiv.Perm.sign σ • (∏ i, M (σ i) i) = -(∏ i, M (σ i) i) := by simp [hs]
      rw [hsign, AddMonoidAlgebra.supDegree_neg]; exact hterm σ
  change M.det.weightedTotalDegree w + a * (m * n) ≤ _; omega

/-- Resultant in `y_2` of two `Row 3` polynomials, as a `Row 2` polynomial. -/
def resRow3 (q₀ r₀ : Row 3) : Row 2 :=
  let P := K1_13_5_1.view (r := 2) q₀
  let Q := K1_13_5_1.view (r := 2) r₀
  P.resultant Q P.natDegree Q.natDegree

theorem resRow3_ne_zero {q₀ r₀ : Row 3} (hq : Irreducible q₀) (hpos : 0 < q₀.degreeOf 2)
    (hr0 : r₀ ≠ 0) (hndvd : ¬ q₀ ∣ r₀) : resRow3 q₀ r₀ ≠ 0 := by
  classical
  let P := K1_13_5_1.view (r := 2) q₀
  let Q := K1_13_5_1.view (r := 2) r₀
  have hP_irr : Irreducible P := (MulEquiv.irreducible_iff (K1_13_5_1.view (r := 2)).toMulEquiv).mpr hq
  have hP_pos : 0 < P.natDegree := by rw [K1_13_5_1.view_degree]; exact hpos
  have hQ0 : Q ≠ 0 := fun h => hr0 (K1_13_5_1.view.injective (h.trans (map_zero _).symm))
  have hndvdPQ : ¬ P ∣ Q := fun ⟨U, hU⟩ => by
    apply hndvd
    refine ⟨K1_13_5_1.view.symm U, K1_13_5_1.view.injective ?_⟩
    rw [map_mul, AlgEquiv.apply_symm_apply]; exact hU
  let K2 := FractionRing (Row 2)
  let ψ : Row 2 →+* K2 := algebraMap (Row 2) K2
  have hψ : Function.Injective ψ := IsFractionRing.injective (Row 2) K2
  have hP_prim : P.IsPrimitive := hP_irr.isPrimitive (by omega)
  have hPK_irr : Irreducible (P.map ψ) :=
    hP_prim.irreducible_iff_irreducible_map_fraction_map.mp hP_irr
  have hndvdK : ¬ P.map ψ ∣ Q.map ψ := by
    rintro ⟨H, hH⟩
    -- Clear finite denominators of `H : Polynomial K2`!
    let denOf (i : ℕ) : Row 2 :=
      (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Row 2)) (H.coeff i))).2.1
    have hden0 (i : ℕ) : denOf i ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (IsLocalization.mk'_surjective
        (nonZeroDivisors (Row 2)) (H.coeff i))).2.2
    let d : Row 2 := ∏ i ∈ H.support, denOf i
    have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden0 i
    have hnum (i : ℕ) (hi : i ∈ H.support) : ∃ a : Row 2, ψ a = ψ d * H.coeff i := by
      let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Row 2)) (H.coeff i))
      have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Row 2)) (H.coeff i))
      have hd_spec : ψ (denOf i) * H.coeff i = ψ pr.1 := by
        rw [← hpr]; exact IsLocalization.mk'_spec' K2 pr.1 pr.2
      have hdiv : denOf i ∣ d := Finset.dvd_prod_of_mem denOf hi
      obtain ⟨q, hq'⟩ := hdiv
      refine ⟨q * pr.1, ?_⟩
      rw [map_mul, hq', map_mul, mul_comm (ψ (denOf i)), mul_assoc, hd_spec]
    choose a ha using hnum
    let H0 : Polynomial (Row 2) := ∑ i ∈ H.support, Polynomial.monomial i (if h : i ∈ H.support then a i h else 0)
    have hH0 : Polynomial.C (ψ d) * H = H0.map ψ := by
      apply Polynomial.ext; intro i
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      by_cases hi : i ∈ H.support
      · have hHi : H0.coeff i = a i hi := by
          dsimp only [H0]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
          · simp [Polynomial.coeff_monomial, hi]
          · intro b _ hbi; simp [Polynomial.coeff_monomial, hbi]
          · intro h; exact (h hi).elim
        rw [hHi, ha i hi]
      · have hHi : H0.coeff i = 0 := by
          dsimp only [H0]; rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbi : b ≠ i := fun h => hi (h ▸ hb)
          simp [Polynomial.coeff_monomial, hbi]
        rw [hHi, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
    have hmul : Polynomial.C d * Q = P * H0 := by
      apply Polynomial.map_injective ψ hψ
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, ← hH0, hH]; ring
    have hPprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr
    have hnotC : ¬ P ∣ Polynomial.C d := by
      rintro ⟨U, hU⟩
      have hU0 : U ≠ 0 := fun h0 => hd0 (Polynomial.C_injective (by rw [hU, h0, mul_zero, map_zero]))
      have hdeg := Polynomial.natDegree_mul hP_irr.ne_zero hU0
      rw [← hU, Polynomial.natDegree_C] at hdeg; omega
    exact hndvdPQ ((hPprime.dvd_or_dvd ⟨H0, hmul⟩).resolve_left hnotC)
  have hrel : IsRelPrime (P.map ψ) (Q.map ψ) := hPK_irr.isRelPrime_iff_not_dvd.mpr hndvdK
  have hcop : IsCoprime (P.map ψ) (Q.map ψ) := by
    obtain ⟨u, hu⟩ := hrel (EuclideanDomain.gcd_dvd_left (P.map ψ) (Q.map ψ))
      (EuclideanDomain.gcd_dvd_right (P.map ψ) (Q.map ψ))
    refine ⟨EuclideanDomain.gcdA (P.map ψ) (Q.map ψ) * ↑u⁻¹,
            EuclideanDomain.gcdB (P.map ψ) (Q.map ψ) * ↑u⁻¹, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (P.map ψ) (Q.map ψ)
    rw [← hu] at hbez
    calc EuclideanDomain.gcdA (P.map ψ) (Q.map ψ) * ↑u⁻¹ * P.map ψ +
          EuclideanDomain.gcdB (P.map ψ) (Q.map ψ) * ↑u⁻¹ * Q.map ψ
        = (P.map ψ * EuclideanDomain.gcdA (P.map ψ) (Q.map ψ) +
            Q.map ψ * EuclideanDomain.gcdB (P.map ψ) (Q.map ψ)) * ↑u⁻¹ := by ring
      _ = ↑u * ↑u⁻¹ := by rw [← hbez]
      _ = 1 := Units.mul_inv u
  intro h0
  dsimp only [resRow3] at h0
  have h0K : Polynomial.resultant (P.map ψ) (Q.map ψ) (P.map ψ).natDegree (Q.map ψ).natDegree = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective hψ, Polynomial.natDegree_map_eq_of_injective hψ,
      Polynomial.resultant_map_map, h0, map_zero]
  exact Polynomial.resultant_ne_zero (P.map ψ) (Q.map ψ) hcop h0K

theorem resRow3_eval {q₀ r₀ : Row 3} (hpos : 0 < q₀.degreeOf 2) (S : Polynomial Geom)
    (hq : atJet q₀ S = 0) (hr : atJet r₀ S = 0) : atJet (resRow3 q₀ r₀) S = 0 := by
  have hPpos : (K1_13_5_1.view (r := 2) q₀).natDegree ≠ 0 := by
    have : (K1_13_5_1.view (r := 2) q₀).natDegree = q₀.degreeOf 2 := K1_13_5_1.view_degree q₀
    omega
  rw [K1_13_5_1.view_eval] at hq hr
  simpa only [resRow3, atJet] using
    Polynomial.map_resultant_eq_zero_of_common_root (MvPolynomial.eval (K1_13.jet S))
      (K1_13_5_1.view (r := 2) q₀) (K1_13_5_1.view (r := 2) r₀) le_rfl le_rfl (Or.inl hPpos)
      (K1_13.jet S (Fin.last 2)) hq hr

theorem resRow3_totalDegree_le (q₀ r₀ : Row 3) :
    (resRow3 q₀ r₀).totalDegree ≤ q₀.totalDegree * r₀.totalDegree := by
  let P := K1_13_5_1.view (r := 2) q₀
  let Q := K1_13_5_1.view (r := 2) r₀
  have hP : ∀ i ≤ P.natDegree, (P.coeff i).weightedTotalDegree (fun _ : Fin 2 => 1) + 1 * i ≤ q₀.totalDegree := by
    intro i hi
    have h := K1_13_5_1.view_coeff_weight (r := 2) (fun _ : Fin 3 => 1) q₀ i hi
    rwa [show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl, MvPolynomial.weightedTotalDegree_one] at h
  have hQ : ∀ i ≤ Q.natDegree, (Q.coeff i).weightedTotalDegree (fun _ : Fin 2 => 1) + 1 * i ≤ r₀.totalDegree := by
    intro i hi
    have h := K1_13_5_1.view_coeff_weight (r := 2) (fun _ : Fin 3 => 1) r₀ i hi
    rwa [show (fun _ : Fin 3 => (1 : ℕ)) = 1 from rfl, MvPolynomial.weightedTotalDegree_one] at h
  have hw := resultant_weight_row (fun _ : Fin 2 => 1) 1 P Q P.natDegree Q.natDegree
    q₀.totalDegree r₀.totalDegree hP hQ
  rw [show (fun _ : Fin 2 => (1 : ℕ)) = 1 from rfl, MvPolynomial.weightedTotalDegree_one, one_mul] at hw
  have hm : P.natDegree ≤ q₀.totalDegree := by
    rw [K1_13_5_1.view_degree]; exact q₀.degreeOf_le_totalDegree 2
  have hn : Q.natDegree ≤ r₀.totalDegree := by
    rw [K1_13_5_1.view_degree]; exact r₀.degreeOf_le_totalDegree 2
  have hprod : Q.natDegree * q₀.totalDegree + P.natDegree * r₀.totalDegree ≤
      q₀.totalDegree * r₀.totalDegree + P.natDegree * Q.natDegree := by
    zify; nlinarith
  change (P.resultant Q P.natDegree Q.natDegree).totalDegree ≤ _
  omega

theorem resRow3_indexDegree_le (q₀ r₀ : Row 3) :
    indexDegree (resRow3 q₀ r₀) ≤ indexDegree q₀ * indexDegree r₀ := by
  let P := K1_13_5_1.view (r := 2) q₀
  let Q := K1_13_5_1.view (r := 2) r₀
  have hP : ∀ i ≤ P.natDegree, (P.coeff i).weightedTotalDegree (fun j : Fin 2 => j.val) + 2 * i ≤ indexDegree q₀ := by
    intro i hi
    have h := K1_13_5_1.view_coeff_weight (r := 2) (fun j : Fin 3 => j.val) q₀ i hi
    rwa [← K1_13_1.indexDegree_eq] at h
  have hQ : ∀ i ≤ Q.natDegree, (Q.coeff i).weightedTotalDegree (fun j : Fin 2 => j.val) + 2 * i ≤ indexDegree r₀ := by
    intro i hi
    have h := K1_13_5_1.view_coeff_weight (r := 2) (fun j : Fin 3 => j.val) r₀ i hi
    rwa [← K1_13_1.indexDegree_eq] at h
  have hw := resultant_weight_row (fun j : Fin 2 => j.val) 2 P Q P.natDegree Q.natDegree
    (indexDegree q₀) (indexDegree r₀) hP hQ
  rw [← K1_13_1.indexDegree_eq] at hw
  have hm : 2 * P.natDegree ≤ indexDegree q₀ := (Nat.le_add_left _ _).trans (hP P.natDegree le_rfl)
  have hn : 2 * Q.natDegree ≤ indexDegree r₀ := (Nat.le_add_left _ _).trans (hQ Q.natDegree le_rfl)
  have hprod : 2 * (Q.natDegree * indexDegree q₀ + P.natDegree * indexDegree r₀) ≤
      indexDegree q₀ * indexDegree r₀ + 4 * (P.natDegree * Q.natDegree) := by
    zify; nlinarith
  change indexDegree (P.resultant Q P.natDegree Q.natDegree) ≤ _
  omega

/-- Per-factor regular `Row 3` cost bound for `t = 2, j ∈ {8, 9, 10}` (`B_A / 1920 + cont`). -/
def t2qCost (bq jq : ℕ) : ℕ :=
  Koala6978.Jet4.Subcase2bCore.B_A (g0Box bq (jq + 1) 1) (chShape ⟨bq, jq + 1, 1⟩) (chShape ⟨bq, jq, 0⟩) / 1920 + 1 +
    2 * ((1 + 2 * K1_13.taylorLength * (bq - 1)) * (bq * bq)) + 2 * (133671 * (bq * bq))

end GammaLead77

end

end Koala6978.Jet4.Subcase2bRow4
