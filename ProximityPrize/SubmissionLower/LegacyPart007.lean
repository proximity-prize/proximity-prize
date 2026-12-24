-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart006
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Koala73
open Finset MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {d m B W : ℕ} {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ]
def rwgt (r : LowContactIndex d m) := r.1.weight (localJetDegreeWeight d)
def pwgt (r : ι × LowContactIndex d m) := rwgt r.2
theorem local_layer_bound (q : ℕ) (cut : ℕ → ℕ) (a y : F) (P : κ → DifferentialPolynomial F d)
    (hb : ∀ j u, u ∈ (P j).support → totalJetDegree u ≤ B)
    (hw : ∀ j u, u ∈ (P j).support → fullDerivativeJetWeight u ≤ W) :
    Matrix.rank (part (fun r j => localConstraintCoordinatesAt m a y (P j) r :
      Matrix (LowContactIndex d m) κ F) rwgt q) ≤ price d W m cut q := by
  classical
  let M : Matrix (LowContactIndex d m) κ F := part (fun r j =>
    localConstraintCoordinatesAt m a y (P j) r) rwgt q
  let U := restrictSupport F (↑(inPart d W q cut) : Set (InExp d))
  let V := restrictSupport F (↑(outPart d W m q cut) : Set (OutExp d))
  let bU := basisRestrictSupport F (↑(inPart d W q cut) : Set (InExp d))
  let bV := basisRestrictSupport F (↑(outPart d W m q cut) : Set (OutExp d))
  let _ : Module.Finite F U := Module.Finite.of_basis bU
  let _ : Module.Finite F V := Module.Finite.of_basis bV
  let g : LocalPolynomial F d →ₗ[F] (LowContactIndex d m → F) :=
    LinearMap.pi fun r => if rwgt r = q then lcoeff F r.1 else 0
  have hg (p : LocalPolynomial F d) (r : LowContactIndex d m) :
      g p r = if rwgt r = q then p.coeff r.1 else 0 := by
    by_cases hr : rwgt r = q <;> simp [g,hr]
  let f := g.comp (localConstraintAt m 0 0)
  have dimU : Module.finrank F U ≤ inPrice d W q cut := by
    refine le_trans ?_ (in_part_card cut)
    rw [←Fintype.card_coe]
    exact (Module.finrank_eq_card_basis bU).le
  have dimV : Module.finrank F V ≤ outPrice d W m q cut := by
    refine le_trans ?_ (out_part_card cut)
    rw [←Fintype.card_coe]
    exact (Module.finrank_eq_card_basis bV).le
  have hspan : Submodule.span F (Set.range M.col) ≤ U.map f ⊔ V.map g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hc : M.col j = f (globalPointTranslation a y (P j)) := by
      rw [show f (globalPointTranslation a y (P j)) =
          g (localConstraintAt m a y (P j)) from
        congrArg g (localConstraintAt_eq_zero_globalPointTranslation a y (P j)).symm]
      ext r
      rw [hg]
      change (if rwgt r = q then (unscaledLocalSubstitution d a y (P j)).coeff r.1 else 0) =
        if rwgt r = q then (projectLowContact m (unscaledLocalSubstitution d a y (P j))).coeff r.1 else 0
      simp [coeff_projectLowContact,r.2]
    rw [hc,as_sum (globalPointTranslation a y (P j)),map_sum]
    apply Submodule.sum_mem
    intro u hu
    by_cases he : totalJetDegree u = q
    case neg =>
      suffices f (monomial u ((globalPointTranslation a y (P j)).coeff u)) = 0 by
        rw [this]
        exact Submodule.zero_mem _
      ext r
      rw [LinearMap.comp_apply,hg]
      split
      next hr =>
        exact coeff_localConstraintAt_eq_zero_of_weight_ne 0
          (isWeightedHomogeneous_monomial jetDegreeWeight u _ rfl) r.1
          (fun hh => he (hh.symm.trans hr))
      next => rfl
    by_cases hu' : u ∈ early d W B cut
    · apply Submodule.mem_sup_left
      exact ⟨_,(monomial_mem_restrictSupport F).mpr (.inl (in_of_early hu' he)),rfl⟩
    · have hb' := totalJetDegree_le_of_mem_globalPointTranslation_support a y (hb j) hu
      have hw' : fullDerivativeJetWeight u ≤ W := mem_restrictWeightAtMost.mp
        (globalPointTranslation_mem_restrictWeightAtMost (w := jetDerivativeWeight)
          (by simp) (by simp) a y (mem_restrictWeightAtMost.mpr (hw j))) u hu
      apply Submodule.mem_sup_right
      refine ⟨localConstraintAt m 0 0 (monomial u ((globalPointTranslation a y (P j)).coeff u)),?_,rfl⟩
      change localConstraintAt m 0 0 (monomial u ((globalPointTranslation a y (P j)).coeff u)) ∈
        restrictSupport F (↑(outPart d W m q cut) : Set (OutExp d))
      rw [mem_restrictSupport_iff]
      intro e he'
      exact out_of_late (row_support _ cut hb' hw' hu' e he') ((local_part_degree _ _ _ he').trans he)
  change M.rank ≤ _
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono hspan).trans ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U.map f) (V.map g)
  have h2 := Submodule.finrank_map_le f U
  have h3 := Submodule.finrank_map_le g V
  exact (Nat.le_add_right _ _).trans (h1.le.trans
    (Nat.add_le_add (h2.trans dimU) (h3.trans dimV)))
open Polynomial
theorem all_layer_bound (q : ℕ) {K : Type*} [Field K] (φ : (Polynomial F) →+* K)
    (cut : ℕ → ℕ) (centers : ι → F) (w : ι → (Polynomial F)) (cols : κ → SourceColumn d)
    (hb : ∀ j, totalJetDegree (cols j).exponent ≤ B)
    (hw : ∀ j, fullDerivativeJetWeight (cols j).exponent ≤ W) :
    ((part (supportedLocalConstraintMatrix m (fun i => Polynomial.C (centers i)) w cols)
      (fun r => pwgt r.val) q).map φ).rank ≤ Fintype.card ι * price d W m cut q := by
  let A := localConstraintMatrix m (fun i => Polynomial.C (centers i)) w cols
  have hm : (part A pwgt q).map φ = part (A.map φ) pwgt q := by
    ext i j
    simp [part,apply_ite φ]
  refine le_trans (Matrix.rank_submatrix_le ((part A pwgt q).map φ)
    (Subtype.val : localConstraintSupportedRows m (fun i => Polynomial.C (centers i)) w cols → _)
    id) ?_
  rw [hm]
  unfold A
  have he : (localConstraintMatrix m (fun i => Polynomial.C (centers i)) w cols).map φ =
      localConstraintMatrix m (fun i => φ (Polynomial.C (centers i))) (fun i => φ (w i)) cols := by
    ext r j
    simp only [Matrix.map_apply, localConstraintMatrix_apply]
    rw [← MvPolynomial.coeff_map, map_unscaledLocalSubstitution]
    simp [SourceColumn.polynomial]
  rw [he]
  refine (Matrix.rank_prod_rows_le_sum _).trans ?_
  rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  apply sum_le_sum
  intro i _
  have hi : ∀ j u, u ∈ ((cols j).polynomial (R := K)).support → u = (cols j).exponent := by
    intro j u hu
    simpa using MvPolynomial.support_monomial_subset hu
  exact local_layer_bound (m := m) (d := d) q cut (φ (Polynomial.C (centers i))) (φ (w i))
    (fun j => (cols j).polynomial)
    (fun j u hu => (hi j u hu).symm ▸ hb j) (fun j u hu => (hi j u hu).symm ▸ hw j)
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open Polynomial.Bivariate
variable {F : Type*} [Field F] {g D E d : ℕ}
def band (g D : ℕ) (P : F[X][X]) : Prop :=
  ∀ i, (P.coeff i).natDegree ≤ D + g*i
theorem band.mono {P : F[X][X]} (h : band g D P) (hle : D ≤ E) : band g E P :=
  fun i => (h i).trans (Nat.add_le_add_right hle _)
theorem band.const {p : F[X]} (hp : p.natDegree ≤ D) : band g D (C p) := by
  intro i
  rw [coeff_C]
  split
  · exact hp.trans (Nat.le_add_right _ _)
  · simp
theorem band.scalar (g : ℕ) (p : F[X]) : band g 0 (p.map C) := by
  intro i
  simp
theorem band.linear {p q : F[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D+g) :
    band g D (C p + X * C q) := by
  intro i
  rw [coeff_add,mul_comm,coeff_C_mul,coeff_X,coeff_C]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · split <;> simp_all
  · split
    · subst i
      simpa using hq
    · simp
theorem band.mul {p q : F[X][X]} (hp : band g D p) (hq : band g E q) :
    band g (D+E) (p*q) := by
  intro i
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hm := mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hp ij.1) (hq ij.2)).trans ?_)
  rw [←hm,Nat.mul_add]
  omega
theorem band.pow {p : F[X][X]} (hp : band g D p) (k : ℕ) :
    band g (k*D) (p^k) := by
  induction k with
  | zero => simpa using band.const (g := g) (show (1 : F[X]).natDegree ≤ 0 by simp)
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul hp
theorem band.prod {ι : Type*} (s : Finset ι) (a : ι → ℕ) (f : ι → F[X][X])
    (h : ∀ i, band g (a i) (f i)) : band g (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using band.const (g := g) (show (1 : F[X]).natDegree ≤ 0 by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (h i).mul ih
theorem band.sum {ι : Type*} (s : Finset ι) (f : ι → F[X][X])
    (h : ∀ i ∈ s, band g D (f i)) : band g D (∑ i ∈ s, f i) := by
  intro j
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi j
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open Polynomial.Bivariate
universe u v
variable {F : Type u} [Field F] {ι : Type v} {g D E d m t W B A : ℕ}
theorem zero_by_contacts {P : F[X]} (x : ι ↪ F) (s : Finset ι)
    (hc : ∀ i ∈ s, (X-C (x i))^m ∣ P) (hd : P.natDegree < m*s.card) : P = 0 := by
  have hh : (∏ i ∈ s, (X-C (x i))^m) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ hc
    intro i _ j _ hn
    exact (pairwise_coprime_X_sub_C x.injective hn).pow
  rw [prod_pow] at hh
  by_contra hne
  have he := natDegree_le_of_dvd hh hne
  rw [natDegree_pow, natDegree_prod_of_monic s (fun i => X - C (x i)) (fun i _ => monic_X_sub_C (x i))] at he
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] at he
  exact (not_le.mpr hd) he
structure Raw (d W B D m E H : ℕ) (x : ι ↪ F) (w : ι → F[X]) where
  Q : DifferentialPolynomial F[X] d
  height : ∀ u, (Q.coeff u).natDegree ≤ H
  unit : ∀ z : F, MvPolynomial.map (evalRingHom z) Q ≠ 0
  support : ∀ u ∈ Q.support, u ∈ source d W B E D
  localEq : ∀ i, SatisfiesLocalConstraints m (C (x i)) (w i) Q
theorem source_eval {u : InExp d} (h : u ∈ source d W B E D) :
    u none + D * totalJetDegree u < E := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨_,⟨hq,_⟩,hx⟩ := mem_inSet.mp hi
  rw [exp_x,←degree_in,inJet_exp,hq]
  omega
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
universe u v
variable {F : Type u} [Field F] {ι : Type v} {D E d m W B H : ℕ}
def Joint {x : ι ↪ F} {w : ι → F[X]} (P : Raw d W B D m E H x w) :=
  ∀ u ∈ P.Q.support, (P.Q.coeff u).natDegree + totalJetDegree u ≤ H
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped Matrix
universe u v w
variable {F : Type u} [Field F] {ι : Type v} {D E d m W B H : ℕ}
theorem sum_block_ranks {κ : Type*} [Fintype κ] [Fintype ι]
    {ρ : ι → Type w} [∀ i, Finite (ρ i)] (M : Matrix (Σ i, ρ i) κ F) :
    M.rank ≤ ∑ i, (M.submatrix (Sigma.mk i) id).rank := by
  classical
  let A := fun i => M.submatrix (Sigma.mk i) id
  let S := fun i => Submodule.span F (Set.range (A i).row)
  have hspan : Submodule.span F (Set.range M.row) ≤ ⨆ i, S i := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,r⟩,rfl⟩
    exact (le_iSup S i) (Submodule.subset_span ⟨r,rfl⟩)
  have sub (J : Finset ι) : Module.finrank F ((⨆ i ∈ J, S i) : Submodule F (κ → F)) ≤ ∑ i ∈ J, Module.finrank F (S i) := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      rw [Finset.iSup_insert,sum_insert hi]
      have hh := Submodule.finrank_sup_add_finrank_inf_eq (S i) ((⨆ j ∈ J, S j) : Submodule F (κ → F))
      omega
  rw [Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono hspan).trans ?_
  have hu : (⨆ i, S i) ≤ ⨆ i ∈ univ, S i := by
    refine iSup_le fun i => le_iSup_of_le i ?_
    exact le_iSup (fun _ : i ∈ univ => S i) (mem_univ _)
  exact (Submodule.finrank_mono hu).trans ((sub univ).trans
    (sum_le_sum fun i _ => (Matrix.rank_eq_finrank_span_row (A i)).ge))
variable [Fintype ι] {κ : Type*} [Fintype κ] {ρ : ι → Type w} [∀ i, Finite (ρ i)]
theorem join_layers (M : ∀ i, Matrix (ρ i) κ F[X]) (wr : ∀ i, ρ i → ℕ) (wc : κ → ℕ)
    (hcol : ∀ j, wc j ≤ B)
    (hdegree : ∀ i r j, wr i r ≤ wc j → (M i r j).natDegree ≤ wc j - wr i r)
    (hzero : ∀ i r j, wc j < wr i r → M i r j = 0)
    (φ : F[X] →+* RatFunc F) (hinj : Function.Injective φ) (charge : ι → ℕ → ℕ)
    (hr : ∀ i q, q ≤ B → ((part (M i) (wr i) q).map φ).rank ≤ charge i q)
    (hs : ∑ i, ∑ q ∈ range (B+1), charge i q * (H+1-q) < ∑ j, (H+1-wc j)) :
    ∃ v : κ → F[X], (∀ i, M i *ᵥ v = 0) ∧
      (∀ j, v j ∈ degreeLT F (H+1-wc j)) ∧ Ideal.span (Set.range v) = ⊤ := by
  let N : Matrix (Σ i, ρ i) κ F[X] := fun r j => M r.1 r.2 j
  let rwt : (Σ i, ρ i) → ℕ := fun r => wr r.1 r.2
  let bill := fun q => ∑ i, charge i q
  have bound (q : ℕ) (hq : q ≤ B) : ((part N rwt q).map φ).rank ≤ bill q := by
    exact (sum_block_ranks _).trans (sum_le_sum fun i _ => hr i q hq)
  have fee : ∑ q ∈ range (B+1), bill q * (H+1-q) < ∑ j, (H+1-wc j) := by
    simp only [bill,sum_mul]
    rw [sum_comm]
    exact hs
  obtain ⟨v,_,hv,ha,hg⟩ := layered_kernel N rwt wc B H hcol
    (fun r => hdegree r.1 r.2) (fun r => hzero r.1 r.2) φ hinj bill bound fee
  refine ⟨v,fun i => ?_,ha,hg⟩
  exact funext fun r => congrFun hv ⟨i,r⟩
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped Matrix
universe u v w
variable {F : Type u} [Field F] {ι : Type v} {D E d m W B H : ℕ}
def noPoints (F : Type u) : Fin 0 ↪ F := ⟨Fin.elim0,fun i => i.elim0⟩
abbrev FreeRule (F : Type u) [Field F] (d W B D E H : ℕ) :=
  Raw d W B D 0 E H (noPoints F) (fun i => i.elim0)
theorem nonuniform [Fintype ι] (x : ι ↪ F) (w : ι → F[X])
    (hw : ∀ i, (w i).natDegree ≤ 1)
    (m : ι → ℕ) (cut : ι → ℕ → ℕ)
    (hs : ∑ i, billShift d W B (m i) H (cut i) < srcShift d W B E D H) :
    ∃ R : FreeRule F d W B D E H, Joint R ∧
      ∀ i, SatisfiesLocalConstraints (m i) (C (x i)) (w i) R.Q := by
  classical
  let S := source d W B E D
  let cols := SourceColumn.enumerate S
  let a := fun (i : ι) (_ : Unit) => C (x i)
  let b := fun (i : ι) (_ : Unit) => w i
  let ρ := fun i => localConstraintSupportedRows (m i) (a i) (b i) cols
  let M := fun i => supportedLocalConstraintMatrix (m i) (a i) (b i) cols
  let wr := fun i (r : ρ i) => pwgt r.val
  let wc := fun j => totalJetDegree (cols j).exponent
  have hb := fun j => source_bounds (d := d) (W := W) (B := B) (L := E) (K := D)
    (SourceColumn.exponent_enumerate_mem S j)
  have hd : ∀ i r j, wr i r ≤ wc j → (M i r j).natDegree ≤ wc j - wr i r := by
    intro i r j _
    have h := natDegree_localConstraintMatrix_le_sub (m i) 1 (fun _ : Unit => x i) (b i)
      (fun _ => hw i) cols r.val j
    rw [one_mul,← SourceColumn.totalJetDegree_exponent] at h
    exact h
  have hz : ∀ i r j, wc j < wr i r → M i r j = 0 := by
    intro i r j hj
    apply localConstraintMatrix_eq_zero_of_lt (m i) (a i) (b i) cols r.val j
    rw [← SourceColumn.totalJetDegree_exponent]
    exact hj
  let φ := algebraMap F[X] (RatFunc F)
  let charge := fun i q => price d W (m i) (cut i) q
  have hr : ∀ i q, q ≤ B → ((part (M i) (wr i) q).map φ).rank ≤ charge i q := by
    intro i q _
    have he := all_layer_bound (m := m i) q φ (cut i) (fun _ : Unit => x i) (b i)
      cols (fun j => (hb j).1) (fun j => (hb j).2.1)
    rw [Fintype.card_unit,one_mul] at he
    exact he
  have hsum : ∑ i, ∑ q ∈ range (B+1), charge i q * (H+1-q) < ∑ j, (H+1-wc j) := by
    unfold wc cols S charge
    rw [source_shifts]
    exact hs
  obtain ⟨v,hv,ha,hprim⟩ := join_layers M wr wc (B := B) (H := H)
    (fun j => (hb j).1) hd hz φ (IsFractionRing.injective _ _) charge hr hsum
  have hvh : ∀ j, (v j).natDegree ≤ H := fun j => natDegree_le_of_mem_degreeLT_succ
    (degreeLT_mono (Nat.sub_le _ _) (ha j))
  have hc (i : ι) := (localConstraintMatrix_mulVec_eq_zero_iff (m i) (a i) (b i) cols v).mp
    ((supportedLocalConstraintMatrix_mulVec_eq_zero_iff (m i) (a i) (b i) cols v).mp (hv i)) ()
  have mem : ∀ u ∈ (SourceColumn.interpolant cols v).support, ∃ j, u = (cols j).exponent := by
    intro u hu
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (MvPolynomial.support_sum hu)
    exact ⟨j,by simpa using MvPolynomial.support_monomial_subset hj⟩
  have hsupp : ∀ u ∈ (SourceColumn.interpolant cols v).support, u ∈ S := by
    intro u hu
    obtain ⟨j,rfl⟩ := mem u hu
    exact SourceColumn.exponent_enumerate_mem S j
  have hunit := fun z : F => SourceColumn.map_interpolant_ne_zero (SourceColumn.enumerate_injective S)
    (evalRingHom z) (Ideal.comp_ne_zero_of_span_range_eq_top hprim _)
  refine ⟨⟨SourceColumn.interpolant cols v,SourceColumn.coeff_interpolant_natDegree_le cols v hvh,
    hunit,hsupp,fun i => i.elim0⟩,?_,hc⟩
  intro u hu
  obtain ⟨j,rfl⟩ := mem u hu
  change ((SourceColumn.interpolant cols v).coeff (cols j).exponent).natDegree + wc j ≤ H
  have hn := MvPolynomial.mem_support_iff.mp hu
  change (SourceColumn.interpolant cols v).coeff (cols j).exponent ≠ 0 at hn
  rw [SourceColumn.coeff_interpolant (SourceColumn.enumerate_injective S)] at hn ⊢
  have hlt := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp (ha j))
  omega
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73
open Polynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped Matrix
universe u v w
variable {F : Type u} [Field F] {ι : Type v} {D E d m W B H : ℕ}
theorem zero_by_orders {P : F[X]} (x : ι ↪ F) (s : Finset ι) (m : ι → ℕ)
    (hc : ∀ i ∈ s, (X-C (x i))^(m i) ∣ P) (hd : P.natDegree < ∑ i ∈ s, m i) : P = 0 := by
  have hh : (∏ i ∈ s, (X-C (x i))^(m i)) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ hc
    intro i _ j _ hn
    exact (pairwise_coprime_X_sub_C x.injective hn).pow
  by_contra hne
  have he := natDegree_le_of_dvd hh hne
  rw [natDegree_prod_of_monic s (fun i => (X-C (x i))^(m i))
    (fun i _ => (monic_X_sub_C (x i)).pow _)] at he
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at he
  exact (not_le.mpr hd) he
theorem apply_orders (x : ι ↪ F) (w : ι → F[X]) (R : FreeRule F d W B D E H) (m : ι → ℕ)
    (hc : ∀ i, SatisfiesLocalConstraints (m i) (C (x i)) (w i) R.Q)
    (hl : 0 < E) (z : F) (p : F[X]) (hp : p.natDegree ≤ D)
    (t : Finset ι) (ht : E ≤ ∑ i ∈ t, m i)
    (he : ∀ i ∈ t, p.eval (x i) = (w i).eval z) :
    differentialSpecialization (MvPolynomial.map (evalRingHom z) R.Q) p = 0 := by
  have hw : differentialWeightedDegree D (MvPolynomial.map (evalRingHom z) R.Q) < E := by
    rw [differentialWeightedDegree,MvPolynomial.weightedTotalDegree,Finset.sup_lt_iff hl]
    intro a ha
    have hm := MvPolynomial.support_map_subset (evalRingHom z) R.Q ha
    exact (source_bounds (R.support a hm)).2.2
  refine zero_by_orders x t m ?_ ((natDegree_differentialSpecialization_le _ _ hp).trans_lt
    (hw.trans_le ht))
  intro i hi
  apply X_sub_C_pow_dvd_differentialSpecialization_of_contact _ _ _ _ (he i hi)
  have hg := SatisfiesLocalConstraints.map (evalRingHom z) (m i) (C (x i)) (w i) R.Q (hc i)
  simpa using hg
end Koala73
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Koala73.Geometry
open Finset Polynomial
open scoped Classical
variable {σ E : Type*} [Field E] [IsAlgClosed E] [Fintype σ]
variable {w : σ → ℕ} {b : ℕ} {x y c : σ → E} {T : Finset (σ → E)}
def project (w : σ → ℕ) (c x : σ → E) := fun i => c i + x i ^ w i
def fibre (w : σ → ℕ) (c y : σ → E) :=
  Fintype.piFinset fun i => nthRootsFinset (w i) (y i - c i)
theorem mem_fibre (hw : ∀ i, 0 < w i) :
    x ∈ fibre w c y ↔ project w c x = y := by
  rw [fibre,Fintype.mem_piFinset,funext_iff]
  exact forall_congr' fun i => (mem_nthRootsFinset (hw i) _).trans
    (by unfold project; rw [eq_sub_iff_add_eq'])
theorem card_fibre (hw : ∀ i, (w i : E) ≠ 0) (hc : ∀ i, y i ≠ c i) :
    (fibre w c y).card = ∏ i, w i := by
  rw [fibre,Fintype.card_piFinset]
  apply prod_congr rfl
  intro i _
  have hsep := separable_X_pow_sub_C (y i - c i) (hw i) (sub_ne_zero.mpr (hc i))
  rw [nthRootsFinset_def, nthRoots,Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    IsAlgClosed.card_roots_eq_natDegree,natDegree_X_pow_sub_C]
theorem full_fibres (hw : ∀ i, 0 < w i) (hchar : ∀ i, (w i : E) ≠ 0)
    (T : Finset (σ → E)) :
    ∃ (c : σ → E) (U : Finset (σ → E)),
      U.card = T.card * ∏ i, w i ∧ ∀ x ∈ U, project w c x ∈ T := by
  choose c hc using fun i : σ => exists_notMem (T.image fun y => y i)
  refine ⟨c,T.biUnion (fibre w c),?_,?_⟩
  · have hd : (↑T : Set (σ → E)).PairwiseDisjoint (fibre w c) := by
      intro x _ y _ hne
      apply disjoint_left.mpr
      intro z hx hy
      exact hne (((mem_fibre hw).mp hx).symm.trans ((mem_fibre hw).mp hy))
    rw [card_biUnion hd]
    refine sum_const_nat fun y hy => card_fibre hchar (fun i he => ?_)
    exact hc i (mem_image.mpr ⟨y,hy,he⟩)
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
    rwa [(mem_fibre hw).mp hxy]
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Koala73.Geometry
open MvPolynomial PolynomialDifferential
open scoped Polynomial
variable {F E : Type*} [Field F] [Field E] {d : ℕ}
variable {σ : Type*}
def pull (w : σ → ℕ) (c : σ → E) : RingN σ E →ₐ[E] RingN σ E :=
  aeval fun i => C (c i) + X i ^ w i
theorem eval_pull (w : σ → ℕ) (c x : σ → E) (Q : RingN σ E) :
    eval x (pull w c Q) = eval (project w c x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,eval_X]
    simp [pull, project]
theorem pull_injective [IsAlgClosed E] (w : σ → ℕ) (hw : ∀ i, 0 < w i) (c : σ → E) :
    Function.Injective (pull w c) := by
  intro P Q he
  apply MvPolynomial.funext
  intro y
  choose x hx using fun i => IsAlgClosed.exists_pow_nat_eq (y i - c i) (hw i)
  have hproj : project w c x = y := by
    funext i
    simp [project,hx]
  rw [←hproj,←eval_pull,←eval_pull,he]
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
def rayHom (x b : σ → k) : R →+* (Polynomial k) :=
  eval₂Hom Polynomial.C fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (b i)
def axisHom (b : σ → k) : R →+* (Polynomial k) :=
  eval₂Hom Polynomial.C fun i => Polynomial.X * Polynomial.C (b i)
theorem ray_comp (x b : σ → k) (p : R) : rayHom x b p = axisHom b (around x p) := by
  have he : rayHom x b = (axisHom b).comp (around x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [rayHom,axisHom,around]
    · intro i; simp [rayHom,axisHom,around]
  exact DFunLike.congr_fun he p
theorem axis_monomial [Finite σ] (b : σ → k) (a : σ →₀ ℕ) (u : k) :
    axisHom b (monomial a u) =
      Polynomial.C (eval b (monomial a u)) * Polynomial.X ^ Finsupp.degree a := by
  let _ := Fintype.ofFinite σ
  rw [axisHom,eval₂Hom_monomial,eval_monomial,Finsupp.prod_pow,Finsupp.prod_pow,
    Finsupp.degree_eq_sum,map_mul,map_prod]
  simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,map_pow]
  ring
theorem axis_coeff [Finite σ] (b : σ → k) (p : R) (j : ℕ) :
    (axisHom b p).coeff j = eval b (homogeneousComponent j p) := by
  rw [homogeneousComponent_apply,map_sum,sum_filter]
  conv_lhs => arg 1; arg 1; rw [as_sum p]
  rw [map_sum,Polynomial.finsetSum_coeff]
  exact sum_congr rfl fun a _ => by
    rw [axis_monomial,Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
theorem thick_of_rays [Infinite k] [Finite σ] (x : σ → k) {p : R} {t : ℕ}
    (h : ∀ b : σ → k, Polynomial.X ^ t ∣ rayHom x b p) : p ∈ thick x t := by
  rw [in_thick]
  intro a ha
  have he : homogeneousComponent (Finsupp.degree a) (around x p) = 0 := by
    apply MvPolynomial.funext
    intro b
    rw [map_zero,←axis_coeff,←ray_comp]
    exact Polynomial.X_pow_dvd_iff.mp (h b) _ ha
  have hc := coeff_homogeneousComponent (Finsupp.degree a) (around x p) a
  rw [he] at hc
  simpa using hc.symm
theorem thick_eq_pow (x : σ → k) (t : ℕ) : thick x t = thick x 1 ^ t := by
  have hb : Function.Bijective (around x) := by
    have hl : Function.LeftInverse (around (-x)) (around x) := fun f => by
      simpa only [neg_neg] using around_around (-x) f
    exact ⟨hl.injective,fun f => ⟨_,around_around x f⟩⟩
  conv_rhs => rw [← Ideal.comap_map_of_bijective (around x) hb (I := thick x 1 ^ t),Ideal.map_pow,thick,
    Ideal.map_comap_of_surjective _ hb.2,pow_one]
  rfl
theorem thick_pull (w : σ → ℕ) (c x : σ → k) {p : R} {t : ℕ}
    (hp : p ∈ thick (project w c x) t) : pull w c p ∈ thick x t := by
  have h1 : (thick (project w c x) 1).map (pull w c) ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    change pull w c g ∈ thick x 1
    rw [thick_one,aeval_eq_eval,eval_pull,←aeval_eq_eval]
    exact thick_one.mp hg
  have ht : (thick (project w c x) t).map (pull w c) ≤ thick x t := by
    rw [thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
    exact Ideal.pow_right_mono (n := t) h1
  apply ht
  exact Ideal.mem_map_of_mem _ hp
end Koala73.Geometry
end
end
