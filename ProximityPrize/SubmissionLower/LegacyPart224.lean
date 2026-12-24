-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart223
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Int
import ArkLib.ToMathlib.MvPolynomial.OptionWeightedDegree

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960HeightCompression
noncomputable section
set_option maxHeartbeats 1000000
namespace Lower6960.HeightCompression
open Polynomial Matrix
open scoped BigOperators Polynomial Matrix
variable {F : Type*} [Field F] {ι α : Type*} [Fintype ι]
abbrev Coeffs (F : Type*) [Field F] {ι : Type*} (weight : ι→ℕ) (width : ℕ) :=
  ∀ j,degreeLT F (width-weight j)
def evaluation (A : Matrix α ι (Polynomial F)) (weight : ι→ℕ) (width : ℕ) :
    Coeffs F weight width →ₗ[F] (α→(Polynomial F)) where
  toFun v i := ∑ j,A i j*(v j : (Polynomial F))
  map_add' v w := by funext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by funext i; simp [Finset.smul_sum]
theorem weighted_kernel [Finite α] (A : Matrix α ι (Polynomial F)) (weight : ι→ℕ) (width : ℕ)
    (col : ∀ i j,(A i j).natDegree≤weight j) (k : ℕ)
    (ker : k≤Module.finrank (FractionRing (Polynomial F))
      (LinearMap.ker (A.map (algebraMap (Polynomial F) (FractionRing (Polynomial F)))).mulVecLin)) :
    (∑ j : ι, (width-weight j)) ≤ (Fintype.card ι-k)*width+
      Module.finrank F (LinearMap.ker (evaluation A weight width)) := by
  classical
  let E:=FractionRing (Polynomial F)
  let a:=algebraMap (Polynomial F) E
  let M:=A.map a
  let R:=Submodule.span E (Set.range M.row)
  let m:=Module.finrank E R
  have rank : m+Module.finrank E (LinearMap.ker M.mulVecLin)=Fintype.card ι := by
    have h:=M.mulVecLin.finrank_range_add_finrank_ker
    change M.rank+_= _ at h
    rw [M.rank_eq_finrank_span_row,Module.finrank_pi_fintype] at h
    simpa [m,R] using h
  have bound : m≤Fintype.card ι-k := by
    change k≤Module.finrank E (LinearMap.ker M.mulVecLin) at ker
    omega
  obtain ⟨B,mem,span,_⟩:=Submodule.exists_fun_fin_finrank_span_eq E (Set.range M.row)
  change Fin m → (ι→E) at B
  choose row hrow using mem
  have fits (v : Coeffs F weight width) (i : α) :
      (evaluation A weight width v i)∈degreeLT F width := by
    apply Submodule.sum_mem
    intro j _
    by_cases z : (v j : (Polynomial F))=0
    · simp [z]
    by_cases c : A i j=0
    · simp [c]
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt (mul_ne_zero c z)).mp
    have h:= (natDegree_lt_iff_degree_lt z).mpr (mem_degreeLT.mp (v j).property)
    have u:= (natDegree_mul_le (p:=A i j) (q:=(v j:(Polynomial F)))).trans (Nat.add_le_add_right (col i j) _)
    omega
  let small : Coeffs F weight width →ₗ[F] (Fin m → degreeLT F width) :=
    LinearMap.pi fun i => (((LinearMap.proj (row i)).comp (evaluation A weight width)).codRestrict
      (degreeLT F width) (fun v => fits v (row i)))
  have eq : LinearMap.ker small=LinearMap.ker (evaluation A weight width) := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv
      let ev : ι→E:=fun j=>a (v j : (Polynomial F))
      have hb (i : Fin m) : B i ⬝ᵥ ev=0 := by
        rw [←hrow i]
        have h:=congrArg (fun g : Fin m → degreeLT F width => (g i : (Polynomial F))) hv
        change (∑ j,A (row i) j*(v j : (Polynomial F)))=0 at h
        simpa [ev,M,Matrix.row,dotProduct] using congrArg a h
      funext i
      apply IsFractionRing.injective (Polynomial F) E
      have hi : M.row i∈Submodule.span E (Set.range B) := by
        rw [span]; exact Submodule.subset_span ⟨i,rfl⟩
      have zero : M.row i ⬝ᵥ ev=0 := by
        refine Submodule.span_induction (p:=fun x _=>x ⬝ᵥ ev=0) ?_ ?_ ?_ ?_ hi
        · rintro _ ⟨j,rfl⟩; exact hb j
        · exact zero_dotProduct _
        · intro x y _ _ hx hy; rw [add_dotProduct,hx,hy,add_zero]
        · intro c x _ hx; rw [smul_dotProduct,hx,smul_zero]
      simpa [evaluation,ev,M,Matrix.row,dotProduct] using zero
    · intro hv
      funext i
      apply Subtype.ext
      exact congrFun hv (row i)
  have source : Module.finrank F (Coeffs F weight width)=∑ j : ι, (width-weight j) := by
    simp [Coeffs,Module.finrank_pi_fintype,(degreeLTEquiv F _).finrank_eq]
  have target : Module.finrank F (Fin m → degreeLT F width)=m*width := by
    simp [Module.finrank_pi_fintype,(degreeLTEquiv F _).finrank_eq]
  have size:=small.finrank_range_add_finrank_ker
  rw [source,eq] at size
  rw [←size]
  exact Nat.add_le_add_right ((Submodule.finrank_le ..).trans
    (target.le.trans (Nat.mul_le_mul_right _ bound))) _
end Lower6960.HeightCompression
end
end Merged_R6960HeightCompression
section Merged_R6960RetainedCompressionVolume
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Matrix Finset
open scoped BigOperators Polynomial Matrix
abbrev Slots (a b : ℕ) := Fin (a+1) × Fin (b+1)
def columnWeight {a b : ℕ} (d : ℕ) (m : Slots a b) : ℕ := d*m.1.val
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionVolume
section Merged_R6960RetainedCompressionBox
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial MvPolynomial Finset
open scoped Polynomial BigOperators Pointwise
abbrev Index : Type := Option PUnit
abbrev Exponent := Index →₀ ℕ
abbrev Curve (A : Type*) [CommSemiring A] := MvPolynomial Index A
abbrev ordinate : Index := none
abbrev parameter : Index := some PUnit.unit
def Exponents (a b : ℕ) : Set Exponent :=
  {m | m ordinate≤a ∧ m parameter≤b}
def exponent {a b} (m : Slots a b) : Exponent :=
  Finsupp.equivFunOnFinite.symm (fun i : Index => i.elim m.1.val (fun _ => m.2.val))
@[simp] theorem exponent_y {a b} (m : Slots a b) :
    exponent m ordinate=m.1.val := by simp [exponent]
@[simp] theorem exponent_z {a b} (m : Slots a b) :
    exponent m parameter=m.2.val := by simp [exponent]
theorem exponent_injective {a b} : Function.Injective (exponent (a:=a) (b:=b)) := by
  intro x y h
  apply Prod.ext
  · apply Fin.ext
    simpa only [exponent_y] using congrArg (fun m : Exponent => m ordinate) h
  · apply Fin.ext
    simpa only [exponent_z] using congrArg (fun m : Exponent => m parameter) h
theorem exponent_exhaustive {a b} {t : Exponent} (h : t∈Exponents a b) :
    ∃ m : Slots a b, exponent m=t := by
  refine ⟨⟨⟨_,Nat.lt_succ_of_le h.1⟩,⟨_,Nat.lt_succ_of_le h.2⟩⟩,?_⟩
  ext i
  cases i with
  | none => simp
  | some i => cases i; simp
abbrev Box (A : Type*) [CommSemiring A] (a b : ℕ) :=
  MvPolynomial.restrictSupport A (Exponents a b)
theorem box_iff {A : Type*} [CommSemiring A] (Q : Curve A) (a b : ℕ) :
    Q∈Box A a b ↔ Q.degreeOf ordinate≤a ∧ Q.degreeOf parameter≤b := by
  change (∀ m∈Q.support,m∈Exponents a b) ↔ _
  simp only [MvPolynomial.degreeOf_le_iff,Exponents,Set.mem_setOf_eq]
  exact ⟨fun h => ⟨fun m mQ => (h m mQ).1,fun m mQ => (h m mQ).2⟩,
    fun h m mQ => ⟨h.1 m mQ,h.2 m mQ⟩⟩
private def underlyingWeight (d : ℕ) (i : Option Index) : ℕ :=
  i.elim 1 (fun j => j.elim d (fun _ => 0))
def height {F : Type*} [Field F] (d : ℕ) (Q : Curve (Polynomial F)) : ℕ :=
  ((MvPolynomial.optionEquivRight F Index).symm Q).weightedTotalDegree (underlyingWeight d)
theorem height_mul {F : Type*} [Field F] (d : ℕ) {P Q : Curve (Polynomial F)} (pn : P≠0) (qn : Q≠0) :
    height d (P*Q)=height d P+height d Q := by
  let f := (MvPolynomial.optionEquivRight F Index).symm
  unfold height
  rw [map_mul,MvPolynomial.weightedTotalDegree_mul]
  · exact (map_ne_zero_iff f.toRingHom f.injective).mpr pn
  · exact (map_ne_zero_iff f.toRingHom f.injective).mpr qn
private theorem weight_exp (d i : ℕ) (m : Exponent) :
    (m.optionElim i).weight (underlyingWeight d)=i+d*m ordinate := by
  unfold underlyingWeight
  rw [Finsupp.weight_optionElim, one_mul]
  congr 1
  conv_lhs => rw [← Finsupp.optionElim_some m]
  rw [Finsupp.weight_optionElim]
  simp [Finsupp.weight_apply]
private theorem coeff_split {F : Type*} [Field F] (Q : Curve (Polynomial F)) (m : Exponent) (i : ℕ) :
    ((MvPolynomial.optionEquivRight F Index).symm Q).coeff (m.optionElim i) =
      (Q.coeff m).coeff i := by
  rw [← MvPolynomial.optionEquivRight_coeff_coeff,
    AlgEquiv.apply_symm_apply]
theorem coeff_height {F : Type*} [Field F] (d : ℕ) (Q : Curve (Polynomial F)) (m : Exponent)
    (nz : Q.coeff m≠0) : (Q.coeff m).natDegree+d*m ordinate≤height d Q := by
  have pos : m.optionElim (Q.coeff m).natDegree ∈
      ((MvPolynomial.optionEquivRight F Index).symm Q).support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [coeff_split,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr nz
  have bound := MvPolynomial.le_weightedTotalDegree (underlyingWeight d) pos
  rwa [weight_exp] at bound
theorem height_lt_of_coeff {F : Type*} [Field F] {d W : ℕ} (positive : 0<W) (Q : Curve (Polynomial F))
    (caps : ∀ m, Q.coeff m≠0 → (Q.coeff m).natDegree+d*m ordinate<W) :
    height d Q<W := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt positive (by decide : 0 < (1 : ℕ)))
  unfold height MvPolynomial.weightedTotalDegree
  apply Finset.sup_le
  intro m hm
  rw [← Finsupp.optionElim_some m] at hm ⊢
  rw [weight_exp]
  have hn := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_split] at hn
  have hi := Polynomial.le_natDegree_of_ne_zero hn
  have hc := caps m.some (fun z => hn (by rw [z,Polynomial.coeff_zero]))
  have h := (Nat.add_le_add_right hi _).trans_lt hc
  omega
def packed {F : Type*} [Field F] {a b d W : ℕ}
    (v : HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W) :
    Curve (Polynomial F) := ∑ m : Slots a b, MvPolynomial.monomial (exponent m) (v m : (Polynomial F))
def packLinear (F : Type*) [Field F] (a b d W : ℕ) :
    HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W →ₗ[F] Curve (Polynomial F) where
  toFun := packed
  map_add' v u := by
    simp only [packed,Pi.add_apply,Submodule.coe_add,map_add,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [packed,Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply,
      Finset.smul_sum,MvPolynomial.smul_monomial]
@[simp] theorem coeff_pack {F : Type*} [Field F] {a b d W : ℕ}
    (v : HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W)
    (m : Slots a b) :
    (packLinear F a b d W v).coeff (exponent m)=(v m : (Polynomial F)) := by
  classical
  change (packed v).coeff (exponent m)=_
  rw [packed,MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
  · simp
  · intro j _ ne
    rw [MvPolynomial.coeff_monomial, if_neg (exponent_injective.ne ne)]
private theorem coeff_pack_other {F : Type*} [Field F] {a b d W : ℕ}
    (v : HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W)
    {m : Exponent} (no : ∀ j : Slots a b, exponent j≠m) :
    (packLinear F a b d W v).coeff m=0 := by
  change (packed v).coeff m=0
  rw [packed,MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero (fun j _ => by rw [MvPolynomial.coeff_monomial, if_neg (no j)])
theorem pack_injective {F : Type*} [Field F] (a b d W : ℕ) :
    Function.Injective (packLinear F a b d W) := by
  intro v w eq
  funext i
  apply Subtype.ext
  rw [← coeff_pack v i,← coeff_pack w i,eq]
theorem pack_box {F : Type*} [Field F] {a b d W : ℕ}
    (v : HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W) :
    packLinear F a b d W v∈Box (Polynomial F) a b := by
  classical
  change ∀ m∈(packed v).support,m∈Exponents a b
  intro m pm
  by_contra hm
  have no (j : Slots a b) : exponent j≠m := by
    intro e
    apply hm
    rw [← e]
    exact ⟨by simpa only [exponent_y] using Nat.le_of_lt_succ j.1.isLt,
      by simpa only [exponent_z] using Nat.le_of_lt_succ j.2.isLt⟩
  exact MvPolynomial.mem_support_iff.mp pm (coeff_pack_other v no)
theorem pack_height {F : Type*} [Field F] {a b d W : ℕ} (positive : 0<W)
    (v : HeightCompression.Coeffs F (fun m : Slots a b => columnWeight d m) W) :
    height d (packLinear F a b d W v)<W := by
  apply height_lt_of_coeff positive
  intro m nz
  have fit : m∈Exponents a b := (pack_box v) (MvPolynomial.mem_support_iff.mpr nz)
  obtain ⟨j,rfl⟩ := exponent_exhaustive fit
  rw [coeff_pack] at nz ⊢
  rw [exponent_y]
  have hc := (Polynomial.natDegree_lt_iff_degree_lt nz).mpr (mem_degreeLT.mp (v j).property)
  change (v j : (Polynomial F)).natDegree < W-d*j.1.val at hc
  omega
theorem represented {F : Type*} [Field F] {a b d W : ℕ}
    (Q : Curve (Polynomial F)) (box : Q∈Box (Polynomial F) a b) (cap : height d Q<W) :
    ∃ v, packLinear F a b d W v=Q := by
  classical
  let v (j : Slots a b) : degreeLT F (W-columnWeight d j) :=
    ⟨Q.coeff (exponent j),by
      by_cases h : Q.coeff (exponent j)=0
      · rw [h]; exact Submodule.zero_mem _
      apply mem_degreeLT.mpr
      apply (Polynomial.natDegree_lt_iff_degree_lt h).mp
      have le := (coeff_height d Q (exponent j) h).trans_lt cap
      rw [exponent_y] at le
      change _ < W-d*j.1.val
      omega⟩
  refine ⟨v,?_⟩
  ext m
  by_cases hz : Q.coeff m=0
  · by_cases hi : ∃ j : Slots a b, exponent j=m
    · obtain ⟨j,rfl⟩ := hi
      rw [coeff_pack]
    · rw [coeff_pack_other v (fun j hj => hi ⟨j,hj⟩), hz]
  · obtain ⟨j,rfl⟩ := exponent_exhaustive (box (MvPolynomial.mem_support_iff.mpr hz))
    rw [coeff_pack]
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionBox
section Merged_R6960RetainedCompressionRelations
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Matrix Finset
open scoped BigOperators Polynomial Matrix
def evaluate {F : Type*} [Field F] (z : F) (S : (Polynomial F)) : Curve (Polynomial F) →+* (Polynomial F) :=
  MvPolynomial.eval (fun j : Index => j.elim S (fun _ => C z))
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionRelations
section Merged_R6960RetainedCompressionCut
set_option maxRecDepth 15000
set_option maxHeartbeats 2300000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Finset
open K1_14 (L)
open CurvatureSquares (Ordinate zView coeff_swap)
open scoped Polynomial
private def raw {A : Type*} [CommSemiring A] : Curve A ≃+* Polynomial (Polynomial A) :=
  (MvPolynomial.optionEquivLeft A PUnit).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv A PUnit).toRingEquiv)
def view : Curve (Polynomial L) ≃+* Ordinate :=
  raw.trans (Polynomial.mapEquiv Bivariate.swap.toRingEquiv)
private theorem raw_y {A : Type*} [CommSemiring A] (Q : Curve A) :
    (raw Q).natDegree=Q.degreeOf ordinate := by
  change (((MvPolynomial.optionEquivLeft A PUnit Q).map
    (MvPolynomial.uniqueAlgEquiv A PUnit).toRingHom).natDegree)=_
  trans (MvPolynomial.optionEquivLeft A PUnit Q).natDegree
  · exact natDegree_map_eq_of_injective
      (f := (MvPolynomial.uniqueAlgEquiv A PUnit).toRingHom)
      (MvPolynomial.uniqueAlgEquiv A PUnit).injective _
  · exact MvPolynomial.natDegree_optionEquivLeft A Q
theorem view_y (Q : Curve (Polynomial L)) : (view Q).natDegree=Q.degreeOf ordinate := by
  change (((raw Q).map Bivariate.swap.toRingHom).natDegree)=_
  exact (natDegree_map_eq_of_injective (f:=Bivariate.swap.toRingHom)
    Bivariate.swap.injective _).trans (raw_y Q)
private theorem coeff_raw {A : Type*} [CommSemiring A] (Q : Curve A) (i j : ℕ) :
    ((raw Q).coeff i).coeff j =
      Q.coeff ((Finsupp.single (PUnit.unit : PUnit) j).optionElim i) := by
  change (((MvPolynomial.optionEquivLeft A PUnit Q).map
    (MvPolynomial.uniqueAlgEquiv A PUnit).toRingHom).coeff i).coeff j=_
  rw [coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv A PUnit)
    ((MvPolynomial.optionEquivLeft A PUnit Q).coeff i)).coeff j = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv,MvPolynomial.optionEquivLeft_coeff_coeff]
private theorem raw_seed {A : Type*} [CommSemiring A] (Q : Curve A) (i : ℕ) :
    ((raw Q).coeff i).natDegree≤Q.degreeOf parameter := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_raw]
  by_contra nz
  have deg := MvPolynomial.le_degreeOf_of_mem_support parameter (MvPolynomial.mem_support_iff.mpr nz)
  simp [parameter] at deg
  exact (not_lt_of_ge (show j ≤ Q.degreeOf parameter from deg)) hj
theorem view_z (Q : Curve (Polynomial L)) : (zView (view Q)).natDegree=Q.degreeOf parameter := by
  have swap_twice : (view Q).map Bivariate.swap.toRingHom=raw Q := by
    apply Polynomial.ext
    intro i
    change (((raw Q).map Bivariate.swap.toRingHom).map Bivariate.swap.toRingHom).coeff i=_
    rw [coeff_map,coeff_map]
    exact Bivariate.swap_swap_apply _
  change (Bivariate.swap ((view Q).map Bivariate.swap.toRingHom)).natDegree=_
  rw [swap_twice]
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    apply Polynomial.ext
    intro i
    rw [coeff_swap,coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt ((raw_seed Q i).trans_lt hj)
  · apply MvPolynomial.degreeOf_le_iff.mpr
    intro m hm
    let i := m ordinate
    let j := m parameter
    have same : (Finsupp.single (PUnit.unit : PUnit) j).optionElim i=m := by
      ext k
      cases k with
      | none => simp [i,ordinate]
      | some l => cases l; simp [j,parameter]
    have h := MvPolynomial.mem_support_iff.mp hm
    rw [← same, ← coeff_raw, ← coeff_swap] at h
    have term : ((Bivariate.swap (raw Q)).coeff j)≠0 := fun hzero => h (by rw [hzero,coeff_zero])
    exact Polynomial.le_natDegree_of_ne_zero term
theorem abscissa_coeff_height (Q : Curve (Polynomial L)) (d i : ℕ)
    (nz : (view Q).coeff i≠0) :
    ((view Q).coeff i).natDegree+d*i≤height d Q := by
  let n := ((view Q).coeff i).natDegree
  have nonzero : ((view Q).coeff i).coeff n≠0 := by
    change ((view Q).coeff i).leadingCoeff≠0
    exact leadingCoeff_ne_zero.mpr nz
  obtain ⟨j,hj⟩ := Polynomial.support_nonempty.mpr nonzero
  have term := Polynomial.mem_support_iff.mp hj
  change (((((raw Q).map Bivariate.swap.toRingHom).coeff i).coeff n).coeff j)≠0 at term
  rw [coeff_map] at term
  change ((Bivariate.swap ((raw Q).coeff i)).coeff n).coeff j≠0 at term
  rw [coeff_swap,coeff_raw] at term
  have cap := coeff_height d Q ((Finsupp.single (PUnit.unit : PUnit) j).optionElim i)
    (fun zero => term (by rw [zero,Polynomial.coeff_zero]))
  rw [Finsupp.optionElim_apply_none] at cap
  exact (Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero term) _).trans cap
theorem abscissa_le_height (Q : Curve (Polynomial L)) (d : ℕ) :
    (CurvatureSquares.xView (view Q)).natDegree≤height d Q := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  ext i j
  change (((Bivariate.swap (view Q)).coeff n).coeff i).coeff j=0
  rw [coeff_swap]
  change ((((raw Q).map Bivariate.swap.toRingHom).coeff i).coeff n).coeff j=0
  rw [coeff_map]
  change ((Bivariate.swap ((raw Q).coeff i)).coeff n).coeff j=0
  rw [coeff_swap,coeff_raw]
  by_cases zero : Q.coeff ((Finsupp.single (PUnit.unit : PUnit) j).optionElim i)=0
  · simp [zero]
  apply coeff_eq_zero_of_natDegree_lt
  have h := coeff_height d Q _ zero
  omega
private theorem eval_raw {F : Type*} [Field F] (z : F) (S : (Polynomial F)) (Q : Curve (Polynomial F)) :
    evaluate z S Q=((raw Q).map (evalRingHom (C z))).eval S := by
  rw [evaluate,MvPolynomial.optionEquivLeft_elim_eval]
  change ((MvPolynomial.optionEquivLeft (Polynomial F) PUnit Q).map (MvPolynomial.eval (fun _=>C z))).eval S =
    ((((MvPolynomial.optionEquivLeft (Polynomial F) PUnit Q).map
      (MvPolynomial.uniqueAlgEquiv (Polynomial F) PUnit).toRingHom).map (evalRingHom (C z)))).eval S
  rw [Polynomial.map_map]
  congr 2
  apply RingHom.ext
  intro a
  change MvPolynomial.eval (fun _ : PUnit => C z) a =
    (((MvPolynomial.uniqueAlgEquiv (Polynomial F) PUnit) a : Polynomial (Polynomial F))).eval (C z)
  exact (MvPolynomial.eval₂_const_uniqueAlgEquiv (φ:=RingHom.id (Polynomial F)) (f:=a) (a:=C z)).symm
theorem evaluate_view (z : L) (S : (Polynomial L)) (Q : Curve (Polynomial L)) :
    evaluate z S Q=(specialize (view Q) z).eval S := by
  rw [eval_raw]
  apply congrArg (fun E : Polynomial (Polynomial L) => E.eval S)
  apply Polynomial.ext
  intro i
  change ((raw Q).map (evalRingHom (C z))).coeff i =
    (((raw Q).map Bivariate.swap.toRingHom).map (mapRingHom (evalRingHom z))).coeff i
  rw [coeff_map,coeff_map,coeff_map]
  have eq := eval_swap (Bivariate.swap ((raw Q).coeff i)) z
  rw [Bivariate.swap_swap_apply] at eq
  exact eq
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionCut
section Merged_R6960RetainedCompressionPureNodes
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Finset
open K1 (K I node)
open K1_14 (L liftPoly)
open CurvatureSquares (Ordinate zView coeff_caps)
open RetainedShortening (Word)
open scoped Polynomial
open CurvatureSquares (node_eval node_height node_ne root_count)
private abbrev embed := algebraMap K L
def atNode (P : Ordinate) (i : I) : Polynomial (Polynomial L) :=
  P.map (evalRingHom (C (embed (node i))))
def PureNodes (w : I → K) (P : Ordinate) : Prop :=
  ∀ i, (atNode P i).eval (C (embed (w i))) = 0 →
    atNode P i = C (atNode P i).leadingCoeff * (Polynomial.X-C (C (embed (w i))))^P.natDegree
end
end Lower6960.RetainedCompression
end Merged_R6960RetainedCompressionPureNodes
end

section
set_option maxRecDepth 15000
set_option maxHeartbeats 2200000
namespace Lower6960.RetainedCompression
noncomputable section
open Polynomial Matrix Finset
open K1_14 (L)
open scoped Polynomial BigOperators
private theorem resultant_weighted_add_le {R : Type*} [CommRing R]
    (P Q : Polynomial (Polynomial R)) (m n a b d : ℕ)
    (hp : ∀ i≤m, (P.coeff i).natDegree+d*i≤a)
    (hq : ∀ i≤n, (Q.coeff i).natDegree+d*i≤b) :
    (resultant P Q m n).natDegree+d*(m*n)≤n*a+m*b := by
  classical
  let M := sylvester P Q m n
  let w : Fin (m+n) → ℕ := Fin.addCases (fun j : Fin m => b+d*j.val)
    (fun j : Fin n => a+d*j.val)
  have entry (σ : Equiv.Perm (Fin (m+n))) (i : Fin (m+n)) (ne : M (σ i) i≠0) :
      (M (σ i) i).natDegree+d*(σ i).val≤w i := by
    cases i using Fin.addCases with
    | left j =>
      have eq : M (σ (j.castAdd n)) (j.castAdd n) =
          if (σ (j.castAdd n)).val ∈ Set.Icc j.val (j.val+n) then
            Q.coeff ((σ (j.castAdd n)).val-j.val) else 0 := by simp [M,sylvester]
      rw [eq] at ne ⊢
      split_ifs at ne ⊢ with h
      · have low : j.val≤(σ (j.castAdd n)).val := h.1
        have small : (σ (j.castAdd n)).val-j.val≤n := by have := h.2; omega
        have c := hq _ small
        have step : d*((σ (j.castAdd n)).val-j.val)+d*j.val=d*(σ (j.castAdd n)).val := by
          rw [← Nat.mul_add,Nat.sub_add_cancel low]
        simp only [w,Fin.addCases_left]
        omega
      · exact (ne rfl).elim
    | right j =>
      have eq : M (σ (j.natAdd m)) (j.natAdd m) =
          if (σ (j.natAdd m)).val ∈ Set.Icc j.val (j.val+m) then
            P.coeff ((σ (j.natAdd m)).val-j.val) else 0 := by simp [M,sylvester]
      rw [eq] at ne ⊢
      split_ifs at ne ⊢ with h
      · have low : j.val≤(σ (j.natAdd m)).val := h.1
        have small : (σ (j.natAdd m)).val-j.val≤m := by have := h.2; omega
        have c := hp _ small
        have step : d*((σ (j.natAdd m)).val-j.val)+d*j.val=d*(σ (j.natAdd m)).val := by
          rw [← Nat.mul_add,Nat.sub_add_cancel low]
        simp only [w,Fin.addCases_right]
        omega
      · exact (ne rfl).elim
  let s := (∑ j : Fin m, d*j.val) + ∑ j : Fin n, d*j.val
  have ws : ∑ i,w i = n*a+m*b+s := by
    simp only [w,s,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,Finset.sum_add_distrib,
      Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    ring
  have pos : d*(m*n)≤n*a+m*b := by
    have h : d*m≤a := (Nat.le_add_left ..).trans (hp m le_rfl)
    calc
      _ = (d*m)*n := by ring
      _ ≤ a*n := Nat.mul_le_mul_right n h
      _ ≤ _ := by rw [Nat.mul_comm a n]; exact Nat.le_add_right ..
  have idx : (∑ i : Fin (m+n), d*i.val)=d*(m*n)+s := by
    simp only [s,Fin.sum_univ_add,Fin.val_castAdd,Fin.val_natAdd,Nat.mul_add,
      Finset.sum_add_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    ring
  have terms (σ : Equiv.Perm (Fin (m+n))) :
      (Equiv.Perm.sign σ • ∏ i, M (σ i) i).natDegree≤n*a+m*b-d*(m*n) := by
    apply (Polynomial.natDegree_smul_le _ _).trans
    by_cases exists_zero : ∃ i, M (σ i) i=0
    · obtain ⟨i,h⟩ := exists_zero
      have zero : (∏ j : Fin (m+n), M (σ j) j)=0 :=
        Finset.prod_eq_zero (f := fun j => M (σ j) j) (Finset.mem_univ i) h
      rw [zero,natDegree_zero]
      exact Nat.zero_le _
    · push Not at exists_zero
      have bound := natDegree_prod_le Finset.univ (fun i=>M (σ i) i)
      have sum : (∑ i, ((M (σ i) i).natDegree+d*(σ i).val))≤∑ i,w i :=
        Finset.sum_le_sum (fun i _ => entry σ i (exists_zero i))
      have perm : (∑ i, d*(σ i).val) = ∑ i : Fin (m+n), d*i.val :=
        Equiv.sum_comp σ (fun i=>d*i.val)
      rw [Finset.sum_add_distrib,perm,ws,idx] at sum
      omega
  have det := natDegree_sum_le_of_forall_le (Finset.univ : Finset (Equiv.Perm (Fin (m+n)))) _
    (fun σ _ => terms σ)
  rw [← Matrix.det_apply] at det
  change M.det.natDegree+d*(m*n)≤_
  omega
theorem derivative_weighted_add_le {R : Type*} [CommRing R]
    (P : Polynomial (Polynomial R)) (e H d : ℕ) (he : 0<e)
    (cap : ∀ i≤e,(P.coeff i).natDegree+d*i≤H) :
    (P.resultant P.derivative e (e-1)).natDegree+d*e^2≤(2*e-1)*H := by
  have dh : d≤H := by have h := cap 1 he; simp at h; omega
  have der (i : ℕ) (hi : i≤e-1) :
      (P.derivative.coeff i).natDegree+d*i≤H-d := by
    have h := cap (i+1) (by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    have q := Polynomial.coeff_derivative_natDegree_le P i
    omega
  have bound := resultant_weighted_add_le P P.derivative e (e-1) H (H-d) d cap der
  have sum : (e-1)*H+e*(H-d)+e*d=(2*e-1)*H := by
    rw [add_assoc,← Nat.mul_add e (H-d) d,Nat.sub_add_cancel dh,← add_mul]
    have same : e-1+e=2*e-1 := by omega
    rw [same]
  have quad : d*(e*(e-1))+e*d=d*e^2 := by
    have delta : e-1+1=e := Nat.sub_add_cancel he
    calc
      _ = d*e*(e-1+1) := by ring
      _ = _ := by rw [delta]; ring
  have h := Nat.add_le_add_right bound (e*d)
  rw [sum,add_assoc,quad] at h
  exact h
end
end Lower6960.RetainedCompression
end
