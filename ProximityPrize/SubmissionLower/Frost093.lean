import ProximityPrize.SubmissionLower.Frost090
import ProximityPrize.SubmissionLower.Arc005
import ProximityPrize.SubmissionLower.Sky023
import ProximityPrize.SubmissionLower.Arc006
import ProximityPrize.SubmissionLower.Sky049

section PackFrost091
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewConvolution71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical Pointwise
variable {R : Type} [CommRing R]
  {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
def rows (q : ℕ → R) (n : ℕ) := Ideal.span (q '' (Set.Iio n))
theorem row_mem (q : ℕ → R) (hi : i < n) : q i ∈ rows q n :=
  Ideal.subset_span ⟨i,hi,rfl⟩
theorem rows_le (hh : ∀ i,h i ∈ D) (n : ℕ) : rows h n ≤ D := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  exact hh i
theorem rows_zero (q : ℕ → R) : rows q 0 = ⊥ := by
  simp [rows]
def convolution (q h : ℕ → R) (n : ℕ) := ∑ i ∈ range (n+1),q i*h (n-i)
theorem edge (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hc : convolution q h (i+j) ∈ C) :
    q i*h j ∈ C ⊔ rows q i * D ⊔ J * rows h j := by
  let A := C ⊔ rows q i * D ⊔ J * rows h j
  have hs : ∑ a ∈ (range (i+j+1)).erase i,q a*h (i+j-a) ∈ A := by
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    have hm := mem_range.mp ha
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_mul
        (row_mem q hl) (hh _)))
    · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (row_mem h (by omega)))
  have hu : convolution q h (i+j) ∈ A := Ideal.mem_sup_left (Ideal.mem_sup_left hc)
  rw [convolution,←sum_erase_add _ _ (show i ∈ range (i+j+1) from mem_range.mpr (by omega)),
    Nat.add_sub_cancel_left] at hu
  exact (add_mem_cancel_left hs).mp hu
theorem row_product (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hc : convolution q h (i+j) ∈ C) :
    rows q (i+1)*rows h (j+1) ≤ C ⊔ rows q i * D ⊔ J * rows h j := by
  change Submodule.span R (q '' (Set.Iio _)) * Submodule.span R (h '' (Set.Iio _)) ≤ _
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  change a < i+1 at ha
  change b < j+1 at hb
  by_cases h1 : a = i
  · subst a
    by_cases h2 : b = j
    · subst b
      exact edge hq hh hc
    · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (row_mem h (by omega)))
  · exact Ideal.mem_sup_left (Ideal.mem_sup_right
      (Ideal.mul_mem_mul (row_mem q (by omega)) (hh _)))
end Dew71
end
end

/- AtlasDewRowKill71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical Pointwise
variable {R : Type} [CommRing R]
  {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
theorem Kills.extend (hA : A ≤ J) (hD : D ≤ «Z» ⊔ F) (hF : J*F ≤ C)
    (h : Kills J C A «Z») : Kills J C A D := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,(Ideal.mul_mono le_rfl hD).trans ?_⟩
  rw [Ideal.mul_sup]
  refine sup_le hr ?_
  have hh := Ideal.mul_mono (Ideal.pow_right_mono hA (r+1)) (le_refl F)
  rw [pow_succ' J,mul_right_comm J] at hh
  exact hh.trans (Ideal.mul_mono hF le_rfl)
theorem rows_kill (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hd : D ≤ rows h m ⊔ F) (hf : J*F ≤ C)
    (hc : ∀ i<n,∀ j<m,convolution q h (i+j) ∈ C) :
    Kills J C (rows q n) D := by
  induction n with
  | zero => rw [rows_zero];exact Kills.bot ..
  | succ n ih =>
    have hN := ih (fun i hi => hc i (by omega))
    apply Kills.fold (rows_le hq _) (rows_le hq _) _ hN
    apply Kills.extend (rows_le hq _) hd (hf.trans le_sup_left)
    suffices ∀ j ≤ m,Kills J (C ⊔ rows q n*D) (rows q (n+1)) (rows h j)
        from this m le_rfl
    intro j hj
    induction j with
    | zero => rw [rows_zero];exact Kills.zero ..
    | succ j ih =>
      exact Kills.row (rows_le hq _) (row_product hq hh (hc _ (by omega) _ hj))
        (ih (by omega))
end Dew71
end
end

/- AtlasDewContactPoint71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {Q H : ℕ → MvPolynomial σ E}
theorem contact_point (hq : ∀ i,Q i ∈ J) (hh : ∀ i,H i ∈ D)
    (hd : D ≤ rows H 4 ⊔ (P ⊔ D^2)) (hj : J ≤ P ⊔ rows Q n ⊔ D*J)
    (hi : I ≤ P ⊔ D*J)
    (hc : ∀ i<n,∀ j<4,convolution Q H (i+j) ∈ P ⊔ I ⊔ D^2*J) :
    ∃ l : ℕ, LocalGen P D (D*J^(l+1)) (I*J^l) := by
  have hf : J*(P ⊔ D^2) ≤ P ⊔ I ⊔ D^2*J := by
    rw [Ideal.mul_sup,mul_comm J (D^2)]
    exact sup_le_sup (Ideal.mul_le_right.trans le_sup_left) le_rfl
  obtain ⟨l,hl⟩ := rows_kill hq hh hd hf hc
  have hgen : LocalGen P D J (rows Q n) :=
    ⟨hj,(rows_le hq _).trans le_sup_right⟩
  have he := (hgen.pow (l+1)).left D
  rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc (D^2),←pow_succ',sq D,
    mul_assoc D,mul_comm _ D] at hl
  refine ⟨l,?_,?_⟩
  · refine he.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) le_sup_right)
    exact hl.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) le_rfl)
  · have hv := below_mul hi (J^l)
    rw [mul_comm _ I,mul_left_comm _ D,←pow_succ] at hv
    exact hv
end Dew71
end
end

/- AtlasDewEvalCoeff71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}
variable {p q : Polynomial (MvPolynomial σ E)} {w : Polynomial E}
  {i : ℕ} {c : E} {φ : MvPolynomial σ E →+* E} {m : ℕ}
theorem eval_in_space (h : ∀ i,p.coeff i ∈ V) (c : E) :
    eval (MvPolynomial.C c) p ∈ V := by
  rw [eval_eq_sum_range]
  apply Submodule.sum_mem
  intro j _
  rw [←map_pow,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
  exact V.smul_mem _ (h _)
theorem eval_in_ideal (h : ∀ i,p.coeff i ∈ J) (c : E) :
    eval (MvPolynomial.C c) p ∈ J := by
  rw [eval_eq_sum_range]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (h _)
theorem eval_generates {κ : Type} {a : κ → E} {s : Finset κ}
    (ha : Function.Injective a) (hs : p.natDegree < s.card) (i : ℕ) :
    p.coeff i ∈ siteIdeal (fun j => eval (MvPolynomial.C (a j)) p) s := by
  let W := (siteIdeal (fun j => eval (MvPolynomial.C (a j)) p) s).restrictScalars E
  change p.coeff i ∈ W
  by_contra hi
  obtain ⟨L,hL,hL'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
  let Q := ofFn s.card (fun j => L (p.coeff j))
  have hQ : Q.natDegree < s.card := ofFn_natDegree_lt (by omega) _
  have hco (j : ℕ) (hj : j < s.card) : Q.coeff j = L (p.coeff j) :=
    ofFn_coeff_eq_val_of_lt _ hj
  have hv (j : κ) (hj : j ∈ s) : eval (a j) Q = 0 := by
    have hx : eval (MvPolynomial.C (a j)) p ∈ W := Ideal.subset_span ⟨j,hj,rfl⟩
    have he : L (eval (MvPolynomial.C (a j)) p) = 0 := by
      rw [←Submodule.mem_bot (R:=E),←hL']
      exact Submodule.mem_map.mpr ⟨_,hx,rfl⟩
    rw [eval_eq_sum_range' hs,map_sum] at he
    rw [eval_eq_sum_range' hQ,←he]
    apply sum_congr rfl
    intro l hl
    rw [hco l (mem_range.mp hl),←map_pow,mul_comm (p.coeff _),
      ←MvPolynomial.algebraMap_eq,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have hne : Q ≠ 0 := by
    intro he
    apply hL
    have hi' : i < s.card := by
      by_contra! h
      exact hL (by rw [coeff_eq_zero_of_natDegree_lt (hs.trans_le h),map_zero])
    rw [←hco i hi',he,coeff_zero]
  exact hQ.not_ge (card_le_natDegree_of_injOn_of_eval_eq_zero hne ha.injOn hv)
theorem convolution_coeff {R : Type} [CommRing R] (P Q : Polynomial R) (i : ℕ) :
    (P*Q).coeff i = convolution P.coeff Q.coeff i := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl
end Dew71
end
end

/- AtlasDewPalette71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}
variable {p q : Polynomial (MvPolynomial σ E)} {w : Polynomial E}
  {i : ℕ} {c : E} {φ : MvPolynomial σ E →+* E} {m : ℕ}
def pool (p q : Polynomial (MvPolynomial σ E)) :=
  Submodule.span E (Set.range p.coeff ∪ Set.range q.coeff)
def wrong (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :=
  p-q*w.map MvPolynomial.C
def palette (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :=
  Submodule.span E (Set.range (wrong p q w).coeff)
theorem pool_left (p q : Polynomial (MvPolynomial σ E)) (i : ℕ) :
    p.coeff i ∈ pool p q := Submodule.subset_span (Or.inl ⟨i,rfl⟩)
theorem pool_right (p q : Polynomial (MvPolynomial σ E)) (i : ℕ) :
    q.coeff i ∈ pool p q := Submodule.subset_span (Or.inr ⟨i,rfl⟩)
theorem wrong_mem (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) (i : ℕ) :
    (wrong p q w).coeff i ∈ pool p q := by
  rw [wrong,coeff_sub,coeff_mul]
  apply sub_mem (pool_left _ _ _)
  apply Submodule.sum_mem
  intro a _
  rw [coeff_map,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
  exact (pool p q).smul_mem _ (pool_right _ _ _)
theorem wrong_sub (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :
    palette p q w ≤ pool p q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact wrong_mem p q w i
theorem palette_le {w : Polynomial E} :
    forms (palette p q w) ≤ J ↔ ∀ i,(wrong p q w).coeff i ∈ J := by
  rw [palette,forms_span,Ideal.span_le,Set.range_subset_iff]
  rfl
theorem pool_generate (hp : ∀ i,(wrong p q w).coeff i ∈ J)
    (hq : ∀ i,q.coeff i ∈ A) : forms (pool p q) ≤ J ⊔ A := by
  rw [pool,forms_span,Ideal.span_le,Set.union_subset_iff,Set.range_subset_iff,Set.range_subset_iff]
  refine ⟨fun i => ?_,fun i => Ideal.mem_sup_right (hq i)⟩
  refine Submodule.mem_sup.mpr ⟨_,hp i, (q*w.map MvPolynomial.C).coeff i,?_,?_⟩
  · rw [coeff_mul]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hq _)
  · rw [wrong,coeff_sub,sub_add_cancel]
theorem pool_residue (hp : ∀ i,(wrong p q w).coeff i ∈ P ⊔ D*forms (pool p q))
    (hq : ∀ i,q.coeff i ∈ A) : forms (pool p q) ≤ P ⊔ A ⊔ D*forms (pool p q) := by
  rw [sup_right_comm]
  exact pool_generate hp hq
end Dew71
end
end

/- AtlasDewLocalData71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}
variable {p q : Polynomial (MvPolynomial σ E)} {w : Polynomial E}
  {i : ℕ} {c : E} {φ : MvPolynomial σ E →+* E} {m : ℕ}
variable {L : MvPolynomial σ E} {H : ℕ → MvPolynomial σ E}
structure LocalData (P : Ideal (MvPolynomial σ E)) (x : σ → E)
    (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E)
    (L : MvPolynomial σ E) (H : ℕ → MvPolynomial σ E) (n : ℕ) : Prop where
  small : q.natDegree ≤ 106531
  bound : (wrong p q w).natDegree < n
  long : 106535 ≤ n
  live : MvPolynomial.eval x L ≠ 0
  vanish : ∀ i,H i ∈ thick x 1
  cover : thick x 1 ≤ rows H 4 ⊔ (P ⊔ (thick x 1)^2)
  clear : ∀ i<n,L*(wrong p q w).coeff i - convolution q.coeff H i ∈ P
theorem cancel_at (hL : MvPolynomial.eval x L ≠ 0)
    (hg : g ∈ J) (he : L*g ∈ P ⊔ thick x 1 * J) :
    g ∈ P ⊔ thick x 1 * J := by
  let c : MvPolynomial σ E := MvPolynomial.C ((MvPolynomial.eval x L)⁻¹)
  have hc : 1-c*L ∈ thick x 1 := by
    rw [thick_one,MvPolynomial.aeval_eq_eval]
    simp [c,hL]
  have hh := add_mem (Ideal.mul_mem_left _ c he)
    (Ideal.mem_sup_right (Ideal.mul_mem_mul hc hg))
  rwa [sub_mul,one_mul,mul_assoc,add_comm,sub_add_cancel] at hh
section
variable (h : LocalData P x p q w L H n)
include h
theorem LocalData.inside (i : ℕ) :
    (wrong p q w).coeff i ∈ P ⊔ thick x 1 * forms (pool p q) := by
  by_cases hi : i<n
  · apply cancel_at h.live (forms_mem (wrong_mem p q w i))
    have hc : convolution q.coeff H i ∈ thick x 1 * forms (pool p q) := by
      rw [mul_comm]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul
        (forms_mem (pool_right p q j)) (h.vanish _)
    exact Submodule.mem_sup.mpr ⟨_,h.clear i hi,_,hc,sub_add_cancel _ _⟩
  rw [coeff_eq_zero_of_natDegree_lt (h.bound.trans_le (le_of_not_gt hi))]
  exact zero_mem _
theorem LocalData.point :
    ∃ l U,U ≤ pool p q ∧ LocalGen P (thick x 1)
      (thick x 1*forms (pool p q)^(l+1)) (forms U*forms (pool p q)^l) := by
  have hr (i : ℕ) : q.coeff i ∈ rows q.coeff 106532 := by
    by_cases hi : i < 106532
    · exact row_mem _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by have := h.small;omega)]
    exact zero_mem _
  have hh := pool_residue h.inside hr
  obtain ⟨l,hl⟩ := contact_point (fun i => forms_mem (pool_right p q i))
    h.vanish h.cover hh (palette_le.mpr h.inside)
    (fun i hi j hj => by
      have ht : i+j<n := by have := h.long;omega
      apply Ideal.mem_sup_left
      have hm : (wrong p q w).coeff (i+j) ∈ forms (palette p q w) :=
        forms_mem (Submodule.subset_span ⟨_,rfl⟩)
      have he : L*(wrong p q w).coeff (i+j) - (L*(wrong p q w).coeff (i+j)-convolution q.coeff H (i+j)) ∈ P ⊔ forms (palette p q w) := sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ L hm))
        (Ideal.mem_sup_left (h.clear _ ht))
      rwa [sub_sub_cancel] at he)
  exact ⟨l,_,wrong_sub p q w,hl⟩
end
variable {ρ : K →+* E} {v : E}
def gridValue (ρ : K →+* E) (v : E) (q : Polynomial (MvPolynomial σ E)) (i : I) :=
  eval (MvPolynomial.C (nodeAt ρ v i)) q
theorem local_dead
    (h : LocalData P x p q (translate ρ v (f.g z)) L H n)
    (i : I) (hi : i ∈ f.misses z)
    (hc : gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ P) :
    gridValue ρ v q i ∈ P ⊔ thick x 1*forms (pool p q) := by
  let a := ρ (f.r i)-ρ (eval (P1.node i) (f.g z))
  have ha : a ≠ 0 := sub_ne_zero.mpr fun h' =>
    f.mem_misses.mp hi (ρ.injective h'.symm)
  have he := eval_in_ideal h.inside (nodeAt ρ v i)
  rw [wrong,eval_sub,eval_mul,eval_map_apply,nodeAt,translate_eval] at he
  have hh : gridValue ρ v q i * MvPolynomial.C a ∈ P ⊔ thick x 1*forms (pool p q) := by
    have ht := sub_mem he (Ideal.mem_sup_left hc)
    simp only [gridValue,nodeAt] at ht ⊢
    unfold a
    rw [map_sub MvPolynomial.C (ρ (f.r i)),mul_sub]
    rwa [sub_sub_sub_cancel_left] at ht
  have hu := Ideal.mul_mem_right (MvPolynomial.C (a⁻¹)) _ hh
  rwa [mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,mul_one] at hu
theorem local_sites (ht : T ⊆ f.labels)
    (hh : ∀ z ∈ T,∃ L H,LocalData P (u z) p q (translate ρ v (f.g z)) L H n)
    (hc : ∀ i,gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ P) :
    Sites f P (pool p q) T u (gridValue ρ v q) := by
  refine ⟨ht,fun i => eval_in_space (pool_right p q) _,?_,?_,?_⟩
  · intro z hz c hc
    obtain ⟨L,H,h⟩ := hh z hz
    have hd : q.natDegree < c.card := lt_of_le_of_lt h.small hc
    exact pool_residue h.inside (eval_generates (nodeAt_inj ρ v) hd)
  · intro z hz i hi
    obtain ⟨L,H,h⟩ := hh z hz
    exact local_dead h i hi (hc i)
  · intro z hz
    obtain ⟨L,H,h⟩ := hh z hz
    exact h.point
variable [Fintype σ] {G : Type} [Field G] {π : MvPolynomial σ E →+* G}
  {M : Motion E σ} {d : Derivation ℤ E E}
def rawError (M : Motion E σ) (d : Derivation ℤ E E) (w : Polynomial E)
    (n i : ℕ) : MvPolynomial σ E :=
  if i < n then M.D^(n-i) * M.flow d i - M.D^n * MvPolynomial.C (w.coeff i) else 0
theorem rawError_zero (hw : ∀ i<n,
    MvPolynomial.eval x (M.flow d i) = (MvPolynomial.eval x M.D)^i * w.coeff i)
    (i : ℕ) : rawError M d w n i ∈ thick x 1 := by
  unfold rawError
  split_ifs with hi
  · rw [thick_one,MvPolynomial.aeval_eq_eval,map_sub,map_mul,map_mul,map_pow,map_pow,
      MvPolynomial.eval_C,hw i hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,sub_self]
  · exact zero_mem _
theorem rawError_image (hd : π M.D ≠ 0) (w : Polynomial E)
    (i : ℕ) (hi : i < n) :
    π (rawError M d w n i) = (π M.D)^n *
      ((unwind π M.D (M.flow d) n).coeff i - π (MvPolynomial.C (w.coeff i))) := by
  rw [rawError,ite_eq_left hi,map_sub,map_mul,map_pow,map_mul,map_pow,
    unwind_coeff hd (M.flow d) _ hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,mul_sub]
theorem cleared_convolution (hd : π M.D ≠ 0) (w : Polynomial E) (i : ℕ) (hi : i < n)
    (h : π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i) :
    M.D^n * (wrong p q w).coeff i -
      convolution q.coeff (rawError M d w n) i ∈ RingHom.ker π := by
  rw [RingHom.mem_ker,map_sub,sub_eq_zero,map_mul,map_pow,wrong,coeff_sub,map_sub,h,
    convolution_coeff,convolution_coeff,convolution,convolution,convolution,map_sum,map_sum,
    ←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [map_mul,map_mul,rawError_image hd w _ (by omega : i-j<n),coeff_map,coeff_map]
  ring
structure CoveredRows (P : Ideal (MvPolynomial σ E)) (x : σ → E)
    (M : Motion E σ) (d : Derivation ℤ E E) (w : Polynomial E) (n : ℕ) : Prop where
  enough : thick x 1 ≤ rows (rawError M d w n) 4 ⊔ (P ⊔ (thick x 1)^2)
theorem at_regular (hM : M.Regular d x) (hd : π M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i * w.coeff i)
    (hc : CoveredRows (RingHom.ker π) x M d w n)
    (h : ∀ i<n,π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i)
    (hp : p.natDegree ≤ 242912) (hq : q.natDegree ≤ 106531) (hw' : w.natDegree ≤ 136576)
    (hn : 243107 < n) :
    LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n := by
  refine ⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi =>
    cleared_convolution hd w i hi (h i hi)⟩
  · have h' : (w.map (MvPolynomial.C (σ:=σ))).natDegree ≤ 136576 := (natDegree_map_le ..).trans hw'
    exact (natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (by omega))
      ((natDegree_mul_le ..).trans_lt (by omega)))
  · rw [map_pow]
    exact pow_ne_zero _ hM.unit
end Dew71
end
end

/- AtlasDewObserve71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 3) E)} {g : MvPolynomial (Fin 3) E}
  {x : Fin 3 → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → Fin 3 → E}
  {V U : Submodule E (MvPolynomial (Fin 3) E)} {z y : K} {F : I → MvPolynomial (Fin 3) E}
variable {p q : Polynomial (MvPolynomial (Fin 3) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}
variable {L : MvPolynomial (Fin 3) E} {H : ℕ → MvPolynomial (Fin 3) E}
variable {G : Type} [Field G] {π : MvPolynomial (Fin 3) E →+* G}
  {M : Motion E (Fin 3)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}
variable {δ : Derivation ℤ G G} {a₀ : Fin 3}
theorem Orbit.recovers (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (i : ℕ) (hi : i<n) :
    δ^[i] (π (MvPolynomial.X M.value)) =
      (i.factorial:G)*(unwind π M.D (M.flow d) n).coeff i := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply,coeff_zero_eq_eval_zero,unwind_value _ _ _ hi,
      Motion.flow,Nat.factorial_zero,Nat.cast_one,one_mul]
  | succ i ih =>
    have hh := Horizontal.recurrence.mp (h.horizontal hc) i (by omega)
    rw [Function.iterate_succ_apply',ih (by omega),Derivation.leibniz,
      Derivation.map_natCast,hh,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
    ring
theorem Orbit.observed (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (hi : a₀.val < n)
    (ho : π (MvPolynomial.X a₀) = δ^[a₀.val] (π (MvPolynomial.X M.value)))
    (hx : x ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hu : MvPolynomial.eval x M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i*w.coeff i) :
    offset x a₀ ∈ rows (rawError M d w n) 4 ⊔ (RingHom.ker π ⊔ (thick x 1)^2) := by
  let c := MvPolynomial.C (σ:=Fin 3) (a₀.val.factorial:E)
  let p := M.D^n * MvPolynomial.X a₀ - c*(M.D^(n-a₀.val)*M.flow d a₀.val)
  have hp : p ∈ RingHom.ker π := by
    have he : π c = (a₀.val.factorial:G) := by
      unfold c
      rw [map_natCast,map_natCast]
    rw [RingHom.mem_ker]
    unfold p
    rw [map_sub,map_mul,map_pow,map_mul,he,map_mul,map_pow,
      unwind_coeff h.denom (M.flow d) _ hi,←mul_assoc ((π M.D)^(n-a₀.val)),
      ←pow_add,Nat.sub_add_cancel hi.le,ho,h.recovers hc _ hi,sub_eq_zero]
    ring
  have hv : MvPolynomial.eval x p = 0 := by
    rw [←MvPolynomial.aeval_eq_eval];exact hx p hp
  have he : x a₀ = (a₀.val.factorial:E)*w.coeff a₀.val := by
    unfold p c at hv
    rw [map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,MvPolynomial.eval_X,
      MvPolynomial.eval_C,hw _ hi,←mul_assoc ((MvPolynomial.eval x M.D)^(n-a₀.val)),
      ←pow_add,Nat.sub_add_cancel hi.le,mul_left_comm (a₀.val.factorial:E),sub_eq_zero] at hv
    exact mul_left_cancel₀ (pow_ne_zero _ hu) hv
  rw [←sup_assoc,sq]
  apply cancel_at (L:=M.D^n) (by rw [map_pow];exact pow_ne_zero _ hu) (offset_mem _ _)
  apply Ideal.mem_sup_left
  rw [show M.D^n * offset x a₀ = c*rawError M d w n a₀.val+p by
    unfold offset p c; rw [rawError,ite_eq_left hi,he,map_mul];ring]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (row_mem _ (lt_trans a₀.isLt (by decide : 3<4)))))
    (Ideal.mem_sup_right hp)
def Sees (π : MvPolynomial (Fin 3) E →+* G) (M : Motion E (Fin 3))
    (δ : Derivation ℤ G G) (x : Fin 3 → E) : Prop :=
  ∀ A : Ideal (MvPolynomial (Fin 3) E), RingHom.ker π ≤ A → (thick x 1)^2 ≤ A →
    (∀ i : Fin 3,π (MvPolynomial.X i) = δ^[i.val] (π (MvPolynomial.X M.value)) →
      offset x i ∈ A) → thick x 1 ≤ A
theorem Orbit.covers (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (hn : 4 ≤ n)
    (hx : x ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hu : MvPolynomial.eval x M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i*w.coeff i)
    (hs : Sees π M δ x) : CoveredRows (RingHom.ker π) x M d w n :=
  ⟨hs _ (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right)
    (fun i hi => h.observed hc (i.isLt.trans_le (by omega)) hi hx hu hw)⟩
end Dew71
end
end

/- AtlasDewLiftPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 3) E)} {g : MvPolynomial (Fin 3) E}
  {x : Fin 3 → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → Fin 3 → E}
  {V U : Submodule E (MvPolynomial (Fin 3) E)} {z y : K} {F : I → MvPolynomial (Fin 3) E}
variable {p q : Polynomial (MvPolynomial (Fin 3) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}
variable {L : MvPolynomial (Fin 3) E} {H : ℕ → MvPolynomial (Fin 3) E}
variable {G : Type} [Field G] {π : MvPolynomial (Fin 3) E →+* G}
  {M : Motion E (Fin 3)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}
variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}
theorem Fractions.finite_set (h : Fractions π) (s : Finset G) :
    ∃ c : G,c ≠ 0 ∧ ∀ a ∈ s,∃ p,π p=c*a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc,hs⟩ := ih
    obtain ⟨p,q,hq,hp⟩ := h a
    obtain ⟨e,b,hb,he⟩ := h c
    refine ⟨π b*c*π q,mul_ne_zero (mul_ne_zero hb hc) hq,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨e*p,by rw [map_mul,he,hp];ring⟩
    obtain ⟨r,hr⟩ := hs x hx
    exact ⟨b*r*q,by rw [map_mul,map_mul,hr];ring⟩
theorem lift_poly (h : ∀ a ∈ A₀.support.image A₀.coeff, ∃ p, π p = c₀*a) :
    ∃ p : Polynomial (MvPolynomial (Fin 3) E), p.natDegree ≤ A₀.natDegree ∧
      p.map π = C c₀*A₀ := by
  choose! q hq using h
  let p := ∑ i ∈ A₀.support, monomial i (q (A₀.coeff i))
  refine ⟨p,?_,?_⟩
  · unfold p
    apply natDegree_sum_le_of_forall_le
    exact fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp _ hi)
  ext i
  rw [coeff_map,coeff_C_mul]
  unfold p
  rw [finsetSum_coeff]
  by_cases hi : i ∈ A₀.support
  · rw [sum_eq_single_of_mem i hi]
    · rw [coeff_monomial,Finsupp.single_apply,ite_eq_left rfl,hq _ (mem_image_of_mem _ hi)]
    · exact fun j _ hj => by rw [coeff_monomial,Finsupp.single_apply,ite_eq_right hj]
  · rw [sum_eq_zero,notMem_support_iff.mp hi,mul_zero,map_zero]
    intro j hj
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (fun he : j = i => hi (he ▸ hj))]
structure LiftsPair (π : MvPolynomial (Fin 3) E →+* G)
    (p q : Polynomial (MvPolynomial (Fin 3) E)) (A B : Polynomial G) (c : G) : Prop where
  unit : c ≠ 0
  left : p.map π = C c * A
  right : q.map π = C c * B
  psize : p.natDegree ≤ A.natDegree
  qsize : q.natDegree ≤ B.natDegree
theorem Fractions.lifts_pair (h : Fractions π) (A B : Polynomial G) :
    ∃ p q c,LiftsPair π p q A B c := by
  obtain ⟨c,hc,he⟩ := h.finite_set (A.support.image A.coeff ∪ B.support.image B.coeff)
  obtain ⟨p,hp,hp'⟩ := lift_poly (A₀:=A) (fun _ hx => he _ (mem_union_left _ hx))
  obtain ⟨q,hq,hq'⟩ := lift_poly (A₀:=B) (fun _ hx => he _ (mem_union_right _ hx))
  exact ⟨p,q,c,hc,hp',hq',hp,hq⟩
namespace Reconstruction
variable (r : Reconstruction π b ρ v M d n s)
def tp := taylor (baseMap π v) r.num
def tq := taylor (baseMap π v) r.den
theorem shifted_contact :
    Polynomial.X^n ∣ r.tp - r.tq * unwind π M.D (M.flow d) n := by
  let U := unwind π M.D (M.flow d) n
  have hh : r.tp - r.tq * U = C r.pair.A.leadingCoeff⁻¹ *
      (row π ρ v U b.P b.Q*r.pair.A + row π ρ v U b.R b.S*r.pair.B) := by
    simp only [tp,tq,num,den,Duo.mixP,Duo.mixQ,row,translate,A,B,back,
      map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
      Polynomial.map_map]
    ring
  exact hh.symm ▸ dvd_mul_of_dvd_right r.pair.contact _
theorem shifted_grid (i : I) :
    eval (baseMap π (nodeAt ρ v i)) r.tp =
      eval (baseMap π (nodeAt ρ v i)) r.tq * baseMap π (ρ (f.r i)) := by
  simp only [tp,tq,taylor_eval,nodeAt,map_sub,sub_add_cancel]
  change eval (((baseMap π).comp ρ) (P1.node i)) _ =
    eval (((baseMap π).comp ρ) (P1.node i)) _ * ((baseMap π).comp ρ) (f.r i)
  simp only [num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,eval_map_apply,
    b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
  ring
theorem lifted_contact (h : LiftsPair π p q r.tp r.tq c₀) (i : ℕ) (hi : i < n) :
    π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i := by
  have he := Polynomial.X_pow_dvd_iff.mp r.shifted_contact i hi
  rw [coeff_sub,sub_eq_zero] at he
  rw [←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]
theorem lifted_grid (h : LiftsPair π p q r.tp r.tq c₀) (i : I) :
    gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ RingHom.ker π := by
  rw [RingHom.mem_ker,map_sub,map_mul,gridValue,gridValue,←eval_map_apply,←eval_map_apply,
    h.left,h.right,eval_mul,eval_mul,eval_C]
  change c₀*eval (baseMap π (nodeAt ρ v i)) r.tp -
    c₀*eval (baseMap π (nodeAt ρ v i)) r.tq * baseMap π (ρ (f.r i)) = 0
  rw [r.shifted_grid,mul_assoc,sub_self]
theorem sites {a₀ : Fin 3} (h : LiftsPair π p q r.tp r.tq c₀)
    (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 2*f.gap) (hn : 243107 < n) :
    Sites f (RingHom.ker π) (pool p q) T u (gridValue ρ v q) := by
  have hphy := r.physical hjet.constant hjet.unit hjet.fresh (by omega : 0<n) hs
  have hp : p.natDegree ≤ 242912 := h.psize.trans (by rw [tp,natDegree_taylor];exact hphy.num)
  have hq : q.natDegree ≤ 106531 := h.qsize.trans (by rw [tq,natDegree_taylor];exact hphy.den)
  apply local_sites (n:=n) hjet.inside _ (r.lifted_grid h)
  intro z hz
  have hw := (hreg z hz).run (fun i => (translate ρ v (f.g z)).coeff i)
    (by rw [hval];exact hjet.init _ hz)
    (translated_derivative hjet.constant hjet.unit (f.g z)) hjet.char
  have ho := r.orbit.covers hjet.char (by omega : 4 ≤ n) (hx _ hz)
    (hreg z hz).unit hw (hsee _ hz)
  have hw' : (translate ρ v (f.g z)).natDegree ≤ 136576 := by
    rw [translate,natDegree_taylor]
    exact (natDegree_map_le ..).trans (f.tight (hjet.inside hz))
  exact ⟨_,_,at_regular (hreg z hz) r.orbit.denom hw ho (r.lifted_contact h) hp hq hw' hn⟩
end Reconstruction
end Dew71
end
end

/- AtlasDewWidth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 3) E)} {g : MvPolynomial (Fin 3) E}
  {x : Fin 3 → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → Fin 3 → E}
  {V U : Submodule E (MvPolynomial (Fin 3) E)} {z y : K} {F : I → MvPolynomial (Fin 3) E}
variable {p q : Polynomial (MvPolynomial (Fin 3) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}
variable {L : MvPolynomial (Fin 3) E} {H : ℕ → MvPolynomial (Fin 3) E}
variable {G : Type} [Field G] {π : MvPolynomial (Fin 3) E →+* G}
  {M : Motion E (Fin 3)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}
variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}
variable {k : Type} [Field k] [Algebra k E] [Algebra k G] [Algebra E G]
  [IsScalarTower k E G] {W : Submodule E G}
theorem coeff_rank_tower (k E : Type) [Field k] [Field E] [Algebra k E]
    [Algebra k G] [Algebra E G] [IsScalarTower k E G] (A B : Polynomial G) (n : ℕ) :
    Module.finrank E ↥(tableSpace E A B ^ n : Submodule E G) ≤ coeffRank k A B n := by
  rw [coeffRank,tableSpace,tableSpace,Submodule.span_pow,Submodule.span_pow]
  apply Submodule.finrank_span_le_finrank_span
  induction n with
  | zero => rw [pow_zero];exact Set.finite_singleton _
  | succ n ih => rw [pow_succ];exact ih.mul (finite_entries A B)
theorem powered_image
    (θ : MvPolynomial (Fin 3) E →ₐ[E] G) (c : G)
    (h : ∀ p ∈ V,c*θ p ∈ W) (n : ℕ) :
    ∀ p ∈ V^n,c^n*θ p ∈ W^n := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero] at hp
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hp
    rw [pow_zero,pow_zero,one_mul,θ.commutes]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [pow_succ,pow_succ,map_mul,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (ih _ ha) (h _ hb)
    · rw [map_add,mul_add];exact add_mem ha hb
theorem holds_mix (h : ∀ i,A₀.coeff i ∈ W)
    (v : Polynomial E) (i : ℕ) :
    ((v.map (algebraMap E G))*A₀).coeff i ∈ W := by
  rw [coeff_mul]
  apply Submodule.sum_mem
  intro j _
  rw [coeff_map,←Algebra.smul_def]
  exact W.smul_mem _ (h _)
theorem holds_taylor (h : ∀ i,A₀.coeff i ∈ W) (v : E) (i : ℕ) :
    (taylor (algebraMap E G v) A₀).coeff i ∈ W := by
  rw [taylor_coeff,eval_eq_sum_range]
  apply Submodule.sum_mem
  intro j _
  rw [hasseDeriv_coeff,←map_pow,mul_comm,←Algebra.smul_def]
  apply W.smul_mem
  rw [←map_natCast (algebraMap E G),←Algebra.smul_def]
  exact W.smul_mem _ (h _)
theorem mix_in_table (A B : Polynomial G) (p q : Polynomial K)
    (ρ : K →+* E) (v : E) (i : ℕ) :
    (taylor (algebraMap E G v)
      (p.map ((algebraMap E G).comp ρ)*A + q.map ((algebraMap E G).comp ρ)*B)).coeff i ∈
      tableSpace E A B := by
  apply holds_taylor
  intro j
  rw [coeff_add,←Polynomial.map_map,←Polynomial.map_map]
  exact add_mem (holds_mix (fun l => Submodule.subset_span (Or.inl ⟨l,rfl⟩)) _ _)
    (holds_mix (fun l => Submodule.subset_span (Or.inr ⟨l,rfl⟩)) _ _)
end Dew71
end
end

/- AtlasDewCover71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 3) E)} {g : MvPolynomial (Fin 3) E}
  {x : Fin 3 → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → Fin 3 → E}
  {V U : Submodule E (MvPolynomial (Fin 3) E)} {z y : K} {F : I → MvPolynomial (Fin 3) E}
variable {p q : Polynomial (MvPolynomial (Fin 3) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}
variable {L : MvPolynomial (Fin 3) E} {H : ℕ → MvPolynomial (Fin 3) E}
variable {G : Type} [Field G] {π : MvPolynomial (Fin 3) E →+* G}
  {M : Motion E (Fin 3)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}
variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}
section
variable {k : Type} [Field k] [Algebra k E] [Algebra k G] [Algebra E G]
  [IsScalarTower k E G] {θ : MvPolynomial (Fin 3) E →ₐ[E] G}
  {a₀ : Fin 3}
theorem Sites.cover (h : Sites f (RingHom.ker θ.toRingHom) V T u F)
    (h0 : ∃ p ∈ V,θ p ≠ 0)
    (hc : c₀ ≠ 0) (hw : ∀ p ∈ V,c₀*θ p ∈ tableSpace E A₀ B₀) :
    Covered (RingHom.ker θ.toRingHom) T u (coeffRank k A₀ B₀) := by
  obtain ⟨l,hl⟩ := h.separate
  refine ⟨l,fun t n hn => ?_⟩
  let L := (LinearMap.mul E G (c₀^n)).comp θ.toLinearMap
  have hk : LinearMap.ker L ≤ (RingHom.ker θ.toRingHom).restrictScalars E := by
    intro p hp
    change c₀^n * θ p = 0 at hp
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
  have hr : FiniteDimensional E ↥(tableSpace E A₀ B₀ ^ n : Submodule E G) :=
    Fresh.table_finite _ _ _ _
  obtain ⟨W,hW,hb,hh⟩ := (hl t n hn).smaller hk (powered_image θ c₀ hw n)
  refine ⟨_,W,?_,hW,hb.trans (coeff_rank_tower k E _ _ n),hh⟩
  obtain ⟨p,hp,he⟩ := h0
  intro h'
  exact he ((RingHom.ker_isPrime θ.toRingHom).mem_of_pow_mem n
    (h' (Ideal.pow_mem_pow (forms_mem hp) _)))
namespace Reconstruction
variable (r : Reconstruction θ.toRingHom b ρ v M d n s)
theorem lifted_span (h : LiftsPair θ.toRingHom p q r.tp r.tq c₀) :
    ∀ g ∈ pool p q,c₀⁻¹*θ g ∈ tableSpace E r.A r.B := by
  let L := (LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
  change pool p q ≤ (tableSpace E r.A r.B).comap L
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · change c₀⁻¹*θ.toRingHom (p.coeff i) ∈ tableSpace E r.A r.B
    rw [←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
    rw [tp,num,Duo.mixP,base_is]
    exact mix_in_table _ _ _ _ _ _ _
  · change c₀⁻¹*θ.toRingHom (q.coeff i) ∈ tableSpace E r.A r.B
    rw [←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
    rw [tq,den,Duo.mixQ,base_is]
    exact mix_in_table _ _ _ _ _ _ _
theorem cover_theta (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees θ.toRingHom M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
    (hs : s ≤ 2*f.gap) (hn : 243107 < n) :
    Covered (RingHom.ker θ.toRingHom) T u (coeffRank k r.A r.B) := by
  obtain ⟨p,q,c,h⟩ := r.clear.lifts_pair r.tp r.tq
  apply (r.sites h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.lifted_span h)
  refine ⟨q.coeff 0,pool_right p q 0,?_⟩
  change θ.toRingHom (q.coeff 0) ≠ 0
  rw [←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
  exact mul_ne_zero h.unit (r.unit hjet.fresh (by omega))
end Reconstruction
end
section
variable {a₀ : Fin 3}
variable {k₀ : Type} [Field k₀] [Algebra k₀ G]
theorem Reconstruction.covered (r : Reconstruction π b ρ v M d n s)
    (κ : k₀ →+* E)
    (hκ : ∀ c : k₀,baseMap π (κ c) = algebraMap k₀ G c)
    (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 2*f.gap) (hn : 243107 < n) :
    Covered (RingHom.ker π) T u (coeffRank k₀ r.A r.B) := by
  letI := κ.toAlgebra
  letI := (baseMap π).toAlgebra
  letI : IsScalarTower k₀ E G := IsScalarTower.of_algebraMap_eq fun a => (hκ a).symm
  let θ₀ : MvPolynomial (Fin 3) E →ₐ[E] G := {π with commutes' := fun _ => rfl}
  exact Reconstruction.cover_theta (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end
end Dew71
end
end

/- AtlasDewHeavy71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ J : Type} [Field E] [Fintype σ] {s v l k n p t : ℕ}
  {P : Ideal (MvPolynomial σ E)} {H F g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {B : Box σ} {c : ℚ} {r : ℕ}
  {D : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}
structure Tariff (B : Box σ) (s v : ℕ) (g : MvPolynomial σ E) (k : ℕ) : Prop where
  first : WeightCap B.S (k*s) g
  second : WeightCap B.T (k*v) g
omit [Fintype σ] in
theorem Tariff.mono (h : Tariff B s v g k) (hn : k ≤ n) : Tariff B s v g n :=
  ⟨h.first.mono (Nat.mul_le_mul_right _ hn),h.second.mono (Nat.mul_le_mul_right _ hn)⟩
theorem Tariff.allowed (h : Tariff B s v g k) (hl : 0 < l)
    (ha : l*s ≤ B.a) (hb : l*v ≤ B.b) :
    Allowed (B.chart E) g ((k:ℚ)/l) :=
  ⟨l,k,hl,B.power h.first h.second ha hb,by rw [mul_div_cancel₀ _ (by positivity)]⟩
theorem weight_ordinary {W : σ → ℕ} (hw : ∀ i, W i ≤ k) (g : MvPolynomial σ E) :
    WeightCap W (g.totalDegree*k) g := by
  have he := (WeightCap.of_total (le_refl g.totalDegree)).scale k
  rw [mul_comm]
  exact he.decrease W (by simpa using hw)
structure Heavy (B : Box σ) (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (s v l : ℕ) (c : ℚ) (r : ℕ) : Prop where
  prime : P.IsPrime
  dim_eq : dim P = 2
  sites : ∀ z ∈ T, u z ∈ zeroLocus E P
  scale : 0 < l
  left : l*s ≤ B.a
  right : l*v ≤ B.b
  pos : 0 ≤ c
  curves : RateCap (B.chart E) P T u (fun _ => 1) 1 c
  excess : ¬ Cap (load P T u (fun _ => 1)) 2
    (c*((r:ℚ)/l)*coeff (B.chart E) P 2)
namespace Heavy
variable (h : Heavy B P T u s v l c r)
include h
theorem contains (hg : Tariff B s v g k)
    (ht : 0 < t) (hk : k ≤ t*r) (hv : ∀ z ∈ T, g ∈ thick (u z) t) :
    g ∈ P := by
  by_contra hm
  apply h.excess
  refine h.curves.uniform (d:=2) h.pos (by decide) le_rfl h.prime h.dim_eq hm
    (hg.allowed h.scale h.left h.right) (fun z hz => Ideal.mem_sup_right (hv z hz)) ht ?_
  rw [mul_left_comm (t:ℚ) c,←mul_div_assoc (t:ℚ),←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk)
    (by positivity)) h.pos
theorem still (hg : Tariff B s v g k)
    (ht : 0 < t) (hk : k+n ≤ t*r) (hv : ∀ z ∈ T, g ∈ thick (u z) t)
    (hd : ∀ z ∈ T, Tangent D (thick (u z) t))
    (hstep : ∀ {a f}, Tariff B s v f a → Tariff B s v (D f) (a+1)) :
    Still D P n g := by
  intro i hi
  have hi' : Tariff B s v (D^[i] g) (k+i) := by
    clear hi
    induction i with
    | zero => exact hg
    | succ i ih => rw [Function.iterate_succ_apply'];exact hstep ih
  exact h.contains hi' ht (by omega) (fun z hz => (hd z hz).still (hv z hz) n i hi)
end Heavy
end Dew71
end
end

/- AtlasDewGrow71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Fintype σ] [Nonempty σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {B : Box σ}
theorem Box.grow_rank (hq : ∀ i,q*B.S i ≤ B.a) (hv : ∀ i,q*B.T i ≤ B.b)
    (n : ℕ) (P : Ideal (MvPolynomial σ E)) :
    affineHilbertFunction P (n*q) ≤ affineHilbertFunction ((B.chart E).pull P) n := by
  let L := ((B.chart E).factor P).toLinearMap.domRestrict
    (quotientDegreeLE ((B.chart E).pull P) n)
  have he : quotientDegreeLE P (n*q) ≤ LinearMap.range L := by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp hp
    have hw (W : σ → ℕ) (c : ℕ) (h : ∀ i,q*W i ≤ c) :
        WeightCap W (c*n) g := by
      let m := univ.sup W
      apply (weight_ordinary (k:=m) (fun i => le_sup (f:=W) (mem_univ i)) g).mono
      have hm : q*m ≤ c := by
        obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup univ univ_nonempty W
        unfold m
        rw [hj]
        exact h j
      exact (Nat.mul_le_mul_right m hg).trans (by
        rw [mul_assoc,mul_comm n];exact Nat.mul_le_mul_right _ hm)
    obtain ⟨Q,hQ,hh⟩ := B.lift (hw _ _ hq) (hw _ _ hv)
    exact ⟨⟨Ideal.Quotient.mk _ Q,mk_mem_quotientDegreeLE hQ⟩,by
      change Ideal.Quotient.mk P ((B.chart E).tile Q) = _
      rw [hh]⟩
  exact (Submodule.finrank_mono he).trans L.finrank_range_le
theorem Box.grow_coeff (hp : 0 < q) (hq : ∀ i,q*B.S i ≤ B.a) (hv : ∀ i,q*B.T i ≤ B.b)
    (hd : dim P = d) :
    (affineHilbertPolynomial P).leadingCoeff * (q:ℚ)^d ≤ coeff (B.chart E) P d := by
  by_contra! ht
  obtain ⟨c,hc,hc'⟩ := exists_between ht
  have hl : c/(q:ℚ)^d < (affineHilbertPolynomial P).coeff d := by
    rw [div_lt_iff₀ (by positivity)]
    rwa [Polynomial.leadingCoeff,show (affineHilbertPolynomial P).natDegree = d from hd] at hc'
  let U := (B.chart E).pull P
  have hh : Cap (affineHilbertFunction U) d (coeff (B.chart E) P d) :=
    ⟨_,((B.chart E).dimension P).trans_le hd.le,le_rfl,
      (eventually_eval_affineHilbertPolynomial U).mono fun _ h => h.ge⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lower_eventual hd hl)
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (hh.strict hc)).exists
  have h' := hN (n*q) (hn.trans (Nat.le_mul_of_pos_right n hp))
  rw [Nat.cast_mul,mul_pow,←mul_assoc,mul_right_comm,div_mul_cancel₀ _ (by positivity)] at h'
  have hs : (affineHilbertFunction P (n*q):ℚ) ≤ affineHilbertFunction U n := by
    exact_mod_cast Box.grow_rank hq hv n P
  exact h'.not_ge (hs.trans he.le)
end Dew71
end
end

/- AtlasDewRegular71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
theorem regular_point (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 2 H) ≠ 0) (hp : P ≤ A) (h₂ : (thick x 1)^2 ≤ A)
    (ha : ∀ i : Fin 2,offset x i.castSucc ∈ A) : thick x 1 ≤ A := by
  have hv : eval x H = 0 := by rw [←aeval_eq_eval];exact hx H hH
  have he (i : Fin 3) (hi : i ≠ 2) : offset x i ∈ A := by
    have hi' : i.val < 2 := by omega
    exact ha ⟨i.val,hi'⟩
  apply point_le
  intro i
  by_cases hi : i = 2
  · subst i
    have hl := linear_point 2 he h₂ H
    rw [hv,map_zero,sub_zero] at hl
    have hh := Ideal.sub_mem _ (hp hH) hl
    rw [sub_sub_cancel] at hh
    have hd := Ideal.mul_mem_left _ (C ((eval x (pderiv 2 H))⁻¹)) hh
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hd
  · exact he i hi
theorem regular_surface (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 2 H) ≠ 0) : ReducedBy P x 2 0 := by
  let L := [offset x 0,offset x 1]
  have hg : ∀ i : Fin 2,offset x i.castSucc ∈ cutList L := by
    intro i
    apply cutList_sub le_rfl
    fin_cases i <;> simp [L,Fin.castSucc]
  refine ⟨L,rfl,?_,?_⟩
  · simp only [L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨offset_mem _ _,offset_mem _ _,bot_le⟩
  rw [pow_zero,mul_one,pow_one]
  exact regular_point hx hH hs (le_sup_left.trans le_sup_left) le_sup_right
    (fun i => Ideal.mem_sup_left (Ideal.mem_sup_right (hg i)))
def lowShift (x : Fin 3 → E) : MvPolynomial (Fin 2) E →ₐ[E] MvPolynomial (Fin 3) E :=
  aeval (fun i : Fin 2 => offset x i.castSucc)
theorem lowShift_X (x : Fin 3 → E) (i : Fin 2) :
    lowShift x (MvPolynomial.X i) = offset x i.castSucc := by simp [lowShift]
theorem low_nonzero (hp : P.IsPrime) (hd : dim P = 1) (hx : x ∈ zeroLocus E P) :
    ∃ p : MvPolynomial (Fin 2) E, p ≠ 0 ∧ p.coeff 0 = 0 ∧ lowShift x p ∈ P := by
  have he := Atlas71.Multi.dim_pullback (lowShift x) hp
  have hn : ¬ P.comap (lowShift x) ≤ ⊥ := by
    intro h
    rw [bot_unique h,dim,natDegree_affineHilbertPolynomial_bot] at he
    simp [hd] at he
  have hb : ∃ p : MvPolynomial (Fin 2) E, p ≠ 0 ∧ lowShift x p ∈ P := by
    by_contra! h
    apply hn
    intro p hm
    rw [Ideal.mem_bot]
    exact by_contra fun hn' => h p hn' hm
  obtain ⟨p,hp',hm⟩ := hb
  refine ⟨p,hp',?_,hm⟩
  have hh : (aeval x).comp (lowShift x) = aeval (0 : Fin 2 → E) := by
    ext i
    simp [lowShift,offset]
  rw [←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
  exact hx _ hm
end Dew71
end
end

/- AtlasDewCurve71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
theorem regular_curve [Infinite E] (hp : P.IsPrime) (hd : dim P = 1)
    (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 2 H) ≠ 0) : ∃ e,ReducedBy P x 1 e := by
  obtain ⟨p,hp',h0,hm⟩ := low_nonzero hp hd hx
  obtain ⟨e,v,hv,hv',hl,hr⟩ := Aster71.initial_form hp' h0 1
  let D := thick x 1
  let z := offset x 1 * C ((v 1)⁻¹)
  have hz : z ∈ D := Ideal.mul_mem_right _ _ (offset_mem _ _)
  let w (i : Fin 2) := offset x i.castSucc - z*C (v i)
  let L := [w 0]
  let B := cutList L
  have hw (i : Fin 2) : w i ∈ B := by
    fin_cases i
    · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · have hh : w 1 = 0 := by
        change offset x 1-offset x 1*C ((v 1)⁻¹)*C (v 1) = 0
        rw [mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
      change w 1 ∈ B
      rw [hh];exact Ideal.zero_mem _
  have hd' (i : Fin 2) : w i ∈ D := Ideal.sub_mem _ (offset_mem _ _)
    (Ideal.mul_mem_right _ _ hz)
  refine ⟨e,L,rfl,?_,?_⟩
  · simp only [L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨hd' _,bot_le⟩
  refine Aster71.remove_direction hz ?_ (Aster71.direction_force (fun i => by
    rw [lowShift_X];exact offset_mem _ _) hm hz (fun i => by
    rw [lowShift_X];exact hw i) hv' hl hr)
  apply regular_point hx hH hs (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
  intro i
  have hu : offset x i.castSucc ∈ B ⊔ Ideal.span {z} := by
    exact Submodule.mem_sup.mpr ⟨_,hw i,_,
      Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
  exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right : B ≤ P ⊔ B) le_rfl) hu)
theorem regular_component [Infinite E] (hp : P.IsPrime) (hd : dim P = m+1) (hm : m ≤ 1)
    (hx : x ∈ zeroLocus E P) (hH : H ∈ P) (hs : eval x (pderiv 2 H) ≠ 0) :
    ∃ e, ReducedBy P x (m+1) e := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
  · exact regular_curve hp hd hx hH hs
  exact ⟨0,regular_surface hx hH hs⟩
end Dew71
end
end

/- AtlasDewActive71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
structure Active (P : Ideal (MvPolynomial (Fin 3) E)) (T : Finset K)
    (j : K → Fin 3 → E) (m : ℕ) : Prop where
  prime : P.IsPrime
  dimension : dim P = m+1
  range : m ≤ 1
  data : ∀ z ∈ T, j z ∈ zeroLocus E P
  two : 1 < T.card
theorem Active.moving (h : Active (RingHom.ker φ) T j m)
    (hi : Set.InjOn (fun z => j z 0) (T : Set K)) :
    ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
  intro a ha
  have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr ha
  have he (z : K) (hz : z ∈ T) : j z 0 = a := by
    have h' := h.data z hz _ hx
    rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  exact h.two.not_ge (card_le_one.mpr fun z hz y hy => hi hz hy
    ((he z hz).trans (he y hy).symm))
theorem Active.reconstruct (h : Active P T j m)
    (hj : JetData f ι u d j T 2 n)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j z))
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (hs : (scalarMotion d R).check d basis ι u n r.x ∈ P)
    (hx : basis.d < r.x) (hn : 2*r.x ≤ n) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial (Fin 3) E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d R) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.prime
  have hD : φ (scalarMotion d R).D ≠ 0 := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt h.two)
    intro he
    apply (hreg z hz).unit
    rw [←aeval_eq_eval]
    exact h.data z hz _ (RingHom.mem_ker.mpr he)
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh ht hD (by rw [scalar_rate,map_mul])
  have hm := h.moving hj.values
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) hj.constant hj.unit
    hj.char hj.fresh hm hx hn (RingHom.mem_ker.mp hs)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Dew71
end
end

/- AtlasDewThinRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable {κ₀ : K →+* k}
def closedScale (m v : ℕ) : ℚ := if m = 0 then 45 else 120000000*(v:ℚ)
theorem Active.closed (h : Active P T j m)
    (hj : JetData f ι (ν Polynomial.X) d j T 2 n)
    (hreg : ∀ z ∈ T,(scalarMotion d R).Regular d (j z))
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (hs : (scalarMotion d R).check d basis ι (ν Polynomial.X) n r.x ∈ P)
    (hx : basis.d < r.x)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid basis.d) (hgap : r.x ≤ 2*f.gap) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v) (hW : (scalarMotion d R).Small Fin.val (2*v))
    (hR : R ∈ P) (hR' : ShortEq k R)
    (hcut : ChartBound k P ((scalarMotion d R).check d basis ι (ν Polynomial.X) n r.x) m) :
    Cap (load P T j (fun _ => 1)) (m+1)
      (closedScale m v * (MvPolynomial.affineHilbertPolynomial P).leadingCoeff) := by
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hj hreg ht hs hx (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hsee : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase hj rfl hreg hsee h.data hgap (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) (m+1) (4*L*(130000*v:ℚ)^m) := by
    refine g.scalar_rank hbase hι hd hj.fresh hchar hr hgap hn hn' hW
      (fun i hi' => by omega) (by omega) hR hR' hcut h.dimension
      (e:=2*L) (by change L<2*L;linarith) ?_
    rcases (show m = 0 ∨ m = 1 by have := h.range;omega) with rfl|rfl <;>
      push_cast <;> apply le_of_eq <;> ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j z) (m+1) t := by
    apply regular_component h.prime h.dimension h.range (h.data z hz) hR
    have hi' := (hreg z hz).unit
    change MvPolynomial.eval (j z) (MvPolynomial.pderiv 2 R * MvPolynomial.pderiv 2 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  refine hg.mass h.prime h.dimension (by omega) he hu ?_
  change _ < closedScale m v * L * _
  rcases (show m = 0 ∨ m = 1 by have := h.range;omega) with rfl|rfl
  · norm_num [closedScale,Nat.factorial]; linarith only [hp]
  norm_num [closedScale,Nat.factorial]
  linarith only [show 0 < (v:ℚ)*L by positivity]
end Dew71
end
end
end PackFrost091

section PackFrost093
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option Elab.async false
-- Source module Frost092
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPass71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
theorem curve_forced {τ : Type} [Finite τ] {L : Embedding E (Fin 3) τ}
    (hp : P.IsPrime) (hd : dim P = 1) (hi : Set.InjOn j (T : Set K))
    (h : ¬ Cap (load P T j (fun _ => 1)) 1 (a * coeff L P 1))
    (he : L.lifts G s) (hl : s < a*l) (hv : ∀ z ∈ T, G ∈ thick (j z) l) :
    G ∈ P := by
  by_contra hn
  have heq : volume (L.pull P) (T.image (L.image ∘ j)) = load P T j (fun _ => 1) := by
    rw [load_one hi,←Finset.image_image,L.volume_eq]
    congr 2
    exact Subsingleton.elim _ _
  obtain ⟨n,hn'⟩ := Aster71.not_linear_bound h l
  have hdim := (L.dimension P).trans hd
  have hinj : Set.InjOn (L.image ∘ j) (T : Set K) :=
    fun _ hz _ hy he => hi hz hy (L.image_inj he)
  have hh : Aster71.CurveLevel (L.pull P) T (L.image ∘ j) 1 a l n := by
    refine ⟨hp.comap L.tile,hdim,hinj,by decide,?_⟩
    rw [heq,Aster71.curveRate,Polynomial.leadingCoeff,show
      (affineHilbertPolynomial (L.pull P)).natDegree = 1 from hdim]
    simpa [coeff] using hn'
  obtain ⟨U,hU,hU'⟩ := he
  have hx : U ∉ L.pull P := by
    rw [Embedding.pull,Ideal.mem_comap,hU'];exact hn
  have hu (z : K) (hz : z ∈ T) : U ∈ L.pull P ⊔ thick ((L.image ∘ j) z) (l*1) := by
    rw [mul_one,Function.comp_apply,L.pull_local,Embedding.pull,Ideal.mem_comap,hU']
    exact Ideal.mem_sup_right (hv z hz)
  have hc := hh.normalized (ord:=fun _ => l) hx hu (fun _ _ => le_rfl) hU
  rw [←Finset.sum_mul,hh.total,one_mul] at hc
  exact (not_le_of_gt hl) (by exact_mod_cast hc)
theorem Tariff.lifts (h : Tariff B B.a B.b G s) : (B.chart E).lifts G s :=
  B.lift (by rw [mul_comm];exact h.first) (by rw [mul_comm];exact h.second)
end Dew71
end
end

/- AtlasDewExpand71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Module Submodule
open scoped Classical Pointwise
variable {E L : Type} [Field E] [CommRing L] [IsDomain L] [Algebra E L]
variable {A B D : Submodule E L} {f : L →ₐ[E] E}
theorem stable_constants (f : L →ₐ[E] E) [Module.Finite E A] [Module.Finite E B]
    (ha : 1 ∈ A) (h : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ A) :
    finrank E B ≤ 1 := by
  have hg : Function.Injective (f.toLinearMap.domRestrict B) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,hx⟩ hx₀
    change f x = 0 at hx₀
    apply Subtype.ext
    change x = 0
    by_contra hn
    let g := LinearMap.mulLeft E x
    have hi : Function.Injective g := fun _ _ he => mul_left_cancel₀ hn he
    have hl : A.map g ≤ A := by
      rintro _ ⟨z,hz,rfl⟩
      change x*z ∈ A
      rw [mul_comm];exact h z hz x hx
    have he := Submodule.eq_of_le_of_finrank_le hl
      (Submodule.equivMapOfInjective g hi A).finrank_eq.le
    obtain ⟨u,_,hu⟩ := show (1:L) ∈ A.map g from he.symm ▸ ha
    change x*u = 1 at hu
    have hh := congrArg f hu
    rw [map_mul,hx₀,zero_mul,map_one] at hh
    exact zero_ne_one hh
  simpa using LinearMap.finrank_le_finrank_of_injective hg
theorem rank_exchange (z : L) (hz : z ≠ 0) [Module.Finite E A] [Module.Finite E B] :
    finrank E ↥(A ⊔ B.map (LinearMap.mulLeft E z)) +
        finrank E ↥(B ⊓ A.comap (LinearMap.mulLeft E z)) = finrank E A + finrank E B := by
  let g := LinearMap.mulLeft E z
  have hi : Function.Injective g := fun _ _ he => mul_left_cancel₀ hz he
  have he : (B ⊓ A.comap g).map g = A ⊓ B.map g := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
      exact ⟨hy',_,hy,rfl⟩
    rintro ⟨hx,y,hy,rfl⟩
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  rw [(Submodule.equivMapOfInjective g hi (B ⊓ A.comap g)).finrank_eq,he,
    Submodule.finrank_sup_add_finrank_inf_eq,(Submodule.equivMapOfInjective g hi B).finrank_eq]
end Dew71
end
end

/- AtlasDewKemperman71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Module Submodule
open scoped Classical Pointwise
variable {E L : Type} [Field E] [CommRing L] [IsDomain L] [Algebra E L]
variable {A B D : Submodule E L} {f : L →ₐ[E] E}
theorem point_product (f : L →ₐ[E] E) [Module.Finite E D]
    [Module.Finite E A] [Module.Finite E B] (ha : (1:L) ∈ A) (hb : (1:L) ∈ B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ D) :
    finrank E A + finrank E B ≤ finrank E D + 1 := by
  generalize hn : finrank E B = n
  induction n using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    have ht : A ≤ D := fun x hx => by simpa only [mul_one] using h x hx 1 hb
    by_cases he : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ A
    · rw [←hn]
      exact Nat.add_le_add (Submodule.finrank_mono ht) (stable_constants f ha he)
    push Not at he
    obtain ⟨z,hz,b,hb',hzb⟩ := he
    have hz' : z ≠ 0 := by rintro rfl; simp at hzb
    let g := LinearMap.mulLeft E z
    let U := A ⊔ B.map g
    let V := B ⊓ A.comap g
    have hv : V ≤ B := inf_le_left
    have hs : finrank E V < n := by
      rw [←hn]
      by_contra! hh
      have hx : b ∈ V := (Submodule.eq_of_le_of_finrank_le hv hh).symm ▸ hb'
      exact hzb hx.2
    have hw : (1:L) ∈ U := (show A ≤ U from le_sup_left) ha
    have hw' : (1:L) ∈ V := ⟨hb,by change z*1 ∈ A;simpa using hz⟩
    have hh (x) (hx : x ∈ U) (y) (hy : y ∈ V) : x*y ∈ D := by
      obtain ⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
      change (p+z*q)*y ∈ D
      rw [add_mul,mul_right_comm z q y]
      exact D.add_mem (h p hp y hy.1) (h (z*y) hy.2 q hq)
    have h₁ := ih _ hs hw hw' hh rfl
    have h₂ : finrank E U + finrank E V = finrank E A + finrank E B := rank_exchange z hz'
    omega
open MvPolynomial Koala73.Geometry Filter
variable {σ : Type} [Finite σ] {P : Ideal (MvPolynomial σ E)} {x : σ → E}
theorem curve_section (hp : P.IsPrime) (hx : x ∈ zeroLocus E P) (n m : ℕ) :
    affineHilbertFunction P n + affineHilbertFunction P m ≤ affineHilbertFunction P (n+m)+1 := by
  let f := Ideal.Quotient.liftₐ P (aeval x) (fun _ h => hx _ h)
  have hu (q : ℕ) : (1 : MvPolynomial σ E ⧸ P) ∈ quotientDegreeLE P q :=
    mem_quotientDegreeLE.mpr ⟨1,by simp,map_one _⟩
  change finrank E (quotientDegreeLE P n) + finrank E (quotientDegreeLE P m) ≤
    finrank E (quotientDegreeLE P (n+m)) + 1
  apply point_product f (hu n) (hu m)
  intro a ha b hb
  obtain ⟨a,ha',rfl⟩ := mem_quotientDegreeLE.mp ha
  obtain ⟨b,hb',rfl⟩ := mem_quotientDegreeLE.mp hb
  rw [←map_mul]
  exact mk_mem_quotientDegreeLE ((totalDegree_mul ..).trans (Nat.add_le_add ha' hb'))
theorem curve_section_bound (hp : P.IsPrime) (hd : dim P = 1) (hx : x ∈ zeroLocus E P) (n : ℕ) :
    (affineHilbertFunction P n:ℚ) ≤ n*(affineHilbertPolynomial P).leadingCoeff+1 := by
  obtain ⟨q,hq⟩ := eventually_atTop.mp (eventually_eval_affineHilbertPolynomial P)
  have h : (affineHilbertFunction P n:ℚ) + affineHilbertFunction P q ≤
      affineHilbertFunction P (n+q)+1 := by exact_mod_cast curve_section hp hx n q
  have hd' : (affineHilbertPolynomial P).natDegree = 1 := hd
  have he (m : ℕ) (hm : q ≤ m) :
      (affineHilbertFunction P m:ℚ) =
        (affineHilbertPolynomial P).leadingCoeff*m+(affineHilbertPolynomial P).coeff 0 := by
    rw [←hq m hm,Polynomial.leadingCoeff,hd']
    conv_lhs => rhs; rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd'.le]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  rw [he q le_rfl,he (n+q) (by omega),Nat.cast_add] at h
  linarith only [h]
end Dew71
end
end

/- AtlasDewSections71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
open Module
theorem shrink_section (h : I ≤ P)
    (hc : affineHilbertFunction P n < affineHilbertFunction I n) :
    ∃ g : MvPolynomial (Fin 3) E, g ∈ P ∧ g ∉ I ∧ g.totalDegree ≤ n := by
  let f := ((Ideal.Quotient.factorₐ E h).toLinearMap.domRestrict
    (quotientDegreeLE I n)).codRestrict (quotientDegreeLE P n) (fun x => by
      obtain ⟨p,hp,hpx⟩ := mem_quotientDegreeLE.mp x.property
      rw [LinearMap.domRestrict_apply,←hpx]
      exact mk_mem_quotientDegreeLE hp)
  have hn : ¬ Function.Injective f :=
    fun hi => (not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨x,hx⟩,he,hn⟩ := hn
  obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp hx
  refine ⟨g,Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he),?_,hg⟩
  exact fun hm => hn (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
theorem choose3 (m : ℕ) :
    (((m+3).choose 3 : ℕ) : ℚ) = ((m:ℚ)+1)*(m+2)*(m+3)/6 := by
  have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose (m+3) 3)
  norm_num [Nat.descFactorial,Nat.factorial] at h
  linarith only [h]
theorem section_low (hr : R ≠ 0) (hb : R.totalDegree ≤ n) :
    R.totalDegree*((n:ℚ)-R.totalDegree)^2/2 ≤ (affineHilbertFunction (Ideal.span {R}) n:ℚ) := by
  rw [affineHilbertFunction_span_singleton hr hb,Nat.card_fin,choose3,choose3,Nat.cast_sub hb]
  have hd := Nat.cast_nonneg (α:=ℚ) R.totalDegree
  have hh : 0 ≤ (n:ℚ) - R.totalDegree := sub_nonneg.mpr (by exact_mod_cast hb)
  linarith only [hd, mul_nonneg hd hh,mul_nonneg (sq_nonneg (R.totalDegree:ℚ)) hh,
    sq_nonneg (R.totalDegree:ℚ),pow_nonneg hd 3]
theorem auxiliary_section (hp : P.IsPrime) (hd : dim P = 1)
    (hx : x ∈ zeroLocus E P) (hr : R ≠ 0) (hm : R ∈ P)
    (hb : R.totalDegree ≤ n)
    (hn : (n:ℚ)*(affineHilbertPolynomial P).leadingCoeff+1 <
      R.totalDegree*((n:ℚ)-R.totalDegree)^2/2) :
    ∃ g : MvPolynomial (Fin 3) E, g ∈ P ∧ g ∉ Ideal.span {R} ∧ g.totalDegree ≤ n := by
  apply shrink_section ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  exact_mod_cast (curve_section_bound hp hd hx n).trans_lt (hn.trans_le (section_low hr hb))
end Dew71
end
end

/- AtlasDewWindow71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
structure SliceWindow (b v : ℕ) (e : ℚ) (n l s : ℕ) : Prop where
  degree : b ≤ n
  room : (n:ℚ)*e+1 < b*((n:ℚ)-b)^2/2
  order : (n:ℚ)*b < l*e
  cost : n ≤ s*v
  budget : s+l ≤ 75184
theorem section_window {e : ℚ} (hb : 1 ≤ b) (hb' : b ≤ 204) (hv : 1 ≤ v) (hv' : v ≤ 40)
    (he : 1 ≤ e) (he' : e ≤ 33000*v*b) :
    ∃ n l s : ℕ, SliceWindow b v e n l s := by
  have hb₀ : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hb₁ : (b:ℚ) ≤ 204 := by exact_mod_cast hb'
  have hv₀ : (1:ℚ) ≤ v := by exact_mod_cast hv
  have hv₁ : (v:ℚ) ≤ 40 := by exact_mod_cast hv'
  have hb₂ := Nat.cast_nonneg (α:=ℚ) b
  by_cases h : e ≤ 10*b
  · refine ⟨300,62000,300,⟨by omega,?_,?_,by omega,by decide⟩⟩ <;> push_cast
    · have hh : 96^2 ≤ ((300:ℚ)-b)^2 := sq_le_sq' (by linarith) (by linarith)
      linarith only [h,hb₀,mul_le_mul_of_nonneg_left hh hb₂]
    linarith only [he,hb₁]
  by_cases h' : e ≤ 500*b
  · refine ⟨6800,681,6800,⟨by omega,?_,?_,by omega,by decide⟩⟩ <;> push_cast
    · have hh : 6500^2 ≤ ((6800:ℚ)-b)^2 := sq_le_sq' (by linarith) (by linarith)
      linarith only [h',hb₀,mul_le_mul_of_nonneg_left hh hb₂]
    linarith only [h,hb₀]
  refine ⟨68000*v,5500,68000,⟨by omega,?_,?_,le_rfl,by decide⟩⟩ <;> push_cast
  · have hh : (67700*(v:ℚ))^2 ≤ (68000*(v:ℚ)-b)^2 := sq_le_sq' (by linarith) (by linarith)
    have hl := one_le_mul_of_one_le_of_one_le hb₀ (one_le_pow₀ hv₀ (n:=2))
    linarith only [hl,mul_le_mul_of_nonneg_left hh hb₂,
      mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℚ) v)]
  linarith only [h',hb₀,mul_le_mul_of_nonneg_right hv₁ hb₂]
theorem curve_one [Infinite E] (hp : P.IsPrime) (hd : dim P = 1) :
    1 ≤ (affineHilbertPolynomial P).leadingCoeff := by
  have h := Atlas71.Multi.ordinary_deg (K:=E) P
  have h₀ := affineDegree_pos hp.ne_top
  rw [←h,Atlas71.Multi.deg,Atlas71.Multi.mixed] at h₀
  have h₁ : (1:ℚ) ≤ affineDegree P := by
    rw [←h,Atlas71.Multi.deg,Atlas71.Multi.mixed]
    have hh : (0:ℤ) < Atlas71.Multi.symbol P (List.replicate (dim P) (Atlas71.Multi.standard Coord E)) :=
      by exact_mod_cast h₀
    exact_mod_cast (show (1:ℤ) ≤ Atlas71.Multi.symbol P (List.replicate (dim P) (Atlas71.Multi.standard Coord E)) by omega)
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from hd] at h₁
  simpa using h₁
end Dew71
end
end

/- AtlasDewOrder71a -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
def plain (E : Type) [Field E] : Embedding E (Fin 3) (Fin 3) :=
  ⟨AlgHom.id E _,id,fun _ => rfl⟩
theorem plain_coeff (hd : dim P = m) :
    coeff (plain E) P m = (affineHilbertPolynomial P).leadingCoeff := by
  have hh : (plain E).pull P = P := by ext; rfl
  rw [coeff,hh,Polynomial.leadingCoeff,show (affineHilbertPolynomial P).natDegree = m from hd]
theorem tangent_by_cut [CharP E 2130706433]
    (hp : P.IsPrime) (hd : dim P = 1) (hm : R ∈ P)
    (hr : Prime R) (hs : dim (Ideal.span {R}) = 2)
    (hg : G ∉ Ideal.span {R}) (he : G.totalDegree ≤ n)
    (ho : (n:ℚ)*R.totalDegree < l*(affineHilbertPolynomial P).leadingCoeff)
    (hl : l < 2130706433)
    (ht : Still ((scalarMotion d R).differential d) P l G) :
    Tangent ((scalarMotion d R).differential d) P := by
  have hi := Ideal.isPrime_span_singleton_of_prime hr
  have h₁ : Tangent ((scalarMotion d R).differential d) (Ideal.span {R}) :=
    Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _)
  have h₂ : (Ideal.span {R} ⊔ Ideal.span {G}) ≤
      Still.ideal ((scalarMotion d R).differential d) P l :=
    sup_le (fun _ hx => h₁.inside ((Ideal.span_singleton_le_iff_mem _).mpr hm) hx l)
      ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  have h₃ : dim (Ideal.span {R} ⊔ Ideal.span {G}) ≤ 1 :=
    (cut_drop hi hg).trans_eq (by rw [hs])
  apply Tangent.of_budget (B:=plain E) hp hl h₃ h₂
  have ha : (plain E).lifts G n := ⟨G,he,rfl⟩
  refine (coeff_allowed hi hs hg (lift_allowed ha)).trans_lt ?_
  have hh := affineDegree_span_singleton hr.ne_zero
  rw [affineDegree,show (affineHilbertPolynomial (Ideal.span {R})).natDegree = 2 from hs] at hh
  rw [plain_coeff hs,plain_coeff hd]
  norm_num [Nat.factorial] at hh ⊢
  rw [mul_assoc,hh]
  exact ho
end Dew71
end
end

/- AtlasDewPlan71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
structure Duty (B : Box (Fin 3)) (d : Derivation ℤ E E) (R : MvPolynomial (Fin 3) E)
    (v : ℕ) : Prop where
  total : B.S = fun _ => 1
  index : B.T = Fin.val
  height : B.b = 2*v
  cap : 2*v ≤ B.a
  pos : 1 ≤ v
  upper : v ≤ 40
  degree : 1 ≤ R.totalDegree
  small : R.totalDegree ≤ 204
  prime : Prime R
  dim_eq : dim (Ideal.span {R}) = 2
  ordinary : (scalarMotion d R).Small B.S B.a
  speed : (scalarMotion d R).Small B.T B.b
  area : 2*coeff (B.chart E) (Ideal.span {R}) 2 ≤ 6*R.totalDegree*(v:ℚ)^2
structure Trial (B : Box (Fin 3)) (d : Derivation ℤ E E) (R : MvPolynomial (Fin 3) E)
    (v : ℕ) (P : Ideal (MvPolynomial (Fin 3) E)) (T : Finset K)
    (j : K → Fin 3 → E) (a : ℕ) : Prop extends Active P T j 0 where
  duty : Duty B d R v
  mem : R ∈ P
  inj : Set.InjOn j (T : Set K)
  allowed : 75184 ≤ a
  regular : ∀ z ∈ T, (scalarMotion d R).Regular d (j z)
  excess : ¬ Cap (load P T j (fun _ => 1)) 1 (a * coeff (B.chart E) P 1)
theorem Duty.grow (q : Duty B d R v) (hd : dim P = m) :
    (affineHilbertPolynomial P).leadingCoeff * (v:ℚ)^m ≤ coeff (B.chart E) P m := by
  apply Box.grow_coeff q.pos _ _ hd
  · intro i;rw [q.total,mul_one];have := q.cap;omega
  · intro i;rw [q.index,q.height,mul_comm];exact Nat.mul_le_mul_right v (by omega)
theorem Duty.fits (q : Duty B d R v) (hg : G.totalDegree ≤ s*v) :
    Tariff B B.a B.b G s := by
  constructor
  · rw [q.total]
    apply WeightCap.of_total
    exact hg.trans (Nat.mul_le_mul_left s (by have := q.cap;omega))
  · rw [q.index,q.height]
    refine (weight_ordinary (W:=Fin.val) (k:=2) (fun i => by omega) G).mono ?_
    rw [mul_comm 2,←mul_assoc]
    exact Nat.mul_le_mul_right _ hg
theorem Duty.step (q : Duty B d R v) (h : Tariff B B.a B.b G s) :
    Tariff B B.a B.b ((scalarMotion d R).differential d G) (s+1) :=
  ⟨q.ordinary.growth h.first,q.speed.growth h.second⟩
end Dew71
end
end

/- AtlasDewConstraint71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
theorem Trial.still (h : Trial B d R v P T j a) (hg : Tariff B B.a B.b G s)
    (hv : ∀ z ∈ T, G ∈ thick (j z) w) (hn : s+n ≤ a*w) :
    Still ((scalarMotion d R).differential d) P n G := by
  intro i hi
  have hu : Tariff B B.a B.b (((scalarMotion d R).differential d)^[i] G) (s+i) := by
    clear hi
    induction i with
    | zero => exact hg
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact h.duty.step ih
  apply curve_forced h.prime h.dimension h.inj h.excess hu.lifts (by omega : s+i < a*w)
  intro z hz
  exact (Tangent.thickened (h.regular z hz).velocity w).still (hv z hz) n i hi
theorem Trial.aux [CharP E 2130706433] [Infinite E] (h : Trial B d R v P T j a)
    (he : (affineHilbertPolynomial P).leadingCoeff ≤ 33000*v*R.totalDegree) :
    Tangent ((scalarMotion d R).differential d) P := by
  have q := h.duty
  obtain ⟨n,l,s,hq⟩ := section_window q.degree q.small q.pos q.upper (curve_one h.prime h.dimension) he
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_lt_of_lt h.two)
  obtain ⟨g,hg,hg',hd⟩ := auxiliary_section h.prime h.dimension (h.data z hz) q.prime.ne_zero
    h.mem hq.degree hq.room
  have hv (z : K) (hz : z ∈ T) : g ∈ thick (j z) 1 :=
    thick_one.mpr (h.data z hz _ hg)
  have hu := h.still (q.fits (hd.trans hq.cost)) hv
    (n:=l) (by rw [mul_one]; exact hq.budget.trans h.allowed)
  exact tangent_by_cut h.prime h.dimension h.mem q.prime q.dim_eq hg' hd hq.order
    (by have := hq.budget;omega) hu
theorem Trial.large [CharP E 2130706433] (h : Trial B d R v P T j a)
    (he : 33000*v*R.totalDegree < (affineHilbertPolynomial P).leadingCoeff)
    (hg : Tariff B B.a B.b G s) (hx : G ∉ Ideal.span {R}) (hs : s ≤ 1761564840)
    (ht : Still ((scalarMotion d R).differential d) P 330000 G) :
    Tangent ((scalarMotion d R).differential d) P := by
  have q := h.duty
  have hi := Ideal.isPrime_span_singleton_of_prime q.prime
  have h₁ : Tangent ((scalarMotion d R).differential d) (Ideal.span {R}) :=
    Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _)
  have h₂ : (Ideal.span {R} ⊔ Ideal.span {G}) ≤
      Still.ideal ((scalarMotion d R).differential d) P 330000 :=
    sup_le (fun _ hh => h₁.inside ((Ideal.span_singleton_le_iff_mem _).mpr h.mem) hh _)
      ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  have h₃ : dim (Ideal.span {R} ⊔ Ideal.span {G}) ≤ 1 :=
    (cut_drop hi hx).trans_eq (by rw [q.dim_eq])
  apply Tangent.of_budget (B:=B.chart E) h.prime (by decide : 330000 < 2130706433) h₃ h₂
  refine (coeff_allowed hi q.dim_eq hx (lift_allowed hg.lifts)).trans_lt ?_
  have h₄ := q.grow h.dimension
  have h₅ := mul_lt_mul_of_pos_right he (by exact_mod_cast q.pos : (0:ℚ) < v)
  have h₆ := mul_le_mul (by exact_mod_cast hs : (s:ℚ) ≤ 1761564840) q.area
    (mul_nonneg (by norm_num) (coeff_nonneg q.dim_eq.le)) (by norm_num)
  push_cast
  norm_num only [pow_one] at h₄
  linarith only [h₄,h₅,h₆,mul_nonneg (Nat.cast_nonneg (α:=ℚ) R.totalDegree) (sq_nonneg (v:ℚ))]
end Dew71
end
end

/- AtlasDewCalibrate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
def width (f : Family) : Rate := ⟨min (2*f.gap) 41970⟩
def precision : ℕ := 1100000
def Window (f : Family) (a : ℕ) :=
  (f.gap = 19030 ∧ a = 76142) ∨
  (f.gap = 19106 ∧ a = 76446) ∨
  (f.gap = 21045 ∧ a = 84201)
theorem Window.allow (q : Window f a) : 75184 ≤ a := by rcases q with h|h|h <;> omega
theorem width_order (b : f.Basis) : b.d < (width f).x := by
  have := b.range
  have := f.low
  have hi := f.high
  simp only [width]
  omega
theorem Window.slack (q : Window f a) (b : f.Basis) :
    (width f).wt b.d + 330000 ≤ a*((width f).x-f.gap) := by
  rcases q with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩ <;> norm_num [Rate.wt,width,h] <;> omega
theorem width_max (b : f.Basis) : (width f).wt b.d ≤ 1761564840 := by
  have hx : (width f).x ≤ 41970 := by have := f.high; simp only [width];omega
  have hh := Nat.mul_le_mul hx hx
  unfold Rate.wt
  omega
theorem width_valid (b : f.Basis) : (width f).Valid b.d := by
  have hx : (width f).x ≤ 41970 := by have := f.high; simp only [width];omega
  have hd := b.range.trans f.high
  exact ⟨hd,hx,by have := width_max b;omega⟩
theorem width_length (f : Family) : 2*(width f).x + 1000000 ≤ precision := by
  simp only [precision,width]
  have := f.high
  omega
def testDet (b : f.Basis) (d : Derivation ℤ E E) (R : MvPolynomial (Fin 3) E) (ι : K →+* E)
    (u : E) := (scalarMotion d R).check d b ι u precision (width f).x
theorem Duty.witness_tariff (q : Duty B d R v) (b : f.Basis) (ι : K →+* E) (u : E) :
    Tariff B B.a B.b (testDet b d R ι u) ((width f).wt b.d) := by
  have hn : 2*(width f).x ≤ precision := by have := width_length f;omega
  exact ⟨q.ordinary.check _ _ _ _ (width_order b).le hn,
    q.speed.check _ _ _ _ (width_order b).le hn⟩
theorem witness_order (b : f.Basis) (hj : JetData f ι u d j T 2 precision)
    (hr : ∀ z ∈ T,(scalarMotion d R).Regular d (j z)) :
    ∀ z ∈ T, testDet b d R ι u ∈ thick (j z) ((width f).x-f.gap) := by
  apply hj.check hr rfl b rfl
  · have := f.high; simp only [width];omega
  have := width_length f;omega
theorem Trial.invariant [CharP E 2130706433] [Infinite E]
    (h : Trial B d R v P T j a) (w : Window f a) (b : f.Basis)
    (hj : JetData f ι u d j T 2 precision) (hn : testDet b d R ι u ∉ Ideal.span {R}) :
    testDet b d R ι u ∈ P ∧ Tangent ((scalarMotion d R).differential d) P := by
  have ht := h.duty.witness_tariff b ι u
  have hs := h.still ht (witness_order b hj h.regular) (w.slack b)
  refine ⟨hs 0 (by decide),?_⟩
  rcases le_or_gt (affineHilbertPolynomial P).leadingCoeff (33000*v*R.totalDegree) with he|he
  · exact h.aux he
  exact h.large he ht hn (width_max b) hs
end Dew71
end
end

/- AtlasDewPacket71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable {κ₀ : K →+* k}
variable [CharP E 2130706433]
structure RegularPacket (k : Type) [Field k] [Algebra (Polynomial k) E]
    (f : Family) (j : K → Fin 3 → E) (ι : K →+* E) (d : Derivation ℤ E E)
    (R : MvPolynomial (Fin 3) E) (T : Finset K) : Prop where
  jets : JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j T 2 precision
  regular : ∀ z ∈ T,(scalarMotion d R).Regular d (j z)
  sites : ∀ z ∈ T,j z ∈ zeroLocus E (Ideal.span {R})
  lift : ∃ κ₀ : K →+* k, ι = (lifted E).comp κ₀
  natural : NaturalDeriv k d
  short : ShortEq k R
theorem RegularPacket.sub (p : RegularPacket k f j ι d R T) (hs : S ⊆ T) :
    RegularPacket k f j ι d R S :=
  ⟨p.jets.sub hs le_rfl,fun z hz => p.regular z (hs hz),fun z hz => p.sites z (hs hz),
    p.lift,p.natural,p.short⟩
theorem RegularPacket.rank (p : RegularPacket k f j ι d R T) (q : Duty B d R v)
    (h : Active P T j m) (hm : R ∈ P)
    (ht : Tangent ((scalarMotion d R).differential d) P) (b : f.Basis)
    (hs : testDet b d R ι (ν Polynomial.X) ∈ P)
    (hc : ChartBound k P (testDet b d R ι (ν Polynomial.X)) m) :
    Cap (load P T j (fun _ => 1)) (m+1)
      (closedScale m v * (affineHilbertPolynomial P).leadingCoeff) := by
  obtain ⟨κ₀,hι⟩ := p.lift
  have hh : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0 := by
    intro i hi
    rw [←Nat.cast_add_one]
    exact fun he => Nat.not_dvd_of_pos_of_lt (by omega) hi ((CharP.cast_eq_zero_iff _ _ _).mp he)
  have hw := q.speed
  rw [q.index,q.height] at hw
  exact h.closed p.jets p.regular ht hs (width_order b) hι p.natural hh (width_valid b) (show (width f).x ≤ 2*f.gap from min_le_left ..)
    (width_length f) (by decide) q.pos hw hm p.short hc
theorem RegularPacket.transverse (p : RegularPacket k f j ι d R T)
    (w : Window f a) (b : f.Basis)
    (hn : testDet b d R ι (ν Polynomial.X) ∉ Ideal.span {R}) (h : Trial B d R v P T j a) : False := by
  obtain ⟨hm,ht⟩ := h.invariant w b p.jets hn
  have hc := p.rank h.duty h.toActive h.mem ht b hm
    (chart_two h.mem p.short h.duty.prime hn hm (.inr rfl))
  apply h.excess
  refine cap_mono hc (fun _ => le_rfl) ?_
  have hg := h.duty.grow h.dimension
  have hv : 1 ≤ (v:ℚ) := by exact_mod_cast h.duty.pos
  have hp := curve_one h.prime h.dimension
  have ha : (75184:ℚ) ≤ a := by exact_mod_cast h.allowed
  have h₁ := mul_le_mul_of_nonneg_left hv (zero_le_one.trans hp)
  change (45:ℚ) * _ ≤ _
  rw [show (0:ℕ)+1 = 1 from rfl,pow_one] at hg
  linarith only [h₁,hp,hg,mul_le_mul_of_nonneg_right ha
    (coeff_nonneg (B:=B.chart E) (show dim P ≤ 1 from h.dimension.le))]
end Dew71
end
end

/- AtlasDewSurfaceRate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable {κ₀ : K →+* k}
variable [CharP E 2130706433]
theorem RegularPacket.curve_cap (p : RegularPacket k f j ι d R T) (q : Duty B d R v)
    (w : Window f a) (b : f.Basis)
    (hn : testDet b d R ι (ν Polynomial.X) ∉ Ideal.span {R}) :
    RateCap (B.chart E) (Ideal.span {R}) T j (fun _ => 1) 1 ((a:ℚ)/(1:ℕ)) := by
  intro P hP hp hd
  rw [←load_incident P T j _, Nat.cast_one,div_one]
  have ha := w.allow
  by_cases h₂ : (incident P T j).card ≤ 1
  · exact load_unit hd (by exact_mod_cast (show (incident P T j).card ≤ a by omega))
  by_contra ht
  have p' := p.sub (incident_sub (P:=P) (u:=j))
  exact p'.transverse w b hn ⟨⟨hp,hd,by decide,fun _ hz => (mem_incident.mp hz).2,
    by omega⟩,q,hP (Ideal.mem_span_singleton_self _),p'.jets.inj,ha,p'.regular,ht⟩
theorem RegularPacket.surface_cap (p : RegularPacket k f j ι d R T) (q : Duty B d R v)
    (w : Window f a) (b : f.Basis) :
    Cap (load (Ideal.span {R}) T j (fun _ => 1)) 2
      ((a:ℚ)*(a+1)*coeff (B.chart E) (Ideal.span {R}) 2) := by
  have ha := w.allow
  have ha' : (75184:ℚ) ≤ a := by exact_mod_cast ha
  have ha₂ : (120000000:ℚ) ≤ (a:ℚ)*(a+1) := by nlinarith
  have hp := Ideal.isPrime_span_singleton_of_prime q.prime
  by_cases hn : testDet b d R ι (ν Polynomial.X) ∈ Ideal.span {R}
  · by_cases hc : T.card ≤ 1
    · exact load_unit q.dim_eq (le_trans (show (T.card:ℚ) ≤ 1 by exact_mod_cast hc) (by linarith only [ha₂]))
    have h : Active (Ideal.span {R}) T j 1 := ⟨hp,q.dim_eq,by decide,p.sites,by omega⟩
    have hm := Ideal.mem_span_singleton_self R
    have hr := p.rank q h hm (Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _))
      b hn (chart_three hm p.short q.prime.ne_zero)
    refine cap_mono hr (fun _ => le_rfl) ?_
    have hg := q.grow q.dim_eq
    have hv : 1 ≤ (v:ℚ) := by exact_mod_cast q.pos
    have hp' : 0 ≤ (affineHilbertPolynomial (Ideal.span {R})).leadingCoeff :=
      (leadingCoeff_affineHilbertPolynomial_pos hp.ne_top).le
    have h₀ := mul_le_mul_of_nonneg_left (show (v:ℚ) ≤ (v:ℚ)^2 by nlinarith) hp'
    change (120000000:ℚ)*(v:ℚ)*_ ≤ _
    linarith only [h₀,hg,mul_le_mul_of_nonneg_right ha₂
      (coeff_nonneg (B:=B.chart E) q.dim_eq.le)]
  · simpa only [Nat.cast_one,div_one] using (p.curve_cap q w b hn).surface
      (by omega) (by decide) _ le_rfl hp q.dim_eq
theorem RegularPacket.count (p : RegularPacket k f j ι d R T) (q : Duty B d R v)
    (w : Window f a) (b : f.Basis) :
    (T.card:ℚ) ≤ (a:ℚ)*(a+1)*(2*coeff (B.chart E) (Ideal.span {R}) 2) := by
  have hc := Aster71.cap_points (d:=2) (by simp) p.sites (p.surface_cap q w b)
  norm_num [Nat.factorial] at hc
  linarith only [hc]
end Dew71
end
end

/- AtlasDewTile71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
open Atlas71 Atlas71.Multi
open Atlas71.Physical (threeSlots)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
theorem ordinary_sum (x : Fin 3 →₀ ℕ) :
    Finsupp.weight (fun _ => (1:ℕ)) x = jetF threeSlots x := by
  rw [Finsupp.weight_eq_sum,Fin.sum_univ_three]
  change x 0 • (1:ℕ) + x 1 • (1:ℕ) + x 2 • (1:ℕ) = x 0 + x 1 + x 2
  simp
theorem index_sum (x : Fin 3 →₀ ℕ) :
    Finsupp.weight Fin.val x = idxF threeSlots x := by
  rw [Finsupp.weight_eq_sum,Fin.sum_univ_three]
  change x 0 • (0:ℕ) + x 1 • (1:ℕ) + x 2 • (2:ℕ) = x 1 + 2*x 2
  simp [mul_comm]
def wedge (E : Type) [Field E] (s v : ℕ) := boxSpace threeSlots E (2*s) (2*v) zeroS
theorem inside_iff (hs : v ≤ s) (n : ℕ) (x : Fin 3 →₀ ℕ) :
    inside (fun _ => 1) Fin.val (2*s) (2*v) n x ↔ x ∈ n • box threeSlots (2*s) (2*v) zeroS := by
  rw [inside,ordinary_sum,index_sum,box_powers threeSlots (by omega : 2*v ≤ 2*s),
    mul_comm (2*s),mul_comm (2*v),mul_left_comm n 2 v]
  exact ⟨fun h => ⟨h.1,h.2,fun i => Fin.elim0 i⟩,fun h => ⟨h.1,h.2.1⟩⟩
def double (hv : 1 ≤ v) (hs : v ≤ s) : Box (Fin 3) where
  S := fun _ => 1
  T := Fin.val
  a := 2*s
  b := 2*v
  positive := fun _ => le_rfl
  first := fun _ => by omega
  second := fun i => by omega
  split := by
    intro n x h
    rw [inside_iff hs,succ_nsmul,Set.mem_add] at h
    obtain ⟨u,hu,t,ht,rfl⟩ := h
    exact ⟨u,t,rfl,(inside_iff hs _ _).mpr hu,(inside_iff hs _ _).mpr (by rwa [one_nsmul])⟩
theorem wedge_var (hv : 1 ≤ v) (hs : v ≤ s) (i : (double hv hs).Exps 1) :
    ((double hv hs).chart E).tile (MvPolynomial.X i) ∈ wedge E s v := by
  rw [Box.tile_var,wedge,boxSpace,mem_restrictSupport_iff]
  have h := (inside_iff hs 1 i.val).mp i.property
  rw [one_nsmul] at h
  intro y hy
  rwa [Finset.mem_singleton.mp (support_monomial_subset hy)]
theorem tile_map {σ τ : Type} (M : Submodule E (MvPolynomial σ E))
    (π : MvPolynomial τ E →ₐ[E] MvPolynomial σ E)
    (hu : (1:MvPolynomial σ E) ∈ M) (hx : ∀ i, π (MvPolynomial.X i) ∈ M)
    {p : MvPolynomial τ E} (hp : p.totalDegree ≤ n) : π p ∈ M^n := by
  have h (d : τ →₀ ℕ) (a : E) (hd : d.degree ≤ n) :
      π (monomial d a) ∈ M^n := by
    have hc : π (C a) ∈ M^0 := by
      rw [pow_zero]
      exact Submodule.mem_one.mpr ⟨a,(π.commutes a).symm⟩
    clear hp
    induction n generalizing d with
    | zero =>
      rw [(Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero hd),monomial_zero']
      exact hc
    | succ n ih =>
      by_cases he : d = 0
      · rw [he,monomial_zero']
        exact power_inc hu (Nat.zero_le _) hc
      obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr he
      have hl : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      have hg := congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
      rw [map_add,Finsupp.degree_single] at hg
      have hm := Submodule.mul_mem_mul (ih (d-Finsupp.single i 1) (by omega)) (hx i)
      rw [pow_succ]
      rw [←map_mul,MvPolynomial.X,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le hl] at hm
      exact hm
  conv_rhs => rw [as_sum p,map_sum]
  exact Submodule.sum_mem _ fun u hu => h u _ (Finset.sup_le_iff.mp hp u hu)
theorem wedge_lift (hv : 1 ≤ v) (hs : v ≤ s) (h : R ∈ (wedge E s v)^n) :
    ((double hv hs).chart E).lifts R n := by
  have hi := box_pow threeSlots h
  rw [boxSpace,mem_restrictSupport_iff] at hi
  apply Box.lift
  · intro x hx
    change Finsupp.weight (fun _ => (1:ℕ)) x ≤ (2*s)*n
    rw [ordinary_sum,mul_comm]
    exact (hi hx).1
  intro x hx
  change Finsupp.weight Fin.val x ≤ (2*v)*n
  rw [index_sum,mul_comm]
  exact (hi hx).2.1
end Dew71
end
end

/- AtlasDewWedge71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
open Atlas71 Atlas71.Multi
open Atlas71.Physical (threeSlots)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
theorem wedge_rank (hv : 1 ≤ v) (hs : v ≤ s) (P : Ideal (MvPolynomial Coord E)) (n : ℕ) :
    (affineHilbertFunction (((double hv hs).chart E).pull P) n:ℤ) =
    col P ((wedge E s v)^n) := by
  let G := (double hv hs).chart E
  let L := (G.factor P).toLinearMap.domRestrict (quotientDegreeLE (G.pull P) n)
  have hi : Function.Injective L :=
    fun _ _ h => Subtype.ext ((G.factor_bij P).1 h)
  have he : LinearMap.range L = ((wedge E s v)^n).map (Ideal.Quotient.mkₐ E P).toLinearMap := by
    ext x
    constructor
    · rintro ⟨⟨x,hx⟩,rfl⟩
      obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hx
      exact ⟨G.tile p,tile_map _ _ (box_one threeSlots) (wedge_var hv hs) hp,rfl⟩
    rintro ⟨p,hp,rfl⟩
    obtain ⟨Q,hQ,he⟩ := wedge_lift hv hs hp
    refine ⟨⟨Ideal.Quotient.mk _ Q,mk_mem_quotientDegreeLE hQ⟩,?_⟩
    change Ideal.Quotient.mk P (((double hv hs).chart E).tile Q) = _
    rw [he]
    rfl
  rw [Atlas71.Multi.col,←he,LinearMap.finrank_range_of_inj hi]
  rfl
theorem wedge_good (E : Type) [Field E] (s v : ℕ) : Good (wedge E s v) :=
  box_good ..
theorem wedge_ample (hv : 1 ≤ v) (hs : v ≤ s) : Ample (wedge E s v) :=
  ample_coords (box_one threeSlots)
    (box_X threeSlots (fun i => Fin.elim0 i) (by omega) (by omega))
theorem wedge_degree [Infinite E] (hv : 1 ≤ v) (hs : v ≤ s) (hd : dim P ≤ 2) :
    mixed P [wedge E s v,wedge E s v] =
      2*coeff ((double hv hs).chart E) P 2 := by
  have hh := pure_symbol P (wedge_good E s v) (wedge_ample hv hs) hd
  let G := (double hv hs).chart E
  have hx : (affineHilbertPolynomial (G.pull P)).natDegree ≤ 2 := (G.dimension P).trans_le hd
  have h : ∀ᶠ m : ℕ in Filter.atTop, (affineHilbertPolynomial (G.pull P)).eval (m:ℚ) =
      ((col P ((wedge E s v)^m):ℤ):ℚ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial (G.pull P)] with m hm
    rw [hm,←wedge_rank hv hs,Int.cast_natCast]
  have ht := coeff_agree hx h hh
  rw [show Nat.factorial 2 = 2 from rfl,Nat.cast_ofNat] at ht
  exact ht
end Dew71
end
end

/- AtlasDewVolume71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
open Atlas71 Atlas71.Multi
open Atlas71.Physical (threeSlots)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
section Area
variable [Infinite E] {d : ℕ} {f : MvPolynomial (Fin 3) E}
local notation "botD" => (⊥ : Ideal (MvPolynomial (Fin 3) E))
theorem wedge_volume (hw : 1 ≤ w) (hd : w ≤ d) :
    mixed botD [wedge E d w,wedge E d w,wedge E d w] = 6*(w:ℚ)^2*(2*d-w) := by
  have hx : dim botD ≤ 3 := by simp
  have hh := pure_symbol botD (wedge_good E d w) (wedge_ample hw hd) hx
  have hv := (VolumeLaw.box (D:=2*d) (m:=w) zeroS (fun i => Fin.elim0 i)
    (by omega) (by omega)).lead
  simp only [Fintype.card_fin,Nat.add_zero,Finset.univ_eq_empty,prod_empty,mul_one] at hv
  have he : (fun i => col botD ((wedge E d w)^i)) =
      fun i : ℕ => (((i*(w)+1)^2 * (i*(2*d-w)+1) : ℕ) : ℤ) := by
    funext i
    have := ((wedge_good E d w).pow i).2
    rw [col_bot,wedge,boxSpace_rank threeSlots E (m:=w) (by omega)]
    simp
  rw [he] at hh
  change (symbol botD (List.replicate 3 (wedge E d w)):ℚ) = _
  rw [← hv.unique hh,Int.cast_natCast]
  norm_num [Nat.cast_sub (show w ≤ 2*d by omega),Nat.factorial]
  ring
theorem wedge_cut (hw : 1 ≤ w) (hd : w ≤ d) (hf : f ≠ 0)
    (he : f ∈ boxSpace threeSlots E d w zeroS) :
    mixed (Ideal.span {f}) [wedge E d w,wedge E d w] ≤ 3*(w:ℚ)^2*(2*d-w) := by
  have hx : dim botD ≤ 2+1 := by simp
  have hd' : 2*w ≤ 2*d := by omega
  have hs := box_sharp threeSlots hd' zeroS hf
  change Sharp (wedge E d w) _ _ at hs
  have hq := hs.symbol (wedge_ample hw hd) (wedge_good E d w) (envelope_good threeSlots f) hx
  have hu : (envelope threeSlots f)^2 ≤ wedge E d w := by
    rw [wedge]
    intro u h
    exact box_pow threeSlots (pow_le_pow_left' (envelope_le threeSlots he) 2 h)
  have hl := ProperList.replicate (wedge_good E d w) 2
  have hm := mixed_mono hl hx ((envelope_good threeSlots f).pow 2) (wedge_good E d w) hu
  rw [mixed_pow hl hx (envelope_good threeSlots f) 2] at hm
  have ha := wedge_volume (E:=E) hw hd
  change mixed botD (List.replicate 3 (wedge E d w)) = _ at ha
  change _ ≤ mixed botD (List.replicate 3 (wedge E d w)) at hm
  rw [ha,mixed,hq] at hm
  change (symbol (Ideal.span {f}) (List.replicate 2 (wedge E d w)):ℚ) ≤ _
  norm_num only [Nat.cast_ofNat] at hm
  linarith only [hm]
end Area
end Dew71
end
end

/- AtlasDewCharge71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
open Atlas71 Atlas71.Multi
open Atlas71.Physical (threeSlots)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
theorem total_equal (R : MvPolynomial (Fin 3) E) :
    wt (jetF threeSlots) R = R.totalDegree := by
  unfold wt MvPolynomial.totalDegree
  apply Finset.sup_congr rfl
  intro x _
  rw [←ordinary_sum]
  rw [Finsupp.weight_eq_sum,Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp
theorem full_area [Infinite E] (hp : Prime R) (hv : 1 ≤ v)
    (hw : WeightCap Fin.val v R) :
    2*coeff ((double hv (le_max_right R.totalDegree v)).chart E) (Ideal.span {R}) 2 ≤
      3*(v:ℚ)^2*(2*max (R.totalDegree:ℚ) v-v) := by
  have hd := prime_first (Ideal.isPrime_span_singleton_of_prime hp)
    hp.ne_zero (Ideal.mem_span_singleton_self R)
  rw [←wedge_degree hv (le_max_right ..) hd,←Nat.cast_max]
  apply wedge_cut hv (le_max_right ..) hp.ne_zero
  rw [box_mem,total_equal]
  exact ⟨le_max_left ..,Finset.sup_le fun x hx => by rw [←index_sum];exact hw _ hx,
    fun i => Fin.elim0 i⟩
theorem double_duty [Infinite E] (hp : Prime R) (hv : 1 ≤ v) (hc : v ≤ 40)
    (hw : WeightCap Fin.val v R) (ht : 1 ≤ R.totalDegree)
    (hm : R.totalDegree ≤ 204) (hl : v ≤ 2*R.totalDegree) :
    Duty (double hv (le_max_right R.totalDegree v)) d R v := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
    (Ideal.isPrime_span_singleton_of_prime hp).ne_top
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hd
  refine ⟨rfl,rfl,rfl,Nat.mul_le_mul_left _ (le_max_right ..),hv,hc,ht,hm,hp,Nat.succ.inj hd,
    ?_,?_,(full_area hp hv hw).trans ?_⟩
  · exact Implicit.small _ _ _ _ _ (after_one 2) (WeightCap.of_total (le_refl R.totalDegree))
      (by change 1 ≤ 2 * max R.totalDegree v;omega)
      (by change 2*(R.totalDegree-1)+0 ≤ 2 * max R.totalDegree v;omega)
  · exact Implicit.small _ _ _ _ _ (after_index 2) hw (Nat.zero_le _)
      (by change 2*(v-2)+1 ≤ 2*v;omega)
  have hx : 2*max (R.totalDegree:ℚ) v-v ≤ 2*R.totalDegree := by
    have hq : (v:ℚ) ≤ 2*R.totalDegree := by exact_mod_cast hl
    rcases le_total (R.totalDegree:ℚ) v with h|h
    · rw [max_eq_right h];linarith
    rw [max_eq_left h];linarith
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (v:ℚ))]
end Dew71
end
end

/- AtlasDewBill71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable {κ₀ : K →+* k}
variable [CharP E 2130706433]
open Iris71 Iris71.Geo Iris71.Dual
theorem RegularPacket.bill (p : RegularPacket k f j ι d R T) (w : Window f a)
    (hp : Prime R) (hv : 1 ≤ v) (hc : v ≤ 40) (hw : WeightCap Fin.val v R)
    (ht : 1 ≤ R.totalDegree) (hm : R.totalDegree ≤ 204) (hl : v ≤ 2*R.totalDegree)
    (hi : Iris71.Link.jet θ R.totalDegree v ≤ c) :
    (T.card:ℚ) ≤ (a:ℚ)*(a+1)*(4*c^3/V^2) := by
  obtain ⟨b⟩ := f.basis
  have hh := p.count (double_duty hp hv hc hw ht hm hl) w b
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h := Ruling.stage_arithmetic ⟨by positivity,by exact_mod_cast hl⟩ hi
  rw [show (16:ℚ)*c^3/V^2 = 4*(4*c^3/V^2) by ring] at h
  linarith only [full_area hp hv hw,h]
end Dew71
end
end

/- AtlasDewDecode71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable {κ₀ : K →+* k}
variable [CharP E 2130706433]
open ProximityPrize.Benchmark
def pulse (P : Polynomial k) (i : Coord) := Polynomial.derivative^[i.val] P
def fieldJet (E : Type) [Field E] [Algebra (Polynomial k) E] (ρ : K →+* k)
    (f : Family) (z : K) (i : Coord) := algebraMap (Polynomial k) E (pulse ((f.g z).map ρ) i)
theorem field_aligned (ρ : K →+* k) (hd : NaturalDeriv k d) (f : Family) (z : K) :
    Aligned d (fieldJet E ρ f z) 2 := by
  intro i hi
  rw [fieldJet,hd]
  exact congrArg ν (Function.iterate_succ_apply' Polynomial.derivative _ _).symm
theorem sample_init (ρ : K →+* k) (f : Family) (z : K) :
    fieldJet E ρ f z 0 =
      (translate ((lifted E).comp ρ) (ν Polynomial.X) (f.g z)).coeff 0 := by
  rw [translate,Polynomial.taylor_coeff_zero,←Polynomial.map_map,fresh_eval]
  rfl
theorem sample_inj (ρ : K →+* k) (f : Family) :
    Set.InjOn (fun z => fieldJet E ρ f z 0) (f.labels : Set K) := by
  intro x hx y hy he
  exact f.inj hx hy
    (Polynomial.map_injective _ ρ.injective (IsFractionRing.injective (Polynomial k) E he))
theorem sample_fresh (ρ : K →+* k) (i : Koala73.Protocol.I) :
    nodeAt ((lifted E).comp ρ) (ν Polynomial.X) i ≠ 0 := by
  intro he
  exact Polynomial.X_ne_C (ρ (P1.node i))
    (IsFractionRing.injective (Polynomial k) E (sub_eq_zero.mp he).symm)
theorem sample_char (n : ℕ) (hn : n+1 < precision) : (n+1:E) ≠ 0 := by
  rw [←Nat.cast_add_one]
  exact fun he => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n)
    (hn.trans (by decide : precision < 2130706433)) ((CharP.cast_eq_zero_iff E 2130706433 _).mp he)
theorem sample_data (ρ : K →+* k) (hd : NaturalDeriv k d) (f : Family) :
    JetData f ((lifted E).comp ρ) (ν Polynomial.X) d (fieldJet E ρ f)
      f.labels 2 precision :=
  ⟨fun c => hd.constant (ρ c),hd.var,sample_char (E:=E),sample_fresh (E:=E) ρ,Subset.rfl,
    sample_inj ρ f,fun z _ => sample_init ρ f z,fun z _ => field_aligned ρ hd f z⟩
theorem regular_make (ρ : K →+* k) (hd : NaturalDeriv k d) (f : Family) (hs : T ⊆ f.labels)
    (hh : ShortEq k R) (hz : ∀ z ∈ T,eval (fieldJet E ρ f z) R = 0)
    (he : ∀ z ∈ T,eval (fieldJet E ρ f z) (pderiv 2 R) ≠ 0) :
    RegularPacket k f (fieldJet E ρ f) ((lifted E).comp ρ) d R T := by
  refine ⟨(sample_data ρ hd f).sub hs le_rfl,
    fun z h => (field_aligned ρ hd f z).full_regular (hz z h) (he z h),?_,⟨ρ,rfl⟩,hd,hh⟩
  intro z h p hp
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [aeval_eq_eval,map_mul,hz z h,zero_mul]
end Dew71
end
end

/- AtlasDewLocalize71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71.Raw
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev den (k : Type) [Field k] :=
  (nonZeroDivisors (Polynomial k)).map (MvPolynomial.C (σ:=Coord))
theorem base_inj : Function.Injective toE :=
  MvPolynomial.map_injective _ (IsFractionRing.injective ..)
theorem base_ne (h : H ≠ 0) : toE H ≠ 0 := (map_ne_zero_iff _ base_inj).mpr h
theorem base_support (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).support = H.support := support_map_of_injective _ (IsFractionRing.injective ..)
theorem base_degree (H : MvPolynomial Coord (Polynomial k)) :
    (toE H).totalDegree = H.totalDegree := by rw [totalDegree,totalDegree,base_support]
theorem disjoint (h : 0 < H.totalDegree) :
    Disjoint (den k : Set (MvPolynomial Coord (Polynomial k))) (Ideal.span {H}) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ hh
  have hn : MvPolynomial.C p ≠ (0 : MvPolynomial Coord (Polynomial k)) :=
    (map_ne_zero_iff _ (C_injective _ _)).mpr (nonZeroDivisors.ne_zero hp)
  obtain ⟨F,hF⟩ := Ideal.mem_span_singleton.mp hh
  have h' : H*F ≠ 0 := hF ▸ hn
  have he := congrArg MvPolynomial.totalDegree hF
  rw [totalDegree_C,totalDegree_mul_of_isDomain
    (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')] at he
  omega
theorem local_prime (h : Prime H) (hd : 0 < H.totalDegree) : Prime (toE H) := by
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (den k) (MvPolynomial Coord E)
    _ (Ideal.isPrime_span_singleton_of_prime h) (disjoint hd)
  rw [Ideal.map_span,Set.image_singleton,algebraMap_def] at hp
  exact (Ideal.span_singleton_prime (base_ne h.ne_zero)).mp hp
def flip : MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k) :=
  eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))
theorem flip_C (p : Polynomial k) :
    flip (MvPolynomial.C p) = Polynomial.map MvPolynomial.C p :=
  eval₂Hom_C ..
theorem flip_X (i : Coord) :
    flip (MvPolynomial.X i : MvPolynomial Coord (Polynomial k)) =
      Polynomial.C (MvPolynomial.X i) :=
  by rw [flip,MvPolynomial.eval₂Hom_X']
theorem flip_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    ((flip F).coeff n).coeff a = (F.coeff a).coeff n := by
  induction F using MvPolynomial.induction_on generalizing a with
  | C p =>
    rw [flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add F G ih ih' =>
    rw [map_add,Polynomial.coeff_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,ih',
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add]
  | mul_X F i ih =>
    rw [map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
    split <;> simp [ih]
theorem flip_ne (h : H ≠ 0) : flip H ≠ 0 := by
  intro he
  apply h
  ext a n
  rw [←flip_coeff,he]
  simp
theorem flip_bound : (flip H).natDegree ≤ n ↔ ∀ a, (H.coeff a).natDegree ≤ n := by
  constructor
  · intro h a
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [←flip_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)];rfl
  intro h
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext a
  rw [flip_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt ((h a).trans_lt hi)];rfl
theorem flip_le (h : F ≠ 0) (hd : H ∣ F) :
    (flip H).natDegree ≤ (flip F).natDegree :=
  Polynomial.natDegree_le_of_dvd (map_dvd flip hd) (flip_ne h)
end Dew71.Raw
end
end
end

-- Source module Frost093
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPrimitive71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {ρ : K →+* k} {Z₁ Z₂ : MvPolynomial (Fin 3) (Polynomial k)}
open Module
open Raw
theorem capture (hr : Prime R) (hf : Z₁ ≠ 0) (hd : R ∣ toE Z₁) :
    ∃ H, H ∣ Z₁ ∧ Prime H ∧ R ∣ toE H := by
  induction Z₁ using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hf rfl)
  | h₂ a ha => exact False.elim (hr.not_isUnit (isUnit_of_dvd_unit hd (ha.map toE)))
  | h₃ a p ha hp ih =>
    rw [map_mul] at hd
    rcases hr.dvd_or_dvd hd with he | he
    · exact ⟨p,dvd_mul_right ..,hp,he⟩
    obtain ⟨Q,hQ,hq,hx⟩ := ih ha he
    exact ⟨Q,hQ.trans (dvd_mul_left ..),hq,hx⟩
theorem factor_short (hF : (flip Z₁).natDegree ≤ 600000000)
    (ht : Z₁.totalDegree ≤ 500) : ShortEq k (toE Z₁) := by
  refine ⟨Z₁,1500,668288000,⟨?_,?_⟩,by decide,rfl⟩
  · intro m hm
    have h := flip_bound.mp hF m
    have hd : m.degree ≤ 500 := (le_totalDegree hm).trans ht
    omega
  · intro m hm
    have hd : m.degree ≤ 500 := (le_totalDegree hm).trans ht
    rw [index_sum]
    change m.degree + (m 1 + 2*m 2) ≤ 1500
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_three] at hd ⊢
    omega
theorem prime_scale (hr : Prime R) (hf : Z₁ ≠ 0) (hd : R ∣ toE Z₁)
    (hF : (flip Z₁).natDegree ≤ 600000000) (ht : Z₁.totalDegree ≤ 500) :
    ∃ a : E, a ≠ 0 ∧ ShortEq k (C a * R) := by
  obtain ⟨H,hH,hp,hdiv⟩ := capture hr hf hd
  have hn := base_ne (E:=E) hp.ne_zero
  have hd' : 0 < H.totalDegree := by
    by_contra! he
    have h := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
    rw [h,map_C] at hn hdiv
    have hv := (map_ne_zero_iff _ (C_injective ..)).mp hn
    exact hr.not_isUnit (isUnit_of_dvd_unit hdiv ((isUnit_iff_ne_zero.mpr hv).map C))
  have he := hr.associated_of_dvd (local_prime hp hd') hdiv
  obtain ⟨u,hu⟩ := hdiv
  have h₀ := (dvd_dvd_iff_associated.mpr he).2
  have h₁ : u.totalDegree = 0 := by
    obtain ⟨t,h⟩ := h₀
    have hc := congrArg MvPolynomial.totalDegree h
    rw [totalDegree_mul_of_isDomain hn (by intro hz;rw [hz,mul_zero] at h;exact hr.ne_zero h)] at hc
    have hu' := congrArg MvPolynomial.totalDegree hu
    rw [totalDegree_mul_of_isDomain hr.ne_zero (by intro hz;rw [hz,mul_zero] at hu;exact hn hu)] at hu'
    omega
  rw [totalDegree_eq_zero_iff_eq_C.mp h₁,mul_comm] at hu
  refine ⟨u.coeff 0,fun hz => hn (by rw [hu,hz,map_zero,zero_mul]),?_⟩
  rw [←hu]
  refine factor_short ((flip_le hf hH).trans hF) (le_trans ?_ ht)
  obtain ⟨t,rfl⟩ := hH
  rw [totalDegree_mul_of_isDomain hp.ne_zero (right_ne_zero_of_mul hf)]
  omega
end Dew71
end
end

/- AtlasDewRows71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
open Module
theorem row_bound (hr : R ≠ 0) (ht : R.totalDegree ≤ 204) :
    affineHilbertFunction (Ideal.span {R}) 500 ≤ 16673702 := by
  have he := affineHilbertFunction_span_singleton hr (ht.trans (by decide : 204 ≤ 500))
  have hk : Nat.choose 299 3 ≤ Nat.choose (500-R.totalDegree+3) 3 :=
    Nat.choose_le_choose 3 (by omega)
  rw [Nat.card_fin,show 500+3=503 by decide,show Nat.choose 503 3 = 21084251 by
    rw [Nat.choose_eq_descFactorial_div_factorial];decide] at he
  rw [show Nat.choose 299 3 = 4410549 by rw [Nat.choose_eq_descFactorial_div_factorial];decide] at hk
  have hu : (4410549:ℚ) ≤ Nat.choose (500-R.totalDegree+3) 3 := by exact_mod_cast hk
  apply Nat.cast_le (α:=ℚ) |>.mp
  norm_num only [Nat.cast_ofNat] at he ⊢
  linarith only [he,hu]
theorem select_rows (hr : R ≠ 0) (ht : R.totalDegree ≤ 204)
    (he : ∀ z ∈ T,eval (j z) R = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → ↥T), Fintype.card ι ≤ 16673702 ∧
      ∀ Q : MvPolynomial Coord E, Q.totalDegree ≤ 500 →
      (∀ i, eval (j (z i)) Q = 0) → ∀ y ∈ T,eval (j y) Q = 0 := by
  let I := Ideal.span {R}
  let D := quotientDegreeLE I 500
  have h₀ (z : T) : ∀ p ∈ I, aeval (j z.val) p = 0 := by
    intro p hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [aeval_eq_eval,map_mul,he _ z.property,zero_mul]
  let e (z : T) : D →ₗ[E] E :=
    (Ideal.Quotient.liftₐ I (aeval (j z.val)) (h₀ z)).toLinearMap.domRestrict D
  obtain ⟨ι,z,hz,hs,hi⟩ := exists_linearIndependent' E e
  let := Fintype.ofInjective z hz
  refine ⟨ι,inferInstance,z,?_,?_⟩
  · have h := hi.fintype_card_le_finrank
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one] at h
    exact h.trans (row_bound hr ht)
  intro Q hQ hz' y hy
  let x : D := ⟨Ideal.Quotient.mk I Q,mk_mem_quotientDegreeLE hQ⟩
  have he' (w : T) : e w x = eval (j w.val) Q := by rw [←aeval_eq_eval];rfl
  rw [←show e ⟨y,hy⟩ x = eval (j y) Q from he' _]
  have ha : e ⟨y,hy⟩ ∈ Submodule.span E (Set.range (e ∘ z)) := by
    rw [hs];exact Submodule.subset_span (Set.mem_range_self _)
  refine Submodule.span_induction (p:=fun u _ => u x = 0) ?_ rfl ?_ ?_ ha
  · rintro _ ⟨i,rfl⟩
    exact (he' _).trans (hz' i)
  · intro u v _ _ hu hv
    rw [LinearMap.add_apply,hu,hv,add_zero]
  intro a u _ hu
  rw [LinearMap.smul_apply,hu,smul_zero]
end Dew71
end
end

/- AtlasDewColumns71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
open Module
namespace Columns
abbrev Shape := (Fin 3 →₀ ℕ)
abbrev Form (k : Type) [Field k] := MvPolynomial (Fin 3) (Polynomial k)
variable {x : Shape}
variable {S : Finset Shape} {g : Shape → ℕ}
abbrev Tape (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :=
  (x : S) → Polynomial.degreeLT k (g x.val)
def pack (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    Tape k S g →ₗ[k] Form k where
  toFun v := ∑ x : S,monomial x.val (v x).val
  map_add' v w := by
    simp only [Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,
      RingHom.id_apply,Finset.smul_sum,smul_monomial]
theorem pack_coeff (v : Tape k S g) (x : S) :
    (pack k S g v).coeff x.val = (v x).val := by
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial,Subtype.val_inj]
  simp
theorem pack_out (v : Tape k S g) (hx : x ∉ S) :
    (pack k S g v).coeff x = 0 := by
  simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial]
  refine sum_eq_zero fun y _ => ?_
  split
  · next he => exact False.elim (hx (he ▸ y.property))
  rfl
theorem pack_inj (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    Function.Injective (pack k S g) := by
  intro x y he
  ext i : 1
  exact Subtype.ext (by rw [←pack_coeff,he,pack_coeff])
instance tape_finite : Module.Finite k (Tape k S g) := by
  have (x : S) : Module.Finite k (Polynomial.degreeLT k (g x.val)) :=
    Module.Finite.of_injective (Polynomial.degreeLTEquiv k (g x.val)).toLinearMap
      (Polynomial.degreeLTEquiv k (g x.val)).injective
  unfold Tape
  infer_instance
theorem tape_dim (k : Type) [Field k] (S : Finset Shape) (g : Shape → ℕ) :
    finrank k (Tape k S g) = ∑ x ∈ S,g x := by
  unfold Tape
  rw [Module.finrank_pi_fintype]
  simp only [(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,Fintype.card_fin]
  exact Finset.sum_attach _ _
def monomials (n : ℕ) := Finsupp.degreeLEFinset (Fin 3) n
abbrev Table (k : Type) [Field k] (n r : ℕ) := Tape k (monomials n) (fun _ => r+1)
def expand (k : Type) [Field k] (n r : ℕ) := pack k (monomials n) (fun _ => r+1)
theorem space_dim (k : Type) [Field k] (n r : ℕ) :
    finrank k (Table k n r) = (n+3).choose 3 * (r+1) := by
  have h := tape_dim k (monomials n) (fun _ => r+1)
  rw [monomials] at h
  simp only [sum_const,smul_eq_mul,Finsupp.card_degreeLEFinset,Fintype.card_fin] at h
  exact h
theorem expand_spec (u : Table k n m) :
    (expand k n m u).totalDegree ≤ n ∧ (Raw.flip (expand k n m u)).natDegree ≤ m := by
  constructor
  · apply Finset.sup_le
    intro t ht
    have hx : t ∈ monomials n := by
      by_contra hn
      exact (mem_support_iff.mp ht) (pack_out u hn)
    exact Finsupp.mem_degreeLEFinset.mp hx
  apply Raw.flip_bound.mpr
  intro t
  by_cases he : t ∈ monomials n
  · have hp : (expand k n m u).coeff t = (u ⟨t,he⟩).val := pack_coeff u ⟨t,he⟩
    rw [hp]
    have hh := (u ⟨t,he⟩).property
    rw [Polynomial.mem_degreeLT] at hh
    by_cases hz : (u ⟨t,he⟩).val = 0
    · rw [hz,Polynomial.natDegree_zero];omega
    exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr hh)
  rw [expand,pack_out u he,Polynomial.natDegree_zero]
  omega
theorem pulse_deg (P : Polynomial k) (i : Coord) : (pulse P i).natDegree ≤ P.natDegree := by
  unfold pulse
  induction i.val with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)
theorem row_deg {P : Polynomial k} (hp : P.natDegree ≤ 136576) (u : Table k n m) :
    (eval (pulse P) (expand k n m u)).natDegree ≤ m+136576*n := by
  obtain ⟨ht,h⟩ := expand_spec u
  conv => lhs;rw [(expand k n m u).as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  rw [eval_monomial,Finsupp.prod]
  have h₁ : x.degree ≤ n := (le_totalDegree hx).trans ht
  have h₂ := Raw.flip_bound.mp h x
  refine Polynomial.natDegree_mul_le.trans (le_trans ?_ (show
    ((expand k n m u).coeff x).natDegree + 136576*x.degree ≤ m+136576*n by omega))
  refine Nat.add_le_add_left ((Polynomial.natDegree_prod_le _ _).trans ?_) _
  rw [Finsupp.degree_eq_sum,mul_sum]
  have hh (i : Coord) := Polynomial.natDegree_pow_le_of_le (x i) ((pulse_deg P i).trans hp)
  refine (sum_le_sum_of_subset (Finset.subset_univ x.support)).trans
    (sum_le_sum fun i _ => ?_)
  simpa only [mul_comm] using hh i
end Columns
end Dew71
end
end

/- AtlasDewNull71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {ρ : K →+* k} {Z₁ Z₂ : MvPolynomial (Fin 3) (Polynomial k)}
open Module
namespace Columns
variable {U : Type} [Fintype U]
abbrev colValues (k : Type) [Field k] (n m : ℕ) := Polynomial.degreeLT k (m+136576*n+1)
instance valueFinite (k : Type) [Field k] (n m : ℕ) :
    Module.Finite k (colValues k n m) :=
  Module.Finite.of_injective (Polynomial.degreeLTEquiv k _).toLinearMap
    (Polynomial.degreeLTEquiv k _).injective
theorem value_dim (k : Type) [Field k] (U : Type) [Fintype U] (n m : ℕ) :
    finrank k (U → colValues k n m) = Fintype.card U * (m+136576*n+1) := by
  rw [Module.finrank_pi_fintype]
  simp only [colValues,(Polynomial.degreeLTEquiv k _).finrank_eq,Module.finrank_pi,
    Fintype.card_fin,sum_const,smul_eq_mul,card_univ]
def read (P : Polynomial k) (hp : P.natDegree ≤ 136576) (n m : ℕ) :
    Table k n m →ₗ[k] colValues k n m :=
  let L := ((aeval (pulse P)).toLinearMap.restrictScalars k).comp (expand k n m)
  L.codRestrict (colValues k n m) (by
    intro u
    change aeval (pulse P) (expand k n m u) ∈ Polynomial.degreeLT k _
    rw [aeval_eq_eval,Polynomial.mem_degreeLT]
    by_cases h : eval (pulse P) (expand k n m u) = 0
    · rw [h,Polynomial.degree_zero];exact WithBot.bot_lt_coe _
    exact (Polynomial.natDegree_lt_iff_degree_lt h).mp (Nat.lt_succ_of_le (row_deg hp u)))
theorem pick (x : U → Polynomial k) (hx : ∀ i,(x i).natDegree ≤ 136576)
    (h : Fintype.card U * (m+136576*n+1) < (n+3).choose 3 * (m+1)) :
    ∃ G : MvPolynomial Coord (Polynomial k), G ≠ 0 ∧ G.totalDegree ≤ n ∧
      (Raw.flip G).natDegree ≤ m ∧ ∀ i,eval (pulse (x i)) G = 0 := by
  let L := LinearMap.pi (fun i => read (x i) (hx i) n m)
  have h' : finrank k (U → colValues k n m) < finrank k (Table k n m) := by
    rw [value_dim,space_dim];exact h
  obtain ⟨u,hu,hn⟩ := (show ∃ u,u ∈ LinearMap.ker L ∧ u ≠ 0 from by
    by_contra! he
    exact LinearMap.ker_ne_bot_of_finrank_lt (f:=L) h'
      (eq_bot_iff.mpr (fun u hu => (Submodule.mem_bot _).mpr (he u hu))))
  have hi : expand k n m u ≠ 0 := fun e => hn
    (pack_inj _ _ _ (e.trans (map_zero (expand k n m)).symm))
  refine ⟨_,hi,(expand_spec u).1,(expand_spec u).2,?_⟩
  intro i
  rw [←aeval_eq_eval]
  exact congrArg (fun y : colValues k n m => y.val)
    (congrFun (LinearMap.mem_ker.mp hu) i)
end Columns
end Dew71
end
end

/- AtlasDewFork71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {ρ : K →+* k} {Z₁ Z₂ : MvPolynomial (Fin 3) (Polynomial k)}
open Module
theorem aux_numeric (U : Type) [Fintype U] (hu : Fintype.card U ≤ 16673702) :
    Fintype.card U * (600000000+136576*500+1) < (500+3).choose 3 * (600000000+1) := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) (by decide)
theorem auxiliary (hr : R ≠ 0) (ht : R.totalDegree ≤ 204)
    (hs : T ⊆ f.labels) (he : ∀ z ∈ T,eval (fieldJet E ρ f z) R = 0) :
    ∃ G : MvPolynomial Coord (Polynomial k), G ≠ 0 ∧ G.totalDegree ≤ 500 ∧
      (Raw.flip G).natDegree ≤ 600000000 ∧
      ∀ z ∈ T,eval (fieldJet E ρ f z) (toE G) = 0 := by
  obtain ⟨U,hU,z,hz,hh⟩ := select_rows hr ht he
  let y (i : U) := (f.g (z i)).map ρ
  have hy (i : U) : (y i).natDegree ≤ 136576 := by
    exact (Polynomial.natDegree_map_le ..).trans (f.tight (hs (z i).property))
  obtain ⟨G,hG,hg,hc,hj⟩ := Columns.pick (n:=500) (m:=600000000) y hy (aux_numeric U hz)
  refine ⟨_,hG,hg,hc,hh _ ?_ ?_⟩
  · rw [Raw.base_degree];exact hg
  intro i
  change eval (ν ∘ pulse (y i)) (toE G) = 0
  rw [← map_eval,hj i,map_zero]
def ProperThrough (R : MvPolynomial Coord E) (j : K → Coord → E) (T : Finset K) :=
  ∃ Q, ¬ R ∣ Q ∧ Q.totalDegree ≤ 500 ∧ ∀ z ∈ T,eval (j z) Q = 0
theorem height_fork (hr : Prime R) (ht : R.totalDegree ≤ 204)
    (hs : T ⊆ f.labels) (he : ∀ z ∈ T,eval (fieldJet E ρ f z) R = 0) :
    ProperThrough R (fieldJet E ρ f) T ∨ ∃ a : E, a ≠ 0 ∧ ShortEq k (C a*R) := by
  obtain ⟨G,hG,hg,hc,hj⟩ := auxiliary hr.ne_zero ht hs he
  by_cases hd : R ∣ toE G
  · exact .inr (prime_scale hr hG hd hc hg)
  exact .inl ⟨toE G,hd,by rw [Raw.base_degree];exact hg,hj⟩
end Dew71
end
end

/- AtlasDewField71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [Infinite E]
local notation "ν" => algebraMap (Polynomial k) E
variable {κ₀ : K →+* k}
variable [CharP E 2130706433]
open Iris71 Iris71.Dual
theorem field_bound (w : Window f a) (hp : Prime R) (hv : 1 ≤ v) (hc : v ≤ 40)
    (hw : WeightCap Fin.val v R) (ht : 1 ≤ R.totalDegree) (hm : R.totalDegree ≤ 204)
    (hl : v ≤ 2*R.totalDegree) (hi : Iris71.Link.jet θ R.totalDegree v ≤ c)
    (hs : T ⊆ f.labels) (hz : ∀ z ∈ T,eval (fieldJet E κ₀ f z) R = 0)
    (he : ∀ z ∈ T,eval (fieldJet E κ₀ f z) (pderiv 2 R) ≠ 0) :
    ProperThrough R (fieldJet E κ₀ f) T ∨
      (T.card:ℚ) ≤ (a:ℚ)*(a+1)*(4*c^3/V^2) := by
  rcases height_fork hp hm hs hz with h|⟨t,ht',h'⟩
  · exact .inl h
  right
  obtain ⟨δ,hδ⟩ := natural_exists k E
  have hn : Prime (C t * R) :=
    (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr ht').map C)).prime hp
  have hd : (C t * R).totalDegree = R.totalDegree := by
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn.ne_zero) hp.ne_zero,totalDegree_C,zero_add]
  have hu : WeightCap Fin.val v (C t * R) := by
    intro x hx
    rw [mem_support_iff,coeff_C_mul] at hx
    exact hw x (mem_support_iff.mpr (right_ne_zero_of_mul hx))
  have q := regular_make κ₀ hδ f hs h' (fun z h => by rw [map_mul,hz z h,mul_zero])
    (fun z h => by rw [pderiv_C_mul,map_mul,eval_C];exact mul_ne_zero ht' (he z h))
  exact q.bill w hn hv hc hu (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) (by rwa [hd])
end Dew71
end
end

/- AtlasDewRescale71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
theorem descend_prime {A B : Type} [CommRing A] [CommRing B] (π : A →+* B)
    {r : A} (hp : Prime (π r)) (h : ∀ q : A, π r ∣ π q → r ∣ q) : Prime r := by
  refine ⟨fun he => hp.ne_zero (by rw [he,map_zero]),fun hu => hp.not_isUnit (hu.map π),?_⟩
  intro x y hm
  have hg := map_dvd π hm
  rw [map_mul] at hg
  exact (hp.dvd_or_dvd hg).imp (h x) (h y)
section Dilation
variable {t u : E}
def stepSize (t : E) (i : Fin 3) := if i = 2 then t else 1
def adjust (t : E) : MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E := aeval (fun i : Coord => C (stepSize t i) * (MvPolynomial.X i : MvPolynomial Coord E))
theorem adjust_var (t : E) (i : Coord) :
    adjust t (MvPolynomial.X i) = C (stepSize t i) * MvPolynomial.X i := aeval_X _ _
theorem adjust_scalar (t a : E) :
    adjust t (C a) = C a := (adjust t).commutes a
theorem adjust_inverse (h : t*u = 1) (R : MvPolynomial Coord E) :
    adjust u (adjust t R) = R := by
  have he : (adjust u).comp (adjust t) = AlgHom.id E (MvPolynomial Coord E) := by
    ext i
    rw [AlgHom.comp_apply,adjust_var,map_mul,adjust_scalar,adjust_var,←mul_assoc,←map_mul]
    have hh : stepSize t i * stepSize u i = 1 := by unfold stepSize;split <;> simp [h]
    rw [hh,map_one,one_mul];rfl
  exact DFunLike.congr_fun he R
theorem adjust_support (t : E) (R : MvPolynomial Coord E) :
    (adjust t R).support ⊆ R.support := by
  intro m hm
  by_contra hn
  have hu := mem_support_iff.mp hm
  apply hu
  rw [as_sum R,map_sum,coeff_sum]
  refine sum_eq_zero fun n hn' => ?_
  have he : n ≠ m := fun e => hn (e ▸ hn')
  rw [adjust,aeval_monomial]
  change (C _ * _ : MvPolynomial Coord E).coeff m = 0
  simp only [Finsupp.prod,mul_pow,prod_mul_distrib,←map_pow,←map_prod,←mul_assoc,←map_mul]
  have hb : (∏ i ∈ n.support,(MvPolynomial.X i : MvPolynomial Coord E)^n i) = monomial n 1 := by
    rw [monomial_eq,map_one,one_mul];rfl
  rw [hb,C_mul_monomial]
  simp [coeff_monomial,he]
end Dilation
variable {t u : E}
theorem adjust_prime (h : t*u = 1) (hp : Prime R) : Prime (adjust t R) := by
  apply descend_prime (adjust u).toRingHom
  · change Prime (adjust u (adjust t R))
    rw [adjust_inverse h];exact hp
  intro q hq
  have hh := map_dvd (adjust t) hq
  change adjust t (adjust u _) ∣ adjust t (adjust u q) at hh
  rwa [adjust_inverse ((mul_comm _ _).trans h),adjust_inverse ((mul_comm _ _).trans h)] at hh
theorem adjust_total (h : t*u = 1) (R : MvPolynomial Coord E) :
    (adjust t R).totalDegree = R.totalDegree := by
  have he : (adjust t R).support = R.support := by
    refine Subset.antisymm (adjust_support t R) ?_
    exact (show (adjust u (adjust t R)).support = R.support by rw [adjust_inverse h]) ▸
      adjust_support u (adjust t R)
  rw [totalDegree,totalDegree,he]
theorem adjust_eval (t : E) (x : Coord → E) (R : MvPolynomial Coord E) :
    eval x (adjust t R) = eval (fun i => stepSize t i * x i) R := by
  rw [←aeval_eq_eval,←aeval_eq_eval]
  have he : (aeval x).comp (adjust t) = aeval (fun i => stepSize t i * x i) := by
    ext i
    rw [AlgHom.comp_apply,adjust_var,map_mul,aeval_C,aeval_X,aeval_X]
    rfl
  exact DFunLike.congr_fun he R
theorem adjust_deriv (t : E) (R : MvPolynomial Coord E) :
    pderiv 2 (adjust t R) = C t * adjust t (pderiv 2 R) := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [adjust_scalar,pderiv_C,map_zero,mul_zero]
  | add p q h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add,map_add,mul_add]
  | mul_X p i h =>
    rw [map_mul,pderiv_mul,h,adjust_var,pderiv_C_mul,pderiv_mul,map_add,map_mul,map_mul,adjust_var]
    by_cases he : i = 2
    · subst i
      rw [pderiv_X_self,map_one,show stepSize t 2 = t by simp [stepSize]];ring
    rw [pderiv_X_of_ne he,map_zero]
    ring
end Dew71
end
end

/- AtlasDewBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 3
variable {E F : Type} [Field E] [Field F] {k : Type} [Field k]
variable {P I J D A : Ideal (MvPolynomial (Fin 3) E)}
variable {R Q H G : MvPolynomial (Fin 3) E} {x : Fin 3 → E}
variable {n m i l s v a w b e y : ℕ} {c : ℚ}
variable {f : Family} {ι : K →+* E} {u : E} {d : Derivation ℤ E E} {j : K → Fin 3 → E}
variable {T S : Finset K} {B : Box (Fin 3)} {r : Rate} {basis : f.Basis}
variable {φ : MvPolynomial (Fin 3) E →+* F}
variable [Algebra E F]
local notation "φ₀" => algebraMap E F
local notation "expand₀" => MvPolynomial.map (σ:=Coord) (algebraMap E F)
variable {D₀ : MvPolynomial (Fin 3) F}
def project (l : F →ₗ[E] E) (P : MvPolynomial Coord F) : MvPolynomial Coord E :=
  ∑ m ∈ P.support, monomial m (l (P.coeff m))
theorem project_coeff (l : F →ₗ[E] E) (P : MvPolynomial Coord F) (m : Coord →₀ ℕ) :
    (project l P).coeff m = l (P.coeff m) := by
  rw [project,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
  · intro n _ h
    simp [coeff_monomial,h]
  · intro h
    simp [notMem_support_iff.mp h]
theorem project_mul (l : F →ₗ[E] E) (D₀ : MvPolynomial Coord F) (R : MvPolynomial Coord E) :
    project l (D₀*expand₀ R) = project l D₀ * R := by
  ext m
  rw [project_coeff,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [coeff_map,project_coeff,mul_comm,mul_comm _ (R.coeff z.2),←Algebra.smul_def,map_smul,
    smul_eq_mul]
theorem project_unit (l : F →ₗ[E] E) (hl : l 1 = 1) (R : MvPolynomial Coord E) :
    project l (expand₀ R) = R := by
  ext m
  rw [project_coeff,coeff_map]
  have hh := l.map_smul (R.coeff m) (1:F)
  rwa [Algebra.smul_def,mul_one,hl,smul_eq_mul,mul_one] at hh
theorem descend_dvd (h : expand₀ R ∣ expand₀ Q) : R ∣ Q := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero E (one_ne_zero : (1:F) ≠ 0)
  let b := (l 1)⁻¹ • l
  have hb : b 1 = 1 := by rw [show b 1 = (l 1)⁻¹ * l 1 from rfl,inv_mul_cancel₀ hl]
  obtain ⟨P,hP⟩ := h
  refine ⟨project b P,?_⟩
  rw [←project_unit b hb Q,hP,mul_comm,project_mul,mul_comm]
theorem base_prime (h : Prime (expand₀ R)) : Prime R :=
  descend_prime _ h (fun _ => descend_dvd)
theorem base_support (R : MvPolynomial Coord E) : (expand₀ R).support = R.support :=
  support_map_of_injective _ (algebraMap E F).injective
theorem base_total (R : MvPolynomial Coord E) : (expand₀ R).totalDegree = R.totalDegree := by
  rw [totalDegree,totalDegree,base_support]
end Dew71
end
end
end
end PackFrost093
