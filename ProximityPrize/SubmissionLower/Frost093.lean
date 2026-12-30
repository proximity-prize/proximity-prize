import ProximityPrize.SubmissionLower.Frost090
import ProximityPrize.SubmissionLower.Arc006
import ProximityPrize.SubmissionLower.RevisedEdges
set_option Elab.async false
set_option linter.all false

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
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
end

section
-- Source module Frost092
section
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
end

section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticCount71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static72
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
abbrev T7000 : ℕ := 178315
def Cstat (k : ℕ) : ℕ :=
  max (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k))
theorem Cstat_upper {k : ℕ} (hk : k ≤ 136576) : Cstat k ≤ 548604 := by
  unfold Cstat
  apply max_le
  · omega
  have hd : 0 < T7000 - k := by unfold T7000;omega
  have hh := (Nat.div_lt_iff_lt_mul hd).mpr (show 2*k*(n7000-T7000)+(T7000-k)-1 <
      548603*(T7000-k) by unfold T7000 n7000;omega)
  omega
structure Data71 where
  overhead : ℕ
  word : I → K
structure Decode (M : Data71) (Γ : Finset K) where
  scalar : K → Polynomial K
  distinct : Set.InjOn scalar (Γ : Set K)
  degree : ∀ z ∈ Γ, (scalar z).natDegree ≤ b7000 + M.overhead
  hits : ∀ z ∈ Γ, T7000 ≤ (univ.filter fun i : I => (scalar z).eval (node i) = M.word i).card
def staticJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), 0]
lemma staticJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (staticJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [staticJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem curve_proper_cut_count (M : Data71) {Γ : Finset K}
    (_F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {c : Class4} (_hc : Chamber4 c.1) {D : Poly4} (hD : HasCap4 D c) (hprop : D ∉ C)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ))
    (honD : ∀ γ ∈ Γ_C, MvPolynomial.eval (pt γ) D = 0) :
    (Γ_C.card : ℚ) ≤ curveDeg4 C c := by
  classical
  let cs : Fin 4 → Class4 := ![c, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
    (by simpa [cs] using hD) hprop Γ_C (fun γ => pointKer4 (pt γ)) (fun _ => 1)
    (fun a ha b hb heq => hinj (hsub ha) (hsub hb) (pointKer4_injective heq))
    (fun γ hγ => point_component4_poly4 hP hdim (honC γ hγ) hprop (honD γ hγ))
  have hsum : ∑ γ ∈ Γ_C, ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 (pt γ)) ∅ = (Γ_C.card : ℚ) := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv
def lowerJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, 0, 0]
lemma lowerJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (lowerJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [lowerJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
lemma eval_lowerJetPoint_eq_static (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) {f : Poly4}
    (hZ : IsZFree f) (hE : ∀ m ∈ f.support, m 2 = 0) :
    MvPolynomial.eval (lowerJetPoint M F γ) f = MvPolynomial.eval (staticJetPoint M F γ) f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · change lowerJetPoint M F γ 2 ^ m 2 = staticJetPoint M F γ 2 ^ m 2
    rw [hE m hm, pow_zero, pow_zero]
  · change lowerJetPoint M F γ 3 ^ m 3 = staticJetPoint M F γ 3 ^ m 3
    rw [hZ m hm, pow_zero, pow_zero]
theorem static_curve_count_constY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} {c : BaseField}
    (hY : MvPolynomial.X 0 - MvPolynomial.C c ∈ C)
    (pt : K → Fin 4 → BaseField)
    (hpt0 : ∀ γ ∈ Γ, pt γ 0 = algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    Γ_C.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have h1 := RingHom.mem_ker.mp (honC a ha hY)
  have h2 := RingHom.mem_ker.mp (honC b hb hY)
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h1 h2
  rw [hpt0 a (hsub ha)] at h1
  rw [hpt0 b (hsub hb)] at h2
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField (h1.trans h2.symm)
  exact F.distinct (hsub ha) (hsub hb)
    (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem static_curve_count_gen (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 983 ≤ M.overhead) (hhi : M.overhead ≤ 5505)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (pt : K → Fin 4 → BaseField)
    (hinj : Set.InjOn pt (Γ : Set K))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : Poly4, IsZFree f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (staticJetPoint M F γ) f)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) := by
  classical
  set m := M.overhead
  set k := b7000 + m
  have hkT : k < T7000 := by dsimp only [k, m, b7000, T7000]; omega
  have hkp : k < p7000 := by dsimp only [k, m, b7000, p7000]; omega
  have hk3 : 3 ≤ k := by dsimp only [k, m, b7000]; omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hsepCap : HasCap4 (sepH h R) (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    rcases hh with rfl | rfl
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (hasCap4_sepH_1 hRcap)
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hRcap)
  have hsepZ : IsZFree (sepH h R) := isZFree_sepH h hRZ
  have hsepE : h = 1 → ∀ m ∈ (sepH h R).support, m 2 = 0 := fun h1 => by
    subst h1; simp only [sepH, ↓reduceIte]; exact EFree_pderiv (hRE rfl) 1
  let Γ_bad := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0
  let Γ_good := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) ≠ 0
  have hcard_split : Γ_C.card = Γ_bad.card + Γ_good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0)
    simpa [Γ_bad, Γ_good] using this.symm
  have hbad_le : (Γ_bad.card : ℚ) ≤ curveDeg4 C (P, 0) :=
    curve_proper_cut_count M F hP hdim hCh hsepCap hsep_nC pt hinj
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hdeg_s : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ k := F.degree
  have hhits_s := F.hits
  have hnn : 0 ≤ curveDeg4 C (P, 0) := le_trans (by norm_num) hdeg_pos
  rcases Finset.eq_empty_or_nonempty Γ_good with hge | ⟨γ_ex, hγ_ex⟩
  · rw [hcard_split, hge, Finset.card_empty, add_zero]
    have h1C : (1 : ℚ) ≤ (Cstat k : ℚ) := by
      have : 1 ≤ Cstat k := le_trans (by omega : 1 ≤ 4 * k) (le_max_left _ _)
      exact_mod_cast this
    calc (Γ_bad.card : ℚ) ≤ 1 * curveDeg4 C (P, 0) := by simpa using hbad_le
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right h1C hnn
  · have hfib : ∀ i : I, (∃ γ ∈ Γ_good, (F.scalar γ).eval (node i) ≠ M.word i) →
        ((Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card : ℚ) ≤
          (2 * k : ℚ) * curveDeg4 C (P, 0) := by
      intro i ⟨γ0, hγ0, hmiss⟩
      let Q := taylorCut h R k (nodeL i) (algebraMap K L (M.word i))
      have hQ_cap : HasCap4 Q (scaleClass4 (2 * k) (P, 0)) :=
        hasCap4_taylorCut hCh h hh hact hRcap k hk3 _ _
      have hQZ : IsZFree Q := isZFree_taylorCut h hRZ k _ _
      have hQE : h = 1 → ∀ m ∈ Q.support, m 2 = 0 := by
        intro h1; subst h1
        have hQE_cd : ∀ r, ∀ m ∈ (clearedDeriv 1 R k r).support, m 2 = 0 := by
          intro r m hm
          have hE0 : ∀ n ∈ (MvPolynomial.X (0 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hE1 : ∀ n ∈ (MvPolynomial.X (1 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          unfold clearedDeriv at hm
          split_ifs at hm
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE0 m2 hm2]
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE1 m2 hm2]
          · exfalso; omega
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, EFree_num1 (hRE rfl) _ m2 hm2]
        intro m hm
        unfold Q taylorCut at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · have hsumE : ∀ (s : Finset ℕ) (f : ℕ → Poly4),
              (∀ r ∈ s, ∀ n ∈ (f r).support, n 2 = 0) → ∀ n ∈ (∑ r ∈ s, f r).support, n 2 = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => intro n hn; simp at hn
            | insert a s ha ihs =>
              intro n hn; rw [Finset.sum_insert ha] at hn
              rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with ha' | hs'
              · exact hf a (Finset.mem_insert_self a s) n ha'
              · exact ihs (fun r hr => hf r (Finset.mem_insert_of_mem hr)) n hs'
          refine hsumE _ _ (fun r _ n hn => ?_) m h1'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          simp [hQE_cd r m2 hm2]
        · rw [MvPolynomial.support_neg] at h2'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2')
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          simp [hEpow _ m2 hm2]
      have hQ_eval : ∀ γ ∈ Γ_good,
          MvPolynomial.eval (pt γ) Q =
            MvPolynomial.eval (pt γ) (sepH h R) ^ (2 * (k - h) - 1) *
              algebraMap (Polynomial L) BaseField
                (Polynomial.C ((liftPoly (F.scalar γ)).eval (nodeL i) - algebraMap K L (M.word i))) := by
        intro γ hγ
        have hγΓ : γ ∈ Γ := hsub (Finset.mem_filter.mp hγ).1
        rw [heval_eq γ hγΓ Q hQZ hQE, heval_eq γ hγΓ (sepH h R) hsepZ hsepE]
        have hR0 : MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) R = 0 := by
          have := RingHom.mem_ker.mp (honC γ (Finset.mem_filter.mp hγ).1 hRinC)
          rw [heval_eq γ hγΓ R hRZ hRE] at this
          simpa [staticJetPoint, polyJetPoint] using this
        have hdegL : (liftPoly (F.scalar γ)).natDegree ≤ k := by
          rw [liftPoly, Polynomial.natDegree_map]; exact hdeg_s γ hγΓ
        simpa [staticJetPoint, polyJetPoint, Q] using
          eval_taylorCut h hh hRZ hRE (by omega) hkp (nodeL i) (algebraMap K L (M.word i))
            (liftPoly (F.scalar γ)) hdegL hR0
      have hQ_nC : Q ∉ C := by
        intro hQinC
        have h0 : MvPolynomial.eval (pt γ0) Q = 0 :=
          RingHom.mem_ker.mp (honC γ0 (Finset.mem_filter.mp hγ0).1 hQinC)
        rw [hQ_eval γ0 hγ0] at h0
        have hS0 : MvPolynomial.eval (pt γ0) (sepH h R) ≠ 0 :=
          (Finset.mem_filter.mp hγ0).2
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hS0)
        have hC0 : Polynomial.C ((liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i)) = 0 :=
          IsFractionRing.injective (Polynomial L) BaseField (by simpa using hdiff0)
        have hsub0 : (liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i) = 0 :=
          Polynomial.C_eq_zero.mp hC0
        have hev : (liftPoly (F.scalar γ0)).eval (nodeL i) = algebraMap K L ((F.scalar γ0).eval (node i)) := by
          rw [liftPoly, nodeL, Polynomial.eval_map_apply]
        rw [hev, sub_eq_zero] at hsub0
        exact hmiss ((algebraMap K L).injective hsub0)
      have hcut := curve_proper_cut_count M F hP hdim (chamber4_scale hCh (2 * k)) hQ_cap hQ_nC
        pt hinj (Γ_C := Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i)
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by
          have hγg := (Finset.mem_filter.mp hγ).1
          have hhit : (F.scalar γ).eval (node i) = M.word i := (Finset.mem_filter.mp hγ).2
          rw [hQ_eval γ hγg]
          have hev : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i) := by
            rw [liftPoly, nodeL, Polynomial.eval_map_apply, hhit]
          rw [hev, sub_self, map_zero, map_zero, mul_zero])
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut.trans_eq (curveDeg4_scale hdim hCh (c := (P, 0)) (2 * k))
    let dNat : ℕ := ⌊(2 * k : ℚ) * curveDeg4 C (P, 0)⌋₊
    have hinc := incidence_bound hkT M.word F.scalar
      (F.distinct.mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => hdeg_s γ (hsub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => hhits_s γ (hsub (Finset.mem_filter.mp hγ).1))
      dNat (fun i hi => Nat.le_floor (hfib i hi))
    have hincQ : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := by
      have h1 : (((T7000 - k) * (Γ_good.card - 1) : ℕ) : ℚ) ≤ (((n7000 - T7000) * dNat : ℕ) : ℚ) := by
        exact_mod_cast hinc
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (2 * k : ℚ)) hnn)) (Nat.cast_nonneg _))
    have hpos_g : 1 ≤ Γ_good.card := Finset.card_pos.mpr ⟨γ_ex, hγ_ex⟩
    have hTpos : (0 : ℚ) < ((T7000 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T7000 - k by omega)
    have hceil_le : ((2 * k * (n7000 - T7000) : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * ((T7000 - k : ℕ) : ℚ) := by
      have hnat : 2 * k * (n7000 - T7000) ≤
          (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) * (T7000 - k) := by
        have hD : 0 < T7000 - k := by omega
        have hdm := Nat.div_add_mod (2 * k * (n7000 - T7000) + (T7000 - k) - 1) (T7000 - k)
        have hmod := Nat.mod_lt (2 * k * (n7000 - T7000) + (T7000 - k) - 1) hD
        rw [Nat.mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hCstat_ge : (2 : ℚ) + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) ≤
        (Cstat k : ℚ) := by
      exact_mod_cast (le_max_right (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k)))
    have hgood_le : ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
      have hmul : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
          ((T7000 - k : ℕ) : ℚ) *
            ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0)) := by
        calc ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ)
            ≤ ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := hincQ
          _ = ((2 * k * (n7000 - T7000) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by push_cast; ring
          _ ≤ ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) *
                ((T7000 - k : ℕ) : ℚ)) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hceil_le hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hmul hTpos
    have hcardQ : (Γ_C.card : ℚ) = (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ) := by
      have : Γ_C.card = Γ_bad.card + 1 + (Γ_good.card - 1) := by omega
      exact_mod_cast this
    rw [hcardQ]
    calc (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ)
        ≤ curveDeg4 C (P, 0) + curveDeg4 C (P, 0) +
            (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
          linarith
      _ = (2 + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ)) * curveDeg4 C (P, 0) := by
          ring
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hCstat_ge hnn
theorem static_curve_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 983 ≤ M.overhead) (hhi : M.overhead ≤ 5505)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (staticJetPoint M F γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) :=
  static_curve_count_gen M F hlo hhi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
    (staticJetPoint M F) (staticJetPoint_injOn M F) (fun _ _ _ _ _ => rfl) hdeg_pos hsub honC
lemma one_le_curveDeg4_of_nonconstY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (hd : 1 ≤ P.1)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {γ : K} (hγ : γ ∈ Γ) (honC : C ≤ pointKer4 (pt γ))
    (hY : MvPolynomial.X 0 - MvPolynomial.C (pt γ 0) ∉ C) :
    1 ≤ curveDeg4 C (P, 0) := by
  have hcap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C (pt γ 0)) (P, 0) :=
    hasCap4_sub (hasCap4_mono (leClass4_mk hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
  have hc := curve_proper_cut_count M F hP hdim hCh hcap hY pt hinj (Γ_C := {γ})
    (Finset.singleton_subset_iff.mpr hγ)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact honC)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; simp)
  simpa using hc
end
end Atlas71.Static72
end

/- AtlasStaticLower71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static72
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
theorem static_lower_irred_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 983 ≤ M.overhead) (hhi : M.overhead ≤ 5505)
    {d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p7000)
    {R : Poly4} (hirr : Irreducible R)
    (hRcap : HasCap4 R ((d, d, 0, d), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * (d : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hRE : ∀ m ∈ R.support, m 2 = 0 := fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1
  by_cases hsep0 : MvPolynomial.pderiv 1 R = 0
  ·
    have hZ0 : ∀ m ∈ R.support, m 1 = 0 := by
      intro m hm
      by_contra hne
      have hpos : 0 < m 1 := Nat.pos_of_ne_zero hne
      have hlt : m 1 < p7000 := by
        have hm_cap := hRcap m hm
        simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
        omega
      let m' := m - Finsupp.single 1 1
      have hm_eq : m' + Finsupp.single 1 1 = m := by
        ext i; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hi
        · subst hi; omega
        · omega
      have hc := congrArg (fun p : Poly4 => p.coeff m') hsep0
      rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hm_eq] at hc
      have hm'1 : (m' 1 + 1 : ℕ) = m 1 := by
        have := congrFun (congrArg DFunLike.coe hm_eq) 1
        simp at this; omega
      change R.coeff m * ((m' 1 + 1 : ℕ) : BaseField) = 0 at hc
      rw [hm'1] at hc
      rcases mul_eq_zero.mp hc with h0 | h0
      · exact MvPolynomial.mem_support_iff.mp hm h0
      · exact natCast_ne_zero_baseField hpos hlt h0
    let r : Polynomial BaseField := ∑ m ∈ R.support, Polynomial.monomial (m 0) (R.coeff m)
    have hR_eq : R = Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) r := by
      rw [R.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, hZ0 m hm, hRE m hm, hRZ m hm, pow_zero, pow_zero, pow_zero,
        mul_one, mul_one, mul_one]
    have hr_irr : Irreducible r := by
      have hne : r ≠ 0 := fun h0 => hirr.ne_zero (by rw [hR_eq, h0, map_zero])
      let ret : Poly4 →+* Polynomial BaseField :=
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0, 0]
      have hret : ∀ p : Polynomial BaseField, ret (Polynomial.aeval (MvPolynomial.X 0) p) = p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n c => simp [ret, Polynomial.C_mul_X_pow_eq_monomial]
      refine ⟨fun hu => hirr.not_isUnit (by rw [hR_eq]; exact hu.map (Polynomial.aeval (MvPolynomial.X 0)).toRingHom),
        fun a b hab => ?_⟩
      have hmul : R = Polynomial.aeval (MvPolynomial.X 0) a * Polynomial.aeval (MvPolynomial.X 0) b := by
        rw [hR_eq, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) a)) := ha.map ret
        rwa [hret] at hu'
      · right
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) b)) := hb.map ret
        rwa [hret] at hu'
    have hcard1 : Γ_R.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have hev : ∀ γ ∈ Γ_R, r.eval (staticJetPoint M F γ 0) = 0 := by
        intro γ hγ
        have h0 := honR γ hγ
        rw [hR_eq] at h0
        have hcomp : ∀ p : Polynomial BaseField,
            MvPolynomial.eval (staticJetPoint M F γ) (Polynomial.aeval (MvPolynomial.X 0) p) =
              p.eval (staticJetPoint M F γ 0) := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq]
          | monomial n c => simp [Polynomial.eval_monomial]
        rwa [hcomp] at h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hev a ha)
      have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C (staticJetPoint M F a 0)) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_sub_C] at h0
        exact one_ne_zero h0
      have hq_u : IsUnit q := (hr_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
      have hq_ne : q ≠ 0 := hq_u.ne_zero
      have hq_C : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_u)
      have hq0_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hq_C, h0, map_zero])
      have hb0 := hev b hb
      rw [hq, hq_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_C] at hb0
      have hab_eq : staticJetPoint M F a 0 = staticJetPoint M F b 0 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right hq0_ne)).symm
      exact staticJetPoint_injOn M F (hsub ha) (hsub hb) (by
        have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
          IsFractionRing.injective (Polynomial L) BaseField hab_eq
        have hs : F.scalar a = F.scalar b :=
          Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
        funext i; simp [staticJetPoint, hs])
    have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    have hnat : Γ_R.card ≤ Cstat k * d ^ 2 := hcard1.trans (Nat.mul_le_mul hC1 hd2)
    exact_mod_cast hnat
  ·
    let π : Poly4 →ₐ[BaseField] MvPolynomial (Fin 2) BaseField :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 0]
    let ι2 : MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Poly4 :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
    have hπι : ∀ p : MvPolynomial (Fin 2) BaseField, π (ι2 p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i <;> simp [π, ι2]
    have hιπ_free : ∀ f : Poly4, IsZFree f → (∀ m ∈ f.support, m 2 = 0) → ι2 (π f) = f := by
      intro f hfZ hfE
      rw [f.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
        hfE m hm, hfZ m hm, pow_zero, pow_zero, mul_one, mul_one]
      simp [π, ι2]
    have hR_irr2 : Irreducible (π R) := by
      refine ⟨fun hu => hirr.not_isUnit (by rw [← hιπ_free R hRZ hRE]; exact hu.map ι2.toRingHom), fun a b hab => ?_⟩
      have hmul : R = ι2 a * ι2 b := by rw [← hιπ_free R hRZ hRE, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left; simpa [hπι] using ha.map π.toRingHom
      · right; simpa [hπι] using hb.map π.toRingHom
    let C : Ideal Poly4 := Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R}
    have hker_sub : ∀ p : Poly4, p - ι2 (π p) ∈ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq =>
        rw [map_add, map_add, show p + q - (ι2 (π p) + ι2 (π q)) = (p - ι2 (π p)) + (q - ι2 (π q)) by ring]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        have hid : p * MvPolynomial.X i - ι2 (π p) * ι2 (π (MvPolynomial.X i)) =
            (p - ι2 (π p)) * MvPolynomial.X i + ι2 (π p) * (MvPolynomial.X i - ι2 (π (MvPolynomial.X i))) := by
          ring
        rw [hid]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
        fin_cases i
        · simp [π, ι2]
        · simp [π, ι2]
        · change MvPolynomial.X 2 - ι2 (π (MvPolynomial.X 2)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inr rfl)
        · change MvPolynomial.X 3 - ι2 (π (MvPolynomial.X 3)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inl rfl)
    have hC_eq : C = (Ideal.span {π R}).comap π.toRingHom := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro f (rfl | rfl | rfl)
        · simp [π]
        · simp [π]
        · exact Ideal.subset_span rfl
      · intro f hf
        rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hf
        obtain ⟨q, hq⟩ := hf
        have hq' : π f = π R * q := hq
        have hspan_le : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ C :=
          Ideal.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
        have hιπ_mem : ι2 (π f) ∈ C := by
          rw [hq', map_mul, hιπ_free R hRZ hRE]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        have := Ideal.add_mem C (hspan_le (hker_sub f)) hιπ_mem
        rwa [sub_add_cancel] at this
    have hC_prime : C.IsPrime := by
      rw [hC_eq]
      have : (Ideal.span {π R}).IsPrime :=
        (Ideal.span_singleton_prime hR_irr2.ne_zero).mpr hR_irr2.prime
      exact Ideal.IsPrime.comap π.toRingHom
    have hsep_nC : sepH 1 R ∉ C := by
      intro hmem
      rw [hC_eq, Ideal.mem_comap, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hq' : π (sepH 1 R) = π R * q := hq
      have hd1 : (π (sepH 1 R)).degreeOf 1 < (π R).degreeOf 1 := by
        have hEq : π (sepH 1 R) = MvPolynomial.pderiv 1 (π R) := by
          rw [show sepH 1 R = MvPolynomial.pderiv 1 R by simp [sepH]]
          rw [R.as_sum, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmon : MvPolynomial.monomial m (R.coeff m) =
              MvPolynomial.C (R.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, hRE m hm, hRZ m hm, pow_zero, pow_zero, mul_one, mul_one, mul_assoc]
          rw [hmon]
          simp [π, Derivation.leibniz, MvPolynomial.pderiv_X]
        rw [hEq]
        have hpos1 : 0 < (π R).degreeOf 1 := by
          by_contra h0; push Not at h0
          have hz : MvPolynomial.pderiv 1 (π R) = 0 := by
            ext e; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
            have : e + Finsupp.single 1 1 ∉ (π R).support := by
              intro hmem'
              have := MvPolynomial.le_degreeOf_of_mem_support 1 hmem'
              simp at this; omega
            rw [MvPolynomial.notMem_support_iff.mp this]; simp
          rw [← hEq] at hz
          have hsepZ := isZFree_sepH 1 hRZ
          have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
            simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
          have := hιπ_free (sepH 1 R) hsepZ hsepE
          rw [hz, map_zero] at this
          exact hsep0 (by simpa [sepH] using this.symm)
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hpos1]
        intro e he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
        have hne_c : (π R).coeff (e + Finsupp.single 1 1) ≠ 0 := by
          intro h0; exact he (by simp [h0])
        have hle := MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hne_c)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
        omega
      have hne_s : π (sepH 1 R) ≠ 0 := by
        intro h0
        have hsepZ := isZFree_sepH 1 hRZ
        have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
          simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
        have := hιπ_free (sepH 1 R) hsepZ hsepE
        rw [h0, map_zero] at this
        exact hsep0 (by simpa [sepH] using this.symm)
      have hq_ne : q ≠ 0 := fun h0 => hne_s (by rw [hq', h0, mul_zero])
      have hdeg_mul := MvPolynomial.degreeOf_mul_eq (n := 1) hR_irr2.ne_zero hq_ne
      rw [← hq'] at hdeg_mul
      omega
    let cs : Fin 4 → Class4 := ![((d, d, 0, d), 0), UClass4, J0Class4, ((d, d, 0, d), 0)]
    have hChD : Chamber4 (d, d, 0, d) := by unfold Chamber4; dsimp only; omega
    have hcov : CoversCoords4 cs :=
      ⟨⟨2, by simp [cs, J0Class4]⟩, ⟨2, by simp [cs, J0Class4]⟩,
       ⟨2, by simp [cs, J0Class4]⟩, ⟨1, by simp [cs, UClass4]⟩⟩
    have hP0_prime : (Ideal.span ({MvPolynomial.X 3} : Set Poly4)).IsPrime :=
      (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mpr MvPolynomial.prime_X
    have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by
        simp [MvPolynomial.X_ne_zero]))
    have hdim3 : DimLE4 (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) 3 := by
      simpa using dimLE4_after_section hX3_reg dimLE4_bot
    have hX2_nP0 : MvPolynomial.X 2 ∉ Ideal.span ({MvPolynomial.X 3} : Set Poly4) := by
      rw [Ideal.mem_span_singleton]
      intro ⟨q, hq⟩
      have := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) hq
      simp at this
    have hP1_prime : (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)).IsPrime := by
      let π32 : Poly4 →+* MvPolynomial (Fin 2) BaseField := π.toRingHom
      have heq : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) = RingHom.ker π32 := by
        apply le_antisymm
        · rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π32, π]
        · intro f hf
          have h0 : π f = 0 := RingHom.mem_ker.mp hf
          have hsub := hker_sub f
          rw [h0, map_zero, sub_zero] at hsub
          exact hsub
      rw [heq]; exact RingHom.ker_isPrime π32
    have hX2_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) (MvPolynomial.X 2)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_nP0)
    have hP1_eq : Ideal.span ({MvPolynomial.X 3} : Set Poly4) ⊔ Ideal.span {MvPolynomial.X 2} =
        Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      rw [← Ideal.span_union]; congr 1
    have hdim2 : DimLE4 (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) 2 := by
      rw [← hP1_eq]; exact dimLE4_after_section hX2_reg hdim3
    have hR_nP1 : R ∉ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro hmem
      have hker : π R = 0 := by
        have hle : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ RingHom.ker π.toRingHom := by
          rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π]
        exact RingHom.mem_ker.mp (hle hmem)
      exact hR_irr2.ne_zero hker
    have hR_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) R) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_nP1)
    have hC_sup : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ⊔ Ideal.span {R} = C := by
      dsimp only [C]; rw [← Ideal.span_union]; congr 1; ext x; simp [or_assoc, or_comm]
    have hdim1 : DimLE4 C 1 := by
      rw [← hC_sup]; exact dimLE4_after_section hR_reg hdim2
    have hdegC_le : curveDeg4 C ((d, d, 0, d), 0) ≤ (d : ℚ) ^ 2 := by
      have hstep0 := properCut4_poly4 cs ⊥ ({0, 2, 3} : Finset (Fin 4)) 1 (by decide) (by simpa using dimLE4_bot)
        (MvPolynomial.X 3) (by simpa [cs] using hasCap4_X_3) hX3_reg
      have hstep1 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3}) ({0, 3} : Finset (Fin 4)) 2 (by decide)
        (by simpa using hdim3) (MvPolynomial.X 2) (by simpa [cs, J0Class4] using hasCap4_X_2) hX2_reg
      have hstep2 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) ({0} : Finset (Fin 4)) 3 (by decide)
        (by simpa using hdim2) R (by simpa [cs] using hRcap) hR_reg
      rw [bot_sup_eq] at hstep0
      rw [hP1_eq] at hstep1
      rw [hC_sup] at hstep2
      have hbot := mixedDeg4_bot_eq_I4 cs (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
      have hfin : insert (1 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
      have hins1 : insert (2 : Fin 4) ({0, 3} : Finset (Fin 4)) = ({0, 2, 3} : Finset (Fin 4)) := by decide
      have hins2 : insert (3 : Fin 4) ({0} : Finset (Fin 4)) = ({0, 3} : Finset (Fin 4)) := by decide
      rw [hfin] at hstep0; rw [hins1] at hstep1; rw [hins2] at hstep2
      have hcur := mixedDeg4_curve_eq_curveDeg4 hdim1 (cs := cs)
        (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
        (by
          have h1 : cs 1 = UClass4 := rfl
          have h2 : cs 2 = J0Class4 := rfl
          have h3 : cs 3 = ((d, d, 0, d), 0) := rfl
          rw [h1, h2, h3]
          simp only [leClass4, leCap4, addClass4, addCap4, UClass4, J0Class4, unitClass4, unitCap4]
          omega)
      have hI4 : I4 (cs 0) (cs 1) (cs 2) (cs 3) = (d : ℤ) ^ 2 := by
        simp only [cs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, I4, UClass4, J0Class4,
          M4, M4Z, cap4Z]
        ring
      calc curveDeg4 C ((d, d, 0, d), 0)
          = mixedDeg4 cs C {0} := hcur.symm
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) {0, 3} := hstep2
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3}) {0, 2, 3} := hstep1
        _ ≤ mixedDeg4 cs ⊥ Finset.univ := hstep0
        _ = (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) := hbot
        _ = (d : ℚ) ^ 2 := by rw [hI4]; push_cast; rfl
    have honC : ∀ γ ∈ Γ_R, C ≤ pointKer4 (lowerJetPoint M F γ) := by
      intro γ hγ
      rw [show C = Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R} from rfl, Ideal.span_le]
      rintro f (rfl | rfl | rfl)
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · rw [SetLike.mem_coe, pointKer4, RingHom.mem_ker, eval_lowerJetPoint_eq_static M F γ hRZ hRE]
        exact honR γ hγ
    by_cases hconstY : ∃ c : BaseField, MvPolynomial.X 0 - MvPolynomial.C c ∈ C
    · obtain ⟨c, hc⟩ := hconstY
      have hc1 := static_curve_count_constY M F hc (lowerJetPoint M F) (fun _ _ => rfl) hsub honC
      have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
      have hd2 : 1 ≤ d ^ 2 := by nlinarith
      exact_mod_cast (hc1.trans (Nat.mul_le_mul hC1 hd2))
    · push Not at hconstY
      rcases Finset.eq_empty_or_nonempty Γ_R with rfl | ⟨γ0, hγ0⟩
      · simp; positivity
      · have hdeg1 := one_le_curveDeg4_of_nonconstY M F hC_prime hdim1 hChD hd1
          (lowerJetPoint M F) (lowerJetPoint_injOn M F) (hsub hγ0) (honC γ0 hγ0)
          (hconstY (lowerJetPoint M F γ0 0))
        have hcnt := static_curve_count_gen M F hlo hhi hC_prime hdim1 hChD 1 (Or.inl rfl)
          ⟨fun _ => hd1, fun h => by omega⟩ hRcap (fun _ => hRE)
          (Ideal.subset_span (by simp)) hsep_nC
          (lowerJetPoint M F) (lowerJetPoint_injOn M F)
          (fun γ _ f hfZ hfE => eval_lowerJetPoint_eq_static M F γ hfZ (hfE rfl))
          hdeg1 hsub honC
        exact hcnt.trans (mul_le_mul_of_nonneg_left hdegC_le (Nat.cast_nonneg _))
theorem static_lower_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 983 ≤ M.overhead) (hhi : M.overhead ≤ 5505)
    {d0 : ℕ} (hdp : d0 < p7000)
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R ((d0, d0, 0, d0), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ 548604 * (d0 : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hC_le_cp : (Cstat k : ℚ) ≤ 548604 := by exact_mod_cast Cstat_upper (by unfold k b7000;omega)
  suffices hgen : ∀ (D : ℕ) (P : Poly4) (Γ_P : Finset K),
      P ≠ 0 → P.totalDegree ≤ D → D < p7000 →
      IsZFree P → (∀ m ∈ P.support, m 2 = 0) →
      Γ_P ⊆ Γ → (∀ γ ∈ Γ_P, MvPolynomial.eval (staticJetPoint M F γ) P = 0) →
      (Γ_P.card : ℚ) ≤ (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 by
    have htd_le : R.totalDegree ≤ d0 := by
      refine Finset.sup_le fun m hm => ?_
      have hm_cap := hRcap m hm
      simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
    have hres := hgen d0 R Γ_R hRne htd_le hdp (isZFree_of_hasCap4 hRcap)
      (fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1) hsub honR
    have htdQ : (R.totalDegree : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast htd_le
    calc (Γ_R.card : ℚ) ≤ (Cstat k : ℚ) * (R.totalDegree : ℚ) ^ 2 := hres
      _ ≤ (548604 : ℚ) * (d0 : ℚ) ^ 2 :=
          mul_le_mul hC_le_cp (sq_le_sq' (by linarith) htdQ) (sq_nonneg _) (by norm_num)
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro P Γ_P hPne hPtd hDp hPZ hPE hPsub honP
    by_cases htd0 : P.totalDegree = 0
    ·
      have hP_C : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : P.coeff 0 ≠ 0 := fun h0 => hPne (by rw [hP_C, h0, map_zero])
      have hempty : Γ_P = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ
        have h0 := honP γ hγ
        rw [hP_C, MvPolynomial.eval_C] at h0
        exact hc0 h0
      simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · by_cases hirr : Irreducible P
      · have hPcap : HasCap4 P ((P.totalDegree, P.totalDegree, 0, P.totalDegree), 0) := by
          intro m hm
          have hdeg : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hdeg
          simp only [Support4Cap, Set.mem_ofPred_eq]
          have h2 := hPE m hm; have h3 := hPZ m hm
          omega
        exact static_lower_irred_count M F hlo hhi (Nat.pos_of_ne_zero htd0) (lt_of_le_of_lt hPtd hDp)
          hirr hPcap hPsub honP
      ·
        have hnu : ¬ IsUnit P := by
          intro hu
          obtain ⟨u, hu⟩ := hu
          have h1 : (P * (u⁻¹ : Poly4ˣ)).totalDegree = 0 := by
            rw [← hu, Units.mul_inv]; simp
          rw [MvPolynomial.totalDegree_mul_of_isDomain hPne (Units.ne_zero _)] at h1
          omega
        have hfac : ∃ A B : Poly4, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          rw [irreducible_iff] at hirr
          push Not at hirr
          exact hirr hnu
        obtain ⟨A, B, hAB, hAnu, hBnu⟩ := hfac
        have hAne : A ≠ 0 := fun h0 => hPne (by rw [hAB, h0, zero_mul])
        have hBne : B ≠ 0 := fun h0 => hPne (by rw [hAB, h0, mul_zero])
        have hAtd_pos : 0 < A.totalDegree := by
          by_contra h0; push Not at h0
          have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hAnu (by rw [hAC]; exact (isUnit_iff_ne_zero.mpr (fun h => hAne (by rw [hAC, h, map_zero]))).map MvPolynomial.C)
        have hBtd_pos : 0 < B.totalDegree := by
          by_contra h0; push Not at h0
          have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hBnu (by rw [hBC]; exact (isUnit_iff_ne_zero.mpr (fun h => hBne (by rw [hBC, h, map_zero]))).map MvPolynomial.C)
        have htd_add : P.totalDegree = A.totalDegree + B.totalDegree := by
          rw [hAB]; exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
        have hdeg_add_var : ∀ i : Fin 4, (A * B).degreeOf i = A.degreeOf i + B.degreeOf i :=
          fun i => MvPolynomial.degreeOf_mul_eq hAne hBne
        have hP3 : P.degreeOf 3 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPZ n hn))
        have hP2 : P.degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPE n hn))
        have hAZ : IsZFree A := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hBZ : IsZFree B := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hAE : ∀ m ∈ A.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        have hBE : ∀ m ∈ B.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        let Γ_A := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) A = 0
        let Γ_B := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) B = 0
        have hcov : Γ_P ⊆ Γ_A ∪ Γ_B := by
          intro γ hγ
          have h0 := honP γ hγ
          rw [hAB, map_mul] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
        have hcard_le : Γ_P.card ≤ Γ_A.card + Γ_B.card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hA_cnt := ih A.totalDegree (by omega) A Γ_A hAne le_rfl (by omega) hAZ hAE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        have hB_cnt := ih B.totalDegree (by omega) B Γ_B hBne le_rfl (by omega) hBZ hBE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        calc (Γ_P.card : ℚ) ≤ (Γ_A.card : ℚ) + (Γ_B.card : ℚ) := by exact_mod_cast hcard_le
          _ ≤ (Cstat k : ℚ) * (A.totalDegree : ℚ) ^ 2 + (Cstat k : ℚ) * (B.totalDegree : ℚ) ^ 2 :=
              add_le_add hA_cnt hB_cnt
          _ ≤ (Cstat k : ℚ) * ((A.totalDegree : ℚ) + (B.totalDegree : ℚ)) ^ 2 := by
              have hnnC : (0 : ℚ) ≤ (Cstat k : ℚ) := Nat.cast_nonneg _
              have hnnAB : (0 : ℚ) ≤ 2 * (A.totalDegree : ℚ) * (B.totalDegree : ℚ) := by positivity
              nlinarith
          _ = (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 := by rw [htd_add]; push_cast; rfl
end
end Atlas71.Static72
end
end

section
section
set_option autoImplicit false
/- AtlasStaticPlane71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7014.Bezout4Cap (HasCap4 Support4Cap)
open MvPolynomial (aeval eval support_rename_of_injective degreeOf_le_iff)
open Atlas71.Static72
variable {Q : Poly4} {H₀ : Flow.Raw}
structure Span72 (h : ℕ) : Prop where
  low : 1004 ≤ h
  high : h ≤ 5505
theorem packet72 (pk : Ruling.Tuned.Agreement g w₀ Γ h) :
    ∃ M : Data71, ∃ D : Decode M Γ, M.overhead = h ∧ D.scalar = g := by
  obtain ⟨r,B,V,F,a,hC,hR,he⟩ := pk
  have hd : ∀ z ∈ Γ, (g z).natDegree ≤ 131071 + h := by
    intro z hz
    have hb := hC.degree z hz
    omega
  exact ⟨⟨h,r⟩,⟨g,hC.inj,hd,hR⟩,rfl,rfl⟩
theorem eval_static72 (M : Data71) (D : Decode M Γ) (hd : D.scalar = g)
    (w₀ z : K) (hs : ∀ m ∈ Q.support, m 3 = 0) :
    eval (staticJetPoint M D z) Q = eval (physicalPoint g w₀ z) (rename Fin.castSucc Q) := by
  rw [eval_four,MvPolynomial.eval_eq',MvPolynomial.eval_eq',←hd]
  refine sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · rfl
  change _ ^ m 3 = _ ^ m 3
  rw [hs m hm,pow_zero,pow_zero]
theorem static_plane_count72 (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hs : Γ' ⊆ Γ)
    (hn : F ≠ 0) (hw : degreeOf 2 F = 0) (hf : Fixed F) (hd : planeX F < p7000)
    (hz : ∀ z ∈ Γ', aeval (point g w₀ z) F = 0) :
    (Γ'.card:ℚ) ≤ 548604*(planeX F:ℚ)^2 := by
  obtain ⟨H,q⟩ := Flow.choose_lift hn
  obtain ⟨Q,hQ⟩ := q.four hf.2
  have he : Q ≠ 0 := by intro hh;rw [hh,map_zero] at hQ;exact q.live hQ.symm
  have hc := q.fourCap hQ le_rfl hw hf.1
  obtain ⟨M,D,hm,hD⟩ := packet72 pk
  apply static_lower_count M D (hm.symm ▸ (show 983 ≤ h by have := ht.low;omega)) (hm.symm ▸ ht.high) hd he hc hs
  intro z h'
  rw [eval_static72 M D hD w₀ z (Koala7000.StaticDiff.isZFree_of_hasCap4 hc),hQ]
  exact q.zeros _ _ _ (hz z h')
end Iris71.Geo
end
end
end

set_option autoImplicit false
/- AtlasStaticRate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
theorem static_limit (hf : staticFee slots (fromJet f) ≤ 247000) : f.totalDegree < p7000 := by
  have hh := (static_width_bound f).trans hf
  have hk : (f.totalDegree:ℚ) < 2130706433 := by
    norm_num [Link.c,θ] at hh
    linarith
  exact_mod_cast hk
theorem partial_free (hw : 0 < degreeOf 2 f) (hd : f.totalDegree < p7000) :
    pderiv 2 f ∉ Ideal.span {f} := by
  have hn : pderiv 2 f ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (nat_ne hw ((degreeOf_le_totalDegree _ _).trans_lt hd))
  rw [Ideal.mem_span_singleton]
  exact fun h => (partial_smaller hn).not_ge (totalDegree_le_of_dvd_of_isDomain h hn)
theorem large_stage (hw : 0 < degreeOf 2 f) :
    mixed (Ideal.span {f}) [stage (extent f) (depth f),stage (extent f) (depth f)] ≤
      16*staticFee slots (fromJet f)^3/Dual.V^2 := by
  have hn : f ≠ 0 := by rintro rfl;simp at hw
  apply (stage_cut (depth_live hw) (le_max_right ..) hn (depth_mem f)).trans
  rw [Nat.cast_max,depth_fee]
  exact stage_arithmetic (depth_index f) le_rfl
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneJet71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
abbrev RawJet := MvPolynomial (Fin 3) BaseField
def rawPart (i : Fin 5) : Fin 3 := if h : i.val < 3 then ⟨i.val,h⟩ else 0
theorem retract (f : JetRing) : rename rawPart (fromJet f) = f := by
  have he : rawPart ∘ xSlot slots = id := by funext i;fin_cases i <;> rfl
  rw [fromJet,rename_rename,he,rename_id];rfl
theorem jet_prime (hp : Prime (fromJet f)) : Prime f := by
  apply Dew71.descend_prime fromJet.toRingHom hp
  intro q hq
  have hh : rename rawPart (fromJet f) ∣ rename rawPart (fromJet q) := map_dvd _ hq
  rwa [retract,retract] at hh
theorem raw_exists (he : includeRaw H = fromJet f) : ∃ A : RawJet,wide₃ A = f := by
  refine ⟨rename rawPart H,?_⟩
  rw [map_rename]
  change rename rawPart (includeRaw H) = _
  rw [he,retract]
def pj (g : Decoders) (s z : K) : Fin 3 → BaseField := physicalPoint g s z ∘ xSlot slots
theorem jet_eval (A : RawJet) :
    aeval (jets g s z) (wide₃ A) = algebraMap BaseField Ω (eval (pj g s z) A) := by
  rw [aeval_eq_eval,map_eval]
  rfl
theorem two_base : (2:BaseField) ≠ 0 := by
  exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by decide : 2 < 2130706433)
    ((CharP.cast_eq_zero_iff BaseField 2130706433 2).mp (by simpa using h))
theorem field_pj (hD : D.g = g) (s z : K) :
    Dew71.fieldJet BaseField ρ₀ D z = fun i => Dew71.stepSize 2 i * pj g s z i := by
  subst g
  funext i
  fin_cases i
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  change bX (liftPoly (D.g z)).derivative.derivative = 2 * bX (Polynomial.hasseDeriv 2 _)
  rw [←two_mul_hasse2,map_mul,map_ofNat]
theorem adjusted_eval (hD : D.g = g) (s z : K) (A : RawJet) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (Dew71.adjust x₀ A) = eval (pj g s z) A := by
  rw [Dew71.adjust_eval,field_pj hD s z]
  have he : (fun i => Dew71.stepSize x₀ i * (Dew71.stepSize 2 i * pj g s z i)) = pj g s z := by
    funext i
    rw [←mul_assoc]
    unfold Dew71.stepSize
    split <;> simp [two_base]
  rw [he]
theorem adjusted_zero (hD : D.g = g) (hA : wide₃ A = f)
    (hz : aeval (jets g s z) f = 0) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (Dew71.adjust x₀ A) = 0 := by
  rw [adjusted_eval hD s z]
  rwa [←hA,jet_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at hz
theorem adjusted_deriv (hD : D.g = g) (hA : wide₃ A = f)
    (hz : aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (pderiv 2 (Dew71.adjust x₀ A)) ≠ 0 := by
  rw [Dew71.adjust_deriv,map_mul,eval_C,adjusted_eval hD s z]
  rw [←hA,pderiv_map,jet_eval] at hz
  exact mul_ne_zero (inv_ne_zero two_base) (fun h => hz (by rw [h,map_zero]))
theorem proper_lift (hD : D.g = g) (s : K) (hA : wide₃ A = f)
    (he : Dew71.ProperThrough (Dew71.adjust x₀ A) (Dew71.fieldJet BaseField ρ₀ D) Γ) :
    ∃ Q : JetRing, ¬f ∣ Q ∧ Q.totalDegree ≤ 500 ∧ ∀ z ∈ Γ,aeval (jets g s z) Q = 0 := by
  obtain ⟨Q,hq,hd,hu⟩ := he
  refine ⟨wide₃ (Dew71.adjust 2 Q),?_,?_,?_⟩
  · rw [←hA]
    intro h
    have hh := map_dvd (Dew71.adjust x₀) (Dew71.descend_dvd h)
    rw [Dew71.adjust_inverse (mul_inv_cancel₀ two_base)] at hh
    exact hq hh
  · rwa [Dew71.base_total,Dew71.adjust_total (mul_inv_cancel₀ two_base)]
  intro z hz
  have hh := hu z hz
  rw [field_pj hD s z] at hh
  rw [jet_eval,Dew71.adjust_eval,hh,map_zero]
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneRegular71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem short_limits (hf : staticFee slots (fromJet f) < 11) :
    f.totalDegree ≤ 204 ∧ depth f ≤ 40 := by
  have h₁ := (static_width_bound f).trans_lt hf
  rw [depth_fee] at hf
  have h₂ := ((depth_index f).jet_ge Dual.slope).trans_lt hf
  norm_num [Link.c,Plane.a,θ] at h₁ h₂
  have h₃ : (f.totalDegree:ℚ) < 205 := by linarith only [h₁]
  have h₄ : (depth f:ℚ) < 41 := by linarith only [h₂]
  have he : f.totalDegree < 205 := by exact_mod_cast h₃
  have he' : depth f < 41 := by exact_mod_cast h₄
  omega
theorem adjust_weights (hA : wide₃ A = f) :
    WeightCap Fin.val (depth f) (Dew71.adjust x₀ A) := by
  intro x hx
  rw [Dew71.index_sum]
  exact le_sup (f:=idxF threeSlots)
    (show x ∈ f.support by rw [←hA,Dew71.base_support];exact Dew71.adjust_support _ _ hx)
theorem regular_fork (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) (hb : ∀ z ∈ Γ,aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    (∃ Q : JetRing, ¬f ∣ Q ∧ Q.totalDegree ≤ 500 ∧ ∀ z ∈ Γ,aeval (jets g s z) Q = 0) ∨
    (Γ.card:ℚ) ≤ a*(a+1:ℚ)*(4*staticFee slots (fromJet f)^3/V^2) := by
  obtain ⟨A,hA⟩ := raw_exists he
  obtain ⟨ht,hu⟩ := short_limits hf
  have hq : Prime A := Dew71.base_prime (F:=Ω) (by rwa [hA])
  have hq' := Dew71.adjust_prime (inv_mul_cancel₀ two_base) hq
  have hd : (Dew71.adjust x₀ A).totalDegree = f.totalDegree := by
    rw [Dew71.adjust_total (inv_mul_cancel₀ two_base),←hA,Dew71.base_total]
  have h₁ : 1 ≤ f.totalDegree := hv.trans_le (degreeOf_le_totalDegree ..)
  have h₂ := depth_limit f
  letI : Infinite BaseField := Infinite.of_injective bX (IsFractionRing.injective ..)
  have h₃ := Dew71.field_bound hw hq' (depth_live hv) hu (adjust_weights hA)
    (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) (c:=staticFee slots (fromJet f))
    (by rw [depth_fee,hd]) hs
    (fun z h => adjusted_zero hD hA (hz z h))
    (fun z h => adjusted_deriv hD hA (hb z h))
  exact h₃.imp_left (proper_lift hD s hA)
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneVisible71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
variable {Q : JetRing}
theorem stage_in (hv : 1 ≤ w) (hd : w ≤ d) (hq : Q.totalDegree ≤ 500) :
    Q ∈ (stage d w)^500 := by
  have hu (i : Fin 3) : MvPolynomial.X i ∈ stage d w := by
    rw [stage_box]
    exact box_X threeSlots (fun i => Fin.elim0 i) (by omega) (by omega) _
  exact Dew71.tile_map (stage d w) (AlgHom.id Ω JetRing) (stage_good d w).1 hu hq
theorem surf_dim (hp : Prime f) : dim (Ideal.span {f}) = 2 := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
    (Ideal.isPrime_span_singleton_of_prime hp).ne_top
  rw [Nat.card_fin] at hd
  exact Nat.succ.inj hd
theorem jet_sites (hz : ∀ z ∈ Γ, aeval (jets g s z) f = 0) :
    ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω (Ideal.span {f}) := by
  intro z h p hp
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [map_mul,hz z h,zero_mul]
theorem visible_proper (hp : Prime f) (hw : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet e) (hc : Bound H (extent f) (depth f) ![0,0])
    (hq : ¬f ∣ Q) (hd : Q.totalDegree ≤ 500) (hm : e = f ∨ e = Q)
    (hg : Agreement g s t h) (hh : h ≤ 5505) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0)
    (ht : ∀ z ∈ Γ,aeval (jets g s z) Q = 0)
    (hv : ∀ z ∈ Γ,visible e (jets g s z)) :
    (Γ.card:ℚ) ≤ 65839*500*(16*staticFee slots (fromJet f)^3/V^2) := by
  have hi := Ideal.isPrime_span_singleton_of_prime hp
  have hn := surf_dim hp
  have hu : Q ∉ Ideal.span {f} := fun he => hq (Ideal.mem_span_singleton.mp he)
  obtain ⟨L,hL⟩ := proper_cut (n:=1) hi hu hn
  let M := stage (extent f) (depth f)
  have hgood : Good M := stage_good ..
  have hl : ProperList [M] := by simpa [ProperList] using hgood
  have hw' := depth_live hw
  have he' : depth f ≤ extent f := le_max_right ..
  have hc' : ∀ I ∈ L, mass (jets g s) Γ 1 I ≤ 65839 * mixed I [M] := by
    intro I h
    obtain ⟨hi',hj,hq',hd'⟩ := hL.has I h
    apply visible_curve hw' he' he hc hi' hd' _ hg hh hs hv
    rcases hm with rfl|rfl
    · exact hj (Ideal.mem_span_singleton_self _)
    exact hq'
  have hh' := mass_cut hL hl rfl (hgood.pow 500) (stage_in hw' he' hd) hc' (by norm_num)
    (fun z h => thick_one.mpr (ht z h))
  rw [Nat.cast_one,one_mul,mixed_pow hl hn.le hgood,Nat.cast_ofNat] at hh'
  have hb := mass_card hi hn (jet_sites hz)
  have h₁ : mixed (Ideal.span {f}) [M,M] ≤ 16*staticFee slots (fromJet f)^3/V^2 :=
    large_stage hw
  linarith only [h₁,hb,hh']
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStonePrice71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
def trimRate (a : ℕ) := ((a:ℚ)*(a+1)+500000)*4/V^2
theorem size_floor (hw : 0 < degreeOf 2 f) : (1:ℚ) ≤ f.totalDegree := by
  exact_mod_cast (show 1 ≤ f.totalDegree from hw.trans_le (degreeOf_le_totalDegree ..))
theorem trim_nums {b x u v : ℚ} (ha : 75184 ≤ a) (hb : 1 ≤ b)
    (he : Link.c θ*b ≤ x)
    (h : (u ≤ 65839/4*(16*x^3/V^2) + b^2 ∧ v ≤ a*(a+1:ℚ)*(4*x^3/V^2)) ∨
       (u ≤ 548604*b^2 ∧ v ≤ 65839*500*(16*x^3/V^2))) :
    u + v ≤ trimRate a*x^3 := by
  have hh := pow_le_pow_left₀ (mul_nonneg (Link.c_pos Dual.slope).le
    (zero_le_one.trans hb)) he 3
  have hx : b^2 ≤ b^3 := by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
  have hy : (75184:ℚ) ≤ a := by exact_mod_cast ha
  have hz : (5650000000:ℚ) ≤ a*(a+1:ℚ) := by nlinarith
  have hn : 0 ≤ x := (mul_nonneg (Link.c_pos Dual.slope).le (zero_le_one.trans hb)).trans he
  have hr := mul_le_mul_of_nonneg_right hz (pow_nonneg hn 3)
  norm_num [trimRate,Link.c,θ,V] at hh h ⊢
  rcases h with h | h <;> linarith only [h.1,h.2,hh,hx,sq_nonneg b,hr]
theorem proper_num {x : ℚ} (ha : 75184 ≤ a) (hx : 0 ≤ x) :
    65839*500*(16*x^3/V^2) ≤ a*(a+1:ℚ)*(4*x^3/V^2) := by
  have hy : (75184:ℚ) ≤ a := by exact_mod_cast ha
  have hz : (65839*2000:ℚ) ≤ a*(a+1:ℚ) := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ 4*x^3/V^2 by positivity)
  exact le_trans (le_of_eq (by ring)) hh
theorem regular_price (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f)
    (hg : Agreement g s D.labels h) (hh : h ≤ 5505)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) (hb : ∀ z ∈ Γ,aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    (Γ.card:ℚ) ≤ a*(a+1:ℚ)*(4*staticFee slots (fromJet f)^3/V^2) := by
  rcases regular_fork hD hs hw hf hp hv he hz hb with ⟨Q,hq,hd,ht⟩ | hu
  · have ht' : ∀ z ∈ Γ,visible f (jets g s z) := fun z h => ⟨1,hb z h⟩
    exact (visible_proper hp hv he (static_bound he) hq hd (Or.inl rfl) hg hh hs hz ht ht').trans
      (proper_num hw.allow (area_pos ..))
  exact hu
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneRaw71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem raw_price (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f) (hg : Agreement g s D.labels h) (hh : h ≤ 5505)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  let test z := aeval (jets g s z) (pderiv 2 f) = 0
  let U := Γ.filter test
  let W := Γ.filter fun z => ¬test z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  have hw' := depth_live hv
  have he' : depth f ≤ extent f := le_max_right ..
  have hc := static_limit (hf.le.trans (by norm_num))
  have hn := partial_free hv hc
  have hi := Ideal.isPrime_span_singleton_of_prime hp
  have ht : ∀ z ∈ U, aeval (point g s z) (pderiv 2 (includeRaw H)) = 0 := by
    intro z h
    rw [he,show pderiv 2 (fromJet f) = fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
      partials_eval]
    exact (mem_filter.mp h).2
  have hl₀ := singular_price hw' he' he (static_bound he) hi (surf_dim hp) rfl hn hc hg hh
    (hU.trans hs) (fun z h => jet_sites hz z (hU h)) ht
  have hl₁ := regular_price hD (hW.trans hs) hw hf hp hv he hg hh
    (fun z h => hz z (hW h)) (fun z h => (mem_filter.mp h).2)
  have hm := hl₀.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (large_stage hv) (show (0:ℚ) ≤ 65839/4 by norm_num)) _)
  refine le_trans (le_of_eq ?_) (trim_nums hw.allow (size_floor hv) (static_width_bound f)
    (Or.inl ⟨hm,hl₁⟩))
  exact_mod_cast (card_filter_add_card_filter_not test).symm
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneFlat71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem plane_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (he : e ≠ 0) (hw : degreeOf 2 e = 0) (hd : e.totalDegree < p7000)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) e = 0) :
    (Γ.card:ℚ) ≤ 548604*(e.totalDegree:ℚ)^2 := by
  have hn : fromJet e ≠ 0 := (map_ne_zero_iff _ (rename_injective _ jet_inj)).mpr he
  have hw' : degreeOf 2 (fromJet e) = 0 := by
    change degreeOf (xSlot slots 2) (rename (xSlot slots) e) = 0
    rwa [degreeOf_rename_of_injective jet_inj]
  rw [←jet_width e]
  exact static_plane_count72 hg hh hs hn hw' (fixed_jet e) (by rwa [jet_width])
    (fun z h => by rw [partials_eval];exact hz z h)
theorem partial_terminal (he : e ≠ 0) (hd : e.totalDegree < p7000) :
    ∃ i, partials e i ≠ 0 ∧ degreeOf 2 (partials e i) = 0 ∧
      (partials e i).totalDegree ≤ e.totalDegree := by
  induction heq₀ : e.totalDegree using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases hu : degreeOf 2 e = 0
    · exact ⟨0,he,hu,heq₀.le⟩
    have hn : pderiv 2 e ≠ 0 :=
      pderiv_ne_zero_of_natCast_ne_zero _ _
        (nat_ne (Nat.pos_of_ne_zero hu) ((degreeOf_le_totalDegree ..).trans_lt hd))
    have hp := partial_smaller hn
    obtain ⟨i,hi,hj,hk⟩ := ih _ (hp.trans_eq heq₀) hn (hp.trans hd) rfl
    have heq (m : ℕ) : partials e (m+1) = partials (pderiv 2 e) m := by
      induction m with
      | zero => rfl
      | succ m h => exact congrArg (pderiv 2) h
    exact ⟨i+1,by rw [heq];exact hi,by rw [heq];exact hj,
      by rw [heq];exact hk.trans (hp.trans_eq heq₀).le⟩
theorem missing_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (he : e ≠ 0) (hd : e.totalDegree < p7000)
    (hz : ∀ z ∈ Γ,¬ visible e (jets g s z)) :
    (Γ.card:ℚ) ≤ 548604*(e.totalDegree:ℚ)^2 := by
  obtain ⟨i,hi,hj,hk⟩ := partial_terminal he hd
  refine (plane_price hg hh hs hi hj (hk.trans_lt hd) ?_).trans ?_
  · intro z h
    exact not_ne_iff.mp (fun hn => hz z h ⟨i,hn⟩)
  gcongr
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneDescent71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem extract_fixed (l : Lift (fromJet f) H) : ∃ e : JetRing, includeRaw H = fromJet e := by
  have hv (i : Fin 5) (h : degreeOf i (fromJet f) = 0) : degreeOf i (includeRaw H) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    exact fun m h' => degreeOf_le_iff.mp h.le m (l.small h')
  have hh : Fixed (includeRaw H) := ⟨hv _ (fixed_jet f).1,hv _ (fixed_jet f).2⟩
  obtain ⟨e,he⟩ := hh.of_jet
  exact ⟨e,he.symm⟩
theorem extract_size (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e) :
    e.totalDegree ≤ f.totalDegree ∧ Bound H (extent f) (depth f) ![0,0] := by
  have hm : fromJet f ∈ boxSpace slots Ω (extent f) (depth f) ![0,0] := by
    rw [fromJet_mem];exact depth_mem f
  constructor
  · rw [←jet_width,←jet_width,←he]
    exact Finset.sup_mono l.small
  rw [bound_raw,boxSpace,mem_restrictSupport_iff]
  rw [boxSpace,mem_restrictSupport_iff] at hm
  exact fun _ hx => hm (l.small hx)
theorem extract_zero (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e)
    (hz : aeval (point g s z) (fromJet f) = 0) : aeval (jets g s z) e = 0 := by
  rw [←partials_eval,←he,raw_eval,l.zeros _ _ _ hz,map_zero]
theorem descent_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e) (hq : ¬ f ∣ e)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (fromJet f) = 0) (ha : 75184 ≤ a) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  let test z := ¬visible e (jets g s z)
  let U := Γ.filter test
  let W := Γ.filter fun z => ¬test z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  obtain ⟨hd,hc⟩ := extract_size l he
  have hn : e ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  have hl₀ := missing_price hg hh (hU.trans hs) hn
    (hd.trans_lt (static_limit (hf.le.trans (by norm_num)))) (fun _ h => (mem_filter.mp h).2)
  have hl₀' : (U.card:ℚ) ≤ 548604*(f.totalDegree:ℚ)^2 := hl₀.trans (by gcongr)
  have hl₁ := visible_proper hp hv he hc hq (hd.trans ((short_limits hf).1.trans (by decide)))
    (Or.inr rfl) hg hh.high (hW.trans hs) (fun z h => by rw [←partials_eval];exact hz z (hW h))
    (fun z h => extract_zero l he (hz z (hW h))) (fun z h => not_not.mp (mem_filter.mp h).2)
  refine le_trans (le_of_eq ?_) (trim_nums ha (size_floor hv) (static_width_bound f)
    (Or.inr ⟨hl₀',hl₁⟩))
  exact_mod_cast (card_filter_add_card_filter_not test).symm
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneAll71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem scaled_support {u : Ω} (hu : u ≠ 0) (f : JetRing) :
    (C u*f).support = f.support := by
  ext m
  rw [mem_support_iff,mem_support_iff,coeff_C_mul]
  exact ⟨right_ne_zero_of_mul,fun h => mul_ne_zero hu h⟩
theorem scaled_area {u : Ω} (hu : u ≠ 0) (f : JetRing) :
    staticFee slots (fromJet (C u * f)) = staticFee slots (fromJet f) := by
  rw [staticFee,staticFee,jet_weight,jet_weight,jet_index_weight,jet_index_weight]
  simp only [wt,scaled_support hu]
theorem static_W (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime (fromJet f)) (hv : 0 < degreeOf 2 f)
    (hg : Agreement g s D.labels h) (hh : Span72 h)
    (hz : ∀ z ∈ Γ,aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  obtain ⟨H,l⟩ := choose_lift hp.ne_zero
  obtain ⟨e,he⟩ := extract_fixed l
  by_cases hq : f ∣ e
  case neg => exact descent_price hg hh hs hf (jet_prime hp) hv l he hq hz hw.allow
  obtain ⟨u,hu,hu'⟩ := l.proportional (by rw [he];exact map_dvd fromJet hq)
  have hq' : Prime (C u*f) :=
    (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime (jet_prime hp)
  have he' : includeRaw H = fromJet (C u*f) := by rw [map_mul,fromJet,rename_C];exact hu'
  have hv' : 0 < degreeOf 2 (C u*f) := by
    rw [degreeOf_eq_sup,scaled_support hu,←degreeOf_eq_sup];exact hv
  have hz' : ∀ z ∈ Γ,aeval (jets g s z) (C u*f) = 0 := by
    intro z h
    rw [map_mul,←partials_eval g s z f,hz z h,mul_zero]
  rw [←scaled_area hu]
  exact raw_price hD hs hw (by rwa [scaled_area hu]) hq' hv' he' hg hh.high hz'
theorem static_jet (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime (fromJet f))
    (hg : Agreement g s D.labels h) (hh : Span72 h)
    (hz : ∀ z ∈ Γ,aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  rcases eq_zero_or_pos (degreeOf 2 f) with hv|hv
  case inr => exact static_W hD hs hw hf hp hv hg hh hz
  have hq := jet_prime hp
  have hm : 1 ≤ f.totalDegree := by
    by_contra! ht
    obtain he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht))
    have hn : f.coeff 0 ≠ 0 := fun h => hq.ne_zero (he.trans (by rw [h,map_zero]))
    exact hq.not_isUnit (by rw [he];exact (isUnit_iff_ne_zero.mpr hn).map C)
  have ha := plane_price hg hh hs hq.ne_zero hv (static_limit (hf.le.trans (by norm_num)))
    (fun z h => by rw [←partials_eval];exact hz z h)
  have hn : 0 ≤ staticFee slots (fromJet f) := area_pos ..
  have hx := trim_nums hw.allow (by exact_mod_cast hm) (static_width_bound f)
    (u:=Γ.card) (v:=0) (Or.inr ⟨ha,by positivity⟩)
  rwa [add_zero] at hx
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneFinal71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
open Iris71.Certificate.Data
theorem static_choice (p : Agreement g s t h) (ht : 264940000000000000 = t.card)
    (hw : (h ≤ 1475 ∧ a = 76142) ∨ (h ≤ 1626 ∧ a = 76446) ∨ (h ≤ 5505 ∧ a = 84201)) :
    ∃ D : Dew71.Family, D.g = g ∧ D.labels = t ∧ Dew71.Window D a := by
  obtain ⟨r,B,U,F,b,q,hm,hd⟩ := p
  let m := if a = 76142 then 19030 else if a = 76446 then 19106 else 21045
  have hl : 19030 ≤ m := by unfold m;split_ifs <;> decide
  have hu : m ≤ 21045 := by unfold m;split_ifs <;> decide
  have hf : ∀ {z}, z ∈ t → (g z).natDegree ≤ 94486+2*m := by
    intro z hz
    refine (q.degree z hz).trans ?_
    unfold m
    split_ifs <;> omega
  have htight : ∀ {z}, z ∈ t → (g z).natDegree ≤ 136576 := by
    intro z hz
    exact (q.degree z hz).trans (by omega)
  refine ⟨⟨r,g,t,ht,hm,m,hl,hu,hf,q.inj,htight⟩,rfl,rfl,?_⟩
  change (m = 19030 ∧ a = 76142) ∨ (m = 19106 ∧ a = 76446) ∨ (m = 21045 ∧ a = 84201)
  unfold m
  split_ifs <;> omega

theorem static_tuned (p : Agreement g s t h) (ht : 264940000000000000 = t.card) (hh : Span72 h)
    {F : R} (hp : Prime F) (hf : Fixed F) (hc : staticFee slots F < 11) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ,aeval (point g s z) F = 0) :
    (Γ.card:ℚ) ≤ trimRate 84201 * staticFee slots F^3 := by
  obtain ⟨D,hD,rfl,hw⟩ := static_choice (a:=84201) p ht (.inr (.inr ⟨hh.high,rfl⟩))
  obtain ⟨f,rfl⟩ := hf.of_jet
  exact static_jet hD hs hw hc hp p hh hz
end Iris71.Geo.Ruling.Tuned
end
end
end

section
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Ruling.Tuned
variable {h : ℕ}

theorem fixed_rate (x y : ℚ) (hx : 0 ≤ x) (hl : x < 110/10) (hy : 95/100 ≤ y) :
    trimRate 84201 * x^3 ≤ y * (1/20 * (444/100*x)) * Settlement.scale := by
  have h : 0 ≤ trimRate 84201 := by norm_num [trimRate,Dual.V]
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hl.le 2) hx) h
  have h₂ := mul_le_mul_of_nonneg_right hy hx
  norm_num [trimRate,Dual.V,Settlement.scale] at h₁ ⊢
  linarith only [h₁,h₂,hx]

theorem fixed_budget (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (th : Bounded N (z*unitC C) G C) (hl : 0 < E) (hu : E ≤ 20)
    (sel : Assignment N C z g w Γ cut) (hs₀ : Δ ⊆ Γ) (hm : ∀ v ∈ Δ, cut v ∈ A₀)
    (hf : ∀ P ∈ A₀, Fixed (φ P)) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (y : ℚ) (hy : 95/100 ≤ y) :
    (Δ.card:ℚ)/Settlement.scale ≤ y * ∑ P ∈ A₀, divWeight E P := by
  have hx := stationary_sum hs he th
  rw [hs.total] at hx
  have hh₀ (P : Ideal R) (_ : P ∈ A₀) : 0 ≤ staticFee slots (φ P) := area_pos _ _
  have hy₀ : 0 ≤ y := by linarith
  have hb := fee_budget hs he th hl hu (1/20) (by norm_num) (by norm_num) (by intro h;norm_num at h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hy₀)
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  rw [seed_sum hs,mul_sum,mul_sum,sum_mul,← fiber_sum Δ cut hm]
  refine sum_le_sum fun P hP => ?_
  have hz := hh₀ P hP
  have hsmall := (single_le_sum hh₀ hP).trans_lt hx
  have hin : φ P ∈ P := by
    have h : φ P ∈ Ideal.span ({φ P}:Set R) := Ideal.subset_span (Set.mem_singleton _)
    rwa [←hs.span P hP] at h
  have hon : On g w P (fiber Δ cut P) := by
    intro v hv F hF
    obtain ⟨h,he⟩ := fiber_mem.mp hv
    rw [←he] at hF
    exact sel.onMark v (hs₀ h) hF
  have hfit := static_tuned u hn hh (hs.prime P hP) (hf P hP) (hsmall.trans_le (by norm_num))
    (Γ:=fiber Δ cut P) ((filter_subset _ Δ).trans hs₀) (fun v hv => hon v hv _ hin)
  refine (hfit.trans (fixed_rate _ y hz hsmall hy)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)) hy₀)
    (by norm_num [Settlement.scale])

def loadFour (Γ : Finset K) (cut : K → Ideal R) (E : ℚ) :=
  ∑ P ∈ (divisors Γ cut).image cut, divWeight E P

theorem divisor_total (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (sel : Assignment N C z g w Γ cut) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (hu : E ≤ 20)
    (d : Settlement.Frame) (hp : 95/100 ≤ d.pay) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : TagShadow N C z (304/100) → ceilingFee d ≤ loss) :
    ((divisors Γ cut).card:ℚ)/Settlement.scale ≤ d.pay*loadFour Γ cut E + loss := by
  let D := divisors Γ cut
  let I₀ := D.image cut
  have hs : D ⊆ Γ := filter_subset _ _
  have he : ∀ P ∈ I₀, DivisorBox.Early N (z*unitC C) P := sel.divisors ss.scale
  obtain ⟨φ,hφ⟩ := early_roots he
  let A₁ := I₀.filter (fun P => Fixed (φ P))
  let A₂ := I₀.filter (fun P => ¬Fixed (φ P))
  have hs₁ : A₁ ⊆ I₀ := filter_subset _ _
  have hs₂ : A₂ ⊆ I₀ := filter_subset _ _
  let f := fun v => Fixed (φ (cut v))
  have h₁ := fixed_budget (hφ.sub hs₁) (fun _ h => he _ (hs₁ h)) b ss.scale.large hu sel
    ((filter_subset f D).trans hs) (fun v hv => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (fun _ h => (mem_filter.mp h).2) u hh hn d.pay hp
  obtain ⟨r,B,V,J,a,ch,hg,ha⟩ := u
  have hc : Quartz72.Input r g Γ B V J a w :=
    ⟨ch,hg,by have := hh.low;omega,by have := hh.high;omega⟩
  have hpay : 0 ≤ d.pay := by linarith only [hp]
  have h₂ := charge_travelling d hpay ss b hc sel ((filter_subset (fun v => ¬ f v) D).trans hs) (fun v hv => mem_filter.mpr
    ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) (fun _ h => (mem_filter.mp h).2) loss hl hw
  have hb := fee_budget (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) b ss.scale.large hu
    1 (by norm_num) le_rfl (fun _ _ h => (mem_filter.mp h).2)
  rw [one_mul] at hb
  have ht := add_le_add h₁ (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hb hpay) (le_refl loss)))
  rw [←add_div,←Nat.cast_add,card_filter_add_card_filter_not,←add_assoc,←mul_add] at ht
  have hw : (∑ P ∈ A₁, divWeight E P)+(∑ P ∈ A₂, divWeight E P) = loadFour Γ cut E :=
    sum_filter_add_sum_filter_not _ _ _
  rwa [hw] at ht
end Iris71.Certificate.Corridor.Section
end
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor
namespace Settlement.Frame
variable {d : Frame} {cost : ℕ}
theorem start_pos : 0 < Settlement.last := by norm_num [Settlement.last]
theorem mid_pos : Settlement.last < Settlement.mid := by norm_num [Settlement.last,Settlement.mid]
theorem scale_pos : 0 < Settlement.scale := by norm_num [Settlement.scale]
theorem house_pos : 0 < Settlement.H := by norm_num [Settlement.H,Settlement.A,Settlement.B,Settlement.V]
theorem ordered (s : d.safe cost) :
    Settlement.last < d.cut ∧ d.cut < d.gate ∧ d.stop < d.gate ∧ 0 < d.stop ∧ 0 < d.gate := by
  obtain ⟨_,_,hm,hs,_⟩ := s
  unfold cut at *
  exact ⟨mid_pos.trans (hm.trans hs),by linarith,by linarith, start_pos.trans (mid_pos.trans hm),
    by linarith only [hm,hs,start_pos,mid_pos]⟩
theorem points_allow (s : d.safe cost) :
    H*d.slope^3/(Settlement.last*Settlement.start*Settlement.mid*d.gate) ≤ d.j*scale := by
  obtain ⟨h₁,h₂,_,_,_⟩ := ordered s
  have hc := start_pos.trans h₁
  have he := s.1
  have hh := house_pos
  have ht : 0 < Settlement.last*Settlement.start*Settlement.mid :=
    by norm_num [Settlement.last,Settlement.start,Settlement.mid]
  have hm := mul_le_mul_of_nonneg_right (le_max_left d.points (2*d.curves)) scale_pos.le
  rw [points,div_mul_cancel₀ _ scale_pos.ne'] at hm
  exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left h₂.le ht.le)) hm
theorem curves_allow (s : d.safe cost) :
    2*(H*d.slope^2*710000000/(d.gate-Settlement.last)) ≤ d.j*scale := by
  obtain ⟨h₁,h₂,_,_,_⟩ := ordered s
  have hh := house_pos
  have hm := mul_le_mul_of_nonneg_right (le_max_right d.points (2*d.curves)) scale_pos.le
  rw [curves,mul_assoc,div_mul_cancel₀ _ scale_pos.ne'] at hm
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr h₁) (by linarith only [h₂])) (by norm_num)) hm
theorem reserve_allow (s : d.safe cost) :
    0 ≤ d.reserve ∧
    371882391*(H*d.slope) ≤ d.reserve*scale*(d.gate-d.stop) ∧
    6700000*(H*d.slope^2) ≤ d.reserve*scale*(d.gate-d.stop) := by
  have hg := sub_pos.mpr (ordered s).2.2.1
  have he := s.1
  have hs := scale_pos
  have hh := house_pos
  have hu : d.coeff*H*d.slope/scale/(d.gate-d.stop) ≤ d.reserve := le_max_left _ _
  have hc : 371882391 ≤ d.coeff := le_max_left _ _
  have hc' : 6700000*d.slope ≤ d.coeff := le_max_right _ _
  have hv : 0 < d.coeff := by linarith only [hc]
  refine ⟨le_trans (by positivity) hu,?_⟩
  have hw := (div_le_iff₀ hs).mp ((div_le_iff₀ hg).mp hu)
  constructor
  · linarith only [hw,mul_le_mul_of_nonneg_right hc (mul_pos hh he).le]
  linarith only [hw,mul_le_mul_of_nonneg_right hc' (mul_pos hh he).le]
theorem blend_first (s : d.safe cost) :
    d.j*scale*(1673/10000) ≤ d.j*d.blend 0*scale*(d.mass-d.gate+1673/10000*d.gate) := by
  have hm := sub_pos.mpr s.2.2.2.2.1
  have hg := (ordered s).2.2.2.2
  have hb : 0 < d.mass-d.gate+1673/10000*d.gate := by positivity
  unfold blend frac
  rw [sub_zero]
  exact le_of_eq (by field_simp)
theorem blend_second (s : d.safe cost) :
    d.reserve*(1673/10000) ≤ d.reserve*d.blend d.stop*
      (d.mass-d.gate+1673/10000*(d.gate-d.stop)) := by
  have hm := sub_pos.mpr s.2.2.2.2.1
  have hg := sub_pos.mpr (ordered s).2.2.1
  have hb : 0 < d.mass-d.gate+1673/10000*(d.gate-d.stop) := by positivity
  unfold blend frac
  exact le_of_eq (by rw [mul_assoc,div_mul_cancel₀ _ hb.ne'])
theorem mass_upper {M E : ℕ} {i j : Bin} (s : (mkFrame M E i j).safe cost) :
    (mkFrame M E i j).mass < value M := by
  have h := (ordered s).2.2.2.2.trans s.2.2.2.2.1
  cases M with
  | zero => norm_num [mkFrame,value,rat] at h
  | succ m => norm_num [mkFrame,value,rat];linarith
end Settlement.Frame
end Iris71.Certificate.Corridor
end
end

section
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {N : Net Ω (Fin 5)} {C : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

def nodeDebit (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (a : Ideal R) :=
  firstProjection.payment E (value 170000)
    (closeTime i N C (seating N C i a)-value 215000) a (rankKid a)

def posted (p : Projection) (E : ℚ) (P : Ideal R) :=
  if P = ⊥ then 0 else p.actual E (isAxis P) P

def reserveAt (E : ℚ) (P : Ideal R) :=
  586300000000 * posted firstProjection E P + 41700000000 * posted secondProjection E P

def adjustment (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (A : Ideal R) :=
  if rankKid A = 1 then surfaceLoss A else lineError A (closeTime i N C (seating N C i A))

def chargedAt (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (Δ : Finset K)
    (cut : K → Ideal R) (P : Ideal R) :=
  reserveAt E P + ∑ A ∈ mine (kids Δ cut) (seating N C i) P, adjustment N C i A

def netSamples (n : ℕ) (debit : ℚ) :=
  max 0 (((n:ℚ)-max 0 debit)/Settlement.scale)

theorem netSamples_le (n : ℕ) (debit : ℚ) : netSamples n debit ≤ (n:ℚ)/Settlement.scale := by
  have hs := Settlement.Frame.scale_pos
  exact max_le (by positivity)
    (div_le_div_of_nonneg_right (sub_le_self _ (le_max_left ..)) hs.le)

theorem netSamples_paid (n : ℕ) {debit : ℚ} (hd : 0 ≤ debit) :
    (n:ℚ) ≤ netSamples n debit * Settlement.scale + debit := by
  rw [← sub_le_iff_le_add,← div_le_iff₀ Settlement.Frame.scale_pos]
  unfold netSamples
  rw [max_eq_right hd]
  exact le_max_right ..

/-- Group the multiplicity, time and two section degrees at the same prime.
    The extra element accounts for children without a threefold parent. -/
def registerRow (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (Δ : Finset K) (cut : K → Ideal R)
    (pick : Ideal R → Family) (P : Ideal R) : Entry where
  family := if P = ⊥ then .base else pick P
  t := closeTime i N C P
  N := netSamples (fiber Δ (home N C i cut) P).card (chargedAt N C i E Δ cut P)
  Q := ∑ A ∈ mine (kids Δ cut) (seating N C i) P, nodeDebit N C i E A
  G := if P = ⊥ then 0 else multiplier (isAxis P) E * degreeG P
  H := if P = ⊥ then 0 else firstProjection.actual E (isAxis P) P
  J := if P = ⊥ then 0 else secondProjection.actual E (isAxis P) P

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut) (E : ℚ) (pick : Ideal R → Family)
include q

theorem credit_total :
    (∑ P ∈ sponsors N C i Δ cut, (registerRow N C i E Δ cut pick P).Q) =
      q.children.due firstProjection E := by
  have seats : ∀ A ∈ kids Δ cut, seating N C i A ∈ sponsors N C i Δ cut := by
    intro A ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
  rw [← q.node_paid]
  exact sum_fiberwise_of_maps_to seats (nodeDebit N C i E)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
end

section
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {N : Net Ω (Fin 5)} {C : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut) (E : ℚ) (pick : Ideal R → Family)
include q

theorem register (gap : i.gap ≤ j.gap) :
    Register N C E i (sponsors N C i Δ cut) isAxis (registerRow N C i E Δ cut pick) where
  time := by
    intro P _
    change value 215000 ≤ closeTime i N C P
    unfold closeTime
    split
    · exact (show value 215000 ≤ value 900000 by norm_num [value,rat]).trans q.time.le
    exact le_max_left _ _
  stop := by
    intro P hp
    by_cases hn : P = ⊥
    · change closeTime i N C P ≤ _
      rw [closeTime,ite_eq_left hn]
    exact (q.sponsor hp hn).2.2
  samples := by
    intro P _
    exact le_max_left ..
  idle := by
    intro P _ he
    simp only [registerRow,ite_eq_left he,and_self]
  parent := fun P hp hn => (q.sponsor hp hn).1
  start := by
    intro P hp hn
    obtain ⟨ht,ho⟩ := (q.sponsor hp hn).2.1
    exact ⟨ht,fun A ha hP hd => (add_le_add le_rfl (Dual.val_le.mpr gap)).trans (ho A ha hP hd)⟩
  jet := fun _ _ hn => if_neg hn
  first := fun _ _ hn => if_neg hn
  second := fun _ _ hn => if_neg hn

end Regular
end Iris71.Certificate.Corridor.Section
end
end
end
