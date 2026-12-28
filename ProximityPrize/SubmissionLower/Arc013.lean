import ProximityPrize.SubmissionLower.Arc011
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing

set_option linter.all false
set_option Elab.async false

section UnitArc013
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterSites71 -/
section
/-! The actual grid yields a deterministic separator. Every 159810
distinct hits of one decoder include over 26635 misses of any other. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}

structure Sites (f : Family) (P : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (T : Finset K) (u : K → σ → E) (F : I → MvPolynomial σ E) : Prop where
  labels : T ⊆ f.labels
  entry : ∀ i,F i ∈ V
  generate : ∀ z ∈ T,∀ c : Finset I,102333 ≤ c.card →
    forms V ≤ P ⊔ siteIdeal F c ⊔ thick (u z) 1*forms V
  dead : ∀ z ∈ T,∀ i ∈ f.misses z,F i ∈ P ⊔ thick (u z) 1*forms V
  point : ∀ z ∈ T,∃ l U,U ≤ V ∧
    LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)

theorem Family.many_misses (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hn : y ≠ z)
    (b : Finset I) (hb : b ⊆ f.hits z) (he : b.card=159810) :
    26635 ≤ (b ∩ f.misses y).card := by
  have hu : b ∩ f.hits y ⊆ f.hits z ∩ f.hits y := inter_subset_inter hb (Subset.refl _)
  have hh := (card_le_card hu).trans (f.pair_hits hz hy hn.symm)
  have ha := card_inter_add_card_sdiff b (f.hits y)
  rw [Family.misses,←sdiff_eq_inter_compl]
  omega

theorem Family.large_set (f : Family) (z : K) (c : Finset I) (hc : c ⊆ f.hits z)
    (hs : (f.hits z).card < c.card+159810) : 102333 ≤ (c ∪ f.misses z).card := by
  have hd : Disjoint c (f.hits z)ᶜ := Finset.disjoint_left.mpr fun _ hi hi' =>
    mem_compl.mp hi' (hc hi)
  rw [Family.misses,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
  omega

theorem Sites.separate (h : Sites f P V T u F) :
    ∃ L : ℕ,∀ t n : ℕ,7*t+L ≤ n → Separates P (forms V ^ n) (V^n) T u t := by
  apply Layered.separate
  intro z hz
  obtain ⟨l,U,hu,hg⟩ := h.point z hz
  obtain ⟨n,hn⟩ : ∃ n : ℕ,n=159810 := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t : ℕ,t=26635 := ⟨_,rfl⟩
  refine ⟨l,U,picks F (f.hits z) n,hu,?_,hg,?_,?_⟩
  · rw [←hn]
    exact picks_sub h.entry (f.hits z) n
  · rw [←hn]
    exact picks_generate (n:=n) (s:=f.hits z) h.entry fun c hc hs =>
      omit_sites (h.generate z hz _ (f.large_set _ _ hc (by rwa [←hn]))) (h.dead z hz)
  · intro y hy h'
    rw [←hn,←ht,lands,thick_eq_pow]
    exact picks_vanish (n:=n) (s:=f.hits z) (t:=t) h.entry (h.dead y hy)
      (fun b hb he => by
        rw [ht]
        exact Family.many_misses (h.labels hz) (h.labels hy) h' b hb (he.trans hn))

end Aster71
end
end

/- AsterKnock71 -/
section
/-! A triangular reduction for homogeneous ideal products. If a
smaller coefficient ideal already works, the next coefficient can be
added one row at a time using a bounded number of extra factors. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R]
  {A B C D F J Z₀ : Ideal R} {q h : ℕ → R} {i j m n : ℕ}

def Kills (J C A Z₀ : Ideal R) : Prop := ∃ r : ℕ,A^(r+1)*Z₀ ≤ C*J^r

theorem Kills.mono (h : Kills J C A Z₀) (hF : F ≤ Z₀) : Kills J C A F := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,(Ideal.mul_mono le_rfl hF).trans hr⟩

theorem knock (hA : A ≤ J) (hB : B ≤ J) (hZ : A*Z₀ ≤ C ⊔ B*Z₀ ⊔ J*F)
    (hF : A^(n+1)*F ≤ C*J^n) (m : ℕ) :
    A^(n+1+m)*Z₀ ≤ C*J^(n+m) ⊔ B^m*(A^(n+1)*Z₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hv : A^(n+1+m.succ)*Z₀ = (A^(n+1+m))*(A*Z₀) := by
      rw [show n+1+m.succ=n+1+m+1 by omega,←mul_assoc,←pow_succ]
    rw [hv]
    have hh := Ideal.mul_mono (le_refl (A^(n+1+m))) hZ
    rw [Ideal.mul_sup,Ideal.mul_sup,mul_comm _ C,mul_left_comm _ B,mul_left_comm _ J] at hh
    have h1 : A^(n+1+m) ≤ J^(n+m.succ) := by
      rw [show n+1+m=n+m.succ by omega]
      exact Ideal.pow_right_mono hA _
    refine hh.trans (sup_le (sup_le ((Ideal.mul_mono le_rfl h1).trans le_sup_left)
      ?_) ?_)
    · have h' := Ideal.mul_mono (le_refl B) ih
      rw [Ideal.mul_sup,mul_left_comm B C,←mul_assoc B (B^m),←pow_succ'] at h'
      rw [show n+m.succ=n+m+1 by omega,pow_succ' J]
      exact h'.trans (sup_le_sup (Ideal.mul_mono le_rfl (Ideal.mul_mono hB le_rfl)) le_rfl)
    · rw [pow_add A (n+1) m,mul_comm (A^(n+1)),mul_assoc (A^m)]
      have ht := Ideal.mul_mono (Ideal.pow_right_mono hA m) hF
      rw [mul_left_comm (J^m) C,mul_comm (J^m) (J^n),←pow_add] at ht
      have hu := Ideal.mul_mono (le_refl J) ht
      rw [mul_left_comm J C,←pow_succ'] at hu
      exact hu.trans le_sup_left

theorem Kills.add (hA : A ≤ J) (hB : B ≤ J) (hZ : A*Z₀ ≤ C ⊔ B*Z₀ ⊔ J*F)
    (hF : Kills J C A F) (hb : Kills J C B Z₀) : Kills J C A Z₀ := by
  obtain ⟨n,hn⟩ := hF
  obtain ⟨m,hm⟩ := hb
  refine ⟨n+(m+1),?_⟩
  rw [show n+(m+1)+1=n+1+(m+1) by omega]
  refine (knock hA hB hZ hn (m+1)).trans (sup_le le_rfl ?_)
  have hh := Ideal.mul_mono hm (Ideal.pow_right_mono hA (n+1))
  rw [mul_assoc,mul_comm Z₀,mul_assoc C,←pow_add,show m+(n+1)=n+(m+1) by omega] at hh
  exact hh

end Aster71
end
end

/- AsterFoldKills71 -/
section
/-! Each successive coefficient may be eliminated modulo the lower
ones. Repack a whole block of rows as a single homogeneous condition. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R]
  {A B C D F J Z₀ : Ideal R} {q h : ℕ → R} {i j m n : ℕ}

theorem Kills.zero (J C A : Ideal R) : Kills J C A ⊥ :=
  ⟨0,by simp⟩

theorem Kills.bot (J C Z₀ : Ideal R) : Kills J C ⊥ Z₀ :=
  ⟨0,by simp⟩

theorem Kills.row (hA : A ≤ J) (h : A*Z₀ ≤ C ⊔ J*F) (hF : Kills J C A F) :
    Kills J C A Z₀ :=
  Kills.add hA (bot_le : (⊥ : Ideal R) ≤ J) (by simpa using h) hF (Kills.bot ..)

theorem Kills.of_linear (hA : A ≤ J) (hB : B ≤ J)
    (h : A*Z₀ ≤ C ⊔ B*Z₀) (hb : Kills J C B Z₀) : Kills J C A Z₀ :=
  Kills.add hA hB (by simpa using h) (Kills.zero ..) hb

theorem Kills.fold (hA : A ≤ J) (hB : B ≤ J)
    (h : Kills J (C ⊔ B*Z₀) A Z₀) (hb : Kills J C B Z₀) : Kills J C A Z₀ := by
  obtain ⟨r,hr⟩ := h
  have hA' : A^(r+1) ≤ J^(r+1) := Ideal.pow_right_mono hA _
  have hB' : B*J^r ≤ J^(r+1) := by rw [pow_succ'];exact Ideal.mul_mono hB le_rfl
  have hb' : Kills (J^(r+1)) (C*J^r) (B*J^r) Z₀ := by
    obtain ⟨n,hn⟩ := hb
    refine ⟨n,?_⟩
    rw [mul_pow,←pow_mul,←pow_mul,mul_right_comm,mul_assoc C,←pow_add]
    have hh := Ideal.mul_mono hn (le_refl (J^(r*(n+1))))
    rw [mul_assoc C,←pow_add,show n+r*(n+1)=r+(r+1)*n by
      simp [mul_add,add_mul,add_comm,add_left_comm]] at hh
    exact hh
  rw [Ideal.sup_mul,mul_right_comm B] at hr
  obtain ⟨n,hn⟩ := Kills.of_linear hA' hB' hr hb'
  rw [←pow_mul,←pow_mul,mul_assoc C,←pow_add] at hn
  refine ⟨r+(r+1)*n,?_⟩
  rw [show r+(r+1)*n+1=(r+1)*(n+1) by rw [mul_add,mul_one];omega]
  exact hn

end Aster71
end
end

/- AsterConvolution71 -/
section
/-! A low vanishing convolution supplies a triangular system of
relations on each chart selected by the first nonzero coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R]
  {A B C D F J Z₀ : Ideal R} {q h : ℕ → R} {i j m n : ℕ}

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

end Aster71
end
end

/- AsterRowKill71 -/
section
/-! The low convolution controls a power of the entire coefficient
ideal, even at a base point of the projective presentation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R]
  {A B C D F J Z₀ : Ideal R} {q h : ℕ → R} {i j m n : ℕ}

theorem Kills.extend (hA : A ≤ J) (hD : D ≤ Z₀ ⊔ F) (hF : J*F ≤ C)
    (h : Kills J C A Z₀) : Kills J C A D := by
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

end Aster71
end
end

/- AsterContactPoint71 -/
section
/-! Closing the first-order generation argument. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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

end Aster71
end
end

/- AsterEvalCoeff71 -/
section
/-! Point evaluations at field scalars generate the coefficient space
of polynomials even when the coefficients belong to a larger ring. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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

end Aster71
end
end

/- AsterPalette71 -/
section
/-! Linear homogeneous coordinate forms of a numerator and denominator,
and of their error relative to a fixed decoder. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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

end Aster71
end
end

/- AsterLocalData71 -/
section
/-! A common denominator clears the full convolution. At a regular
sample the denominator is a unit to first order relative to any ideal. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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
  small : q.natDegree ≤ 102332
  bound : (wrong p q w).natDegree < n
  long : 102336 ≤ n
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
  have hr (i : ℕ) : q.coeff i ∈ rows q.coeff 102333 := by
    by_cases hi : i < 102333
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
    (hp : p.natDegree ≤ 234368) (hq : q.natDegree ≤ 102332) (hw' : w.natDegree ≤ 132078)
    (hn : 234441 < n) :
    LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n := by
  refine ⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi =>
    cleared_convolution hd w i hi (h i hi)⟩
  · have h' : (w.map (MvPolynomial.C (σ:=σ))).natDegree ≤ 132078 := (natDegree_map_le ..).trans hw'
    exact (natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (by omega))
      ((natDegree_mul_le ..).trans_lt (by omega)))
  · rw [map_pow]
    exact pow_ne_zero _ hM.unit

end Aster71
end
end

/- AsterObserve71 -/
section
/-! The lower Taylor errors generate the coordinate differences in
the first infinitesimal neighbourhood, with one common clearing factor. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → Fin 4 → E}
  {V U : Submodule E (MvPolynomial (Fin 4) E)} {z y : K} {F : I → MvPolynomial (Fin 4) E}

variable {p q : Polynomial (MvPolynomial (Fin 4) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}

variable {L : MvPolynomial (Fin 4) E} {H : ℕ → MvPolynomial (Fin 4) E}

variable {G : Type} [Field G] {π : MvPolynomial (Fin 4) E →+* G}
  {M : Motion E (Fin 4)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}

variable {δ : Derivation ℤ G G} {a₀ : Fin 4}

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
  let c := MvPolynomial.C (σ:=Fin 4) (a₀.val.factorial:E)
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
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (row_mem _ a₀.isLt)))
    (Ideal.mem_sup_right hp)

def Sees (π : MvPolynomial (Fin 4) E →+* G) (M : Motion E (Fin 4))
    (δ : Derivation ℤ G G) (x : Fin 4 → E) : Prop :=
  ∀ A : Ideal (MvPolynomial (Fin 4) E), RingHom.ker π ≤ A → (thick x 1)^2 ≤ A →
    (∀ i : Fin 4,π (MvPolynomial.X i) = δ^[i.val] (π (MvPolynomial.X M.value)) →
      offset x i ∈ A) → thick x 1 ≤ A

theorem Orbit.covers (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (hn : 4 ≤ n)
    (hx : x ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hu : MvPolynomial.eval x M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i*w.coeff i)
    (hs : Sees π M δ x) : CoveredRows (RingHom.ker π) x M d w n :=
  ⟨hs _ (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right)
    (fun i hi => h.observed hc (i.isLt.trans_le hn) hi hx hu hw)⟩

end Aster71
end
end

/- AsterLiftPair71 -/
section
/-! Degree-preserving polynomial lifts with a single common denominator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → Fin 4 → E}
  {V U : Submodule E (MvPolynomial (Fin 4) E)} {z y : K} {F : I → MvPolynomial (Fin 4) E}

variable {p q : Polynomial (MvPolynomial (Fin 4) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}

variable {L : MvPolynomial (Fin 4) E} {H : ℕ → MvPolynomial (Fin 4) E}

variable {G : Type} [Field G] {π : MvPolynomial (Fin 4) E →+* G}
  {M : Motion E (Fin 4)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}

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
    ∃ p : Polynomial (MvPolynomial (Fin 4) E), p.natDegree ≤ A₀.natDegree ∧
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

structure LiftsPair (π : MvPolynomial (Fin 4) E →+* G)
    (p q : Polynomial (MvPolynomial (Fin 4) E)) (A B : Polynomial G) (c : G) : Prop where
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

theorem sites {a₀ : Fin 4} (h : LiftsPair π p q r.tp r.tq c₀)
    (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 37236) (hn : 234441 < n) :
    Sites f (RingHom.ker π) (pool p q) T u (gridValue ρ v q) := by
  have hphy := r.physical hjet.constant hjet.unit hjet.fresh (by omega : 0<n) hs
  have hp : p.natDegree ≤ 234368 := h.psize.trans (by rw [tp,natDegree_taylor];exact hphy.num)
  have hq : q.natDegree ≤ 102332 := h.qsize.trans (by rw [tq,natDegree_taylor];exact hphy.den)
  apply local_sites (n:=n) hjet.inside _ (r.lifted_grid h)
  intro z hz
  have hw := (hreg z hz).run (fun i => (translate ρ v (f.g z)).coeff i)
    (by rw [hval];exact hjet.init _ hz)
    (translated_derivative hjet.constant hjet.unit (f.g z)) hjet.char
  have ho := r.orbit.covers hjet.char (by omega : 4 ≤ n) (hx _ hz)
    (hreg z hz).unit hw (hsee _ hz)
  have hw' : (translate ρ v (f.g z)).natDegree ≤ 132078 := by
    rw [translate,natDegree_taylor]
    exact (natDegree_map_le ..).trans (f.degree (hjet.inside hz))
  exact ⟨_,_,at_regular (hreg z hz) r.orbit.denom hw ho (r.lifted_contact h) hp hq hw' hn⟩

end Reconstruction
end Aster71
end
end

/- AsterWidth71 -/
section
/-! Linear coefficient rank after extending scalars to the Taylor base. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → Fin 4 → E}
  {V U : Submodule E (MvPolynomial (Fin 4) E)} {z y : K} {F : I → MvPolynomial (Fin 4) E}

variable {p q : Polynomial (MvPolynomial (Fin 4) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}

variable {L : MvPolynomial (Fin 4) E} {H : ℕ → MvPolynomial (Fin 4) E}

variable {G : Type} [Field G] {π : MvPolynomial (Fin 4) E →+* G}
  {M : Motion E (Fin 4)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}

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
    (θ : MvPolynomial (Fin 4) E →ₐ[E] G) (c : G)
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

end Aster71
end
end

/- AsterCover71 -/
section
/-! Degree-bounded separation by the actual continued numerator and
denominator. The common multiplier drops out independently in each degree. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → Fin 4 → E}
  {V U : Submodule E (MvPolynomial (Fin 4) E)} {z y : K} {F : I → MvPolynomial (Fin 4) E}

variable {p q : Polynomial (MvPolynomial (Fin 4) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}

variable {L : MvPolynomial (Fin 4) E} {H : ℕ → MvPolynomial (Fin 4) E}

variable {G : Type} [Field G] {π : MvPolynomial (Fin 4) E →+* G}
  {M : Motion E (Fin 4)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}

variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}

section
variable {k : Type} [Field k] [Algebra k E] [Algebra k G] [Algebra E G]
  [IsScalarTower k E G] {θ : MvPolynomial (Fin 4) E →ₐ[E] G}
  {a₀ : Fin 4}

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
    (hs : s ≤ 37236) (hn : 234441 < n) :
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
variable {a₀ : Fin 4}
variable {k₀ : Type} [Field k₀] [Algebra k₀ G]

theorem Reconstruction.covered (r : Reconstruction π b ρ v M d n s)
    (κ : k₀ →+* E)
    (hκ : ∀ c : k₀,baseMap π (κ c) = algebraMap k₀ G c)
    (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 37236) (hn : 234441 < n) :
    Covered (RingHom.ker π) T u (coeffRank k₀ r.A r.B) := by
  letI := κ.toAlgebra
  letI := (baseMap π).toAlgebra
  letI : IsScalarTower k₀ E G := IsScalarTower.of_algebraMap_eq fun a => (hκ a).symm
  let θ₀ : MvPolynomial (Fin 4) E →ₐ[E] G := {π with commutes' := fun _ => rfl}
  exact Reconstruction.cover_theta (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end

end Aster71
end
end

/- AsterScalarRank71 -/
section
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable [Algebra k F] [Infinite E]

theorem Reconstruction.scalar_rank
    (g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : (scalarMotion d R).Small W s) (hw : ∀ j,j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hR : R ∈ RingHom.ker φ) (hR' : ShortEq k R)
    (hcut : ChartBound k (RingHom.ker φ)
      ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((51000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  let H := FractionRing (Polynomial F)
  letI := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ,hδ⟩ := natural_exists F H
  let θ := newPoint E H g.num g.den
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,hd.constant]
  have ho := g.old hd hc hι hf hp hr.bounds.2.2.1
  have hker := ho.specialize h
  have hgen : ∀ S ∈ RingHom.ker φ,ShortEq k S → S ∈ RingHom.ker θ.toRingHom :=
    fun _ => ho.extend h hchar
  have hsep : φ (MvPolynomial.pderiv 3 R) ≠ 0 := by
    have h0 : φ (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 := g.orbit.denom
    rw [map_mul] at h0
    exact left_ne_zero_of_mul h0
  have hor := ho.orbit h hd hδ (hgen _ hR hR') hsep
  have hθ : θ (MvPolynomial.X (scalarMotion d R).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    change newPoint E H _ _ (MvPolynomial.X 0) = _
    rw [newPoint_var]
    change newJet H g.num g.den 0 = _
    rw [newJet,rawJet,pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))

end Aster71
end
end

/- AsterGrow71 -/
section
/-! A monomial tile containing a full ordinary simplex yields a
uniform lower bound on its leading affine coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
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

end Aster71
end
end

end
end UnitArc013

section UnitArc014
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterSolid71 -/
section
/-! Partial differentiation and prolongation preserve the ordinary and
coefficient degree bounds needed for continuing the short equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {Z₀ : MvPolynomial Coord (Polynomial k)} {w₀ h₀ : ℕ}

def PolyBox (k : Type) [Field k] [Algebra (Polynomial k) E] (w : ℕ)
    (R : MvPolynomial Coord E) : Prop :=
  ∀ i,∃ p : Polynomial k,p.natDegree ≤ w ∧ algebraMap (Polynomial k) E p = R.coeff i

theorem polyBox_map (h : Height h₀ w₀ Z₀) : PolyBox k w₀ (MvPolynomial.map ν Z₀) := by
  intro i
  refine ⟨Z₀.coeff i,?_,(coeff_map ..).symm⟩
  by_cases hi : i ∈ Z₀.support
  · exact (Nat.le_add_right _ _).trans (h _ hi)
  · rw [notMem_support_iff.mp hi,Polynomial.natDegree_zero];omega

theorem PolyBox.zero : PolyBox k w₀ (0 : MvPolynomial Coord E) :=
  fun i => ⟨0,by simp,by simp⟩

theorem PolyBox.add (h : PolyBox k w₀ R) (g : PolyBox k w₀ S) :
    PolyBox k w₀ (R+S) := by
  intro i
  obtain ⟨p,hp,hp'⟩ := h i
  obtain ⟨q,hq,hq'⟩ := g i
  exact ⟨p+q,Polynomial.natDegree_add_le_of_degree_le hp hq,by rw [map_add,hp',hq',MvPolynomial.coeff_add]⟩

theorem PolyBox.sum {F : Coord → MvPolynomial Coord E}
    (h : ∀ i,PolyBox k w₀ (F i)) : PolyBox k w₀ (∑ i,F i) := by
  induction (univ : Finset Coord) using Finset.induction_on with
  | empty => rw [sum_empty];exact PolyBox.zero
  | @insert i s hi ih => rw [sum_insert hi];exact (h i).add ih

theorem PolyBox.pd (h : PolyBox k w₀ R) (i : Coord) :
    PolyBox k w₀ (pderiv i R) := by
  intro j
  obtain ⟨p,hp,hp'⟩ := h (j+Finsupp.single i 1)
  refine ⟨p*((j i+1:ℕ):Polynomial k),?_,?_⟩
  · exact (Polynomial.natDegree_mul_le ..).trans (by rw [Polynomial.natDegree_natCast,add_zero];exact hp)
  · rw [map_mul,hp',map_natCast,coeff_pderiv,Nat.cast_add,Nat.cast_one]

theorem PolyBox.var (h : PolyBox k w₀ R) (i : Coord) :
    PolyBox k w₀ (MvPolynomial.X i * R) := by
  intro j
  rw [coeff_X_mul']
  split
  · exact h _
  · exact ⟨0,by simp,by simp⟩

theorem PolyBox.prolong (h : PolyBox k w₀ R) (hd : NaturalDeriv k d) (i : Coord) :
    PolyBox k w₀ (dr d 1 (after i) R) := by
  rw [dr_apply,one_mul]
  refine PolyBox.add ?_ (PolyBox.sum ?_)
  · intro j
    obtain ⟨p,hp,hp'⟩ := h j
    exact ⟨Polynomial.derivative p,(Polynomial.natDegree_derivative_le p).trans
      ((Nat.sub_le _ _).trans hp),by rw [shift_coeff,←hp',hd]⟩
  · intro j
    unfold after
    split
    · exact (h.pd j).var _
    · rw [zero_mul];exact PolyBox.zero

theorem Derived.polyBox (h : Derived d R S) (hd : NaturalDeriv k d)
    (hR : PolyBox k w₀ R) : PolyBox k w₀ S := by
  induction h with
  | base => exact hR
  | pd h i ih => exact ih.pd _
  | up h i ih => exact ih.prolong hd _

theorem PolyBox.descent (h : PolyBox k w₀ R) :
    ∃ F : MvPolynomial Coord (Polynomial k),MvPolynomial.map ν F = R ∧
      ∀ i,(F.coeff i).natDegree ≤ w₀ := by
  have he : R ∈ Set.range (MvPolynomial.map ν) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hc
    obtain ⟨p,_,hp⟩ := h i
    exact ⟨p,hp⟩
  obtain ⟨F,rfl⟩ := he
  refine ⟨F,rfl,fun i => ?_⟩
  obtain ⟨p,hp,hp'⟩ := h i
  rw [coeff_map] at hp'
  rwa [←IsFractionRing.injective (Polynomial k) E hp']

theorem Derived.total (h : Derived d R S) (hR : R.totalDegree ≤ w₀) :
    S.totalDegree ≤ w₀ := by
  suffices WeightCap (fun _ => 1) w₀ S from total_of_cap this
  induction h with
  | base => exact WeightCap.of_total hR
  | pd h i ih => exact (ih.pd i).mono (Nat.sub_le _ _)
  | up h i ih => exact dr_cap d _ _ WeightCap.one (after_one i) ih

theorem PolyBox.short (h : PolyBox k w₀ R)
    (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 247) : ShortEq k R := by
  obtain ⟨F,rfl,hF⟩ := h.descent
  have hf : F.support = (MvPolynomial.map ν F).support :=
    (support_map_of_injective _ (IsFractionRing.injective ..)).symm
  have hm (i) (hi : i ∈ F.support) : Finsupp.degree i ≤ 247 :=
    (le_totalDegree (hf ▸ hi)).trans ht
  refine ⟨F,1036,1135000000,⟨?_,?_⟩,by decide,rfl⟩
  · intro i hi
    have he := hm i hi
    have hw' := hF i
    omega
  · intro i hi
    have ht' : WeightCap Fin.val (247*3) (MvPolynomial.map ν F) :=
      (weight_ordinary (k:=3) (fun j : Coord => by omega) _).mono
        (Nat.mul_le_mul_right _ ht)
    have hx := ht' i (hf ▸ hi)
    have hdeg := hm i hi
    omega

theorem Derived.short (h : Derived d R S) (hd : NaturalDeriv k d)
    (hR : PolyBox k w₀ R) (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 247) :
    ShortEq k S := (h.polyBox hd hR).short hw (h.total ht)

end Aster71
end

/-! Exclusion of the scalar invariant surface obstruction using
the one-free-coordinate rank and the uniform local lower bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem scale_price (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 49584 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    30000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (49584:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (270000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*49584*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 270000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem Invariant.closed (h : Invariant D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*v₀*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) hv h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=30000000*v₀*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)*L by positivity])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Aster71
end

/-! Strong surface tariff in the presence of a second independent
physical equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {Z₀ : MvPolynomial Coord (Polynomial k)} {w₀ h₀ : ℕ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ b₀ : ℕ}
  [Infinite E]

theorem JetData.solid [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hs : Speeds B₀ l s v₀)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hQ : Law R 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(w₀-3)+1 ≤ v₀)
    (hi : 3 ∈ R.vars) (bmax : b₀ ≤ 247) (hq : Prime R)
    (hR : PolyBox k h₀ R) (h₀' : h₀ ≤ 1100000000)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧ ShortEq k F ∧
      ∀ z ∈ T, eval (j₀ z) F = 0) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (7685000000/(l:ℚ)^2) := by
  obtain ⟨F,hF,hF',hS,hFs⟩ := haux
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  refine h.strong hs hr (by omega) (by omega) (by omega) (p:=2130706433)
    (by decide) hQ hb hw hi bmax hq ⟨F,hF,hF',hFs⟩ ?_
  intro P hP T' hT R' hder he
  have hmem : F ∈ P := he.heavy.contains (hs.ordinary_charge F)
    (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hFs _ (hT hz)))
  refine he.closed hι hd hchar hr hn hn' hs.index hl h3 hs.second ?_ hs.vertical
    (hder.short hd hR h₀' (hQ.ordinary.trans bmax))
    (chart_two hP (hR.short h₀' (hQ.ordinary.trans bmax)) hq hF hmem (Or.inl hS))
  · intro i
    rwa [hs.first,mul_one]

end Aster71
end
end

/- AsterGraph71 -/
section
/-! Linear laws A R+Q use a fourth coordinate J=(∂₂A)R. The graph
equation A J+(∂₂A)Q has nonzero last partial wherever A is a unit. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

structure Graph (E : Type) [Field E] where
  A : MvPolynomial Coord E
  Q : MvPolynomial Coord E
  lower : active A 2
  fixed : active Q 2
  univariate : active (pderiv 2 A) 0

namespace Graph
variable (G : Graph E)

def a := pderiv 2 G.A
def law := G.A * MvPolynomial.X 3 + G.Q
def eqn := G.A * MvPolynomial.X 3 + G.a * G.Q
def base (d : Derivation ℤ E E) := dr d 1 (after (2:Coord))
def last (d : Derivation ℤ E E) :=
  -(base d G.a)*G.Q - MvPolynomial.X 3*(base d G.A + MvPolynomial.X 3)
    - G.a*base d G.Q - MvPolynomial.X 3 * pderiv 2 G.Q

def motion (d : Derivation ℤ E E) : Motion E Coord where
  D := G.A
  R := base d G.A + MvPolynomial.X 3
  v := ![G.A*MvPolynomial.X 1,G.A*MvPolynomial.X 2,-G.Q,G.last d]
  value := 0

theorem pd_law : pderiv 3 G.law = G.A := by
  simp [law,Derivation.leibniz,G.lower.silent (by decide : (2:Coord)<3),
    G.fixed.silent (by decide : (2:Coord)<3)]

theorem pd_eqn : pderiv 3 G.eqn = G.A := by
  have ha : pderiv 3 G.a = 0 := G.univariate.silent (by decide)
  simp [eqn,Derivation.leibniz,G.lower.silent (by decide : (2:Coord)<3),
    G.fixed.silent (by decide : (2:Coord)<3),ha]

theorem rate_formula (d : Derivation ℤ E E) {R : MvPolynomial Coord E} (h : active R 2) :
    (G.motion d).differential d R = G.A*base d R - G.Q * pderiv 2 R := by
  simp only [Motion.differential,dr_apply,base,Fin.sum_univ_succ,motion,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  have h3 : pderiv (Fin.succ (Fin.succ (Fin.succ (0:Fin 1)))) R = 0 :=
    h.silent (by decide)
  rw [h3]
  change G.A*shift d R + (G.A*MvPolynomial.X 1*pderiv 0 R +
    (G.A*MvPolynomial.X 2*pderiv 1 R + (-G.Q*pderiv 2 R + G.last d * 0))) =
    G.A * (1*shift d R + (MvPolynomial.X 1 * pderiv 0 R +
    (MvPolynomial.X 2 * pderiv 1 R + (0*pderiv 2 R + 0*0)))) - G.Q*pderiv 2 R
  ring

theorem diff_denom (d : Derivation ℤ E E) :
    (G.motion d).differential d (G.motion d).D =
      (G.motion d).D*(G.motion d).R-G.eqn := by
  change (G.motion d).differential d G.A = G.A * (base d G.A + MvPolynomial.X 3)-G.eqn
  rw [G.rate_formula d G.lower,eqn,a]
  ring

theorem diff_eqn (d : Derivation ℤ E E) :
    (G.motion d).differential d G.eqn = -(MvPolynomial.X 3+pderiv 2 G.Q)*G.eqn := by
  have ha : pderiv 2 G.a = 0 := G.univariate.silent (by decide)
  have hx : (G.motion d).differential d (MvPolynomial.X 3) = G.last d := by
    rw [Motion.differential,dr_X]
    rfl
  rw [eqn,map_add,Derivation.leibniz,Derivation.leibniz,hx,G.rate_formula _ G.lower,
    G.rate_formula (R:=G.a) _ (G.univariate.weaken (by decide : (0:Coord) ≤ 2)),G.rate_formula _ G.fixed]
  change G.A * G.last d + MvPolynomial.X 3 * (G.A*base d G.A-G.Q*G.a) +
    (G.a * (G.A*base d G.Q-G.Q*pderiv 2 G.Q) +
      G.Q * (G.A*base d G.a-G.Q*pderiv 2 G.a)) = _
  rw [ha,last]
  ring

theorem orbit (hd : ∀ c,δ (φ (C c)) = φ (C (d c)))
    (hv : ∀ i : Coord,i < 3 →
      φ ((G.motion d).v i) = φ G.A * δ (φ (MvPolynomial.X i)))
    (he : φ G.eqn = 0) (hu : φ G.A ≠ 0) :
    Orbit φ (G.motion d) d δ := by
  have hh := last_velocity (M:=G.motion d) hd hv G.eqn
  rw [he,G.diff_eqn,map_mul,he,mul_zero,map_zero,mul_zero,sub_zero,G.pd_eqn] at hh
  have hi := (mul_eq_zero.mp hh.symm).resolve_right hu
  have ho (R : MvPolynomial Coord E) :
      φ ((G.motion d).differential d R) = φ (G.motion d).D * δ (φ R) := by
    apply sub_eq_zero.mp
    rw [last_velocity (M:=G.motion d) hd hv R,hi,zero_mul]
  refine ⟨ho,hu,mul_left_cancel₀ (show φ (G.motion d).D ≠ 0 from hu) ?_⟩
  rw [←ho,G.diff_denom,map_sub,map_mul,he,sub_zero]

def point (x : Coord → E) : Coord → E :=
  fun i => if i = 3 then eval x G.a * x 3 else x i

theorem keep {R : MvPolynomial Coord E} (h : active R 2) :
    eval (G.point x) R = eval x R := by
  apply hom_congr_vars _ _ rfl
  · ext a;simp
  intro i hi _
  have h' := h _ hi
  rw [eval_X,eval_X,point,ite_eq_right (by omega)]

theorem eval_eqn (h : eval x G.law = 0) : eval (G.point x) G.eqn = 0 := by
  rw [law,eval_add,eval_mul,eval_X] at h
  rw [eqn,eval_add,eval_mul,G.keep G.lower,eval_X,point,ite_eq_left rfl,
    eval_mul,G.keep (R:=G.a) (G.univariate.weaken (by decide : (0:Coord) ≤ 2)),G.keep G.fixed]
  change _ + eval x G.a * eval x G.Q = 0
  linear_combination (eval x G.a)*h

theorem regular (hx : Aligned d x 3) (he : eval x G.law = 0) (hu : eval x G.A ≠ 0) :
    (G.motion d).Regular d (G.point x) := by
  have hv (i : Coord) (hi : i < 3) :
      eval (G.point x) ((G.motion d).v i) = eval (G.point x) G.A *
        d (eval (G.point x) (MvPolynomial.X i)) := by
    rw [eval_X,point,ite_eq_right hi.ne,hx i hi,G.keep G.lower]
    fin_cases i
    · change eval (G.point x) (G.A*MvPolynomial.X 1) = eval x G.A * x 1
      rw [eval_mul,G.keep G.lower,eval_X];rfl
    · change eval (G.point x) (G.A*MvPolynomial.X 2) = eval x G.A * x 2
      rw [eval_mul,G.keep G.lower,eval_X];rfl
    · change eval (G.point x) (-G.Q) = eval x G.A * x 3
      rw [eval_neg,G.keep G.fixed]
      rw [law,eval_add,eval_mul,eval_X] at he
      exact (eq_neg_of_add_eq_zero_left he).symm
    · contradiction
  have ho := G.orbit (φ:=eval (G.point x)) (d:=d) (δ:=d)
    (fun c => by rw [eval_C,eval_C]) hv (G.eval_eqn he) (by rwa [G.keep G.lower])
  refine ⟨ho.denom,ho.rate,fun i => ?_⟩
  have hh := ho.coeff (MvPolynomial.X i)
  rw [Motion.differential,dr_X,eval_X] at hh
  exact hh

theorem jet (h : JetData f ι u d j T 3 n) : JetData f ι u d (G.point ∘ j) T 2 n := by
  refine ⟨h.constant,h.unit,h.char,h.fresh,h.inside,h.values,h.init,fun z hz i hi => ?_⟩
  fin_cases i
  · exact h.aligned _ hz 0 (by decide)
  · exact h.aligned _ hz 1 (by decide)
  · contradiction
  · contradiction

end Graph
end Aster71
end
end

/- AsterGraphCost71 -/
section
/-! Sharp speeds of the polynomial motion on the fourth-coordinate graph. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {W : Coord → ℕ} {t : ℕ}

theorem active.reweight (h : active Q 2) {V : Coord → ℕ} (hQ : WeightCap W n Q)
    (he : ∀ i : Coord,i ≤ 2 → V i = W i) : WeightCap V n Q := by
  intro a ha
  have he' : Finsupp.weight V a = Finsupp.weight W a := by
    rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi]
    have hy := h i ((mem_vars_iff_mem_support i).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hi⟩)
    rw [he _ hy]
  rw [he']; exact hQ _ ha

namespace Graph
variable (G : Graph E)

theorem charge_base (d : Derivation ℤ E E) (hw₁ : W 1 = W 0+t) (hw₂ : W 2 = W 1+t)
    (hQ : WeightCap W n Q) : WeightCap W (n+t) (base d Q) := by
  apply dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) _ hQ
  intro i
  fin_cases i
  · exact (WeightCap.var (w:=W) (1:Coord)).mono hw₁.le
  · exact (WeightCap.var (w:=W) (2:Coord)).mono hw₂.le
  · exact WeightCap.zero
  · exact WeightCap.zero

theorem charge (d : Derivation ℤ E E) (hw₁ : W 1 = W 0+t) (hw₂ : W 2 = W 1+t)
    (hw₃ : W 3 = s) (hw₀ : W 0 ≤ s) (ht : t ≤ s)
    (hA : WeightCap W (s-t) G.A) (hQ : WeightCap W (s+W 2) G.Q) :
    (G.motion d).Small W s := by
  have hx : WeightCap W s (MvPolynomial.X 3 : MvPolynomial Coord E) :=
    (WeightCap.var _).mono hw₃.le
  have hR := ((charge_base d hw₁ hw₂ hA).mono (by omega : s-t+t ≤ s)).add hx
  have hf : WeightCap W (s+s) (-(base d G.a)*G.Q) ∧
      WeightCap W (s+s) (G.a*base d G.Q) := by
    by_cases hh : W 2 ≤ s-t
    · have ha : WeightCap W (s-t-W 2) G.a := hA.pd 2
      constructor
      · exact ((charge_base d hw₁ hw₂ ha).neg.mul hQ).mono (by omega)
      exact (ha.mul (charge_base d hw₁ hw₂ hQ)).mono (by omega)
    have hh' : G.a = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      obtain ⟨y,hy,hy'⟩ := coord_term h
      obtain ⟨a,rfl⟩ := lower_term hy'
      have h' := hA _ hy
      rw [map_add,Finsupp.weight_single,one_smul] at h'
      omega
    rw [hh',map_zero,neg_zero,zero_mul,zero_mul]
    exact ⟨WeightCap.zero,WeightCap.zero⟩
  refine ⟨hA.mono (Nat.sub_le _ _),hR,?_,hw₀⟩
  intro i
  fin_cases i
  · exact (hA.mul (WeightCap.var (1:Coord))).mono (by change _ ≤ W 0+s;omega)
  · exact (hA.mul (WeightCap.var (2:Coord))).mono (by change _ ≤ W 1+s;omega)
  · change WeightCap W (W 2+s) (-G.Q)
    exact hQ.neg.mono (by omega)
  change WeightCap W (W 3+s) (G.last d)
  rw [hw₃,last]
  exact ((hf.1.sub (hx.mul hR)).sub hf.2).sub ((hx.mul (hQ.pd 2)).mono (by omega))

structure Bounded (s v : ℕ) : Prop where
  pos : 0 < v
  wide : v ≤ s
  degA : G.A.totalDegree ≤ s
  degQ : G.Q.totalDegree ≤ s+1
  indA : WeightCap Fin.val (v-1) G.A
  indQ : WeightCap Fin.val (v+2) G.Q

variable {G}

theorem Bounded.ordinary (h : G.Bounded s v) (d : Derivation ℤ E E) :
    (G.motion d).Small (four s) s := by
  refine G.charge (t:=0) d rfl rfl rfl (show 1 ≤ s from h.pos.trans_le h.wide)
    (Nat.zero_le _) ?_ ?_
  · exact G.lower.reweight (WeightCap.of_total h.degA)
      (fun i hi => by fin_cases i <;> first | rfl | contradiction)
  exact G.fixed.reweight (WeightCap.of_total h.degQ)
    (fun i hi => by fin_cases i <;> first | rfl | contradiction)

theorem Bounded.index (h : G.Bounded s v) (d : Derivation ℤ E E) :
    (G.motion d).Small (three v) v := by
  refine G.charge (t:=1) d rfl rfl rfl (Nat.zero_le _) h.pos ?_ ?_
  · exact G.lower.reweight h.indA (fun i hi => by fin_cases i <;> first | rfl | contradiction)
  exact G.fixed.reweight h.indQ (fun i hi => by fin_cases i <;> first | rfl | contradiction)

end Graph
end Aster71
end
end

/- AsterGraphSpecial71 -/
section
/-! A graph orbit produces the ordinary derivative jet. Conversely the
last-coordinate substitution carries a scalar orbit back to the graph. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Graph
variable {G : Graph E}

def changeLast (G : Graph E) :
    MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E :=
  aeval (fun i => if i=3 then G.a*MvPolynomial.X 3 else MvPolynomial.X i)

theorem change_X (G : Graph E) (i : Coord) :
    G.changeLast (MvPolynomial.X i) = if i=3 then G.a*MvPolynomial.X 3 else MvPolynomial.X i :=
  aeval_X _ _

theorem change_C (G : Graph E) (c : E) : G.changeLast (C c) = C c :=
  G.changeLast.commutes c

theorem change_low (G : Graph E) (h : active Q 2) : G.changeLast Q = Q := by
  change G.changeLast.toRingHom Q = RingHom.id _ Q
  apply hom_congr_vars _ _ rfl
  · exact RingHom.ext (fun c => G.change_C c)
  intro i hi _
  have hv := h _ hi
  exact (G.change_X i).trans (ite_eq_right (by omega))

theorem change_eqn (G : Graph E) : G.changeLast G.eqn = G.a * G.law := by
  rw [eqn,map_add,map_mul,G.change_X,ite_eq_left rfl,map_mul,
    G.change_low G.lower,G.change_low G.fixed,G.change_low (Q:=G.a) (active_pd G.lower),law]
  ring

theorem from_scalar (h : Orbit φ (scalarMotion d G.law) d δ) (he : φ G.law = 0) :
    Orbit (φ.comp G.changeLast.toRingHom) (G.motion d) d δ := by
  have hu : φ G.A ≠ 0 := by
    have h₀ : φ (pderiv 3 G.law * pderiv 3 G.law) ≠ 0 := h.denom
    rw [map_mul,G.pd_law] at h₀
    exact left_ne_zero_of_mul h₀
  apply G.orbit
  · intro c
    change δ (φ (G.changeLast (C c))) = φ (G.changeLast (C (d c)))
    rw [G.change_C,G.change_C,h.base]
  · intro i hi
    change φ (G.changeLast ((G.motion d).v i)) =
      φ (G.changeLast G.A) * δ (φ (G.changeLast (MvPolynomial.X i)))
    rw [G.change_low G.lower,G.change_X,ite_eq_right hi.ne]
    fin_cases i
    · change φ (G.changeLast (G.A * MvPolynomial.X 1)) =
        φ G.A * δ (φ (MvPolynomial.X 0))
      rw [map_mul,G.change_low G.lower,G.change_X,ite_eq_right (by decide),map_mul,h.lower 1]
      rfl
    · change φ (G.changeLast (G.A * MvPolynomial.X 2)) =
        φ G.A * δ (φ (MvPolynomial.X 1))
      rw [map_mul,G.change_low G.lower,G.change_X,ite_eq_right (by decide),map_mul,h.lower 2,h.lower 1]
      rfl
    · change φ (G.changeLast (-G.Q)) = φ G.A * δ (φ (MvPolynomial.X 2))
      rw [map_neg,G.change_low G.fixed,map_neg]
      rw [law,map_add,map_mul] at he
      rw [←eq_neg_of_add_eq_zero_left he,h.lower 3,h.lower 2]
      rfl
    · contradiction
  · change φ (G.changeLast G.eqn) = 0
    rw [G.change_eqn,map_mul,he,mul_zero]
  change φ (G.changeLast G.A) ≠ 0
  rwa [G.change_low G.lower]

def jets (φ : MvPolynomial Coord E →+* F) (δ : Derivation ℤ F F) :=
  eval₂Hom (baseMap φ) (fun i : Coord => δ^[i.val] (φ (MvPolynomial.X 0)))

theorem jet_X (i : Coord) :
    jets φ δ (MvPolynomial.X i) = δ^[i.val] (φ (MvPolynomial.X 0)) :=
  eval₂Hom_X' ..

theorem jet_C (c : E) : jets φ δ (C c) = φ (C c) := eval₂Hom_C ..

theorem graph_jet (h : Orbit φ (G.motion d) d δ) {i : Coord} (hi : i < 3) :
    jets φ δ (MvPolynomial.X i) = φ (MvPolynomial.X i) := by
  have h₀ := h.coeff (MvPolynomial.X 0)
  have h₁ := h.coeff (MvPolynomial.X 1)
  rw [Motion.differential,dr_X] at h₀ h₁
  change φ (G.A*MvPolynomial.X 1) = φ G.A * δ (φ (MvPolynomial.X 0)) at h₀
  change φ (G.A*MvPolynomial.X 2) = φ G.A * δ (φ (MvPolynomial.X 1)) at h₁
  rw [map_mul] at h₀ h₁
  have hu : φ G.A ≠ 0 := h.denom
  have ht := mul_left_cancel₀ hu h₀
  have ht' := mul_left_cancel₀ hu h₁
  rw [jet_X]
  fin_cases i
  · rfl
  · exact ht.symm
  · exact ((congrArg δ ht.symm).trans ht'.symm)
  · contradiction

theorem lowers (h : Orbit φ (G.motion d) d δ) (hQ : active Q 2) : jets φ δ Q = φ Q :=
  hom_congr_vars (RingHom.ext fun c => jet_C c)
    (fun i hi _ => graph_jet h (by have := hQ _ hi;omega)) rfl

theorem law_jet (h : Orbit φ (G.motion d) d δ) : jets φ δ G.law = 0 := by
  have h₂ := h.coeff (MvPolynomial.X 2)
  rw [Motion.differential,dr_X] at h₂
  change φ (-G.Q) = φ G.A * δ (φ (MvPolynomial.X 2)) at h₂
  have hh : jets φ δ (MvPolynomial.X 3) = δ (φ (MvPolynomial.X 2)) :=
    by
      rw [←graph_jet h (i:=2) (by decide),jet_X,jet_X]
      exact Function.iterate_succ_apply' δ 2 _
  rw [law,map_add,map_mul,lowers h G.lower,lowers h G.fixed,hh,←h₂,map_neg,neg_add_cancel]

theorem restore (h : Orbit φ (G.motion d) d δ) (he : φ G.eqn = 0) :
    (jets φ δ).comp G.changeLast.toRingHom = φ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change jets φ δ (G.changeLast (C c)) = _
    rw [G.change_C,jet_C]
  intro i
  change jets φ δ (G.changeLast (MvPolynomial.X i)) = _
  rw [G.change_X]
  split
  · subst i
    have hu : φ G.A ≠ 0 := h.denom
    apply mul_left_cancel₀ hu
    have hj := law_jet h
    rw [law,map_add,map_mul,lowers h G.lower,lowers h G.fixed] at hj
    rw [eqn,map_add,map_mul,map_mul] at he
    rw [map_mul,lowers h (Q:=G.a) (active_pd G.lower)]
    linear_combination (φ G.a)*hj - he
  exact graph_jet h (by omega)

theorem sees (h : Orbit φ (G.motion d) d δ) (he : φ G.eqn = 0)
    (hx : x ∈ zeroLocus E (RingHom.ker φ)) (hu : eval x G.A ≠ 0) :
    Sees φ (G.motion d) δ x := by
  intro L hL hv hh
  refine regular_point hx (H:=G.eqn) he (by rwa [G.pd_eqn]) hL hv ?_
  intro i
  exact hh _ ((graph_jet h (i:=i.castSucc) (show i.val < 3 from i.isLt)).symm.trans (jet_X _))

end Graph
end Aster71
end
end

/- AsterGraphRank71 -/
section
/-! Rank of the coefficient block for a singular invariant graph
component over a rational-function base. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable [Algebra k F] [Infinite E]

theorem Reconstruction.graph_old (g : Reconstruction φ b ι (ν Polynomial.X)
    (G.motion d) d n s) (he : NaturalDeriv k d)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hc' : ∀ a,d (ι a) = 0) (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hn : 0 < n) (hs : s ≤ 37236) :
    OldPoint k (Graph.jets φ g.deriv) g.deriv g.num g.den := by
  have hb : baseMap (Graph.jets φ g.deriv) = baseMap φ :=
    RingHom.ext fun c => Graph.jet_C c
  have hx : Graph.jets φ g.deriv (MvPolynomial.X 0) = φ (MvPolynomial.X 0) :=
    Graph.graph_jet g.orbit (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · rw [hb,hx]
    exact g.physical hc' he.var hf hn hs
  · rwa [hb]
  · intro c
    have hd : g.deriv (baseMap φ (lifted E c)) =
        baseMap φ (d (lifted E c)) := g.orbit.base _
    rw [←hc,hd,he.constant,map_zero]
  · intro i
    rw [hx,Graph.jet_X]

theorem Reconstruction.graph_rank
    (g : Reconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : (G.motion d).Small W s) (hw : ∀ j,j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hR : G.eqn ∈ RingHom.ker φ) (hR' : ShortEq k G.law)
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ RingHom.ker φ →
      G.eqn ∈ I → (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((51000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  let H := FractionRing (Polynomial F)
  letI := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ,hδ⟩ := natural_exists F H
  let θ₀ := newPoint E H g.num g.den
  let θ := θ₀.comp G.changeLast
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,hd.constant]
  have ho := g.graph_old hd hc hι hf hp hr.bounds.2.2.1
  have hker : RingHom.ker θ.toRingHom ≤ RingHom.ker φ := by
    intro R h'
    have hh : Graph.jets φ g.deriv (G.changeLast R) = 0 := ho.specialize h h'
    have eq := RingHom.congr_fun (Graph.restore g.orbit hR) R
    exact eq.symm.trans hh
  have hgen : θ₀ G.law = 0 :=
    ho.extend h hchar (Graph.law_jet g.orbit) hR'
  have hsep : Graph.jets φ g.deriv (MvPolynomial.pderiv 3 G.law) ≠ 0 := by
    rw [G.pd_law,Graph.lowers g.orbit G.lower]
    exact g.orbit.denom
  have hor : Orbit θ.toRingHom (G.motion d) d δ :=
    Graph.from_scalar (ho.orbit h hd hδ hgen hsep) hgen
  have hθ : θ (MvPolynomial.X (G.motion d).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    change newPoint E H _ _ (G.changeLast (MvPolynomial.X 0)) = _
    rw [G.change_X,ite_eq_right (by decide),newPoint_var]
    change newJet H g.num g.den 0 = _
    rw [newJet,rawJet,pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  refine hcut _ (RingHom.ker_isPrime _) hker ?_ (hg.singular g.upper (by omega))
  change θ₀ (G.changeLast G.eqn) = 0
  rw [G.change_eqn,map_mul,hgen,mul_zero]

end Aster71
end
end

/- AsterGraphClear71 -/
section
/-! Clearing J from a weighted equation loses one power of A per
occurrence. The cleared degree is bounded even for huge determinants. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Projection

theorem back (h : active Q 2) : lower E (sectionAt 0 Q) = Q := by
  change ((lower E).comp (sectionAt 0)).toRingHom Q = RingHom.id _ Q
  apply hom_congr_vars _ _ rfl
  · ext a;simp [sectionAt,lower]
  intro i hi _
  have he := h _ hi
  fin_cases i
  · simp [sectionAt,lower]
  · simp [sectionAt,lower]
  · simp [sectionAt,lower]
  · contradiction

end Projection
namespace Graph

variable {G : Graph E} {k : ℕ}

def merged (G : Graph E) (a : Coord →₀ ℕ) (c : E) (k : ℕ) :=
  monomial (a.erase 3) c * (-(G.a*G.Q))^(a 3) * G.A^(k-a 3)

theorem merged_mask (G : Graph E) (a : Coord →₀ ℕ) (c : E) (k : ℕ) :
    WeightCap (mask 2) 0 (G.merged a c k) := by
  have hu : WeightCap (mask 2) 0 G.a := kept_iff.mpr (active_pd G.lower)
  have hv : WeightCap (mask 2) 0 (monomial (a.erase 3) c : MvPolynomial Coord E) := by
    apply kept_iff.mpr
    intro i hi
    by_cases he : c = 0
    · simp [he] at hi
    rw [vars_monomial he] at hi
    have hi' := hi
    by_contra he
    have hi'' : i=3 := by omega
    rw [hi'',Finsupp.support_erase] at hi'
    exact notMem_erase _ _ hi'
  exact ((hv.mul ((hu.mul (kept_iff.mpr G.fixed)).neg.pow (a 3))).mul
    ((kept_iff.mpr G.lower).pow (k-a 3))).mono (by simp)

theorem Bounded.merged_cap (h : G.Bounded s v) (a : Coord →₀ ℕ) (c : E)
    (ha : Finsupp.weight (four s) a ≤ k*s) :
    WeightCap (fun _ => 1) (2*(k*s)) (G.merged a c k) := by
  rw [four_fee] at ha
  have hs : 0 < s := h.pos.trans_le h.wide
  have hh : a 3 ≤ k := Nat.le_of_mul_le_mul_left
    (show s * a 3 ≤ s*k by rw [mul_comm s k];omega) hs
  have h₀ : WeightCap (fun _ => 1) (a 0 + a 1 + a 2)
      (monomial (a.erase 3) c : MvPolynomial Coord E) := by
    intro i hi
    have hh' := mem_singleton.mp (support_monomial_subset hi)
    subst i
    have ht : (fun _ : Coord => (1:ℕ)) = four 1 := by
      funext i;fin_cases i <;> rfl
    rw [ht,four_fee];simp
  have h₁ : WeightCap (fun _ => 1) s G.A := WeightCap.of_total h.degA
  have h₂ : WeightCap (fun _ => 1) (2*s) (-(G.a*G.Q)) :=
    (((h₁.pd 2).mul (WeightCap.of_total h.degQ)).neg).mono (by omega)
  apply ((h₀.mul (h₂.pow (a 3))).mul (h₁.pow (k-a 3))).mono
  rw [Nat.sub_mul,mul_left_comm (a 3) 2]
  rw [mul_comm s (a 3)] at ha
  omega

theorem merged_equiv (G : Graph E) (a : Coord →₀ ℕ) (c : E) (h : a 3 ≤ k) :
    Ideal.Quotient.mk (Ideal.span {G.eqn}) (G.merged a c k) =
      Ideal.Quotient.mk (Ideal.span {G.eqn}) ((monomial a c)*G.A^k) := by
  let π := Ideal.Quotient.mk (Ideal.span {G.eqn})
  have he : π (-(G.a*G.Q)) = π (MvPolynomial.X 3)*π G.A := by
    rw [←map_mul,mul_comm (MvPolynomial.X 3)]
    have hh : π G.eqn = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    change π (G.A * MvPolynomial.X 3 + G.a * G.Q) = 0 at hh
    rw [map_add] at hh
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hh).symm
  have ha : monomial a c = monomial (a.erase 3) c * MvPolynomial.X 3 ^ (a 3) := by
    rw [←monomial_add_single]
    apply congrArg (fun y : Coord →₀ ℕ => monomial y c)
    ext j
    by_cases hj : j = 3 <;> simp [hj]
  change π (G.merged a c k) = π (monomial a c * G.A^k)
  rw [merged,map_mul,map_mul,map_pow,he,map_pow,ha,map_mul,map_mul,map_pow,map_pow,
    mul_pow,←mul_assoc,mul_assoc _ (π G.A ^ _),←pow_add,Nat.add_sub_of_le h]

theorem Bounded.clear (h : G.Bounded s v) (hQ : WeightCap (four s) (k*s) Q) :
    ∃ F, active F 2 ∧ F.totalDegree ≤ 2*(k*s) ∧
      F-Q*G.A^k ∈ Ideal.span {G.eqn} := by
  let F := ∑ a ∈ Q.support,G.merged a (Q.coeff a) k
  refine ⟨F,kept_iff.mp (WeightCap.sum fun a _ => G.merged_mask _ _ _),
    total_of_cap (WeightCap.sum fun a ha => h.merged_cap _ _ (hQ _ ha)),?_⟩
  apply Ideal.Quotient.eq.mp
  unfold F
  conv_rhs => rw [as_sum Q,sum_mul]
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro i hi
  apply G.merged_equiv i
  have hx := hQ _ hi
  rw [four_fee] at hx
  exact Nat.le_of_mul_le_mul_left (show s * i 3 ≤ s*k by rw [mul_comm s k];omega)
    (h.pos.trans_le h.wide)

end Graph
end Aster71
end
end

/- AsterGraphTangent71 -/
section
/-! Invariance on the graph is controlled by a single equation on its
three-coordinate projection. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Projection
variable {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {q t : MvPolynomial (Fin 3) E}

theorem repeated [CharP E p] (hp : P.IsPrime) (he : base P = Ideal.span {q})
    (ht : D (Projection.lower E q) ∉ P) (hn : n < p)
    (h : Still D P n (Projection.lower E t)) (ht' : t ≠ 0) :
    n*q.totalDegree ≤ t.totalDegree := by
  have hq : Projection.lower E q ∈ P := show q ∈ base P from he.symm ▸ Ideal.mem_span_singleton_self _
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have h₁ : t ∈ base P := h.now
    rw [he,Ideal.mem_span_singleton] at h₁
    obtain ⟨t,rfl⟩ := h₁
    have hg := right_ne_zero_of_mul ht'
    rw [map_mul,mul_comm] at h
    have h₂ := ih (by omega) (Still.cancel hp hq ht (excludes_cast hp (by omega)) h) hg
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul ht') hg,Nat.succ_mul]
    omega

end Projection

namespace Graph
open Projection
variable {G : Graph E} {q : MvPolynomial (Fin 3) E} {k : ℕ} {c : ℚ}

theorem tangent (G : Graph E) (d : Derivation ℤ E E) :
    Tangent ((G.motion d).differential d) (Ideal.span {G.eqn}) := by
  apply Tangent.principal
  rw [G.diff_eqn]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem Bounded.extend (h : G.Bounded s v) (hp : P.IsPrime)
    (hG : G.eqn ∈ P) (hu : G.A ∉ P) (he : Projection.base P = Ideal.span {q})
    (hq : (G.motion d).differential d (Projection.lower E q) ∈ P) :
    Tangent ((G.motion d).differential d) P := by
  let D := (G.motion d).differential d
  have hq' : Projection.lower E q ∈ P :=
    show q ∈ Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
  have hG' : Ideal.span {G.eqn} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hG
  intro F hF
  have hs : 0 < s := h.pos.trans_le h.wide
  obtain ⟨H,hH,_,hm⟩ := h.clear (weight_ordinary (W:=four s) (k:=s)
    (fun i => by fin_cases i <;> simp [four] <;> omega) F)
  have hH' : sectionAt 0 H ∈ Projection.base P := by
    change Projection.lower E (sectionAt 0 H) ∈ P
    rw [Projection.back hH]
    simpa using P.add_mem (hG' hm) (Ideal.mul_mem_right (G.A^F.totalDegree) _ hF)
  have hd : D H ∈ P := by
    rw [←Projection.back hH]
    rw [he,Ideal.mem_span_singleton] at hH'
    obtain ⟨U,hU⟩ := hH'
    rw [hU,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact P.add_mem (Ideal.mul_mem_right _ _ hq') (Ideal.mul_mem_left _ _ hq)
  have hv : D (H-F*G.A^F.totalDegree) ∈ P := hG' (G.tangent d _ hm)
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hv
  have ht := P.sub_mem hd hv
  rw [sub_sub_cancel] at ht
  have hw := P.sub_mem ht (Ideal.mul_mem_right (D (G.A^F.totalDegree)) _ hF)
  rw [add_sub_cancel_left] at hw
  exact (hp.mem_or_mem hw).resolve_left (fun e => hu (hp.mem_of_pow_mem _ e))

theorem Bounded.transverse [CharP E p] (h : G.Bounded s v) (hp : P.IsPrime)
    (hG : G.eqn ∈ P) (hu : G.A ∉ P) (he : Projection.base P = Ideal.span {q})
    (hQ : WeightCap (four s) (k*s) Q)
    (ht : Still ((G.motion d).differential d) P n Q) (hn : n < p)
    (hd : 2*(k*s) < n*q.totalDegree)
    (hf : ∃ I : Ideal (MvPolynomial Coord E),
      I.IsPrime ∧ I ≤ P ∧ G.eqn ∈ I ∧ Q ∉ I) :
    Tangent ((G.motion d).differential d) P := by
  apply h.extend hp hG hu he
  by_contra hq
  obtain ⟨F,hF,hF',hm⟩ := h.clear hQ
  have hst : Still ((G.motion d).differential d) P n (Projection.lower E (sectionAt 0 F)) := by
    rw [Projection.back hF]
    have hh := (G.tangent d).inside ((Ideal.span_singleton_le_iff_mem _).mpr hG) hm n
    apply Still.mem_ideal.mp
    simpa using (Still.ideal _ _ n).add_mem (Still.mem_ideal.mpr hh) (Still.mem_ideal.mpr (ht.mul (G.A^k)))
  have hne : sectionAt 0 F ≠ 0 := by
    intro hh
    obtain ⟨I,hi,hle,hI,hnot⟩ := hf
    have hh' := Projection.back hF
    rw [hh,map_zero] at hh'
    have he' : Ideal.span {G.eqn} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hI
    have hx := he' hm
    rw [←hh',zero_sub,Ideal.neg_mem_iff] at hx
    exact hnot ((hi.mem_or_mem hx).resolve_right (fun e => hu (hle (hi.mem_of_pow_mem _ e))))
  exact hd.not_ge ((repeated hp he hq hn hst hne).trans ((section_degree 0 F).trans hF'))

end Graph
end Aster71
end
end

/- AsterGraphTest71 -/
section
/-! The shifted determinant forces invariance on any graph surface
which exceeds the stated two-dimensional price. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Graph
open Projection
variable {G : Graph E} {c : ℚ}

theorem Bounded.test [CharP E p] [Infinite E] (h : G.Bounded s v)
    (hB : B.S = four s) (hv : B.T = three v) (hs : s ≤ 19)
    (h₀ : 2000000 < p)
    (hh : Heavy B P T j s v l c r.graph)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j T i n)
    (hm : ∀ z ∈ T, (G.motion d).Regular d (j z))
    (hG : G.eqn ∈ P) (hu : G.A ∉ P)
    (hf : ∃ I : Ideal (MvPolynomial Coord E),
      I.IsPrime ∧ I ≤ P ∧ G.eqn ∈ I ∧ (G.motion d).check d basis ι u n r.x ∉ I) :
    Tangent ((G.motion d).differential d) P ∧
      (G.motion d).check d basis ι u n r.x ∈ P := by
  have h₁ : (G.motion d).Small B.S s := by rw [hB];exact h.ordinary d
  have h₂ : (G.motion d).Small B.T v := by rw [hv];exact h.index d
  have ht := hh.singular_graph hr hn hJ hm rfl h₁ h₂
  refine ⟨?_,ht 0 (by decide)⟩
  have hq := base_dim hh.prime hh.dim_eq hG (by rwa [G.pd_eqn])
  let _ := hh.prime
  have hp : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨q,_,he⟩ := prime_surface hp hq
  obtain ⟨hd,hx,hx',_,_,_,hg,_⟩ := hr.bounds
  by_cases hdeg : 2*q.totalDegree+1000 ≤ r.graph
  · apply h.extend hh.prime hG hu he
    have hw : 0 < s := (h.pos.trans_le h.wide)
    have hv' := h.pos
    have hcost : Tariff B s v (Projection.lower E q) (2*q.totalDegree) := by
      have hb : (Projection.lower E q).totalDegree ≤ q.totalDegree := totalDegree_rename_le _ _
      constructor
      · rw [hB]
        exact (weight_ordinary (k:=s) (fun i => by fin_cases i <;> simp [four] <;> omega) _).mono
          (Nat.mul_le_mul_right _ (by omega))
      · rw [hv]
        apply (weight_ordinary (k:=2*v) (fun i => by fin_cases i <;> simp [three] <;> omega) _).mono
        rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
    have hq' : Projection.lower E q ∈ P :=
      show q ∈ Projection.base P from he.symm ▸ Ideal.mem_span_singleton_self _
    apply hh.contains ((Motion.controlled h₁ h₂ hm).deriv hcost) (t:=1) (by decide) (by omega)
    intro z hz
    exact (Motion.controlled h₁ h₂ hm).samples z hz _ (thick_one.mpr (hh.sites z hz _ hq'))
  have hy : basis.d ≤ r.x := by omega
  apply h.transverse hh.prime hG hu he ((h.ordinary d).check _ basis ι u hy hn) ht (by omega) _ hf
  have hn' : r.x*r.x+2*r.x-basis.d*basis.d ≤ r.graph*18468 := by
    have hw := hr.charges.2.1
    unfold Rate.wt at hw
    exact (Nat.le_of_add_right_le hw).trans (Nat.mul_le_mul_left _ (by omega))
  have hmax := Nat.mul_le_mul hn' hs
  omega

end Graph
end Aster71
end
end

/- AsterGraphLoad71 -/
section
/-! Reconstruction for either dimension on a singular invariant
component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

theorem JetData.assemble
    (h : JetData f ι u d j₀ T i₀ n) (hM : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (j₀ z))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hp : D.IsPrime) (ht : 1<T.card) (hs : ∀ z ∈ T,j₀ z ∈ MvPolynomial.zeroLocus E D)
    (htan : Tangent (M.differential d) D)
    (hsep : M.differential d M.D-M.D*M.R ∈ D)
    (hcheck : M.check d b ι u n r.x ∈ D) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), D = RingHom.ker φ ∧
      Nonempty (Reconstruction φ b ι u M d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point D hp
  obtain ⟨z,hz,y,hy,he⟩ := Finset.one_lt_card.mp ht
  have hD : φ M.D ≠ 0 := by
    intro h'
    exact (hreg z hz).unit (by rw [←MvPolynomial.aeval_eq_eval];exact hs z hz _ h')
  rw [RingHom.mem_ker,map_sub,map_mul,sub_eq_zero] at hsep
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD hsep
  have hm : ∀ a, φ (MvPolynomial.X M.value) ≠ baseMap φ a := by
    rw [hM]
    intro a ha
    have hx : MvPolynomial.X 0-MvPolynomial.C a ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr ha
    have h' (x : K) (hx' : x ∈ T) : j₀ x 0 = a := by
      have hl := hs _ hx' _ hx
      rwa [MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,
        sub_eq_zero] at hl
    exact he (h.values hz hy ((h' z hz).trans (h' y hy).symm))
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨a,ha,ha',q,hq,hq'⟩ := hδ.pair (b:=b) h.constant h.unit
    h.char h.fresh hm (by omega : b.d < r.x) hn (RingHom.mem_ker.mp hcheck)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,a,ha,ha',q,hq,hq'⟩⟩⟩

structure PhysicalBase (k : Type) [Field k] {E : Type} [Field E]
    [Algebra (Polynomial k) E] (d : Derivation ℤ E E) (ι : K →+* E)
    (n : ℕ) : Prop where
  inclusion : ∃ κ₀ : K →+* k,ι = (lifted E).comp κ₀
  deriv : NaturalDeriv k d
  char : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0
  length : 1074472 ≤ n
  upper : n ≤ 2130706433

theorem graph_load_aux {c L C₀ : ℚ} (hv : 0 < v₀) (hv' : v₀ ≤ 4)
    (hl : 0 < L) (h₂ : m=1 ∨ m=2)
    (hC : L*((if v₀=1 then 1 else 2:ℕ):ℚ)^(m+1) ≤ C₀)
    (hc : 95000/2*(64000/2:ℚ)^m ≤ c) :
    ((3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m / ((m+1:ℕ):ℚ)) *
      ((7*(m+1)+1:ℕ):ℚ)^(m+1) < c*C₀*((m+1).factorial:ℚ) := by
  have h0 : 0 ≤ 95000/2*(64000/2:ℚ)^m := by positivity
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hC (by positivity) (h0.trans hc)) (by positivity))
  rcases h₂ with rfl|rfl <;> interval_cases v₀ <;>
    norm_num [Nat.factorial] <;> linarith only [hl]

theorem graph_load (hb : PhysicalBase k d ι n)
    (g : Reconstruction φ b ι (ν Polynomial.X) (G.motion d) d n r.x)
    (h : JetData f ι (ν Polynomial.X) d j₀ T 2 n)
    (hreg : ∀ z ∈ T,(G.motion d).Regular d (j₀ z))
    (hr : r.Valid b.d) (hx : G.Bounded s v₀) (hv : v₀ ≤ 4)
    (hB : B₀.S = four s) (hV : B₀.T = three v₀) (ha : 2*s ≤ B₀.a) (hb' : 2*v₀ ≤ B₀.b)
    (hG : G.eqn ∈ RingHom.ker φ) (hG' : ShortEq k G.law)
    (hs : ∀ z ∈ T,j₀ z ∈ MvPolynomial.zeroLocus E (RingHom.ker φ))
    (hcut : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → I ≤ RingHom.ker φ →
      G.eqn ∈ I → (G.motion d).check d b ι (ν Polynomial.X) n r.x ∈ I → dim I ≤ m+1)
    (hm : dim (RingHom.ker φ) = m+1) (h₂ : m=1 ∨ m=2)
    {c : ℚ} (hc : 95000/2*(64000/2:ℚ)^m ≤ c) :
    Cap (load (RingHom.ker φ) T j₀ (fun _ => 1)) (m+1)
      (c*coeff (B₀.chart E) (RingHom.ker φ) (m+1)) := by
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T,Sees φ (G.motion d) g.deriv (j₀ z) :=
    fun z hz => Graph.sees g.orbit hG (hs z hz) (hreg z hz).unit
  have hn := hb.length
  have hx' := hr.bounds.2.2.1
  have hg := g.covered (lifted E) hbase h rfl hreg hseen hs hx' (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp := RingHom.ker_isPrime φ
  have hl : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hp.ne_top
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hv' := hx.pos
  have ht := hx.wide
  have hw (i : Coord) (hi : i ≠ 0) : 1 ≤ three v₀ i := by
    fin_cases i
    · contradiction
    · exact le_rfl
    · exact (by decide : 1 ≤ 2)
    · exact hv'
  have hk := g.graph_rank hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
    (hx.index d) hw hx.pos hG hG' hcut hm (e:=3/2*L) (by change L<3/2*L;linarith)
    (a:=(3/2*L)*2^(m+1)*((51000*v₀:ℕ):ℚ)^m / ((m+1:ℕ):ℚ))
    (by rw [mul_div_cancel₀ _ (by positivity)])
  apply hg.mass hp hm (by omega) _ hk
  · refine graph_load_aux hx.pos hv hl h₂ ?_ hc
    refine Box.grow_coeff (by split <;> decide) ?_ ?_ hm
    · intro i
      apply le_trans _ ha
      rw [hB]
      exact Nat.mul_le_mul (by split <;> decide) (by fin_cases i <;> simp [four] <;> omega)
    · intro i
      apply le_trans _ hb'
      rw [hV]
      fin_cases i <;> simp [three] <;> split_ifs <;> omega
  intro z hz
  have hsep : MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 G.eqn) ≠ 0 := by
    rw [G.pd_eqn]; exact (hreg z hz).unit
  rcases h₂ with rfl | rfl
  · exact regular_two hp hm (hs z hz) hG hsep
  exact ⟨0,regular_three (hs z hz) hG hsep⟩

end Aster71
end
end

/- AsterGraphPrime71 -/
section
/-! The graph can have factors supported on the denominator locus.
One prime component contains every sample with nonzero denominator. -/
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

namespace Graph

variable {G : Graph E} {R : MvPolynomial Coord E}

theorem last_free (h : active R 2) : R.degreeOf 3 = 0 := by
  by_contra he
  have := h 3 (mem_vars_iff_degreeOf_ne_zero.mpr he)
  contradiction

theorem eqn_degree (G : Graph E) : G.eqn.degreeOf 3 ≤ 1 := by
  apply (degreeOf_add_le 3 _ _).trans
  apply max_le
  · exact (degreeOf_mul_le ..).trans (by rw [last_free G.lower,degreeOf_X_self])
  exact (degreeOf_mul_le ..).trans (by
    rw [last_free (R:=G.a) (active_pd G.lower),last_free G.fixed];decide)

structure Component (G : Graph E) (R : MvPolynomial Coord E) : Prop where
  prime : Prime R
  factor : R ∣ G.eqn
  unit : G.A ∉ Ideal.span {R}
  minimal : ∀ I : Ideal (MvPolynomial Coord E), I.IsPrime → G.A ∉ I → G.eqn ∈ I → R ∈ I

theorem component (he : eval x G.eqn = 0) (hu : eval x G.A ≠ 0) :
    ∃ R, G.Component R := by
  let P := RingHom.ker (eval x)
  have hp : P.IsPrime := RingHom.ker_isPrime _
  have hh : pderiv 3 G.eqn ∉ P := by rw [G.pd_eqn];exact hu
  have hn : G.eqn ≠ 0 := by intro h;exact hh (by rw [h,map_zero];exact Ideal.zero_mem _)
  obtain ⟨R,hr,hr',C,hC⟩ := prime_at hp (show G.eqn ∈ P from he) hn
  have hA : G.A = R * pderiv 3 C + C * pderiv 3 R := by
    rw [←G.pd_eqn,hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  have hv : pderiv 3 R ≠ 0 := by
    intro hv
    rw [hv,mul_zero,add_zero] at hA
    exact hu (show G.A ∈ P from hA.symm ▸ Ideal.mul_mem_right _ _ hr)
  have hl : C.degreeOf 3 = 0 := by
    have hw := G.eqn_degree
    have hc : C ≠ 0 := right_ne_zero_of_mul (hC ▸ hn : R*C ≠ 0)
    have hr₀ : R.degreeOf 3 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp
      (by by_contra h;exact hv (pderiv_eq_zero_of_notMem_vars h))
    rw [hC,degreeOf_mul_eq hr'.ne_zero hc] at hw
    omega
  have hs : pderiv 3 C = 0 := pderiv_eq_zero_of_notMem_vars fun h =>
    mem_vars_iff_degreeOf_ne_zero.mp h hl
  rw [hs,mul_zero,zero_add] at hA
  refine ⟨R,hr',⟨C,hC⟩,fun hx => hu (show G.A ∈ P from
    (Ideal.span_singleton_le_iff_mem P).mpr hr hx),?_⟩
  intro I hi hi' h
  rw [hC] at h
  exact (hi.mem_or_mem h).resolve_right (fun hc =>
    hi' (hA.symm ▸ Ideal.mul_mem_right _ _ hc))

theorem Component.sites (h : G.Component R) (he : eval x G.eqn = 0) (hu : eval x G.A ≠ 0) :
    x ∈ zeroLocus E (Ideal.span {R}) := by
  have hr := h.minimal _ (RingHom.ker_isPrime (eval x)) hu he
  intro p hp
  rw [aeval_eq_eval]
  exact (Ideal.span_singleton_le_iff_mem (RingHom.ker (eval x))).mpr hr hp

theorem Component.fixed (h : G.Component R) (d : Derivation ℤ E E) :
    Tangent ((G.motion d).differential d) (Ideal.span {R}) := by
  have hi := Ideal.isPrime_span_singleton_of_prime h.prime
  have hr : R ∈ Ideal.span {R} := Ideal.mem_span_singleton_self _
  have he : G.eqn ∈ Ideal.span {R} := Ideal.mem_span_singleton.mpr h.factor
  have ht : (G.motion d).differential d G.eqn ∈ Ideal.span {R} := by
    rw [G.diff_eqn];exact Ideal.mul_mem_left _ _ he
  obtain ⟨C,hC⟩ := h.factor
  have hc : C ∉ Ideal.span {R} := by
    intro hc
    apply h.unit
    rw [←G.pd_eqn,hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hr) (Ideal.mul_mem_right _ _ hc)
  apply Tangent.principal
  rw [hC,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at ht
  have hh := Ideal.sub_mem _ ht (Ideal.mul_mem_right ((G.motion d).differential d C) _ hr)
  rw [add_sub_cancel_left] at hh
  exact (hi.mem_or_mem hh).resolve_left hc

end Graph
end Aster71
end
end

end
end UnitArc014

section UnitSlateord7_6
-- SweepShort
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {Z₀ : MvPolynomial Coord (Polynomial k)} {w₀ h₀ : ℕ}

theorem PolyBox.wide_short (h : PolyBox k w₀ R)
    (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 229) : ShortEq k R := by
  obtain ⟨F,rfl,hF⟩ := h.descent
  have hf : F.support = (MvPolynomial.map ν F).support :=
    (support_map_of_injective _ (IsFractionRing.injective ..)).symm
  have hm (i) (hi : i ∈ F.support) : Finsupp.degree i ≤ 229 :=
    (le_totalDegree (hf ▸ hi)).trans ht
  refine ⟨F,932,1133000000,⟨?_,?_⟩,by decide,rfl⟩
  · intro i hi
    have he := hm i hi
    have hw' := hF i
    omega
  · intro i hi
    have ht' : WeightCap Fin.val (229*3) (MvPolynomial.map ν F) :=
      (weight_ordinary (k:=3) (fun j : Coord => by omega) _).mono
        (Nat.mul_le_mul_right _ ht)
    have hx := ht' i (hf ▸ hi)
    have hdeg := hm i hi
    omega

theorem Derived.wide_short (h : Derived d R S) (hd : NaturalDeriv k d)
    (hR : PolyBox k w₀ R) (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 229) :
    ShortEq k S := (h.polyBox hd hR).wide_short hw (h.total ht)

end Aster71
end
end UnitSlateord7_6

section UnitSurfaceTrace
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {b s v l k n r t : ℕ}
  {G : MvPolynomial Coord E} {P I : Ideal (MvPolynomial Coord E)}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

structure Trace (B : Box Coord) (P : Ideal (MvPolynomial Coord E))
    (T : Finset K) (j : K → Coord → E) (l s v r : ℕ) : Prop where
  prime : P.IsPrime
  dim_eq : dim P = 1
  speeds : Speeds B l s v
  inj : Set.InjOn j (T : Set K)
  sites : ∀ z ∈ T, j z ∈ zeroLocus E P
  excess : ¬ Cap (load P T j (fun _ => 1)) 1 ((r:ℚ)/l * coeff (B.chart E) P 1)

theorem Trace.contains (h : Trace B P T j l s v r)
    (hg : Tariff B s v G k) (ht : 0 < t) (hk : k ≤ t*r)
    (hv : ∀ z ∈ T, G ∈ thick (j z) t) : G ∈ P := by
  by_contra hne
  apply h.excess
  have ha := hg.allowed h.speeds.pos h.speeds.horizontal h.speeds.vertical
  have hc := curve_cut (v:=fun _ => t*1) h.inj h.prime h.dim_eq hne ha
    (fun z hz => Ideal.mem_sup_right (by simpa using hv z hz))
  rw [load_scale (w:=fun _ => 1)] at hc
  refine cap_cancel hc ht ?_
  rw [←mul_assoc,←mul_div_assoc,←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hk) (by positivity)) (coeff_nonneg h.dim_eq.le)

theorem Trace.still (h : Trace B P T j l s v r)
    (hg : Tariff B s v G k) (ht : 0 < t) (hk : k+n ≤ t*r)
    (hv : ∀ z ∈ T, G ∈ thick (j z) t) (hd : ∀ z ∈ T, Tangent D (thick (j z) t))
    (step : ∀ {a f}, Tariff B s v f a → Tariff B s v (D f) (a+1)) :
    Still D P n G := by
  intro i hi
  have hu : Tariff B s v (D^[i] G) (k+i) := by
    clear hi
    induction i with
    | zero => exact hg
    | succ i ih => rw [Function.iterate_succ_apply'];exact step ih
  exact h.contains hu ht (by omega) (fun z hz => (hd z hz).still (hv z hz) n i hi)

theorem Trace.impose (h : Trace B P T j l s v r) (hc : Controlled B D T j s v)
    (hg : G ∈ P) (he : G.totalDegree ≤ k*s) (hv : 3*G.totalDegree ≤ k*v)
    (hn : k+n ≤ r) : Still D P n G := by
  have ha : Tariff B s v G k := by
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total he
    rw [h.speeds.second]
    apply (weight_ordinary (k:=3) (by intro i;omega) G).mono
    rwa [mul_comm]
  exact h.still ha (t:=1) (by decide) (by simpa using hn)
    (fun z hz => thick_one.mpr (h.sites z hz G hg)) hc.samples hc.deriv

theorem trace_tangent [CharP E 2130706433]
    (hi : I.IsPrime) (hd : dim I = 2) (hip : I ≤ P)
    (hp : P.IsPrime) (he : dim P = 1) (ht : Tangent D I)
    (hg : G ∉ I) (hs : Still D P n G) (hn : n < 2130706433)
    (hc : (G.totalDegree:ℚ)*affineDegree I < n*affineDegree P) : Tangent D P := by
  have ha : I ⊔ Ideal.span {G} ≤ Still.ideal D P n :=
    sup_le (fun _ h => ht.inside hip h n) ((Ideal.span_singleton_le_iff_mem _).mpr hs)
  have hu : dim (I ⊔ Ideal.span {G}) ≤ 1 := (cut_drop hi hg).trans_eq (by rw [hd])
  apply Tangent.of_budget (B:=ordinary E Coord) hp hn hu ha
  refine (coeff_principal hi hd hg (show (ordinary E Coord).lifts G G.totalDegree
    from ⟨G,le_rfl,rfl⟩)).trans_lt ?_
  rw [ordinary_coeff hd,ordinary_coeff he] at hc
  norm_num [Nat.factorial] at hc ⊢
  linarith only [hc]

end Aster71
end
end UnitSurfaceTrace

section UnitSurfaceSection
-- The point-product argument follows Dew71.curve_section_bound.
/- AtlasDewExpand71 -/
section SurfaceSectionProof
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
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
end Aster71.Trace
end
end SurfaceSectionProof

/- AtlasDewKemperman71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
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
end Aster71.Trace
end
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

open Module
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial (Fin 3) E)}
  {n m c : ℕ} {x : Fin 3 → E} {R : MvPolynomial (Fin 3) E}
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
theorem section_full (_hr : R ≠ 0) (hb : n < R.totalDegree) :
    (n+3).choose 3 ≤ affineHilbertFunction (Ideal.span {R}) n := by
  have he := affineHilbertFunction_bot (σ:=Fin 3) (k:=E) n
  rw [Nat.card_fin] at he
  rw [←he]
  by_contra! hc
  let f := ((Ideal.Quotient.factorₐ E (show ⊥ ≤ Ideal.span {R} from bot_le)).toLinearMap.domRestrict
    (quotientDegreeLE ⊥ n)).codRestrict (quotientDegreeLE (Ideal.span {R}) n) (fun x => by
      obtain ⟨p,hp,hpx⟩ := mem_quotientDegreeLE.mp x.property
      rw [LinearMap.domRestrict_apply,←hpx]
      exact mk_mem_quotientDegreeLE hp)
  have hn : ¬ Function.Injective f :=
    fun hi => (not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨x,hx⟩,he',hn⟩ := hn
  obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp hx
  have hg₀ : g ≠ 0 := by rintro rfl; apply hn;exact Subtype.ext (map_zero _)
  have hgr : g ∈ Ideal.span {R} := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he')
  exact hb.not_ge ((totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp hgr) hg₀).trans hg)

theorem section_deep (hr : R ≠ 0) (hc : (c:ℚ) ≤ R.totalDegree) (hc' : c ≤ n/20) :
    19*c*(n:ℚ)^2/40 ≤ (affineHilbertFunction (Ideal.span {R}) n:ℚ) := by
  have h₁ : (20:ℚ)*c ≤ n := by exact_mod_cast (show 20*c ≤ n by omega)
  have h₀ := Nat.cast_nonneg (α:=ℚ) c
  by_cases hh : n < R.totalDegree
  · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
    rw [choose3]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ), Nat.cast_nonneg (α:=ℚ) n, pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
  rw [affineHilbertFunction_span_singleton hr (by omega : R.totalDegree ≤ n),
    Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega : R.totalDegree ≤ n)]
  have h₂ : (R.totalDegree:ℚ) ≤ n := by exact_mod_cast le_of_not_gt hh
  have he : ((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
      ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3) := by
    gcongr <;> first | apply mul_nonneg <;> linarith | linarith
  have ha : 0 ≤ (n:ℚ)-20*c := by linarith
  have hn := Nat.cast_nonneg (α:=ℚ) n
  linarith only [he, mul_nonneg (mul_nonneg h₀ hn) ha, mul_nonneg h₀ ha,
    sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]

theorem section_min (hr : R ≠ 0) (hc : (c:ℚ) ≤ R.totalDegree) (hc' : c ≤ n/4) :
    c*(n:ℚ)^2/3 ≤ (affineHilbertFunction (Ideal.span {R}) n:ℚ) := by
  have h₁ : (4:ℚ)*c ≤ n := by exact_mod_cast (show 4*c ≤ n by omega)
  have h₀ := Nat.cast_nonneg (α:=ℚ) c
  by_cases hh : n < R.totalDegree
  · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
    rw [choose3]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ), Nat.cast_nonneg (α:=ℚ) n, pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
  rw [affineHilbertFunction_span_singleton hr (by omega : R.totalDegree ≤ n),
    Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega : R.totalDegree ≤ n)]
  have h₂ : (R.totalDegree:ℚ) ≤ n := by exact_mod_cast le_of_not_gt hh
  have he : ((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
      ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3) := by
    gcongr <;> first | apply mul_nonneg <;> linarith | linarith
  have ha : 0 ≤ (n:ℚ)-4*c := by linarith
  linarith only [he, mul_nonneg h₀ (sq_nonneg ((n:ℚ)-4*c)),
    mul_nonneg (sq_nonneg (c:ℚ)) ha,mul_nonneg h₀ ha,
    sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]
end Aster71.Trace
end
end UnitSurfaceSection

section UnitSurfaceWindow
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {R H : MvPolynomial Coord E} {s v l r : ℕ}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem joint_degree (hd : dim I = 2) (hr : Prime R)
    (hm : R ∈ I) (hf : H ∉ Ideal.span {R}) (hg : H ∈ I) :
    affineDegree I ≤ (R.totalDegree:ℚ)*H.totalDegree := by
  have hi := Ideal.isPrime_span_singleton_of_prime hr
  have hi' : dim (Ideal.span {R}) = 3 := by
    have he := natDegree_affineHilbertPolynomial_span_singleton_add_one hr.ne_zero hi.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at he
    exact Nat.succ.inj he
  have h₁ : dim (Ideal.span {R} ⊔ Ideal.span {H}) ≤ 2 :=
    (cut_drop hi hf).trans_eq (by rw [hi'])
  have h₂ : Ideal.span {R} ⊔ Ideal.span {H} ≤ I :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
      ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  have h₃ := (coeff_mono (B:=ordinary E Coord) h₂ h₁).trans
    (coeff_principal hi hi' hf (show (ordinary E Coord).lifts H H.totalDegree from ⟨H,le_rfl,rfl⟩))
  rw [←affineDegree_span_singleton hr.ne_zero,ordinary_coeff hi',ordinary_coeff hd]
  norm_num [Nat.factorial] at h₃ ⊢
  linarith only [h₃]

theorem window {a b : ℚ} {m : ℕ}
    (ha : 0 < a) (ha' : a ≤ 1610000) (hm : a ≤ 210*m)
    (hb : 40000 ≤ b) (hb' : b ≤ 8150*a) :
    ∃ n c k j : ℕ, 2*n ≤ k*96 ∧ k+j ≤ 78750 ∧ j ≤ 31000 ∧ c ≤ m ∧ c ≤ n/4 ∧
      (n:ℚ)*a < j*b ∧ ((n:ℚ)*b+1 < c*(n:ℚ)^2/3 ∨
        c ≤ n/20 ∧ (n:ℚ)*b+1 < 19*c*(n:ℚ)^2/40) := by
  by_cases hhi : 2000*a ≤ b
  · refine ⟨3620000,min m 180000,75500,3000,by decide,by decide,by decide,
      min_le_left _ _,by omega,?_,?_⟩
    · push_cast;linarith
    right
    refine ⟨by omega,?_⟩
    rcases le_total m 180000 with h|h
    · rw [min_eq_left h];push_cast;linarith
    rw [min_eq_right h];push_cast;linarith
  let t := min 500000 ⌊7500*b/a⌋₊
  have ht : t ≤ 500000 := min_le_left _ _
  have hta : (t:ℚ)*a ≤ 7500*b :=
    (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by have : 0 < b := (by linarith); positivity)))
  have hlo : 180 ≤ (t:ℚ) := by
    have hh : (180:ℚ) ≤ 7500*b/a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast (le_min (by decide : 180 ≤ 500000) (Nat.le_floor hh))
  have hm' : 3*b+3 < 4*(t:ℚ)*m ∧ 3*b+3 < 4*(t:ℚ)*t := by
    have hx := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
    rcases le_total 500000 ⌊7500*b/a⌋₊ with hh|hh
    · have he : (t:ℚ) = 500000 := by rw [show t = 500000 from min_eq_left hh];norm_num
      rw [he] at hx ⊢
      constructor <;> linarith
    have hh' := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (7500*b/a))
    rw [show ⌊7500*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
    have hta' := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
    have ht' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
    constructor <;> linarith
  refine ⟨4*t,min m t,47000,31000,by omega,by decide,by decide,min_le_left _ _,by omega,?_,?_⟩
  · push_cast; linarith
  left
  have hc : 3*b+3 < 4*(t:ℚ)*(min m t:ℕ) := by
    rcases le_total m t with h|h
    · rw [min_eq_left h];exact hm'.1
    rw [min_eq_right h];exact hm'.2
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hlo,mul_lt_mul_of_pos_left hc (show (0:ℚ)<t by linarith)]

theorem tangent_mid [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I) (hr : Prime R) (hm : R ∈ I)
    (hr' : pderiv 3 R ≠ 0) (h₀ : R.totalDegree ≤ 210)
    (hh : H ∈ I) (hh' : pderiv 3 H ∉ I)
    (ha : affineDegree I ≤ 1610000)
    (hz : 40000 ≤ affineDegree P) (hx : affineDegree P ≤ 8150*affineDegree I)
    (hs : 96 ≤ s) (hv : 96 ≤ v) (hf : 78750 ≤ r) : Tangent D P := by
  have he := Projection.base_dim hi hd hh hh'
  have hb : (Projection.base I).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨p,hp,hp'⟩ := Projection.prime_surface hb he
  have hp₀ : Projection.lower E p ∈ I := by
    change p ∈ Projection.base I
    rw [hp'];exact Ideal.mem_span_singleton_self _
  have hp₁ : Projection.lower E p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
  have hbound : affineDegree I ≤ 210*p.totalDegree := by
    apply (joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
    exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
      (by positivity) (by norm_num)
  obtain ⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩ :=
    window (affineDegree_pos hi.ne_top) ha hbound hz hx
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz) n
  have hlarge : (n:ℚ)*affineDegree P+1 <
      (affineHilbertFunction (Ideal.span {p}) n:ℚ) := by
    rcases hspace with h₀|⟨hd₀,h₀⟩
    · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
    exact h₀.trans_le (section_deep hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hlarge
  norm_num [Nat.factorial] at hlarge
  rw [←hp'] at hlarge
  have hrank := ((Nat.cast_le.mpr (Projection.base_bound P n) :
      (affineHilbertFunction (Projection.base P) n:ℚ) ≤ affineHilbertFunction P n).trans
      hsmall).trans_lt hlarge
  have hsub : Projection.base I ≤ Projection.base P := fun _ hg => hip hg
  obtain ⟨g,hg,hg',hdg⟩ := shrink_section hsub (Nat.cast_lt.mp hrank)
  let L := Projection.lower E g
  have hdg' : L.totalDegree ≤ n := (totalDegree_rename_le _ _).trans hdg
  have hcost : Tariff B s v L k := by
    have hk : 2*n ≤ k*s := hn.trans (Nat.mul_le_mul_left k hs)
    have hk' : 2*n ≤ k*v := hn.trans (Nat.mul_le_mul_left k hv)
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total (by omega)
    rw [h.speeds.second]
    have hcap : WeightCap (fun i : Fin 3 => i.val) (g.totalDegree*2) g :=
      weight_ordinary (k:=2) (fun i : Fin 3 => show i.val ≤ 2 by omega) g
    apply (hcap.mono (show g.totalDegree*2 ≤ k*v by omega)).substitute (Projection.lower E).toRingHom
    · intro x
      change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
      rw [rename_C];exact WeightCap.const _
    intro i
    change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
    rw [rename_X];exact WeightCap.var _
  have hc' : Still D P j₁ L := h.still hcost (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
  apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L ∉ I from hg') hc' (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
    (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end
end UnitSurfaceWindow

section UnitSurfaceOrbit
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G A Z₀ : MvPolynomial Coord E} {i a : Coord}
  {d : Derivation ℤ E E} {n k : ℕ}

theorem orbit_lower (hP : P.IsPrime) (hsep : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (h : active F 2) (hm : F ∈ P) : dr d 1 (after 3) F ∈ P := by
  have he : (scalarMotion d R).differential d F =
      pderiv 3 R * (Implicit.delta d (after 3) R 3 F) := by
    unfold scalarMotion Motion.differential Implicit.delta
    rw [dr_apply,dr_apply]
    simp only [Implicit.motion,mul_add,mul_sum,mul_assoc]
  have hu := ht F hm
  rw [he,Implicit.delta_formula,h.silent (by decide : (2:Coord) < 3),mul_zero,sub_zero] at hu
  exact (hP.mem_or_mem ((hP.mem_or_mem hu).resolve_left hsep)).resolve_left hsep

theorem advance {w : ℕ} (hP : P.IsPrime) (hsep : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (h : Law F i n w) (hm : F ∈ P) (hi : pderiv i F ∉ P) (hle : i ≤ 2) :
    ∃ g u, g ∈ P ∧ Law g 2 n u ∧ u-2 ≤ w-i.val ∧ pderiv 2 g ∉ P := by
  generalize he : 2-i.val = k
  induction k using Nat.strong_induction_on generalizing i F w with
  | ind k ih =>
    by_cases hi' : i = 2
    · subst i;exact ⟨F,w,hm,h,by omega,hi⟩
    let a : Coord := ⟨i.val+1,by omega⟩
    have ha : i.val+1 = a.val := rfl
    have hh := orbit_lower hP hsep ht (h.upper.weaken hle) hm
    have heq : dr d 1 (after 3) F = dr d 1 (after a) F := by
      rw [dr_apply,dr_apply]
      congr 1
      refine sum_congr rfl fun m _ => ?_
      by_cases hm' : m ≤ i
      · simp only [after,dif_pos (show m < 3 by omega),dif_pos (show m < a by omega)]
      rw [h.upper.silent (by omega : i < m),mul_zero,mul_zero]
    rw [heq] at hh
    obtain ⟨g,u,hg,hl,he',hg'⟩ := ih (2-a.val) (by omega)
      (h.next (d:=d) (follows ha)) hh (by rwa [prolong_pd d h.upper ha]) (by omega) rfl
    exact ⟨g,u,hg,hl,by omega,hg'⟩

theorem parameter [CharP E 2130706433] (hp : P.IsPrime) (hs : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (hm : F ∈ P) (hne : F ≠ 0) (hv : F.degreeOf 3 = 0)
    (hd : F.totalDegree < 2130706433) :
    ∃ g ∈ P, active g 2 ∧ pderiv 2 g ∉ P ∧ (pderiv 2 g).totalDegree ≤ F.totalDegree ∧
      weightedTotalDegree Fin.val (pderiv 2 g) ≤ weightedTotalDegree Fin.val F := by
  have hn := has_variable hp.ne_top hm hne
  let i := F.vars.max' hn
  have hi : i ∈ F.vars := max'_mem _ _
  have hl : i ≤ 2 := by
    by_contra h
    exact mem_vars_iff_degreeOf_ne_zero.mp hi (by rw [show i = 3 by omega,hv])
  have hq : Law F i F.totalDegree (weightedTotalDegree Fin.val F) :=
    ⟨le_rfl,Finset.sup_le_iff.mp le_rfl,fun _ h => le_max' _ _ h⟩
  obtain ⟨f,k,b,hf,hk,hw,hfp,hk'⟩ := hq.descend hi hd hp.ne_top hm
  obtain ⟨g,u,hg,hu,hl',hs'⟩ := advance hp hs ht hf hfp hk' (hk.trans hl)
  refine ⟨g,hg,hu.upper,hs',(ordinary_partial ..).trans ((Nat.sub_le _ _).trans hu.ordinary),?_⟩
  exact (Finset.sup_le_iff.mpr (hu.index.pd 2)).trans (hl'.trans (hw.trans (Nat.sub_le _ _)))

theorem clear_top (ha : active A 2) (hz : active Z₀ 2) (G : MvPolynomial Coord E) :
    ∃ n q, active q 2 ∧ ∀ P : Ideal (MvPolynomial Coord E),
      Z₀ + MvPolynomial.X 3 * A ∈ P → Ideal.Quotient.mk P q =
        Ideal.Quotient.mk P (G * A^n) := by
  induction G using MvPolynomial.induction_on with
  | C x => exact ⟨0,C x,by simp [active],fun _ _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨i,a,ha',he⟩ := hf
    obtain ⟨j,b,hb',he'⟩ := hg
    refine ⟨i+j,a*A^j + b*A^i,?_,fun P h => ?_⟩
    · have hh := kept_iff.mpr ha
      exact kept_iff.mp (by simpa using
        ((kept_iff.mpr ha').mul (hh.pow j)).add ((kept_iff.mpr hb').mul (hh.pow i)))
    rw [map_add,map_mul,map_mul _ b,he P h,he' P h]
    simp only [map_add,map_mul,map_pow,pow_add];ring
  | mul_X f i hf =>
    obtain ⟨n,q,hq,he⟩ := hf
    by_cases hi : i = 3
    · subst i
      refine ⟨n+1,q*(-Z₀),kept_iff.mp ((kept_iff.mpr hq).mul (kept_iff.mpr hz).neg),fun P h => ?_⟩
      have hh := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [map_add,map_mul,add_comm,←eq_neg_iff_add_eq_zero] at hh
      rw [map_mul,he P h,map_neg,←hh]
      simp only [pow_succ,map_mul];ring
    have hu : active (MvPolynomial.X i : MvPolynomial Coord E) 2 := by
      intro j hj
      simp only [vars_X,mem_singleton] at hj
      omega
    refine ⟨n,q*MvPolynomial.X i,kept_iff.mp ((kept_iff.mpr hq).mul (kept_iff.mpr hu)),fun P h => ?_⟩
    rw [map_mul,he P h,←map_mul,mul_right_comm]

theorem transfer (hp : P.IsPrime) (hj : J.IsPrime)
    (hs : pderiv 3 R ∉ P) (hs' : pderiv 3 R ∉ J)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (ht' : Tangent ((scalarMotion d R).differential d) J)
    (he : Projection.base P = Projection.base J) (hf : F ∈ P)
    (hu : active F 2) (hv : pderiv 2 F ∉ P) : J ≤ P := by
  have iff₀ (G : MvPolynomial Coord E) (hg : active G 2) : G ∈ P ↔ G ∈ J := by
    conv_lhs => rw [←Projection.back hg]
    change Projection.sectionAt 0 G ∈ Projection.base P ↔ _
    rw [he]
    change Projection.lower E (Projection.sectionAt 0 G) ∈ J ↔ _
    rw [Projection.back hg]
  have h := orbit_lower hp hs ht hu hf
  have h' := orbit_lower hj hs' ht' hu ((iff₀ F hu).mp hf)
  rw [prolong d F (by rfl : (2:Coord).val+1=(3:Coord).val)] at h h'
  intro g hg
  obtain ⟨n,q,hq,he⟩ := clear_top (active_pd (j:=2) hu) (active.shifted (d:=d) hu) g
  have hjq : q ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp ((he J h').trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hg)))
  have hpq := (iff₀ q hq).mpr hjq
  have hh := Ideal.Quotient.eq_zero_iff_mem.mp ((he P h).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr hpq))
  exact (hp.mem_or_mem hh).resolve_right fun e => hv (hp.mem_of_pow_mem _ e)
end Aster71.Trace
end
end UnitSurfaceOrbit

section UnitSurfaceCancel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open Polynomial
open scoped Classical
variable {E R : Type} [Field E] [CommRing R] [Nontrivial R] [Algebra E R] {S : Subalgebra E R}
  {P : Ideal R} {x : R} {A B : Derivation ℤ R R}

private theorem drop_term {L : Type} [CommRing L] [Nontrivial L] {p q : Polynomial L} {n : ℕ}
    (hn : 0 < n) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hc : p.coeff n = q.coeff n) : (p-q).natDegree < n := by
  suffices hh : (p-q).natDegree ≤ n-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub,sub_eq_zero]
  rcases eq_or_ne n i with rfl|h
  · exact hc
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega)]

private theorem pseudo_drop {L : Type} [CommRing L] [Nontrivial L] {p q : Polynomial L}
    (h : p.natDegree ≤ q.natDegree) (hn : 0 < q.natDegree) :
    (C p.leadingCoeff*q - C q.leadingCoeff*(p*Polynomial.X^(q.natDegree-p.natDegree))).natDegree <
      q.natDegree := by
  apply drop_term hn (natDegree_C_mul_le _ _)
    ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
  · rw [coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by omega),
      Nat.sub_sub_self h,coeff_natDegree,coeff_natDegree,mul_comm]
  rw [natDegree_X_pow];omega

private theorem erase_drop {L : Type} [CommRing L] [Nontrivial L] {p : Polynomial L}
    (hn : 0 < p.natDegree) : (p-C p.leadingCoeff*Polynomial.X^p.natDegree).natDegree < p.natDegree := by
  apply drop_term hn le_rfl ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le)
  rw [coeff_C_mul,coeff_X_pow_self,mul_one,coeff_natDegree]

theorem two_derivations (hp : P.IsPrime)
    (ha : ∀ y ∈ S, y ∈ P → A y ∈ P) (hb : ∀ y ∈ S, y ∈ P → B y ∈ P)
    (p q : Polynomial S) (hf : aeval x p ∈ P) (hg : aeval x q ∈ P) :
    A (aeval x p)*B (aeval x q) - A (aeval x q)*B (aeval x p) ∈ P := by
  let e : Polynomial S →ₐ[S] R := aeval x
  let φ := Ideal.Quotient.mk P
  have he (p : Polynomial S) : e (C p.leadingCoeff) ∈ S := by
    rw [show e = aeval x from rfl,aeval_C];exact p.leadingCoeff.property
  let good (p q : Polynomial S) := φ (A (e p))*φ (B (e q)) = φ (A (e q))*φ (B (e p))
  have hprod (D : Derivation ℤ R R) (v w : R) (hw : w ∈ P) :
      φ (D (v*w)) = φ v*φ (D w) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      show φ w = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hw,zero_mul,add_zero]
  have aux (n : ℕ) (u v : Polynomial S) (hu : e u ∈ P) (hv : e v ∈ P)
      (hn : u.natDegree+v.natDegree ≤ n) : good u v := by
    induction n using Nat.strong_induction_on generalizing u v with
    | ind n ih =>
      have step (f g : Polynomial S) (hf : e f ∈ P) (hg : e g ∈ P)
          (hl : f.natDegree+g.natDegree ≤ n) (hle : f.natDegree ≤ g.natDegree) :
          good f g := by
        by_cases hf₀ : f.natDegree = 0
        · have hfs : e f ∈ S := by
            rw [eq_C_of_natDegree_eq_zero hf₀,show e = aeval x from rfl,aeval_C]
            exact (f.coeff 0).property
          unfold good
          rw [show φ (A (e f)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (ha _ hfs hf),
              show φ (B (e f)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hb _ hfs hf),
              zero_mul,mul_zero]
        let c := C f.leadingCoeff
        by_cases hlead : e c ∈ P
        · let f' := f-c*Polynomial.X^f.natDegree
          have hdeg : f'.natDegree < f.natDegree := erase_drop (by omega)
          have hf' : e f' ∈ P := by
            unfold f'
            rw [map_sub,map_mul]
            exact Ideal.sub_mem _ hf (Ideal.mul_mem_right _ _ hlead)
          have hh := ih (f'.natDegree+g.natDegree) (by omega) f' g hf' hg le_rfl
          have heq (D : Derivation ℤ R R) (hD : D (e c) ∈ P) :
              φ (D (e f')) = φ (D (e f)) := by
            unfold f'
            rw [map_sub,map_mul,map_sub,map_sub,mul_comm (e c),hprod _ _ _ hlead,
              show φ (D (e c)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hD,mul_zero,sub_zero]
          unfold good at hh ⊢
          rwa [heq A (ha _ (he f) hlead),heq B (hb _ (he f) hlead)] at hh
        let b := C g.leadingCoeff * Polynomial.X^(g.natDegree-f.natDegree)
        let g' := c*g-b*f
        have hdeg : g'.natDegree < g.natDegree := by
          unfold g' b c
          rw [mul_assoc,mul_comm (Polynomial.X^_) f]
          exact pseudo_drop hle (by omega)
        have hg' : e g' ∈ P := by
          unfold g'
          rw [map_sub,map_mul,map_mul]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hg) (Ideal.mul_mem_left _ _ hf)
        have hh := ih (f.natDegree+g'.natDegree) (by omega) f g' hf hg' le_rfl
        have heq (D : Derivation ℤ R R) :
            φ (D (e g')) = φ (e c)*φ (D (e g)) - φ (e b)*φ (D (e f)) := by
          unfold g'
          rw [map_sub,map_mul,map_mul,map_sub,map_sub,hprod _ _ _ hg,hprod _ _ _ hf]
        unfold good at hh ⊢
        rw [heq A,heq B] at hh
        have hn : φ (e c) ≠ 0 := fun h => hlead (Ideal.Quotient.eq_zero_iff_mem.mp h)
        haveI := hp
        apply mul_left_cancel₀ hn
        linear_combination hh
      rcases le_total u.natDegree v.natDegree with h|h
      · exact step u v hu hv hn h
      exact (step v u hv hu (by omega) h).symm
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,map_mul,map_mul,sub_eq_zero]
  exact aux _ p q hf hg le_rfl

end Aster71.Trace
end
end UnitSurfaceCancel

section UnitSurfaceSmall
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem present (h : G ∈ supported E (insert i w)) :
    ∃ p : Polynomial (supported E w), Polynomial.aeval (MvPolynomial.X i) p = G := by
  rw [supported_eq_adjoin_X,Set.image_insert_eq] at h
  induction h using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl|hy
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
    have hy' : y ∈ supported E w := Algebra.subset_adjoin hy
    exact ⟨Polynomial.C ⟨y,hy'⟩,Polynomial.aeval_C ..⟩
  | algebraMap a =>
    exact ⟨Polynomial.C ⟨_,(supported E w).algebraMap_mem a⟩,Polynomial.aeval_C ..⟩
  | add x y _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p+q,map_add ..⟩
  | mul x y _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p*q,map_mul ..⟩

theorem insert_variable (hp : P.IsPrime)
    (hw : ∀ g ∈ supported E w, g ∈ P → D g ∈ P)
    (hi : i ∉ w) (hf : F ∈ supported E (insert i w))
    (hfp : F ∈ P) (hfa : pderiv i F ∉ P) (hfd : D F ∈ P) :
    ∀ g ∈ supported E (insert i w), g ∈ P → D g ∈ P := by
  intro g hg hgp
  let A := Derivation.restrictScalars ℤ (pderiv i : Derivation E (MvPolynomial Coord E) _)
  have ha : ∀ y ∈ supported E w, y ∈ P → A y ∈ P := by
    intro y hy _
    change pderiv i y ∈ P
    rw [pderiv_eq_zero_of_notMem_vars (fun h => hi (mem_supported.mp hy h))]
    exact Ideal.zero_mem _
  obtain ⟨p,rfl⟩ := present hf
  obtain ⟨q,rfl⟩ := present hg
  have hu := two_derivations hp ha hw p q hfp hgp
  have hh := Ideal.add_mem _ hu (Ideal.mul_mem_left _ (A (Polynomial.aeval (MvPolynomial.X i) q)) hfd)
  rw [sub_add_cancel] at hh
  exact (hp.mem_or_mem hh).resolve_left hfa

theorem base_vanish (hp : P.IsPrime) {x y : Coord → E} (hx : x ∈ zeroLocus E P)
    (hy : y ∈ zeroLocus E P) (hne : x 0 ≠ y 0)
    (h : G ∈ supported E {0}) (hg : G ∈ P) : G = 0 := by
  have h₀ : MvPolynomial.X 0 - MvPolynomial.C (x 0) ∉ P := by
    intro hm
    have hh := hy _ hm
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at hh
    exact hne hh.symm
  have he : ∀ i ∈ G.vars, i = 0 := fun _ hi => mem_supported.mp h hi
  rw [←diagonal_only he] at hg ⊢
  generalize diagonal G = p at hg ⊢
  induction p using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h p ih =>
    by_cases hzero : p = 0
    · rw [hzero,map_zero]
    have hval := hx _ hg
    have hc : (aeval x).comp (Polynomial.aeval (R:=E) (MvPolynomial.X (σ:=Coord) (R:=E) 0)) =
        Polynomial.aeval (x 0) := by ext; simp
    have he' : Polynomial.eval (x 0) p = 0 := by
      rw [←Polynomial.coe_aeval_eq_eval,←hc];exact hval
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr he'
    have hne' : q ≠ 0 := fun h => hzero (by rw [hq,h,mul_zero])
    have hd : q.natDegree < p.natDegree := by
      rw [hq,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hne',Polynomial.natDegree_X_sub_C];omega
    rw [hq,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C] at hg ⊢
    rw [ih q hd ((hp.mem_or_mem hg).resolve_left h₀),mul_zero]
end Aster71.Trace
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem on_pair (hp : P.IsPrime) (hd : dim P = 1) {x : Coord → E} (hx : x ∈ zeroLocus E P)
    (hz : affineDegree P ≤ 40000) (hi : i ≠ 0) :
    ∃ G ∈ P, G ∈ supported E {i,0} ∧ G ≠ 0 ∧ G.totalDegree ≤ 80000 := by
  let a : Fin 2 → Coord := ![i,0]
  have hinj : Function.Injective a := by
    intro u v he
    fin_cases u <;> fin_cases v
    · rfl
    · exact (hi he).elim
    · exact (hi he.symm).elim
    · rfl
  let L := rename (R:=E) a
  let f := Ideal.quotientMapₐ P L (bot_le : (⊥ : Ideal (MvPolynomial (Fin 2) E)) ≤ P.comap L)
  let V := quotientDegreeLE (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000
  let g := f.toLinearMap.domRestrict V
  have hr : LinearMap.range g ≤ quotientDegreeLE P 80000 := by
    rintro _ ⟨⟨q,hq⟩,rfl⟩
    obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hq
    exact mk_mem_quotientDegreeLE ((totalDegree_rename_le a p).trans hp')
  have hn : ¬ Function.Injective g := by
    intro h'
    have hb : affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000 ≤
        affineHilbertFunction P 80000 :=
      LinearMap.finrank_le_finrank_of_injective
        (f:=g.codRestrict (quotientDegreeLE P 80000) (fun v => hr ⟨v,rfl⟩))
        (fun _ _ hh => h' (congrArg Subtype.val hh))
    have he := curve_section_bound hp hd hx 80000
    rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from hd] at hz
    rw [affineHilbertFunction_bot,Nat.card_fin,Nat.choose_two_right] at hb
    have ht : (3200120001:ℚ) ≤ affineHilbertFunction P 80000 := by exact_mod_cast hb
    norm_num [Nat.factorial] at hz he
    linarith only [ht,he,hz]
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨q,hq⟩,he,hn⟩ := hn
  obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hq
  refine ⟨L p,Ideal.Quotient.eq_zero_iff_mem.mp he,mem_supported.mpr ?_,?_,
    (totalDegree_rename_le a p).trans hp'⟩
  · intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp (vars_rename a p hz)
    fin_cases k <;> simp [a]
  · intro hh
    have h₀ := (map_eq_zero_iff _ (rename_injective a hinj)).mp hh
    exact hn (Subtype.ext (show Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin 2) E)) p = 0 by rw [h₀,map_zero]))

theorem pair_rel [CharP E 2130706433] (hp : P.IsPrime)
    {x y : Coord → E} (hx : x ∈ zeroLocus E P) (hy : y ∈ zeroLocus E P)
    (hne : x 0 ≠ y 0) (h : G ∈ supported E {i,0}) (hg : G ∈ P)
    (h₀ : G ≠ 0) (hd : G.totalDegree ≤ 80000) :
    ∃ F ∈ P, F ∈ supported E {i,0} ∧ F.totalDegree ≤ 80000 ∧ pderiv i F ∉ P := by
  induction G using WellFounded.induction (measure totalDegree).wf with
  | h G ih =>
    by_cases hv : i ∈ G.vars
    · by_cases hl : pderiv i G ∈ P
      · have hne' := active_partial (show G.totalDegree < 2130706433 by omega) hv
        have hl' : pderiv i G ∈ supported E {i,0} :=
          mem_supported.mpr (fun _ hu => mem_supported.mp h (partial_vars hu))
        have ht : 0 < G.totalDegree := (Nat.pos_of_ne_zero
          (mem_vars_iff_degreeOf_ne_zero.mp hv)).trans_le (degreeOf_le_totalDegree ..)
        have he := ordinary_partial G i
        exact ih _ (show (pderiv i G).totalDegree < G.totalDegree by omega)
          hl' hl hne' (by omega)
      exact ⟨G,hg,h,hd,hl⟩
    apply (h₀ (base_vanish hp hx hy hne (mem_supported.mpr ?_) hg)).elim
    intro k hk
    rcases mem_supported.mp h hk with rfl|hh
    · exact (hv hk).elim
    exact hh

theorem tangent_small [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 96 ≤ s) (hv : 96 ≤ v) (hf : 78750 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=2500) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Aster71.Trace
end
end UnitSurfaceSmall

section UnitSlateord7_8
-- SweepWindow
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {R H : MvPolynomial Coord E} {s v l r : ℕ}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem sweep_joint_degree (hd : dim I = 2) (hr : Prime R)
    (hm : R ∈ I) (hf : H ∉ Ideal.span {R}) (hg : H ∈ I) :
    affineDegree I ≤ (R.totalDegree:ℚ)*H.totalDegree := by
  have hi := Ideal.isPrime_span_singleton_of_prime hr
  have hi' : dim (Ideal.span {R}) = 3 := by
    have he := natDegree_affineHilbertPolynomial_span_singleton_add_one hr.ne_zero hi.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at he
    exact Nat.succ.inj he
  have h₁ : dim (Ideal.span {R} ⊔ Ideal.span {H}) ≤ 2 :=
    (cut_drop hi hf).trans_eq (by rw [hi'])
  have h₂ : Ideal.span {R} ⊔ Ideal.span {H} ≤ I :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
      ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  have h₃ := (coeff_mono (B:=ordinary E Coord) h₂ h₁).trans
    (coeff_principal hi hi' hf (show (ordinary E Coord).lifts H H.totalDegree from ⟨H,le_rfl,rfl⟩))
  rw [←affineDegree_span_singleton hr.ne_zero,ordinary_coeff hi',ordinary_coeff hd]
  norm_num [Nat.factorial] at h₃ ⊢
  linarith only [h₃]

theorem section_tight {R : MvPolynomial (Fin 3) E} {n c : ℕ} (hr : R ≠ 0) (hc : (c:ℚ) ≤ R.totalDegree) (hc' : c ≤ n/100) :
    99*c*(n:ℚ)^2/200 ≤ (affineHilbertFunction (Ideal.span {R}) n:ℚ) := by
  have h₁ : (100:ℚ)*c ≤ n := by exact_mod_cast (show 100*c ≤ n by omega)
  have h₀ := Nat.cast_nonneg (α:=ℚ) c
  by_cases hh : n < R.totalDegree
  · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
    rw [choose3]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ), Nat.cast_nonneg (α:=ℚ) n, pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
  rw [affineHilbertFunction_span_singleton hr (by omega : R.totalDegree ≤ n),
    Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega : R.totalDegree ≤ n)]
  have h₂ : (R.totalDegree:ℚ) ≤ n := by exact_mod_cast le_of_not_gt hh
  have he : ((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
      ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3) := by
    gcongr <;> first | apply mul_nonneg <;> linarith | linarith
  have ha : 0 ≤ (n:ℚ)-100*c := by linarith
  have hn := Nat.cast_nonneg (α:=ℚ) n
  linarith only [he, mul_nonneg (mul_nonneg h₀ hn) ha, mul_nonneg h₀ ha,
    sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]

def SpanFits (v r : ℕ) (a b : ℚ) : Prop :=
    (181 ≤ v ∧ 77250 ≤ r ∧ b ≤ 13180*a) ∨
    (175 ≤ v ∧ 77330 ≤ r ∧ b ≤ 12780*a) ∨
    (165 ≤ v ∧ 77540 ≤ r ∧ b ≤ 11720*a) ∨
    (97 ≤ v ∧ 79570 ≤ r ∧ b ≤ 6870*a) ∨
    (55 ≤ v ∧ 77750 ≤ r ∧ b ≤ 3940*a) ∨
    (25 ≤ v ∧ 90320 ≤ r ∧ b ≤ 2100*a)

theorem sweep_window {a b : ℚ} {m : ℕ}
    (ha : 0 < a) (ha' : a ≤ 1982000) (hm : a ≤ 247*m)
    (hb : 40000 ≤ b) (hx : SpanFits v r a b) :
    ∃ n c k j : ℕ, 2*n ≤ k*v ∧ k+j ≤ r ∧ j ≤ 37000 ∧ c ≤ m ∧ c ≤ n/4 ∧
      (n:ℚ)*a < j*b ∧ ((n:ℚ)*b+1 < c*(n:ℚ)^2/3 ∨
        c ≤ n/100 ∧ (n:ℚ)*b+1 < 99*c*(n:ℚ)^2/200) := by
  have hmin : 77250 ≤ r := by rcases hx with h|h|h|h|h|h <;> omega
  by_cases hhi : 800*a ≤ b
  · rcases hx with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
    · by_cases hmid : 9700*a ≤ b
      · refine ⟨6908000,min m 69080,76340,720,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 69080 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
      refine ⟨5100000,min m 51000,58500,6400,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 51000 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
    · by_cases hmid : 9700*a ≤ b
      · refine ⟨6690000,min m 66900,76470,700,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 66900 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
      refine ⟨5100000,min m 51000,58500,6400,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 51000 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
    · by_cases hmid : 2300*a ≤ b
      · refine ⟨6140000,min m 61400,74500,2700,by omega,by omega,by decide,
          min_le_left _ _,by omega,?_,?_⟩
        · push_cast;linarith
        right
        refine ⟨by omega,?_⟩
        rcases le_total m 61400 with h|h
        · rw [min_eq_left h];push_cast;linarith
        rw [min_eq_right h];push_cast;linarith
      refine ⟨1440000,min m 14400,17500,1801,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 14400 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
    · refine ⟨3600000,min m 36000,74230,4501,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 36000 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
    · refine ⟨2065000,min m 20650,75100,2585,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 20650 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
    · refine ⟨1100000,min m 11000,88000,1380,by omega,by omega,by decide,
        min_le_left _ _,by omega,?_,?_⟩
      · push_cast;linarith
      right
      refine ⟨by omega,?_⟩
      rcases le_total m 11000 with h|h
      · rw [min_eq_left h];push_cast;linarith
      rw [min_eq_right h];push_cast;linarith
  let t := min 160000 ⌊9000*b/a⌋₊
  have ht : t ≤ 160000 := min_le_left _ _
  have hta : (t:ℚ)*a ≤ 9000*b :=
    (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by have : 0 < b := (by linarith); positivity)))
  have hlo : 181 ≤ (t:ℚ) := by
    have hh : (181:ℚ) ≤ 9000*b/a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast (le_min (by decide : 181 ≤ 160000) (Nat.le_floor hh))
  have hm' : 3*b+3 < 4*(t:ℚ)*m ∧ 3*b+3 < 4*(t:ℚ)*t := by
    have hx := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
    rcases le_total 160000 ⌊9000*b/a⌋₊ with hh|hh
    · have he : (t:ℚ) = 160000 := by rw [show t = 160000 from min_eq_left hh];norm_num
      rw [he] at hx ⊢
      constructor <;> linarith
    have hh' := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (9000*b/a))
    rw [show ⌊9000*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
    have hta' := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
    have ht' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
    constructor <;> linarith
  refine ⟨4*t,min m t,r-37000,37000,?_,by omega,by decide,min_le_left _ _,by omega,?_,?_⟩
  · rcases hx with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩
    · exact le_trans (by omega : 2*(4*t) ≤ 39990*181) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 40060*175) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 40360*165) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 42400*97) (Nat.mul_le_mul (by omega) h₁)
    · exact le_trans (by omega : 2*(4*t) ≤ 40750*55) (Nat.mul_le_mul (by omega) h₁)
    exact le_trans (by omega : 2*(4*t) ≤ 52800*25) (Nat.mul_le_mul (by omega) h₁)
  · push_cast; linarith
  left
  have hc : 3*b+3 < 4*(t:ℚ)*(min m t:ℕ) := by
    rcases le_total m t with h|h
    · rw [min_eq_left h];exact hm'.1
    rw [min_eq_right h];exact hm'.2
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hlo,mul_lt_mul_of_pos_left hc (show (0:ℚ)<t by linarith)]

theorem tangent_wide [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I) (hr : Prime R) (hm : R ∈ I)
    (hr' : pderiv 3 R ≠ 0) (h₀ : R.totalDegree ≤ 247)
    (hh : H ∈ I) (hh' : pderiv 3 H ∉ I)
    (ha : affineDegree I ≤ 1982000)
    (hz : 40000 ≤ affineDegree P) (hx : SpanFits v r (affineDegree I) (affineDegree P))
    (hs : v ≤ s) : Tangent D P := by
  have he := Projection.base_dim hi hd hh hh'
  have hb : (Projection.base I).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨p,hp,hp'⟩ := Projection.prime_surface hb he
  have hp₀ : Projection.lower E p ∈ I := by
    change p ∈ Projection.base I
    rw [hp'];exact Ideal.mem_span_singleton_self _
  have hp₁ : Projection.lower E p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
  have hbound : affineDegree I ≤ 247*p.totalDegree := by
    apply (sweep_joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
    exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
      (by positivity) (by norm_num)
  obtain ⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩ :=
    sweep_window (affineDegree_pos hi.ne_top) ha hbound hz hx
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz) n
  have hlarge : (n:ℚ)*affineDegree P+1 <
      (affineHilbertFunction (Ideal.span {p}) n:ℚ) := by
    rcases hspace with h₀|⟨hd₀,h₀⟩
    · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
    exact h₀.trans_le (section_tight hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hlarge
  norm_num [Nat.factorial] at hlarge
  rw [←hp'] at hlarge
  have hrank := ((Nat.cast_le.mpr (Projection.base_bound P n) :
      (affineHilbertFunction (Projection.base P) n:ℚ) ≤ affineHilbertFunction P n).trans
      hsmall).trans_lt hlarge
  have hsub : Projection.base I ≤ Projection.base P := fun _ hg => hip hg
  obtain ⟨g,hg,hg',hdg⟩ := shrink_section hsub (Nat.cast_lt.mp hrank)
  let L := Projection.lower E g
  have hdg' : L.totalDegree ≤ n := (totalDegree_rename_le _ _).trans hdg
  have hcost : Tariff B s v L k := by
    have hk : 2*n ≤ k*s := hn.trans (Nat.mul_le_mul_left k hs)
    have hk' : 2*n ≤ k*v := hn
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total (by omega)
    rw [h.speeds.second]
    have hcap : WeightCap (fun i : Fin 3 => i.val) (g.totalDegree*2) g :=
      weight_ordinary (k:=2) (fun i : Fin 3 => show i.val ≤ 2 by omega) g
    apply (hcap.mono (show g.totalDegree*2 ≤ k*v by omega)).substitute (Projection.lower E).toRingHom
    · intro x
      change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
      rw [rename_C];exact WeightCap.const _
    intro i
    change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
    rw [rename_X];exact WeightCap.var _
  have hc' : Still D P j₁ L := h.still hcost (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
  apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L ∉ I from hg') hc' (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
    (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end
end UnitSlateord7_8

section UnitSlateord7_7
-- SweepSmall
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem tangent_lower [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 25 ≤ s) (hv : 25 ≤ v) (hf : 77250 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=9600) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Aster71.Trace
end
end UnitSlateord7_7

section UnitSurfaceGuard
section SurfaceGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}

structure Stable (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) (limit : ℕ := 50000) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) limit
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₁ : (scalarMotion d Q).Small B.S s
  speed₂ : (scalarMotion d Q).Small B.T v
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

theorem Stable.reconstruct {limit : ℕ} (h : Stable P T basis ι u d j n r B l s v Q limit)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ 49584) (hn₀ : 49000 ≤ limit) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.heavy.prime
  have hD : φ (scalarMotion d Q).D ≠ 0 := by
    have h₀ : φ (pderiv 3 Q) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₀ : 1 ≤ ((r.c+1:ℚ)/l)*((limit:ℚ)/l) := by
    rw [div_mul_div_comm,le_div_iff₀ (by positivity),one_mul]
    have hc := hr.bounds.2.2.2.1
    exact_mod_cast (Nat.mul_le_mul ht ht).trans ((by decide : 49584*49584 ≤ 95000*49000).trans
      (Nat.mul_le_mul (by omega) hn₀))
  have hm := h.heavy.moving h₀ h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Aster71
end
end SurfaceGuardProof

section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem scale_short (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 49000 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    30000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (49000:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (270000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*49000*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 270000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem Stable.closed {limit : ℕ} (h : Stable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R limit)
    (ht : 49000 ≤ limit)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) hl ht
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*v₀*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) hv h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=30000000*v₀*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)*L by positivity])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply scale_short _ _ _ q _ _ _ hc ht hl' hq hv hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Aster71
end

end
end UnitSurfaceGuard

section UnitPlaneRank
set_option linter.unusedSectionVars false

/- AsterScalarRank71 -/
section
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable [Algebra k F] [Infinite E]

theorem Reconstruction.plane_rank
    (g : Reconstruction φ b ι (ν Polynomial.X) (planeMotion d R) d n r.x)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : (planeMotion d R).Small W s) (hw : ∀ j,j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hz : φ (MvPolynomial.X 3) = 0)
    (hR : R ∈ RingHom.ker φ) (hR' : ShortEq k R)
    (hcut : ChartBound k (RingHom.ker φ)
      ((planeMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((51000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  let H := FractionRing (Polynomial F)
  letI := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ,hδ⟩ := natural_exists F H
  let θ := planePoint E H g.num g.den
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,hd.constant]
  have ho := g.plane_old hd hc hι hf hp hr.bounds.2.2.1 hz
  have hker := ho.specialize h
  have hgen : ∀ S ∈ RingHom.ker φ,ShortEq k S → S ∈ RingHom.ker θ.toRingHom :=
    fun _ => ho.extend h hchar
  have hsep : φ (MvPolynomial.pderiv 2 R) ≠ 0 := by
    have h0 : φ (MvPolynomial.pderiv 2 R * MvPolynomial.pderiv 2 R) ≠ 0 := g.orbit.denom
    rw [map_mul] at h0
    exact left_ne_zero_of_mul h0
  have hor := ho.orbit h hd hδ (hgen _ hR hR') hsep
  have hθ : θ (MvPolynomial.X (planeMotion d R).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    change planePoint E H _ _ (MvPolynomial.X 0) = _
    rw [planePoint_var,ite_eq_right (by decide : (0:Fin 4) ≠ 3)]
    change newJet H g.num g.den 0 = _
    rw [newJet,rawJet,pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))

end Aster71
end
end
end UnitPlaneRank

section UnitPlaneGuard
set_option linter.unusedSectionVars false

section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}

structure PlaneStable (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) (p₀ : ℕ) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) p₀
  jets : JetData f ι u d j S 2 n
  top : MvPolynomial.X 3 ∈ P
  law : Q ∈ P
  sep : pderiv 2 Q ∉ P
  regular : ∀ z ∈ S, (planeMotion d Q).Regular d (j z)
  speed₁ : (planeMotion d Q).Small B.S s
  speed₂ : (planeMotion d Q).Small B.T v
  tangent : Tangent ((planeMotion d Q).differential d) P
  singular : (planeMotion d Q).check d basis ι u n r.x ∈ P

variable {p₀ : ℕ}
theorem PlaneStable.reconstruct (h : PlaneStable P T basis ι u d j n r B l s v Q p₀)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ p₀) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (planeMotion d Q) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.heavy.prime
  have hD : φ (planeMotion d Q).D ≠ 0 := by
    have h₀ : φ (pderiv 2 Q) ≠ 0 := h.sep
    simpa only [planeMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [plane_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (p₀:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Aster71
end
end

section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {p₀ : ℕ}
theorem PlaneStable.closed (h : PlaneStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R p₀)
    (ht : 49584 ≤ p₀) (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((planeMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (planeMotion d R) g.deriv (j₀ z) := by
    intro z hz A hA _ he
    apply point_le
    intro i
    by_cases hi : i = 3
    · subst i
      have hx : j₀ z 3 = 0 := by
        simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3) = (0:E) from
          h.heavy.sites z hz _ h.top)
      rw [offset,hx,map_zero,sub_zero]
      exact hA h.top
    exact he i (g.orbit.plane_lower i (by omega))
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*v₀*L) := by
    refine g.plane_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) hv h.top h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.top
    simp
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=30000000*v₀*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)*L by positivity])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Aster71
end

end
end UnitPlaneGuard

section UnitSurfacePrices
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Trace

theorem costs {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117445) (hm : r.surface ≤ 75084)
    (hprod : 79000*r.surface + (r.c+1)*1380 ≤ 6067000000) :
    ((r.c+1:ℚ)/l)*(50000/l) ≤ 6087100000/(l:ℚ)^2 ∧
    (79200/(l:ℚ))*(r.surface/l) + ((r.c+1:ℚ)/l)*(1380/l) ≤ 6087100000/(l:ℚ)^2 ∧
    6087100000/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(1/l) ≤ 6087300000/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117445 := by exact_mod_cast hc
  have hv : (r.surface:ℚ) ≤ 75084 := by exact_mod_cast hm
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  · linarith only [hh]
  · exact_mod_cast (show 79200*r.surface + (r.c+1)*1380 ≤ 6087100000 by omega)
  · linarith only [hh]

end Aster71.Trace
end
end UnitSurfacePrices
