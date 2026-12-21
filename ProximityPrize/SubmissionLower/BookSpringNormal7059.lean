import ProximityPrize.SubmissionLower.BookSlimWideChoice7054

set_option autoImplicit false
set_option Elab.async false

section SpringNormal7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

/-- A step of Noether normalization for the degree filtration. -/
def Reduces (V U : Submodule K E) : Prop :=
  U ≤ V ∧ ∃ d : ℕ, V^(d+1) ≤ U*V^d

lemma Reduces.refl (V : Submodule K E) : Reduces V V :=
  ⟨le_rfl,0,by simp⟩

lemma Reduces.powers (h : Reduces V U) :
    ∃ d : ℕ, ∀ m : ℕ, V^(m+d) ≤ U^m * V^d := by
  obtain ⟨d,hd⟩ := h.2
  refine ⟨d,?_⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, pow_succ, pow_succ, mul_assoc]
    exact le_trans (mul_le_mul_left ih V) (by
      rw [mul_assoc,←pow_succ]
      exact mul_le_mul_right hd _)

lemma Reduces.trans (h : Reduces V U) (g : Reduces U W) : Reduces V W := by
  obtain ⟨d,hd⟩ := h.powers
  obtain ⟨b,hb⟩ := g.2
  refine ⟨g.1.trans h.1,b+d,?_⟩
  rw [show b+d+1=b+1+d by omega,pow_add _ b d]
  apply (hd _).trans
  calc
    _ ≤ W*U^b*V^d := mul_le_mul_left hb _
    _ ≤ W*V^b*V^d := mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h.1 _) _) _
    _ = _ := mul_assoc ..

lemma Reduces.join (h : Reduces V U) (W : Submodule K E) :
    Reduces (V ⊔ W) (U ⊔ W) := by
  obtain ⟨d,hd⟩ := h.2
  have hh (n : ℕ) : (V ⊔ W)^(n+1) ≤ V^(n+1) ⊔ W*(V ⊔ W)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' _ (n+1), Submodule.sup_mul, pow_succ' V]
      apply sup_le _ le_sup_right
      refine (mul_le_mul_right ih V).trans ?_
      rw [Submodule.mul_sup]
      apply sup_le le_sup_left
      rw [mul_left_comm]
      apply le_sup_of_le_right
      rw [pow_succ' (V ⊔ W) n]
      exact mul_le_mul_right (mul_le_mul_left (show V ≤ V ⊔ W from le_sup_left) _) _
  refine ⟨sup_le_sup h.1 le_rfl,d,(hh d).trans ?_⟩
  rw [Submodule.sup_mul]
  exact sup_le_sup (hd.trans (mul_le_mul_right (pow_le_pow_left' le_sup_left d) U)) le_rfl

abbrev line (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (x : E) :=
  (1 : Submodule K E) ⊔ K ∙ x

lemma in_line (x : E) : x ∈ line K x :=
  (le_sup_right : K ∙ x ≤ line K x) (Submodule.mem_span_singleton_self _)

lemma line_le : line K x ≤ V ↔ 1 ∈ V ∧ x ∈ V := by
  rw [line,sup_le_iff,Submodule.one_le,Submodule.span_singleton_le_iff_mem]


end
end Koala7059.Spring

end SpringNormal7059

section SpringRelation7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

open MvPolynomial

def Binary (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (x y : E) :=
  ∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ aeval ![x,y] f = 0

theorem binary_of_finite (z : E) [FiniteDimensional K⟮z⟯ E] (x y : E) :
    Binary K x y := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K ({z} : Set E)) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp (inferInstance : Algebra.IsAlgebraic K⟮z⟯ E)
  have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({z} : Set E)
  rw [Cardinal.mk_singleton] at h
  by_contra hh
  have hi : AlgebraicIndependent K ![x,y] := by
    rw [algebraicIndependent_iff]
    exact fun p hp => by_contra fun hn => hh ⟨p,hn,hp⟩
  have := hi.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr h)
  simp at this

abbrev Bexp := Fin 2 →₀ ℕ
def size2 (i : Bexp) := i 0 + i 1

def cone (f : MvPolynomial (Fin 2) K) (d : ℕ) : Polynomial K :=
  ∑ i ∈ f.support, if size2 i = d then Polynomial.C (f.coeff i) * Polynomial.X^(i 0) else 0

lemma cone_ne {f : MvPolynomial (Fin 2) K} {i : Bexp} (hi : i ∈ f.support) :
    cone f (size2 i) ≠ 0 := by
  intro hm
  have he := congrArg (fun z => (z : Polynomial K).coeff (i 0)) hm
  rw [cone,Polynomial.finsetSum_coeff,Polynomial.coeff_zero,
    Finset.sum_eq_single_of_mem i hi] at he
  · rw [if_pos rfl,Polynomial.coeff_C_mul_X_pow,if_pos rfl] at he
    exact mem_support_iff.mp hi he
  · intro j hj hji
    split
    next hs =>
      rw [Polynomial.coeff_C_mul_X_pow,if_neg]
      intro h
      apply hji
      unfold size2 at hs
      ext t
      fin_cases t
      · exact h.symm
      · change j 1 = i 1
        omega
    exact Polynomial.coeff_zero _

lemma evaluate {f : MvPolynomial (Fin 2) K} (hf : aeval ![x,y] f = 0) :
    (∑ i ∈ f.support, f.coeff i • (x^(i 0)*y^(i 1))) = 0 := by
  rw [f.as_sum,map_sum] at hf
  refine (sum_congr rfl (g:=fun i => (aeval ![x,y]) (monomial i (f.coeff i))) ?_).trans hf
  intro i _
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp [Algebra.smul_def]


end
end Koala7059.Spring

end SpringRelation7059

section SpringPivot7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

lemma higher (h1 : 1 ∈ V) (hm : m ≤ n) : V^m ≤ V^n :=
  pow_le_pow_right' (Submodule.one_le.mpr h1) hm

lemma unit_product (h1 : 1 ∈ U) : V ≤ U*V := by
  simpa using mul_le_mul_left (Submodule.one_le.mpr h1) V

lemma term_in (hx : x ∈ V) (hy : y ∈ V) (h : m + n = d) :
    x^m*y^n ∈ V^d := by
  rw [← h,pow_add]
  exact Submodule.mul_mem_mul (V.pow_mem_pow hx _) (V.pow_mem_pow hy _)

lemma head_diff (hx : x ∈ V) (hy : y ∈ V) {c : K} (hu : x - c • y ∈ U)
    (a b : ℕ) :
    x^a*y^b - c^a • y^(a+b) ∈ U*V^(a+b-1) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    have h : (x - c • y)*(x^a*y^b) ∈ U * V^(a+1+b-1) := by
      rw [show a+1+b-1=a+b by omega]
      exact Submodule.mul_mem_mul hu (term_in hx hy rfl)
    have hw := Submodule.add_mem _ h (Submodule.smul_mem (U * V^(a+1+b-1)) c (by
      rw [show a+1+b-1=a+(b+1)-1 by omega]
      exact ih (b+1)))
    convert hw using 1
    simp only [Algebra.smul_def,map_pow,map_mul,map_one,pow_succ,pow_add]
    ring

lemma pure_pow (n : ℕ) (y : E) :
    (K ∙ y)^n = K ∙ y^n := by rw [Submodule.span_pow,Set.singleton_pow]

lemma join_pow {R S : Submodule K E} (n : ℕ) :
    (R ⊔ S)^(n+1) ≤ R*(R ⊔ S)^n ⊔ S^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' _ (n+1), Submodule.sup_mul, pow_succ' S]
    apply sup_le le_sup_left
    refine (mul_le_mul_right ih S).trans ?_
    rw [Submodule.mul_sup]
    apply sup_le _ le_sup_right
    rw [mul_left_comm]
    apply le_sup_of_le_left
    rw [pow_succ' (R ⊔ S) n]
    exact mul_le_mul_right (mul_le_mul_left (show S ≤ R ⊔ S from le_sup_right) _) _

lemma pair_step (c : K) (d : ℕ) (h : y^d ∈ line K (x-c • y) * (line K x ⊔ K ∙ y)^(d-1))
    (hd : 0 < d) : Reduces (line K x ⊔ K ∙ y) (line K (x - c • y)) := by
  have he : line K x ⊔ K ∙ y = line K (x-c • y) ⊔ K ∙ y := by
    have hm (u : E) : y ∈ line K u ⊔ K ∙ y :=
      (le_sup_right : K ∙ y ≤ line K u ⊔ K ∙ y) (Submodule.mem_span_singleton_self _)
    have hu (u : E) : u ∈ line K u ⊔ K ∙ y :=
      (le_sup_left : line K u ≤ line K u ⊔ K ∙ y) (in_line u)
    apply le_antisymm <;> refine sup_le (line_le.mpr
      ⟨Submodule.one_le.mp (le_sup_left.trans le_sup_left),?_⟩) le_sup_right
    · simpa using Submodule.add_mem _ (hu (x - c • y)) (Submodule.smul_mem _ c (hm _))
    exact Submodule.sub_mem _ (hu x) (Submodule.smul_mem _ c (hm x))
  rw [he] at h ⊢
  refine ⟨le_sup_left,d-1,(join_pow _).trans (sup_le le_rfl ?_)⟩
  rw [pure_pow,Nat.sub_add_cancel hd,Submodule.span_singleton_le_iff_mem]
  exact h


end
end Koala7059.Spring

end SpringPivot7059

section SpringCone7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

open MvPolynomial
open Filter

variable {f : MvPolynomial (Fin 2) K}

lemma cost_term (hx : x ∈ V) (hy : y ∈ V) (hv : 1 ∈ V) (hu : 1 ∈ U)
    {c : K} (ht : x - c • y ∈ U) {i : Bexp} (hs : size2 i ≤ d) :
    f.coeff i • (x^(i 0) * y^(i 1)) -
      Polynomial.eval c (if size2 i = d then
        Polynomial.C (f.coeff i) * Polynomial.X^(i 0) else 0) • y^d ∈ U * V^(d-1) := by
  by_cases h : size2 i = d
  · rw [← h,if_pos rfl,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X,mul_smul,←smul_sub]
    exact Submodule.smul_mem _ _ (head_diff hx hy ht _ _)
  rw [if_neg h,Polynomial.eval_zero,zero_smul,sub_zero]
  exact (unit_product hu) ((higher hv (show size2 i ≤ d-1 by omega))
    (Submodule.smul_mem _ _ (term_in hx hy rfl)))

lemma cone_power (hf : aeval ![x,y] f = 0)
    (hd : ∀ i ∈ f.support, size2 i ≤ d)
    {c : K} (hn : (cone f d).eval c ≠ 0) :
    y^d ∈ line K (x-c • y) * (line K x ⊔ K ∙ y)^(d-1) := by
  let V := line K x ⊔ K ∙ y
  let U := line K (x-c • y)
  have hx : x ∈ V := (le_sup_left : line K x ≤ V) (in_line x)
  have hy : y ∈ V := (le_sup_right : K ∙ y ≤ V) (Submodule.mem_span_singleton_self _)
  have h1 : 1 ∈ V := Submodule.one_le.mp (le_sup_left.trans le_sup_left)
  have h2 : 1 ∈ U := Submodule.one_le.mp le_sup_left
  apply (Submodule.smul_mem_iff _ hn).mp
  apply (Submodule.neg_mem_iff _).mp
  rw [←zero_sub,←evaluate hf,cone,Polynomial.eval_finsetSum,Finset.sum_smul,←sum_sub_distrib]
  exact Submodule.sum_mem _ (fun i hi => cost_term hx hy h1 h2 (in_line _) (hd i hi))

lemma Binary.reduce (h : Binary K x y) : ∀ᶠ c : K in cofinite,
    Reduces (line K x ⊔ K ∙ y) (line K (x-c • y)) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨i,hi,hs⟩ := exists_max_image f.support size2 (support_nonempty.mpr hf)
  have hd : 0 < size2 i := by
    by_contra! hz
    have ht : f.totalDegree = 0 := by
      refine (totalDegree_eq_zero_iff _ _).mpr ?_
      intro j hj t
      have h1 := (hs j hj).trans hz
      unfold size2 at h1
      fin_cases t
      · change j 0 = 0
        omega
      change j 1 = 0
      omega
    have hc := totalDegree_eq_zero_iff_eq_C.mp ht
    rw [hc,aeval_C,map_eq_zero] at he
    exact hf (by rw [hc,he,map_zero])
  have hr : ∀ᶠ c : K in cofinite, ¬ (cone f (size2 i)).IsRoot c :=
    mem_cofinite.mpr ((Polynomial.finite_setOfPred_isRoot (cone_ne hi)).subset
      (fun _ hn => not_not.mp hn))
  exact hr.mono fun c hc => pair_step c (size2 i) (cone_power he hs hc) hd


end
end Koala7059.Spring

end SpringCone7059

section SpringJoint7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

open Filter IntermediateField
variable [Infinite K]

lemma same_cut (F : IntermediateField K E) [Finite (IntermediateField F E)]
    (h : Binary K x y) :
    ∃ c : K, Reduces (line K x ⊔ K ∙ y) (line K (x-c • y)) ∧
      ∀ L : IntermediateField K E, F ≤ L → x - c • y ∈ L → x ∈ L ∧ y ∈ L := by
  let I := fun c : K => IntermediateField.adjoin F ({x-c • y} : Set E)
  let S := {c : K | Reduces (line K x ⊔ K ∙ y) (line K (x-c • y))}
  have hS : S.Infinite := by
    intro hn
    have hco : Sᶜ.Finite := mem_cofinite.mp h.reduce
    exact Set.infinite_univ (by simpa using hn.union hco)
  obtain ⟨c,hc,a,_,hne,hI⟩ := hS.exists_ne_map_eq_of_mapsTo
    (Set.mapsTo_univ I S) Set.finite_univ
  refine ⟨c,hc,?_⟩
  intro L hL h1
  let J : IntermediateField F E := IntermediateField.extendScalars hL
  have h2 : x-a • y ∈ J := by
    have hl : I c ≤ J := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr h1)
    rw [hI] at hl
    exact hl (IntermediateField.mem_adjoin_simple_self _ _)
  change x-a • y ∈ L at h2
  have h3 := L.sub_mem h2 h1
  rw [sub_sub_sub_cancel_left,←sub_smul] at h3
  have hy := L.smul_mem h3 (x:=(c-a)⁻¹)
  rw [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at hy
  exact ⟨by simpa using L.add_mem h1 (L.smul_mem hy (x:=c)),hy⟩

def Includes (V : Submodule K E) (L : IntermediateField K E) := V ≤ L.toSubalgebra.toSubmodule
lemma inc_one (L : IntermediateField K E) : Includes 1 L :=
  Submodule.one_le.mpr L.one_mem
lemma inc_span (L : IntermediateField K E) (hx : x ∈ L) : Includes (K ∙ x) L :=
  (Submodule.span_singleton_le_iff_mem ..).mpr hx

variable {z : E}
theorem normal [FiniteDimensional K⟮z⟯ E] [Finite (IntermediateField K⟮z⟯ E)]
    (hV : V.FG) :
    ∃ t : E, Reduces (1 ⊔ V) (line K t) ∧
      ∀ L : IntermediateField K E, z ∈ L → t ∈ L → Includes (1 ⊔ V) L := by
  induction V,hV using Submodule.fg_induction with
  | singleton x =>
    exact ⟨x, Reduces.refl _,fun L _ hx => sup_le (inc_one L) (inc_span L hx)⟩
  | sup V U _ _ ih jh =>
    obtain ⟨x,hx,ix⟩ := ih
    obtain ⟨y,hy,iy⟩ := jh
    obtain ⟨c,hr,hi⟩ := same_cut K⟮z⟯ (binary_of_finite (K:=K) z x y)
    refine ⟨x-c • y,?_,fun L hl hu => ?_⟩
    · have h1 := hx.join (1 ⊔ U)
      have h2 := hy.join (line K x)
      rw [sup_comm (1 ⊔ U),sup_comm (line K y)] at h2
      have h3 := h1.trans h2
      rw [show 1 ⊔ V ⊔ (1 ⊔ U) = 1 ⊔ (V ⊔ U) by rw [sup_sup_sup_comm,sup_idem],
        show (line K x ⊔ line K y) = line K x ⊔ K ∙ y by unfold line; rw [sup_sup_sup_comm,sup_idem,sup_assoc]] at h3
      exact h3.trans hr
    · obtain ⟨h1,h2⟩ := hi L (IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr hl)) hu
      exact sup_le (inc_one L) (sup_le (le_sup_right.trans (ix L hl h1))
        (le_sup_right.trans (iy L hl h2)))


end
end Koala7059.Spring

end SpringJoint7059

section SpringStable7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

open IntermediateField

def Generates (V : Submodule K E) : Prop :=
  ∀ L : IntermediateField K E, Includes V L → L = ⊤

variable {F : IntermediateField K E} {B : Submodule F E}

def Stable (B : Submodule F E) (x : E) := ∀ u ∈ B, x * u ∈ B

lemma Stable.inv [FiniteDimensional F B] (h : Stable B x) : Stable B x⁻¹ := by
  intro u hu
  by_cases hx : x = 0
  · simp [hx]
  let L : B →ₗ[F] B := (LinearMap.mulLeft F x).restrict (p:=B) (q:=B) h
  have hL : Function.Injective L := by
    intro a b he
    apply Subtype.ext
    exact mul_left_cancel₀ hx (congrArg Subtype.val he)
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective hL ⟨u,hu⟩
  have he : x * a.val = u := congrArg Subtype.val ha
  rw [←he,inv_mul_cancel_left₀ hx]
  exact a.2

def stabilizer (B : Submodule F E) [FiniteDimensional F B] : IntermediateField K E where
  carrier := {x | Stable B x}
  zero_mem' := fun u _ => by simp
  one_mem' := fun u hu => by simpa
  add_mem' := by
    intro x y hx hy u hu
    rw [add_mul];exact B.add_mem (hx u hu) (hy u hu)
  mul_mem' := by
    intro x y hx hy u hu
    rw [mul_assoc];exact hx _ (hy u hu)
  algebraMap_mem' := by
    intro c u hu
    rw [←Algebra.smul_def]
    exact B.smul_of_tower_mem c hu
  inv_mem' := fun x hx => Stable.inv hx

lemma fixed_base [FiniteDimensional F B] : F ≤ stabilizer B := by
  intro x hx u hu
  exact B.smul_mem (⟨x,hx⟩ : F) hu

lemma stable_of_basis {ι : Type*} {w : ι → E}
    (hx : ∀ i, x*w i ∈ Submodule.span F (Set.range w)) :
    Stable (Submodule.span F (Set.range w)) x := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy;exact hx i
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add];exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [mul_smul_comm];exact Submodule.smul_mem _ _ hy

lemma complete_stable (hv : Generates V) {ι : Type*} [Fintype ι] {w : ι → E}
    (h1 : 1 ∈ Submodule.span F (Set.range w))
    (h : ∀ x ∈ V, ∀ i, x*w i ∈ Submodule.span F (Set.range w)) :
    FiniteDimensional F E ∧ finrank F E ≤ Fintype.card ι := by
  let B := Submodule.span F (Set.range w)
  have hf : B.FG := Submodule.fg_span (Set.finite_range w)
  have := Module.Finite.of_fg hf
  have hB : B = ⊤ := by
    have he := hv (stabilizer B) (fun x hx => stable_of_basis (h x hx))
    refine top_unique (fun x _ => ?_)
    have hx : Stable B x := show x ∈ stabilizer B from by rw [he];exact Set.mem_univ _
    simpa only [mul_one] using hx 1 h1
  have ht : Module.Finite F E := ⟨by rwa [← hB]⟩
  refine ⟨ht,?_⟩
  have hle : finrank F B ≤ Fintype.card ι := finrank_range_le_card w
  rwa [hB,finrank_top] at hle


end
end Koala7059.Spring

end SpringStable7059

section SpringTiers7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

open IntermediateField
variable {F : IntermediateField K E} {ι : Type*}

lemma tiers [Fintype ι] {v : ι → E} {N : ι → ℕ} {w : ι → ℕ → F}
    (hv : LinearIndependent F v) (hw : ∀ i, LinearIndependent K
      (fun j : Fin (N i) => w i j.val)) :
    LinearIndependent K (fun i : Σ l, Fin (N l) => w i.1 i.2.val • v i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sigma] at hg
  have hh : ∑ i, (∑ j : Fin (N i), g ⟨i,j⟩ • w i j.val) • v i = 0 := by
    simpa only [Finset.sum_smul,smul_assoc] using hg
  have h := Fintype.linearIndependent_iff.mp hv _ hh
  rintro ⟨i,j⟩
  exact Fintype.linearIndependent_iff.mp (hw i) (fun k => g ⟨i,k⟩) (h i) j

lemma tiers_bound [Fintype ι] {v : ι → E} {N : ι → ℕ} {w : ι → ℕ → F}
    (hV : V.FG) (hv : LinearIndependent F v) (hw : ∀ i, LinearIndependent K
      (fun j : Fin (N i) => w i j.val))
    (hm : ∀ i j, j < N i → w i j • v i ∈ V) :
    ∑ i, N i ≤ finrank K V := by
  have := Module.Finite.of_fg hV
  let b : (Σ l, Fin (N l)) → V :=
    fun i => ⟨w i.1 i.2.val • v i.1,hm _ _ i.2.isLt⟩
  have h : LinearIndependent K b := LinearIndependent.of_comp V.subtype (tiers hv hw)
  simpa only [Fintype.card_sigma,Fintype.card_fin] using h.fintype_card_le_finrank

def Free (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (x : E) (n : ℕ) :=
  LinearIndependent K (fun i : Fin n => x^i.val)

lemma Free.take {a : ℕ} (h : Free K x a) (hn : n ≤ a) : Free K x n :=
  LinearIndependent.comp h (Fin.castLE hn) (Fin.castLE_injective hn)

lemma Free.lift {a : ℕ} (h : Free K x a) (w : F) (he : (w:E) = x) (hn : n ≤ a) :
    Free K w n := by
  have hy := h.take hn
  apply LinearIndependent.of_comp F.toSubalgebra.val.toLinearMap
  simpa only [Free,Function.comp_def,AlgHom.toLinearMap_apply,map_pow,show F.toSubalgebra.val w = x from he]
    using hy


end
end Koala7059.Spring

end SpringTiers7059

section SpringFlag7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

open IntermediateField
variable {F : IntermediateField K E}

theorem flag (h1 : 1 ∈ V) (hg : Generates V) (hn : n ≤ d+1)
    (h : ¬ (FiniteDimensional F E ∧ finrank F E ≤ d)) :
    ∃ v : Fin n → E, LinearIndependent F v ∧ ∀ i, v i ∈ V^i.val := by
  induction n with
  | zero => exact ⟨fun _ => 0,linearIndependent_empty_type,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨w,hw,hm⟩ := ih (by omega)
    have hex : ∃ x ∈ V^n, x ∉ Submodule.span F (Set.range w) := by
      by_contra! hu
      have h0 : 1 ∈ Submodule.span F (Set.range w) := hu 1 (by simpa using V.pow_mem_pow h1 n)
      have hh (x : E) (hx : x ∈ V) (i : Fin n) : x*w i ∈ Submodule.span F (Set.range w) := by
        apply hu
        apply higher h1 (show i.val+1 ≤ n from i.isLt)
        rw [pow_succ']
        exact Submodule.mul_mem_mul hx (hm i)
      obtain ⟨hf,he⟩ := complete_stable hg h0 hh
      rw [Fintype.card_fin] at he
      exact h ⟨hf,by omega⟩
    obtain ⟨x,hx,hx'⟩ := hex
    refine ⟨Fin.snoc w x,hw.finSnoc hx',?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last,Fin.val_last] using hx
    | cast j => simpa only [Fin.snoc_castSucc,Fin.coe_castSucc] using hm j


end
end Koala7059.Spring

end SpringFlag7059

section SpringLong7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

open IntermediateField
variable {j i : ℕ}

def Strip (V : Submodule K E) (y : E) (j : ℕ) :=
  ∀ i ≤ j, y^i ∈ V

lemma Strip.one (h : Strip V y j) : 1 ∈ V := by simpa using h 0 (Nat.zero_le _)

lemma Strip.mem (h : Strip V y j) (hi : i ≤ j*m) : y^i ∈ V^m := by
  induction m generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    rw [pow_zero,pow_zero]
    exact Submodule.one_le.mp le_rfl
  | succ m ih =>
    rw [Nat.mul_succ] at hi
    rw [show i = i-j+min i j by omega,pow_add y,pow_succ V]
    exact Submodule.mul_mem_mul (ih (i:=i-j) (by omega)) (h _ (min_le_right i j))

lemma tier_sum (d j : ℕ) :
    2 * ∑ i : Fin (d+1), (j*(d-i.val)+1) = (d+1)*(j*d+2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    rw [mul_add,ih]
    ring

theorem small_degree (hV : V.FG) (hg : Generates V) (hr : Strip V y j)
    (hf : Free K y (j*d+1)) (hs : 2*finrank K ↥(V^d : Submodule K E) < (d+1)*(j*d+2)) :
    FiniteDimensional K⟮y⟯ E ∧ finrank K⟮y⟯ E ≤ d := by
  by_contra h
  obtain ⟨v,hv,hm⟩ := flag hr.one hg (le_refl (d+1)) h
  let t : K⟮y⟯ := ⟨y,mem_adjoin_simple_self K y⟩
  have hm' (i : Fin (d+1)) (k : ℕ) (hk : k < j*(d-i.val)+1) :
      t^k • v i ∈ V^d := by
    have hi : i.val ≤ d := by omega
    change ((↑(t^k) : E)*v i) ∈ V^d
    rw [IntermediateField.coe_pow]
    have he := Submodule.mul_mem_mul (hr.mem (Nat.le_of_lt_succ hk)) (hm i)
    rwa [←pow_add,Nat.sub_add_cancel hi] at he
  have hh := tiers_bound (N:=fun i => j*(d-i.val)+1) (w:=fun _ k => t^k) (hV.pow _) hv
    (fun i => hf.lift t rfl (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.sub_le ..)))) hm'
  have hu := Nat.mul_le_mul_left 2 hh
  rw [tier_sum] at hu
  exact hs.not_ge hu


end
end Koala7059.Spring

end SpringLong7059

section SpringLead7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

open IntermediateField
variable {a k : ℕ}

abbrev tower (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] (x : E) (n : ℕ) :=
  Submodule.span K (Set.range fun i : Fin n => x^i.val)

lemma tower_mem (h : m < n) : x^m ∈ tower K x n :=
  Submodule.subset_span (Set.mem_range_self (f:=fun i : Fin n => x^i.val) ⟨m,h⟩)

lemma one_tower (h : 0 < n) : 1 ∈ tower K x n := by
  simpa using tower_mem (K:=K) (x:=x) h

lemma Free.next (h : Free K x a) (hs : x^a ∉ tower K x a) : Free K x (a+1) := by
  have he : Fin.snoc (fun i : Fin a => x^i.val) (x^a) =
      (fun i : Fin (a+1) => x^i.val) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [Free,←he]
  exact LinearIndependent.finSnoc h hs

lemma first_dep (h : ¬Free K x k) :
    ∃ a < k, 0 < a ∧ Free K x a ∧ x^a ∈ tower K x a := by
  have hex : ∃ a, ¬Free K x a := ⟨k,h⟩
  let n := Nat.find hex
  have hk : n ≤ k := Nat.find_min' hex h
  have hn : ¬Free K x n := Nat.find_spec hex
  have hn0 : n ≠ 0 := fun he => hn (by rw [he];exact linearIndependent_empty_type)
  let a := n-1
  have he : n = a+1 := by omega
  have ha : Free K x a := not_not.mp (Nat.find_min hex (show a < n by omega))
  rw [he] at hn
  have hm : x^a ∈ tower K x a := by by_contra h0;exact hn (ha.next h0)
  refine ⟨a,by omega,?_,ha,hm⟩
  by_contra! hu
  have hz : a=0 := by omega
  have he0 : Set.range (fun i : Fin 0 => x^i.val) = ∅ := by
    ext z;constructor
    · rintro ⟨i,_⟩;exact Fin.elim0 i
    · simp
  rw [hz,tower,he0,Submodule.span_empty,pow_zero,Submodule.mem_bot] at hm
  exact one_ne_zero hm

lemma fixed_tower (hx : x^a ∈ tower K x a) (i : Fin a) :
    x * x^i.val ∈ tower K x a := by
  rw [←pow_succ']
  by_cases he : i.val+1=a
  · rwa [he]
  · exact tower_mem (by omega)

lemma line_mul (hx : x^a ∈ tower K x a) :
    line K x * tower K x a ≤ tower K x a := by
  rw [line,Submodule.sup_mul,one_mul]
  refine sup_le le_rfl ?_
  rw [tower,Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,v,⟨i,rfl⟩,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp hu
  exact fixed_tower hx i

lemma tower_le (ht : 1 ∈ V) (hx : x ∈ V) (d : ℕ) : tower K x (d+1) ≤ V^d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact higher ht (Nat.le_of_lt_succ i.isLt) (V.pow_mem_pow hx i.val)

lemma line_bound (hx : x^a ∈ tower K x a) (ha : 0 < a) (n : ℕ) :
    line K x ^ n ≤ tower K x a := by
  induction n with
  | zero => rw [pow_zero];exact Submodule.one_le.mpr (one_tower ha)
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_right ih (line K x)).trans (line_mul hx)


end
end Koala7059.Spring

end SpringLead7059
