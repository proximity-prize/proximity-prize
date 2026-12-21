import ProximityPrize.SubmissionLower.BookSpringNormal7059
import ProximityPrize.SubmissionLower.Bezoutian3Cap7000
import ProximityPrize.SubmissionLower.BookSlimCut7054

set_option autoImplicit false
set_option Elab.async false

section SpringGrid7059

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

lemma line_power (K : Type*) [Field K] [Algebra K E] (x : E) (d : ℕ) :
    line K x ^ d ≤ tower K x (d+1) := by
  induction d with
  | zero => rw [pow_zero];exact Submodule.one_le.mpr (one_tower (by omega))
  | succ d ih =>
    rw [pow_succ']
    refine (mul_le_mul_right ih (line K x)).trans ?_
    rw [line,Submodule.sup_mul,one_mul]
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact tower_mem (by omega)
    rw [tower,Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,v,⟨i,rfl⟩,rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp hu
    change u * u ^ i.val ∈ tower K u (d + 1 + 1)
    rw [← pow_succ']
    exact tower_mem (by omega)

lemma line_rank {ι : Type*} [Fintype ι] {w : ι → E} (hV : V ≤ line K x ^ d *
    Submodule.span K (Set.range w)) : finrank K V ≤ (d+1)*Fintype.card ι := by
  let g : Fin (d+1) × ι → E := fun i => x^i.1.val * w i.2
  have hs : V ≤ Submodule.span K (Set.range g) := by
    refine hV.trans ((mul_le_mul_left (line_power K x d) _).trans ?_)
    rw [tower,Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨u,⟨i,rfl⟩,v,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  have := Module.Finite.of_fg (Submodule.fg_span (R:=K) (Set.finite_range g))
  exact (Submodule.finrank_mono hs).trans ((finrank_range_le_card g).trans (by simp))

lemma scaled_rank {ι : Type*} [Fintype ι] {w : ι → E} (ht : t ≠ 0)
    (hV : (K ∙ t) * V ≤ line K x ^ d * Submodule.span K (Set.range w)) :
    finrank K V ≤ (d+1)*Fintype.card ι := by
  have h : (line K x).FG := (show Submodule.FG (1 : Submodule K E) by
      rw [Submodule.one_eq_span];exact Submodule.fg_span (Set.finite_singleton _)).sup
        (Submodule.fg_span (Set.finite_singleton _))
  have hf := (h.pow d).mul (Submodule.fg_span (R:=K) (Set.finite_range w))
  have := Module.Finite.of_fg hf
  have hm : ∀ y ∈ V, LinearMap.mulLeft K t y ∈ line K x ^ d * Submodule.span K (Set.range w) :=
    fun y hy => hV (Submodule.mem_span_singleton_mul.mpr ⟨y,hy,rfl⟩)
  let l := (LinearMap.mulLeft K t).restrict hm
  have hi : Function.Injective l := by
    intro a b he
    exact Subtype.ext (mul_left_cancel₀ ht (congrArg Subtype.val he))
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans (line_rank le_rfl)

lemma line_aeval (x : E) (p : Polynomial K) (hp : p.natDegree ≤ d) :
    Polynomial.aeval x p ∈ line K x ^ d := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (higher (Submodule.one_le.mp le_sup_left)
    ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hp) (Submodule.pow_mem_pow _ (in_line x) _))


end
end Koala7059.Spring

end SpringGrid7059

section SpringClear7059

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
variable {B : Submodule K E}

lemma by_single {x y : E} :
    (K ∙ x) * (K ∙ y) = K ∙ (x*y) := by
  rw [Submodule.span_mul_span,Set.singleton_mul_singleton]

def Can (x : E) (B V : Submodule K E) : Prop :=
  ∃ (d : ℕ) (t : E), t ≠ 0 ∧ t ∈ line K x ^ d ∧ (K ∙ t)*V ≤ line K x ^ d * B

lemma Can.smaller (hv : Can x B V) (h : U ≤ V) : Can x B U := by
  obtain ⟨d,t,ht,hm,hv⟩ := hv
  exact ⟨d,t,ht,hm,(mul_le_mul_right h _).trans hv⟩

lemma Can.add (hv : Can x B V) (hu : Can x B U) : Can x B (V ⊔ U) := by
  obtain ⟨d,t,ht,hm,hv⟩ := hv
  obtain ⟨a,b,hb,hc,hu⟩ := hu
  refine ⟨d+a,t*b,mul_ne_zero ht hb,by rw [pow_add];exact Submodule.mul_mem_mul hm hc,?_⟩
  rw [Submodule.mul_sup,←by_single,pow_add]
  apply sup_le
  · rw [mul_comm (K ∙ t),mul_assoc,mul_comm (line K x ^ d),mul_assoc]
    exact mul_le_mul' ((Submodule.span_singleton_le_iff_mem ..).mpr hc) hv
  · rw [mul_assoc,mul_assoc]
    exact mul_le_mul' ((Submodule.span_singleton_le_iff_mem ..).mpr hm) hu

lemma Can.start (hy : y ∈ B) : Can x B (K ∙ y) := by
  refine ⟨0,1,one_ne_zero,?_,?_⟩
  · rw [pow_zero];exact Submodule.one_le.mp le_rfl
  · rw [← Submodule.one_eq_span,pow_zero,one_mul,one_mul]
    exact (Submodule.span_singleton_le_iff_mem ..).mpr hy

lemma Can.mul (hv : Can x B V) (ht : t ∈ K⟮x⟯) : Can x B ((K ∙ t)*V) := by
  obtain ⟨r,s,he⟩ := (mem_adjoin_simple_iff K t).mp ht
  by_cases h : Polynomial.aeval x s = 0
  · rw [he,h,div_zero,Submodule.span_zero_singleton]
    change Can x B (0*V)
    rw [zero_mul]
    exact hv.smaller bot_le
  obtain ⟨d,b,hb,hc,hu⟩ := hv
  let a := max r.natDegree s.natDegree
  refine ⟨a+d,Polynomial.aeval x s*b,mul_ne_zero h hb,?_,?_⟩
  · rw [pow_add]
    exact Submodule.mul_mem_mul (line_aeval _ _ (le_max_right ..)) hc
  · have he' : Polynomial.aeval x s * t = Polynomial.aeval x r := by
      rw [he,mul_div_cancel₀ _ h]
    rw [←by_single,mul_mul_mul_comm,by_single,he',pow_add,mul_assoc]
    exact mul_le_mul' ((Submodule.span_singleton_le_iff_mem ..).mpr
      (line_aeval _ _ (show r.natDegree ≤ a from le_max_left ..))) hu

lemma Can.elt (hy : y ∈ Submodule.span K⟮x⟯ (B : Set E)) :
    Can x B (K ∙ y) := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact Can.start hy
  | zero => exact Can.start (B.zero_mem)
  | add u v _ _ hu hv =>
    apply (hu.add hv).smaller
    exact (Submodule.span_singleton_le_iff_mem ..).mpr
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _))
  | smul t u _ hu =>
    rw [IntermediateField.smul_def,smul_eq_mul,←by_single]
    exact hu.mul t.property

lemma Can.all (h : Submodule.span K⟮x⟯ (B : Set E) = ⊤) (hv : V.FG) :
    Can x B V := by
  induction V,hv using Submodule.fg_induction with
  | singleton y => exact Can.elt (by rw [h];exact Submodule.mem_top)
  | sup U V _ _ hu hv => exact hu.add hv


end
end Koala7059.Spring

end SpringClear7059

section SpringRise7059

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
variable {a b k : ℕ}

def size (V : Submodule K E) (d : ℕ) := finrank K ↥(V^d : Submodule K E)

def Rise (V : Submodule K E) (b n : ℕ) :=
  ∃ c : ℕ, ∀ i : ℕ, i*n ≤ size V (i*b+c)

lemma Rise.free (h : Rise V b n) (hn : 0 < n) (hf : V.FG) (h1 : 1 ∈ V)
    (hr : Reduces V (line K t)) (k : ℕ) : Free K t k := by
  by_contra hh
  obtain ⟨a,_,ha,_,hx⟩ := first_dep hh
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := hr.powers
  let W := tower K t a * V^d
  have : W.FG := (Submodule.fg_span (Set.finite_range _)).mul (hf.pow d)
  have := Module.Finite.of_fg this
  let i := finrank K W+1
  have hm : V^(i*b+c) ≤ W :=
    (higher h1 (Nat.le_add_right _ d)).trans ((hd _).trans
      (mul_le_mul_left (line_bound hx ha _) _))
  have hle := (Nat.le_mul_of_pos_right i hn).trans ((hc i).trans (Submodule.finrank_mono hm))
  exact Nat.not_succ_le_self _ hle

lemma Rise.deg {ι : Type*} [Fintype ι] (h : Rise V b n) (hf : V.FG) (h1 : 1 ∈ V)
    (hr : Reduces V (line K t)) (w : ι → E)
    (hw : Submodule.span K⟮t⟯ (Set.range w) = ⊤) :
    n ≤ b*Fintype.card ι := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := hr.powers
  let B := Submodule.span K (Set.range w)
  have hh : Submodule.span K⟮t⟯ (B : Set E) = ⊤ := by
    unfold B
    rwa [Submodule.span_span_of_tower]
  obtain ⟨a,x,hx,_,hx'⟩ := Can.all hh (hf.pow d)
  let r := Fintype.card ι
  let i := (c+a+1)*r+1
  have hm : (K ∙ x) * V^(i*b+c) ≤ line K t ^ (i*b+c+a) * B := by
    rw [pow_add (line K t),mul_assoc]
    have hle := (higher h1 (Nat.le_add_right (i*b+c) d)).trans (hd _)
    refine (mul_le_mul_right hle (K ∙ x)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right hx' _
  have hle := (hc i).trans (scaled_rank (w:=w) hx hm)
  by_contra! h0
  have h1' := Nat.mul_le_mul_left i (Nat.succ_le_of_lt h0)
  change i*n ≤ (i*b+c+a+1)*r at hle
  change i*(b*r+1) ≤ i*n at h1'
  have h2 : i*(b*r+1) = (i*b+c+a+1)*r+1 := by unfold i;ring
  omega

lemma complete_power (hg : Generates V)
    (hi : ∀ L : IntermediateField K E, y ∈ L → t ∈ L → Includes V L)
    (ha : 0 < a) (hy : y^a ∈ tower K⟮t⟯ y a) :
    tower K⟮t⟯ y a = ⊤ := by
  let B := tower K⟮t⟯ y a
  have : FiniteDimensional K⟮t⟯ B := Module.Finite.of_fg
    (Submodule.fg_span (Set.finite_range _))
  have hs : y ∈ stabilizer B := stable_of_basis (fixed_tower hy)
  have ht : t ∈ stabilizer B := fixed_base (B:=B) (IntermediateField.mem_adjoin_simple_self _ _)
  have he := hg _ (hi _ hs ht)
  refine top_unique (fun x _ => ?_)
  have hx : Stable B x := show x ∈ stabilizer B from by rw [he];exact Set.mem_univ _
  simpa only [mul_one] using hx 1 (one_tower ha)


end
end Koala7059.Spring

end SpringRise7059

section SpringStair7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

variable {a j i k : ℕ}

def stair (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => i / j + 1

def wide (j d a : ℕ) := ∑ i ∈ range a, (d+1-stair j i)

lemma stair_bounds (hj : 0 < j) (hi : i ≤ j*d) :
    i ≤ j*stair j i ∧ stair j i ≤ d := by
  cases i with
  | zero => simp [stair]
  | succ i =>
    rw [stair]
    exact ⟨Nat.succ_le_of_lt (by
      rw [Nat.mul_comm,←Nat.div_lt_iff_lt_mul hj];omega),
        Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hj).mpr (by rw [Nat.mul_comm];exact hi))⟩

lemma stair_mono (h : i ≤ k) : stair j i ≤ stair j k := by
  cases i with
  | zero => simp [stair]
  | succ i =>
    cases k with
    | zero => omega
    | succ k => exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

lemma wide_step : wide j d (a+1) = wide j d a + (d+1-stair j a) :=
  Finset.sum_range_succ _ _

lemma wide_avg (h : a ≤ k) : a * wide j d k ≤ k * wide j d a := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hl : a*(d+1-stair j k) ≤ wide j d a := by
      have he : a*(d+1-stair j k) = ∑ _i ∈ range a, (d+1-stair j k) := by simp
      rw [he]
      exact Finset.sum_le_sum (fun _ hi => Nat.sub_le_sub_left
        (stair_mono ((mem_range.mp hi).le.trans hk)) _)
    rw [wide_step,mul_add,Nat.succ_mul]
    exact Nat.add_le_add ih hl

lemma div_step (hj : 0 < j) (i : ℕ) :
    (i+1)/j = i/j ∨ ((i+1)/j = i/j+1 ∧ i+1 = j*(i/j+1)) := by
  have h₁ := Nat.div_le_div_right (show i ≤ i+1 by omega) (c:=j)
  have h₂ := Nat.div_le_div_right (show i+1 ≤ i+j by omega) (c:=j)
  rw [Nat.add_div_right _ hj] at h₂
  rcases eq_or_ne ((i+1)/j) (i/j) with he|he
  · exact .inl he
  have h : (i+1)/j = i/j+1 := by omega
  have hm := Nat.div_mul_le_self (i+1) j
  rw [h,Nat.mul_comm] at hm
  have hlt : i < j*(i/j+1) := by
    rw [Nat.mul_comm,←Nat.div_lt_iff_lt_mul hj];omega
  exact .inr ⟨h,by omega⟩

lemma wide_closed (hj : 0 < j) (ha : a ≤ j*d) :
    2*wide j d (a+1) + 2*(a/j+1)*a =
    2*(a+1)*(d+1) + j*(a/j)*(a/j+1) := by
  induction a with
  | zero => simp [wide,stair]
  | succ a ih =>
    specialize ih (by omega)
    have hs : a/j+1 ≤ d := (stair_bounds hj ha).2
    rw [wide_step,stair]
    have h := Nat.sub_add_cancel (show a / j + 1 ≤ d+1 by omega)
    rcases div_step hj a with he|⟨he,hh⟩
    · rw [he]
      nlinarith only [ih,h]
    · rw [he]
      nlinarith only [ih,h,hh]


end
end Koala7059.Spring

end SpringStair7059

section SpringFloor7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {V U W : Submodule K E} {x y t : E} {m d n : ℕ}

variable {a b j k : ℕ}

/-- Twice the number of independent slots for a generators of successive costs. -/
def twice (j d a : ℕ) :=
  let x := a-1
  let s := x/j
  2*a*(d+1) + j*s*(s+1) - 2*(s+1)*x

lemma twice_val (hj : 0 < j) (ha : a ≤ j*d+1) : twice j d a = 2*wide j d a := by
  cases a with
  | zero => simp [twice,wide]
  | succ a =>
    unfold twice
    simp only [Nat.succ_sub_one]
    rw [←wide_closed hj (by omega),Nat.add_sub_cancel]

structure Estimate (j b m n d k : ℕ) : Prop where
  pos : 0 < j
  lo : 0 < k
  long : k ≤ j*d
  space : 2*n < (d+1)*(j*d+2)
  high : 2*n < twice j d (k+1)
  low : 2*b*k < m*twice j d k

lemma Estimate.fence (h : Estimate j b m n d k) (ha : 0 < a) (hk : a ≤ k) :
    b*a < m * wide j d a := by
  have hu := h.low
  rw [twice_val h.pos (h.long.trans (Nat.le_succ _))] at hu
  have h₁ := Nat.mul_lt_mul_of_pos_left hu ha
  have h₂ := Nat.mul_le_mul_left (2*m) (wide_avg (j:=j) (d:=d) hk)
  apply lt_of_mul_lt_mul_left (a:=2*k)
  · nlinarith only [h₁,h₂]
  · exact Nat.zero_le _

theorem room_lower (hV : V.FG) (hr : Strip V y j) (hj : 0 < j) (ht : t ∈ V)
    (hn : Free K t (d+1)) (ha : a ≤ j*d+1) (hy : Free K⟮t⟯ y a) :
    wide j d a ≤ size V d := by
  let x : K⟮t⟯ := ⟨t,IntermediateField.mem_adjoin_simple_self K t⟩
  have hm (i : Fin a) (l : ℕ) (hl : l < d+1-stair j i.val) :
      x^l • y^i.val ∈ V^d := by
    change ((↑(x^l) : E)*y^i.val) ∈ V^d
    rw [IntermediateField.coe_pow]
    have hs := stair_bounds hj (show i.val ≤ j*d by omega)
    apply higher hr.one (show l+stair j i.val ≤ d by omega)
    rw [pow_add]
    exact Submodule.mul_mem_mul (V.pow_mem_pow ht l) (hr.mem hs.1)
  have hh := tiers_bound (N:=fun i : Fin a => d+1-stair j i.val) (w:=fun _ k => x^k)
    (hV.pow d) hy (fun _ => hn.lift x rfl (Nat.sub_le ..)) hm
  rwa [Fin.sum_univ_eq_sum_range (fun i => d+1-stair j i)] at hh


end
end Koala7059.Spring

end SpringFloor7059

section SpringCount7059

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
variable {a b j k p : ℕ} [Infinite K]

theorem count_bound [CharP K p] (hp : Nat.Prime p) (hd : d < p)
    (h : Estimate j b m n d k) (hv : V.FG) (hg : Generates V)
    (hr : Strip V y j) (hf : Free K y (j*d+1))
    (hm : 0 < m) (ha : 0 < a) (hn : a ≤ n) (hu : Rise V b (m*a)) :
    a < size V d := by
  by_contra! hh
  have hs := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hh.trans hn)) h.space
  obtain ⟨hfd,hdeg⟩ := small_degree hv hg hr hf hs
  have : CharP K⟮y⟯ p := charP_of_injective_algebraMap (algebraMap K K⟮y⟯).injective p
  have : Algebra.IsSeparable K⟮y⟯ E :=
    Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char hp (hdeg.trans_lt hd)
  have : Finite (IntermediateField K⟮y⟯ E) :=
    Field.finite_intermediateField_of_exists_primitive_element _ _ (Field.exists_primitive_element _ _)
  obtain ⟨t,ht,hi⟩ := normal (z:=y) hv
  rw [sup_eq_right.mpr (Submodule.one_le.mpr hr.one)] at ht hi
  have ht' : t ∈ V := ht.1 (in_line t)
  have ht0 := hu.free (Nat.mul_pos hm ha) hv hr.one ht (d+1)
  have hno : ¬Free K⟮t⟯ y (k+1) := by
    intro he
    have hl := room_lower hv hr h.pos ht' ht0 (Nat.succ_le_succ h.long) he
    have h₀ := h.high
    rw [twice_val h.pos (Nat.succ_le_succ h.long)] at h₀
    omega
  obtain ⟨r,hk,hr',he,hy⟩ := first_dep hno
  have he' := complete_power hg hi hr' hy
  have hle := hu.deg hv hr.one ht (fun i : Fin r => y^i.val) he'
  rw [Fintype.card_fin] at hle
  have hh' := room_lower hv hr h.pos ht' ht0 (hk.le.trans (Nat.succ_le_succ h.long)) he
  exact (h.fence hr' (Nat.le_of_lt_succ hk)).not_ge ((Nat.mul_le_mul_left m (hh'.trans hh)).trans hle)


end
end Koala7059.Spring

end SpringCount7059

section SpringDimension7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField


open Koala7054 Koala7054.Slim Koala7054.Slim.Wide
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z p7000)
open Koala7014.Bezout4Cap
open MvPolynomial
variable {r j b m n d k : ℕ} {I P : Ideal Poly3Z} {c x : Cap4}
    {φ : Wider r →ₐ[RatZ] Poly3Z}

variable {J : Ideal (Wider r)}

lemma qterm (J : Ideal (Wider r)) (a : Fin r →₀ ℕ) (k : RatZ) :
    ∀ d, (monomial a k).totalDegree ≤ d →
      Ideal.Quotient.mk J (monomial a k) ∈ quotientDegreeLE J 1 ^ d := by
  have h1 : 1 ∈ quotientDegreeLE J 1 := mem_quotientDegreeLE.mpr ⟨1,by simp,map_one _⟩
  refine MvPolynomial.induction_on_monomial
    (motive:=fun p : Wider r => ∀ d, p.totalDegree ≤ d →
      Ideal.Quotient.mk J p ∈ quotientDegreeLE J 1 ^ d) ?_ ?_ a k
  · intro z d _
    have hs : (1 : Submodule RatZ (Wider r ⧸ J)) ≤ quotientDegreeLE J 1 ^ d :=
      one_le_pow₀ (Submodule.one_le.mpr h1)
    exact hs (Submodule.mem_one.mpr ⟨z,rfl⟩)
  · intro p i ih d hd
    by_cases hp : p = 0
    · simp [hp]
    rw [totalDegree_mul_of_isDomain hp (X_ne_zero i),totalDegree_X] at hd
    cases d with
    | zero => omega
    | succ d =>
      rw [map_mul,pow_succ (quotientDegreeLE J 1)]
      exact Submodule.mul_mem_mul (ih d (by omega))
        (mem_quotientDegreeLE.mpr ⟨MvPolynomial.X i,by simp,rfl⟩)

lemma quotient_step (J : Ideal (Wider r)) (n : ℕ) :
    quotientDegreeLE J 1 ^ n ≤ quotientDegreeLE J n := by
  induction n with
  | zero =>
    rw [pow_zero (quotientDegreeLE J 1),Submodule.one_le]
    exact mem_quotientDegreeLE.mpr ⟨1,by simp,map_one _⟩
  | succ n ih =>
    rw [pow_succ (quotientDegreeLE J 1)]
    apply (mul_le_mul_left ih _).trans
    apply Submodule.mul_le.mpr
    intro y hy z hz
    obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hy
    obtain ⟨q,hq,rfl⟩ := mem_quotientDegreeLE.mp hz
    exact mem_quotientDegreeLE.mpr
      ⟨p*q,(totalDegree_mul ..).trans (Nat.add_le_add hp hq),map_mul _ _ _⟩

theorem quotient_powers (J : Ideal (Wider r)) (n : ℕ) :
    quotientDegreeLE J 1 ^ n = quotientDegreeLE J n := by
  refine le_antisymm (quotient_step J n) ?_
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hy
  rw [as_sum p,map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    qterm J a _ n ((totalDegree_monomial_le a _).trans ((le_totalDegree ha).trans hp))

variable {E : Type*} [Field E] [Algebra RatZ E]
    {e : (Wider r ⧸ J) →ₐ[RatZ] E}

abbrev base (e : (Wider r ⧸ J) →ₐ[RatZ] E) :=
  Submodule.map e.toLinearMap (quotientDegreeLE J 1)

lemma base_fg (e : (Wider r ⧸ J) →ₐ[RatZ] E) : (base e).FG :=
  (Module.Finite.iff_fg.mp inferInstance).map _

lemma base_size (he : Function.Injective e) (d : ℕ) :
    size (base e) d = affineHilbertFunction J d := by
  unfold size base affineHilbertFunction
  rw [←Submodule.map_pow,quotient_powers]
  let u := (e.toLinearMap).domRestrict (quotientDegreeLE J d)
  have hu : Function.Injective u := fun a b h => Subtype.ext (he h)
  rw [←LinearMap.finrank_range_of_inj hu]
  have he' : Submodule.map e.toLinearMap (quotientDegreeLE J d) = u.range := by
    ext z
    exact ⟨fun ⟨x,hx,hy⟩ => ⟨⟨x,hx⟩,hy⟩,fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩⟩
  rw [he']


end
end Koala7059.Spring

end SpringDimension7059

section SpringAxis7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField


open Koala7054 Koala7054.Slim Koala7054.Slim.Wide
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z p7000)
open Koala7014.Bezout4Cap
open MvPolynomial
variable {r j b m n d k : ℕ} {I P : Ideal Poly3Z} {c x : Cap4}
    {φ : Wider r →ₐ[RatZ] Poly3Z}

abbrev axis : Poly3Z := MvPolynomial.X 0
abbrev alone (P : Ideal Poly3Z) (n : ℕ) :=
  ∀ f ∈ room (Slim.box n 0), f ∈ P → f = 0

lemma axis_mem {i a t : ℕ} (hi : i ≤ a) :
    axis^i ∈ room (Slim.box a t) := by
  rw [Slim.mem_box,idx_le,axis,totalDegree_X_pow,support_X_pow]
  refine ⟨hi,fun r hr => ?_⟩
  obtain rfl := Finset.mem_singleton.mp hr
  simp

lemma axis_one (h : Chart (Slim.box j 2) φ) (i : ℕ) (hi : i ≤ j) :
    ∃ a : Wider r, a.totalDegree ≤ 1 ∧ φ a = axis^i :=
  h.pre (by simpa [scaleCap4] using (axis_mem (t:=2) hi))

lemma axis_zero {g : Fin (n+1) → RatZ}
    (h : ∑ i, g i • axis^i.val = 0) (i : Fin (n+1)) : g i = 0 := by
  have hh := congrArg (fun f : Poly3Z => f.coeff (Finsupp.single 0 i.val)) h
  rw [MvPolynomial.coeff_sum,Finset.sum_eq_single i] at hh
  · simpa [axis,coeff_X_pow] using hh
  · intro l _ hl
    have hne : Finsupp.single (0:Fin 3) l.val ≠ Finsupp.single 0 i.val := by
      intro he
      exact hl (Fin.ext (by simpa using DFunLike.congr_fun he (0:Fin 3)))
    simp [axis,coeff_X_pow,hne]
  · simp

variable {E : Type*} [Field E] [Algebra RatZ E] {e : (Wider r ⧸ pull φ I) →ₐ[RatZ] E}
  {a : Wider r}

lemma axis_free (he : Function.Injective e) (hl : I ≤ P) (h : alone P n)
    (ha : φ a = axis) :
    Free RatZ (e (Ideal.Quotient.mk (pull φ I) a)) (n+1) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let f := ∑ i, g i • a^i.val
  have hm : f ∈ pull φ I := by
    have hz : e (Ideal.Quotient.mkₐ RatZ (pull φ I) f) = 0 := by
      simp only [f,map_sum,map_smul,map_pow]
      exact hg
    exact Ideal.Quotient.eq_zero_iff_mem.mp (he (hz.trans (map_zero e).symm))
  have hh : φ f ∈ P := hl hm
  have h1 : φ f = ∑ i, g i • axis^i.val := by simp only [f,map_sum,map_smul,map_pow,ha]
  rw [h1] at hh
  exact axis_zero (h _ (Submodule.sum_mem _ (fun l _ =>
    Submodule.smul_mem _ _ (axis_mem (Nat.le_of_lt_succ l.isLt)))) hh) i

lemma axis_strip (h : Chart (Slim.box j 2) φ) (ha : φ a = axis) :
    Strip (base e) (e (Ideal.Quotient.mk (pull φ I) a)) j := by
  intro i hi
  rw [←map_pow,←map_pow]
  refine ⟨_,mem_quotientDegreeLE.mpr ?_,rfl⟩
  obtain ⟨q,hq,he⟩ := axis_one h i hi
  refine ⟨q,hq,?_⟩
  apply sub_eq_zero.mp
  rw [←map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change φ (q-a^i) ∈ I
  rw [map_sub,map_pow,ha,he,sub_self]
  exact Ideal.zero_mem _


end
end Koala7059.Spring

end SpringAxis7059

section SpringChart7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField


open Koala7054 Koala7054.Slim Koala7054.Slim.Wide
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z p7000)
open Koala7014.Bezout4Cap
open MvPolynomial
variable {r j b m n d k : ℕ} {I P : Ideal Poly3Z} {c x : Cap4}
    {φ : Wider r →ₐ[RatZ] Poly3Z}

variable {J Q : Ideal (Wider r)}
    {E : Type*} [Field E] [Algebra RatZ E] {e : (Wider r ⧸ J) →ₐ[RatZ] E}

lemma base_generate (he : ∀ z, ∃ x y, e x / e y = z) :
    Generates (base e) := by
  intro L hl
  have he' (x : Wider r ⧸ J) : e x ∈ L := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C z =>
      change e (algebraMap RatZ (Wider r ⧸ J) z) ∈ L
      rw [e.commutes];exact L.algebraMap_mem _
    | add a b ha hb =>
      rw [map_add,map_add]
      exact L.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul,map_mul]
      exact L.mul_mem ha (hl ⟨_,mem_quotientDegreeLE.mpr
        ⟨MvPolynomial.X i,by simp,rfl⟩,rfl⟩)
  apply top_unique
  intro z _
  obtain ⟨x,y,rfl⟩ := he z
  exact L.div_mem (he' x) (he' y)

lemma base_rise [Module.Finite RatZ (Wider r ⧸ Q)] (he : Function.Injective e)
    (hQ : Q.IsMaximal) (hJ : J.IsPrime) (hl : J < Q)
    {q : Wider r} (hq : q ∉ J) (hq' : q ∈ J ⊔ Q^m) (hc : q.totalDegree ≤ b) :
    Rise (base e) b (m*finrank RatZ (Wider r ⧸ Q)) := by
  let T := J ⊔ Q^m
  have : Module.Finite RatZ (Wider r ⧸ T) := finite_thick (show Q^m ≤ T from le_sup_right)
  have h₀ := thick_mass (k:=RatZ) hQ hJ hl m
  obtain ⟨a,ha⟩ := exists_affineHilbertFunction_eq_finrank T
  refine ⟨a, fun i => ?_⟩
  rw [base_size he]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul,Nat.succ_mul,show i*b+b+a = i*b+a+b by omega]
    have hh := principalCut_affineHilbertFunction_add_le_of_isPrime hJ hq hc
      (show b ≤ i*b+a+b by omega)
    rw [Nat.add_sub_cancel] at hh
    have ht := affineHilbertFunction_anti
      (sup_le (show J ≤ T from le_sup_left)
        ((Ideal.span_singleton_le_iff_mem _).mpr hq')) (i*b+a+b)
    rw [ha _ (by omega)] at ht
    unfold T at ht
    have hle := h₀.trans ht
    omega


end
end Koala7059.Spring

end SpringChart7059

section SpringBridge7059

set_option maxHeartbeats 760000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala7059.Spring
noncomputable section
open Finset Module
open scoped Pointwise Classical IntermediateField


open Koala7054 Koala7054.Slim Koala7054.Slim.Wide
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z p7000)
open Koala7014.Bezout4Cap
open MvPolynomial
variable {r j b m n d k : ℕ} {I P : Ideal Poly3Z} {c x : Cap4}
    {φ : Wider r →ₐ[RatZ] Poly3Z}

open Koala7000.IsolatedJet22J (BaseField)
local instance : Infinite RatZ :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial BaseField) RatZ)
local instance : CharP RatZ p7000 := Bezoutian3Cap7000.charP_ratZ

theorem stair_height [Module.Finite RatZ (Poly3Z ⧸ P)]
    (ha : Chart (Slim.box j 2) φ) (hu : leCap4 unitCap4 (Slim.box j 2))
    (h : Estimate j b m n d k) (hd : d < p7000) (hm : 0 < m) (hy : alone P (j*d))
    (hp : P.IsMaximal) (hn : finrank RatZ (Poly3Z ⧸ P) ≤ n)
    (hi : I.IsPrime) (hl : I < P)
    {f : Poly3Z} (h₁ : f ∉ I) (h₂ : f ∈ I ⊔ P^m)
    (hf : f ∈ room (scaleCap4 b (Slim.box j 2))) :
    finrank RatZ (Poly3Z ⧸ P) < affineHilbertFunction (pull φ I) d := by
  obtain ⟨q,hq,rfl⟩ := ha.pre hf
  have hs := ha.full hu
  obtain ⟨u⟩ := pull_eq hs P
  let e := u.toLinearEquiv
  have : Module.Finite RatZ (Wider r ⧸ pull φ P) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hph : (pull φ P).IsMaximal := Ideal.comap_isMaximal_of_surjective _ hs
  have ht : q ∈ pull φ I ⊔ (pull φ P)^m := by rw [←pull_high hs]; exact h₂
  rw [←e.finrank_eq] at hn ⊢
  have hpr : (pull φ I).IsPrime := hi.comap _
  let A := Wider r ⧸ pull φ I
  let E := FractionRing A
  let w := IsScalarTower.toAlgHom RatZ A E
  have hw : Function.Injective w := IsFractionRing.injective A E
  have h₀ : 0 < finrank RatZ (Wider r ⧸ pull φ P) := by
    have := Ideal.Quotient.nontrivial_iff.mpr hph.ne_top
    exact Module.finrank_pos
  have he : ∀ z, ∃ x y, w x / w y = z := by
    intro z
    obtain ⟨x,y,_,he⟩ := IsFractionRing.div_surjective A z
    exact ⟨x,y,he⟩
  obtain ⟨a,ha'⟩ := hs axis
  rw [←base_size hw]
  exact count_bound Bezoutian3Cap7000.prime_p7000 hd h
    (base_fg w) (base_generate he) (axis_strip ha ha') (axis_free hw hl.le hy ha') hm h₀ hn
    (base_rise hw hph hpr (pull_lt hs hl) h₁ ht hq)

theorem cover [Module.Finite RatZ (Poly3Z ⧸ P)] (hj : 2 ≤ j)
    (h : Estimate j b m n d k) (hd : d < p7000) (hm : 0 < m) (hy : alone P (j*d))
    (hp : P.IsMaximal) (hn : finrank RatZ (Poly3Z ⧸ P) ≤ n)
    (hx : leCap4 (scaleCap4 d (Slim.box j 2)) x)
    (hs : ∀ I : Ideal Poly3Z, I.IsPrime → I < P →
        ∃ q : Poly3Z, q ∉ I ∧ q ∈ P^m ∧ q ∈ room (scaleCap4 b (Slim.box j 2))) : Cover x P := by
  obtain ⟨r,ψ,ha⟩ := charts (chamber_box hj)
  have hu : leCap4 unitCap4 (Slim.box j 2) := by simp [leCap4,unitCap4,Slim.box];omega
  intro I hi hl
  by_contra! hr
  obtain ⟨q,hq,hq',hd'⟩ := hs I hi hl
  exact (stair_height ha hu h hd hm hy hp hn hi hl hq
    (Ideal.mem_sup_right hq') hd').not_ge (ha.small hl.le hr hx)


end
end Koala7059.Spring

end SpringBridge7059
