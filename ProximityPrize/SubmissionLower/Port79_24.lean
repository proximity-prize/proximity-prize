import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The filtration and proper-cut part of the low-window argument.
Lengths use the local rings of the original algebra. Each prime
is counted once with its localized length before any base extension.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Koala6979.Part24
open scoped ENat Classical
noncomputable section

variable {k R:Type*} [Field k] [CommRing R] [Algebra k R]

abbrev cut (J:Ideal R) (a:R):Ideal R:=J ⊔ Ideal.span {a}

def lengthAt (J:Ideal R) (p:PrimeSpectrum R):ℕ∞ :=
  let A:=Localization.AtPrime p.asIdeal
  Module.length A (A ⧸ J.map (algebraMap R A))

private theorem lengthAt_top (p:PrimeSpectrum R):lengthAt (⊤ :Ideal R) p = 0:=by
  let L:=Localization.AtPrime p.asIdeal
  change Module.length L (L ⧸ (⊤ :Ideal R).map (algebraMap R L)) = 0
  rw [Ideal.map_top]
  exact Module.length_eq_zero

/-- The degree slice in the affine quotient, with the induced filtration. -/
abbrev image (J:Ideal R) (V:Submodule k R):Submodule k (R ⧸ J):=
  V.map (Ideal.Quotient.mkₐ k J).toLinearMap

abbrev rank (J:Ideal R) (V:Submodule k R):ℕ:=Module.finrank k (image J V)

def Fits (F:ℕ → Submodule k R) (a:R) (c:ℕ):Prop:=
  ∀ n,∀ x ∈ F n,x * a ∈ F (n + c)

structure Filtration (F:ℕ → Submodule k R):Prop where
  finite: ∀ n,Module.Finite k (F n)
  mono:Monotone F
  shift: ∀ a:R,∃ c,Fits F a c

section Cyclic

variable {A:Type*} [CommRing A] [Algebra A R]
variable {J Q:Ideal R} {a:R}

/-- The cyclic subquotient map. Its source may have a different ideal
from its target, which also handles the layers of a power of a cut. -/
private def cyclic (h: ∀ x,x * a ∈ J ↔ x ∈ Q): (R ⧸ Q) →ₗ[A] R ⧸ J:=
  (Q.restrictScalars A).liftQ
    ((Ideal.Quotient.mkₐ A J).toLinearMap ∘ₗ LinearMap.mulRight A a)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr ((h x).mpr hx))

private theorem cyclic_inj (h: ∀ x,x * a ∈ J ↔ x ∈ Q) :
    Function.Injective (cyclic (A:=A) h):=by
  apply LinearMap.ker_eq_bot.mp
  ext z
  obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z
  rw [LinearMap.mem_ker,Submodule.mem_bot]
  change Ideal.Quotient.mk J (x * a) = 0 ↔ Ideal.Quotient.mk Q x = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,h]

private theorem cyclic_length (h: ∀ x,x * a ∈ J ↔ x ∈ Q) :
    Module.length R (R ⧸ J) =
      Module.length R (R ⧸ Q) + Module.length R (R ⧸ cut J a):=by
  let π:= (Ideal.Quotient.factorₐ R (show J ≤ cut J a from le_sup_left)).toLinearMap
  refine Module.length_eq_add_of_exact (cyclic (A:=R) h) π (cyclic_inj h)
    (Ideal.Quotient.factor_surjective le_sup_left) ?_
  intro z
  obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk (cut J a) x = 0 ↔
    Ideal.Quotient.mk J x ∈ LinearMap.range (cyclic (A:=R) h)
  rw [Ideal.Quotient.eq_zero_iff_mem,cut,sup_comm,Ideal.mem_span_singleton_sup]
  constructor
  · rintro ⟨y,b,hb,rfl⟩
    refine ⟨Ideal.Quotient.mk Q y,?_⟩
    change Ideal.Quotient.mk J (y * a) = _
    rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero]
  · rintro ⟨v,hv⟩
    obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective v
    change Ideal.Quotient.mk J (y * a) = Ideal.Quotient.mk J x at hv
    exact ⟨y,x - y * a,Ideal.Quotient.eq.mp hv.symm,add_sub_cancel _ _⟩

private theorem local_add (h: ∀ x,x * a ∈ J ↔ x ∈ Q) (p:PrimeSpectrum R) :
    lengthAt J p = lengthAt Q p + lengthAt (cut J a) p:=by
  let L:=Localization.AtPrime p.asIdeal
  let f:R →+* L:=algebraMap R L
  have hf (z:L):z * f a ∈ J.map f ↔ z ∈ Q.map f:=by
    obtain ⟨x,s,rfl⟩:=IsLocalization.exists_mk'_eq p.asIdeal.primeCompl z
    dsimp only [f]
    rw [← IsLocalization.mk'_one (M:=p.asIdeal.primeCompl) L a,
      ← IsLocalization.mk'_mul,IsLocalization.mk'_mem_map_algebraMap_iff,
      IsLocalization.mk'_mem_map_algebraMap_iff]
    simp only [← mul_assoc,h]
  change Module.length L (L ⧸ J.map f) =
    Module.length L (L ⧸ Q.map f) + Module.length L (L ⧸ (J ⊔ Ideal.span {a}).map f)
  rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton]
  exact cyclic_length hf

/-- The colon test is local to the source slice. Only equality for the
rank difference needs division of all elements of the target kernel. -/
theorem slice_rank {V W:Submodule k R} (hv:Module.Finite k V) (hw:Module.Finite k W)
    {K:Ideal R} (hle:J ≤ K) (ha:a ∈ K)
    (h: ∀ x ∈ V,x * a ∈ J ↔ x ∈ Q) (hVW: ∀ x ∈ V,x * a ∈ W) :
    rank K W + rank Q V ≤ rank J W ∧
    ((∀ y ∈ W,y ∈ K → ∃ x ∈ V,x * a - y ∈ J) →
      rank K W + rank Q V = rank J W):=by
  let _:=hw
  let _:Module.Finite k (image J W):=Module.Finite.map _ _
  let _:=hv
  let π:= (Ideal.Quotient.factorₐ k hle).toLinearMap.domRestrict (image J W)
  have hr:LinearMap.range π = image K W:=by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨x,hx,he⟩:=Submodule.mem_map.mp y.property
      refine Submodule.mem_map.mpr ⟨x,hx,?_⟩
      change Ideal.Quotient.mk K x = Ideal.Quotient.factor hle y.val
      rw [← he]
      rfl
    · intro hz
      obtain ⟨x,hx,rfl⟩:=Submodule.mem_map.mp hz
      exact ⟨⟨Ideal.Quotient.mk J x,Submodule.mem_map.mpr ⟨x,hx,rfl⟩⟩,rfl⟩
  let src:= (Ideal.Quotient.mkₐ k Q).toLinearMap.domRestrict V
  let μ:= (((Ideal.Quotient.mkₐ k J).toLinearMap.comp (LinearMap.mulRight k a)).domRestrict
    V).codRestrict (image J W) (fun x => Submodule.mem_map.mpr ⟨x.val * a,hVW _ x.property,rfl⟩)
  have hk:LinearMap.ker μ = LinearMap.ker src:=by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro hx
      have hz:Ideal.Quotient.mk J (x.val * a) = 0:=congrArg Subtype.val hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h _ x.property).mp
        (Ideal.Quotient.eq_zero_iff_mem.mp hz))
    · intro hx
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
        ((h _ x.property).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hx)))
  have hμ:LinearMap.range μ ≤ LinearMap.ker π:=by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk K (x.val * a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (K.mul_mem_left x.val ha)
  have h₁:=μ.finrank_range_add_finrank_ker
  have h₂:=src.finrank_range_add_finrank_ker
  rw [hk] at h₁
  have he:=Nat.add_right_cancel (h₁.trans h₂.symm)
  dsimp only [src] at he
  rw [LinearMap.range_domRestrict] at he
  have ht:=π.finrank_range_add_finrank_ker
  rw [hr] at ht
  change Module.finrank k (LinearMap.range μ) = rank Q V at he
  rw [← he]
  refine ⟨(Nat.add_le_add_left (Submodule.finrank_mono hμ) _).trans_eq ht,?_⟩
  intro hdiv
  have heq:LinearMap.range μ = LinearMap.ker π:=by
    refine le_antisymm hμ ?_
    intro z hz
    obtain ⟨y,hy,he⟩:=Submodule.mem_map.mp z.property
    have hz' :Ideal.Quotient.factor hle z.val = 0:=LinearMap.mem_ker.mp hz
    rw [← he] at hz'
    have hyK:y ∈ K:=Ideal.Quotient.eq_zero_iff_mem.mp hz'
    obtain ⟨x,hx,hxy⟩:=hdiv y hy hyK
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change Ideal.Quotient.mk J (x * a) = z.val
    rw [← he]
    exact Ideal.Quotient.eq.mpr hxy
  rw [heq]
  exact ht

theorem rank_step {V W:Submodule k R} (hv:Module.Finite k V) (hw:Module.Finite k W)
    {K:Ideal R} (hle:J ≤ K) (ha:a ∈ K)
    (h: ∀ x,x * a ∈ J ↔ x ∈ Q) (hVW: ∀ x ∈ V,x * a ∈ W) :
    rank K W + rank Q V ≤ rank J W:=
  (slice_rank hv hw hle ha (fun x _ => h x) hVW).1

end Cyclic

section Filtration

variable {F:ℕ → Submodule k R}

theorem rank_mono {V W:Submodule k R} (J:Ideal R)
    (hw:Module.Finite k W) (hle:V ≤ W):rank J V ≤ rank J W:=by
  let _:=hw
  let _:Module.Finite k (image J W):=Module.Finite.map _ _
  exact Submodule.finrank_mono (show image J V ≤ image J W from Submodule.map_mono hle)

private theorem prime_step [IsNoetherianRing R] {J:Ideal R} (hJ:J ≠ ⊤) :
    ∃ (a:R) (q:PrimeSpectrum R),J < cut J a ∧ ∀ x,x * a ∈ J ↔ x ∈ q.asIdeal:=by
  let _:=Ideal.Quotient.nontrivial_iff.mpr hJ
  obtain ⟨Q,hQ,_⟩:=exists_le_isAssociatedPrime_of_isNoetherianRing R
    (1:R ⧸ J) one_ne_zero
  obtain ⟨hp,z,hz⟩:=isAssociatedPrime_iff.mp hQ
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective z
  have h (x:R):x * a ∈ J ↔ x ∈ Q:=by
    rw [hz,Submodule.mem_colon_singleton,Submodule.mem_bot]
    change x * a ∈ J ↔ Ideal.Quotient.mk J (x * a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  refine ⟨a,⟨Q,hp⟩,lt_of_le_of_ne le_sup_left ?_,h⟩
  intro he
  have ha:a ∈ J:=he.ge (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
  exact hp.ne_top (Q.eq_top_of_isUnit_mem ((h 1).mp (by rwa [one_mul])) isUnit_one)

private theorem local_indicator {B:Ideal R} {p q:PrimeSpectrum R}
    (hp:B.IsMinimalPrime p.asIdeal) (hq:B ≤ q.asIdeal) :
    lengthAt q.asIdeal p = ((if q = p then 1 else 0:ℕ):ℕ∞):=by
  classical
  let L:=Localization.AtPrime p.asIdeal
  let f:R →+* L:=algebraMap R L
  change Module.length L (L ⧸ q.asIdeal.map f) = _
  by_cases he:q = p
  · subst q
    rw [ite_eq_left rfl,Nat.cast_one,
      show p.asIdeal.map f = IsLocalRing.maximalIdeal L from Localization.AtPrime.map_eq_maximalIdeal]
    let _:IsSimpleModule L (L ⧸ IsLocalRing.maximalIdeal L):=
      isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal L).1
    exact Module.length_eq_one _ _
  · have hn: ¬ q.asIdeal ≤ p.asIdeal:=fun hl =>
      he (PrimeSpectrum.ext (hl.antisymm (hp.2 ⟨q.isPrime,hq⟩ hl)))
    obtain ⟨s,hs,hsp⟩:=Set.not_subset.mp hn
    have ht:q.asIdeal.map f = ⊤ :=
      (q.asIdeal.map f).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem f hs)
        (IsLocalization.map_units L (⟨s,hsp⟩:p.asIdeal.primeCompl))
    rw [ite_eq_right he,Nat.cast_zero,ht]
    exact Module.length_eq_zero

/-- One shift works for the whole cycle and all scales, including scale zero.
No Hilbert polynomial, grading, or equidimensionality is required. -/
theorem prime_filtration [IsNoetherianRing R] (hf:Filtration F)
    (B:Ideal R) (S:Finset (PrimeSpectrum R))
    (hmin: ∀ p ∈ S,B.IsMinimalPrime p.asIdeal) :
    ∃ (m:PrimeSpectrum R → ℕ) (C:ℕ),
      (∀ p ∈ S,lengthAt B p = (m p:ℕ∞)) ∧
      ∀ n,∑ p ∈ S,m p * rank p.asIdeal (F n) ≤ rank B (F (n + C)):=by
  classical
  suffices ∀ J:Ideal R,B ≤ J → ∃ (m:PrimeSpectrum R → ℕ) (C:ℕ),
      (∀ p ∈ S,lengthAt J p = (m p:ℕ∞)) ∧
      ∀ n,∑ p ∈ S,m p * rank p.asIdeal (F n) ≤ rank J (F (n + C)) from
    this B le_rfl
  intro J
  induction J using WellFounded.induction (wellFounded_gt (α:=Ideal R)) with
  | h J ih =>
    intro hBJ
    by_cases hJ:J = ⊤
    · subst J
      refine ⟨fun _ => 0,0,?_,fun n => by simp⟩
      intro p _
      change lengthAt (⊤ :Ideal R) p = ((0:ℕ):ℕ∞)
      rw [Nat.cast_zero]
      exact lengthAt_top p
    obtain ⟨a,q,hJK,h⟩:=prime_step hJ
    obtain ⟨m,C,hm,hC⟩:=ih (cut J a) hJK (hBJ.trans hJK.le)
    obtain ⟨c,hc⟩:=hf.shift a
    have hq:B ≤ q.asIdeal:=fun x hx => (h x).mp (J.mul_mem_right a (hBJ hx))
    refine ⟨fun p => m p + (if q = p then 1 else 0),C + c,?_,?_⟩
    · intro p hp
      rw [local_add h p,local_indicator (hmin p hp) hq,hm p hp,Nat.cast_add,add_comm]
    intro n
    have hs: (∑ p ∈ S,(if q = p then 1 else 0) * rank p.asIdeal (F n)) ≤
        rank q.asIdeal (F n):=by
      by_cases hmem:q ∈ S
      · rw [Finset.sum_eq_single_of_mem q hmem,ite_eq_left rfl,one_mul]
        intro p _ hne
        rw [ite_eq_right (Ne.symm hne),zero_mul]
      · rw [Finset.sum_eq_zero]
        · exact Nat.zero_le _
        · intro p hp
          rw [ite_eq_right (show q ≠ p from fun e => hmem (e.symm ▸ hp)),zero_mul]
    have hw:=hf.finite (n + (C + c))
    have hK:=rank_mono (cut J a) hw (hf.mono (show n + C ≤ n + (C + c) by omega))
    have hmul (x:R) (hx:x ∈ F n):x * a ∈ F (n + (C + c)):=
      hf.mono (show n + c ≤ n + (C + c) by omega) (hc n x hx)
    simp only [add_mul,Finset.sum_add_distrib]
    exact (add_le_add ((hC n).trans hK) hs).trans
      (rank_step (hf.finite n) hw hJK.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)) h hmul)

/-- Keep any subcycle and any certified lower bounds on its lengths. -/
theorem weighted_shift [IsNoetherianRing R] (hf:Filtration F)
    (B:Ideal R) (S:Finset (PrimeSpectrum R)) (w:PrimeSpectrum R → ℕ)
    (hmin: ∀ p ∈ S,B.IsMinimalPrime p.asIdeal)
    (hlen: ∀ p ∈ S,(w p:ℕ∞) ≤ lengthAt B p) :
    ∃ C:ℕ,∀ n,∑ p ∈ S,w p * rank p.asIdeal (F n) ≤ rank B (F (n + C)):=by
  obtain ⟨m,C,hm,hC⟩:=prime_filtration hf B S hmin
  refine ⟨C,fun n => le_trans (Finset.sum_le_sum fun p hp => ?_) (hC n)⟩
  have h:w p ≤ m p:=Nat.cast_le.mp ((hlen p hp).trans_eq (hm p hp))
  exact Nat.mul_le_mul_right _ h

end Filtration

section Powers

variable {J:Ideal R} {a:R}

/-- Elementwise formulation of regularity modulo the parent ideal. -/
def Regular (J:Ideal R) (a:R):Prop:= ∀ x,x * a ∈ J ↔ x ∈ J

theorem regular_of_proper (hJ:J.IsPrime) (ha:a ∉ J):Regular J a:=
  fun _ => ⟨fun h => (hJ.mem_or_mem h).resolve_right ha,J.mul_mem_right _⟩

theorem Regular.pow (ha:Regular J a) (n:ℕ):Regular J (a ^ n):=by
  intro x
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← mul_assoc,ha (x * a ^ n),ih]

private theorem power_layer (ha:Regular J a) (n:ℕ) (x:R) :
    x * a ∈ cut J (a ^ (n + 1)) ↔ x ∈ cut J (a ^ n):=by
  unfold cut
  rw [sup_comm J,sup_comm J,Ideal.mem_span_singleton_sup,
    Ideal.mem_span_singleton_sup,pow_succ]
  constructor
  · rintro ⟨t,b,hb,he⟩
    refine ⟨t,x - t * a ^ n,(ha _).mp ?_,add_sub_cancel _ _⟩
    rw [sub_mul,mul_assoc,← he,add_sub_cancel_left]
    exact hb
  · rintro ⟨t,b,hb,rfl⟩
    exact ⟨t,b * a,J.mul_mem_right _ hb,by rw [add_mul,mul_assoc]⟩

/-- Taking a power multiplies the *whole* localized length, with no
assumption that the underlying divisor is reduced. -/
theorem length_cut_pow (ha:Regular J a) (n:ℕ) (p:PrimeSpectrum R) :
    lengthAt (cut J (a ^ n)) p = (n:ℕ∞) * lengthAt (cut J a) p:=by
  induction n with
  | zero =>
    have ht:cut J (1:R) = ⊤ := (cut J 1).eq_top_of_isUnit_mem
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self 1)) isUnit_one
    rw [pow_zero,ht,Nat.cast_zero,zero_mul]
    exact lengthAt_top p
  | succ n ih =>
    have he:cut (cut J (a ^ (n + 1))) a = cut J a:=by
      have hl:Ideal.span {a ^ (n + 1)} ≤ Ideal.span {a}:=
        (Ideal.span_singleton_le_iff_mem _).mpr (by
          rw [pow_succ]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a))
      unfold cut
      rw [sup_assoc,sup_eq_right.mpr hl]
    rw [local_add (power_layer ha n) p,he,ih,Nat.cast_succ,add_mul,one_mul]

theorem minimal_cut_pow {P:Ideal R} (h: (cut J a).IsMinimalPrime P)
    {n:ℕ} (hn:0 < n): (cut J (a ^ n)).IsMinimalPrime P:=by
  have ha:a ∈ P:=h.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
  refine ⟨⟨h.isPrime,sup_le (le_sup_left.trans h.le)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_of_mem P ha n (by omega)))⟩,?_⟩
  intro T hT hTP
  have ht:a ∈ T:=hT.1.mem_of_pow_mem n
    (hT.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  exact h.2 ⟨hT.1,sup_le (le_sup_left.trans hT.2)
    ((Ideal.span_singleton_le_iff_mem _).mpr ht)⟩ hTP

end Powers

section Growth

/- The two sides of the lower limit. Using inequalities instead of division
also handles scale zero. The upper test may use any cofinal subsequence. -/

def Lower (d:ℕ) (H:ℕ → ℕ) (A:ℝ):Prop:=
  ∀ t:ℝ,t < A → ∃ N:ℕ,∀ n ≥ N,t * (n:ℝ) ^ d ≤ d.factorial * (H n:ℝ)

def Upper (d:ℕ) (H:ℕ → ℕ) (B:ℝ):Prop:=
  ∀ t:ℝ,B < t → ∀ N:ℕ,∃ n ≥ N,(d.factorial:ℝ) * H n ≤ t * (n:ℝ) ^ d

variable {d:ℕ} {H G:ℕ → ℕ} {A B:ℝ}

theorem Lower.le (hl:Lower d H A) (hu:Upper d H B):A ≤ B:=by
  by_contra hnot
  obtain ⟨t,ht,ht'⟩:=exists_between (lt_of_not_ge hnot)
  obtain ⟨s,hs,hs'⟩:=exists_between ht
  obtain ⟨N,hN⟩:=hl t ht'
  obtain ⟨n,hn,hn'⟩:=hu s hs (N + 1)
  have hp: (0:ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
  exact (not_lt.mpr ((hN n (by omega)).trans hn')) (mul_lt_mul_of_pos_right hs' (pow_pos hp d))

private theorem power_gap (d:ℕ) {x y:ℝ} (hy:0 ≤ y) (hyx:y ≤ x) :
    x ^ (d + 1) ≤ y ^ (d + 1) + ((d:ℝ) + 1) * (x - y) * x ^ d:=by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁:=mul_le_mul_of_nonneg_right ih (hy.trans hyx)
    have h₂:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hyx (d+1)) (sub_nonneg.mpr hyx)
    rw [Nat.cast_succ]
    simp only [pow_succ] at h₁ h₂ ⊢
    ring_nf at h₁ h₂ ⊢
    linarith only [h₁,h₂]

/-- Remove a *fixed* offset without a loss in the leading coefficient. -/
theorem lower_of_shifted
    (h: ∀ t:ℝ,0 < t → t < A →
      ∃ C:ℕ,∀ n:ℕ,t * (n:ℝ) ^ d ≤ d.factorial * (H (n+C):ℝ)) :
    Lower d H A:=by
  intro t ht
  by_cases ht0:t ≤ 0
  · exact ⟨0,fun n _ => (mul_nonpos_of_nonpos_of_nonneg ht0 (by positivity)).trans
      (by positivity)⟩
  obtain ⟨u,htu,hu⟩:=exists_between ht
  have hu0:= (lt_of_not_ge ht0).trans htu
  obtain ⟨C,hC⟩:=h u hu0 hu
  obtain ⟨N,hN⟩:=exists_nat_gt (u * ((d:ℝ) + 1) * C / (u - t))
  refine ⟨N + C + 1,fun n hn => ?_⟩
  have hx: (0:ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
  have hcn:C ≤ n:=by omega
  have hy: ((n - C:ℕ):ℝ) ≤ n:=by exact_mod_cast Nat.sub_le n C
  have hgap:=power_gap d (Nat.cast_nonneg (α:=ℝ) (n-C)) hy
  have he: (n:ℝ) - ((n - C:ℕ):ℝ) = C:=by rw [Nat.cast_sub hcn]; ring
  rw [he] at hgap
  simp only [pow_succ] at hgap
  have hm:=mul_le_mul_of_nonneg_left hy (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (n-C)) d)
  have ha:=mul_le_mul_of_nonneg_left
    (hgap.trans (add_le_add hm le_rfl)) hu0.le
  have hb:=hC (n-C)
  rw [Nat.sub_add_cancel hcn] at hb
  have hc:= (div_lt_iff₀ (sub_pos.mpr htu)).mp
    (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast (show N ≤ n by omega)))
  apply le_of_mul_le_mul_right _ hx
  have hb' :=mul_le_mul_of_nonneg_right hb hx.le
  have hc' :=mul_lt_mul_of_pos_right hc (pow_pos hx d)
  ring_nf at ha hb' hc' ⊢
  linarith only [ha,hb',hc']

private theorem Lower.shifted (h:Lower d H A) {t:ℝ} (ht:0 < t) (htA:t < A) :
    ∃ C:ℕ,∀ n:ℕ,t * (n:ℝ) ^ d ≤ d.factorial * (H (n+C):ℝ):=by
  obtain ⟨C,hC⟩:=h t htA
  refine ⟨C,fun n => le_trans ?_ (hC _ (Nat.le_add_left C n))⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.le_add_right n C) _) ht.le

theorem Lower.transfer (hl:Lower d H A) {C:ℕ} (h: ∀ n,H n ≤ G (n+C)) :
    Lower d G A:=by
  apply lower_of_shifted
  intro t ht htA
  obtain ⟨D,hD⟩:=hl.shifted ht htA
  refine ⟨D + C,fun n => (hD n).trans ?_⟩
  rw [← Nat.add_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h (n+D)) (by positivity)

theorem Lower.add (hl:Lower d H A) (hr:Lower d G B) :
    Lower d (fun n => H n + G n) (A+B):=by
  intro t ht
  obtain ⟨N,hN⟩:=hl ((t+A-B)/2) (by linarith)
  obtain ⟨M,hM⟩:=hr ((t+B-A)/2) (by linarith)
  refine ⟨max N M,fun n hn => ?_⟩
  change t * (n:ℝ)^d ≤ (d.factorial:ℝ) * ((H n + G n:ℕ):ℝ)
  rw [Nat.cast_add]
  linarith only [hN n ((le_max_left _ _).trans hn),hM n ((le_max_right _ _).trans hn)]

private theorem lower_zero (d:ℕ):Lower d (fun _ => 0) 0:=by
  apply lower_of_shifted
  intro t ht ht'
  exact (lt_asymm ht ht').elim

theorem Lower.nat_mul (hl:Lower d H A) (m:ℕ) :
    Lower d (fun n => m * H n) (m * A):=by
  induction m with
  | zero => simpa only [zero_mul,Nat.cast_zero] using lower_zero d
  | succ m ih =>
    simp only [Nat.cast_succ,add_mul,one_mul]
    exact ih.add hl

theorem lower_sum {ι:Type*} (S:Finset ι) (H:ι → ℕ → ℕ) (a:ι → ℝ)
    (h: ∀ i ∈ S,Lower d (H i) (a i)) :
    Lower d (fun n => ∑ i ∈ S,H i n) (∑ i ∈ S,a i):=by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using lower_zero d
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

/-- Discrete integration of the cut inequality. Induction by steps of c
keeps every residue class and retains the exact factorial normalization. -/
theorem Lower.integrate (hl:Lower d H A) {c:ℕ} (hc:0 < c)
    (h: ∀ n,H (n+c) + G n ≤ G (n+c)) :
    Lower (d+1) G (A / c):=by
  have hc' : (0:ℝ) < c:=by exact_mod_cast hc
  apply lower_of_shifted
  intro t ht htA
  obtain ⟨C,hC⟩:=hl.shifted (mul_pos ht hc') ((lt_div_iff₀ hc').mp htA)
  refine ⟨C + c,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hprev:t * ((n - c:ℕ):ℝ) ^ (d+1) ≤
        ((d+1).factorial:ℝ) * G (n+C):=by
      by_cases hn:c ≤ n
      · have hi:=ih (n-c) (by omega)
        rwa [show n-c+(C+c) = n+C by omega] at hi
      · rw [Nat.sub_eq_zero_of_le (by omega:n ≤ c),Nat.cast_zero,zero_pow (by omega:d+1 ≠ 0)]
        simp only [mul_zero]
        positivity
    have hgap:=power_gap d (Nat.cast_nonneg (α:=ℝ) (n-c))
      (show ((n-c:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n c)
    have hdiff: (n:ℝ) - ((n-c:ℕ):ℝ) ≤ c:=by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show n ≤ c + (n-c) by omega)
    have hinc:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff (show (0:ℝ) ≤ (d:ℝ) + 1 by positivity))
      (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) d)
    have hgap' :=mul_le_mul_of_nonneg_left (hgap.trans (add_le_add le_rfl hinc)) ht.le
    have hslice:t * c * (n:ℝ) ^ d ≤ (d.factorial:ℝ) * H (n+C+c):=by
      have hle: (n:ℝ) ≤ (n:ℝ) + (c:ℝ):=by simp
      have hb:=hC (n+c)
      rw [show n+c+C = n+C+c by omega,Nat.cast_add] at hb
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle d)
        (mul_pos ht hc').le).trans hb
    have hsum: (H (n+C+c):ℝ) + G (n+C) ≤ G (n+C+c):=by exact_mod_cast h (n+C)
    rw [← Nat.add_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum
      (Nat.cast_nonneg (α:=ℝ) (d+1).factorial))
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at hprev ⊢
    have hpiece:=mul_le_mul_of_nonneg_left hslice
      (show (0:ℝ) ≤ (d:ℝ) + 1 by positivity)
    ring_nf at hprev hgap' hpiece ⊢
    linarith only [hprev,hgap',hpiece]

end Growth

section Comparison

variable [IsNoetherianRing R] {F:ℕ → Submodule k R} {d:ℕ}

abbrev hilbert (F:ℕ → Submodule k R) (J:Ideal R) (n:ℕ):=rank J (F n)

/-- Lower bound for the full filtered quotient from any finite collection
of its minimal primes. This also applies to the kernel of restriction to an open. -/
theorem cycle_lower (hf:Filtration F) (J:Ideal R)
    (S:Finset (PrimeSpectrum R)) (w:PrimeSpectrum R → ℕ) (δ:PrimeSpectrum R → ℝ)
    (hmin: ∀ p ∈ S,J.IsMinimalPrime p.asIdeal)
    (hlen: ∀ p ∈ S,(w p:ℕ∞) ≤ lengthAt J p)
    (hl: ∀ p ∈ S,Lower d (hilbert F p.asIdeal) (δ p)) :
    Lower d (hilbert F J) (∑ p ∈ S,(w p:ℝ) * δ p):=by
  obtain ⟨C,hC⟩:=weighted_shift hf J S w hmin hlen
  exact (lower_sum S (fun p n => w p * hilbert F p.asIdeal n) (fun p => (w p:ℝ) * δ p)
    (fun p hp => (hl p hp).nat_mul (w p))).transfer (C:=C) hC

/-- Mixed-length comparison. The ambient estimate is needed only on
cofinally many slices. Its proof can use a deformation of the equations. -/
theorem mixed_length (hf:Filtration F) (J:Ideal R)
    (S:Finset (PrimeSpectrum R)) (w:PrimeSpectrum R → ℕ) (δ:PrimeSpectrum R → ℝ)
    (hmin: ∀ p ∈ S,J.IsMinimalPrime p.asIdeal)
    (hlen: ∀ p ∈ S,(w p:ℕ∞) ≤ lengthAt J p)
    (hl: ∀ p ∈ S,Lower d (hilbert F p.asIdeal) (δ p))
    {B:ℝ} (hu:Upper d (hilbert F J) B) :
    ∑ p ∈ S,(w p:ℝ) * δ p ≤ B:=
  (cycle_lower hf J S w δ hmin hlen hl).le hu

/-- A proper cut of rational cost c/m. The coefficient m multiplies
the entire sum of weighted component sizes. -/
theorem proper_cut (hf:Filtration F) {J:Ideal R} {a:R} (ha:Regular J a)
    {m c:ℕ} (hm:0 < m) (hc:0 < c) (hfit:Fits F (a ^ m) c)
    (S:Finset (PrimeSpectrum R)) (w:PrimeSpectrum R → ℕ) (δ:PrimeSpectrum R → ℝ)
    (hmin: ∀ p ∈ S,(cut J a).IsMinimalPrime p.asIdeal)
    (hlen: ∀ p ∈ S,(w p:ℕ∞) ≤ lengthAt (cut J a) p)
    (hl: ∀ p ∈ S,Lower d (hilbert F p.asIdeal) (δ p))
    {B:ℝ} (hu:Upper (d+1) (hilbert F J) B) :
    (m:ℝ) * (∑ p ∈ S,(w p:ℝ) * δ p) ≤ c * B:=by
  have hlen' (p) (hp:p ∈ S): ((m * w p:ℕ):ℕ∞) ≤ lengthAt (cut J (a^m)) p:=by
    rw [length_cut_pow ha,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hlen p hp) (Nat.cast_nonneg _)
  have hcy:=cycle_lower hf (cut J (a^m)) S (fun p => m * w p) δ
    (fun p hp => minimal_cut_pow (hmin p hp) hm) hlen' hl
  have hstep (n):hilbert F (cut J (a^m)) (n+c) + hilbert F J n ≤ hilbert F J (n+c):=
    rank_step (hf.finite n) (hf.finite (n+c)) le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      (ha.pow m) (hfit n)
  have hsum:= (div_le_iff₀ (show (0:ℝ) < c by exact_mod_cast hc)).mp
    ((hcy.integrate hc hstep).le hu)
  rw [Finset.mul_sum,mul_comm (c:ℝ)]
  simpa only [Nat.cast_mul,mul_assoc] using hsum

end Comparison

section AffinePowers

/- The steps below take place in the generic affine algebra. The cap
vector can have several coordinates. A path records its unit increments
in just one of the equation directions. -/

def Path (a:R) (n:ℕ) (V W:Submodule k R):Prop:=
  ∃ F:ℕ → Submodule k R,F 0 = V ∧ F n = W ∧ (∀ i,Module.Finite k (F i)) ∧
    Monotone F ∧ Fits F a 1

variable {J:Ideal R} {a b c:R} {n:ℕ} {V U T W:Submodule k R}

private theorem power_cut_le (J:Ideal R) (a:R) (n:ℕ) :
    cut J (a^(n+1)) ≤ cut J a:=
  sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr (by
    rw [pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))))

/-- The n independent copies in one affine equation direction. -/
theorem power_rank (ha:Regular J a) (hp:Path a n V W) :
    n * rank (cut J a) V ≤ rank (cut J (a ^ n)) W:=by
  obtain ⟨F,h0,hn,hfin,hmono,hm⟩:=hp
  subst V W
  induction n with
  | zero => simp
  | succ n ih =>
    have hk:=power_cut_le J a n
    have hstep:=rank_step (hfin n) (hfin (n+1)) hk
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)) (power_layer ha n) (hm n)
    have hle:=rank_mono (cut J a) (hfin (n+1)) (hmono (Nat.zero_le (n+1)))
    rw [Nat.succ_mul,add_comm]
    exact (add_le_add hle ih).trans hstep

private theorem cut_swap (J:Ideal R) (a b:R) :
    cut (cut J a) b = cut (cut J b) a:=sup_right_comm _ _ _

theorem pair_power_rank
    (ha:Regular (cut J b) a) (hb:Regular (cut J (a ^ n)) b)
    (pa:Path a n V U) (pb:Path b n U W) :
    n ^ 2 * rank (cut (cut J a) b) V ≤ rank (cut (cut J (a^n)) (b^n)) W:=by
  have h:=power_rank ha pa
  rw [cut_swap J b a,cut_swap J b (a ^ n)] at h
  rw [pow_two,mul_assoc]
  exact (Nat.mul_le_mul_left n h).trans (power_rank hb pb)

theorem triple_power_rank
    (ha:Regular (cut (cut J c) b) a) (hb:Regular (cut (cut J c) (a ^ n)) b)
    (hc:Regular (cut (cut J (a^n)) (b^n)) c)
    (pa:Path a n V U) (pb:Path b n U T) (pc:Path c n T W) :
    n ^ 3 * rank (cut (cut (cut J a) b) c) V ≤
      rank (cut (cut (cut J (a^n)) (b^n)) (c^n)) W:=by
  have h:=pair_power_rank ha hb pa pb
  rw [cut_swap J c a,cut_swap (cut J a) c b,
    cut_swap J c (a^n),cut_swap (cut J (a^n)) c (b^n)] at h
  rw [show n^3 = n * n^2 by ring,mul_assoc]
  exact (Nat.mul_le_mul_left n h).trans (power_rank hc pc)

end AffinePowers

section Homogeneous

/-- In the last homogeneous step, a torsion estimate is needed only on V. -/
structure Slice (J:Ideal R) (a:R) (V W:Submodule k R):Prop where
  dom:Module.Finite k V
  cod:Module.Finite k W
  mul: ∀ x ∈ V,x * a ∈ W
  cancel: ∀ x ∈ V,x * a ∈ J → x ∈ J

def Strict (J:Ideal R) (a:R) (V W:Submodule k R):Prop:=
  ∀ y ∈ W,y ∈ cut J a → ∃ x ∈ V,x * a - y ∈ J

variable {J:Ideal R} {a b c:R} {V W:Submodule k R}

theorem Slice.ranks (h:Slice J a V W) :
    rank (cut J a) W + rank J V ≤ rank J W ∧
    (Strict J a V W → rank (cut J a) W + rank J V = rank J W):=
  slice_rank h.dom h.cod le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
    (fun x hx => ⟨h.cancel x hx,J.mul_mem_right _⟩) h.mul

/-- Projection to one homogeneous grade proves strictness. -/
theorem strict_of_projection (π:R →ₗ[k] R)
    (hw: ∀ y ∈ W,π y = y) (hj: ∀ z ∈ J,π z ∈ J)
    (hm: ∀ x:R,∃ v ∈ V,π (x * a) = v * a):Strict J a V W:=by
  intro y hy h
  rw [cut,sup_comm,Ideal.mem_span_singleton_sup] at h
  obtain ⟨x,z,hz,he⟩:=h
  obtain ⟨v,hv,hv'⟩:=hm x
  have hp:=congrArg π he
  rw [map_add,hv',hw _ hy] at hp
  refine ⟨v,hv,?_⟩
  rw [← hp,show v * a - (v * a + π z) = -(π z) by ring]
  exact J.neg_mem (hj _ hz)

def diff₂ (x x₁ x₂ x₁₂:ℕ):ℤ:=
  ((x₁₂:ℤ) - x₂) - ((x₁:ℤ) - x)

/-- Four slices at v, v+a, v+b and v+a+b. Here a,b in the argument
list are the actual homogeneous equations, possibly already powered. -/
structure Square (J:Ideal R) (a b:R) (X A B AB:Submodule k R):Prop where
  first:Slice J a X A
  first_strict:Strict J a X A
  translated:Slice J a B AB
  translated_strict:Strict J a B AB
  second:Slice (cut J a) b A AB
  second_strict:Strict (cut J a) b A AB

variable {X A B AB C AC BC ABC:Submodule k R}

theorem pair_difference (h:Square J a b X A B AB) :
    (rank (cut (cut J a) b) AB:ℤ) =
      diff₂ (rank J X) (rank J A) (rank J B) (rank J AB):=by
  have h₁:=h.first.ranks.2 h.first_strict
  have h₂:=h.translated.ranks.2 h.translated_strict
  have h₃:=h.second.ranks.2 h.second_strict
  unfold diff₂
  omega

/-- The third equation may have torsion in other degrees. Two exact
pair differences and injectivity on the one source slice suffice. -/
theorem triple_difference (h:Square J a b X A B AB) (h' :Square J a b C AC BC ABC)
    (hc:Slice (cut (cut J a) b) c AB ABC) :
    (rank (cut (cut (cut J a) b) c) ABC:ℤ) ≤
      diff₂ (rank J C) (rank J AC) (rank J BC) (rank J ABC) -
      diff₂ (rank J X) (rank J A) (rank J B) (rank J AB):=by
  rw [← pair_difference h,← pair_difference h']
  have hle:=hc.ranks.1
  omega

/-- A linear dehomogenization carrying I into J and covering the affine
target slice can only decrease the dimension of the image. -/
theorem dehom_rank {S:Type*} [CommRing S] [Algebra k S]
    {I:Ideal S} {U:Submodule k S} (hu:Module.Finite k U)
    (f:S →ₗ[k] R) (hi: ∀ x ∈ I,f x ∈ J)
    (h: ∀ y ∈ W,∃ x ∈ U,f x = y):rank J W ≤ rank I U:=by
  let _:=hu
  let _:Module.Finite k (image I U):=Module.Finite.map _ _
  let g: (S ⧸ I) →ₗ[k] R ⧸ J:=
    (I.restrictScalars k).liftQ ((Ideal.Quotient.mkₐ k J).toLinearMap.comp f)
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hi x hx))
  let _:Module.Finite k ((image I U).map g):=Module.Finite.map _ _
  have hs:image J W ≤ (image I U).map g:=by
    intro z hz
    obtain ⟨y,hy,rfl⟩:=Submodule.mem_map.mp hz
    obtain ⟨x,hx,rfl⟩:=h y hy
    exact Submodule.mem_map.mpr ⟨Ideal.Quotient.mk I x,Submodule.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono hs).trans (Submodule.finrank_map_le _ _)

end Homogeneous

section Mixed

/- Compare generic affine powers with the signed lattice differences.
The input r can be the special rank on the proper open. The inequalities
hsp and hde separate specialization from dehomogenization. -/

variable {S:Type*} [CommRing S] [Algebra k S]
variable {J:Ideal R} {I:Ideal S} {a b c:R} {f g h:S} {r n:ℕ}
variable {V U T W:Submodule k R} {X A B AB C AC BC ABC:Submodule k S}

theorem pair_copies
    (hsp:r ≤ rank (cut (cut J a) b) V)
    (ha:Regular (cut J b) a) (hb:Regular (cut J (a ^ n)) b)
    (pa:Path a n V U) (pb:Path b n U W)
    (hde:rank (cut (cut J (a^n)) (b^n)) W ≤ rank (cut (cut I f) g) AB)
    (hs:Square I f g X A B AB) :
    ((n^2 * r:ℕ):ℤ) ≤ diff₂ (rank I X) (rank I A) (rank I B) (rank I AB):=by
  rw [← pair_difference hs]
  exact_mod_cast ((Nat.mul_le_mul_left (n^2) hsp).trans
    ((pair_power_rank ha hb pa pb).trans hde))

theorem triple_copies
    (hsp:r ≤ rank (cut (cut (cut J a) b) c) V)
    (ha:Regular (cut (cut J c) b) a) (hb:Regular (cut (cut J c) (a ^ n)) b)
    (hc:Regular (cut (cut J (a^n)) (b^n)) c)
    (pa:Path a n V U) (pb:Path b n U T) (pc:Path c n T W)
    (hde:rank (cut (cut (cut J (a^n)) (b^n)) (c^n)) W ≤
      rank (cut (cut (cut I f) g) h) ABC)
    (hs:Square I f g X A B AB) (hs' :Square I f g C AC BC ABC)
    (hh:Slice (cut (cut I f) g) h AB ABC) :
    ((n^3 * r:ℕ):ℤ) ≤
      diff₂ (rank I C) (rank I AC) (rank I BC) (rank I ABC) -
      diff₂ (rank I X) (rank I A) (rank I B) (rank I AB):=by
  refine le_trans ?_ (triple_difference hs hs' hh)
  exact_mod_cast ((Nat.mul_le_mul_left (n^3) hsp).trans
    ((triple_power_rank ha hb hc pa pb pc).trans hde))

/-- An upper asymptotic estimate for the signed *ambient* differences
suffices on any cofinal set of admissible pairs (scale, power). -/
theorem upper_of_differences {d s:ℕ} {H:ℕ → ℕ} {P:ℝ}
    {good:ℕ → ℕ → Prop} {D:ℕ → ℕ → ℤ}
    (hcopies: ∀ l m,good l m → ((m ^ s * H l:ℕ):ℤ) ≤ D l m)
    (hvol: ∀ t:ℝ,P < t → ∀ N:ℕ,∃ l ≥ N,∃ m:ℕ,0 < m ∧ good l m ∧
      (d.factorial:ℝ) * D l m ≤ (m:ℝ)^s * (t * (l:ℝ)^d)) :
    Upper d H P:=by
  intro t ht N
  obtain ⟨l,hl,m,hm,hg,hv⟩:=hvol t ht N
  refine ⟨l,hl,?_⟩
  have hd: (m:ℝ)^s * H l ≤ D l m:=by exact_mod_cast hcopies l m hg
  have hm' : (0:ℝ) < m:=by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (pow_pos hm' s)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans hv

/-- The low mixed inequality with the lattice-volume and finite-slice
arguments separated. For four jets use (s,d) = (2,2). For five jets
use (2,3) or (3,2). No positivity of an alternating sum is presumed. -/
theorem mixed_length_of_differences [IsNoetherianRing R]
    {F:ℕ → Submodule k R} {d s:ℕ} (hf:Filtration F)
    (ps:Finset (PrimeSpectrum R)) (w:PrimeSpectrum R → ℕ) (δ:PrimeSpectrum R → ℝ)
    (hmin: ∀ p ∈ ps,J.IsMinimalPrime p.asIdeal)
    (hlen: ∀ p ∈ ps,(w p:ℕ∞) ≤ lengthAt J p)
    (hl: ∀ p ∈ ps,Lower d (hilbert F p.asIdeal) (δ p))
    {P:ℝ} {good:ℕ → ℕ → Prop} {D:ℕ → ℕ → ℤ}
    (hcopies: ∀ l m,good l m → ((m ^ s * hilbert F J l:ℕ):ℤ) ≤ D l m)
    (hvol: ∀ t:ℝ,P < t → ∀ N:ℕ,∃ l ≥ N,∃ m:ℕ,0 < m ∧ good l m ∧
      (d.factorial:ℝ) * D l m ≤ (m:ℝ)^s * (t * (l:ℝ)^d)) :
    ∑ p ∈ ps,(w p:ℝ) * δ p ≤ P:=
  mixed_length hf J ps w δ hmin hlen hl (upper_of_differences hcopies hvol)

end Mixed

section Torsion

variable {J:Ideal R} {a b t:R}

/-- If a pair is regular, the second element stays regular modulo
every positive power of the first. The zero power gives the zero quotient. -/
theorem Regular.after_power (ha:Regular J a) (hb:Regular (cut J a) b) (n:ℕ) :
    Regular (cut J (a^n)) b:=by
  induction n with
  | zero =>
    have he:cut J (1:R) = ⊤ := (cut J 1).eq_top_of_isUnit_mem
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self 1)) isUnit_one
    rw [pow_zero,he]
    intro x
    simp
  | succ n ih =>
    intro x
    refine ⟨fun hx => ?_,Ideal.mul_mem_right _ _⟩
    have hx' := (hb x).mp (power_cut_le _ _ n hx)
    rw [cut,sup_comm,Ideal.mem_span_singleton_sup] at hx'
    obtain ⟨y,z,hz,rfl⟩:=hx'
    rw [add_mul,mul_right_comm y] at hx
    have hzb:z * b ∈ cut J (a ^ (n+1)):=Ideal.mem_sup_left (J.mul_mem_right _ hz)
    have hy:= (power_layer ha n (y * b)).mp
      (by simpa only [add_sub_cancel_right] using (cut J (a ^ (n+1))).sub_mem hx hzb)
    exact (cut J (a ^ (n+1))).add_mem ((power_layer ha n y).mpr ((ih y).mp hy))
      (Ideal.mem_sup_left hz)

/-- Transfer the absence of t-torsion in specified slices through
the filtration by powers of a, without global regularity of t. -/
theorem cancel_layers (ha:Regular J a) (n:ℕ) (F:ℕ → Submodule k R)
    (hdiv: ∀ i < n,Strict J a (F i) (F (i+1)))
    (hbase: ∀ i < n,∀ x ∈ F (i+1),x * t ∈ cut J a → x ∈ cut J a) :
    ∀ x ∈ F n,x * t ∈ cut J (a^n) → x ∈ cut J (a^n):=by
  induction n with
  | zero =>
    intro x _ _
    rw [pow_zero]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (one_dvd _))
  | succ n ih =>
    intro x hx hxt
    have hx' :=hbase n (Nat.lt_succ_self _) x hx (power_cut_le _ _ n hxt)
    obtain ⟨y,hy,he⟩:=hdiv n (Nat.lt_succ_self _) x hx hx'
    let K:=cut J (a ^ (n+1))
    have hyt:y * t * a ∈ K:=by
      have hz: (y * a - x) * t ∈ K:=Ideal.mem_sup_left (J.mul_mem_right _ he)
      rw [sub_mul,mul_right_comm y] at hz
      simpa only [sub_add_cancel] using K.add_mem hz hxt
    have hy' :=ih (fun i hi => hdiv i (by omega)) (fun i hi => hbase i (by omega))
      y hy ((power_layer ha n (y*t)).mp hyt)
    have hm:= (power_layer ha n y).mpr hy'
    have he' :y * a - x ∈ K:=Ideal.mem_sup_left he
    simpa only [sub_sub_cancel] using K.sub_mem hm he'

/-- It suffices to exclude torsion on the *unpowered* homogeneous pair
in the translated rectangle. Use t equal to the powered third equation.
Only the slices above the lower left boundary occur. -/
theorem cancel_pair_powers (ha:Regular J a) (hb:Regular (cut J a) b)
    (ha' :Regular (cut J b) a) (n m:ℕ) (F:ℕ → ℕ → Submodule k R)
    (hdiva: ∀ i < n,∀ j < m,
      Strict (cut J b) a (F i (j+1)) (F (i+1) (j+1)))
    (hdivb: ∀ j < m,Strict (cut J (a^n)) b (F n j) (F n (j+1)))
    (hbase: ∀ i < n,∀ j < m,∀ x ∈ F (i+1) (j+1),
      x * t ∈ cut (cut J a) b → x ∈ cut (cut J a) b) :
    ∀ x ∈ F n m,x * t ∈ cut (cut J (a^n)) (b^m) → x ∈ cut (cut J (a^n)) (b^m):=by
  refine cancel_layers (ha.after_power hb n) m (F n) hdivb ?_
  intro j hj
  rw [cut_swap J (a^n) b]
  refine cancel_layers ha' n (fun i => F i (j+1)) (fun i hi => hdiva i hi j hj) ?_
  intro i hi
  rw [cut_swap J b a]
  exact hbase i hi j hj

/-- The five support tests for the third slot at 6979. Here s,t,w
are the total, index and last slacks. The three exclusions are the
height-two obstruction to containing three distinct coordinate variables.
The final test comes from the graph slot whenever its index allows it. -/
theorem low_bad_prime {P:Ideal R} (hp:P.IsPrime)
    {s t w y₀ y₁ y₂:R} {b j:ℕ}
    (hst:s ∈ P → t ∈ P → y₁ ∉ P)
    (hty:t ∈ P → y₁ ∈ P → y₂ ∉ P)
    (hsy:s ∈ P → y₀ ∈ P → t ∉ P ∧ y₁ ∉ P ∧ w ∉ P)
    (hconst:s^321340620 * t^108575680 ∈ P)
    (hcorner:y₀^212764940 * y₁^108575680 ∈ P)
    (h₁:s^212764940 * y₁^108575680 ∈ P)
    (h₂:s^346440884 * y₂^70589840 ∈ P)
    (h₀:y₀^321340620 * t^108575680 ∈ P)
    (hg:b ≤ j + 1 → y₁^b * t^(j+1-b) * w ∈ P) :
    s ∈ P ∧ y₀ ∈ P ∧ j + 1 < b:=by
  have splitPow {x y:R} {m n:ℕ} (h:x^m * y^n ∈ P):x ∈ P ∨ y ∈ P:=
    (hp.mem_or_mem h).imp (hp.mem_of_pow_mem m) (hp.mem_of_pow_mem n)
  have hs:s ∈ P:=by
    by_contra hn
    exact hty ((splitPow hconst).resolve_left hn) ((splitPow h₁).resolve_left hn)
      ((splitPow h₂).resolve_left hn)
  have hy:y₀ ∈ P:=by
    by_cases ht:t ∈ P
    · exact (splitPow hcorner).resolve_right (hst hs ht)
    · exact (splitPow h₀).resolve_right ht
  obtain ⟨ht,h1,hw⟩:=hsy hs hy
  refine ⟨hs,hy,lt_of_not_ge (fun h => ?_)⟩
  exact h1 ((splitPow ((hp.mem_or_mem (hg h)).resolve_right hw)).resolve_right ht)

/-- In the remaining chamber, the total minus index gap is already
large on the entire translated rectangle used by cancel_pair_powers. -/
theorem low_gap {b j:ℕ} (hj:3 ≤ j) (hb:j + 1 < b) (l i r:ℕ) :
    l * (j-2) + i * j + r * (j+1) + 3*l + 2*i + r ≤
      l * (b-1) + i * b + r * b:=by
  have h₁:=Nat.mul_le_mul_left l (show j - 2 + 3 ≤ b - 1 by omega)
  have h₂:=Nat.mul_le_mul_left i (show j + 2 ≤ b by omega)
  have h₃:=Nat.mul_le_mul_left r (show (j + 1) + 1 ≤ b by omega)
  rw [Nat.mul_add] at h₁ h₂ h₃
  omega

end Torsion

section Specialization

/- W is the kernel of restriction to the chosen open in the family.
Only cancellation modulo W is required. In particular no global
flatness on the discarded components is being used. -/
variable {M E:Type*} [AddCommGroup M] [Module (Polynomial k) M]
  [AddCommGroup E] [Module k E] {r:ℕ} {v:Fin r → M} {u:Fin r → E}
  {W:Submodule (Polynomial k) M}

/-- An independent special family lifts to a polynomially independent
family. Each division by the parameter uses the open cancellation test. -/
theorem lift_independent (hu:LinearIndependent k u)
    (hcancel: ∀ z:M,Polynomial.X (R:=k) • z ∈ W → z ∈ W)
    (hred: ∀ p:Fin r → Polynomial k,(∑ i,p i • v i) ∈ W →
      ∑ i,(p i).coeff 0 • u i = 0) :
    LinearIndependent (Polynomial k) v:=by
  have hzero (p:Fin r → Polynomial k) (hp: (∑ i,p i • v i) ∈ W) (i) :
      (p i).coeff 0 = 0:=Fintype.linearIndependent_iff.mp hu _ (hred p hp) i
  have hall (d:ℕ) (p:Fin r → Polynomial k) (hp: (∑ i,p i • v i) ∈ W) (i) :
      (p i).coeff d = 0:=by
    induction d generalizing p with
    | zero => exact hzero p hp i
    | succ d ih =>
      have he (j:Fin r):Polynomial.X * (p j).divX = p j:=by
        simpa [hzero p hp j] using Polynomial.X_mul_divX_add (p j)
      have hg: (∑ j,(p j).divX • v j) ∈ W:=by
        apply hcancel
        simpa only [Finset.smul_sum,← mul_smul,he] using hp
      simpa only [Polynomial.coeff_divX] using ih (fun j => (p j).divX) hg
  refine Fintype.linearIndependent_iff.mpr fun p hp i => ?_
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro d
  change (p i).coeff d = (0:Polynomial k).coeff d
  rw [Polynomial.coeff_zero]
  exact hall d p (by rw [hp]; exact W.zero_mem) i

/-- Pass to the parameter fraction field. Only the target slice V
needs to be finite dimensional. Use r equal to the special slice rank. -/
theorem specialization_rank {L N:Type*} [Field L] [Algebra (Polynomial k) L]
    [IsLocalization (nonZeroDivisors (Polynomial k)) L]
    [AddCommGroup N] [Module (Polynomial k) N] [Module L N] [IsScalarTower (Polynomial k) L N]
    (φ:M →ₗ[Polynomial k] N) [IsLocalizedModule (nonZeroDivisors (Polynomial k)) φ]
    (V:Submodule L N) [Module.Finite L V] (hv: ∀ i,φ (v i) ∈ V)
    (hu:LinearIndependent k u)
    (hcancel: ∀ z:M,Polynomial.X (R:=k) • z ∈ W → z ∈ W)
    (hred: ∀ p:Fin r → Polynomial k,(∑ i,p i • v i) ∈ W →
      ∑ i,(p i).coeff 0 • u i = 0) :
    r ≤ Module.finrank L V:=by
  have hp:=lift_independent hu hcancel hred
  have hL:=hp.of_isLocalizedModule L (nonZeroDivisors (Polynomial k)) φ
  have hV:LinearIndependent L (fun i => (⟨φ (v i),hv i⟩:V)):=
    LinearIndependent.of_comp V.subtype hL
  simpa only [Fintype.card_fin] using hV.fintype_card_le_finrank

end Specialization


end
end Koala6979.Part24
