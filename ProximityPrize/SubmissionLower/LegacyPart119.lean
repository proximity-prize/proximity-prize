-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart118
import ArkLib.Data.Polynomial.ClassicalWronskian

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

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
theorem partial_vars {p : R} {i j : σ} (h : j ∈ (pderiv i p).vars) : j ∈ p.vars := by
  obtain ⟨e,he,hpos⟩ := coord_term h
  have hh : e + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff,coeff_pderiv] at he
    exact mem_support_iff.mpr (left_ne_zero_of_mul he)
  have hl := le_degreeOf_of_mem_support j hh
  rw [Finsupp.add_apply] at hl
  exact mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Early
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B ℓ : ℕ}
theorem fac7 {m : ℕ} (hm : m < 2130706433) : (m.factorial : K) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    intro hz
    exact Nat.not_dvd_of_pos_of_lt (by omega) hm ((CharP.cast_eq_zero_iff K 2130706433 _).mp hz)
end Koala73.Slices.Early
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
def low (s : Finset K) (g : Decoders) (H : ℕ) : Prop :=
  ∀ L : K[X] →ₗ[K] K, ∃ r : K[X], r.natDegree ≤ H ∧ ∀ z ∈ s, eval z r = L (g z)
theorem first_coeff (hg : ∃ z ∈ s, g z ≠ 0) (x : K) :
    ∃ L : K[X] →ₗ[K] K, (∃ z ∈ s, L (g z) ≠ 0) ∧
      ∀ z ∈ s, ∀ p : K[X], L (g z * p) = L (g z) * eval x p := by
  have he : ∃ j : ℕ, ∃ z ∈ s, (taylor x (g z)).coeff j ≠ 0 := by
    obtain ⟨z,hz,hn⟩ := hg
    by_contra! ha
    apply hn
    apply taylor_injective x
    rw [map_zero]
    ext j; rw [ha j z hz,coeff_zero]
  let j := Nat.find he
  refine ⟨(lcoeff K j).comp (taylor x),Nat.find_spec he,?_⟩
  intro z hz p
  change (taylor x (g z * p)).coeff j = (taylor x (g z)).coeff j * _
  rw [taylor_mul,coeff_mul]
  rw [sum_eq_single_of_mem (j,0) (by simp)]
  · simp [taylor_coeff_zero]
  intro a ha hne
  have hs : a.1 + a.2 = j := Finset.mem_antidiagonal.mp ha
  have ha₁ : a.1 < j := by
    by_contra! hw
    exact hne (Prod.ext (by simp; omega) (by simp;omega))
  have hv : (taylor x (g z)).coeff a.1 = 0 :=
    by_contra fun hq => Nat.not_lt_of_le (Nat.find_min' he ⟨z,hz,hq⟩) ha₁
  rw [hv,zero_mul]
theorem rational_count (h : Family u f s) (hg : ∃ z ∈ s, g z ≠ 0)
    (hr : low s g H) (hp : low s (fun z => g z * f z) B) :
    s.card ≤ max 128399 (10 * max B (H+1)) := by
  by_contra! hn
  have ha : ∀ z, (s.filter fun x => id x = z).card * 128400 ≤ s.card := by
    intro z
    have hsub : s.filter (fun x => id x = z) ⊆ {z} :=
      fun x hx => mem_singleton.mpr (mem_filter.mp hx).2
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have hm := many_splits (l := id) h (card_pos.mp (by omega)) (fun _ h => h) ha
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 671) hm)
  obtain ⟨hh,hmiss⟩ := (mem_filter.mp hi).2
  obtain ⟨L,hgL,hL⟩ := first_coeff hg (P1.node i)
  obtain ⟨r,h₁,h₂⟩ := hr L
  obtain ⟨p,h₃,h₄⟩ := hp L
  let q : K[X] := p - r*(C (u 0 i)+Polynomial.X*C (u 1 i))
  have hd : q.natDegree ≤ max B (H+1) := by
    refine (natDegree_sub_le ..).trans (max_le_max h₃ (natDegree_mul_le.trans (Nat.add_le_add h₁ ?_)))
    exact (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_C_le ..).trans (by simp)))
  have he (z : K) (hz : z ∈ s) : eval z q = eval z r * err u f z i := by
    simp only [q,eval_sub,eval_add,eval_mul,eval_X,eval_C,h₂ z hz,h₄ z hz,hL z hz,err,mul_sub]
  by_cases hq : q = 0
  · have hrn : r ≠ 0 := by
      obtain ⟨z,hz,hne⟩ := hgL
      intro hro
      exact hne (by rw [← h₂ z hz,hro,eval_zero])
    have hrz : (s.filter fun x => err u f (id x) i ≠ 0).card ≤ H := by
      apply le_trans _ h₁
      apply card_le_natDegree_of_injOn_of_eval_eq_zero hrn Function.injective_id.injOn
      intro z hz
      have hp := he z (mem_filter.mp hz).1
      rw [hq,eval_zero] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_right (mem_filter.mp hz).2
    omega
  · have hqz : weights u f s id i ≤ max B (H+1) := by
      apply le_trans _ hd
      apply card_le_natDegree_of_injOn_of_eval_eq_zero hq Function.injective_id.injOn
      intro z hz
      change eval z q = 0
      rw [he z (mem_filter.mp hz).1,show err u f z i = 0 from (mem_filter.mp hz).2,mul_zero]
    omega
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
theorem poly_bound (h : Family u f s) (z : K) (hz : z ∈ s) : (f z).natDegree ≤ 131071 := by
  by_cases hn : f z = 0
  · simp [hn]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hn).mpr (h.deg _ hz))
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
namespace Twist
abbrev p : ℕ := 2130706433
open FrobeniusLocator
variable {d t k : ℕ}
end Twist
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
namespace Twist
open FrobeniusLocator
variable {d t k : ℕ}
abbrev σ := frobenius K p
abbrev primeMap (f : Decoders) : Decoders := fun z => (f z).map σ
theorem conjugate (i : I) (q : K[X]) :
    eval (P1.node i) (q.map σ) = eval (P1.node i) q ^ p :=
  Strata.eval_coefficient_map σ q _ (Native.native_domain_fixed i)
end Twist
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
namespace Twist
open FrobeniusLocator
variable {d t k : ℕ}
variable {e v : ℕ}
theorem low_eq (hf : low s f H) (he : ∀ z ∈ s, g z = f z) : low s g H := by
  intro L
  obtain ⟨r,hr,er⟩ := hf L
  exact ⟨r,hr,fun z hz => (er z hz).trans (congrArg L (he z hz).symm)⟩
end Twist
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Soft
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K} {b a j : ℕ}
variable {H B : ℕ}
variable {g : Decoders}
namespace Twist
open FrobeniusLocator
variable {d t k : ℕ}
def missed (u : Words) (f : Decoders) (z : K) :=
  univ.filter fun i => err u f z i ≠ 0
theorem few_near (h : Family u f s) (hh : ∀ z ∈ s, (missed u f z).card ≤ 43690) :
    s.card ≤ 85598 := by
  by_contra! hs
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < s.card by omega)
  have hv := triple_line (B:=∅) h (empty_subset _) rfl ha hb hab
  rw [sdiff_empty] at hv
  have hl (c : K) (hc : c ∈ s) : 131072 ≤ (triple u f univ a b c).card := by
    let M := (missed u f a ∪ missed u f b) ∪ missed u f c
    have hu : M.card ≤ 131070 := by
      refine (card_union_le ..).trans (Nat.add_le_add ?_ (hh c hc))
      exact (card_union_le ..).trans (Nat.add_le_add (hh a ha) (hh b hb))
    have ht : univ \ M ⊆ triple u f univ a b c := by
      intro i hi
      simp only [mem_sdiff,mem_univ,M,mem_union,missed,mem_filter,true_and] at hi
      simp only [triple,mem_filter,mem_univ,true_and]
      exact ⟨by_contra (fun h => hi (.inl (.inl h))),by_contra (fun h => hi (.inl (.inr h))),
        by_contra (fun h => hi (.inr h))⟩
    apply le_trans _ (card_le_card ht)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    omega
  rw [filter_eq_self.mpr hl] at hv
  omega
end Twist
end Koala73.Slices.Soft
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
abbrev Vec := Fin 6 → K
abbrev Expr := RingN (Fin 6) K
def orbit (z : K) : Vec := fun i => σ^[i.val] z
theorem first (z : K) : orbit z 0 = z := rfl
theorem second (z : K) : orbit z 1 = σ z := by
  unfold orbit
  rw [show (1 : Fin 6).val = 1 from rfl,Function.iterate_one]
theorem injective : Function.Injective orbit :=
  fun a b he => (first a).symm.trans ((congrFun he 0).trans (first b))
def Simple (s : Finset K) (a : ℕ) (φ : K → K) :=
  ∃ P : Expr, P.totalDegree ≤ a ∧ ∀ z ∈ s, eval (orbit z) P = φ z
def Cost (s : Finset K) (a : ℕ) (f : Decoders) :=
  ∀ L : Polynomial K →ₗ[K] K, Simple s a (fun z => L (f z))
def level := 128400 * 70^6
def large (t : Finset K) := 128400 < t.card ∧
  ∀ P : Expr, P.totalDegree ≤ 7 →
    t.card < 10 * (t.filter fun z => eval (orbit z) P = 0).card →
    ∀ z ∈ t, eval (orbit z) P = 0
theorem focus (hs : level < s.card) : ∃ t ⊆ s, large t := focus_aux orbit injective hs
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
theorem bound_in (h : Family u f s) (hg : ∀ z ∈ s, g z ≠ 0)
    (hr : Cost s 6 g) (hp : Cost s 7 (fun z => g z * f z))
    (ht : large t) (hs : t ⊆ s) : False := by
  have hn := ht.1
  have hh : Family u f t := h.sub hs
  have ha : ∀ z, (t.filter fun x => id x = z).card * 128400 ≤ t.card := by
    intro z
    have hsub : t.filter (fun x => id x = z) ⊆ {z} :=
      fun x hx => mem_singleton.mpr (mem_filter.mp hx).2
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have hm := many_splits (l := id) hh (card_pos.mp (by omega)) (fun _ h => h) ha
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 671) hm)
  obtain ⟨hh,hmiss⟩ := (mem_filter.mp hi).2
  obtain ⟨L,hgL,hL⟩ := Soft.first_coeff (g:=g) (s:=t) (by obtain ⟨z,hz⟩ := card_pos.mp (show 0 < t.card by omega);exact ⟨z,hz,hg z (hs hz)⟩) (P1.node i)
  obtain ⟨r,h₁,h₂⟩ := hr L
  obtain ⟨p,h₃,h₄⟩ := hp L
  let q : Expr := p - r * (C (u 0 i)+MvPolynomial.X 0*C (u 1 i))
  have hd : q.totalDegree ≤ 7 := by
    refine (totalDegree_sub _ _).trans (max_le h₃ ((totalDegree_mul _ _).trans
      (Nat.add_le_add h₁ (show _ ≤ 1 from ?_))))
    exact (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  have he (z : K) (hz : z ∈ t) : eval (orbit z) q = eval (orbit z) r * err u f z i := by
    simp only [q,map_sub,map_add,map_mul,eval_X,eval_C,h₂ z (hs hz),h₄ z (hs hz),
      hL z hz,err,mul_sub,first]
  have hzq : ∀ z ∈ t, eval (orbit z) q = 0 := by
    apply ht.2 q hd
    refine hh.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro z hz
    refine mem_filter.mpr ⟨(mem_filter.mp hz).1,?_⟩
    rw [he z (mem_filter.mp hz).1,show err u f z i = 0 from (mem_filter.mp hz).2,mul_zero]
  have hzr : ∀ z ∈ t, eval (orbit z) r = 0 := by
    apply ht.2 r (h₁.trans (by decide))
    refine hmiss.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro z hz
    have hm := (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨hm,(mul_eq_zero.mp ((he z hm).symm.trans (hzq z hm))).resolve_right
      (mem_filter.mp hz).2⟩
  obtain ⟨z,hz,hne⟩ := hgL
  exact hne ((h₂ z (hs hz)).symm.trans (hzr z hz))
theorem bound (h : Family u f s) (hg : ∀ z ∈ s, g z ≠ 0)
    (hr : Cost s 6 g) (hp : Cost s 7 (fun z => g z * f z)) : s.card ≤ level := by
  by_contra! hn
  obtain ⟨t,hs,ht⟩ := focus hn
  exact bound_in h hg hr hp ht hs
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
variable {φ ψ : K → K}
theorem Simple.const (c : K) : Simple s a (fun _ => c) :=
  ⟨C c,by simp,fun _ _ => eval_C _⟩
theorem Simple.sum {ι : Type*} {T : Finset ι} {U : ι → K → K}
    (hu : ∀ i ∈ T, Simple s a (U i)) : Simple s a (fun z => ∑ i ∈ T, U i z) := by
  unfold Simple at hu
  choose! P hd he using hu
  refine ⟨∑ i ∈ T, P i,totalDegree_finsetSum_le hd,fun z hz => ?_⟩
  rw [map_sum]
  exact sum_congr rfl fun i hi => he i hi z hz
theorem Simple.mul (hf : Simple s a φ) (hg : Simple s b ψ) :
    Simple s (a+b) (fun z => φ z * ψ z) := by
  obtain ⟨P,hp,hp'⟩ := hf
  obtain ⟨Q,hq,hq'⟩ := hg
  exact ⟨P*Q,(totalDegree_mul ..).trans (Nat.add_le_add hp hq),fun z hz => by
    rw [map_mul,hp' z hz,hq' z hz]⟩
theorem Simple.congr (hp : Simple s a φ) (he : ∀ z ∈ s, φ z = ψ z) : Simple s a ψ := by
  obtain ⟨P,hp,hv⟩ := hp
  exact ⟨P,hp,fun z hz => (hv z hz).trans (he z hz)⟩
theorem Cost.congr (hf : Cost s a f) (he : ∀ z ∈ s, f z = g z) : Cost s a g :=
  fun L => (hf L).congr (fun z hz => congrArg L (he z hz))
theorem Cost.of_coeff (hf : ∀ i, Simple s a (fun z => (f z).coeff i)) : Cost s a f := by
  intro L
  let N := s.sup fun z => (f z).natDegree
  let t := range (N+1)
  have he (i : ℕ) : Simple s a (fun z => (f z).coeff i * L (Polynomial.X^i)) :=
    (hf i).mul (Simple.const (a:=0) _)
  refine (Simple.sum (T:=t) (fun i _ => he i)).congr ?_
  intro z hz
  have hd : (f z).natDegree < N+1 := Nat.lt_succ_of_le
    (le_sup (f:=fun z => (f z).natDegree) hz)
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ hd,map_sum]
  apply sum_congr rfl
  intro i _
  rw [Polynomial.C_mul',map_smul,smul_eq_mul]
theorem Cost.coeff (hf : Cost s a f) (i : ℕ) : Simple s a (fun z => (f z).coeff i) :=
  hf (Polynomial.lcoeff K i)
theorem Cost.mul (hf : Cost s a f) (hg : Cost s b g) :
    Cost s (a+b) (fun z => f z * g z) := by
  apply Cost.of_coeff
  intro i
  simp only [Polynomial.coeff_mul]
  exact Simple.sum (fun j _ => (hf.coeff j.1).mul (hg.coeff j.2))
theorem Cost.sub (hf : Cost s a f) (hg : Cost s a g) :
    Cost s a (fun z => f z - g z) := by
  intro L
  obtain ⟨P,hp,hp'⟩ := hf L
  obtain ⟨Q,hq,hq'⟩ := hg L
  exact ⟨P-Q,(totalDegree_sub ..).trans (max_le hp hq),fun z hz => by
    rw [map_sub,hp' z hz,hq' z hz]; exact (map_sub L _ _).symm⟩
theorem Cost.const (P : Polynomial K) : Cost s a (fun _ => P) := fun _L => Simple.const _
theorem Cost.subset (hf : Cost s a f) (ht : t ⊆ s) : Cost t a f := by
  intro L
  obtain ⟨P,hp,hp'⟩ := hf L
  exact ⟨P,hp,fun z hz => hp' z (ht hz)⟩
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
theorem six (x : K) : σ^[6] x = x := by
  change (frobenius K p)^[6] x = x
  rw [←coe_iterateFrobenius,iterateFrobenius_def]
  have hc : Fintype.card K = p^6 := Sol1.C64.native_field_card
  rw [←hc,FiniteField.pow_card]
theorem cycle (z : K) : orbit z ∘ (fun i : Fin 6 => i+1) = σ ∘ orbit z := by
  funext i
  change σ^[(i+1).val] z = σ (σ^[i.val] z)
  rw [←Function.iterate_succ_apply' σ i.val z]
  by_cases hi : i.val = 5
  · rw [hi,show (i+1).val = 0 from by omega]
    exact (six z).symm
  rw [show (i+1).val = i.val.succ from by omega]
theorem Simple.twist {φ : K → K} (hh : Simple s a φ) :
    Simple s a (fun z => σ (φ z)) := by
  obtain ⟨P,hp,he⟩ := hh
  refine ⟨rename (fun i : Fin 6 => i+1) (MvPolynomial.map σ P),
    (totalDegree_rename_le ..).trans
      ((totalDegree_le_of_support_subset (support_map_subset ..)).trans hp),?_⟩
  intro z hz
  rw [eval_rename,cycle,eval_map,←eval₂_comp,he z hz]
def turn : Polynomial K →+* Polynomial K := Polynomial.mapRingHom σ
theorem turn_coeff (P : Polynomial K) (i : ℕ) : (turn P).coeff i = σ (P.coeff i) :=
  Polynomial.coeff_map σ i
theorem Cost.turn (hf : Cost s a f) : Cost s a (fun z => Orbit.turn (f z)) := by
  apply Cost.of_coeff
  intro i
  exact (hf.coeff i).twist.congr (fun z _ => (turn_coeff _ _).symm)
theorem turned (P : Polynomial K) (n j : ℕ) :
    (turn^[n] P).coeff j = σ^[n] (P.coeff j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' σ,turn_coeff,ih]
theorem turn_six (P : Polynomial K) : turn^[6] P = P := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [turned,six]
theorem turn_degree (P : Polynomial K) : (turn P).natDegree = P.natDegree :=
  Polynomial.natDegree_map σ
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
theorem Cost.add (hf : Cost s a f) (hg : Cost s a g) :
    Cost s a (fun z => f z+g z) := by
  intro L
  obtain ⟨P,hp,hp'⟩ := hf L
  obtain ⟨Q,hq,hq'⟩ := hg L
  exact ⟨P+Q,(totalDegree_add ..).trans (max_le hp hq),fun z hz => by
    rw [map_add,hp' z hz,hq' z hz];exact (map_add L _ _).symm⟩
theorem Cost.neg (hf : Cost s a f) : Cost s a (fun z => -f z) :=
  ((Cost.const 0).sub hf).congr (fun _z _ => zero_sub _)
def cycleProd (P : Polynomial K) : ℕ → Polynomial K
  | 0 => 1
  | n+1 => P*turn (cycleProd P n)
theorem cycle_cost (hh : Cost s 1 h) (n : ℕ) :
    Cost s n (fun z => cycleProd (h z) n) := by
  induction n with
  | zero => exact Cost.const 1
  | succ n ih =>
    have hm := hh.mul ih.turn
    rw [add_comm 1] at hm
    exact hm
theorem cycle_height {P : Polynomial K} (hp : P ≠ 0) (n : ℕ) :
    cycleProd P n ≠ 0 ∧ (cycleProd P n).natDegree = n*P.natDegree := by
  induction n with
  | zero => simp [cycleProd]
  | succ n ih =>
    have ht : turn (cycleProd P n) ≠ 0 := Polynomial.map_ne_zero ih.1
    rw [cycleProd,Polynomial.natDegree_mul hp ht,turn_degree,ih.2,Nat.succ_mul,add_comm]
    exact ⟨mul_ne_zero hp ht,rfl⟩
variable {A B C : Decoders}
theorem telescope (P Q T : Polynomial K) (n : ℕ) :
    cycleProd P (n+1)*T-cycleProd Q (n+1)*turn^[n+1] T =
    turn (cycleProd P n)*(P*T-Q*turn T) +
      Q*turn (cycleProd P n*T-cycleProd Q n*turn^[n] T) := by
  rw [cycleProd,cycleProd,Function.iterate_succ_apply',map_sub,map_mul,map_mul]
  ring
theorem chain (ha : Cost s 1 A) (hb : Cost s 1 B)
    (hr : Cost s 2 (fun z => A z*f z - B z*turn (f z))) (n : ℕ) :
    Cost s (n+1) (fun z => cycleProd (A z) n*f z-cycleProd (B z) n*turn^[n] (f z)) := by
  induction n with
  | zero =>
    exact (Cost.const 0).congr (fun z _ => by simp [cycleProd])
  | succ n ih =>
    have h₁ := ((cycle_cost ha n).turn).mul hr
    have h₂ := hb.mul ih.turn
    rw [add_comm 1] at h₂
    exact (h₁.add h₂).congr (fun z _ => (telescope _ _ _ _).symm)
def det (A B : Decoders) : Decoders :=
  fun z => cycleProd (A z) 6 - cycleProd (-B z) 6
theorem det_bound (h : Family u f s) (ha : Cost s 1 A) (hb : Cost s 1 B)
    (hc : Cost s 2 C) (he : ∀ z ∈ s, A z*f z + B z*primeMap f z = C z) :
    (s.filter (fun z => det A B z ≠ 0)).card ≤ level := by
  let t := s.filter fun z => det A B z ≠ 0
  have ht : t ⊆ s := filter_subset _ _
  have hv : Cost s 2 (fun z => A z*f z - (-B z)*turn (f z)) := by
    apply hc.congr
    intro z hz
    rw [neg_mul,sub_neg_eq_add,←he z hz]
    rfl
  refine bound (g:=det A B) (h.sub ht) (fun z hz => (mem_filter.mp hz).2)
    (((cycle_cost ha 6).sub (cycle_cost hb.neg 6)).subset ht) ?_
  refine ((chain ha hb.neg hv 6).subset ht).congr ?_
  intro z hz
  rw [det,sub_mul,turn_six]
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
variable {ι : Type*} {A : Type*} [CommRing A] [IsDomain A] {w : ι → ℕ}
  {p q : MvPolynomial ι A}
open Finsupp (weight)
omit [IsDomain A] in
theorem cap_iff : WeightCap w n p ↔ weightedTotalDegree w p ≤ n :=
  (Finset.sup_le_iff (f:=weight w) (s:=p.support)).symm
omit [IsDomain A] in
theorem face_ne {i : ι →₀ ℕ} (hi : i ∈ p.support) (hw : weight w i = n) :
    weightedHomogeneousComponent w n p ≠ 0 := by
  intro h
  have := congrArg (fun p : MvPolynomial ι A => p.coeff i) h
  rw [coeff_weightedHomogeneousComponent,ite_eq_left hw] at this
  exact MvPolynomial.mem_support_iff.mp hi this
theorem face_mul {i j : ι →₀ ℕ} (hi : i ∈ p.support) (hj : j ∈ q.support)
    (hs : ∀ x ∈ p.support, ∀ y ∈ q.support,
       weight w x + weight w y = weight w i + weight w j →
       weight w x = weight w i ∧ weight w y = weight w j) :
    ∃ z ∈ (p*q).support, weight w z = weight w i + weight w j := by
  let U := weightedHomogeneousComponent w (weight w i) p
  let V := weightedHomogeneousComponent w (weight w j) q
  have hu : U ≠ 0 := face_ne hi rfl
  have hv : V ≠ 0 := face_ne hj rfl
  obtain ⟨z,hz⟩ := support_nonempty.mpr (mul_ne_zero hu hv)
  have he : weight w z = weight w i + weight w j :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous (w:=w) _ p).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ q)) (MvPolynomial.mem_support_iff.mp hz)
  refine ⟨z,MvPolynomial.mem_support_iff.mpr ?_,he⟩
  suffices (p*q).coeff z = (U*V).coeff z by rw [this]; exact MvPolynomial.mem_support_iff.mp hz
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ hxy
  change p.coeff x * q.coeff y = U.coeff x * V.coeff y
  unfold U V
  rw [coeff_weightedHomogeneousComponent,coeff_weightedHomogeneousComponent]
  by_cases hx : p.coeff x = 0
  · simp [hx]
  by_cases hy : q.coeff y = 0
  · simp [hy]
  have hz' : x+y=z := mem_antidiagonal.mp hxy
  obtain ⟨h₁,h₂⟩ := hs x (MvPolynomial.mem_support_iff.mpr hx) y (MvPolynomial.mem_support_iff.mpr hy)
    (by rw [←map_add,hz',he])
  rw [ite_eq_left h₁,ite_eq_left h₂]
theorem cap_mul {w : ι → ℕ} (hp : p ≠ 0) (hq : q ≠ 0) :
    weightedTotalDegree w (p*q) = weightedTotalDegree w p + weightedTotalDegree w q := by
  apply le_antisymm (cap_iff.mp ((cap_iff.mpr le_rfl).mul (cap_iff.mpr le_rfl)))
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hp) (weight w)
  obtain ⟨j,hj,hf⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hq) (weight w)
  change weightedTotalDegree w p = _ at he
  change weightedTotalDegree w q = _ at hf
  have hs (x) (hx : x ∈ p.support) (y) (hy : y ∈ q.support)
      (h : weight w x + weight w y = weight w i + weight w j) :
      weight w x = weight w i ∧ weight w y = weight w j := by
    have ha := le_weightedTotalDegree w hx
    have hb := le_weightedTotalDegree w hy
    omega
  obtain ⟨z,hz,hz'⟩ := face_mul hi hj hs
  rw [he,hf,←hz']
  exact le_weightedTotalDegree _ hz
def depth (w : ι → ℕ) (m : ℕ) (p : MvPolynomial ι A) :=
  ∀ a ∈ p.support, m ≤ weight w a
theorem depth_cancel {i : ι →₀ ℕ} (hi : i ∈ p.support) (hw : weight w i ≤ n)
    (hd : depth w (m+n) (p*q)) : depth w m q := by
  intro z hz
  obtain ⟨x,hx,ha⟩ := exists_min_image _ (weight w) ⟨i,hi⟩
  obtain ⟨y,hy,hb⟩ := exists_min_image _ (weight w) ⟨z,hz⟩
  obtain ⟨v,hv,he⟩ := face_mul (w:=w) hx hy (by
    intro l hl r hr hh
    have := ha l hl
    have := hb r hr
    omega)
  have := hd v hv
  have := ha _ hi
  have := hb _ hz
  omega
end Koala73.Slices.Cut
end
end
