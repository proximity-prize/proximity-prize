
import ProximityPrize.SubmissionLower.BookRectMetricPoolRoute7054
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators ENat
noncomputable section
open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}
variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}
lemma Axis.cancelScaled (hp : W.IsPrime) (h : Axis W t q) (hc : 0 < c) (hn : n ≤ c*p7000)
    (hf : van t W a b c n (f*q)) : van t W a b c (n-c) f := by
  intro i j k
  have := hp
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro he
    have h1 : a*i+b*j+c*(k+1)<n := by rw [Nat.mul_succ];omega
    have h2 := hf i j (k+1) h1
    rw [diff,h.mix_product] at h2
    have hl : ∀ l < k, ((pderiv t)^[l]) (mix i j f) ∈ W := by
      intro l hlt
      have hle : c*l ≤ c*k := Nat.mul_le_mul_left _ hlt.le
      exact ih l hlt (by omega)
    have hm := first_order (pderiv t) k hl h.mem
    have hv := (W.sub_mem_iff_right h2).mp hm
    have hk : k+1 < p7000 := by
      have hlt : c*(k+1) < c*p7000 := (show c*(k+1) < n by omega).trans_le hn
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hu : ((k : Jets5)+1) ∉ W := by
      rw [←Nat.cast_succ]
      exact small_cast5 W (by omega) hk
    exact (hp.mem_or_mem ((hp.mem_or_mem hv).resolve_right h.live)).resolve_left hu

lemma Axis.colonScaled (hp : W.IsPrime) (h : Axis W t q) (hc : 0 < c) (hn : n ≤ c*p7000) :
    (thick t W a b c n).colon {q} ≤ thick t W a b c (n-c) := by
  intro f hf
  rw [Submodule.mem_colon_singleton,smul_eq_mul] at hf
  exact h.cancelScaled hp hc hn hf

lemma Axis.lowerStepScaled (h : Axis W t q) (hxy : Axes W x y) (hc : 0 < c)
    (hna : n ≤ a*p7000) (hnb : n ≤ b*p7000) (hnc : n ≤ c*p7000) (hn' : 0 < n) :
    localLength (thick t W a b c (n-c)) W hxy.prime + (triangle a b n).card ≤
      localLength (thick t W a b c n) W hxy.prime := by
  rw [length_cyclic (thick t W a b c n) _ hxy.prime q]
  apply add_le_add (length_mono hxy.prime (h.colonScaled hxy.prime hc hnc))
  refine (hxy.lower_bound ?_).trans (length_mono hxy.prime (h.surface hn'))
  intro u hu
  obtain ⟨_,_,hw⟩ := stair_iff.mp hu
  constructor
  · exact Nat.lt_of_mul_lt_mul_left ((show a*u.1 < n by omega).trans_le hna)
  · exact Nat.lt_of_mul_lt_mul_left ((show b*u.2 < n by omega).trans_le hnb)

theorem three_lowerScaled (hxy : Axes W x y) (h : Axis W t q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hna : n ≤ a*p7000) (hnb : n ≤ b*p7000) (hnc : n ≤ c*p7000) :
    ↑(n^3 : ℕ) ≤ ↑(6*a*b*c) * localLength (thick t W a b c n) W hxy.prime := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 0
    · simp [he]
    have h1 := h.lowerStepScaled (a:=a) (b:=b) hxy hc hna hnb hnc (by omega)
    have h2 : 3*c*(n^2) ≤ 6*a*b*c*(triangle a b n).card := by
      exact (Nat.mul_le_mul_left (3*c) (triangle_bound ha hb n)).trans_eq (by ring)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 zero_le)
    rw [mul_add]
    have h3 : ↑(n^3 : ℕ) ≤ (↑((n-c)^3 : ℕ) : ℕ∞) + ↑(3*c*(n^2) : ℕ) := by
      rw [←Nat.cast_add]; exact Nat.cast_le.mpr (cubic_difference n c)
    apply h3.trans
    refine add_le_add (ih _ (by omega : n-c < n) (by omega) (by omega) (by omega)) ?_
    rw [←Nat.cast_mul]
    exact Nat.cast_le.mpr h2

theorem weighted_lengthScaled (hxy : Axes W x y) (h : Axis W t q)
    {r s : Jets5} {d w N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hna : N ≤ a*p7000) (hnb : N ≤ b*p7000) (hnc : N ≤ c*p7000)
    (hf : van t W a b c l f) (hl : 0 < l)
    (hr : van t W a b c m r) (hm : 0 < m)
    (hs : van t W a b c d s) (hd : 0 < d)
    (hw : (6*a*b*c)*(N+d+m+l)^3*(w-1) < N^3*(6*l*m*d)) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,r,s}) W hxy.prime :=
  length_compare (three_lowerScaled hxy h ha hb hc hna hnb hnc)
    (three_upper hxy.prime hf hl hr hm hs hd N) hw

/-- Scale the finite-characteristic correction by the same unit used in all
local orders. The relative error remains the original unscaled bound. -/
lemma correctionScaled {P k q c unit v w : ℕ} (hp : 0 < P) (hu : 0 < unit) (hc : 0 < c) (hw : 0 < w)
    (hb : (P+q)^k*10000 ≤ P^k*10001)
    (hpay : 10001*c*w ≤ 10000*(unit^k*v)) :
    c*(unit*(P+q))^k*(w-1) < (unit*P)^k*(unit^k*v) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=10000)
  calc
    c*(unit*(P+q))^k*(w-1)*10000 =
        unit^k*((P+q)^k*10000)*(c*(w-1)) := by rw [mul_pow]; ring
    _ ≤ unit^k*(P^k*10001)*(c*(w-1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = unit^k*P^k*(10001*c*(w-1)) := by ring
    _ < unit^k*P^k*(10001*c*w) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ unit^k*P^k*(10000*(unit^k*v)) := Nat.mul_le_mul_left _ hpay
    _ = (unit*P)^k*(unit^k*v)*10000 := by rw [mul_pow];ring

namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op} {I : Layer W}
lemma cancelScaled (hp : W.IsPrime) (hc : 0 < c) (hn : n ≤ c*p7000)
    (hq : ∀ k, q ∈ I.part k) (hd : D q ∉ W)
    (hf : f*q ∈ (push I D c).part n) : f ∈ (push I D c).part (n-c) := by
  apply push_iff.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases he : n-c-c*i = 0
    · rw [he,I.zero];exact Submodule.mem_top
    have hl : ∀ j < i, D^[j] f ∈ I.part (n-c-c*i) :=
      fun j hj => I.down (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hj.le) (n-c)) (ih j hj)
    have hm := absTerm D i hl (hq _)
    have h := push_iff.mp hf (i+1)
    rw [Nat.mul_succ,add_comm (c*i),← Nat.sub_sub] at h
    have hv := I.sat (((I.part (n-c-c*i)).sub_mem_iff_right h).mp hm) hd
    rw [mul_comm ((i:Jets5)+1)] at hv
    have hi : i+1 < p7000 := by
      have hlt : c*(i+1) < n := by rw [Nat.mul_succ];omega
      exact Nat.lt_of_mul_lt_mul_left (hlt.trans_le hn)
    rw [←Nat.cast_succ] at hv
    exact I.sat hv (small_cast5 W (Nat.succ_pos i) hi)

lemma stepScaled (hp : W.IsPrime) (hc : 0 < c) (hn : n ≤ c*p7000)
    (hq : ∀ k, q ∈ I.part k) (hd : D q ∉ W) :
    localLength ((push I D c).part (n-c)) W hp + localLength (I.part n) W hp ≤
      localLength ((push I D c).part n) W hp := by
  rw [length_cyclic ((push I D c).part n) _ hp q]
  apply add_le_add (length_mono hp ?_) (length_mono hp ?_)
  · intro f hf
    rw [Submodule.mem_colon_singleton,smul_eq_mul] at hf
    exact cancelScaled hp hc hn hq hd hf
  apply sup_le
  · intro f hf
    simpa only [mul_zero,Nat.sub_zero,Function.iterate_zero_apply] using (push_iff.mp hf) 0
  rw [Ideal.span_singleton_le_iff_mem]
  exact hq n

def PaidScaled (hp : W.IsPrime) (I : Layer W) (d a unit : ℕ) :=
  ∀ n : ℕ, 0 < n → n ≤ unit*p7000 → ↑(n^d : ℕ) ≤ ↑a * localLength (I.part n) W hp

lemma readyScaled (hp : W.IsPrime) (unit : ℕ) : PaidScaled hp (start hp) 0 1 unit := by
  intro n hn _
  have h : (start hp).part n = W := by simp [start,hn.ne']
  simp [h,length_vertex]

lemma PaidScaled.lift {hp : W.IsPrime} {unit : ℕ}
    (h : PaidScaled hp I d a unit) (hc : 0 < c) (hu : unit ≤ c)
    (hq : ∀ k, q ∈ I.part k) (hd : D q ∉ W) :
    PaidScaled hp (push I D c) (d+1) ((d+1)*c*a) unit := by
  intro n hn hle
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h1 := stepScaled hp hc (hle.trans (Nat.mul_le_mul_right _ hu)) hq hd
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 zero_le)
    rw [mul_add]
    have hv : ↑(n^(d+1) : ℕ) ≤ (↑((n-c)^(d+1) : ℕ) : ℕ∞) + ↑((d+1)*c*n^d : ℕ) := by
      rw [←Nat.cast_add];exact Nat.cast_le.mpr (difference n c d)
    apply hv.trans
    refine add_le_add ?_ ?_
    · by_cases hz : n-c = 0
      · simp [hz]
      exact ih _ (by omega : n-c < n) (by omega) (by omega)
    rw [Nat.cast_mul,Nat.cast_mul ((d+1)*c) a,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _ hn hle) zero_le

lemma fiveUpperScaled (hp : W.IsPrime) {g : Jets5} {e unit : ℕ}
    (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d)
    (hg : g ∈ I.part e) (he : 0 < e)
    (hs : s ∈ I.part unit) (hu : 0 < unit) (n : ℕ) :
    ↑(120*l*m*d*e*unit) * localLength (I.part n) W hp ≤
      ↑((n+unit+e+d+m+l)^5 : ℕ) * localLength (Ideal.span {f,q,r,g,s}) W hp := by
  have hb := four_upper hp (⊥ ⊔ Ideal.span {f}) hq hm hr hd hg he hs hu
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure.zero _) hl (measure.step hp hf ⊥)
    (p:=4) _ _ (fun x => leap₅ x _) hb n
  have heq : Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔ Ideal.span {g} ⊔ Ideal.span {s} =
      Ideal.span {f,q,r,g,s} := by
    rw [←Ideal.span_union,←Ideal.span_union,←Ideal.span_union,←Ideal.span_union]
    congr 1;ext x;simp;tauto
  rw [←Nat.cast_mul,show (4+1)*l*(24*m*d*e*unit)=120*l*m*d*e*unit by ring,
    measure,sup_bot_eq,bot_sup_eq,heq] at h
  simpa only [Nat.add_assoc] using h

end Tower
end Rect
end
end Koala7054
