import ProximityPrize.SubmissionLower.UltraFractionLocalFees
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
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

lemma directCorrection {P k q c v w : ℕ} (hp : 0 < P) (hc : 0 < c) (hw : 0 < w)
    (hb : (P+q)^k*10000 ≤ P^k*10001)
    (hpay : 10001*c*w ≤ 10000*v) :
    c*(P+q)^k*(w-1) < P^k*v := by
  have h := correctionScaled (P:=P) (k:=k) (q:=q) (c:=c) (unit:=1) (v:=v) (w:=w)
    hp (by decide) hc hw hb (by simpa using hpay)
  simpa using h

lemma scaledError {unit k q budget : ℕ}
    (hn : q ≤ unit*budget)
    (hb : (p7000+budget)^k*10000 ≤ p7000^k*10001) :
    (unit*p7000+q)^k*10000 ≤ (unit*p7000)^k*10001 := by
  have hx : unit*p7000+q ≤ unit*(p7000+budget) := by rw [Nat.mul_add];omega
  apply (Nat.mul_le_mul_right 10000 (Nat.pow_le_pow_left hx k)).trans
  have h := Nat.mul_le_mul_left (unit^k) hb
  rw [mul_pow,mul_pow]
  convert h using 1 <;> ring

namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op} {I : Layer W}
variable {unit : ℕ}

lemma PaidScaled.fee3Direct {hp : W.IsPrime} (h : PaidScaled hp I 3 a unit)
    (ha : 0 < a) (hu : 0 < unit)
    (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d)
    (hn : d+m+l ≤ unit*16000)
    (hw : 10001*a*w ≤ 10000*(6*l*m*d)) (hz : 0 < w) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,q,r}) W hp := by
  have hb := scaledError (k:=3) hn (by decide +kernel)
  have hc := directCorrection (P:=unit*p7000) (q:=d+m+l) (k:=3) (c:=a) (v:=6*l*m*d) (by positivity) ha hz hb hw
  have hcmp : a*(unit*p7000+d+m+l)^3*(w-1) < (unit*p7000)^3*(6*l*m*d) := by
    simpa only [Nat.add_assoc] using hc
  have hup := three_upper hp ⊥ hf hl hq hm hr hd (unit*p7000)
  have heq : Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} = Ideal.span {f,q,r} := by
    rw [←Ideal.span_union,←Ideal.span_union];congr 1;ext z;simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,or_assoc]
  rw [measure,sup_bot_eq,bot_sup_eq,heq] at hup
  exact length_compare (h _ (by positivity) le_rfl) hup hcmp

lemma PaidScaled.fee4Direct {hp : W.IsPrime} (h : PaidScaled hp I 4 a unit)
    (ha : 0 < a) (hu : 0 < unit) {g : Jets5}
    (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d)
    (hg : g ∈ I.part v) (hv : 0 < v)
    (hn : v+d+m+l ≤ unit*16000)
    (hw : 10001*a*w ≤ 10000*(24*l*m*d*v)) (hz : 0 < w) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,q,r,g}) W hp := by
  have hb := scaledError (k:=4) hn (by decide +kernel)
  have hc := directCorrection (P:=unit*p7000) (q:=v+d+m+l) (k:=4) (c:=a) (v:=24*l*m*d*v) (by positivity) ha hz hb hw
  have hcmp : a*(unit*p7000+v+d+m+l)^4*(w-1) < (unit*p7000)^4*(24*l*m*d*v) := by
    simpa only [Nat.add_assoc] using hc
  have hup := four_upper hp ⊥ hf hl hq hm hr hd hg hv (unit*p7000)
  have heq : Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔ Ideal.span {g} = Ideal.span {f,q,r,g} := by
    rw [←Ideal.span_union,←Ideal.span_union,←Ideal.span_union];congr 1;ext z;simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,or_assoc]
  rw [measure,sup_bot_eq,bot_sup_eq,heq] at hup
  exact length_compare (h _ (by positivity) le_rfl) hup hcmp

lemma PaidScaled.fee5Direct {hp : W.IsPrime} (h : PaidScaled hp I 5 a unit)
    (ha : 0 < a) (hu : 0 < unit) {g : Jets5}
    (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d)
    (hg : g ∈ I.part v) (hv : 0 < v)
    (hs : s ∈ I.part unit) (hn : unit+v+d+m+l ≤ unit*16001)
    (hw : 10001*a*w ≤ 10000*(120*l*m*d*v*unit)) (hz : 0 < w) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,q,r,g,s}) W hp := by
  have hb := scaledError (k:=5) hn (by decide +kernel)
  have hc := directCorrection (P:=unit*p7000) (q:=unit+v+d+m+l) (k:=5) (c:=a) (v:=120*l*m*d*v*unit) (by positivity) ha hz hb hw
  have hcmp : a*(unit*p7000+unit+v+d+m+l)^5*(w-1) < (unit*p7000)^5*(120*l*m*d*v*unit) := by
    simpa only [Nat.add_assoc] using hc
  exact length_compare (h _ (by positivity) le_rfl)
    (fiveUpperScaled hp hf hl hq hm hr hd hg hv hs hu (unit*p7000)) hcmp
end Tower
end Rect
end
end Koala7054
