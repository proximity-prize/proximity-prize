import ProximityPrize.SubmissionLower.BookRectTriangle7054
import ProximityPrize.SubmissionLower.BookRectClearOpen7054
import ProximityPrize.SubmissionLower.BookRectClosed7054

set_option autoImplicit false
set_option Elab.async false

section RectQuadTests7054

set_option maxHeartbeats 540000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Fourfold
variable {s : Fin 5} {u v : ℕ}

def test (t s : Fin 5) (W : Ideal Jets5) (c n : ℕ) (f : Jets5) : Prop :=
  ∀ u : ℕ, van t W 1 1 c (n-c*u) ((pderiv s)^[u] f)

lemma test.down (h : test t s W c n f) : test t s W c (n-c) (pderiv s f) := by
  intro u
  have h' := h (u+1)
  rw [Function.iterate_succ_apply,Nat.mul_succ,add_comm (c*u),←Nat.sub_sub] at h'
  exact h'

lemma test.mono (hf : test t s W c n f) (h : l ≤ n) : test t s W c l f :=
  fun u => (hf u).mono (Nat.sub_le_sub_right h _)

lemma test.start : test t s W c 0 f := fun u => by rw [Nat.zero_sub];exact van.start

lemma test.add (hf : test t s W c n f) (hq : test t s W c n q) : test t s W c n (f+q) := by
  intro u
  rw [iterate_add]
  exact (hf u).add (hq u)

lemma test.mul (hf : test t s W c n f) (hq : test t s W c m q) :
    test t s W c (n+m) (f*q) := by
  intro u
  induction u generalizing n m f q with
  | zero =>
    simpa only [Function.iterate_zero_apply,mul_zero,Nat.sub_zero] using (hf 0).mul (hq 0)
  | succ u ih =>
    rw [Function.iterate_succ_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,iterate_add,
        Nat.mul_succ]
    exact van.add ((ih hf hq.down).mono (by omega)) ((ih hq hf.down).mono (by omega))

def shell (t s : Fin 5) (W : Ideal Jets5) (c n : ℕ) : Ideal Jets5 where
  carrier := {f | test t s W c n f}
  add_mem' := fun {_ _} hf hq => test.add hf hq
  zero_mem' := by
    intro u
    rw [Function.iterate_fixed (map_zero (pderiv s : Derivation BaseField Jets5 Jets5))]
    exact (thick t W 1 1 c _).zero_mem
  smul_mem' := by
    intro q f hf
    rw [smul_eq_mul]
    exact (test.mul (f:=q) test.start hf).mono (by omega)

lemma mem_shell : f ∈ shell t s W c n ↔ test t s W c n f := Iff.rfl

lemma shell_zero : shell t s W c 0 = ⊤ := top_unique (fun _ _ => test.start)

end Fourfold
end Rect

end
end Koala7054

end RectQuadTests7054

section RectQuadUpper7054

set_option maxHeartbeats 615000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Fourfold
variable {s : Fin 5} {u v : ℕ}

lemma test.colon (hf : test t s W c l f) :
    shell t s W c (n-l) ≤ (shell t s W c n).colon {f} := by
  intro q hq
  rw [Submodule.mem_colon_singleton,smul_eq_mul]
  exact (test.mul hq hf).mono (by omega)

variable {I : Ideal Jets5}

def measure (hp : W.IsPrime) (t s : Fin 5) (c : ℕ) (I : Ideal Jets5) (n : ℕ) : ℕ∞ :=
  localLength ((shell t s W c n) ⊔ I) W hp

lemma measure.zero (hp : W.IsPrime) : measure hp t s c I 0 = 0 := by
  have := hp
  rw [measure,shell_zero,top_sup_eq]
  unfold localLength
  rw [Module.length_quotient,Ideal.map_top]
  simp

lemma measure.step (hp : W.IsPrime) (hf : test t s W c l f) (I : Ideal Jets5) (n : ℕ) :
    measure hp t s c I n ≤ measure hp t s c I (n-l) +
      measure hp t s c (I ⊔ Ideal.span {f}) n := by
  unfold measure
  rw [length_cyclic _ _ hp f,sup_assoc]
  apply add_le_add_left
  apply length_mono
  refine sup_le ?_ ?_
  · intro q hq
    exact Submodule.mem_colon_singleton.mpr (Ideal.mem_sup_left
      (Submodule.mem_colon_singleton.mp (hf.colon hq)))
  · exact le_sup_right.trans Ideal.le_colon

lemma one_upper (hp : W.IsPrime) (I : Ideal Jets5)
    (hf : test t s W c l f) (hl : 0 < l) (n : ℕ) :
    ↑l * measure hp t s c I n ≤
      ↑(n+l) * localLength (I ⊔ Ideal.span {f}) W hp := by
  have hb (x : ℕ) : 1 * measure hp t s c (I ⊔ Ideal.span {f}) x ≤
      ↑((x+0)^0 : ℕ) * localLength (I ⊔ Ideal.span {f}) W hp := by
    simp only [pow_zero,Nat.cast_one,one_mul,measure]
    exact length_mono hp le_sup_right
  simpa using integrate (measure.zero _) hl (measure.step hp hf I)
    (p:=0) _ _ (fun x => leap₁ x _) hb n

lemma two_upper (hp : W.IsPrime) (I : Ideal Jets5)
    (hf : test t s W c l f) (hl : 0 < l)
    (hq : test t s W c m q) (hm : 0 < m) (n : ℕ) :
    ↑(2*l*m) * measure hp t s c I n ≤
      ↑((n+m+l)^2) * localLength (I ⊔ Ideal.span {f} ⊔ Ideal.span {q}) W hp := by
  have hb (x : ℕ) : ↑m * measure hp t s c (I ⊔ Ideal.span {f}) x ≤
      ↑((x+m)^1) * localLength (I ⊔ Ideal.span {f} ⊔ Ideal.span {q}) W hp := by
    rw [pow_one]
    exact one_upper hp _ hq hm _
  simpa only [Nat.cast_mul] using integrate (measure.zero _) hl (measure.step hp hf I)
    (p:=1) _ _ (fun x => leap₂ x _) hb n

lemma three_upper (hp : W.IsPrime) (I : Ideal Jets5) {r : Jets5} {d : ℕ}
    (hf : test t s W c l f) (hl : 0 < l)
    (hq : test t s W c m q) (hm : 0 < m)
    (hr : test t s W c d r) (hd : 0 < d) (n : ℕ) :
    ↑(6*l*m*d) * measure hp t s c I n ≤
      ↑((n+d+m+l)^3) * localLength (I ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r}) W hp := by
  have hb := two_upper hp (I ⊔ Ideal.span {f}) hq hm hr hd
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure.zero _) hl (measure.step hp hf I)
    (p:=2) _ _ (fun x => leap₃ x _) hb n
  rw [←Nat.cast_mul,show (2+1)*l*(2*m*d)=6*l*m*d by ring,←Nat.add_assoc n d m] at h
  exact h

end Fourfold
end Rect

end
end Koala7054

end RectQuadUpper7054

section RectQuadTop7054

set_option maxHeartbeats 680000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Fourfold
variable {s : Fin 5} {u v : ℕ}

lemma leap₄ (x y : ℕ) : x^(3+1) + (3+1)*y*x^3 ≤ (x+y)^(3+1) := by
  rw [show (x+y)^(3+1) = x^(3+1) + (3+1)*y*x^3 + (6*x^2*y^2+4*x*y^3+y^4) by ring]
  exact Nat.le_add_right _ _

lemma four_upper (hp : W.IsPrime) {r g : Jets5} {d e : ℕ}
    (hf : test t s W c l f) (hl : 0 < l)
    (hq : test t s W c m q) (hm : 0 < m)
    (hr : test t s W c d r) (hd : 0 < d)
    (hg : test t s W c e g) (he : 0 < e) (n : ℕ) :
    ↑(24*l*m*d*e) * localLength (shell t s W c n) W hp ≤
      ↑((n+e+d+m+l)^4) * localLength (Ideal.span {f,q,r,g}) W hp := by
  have hb := three_upper hp (⊥ ⊔ Ideal.span {f}) hq hm hr hd hg he
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure.zero _) hl (measure.step hp hf ⊥)
    (p:=3) _ _ (fun x => leap₄ x _) hb n
  have heq : Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔ Ideal.span {g} =
      Ideal.span {f,q,r,g} := by
    rw [←Ideal.span_union,←Ideal.span_union,←Ideal.span_union]
    congr 1
    ext x;simp;tauto
  rw [←Nat.cast_mul,show (3+1)*l*(6*m*d*e)=24*l*m*d*e by ring,
    measure,sup_bot_eq,bot_sup_eq,heq] at h
  simpa only [Nat.add_assoc] using h

lemma commute_test (s t : Fin 5) (i j k u : ℕ) (f : Jets5) :
    diff t i j k ((pderiv s)^[u] f) = (pderiv s)^[u] (diff t i j k f) := by
  rw [diff,diff,mix,mix,((commute5 4 s).iterate_left j).iterate_right u _,
      ((commute5 3 s).iterate_left i).iterate_right u _,
      ((commute5 t s).iterate_left k).iterate_right u _]

end Fourfold
end Rect

end
end Koala7054

end RectQuadTop7054

section RectQuadCancel7054

set_option maxHeartbeats 660000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Fourfold
variable {s : Fin 5} {u v : ℕ}

structure Extra (W : Ideal Jets5) (t s : Fin 5) (q : Jets5) extends Axis W s q where
  other : pderiv t q = 0

lemma Extra.diff_product (h : Extra W t s q) (i j k : ℕ) (f : Jets5) :
    diff t i j k (f*q) = diff t i j k f * q := by
  rw [diff,h.mix_product,fixed_factor _ _ h.other,diff]

lemma Extra.cancel (hp : W.IsPrime) (h : Extra W t s q) (hc : 0 < c) (hn : n ≤ p7000)
    (hf : test t s W c n (f*q)) : test t s W c (n-c) f := by
  intro u i j k
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro he
    have h1 : 1*i+1*j+c*k < n-c*(u+1) := by rw [Nat.mul_succ];omega
    have h2 := hf (u+1) i j k h1
    rw [commute_test,h.diff_product] at h2
    have hl : ∀ v < u, ((pderiv s)^[v]) (diff t i j k f) ∈ W := by
      intro v hlt
      have hle : c*v ≤ c*u := Nat.mul_le_mul_left _ hlt.le
      rw [←commute_test]
      exact ih v hlt (by omega)
    have hm := first_order (pderiv s) u hl h.mem
    have hv := (W.sub_mem_iff_right h2).mp hm
    have hk : u+1 < p7000 := by
      have hle : u+1 ≤ c*(u+1) := Nat.le_mul_of_pos_left _ hc
      omega
    have hu : ((u : Jets5)+1) ∉ W := by
      rw [←Nat.cast_succ]
      exact small_cast5 W (by omega) hk
    rw [commute_test]
    exact (hp.mem_or_mem ((hp.mem_or_mem hv).resolve_right h.live)).resolve_left hu

lemma Extra.lower_step (hp : W.IsPrime) (h : Extra W t s q) (hc : 0 < c) (hn : n ≤ p7000) :
    localLength (shell t s W c (n-c)) W hp + localLength (thick t W 1 1 c n) W hp ≤
      localLength (shell t s W c n) W hp := by
  rw [length_cyclic (shell t s W c n) _ hp q]
  apply add_le_add (length_mono hp ?_) (length_mono hp ?_)
  · intro f hf
    rw [Submodule.mem_colon_singleton,smul_eq_mul] at hf
    exact h.cancel hp hc hn hf
  apply sup_le
  · intro f hf
    apply mem_thick.mpr
    simpa only [mul_zero,Nat.sub_zero,Function.iterate_zero_apply] using (mem_shell.mp hf) 0
  rw [Ideal.span_singleton_le_iff_mem]
  intro i j k _
  rw [←one_mul q,h.diff_product]
  exact W.mul_mem_left _ h.mem

end Fourfold
end Rect

end
end Koala7054

end RectQuadCancel7054

section RectQuadBound7054

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Fourfold
variable {s : Fin 5} {u v : ℕ}

lemma quartic_difference (n c : ℕ) : n^4 ≤ (n-c)^4 + 4*c*(n^3) := by
  have he : n^4 = (n-c)^4 + (n-(n-c)) * (n^3+n^2*(n-c)+n*(n-c)^2+(n-c)^3) := by
    have h : n-(n-c)+(n-c) = n := by omega
    generalize (n - c) = d at *
    generalize (n - d) = k at *
    rw [←h]
    ring
  apply he.le.trans
  apply Nat.add_le_add_left
  calc
    _ ≤ c*(n^3+n^2*n+n*n^2+n^3) := by
      have h := Nat.sub_le n c
      have hk : n - (n - c) ≤ c := by omega
      gcongr
    _ = _ := by ring

lemma four_lower {r : Jets5} (hxy : Axes W x y) (ht : Axis W t r) (hs : Extra W t s q)
    (hc : 0 < c) (hn : n ≤ p7000) :
    ↑(n^4 : ℕ) ≤ ↑(24*c*c) * localLength (shell t s W c n) W hxy.prime := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 0
    · simp [he]
    have h1 := hs.lower_step hxy.prime hc hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 zero_le)
    rw [mul_add]
    have h3 : ↑(n^4 : ℕ) ≤ (↑((n-c)^4 : ℕ) : ℕ∞) + ↑(4*c*(n^3) : ℕ) := by
      rw [←Nat.cast_add];exact Nat.cast_le.mpr (quartic_difference n c)
    apply h3.trans
    refine add_le_add (ih _ (by omega : n-c < n) (by omega)) ?_
    have he₂ := mul_le_mul_of_nonneg_left
      (three_lower hxy ht (by decide : 0 < 1) (by decide : 0 < 1) hc hn) (show 0 ≤ (↑(4*c):ℕ∞) from zero_le)
    rw [←mul_assoc,←Nat.cast_mul,←Nat.cast_mul,show 4*c*(6*1*1*c)=24*c*c by ring] at he₂
    exact he₂

theorem quad_length {x₁ x₂ : Jets5} (hxy : Axes W x y)
    (ht : Axis W t x₁) (hs : Extra W t s x₂) (hc : 0 < c)
    {r g : Jets5} {d e w : ℕ}
    (hf : test t s W c l f) (hl : 0 < l)
    (hq : test t s W c m q) (hm : 0 < m)
    (hr : test t s W c d r) (hd : 0 < d)
    (hg : test t s W c e g) (he : 0 < e)
    (hw : (24*c*c)*(p7000+e+d+m+l)^4*(w-1) < p7000^4*(24*l*m*d*e)) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,q,r,g}) W hxy.prime :=
  length_compare (four_lower hxy ht hs hc le_rfl)
    (four_upper hxy.prime hf hl hq hm hr hd hg he p7000) hw

end Fourfold
end Rect

end
end Koala7054

end RectQuadBound7054

section RectQuadCharge7054

set_option maxHeartbeats 680000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingQuadCharge : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Fourfold
variable {v : ℕ} {q : Jets5} {g : Poly5} {t' : Fin 5}

lemma Deep.expand (h : Deep R₀ e 1 m) (he : 0 < e) (hj : j ≤ m)
    (hb : baseOf (R₀.floor j) V) (hf : f ∈ R₀.floor k) (t t' : Fin 5) :
    test t t' (liftIdeal V) e (j+1-k) (pack BaseField f) := by
  intro z i j₀ z' htot
  have h' := h hj hb hf (List.replicate z' t ++ (List.replicate i 3 ++
    (List.replicate j₀ 4 ++ List.replicate z t'))) (by
    rw [wordWt_append,wordWt_append,wordWt_append,wordWt_copies,wordWt_copies,
      wordWt_copies,wordWt_copies]
    change k + (stepWt e 1 t * z' + (1*i + (1*j₀ + stepWt e 1 t' * z))) ≤ j
    have hs := Nat.mul_le_mul_right z (stepWt_le (by omega : 1 ≤ e) t')
    have ht := Nat.mul_le_mul_right z' (stepWt_le (by omega : 1 ≤ e) t)
    omega)
  rw [iterateD_append,iterateD_append,iterateD_append,iterateD_copies,iterateD_copies,
    iterateD_copies,iterateD_copies] at h'
  exact h'

lemma four_correction (hn : v+d+m+l ≤ 16000)
    {w q : ℕ} (hq : 0 < q) (he : 0 < e) (hw : 10001*q*q*e*e*w ≤ 10000*(l*m*d*v)) (hp : 0 < w) :
    (24*q*q*e*e)*(p7000+v+d+m+l)^4*(w-1) < p7000^4*(24*l*m*d*v) := by
  have h1 : p7000+v+d+m+l ≤ p7000+16000 := by omega
  have h2 : (p7000+v+d+m+l)^4 * 10000 ≤ p7000^4 * 10001 :=
    (Nat.mul_le_mul_right 10000 (Nat.pow_le_pow_left h1 4)).trans (by decide +kernel)
  apply Nat.lt_of_mul_lt_mul_right (a := 10000)
  calc
    _ = 24*((p7000+v+d+m+l)^4*10000)*(q*q*e*e*(w-1)) := by ring
    _ ≤ 24*(p7000^4*10001)*(q*q*e*e*(w-1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 24*p7000^4*(10001*q*q*e*e*(w-1)) := by ring
    _ < 24*p7000^4*(10001*q*q*e*e*w) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by decide)
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ 24*p7000^4*(10000*(l*m*d*v)) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

lemma Warrants.fourfold (h : Warrants W [f,r,s,g] n)
    (hx : Axes (liftIdeal W) x y) (ht : Axis (liftIdeal W) t p)
    (hz : Extra (liftIdeal W) t t' q) (he : 0 < e)
    (hf : test t t' (liftIdeal W) e l (pack BaseField f))
    (hr : test t t' (liftIdeal W) e m (pack BaseField r))
    (hs : test t t' (liftIdeal W) e d (pack BaseField s))
    (hg : test t t' (liftIdeal W) e v (pack BaseField g))
    (hn : v+d+m+l ≤ 16000) (hw : 10001*e*e*j ≤ 10000*(l*m*d*v)) : j ≤ n := by
  have hp := h.path.stop
  apply h.length hp
  have ht4 : Ideal.ofList [f,r,s,g] = Ideal.span {f,r,s,g} := by
    rw [of_four,Rect.quad,trio_span,←Ideal.span_union]
    congr 1;ext z;simp;tauto
  rw [ht4,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  by_cases hj : 0 < j
  · have hpos : 0 < 10000*(l*m*d*v) := (show 0 < 10001*e*e*j by positivity).trans_le hw
    have h₁ : 0 < l := Nat.pos_of_ne_zero fun hl => by simp [hl] at hpos
    have h₂ : 0 < m := Nat.pos_of_ne_zero fun hm => by simp [hm] at hpos
    have h₃ : 0 < d := Nat.pos_of_ne_zero fun hd => by simp [hd] at hpos
    have h₄ : 0 < v := Nat.pos_of_ne_zero fun hv => by simp [hv] at hpos
    exact quad_length hx ht hz he hf h₁ hr h₂ hs h₃ hg h₄
      (by simpa using four_correction hn (q:=1) (by decide) he (by simpa using hw) hj)
  simp [Nat.eq_zero_of_not_pos hj]

end Ladder
end Rect

end
end Koala7054

end RectQuadCharge7054

section RectQuadExtra7054

set_option maxHeartbeats 820000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section



open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtQuadExtra : CommRing Poly5 := inferInstance


set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {rc : ℕ} {v : Fin rc → Jets5} {S U : Set Exponent}

variable {t s₀ : Fin 5}

lemma extra_separate (hP : P.IsPrime) (hs : ∀ q, ¬ Fourfold.Extra P s₀ t q) (ht : t.val < 3)
    (hne : t ≠ s₀) (hg : ∀ f, pderiv s₀ (a₀ f) = 0)
    (ha : ∀ f, pderiv t (a₀ f) = 0) (hb : ∀ f, pderiv 3 (a₀ f) = 0)
    (hc : ∀ f, pderiv 4 (a₀ f) = 0)
    (he : ∀ f, a₀ f ∈ P ↔ f ∈ R) (hr : rc ≤ p7000) :
    Separate R P a₀ (fun i : Fin rc => MvPolynomial.X t ^ (i:ℕ)) := by
  induction rc with
  | zero => exact fun _ _ i => Fin.elim0 i
  | succ rc ih =>
    intro f hf
    have hd : pderiv t (∑ i : Fin (rc+1), MvPolynomial.X t ^ (i:ℕ) * a₀ (f i)) ∈ P := by
      by_contra hz
      exact hs _ ⟨⟨hf,flat_sum hb (by omega) f,flat_sum hc (by omega) f,hz⟩,flat_sum hg hne f⟩
    rw [shift_powers ha] at hd
    have hv (i : Fin rc) : a₀ (f i.succ) ∈ P := by
      have hsub := ih (by omega) (fun j : Fin rc => (j.succ.val: MvPolynomial σ BaseField) * f j.succ) hd i
      have hm := (he _).mpr hsub
      rw [map_mul,map_natCast] at hm
      exact (hP.mem_or_mem hm).resolve_left (small_cast5 P (by simp) (by simp;omega))
    intro i
    apply (he _).mp
    refine Fin.cases ?_ hv i
    simp only [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul] at hf
    exact (P.add_mem_iff_left (P.sum_mem fun i _ => P.mul_mem_left _ (hv i))).mp hf


def transverse4 (W : Ideal Poly5) :=
  (∃ x y, Axes (liftIdeal W) x y) ∧
    (∃ p, Axis (liftIdeal W) 1 p) ∧ (∃ q, Fourfold.Extra (liftIdeal W) 1 2 q)

lemma four_axes (hp : W.IsPrime) (hw : Bound W 1)
    (hc : D.c 4 = Y0Class4 ∧ D.b 4 = 0)
    (hl : mass D.shape W {4} < (p7000:ℚ))
    (hi : Transcendental BaseField (gen (liftIdeal W) 0)) :
    transverse4 W := by
  let φ : Fin 1 → Fin 5 := fun _ => 0
  have ha : AlgebraicIndependent BaseField (gen (liftIdeal W) ∘ φ) :=
    algebraicIndependent_unique_type_iff.mpr hi
  have he (f : MvPolynomial (Fin 1) BaseField) :
      rename φ f ∈ liftIdeal W ↔ f ∈ (⊥ : Ideal (MvPolynomial (Fin 1) BaseField)) := by
    rw [Ideal.mem_bot]
    refine ⟨fun h => ?_,by intro h;rw [h,map_zero];exact Ideal.zero_mem _⟩
    rw [←Ideal.Quotient.eq_zero_iff_mem,eval_gen] at h
    exact algebraicIndependent_iff.mp ha _ h
  let I : Finset (Fin 5) := {4}
  have hs (i) : (φ i).val < 3 := by decide
  have hfit : FitsProjection D.shape I φ := by
    apply FitsProjection.of_slab (c:=Y0Class4) (b:=0) (by decide)
      (fun _ _ _ => Subsingleton.elim _ _) _ (by simpa [I])
    intro i
    refine ⟨_,?_,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
    simp [φ,Support4Cap5,Y0Class4]
  have hr : Nat.card (Fin 1) = I.card := by rw [Nat.card_fin];decide
  have hP : (liftIdeal W).IsPrime := by have := hp;exact Ideal.map_isPrime_of_equiv _
  have ht (t : Fin 5) (ht : (0:Fin 5) ≠ t) := free_deriv (t:=t) (φ:=φ) (fun i => ht)
  refine ⟨axes_of_base (I:=I) hP hw hfit hr (fun f => (he f).mp) hs hl,?_,?_⟩
  · by_contra! hn
    exact not_le_of_gt hl ((closed_separate hP hn (by decide)
      (ht 1 (by decide)) (ht 3 (by decide)) (ht 4 (by decide)) he
      (le_refl p7000)).price_bot hfit hw hr)
  · by_contra! hn
    exact not_le_of_gt hl ((extra_separate hP hn (by decide) (by decide)
      (ht 1 (by decide)) (ht 2 (by decide)) (ht 3 (by decide)) (ht 4 (by decide)) he
      (le_refl p7000)).price_bot hfit hw hr)

end Ladder
end Rect

end
end Koala7054

end RectQuadExtra7054

section RectQuadPay7054

set_option maxHeartbeats 760000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingQuadPay : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

variable {π : Pilot R₀ n} {g : Poly5}

lemma Deep.bill4 (h : Deep R₀ e 1 m) (he : 0 < e)
    (h₀ : RecordAt R₀ W a b f r s) (hv : g ∈ R₀.floor n)
    (hb : baseOf (R₀.floor m) W) (hL : Warrants W [f,r,s,g] l)
    (hw : transverse4 W) (hmax : m < 4000)
    (hpay : 10001*e*e*j ≤ 10000*((m+1)*(m+1-a)*(m+1-b)*(m+1-n))) : j ≤ l := by
  obtain ⟨⟨x,y,hxy⟩,⟨p,ht⟩,q,hq⟩ := hw
  exact hL.fourfold hxy ht hq he (h.expand he le_rfl hb h₀.head 1 2)
    (h.expand he le_rfl hb h₀.mid 1 2) (h.expand he le_rfl hb h₀.tail 1 2)
    (h.expand he le_rfl hb hv 1 2) (by omega) hpay

lemma Quay.bill4 (h : Quay π m W) (hd : Deep R₀ e 1 m) (he : 0 < e)
    (hw : transverse4 W) (hp : BelowPoint W) (hmax : m < 4000)
    (hpay : 10001*e*e*j ≤ 10000*((m+1)*(m+1-n)*(m+1-n)*(m+1-n))) :
    j ≤ times4 π W := by
  obtain ⟨a,b,f,r,s,g,hb,hr,hg,hl⟩ := h.choose hp
  apply hd.bill4 he hr hg h.here hl hw hmax
  have ha := hr.order.trans hb
  exact hpay.trans (by gcongr)


end Ladder
end Rect

end
end Koala7054

end RectQuadPay7054

section RectQuadShallow7054

set_option maxHeartbeats 540000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Fourfold
variable {s : Fin 5} {u v : ℕ}

lemma triangle_card (n : ℕ) (hn : 0 < n) :
    2 * (triangle 1 1 n).card = n*(n+1) := by
  have hit : (triangle 1 1 n).card = ∑ a ∈ Finset.range n, (n-a) := by
    have hc : ((range n).sigma (fun a => range (n-a))).card = ∑ a ∈ range n, (n-a) := by
      simp [Finset.card_sigma]
    rw [←hc]
    apply Finset.card_bij (fun x _ => (⟨x.1,x.2⟩ : (a:ℕ) × ℕ))
    · intro x hx
      simp only [triangle,stair_iff,one_mul] at hx
      simp only [mem_sigma,mem_range]
      omega
    · rintro ⟨i,j⟩ _ ⟨a,b⟩ _ h
      have hi : i = a := congrArg Sigma.fst h
      have hj : j = b := congrArg (fun z => z.2) h
      rw [hi,hj]
    · rintro ⟨a,i⟩ hx
      simp only [mem_sigma,mem_range] at hx
      exact ⟨(a,i),by simp only [triangle,stair_iff,one_mul];omega,rfl⟩
  rw [hit]
  have h (k : ℕ) : 2 * (∑ a ∈ range k, (k-a)) = k*(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ,Nat.sub_zero,mul_add,ih]
      ring
  exact h n

lemma thin_iff (hn : 0 < n) (hc : n ≤ c) :
    filtered W (triangle 1 1 n) = thick t W 1 1 c n := by
  ext f
  rw [triangle,filtered_iff lower_stair,mem_thick]
  constructor
  · intro hv i j k h
    have hk : k = 0 := by
      by_contra! hn'
      have : c ≤ c*k := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hk,diff_zero]
    exact hv (i,j) (by simp only [stair_iff];omega)
  · intro hv v h
    obtain ⟨_,_,h⟩ := stair_iff.mp h
    rw [←diff_zero (t:=t)]
    exact hv _ _ _ (by omega)

end Fourfold
end Rect

end
end Koala7054

end RectQuadShallow7054

section RectQuadDifference7054

set_option maxHeartbeats 620000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat

namespace Rect
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Fourfold
variable {s : Fin 5} {u v : ℕ}

lemma loss {S : Set Jets5} (hx : Axes W x y) (hl : 0 < l) (hlp : l ≤ p7000)
    (hk : 0 < k) (hkl : k ≤ l) (hf : ∀ f ∈ S, front W 1 1 l f)
    (hq : front W 1 1 (l-k) q) {j : ℕ} (h : k*(k+1)+2*j ≤ l*(l+1)) :
    (j:ℕ∞) ≤ localLength (Ideal.span S ⊔ Ideal.span {q}) W hx.prime := by
  apply hx.loss (S:=triangle 1 1 l) (T:=triangle 1 1 k) _ lower_stair
  · intro a ha
    rw [thin_iff (t:=0) hl hlp]
    apply Ideal.span_le.mpr _ ha
    intro f hf'
    exact (hf f hf').short hlp
  · rw [thin_iff (t:=0) hl hlp,thin_iff (t:=0) hk (hkl.trans hlp)]
    have hq' := (hq.short (t:=0) (by omega : l-k ≤ p7000)).colon (n:=l)
    rw [Nat.sub_sub_self hkl] at hq'
    exact hq'
  · rw [←triangle_card l hl,←triangle_card k hk] at h
    omega
  · intro a ha
    obtain ⟨h1,h2,-⟩ := stair_iff.mp ha
    omega

end Fourfold
end Rect

end
end Koala7054

end RectQuadDifference7054
