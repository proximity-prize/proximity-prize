import ProximityPrize.SubmissionLower.ProofRectEarlier7054
import ProximityPrize.SubmissionLower.Link14Dimension
import ProximityPrize.SubmissionLower.Local
import ProximityPrize.SubmissionLower.ProofRectTest7054

set_option autoImplicit false
set_option Elab.async false

section RectTriangle7054

set_option maxHeartbeats 430000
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


def triangle (a b n : ℕ) := stair (n-1) (n-1) a b (n-1)

lemma triangle_small (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) {v : ℕ × ℕ} :
    v ∈ triangle a b n ↔ a*v.1+b*v.2 < n := by
  rw [triangle,stair_iff]
  have hx : v.1 ≤ a*v.1 := Nat.le_mul_of_pos_left _ ha
  have hy : v.2 ≤ b*v.2 := Nat.le_mul_of_pos_left _ hb
  omega

lemma triangle_base (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) :
    n ≤ a * ((triangle a b n).filter fun v => v.2 = 0).card := by
  let e := (n-1)/a+1
  have hh : n ≤ a*e := by
    have ht : (n-1)/a < e := Nat.lt_succ_self _
    rw [Nat.div_lt_iff_lt_mul ha,mul_comm] at ht
    omega
  apply hh.trans
  apply Nat.mul_le_mul_left
  rw [←card_range e]
  refine card_le_card_of_injOn (fun i => (i,0)) ?_ ?_
  · intro i hi
    have hl : i ≤ (n-1)/a := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [Nat.le_div_iff_mul_le ha,mul_comm] at hl
    exact mem_filter.mpr ⟨(triangle_small ha hb hn).mpr (by simp;omega),rfl⟩
  · intro x _ y _ he
    exact (Prod.mk.inj he).1

lemma triangle_lift (ha : 0 < a) (hb : 0 < b) (hn : b < n) :
    (triangle a b (n-b)).card ≤ ((triangle a b n).filter fun v => v.2 ≠ 0).card := by
  refine card_le_card_of_injOn (fun v => (v.1,v.2+1)) ?_ ?_
  · intro i hi
    have h := (triangle_small ha hb (show 0 < n-b by omega)).mp hi
    refine mem_filter.mpr ⟨(triangle_small ha hb (show 0 < n by omega)).mpr ?_,by simp⟩
    dsimp
    rw [Nat.mul_succ]
    omega
  · intro x _ y _ he
    exact Prod.ext (Prod.mk.inj he).1 (Nat.succ.inj (Prod.mk.inj he).2)

lemma triangle_bound (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    n^2 ≤ (2*a*b) * (triangle a b n).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    let S := triangle a b n
    let x := (S.filter fun v => v.2 = 0).card
    let y := (S.filter fun v => v.2 ≠ 0).card
    have he : x+y = S.card := card_filter_add_card_filter_not (s:=S) (fun v : ℕ × ℕ => v.2=0)
    have h1 : n ≤ a*x := triangle_base ha hb (by omega)
    have h2 : (n-b)^2 ≤ 2*a*b*y := by
      by_cases hl : b < n
      · exact (ih _ (by omega : n-b < n)).trans (Nat.mul_le_mul_left _ (triangle_lift ha hb hl))
      simp [Nat.sub_eq_zero_of_le (not_lt.mp hl)]
    change n^2 ≤ 2*a*b*S.card
    rw [←he,Nat.mul_add]
    have h3 : n^2 ≤ 2*b*n+(n-b)^2 := by
      by_cases h : b ≤ n
      · have := Nat.sub_add_cancel h
        nlinarith
      nlinarith
    exact h3.trans (Nat.add_le_add (by nlinarith [Nat.mul_le_mul_left (2*b) h1]) h2)

end Rect

end
end Koala7054

end RectTriangle7054

section RectLower7054

set_option maxHeartbeats 430000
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


lemma cubic_difference (n c : ℕ) : n^3 ≤ (n-c)^3 + 3*c*(n^2) := by
  have he : n^3 = (n-c)^3 + (n-(n-c)) * (n^2+n*(n-c)+(n-c)^2) := by
    have h : n-(n-c)+(n-c) = n := by omega
    generalize (n - c) = d at *
    generalize (n - d) = k at *
    rw [←h]
    ring
  apply he.le.trans
  apply Nat.add_le_add_left
  calc
    _ ≤ c*(n^2+n*n+n^2) := by
      apply Nat.mul_le_mul (by omega)
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left n (Nat.sub_le n c)) _)
        (Nat.pow_le_pow_left (Nat.sub_le n c) _)
    _ = _ := by ring

lemma Axis.lower_step (h : Axis W t q) (hxy : Axes W x y) (hc : 0 < c)
    (hn : n ≤ p7000) (hn' : 0 < n) :
    localLength (thick t W a b c (n-c)) W hxy.prime + (triangle a b n).card ≤
      localLength (thick t W a b c n) W hxy.prime := by
  rw [length_cyclic (thick t W a b c n) _ hxy.prime q]
  apply add_le_add (length_mono hxy.prime (h.colon hxy.prime hc hn))
  refine (hxy.lower_bound ?_).trans (length_mono hxy.prime (h.surface hn'))
  intro u hu
  obtain ⟨h1,h2,-⟩ := stair_iff.mp hu
  exact ⟨by omega,by omega⟩

theorem three_lower (hxy : Axes W x y) (h : Axis W t q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : n ≤ p7000) :
    ↑(n^3 : ℕ) ≤ ↑(6*a*b*c) * localLength (thick t W a b c n) W hxy.prime := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 0
    · simp [he]
    have h1 := h.lower_step (a:=a) (b:=b) hxy hc hn (by omega)
    have h2 : 3*c*(n^2) ≤ 6*a*b*c*(triangle a b n).card := by
      exact (Nat.mul_le_mul_left (3*c) (triangle_bound ha hb n)).trans_eq (by ring)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 zero_le)
    rw [mul_add]
    have h3 : ↑(n^3 : ℕ) ≤ (↑((n-c)^3 : ℕ) : ℕ∞) + ↑(3*c*(n^2) : ℕ) := by
      rw [←Nat.cast_add]; exact Nat.cast_le.mpr (cubic_difference n c)
    apply h3.trans
    refine add_le_add (ih _ (by omega : n-c < n) (by omega)) ?_
    rw [←Nat.cast_mul]
    exact Nat.cast_le.mpr h2

end Rect

end
end Koala7054

end RectLower7054

section RectWeighted7054

set_option maxHeartbeats 430000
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


lemma length_compare {A B : ℕ∞} {x u y v w : ℕ}
    (h1 : ↑x ≤ ↑u * A) (h2 : ↑y * A ≤ ↑v * B)
    (hw : u*v*(w-1) < x*y) : (w : ℕ∞) ≤ B := by
  cases w with
  | zero => simp
  | succ w =>
    by_contra! he
    have hh : B ≤ (w : ℕ∞) := by
      rw [Nat.cast_succ] at he
      exact (Order.lt_add_one_iff_of_not_isMax (by simp)).mp he
    have h3 : ↑(x*y) ≤ (↑(u*v*w) : ℕ∞) := by
      simp only [Nat.cast_mul]
      calc
        _ ≤ (↑u * A) * ↑y := mul_le_mul_of_nonneg_right h1 zero_le
        _ = ↑u * (↑y * A) := by ring
        _ ≤ ↑u * (↑v * ↑w) := mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left hh zero_le)) zero_le
        _ = _ := by ring
    exact not_le_of_gt hw (Nat.cast_le.mp h3)

theorem weighted_length (hxy : Axes W x y) (h : Axis W t q)
    {r s : Jets5} {d w : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hf : van t W a b c l f) (hl : 0 < l)
    (hr : van t W a b c m r) (hm : 0 < m)
    (hs : van t W a b c d s) (hd : 0 < d)
    (hw : (6*a*b*c)*(p7000+d+m+l)^3*(w-1) < p7000^3*(6*l*m*d)) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,r,s}) W hxy.prime :=
  length_compare (three_lower hxy h ha hb hc le_rfl)
    (three_upper hxy.prime hf hl hr hm hs hd p7000) hw

end Rect

end
end Koala7054

end RectWeighted7054

section RectSingular7054

set_option maxHeartbeats 430000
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


open IsLocalRing
open Koala6977.Shadow (mem_square_of_pair_of_dim derivative_of_square)
open Koala6979.Link14 (dimensions ht_finite)

def dim (W : Ideal Jets5) := (affineHilbertPolynomial W).natDegree

lemma height_jet (hp : W.IsPrime) (hd : dim W = 3) : W.height = 2 := by
  have eq := ENat.natCast_toNat (ht_finite hp)
  have he : dim W + W.height.toNat = 5 := (dimensions hp _ eq.symm).1
  have he' : W.height.toNat = 2 := by omega
  rw [←eq,he']; rfl

lemma Axes.singular (h : Axes W x y) (hd : dim W = 3)
    (hf : f ∈ W) (hz : pderiv 3 f ∈ W) (hv : pderiv 4 f ∈ W) (t : Fin 5) :
    pderiv t f ∈ W := by
  have := h.prime
  let L := Localization.AtPrime W
  have he : Module.finrank (ResidueField L) (CotangentSpace L) = 2 := by
    have hr := (IsRegularLocalRing.iff_finrank_cotangentSpace L).mp inferInstance
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height W L,height_jet h.prime hd] at hr
    exact_mod_cast hr
  have hdet : pderiv 3 x * pderiv 4 y - pderiv 3 y * pderiv 4 x ∉ W := by
    intro hh
    have hu := (W.sub_mem_iff_left (W.mul_mem_right _ h.zy)).mp hh
    exact (h.prime.mem_or_mem hu).elim h.zx h.vy
  apply derivative_of_square W (pderiv t) hf
  exact mem_square_of_pair_of_dim W he (pderiv 3) (pderiv 4) h.xmem h.ymem hdet hf hz hv

end Rect

end
end Koala7054

end RectSingular7054

section RectFlag7054

set_option maxHeartbeats 430000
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


def front (W : Ideal Jets5) (a b n : ℕ) (f : Jets5) :=
  ∀ i j : ℕ, a*i+b*j < n → mix i j f ∈ W

lemma front.rectangle {g : ℕ} (h : FullRect W f m g)
    (hz : n ≤ a*(m+1)) (hv : n ≤ b*(g+1)) : front W a b n f := by
  intro i j hl
  refine h i ?_ j ?_
  · by_contra! hn
    have : a*(m+1) ≤ a*i := Nat.mul_le_mul_left _ hn
    omega
  · by_contra! hn
    have : b*(g+1) ≤ b*j := Nat.mul_le_mul_left _ hn
    omega

lemma front.short (h : front W a b n f) (hc : n ≤ c) : van t W a b c n f := by
  intro i j k hk
  cases k with
  | zero =>
    rw [diff_zero]
    exact h i j (by omega)
  | succ k =>
    rw [Nat.mul_succ] at hk
    omega

lemma Axes.normal (h : Axes W x y) (hd : dim W = 3) (hf : front W a b n f)
    (ha : a ≤ c) (hb : b ≤ c) : van t W a b c n f := by
  intro i j k
  induction k generalizing i j with
  | zero =>
    intro hs
    rw [diff_zero]
    exact hf _ _ (by omega)
  | succ k ih =>
    intro hs
    rw [Nat.mul_succ] at hs
    have hz : pderiv 3 (diff t i j k f) ∈ W := by
      rw [diff,(commute5 3 t).iterate_right k _,z_mix]
      exact ih _ _ (by rw [Nat.mul_succ];omega)
    have hv : pderiv 4 (diff t i j k f) ∈ W := by
      rw [diff,(commute5 4 t).iterate_right k _,v_mix]
      exact ih _ _ (by rw [Nat.mul_succ];omega)
    rw [diff,Function.iterate_succ_apply']
    exact h.singular hd (ih i j (by omega)) hz hv _

lemma front.extend {V : Ideal Jets5} (hh : front W a b n f) (hv : V ≤ W)
    (h : Axes V x y) (hd : dim V = 3) (hf : front V a b l f)
    (ha : a ≤ c) (hb : b ≤ c) (hna : n+a ≤ l+c) (hnb : n+b ≤ l+c) :
    van t W a b c n f := by
  let d := max a b
  have hdc : d ≤ c := max_le ha hb
  have hnd : n+d ≤ l+c := by unfold d; omega
  intro i j k hk
  cases k with
  | zero =>
    rw [diff_zero]
    exact hh _ _ (by omega)
  | succ k =>
    rw [Nat.mul_succ] at hk
    apply hv
    apply h.normal hd hf (le_max_left _ _) (le_max_right _ _)
    rw [Nat.mul_succ]
    have he : d*k ≤ c*k := Nat.mul_le_mul_right _ hdc
    unfold d at *
    omega

end Rect

end
end Koala7054

end RectFlag7054

section RectSquare7054

set_option maxHeartbeats 430000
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


variable {r s : Jets5} {w : ℕ}

lemma ratio_room {d : ℕ} (hn : n ≤ 100) (hd : d ≤ n)
    (hc : 0 < c) (hw : c*w ≤ n*n*d) :
    (6*1*1*c)*(p7000+d+n+n)^3*(w-1) < p7000^3*(6*n*n*d) ∨ w = 0 := by
  by_cases he : w = 0
  · exact Or.inr he
  left
  have h1 : n*n*d ≤ 100*100*100 :=
    Nat.mul_le_mul (Nat.mul_le_mul hn hn) (hd.trans hn)
  have h2 : (p7000+d+n+n)^3 ≤ (p7000+300)^3 := Nat.pow_le_pow_left (by omega) _
  have h3 : c*(w-1)+1 ≤ n*n*d := by
    have ht : c*(w-1)+c = c*w := by rw [←Nat.mul_succ,show (w-1).succ = w by omega]
    omega
  have hv : (p7000+300)^3 * (c*(w-1)) < p7000^3 * (n*n*d) := by
    unfold p7000; omega
  calc
    _ ≤ 6*1*1*c*(p7000+300)^3*(w-1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 6*((p7000+300)^3 * (c*(w-1))) := by ring
    _ < 6*(p7000^3*(n*n*d)) := Nat.mul_lt_mul_of_pos_left hv (by decide)
    _ = _ := by ring

lemma square_weight (hxy : Axes W x y) (h : Axis W t q)
    (hn : n ≤ 100) (hk : k < n)
    (hf : van t W 1 1 (n-k+1) n f)
    (hr : van t W 1 1 (n-k+1) n r)
    (hs : front W 1 1 (n-k) s)
    (hw : (n-k+1)*w ≤ n*n*(n-k)) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,r,s}) W hxy.prime := by
  rcases ratio_room hn (Nat.sub_le ..) (Nat.succ_pos _) hw with h1|rfl
  · exact weighted_length hxy h (by decide) (by decide) (Nat.succ_pos _)
      hf (by omega) hr (by omega) (hs.short (by omega)) (by omega) h1
  · simp

theorem square_flag {V : Ideal Jets5} {u v : Jets5}
    (hxy : Axes W x y) (h : Axis W t q)
    (hn : n ≤ 100) (hk : k < n)
    (hf : front W 1 1 n f) (hr : front W 1 1 n r) (hs : front W 1 1 (n-k) s)
    (hv : k = 0 ∨ (V ≤ W ∧ Axes V u v ∧ dim V = 3 ∧
        front V 1 1 k f ∧ front V 1 1 k r))
    (hw : (n-k+1)*w ≤ n*n*(n-k)) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,r,s}) W hxy.prime := by
  apply square_weight hxy h hn hk _ _ hs hw
  · rcases hv with rfl|⟨hl,ha,hd,hb,_⟩
    · exact hf.short (by omega)
    · exact hf.extend hl ha hd hb (by omega) (by omega) (by omega) (by omega)
  · rcases hv with rfl|⟨hl,ha,hd,_,hb⟩
    · exact hr.short (by omega)
    · exact hr.extend hl ha hd hb (by omega) (by omega) (by omega) (by omega)

end Rect

end
end Koala7054

end RectSquare7054

section RectLinked7054

set_option maxHeartbeats 430000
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


variable {g : ℕ}

def movingAt (W : Ideal Jets5) (i : Fin 5) := ∃ x ∈ W, pderiv i x ∉ W

def linked (W : Ideal Jets5) :=
  ∀ x ∈ W, (pderiv 3 x ∈ W ↔ pderiv 4 x ∈ W)

theorem axes_or_linked (hw : W.IsPrime) (hz : movingAt W 3) (hv : movingAt W 4) :
    (∃ x y, Axes W x y) ∨ linked W := by
  obtain ⟨x,hx,hx'⟩ := hz
  obtain ⟨y,hy,hy'⟩ := hv
  by_cases ha : ∃ x y, Axes W x y
  · exact Or.inl ha
  right
  intro q hq
  constructor
  · intro h1
    by_contra h2
    apply ha
    refine ⟨_,_,transverse hw hx hq ?_⟩
    intro he
    have ht := (W.sub_mem_iff_left (W.mul_mem_left (pderiv 4 x) h1)).mp he
    exact (hw.mem_or_mem ht).elim hx' h2
  · intro h1
    by_contra h2
    apply ha
    refine ⟨_,_,transverse hw hq hy ?_⟩
    intro he
    have ht := (W.sub_mem_iff_left (W.mul_mem_right (pderiv 3 y) h1)).mp he
    exact (hw.mem_or_mem ht).elim h2 hy'

lemma linked.raiseV (hl : linked W) (h : FullRect W f (m+1) g) :
    FullRect W f m (g+1) := by
  intro i hi j hj
  by_cases h0 : j ≤ g
  · exact h i (by omega) j h0
  rw [show j = g+1 by omega,←v_mix,←hl _ (h i (by omega) g le_rfl),z_mix]
  exact h (i+1) (by omega) g le_rfl

lemma linked.raiseZ (hl : linked W) (h : FullRect W f m (g+1)) :
    FullRect W f (m+1) g := by
  intro i hi j hj
  by_cases h0 : i ≤ m
  · exact h i h0 j (by omega)
  rw [show i = m+1 by omega,←z_mix,hl _ (h m le_rfl j (by omega)),v_mix]
  exact h m le_rfl (j+1) (by omega)

lemma linked.redistribute (hl : linked W) (h : FullRect W f m g)
    (he : a+b = m+g) : FullRect W f a b := by
  induction d : (a-m)+(m-a) generalizing a b with
  | zero =>
    rwa [show a = m by omega,show b = g by omega]
  | succ d ih =>
    by_cases e : a ≤ m
    · rw [show b = (b-1)+1 by omega]
      apply hl.raiseV
      apply ih <;> omega
    rw [show a = (a-1)+1 by omega]
    apply hl.raiseZ
    apply ih <;> omega

theorem linked.triangle (hl : linked W) (h : FullRect W f m g) :
    front W 1 1 (m+g+1) f := by
  intro i j hi
  exact (hl.redistribute (a:=i) (b:=m+g-i) h (by omega)) i le_rfl j (by omega)

end Rect

end
end Koala7054

end RectLinked7054
