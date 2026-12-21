import ProximityPrize.SubmissionLower.ProofRectTriangle7054
import ProximityPrize.SubmissionLower.Jet4_HasseOrder

set_option autoImplicit false
set_option Elab.async false

section RectLine7054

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


lemma test_one (hw : W.IsPrime) (hx : x ∈ W) (hd : pderiv t x ∉ W)
    (hi : i < p7000) : Test W x 0 i 0 ((pderiv t)^[i]) := by
  induction i with
  | zero =>
    intro s a b _
    change s * x^a * 0^b ∈ W ↔ _
    cases b with
    | succ b =>
      rw [zero_pow (Nat.succ_ne_zero _),mul_zero]
      exact iff_of_true W.zero_mem (Or.inr (Or.inl (by omega)))
    | zero =>
      rw [pow_zero,mul_one]
      cases a with
      | succ a =>
        exact iff_of_true (W.mul_mem_left _ (W.pow_mem_of_mem hx _ (Nat.succ_pos a)))
          (Or.inl (by omega))
      | zero => simp
  | succ i ih =>
    have ha (u v : Jets5) : (pderiv t)^[i] (u+v) =
        (pderiv t)^[i] u + (pderiv t)^[i] v := by
      clear ih
      induction i generalizing u v with
      | zero => rfl
      | succ i ih =>
        simp only [Function.iterate_succ_apply,map_add]
        exact ih (by omega) _ _
    exact (ih (by omega)).step hw ha (pderiv t) hx hd (by rw [map_zero]; exact W.zero_mem) hi

def linePts (i : ℕ) := (range i).image fun a => (0,a)

lemma line_iff {u : ℕ × ℕ} : u ∈ linePts i ↔ u.1 = 0 ∧ u.2 < i := by
  rcases u with ⟨s,t⟩
  simp [linePts,eq_comm,and_comm]

lemma test_v (hw : W.IsPrime) (hx : x ∈ W) (hd : pderiv 4 x ∉ W)
    (hi : i < p7000) (s : Jets5) (hij : i ≤ j) :
    mix 0 i (s*x^j) ∈ W ↔ i ≠ j ∨ s ∈ W := by
  have h := test_one hw hx hd hi s j 0 (by omega)
  simpa only [pow_zero,mul_one,ne_eq,not_true_eq_false,false_or,mix,
    Function.iterate_zero_apply] using h

lemma line_lower (hw : W.IsPrime) (hv : movingAt W 4) (hi : i ≤ p7000) :
    (i : ℕ∞) ≤ localLength (filtered W (linePts i)) W hw := by
  have := hw
  let L := Localization.AtPrime W
  let ι := algebraMap Jets5 L
  unfold localLength
  rw [Module.length_quotient]
  obtain ⟨x,hx,hx'⟩ := hv
  induction i with
  | zero => simp
  | succ i ih =>
    have hs : (filtered W (linePts (i+1))).map ι < (filtered W (linePts i)).map ι := by
      refine lt_iff_le_not_ge.mpr ⟨Ideal.map_mono ?_,?_⟩
      · intro f hf u hu
        apply hf
        rw [line_iff] at hu ⊢
        omega
      intro hle
      have ht : x^i ∈ filtered W (linePts i) := by
        rintro ⟨a,b⟩ hab s
        obtain ⟨rfl,hh⟩ := (show a = 0 ∧ b < i from line_iff.mp hab)
        rw [test_v hw hx hx' (by omega) _ (by omega)]
        exact Or.inl (by omega)
      obtain ⟨s,hsw,hprod⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
        W.primeCompl L (filtered W (linePts (i+1))) (x^i)).mp (hle (Ideal.mem_map_of_mem ι ht))
      have hm := hprod (0,i) (line_iff.mpr ⟨rfl,Nat.lt_succ_self _⟩) 1
      rw [one_mul,test_v hw hx hx' (by omega) _ le_rfl] at hm
      exact hsw (hm.resolve_left (not_not.mpr rfl))
    rw [Nat.cast_succ]
    exact (add_le_add_left (ih (by omega)) 1).trans (Order.coheight_add_one_le hs)

end Rect

end
end Koala7054

end RectLine7054

section RectVertical7054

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

theorem length_v (hw : W.IsPrime) (hv : movingAt W 4) (s : Set Jets5)
    (hg : g < p7000) (hi : ∀ p ∈ s, FullRect W p 0 g) :
    ((g+1 : ℕ) : ℕ∞) ≤ localLength (Ideal.span s) W hw := by
  have he : Ideal.span s ≤ filtered W (linePts (g+1)) := by
    refine Ideal.span_le.mpr ?_
    rintro f hf ⟨a,b⟩ hab u
    obtain ⟨rfl,hb⟩ := show a = 0 ∧ b < g+1 from line_iff.mp hab
    exact mix_mul _ _ (fun i ih j jh => hi f hf i ih j (by omega)) u
  exact (line_lower hw hv (by omega : g+1 ≤ p7000)).trans (length_mono hw he)

lemma linked.length (hl : linked W) (hw : W.IsPrime) (hv : movingAt W 4)
    (s : Set Jets5) (hg : m+g < p7000) (hi : ∀ p ∈ s, FullRect W p m g) :
    ((m+g+1 : ℕ) : ℕ∞) ≤ localLength (Ideal.span s) W hw := by
  apply length_v hw hv s hg
  intro p hp
  exact hl.redistribute (hi p hp) (by omega)

theorem length_two (hw : W.IsPrime) (hz : movingAt W 3) (hv : movingAt W 4)
    (s : Set Jets5) (hg : m+g < p7000) (hi : ∀ p ∈ s, FullRect W p m g) :
    ((m+g+1 : ℕ) : ℕ∞) ≤ localLength (Ideal.span s) W hw := by
  rcases axes_or_linked hw hz hv with ⟨x,y,h⟩|h
  · have he : m+g+1 ≤ (m+1)*(g+1) := by nlinarith
    exact (Nat.cast_le.mpr he).trans (h.length s (by omega) (by omega) hi)
  exact h.length hw hv s hg hi

theorem length_from_v (hw : W.IsPrime) (hv : movingAt W 4)
    (s : Set Jets5) (hg : m+g < p7000) (hi : ∀ p ∈ s, FullRect W p m g) :
    ((if movingAt W 3 then m+g+1 else g+1 : ℕ) : ℕ∞) ≤ localLength (Ideal.span s) W hw := by
  split
  · exact length_two hw (by assumption) hv s hg hi
  exact length_v hw hv s (by omega) fun p hp i ih j jh => hi p hp i (by omega) j jh

end Rect

end
end Koala7054

end RectVertical7054

section RectTilt7054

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


variable {g : ℕ} {V : Ideal Jets5} {r s : Jets5}

lemma rectangle_arithmetic (ha : 0 < a) (hb : 0 < b) (hc : a*b ≤ 15000) :
    (6*a*b*(a*b))*(p7000+a*b+a*b+a*b)^3*(a*b-1) <
      p7000^3*(6*(a*b)*(a*b)*(a*b)) := by
  have hn : 0 < a*b := mul_pos ha hb
  have ht : (p7000+a*b+a*b+a*b)^3 ≤ (p7000+45000)^3 :=
    Nat.pow_le_pow_left (by omega) 3
  have h1 : (p7000+a*b+a*b+a*b)^3*(a*b-1) < p7000^3*(a*b) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ht)
    unfold p7000
    omega
  calc
    _ = (6*(a*b)*(a*b))*((p7000+a*b+a*b+a*b)^3*(a*b-1)) := by ring
    _ < (6*(a*b)*(a*b))*(p7000^3*(a*b)) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    _ = _ := by ring

theorem weighted_box (hxy : Axes W x y) (h : Axis W t q)
    (ha : 0 < a) (hb : 0 < b) (hc : a*b ≤ 15000)
    (hf : front W a b (a*b) f) (hr : front W a b (a*b) r)
    (hs : front W a b (a*b) s) :
    ((a*b : ℕ) : ℕ∞) ≤ localLength (Ideal.span {f,r,s}) W hxy.prime :=
  weighted_length hxy h ha hb (mul_pos ha hb)
    (hf.short le_rfl) (mul_pos ha hb) (hr.short le_rfl) (mul_pos ha hb)
    (hs.short le_rfl) (mul_pos ha hb) (rectangle_arithmetic ha hb hc)

lemma front.tilt (hi : V ≤ W) (hab : b ≤ a) (hf : front V 1 1 a f) :
    front W a b (a*b) f := by
  intro i j hij
  apply hi
  apply hf
  by_contra! he
  have h1 := Nat.mul_le_mul_left b he
  have h2 := Nat.mul_le_mul_right i hab
  rw [one_mul,one_mul,mul_add,mul_comm b a] at h1
  omega

theorem linked_box (hxy : Axes W x y) (h : Axis W t q) (hv : V ≤ W) (hl : linked V)
    (hf : FullRect V f m g) (hr : FullRect V r m g)
    (he : a = m+g+1) (hb : k+1 ≤ a) (hs : FullRect W s k (m+g))
    (hc : a*(k+1) ≤ 15000) :
    ((a*(k+1) : ℕ) : ℕ∞) ≤ localLength (Ideal.span {f,r,s}) W hxy.prime := by
  subst a
  exact weighted_box hxy h (by omega) (by omega) hc ((hl.triangle hf).tilt hv hb)
    ((hl.triangle hr).tilt hv hb) (front.rectangle hs le_rfl (mul_comm _ _).le)

end Rect

end
end Koala7054

end RectTilt7054

section RectCross7054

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


variable {r s : Jets5} {g : ℕ} {V : Ideal Jets5}

lemma cross_arithmetic (ha : 0 < a) (hb : 0 < b) (hh : a ≤ 500) (hc : b ≤ a) :
    (6*1*1*a)*(p7000+b+a+a)^3*(a*b-1) < p7000^3*(6*a*a*b) := by
  have hn : 0 < a*b := mul_pos ha hb
  have ht : (p7000+b+a+a)^3 ≤ (p7000+1500)^3 :=
    Nat.pow_le_pow_left (by omega) 3
  have h1 : (p7000+b+a+a)^3*(a*b-1) < p7000^3*(a*b) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ht)
    have hu : a*b ≤ 500*500 := Nat.mul_le_mul hh (hc.trans hh)
    unfold p7000
    omega
  calc
    _ = (6*a)*((p7000+b+a+a)^3*(a*b-1)) := by ring
    _ < (6*a)*(p7000^3*(a*b)) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    _ = _ := by ring

theorem cross_front (hxy : Axes W x y) (h : Axis W t q)
    (hb : 0 < b) (hh : a ≤ 500) (hc : b ≤ a)
    (hf : front W 1 1 a f) (hr : front W 1 1 a r) (hs : front W 1 1 b s) :
    ((a*b : ℕ) : ℕ∞) ≤ localLength (Ideal.span {f,r,s}) W hxy.prime := by
  have ha := hb.trans_le hc
  exact weighted_length hxy h (by decide) (by decide) ha (hf.short le_rfl) ha (hr.short le_rfl)
    ha (hs.short hc) hb (cross_arithmetic ha hb hh hc)

theorem linked_cross (hxy : Axes W x y) (h : Axis W t q) (hv : V ≤ W) (hl : linked V)
    (hf : FullRect V f m g) (hr : FullRect V r m g)
    (hh : m+g+1 ≤ 500) (hb : k ≤ m+g) (hs : FullRect W s k k) :
    (((m+g+1)*(k+1) : ℕ) : ℕ∞) ≤ localLength (Ideal.span {f,r,s}) W hxy.prime :=
  cross_front hxy h (by omega) hh (by omega) (fun i j hi => hv (hl.triangle hf i j hi))
    (fun i j hi => hv (hl.triangle hr i j hi)) (front.rectangle hs (by omega) (by omega))

end Rect

end
end Koala7054

end RectCross7054

section RectTwist7054

set_option maxHeartbeats 800000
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


open IsLocalRing Koala6977.Shadow
open Koala6979.Link14 (dimensions ht_finite)

lemma tangent_height (hp : W.IsPrime) (hd : dim W = 2) : W.height = 3 := by
  have eq := ENat.natCast_toNat (ht_finite hp)
  have he : dim W + W.height.toNat = 5 := (dimensions hp _ eq.symm).1
  have he' : W.height.toNat = 3 := by omega
  rw [←eq,he']; rfl

def twist (t r : Fin 5) (f g : Jets5) : Jets5 :=
  pderiv t f * pderiv r g - pderiv r f * pderiv t g

/-- Two equations whose seed derivatives vanish on a surface have
proportional spatial gradients there. -/
lemma Axes.twist {g : Jets5} (h : Axes W x y) (hd : dim W = 2)
    (hf : f ∈ W) (hfz : pderiv 3 f ∈ W) (hfv : pderiv 4 f ∈ W)
    (hg : g ∈ W) (hgz : pderiv 3 g ∈ W) (hgv : pderiv 4 g ∈ W)
    (t r : Fin 5) : Rect.twist t r f g ∈ W := by
  classical
  have := h.prime
  let L := Localization.AtPrime W
  let E := ResidueField L
  let ev := evalAtPrime W
  have he : Module.finrank E (CotangentSpace L) = 3 := by
    have hr := (IsRegularLocalRing.iff_finrank_cotangentSpace L).mp inferInstance
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height W L,tangent_height h.prime hd] at hr
    exact_mod_cast hr
  by_contra hn
  have hΔ : ev (pderiv t f) * ev (pderiv r g) - ev (pderiv r f) * ev (pderiv t g) ≠ 0 := by
    rw [←map_mul,←map_mul,←map_sub]
    exact fun hu => hn ((evalAtPrime_zero W _).mp hu)
  let v : Fin 4 → Jets5 := ![x,y,f,g]
  have hv : ∀ i, v i ∈ W := by
    intro i
    fin_cases i
    · exact h.xmem
    · exact h.ymem
    · exact hf
    · exact hg
  have hlin : LinearIndependent E (fun i => ct W (v i) (hv i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvd (j : Fin 5) : c 0 * ev (pderiv j x) + c 1 * ev (pderiv j y) +
        c 2 * ev (pderiv j f) + c 3 * ev (pderiv j g) = 0 := by
      have hu := differential_relation W (pderiv j) v hv c hc
      rw [Fin.sum_univ_four] at hu
      exact hu
    have h0 : c 0 = 0 := by
      have hu := hvd 3
      rw [(evalAtPrime_zero W _).mpr h.zy,(evalAtPrime_zero W _).mpr hfz,
        (evalAtPrime_zero W _).mpr hgz,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero] at hu
      exact (mul_eq_zero.mp hu).resolve_right (fun e => h.zx ((evalAtPrime_zero W _).mp e))
    have h1 : c 1 = 0 := by
      have hu := hvd 4
      rw [h0,zero_mul,zero_add,(evalAtPrime_zero W _).mpr hfv,(evalAtPrime_zero W _).mpr hgv,
        mul_zero,mul_zero,add_zero,add_zero] at hu
      exact (mul_eq_zero.mp hu).resolve_right (fun e => h.vy ((evalAtPrime_zero W _).mp e))
    have hvd' (j : Fin 5) : c 2 * ev (pderiv j f) + c 3 * ev (pderiv j g) = 0 := by
      simpa only [h0,h1,zero_mul,zero_add] using hvd j
    have h2 : c 2 = 0 := by
      apply (mul_eq_zero.mp (show c 2 * (ev (pderiv t f) * ev (pderiv r g) -
        ev (pderiv r f) * ev (pderiv t g)) = 0 from ?_)).resolve_right hΔ
      linear_combination ev (pderiv r g) * hvd' t - ev (pderiv t g) * hvd' r
    have h3 : c 3 = 0 := by
      apply (mul_eq_zero.mp (show c 3 * (ev (pderiv t f) * ev (pderiv r g) -
        ev (pderiv r f) * ev (pderiv t g)) = 0 from ?_)).resolve_right hΔ
      linear_combination ev (pderiv t f) * hvd' r - ev (pderiv r f) * hvd' t
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hc := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin,he] at hc
  omega

end Rect

end
end Koala7054

end RectTwist7054

section RectTurns7054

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


variable {g : Jets5}

lemma fstart (h : front W 1 1 (n+1) f) : f ∈ W := h 0 0 (by omega)

lemma fshrink (h : front W 1 1 n f) (hn : m ≤ n) : front W 1 1 m f :=
  fun i j h' => h i j (by omega)

lemma fz (h : front W 1 1 (n+1) f) : front W 1 1 n (pderiv 3 f) := by
  intro i j hij
  rw [←dmix,z_mix]
  exact h _ _ (by omega)

lemma fv (h : front W 1 1 (n+1) f) : front W 1 1 n (pderiv 4 f) := by
  intro i j hij
  rw [←dmix,v_mix]
  exact h _ _ (by omega)

lemma fjoin (h : f ∈ W) (hz : front W 1 1 n (pderiv 3 f)) (hv : front W 1 1 n (pderiv 4 f)) :
    front W 1 1 (n+1) f := by
  rintro (_|i) (_|j) hij
  · exact h
  · rw [←v_mix,dmix];exact hv _ _ (by omega)
  · rw [←z_mix,dmix];exact hz _ _ (by omega)
  · rw [←z_mix,dmix];exact hz _ _ (by omega)

lemma fadd (h : front W 1 1 n f) (h' : front W 1 1 n g) : front W 1 1 n (f+g) := by
  intro i j hij
  unfold mix
  rw [iterate_add,iterate_add]
  exact W.add_mem (h _ _ hij) (h' _ _ hij)

lemma twist_diff (i r : Fin 5) :
    pderiv i (twist t r f g) = twist t r (pderiv i f) g + twist t r f (pderiv i g) := by
  unfold twist
  rw [map_sub,Derivation.leibniz,Derivation.leibniz,
    pderiv_comm i t f,pderiv_comm i r f,pderiv_comm i t g,pderiv_comm i r g]
  simp only [smul_eq_mul]
  ring

lemma Axes.front_twist (h : Axes W x y) (hd : dim W = 2) (r : Fin 5)
    (hf : front W 1 1 (n+1) f) (hg : front W 1 1 (n+1) g) :
    front W 1 1 n (Rect.twist t r f g) := by
  induction n generalizing f g with
  | zero => intro i j hij; omega
  | succ n ih =>
    refine fjoin (h.twist hd (fstart hf) (fstart (fz hf)) (fstart (fv hf))
      (fstart hg) (fstart (fz hg)) (fstart (fv hg)) _ _) ?_ ?_
    · rw [twist_diff]
      exact fadd (ih (fz hf) (fshrink hg (by omega))) (ih (fshrink hf (by omega)) (fz hg))
    · rw [twist_diff]
      exact fadd (ih (fv hf) (fshrink hg (by omega))) (ih (fshrink hf (by omega)) (fv hg))

def turns (t : Fin 5) (f g : Jets5) : List (Fin 5) → Jets5
  | [] => g
  | j :: l => twist t j f (turns t f g l)

theorem Axes.turns_mem (h : Axes W x y) (hd : dim W = 2)
    (hf : front W 1 1 n f) (hg : front W 1 1 n g) (l : List (Fin 5)) (hl : l.length < n) :
    turns t f g l ∈ W := by
  have ht : front W 1 1 (n - l.length) (turns t f g l) := by
    induction l with
    | nil => simpa [turns] using hg
    | cons j l ih =>
      simp only [List.length_cons] at hl ⊢
      rw [turns]
      apply h.front_twist hd _ (fshrink hf (by omega))
      exact fshrink (ih (by omega)) (by omega)
  exact fstart (fshrink ht (by omega : 1 ≤ n - l.length))

end Rect

end
end Koala7054

end RectTurns7054

section SlimTaylor7054

set_option maxHeartbeats 420000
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


namespace Slim
open Koala6978.Jet4.AlgGeo

/- The next two helpers are the Taylor argument from Jet4_HasseOrder.
Here the target algebra is a quotient by the power of a maximal ideal. -/
private theorem increment_prod_eq_zero {n : ℕ} {B : Type*} [CommRing B]
    {J : Ideal B} {d : ℕ} (hJ : J ^ d = ⊥) {t : Fin n → B} (ht : ∀ i, t i ∈ J)
    (α : Fin n →₀ ℕ) (hα : d ≤ multiOrder α) : (α.prod fun i c => t i ^ c) = 0 := by
  classical
  apply Ideal.mem_bot.mp
  rw [← hJ]
  apply Ideal.pow_le_pow_right hα
  have hp := Ideal.prod_mem_prod (s := α.support)
    (I := fun i => J ^ α i) (x := fun i => t i ^ α i)
    (fun i _ => Ideal.pow_mem_pow (ht i) (α i))
  rw [Finset.prod_pow_eq_pow_sum] at hp
  exact hp

private theorem eval_eq_zero_of_hasse {K B C : Type*} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] [Algebra.FormallySmooth K C] {n : ℕ}
    (φ : MvPolynomial (Fin n) K →ₐ[K] B) (ρ : B →ₐ[K] C) (hρ : Function.Surjective ρ)
    (F : MvPolynomial (Fin n) K) (d : ℕ) (hJ : RingHom.ker ρ.toRingHom ^ d = ⊥)
    (h : ∀ α : Fin n →₀ ℕ, multiOrder α < d → ρ (φ (hasseDeriv α F)) = 0) :
    φ F = 0 := by
  classical
  let J := RingHom.ker ρ.toRingHom
  have hnil : IsNilpotent J := ⟨d, hJ⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K C) ρ hρ hnil
  have hs (x : C) : ρ (s x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K C) ρ hρ hnil x
  let r := ρ.comp φ
  let t (i : Fin n) : B := φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))
  have ht (i : Fin n) : t i ∈ J := by
    change ρ (φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))) = 0
    rw [map_sub, hs]
    exact sub_self _
  let ev : MvPolynomial (Fin n) (MvPolynomial (Fin n) K) →+* B :=
    MvPolynomial.eval₂Hom (s.toRingHom.comp r.toRingHom) t
  have heval : ev.comp (taylorAlgHom n K).toRingHom = φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ev (taylorAlgHom n K (MvPolynomial.C c)) = φ (MvPolynomial.C c)
      have htc : taylorAlgHom n K (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
        simp [taylorAlgHom]
      rw [htc]
      simp only [ev, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, r.commutes, s.commutes, φ.commutes]
    · intro i
      simp [ev, taylorAlgHom, t]
  have hzero : ev (taylorAlgHom n K F) = 0 := by
    conv_lhs => rw [MvPolynomial.as_sum (taylorAlgHom n K F), map_sum]
    apply Finset.sum_eq_zero
    intro α _
    have he : ev (MvPolynomial.monomial α ((taylorAlgHom n K F).coeff α)) =
        s (r ((taylorAlgHom n K F).coeff α)) * (α.prod fun i c => t i ^ c) :=
      MvPolynomial.eval₂Hom_monomial _ _ _ _
    rw [he]
    by_cases hα : multiOrder α < d
    · have hr : r (hasseDeriv α F) = 0 := h α hα
      rw [taylorAlgHom_apply_coeff, hr, map_zero, zero_mul]
    · rw [increment_prod_eq_zero hJ ht α (le_of_not_gt hα), mul_zero]
  exact (RingHom.congr_fun heval F).symm.trans hzero


theorem taylor_in_power {k : Type*} [Field k] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) k))
    [Algebra.FormallySmooth k (MvPolynomial (Fin n) k ⧸ P)]
    (F : MvPolynomial (Fin n) k) (d : ℕ)
    (h : ∀ α : Fin n →₀ ℕ, multiOrder α < d → hasseDeriv α F ∈ P) :
    F ∈ P ^ d := by
  by_cases hd : d = 0
  · simp [hd, Ideal.one_eq_top]
  have hm : P ^ d ≤ P := Ideal.pow_le_self hd
  let ρ := Ideal.Quotient.factorₐ k hm
  have hρ : Function.Surjective ρ := Ideal.Quotient.factor_surjective hm
  have hJ : RingHom.ker ρ.toRingHom ^ d = ⊥ := by
    change (RingHom.ker (Ideal.Quotient.factor hm)) ^ d = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  refine eval_eq_zero_of_hasse (Ideal.Quotient.mkₐ k (P^d)) ρ hρ F d hJ fun α hα => ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h α hα)

end Slim

end
end Koala7054

end SlimTaylor7054
