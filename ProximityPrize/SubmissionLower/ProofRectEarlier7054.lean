import ProximityPrize.SubmissionLower.ProofRectSelection7054

set_option autoImplicit false
set_option Elab.async false

section RectEarlier7054

set_option maxHeartbeats 2700000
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


lemma length_clear {R : Type} [CommRing R] {P I J : Ideal R} (hp : P.IsPrime)
    (hc : ∀ f ∈ I, ∃ d ∉ P, d * f ∈ J) :
    localLength J P hp ≤ localLength I P hp := by
  have := hp
  let L := Localization.AtPrime P
  let ι := algebraMap R L
  have hm : I.map ι ≤ J.map ι := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    obtain ⟨d,hd,he⟩ := hc f hf
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L J f).mpr
      ⟨d,hd,he⟩
  unfold localLength
  rw [Module.length_quotient,Module.length_quotient]
  exact Order.coheight_anti hm

lemma mix_sub (i j : ℕ) (f a : Jets5) :
    mix i j (f-a) = mix i j f - mix i j a := by
  rw [eq_sub_iff_add_eq,←mix_add,sub_add_cancel]

variable {S : Steps} {u : ℕ × ℕ} {f a : Jets5}

lemma filtered_insert (h : lower S) (hu : u ∈ S)
    (hf : f ∈ filtered W (S.erase u)) (ht : mix u.1 u.2 f ∈ W) :
    f ∈ filtered W S := by
  apply (filtered_iff h).mpr
  intro v hv
  by_cases he : v = u
  · exact he.symm ▸ ht
  simpa only [one_mul] using hf v (mem_erase.mpr ⟨he,hv⟩) 1

lemma filtered_cancel (h : lower S) (hu : u ∈ S)
    (hf : f ∈ filtered W (S.erase u)) (ha : a ∈ filtered W (S.erase u)) :
    mix u.1 u.2 f * a - mix u.1 u.2 a * f ∈ filtered W S := by
  apply filtered_insert h hu
    ((filtered W _).sub_mem ((filtered W _).mul_mem_left _ ha) ((filtered W _).mul_mem_left _ hf))
  rw [mix_sub]
  have hb := W.sub_mem (leading (h.early hu ha) (mix u.1 u.2 f))
    (leading (h.early hu hf) (mix u.1 u.2 a))
  rwa [mul_comm (mix u.1 u.2 f) (mix u.1 u.2 a),sub_sub_sub_cancel_right] at hb

lemma length_pred (hp : W.IsPrime) (h : lower S) (hu : u ∈ S)
    (hf : f ∈ filtered W (S.erase u)) (hn : mix u.1 u.2 f ∉ W) :
    localLength (filtered W S) W hp ≤ 1 + localLength (filtered W (S.erase u)) W hp := by
  rw [length_cyclic _ _ hp f,←length_vertex hp]
  refine add_le_add (length_mono hp ?_) (length_clear hp ?_)
  · intro a ha
    rw [Submodule.mem_colon_singleton,smul_eq_mul]
    apply filtered_insert h hu ((filtered W _).mul_mem_left a hf)
    exact (W.sub_mem_iff_left (W.mul_mem_right _ ha)).mp (leading (h.early hu hf) a)
  · intro a ha
    exact ⟨_,hn,Submodule.mem_sup.mpr
      ⟨_,filtered_cancel h hu hf ha,_,Ideal.mem_span_singleton.mpr (dvd_mul_left f _),
        sub_add_cancel _ _⟩⟩

end Rect

end
end Koala7054

end RectEarlier7054

section RectLoss7054

set_option maxHeartbeats 2700000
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


variable {S T : Steps}

theorem length_upper (hp : W.IsPrime) (h : lower S) :
    localLength (filtered W S) W hp ≤ S.card := by
  have := hp
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · have ht : filtered W S = ⊤ :=
        top_unique (fun _ _ v hv => False.elim (by simp [he] at hv))
      rw [ht]
      unfold localLength
      rw [Module.length_quotient,Ideal.map_top]
      simp
    obtain ⟨u,hu,hmax⟩ := S.exists_max_image (fun u => u.1+u.2) hne
    have hl := ih _ (erase_ssubset hu) (h.pred hmax)
    have eq : S.card = (S.erase u).card + 1 := by
      rw [card_erase_of_mem hu]
      have := card_pos.mpr hne
      omega
    rw [eq,Nat.cast_add,Nat.cast_one,add_comm]
    by_cases hh : ∃ f ∈ filtered W (S.erase u), mix u.1 u.2 f ∉ W
    · obtain ⟨f,hf,hn⟩ := hh
      exact (length_pred hp h hu hf hn).trans (add_le_add le_rfl hl)
    push Not at hh
    have hle : filtered W (S.erase u) ≤ filtered W S :=
      fun _ hf => filtered_insert h hu hf (hh _ hf)
    exact ((length_mono hp hle).trans hl).trans le_add_self

lemma Axes.lower_bound (h : Axes W x y)
    (hs : ∀ u ∈ S, u.1 < p7000 ∧ u.2 < p7000) :
    (S.card : ℕ∞) ≤ localLength (filtered W S) W h.prime := by
  have := h.prime
  unfold localLength
  rw [Module.length_quotient]
  exact h.chain _ hs

theorem Axes.loss (h : Axes W x y) {I : Ideal Jets5} {a : Jets5}
    (hs : ∀ u ∈ S, u.1 < p7000 ∧ u.2 < p7000) (ht : lower T)
    (hi : I ≤ filtered W S) (ha : filtered W T ≤ (filtered W S).colon {a})
    {n : ℕ} (hn : T.card+n ≤ S.card) :
    (n : ℕ∞) ≤ localLength (I ⊔ Ideal.span {a}) W h.prime := by
  have lower := h.lower_bound hs
  rw [length_cyclic _ _ h.prime a] at lower
  have up := (length_mono h.prime ha).trans (length_upper h.prime ht)
  have ha' := length_mono h.prime (sup_le_sup_right hi (Ideal.span {a}))
  have hl : (T.card : ℕ∞) + n ≤ T.card + localLength (I ⊔ Ideal.span {a}) W h.prime := by
    exact (show (T.card : ℕ∞) + n ≤ (S.card : ℕ∞) by exact_mod_cast hn).trans
      (lower.trans (add_le_add up ha'))
  exact (ENat.add_le_add_iff_left (ENat.coe_ne_top T.card)).mp hl

end Rect

end
end Koala7054

end RectLoss7054

section RectStripe7054

set_option maxHeartbeats 2700000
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


variable {f a : Jets5}

lemma leibniz_mix
    (h : ∀ k l t s : ℕ, k+t=i → l+s=j → mix k l f ∈ W ∨ mix t s a ∈ W) :
    mix i j (f*a) ∈ W := by
  induction i generalizing f a with
  | zero =>
    induction j generalizing f a with
    | zero =>
      rcases h 0 0 0 0 rfl rfl with hf|ha
      · exact W.mul_mem_right _ (show f ∈ W from hf)
      exact W.mul_mem_left _ (show a ∈ W from ha)
    | succ j ih =>
      rw [←v_mix,dmix,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
        mul_comm a (pderiv 4 f),mix_add]
      refine W.add_mem (ih ?_) (ih ?_)
      · intro k l t s e1 e2
        rw [←dmix,v_mix]
        exact h k l t (s+1) e1 (by omega)
      · intro k l t s e1 e2
        rw [←dmix,v_mix]
        exact h k (l+1) t s e1 (by omega)
  | succ i ih =>
    rw [←z_mix,dmix,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      mul_comm a (pderiv 3 f),mix_add]
    refine W.add_mem (ih ?_) (ih ?_)
    · intro k l t s e1 e2
      rw [←dmix,z_mix]
      exact h k l (t+1) s (by omega) e2
    · intro k l t s e1 e2
      rw [←dmix,z_mix]
      exact h (k+1) l t s (by omega) e2

def stair (i j b c n : ℕ) : Steps :=
  ((range (i+1)) ×ˢ (range (j+1))).filter fun v => b*v.1 + c*v.2 ≤ n

variable {b c n r : ℕ}

lemma stair_iff {u : ℕ × ℕ} :
    u ∈ stair i j b c n ↔ u.1 ≤ i ∧ u.2 ≤ j ∧ b*u.1 + c*u.2 ≤ n := by
  simp only [stair,mem_filter,mem_product,mem_range,Nat.lt_succ_iff,and_assoc]

lemma lower_stair : lower (stair i j b c n) := by
  intro u hu k hk l hl
  obtain ⟨h1,h2,h3⟩ := stair_iff.mp hu
  exact stair_iff.mpr ⟨hk.trans h1,hl.trans h2,(Nat.add_le_add (Nat.mul_le_mul_left b hk)
    (Nat.mul_le_mul_left c hl)).trans h3⟩

lemma stair_colon {m g : ℕ} (ha : FullRect W a m g)
    (h1 : n ≤ r+b*(m+1)) (h2 : n ≤ r+c*(g+1)) :
    filtered W (stair i j b c r) ≤ (filtered W (stair i j b c n)).colon {a} := by
  intro f hf
  rw [Submodule.mem_colon_singleton,smul_eq_mul,filtered_iff lower_stair]
  intro u hu
  obtain ⟨z,v,sz⟩ := stair_iff.mp hu
  apply leibniz_mix
  intro k l t s h3 h4
  by_cases he : b*k+c*l ≤ r
  · exact Or.inl ((filtered_iff lower_stair).mp hf (k,l) (stair_iff.mpr ⟨by dsimp;omega,by dsimp;omega,he⟩))
  rw [←h3,←h4,Nat.mul_add,Nat.mul_add] at sz
  refine Or.inr (ha t ?_ s ?_)
  · by_contra! hh
    have : b*(m+1) ≤ b*t := Nat.mul_le_mul_left b hh
    omega
  · by_contra! hh
    have : c*(g+1) ≤ c*s := Nat.mul_le_mul_left c hh
    omega

end Rect

end
end Koala7054

end RectStripe7054

section RectCutLength7054

set_option maxHeartbeats 2700000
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


variable {b c n r m g w : ℕ}

structure Slice (i j m g w : ℕ) where
  b : ℕ
  c : ℕ
  n : ℕ
  r : ℕ
  by_z : n ≤ r+b*(m+1)
  by_v : n ≤ r+c*(g+1)
  price : (stair i j b c r).card + w ≤ (stair i j b c n).card

lemma Axes.slice (h : Axes W x y) {S : Set Jets5} {a : Jets5}
    (hi : i < p7000) (hj : j < p7000)
    (hs : ∀ f ∈ S, FullRect W f i j) (ha : FullRect W a m g) (s : Slice i j m g w) :
    (w : ℕ∞) ≤ localLength (Ideal.span S ⊔ Ideal.span {a}) W h.prime := by
  refine h.loss ?_ lower_stair ?_ (stair_colon ha s.by_z s.by_v) s.price
  · intro u hu
    obtain ⟨h1,h2,-⟩ := stair_iff.mp hu
    exact ⟨h1.trans_lt hi,h2.trans_lt hj⟩
  · apply Ideal.span_le.mpr
    intro f hf
    rw [SetLike.mem_coe,filtered_iff lower_stair]
    intro u hu
    obtain ⟨h1,h2,-⟩ := stair_iff.mp hu
    exact hs f hf _ h1 _ h2

theorem length_cut {W : Ideal Poly5} {a : Poly5} {S : Set Poly5}
    (hp : W.IsPrime) (h : Axes (liftIdeal W) x y)
    (hi : i < p7000) (hj : j < p7000)
    (hs : ∀ f ∈ S, orderAt W i j f) (ha : orderAt W m g a) (s : Slice i j m g w) :
    (w : ℕ∞) ≤ localLength (Ideal.span S ⊔ Ideal.span {a}) W hp := by
  rw [pack_length _ hp,liftIdeal,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton]
  refine h.slice hi hj ?_ ha s
  rintro _ ⟨f,hf,rfl⟩
  exact hs f hf

end Rect

end
end Koala7054

end RectCutLength7054

section RectNormal7054

set_option maxHeartbeats 296000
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

/-- Successive derivative tests in the two seed directions and a
third coordinate normal to the projected locus. -/
def diff (t : Fin 5) (i j k : ℕ) (f : Jets5) : Jets5 := (pderiv t)^[k] (mix i j f)

lemma diff_more (t : Fin 5) (i j k : ℕ) (f : Jets5) :
    diff t i j k (pderiv t f) = diff t i j (k+1) f := by
  rw [diff,←dmix,diff,Function.iterate_succ_apply]

lemma diff_v (t : Fin 5) (i j k : ℕ) (f : Jets5) :
    diff t i j k (pderiv 4 f) = diff t i (j+1) k f := by
  rw [diff,←dmix,v_mix,diff]

lemma diff_z (t : Fin 5) (i j k : ℕ) (f : Jets5) :
    diff t i j k (pderiv 3 f) = diff t (i+1) j k f := by
  rw [diff,←dmix,z_mix,diff]

lemma diff_zero (t : Fin 5) (i j : ℕ) (f : Jets5) :
    diff t i j 0 f = mix i j f := by rw [diff,Function.iterate_zero_apply]

lemma diff_add (t : Fin 5) (i j k : ℕ) (f q : Jets5) :
    diff t i j k (f+q) = diff t i j k f + diff t i j k q := by
  induction k generalizing f q with
  | zero => rw [diff_zero,diff_zero,diff_zero,mix_add]
  | succ k ih => rw [←diff_more,←diff_more,←diff_more,map_add,ih]

def van (t : Fin 5) (W : Ideal Jets5) (a b c n : ℕ) (f : Jets5) :=
  ∀ i j k : ℕ, a*i+b*j+c*k < n → diff t i j k f ∈ W

lemma van.add (hf : van t W a b c n f) (hq : van t W a b c n q) :
    van t W a b c n (f+q) := by
  intro i j k h
  rw [diff_add]
  exact W.add_mem (hf i j k h) (hq i j k h)

lemma van.dz (hf : van t W a b c n f) :
    van t W a b c (n-a) (pderiv 3 f) := by
  intro i j k h
  rw [diff_z]
  apply hf
  rw [Nat.mul_succ]
  omega

lemma van.dv (hf : van t W a b c n f) :
    van t W a b c (n-b) (pderiv 4 f) := by
  intro i j k h
  rw [diff_v]
  apply hf
  rw [Nat.mul_succ]
  omega

lemma van.dt (hf : van t W a b c n f) :
    van t W a b c (n-c) (pderiv t f) := by
  intro i j k h
  rw [diff_more]
  apply hf
  rw [Nat.mul_succ]
  omega

lemma van.first (hf : van t W a b c n f) (hn : 0 < n) : f ∈ W := by
  have hh := hf 0 0 0 (by simp [hn])
  rwa [diff_zero,mix,Function.iterate_zero_apply,Function.iterate_zero_apply] at hh

lemma van.mono (hf : van t W a b c n f) (hl : l ≤ n) :
    van t W a b c l f := fun i j k h => hf i j k (h.trans_le hl)

lemma van.start : van t W a b c 0 f := fun _ _ _ h => absurd h (Nat.not_lt_zero _)

end Rect

end
end Koala7054

end RectNormal7054

section RectThick7054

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


lemma van.mul (hf : van t W a b c n f) (hq : van t W a b c m q) :
    van t W a b c (n+m) (f*q) := by
  intro i j k
  induction i generalizing j k n m f q with
  | zero =>
    induction j generalizing k n m f q with
    | zero =>
      induction k generalizing n m f q with
      | zero =>
        intro h
        rw [diff_zero,mix,Function.iterate_zero_apply,Function.iterate_zero_apply]
        by_cases hn : 0 < n
        · exact W.mul_mem_right q (hf.first hn)
        exact W.mul_mem_left f (hq.first (by omega))
      | succ k ih =>
        intro h
        rw [←diff_more,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
          mul_comm q (pderiv t f),diff_add]
        rw [Nat.mul_succ] at h
        exact W.add_mem (ih hf hq.dt (by omega)) (ih hf.dt hq (by omega))
    | succ j ih =>
      intro h
      rw [←diff_v,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
        mul_comm q (pderiv 4 f),diff_add]
      rw [Nat.mul_succ] at h
      exact W.add_mem (ih (k:=k) hf hq.dv (by omega)) (ih (k:=k) hf.dv hq (by omega))
  | succ i ih =>
    intro h
    rw [←diff_z,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      mul_comm q (pderiv 3 f),diff_add]
    rw [Nat.mul_succ] at h
    exact W.add_mem (ih (j:=j) (k:=k) hf hq.dz (by omega)) (ih (j:=j) (k:=k) hf.dz hq (by omega))

def thick (t : Fin 5) (W : Ideal Jets5) (a b c n : ℕ) : Ideal Jets5 where
  carrier := {f | van t W a b c n f}
  add_mem' := fun {_ _} hf hq => van.add hf hq
  zero_mem' := by
    intro i j k h
    simp only [diff,mix,Function.iterate_fixed
      (map_zero (pderiv 4 : Derivation BaseField Jets5 Jets5)),
      Function.iterate_fixed (map_zero (pderiv 3 : Derivation BaseField Jets5 Jets5)),
      Function.iterate_fixed (map_zero (pderiv t : Derivation BaseField Jets5 Jets5))]
    exact W.zero_mem
  smul_mem' := by
    intro q f hf
    rw [smul_eq_mul]
    exact (van.mul (f:=q) van.start hf).mono (by omega)

lemma mem_thick : f ∈ thick t W a b c n ↔ van t W a b c n f := Iff.rfl

lemma thick_zero : thick t W a b c 0 = ⊤ := top_unique (fun _ _ => van.start)

lemma van.colon (hf : van t W a b c l f) :
    thick t W a b c (n-l) ≤ (thick t W a b c n).colon {f} := by
  intro q hq
  rw [Submodule.mem_colon_singleton,smul_eq_mul]
  exact (van.mul hq hf).mono (by omega)

end Rect

end
end Koala7054

end RectThick7054

section RectIntegrate7054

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


variable {I : Ideal Jets5}

def measure (hp : W.IsPrime) (t : Fin 5) (a b c : ℕ) (I : Ideal Jets5) (n : ℕ) : ℕ∞ :=
  localLength ((thick t W a b c n) ⊔ I) W hp

lemma measure.zero (hp : W.IsPrime) : measure hp t a b c I 0 = 0 := by
  have := hp
  rw [measure,thick_zero,top_sup_eq]
  unfold localLength
  rw [Module.length_quotient,Ideal.map_top]
  simp

lemma measure.step (hp : W.IsPrime) (hf : van t W a b c l f) (I : Ideal Jets5) (n : ℕ) :
    measure hp t a b c I n ≤ measure hp t a b c I (n-l) +
      measure hp t a b c (I ⊔ Ideal.span {f}) n := by
  unfold measure
  rw [length_cyclic _ _ hp f,sup_assoc]
  apply add_le_add_left
  apply length_mono
  refine sup_le ?_ ?_
  · intro q hq
    exact Submodule.mem_colon_singleton.mpr (Ideal.mem_sup_left
      (Submodule.mem_colon_singleton.mp (hf.colon hq)))
  · exact le_sup_right.trans Ideal.le_colon

theorem integrate {A B : ℕ → ℕ∞} (a0 : A 0 = 0) (hl : 0 < l)
    (rec : ∀ n, A n ≤ A (n-l) + B n)
    {p e : ℕ} (k h : ℕ∞)
    (leap : ∀ x : ℕ, x^(p+1) + (p+1)*l*x^p ≤ (x+l)^(p+1))
    (hb : ∀ x : ℕ, k * B x ≤ ↑((x+e)^p) * h) (n : ℕ) :
    ↑((p+1)*l) * k * A n ≤ ↑((n+e+l)^(p+1)) * h := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp [a0]
    calc
      _ ≤ ↑((p+1)*l) * k * (A (n-l) + B n) :=
        mul_le_mul_of_nonneg_left (rec n) zero_le
      _ ≤ ↑((n+e)^(p+1)) * h + ↑((p+1)*l) * (↑((n+e)^p) * h) := by
        rw [mul_add, mul_assoc _ k (B n)]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hb n) zero_le)
        by_cases hle : l ≤ n
        · simpa only [show n-l+e+l=n+e by omega] using ih (n-l) (by omega)
        rw [Nat.sub_eq_zero_of_le (by omega : n ≤ l),a0,mul_zero]
        exact bot_le
      _ = ↑((n+e)^(p+1)+(p+1)*l*(n+e)^p)*h := by rw [←mul_assoc,←add_mul,Nat.cast_add,←Nat.cast_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (leap _)) zero_le

end Rect

end
end Koala7054

end RectIntegrate7054

section RectUpper7054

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


lemma leap₁ (x y : ℕ) : x^(0+1) + (0+1)*y*x^0 ≤ (x+y)^(0+1) := by simp
lemma leap₂ (x y : ℕ) : x^(1+1) + (1+1)*y*x^1 ≤ (x+y)^(1+1) := by
  rw [show (x+y)^(1+1) = x^(1+1) + (1+1)*y*x^1 + y^2 by ring]
  exact Nat.le_add_right _ _
lemma leap₃ (x y : ℕ) : x^(2+1) + (2+1)*y*x^2 ≤ (x+y)^(2+1) := by
  rw [show (x+y)^(2+1) = x^(2+1) + (2+1)*y*x^2 + (3*x*y^2+y^3) by ring]
  exact Nat.le_add_right _ _

lemma one_upper (hp : W.IsPrime) (I : Ideal Jets5)
    (hf : van t W a b c l f) (hl : 0 < l) (n : ℕ) :
    ↑l * measure hp t a b c I n ≤
      ↑(n+l) * localLength (I ⊔ Ideal.span {f}) W hp := by
  have hb (x : ℕ) : 1 * measure hp t a b c (I ⊔ Ideal.span {f}) x ≤
      ↑((x+0)^0 : ℕ) * localLength (I ⊔ Ideal.span {f}) W hp := by
    simp only [pow_zero,Nat.cast_one,one_mul,measure]
    exact length_mono hp le_sup_right
  simpa using integrate (measure.zero _) hl (measure.step hp hf I)
    (p:=0) _ _ (fun x => leap₁ x _) hb n

lemma two_upper (hp : W.IsPrime) (I : Ideal Jets5)
    (hf : van t W a b c l f) (hl : 0 < l)
    (hq : van t W a b c m q) (hm : 0 < m) (n : ℕ) :
    ↑(2*l*m) * measure hp t a b c I n ≤
      ↑((n+m+l)^2) * localLength (I ⊔ Ideal.span {f} ⊔ Ideal.span {q}) W hp := by
  have hb (x : ℕ) : ↑m * measure hp t a b c (I ⊔ Ideal.span {f}) x ≤
      ↑((x+m)^1) * localLength (I ⊔ Ideal.span {f} ⊔ Ideal.span {q}) W hp := by
    rw [pow_one]
    exact one_upper hp _ hq hm _
  simpa only [Nat.cast_mul] using integrate (measure.zero _) hl (measure.step hp hf I)
    (p:=1) _ _ (fun x => leap₂ x _) hb n

lemma three_upper (hp : W.IsPrime) {r : Jets5} {d : ℕ}
    (hf : van t W a b c l f) (hl : 0 < l)
    (hq : van t W a b c m q) (hm : 0 < m)
    (hr : van t W a b c d r) (hd : 0 < d) (n : ℕ) :
    ↑(6*l*m*d) * localLength (thick t W a b c n) W hp ≤
      ↑((n+d+m+l)^3) * localLength (Ideal.span {f,q,r}) W hp := by
  have hb := two_upper hp (⊥ ⊔ Ideal.span {f}) hq hm hr hd
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure.zero _) hl (measure.step hp hf ⊥)
    (p:=2) _ _ (fun x => leap₃ x _) hb n
  have he : Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} = Ideal.span {f,q,r} := by
    rw [←Ideal.span_union,←Ideal.span_union]
    congr 1
    ext x
    simp
    tauto
  rw [←Nat.cast_mul,show (2+1)*l*(2*m*d)=6*l*m*d by ring,measure,sup_bot_eq,bot_sup_eq,he,←Nat.add_assoc n d m] at h
  exact h

end Rect

end
end Koala7054

end RectUpper7054

section RectTangent7054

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


section
variable {R F : Type*} [CommRing R] [CommRing F] [Algebra F R]
variable (D : Derivation F R R) {P : Ideal R} {u v : R}

lemma iterate_add (n : ℕ) (u v : R) : (D^[n]) (u+v) = (D^[n]) u + (D^[n]) v := by
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',ih,map_add,Function.iterate_succ_apply',
      Function.iterate_succ_apply']

lemma first_term (n : ℕ) (hu : ∀ k < n, (D^[k]) u ∈ P) (v : R) :
    (D^[n]) (u*v) - (D^[n]) u * v ∈ P := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,D.leibniz,
      smul_eq_mul,smul_eq_mul,mul_comm v,iterate_add,add_sub_assoc]
    have h1 := ih (fun k hk => hu k (by omega)) (D v)
    have h2 := ih (u:=D u) (fun k hk => by rw [←Function.iterate_succ_apply];exact hu _ (by omega)) v
    exact P.add_mem ((P.sub_mem_iff_left (P.mul_mem_right _ (hu _ (by omega)))).mp h1) h2

lemma first_order (n : ℕ) (hu : ∀ k < n, (D^[k]) u ∈ P) (hv : v ∈ P) :
    (D^[n+1]) (u*v) - ((n:R)+1) * (D^[n]) u * D v ∈ P := by
  induction n generalizing u with
  | zero =>
    simp only [Function.iterate_one,Function.iterate_zero_apply,D.leibniz,smul_eq_mul,
      Nat.cast_zero,zero_add,one_mul,add_sub_cancel_left]
    exact P.mul_mem_right _ hv
  | succ n ih =>
    rw [Function.iterate_succ_apply _ (n+1),D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm v,
      iterate_add,Nat.cast_succ]
    have h1 := first_term D (n+1) hu (D v)
    have h2 := ih (u:=D u) (fun k hk => by rw [←Function.iterate_succ_apply]; exact hu _ (by omega))
    rw [←Function.iterate_succ_apply] at h2
    convert P.add_mem h1 h2 using 1
    ring

lemma fixed_factor (n : ℕ) (hv : D v = 0) :
    (D^[n]) (u*v) = (D^[n]) u * v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,D.leibniz,hv,smul_zero,zero_add,
      smul_eq_mul,mul_comm v,Function.iterate_succ_apply']

end

end Rect

end
end Koala7054

end RectTangent7054

section RectThird7054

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


structure Axis (W : Ideal Jets5) (t : Fin 5) (q : Jets5) : Prop where
  mem : q ∈ W
  z : pderiv 3 q = 0
  v : pderiv 4 q = 0
  live : pderiv t q ∉ W

lemma Axis.mix_product (h : Axis W t q) (f : Jets5) (i j : ℕ) :
    mix i j (f*q) = mix i j f * q := by
  rw [mix,fixed_factor _ _ h.v,fixed_factor _ _ h.z,mix]

lemma Axis.cancel (hp : W.IsPrime) (h : Axis W t q) (hc : 0 < c) (hn : n ≤ p7000)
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
      have hle : k+1 ≤ c*(k+1) := Nat.le_mul_of_pos_left _ hc
      omega
    have hu : ((k : Jets5)+1) ∉ W := by
      rw [←Nat.cast_succ]
      exact small_cast5 W (by omega) hk
    exact (hp.mem_or_mem ((hp.mem_or_mem hv).resolve_right h.live)).resolve_left hu

lemma Axis.colon (hp : W.IsPrime) (h : Axis W t q) (hc : 0 < c) (hn : n ≤ p7000) :
    (thick t W a b c n).colon {q} ≤ thick t W a b c (n-c) := by
  intro f hf
  rw [Submodule.mem_colon_singleton,smul_eq_mul] at hf
  exact h.cancel hp hc hn hf

lemma Axis.surface (h : Axis W t q) (hn : 0 < n) :
    thick t W a b c n ⊔ Ideal.span {q} ≤ filtered W (stair i j a b (n-1)) := by
  apply sup_le
  · intro f hf
    rw [filtered_iff lower_stair]
    intro u hu
    obtain ⟨_,_,he⟩ := stair_iff.mp hu
    rw [←diff_zero t]
    exact (mem_thick.mp hf) _ _ _ (by omega)
  rw [Ideal.span_singleton_le_iff_mem]
  intro v _ f
  rw [h.mix_product]
  exact W.mul_mem_left _ h.mem

end Rect

end
end Koala7054

end RectThird7054
