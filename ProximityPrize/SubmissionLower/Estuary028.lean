-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary027

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- MereScreen71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem pair_bound71 (hg : Sprig71 r g t a) (hd : a ≤ 131500)
    {y : K} (hz : z ∈ t) (hy : y ∈ t) (hne : y ≠ z) :
    (marks r (g z) ∩ marks r (g y)).card ≤ 131500 := by
  have hp : (marks r (g z) ∩ marks r (g y)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (fun he => hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem except_one71 (hg : Sprig71 r g t a) (hd : a ≤ 131500) :
    ∃ y : K, ∀ z ∈ t, z ≠ y → (marks r (g z)).card ≤ 197000 := by
  by_cases h : ∃ y ∈ t, 197000 < (marks r (g y)).card
  · obtain ⟨y,hy,hμ⟩ := h
    refine ⟨y,fun z hz hne => ?_⟩
    have hp := pair_bound71 hg hd hy hz hne
    have hs := card_le_univ (marks r (g y) ∪ marks r (g z))
    rw [IRSProfile.card_index] at hs
    have ht := card_union_add_card_inter (marks r (g y)) (marks r (g z))
    omega
  push Not at h
  exact ⟨0,fun z hz _ => h z hz⟩
theorem on_marks71 (hg : Sprig71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131500) (hz : z ∈ u) (hb : eval (x z) B ≠ 0) (i : I) :
    eval (x z) (tests 131500 shift (baseF ∘ r) B G i) = 0 ↔ i ∈ marks r (g z) := by
  change eval (x z) (readErrors _ r B G i) = 0 ↔ _
  rw [value hc hz ((hg.degree _ (hs hz)).trans hd),mul_eq_zero,
    (map_eq_zero_iff _ baseF.injective),sub_eq_zero,marks,mem_filter]
  simp only [mem_univ,true_and,(pow_ne_zero _ hb),false_or]
end Koala73.Slices.Orbit.MereScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem no_distribution71 (hg : Sprig71 r g t a) (hd : a ≤ 131500) (hfull : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131500)
    (hμ : 0 < s) (hm : m ≤ 10*s) (hn : n ≤ 2*s)
    (hB : WeightCap v n B) (hG : ∀ l ≤ 131500, WeightCap v (m+l*n) (G l))
    (hp : P.IsPrime) (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (hb : B ∉ P) (i : J) (hi : v i ≤ m) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (W : Weights u x v P 262144) (hw : 230400*(s : ℚ) ≤ W.total) : False := by
  obtain ⟨y,hy⟩ := except_one71 hg hd
  let c := u.filter fun z => eval (x z) B ≠ 0 ∧ z ≠ y
  have hu : c ⊆ u := filter_subset _ _
  have hf (z : K) (hz : z ∈ c) : eval (x z) B ≠ 0 ∧ z ≠ y := (mem_filter.mp hz).2
  have h : Tarn71.Codes c univ (fun z => marks r (g z)) := by
    refine ⟨by rw [card_univ,IRSProfile.card_index],fun _ _ => subset_univ _,
      fun z hz => hfull _ (hs (hu hz)),fun z hz => hy z (hs (hu hz)) (hf z hz).2,
      fun z hz z' hz' hne => pair_bound71 hg hd (hs (hu hz)) (hs (hu hz')) hne⟩
  have hL (z : K) : WeightCap v m (MvPolynomial.X i - C (x z i)) :=
    ((WeightCap.var (w := v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
  have hh : B * (MvPolynomial.X i - C (x y i)) ∉ P :=
    fun hh => (hv y) ((hp.mem_or_mem hh).resolve_left hb)
  let D := W.trim hu
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hμ
  have hm' : (m : ℚ) ≤ 10*s := by exact_mod_cast hm
  have hn' : (n : ℚ) ≤ 2*s := by exact_mod_cast hn
  have ht : 230300*(s : ℚ) ≤ D.total := by
    have hq := W.retain hu (by decide) hh (hB.mul (hL y)) (by
      intro z hz hu'
      rw [map_mul,map_sub,eval_X,eval_C]
      by_cases he : eval (x z) B = 0
      · rw [he,zero_mul]
      have hzy : z = y := by
        by_contra hne
        exact hu' (mem_filter.mpr ⟨hz,he,hne⟩)
      rw [hzy,sub_self,mul_zero])
    change W.total - ((↑(n+m) : ℚ)+1) ≤ D.total at hq
    push_cast at hq
    linarith only [hw,hq,hs',hm',hn']
  have ha (z : K) (hz : z ∈ c) : 1000*D.m z ≤ D.total := by
    have he := D.atom (by decide) (hv z) (hL z) hz (by rw [map_sub,eval_X,eval_C,sub_self])
    linarith only [he,ht,hs',hm']
  exact D.contradiction_tarn71 h hμ hm hn ht ha shift (baseF ∘ r) shift_inj (fun i _ => shift_ne i)
    (fun z hz => (hf z hz).1) (fun q hq z hz => hon _ hq _ (hu hz))
    (fun z hz i _ => on_marks71 hg hd hs hc (hu hz) (hf _ hz).1 i) hB hG
end Koala73.Slices.Orbit.MereScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem varying71 [Finite J] (hp : 0 < dim P) (x : K → J → Generic) :
    ∃ i : J, ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P := by
  by_contra! he
  choose f hf using he
  have hs : zeroLocus Generic P ⊆ {fun i => x (f i) i} := by
    intro y hy
    apply Set.mem_singleton_iff.mpr
    funext i
    simpa [sub_eq_zero] using hy _ (hf i)
  have he := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero P).mp
    ((Set.finite_singleton _).subset hs)
  exact hp.ne' he
theorem ban71 [Fintype J] (hg : Sprig71 r g t a) (hd : a ≤ 131500) (hfull : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131500)
    (hμ : 0 < s) (hm : m ≤ 10*s) (hn : n ≤ 2*s) (hv : ∀ i, v i ≤ m)
    (hB : WeightCap v n B) (hG : ∀ l ≤ 131500, WeightCap v (m+l*n) (G l))
    {T : Finset (J → Generic)} {b : ℚ} {c : J → Generic}
    (h : Concentrated b T P) (hb : 230400*(s : ℚ) ≤ b)
    (hw : ∀ i, 0 < v i)
    (hj : ∀ y ∈ sites T P, ∃ z ∈ u, project v c y = x z)
    (hon : ∀ q ∈ downstairs v c P, ∀ z ∈ u, eval (x z) q = 0)
    (ha : B ∉ downstairs v c P) : False := by
  obtain ⟨W,hW⟩ := h.weights (lt_of_lt_of_le (by positivity) hb) 262144 hj
  obtain ⟨i,hi⟩ := varying71 (positive_down (c := c) h.positive hw) x
  exact no_distribution71 hg hd hfull hs hc hμ hm hn hB hG (prime_down h.prime) hon ha i (hv i) hi
    W (hb.trans_eq hW.symm)
end Koala73.Slices.Orbit.MereScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
abbrev Slots71 := Option (Fin (131500+1))
def width71 (m n : ℕ) : Slots71 → ℕ
  | none => n
  | some l => m + l.val*n
def pack71 (B : Forms J) (G : ℕ → Forms J) : Slots71 → Forms J
  | none => B
  | some l => G l.val
def slot71 (l : ℕ) : Slots71 := some ⟨min l 131500,Nat.lt_succ_of_le (min_le_right _ _)⟩
def coords71 (x : K → J → Generic) (B : Forms J) (G : ℕ → Forms J) (z : K) (i : Slots71) :=
  eval (x z) (pack71 B G i)
theorem pack_slot71 (hl : m ≤ 131500) : pack71 B G (slot71 m) = G m := by
  simp only [slot71,pack71,min_eq_left hl]
theorem price_slot71 (m n : ℕ) (l : ℕ) : width71 m n (slot71 l) ≤ m + l*n := by
  simp only [slot71,width71]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
theorem from_coordinates71 (hc : OnCurve x g u B G 131500) :
    OnCurve (coords71 x B G) g u (MvPolynomial.X none)
      (fun l => MvPolynomial.X (slot71 l)) 131500 := by
  intro z hz l hl
  rw [eval_X,eval_X,coords71,coords71,pack_slot71 hl]
  exact hc z hz l hl
theorem moves71 (hc : OnCurve x g u B G 131500) (hz : z ∈ u) :
    coords71 x B G z (slot71 0) = toGeneric (g z) := by
  rw [coords71,pack_slot71 (by decide),hc z hz _ (by decide)]
  simp
end Koala73.Slices.Orbit.MereScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
theorem by_lift71 {σ : Type} [Finite σ] {s : ℕ}
    (hg : Sprig71 r g t a) (hd : a ≤ 131500) (hfull : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131500)
    (hμ : 0 < s) (hm : m ≤ 10*s) (hn : n ≤ 2*s)
    (hv : ∀ y, ∃ z ∈ sees x B u, g z ≠ g y)
    {T : Finset (σ → Generic)} {P : Ideal (Forms σ)} {b : ℚ} {F : Slots71 → Forms σ}
    (h : Concentrated b T P) (hb : 230400*(s : ℚ) ≤ b)
    (hf : ∀ i, (F i).totalDegree ≤ width71 m n i)
    (hj : ∀ x₀ ∈ sites T P, ∃ z ∈ u, ∀ i, eval x₀ (F i) = coords71 x B G z i)
    (hr : ∀ z ∈ u, ∃ x₀ ∈ sites T P, ∀ i, eval x₀ (F i) = coords71 x B G z i) : False := by
  let Q : Ideal (Forms Slots71) := P.comap (aeval (R:=Generic) F).toRingHom
  have hon (q : Forms Slots71) (hq : q ∈ Q) (z : K) (hz : z ∈ u) :
      eval (coords71 x B G z) q = 0 := by
    obtain ⟨x₀,hX,hX'⟩ := hr z hz
    rw [←mapped_eval hX',←aeval_eq_eval]
    exact (mem_filter.mp hX).2 _ hq
  obtain ⟨W,hW⟩ := h.mapped_weights (lt_of_lt_of_le (by positivity) hb) 262144 hf hj
  apply no_distribution71 hg hd hfull hs (from_coordinates71 hc) hμ hm hn
    (WeightCap.var (w := width71 m n) none)
    (fun l _ => (WeightCap.var (w := width71 m n) _).mono (price_slot71 m n l))
    (h.prime.comap _) hon _ (slot71 0) (by exact (price_slot71 m n 0).trans (by simp)) _
    W (hb.trans_eq hW.symm)
  · intro he
    obtain ⟨z,hz,_⟩ := hv 0
    obtain ⟨hz,hnz⟩ := mem_filter.mp hz
    have h0 := hon _ he _ hz
    rw [eval_X] at h0
    exact hnz h0
  · intro y he
    obtain ⟨z,hz,_⟩ := hv y
    have hz' := (mem_filter.mp hz).1
    obtain ⟨z',hz₁,hne⟩ := hv z
    have hz₂ := (mem_filter.mp hz₁).1
    have h0 := hon _ he _ hz'
    have h1 := hon _ he _ hz₂
    rw [map_sub,eval_X,eval_C,moves71 hc hz'] at h0
    rw [map_sub,eval_X,eval_C,moves71 hc hz₂] at h1
    exact hne (injGeneric ((sub_eq_zero.mp h1).trans (sub_eq_zero.mp h0).symm))
end Koala73.Slices.Orbit.MereScreen71
end
end

/- MereRidge71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
abbrev gen (p : Series) : Forms := MvPolynomial.map toGeneric p
def jet (g : Decoders) (z : K) (i : J) := Polynomial.hasseDeriv i.val (g z)
def atJet (g : Decoders) (z : K) (i : J) := toGeneric (jet g z i)
theorem jet0 (g : Decoders) (z : K) : jet g z (0 : J) = g z := by
  change Polynomial.hasseDeriv 0 _ = _
  simp
theorem to_curve (g : Decoders) (z : K) (p : Series) :
    eval (atJet g z) (gen p) = toGeneric (eval (jet g z) p) := by
  rw [gen,eval_map,eval₂_comp]; rfl
structure Scale (k : ℕ) where
  base : ℕ
  rise : ℕ
  slack : ℕ
  s : ℕ
  pos : 0 < base
  s_pos : 0 < s
  speed : slack + rise ≤ 2*s
  limit : slack < base+k*rise ∨ 2*slack+rise ≤ 2*s
  width : base+k*rise ≤ 10*s
  small : base+k*rise+slack < 2130706433
  order : k < 2130706433
namespace Scale
variable (W : Scale k)
def wt (i : J) := W.base + i.val*W.rise
def top := W.base + k*W.rise + W.slack
def rate (i : ℕ) := if i=k+1 then W.top+1 else 230400*W.s
def budget := 230400*W.s
theorem wpos (i : J) : 0 < W.wt i := W.pos.trans_le (Nat.le_add_right ..)
theorem wsz (i : J) : W.wt i ≤ W.base+k*W.rise :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)) _
theorem wchar (i : J) : (W.wt i : Generic) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt (W.wpos i)
    ((W.wsz i).trans_lt (by have := W.small;omega))
    ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
theorem rate_pos (i : ℕ) : 0 < W.rate i := by
  have := W.s_pos
  rw [rate];split <;> omega
def room (l : ℕ) := allowance W.rate (k+1) < l * ∏ i, W.wt i
end Scale
end Koala73.Slices.Orbit.MereRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
structure SpaceSample (W : Scale k) (g : Decoders) (t : Finset K) (b : ℕ) where
  c : At
  T : Finset At
  P : Ideal Forms
  dense : Concentrated b T P
  proj : ∀ x ∈ T, ∃ z ∈ t, project W.wt c x = atJet g z
abbrev Cloud (W : Scale k) (g : Decoders) (t : Finset K) :=
  SpaceSample W g t W.budget
theorem lower (V : SpaceSample W g t (W.top+1)) {p : Series}
    (hn : p ≠ 0) (hc : WeightCap W.wt W.top p) (hv : ∀ z ∈ t, eval (jet g z) p = 0) :
    dim V.P ≤ k := by
  have he : pull W.wt V.c (gen p) ∈ V.P := by
    refine V.dense.impose (by positivity) (by decide : 0 < 1) ?_ ?_
    · intro x hx
      obtain ⟨z,hz,hp⟩ := V.proj x (mem_filter.mp hx).1
      rw [thick_one,aeval_eq_eval,eval_pull,hp,to_curve,hv z hz,map_zero]
    · rw [Nat.cast_one,mul_one]
      exact_mod_cast ((hc.mapped toGeneric).fee V.c).trans_lt (Nat.lt_succ_self _)
  have hh : pull W.wt V.c (gen p) ≠ 0 :=
    (map_ne_zero_iff _ (pull_injective _ W.wpos _)).mpr
      ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
  have hdim := natDegree_affineHilbertPolynomial_le_of_mem hh he
  rwa [show Nat.card J = k+1 by simp, Nat.add_sub_cancel] at hdim
namespace SpaceSample
variable (V : Cloud W g t)
def locus := downstairs W.wt V.c V.P
theorem prime : V.locus.IsPrime := prime_down V.dense.prime
def labels := t.filter fun z => ∃ x ∈ sites V.T V.P, project W.wt V.c x = atJet g z
theorem sub (hz : z ∈ V.labels) : z ∈ t := (mem_filter.mp hz).1
theorem on {p : Forms} (he : p ∈ V.locus) (hz : z ∈ V.labels) :
    eval (atJet g z) p = 0 := by
  obtain ⟨x,hx,hx'⟩ := (mem_filter.mp hz).2
  rw [←hx',←aeval_eq_eval]
  exact point_down (mem_filter.mp hx).2 _ he
end SpaceSample
end Koala73.Slices.Orbit.MereRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
structure Regular (V : Cloud W g t) (i : J) (p : Series) : Prop where
  zero : gen p ∈ V.locus
  cap : WeightCap W.wt W.slack p
  last : ∀ j ∈ p.vars, j.val ≤ i.val
  diff : gen (pderiv i p) ∉ V.locus
theorem low_total {q : Forms} (hp : WeightCap W.wt W.slack q) : q.totalDegree ≤ W.slack := by
  apply Finset.sup_le
  intro e he
  have hh := hp.decrease (fun _ => 1) W.wpos e he
  rwa [←Finsupp.degree_eq_weight_one] at hh
theorem reduce (V : Cloud W g t) (hn : gen p ≠ 0) (hv : gen p ∈ V.locus)
    (hp : WeightCap W.wt W.slack p) (m : ℕ) (hm : (gen p).totalDegree ≤ m) :
    ∃ i q, Regular V i q := by
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    have hu : (gen p).vars.Nonempty := by
      by_contra hx
      have he := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hx)
      have hc : (gen p).coeff 0 ≠ 0 := fun hz => hn (by rw [he,hz,map_zero])
      have hunit : IsUnit (gen p) := he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
      exact V.prime.ne_top (Ideal.eq_top_of_isUnit_mem V.locus hv hunit)
    let i := (gen p).vars.max' hu
    have hi : i ∈ (gen p).vars := max'_mem _ _
    let q := pderiv i p
    by_cases hq : gen q ∈ V.locus
    · have hd : (gen p).totalDegree < 2130706433 := (low_total (hp.mapped toGeneric)).trans_lt (by have := W.small;omega)
      have he : gen q = pderiv i (gen p) := by rw [gen,gen,←pderiv_map]
      have ha := active_partial hd hi
      have hb := partial_degree _ ha
      exact ih (gen q).totalDegree (by rw [he]; omega) (by rwa [he]) hq
        ((hp.pd _).mono (Nat.sub_le ..)) le_rfl
    refine ⟨i,p,hv,hp,fun j hj => ?_,hq⟩
    have hh : j ∈ (gen p).vars := by rwa [gen,vars_map_of_injective _ injGeneric]
    exact show j ≤ i from le_max' _ _ hh
theorem no_deriv (hc : WeightCap W.wt n p) (hi : n < W.wt i) : pderiv i p = 0 := by
  by_contra! hn
  obtain ⟨a,ha⟩ := support_nonempty.mpr hn
  have hx : a + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact mem_support_iff.mp ha)
  have hu := hc _ hx
  rw [map_add,Finsupp.weight_single,one_smul] at hu
  omega
theorem Regular.next_index (h : Regular V i p) (hb : W.slack < W.base+k*W.rise) : i.val < k := by
  by_contra! hn
  have he : i.val = k := le_antisymm (Nat.le_of_lt_succ i.isLt) hn
  have hc := no_deriv (i:=i) h.cap (by rw [Scale.wt,he];exact hb)
  apply h.diff
  rw [hc,gen,map_zero]
  exact V.locus.zero_mem
end Koala73.Slices.Orbit.MereRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
def curve (i : J) (g : Decoders) (z : K) (j : J) := if j.val ≤ i.val then jet g z j else 0
def stride (i j : J) : Series :=
  if h : j.val < i.val then
    C ((j.val + 1 : ℕ) : Polynomial K) * MvPolynomial.X (⟨j.val+1,by omega⟩ : J)
  else 0
theorem stride_zero (i : J) : stride i i = 0 := by simp [stride]
theorem stride_eval (i : J) (g : Decoders) (z : K) (j : J) (ht : j ≠ i) :
    eval (curve i g z) (stride i j) = Polynomial.derivative (curve i g z j) := by
  by_cases he : j.val < i.val
  · simp only [stride,he,dite_true,map_mul,eval_C,eval_X,curve,jet,
      show j.val+1 ≤ i.val by omega,he.le,ite_true]
    have hg := DFunLike.congr_fun (Polynomial.hasseDeriv_comp 1 j.val) (g z)
    rw [Polynomial.hasseDeriv_one,add_comm 1,Nat.choose_one_right] at hg
    rw [LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at hg
    exact hg.symm
  have hh : ¬ j.val ≤ i.val := fun hu => ht (Fin.ext (Nat.le_antisymm hu (by omega)))
  simp [stride,he,curve,hh]
theorem curve_eq {q : Series} (h : ∀ j ∈ q.vars, j.val ≤ i.val)
    (g : Decoders) (z : K) : eval (curve i g z) q = eval (jet g z) q := by
  refine hom_congr_vars ?_ ?_ rfl
  · apply RingHom.ext; intro r; simp
  intro j hj _
  simp [curve,h j hj]
theorem stride_cost (W : Scale k) (i j : J) : WeightCap W.wt (W.wt j+W.rise) (stride i j) := by
  rw [stride]
  split
  · refine ((WeightCap.var (w:=W.wt) _).scal _).mono ?_
    simp [Scale.wt,Nat.succ_mul,Nat.add_assoc]
  exact WeightCap.zero
theorem shift_cap {m : ℕ} {q : Series} (hc : WeightCap W.wt m q) (i : J) :
    WeightCap W.wt (m+W.rise) (along (stride i) q) := by
  apply ((hc.via (dotC_support q)).mono (Nat.le_add_right ..)).add
  apply WeightCap.sum
  intro j _
  exact hc.pd_mul j (stride_cost W i j)
theorem along_at (v : J → Series) (y : J → Polynomial K) (q : Series)
    (hv : ∀ j ∈ q.vars, eval y (v j) = Polynomial.derivative (y j)) :
    eval y (along v q) = Polynomial.derivative (eval y q) := by
  let u := fun j => (C (Polynomial.derivative (y j)) : Series)
  rw [←along_eval u y (by simp [u]),along,along,map_add,map_add,map_sum,map_sum]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ q.vars
  · rw [map_mul,map_mul,hv j hj]
    simp [u]
  rw [pderiv_eq_zero_of_notMem_vars hj,zero_mul,zero_mul]
theorem shift_eval {l : J} (h : Regular V i p) (hl : l.val = i.val+1)
    (hz : z ∈ V.labels) :
    eval (jet g z) (along (stride l) p) = 0 ∧
    eval (curve l g z) (along (stride l) p) = 0 := by
  have h0 := V.on h.zero hz
  rw [to_curve] at h0
  have he := (map_eq_zero_iff _ injGeneric).mp h0
  have h1 (j : J) (hj : j ∈ p.vars) : j.val < l.val := by have := h.last j hj; omega
  constructor
  · rw [along_at _ _ p,he,map_zero]
    intro j hj
    have hh := h1 j hj
    have hc := stride_eval l g z j (by intro eq; rw [eq] at hh; exact lt_irrefl _ hh)
    simp only [stride,hh,dite_true,map_mul,eval_C,eval_X,curve,
      show j.val+1 ≤ l.val by omega,hh.le,ite_true] at hc ⊢
    exact hc
  · rw [along_at _ _ p,curve_eq (fun j hj => (h1 j hj).le),he,map_zero]
    intro j hj
    exact stride_eval _ _ _ _ (Fin.ne_of_val_ne (h1 j hj).ne)
theorem partial_sub (i : J) (p : Series) : (pderiv i p).vars ⊆ p.vars := by
  intro j hj
  rw [←vars_map_of_injective _ injGeneric] at hj ⊢
  rw [←pderiv_map] at hj
  exact partial_vars hj
namespace Regular
variable {l : Fin (k+1)} (h : Regular V i p) (hl : l.val = i.val + 1)
include h hl
theorem absent : l ∉ p.vars := by
  intro he
  have := h.last _ he
  omega
theorem slope :
    pderiv l (along (stride l) p) = pderiv i p * C ((i.val+1 : ℕ) : Polynomial K) := by
  have hv : ∀ j, j ≠ i → pderiv l (stride l j) = 0 := by
    intro j hji
    rw [stride]
    split
    next hj =>
      have hn : (⟨j.val+1, by omega⟩ : J) ≠ l :=
        fun he => hji (Fin.ext (by have he' := congrArg Fin.val he; simp only at he'; omega))
      rw [pderiv_mul,pderiv_C,pderiv_X_of_ne hn,zero_mul,mul_zero,zero_add]
    rw [map_zero]
  rw [partial_along (h.absent hl) hv,stride,dite_eq_left (by omega)]
  have he : (⟨i.val+1, by omega⟩ : J) = l := Fin.ext hl.symm
  rw [he,pderiv_mul,pderiv_C,pderiv_X_self,zero_mul,zero_add,mul_one]
theorem affine : pderiv l (pderiv l (along (stride l) p)) = 0 := by
  rw [h.slope hl,pderiv_mul,pderiv_C,pderiv_comm l i,pderiv_eq_zero_of_notMem_vars (h.absent hl),
      map_zero,zero_mul,mul_zero,zero_add]
theorem seen : gen (pderiv l (along (stride l) p)) ∉ V.locus := by
  rw [h.slope hl,gen,map_mul,map_C]
  have hc : ((i.val+1 : ℕ) : Generic) ≠ 0 := by
    intro he
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := W.order;omega)
      ((CharP.cast_eq_zero_iff Generic 2130706433 _).mp he)
  intro he
  have hm := (V.prime.mem_or_mem he).resolve_left h.diff
  rw [map_natCast] at hm
  exact V.prime.ne_top (V.locus.eq_top_of_isUnit_mem hm ((isUnit_iff_ne_zero.mpr hc).map C))
end Regular
end Koala73.Slices.Orbit.MereRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
open Motion
structure Affine (V : Cloud W g t) (i : J) (p : Series) : Prop where
  cap : WeightCap W.wt (W.wt i+W.slack) p
  bare : pderiv i (pderiv i p) = 0
  vanish : ∀ {z}, z ∈ V.labels → eval (curve i g z) p = 0
  seen : gen (pderiv i p) ∉ V.locus
theorem base_cap (h : Affine V i p) : WeightCap W.wt W.slack (pderiv i p) :=
  (h.cap.pd i).mono (by omega)
def evolve (h : Affine V i p) : Motion W.wt (2*W.s) K where
  base := pderiv i p
  drift := along (stride i) (pderiv i p)
  vector := Motion.topStep i (stride i) p
  low := (base_cap h).mono ((Nat.le_add_right ..).trans W.speed)
  low' := (shift_cap (base_cap h) _).mono W.speed
  steps := by
    intro j
    rw [Motion.topStep]
    split
    next he =>
      subst j
      exact (shift_cap h.cap i).neg.mono (by have := W.speed;omega)
    · exact ((stride_cost W i j).mul (base_cap h)).mono (by have := W.speed;omega)
theorem evolve_path (h : Affine V i p) (ht : z ∈ V.labels) :
    (evolve h).Path (curve i g z) := by
  let x := curve i g z
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := stride_eval i g z
  have hz : eval x p = 0 := h.vanish ht
  constructor
  · change eval x (along v (pderiv i p)) = Polynomial.derivative (eval x (pderiv i p))
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) (pderiv i p)
    rw [←he,along,along,map_add,map_add,map_sum,map_sum]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun j _ => ?_
    by_cases hx : j = i
    · rw [hx,h.bare,zero_mul,zero_mul]
    rw [map_mul,map_mul,hs j hx]
    simp [u]
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
def clamp (i : J) : Forms →ₐ[Generic] Forms :=
  aeval fun j => if j.val ≤ i.val then MvPolynomial.X j else 0
theorem clamp_price (i : J) {w : J → ℕ} {m : ℕ} {q : Forms}
    (h : WeightCap w m q) : WeightCap w m (clamp i q) := by
  refine h.substitute (clamp i).toRingHom ?_ ?_
  · intro c; change WeightCap w 0 (clamp i (C c))
    rw [clamp,aeval_C]; exact WeightCap.const _
  · intro j; change WeightCap w (w j) (clamp i (MvPolynomial.X j))
    rw [clamp,aeval_X]; split
    · exact WeightCap.var _
    · exact WeightCap.zero
theorem clamp_apply (i : J) (z : K) (f : Decoders) (q : Series) :
    eval (atJet f z) (clamp i (gen q)) = toGeneric (eval (curve i f z) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [clamp,gen]
  | add q r hq hr =>
    rw [show gen (q+r) = gen q + gen r by simp [gen],map_add,map_add,hq,hr,map_add,map_add]
  | mul_X q j hq =>
    rw [show gen (q * MvPolynomial.X j) = gen q * MvPolynomial.X j by simp [gen],map_mul,map_mul,hq,map_mul,map_mul,eval_X,clamp,aeval_X]
    have h : atJet f z j = toGeneric (jet f z j) := by rfl
    unfold curve
    split <;> simp [h]
structure Witness (V : Cloud W g t) (i : J) (p : Series) where
  field : Motion W.wt (2*W.s) K
  path : ∀ {z}, z ∈ V.labels → field.Path (curve i g z)
  visible : gen p ∉ V.locus
  bound : WeightCap W.wt (2*W.s) p
  sameBase : ∀ z, toGeneric (eval (curve i g z) field.base) = eval (atJet g z) (gen p)
abbrev gate (_i : J) (p : Series) := gen p
def factor (i : J) (p : Series) (g : Decoders) (z : K) := eval (atJet g z) (gate i p)
theorem gate_cost (h : Witness V i p) : WeightCap W.wt (2*W.s) (gate i p) :=
  h.bound.mapped toGeneric
theorem gate_active (h : Witness V i p) : gate i p ∉ V.locus := h.visible
theorem factor_eq (h : Witness V i p) (z : K) :
    toGeneric (eval (curve i g z) h.field.base) = factor i p g z := h.sameBase z
theorem shifted {l : J} (h : Regular V i p) (hl : l.val = i.val+1) : Affine V l (along (stride l) p) :=
  ⟨(shift_cap h.cap _).mono (by unfold Scale.wt;rw [hl,Nat.succ_mul]; omega),h.affine hl,fun hz => (shift_eval h hl hz).2,h.seen hl⟩
def carry {l : J} (h : Regular V i p) (hl : l.val = i.val+1) :
    Witness V l (pderiv l (along (stride l) p)) where
  field := evolve (shifted h hl)
  path := fun hz => evolve_path (shifted h hl) hz
  visible := h.seen hl
  bound := (base_cap (shifted h hl)).mono ((Nat.le_add_right ..).trans W.speed)
  sameBase := by
    intro z
    rw [to_curve]
    change toGeneric (eval (curve l g z) (pderiv l (along (stride l) p))) = _
    simp only [h.slope hl,map_mul,eval_C]
    have hh : ∀ j ∈ (pderiv i p).vars, j.val ≤ l.val := by
      intro j hj
      have := h.last j (partial_sub i p hj)
      omega
    rw [curve_eq hh]
def top (h : Affine V (Fin.last k) p) : Witness V (Fin.last k) (pderiv (Fin.last k) p) where
  field := evolve h
  path := fun hz => evolve_path h hz
  visible := h.seen
  bound := (base_cap h).mono ((Nat.le_add_right ..).trans W.speed)
  sameBase := by
    intro z
    have he : curve (Fin.last k) g z = jet g z := by
      funext j
      unfold curve
      rw [ite_eq_left (Nat.le_of_lt_succ j.isLt : j.val ≤ (Fin.last k).val)]
    rw [he,to_curve]
    rfl
end Koala73.Slices.Orbit.MereRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
def traceJet (h : Witness V i p) (j : ℕ) : Series :=
  h.field.follow (MvPolynomial.X 0) j
theorem trace_cost (h : Witness V i p) (j : ℕ) :
    WeightCap W.wt (W.base+k*W.rise+j*(2*W.s)) (traceJet h j) :=
  h.field.follow_bound (m := W.base+k*W.rise) ((WeightCap.var (w:=W.wt) 0).mono (W.wsz 0)) _
theorem trace_value (h : Witness V i p) (j : ℕ) (hz : z ∈ V.labels) :
    toGeneric (eval (curve i g z) (traceJet h j)) =
      factor i p g z ^ j * toGeneric (Polynomial.derivative^[j] (g z)) := by
  have he : curve i g z 0 = g z := by rw [curve,ite_eq_left (show (0 : J).val ≤ i.val from Nat.zero_le _),jet0]
  rw [traceJet,Motion.follow_apply _ (h.path hz),eval_X,he,map_mul,map_pow,factor_eq]
def reader (h : Witness V i p) (m j : ℕ) : Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    (gate i p ^ (m-j) * clamp i (gen (traceJet h j)))
theorem reader_cost (h : Witness V i p) {j : ℕ} (hj : j ≤ m) :
    WeightCap W.wt (W.base+k*W.rise+m*(2*W.s)) (reader h m j) := by
  have hc := (trace_cost h j).mapped toGeneric
  refine ((((gate_cost h).pow (m-j)).mul (clamp_price i hc)).mono ?_).scal _
  have := Nat.mul_le_mul_right (2*W.s) hj
  simp only [Nat.sub_mul]
  omega
theorem reader_apply (h : Witness V i p) {j : ℕ} (hj : j ≤ m)
    (hm : m < 2130706433) (hz : z ∈ V.labels) :
    eval (atJet g z) (reader h m j) =
      factor i p g z ^ m * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [reader,map_mul,eval_C,map_mul,map_pow,clamp_apply,trace_value h j hz,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt hm)),map_mul]
  have he := Nat.sub_add_cancel hj
  conv_rhs => lhs; rw [←he,pow_add]
  unfold factor
  ring
end Koala73.Slices.Orbit.MereRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
open Motion
def fitted (U : Motion W.wt (W.slack+W.rise) K)
    (hb : WeightCap W.wt W.slack U.base)
    (hs : 2*W.slack+W.rise ≤ 2*W.s) : Motion W.wt (2*W.s) K where
  base := U.base^2
  drift := C 2 * U.run U.base
  vector := fun j => U.vector j * U.base
  low := (hb.pow _).mono (by omega)
  low' := ((U.run_bound hb).scal _).mono (by omega)
  steps := fun j => ((U.steps j).mul hb).mono (by omega)
theorem fitted_path (U : Motion W.wt (W.slack+W.rise) K)
    (hb : WeightCap W.wt W.slack U.base) (hs : 2*W.slack+W.rise ≤ 2*W.s)
    {x : J → Polynomial K}
    (ht : ∀ j, eval x (U.vector j) = eval x U.base * Polynomial.derivative (x j)) :
    (fitted U hb hs).Path x := by
  have h := U.on_square ht
  exact ⟨h.deriv,h.track⟩
structure Rule (V : Cloud W g t) (i : J) (p : Series) : Prop where
  cap : WeightCap W.wt (W.wt i+W.slack) p
  vanish : ∀ {z}, z ∈ V.labels → eval (curve i g z) p = 0
  seen : gen (pderiv i p) ∉ V.locus
  last : ∀ j ∈ p.vars, j.val ≤ i.val
theorem Rule.price (h : Rule V i p) : WeightCap W.wt W.slack (pderiv i p) :=
  (h.cap.pd i).mono (by omega)
def raw (h : Rule V i p) : Motion W.wt (W.slack+W.rise) K where
  base := pderiv i p
  vector := topStep i (stride i) p
  drift := 0
  low := h.price.mono (Nat.le_add_right ..)
  low' := WeightCap.zero
  steps := by
    intro j
    rw [topStep]
    split
    next he =>
      subst j
      exact (shift_cap h.cap i).neg.mono (by omega)
    · exact ((stride_cost W i j).mul h.price).mono (by omega)
theorem raw_track (h : Rule V i p) (ht : z ∈ V.labels) :
    ∀ j, eval (curve i g z) ((raw h).vector j) =
    eval (curve i g z) (raw h).base * Polynomial.derivative (curve i g z j) := by
  let x := curve i g z
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := stride_eval i g z
  have hz : eval x p = 0 := h.vanish ht
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
def doubled (h : Rule V i p) (hs : 2*W.slack+W.rise ≤ 2*W.s) :
    Witness V i (pderiv i p ^ 2) where
  field := fitted (raw h) h.price hs
  path := fun hz => fitted_path (raw h) h.price hs (raw_track h hz)
  visible := by
    rw [gen,map_pow]
    exact fun he => h.seen (V.prime.isRadical (show gen (pderiv i p) ∈ V.locus.radical from ⟨2,he⟩))
  bound := ((h.price.pow _).mono (by omega))
  sameBase := by
    intro z
    rw [to_curve]
    change toGeneric (eval (curve i g z) (pderiv i p ^ 2)) = _
    rw [map_pow,map_pow,curve_eq (fun j hj => h.last j (partial_sub i p hj)),map_pow,map_pow]
end Koala73.Slices.Orbit.MereRidge71
end
end

/- MereBridge71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {u : Finset K} {W : Scale k}
theorem glen_injective (h : Sprig71 r g t a) : Set.InjOn (atJet (k:=k) g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x (0 : J)) = toGeneric (jet g y (0 : J)) := congrFun he 0
  rw [jet0,jet0] at hv
  exact h.inj hx hy (injGeneric hv)
theorem glen_selectOn (h : Sprig71 r g u a) (hs : t ⊆ u) (hr : W.room t.card) :
    ∃ j, 0 < j ∧ j ≤ k+1 ∧ ∃ V : SpaceSample W g t (W.rate j), dim V.P = j := by
  obtain ⟨c,T,hT,hp⟩ := full_fibres W.wpos W.wchar (t.image (atJet g))
  have hJ : Nat.card J = k+1 := by simp
  have hc : allowance W.rate (Nat.card J) < T.card := by
    rw [hJ,hT,card_image_of_injOn ((glen_injective h).mono (show (t : Set K) ⊆ (u : Set K) from fun _ hz => hs hz))]
    exact hr
  let p : ℕ → ℚ := fun i => allowance W.rate i
  have hr (i : ℕ) := W.rate_pos i
  have hpos (i : ℕ) : 0 < p i := by unfold p;exact_mod_cast allowance_pos W.rate hr i
  obtain ⟨P,hcl⟩ := select_profile (T := T) (b := p) (by simp [p,allowance]) hpos
    (by unfold p; exact_mod_cast hc)
  have hv : Concentrated (W.rate (dim P)) T P := by
    refine ⟨p,hpos,?_,hcl⟩
    change (allowance W.rate (dim P - 1) : ℚ) * W.rate (dim P) ≤ allowance W.rate (dim P)
    suffices hh : allowance W.rate (dim P - 1) * W.rate (dim P) = allowance W.rate (dim P)
      by exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  refine ⟨dim P,hcl.positive,hcl.upper.trans_eq hJ,⟨c,T,P,hv,?_⟩,rfl⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := mem_image.mp (hp x hx)
  exact ⟨z,hz,he.symm⟩
theorem glen_sampleOn (h : Sprig71 r g u a) (hs : t ⊆ u) (hr : W.room t.card) {p : Series}
    (hn : p ≠ 0) (hc : WeightCap W.wt W.top p) (hv : ∀ z ∈ t, eval (jet g z) p = 0) :
    Nonempty (Cloud W g t) := by
  obtain ⟨j,hp,hs,V,hj⟩ := glen_selectOn h hs hr
  by_cases he : j = k+1
  · subst j
    have hl : ∀ v : SpaceSample W g t (W.rate (k+1)), dim v.P ≤ k := by
      rw [Scale.rate,ite_eq_left rfl]
      exact fun v => lower v hn hc hv
    have := hl V
    omega
  have hrate : W.rate j = W.budget := by rw [Scale.rate,ite_eq_right he,Scale.budget]
  rw [hrate] at V; exact ⟨V⟩
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
theorem glen_excludeOn (h : Witness V i p) (hg : Glen71 r g u a) (hs : t ⊆ u) (hd : a ≤ 131500) : False := by
  let G := fun j => reader h j j
  have hv : Screen.OnCurve (atJet g) g V.labels (gate i p) G 131500 :=
    fun _ hz _ hj => reader_apply h le_rfl (hj.trans_lt (by decide)) hz
  apply MereScreen71.ban71 hg.toSprig71 hd hg.full (fun _ hz => hs (V.sub hz)) hv (s := W.s) (m := W.base+k*W.rise) (n := 2*W.s)
    W.s_pos W.width le_rfl W.wsz (gate_cost h) (fun l _ => reader_cost h le_rfl)
    V.dense (by simp [Scale.budget]) W.wpos (c:=V.c) _ (fun _ hq _ hx => V.on hq hx)
    (gate_active h)
  intro y hy
  obtain ⟨z,hz,hx⟩ := V.proj y (mem_filter.mp hy).1
  exact ⟨z,mem_filter.mpr ⟨hz,y,hy,hx⟩,hx⟩
theorem weak_glen_excludeOn (hg : Glen71 r g u a) (hs : t ⊆ u) (hd : a ≤ 131500)
    (h : Regular V i p) : False := by
  rcases W.limit with hb|hsmall
  · let l : J := ⟨i.val+1,Nat.succ_lt_succ (h.next_index hb)⟩
    exact glen_excludeOn (carry h (l:=l) rfl) hg hs hd
  have he : Rule V i p := by
    refine ⟨h.cap.mono (Nat.le_add_left ..),?_,h.diff,h.last⟩
    intro z hz
    rw [curve_eq h.last]
    have hu := V.on h.zero hz
    rw [to_curve] at hu
    exact (map_eq_zero_iff _ injGeneric).mp hu
  exact glen_excludeOn (doubled he hsmall) hg hs hd
theorem glen_highestOn (hg : Glen71 r g u a) (hs : t ⊆ u) (hd : a ≤ 131500) (hr : W.room t.card)
    (hp : WeightCap W.wt (W.wt i+W.slack) p)
    (hmax : ∀ j ∈ p.vars, j.val ≤ i.val)
    (hdbl : i = Fin.last k ∨ 2*W.slack + W.rise ≤ 2*W.s)
    (hv : ∀ z ∈ t, eval (jet g z) p = 0) : i ∉ p.vars := by
  intro hi
  have hn : p ≠ 0 := by intro h; rw [h] at hi; simp [MvPolynomial.vars] at hi
  have hhi : WeightCap W.wt W.top p := hp.mono (Nat.add_le_add_right (W.wsz i) _)
  obtain ⟨V⟩ := glen_sampleOn hg.toSprig71 hs hr hn hhi hv
  have hq : WeightCap W.wt W.slack (pderiv i p) := (hp.pd _).mono (by omega)
  by_cases he : gen (pderiv i p) ∈ V.locus
  · have hdg : (gen p).totalDegree < 2130706433 := by
      refine lt_of_le_of_lt ?_ W.small
      apply Finset.sup_le
      intro e hmem
      have hu := (hhi.mapped toGeneric).decrease (fun _ => 1) W.wpos e hmem
      rwa [←Finsupp.degree_eq_weight_one] at hu
    have hn' : gen (pderiv i p) ≠ 0 := by
      rw [gen,←pderiv_map]
      exact active_partial hdg (by rwa [vars_map_of_injective _ injGeneric])
    obtain ⟨j,q,h⟩ := reduce V hn' he hq _ le_rfl
    exact weak_glen_excludeOn hg hs hd h
  have hx : Rule V i p := by
    refine ⟨hp,?_,he,hmax⟩
    intro z hz
    rw [curve_eq hmax]
    exact hv _ (V.sub hz)
  by_cases hsmall : 2*W.slack + W.rise ≤ 2*W.s
  · exact glen_excludeOn (doubled hx hsmall) hg hs hd
  obtain rfl := hdbl.resolve_right hsmall
  have ht : Affine V (Fin.last k) p :=
    ⟨hp,no_deriv hq (W.limit.resolve_right hsmall),hx.vanish,he⟩
  exact glen_excludeOn (top ht) hg hs hd
end Koala73.Slices.Orbit.MereRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
variable {u : Finset K}
theorem glen_sparseOn (hg : Glen71 r g t a) (hs : u ⊆ t) (hd : a ≤ 131500)
    (hr : W.room u.card) (hbig : 2*W.slack+W.rise ≤ 2*W.s)
    (hp : WeightCap W.wt (W.base + W.slack) p)
    (hv : ∀ z ∈ u, eval (jet g z) p = 0) : p = 0 := by
  by_cases hh : p.vars.Nonempty
  · let j := p.vars.max' hh
    have h₁ : ∀ l ∈ p.vars, l.val ≤ j.val := fun l hl => show l ≤ j from le_max' _ _ hl
    have h₂ : W.base + W.slack ≤ W.wt j + W.slack :=
      Nat.add_le_add_right (Nat.le_add_right ..) _
    exact (glen_highestOn hg hs hd hr (hp.mono h₂) h₁ (Or.inr hbig) hv (max'_mem _ hh)).elim
  have he : p = C (p.coeff 0) :=
    vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hh)
  have hu : 0 < u.card := by
    by_contra! hh
    simp [Scale.room,Nat.eq_zero_of_le_zero hh] at hr
  obtain ⟨z,hz⟩ := card_pos.mp hu
  have hc := hv z hz
  rw [he,eval_C] at hc
  rw [he,hc,map_zero]
end Koala73.Slices.Orbit.MereRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
variable {u : Finset K}
theorem glen_top_cut71 (hg : Glen71 r g u a) (hsu : t ⊆ u) (hd : a ≤ 131500)
    (V : Cloud W g t)
    (hp : WeightCap W.wt (W.wt i+W.slack) p)
    (hmax : ∀ j ∈ p.vars, j.val ≤ i.val)
    (hs : 2*W.slack + W.rise ≤ 2*W.s)
    (hv : ∀ z ∈ t, eval (jet g z) p = 0) : i ∉ p.vars := by
  intro hi
  have hhi : WeightCap W.wt W.top p := hp.mono (Nat.add_le_add_right (W.wsz i) _)
  have hq : WeightCap W.wt W.slack (pderiv i p) := (hp.pd _).mono (by omega)
  by_cases he : gen (pderiv i p) ∈ V.locus
  · have hdg : (gen p).totalDegree < 2130706433 := by
      refine lt_of_le_of_lt ?_ W.small
      apply Finset.sup_le
      intro e hmem
      have hu := (hhi.mapped toGeneric).decrease (fun _ => 1) W.wpos e hmem
      rwa [←Finsupp.degree_eq_weight_one] at hu
    have hn' : gen (pderiv i p) ≠ 0 := by
      rw [gen,←pderiv_map]
      exact active_partial hdg (by rwa [vars_map_of_injective _ injGeneric])
    obtain ⟨j,q,h⟩ := reduce V hn' he hq _ le_rfl
    exact weak_glen_excludeOn hg hsu hd h
  have hx : Rule V i p := by
    refine ⟨hp,?_,he,hmax⟩
    intro z hz
    rw [curve_eq hmax]
    exact hv _ (V.sub hz)
  exact glen_excludeOn (doubled hx hs) hg hsu hd
end Koala73.Slices.Orbit.MereRidge71
end
end

/- MereAux71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereAux71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
abbrev J := Fin (3+1)
abbrev At := J → Generic
variable {r : I → K} {g : Decoders} {t u : Finset K} {a n j B H : ℕ}
variable {W : MereRidge71.Scale 3} {T : Finset At} {c : At} {P : Ideal Forms}
variable {q : Forms} {b : ℕ}
theorem fee (W : MereRidge71.Scale 3) (hc : cap H B q) :
    WeightCap W.wt (W.base*B + W.rise*H) q := by
  intro e he
  have ht := Nat.mul_le_mul_left W.base (hc.1 e he)
  have hu := Nat.mul_le_mul_left W.rise (hc.2 e he)
  rw [Finsupp.weight_eq_sum,Finset.mul_sum] at ht hu
  rw [Finsupp.weight_eq_sum]
  refine le_trans ?_ (Nat.add_le_add ht hu)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [MereRidge71.Scale.wt,smul_eq_mul]
  exact le_of_eq (by ring)
theorem force (hi : Concentrated (b:ℚ) T P) (hb : 0 < b)
    (hT : ∀ x ∈ T, project W.wt c x ∈ u.image (strand 3 g)) (hs : u ⊆ t)
    (hc : cap H B q) (hv : ∀ z ∈ t, q ∈ thick (strand 3 g z) (j+1))
    (hn : W.base*B + W.rise*H < b*(j+1)) :
    q ∈ downstairs W.wt c P := by
  change pull W.wt c q ∈ P
  apply hi.impose (by positivity) (Nat.succ_pos j)
  · intro x hx
    obtain ⟨z,hz,he⟩ := mem_image.mp (hT _ (mem_filter.mp hx).1)
    apply thick_pull
    rw [←he]
    exact hv z (hs hz)
  exact_mod_cast ((fee W hc).fee c).trans_lt hn
end Koala73.Slices.Orbit.MereAux71
end
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 37000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereAux71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k l B H C D b e : ℕ}
variable {W : MereRidge71.Scale 3} {T : Finset At} {c : At} {P : Ideal Forms}
variable {q f h : Forms}
theorem upper (hT : ∀ x ∈ T, project W.wt c x ∈ u.image (strand 3 g)) (hs : u ⊆ t)
    (hi : Concentrated (UpperSelect71.expense b W.budget e (dim P) : ℚ) T P)
    (hlarge : 3 ≤ dim P)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hn : W.base*B + W.rise*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : W.base*8082 + W.rise*3300 < b*(l+1))
    (ho : ∀ v, Prime v → Filtration.common (strand 3 g '' (t:Set K)) 3300 8082 (l+1) v → v ∣ h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) : False := by
  let R := downstairs W.wt c P
  have hr : dim R = dim P := down_dim _ W.wpos _
  have hrate : e ≤ UpperSelect71.expense b W.budget e (dim P) := by
    unfold UpperSelect71.expense; split_ifs <;> omega
  have hq' : q ∈ R := force hi (he.trans_le hrate) hT (Subset.refl u) hc hv
    (hn.trans_le (Nat.mul_le_mul_right _ hrate))
  have h3 : dim P = 3 := by
    have hle := natDegree_affineHilbertPolynomial_le_of_mem hq hq'
    rw [show Nat.card J = 4 by simp [J]] at hle
    change dim R ≤ 4-1 at hle
    omega
  rw [show UpperSelect71.expense b W.budget e (dim P) = b by simp [h3,UpperSelect71.expense]] at hi
  have hprime : R.IsPrime := prime_down hi.prime
  obtain ⟨v,hv',hp⟩ := top_factor hprime hq hq' (by rw [hr,h3];simp)
  have hdiv : v ∣ h := by
    apply ho v hv'
    intro Q hcap hthick
    exact (hp _).mp (force hi (he.trans_le hb) hT hs hcap
      (fun z hz => hthick _ ⟨z,hz,rfl⟩) hl)
  have hmem : pull W.wt c h ∈ P := (hp _).mpr hdiv
  have hem : (1 : Forms) ∈ P := by
    have hb' := he.trans_le hb
    apply hi.impose (by positivity) (by decide : 0 < 1)
    · intro x hx
      obtain ⟨z,hz,he⟩ := mem_image.mp (hT x (mem_filter.mp hx).1)
      have hx' := mem_zeroLocus_iff.mp (mem_filter.mp hx).2 _ hmem
      rw [aeval_eq_eval,eval_pull,←he] at hx'
      exact (hout z hz hx').elim
    simp; positivity
  apply hi.prime.ne_top
  apply top_unique
  intro q _
  simpa using P.mul_mem_left q hem
end Koala73.Slices.Orbit.MereAux71
end
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereCount71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k l B H C D b e n : ℕ}
variable {q f h : Forms}
def frame (n : ℕ) (hn : 27≤n) (hu : n≤300) : MereRidge71.Scale 3 :=
  ⟨1,5,n-16,n-13,by decide,by omega,by omega,.inr (by omega),by omega,by omega,by decide⟩
def lower (n : ℕ) (hn : 27≤n) (hu : n≤300) : MereRidge71.Scale 2 :=
  ⟨1,5,n,n+3,by decide,by omega,by omega,.inr (by omega),by omega,by omega,by decide⟩
theorem product (hn : 27≤n) (hu : n≤300) :
    ∏ i, (frame n hn hu).wt i = 1056 := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  rfl
theorem room (hn : 27≤n) (hu : n≤300)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hx : 230400*(n-13)*(230400*(n-13))*b*e < u.card * 1056) :
    (lower n hn hu).room u.card := by
  have h := Nat.mul_le_mul_left (230400*230400) hp
  unfold MereRidge71.Scale.room
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  simp only [allowance,MereRidge71.Scale.rate,lower,MereRidge71.Scale.top, Nat.reduceAdd,ite_true,
    show ¬(1:ℕ)=3 by decide,show ¬(2:ℕ)=3 by decide,ite_false]
  change 1*(230400*(n+3))*(230400*(n+3))*(1+2*5+n+1) < u.card * 66
  nlinarith only [h,hx]
end Koala73.Slices.Orbit.MereCount71
end
end

/- MereCount71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereCount71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k l B H C D b e n : ℕ}
variable {q f h : Forms}
open Power71 (missed Maximal)
open LakeCount71 (pts)
variable {U₀ : Finset K}
theorem weight_cap {k : ℕ} {W : MereRidge71.Scale k} {p : MvPolynomial (Fin (k+1)) (Polynomial K)} {v q w : ℕ} (h : p.totalDegree ≤ q)
    (hw : ∀ e ∈ p.support, e.weight Fin.val ≤ w)
    (hc : W.base*q+W.rise*w ≤ v) :
    WeightCap W.wt v p := by
  intro e he
  have ht := Nat.mul_le_mul_left W.base ((MvPolynomial.le_totalDegree he).trans h)
  have hu := Nat.mul_le_mul_left W.rise (hw e he)
  rw [Finsupp.sum_fintype _ _ (by simp),Finset.mul_sum] at ht
  rw [Finsupp.weight_eq_sum,Finset.mul_sum] at hu
  rw [Finsupp.weight_eq_sum]
  refine le_trans ?_ ((Nat.add_le_add ht hu).trans hc)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [MereRidge71.Scale.wt,smul_eq_mul]
  exact le_of_eq (by ring)
theorem glen_count (hg : Glen71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t) (ht : u ⊆ U₀)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hf : f ≠ 0) (hfc : cap C D f) (hfv : ∀ z ∈ u, eval (strand 3 g z) f = 0)
    (hw : D + 5*C ≤ n) (hn : 27≤n) (hu : n≤300)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hh : B+5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) (ho : Power71.Maximal g U₀ l h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) :
    u.card * 1056 ≤ 230400*(n-13)*(230400*(n-13))*b*e := by
  by_contra! hx
  obtain ⟨p,hne,hsub,heq⟩ := descend_jet (Polynomial K) (RatFunc K) f hf
  have hv' : ∀ z ∈ u, eval (MereRidge71.jet g z) p = 0 := fun z hz => heq _ (hfv z hz)
  have hdeg := (support_degree hsub).trans (degree_le hfc.1)
  have hwt : WeightCap Fin.val C p := fun i hi => hfc.2 i (hsub hi)
  by_cases hj : (3 : Fin 4) ∈ p.vars
  · let W := frame n hn hu
    have hsize : W.budget*W.budget*b*e < u.card * ∏ i, W.wt i := by
      rw [product]; exact hx
    obtain ⟨c,T,hcard,hT⟩ := full_fibres W.wpos W.wchar (u.image (strand 3 g))
    rw [card_image_of_injOn ((hg.toSprig71.strand_inj 3).mono
      (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hcard
    rw [←hcard] at hsize
    obtain ⟨P,⟨hi⟩⟩ := UpperSelect71.choose hb he
      (by change 0 < 230400*(n-13);omega : 0 < W.budget) T hsize
    by_cases hlarge : 3 ≤ dim P
    · exact MereAux71.upper (W:=W) (l:=l) (b:=b) (h:=h) hT ht hi hlarge hq hc hv
        (by change 1*B+5*H<_ ;omega) he hb (by change 1*8082+5*3300<_ ;omega) ho hout
    rw [show UpperSelect71.expense b W.budget e (dim P) = W.budget by
      unfold UpperSelect71.expense;split_ifs <;> omega] at hi
    have hproj : ∀ x ∈ T, ∃ z ∈ u, project W.wt c x = MereRidge71.atJet g z := by
      intro x hx
      obtain ⟨z,hz,he⟩ := mem_image.mp (hT x hx)
      exact ⟨z,hz,he.symm⟩
    let V : MereRidge71.Cloud W g u := ⟨c,T,P,hi,hproj⟩
    exact MereRidge71.glen_top_cut71 hg hs hd V (i:=3)
      (weight_cap hdeg hwt (by change 1*D+5*C≤16+(n-16); omega))
      (fun j _ => Nat.le_of_lt_succ j.isLt)
      (by change 2*(n-16)+5≤2*(n-13);omega) hv' hj
  have hz : LakeCove71.shrink p = 0 := by
    apply MereRidge71.glen_sparseOn hg hs hd (room hn hu hp hx)
      (by change 2*n+5 ≤ 2*(n+3);omega)
      (weight_cap (LakeCove71.shrink_degree hdeg) (LakeCove71.shrink_weight hwt)
        (by change 1*D+5*C≤1+n;omega))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv' z hz)
  apply hne
  rw [← LakeCove71.unshrink hj,hz,map_zero]
theorem glen_step (hg : Glen71 r g t a) (hd : a ≤ 131500) (hn : 27≤n) (hu : n≤221)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*(n+1))
    (hb : n+1≤b) (hl : 24582 < b*(l+1)) (ho : Maximal g t l h)
    (hf : f ≠ 0) (hc : f.totalDegree + 5*weightedTotalDegree Fin.val f ≤ n) :
    (missed g t h).card * 1056 ≤
      (230400*(n-13))*(230400*(n-13))*b*(n+1) + (missed g (missed g t h) f).card * 1056 := by
  let u := missed g t h \ missed g (missed g t h) f
  have hs : u ⊆ t := sdiff_subset.trans (show missed g t h ⊆ t from filter_subset _ _)
  have hv : ∀ z ∈ u, eval (strand 3 g z) f = 0 := by
    intro z hz
    by_contra he
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)
  have hw : cap (weightedTotalDegree Fin.val f) f.totalDegree f :=
    ⟨WeightCap.of_total le_rfl,Loom.highest _ _⟩
  have hu' : n≤300 := by omega
  have hcnt := MereCount71.glen_count (h:=h) (l:=l) (b:=b) (k:=0) (e:=n+1) (n:=n) hg hd hs hs hf hw
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hv z hz)) hf hw hv
    hc hn hu' hp (by omega) (by omega) hb hl ho
    (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).2)
  have hi : (missed g t h).card ≤ u.card + (missed g (missed g t h) f).card := by
    exact card_le_card_sdiff_add_card
  exact (Nat.mul_le_mul_right 1056 hi).trans (by rw [add_mul];exact Nat.add_le_add_right hcnt _)
theorem glen_flat (hg : Glen71 r g t a) (hd : a ≤ 131500) (hn : 27≤n) (hu : n≤221)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*(n+1))
    (hb : n+1≤b) (hl : 24582 < b*(l+1)) (ho : Maximal g t l h)
    (hf : f ≠ 0) (hc : f.totalDegree + 5*weightedTotalDegree Fin.val f ≤ n) :
    (missed g t h).card * 1056 ≤
      (230400*(n-13))*(230400*(n-13))*b*(n+1) + (missed g t f).card * 1056 := by
  let u := missed g t h \ missed g t f
  have hs : u ⊆ t := sdiff_subset.trans (filter_subset _ _)
  have hv : ∀ z ∈ u, eval (strand 3 g z) f = 0 := by
    intro z hz
    by_contra he
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,he⟩)
  have hw : cap (weightedTotalDegree Fin.val f) f.totalDegree f :=
    ⟨WeightCap.of_total le_rfl,Loom.highest _ _⟩
  have hu' : n≤300 := by omega
  have hcnt := MereCount71.glen_count (h:=h) (l:=l) (b:=b) (k:=0) (e:=n+1) (n:=n) hg hd hs hs hf hw
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hv z hz)) hf hw hv
    hc hn hu' hp (by omega) (by omega) hb hl ho
    (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).2)
  have hi : (missed g t h).card ≤ u.card + (missed g t f).card := by
    exact card_le_card_sdiff_add_card
  exact (Nat.mul_le_mul_right 1056 hi).trans (by rw [add_mul];exact Nat.add_le_add_right hcnt _)
theorem glen_short_end (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hs : U₀ ⊆ t) (ho : Maximal g U₀ l h)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ x ∈ pts g U₀, q ∈ thick x (k+1))
    (hp : 16*(265*265*274) ≤ 249*249*b*e)
    (hh : B + 5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) :
    (missed g U₀ h).card * 1056 ≤ 230400*249*(230400*249)*b*e := by
  obtain ⟨f,hf,hfc,hfv⟩ := hg.toSprig71.short_jet71 hd hm
  have ht : missed g U₀ h ⊆ U₀ := filter_subset _ _
  exact MereCount71.glen_count (k:=k) (n:=262) hg (by omega) (ht.trans hs) ht hq hc
    (fun z hz => hv _ ⟨z,ht hz,rfl⟩) hf hfc
    (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,hs (ht hz),rfl⟩)
    (by decide) (by decide) (by decide) hp hh he hb hl ho (fun z hz => (mem_filter.mp hz).2)
end Koala73.Slices.Orbit.MereCount71
end
end

/- DeltaCellsEE71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem priceEE0 : layers U V 3 3300 8082 0 117 69 = 182687416193752 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE1 : layers U V 3 3300 8082 1 112 72 = 188254084133045 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE2 : layers U V 3 3300 8082 2 107 75 = 194094766367765 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE3 : layers U V 3 3300 8082 3 102 79 = 200216034912750 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE4 : layers U V 3 3300 8082 4 97 83 = 206619687245760 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE5 : layers U V 3 3300 8082 5 92 87 = 213300120067520 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE6 : layers U V 3 3300 8082 6 87 92 = 220240511199292 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE7 : layers U V 3 3300 8082 7 82 98 = 227407277029661 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE8 : layers U V 3 3300 8082 8 77 104 = 234742066215208 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE9 : layers U V 3 3300 8082 9 72 112 = 242150301215511 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE12 : layers U V 3 3300 8082 12 71 113 = 227026827363305 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE13 : layers U V 3 3300 8082 13 66 122 = 232354523027866 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE14 : layers U V 3 3300 8082 14 61 132 = 237064380082169 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE15 : layers U V 3 3300 8082 15 56 144 = 240831184285791 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE16 : layers U V 3 3300 8082 16 51 158 = 243286596834546 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE17 : layers U V 3 3300 8082 17 46 175 = 244131533886926 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE18 : layers U V 3 3300 8082 18 41 183 = 243381321247326 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE19 : layers U V 3 3300 8082 19 36 173 = 241415441492961 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE20 : layers U V 3 3300 8082 20 31 165 = 238599619114010 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE21 : layers U V 3 3300 8082 21 26 157 = 235197660050920 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE22 : layers U V 3 3300 8082 22 21 150 = 231400694031305 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE23 : layers U V 3 3300 8082 23 16 143 = 227348112280090 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE24 : layers U V 3 3300 8082 24 11 137 = 223142039826758 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceEE25 : layers U V 3 3300 8082 25 9 132 = 216234844443904 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
end Koala73.Rest71.Glen
end
end

/- DeltaCuts71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepEE0 : rows 129 1 25 0 0 0 167 = 1004515605187119 := by decide +kernel
theorem deepEE1 : rows 129 9 5 0 0 0 170 = 1004167472899541 := by decide +kernel
theorem deepEE2 : rows 129 13 24 0 0 0 179 = 1004126038378411 := by decide +kernel
theorem deepEE3 : rows 129 4 49 0 0 0 174 = 1003442947661657 := by decide +kernel
theorem deepEE4 : rows 129 0 7 0 0 0 164 = 1003555237781840 := by decide +kernel
theorem deepEE5 : rows 129 17 7 0 0 0 181 = 1004276772656055 := by decide +kernel
theorem deepEE6 : rows 129 0 42 0 0 0 169 = 1004213156284810 := by decide +kernel
theorem deepEE7 : rows 129 10 44 0 0 0 181 = 1004290121697950 := by decide +kernel
theorem deepEE8 : rows 129 1 2 0 0 0 164 = 1003528413545007 := by decide +kernel
theorem deepEE9 : rows 129 0 69 0 0 0 176 = 1003782312666368 := by decide +kernel
end Koala73.Rest71.Glen
end
end

/- ShoalJet71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 54000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail.Canvas
open Finset Filtration
attribute [local irreducible] srcCost low volume
def shoalTiny (d v : ℕ) : ℕ :=
  match d with
  | 0 => v
  | 1 => (0x3de03b20387035d0334030c02e502bf029a027602530231021001f001d101b30196017a015f0145012c011400fd00e700d200be00ab0099008800780069005b004e00420037002d0024001c0015000f000a0006000300010000 >>> (16 * v)) % 65536
  | 2 => (0x1ea31ca91ac518f7173e159a140a128e11250fcf0e8b0d590c380b280a2809380857078506c1060b056204c6043603b2033902cb0267020d01bc0174013400fc00cb00a1007d005f0046003200220016000d0007000300010000 >>> (16 * v)) % 65536
  | 3 => (0x83e479006ecc65415c5754074c4a45193e6d3840328b2d48287124001fef1c3918d815c7130110810e420c400a7608e0077a0640052e0441037502c7023401b90153010000bd0088005f004000290019000e0007000300010000 >>> (16 * v)) % 65536
  | _ => 0
theorem shoalTiny_ok : TableOK shoalTiny 3 44 :=
  tableOK_of_check (by decide +kernel)
theorem shoal_fast {W B w b L D : ℕ} (hw : w < 44) (hW : W < 44) :
    volume W B w b L D = fastSource shoalTiny 3 w B L D + fastSource shoalTiny 3 W b L D -
      fastSource shoalTiny 3 w b L D := by
  unfold volume
  rw [fastSource_eq shoalTiny_ok hw,fastSource_eq shoalTiny_ok hW,fastSource_eq shoalTiny_ok hw]
end Koala73.Pivot71.Tail.Canvas
end
set_option autoImplicit false
set_option maxHeartbeats 54000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail.Canvas
open Finset Filtration
attribute [local irreducible] srcCost low volume
end Koala73.Pivot71.Tail.Canvas
end
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 Pivot71.Tail.Canvas
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a D W B w b m n : ℕ}
end Koala73.Slices.Orbit.Canvas71
end
end

/- ReachCut71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 LakeCount71 Pivot71.Tail.Canvas
open Power71 (missed)
open scoped Polynomial Classical
variable {g : Decoders} {t : Finset K} {n w : ℕ} {h : Forms}
theorem weighted_loss (x : Fin 4 →₀ ℕ) :
    16*Finsupp.weight Fin.val x ≤ 3*Finsupp.weight (combined 5) x := by
  simp only [Finsupp.weight_eq_sum,smul_eq_mul,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  fin_cases i <;> simp [combined] <;> omega
theorem loss (hw : w ≤ weightedTotalDegree Fin.val h) :
    16*w ≤ 3*weightedTotalDegree (combined 5) h := by
  apply le_trans (Nat.mul_le_mul_left _ hw)
  have hh : WeightCap Fin.val (3*weightedTotalDegree (combined 5) h/16) h := by
    intro x hx
    have := weighted_loss x
    have := Loom.highest (combined 5) h x hx
    omega
  have := Loom.cap_equiv.mpr hh
  omega
theorem Jet.remove (hj : Jet g t n) (hn : n ≤ 3300)
    (hh : Slab71.Block 0 (pts g t) h) (hw : w ≤ weightedTotalDegree Fin.val h) :
    Jet g (missed g t h) (n-(16*w+2)/3) := by
  obtain ⟨f,hf,hwf,hv⟩ := hj
  have hc : cap 3300 8082 f :=
    ⟨(hwf.decrease _ (fun i => by simp [combined])).mono (by omega),
      (hwf.decrease _ (fun i => by unfold combined; omega)).mono hn⟩
  obtain ⟨q,hq⟩ := hh.first (by decide) f hc (fun z hz => (thick_one.mpr (hv z hz)))
  have hq0 := right_ne_zero_of_mul (show h*q ≠ 0 from hq ▸ hf)
  refine ⟨q,hq0,?_,?_⟩
  · have hw' := Loom.cap_equiv.mpr hwf
    rw [hq,Loom.weight_mul _ hh.1 hq0] at hw'
    have := loss hw
    exact Loom.cap_equiv.mp (by omega)
  rintro _ ⟨z,hz,rfl⟩
  have he := hv _ ⟨z,(mem_filter.mp hz).1,rfl⟩
  rw [hq,map_mul,aeval_eq_eval] at he
  rw [aeval_eq_eval]
  exact (mul_eq_zero.mp he).resolve_left (mem_filter.mp hz).2
open Power71 (Maximal)
variable {U₀ : Finset K} {k l H e : ℕ}
variable {q : Forms} {a b B : ℕ} {r : I → K}
theorem Jet.trimmed_last (hj : Jet g U₀ n) (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hn : 27 ≤ n) (hu : n ≤ 300) (hs : U₀ ⊆ t) (ho : Maximal g U₀ l h)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ x ∈ pts g U₀, q ∈ thick x (k+1))
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hh : B + 5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) :
    (missed g U₀ h).card * 1056 ≤ 235900*(n-13)*(235900*(n-13))*b*e := by
  obtain ⟨f,hf,hfc,hfv⟩ := hj
  have ht : missed g U₀ h ⊆ U₀ := filter_subset _ _
  exact Canvas71.count (k:=k) hg hd (ht.trans hs) ht hq hc
    (fun z hz => hv _ ⟨z,ht hz,rfl⟩) hf hfc
    (fun z hz => by rw [← aeval_eq_eval]; exact hfv _ ⟨z,ht hz,rfl⟩)
    hn hu hp hh he hb hl ho (fun z hz => (mem_filter.mp hz).2)
end Koala73.Slices.Orbit.Canvas71
end
end

/- ChannelBlock71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 LakeCount71 Pivot71.Tail.Canvas
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {g : Decoders} {t : Finset K} {n w k H B : ℕ} {h f : Forms}
structure Bounded (g : Decoders) (t : Finset K) (H B n : ℕ) (f : Forms) : Prop where
  ne : f ≠ 0
  box : cap H B f
  cost : WeightCap (combined 5) n f
  on : vanishes71 (strand 3 g '' (t:Set K)) f
theorem Bounded.power (hf : Bounded g t H B n f)
    (hH : (k+1)*H ≤ 3300) (hB : (k+1)*B ≤ 8082) :
    cap 3300 8082 (f^(k+1)) ∧ ∀ z ∈ pts g t, f^(k+1) ∈ thick z (k+1) := by
  refine ⟨⟨(hf.box.1.pow _).mono (by nlinarith),(hf.box.2.pow _).mono (by nlinarith)⟩,?_⟩
  intro z hz
  have hx := thick_one.mpr (hf.on _ hz)
  rw [thick_eq_pow,pow_one] at hx
  rw [thick_eq_pow]
  exact Ideal.pow_mem_pow hx _
theorem common_factor {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (a b : R) : ∃ p : R, p ∣ a ∧ p ∣ b ∧ ∀ x, x ∣ a → x ∣ b → x ∣ p := by
  letI : NormalizedGCDMonoid R := Classical.arbitrary _
  exact ⟨GCDMonoid.gcd a b, gcd_dvd_left _ _, gcd_dvd_right _ _, fun _ h k => dvd_gcd h k⟩
theorem Bounded.block (hf : Bounded g t H B n f)
    (hH : (k+1)*H ≤ 3300) (hB : (k+1)*B ≤ 8082)
    (hh : Slab71.Block k (pts g t) h) (ho : Maximal g t k h) :
    ∃ p, Slab71.Block k (pts g t) p ∧ Maximal g t k p ∧ p ∣ f := by
  obtain ⟨hc,hv⟩ := hf.power hH hB
  obtain ⟨p,ha,hb,hg⟩ := common_factor h f
  refine ⟨p,⟨ne_zero_of_dvd_ne_zero hh.1 ha,?_⟩,?_,hb⟩
  · intro j hj q hq hz
    exact (pow_dvd_pow_of_dvd ha _).trans (hh.2 j hj q hq hz)
  intro v hpr hcom
  exact hg _ (ho v hpr hcom) (hpr.dvd_of_dvd_pow (hcom _ hc hv))
theorem Bounded.trim (hf : Bounded g t H B n f) (hp : h ∣ f)
    (hw : w ≤ weightedTotalDegree Fin.val h) :
    Jet g (missed g t h) (n-(16*w+2)/3) := by
  obtain ⟨q,hq⟩ := hp
  have hn : h*q ≠ 0 := hq ▸ hf.ne
  refine ⟨q,right_ne_zero_of_mul hn,?_,?_⟩
  · have hw' := Loom.cap_equiv.mpr hf.cost
    rw [hq,Loom.weight_mul _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hw'
    have := loss hw
    exact Loom.cap_equiv.mp (by omega)
  rintro _ ⟨z,hz,rfl⟩
  have he := hf.on _ ⟨z,(mem_filter.mp hz).1,rfl⟩
  rw [hq,map_mul,aeval_eq_eval] at he
  rw [aeval_eq_eval]
  exact (mul_eq_zero.mp he).resolve_left (mem_filter.mp hz).2
variable {r : I → K} {a D W b m : ℕ}
theorem bounded (hg : Packet r g t a) (hd : a ≤ D)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hw : w ≤ W) (hb : b ≤ B) (h₁ : B + 5*w ≤ n) (h₂ : b + 5*W ≤ n)
    (hr : Room W B w b m D) : ∃ f, Bounded g t W B n f := by
  have hs : realized pins (fun i => pin (r i)) (toGeneric Polynomial.X) D 178469
      (strand 3 g '' (t : Set K)) := by
    intro v hv
    obtain ⟨q,s,he,hq,hc,hh⟩ := hg.exactSample71 hm v hv
    exact ⟨q,s,he,hq.trans hd,hc,hh⟩
  obtain ⟨p,hp,hcap,hc,hv⟩ := combine (m:=m) pins_away hs hw hb h₁ h₂
    (by rw [IRSProfile.card_index]; exact hr)
  exact ⟨p,hp,hcap,hc,hv⟩
end Koala73.Slices.Orbit.Canvas71
end
end
