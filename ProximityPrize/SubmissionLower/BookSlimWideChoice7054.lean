import ProximityPrize.SubmissionLower.BookSlimThicker7054
import ProximityPrize.SubmissionLower.BookSlimCut7054
import ProximityPrize.SubmissionLower.BookRectPlaneMinimum7054
import ProximityPrize.SubmissionLower.BookRectTowerFlow7054
import ProximityPrize.SubmissionLower.BookSlimMonoY7054

set_option autoImplicit false
set_option Elab.async false

section SlimWideChoice7054

set_option maxHeartbeats 660000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
namespace Wide
open MvPolynomial
variable {r₀ : ℕ}
abbrev Expo (m : ℕ) := Fin m →₀ ℕ

variable {S : Finset (Expo r₀)} {d : ℕ} {a b : Expo r₀}

def gap (S : Finset (Expo r₀)) (i : Fin r₀) :=
  ((Finset.range (S.card+1)) \ S.image (fun x => x i)).min' (by
    by_contra! h
    have he : Finset.range (S.card+1) ⊆ S.image (fun x => x i) :=
      Finset.sdiff_eq_empty_iff_subset.mp h
    have hh := (Finset.card_le_card he).trans card_image_le
    rw [card_range] at hh
    omega)

lemma gap_spec (S : Finset (Expo r₀)) (i : Fin r₀) :
    gap S i ≤ S.card ∧ gap S i ∉ S.image (fun x => x i) := by
  unfold gap
  generalize_proofs h
  have he := mem_sdiff.mp (min'_mem _ h)
  exact ⟨Nat.le_of_lt_succ (mem_range.mp he.1),he.2⟩

lemma gap_ne (ha : a ∈ S) (i : Fin r₀) : a i ≠ gap S i := by
  intro he
  exact (gap_spec S i).2 (mem_image.mpr ⟨a,ha,he⟩)

lemma gap_before (S : Finset (Expo r₀)) (i : Fin r₀) (n : ℕ) (hn : n < gap S i) :
    n ∈ S.image (fun x => x i) := by
  by_contra he
  have h0 := (gap_spec S i).1
  have hh : n ∈ Finset.range (S.card+1) \ S.image (fun x => x i) :=
    mem_sdiff.mpr ⟨mem_range.mpr (by omega),he⟩
  exact (not_le.mpr hn) (min'_le _ n hh)


def stem (S : Finset (Expo r₀)) (a : Expo r₀) (i : Fin r₀) :=
  S.filter (fun x => ∀ j < i, x j = a j)
def ready (S : Finset (Expo r₀)) (a : Expo r₀) :=
  Finset.univ.filter (fun i => gap (stem S a i) i < a i)
lemma mem_stem (ha : a ∈ S) (i : Fin r₀) : a ∈ stem S a i :=
  mem_filter.mpr ⟨ha,fun _ _ => rfl⟩
lemma ready_iff {i : Fin r₀} : i ∈ ready S a ↔ gap (stem S a i) i < a i := by
  simp [ready]

lemma ready_ne (ha : a ∈ S) (hs : S.card ≤ a.degree) : (ready S a).Nonempty := by
  by_contra hh
  let f := fun i => (stem S a i).filter (fun x => x i < a i)
  have hl (i : Fin r₀) : a i ≤ (f i).card := by
    have hi : a i ≤ gap (stem S a i) i :=
      le_of_not_gt (fun h => hh ⟨_,ready_iff.mpr h⟩)
    have hsub : Finset.range (a i) ⊆ (f i).image (fun x => x i) := by
      intro n hn
      have hni := mem_range.mp hn
      obtain ⟨x,hx,he⟩ := mem_image.mp (gap_before _ _ n (hni.trans_le hi))
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he.trans_lt hni⟩,he⟩
    simpa using (card_le_card hsub).trans card_image_le
  have hd : (↑(univ : Finset (Fin r₀)) : Set (Fin r₀)).PairwiseDisjoint f := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hi,h1⟩ := mem_filter.mp hx
    obtain ⟨hj,h2⟩ := mem_filter.mp hy
    rcases lt_or_gt_of_ne hn with hij|hji
    · exact h1.ne ((mem_filter.mp hj).2 i hij)
    · exact h2.ne ((mem_filter.mp hi).2 j hji)
  have hsub : univ.biUnion f ⊆ S.erase a := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun he => hl.ne (he ▸ rfl),(mem_filter.mp hi).1⟩
  have ht := card_le_card hsub
  rw [card_biUnion hd] at ht
  rw [Finsupp.degree_eq_sum] at hs
  exact (card_erase_lt_of_mem ha).not_ge (hs.trans ((sum_le_sum fun i _ => hl i).trans ht))

end Wide
end Slim

end
end Koala7054

end SlimWideChoice7054

section SlimWideDrop7054

set_option maxHeartbeats 750000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
namespace Wide
open MvPolynomial
variable {r₀ : ℕ}

variable {S : Finset (Expo r₀)} {d : ℕ} {a b : Expo r₀}

def lower (a : Expo r₀) (i : Fin r₀) : Expo r₀ := a - Finsupp.single i 1
def firstAt (S : Finset (Expo r₀)) (a : Expo r₀) (ha : a ∈ S) (hs : S.card ≤ a.degree) :=
  (ready S a).min' (ready_ne ha hs)
def drop (S : Finset (Expo r₀)) (a : Expo r₀) :=
  if h : a ∈ S ∧ S.card ≤ a.degree then lower a (firstAt S a h.1 h.2) else a
lemma first_ok (ha : a ∈ S) (hs : S.card ≤ a.degree) :
    firstAt S a ha hs ∈ ready S a := min'_mem _ _
lemma first_pos (ha : a ∈ S) (hs : S.card ≤ a.degree) :
    1 ≤ a (firstAt S a ha hs) :=
  Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (ready_iff.mp (first_ok ha hs)))

lemma recover (ha : a ∈ S) (hs : S.card ≤ a.degree) :
    drop S a + Finsupp.single (firstAt S a ha hs) 1 = a := by
  rw [drop,dite_eq_left ⟨ha,hs⟩]
  exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (first_pos ha hs))

lemma drop_deg (ha : a ∈ S) (hS : S.card ≤ d) (hd : a.degree = d) :
    (drop S a).degree + 1 = d := by
  have hh := congrArg Finsupp.degree (recover ha (hS.trans hd.ge))
  simpa only [map_add,Finsupp.degree_single,hd] using hh

lemma drop_le (S : Finset (Expo r₀)) (a : Expo r₀) : drop S a ≤ a := by
  unfold drop
  split
  · exact tsub_le_self
  exact le_rfl

lemma drop_index (ha : a ∈ S) (hb : b ∈ S) (hs : S.card ≤ a.degree) (ht : S.card ≤ b.degree)
    (he : drop S a = drop S b) : firstAt S a ha hs ≤ firstAt S b hb ht := by
  by_contra! hh
  let i := firstAt S a ha hs
  let j := firstAt S b hb ht
  have h : j < i := hh
  have eq : b + Finsupp.single i 1 = a + Finsupp.single j 1 := by
    calc
      _ = drop S b + Finsupp.single j 1 + Finsupp.single i 1 := by rw [recover hb ht]
      _ = _ := by rw [←he,add_right_comm,recover ha hs]
  have hx : ∀ k < j, b k = a k := by
    intro k hk
    have h1 := DFunLike.congr_fun eq k
    simpa only [Finsupp.add_apply,Finsupp.single_eq_of_ne (hk.trans h).ne,
      Finsupp.single_eq_of_ne hk.ne,add_zero] using h1
  have ht' : stem S b j = stem S a j := by
    apply filter_congr
    intro y _
    exact ⟨fun h k hk => (h k hk).trans (hx k hk),
      fun h k hk => (h k hk).trans (hx k hk).symm⟩
  have hb' : gap (stem S b j) j < b j := ready_iff.mp (first_ok hb ht)
  rw [ht'] at hb'
  have hne := gap_ne (mem_stem ha j) j
  have h1 := DFunLike.congr_fun eq j
  simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne h.ne,Finsupp.single_eq_same,add_zero] at h1
  have he1 : j ∈ ready S a := ready_iff.mpr (by omega)
  exact hh.not_ge (min'_le _ _ he1)

theorem drop_inj (S : Finset (Expo r₀)) (hS : S.card ≤ d) (hd : ∀ a ∈ S, a.degree = d) :
    Set.InjOn (drop S) (S : Set (Expo r₀)) := by
  intro a ha b hb he
  have hs := hS.trans (hd a ha).ge
  have ht := hS.trans (hd b hb).ge
  have hi := le_antisymm (drop_index ha hb hs ht he) (drop_index hb ha ht hs he.symm)
  exact (recover ha hs).symm.trans (by rw [he,hi,recover hb ht])

end Wide
end Slim

end
end Koala7054

end SlimWideDrop7054

section SlimWideLayer7054

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
namespace Wide
open MvPolynomial
variable {r₀ : ℕ}

open MvPolynomial

variable {L : Type*} [Field L] {I : Ideal (MvPolynomial (Fin r₀) L)} {d n m b j : ℕ}

def slab (I : Ideal (MvPolynomial (Fin r₀) L)) (d : ℕ) : Finset (Expo r₀) :=
  (Finsupp.finite_of_degree_le (σ := Fin r₀) d).toFinset.filter
    (fun a => a ∈ MonomialOrder.degLex.standardExponents I)

@[simp] lemma slab_iff {a : (Expo r₀)} : a ∈ slab I d ↔
    a ∈ MonomialOrder.degLex.standardExponents I ∧ a.degree ≤ d := by
  simp [slab,and_comm]

lemma slab_card (I : Ideal (MvPolynomial (Fin r₀) L)) (d : ℕ) :
    (slab I d).card = affineHilbertFunction I d := by
  rw [affineHilbertFunction_eq_standard_count,←Set.ncard_coe_finset]
  congr 1
  ext
  exact slab_iff

def layer (I : Ideal (MvPolynomial (Fin r₀) L)) (d : ℕ) : Finset (Expo r₀) :=
  (slab I d).filter (fun a => a.degree = d)

@[simp] lemma layer_iff {a : (Expo r₀)} : a ∈ layer I d ↔
    a ∈ MonomialOrder.degLex.standardExponents I ∧ a.degree = d := by
  simp only [layer,mem_filter,slab_iff,and_assoc]
  exact and_congr_right (fun _ => ⟨And.right,fun h => ⟨h.le,h⟩⟩)

lemma layer_zero (I : Ideal (MvPolynomial (Fin r₀) L)) :
    (layer I 0).card = affineHilbertFunction I 0 := by
  rw [←slab_card]
  congr 1
  ext
  simp

lemma layer_step (I : Ideal (MvPolynomial (Fin r₀) L)) (d : ℕ) :
    affineHilbertFunction I d + (layer I (d+1)).card = affineHilbertFunction I (d+1) := by
  have hd : Disjoint (slab I d) (layer I (d+1)) := by
    rw [disjoint_left]
    intro x hx hx'
    have := (slab_iff.mp hx).2
    have := (layer_iff.mp hx').2
    omega
  have he : slab I d ∪ layer I (d+1) = slab I (d+1) := by
    ext
    rw [mem_union,slab_iff,layer_iff,slab_iff,←and_or_left]
    apply and_congr_right
    intro
    omega
  rw [←slab_card,←slab_card,←card_union_of_disjoint hd,he]

/-- If the Hilbert increment is at most d at degree d, it cannot
increase at d+1. Use a subset of the next layer of size exactly one
more than the current layer and lower one coordinate injectively. -/
theorem layer_stop (h : (layer I d).card ≤ d) :
    (layer I (d+1)).card ≤ (layer I d).card := by
  by_contra! he
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (s:=layer I (d+1)) (Nat.succ_le_of_lt he)
  have hd : ∀ a ∈ S, a.degree = d+1 := fun a ha => (layer_iff.mp (hS ha)).2
  have hi : S.image (drop S) ⊆ layer I d := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have hx := layer_iff.mp (hS ha)
    apply layer_iff.mpr
    exact ⟨MonomialOrder.degLex.isLowerSet_standardExponents I
      (show drop S a ≤ a from drop_le _ _) hx.1,
      Nat.add_right_cancel (drop_deg ha (by omega) hx.2)⟩
  have ht := card_le_card hi
  rw [card_image_of_injOn (drop_inj S (by omega) hd),hc] at ht
  omega


end Wide
end Slim

end
end Koala7054

end SlimWideLayer7054

section SlimWideSlope7054

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
namespace Wide
open MvPolynomial
variable {r₀ : ℕ}

open MvPolynomial

variable {L : Type*} [Field L] {I : Ideal (MvPolynomial (Fin r₀) L)} {d n m b j : ℕ}

lemma slope_early (hm : m ≤ (layer I (d+1)).card) (hd : m ≤ d+1) :
    m ≤ (layer I d).card := by
  by_contra! hh
  have := layer_stop (I:=I) (d:=d) (by omega)
  omega

lemma layer_later (h : (layer I d).card ≤ d) (hm : d ≤ m) :
    (layer I m).card ≤ (layer I d).card := by
  induction m,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (layer_stop (ih.trans (h.trans hm))).trans ih

lemma slope_add (h : (layer I d).card ≤ d) (hm : d ≤ m) (b : ℕ) :
    affineHilbertFunction I (m+b) ≤ affineHilbertFunction I m + b * (layer I d).card := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [←Nat.add_assoc,←layer_step,Nat.succ_mul]
    have hh := layer_later h (m:=m+b+1) (by omega)
    omega

/-- A general lower bound in terms of a terminal increment,
with the first m rows clipped at their own length. -/
theorem slope_lower (hm : m ≤ (layer I d).card) (hd : m ≤ d+1) :
    m*(2*d+3) ≤ 2*affineHilbertFunction I d + m*m := by
  induction d generalizing m with
  | zero =>
    rw [layer_zero] at hm
    interval_cases m <;> omega
  | succ d ih =>
    rw [←layer_step]
    by_cases he : m ≤ d+1
    · have h := ih (slope_early hm he) he
      nlinarith
    · have hme : m = d+2 := by omega
      subst m
      have h := ih (m:=d+1) (slope_early (by omega) le_rfl) (by omega)
      nlinarith

lemma slope_cut {J : Ideal (MvPolynomial (Fin r₀) L)}
    [Module.Finite L (MvPolynomial (Fin r₀) L ⧸ J)]
    {q : MvPolynomial (Fin r₀) L}
    (hp : I.IsPrime) (hi : I ≤ J) (hq : q ∉ I) (hq' : q ∈ J) (hc : q.totalDegree ≤ b)
    (hs : (layer I d).card ≤ d) :
    Module.finrank L (MvPolynomial (Fin r₀) L ⧸ J) ≤ b * (layer I d).card := by
  obtain ⟨m,hm⟩ := exists_affineHilbertFunction_eq_finrank J
  have hh := principalCut_affineHilbertFunction_add_le_of_isPrime hp hq hc
    (show b ≤ m+d+b by omega)
  rw [Nat.add_sub_cancel] at hh
  have h0 := affineHilbertFunction_anti
    (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hq')) (m+d+b)
  rw [hm _ (by omega)] at h0
  have hl := slope_add hs (show d ≤ m+d by omega) b
  omega


end Wide
end Slim

end
end Koala7054

end SlimWideSlope7054

section SlimWideGrowth7054

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
namespace Wide
open MvPolynomial
variable {r₀ : ℕ}

open MvPolynomial

variable {L : Type*} [Field L] {I : Ideal (MvPolynomial (Fin r₀) L)} {d n m b j : ℕ}

variable {P : Ideal (MvPolynomial (Fin r₀) L)} {q : MvPolynomial (Fin r₀) L}
    {u k nMax : ℕ}

theorem rank [Module.Finite L (MvPolynomial (Fin r₀) L ⧸ P)]
    (h : Grow b m nMax d) (hm : 0 < m) (hP : P.IsMaximal)
    (hmax : Module.finrank L (MvPolynomial (Fin r₀) L ⧸ P) ≤ nMax)
    (hi : I.IsPrime) (hlt : I < P) (hq : q ∉ I) (hq' : q ∈ I ⊔ P^m)
    (hdeg : q.totalDegree ≤ b) :
    Module.finrank L (MvPolynomial (Fin r₀) L ⧸ P) < affineHilbertFunction I d := by
  by_contra! he
  have hk : (layer I d).card ≤ h.k := by
    by_contra! hn
    have hh := slope_lower (Nat.succ_le_of_lt hn) (Nat.succ_le_succ h.hkd)
    exact (not_le.mpr h.bound) (hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (he.trans hmax)) _))
  have : Module.Finite L (MvPolynomial (Fin r₀) L ⧸ (I ⊔ P^m)) := finite_thick
    (show P^m ≤ I ⊔ P^m from le_sup_right)
  have h1 := thick_mass (k:=L) hP hi hlt m
  have h2 := slope_cut hi le_sup_left hq hq' hdeg (hk.trans h.hkd)
  have h3 := slope_lower (I:=I) (d:=d) le_rfl ((hk.trans h.hkd).trans (Nat.le_succ _))
  have := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  exact growth_false h Module.finrank_pos hm hk
    (h3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _)) (h1.trans h2)


end Wide
end Slim

end
end Koala7054

end SlimWideGrowth7054

section SlimWideMap7054

set_option maxHeartbeats 790000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
namespace Wide
open MvPolynomial
variable {r₀ : ℕ}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open scoped Pointwise
variable {c x : Cap4} {P I : Ideal Poly3Z} {f q : Poly3Z} {m d n b : ℕ}
abbrev Wider (r : ℕ) := MvPolynomial (Fin r) RatZ
variable {φ : Wider r₀ →ₐ[RatZ] Poly3Z}

structure Chart (c : Cap4) (φ : Wider r₀ →ₐ[RatZ] Poly3Z) : Prop where
  src : Chamber4 c
  each : ∀ i, φ (MvPolynomial.X i) ∈ room c
  got : ∀ a ∈ exps c, ∃ i, φ (MvPolynomial.X i) = monomial a 1

lemma expand (hc : Chamber4 c) (d : ℕ) :
    exps (scaleCap4 d c) + exps c = exps (scaleCap4 (d+1) c) := by
  simpa only [exps,scaleCap4,Nat.succ_mul] using Support4Cap3_add (chamber4_scale hc d) hc

lemma room_step (hc : Chamber4 c) {p q : Poly3Z} (hp : p ∈ room (scaleCap4 d c))
    (hq : q ∈ room c) : p*q ∈ room (scaleCap4 (d+1) c) := by
  apply room_iff.mpr
  intro a ha
  rw [←expand hc]
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul p q ha)
  exact ⟨_,room_iff.mp hp _ hi,_,room_iff.mp hq _ hj,rfl⟩

lemma Chart.term (h : Chart c φ) (a : Expo r₀) (k : RatZ) :
    ∀ d : ℕ, (monomial a k).totalDegree ≤ d → φ (monomial a k) ∈ room (scaleCap4 d c) := by
  refine MvPolynomial.induction_on_monomial
    (motive:=fun p : Wider r₀ => ∀ d, p.totalDegree ≤ d → φ p ∈ room (scaleCap4 d c)) ?_ ?_ a k
  · intro z d hd
    apply room_iff.mpr
    intro i hi
    have hx : φ (MvPolynomial.C z) = MvPolynomial.C z := φ.commutes _
    rw [hx] at hi
    have hz := support_C_subset hi
    obtain rfl := mem_singleton.mp hz
    exact zero_mem_Support4Cap3 _ _ _ _
  · intro p i ih d hd
    by_cases hp : p = 0
    · simp [hp]
    rw [totalDegree_mul_of_isDomain hp (X_ne_zero i),totalDegree_X] at hd
    cases d with
    | zero => omega
    | succ d =>
      rw [map_mul]
      exact room_step h.src (ih d (by omega)) (h.each i)

lemma Chart.image (h : Chart c φ) {p : Wider r₀} (hd : p.totalDegree ≤ d) :
    φ p ∈ room (scaleCap4 d c) := by
  rw [as_sum p,map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    h.term a _ d ((totalDegree_monomial_le a _).trans ((le_totalDegree ha).trans hd))

end Wide
end Slim

end
end Koala7054

end SlimWideMap7054

section SlimWideReturn7054

set_option maxHeartbeats 790000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
namespace Wide
open MvPolynomial
variable {r₀ : ℕ}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open scoped Pointwise
variable {c x : Cap4} {P I : Ideal Poly3Z} {f q : Poly3Z} {m d n b : ℕ}
variable {φ : Wider r₀ →ₐ[RatZ] Poly3Z}

lemma Chart.preterm (h : Chart c φ) (k : RatZ) {a : Expo 3} (ha : a ∈ exps (scaleCap4 d c)) :
    ∃ q : Wider r₀, q.totalDegree ≤ d ∧ φ q = monomial a k := by
  induction d generalizing a with
  | zero =>
    have hz : a = 0 := by
      simp only [exps,Support4Cap3,Set.mem_ofPred_eq,scaleCap4,Nat.zero_mul] at ha
      ext i
      fin_cases i
      · change a 0 = 0; omega
      · change a 1 = 0; omega
      · change a 2 = 0; omega
    refine ⟨MvPolynomial.C k,by simp,?_⟩
    rw [hz]
    exact φ.commutes k
  | succ d ih =>
    rw [← expand h.src] at ha
    obtain ⟨i,hi,j,hj,rfl⟩ := ha
    obtain ⟨q,hq,he⟩ := ih hi
    obtain ⟨s,hs⟩ := h.got _ hj
    refine ⟨q * MvPolynomial.X s,(totalDegree_mul _ _).trans ?_,?_⟩
    · rw [totalDegree_X]
      omega
    rw [map_mul,he,hs,monomial_mul_monomial,mul_one]

lemma Chart.pre (h : Chart c φ) (hf : f ∈ room (scaleCap4 d c)) :
    ∃ q : Wider r₀, q.totalDegree ≤ d ∧ φ q = f := by
  have hx (a) (ha : a ∈ f.support) := h.preterm (f.coeff a) (room_iff.mp hf a ha)
  choose! q hq he using hx
  refine ⟨∑ a ∈ f.support, q a,?_,?_⟩
  · rw [←mem_restrictTotalDegree]
    exact Submodule.sum_mem _ (fun a ha => (mem_restrictTotalDegree _ _ _).mpr (hq a ha))
  rw [map_sum]
  exact (sum_congr rfl he).trans (as_sum f).symm

lemma Chart.full (h : Chart c φ) (hu : leCap4 unitCap4 c) : Function.Surjective φ := by
  intro g
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a,φ.commutes a⟩
  | add a b hA hB =>
    obtain ⟨q,rfl⟩ := hA
    obtain ⟨r,rfl⟩ := hB
    exact ⟨q+r,map_add ..⟩
  | mul_X a i hA =>
    obtain ⟨q,rfl⟩ := hA
    have hx : Finsupp.single i 1 ∈ exps c := by
      apply Support4Cap3_mono hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
      fin_cases i <;> simp [unitCap4,Support4Cap3]
    obtain ⟨j,hj⟩ := h.got _ hx
    exact ⟨q*MvPolynomial.X j,by rw [map_mul,hj]; rfl⟩

lemma charts (hc : Chamber4 c) : ∃ r : ℕ, ∃ φ : Wider r →ₐ[RatZ] Poly3Z, Chart c φ := by
  have : Finite (exps c) := (Support4Cap3_finite _ _ _ _).to_subtype
  let e := Finite.equivFin (exps c)
  let v := fun i => (monomial (e.symm i).val 1 : Poly3Z)
  refine ⟨_,aeval v,hc,?_,?_⟩
  · intro i
    rw [aeval_X]
    apply room_iff.mpr
    intro a ha
    exact (mem_singleton.mp (support_monomial_subset ha)).symm ▸ (e.symm i).property
  intro a ha
  refine ⟨e ⟨a,ha⟩,?_⟩
  simp [v]

end Wide
end Slim

end
end Koala7054

end SlimWideReturn7054

section SlimWideQuotient7054

set_option maxHeartbeats 790000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
namespace Wide
open MvPolynomial
variable {r₀ : ℕ}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open scoped Pointwise
variable {c x : Cap4} {P I : Ideal Poly3Z} {f q : Poly3Z} {m d n b : ℕ}
variable {φ : Wider r₀ →ₐ[RatZ] Poly3Z}

abbrev pull (φ : Wider r₀ →ₐ[RatZ] Poly3Z) (I : Ideal Poly3Z) :=
  I.comap φ.toRingHom

lemma pull_eq (h : Function.Surjective φ) (I : Ideal Poly3Z) :
    Nonempty ((Wider r₀ ⧸ pull φ I) ≃ₐ[RatZ] (Poly3Z ⧸ I)) := by
  let u := (Ideal.Quotient.mkₐ RatZ I).comp φ
  have hu : Function.Surjective u := Ideal.Quotient.mk_surjective.comp h
  have he : pull φ I = RingHom.ker u := by
    ext y
    exact (Ideal.Quotient.eq_zero_iff_mem (I:=I) (a:=φ y)).symm
  exact ⟨(Ideal.quotientEquivAlgOfEq RatZ he).trans (Ideal.quotientKerAlgEquivOfSurjective hu)⟩

lemma pull_lt (h : Function.Surjective φ) (hl : I < P) : pull φ I < pull φ P := by
  refine lt_of_le_not_ge (Ideal.comap_mono hl.le) (fun he => hl.not_ge ?_)
  intro x hx
  obtain ⟨q,rfl⟩ := h x
  exact he hx

lemma pull_high (h : Function.Surjective φ) (I P : Ideal Poly3Z) (m : ℕ) :
    pull φ (I ⊔ P ^ m) = pull φ I ⊔ (pull φ P)^m := by
  have h1 : Function.Surjective φ.toRingHom := h
  have hm : Ideal.map φ.toRingHom (pull φ I ⊔ (pull φ P)^m) = I ⊔ P^m := by
    rw [Ideal.map_sup,Ideal.map_pow,pull,pull,Ideal.map_comap_of_surjective _ h1,
      Ideal.map_comap_of_surjective _ h1]
  have he := congrArg (Ideal.comap φ.toRingHom) hm
  rw [Ideal.comap_map_of_surjective _ h1] at he
  refine he.symm.trans (sup_eq_left.mpr ?_)
  apply le_trans _ le_sup_left
  intro y hy
  change φ y ∈ I
  change φ y = 0 at hy
  rw [hy]
  exact I.zero_mem

lemma Chart.small [Module.Finite RatZ (Poly3Z ⧸ P)] (h : Chart c φ) (hl : I ≤ P)
    (hr : ∀ f ∈ rows x P, f ∈ I) (hc : leCap4 (scaleCap4 d c) x) :
    affineHilbertFunction (pull φ I) d ≤ Module.finrank RatZ (Poly3Z ⧸ P) := by
  let l := ((Ideal.Quotient.liftₐ (pull φ I) ((Ideal.Quotient.mkₐ RatZ P).comp φ)
    (fun y hy => Ideal.Quotient.eq_zero_iff_mem.mpr (hl hy))).toLinearMap).domRestrict
      (quotientDegreeLE (pull φ I) d)
  have hi : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).mpr
    rintro ⟨a,ha⟩ h0
    obtain ⟨q,hq,rfl⟩ := mem_quotientDegreeLE.mp ha
    have he : Ideal.Quotient.mk P (φ q) = 0 := h0
    have hm : φ q ∈ I := hr _ ⟨room_le hc (h.image hq),Ideal.Quotient.eq_zero_iff_mem.mp he⟩
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  exact LinearMap.finrank_le_finrank_of_injective hi

end Wide
end Slim

end
end Koala7054

end SlimWideQuotient7054

section SlimWideCover7054

set_option maxHeartbeats 660000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
namespace Wide
open MvPolynomial
variable {r₀ : ℕ}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open scoped Pointwise
variable {c x : Cap4} {P I : Ideal Poly3Z} {f q : Poly3Z} {m d n b : ℕ}
variable {φ : Wider r₀ →ₐ[RatZ] Poly3Z}

lemma Chart.tall [Module.Finite RatZ (Poly3Z ⧸ P)] (ha : Chart c φ)
    (hu : leCap4 unitCap4 c) (h : Grow b m n d) (hm : 0 < m)
    (hp : P.IsMaximal) (hn : Module.finrank RatZ (Poly3Z ⧸ P) ≤ n)
    (hi : I.IsPrime) (hl : I < P) (h₁ : f ∉ I) (h₂ : f ∈ I ⊔ P^m)
    (hf : f ∈ room (scaleCap4 b c)) :
    Module.finrank RatZ (Poly3Z ⧸ P) < affineHilbertFunction (pull φ I) d := by
  obtain ⟨a,hd,rfl⟩ := ha.pre hf
  have hs := ha.full hu
  obtain ⟨u⟩ := pull_eq hs P
  let e := u.toLinearEquiv
  have : Module.Finite RatZ (Wider r₀ ⧸ pull φ P) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hph : (pull φ P).IsMaximal := Ideal.comap_isMaximal_of_surjective _ hs
  have ht : a ∈ pull φ I ⊔ (pull φ P)^m := by rw [←pull_high hs]; exact h₂
  rw [←e.finrank_eq] at hn ⊢
  exact rank h hm hph hn (hi.comap _) (pull_lt hs hl) h₁ ht hd

theorem cover [Module.Finite RatZ (Poly3Z ⧸ P)] (hc : Chamber4 c)
    (hu : leCap4 unitCap4 c) (h : Grow b m n d) (hm : 0 < m)
    (hp : P.IsMaximal) (hn : Module.finrank RatZ (Poly3Z ⧸ P) ≤ n)
    (hx : leCap4 (scaleCap4 d c) x)
    (hs : ∀ I : Ideal Poly3Z, I.IsPrime → I < P →
        ∃ q : Poly3Z, q ∉ I ∧ q ∈ P^m ∧ q ∈ room (scaleCap4 b c)) : Cover x P := by
  obtain ⟨r,ψ,ha⟩ := charts hc
  intro I hi hl
  by_contra! hr
  obtain ⟨q,hq,hq',hd⟩ := hs I hi hl
  exact (ha.tall hu h hm hp hn hi hl hq (Ideal.mem_sup_right hq') hd).not_ge (ha.small hl.le hr hx)

end Wide
end Slim

end
end Koala7054

end SlimWideCover7054

section RectMetricProject7054

set_option maxHeartbeats 840000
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

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

lemma jet_project {q₀ : ℕ} {q : Jets5} (h : ∀ w, wordWt e q₀ w ≤ e*r → iterateD w q ∈ liftIdeal W)
    (hx : W ≤ locus parameter C) :
    Slim.pass (grad3 (L:=RatZ)) (C.map toPoly3Z) r (reduce5 q) := by
  induction r generalizing q with
  | zero => exact reduce5_send (Ideal.map_mono hx (h [] (Nat.zero_le _)))
  | succ r ih =>
    rw [Slim.pass]
    rw [Nat.mul_succ] at h
    refine ⟨ih (fun w hw => h w (by omega)),fun i => ?_⟩
    rw [←red_D]
    apply ih
    intro w hw
    have h0 : wordWt e q₀ [i.castSucc.castSucc] = e := by
      simp [wordWt,stepWt,i.isLt]
    have he := h (w++[i.castSucc.castSucc]) (by rw [wordWt_append,h0];omega)
    rw [iterateD_append] at he
    exact he

lemma Deep.jetpow {q₀ : ℕ} (hh : Deep R₀ e q₀ m) (hne : n ≤ m) (hb : baseOf (R₀.floor n) W)
    (hi : f ∈ R₀.floor i) (hr : i+e*r ≤ n) (hx : W ≤ locus parameter C)
    (hm : (C.map toPoly3Z).IsMaximal)
    [Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z)]
    (hs : Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z) < p7000) (hr' : r < p7000) :
    toPoly3Z (specFrob f) ∈ (C.map toPoly3Z)^(r+1) := by
  let P := C.map toPoly3Z
  let : Field (Poly3Z ⧸ P) := Ideal.Quotient.field P
  have : CharP RatZ p7000 := Bezoutian3Cap7000.charP_ratZ
  have : Algebra.IsSeparable RatZ (Poly3Z ⧸ P) :=
    Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char Bezoutian3Cap7000.prime_p7000 hs
  have : Algebra.FormallyEtale RatZ (Poly3Z ⧸ P) := Algebra.FormallyEtale.of_isSeparable _ _
  have hs' := jet_project (r:=r) (e:=e) (q₀:=q₀) (q:=pack BaseField f)
    (fun w hw => hh hne hb hi w (by omega)) hx
  rw [reduce5_pack] at hs'
  exact hs'.in_power hm.isPrime hr'


end Ladder
end Rect

end
end Koala7054

end RectMetricProject7054
