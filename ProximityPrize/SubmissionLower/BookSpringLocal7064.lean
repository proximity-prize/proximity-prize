import ProximityPrize.SubmissionLower.BookSpringBlocks7064

section SpringShop7059

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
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

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value
namespace Motion
open MvPolynomial
open Koala7000.StaticDiff (pderivX dX dX_eval dX_polyJetPoint_0 dX_polyJetPoint_1
  dX_C dX_zero dX_add dX_mul dX_one pderivX_zero pderivX_C pderivX_X pderivX_mul
  pderivX_add hasCap4_pderivX curve_proper_cut_count jetPoint_injOn)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective)
variable {q q' : Poly4} {g : Poly3Z}



open Route (points twice_count)
variable {N J R S U B : ℕ}

open Koala7059.Spring (Sparse used)
namespace LocalPair
variable {z v : ℕ}
theorem first_row [Module.Finite RatZ (Poly3Z ⧸ P)] (hc : Chamber4 c)
    (h : used P c < Slim.count c) : ∃ a ∈ Slim.rows c P, a ≠ (0 : Poly3Z) := by
  let ρ := ((Ideal.Quotient.mkₐ RatZ P).toLinearMap).comp (room c).subtype
  change Module.finrank RatZ (LinearMap.range ρ) < Slim.count c at h
  have he : ¬Function.Injective ρ := by
    intro hi
    rw [LinearMap.finrank_range_of_inj hi,room_rank hc] at h
    exact (lt_irrefl _ h)
  rw [Function.Injective] at he
  push Not at he
  obtain ⟨x,y,hxy,hn⟩ := he
  have hh : ρ (x - y) = 0 := by rw [_root_.map_sub ρ,hxy,sub_self]
  refine ⟨(x - y).val, ⟨(x - y).property, Ideal.Quotient.eq_zero_iff_mem.mp hh⟩,?_⟩
  intro hz
  exact hn (sub_eq_zero.mp (Subtype.ext hz))

theorem second {e : Cap4} {f : Poly3Z} [Module.Finite RatZ (Poly3Z ⧸ P)] (hc : Chamber4 c)
    (he : Chamber4 e) (h : used P c + Slim.count e < Slim.count c)
    (hsmall : ∀ y, f * y ∈ room c → y ∈ room e) :
    ∃ g ∈ Slim.rows c P, ¬ f ∣ g := by
  let ρ := ((Ideal.Quotient.mkₐ RatZ P).toLinearMap).comp (room c).subtype
  let μ := (LinearMap.mulLeft RatZ f).comp (room e).subtype
  have hr := LinearMap.finrank_range_add_finrank_ker (K := RatZ) (V := ↥(room c)) (V₂ := Poly3Z ⧸ P) ρ
  unfold used at h
  change Module.finrank RatZ (LinearMap.range ρ) + Slim.count e < Slim.count c at h
  have hm := LinearMap.finrank_range_le (R := RatZ) μ
  rw [room_rank he] at hm
  rw [room_rank hc] at hr
  by_contra! hdiv
  let σ := (room c).subtype.comp (LinearMap.ker ρ).subtype
  have hi : Function.Injective σ :=
    (room c).subtype_injective.comp (LinearMap.ker ρ).subtype_injective
  have hsub : LinearMap.range σ ≤ LinearMap.range μ := by
    rintro _ ⟨x,rfl⟩
    have hmem : σ x ∈ Slim.rows c P :=
      ⟨x.val.property,Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp x.property)⟩
    obtain ⟨y,hy⟩ := hdiv _ hmem
    have hye : y ∈ room e := hsmall _ (hy ▸ hmem.1)
    exact ⟨⟨y,hye⟩,hy.symm⟩
  have ht := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hi] at ht
  omega


def stride (z d w : ℕ) := max ((d+z-1)/z) ((w+1)/2)
def fits (z d w : ℕ) : Bool := decide (d ≤ stride z d w*z ∧ w ≤ stride z d w*2)
lemma available (h : Sparse P z v) (hf : fits z d w) :
    used P (Slim.box d w) ≤ (stride z d w+1)*v := by
  simp only [fits,decide_eq_true_eq] at hf
  apply h
  simp only [leCap4,scaleCap4,Slim.box]
  omega

def Good (z N J n lo t hi u : ℕ) :=
  ∀ {P : Ideal Poly3Z} [Module.Finite RatZ (Poly3Z ⧸ P)], Sparse P z n →
  ∀ {g : Poly3Z}, g ≠ 0 → lo ≤ g.totalDegree → t ≤ idx g →
    g.totalDegree ≤ hi → idx g ≤ u → Next N J P g

lemma ticket (hfit : fits z d w) [Module.Finite RatZ (Poly3Z ⧸ P)] (hn : Sparse P z n)
    (hg : g ≠ 0) (h1 : j ≤ i) (h2 : w ≤ d) (h3 : i+d ≤ N) (h4 : j+w ≤ J)
    (h5 : t ≤ b) (h6 : (stride z d w+1)*n + Slim.count (Slim.box b t) < Slim.count (Slim.box d w))
    (h7 : g.totalDegree ≤ i) (h8 : idx g ≤ j)
    (h9 : d ≤ b + g.totalDegree) (h10 : w ≤ t + idx g) :
    Next N J P g := by
  refine ⟨i,j,d,w,h1,h2,h3,h4,mem_box.mpr ⟨h7,h8⟩,?_⟩
  refine second (chamber_box h2) (chamber_box h5)
    ((Nat.add_le_add_right (available hn hfit) _).trans_lt h6) ?_
  intro f hf
  by_cases h : f = 0
  · rw [h];exact Submodule.zero_mem _
  have hm := product_box hg h hf
  rw [mem_box]
  omega

def Closed (z N J n l t h u : ℕ) : Bool :=
  let i := max h u
  let d := N-i
  let w := J-u
  let v := w-t
  let b := max (d-l) v
  decide (i ≤ N) && decide (u ≤ J) && decide (w ≤ d) &&
    fits z d w && decide (2*((stride z d w+1)*n) + points b v < points d w)

lemma Closed.sound (hc : Closed z N J n l t k j) : Good z N J n l t k j := by
  let i := max k j
  let d := N-i
  let w := J-j
  let v := w-t
  let b := max (d-l) v
  have hv : v ≤ b := le_max_right ..
  simp only [Closed,fits,Bool.and_eq_true,decide_eq_true_eq] at hc
  have he : (((i ≤ N ∧ j ≤ J) ∧ w ≤ d) ∧ (d ≤ stride z d w*z ∧ w ≤ stride z d w*2)) ∧ 2*((stride z d w+1)*n) + points b v < points d w := hc
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,hfit⟩,h₄⟩ := he
  rw [←twice_count hv,←twice_count h₃] at h₄
  intro P _ hn g hg hl ht hk hj
  exact ticket (i:=i) (j:=j) (by simpa only [fits,decide_eq_true_eq] using hfit : fits z d w) hn hg (le_max_right ..) h₃ (by omega) (by omega) hv
    (by omega) (hk.trans (le_max_left ..)) hj (by omega) (by omega)

def check (z N J n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,l,t,h,u => Closed z N J n l t h u
  | r+1,l,t,h,u =>
    if Closed z N J n l t h u then true else
    if t < u ∧ (l = h ∨ 1 < u-t ∨ h-l < 7) then
      let s := t+(u-t)/2
      check z N J n r l t h s && check z N J n r l (s+1) h u
    else
      let s := l+(h-l)/2
      check z N J n r l t s u && check z N J n r (s+1) t h u

lemma check_sound (r : ℕ) (hc : check z N J n r l t k j) : Good z N J n l t k j := by
  induction r generalizing l t k j with
  | zero => exact Closed.sound hc
  | succ r ih =>
    rw [check] at hc
    split at hc
    · exact Closed.sound (by assumption)
    split at hc
    · simp only [Bool.and_eq_true] at hc
      intro P _ hn g hg hl ht hk hj
      rcases le_or_gt (idx g) (t+(j-t)/2) with hh|hh
      · exact ih hc.1 hn hg hl ht hk hh
      · exact ih hc.2 hn hg hl hh hk hj
    · simp only [Bool.and_eq_true] at hc
      intro P _ hn g hg hl ht hk hj
      rcases le_or_gt g.totalDegree (l+(k-l)/2) with hh|hh
      · exact ih hc.1 hn hg hl ht hh hj
      · exact ih hc.2 hn hg hh ht hk hj


def usedBound (z v i j : ℕ) := (stride z i j+1)*v

structure Quote (z N J v i j : ℕ) : Prop where
  first : j ≤ i
  small : i ≤ N
  full : usedBound z v i j < Slim.count (Slim.box i j)
  fit : fits z i j
  good : Good z N J v 1 1 i j

def run (z N J v i j : ℕ) : Bool :=
  (decide (j ≤ i) && decide (i ≤ N)) &&
    (decide (2*usedBound z v i j < points i j) && fits z i j) &&
    check z N J v 25 1 1 i j

lemma ok (h : run z N J v i j) : Quote z N J v i j := by
  simp only [run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3,h4⟩,h5⟩ := h
  rw [←twice_count h1] at h3
  exact ⟨h1,h2,by omega,h4,check_sound _ h5⟩

lemma Quote.take (h : Quote z N J v i j) (hb : Sparse (C.map toPoly3Z) z v) (hN : N < p7000) (hL : leCap4 (Slim.box N J) L)
    (hf : Several C) (hv : Valid D M κ L) (he : FiniteAt C)
    (hprice : ¬ PricedCurve M L C) :
    ∃ g, Prime g ∧ g ∈ C.map toPoly3Z ∧ Next N J (C.map toPoly3Z) g := by
  have hn := available hb h.fit
  have := he.finite
  obtain ⟨v,hv',hv0⟩ := first_row (P:=C.map toPoly3Z) (chamber_box h.first) (hn.trans_lt h.full)
  obtain ⟨f,hf',hfp,hfv⟩ := Slim.prime_part he.prime hv'.2 hv0
  obtain ⟨h1,h2⟩ := mem_box.mp (box_dvd hv'.1 hv0 hfv)
  have h3 : 1 ≤ f.totalDegree := by
    by_contra! ht
    have hx := totalDegree_eq_zero_iff_eq_C.mp (show f.totalDegree = 0 by omega)
    have hy : f.coeff 0 ≠ 0 := fun hz => hf'.ne_zero (by rw [hx,hz,map_zero])
    exact hf'.not_isUnit (hx ▸ (isUnit_iff_ne_zero.mpr hy).map MvPolynomial.C)
  have h4 : 1 ≤ idx f := by
    by_contra! ht
    exact hprice (hf.short hv (h3.trans h1) (h.small.trans_lt hN) (h.small.trans hL.1)
      (mem_box.mpr ⟨h1,show idx f ≤ 0 by omega⟩) hf'.ne_zero hfp)
  exact ⟨f,hf',hfp,h.good hb hf'.ne_zero h3 h4 h1 h2⟩

end LocalPair
end Motion
end Ladder
end Rect
end
end Koala7054
end SpringShop7059
