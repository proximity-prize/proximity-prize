import ProximityPrize.SubmissionLower.BookRectScreenFork7054

set_option autoImplicit false
set_option Elab.async false

section RectPlaneMinimum7054

set_option maxHeartbeats 720000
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

open MvPolynomial
lemma degree_three {P : Ideal Jets5} (hp : P ≠ ⊤)
    (hd : (affineHilbertPolynomial P).natDegree = 3) : 1 ≤ affineDegree P := by
  set H := affineHilbertPolynomial P
  obtain ⟨N,h⟩ := exists_eval_affineHilbertPolynomial P
  have hx (x : ℚ) : H.eval x = H.coeff 0 + H.coeff 1 * x + H.coeff 2 * x^2 + H.coeff 3 * x^3 := by
    conv_lhs => rw [H.as_sum_range_C_mul_X_pow,hd]
    simp [Finset.sum_range_succ]
  have he : affineDegree P = (affineHilbertFunction P (N+3) : ℚ) + 3 * affineHilbertFunction P (N+1) -
      (3 * affineHilbertFunction P (N+2) + affineHilbertFunction P N) := by
    rw [←h _ (by omega : N ≤ N+3),← h N le_rfl,←h _ (by omega : N ≤ N+1),←h _ (by omega : N ≤ N+2),
      hx,hx,hx,hx,affineDegree,Polynomial.leadingCoeff,hd]
    push_cast
    norm_num [Nat.factorial]
    ring
  have hz := affineDegree_pos hp
  rw [he] at hz ⊢
  suffices hlt : 3 * affineHilbertFunction P (N+2) + affineHilbertFunction P N <
      affineHilbertFunction P (N+3) + 3 * affineHilbertFunction P (N+1) by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hlt
  rw [sub_pos] at hz
  exact_mod_cast hz

open MvPolynomial
lemma Horizon.minimum (h : Horizon D) (hp : W.IsPrime) (hw : Bound W 3) (hd : d5 W = 3) :
    1 ≤ mass D.shape W {2,3,4} := by
  have ht : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  have hf : FitsProjection D.shape {2,3,4} (id : Fin 5 → Fin 5) :=
    FitsProjection.of_slab (by decide) Function.injective_id survey_unit h
  refine le_trans (degree_three ht.ne_top hd) (projection hw hf hd ?_)
  ext x
  change rename id x ∈ liftIdeal W ↔ x ∈ liftIdeal W
  simp


end Ladder
end Rect

end
end Koala7054

end RectPlaneMinimum7054

section RectPlaneCeiling7054

set_option maxHeartbeats 860000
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

open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)

structure SliceCost (R₀ : Ramp) (D : Bounds) (A : Class4) : Prop where
  rows : twoRows R₀ D
  level : Level D A
  fits : Size (graph parameter) (D.c 2) (D.b 2)

structure SliceBudget (R₀ : Ramp) (D E G : Bounds) (w t : ℕ) : Prop where
  main : SliceCost R₀ D unitClass4
  trim : SliceCost R₀ E (yard t)
  sky : Horizon G
  rows : twoRows R₀ G
  pos : 0 < w
  wide : 0 < t
  low : area E ≤ (w:ℚ)*(2*t*140)
  clear : area G < (w:ℚ)*p7000

lemma plane_on (h : Second R₀ d b W) (hv : trait W (graph parameter) V) (hg : graph parameter ∉ W) :
    V = locus parameter (ordinary V) ∧ (DimLE4 (ordinary V) 2 ∧ ¬DimLE4 (ordinary V) 1) ∧ W ≤ V := by
  have he : V = locus parameter (ordinary V) :=
    on_graph (hv.le (Ideal.mem_sup_right (Ideal.subset_span rfl)))
  have h1 := next_dim h.prime hg hv
  rw [he,locus_dim,h.dim] at h1
  have hp : (ordinary V).IsPrime := hv.isPrime.comap _
  refine ⟨he,?_,le_sup_left.trans hv.le⟩
  rw [dimLE4_iff_hilbert_le hp.ne_top,dimLE4_iff_hilbert_le hp.ne_top,
      natDegree_affineHilbertPolynomial_ext5_eq]
  change d4 (ordinary V) ≤ 2 ∧ ¬ d4 (ordinary V) ≤ 1
  omega

lemma SliceCost.total {x : Class4} (ha : SliceCost R₀ D x) (hp : W.IsPrime)
    (hw : Bound W 3) (hg : graph parameter ∉ W)
    (T : Finset (Ideal Poly5)) (ht : ∀ V ∈ T, trait W (graph parameter) V) :
    ∑ V ∈ T, mass D.shape V {3,4} ≤ mass D.shape W {2,3,4} := by
  have hv := divisor D.shape W {3,4} 2 hp (by decide) hw _ (D.fits _ ha.fits) hg T id
    (fun _ => 1) (Set.injOn_id _) (fun V hV => ⟨ht V hV,by simpa using one_le_localLength (ht V hV)⟩)
  simpa using hv

lemma SliceBudget.ceiling (h : SliceBudget R₀ D E G w t) (hw : Second R₀ d b W)
    (ht : w ≤ times2 π W) (hg : graph parameter ∉ W)
    (hv : trait W (graph parameter) V) :
    md (ordinary V) J0Class4 UClass4 ≤ ((140:ℕ):ℚ) := by
  obtain ⟨ee,dv,_⟩ := plane_on hw hv hg
  have hh := hw.bound π
  have bv := after_prime hw.prime (d:=2) hh hg hv.le
  have h1 := h.trim.level.cross dv.1 (show Bound (locus parameter (ordinary V)) 2 by rwa [←ee])
  rw [planeMass,←ee] at h1
  have h2 := h.trim.total hw.prime hh hg {V} (fun X₀ hX => by
    obtain rfl := mem_singleton.mp hX
    exact hv)
  rw [sum_singleton] at h2
  have h3 := (hw.scaled h.trim.rows ht).trans h.low
  have h4 := le_of_mul_le_mul_left h3 (Nat.cast_pos.mpr h.pos)
  norm_num
  exact le_of_mul_le_mul_left (h1.trans (h2.trans h4)) (mul_pos (by norm_num) (Nat.cast_pos.mpr h.wide))


end Ladder
end Rect

end
end Koala7054

end RectPlaneCeiling7054

section RectPlaneLow7054

set_option maxHeartbeats 970000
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

open Koala7049.Lift

def Grounded (W : Ideal Poly5) :=
  (¬ movingAt (liftIdeal W) 2) ∨ ¬ OpenThree (liftIdeal W)

lemma SliceBudget.low_plane (h : SliceBudget R₀ D E G w t) (hw : Second R₀ d b W)
    (ht : w ≤ times2 π W) (hf : Grounded W) (hm : RangeOK M)
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) (hh : 1 < Δ.card) :
    (Δ.card:ℚ) ≤ 2774 * mass D.shape W {2,3,4} := by
  have hb := hw.bound π
  have hx : mass G.shape W {2,3,4} < (p7000:ℚ) :=
    lt_of_mul_lt_mul_left ((hw.scaled h.rows ht).trans_lt h.clear) (Nat.cast_nonneg _)
  have hg : graph parameter ∉ W :=
    fun hg => hx.not_ge (graph_floor3 hw.prime hb hw.dim h.sky hh hon hg)
  let P := trait W (graph parameter)
  let Q := fun V γ => V ≤ mark M F γ
  have hall (γ) (hγ : γ ∈ Δ) : ∃ V, P V ∧ Q V γ := by
    have := point_prime parameter (jetPoint M F γ)
    exact Ideal.exists_minimalPrimes_le (show W ⊔ Ideal.span {graph parameter} ≤ mark M F γ from
      sup_le (hon γ hγ) ((Ideal.span_singleton_le_iff_mem _).mpr (graph_mem _ _)))
  rw [←one_mul (Δ.card : ℚ)]
  apply fiber_charge Δ P Q 1 (fun V => 2774 * mass D.shape V {3,4}) _ hall
  · intro V hv A he hq
    change trait W (graph parameter) V at hv
    obtain ⟨ee,dv,hl⟩ := plane_on hw hv hg
    have bv := after_prime hw.prime (d:=2) hb hg hv.le
    have pp : (ordinary V).IsPrime := hv.isPrime.comap _
    have hw' : W ≤ locus parameter (ordinary V) := hl.trans ee.le
    have hfree : ¬ FreeYZ (ordinary V) := by
      rcases hf with hy|hy
      · exact dormant hw.prime hb h.sky hx hg hw' hy
      exact blocked hy hw'
    have h0 := h.main.level.invoice hm.lo hm.hi pp dv
      (show Bound (locus parameter (ordinary V)) 2 by rwa [←ee])
      hfree (h.ceiling hw ht hg hv) le_rfl (he.trans hs)
      (F:=F) (fun γ hγ => at_ordinary (hq γ hγ))
    rwa [one_mul,←show planeMass D (ordinary V) = mass D.shape V {3,4} from by
      rw [planeMass,←ee]]
  · intro T hT
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (h.main.total hw.prime hb hg T hT) (by norm_num)


end Ladder
end Rect

end
end Koala7054

end RectPlaneLow7054

section RectPlaneTotal7054

set_option maxHeartbeats 890000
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

def Budgeted (π : Pilot R₀ n) (d b w : ℕ) (W : Ideal Poly5) :=
  Second R₀ d b W ∧ Grounded W ∧ w ≤ times2 π W

lemma SliceBudget.total (h : SliceBudget R₀ D E G w t) (hm : RangeOK M) (hs : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, ∃ W, Budgeted π d b w W ∧ W ≤ mark M F γ) :
    (w:ℚ)*Δ.card ≤ 2774 * area D + area G := by
  let price (X₀ : Bounds) (W : Ideal Poly5) := (times2 π W:ℚ) * mass X₀.shape W {2,3,4}
  apply fiber_charge Δ (Budgeted π d b w) (fun W γ => W ≤ mark M F γ) _
    (fun W => 2774 * price D W + price G W) _ ho
  · intro W hw A hA hon
    obtain ⟨hw,hf,ht⟩ := hw
    have hb := hw.bound π
    have hle (X₀ : Bounds) : (w:ℚ)*mass X₀.shape W {2,3,4} ≤ price X₀ W :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (mass_nonneg _ _ _ hb)
    have hn (X₀ : Bounds) : 0 ≤ price X₀ W :=
      mul_nonneg (Nat.cast_nonneg _) (mass_nonneg _ _ _ hb)
    by_cases hA' : 1 < A.card
    · have h1 := mul_le_mul_of_nonneg_left (h.low_plane hw ht hf hm (hA.trans hs) hon hA')
        (Nat.cast_nonneg w : (0:ℚ) ≤ w)
      rw [mul_left_comm (w:ℚ) 2774] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left (hle D) (by norm_num))).trans
        (le_add_of_nonneg_right (hn G))
    have hsmall : (A.card:ℚ) ≤ 1 := by exact_mod_cast le_of_not_gt hA'
    have hsmall' := hsmall.trans (h.sky.minimum hw.prime hb hw.dim)
    exact ((mul_le_mul_of_nonneg_left hsmall' (Nat.cast_nonneg w)).trans (hle G)).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (hn D)))
  · intro T hT
    have hor (X₀ : Bounds) (hr : twoRows R₀ X₀) : ∑ W ∈ T, price X₀ W ≤ area X₀ :=
      (hr.fund π T).total (fun W hW => (hT W hW).1.pass π)
    rw [sum_add_distrib,←mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hor D h.main.rows) (by norm_num)) (hor G h.rows)

lemma SliceBudget.active (h : SliceBudget R₀ D E G w t) (π : Pilot R₀ n) (hm : RangeOK M)
    (hh : Deep R₀ e 1 m) (ht : b ≤ m) (hc : b+1 ≤ 500) (hw : w ≤ (b+1)*(b+1-d))
    (hs : Δ ⊆ Γ)
    (ho : ∀ γ ∈ Δ, ∃ W, Second R₀ d b W ∧ Grounded W ∧ (∃ x y, Axes (liftIdeal W) x y) ∧
      W ≤ mark M F γ) :
    (w:ℚ)*Δ.card ≤ 2774 * area D + area G := by
  apply h.total (π:=π) (d:=d) (b:=b) hm hs
  intro γ hγ
  obtain ⟨W,hW,hf,hx,hl⟩ := ho _ hγ
  exact ⟨W,⟨hW,hf,hw.trans (hW.weight π ⟨_,_,hl⟩ hh ht hc hx)⟩,hl⟩


end Ladder
end Rect

end
end Koala7054

end RectPlaneTotal7054
