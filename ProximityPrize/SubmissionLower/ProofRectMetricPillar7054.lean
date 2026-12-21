import ProximityPrize.SubmissionLower.ProofRectMetricShort7054

set_option autoImplicit false
set_option Elab.async false

section RectMetricPillar7054

set_option maxHeartbeats 770000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
structure ColumnMetric (R₀ : Ramp) (M : P1.ModelAt 35387 u del) (R : Ledger)
    (m e n d b : ℕ) where
  limit : Bounds
  j : ℕ
  start : ℕ
  marks : ℕ
  small : Cap4
  closed : Cap4
  rows : threeRows R₀ R.D
  rate : RateOK R.D R.rate
  ceil : Crown R₀ limit R.w j
  wall : Wall R₀ m e d b start
  comp : Compress R₀ j marks small
  hi : n ≤ m
  gap : start+e*marks ≤ n
  val : Valid R.D M R.rate closed
  fit : Fit small closed j
  pay : 1 ≤ R.D.b 3
  cut : 1 ≤ limit.b 3

lemma ColumnMetric.count (h : ColumnMetric R₀ M R m e n d b) (hh : Deep R₀ e m)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hp : Port π m W) (hcyl : pillar W)
    (ht : R.w ≤ times3 π W) (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (ha : ∀ γ ∈ Δ, Good R₀ d b (mark M F γ)) (hc : 1 < Δ.card) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {3,4} := by
  have h₁ : curveDeg4 (ordinary W) UClass4 ≤ (h.j:ℚ) := by
    have hx := hcyl.bound hp.prime hp.bound hp.dim h.ceil.lead h.cut
    rw [h.ceil.last] at hx
    refine hx.trans (le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr h.ceil.pos : (0:ℚ) < R.w))
    exact (hp.scaled h.ceil.rows ht).trans h.ceil.limit
  have hcost := hcyl.bound hp.prime hp.bound hp.dim h.rate.lead h.pay
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost (zero_le_one.trans h.rate.rate))
  have hd : d4 (ordinary W) = 1 := by have := hcyl.dim hp.prime;rw [hp.dim] at this;omega
  refine h.rate.use rule hm (hp.prime.comap _) hd hs (fun γ hγ => at_ordinary (hon γ hγ)) ?_
  intro hx _
  have he (y : K) (hy : y ∈ Δ) : locus parameter (ordinary W) ≤ mark M F y := by
    rw [hcyl.face]
    exact sup_le (hon _ hy) ((Ideal.span_singleton_le_iff_mem _).mpr (graph_mem _ _))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Δ.card by omega)
  have hr := h.wall.clear hh hx.hp hd ((ha z hz).along (he z hz)) hc he
  have hW : W ≤ locus parameter (ordinary W) := by rw [hcyl.face];exact le_sup_left
  exact hx.fit h.val h.ceil.small h₁ (h.comp.use hh h.hi hp.here h.gap hW hx h.ceil.small h₁ hr) h.fit


end Ladder
end Rect

end
end Koala7054

end RectMetricPillar7054

section RectTowerFourth7054

set_option maxHeartbeats 710000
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


namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op}

variable {I : Layer W}

variable {e : ℕ}
lemma corr4 (hn : v+d+m+l ≤ 16000)
    {w : ℕ} (he : 0 < e) (hw : 10001*e*e*e*e*w ≤ 10000*(l*m*d*v)) (hp : 0 < w) :
    (24*e*e*e*e)*(p7000+v+d+m+l)^4*(w-1) < p7000^4*(24*l*m*d*v) := by
  have h1 : p7000+v+d+m+l ≤ p7000+16000 := by omega
  have h2 : (p7000+v+d+m+l)^4 * 10000 ≤ p7000^4 * 10001 :=
    (Nat.mul_le_mul_right 10000 (Nat.pow_le_pow_left h1 4)).trans (by decide +kernel)
  apply Nat.lt_of_mul_lt_mul_right (a := 10000)
  calc
    _ = 24*((p7000+v+d+m+l)^4*10000)*(e*e*e*e*(w-1)) := by ring
    _ ≤ 24*(p7000^4*10001)*(e*e*e*e*(w-1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 24*p7000^4*(10001*e*e*e*e*(w-1)) := by ring
    _ < 24*p7000^4*(10001*e*e*e*e*w) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by decide)
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ 24*p7000^4*(10000*(l*m*d*v)) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring


lemma Paid.fee4 {hp : W.IsPrime} (h : Paid hp I 4 (24*e*e*e*e)) (he : 0 < e)
    {g : Jets5}
    (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d)
    (hg : g ∈ I.part v) (hv : 0 < v) (hn : v+d+m+l ≤ 16000)
    (hw : 10001*e*e*e*e*w ≤ 10000*(l*m*d*v)) (hz : 0 < w) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,q,r,g}) W hp := by
  have hu := four_upper hp ⊥ hf hl hq hm hr hd hg hv p7000
  have heq : Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔ Ideal.span {g} =
      Ideal.span {f,q,r,g} := by
    rw [←Ideal.span_union,←Ideal.span_union,←Ideal.span_union];congr 1;ext x;simp;tauto
  rw [measure,sup_bot_eq,bot_sup_eq,heq] at hu
  exact length_compare (h _ (by decide) le_rfl) hu (corr4 hn he hw hz)

end Tower
end Rect

end
end Koala7054

end RectTowerFourth7054

section RectTowerPivots7054

set_option maxHeartbeats 710000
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


namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op}

variable {I : Layer W}

variable {S : Finset (Fin 5)}

lemma select_outside {n : ℕ} (hs : S.card+n ≤ 5) :
    ∃ p : Fin n → Fin 5, Function.Injective p ∧ ∀ j ∈ S, ∀ i, j ≠ p i := by
  have h : n ≤ Sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
  obtain ⟨T,ht,hT⟩ := exists_subset_card_eq h
  let a := (Fintype.equivFinOfCardEq (show Fintype.card T = n by simpa using hT)).symm
  refine ⟨fun i => (a i).val,Subtype.val_injective.comp a.injective,?_⟩
  intro j hj i hji
  change j = (a i).val at hji
  exact mem_compl.mp (ht (a i).property) (hji ▸ hj)

lemma pick_basic (hp : W.IsPrime) (hw : (affineHilbertPolynomial W).natDegree ≤ 1)
    (hs : S.card ≤ 2) :
    ∃ t, ∃ q ∈ W, (∀ j ∈ S, basic j q = 0) ∧ basic t q ∉ W := by
  obtain ⟨p,hp',hn⟩ := select_outside (S:=S) (n:=3) (by omega)
  let z : Fin 3 → Jets5 := fun i => MvPolynomial.X (p i)
  obtain ⟨r,hr,i,hi⟩ := free hp hw z
  have ht : ∀ j, basic (p i) (z j) = if i = j then 1 else 0 := by
    intro j; simp [z,basic_X,hp'.eq_iff]
  refine ⟨p i,_,hr,fun j hj => ?_,?_⟩
  · apply Absolute.constant (.inr ⟨_,rfl⟩)
    intro k
    simp [z,basic_X,hn j hj]
  rw [deriv (.inr ⟨_,rfl⟩) _ ht]
  exact hi

lemma pick_end (hp : W.IsPrime) (hw : (affineHilbertPolynomial W).natDegree ≤ 1)
    (hs : S.card ≤ 3) :
    ∃ D, allowed D ∧ ∃ q ∈ W, (∀ j ∈ S, basic j q = 0) ∧ D q ∉ W := by
  obtain ⟨a,hin,hn⟩ := select_outside (S:=S) (n:=2) (by omega)
  let z : Fin 3 → Jets5 := Fin.cons time fun i => MvPolynomial.X (a i)
  let D : Fin 3 → Op := Fin.cons changeX fun i => basic (a i)
  obtain ⟨r,hr,i,hi⟩ := free hp hw z
  have ho : allowed (D i) := by
    induction i using Fin.cases with
    | zero => exact .inl rfl
    | succ k => simpa [D] using (show allowed (basic (a k)) from .inr ⟨_,rfl⟩)
  have he (k) (hk : k ∈ S) : basic k (aeval z r) = 0 := by
    apply Absolute.constant (.inr ⟨_,rfl⟩)
    intro j
    induction j using Fin.cases <;> simp [z,basic_X,basic_time,hn k hk]
  have hD : ∀ j, D i (z j) = if i = j then 1 else 0 := by
    intro j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [D,z,basic_X,basic_time,time_time,hin.eq_iff,changeX_apply (MvPolynomial.X _),pderivX_X]
    exact Ne.symm (Fin.succ_ne_zero _)
  refine ⟨D i,ho,_,hr,he,?_⟩
  rw [deriv ho _ hD]
  exact hi


end Tower
end Rect

end
end Koala7054

end RectTowerPivots7054

section RectTowerBroad7054

set_option maxHeartbeats 750000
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
local instance denseRingTowerBroad : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Absolute Tower


lemma plain_four (hp : (liftIdeal W).IsPrime) (hd : d5 W = 1)
    (hb : baseOf (R₀.floor m) W) (hy : Strong R₀ e m) (he : 0 < e) :
    ∃ I : Layer (liftIdeal W), Paid hp I 4 (24*e*e*e*e) ∧ At (W:=W) I R₀ m := by
  obtain ⟨t,q,hq,_,hu⟩ := pick_basic (S:=∅) hp hd.le (by simp)
  obtain ⟨v,r,hr,hv,hv'⟩ := pick_basic (S:={t}) hp hd.le (by simp)
  obtain ⟨z,s,hs,hz,hz'⟩ := pick_basic (S:={t,v}) hp hd.le (card_le_two)
  obtain ⟨D,hD,w,hw,ha,ha'⟩ := pick_end (S:={t,v,z}) hp hd.le (card_le_three)
  have hv₁ := (Tower.ready hp).lift he (unlimited hp hq) hu
  have hv₂ := hv₁.lift he (preserve (unlimited hp hr) (hv t (by simp)) e) hv'
  have hv₃ := hv₂.lift he (preserve (preserve (unlimited hp hs)
    (hz t (by simp)) e) (hz v (by simp)) e) hz'
  have hv₄ := hv₃.lift he (preserve (preserve (preserve (unlimited hp hw)
    (ha t (by simp)) e) (ha v (by simp)) e) (ha z (by simp)) e) ha'
  have h0 : At (W:=W) (start hp) R₀ m := by
    intro l k f hf hl
    by_cases h : l = 0
    · rw [h,(start hp).zero];exact Submodule.mem_top
    exact unlimited hp (mem_pack.mpr (hb _ (R₀.rises (by omega) hf))) _
  have h1 : At (W:=W) _ R₀ m := h0.push hy le_rfl (D:=basic t) (.inr ⟨_,rfl⟩)
  have h2 : At (W:=W) _ R₀ m := h1.push hy le_rfl (D:=basic v) (.inr ⟨_,rfl⟩)
  have h3 : At (W:=W) _ R₀ m := h2.push hy le_rfl (D:=basic z) (.inr ⟨_,rfl⟩)
  refine ⟨_,?_,h3.push hy le_rfl hD⟩
  rw [show 24*e*e*e*e = 4*e*(3*e*(2*e*(1*e*1))) by ring]
  exact hv₄


end Ladder
end Rect

end
end Koala7054

end RectTowerBroad7054

section RectTowerBroadFee7054

set_option maxHeartbeats 810000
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
local instance denseRingTowerBroadFee : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Absolute Tower


variable {g : Poly5}
lemma Strong.broad (hy : Strong R₀ e m) (he : 0 < e)
    (h₀ : RecordAt R₀ W a b f r s) (hg : g ∈ R₀.floor n)
    (hb : baseOf (R₀.floor m) W) (hL : Warrants W [f,r,s,g] l)
    (hd : d5 W = 1) (hmax : m < 4000)
    (hpay : 10001*e*e*e*e*j ≤ 10000*((m+1)*(m+1-a)*(m+1-b)*(m+1-n))) : j ≤ l := by
  by_cases hj : 0 < j
  swap
  · omega
  have hp := hL.path.stop
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨I,hI,ht⟩ := plain_four hP hd hb hy he
  have hpos : 0 < 10000*((m+1)*(m+1-a)*(m+1-b)*(m+1-n)) :=
    (show 0 < 10001*e*e*e*e*j by positivity).trans_le hpay
  have ha : 0 < m+1-a := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hbb : 0 < m+1-b := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hn : 0 < m+1-n := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  apply hL.length hp
  have ht4 : Ideal.ofList [f,r,s,g] = Ideal.span {f,r,s,g} := by
    rw [of_four,Rect.quad,trio_span,←Ideal.span_union]
    congr 1;ext z;simp;tauto
  rw [ht4,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  exact hI.fee4 he (ht h₀.head (by omega)) (Nat.succ_pos m)
    (ht h₀.mid (by omega)) ha (ht h₀.tail (by omega)) hbb (ht hg (by omega)) hn
    (by omega) hpay hj


end Ladder
end Rect

end
end Koala7054

end RectTowerBroadFee7054

section RectMetricBound7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}
open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

structure ScaledCeiling (D : Bounds) (M : P1.ModelAt 35387 u del) (d w : ℕ) : Prop where
  survey : Survey D
  low : 0 < d
  high : d < p7000
  ample : d * (area D / w) + p7000 < ((d+3).choose 3 : ℚ) * p7000
  limit : (Cstat (b7000+M.overhead.toNat):ℚ) * d ≤ p7000

theorem ScaledCeiling.pass (h : ScaledCeiling D M d w) (hm : RangeOK M)
    (hp : W.IsPrime) (hw : Bound W 1) (hd : d5 W = 1)
    (hD : mass D.shape W {4} ≤ (area D / w)) (hs : Δ ⊆ Γ)
    (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (he : 1 < Δ.card → ¬∃ x y, Axes (liftIdeal W) x y) :
    (Δ.card:ℚ) ≤ mass D.shape W {4} := by
  by_cases hh : 1 < Δ.card
  · have hy := y_varies hp hon hh hs
    have h1 := rank_one hd hy
    have hx := h.survey.lower hp hw h1 (he hh)
    have hl : (d:ℚ) * affineDegree (flatIdeal W) + 1 < ((d+3).choose 3 : ℚ) := by
      apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg p7000)
      calc
        _ = d * (p7000 * affineDegree (flatIdeal W)) + p7000 := by ring
        _ ≤ d * (area D / w) + p7000 := add_le_add_left (mul_le_mul_of_nonneg_left (hx.trans hD) (by positivity)) _
        _ < _ := h.ample
    have hu := count_flat hm.lo hm.hi hp h1 hs hon h.low h.high hl
    refine hu.trans ?_
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right h.limit (affineDegree_nonneg _)).trans hx
  exact le_trans (by exact_mod_cast le_of_not_gt hh : (Δ.card:ℚ) ≤ 1) (h.survey.minimum hp hw hd)


end Ladder
end Rect

end
end Koala7054

end RectMetricBound7054

section RectMetricPortfolio7054

set_option maxHeartbeats 825000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

def sharedCharge (π : Pilot R₀ n) (m : ℕ) (B : Bills) (A : Finset K) (η : Ideal Poly5 → K → Prop)
    (γ : K) :=
  ticket (walk3 π) {3,4} B.one A η γ ∨ ticket (walk3 π) {3,4} B.flat A η γ ∨
  ticket (walk3 π) {3,4} B.column A η γ ∨ jointBill π m B.surface A η γ

structure Portfolio (R₀ : Ramp) (M : P1.ModelAt 35387 u del) (B : Bills) (m e n d b : ℕ) where
  one : threeRows R₀ B.one.D
  flat : threeRows R₀ B.flat.D
  spatial : Bounds
  rows : threeRows R₀ spatial
  j : coversSpatial spatial
  small : area spatial < (B.flat.w:ℚ) * p7000
  uni : uniform B.one.D
  low : B.one.w = 1
  cheap : 1 ≤ B.one.rate
  β : ℕ
  δ : ℕ
  zone : FlatRate M B.flat β δ
  col : ColumnMetric R₀ M B.column m e n d b
  main : SharedMetric R₀ M B.surface m e n d b
  cost : 10001*e*e*B.column.w ≤ 10000*((n+1)*(n+1-d)*(n+1-b))
  short : ∀ j f, f ∈ R₀.floor j → f.natDegree < p7000
  smallDeg : ∀ j f, f ∈ R₀.floor j → (pack BaseField f).totalDegree < p7000

lemma Portfolio.total {η : Ideal Poly5 → K → Prop}
    (h : Portfolio R₀ M B m e n d b) : Costs A (sharedCharge π m B A η) B.total :=
  ((h.one.fund π).ticket_cost).add (((h.flat.fund π).ticket_cost).add
    (((h.col.rows.fund π).ticket_cost).add (jointBill.cost h.main.rows h.main.fourth)))

lemma Portfolio.live (h : Portfolio R₀ M B m e n d b) (hw : Port π m W)
    (hl : linkAt R₀ m M F W γ) (he : ¬movingAt (liftIdeal W) 4)
    (hy : Transcendental BaseField (gen (liftIdeal W) 0)) :
    pillar W ∧ movingAt (liftIdeal W) 3 := by
  have hh : supports R₀ m W M F {γ} := hw.link (by simpa)
  obtain ⟨f,r,s,hf,hr,hs,hx,_⟩ := hh.obtain hw.prime hw.dim (singleton_nonempty _)
  have hp : (Ideal.ofList [f,r,s]).IsMinimalPrime W := by rw [of_three];exact hx.2
  constructor
  · apply pillar_of_frozen hp _ he
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact h.short _ _ hf
    · exact h.short _ _ hr
    · exact h.short _ _ hs
  refine (line_live hp ?_ hw.dim hy hl.1).resolve_right he
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact h.smallDeg _ _ hf
  · exact h.smallDeg _ _ hr
  · exact h.smallDeg _ _ hs


end Ladder
end Rect

end
end Koala7054

end RectMetricPortfolio7054

section RectMetricEnter7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

lemma Portfolio.column (h : Portfolio R₀ M T₀.B m e n d b)
    (cap : RingCap R₀ e m n d b T₀)
    (hh : Deep R₀ e m) (hw : Port π m W)
    (ha : Good R₀ d b W) (hp : BelowPoint W) (hv : movingAt (liftIdeal W) 3) :
    T₀.B.column.w ≤ times3 π W := by
  obtain ⟨a,k,f,r,s,_,_,hr,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha.1 le_rfl
  have h2 := hr.second.le ha.2 le_rfl
  have ht := cap.step
  have hm := cap.small
  apply hh.column cap.flow cap.positive hr cap.step hw.here hL hv hw.dim (by omega)
  exact h.cost.trans (by gcongr)

lemma Portfolio.enter (h : Portfolio R₀ M T₀.B m e n d b)
    (cap : RingCap R₀ e m n d b T₀) (deep : Deep R₀ e m) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hA : A ⊆ Γ)
    (hw : Port π m W) (hl : linkAt R₀ m M F W γ)
    (ha : ∀ γ ∈ A, Good R₀ d b (mark M F γ)) (hγ : γ ∈ A) :
    sharedCharge π m T₀.B A (linkAt R₀ m M F) γ := by
  let E := A.filter (linkAt R₀ m M F W)
  have hE : E ⊆ Γ := (filter_subset _ _).trans hA
  have hh : supports R₀ m W M F E := hw.link (fun _ he => (mem_filter.mp he).2)
  have hon : ∀ γ ∈ E, W ≤ mark M F γ := fun _ he => (hh _ he).2
  by_cases he : 1 < E.card
  · have hy := y_varies hw.prime hon he hE
    have hW := (ha γ hγ).along hl.1
    have hp : BelowPoint W := ⟨_,_,hl.1⟩
    obtain ⟨h1,h2⟩ := cap.primary deep hw hW.1 hW.2 hp
    by_cases hv : movingAt (liftIdeal W) 4
    · rcases hw.spatial h.rows (h1 hv) h.j T₀.B.flat.pos h.small hy with hx|hx
      · exact .inr (.inr (.inr (h.main.put deep rule hm hw (h2 hx) hA hl ha he)))
      exact .inr (.inl (ticket.get hw.pass hl hw.bound (h1 hv)
        (Costs.filter_all (h.zone.adaptive hm hE hw h.flat (h1 hv) hv hx hon))))
    obtain ⟨hpill,hv'⟩ := h.live hw hl hv hy
    have ht := h.column cap deep hw hW hp hv'
    refine .inr (.inr (.inl (ticket.get hw.pass hl hw.bound ht (Costs.filter_all ?_))))
    exact h.col.count deep rule hm hw hpill ht hE hon (fun _ hγ => ha _ (mem_filter.mp hγ).1) he
  refine .inl (ticket.get hw.pass hl hw.bound (by rw [h.low];exact hw.one)
    (Costs.filter_all ?_))
  exact (show (E.card:ℚ) ≤ 1 by exact_mod_cast le_of_not_gt he).trans
    (one_le_mul_of_one_le_of_one_le h.cheap (mass_minimum h.uni hw.prime hw.bound hw.dim))





end Ladder
end Rect

end
end Koala7054

end RectMetricEnter7054

section RectMetricBook7054

set_option maxHeartbeats 1080000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

structure JointBook (R₀ : Ramp) (M : P1.ModelAt 35387 u del) (T₀ : Tables)
    (m e n d b : ℕ) where
  first : Portfolio R₀ M T₀.B m e n d b
  thin : fourRows R₀ T₀.thin.D
  bound : ℕ
  lim : ScaledCeiling T₀.thin.D M bound T₀.thin.w
  low : 10001*e*e*e*e*T₀.thin.w ≤ 10000*((m+1)*(m+1-d)*(m+1-b)*(m+1-n))
  one : T₀.thin.rate = 1
  price : 1 ≤ tariff T₀.B.surface * T₀.endFee.w
  cap : Bounds
  along : fourRows R₀ cap
  tail : cap.c 4 = UClass4 ∧ cap.b 4 = 1
  block : area cap < (T₀.endFee.w:ℚ)*p7000
  last : ∀ i, rows R₀ T₀.last i

def jointTotal (T₀ : Tables) (v : ℕ) := T₀.B.total + (T₀.thin.total + area T₀.last / v)

def jointReceipt (v : ℕ) (π : Pilot R₀ n) (m : ℕ) (T₀ : Tables) (A : Finset K)
    (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ) (γ : K) :=
  let η := linkAt R₀ m M F
  sharedCharge π m T₀.B A η γ ∨ ticket (walk4 π) {4} T₀.thin A η γ ∨
    stopPaid (mark M F γ) (walk4 π ++ [π.move]) v

lemma JointBook.cost (hv : 0 < v) (h : JointBook R₀ M T₀ m e n d b) (hA : A ⊆ Γ) :
    Costs A (jointReceipt v π m T₀ A M F) (jointTotal T₀ v) :=
  (h.first.total).add (((h.thin.fund π).ticket_cost).add (fun _ hΔ he =>
      (fiveFunds (fun i => (h.last i).move π)).weighted hv rfl (hΔ.trans hA) he))

lemma JointBook.right (h : JointBook R₀ M T₀ m e n d b) (cap : RingCap R₀ e m n d b T₀)
    (hw : Quay π m W) (ha : Good R₀ d b W) (hp : BelowPoint W) :
    T₀.thin.w ≤ times4 π W := by
  obtain ⟨a,i,f,r,s,g,_,hr,hg,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha.1 le_rfl
  have h2 := hr.second.le ha.2 le_rfl
  apply cap.flow.broad cap.positive hr hg hw.here hL hw.dim cap.small
  exact h.low.trans (by gcongr)

lemma JointBook.curve (h : JointBook R₀ M T₀ m e n d b) (cap : RingCap R₀ e m n d b T₀)
    (deep : Deep R₀ e m)
    (hm : RangeOK M) (hA : A ⊆ Γ) (hw : Quay π m W) (hl : W ≤ mark M F γ)
    (good : Good R₀ d b (mark M F γ)) :
    jointReceipt v π m T₀ A M F γ := by
  have he : linkAt R₀ m M F W γ := ⟨hl,fun hd => absurd hd (by rw [hw.dim];decide)⟩
  have hW := good.along hl
  have hp : BelowPoint W := ⟨_,_,hl⟩
  by_cases ha : Many R₀ m M F A W ∧ (∃ x y, Axes (liftIdeal W) x y)
  · have H := cap.secondary deep hw hW.1 hW.2 hp ha.2
    obtain ⟨E,_,_,hc,ho⟩ := ha.1.some hA
    have hg := hw.proper h.along h.tail h.block H hc ho
    exact .inl (.inr (.inr (.inr (jointBill.curve hw he H h.price hA h.first.main.pay hg))))
  have H := h.right cap hw hW hp
  refine .inr (.inl (ticket.get hw.pass he hw.limit H ?_))
  intro E hE ho
  rw [h.one,one_mul]
  have ht := (le_div_iff₀' (Nat.cast_pos.mpr T₀.thin.pos : (0:ℚ) < T₀.thin.w)).mpr (hw.scaled h.thin H)
  refine h.lim.pass hm hw.prime hw.limit hw.dim ht (hE.trans hA) (fun _ hu => (ho _ hu).1) ?_
  exact fun hc hx => ha ⟨hc.trans_le (card_le_card (fun γ hγ =>
    mem_filter.mpr ⟨hE hγ,ho γ hγ⟩)),hx⟩


end Ladder
end Rect

end
end Koala7054

end RectMetricBook7054

section RectMetricTotal7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

theorem RingCap.joint (h : RingCap R₀ e m n d b T₀) (hh : Deep R₀ e m)
    (book : JointBook R₀ M T₀ m e n d b)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hA : A ⊆ Γ)
    (hf : ∀ γ ∈ A, baseOf (R₀.floor m) (mark M F γ))
    (ha : ∀ γ ∈ A, Good R₀ d b (mark M F γ)) :
    (A.card:ℚ) ≤ jointTotal T₀ h.v := by
  obtain ⟨π⟩ := R₀.pilot n
  apply book.cost h.vp (π:=π) (F:=F) hA A (Subset.refl _)
  intro γ hγ
  have hr := h.at_mark (π:=π) hh hA (ha γ hγ).1 (ha γ hγ).2 (hf γ hγ)
  rcases hr.safe.cases with ⟨W,hw,hq,hl⟩|⟨W,hw,hl⟩|⟨h₂,h₁⟩
  · exact .inl (book.first.enter h hh rule hm hA hw ⟨hl,fun _ => hq⟩ ha hγ)
  · exact book.curve h hh hm hA hw hl (ha γ hγ)
  exact .inr (.inr (h.final_fee hh hr.safe (ha γ hγ).1 (ha γ hγ).2 h₂ h₁))


end Ladder
end Rect

end
end Koala7054

end RectMetricTotal7054
