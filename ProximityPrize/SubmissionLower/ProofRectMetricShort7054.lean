import ProximityPrize.SubmissionLower.ProofSlimWideChoice7054
import ProximityPrize.SubmissionLower.ProofRectScreenFork7054

set_option autoImplicit false
set_option Elab.async false

section RectMetricShort7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

lemma FiniteAt.maximal (h : FiniteAt C) : (C.map toPoly3Z).IsMaximal := by
  have : Module.Finite RatZ (Poly3Z ⧸ (C.map toPoly3Z)) := h.finite
  have := IsArtinianRing.of_finite RatZ (Poly3Z ⧸ (C.map toPoly3Z))
  have := h.prime
  exact Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain (Poly3Z ⧸ C.map toPoly3Z))

structure Compress (R₀ : Ramp) (j r : ℕ) (x : Cap4) where
  src : Cap4
  deg : ℕ
  step : ℕ
  ch : Chamber4 src
  unit : leCap4 unitCap4 src
  reach : reachesCap R₀ (scaleCap4 deg src)
  grow : Grow deg (r+1) j step
  fit : leCap4 (scaleCap4 step src) x
  small : r < p7000

def clearOn (R₀ : Ramp) (i : ℕ) (C : Ideal Poly4) :=
  ∀ Q : Ideal Poly4, Q.IsPrime → Q ≤ C → baseOf (R₀.floor i) (locus parameter Q) → C ≤ Q

theorem Compress.use (h : Compress R₀ j r x) (hh : Deep R₀ e m) (hne : n ≤ m)
    (hb : baseOf (R₀.floor n) W) (hr : i+e*r ≤ n) (hx : W ≤ locus parameter C)
    (hc : Several C) (hn : j < p7000) (hd : curveDeg4 C UClass4 ≤ (j:ℚ))
    (hs : clearOn R₀ i C) : Cover x (C.map toPoly3Z) := by
  have hf := rank_at hc.hp hc.dim hc.dz (hd.trans_lt (Nat.cast_lt.mpr hn))
  have := hf.finite
  refine Wide.cover h.ch h.unit h.grow (Nat.succ_pos _) hf.maximal
    (Nat.cast_le.mp (hf.price.trans hd)) h.fit ?_
  intro I hp hlt
  by_contra! he
  have hQ : I.comap toPoly3Z ≤ C :=
    fun f hf => (mem_map_toPoly3Z_iff hc.hp hc.dz f).mp (hlt.le hf)
  refine hlt.not_ge (Ideal.map_le_iff_le_comap.mpr (hs _ (hp.comap _) hQ ?_))
  intro f hi
  change toPoly3Z (specFrob f) ∈ I
  by_contra ha
  obtain ⟨a,b,hf'⟩ := h.reach i f hi
  exact he _ ha (hh.jetpow hne hb hi hr hx hf.maximal hf.small h.small)
    (room_iff.mpr (toPoly3Z_support_subset (Koala7000.FloorBeforeFrob.specFrob_hasCap4 hf'.deg hf'.cap)))


end Ladder
end Rect

end
end Koala7054

end RectMetricShort7054

section RectMetricWall7054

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

open MvPolynomial
lemma graph_v (hp : W.IsPrime) (hg : graph parameter ∈ W) : movingAt (liftIdeal W) 4 := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  have hx := (mem_pack (I:=W)).mpr hg
  rw [graph,map_sub,pack_X,pack_C,parameter,map_pow,rename_X] at hx
  refine ⟨MvPolynomial.X 4 - (MvPolynomial.X 3)^p7000,hx,?_⟩
  rw [map_sub,pderiv_X_self,pderiv_pow,pderiv_X_of_ne (by decide : (3:Fin 5) ≠ 4)]
  simp only [mul_zero,sub_zero]
  exact fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)

structure Wall (R₀ : Ramp) (m e d b i : ℕ) where
  bar : Bounds
  index : ℕ
  mu : ℕ
  early : d ≤ i
  late : b ≤ i
  step : i ≤ m
  cap : i < 4000
  high : 0 < e
  dual : Strong R₀ e m
  rows : threeRows R₀ bar
  pair : PairCap bar index
  low : 10001*e*e*mu ≤ 10000*((i+1)*(i+1-d)*(i+1-b))
  short : area bar < (mu:ℚ) * (p7000 * (2*index:ℚ))

def Good (R₀ : Ramp) (d b : ℕ) (P : Ideal Poly5) :=
  OpenAt R₀ 4 d P ∧ OpenAt R₀ 3 b P

lemma Good.along {P : Ideal Poly5} (h : Good R₀ d b P) (hl : W ≤ P) :
    Good R₀ d b W := ⟨h.1.along hl,h.2.along hl⟩

lemma Wall.exclude (h : Wall R₀ m e d b i) (hh : Deep R₀ e m)
    (hp : W.IsPrime) (hd : d5 W = 2) (ht : baseOf (R₀.floor i) W)
    (ha : Good R₀ d b W) (hc : 1 < Δ.card)
    (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) : graph parameter ∉ W := by
  intro hg
  obtain ⟨π⟩ := R₀.pilot i
  have h3 := ha.2.raise h.late le_rfl
  have hw : Port π i W := ⟨hp,hd,ht,ha.1.raise h.early le_rfl,h3,fun _ hj =>
    hj.1.arrive π (base_weaken ht (hj.le h3 le_rfl))⟩
  obtain ⟨γ,hγ⟩ := card_pos.mp (show 0 < Δ.card by omega)
  obtain ⟨u,k,f,r,s,_,_,hr,hL⟩ := hw.choose ⟨_,_,hon γ hγ⟩
  have hu := hr.first.le ha.1 le_rfl
  have hk := hr.second.le ha.2 le_rfl
  have hx : h.mu ≤ times3 π W :=
    hh.flat h.dual h.high hr h.step ht hL (graph_v hp hg) hd h.cap (h.low.trans (by gcongr))
  have hs := (hw.scaled h.rows hx).trans_lt h.short
  have hz := lt_of_mul_lt_mul_left hs (Nat.cast_nonneg _)
  exact hc.not_ge (long_gate hp hw.bound hd h.pair hz hon hg)


end Ladder
end Rect

end
end Koala7054

end RectMetricWall7054

section RectMetricClear7054

set_option maxHeartbeats 1140000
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

lemma Wall.clear (h : Wall R₀ m e d b i) (hh : Deep R₀ e m)
    (hp : C.IsPrime) (hd : d4 C = 1) (ha : Good R₀ d b (locus parameter C))
    (hc : 1 < Δ.card) (hon : ∀ γ ∈ Δ, locus parameter C ≤ mark M F γ) : clearOn R₀ i C := by
  intro Q hq hl hb
  have hQ := locus_prime hq parameter
  have hg : locus parameter Q ≤ locus parameter C := Ideal.comap_mono hl
  by_contra hn
  have hne : ¬ locus parameter C ≤ locus parameter Q := by
    intro he
    apply hn
    simpa only [locus_comap] using Ideal.comap_mono (f:=Polynomial.C) he
  have h1 := strict_dim hQ (locus_prime hp parameter) (lt_of_le_not_ge hg hne)
  rw [locus_dim,hd] at h1
  have h2 : d5 (locus parameter Q) = 2 := by
    refine le_antisymm (le_of_not_gt (fun h₃ => ?_)) h1
    exact (ha.2.raise h.late le_rfl) _ hQ hg h₃ hb
  exact h.exclude hh hQ h2 hb (ha.along hg) hc
    (fun γ hγ => hg.trans (hon γ hγ)) (graph_mem _ _)

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger}

structure Metric (R₀ : Ramp) (M : P1.ModelAt 35387 u del) (R : Ledger)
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
  pay : Size (graph parameter) (R.D.c 3) (R.D.b 3)
  cut : Size (graph parameter) (limit.c 3) (limit.b 3)

lemma Metric.count (h : Metric R₀ M R m e n d b) (hh : Deep R₀ e m)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hp : Port π m W) (ht : R.w ≤ times3 π W)
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (ha : ∀ γ ∈ Δ, Good R₀ d b (mark M F γ)) (hc : 1 < Δ.card) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {3,4} := by
  obtain ⟨γ,hγ⟩ := card_pos.mp (show 0 < Δ.card by omega)
  have hg := h.wall.exclude hh hp.prime hp.dim (base_weaken hp.here (by have := h.gap;omega))
    ((ha _ hγ).along (hon _ hγ)) hc hon
  refine surface_price h.rate hp.prime hp.bound hg hp.dim h.pay rule hm ?_ hs (Subset.refl Δ) hon
  intro V hv hx E he hn hq
  obtain ⟨ee,dv,hWV⟩ := on_parameter hv hp.prime hp.dim hg
  have h₁ := h.ceil.fiber hp ht hg h.cut hv
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < E.card by omega)
  have hs' := h.wall.clear hh hx.hp dv
    ((ha z (he hz)).along (ee.ge.trans (hq z hz))) hn
    (fun y hy => ee.ge.trans (hq y hy))
  exact hx.fit h.val h.ceil.small h₁ (h.comp.use hh h.hi hp.here h.gap (hWV.trans ee.le)
    hx h.ceil.small h₁ hs') h.fit


end Ladder
end Rect

end
end Koala7054

end RectMetricClear7054

section RectMetricExchange7054

set_option maxHeartbeats 700000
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

structure Exchange (G D : Bounds) (κ κ' : ℚ) where
  num : ℕ
  den : ℕ
  cover : leClass4 unitClass4 (D.c 0)
  scale : leClass4 (scaleClass4 num (G.c 4)) (scaleClass4 den (D.c 4))
  positive : 0 < den
  nonneg : 0 ≤ κ'
  ratio : den*κ ≤ num*κ'

lemma Exchange.price (h : Exchange G D κ κ') (hc : DimLE4 C 1) :
    κ * curveDeg4 C (G.c 4) ≤ κ' * curveDeg4 C (D.c 4) := by
  have hx := curveDeg4_mono hc (chamber4_scale (G.valid _) _) (chamber4_scale (D.valid _) _) h.scale
  rw [curveDeg4_scale hc (G.valid _),curveDeg4_scale hc (D.valid _)] at hx
  have hn : 0 ≤ curveDeg4 C (G.c 4) := by
    rw [←curveDeg4_zero hc]
    exact curveDeg4_mono hc chamber4_zero (G.valid _) (by simp [leClass4,leCap4,zeroClass4,zeroCap4])
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr h.positive : (0:ℚ) < h.den)
  calc
    _ = ((h.den:ℚ)*κ) * curveDeg4 C (G.c 4) := (mul_assoc _ _ _).symm
    _ ≤ ((h.num:ℚ)*κ') * curveDeg4 C (G.c 4) := mul_le_mul_of_nonneg_right h.ratio hn
    _ = κ' * ((h.num:ℚ) * curveDeg4 C (G.c 4)) := by ring
    _ ≤ κ' * ((h.den:ℚ) * curveDeg4 C (D.c 4)) := mul_le_mul_of_nonneg_left hx h.nonneg
    _ = _ := by ring

lemma Exchange.bill (h : Exchange G D κ κ') (ho : RateOK G κ) (hp : W.IsPrime) (hw : Bound W 2)
    (ha : graph parameter ∉ W) (hd : d5 W = 2)
    (hg : Size (graph parameter) (D.c 3) (D.b 3)) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hh : ready G M F A κ W) (hs : Δ ⊆ Γ) (hA : Δ ⊆ A)
    (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ κ' * mass D.shape W {3,4} := by
  let P := trait W (graph parameter)
  let Q := fun V γ => V ≤ mark M F γ
  have hall (γ) (hγ : γ ∈ Δ) : ∃ V, P V ∧ Q V γ := by
    have := point_prime parameter (jetPoint M F γ)
    exact Ideal.exists_minimalPrimes_le (show W ⊔ Ideal.span {graph parameter} ≤ mark M F γ from
      sup_le (hon γ hγ) ((Ideal.span_singleton_le_iff_mem _).mpr (graph_mem _ _)))
  have h0 := h.nonneg
  rw [←one_mul (Δ.card : ℚ)]
  apply fiber_charge Δ P Q 1 (fun V => κ' * mass D.shape V {4}) _ hall
  · intro V hv E he hq
    change trait W (graph parameter) V at hv
    obtain ⟨ee,dv,_⟩ := on_parameter hv hp hd ha
    have bv := after_prime hp (d:=1) hw ha hv.le
    have pp : (ordinary V).IsPrime := hv.isPrime.comap _
    have hx := mass_curve D h.cover parameter (small_curve pp dv).1
      (show Bound (locus parameter (ordinary V)) 1 by rwa [←ee])
    rw [←ee] at hx
    rw [one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx h0)
    refine le_trans ?_ (h.price (small_curve pp dv).1)
    exact ho.use rule hm pp dv (he.trans hs) (fun γ hγ => at_ordinary (hq γ hγ))
      (fun hc hE => hh V hv hc E (he.trans hA) hE hq)
  · intro T ht
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ h0
    have hv := divisor D.shape W {4} 3 hp (by decide) hw _ (D.fits _ hg) ha T id
      (fun _ => 1) (Set.injOn_id _) (fun V hV => ⟨ht V hV,by simpa using one_le_localLength (ht V hV)⟩)
    simpa using hv



end Ladder
end Rect

end
end Koala7054

end RectMetricExchange7054

section RectMetricJoint7054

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
variable {S : Ledger}

lemma Metric.convert (h : Metric R₀ M R m e n d b) (hcvt : Exchange R.D S.D R.rate S.rate)
    (hg' : Size (graph parameter) (S.D.c 3) (S.D.b 3)) (hh : Deep R₀ e m)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hp : Port π m W) (ht : R.w ≤ times3 π W)
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (ha : ∀ γ ∈ Δ, Good R₀ d b (mark M F γ)) (hc : 1 < Δ.card) :
    (Δ.card:ℚ) ≤ S.rate * mass S.D.shape W {3,4} := by
  obtain ⟨γ,hγ⟩ := card_pos.mp (show 0 < Δ.card by omega)
  have hg := h.wall.exclude hh hp.prime hp.dim (base_weaken hp.here (by have := h.gap;omega))
    ((ha _ hγ).along (hon _ hγ)) hc hon
  refine hcvt.bill h.rate hp.prime hp.bound hg hp.dim hg' rule hm ?_ hs (Subset.refl Δ) hon
  intro V hv hx E he hn hq
  obtain ⟨ee,dv,hWV⟩ := on_parameter hv hp.prime hp.dim hg
  have h₁ := h.ceil.fiber hp ht hg h.cut hv
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < E.card by omega)
  have hs' := h.wall.clear hh hx.hp dv
    ((ha z (he hz)).along (ee.ge.trans (hq z hz))) hn
    (fun y hy => ee.ge.trans (hq y hy))
  exact hx.fit h.val h.ceil.small h₁ (h.comp.use hh h.hi hp.here h.gap (hWV.trans ee.le)
    hx h.ceil.small h₁ hs') h.fit



structure SharedMetric (R₀ : Ramp) (M : P1.ModelAt 35387 u del) (S : Ledger)
    (m e n d b : ℕ) where
  orig : Ledger
  cost : Metric R₀ M orig m e n d b
  same : orig.w = S.w
  rows : threeRows R₀ S.D
  fourth : Ladder.rows R₀ S.D 4
  factor : Exchange orig.D S.D orig.rate S.rate
  pay : Size (graph parameter) (S.D.c 3) (S.D.b 3)

lemma SharedMetric.put (h : SharedMetric R₀ M R m e n d b)
    (hh : Deep R₀ e m) (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hp : Port π m W) (ht : R.w ≤ times3 π W) (hs : A ⊆ Γ)
    (hl : linkAt R₀ m M F W γ) (ha : ∀ γ ∈ A, Good R₀ d b (mark M F γ))
    (hc : Many R₀ m M F A W) : jointBill π m R A (linkAt R₀ m M F) γ := by
  apply jointBill.surface hp hl ht
  apply Costs.filter_all
  refine h.cost.convert (F:=F) h.factor h.pay hh rule hm hp (by rw [h.same];exact ht)
    ((filter_subset _ _).trans hs) ?_ ?_ hc
  · exact fun _ hγ => (mem_filter.mp hγ).2.1
  · exact fun _ hγ => ha _ (mem_filter.mp hγ).1


end Ladder
end Rect

end
end Koala7054

end RectMetricJoint7054

section RectTowerTurn7054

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
namespace Four
lemma others (hp : W.IsPrime) (hw : (affineHilbertPolynomial W).natDegree ≤ 2)
    (u : Fin 5) :
    ∃ t : Fin 5, (∃ q ∈ W, basic u q = 0 ∧ basic t q ∉ W) ∧
      ∃ D, allowed D ∧ ∃ q ∈ W, basic u q = 0 ∧ basic t q = 0 ∧ D q ∉ W := by
  let p : Fin 4 → Fin 5 := u.succAbove
  have hpi : Function.Injective p := Fin.succAbove_right_injective
  have hu : ∀ i, u ≠ p i := fun i => (Fin.succAbove_ne u i).symm
  let z₀ : Fin 4 → Jets5 := fun i => MvPolynomial.X (p i)
  obtain ⟨r,hr,b,hi⟩ := free hp hw z₀
  let t := p b
  have ht : ∀ j, basic t (z₀ j) = if b = j then 1 else 0 := by
    intro j; simp [z₀,t,basic_X,hpi.eq_iff]
  have he₀ : basic u (aeval z₀ r) = 0 := by
    apply Four.constant (.inr ⟨_,rfl⟩)
    intro j
    simp [z₀,basic_X,hu]
  refine ⟨t,⟨_,hr,he₀,?_⟩,?_⟩
  · rw [deriv (.inr ⟨_,rfl⟩) b ht]
    exact hi
  let a : Fin 3 → Fin 5 := fun i => p (b.succAbove i)
  have hin : Function.Injective a := hpi.comp Fin.succAbove_right_injective
  have ht' (i) : t ≠ a i := fun h => Fin.succAbove_ne b i (hpi h.symm)
  let z : Fin 4 → Jets5 := Fin.cons time fun i => MvPolynomial.X (a i)
  let D : Fin 4 → Op := Fin.cons changeX fun i => basic (a i)
  obtain ⟨r,hr,i,hi⟩ := free hp hw z
  have ho : allowed (D i) := by
    induction i using Fin.cases with
    | zero => exact .inl rfl
    | succ k => simpa [D] using (show allowed (basic (a k)) from .inr ⟨_,rfl⟩)
  have he (k : Fin 5) (h₀ : ∀ j, k ≠ a j) : pderiv k (aeval z r) = 0 := by
    apply Four.constant (D:=basic k) (.inr ⟨_,rfl⟩)
    intro j
    induction j using Fin.cases <;> simp [z,basic_X,basic_time,h₀]
  have hD : ∀ j, D i (z j) = if i = j then 1 else 0 := by
    intro j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [D,z,basic_X,basic_time,time_time,hin.eq_iff,changeX_apply (MvPolynomial.X _),pderivX_X]
    exact Ne.symm (Fin.succ_ne_zero _)
  refine ⟨D i,ho,_,hr,he u (fun j => hu _),he t ht',?_⟩
  rw [deriv ho _ hD]
  exact hi

end Four

end Tower
end Rect

end
end Koala7054

end RectTowerTurn7054

section RectTowerColumn7054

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
local instance denseRingTowerColumn : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Absolute Tower

def labelStart (hp : (liftIdeal W).IsPrime) := Tower.push (start hp) (basic 3) 1

lemma Deep.labelStart (hh : Deep R₀ e m) (hp : (liftIdeal W).IsPrime) (hn : n ≤ m)
    (hw : baseOf (R₀.floor n) W) : At (W:=W) (labelStart hp) R₀ n := by
  intro l k f hf hl
  apply push_iff.mpr
  intro j
  by_cases he : l-1*j = 0
  · rw [he,(start hp).zero];exact Submodule.mem_top
  simp only [start,ite_eq_right he]
  exact hh.order hn hw hf j 0 (by omega)


lemma Deep.column (h : Deep R₀ e m) (hy : Strong R₀ e m) (he : 0 < e)
    (h₀ : RecordAt R₀ W a b f r s) (hn : n ≤ m)
    (hb : baseOf (R₀.floor n) W) (hL : Warrants W [f,r,s] l)
    (hv : movingAt (liftIdeal W) 3) (hw : d5 W = 2) (hmax : n < 4000)
    (hpay : 10001*e*e*j ≤ 10000*((n+1)*(n+1-a)*(n+1-b))) : j ≤ l := by
  by_cases hj : 0 < j
  swap
  · omega
  have hp := hL.path.stop
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨z,hz,hD⟩ := hv
  obtain ⟨u,⟨v,hv,he₁,h₂⟩,D,hD',q,hq,hqv,hqu,hqD⟩ := Tower.Four.others hP hw.le 3
  have h₁ : Paid hP (Ladder.labelStart hP) 1 1 :=
    (Tower.ready hP).lift (by decide : 0 < 1) (unlimited hP hz) (show basic 3 z ∉ liftIdeal W from hD)
  have hv' := h₁.lift he (preserve (unlimited hP hv) he₁ 1) h₂
  have hq' := hv'.lift he (preserve (preserve (unlimited hP hq) hqv 1) hqu e) hqD
  rw [show (1+1+1)*e*((1+1)*e*1)=6*e*e by ring] at hq'
  have ht : At (W:=W) (push (push (Ladder.labelStart hP) (basic u) e) D e) R₀ n :=
    At.push (W:=W) (D:=D) (At.push (h.labelStart hP hn hb) hy hn (D:=basic u) (.inr ⟨_,rfl⟩)) hy hn hD'
  have hpos : 0 < 10000*((n+1)*(n+1-a)*(n+1-b)) :=
    (show 0 < 10001*e*e*j by positivity).trans_le hpay
  have ha : 0 < n+1-a := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hbb : 0 < n+1-b := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  apply hL.length hp
  rw [of_three,trio_span,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  exact hq'.fee3 he (ht h₀.head (by omega)) (Nat.succ_pos n)
    (ht h₀.mid (by omega)) ha (ht h₀.tail (by omega)) hbb (by omega) hpay hj




end Ladder
end Rect

end
end Koala7054

end RectTowerColumn7054

section RectMetricLines7054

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

open Screen MvPolynomial Absolute
variable {J I : Ideal Jets5} {t : Fin 5}

set_option maxSynthPendingDepth 22
set_option synthInstance.maxSize 215
lemma line_mono (hl : J ≤ I) (t : Fin 5) : extend J t ≤ extend I t := by
  let φ := Ideal.Quotient.factor hl
  intro f hf
  have he : Polynomial.map φ (linemap J t f) = linemap I t f := by
    clear hf
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [linemap,linemap,aeval_C,aeval_C]
      change Polynomial.map φ (Polynomial.C (algebraMap BaseField (Jets5 ⧸ J) a)) =
        Polynomial.C (algebraMap BaseField (Jets5 ⧸ I) a)
      rw [Polynomial.map_C]
      rfl
    | add f g hf hg => rw [map_add,map_add,Polynomial.map_add,hf,hg]
    | mul_X f i h =>
      rw [map_mul,map_mul,Polynomial.map_mul,h]
      congr 1
      rw [linemap,linemap,aeval_X,aeval_X,coord,coord,Polynomial.map_add,Polynomial.map_C]
      split
      · rw [Polynomial.map_X];rfl
      · rw [Polynomial.map_zero];rfl
  rw [RingHom.mem_ker.mp hf,Polynomial.map_zero] at he
  exact RingHom.mem_ker.mpr he.symm

lemma line_dim (hp : J.IsPrime) (hi : I.IsPrime) (hl : J < I) :
    dim I < dim J := by
  obtain ⟨f,hfd,hf⟩ := Set.not_subset.mp hl.not_ge
  have hh : J ⊔ Ideal.span {f} ≤ I := sup_le hl.le ((Ideal.span_singleton_le_iff_mem I).mpr hfd)
  obtain ⟨P,hP,hpi⟩ := Ideal.exists_minimalPrimes_le hh
  exact (natDegree_affineHilbertPolynomial_le_of_le hpi).trans_lt (Nat.lt_of_succ_le
    (principalCut_natDegree_affineHilbertPolynomial_add_one hf hP).le)

lemma line_eq {l : List Poly5} (hp : (Ideal.ofList l).IsMinimalPrime W)
    (hd : ∀ f ∈ l, (pack BaseField f).totalDegree < p7000)
    (ht : ¬movingAt (liftIdeal W) t) : extend (liftIdeal W) t = liftIdeal W := by
  have := hp.isPrime
  set J := liftIdeal W
  have hJ : J.IsPrime := Ideal.map_isPrime_of_equiv _
  have hs : Ideal.ofList l ≤ (extend J t).comap (pack BaseField) := by
    rw [Ideal.ofList,Ideal.span_le]
    intro f hf
    change f ∈ l at hf
    have ha : f ∈ W := hp.le (by rw [Ideal.ofList]; exact Ideal.subset_span hf)
    have h₀ : ∀ i, (pderiv t)^[i] (pack BaseField f) ∈ J := by
      intro i
      induction i with
      | zero => exact mem_pack.mpr ha
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact by_contra fun hn => ht ⟨_,ih,hn⟩
    exact (show allThrough J t ((pack BaseField f).degreeOf t) _ from fun i _ => h₀ i).project
      hJ (hd _ hf) le_rfl
  have hle := hp.2 ⟨(extended hJ t).comap _,hs⟩
    (show (extend J t).comap (pack BaseField) ≤ W from fun _ h => mem_pack.mp (under J t h))
  exact le_antisymm (under J t) (Ideal.map_le_iff_le_comap.mpr hle)


end Ladder
end Rect

end
end Koala7054

end RectMetricLines7054

section RectMetricAwake7054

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

open Screen MvPolynomial Absolute
variable {J I : Ideal Jets5} {t : Fin 5}

lemma pin_motion (h : pin M F γ t ∈ J) (hp : J.IsPrime) : movingAt J t := by
  refine ⟨_,h,?_⟩
  change basic t _ ∉ _
  rw [pin_move,ite_eq_left rfl]
  exact Ideal.IsPrime.one_notMem hp

lemma pin_stays {i : Fin 5} (h : pin M F γ i ∈ J) (hp : J.IsPrime) (ht : t ≠ i) :
    pin M F γ i ∈ extend J t := by
  apply descend hp h
  · apply lt_of_le_of_lt (totalDegree_sub _ _)
    simp [totalDegree_X,p7000]
  · change basic t _ ∈ _
    rw [pin_move,ite_eq_right ht]
    exact Ideal.zero_mem _

lemma pin_out (hy : Transcendental BaseField (gen J 0)) : pin M F γ 0 ∉ J := by
  intro he
  have eq : gen J 0 = algebraMap BaseField _ (lifted parameter (jetPoint M F γ) 0) := by
    apply sub_eq_zero.mp
    have hh := Ideal.Quotient.eq_zero_iff_mem.mpr he
    rw [pin,map_sub,← MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap] at hh
    exact hh
  apply hy
  rw [eq]
  exact ⟨Polynomial.X - Polynomial.C (lifted parameter (jetPoint M F γ) 0),Polynomial.X_sub_C_ne_zero _,by simp⟩

lemma line_live {l : List Poly5} (hp : (Ideal.ofList l).IsMinimalPrime W)
    (hd : ∀ f ∈ l, (pack BaseField f).totalDegree < p7000)
    (ht : d5 W = 2) (hy : Transcendental BaseField (gen (liftIdeal W) 0))
    (hl : W ≤ mark M F γ) : awake (liftIdeal W) := by
  by_contra hn
  rw [awake,not_or] at hn
  set P := liftIdeal (mark M F γ)
  have h₀ := point_prime parameter (jetPoint M F γ)
  have hP : P.IsPrime := Ideal.map_isPrime_of_equiv _
  have hw := hp.isPrime
  have hw' : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  have hp1 := extended hP 4
  have hp2 := extended hp1 3
  have h1 := line_dim hp1 hP (Screen.below (pin_motion (pin_mem M F γ 4) hP))
  have h2 := line_dim hp2 hp1 (Screen.below (pin_motion (pin_stays (pin_mem M F γ 3) hP (by decide)) hp1))
  have he : liftIdeal W ≤ extend (extend P 4) 3 := by
    have hc : liftIdeal W ≤ P := Ideal.map_mono hl
    have hz := line_mono (line_mono hc 4) 3
    rwa [line_eq hp hd hn.2,line_eq hp hd hn.1] at hz
  have h3 := line_dim hw' hp2 (lt_of_le_not_ge he (fun h => pin_out hy
    (h (pin_stays (pin_stays (pin_mem M F γ 0) hP (by decide)) hp1 (by decide)))))
  change dim (liftIdeal W) = 2 at ht
  omega


end Ladder
end Rect

end
end Koala7054

end RectMetricAwake7054
