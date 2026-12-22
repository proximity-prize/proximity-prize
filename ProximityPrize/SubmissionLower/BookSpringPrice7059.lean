import ProximityPrize.SubmissionLower.BookFullClearLine7054
import ProximityPrize.SubmissionLower.BookSpringGrid7059
import ProximityPrize.SubmissionLower.BookSlimWideChoice7054

set_option autoImplicit false
set_option Elab.async false

section SpringPrice7059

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
local instance springPrice : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value

lemma Kcost_mono (hlam : lamMode1 178846 k c ≤ lamMode1 178846 k L)
    (hguard : 1000 * lamMode1 178846 k L < 129 * p7000) :
    Kcost1 178846 k c ≤ Kcost1 178846 k L := by
  unfold Kcost1
  dsimp only
  set D : ℕ := 129 * p7000
  set n1 : ℕ := D - 1000 * lamMode1 178846 k c
  set n2 : ℕ := D - 1000 * lamMode1 178846 k L
  have hn_le : n2 ≤ n1 := Nat.sub_le_sub_left (Nat.mul_le_mul_left 1000 hlam) D
  have hn2_pos : 0 < n2 := Nat.sub_pos_of_lt hguard
  have hn1_pos : 0 < n1 := lt_of_lt_of_le hn2_pos hn_le
  apply max_le_max_left
  have h1sq : 0 < n1 * n1 := Nat.mul_pos hn1_pos hn1_pos
  have h2sq : 0 < n2 * n2 := Nat.mul_pos hn2_pos hn2_pos
  have hcross : (40000 * D * (D + n1)) * (n2 * n2) ≤ (40000 * D * (D + n2)) * (n1 * n1) := by
    have h1 : n2 * n2 ≤ n1 * n1 := Nat.mul_le_mul hn_le hn_le
    have h2 : n2 * (n1 * n2) ≤ n1 * (n1 * n2) := Nat.mul_le_mul_right _ hn_le
    have h3 : (D + n1) * (n2 * n2) ≤ (D + n2) * (n1 * n1) := by nlinarith
    calc (40000 * D * (D + n1)) * (n2 * n2) = (40000 * D) * ((D + n1) * (n2 * n2)) := by ring
      _ ≤ (40000 * D) * ((D + n2) * (n1 * n1)) := Nat.mul_le_mul_left _ h3
      _ = (40000 * D * (D + n2)) * (n1 * n1) := by ring
  set M2 := 40000 * D * (D + n2)
  set m2 := n2 * n2
  have hm2_pos : 0 < m2 := h2sq
  set q2 := (M2 + m2 - 1) / m2
  have hq2_ge : M2 ≤ q2 * m2 := by
    have h1 := Nat.div_add_mod (M2 + m2 - 1) m2
    have h2 := Nat.mod_lt (M2 + m2 - 1) hm2_pos
    rw [mul_comm] at h1
    change q2 * m2 + (M2 + m2 - 1) % m2 = M2 + m2 - 1 at h1
    omega
  have hmul1 : (40000 * D * (D + n1)) * m2 ≤ q2 * (n1 * n1) * m2 := by
    have h4 : M2 * (n1 * n1) ≤ q2 * m2 * (n1 * n1) := Nat.mul_le_mul_right _ hq2_ge
    calc (40000 * D * (D + n1)) * m2 ≤ M2 * (n1 * n1) := hcross
      _ ≤ q2 * m2 * (n1 * n1) := h4
      _ = q2 * (n1 * n1) * m2 := by ring
  have hmul2 : 40000 * D * (D + n1) ≤ q2 * (n1 * n1) := Nat.le_of_mul_le_mul_right hmul1 h2sq
  rw [Nat.div_le_iff_le_mul_add_pred h1sq]
  have hsub : 40000 * D * (D + n1) + n1 * n1 - 1 = 40000 * D * (D + n1) + (n1 * n1 - 1) := by omega
  rw [hsub, mul_comm (n1 * n1) q2]; exact Nat.add_le_add_right hmul2 (n1 * n1 - 1)
lemma line_fee (hlo : 1 ≤ n) (hhi : n < p7000)
    (hguard : 1000 * lamMode1 178846 (131071+M.overhead.toNat) (plain n) < 129 * p7000)
    (hp : C.IsPrime) (hd : DimLE4 C 1)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) p ∉ C)
    (hy : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) p ∉ C)
    {g : Poly3Z} (hg : g ∈ room (Slim.box n 0)) (hn : g ≠ 0) (hj : g ∈ C.map toPoly3Z) :
    PricedCurve M (plain n) C := by
  refine ⟨hp,plain_ch _,?_⟩
  intro _ hm Γ F Δ hs hon
  obtain ⟨p,hp',hj',h1,h2,hf,hq⟩ := projection_aux hp hd hz hg hn hj
  have hv := bound_line M F hm.lo hm.hi hp' h1 h2 hlo hf
    hhi hguard hs hp hj' hz hy (fun γ hγ => by
      simpa only [MvPolynomial.aeval_eq_eval] using hon _ hγ p hj')
  have he : deg4Cap C (plain n) = (n:ℚ) * curveDeg4 C Y0Class4 := by
    rw [deg4Cap_eq_curveDeg4 hd (plain_ch _)]
    simpa [scaleClass4,Y0Class4,scaleCap4,plain] using curveDeg4_scale hd chamber4_Y0 n
  unfold Koala7054.Rect.cost
  rw [he]
  have hx := hv.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)) (by positivity))
  push_cast at hx
  linarith only [hx]


open Koala7014.IsolatedJet22J (n7014)
lemma plain_lam (hc : Chamber4 L) (hl : n ≤ L.1) :
    lamMode1 178846 k (plain n) ≤ lamMode1 178846 k L := by
  simp only [lamMode1,plain,Nat.sub_zero,mul_zero,add_zero]
  have h1 : n7014+k-2*178846 ≤ k := by unfold n7014;omega
  have h2 : L.2.1 ≤ L.1 := hc.2.1
  have h3 := Nat.mul_le_mul_left (n7014+k-2*178846) hl
  have h4 := Nat.mul_le_mul_right L.2.1 h1
  have h5 := congrArg (fun u => (n7014+k-2*178846)*u) (Nat.sub_add_cancel h2)
  dsimp at h5
  rw [mul_add] at h5
  rw [←h5] at h3
  exact h3.trans (Nat.add_le_add_left h4 _)

lemma Several.short (h : Several C) (hv : Valid D M κ L)
    (hlo : 1 ≤ n) (hhi : n < p7000) (hl : n ≤ L.1)
    {g : Poly3Z} (hg : g ∈ room (Slim.box n 0)) (hn : g ≠ 0)
    (hj : g ∈ C.map toPoly3Z) : PricedCurve M L C := by
  have hc := hv.ch
  have hm' := plain_lam (k:=131071+M.overhead.toNat) hc hl
  have hguard := (Nat.mul_le_mul_left 1000 hm').trans_lt hv.eps
  refine ⟨h.hp,hc,?_⟩
  intro rule hm Γ F Δ hs hon
  have h0 := (line_fee hlo hhi hguard h.hp h.dim h.dz h.dy hg hn hj).bound rule hm F hs hon
  refine h0.trans (mul_le_mul ?_ ?_ ?_ (cost_nn M L))
  · unfold Koala7054.Rect.cost
    have hk := Kcost_mono hm' hv.eps
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)
  · rw [deg4Cap_eq_curveDeg4 h.dim (plain_ch _),deg4Cap_eq_curveDeg4 h.dim hc]
    exact curveDeg4_mono h.dim (plain_ch _) hc
      ⟨⟨hl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,le_rfl⟩
  · rw [deg4Cap_eq_curveDeg4 h.dim (plain_ch _),←curveDeg4_zero h.dim]
    exact curveDeg4_mono h.dim chamber4_zero (plain_ch _)
      (by simp [leClass4,leCap4,zeroClass4,zeroCap4])


end Ladder
end Rect

end
end Koala7054

end SpringPrice7059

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
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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

open Koala7059.Spring (Estimate)

structure StrongFit (c L : Cap4) (n : ℕ) : Prop where
  certify : ∀ {u del} {M : P1.ModelAt 35523 u del} {κ : ℚ} {D : Bounds} {C : Ideal Poly4},
    Several C → Valid D M κ L → FiniteAt C → curveDeg4 C UClass4 ≤ (n:ℚ) →
    Slim.Cover c (C.map toPoly3Z) → Eligible D M κ (locus parameter C)

lemma Several.reduced (h : Several C) (hv : Valid D M κ L)
    (hn : n < p7000) (hd : curveDeg4 C UClass4 ≤ (n:ℚ))
    (hc : Slim.Cover c (C.map toPoly3Z) ∨ PricedCurve M L C) (ρ : StrongFit c L n) :
    Eligible D M κ (locus parameter C) := by
  rcases hc with hc|hc
  · have hf := rank_at h.hp h.dim h.dz (hd.trans_lt (Nat.cast_lt.mpr hn))
    exact ρ.certify h hv hf hd hc
  · exact ⟨C,L,rfl,hc,hv.cap,hv.price⟩

structure Compress (R₀ : Ramp) (j r : ℕ) (x L : Cap4) where
  width : ℕ
  deg : ℕ
  step : ℕ
  stop : ℕ
  tall : 2 ≤ width
  lo : 1 ≤ width*step
  hi : width*step < p7000
  step_lt : step < p7000
  edge : width*step ≤ L.1
  reach : reachesCap R₀ (scaleCap4 deg (Slim.box width 2))
  grow : Estimate width deg (r+1) j step stop
  fit : leCap4 (scaleCap4 step (Slim.box width 2)) x
  small : r < p7000

def clearOn (R₀ : Ramp) (i : ℕ) (C : Ideal Poly4) :=
  ∀ Q : Ideal Poly4, Q.IsPrime → Q ≤ C → baseOf (R₀.floor i) (locus parameter Q) → C ≤ Q

theorem Compress.use {q₀ : ℕ} (h : Compress R₀ j r x L) (hv : Valid D M κ L) (hh : Deep R₀ e q₀ m) (hne : n ≤ m)
    (hb : baseOf (R₀.floor n) W) (hr : i+e*r ≤ n) (hx : W ≤ locus parameter C)
    (hc : Several C) (hn : j < p7000) (hd : curveDeg4 C UClass4 ≤ (j:ℚ))
    (hs : clearOn R₀ i C) : Cover x (C.map toPoly3Z) ∨ PricedCurve M L C := by
  by_cases hy : Koala7059.Spring.alone (C.map toPoly3Z) (h.width*h.step)
  case neg =>
    unfold Koala7059.Spring.alone at hy
    push Not at hy
    obtain ⟨f,hf,hf',hf0⟩ := hy
    exact .inr (hc.short hv h.lo h.hi h.edge hf hf0 hf')
  left
  have hf := rank_at hc.hp hc.dim hc.dz (hd.trans_lt (Nat.cast_lt.mpr hn))
  have := hf.finite
  refine Koala7059.Spring.cover h.tall h.grow h.step_lt (Nat.succ_pos _) hy hf.maximal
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
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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

structure Wall (R₀ : Ramp) (m e q₀ d b i : ℕ) where
  bar : Bounds
  index : ℕ
  mu : ℕ
  early : d ≤ i
  late : b ≤ i
  step : i ≤ m
  cap : i < 4000
  qpos : 0 < q₀
  qe : q₀ ≤ e
  dual : Strong R₀ e m
  rows : threeRows R₀ bar
  pair : PairCap bar index
  low : 10001*q₀*e*e*mu ≤ 10000*((i+1)*(i+1-d)*(i+1-b))
  short : area bar < (mu:ℚ) * (p7000 * (2*index:ℚ))

def Good (R₀ : Ramp) (d b : ℕ) (P : Ideal Poly5) :=
  OpenAt R₀ 4 d P ∧ OpenAt R₀ 3 b P

lemma Good.along {P : Ideal Poly5} (h : Good R₀ d b P) (hl : W ≤ P) :
    Good R₀ d b W := ⟨h.1.along hl,h.2.along hl⟩

lemma Wall.exclude {q₀ : ℕ} (h : Wall R₀ m e q₀ d b i) (hh : Deep R₀ e q₀ m)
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
    hh.flat h.dual h.qpos h.qe hr h.step ht hL (graph_v hp hg) hd h.cap (h.low.trans (by gcongr))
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
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

lemma Wall.clear {q₀ : ℕ} (h : Wall R₀ m e q₀ d b i) (hh : Deep R₀ e q₀ m)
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

structure Metric (R₀ : Ramp) (M : P1.ModelAt 35523 u del) (R : Ledger)
    (m e q₀ n d b : ℕ) where
  limit : Bounds
  j : ℕ
  start : ℕ
  marks : ℕ
  small : Cap4
  closed : Cap4
  rows : threeRows R₀ R.D
  rate : RateOK R.D R.rate
  ceil : Crown R₀ limit R.w j
  wall : Wall R₀ m e q₀ d b start
  comp : Compress R₀ j marks small closed
  hi : n ≤ m
  gap : start+e*marks ≤ n
  val : Valid R.D M R.rate closed
  fit : StrongFit small closed j
  pay : Size (graph parameter) (R.D.c 3) (R.D.b 3)
  cut : Size (graph parameter) (limit.c 3) (limit.b 3)

lemma Metric.count {q₀ : ℕ} (h : Metric R₀ M R m e q₀ n d b) (hh : Deep R₀ e q₀ m)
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
  exact hx.reduced h.val h.ceil.small h₁ (h.comp.use h.val hh h.hi hp.here h.gap (hWV.trans ee.le)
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
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
variable {S : Ledger}

lemma Metric.convert {q₀ : ℕ} (h : Metric R₀ M R m e q₀ n d b) (hcvt : Exchange R.D S.D R.rate S.rate)
    (hg' : Size (graph parameter) (S.D.c 3) (S.D.b 3)) (hh : Deep R₀ e q₀ m)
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
  exact hx.reduced h.val h.ceil.small h₁ (h.comp.use h.val hh h.hi hp.here h.gap (hWV.trans ee.le)
    hx h.ceil.small h₁ hs') h.fit



structure SharedMetric (R₀ : Ramp) (M : P1.ModelAt 35523 u del) (S : Ledger)
    (m e q₀ n d b : ℕ) where
  orig : Ledger
  cost : Metric R₀ M orig m e q₀ n d b
  same : orig.w = S.w
  rows : threeRows R₀ S.D
  fourth : Ladder.rows R₀ S.D 4
  factor : Exchange orig.D S.D orig.rate S.rate
  pay : Size (graph parameter) (S.D.c 3) (S.D.b 3)

lemma SharedMetric.put {q₀ : ℕ} (h : SharedMetric R₀ M R m e q₀ n d b)
    (hh : Deep R₀ e q₀ m) (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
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
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Absolute Tower

def labelStart (hp : (liftIdeal W).IsPrime) (q₀ : ℕ) := Tower.push (start hp) (basic 3) q₀

lemma Deep.labelStart {q₀ : ℕ} (hh : Deep R₀ e q₀ m) (hp : (liftIdeal W).IsPrime) (hn : n ≤ m)
    (hw : baseOf (R₀.floor n) W) : At (W:=W) (labelStart hp q₀) R₀ n := by
  intro l k f hf hl
  apply push_iff.mpr
  intro j
  by_cases he : l-q₀*j = 0
  · rw [he,(start hp).zero];exact Submodule.mem_top
  simp only [start,ite_eq_right he]
  exact hh.order hn hw hf j 0 (by omega)


lemma Deep.column {q₀ : ℕ} (h : Deep R₀ e q₀ m) (hy : Strong R₀ e m) (hq₀ : 0 < q₀) (hqe : q₀ ≤ e)
    (h₀ : RecordAt R₀ W a b f r s) (hn : n ≤ m)
    (hb : baseOf (R₀.floor n) W) (hL : Warrants W [f,r,s] l)
    (hv : movingAt (liftIdeal W) 3) (hw : d5 W = 2) (hmax : n < 4000)
    (hpay : 10001*q₀*e*e*j ≤ 10000*((n+1)*(n+1-a)*(n+1-b))) : j ≤ l := by
  by_cases hj : 0 < j
  swap
  · omega
  have he : 0 < e := by omega
  have hp := hL.path.stop
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨z,hz,hD⟩ := hv
  obtain ⟨u,⟨v,hv,he₁,h₂⟩,D,hD',q,hq,hqv,hqu,hqD⟩ := Tower.Four.others hP hw.le 3
  have h₁ : Paid hP (Ladder.labelStart hP q₀) 1 (1*q₀*1) :=
    (Tower.ready hP).lift hq₀ (unlimited hP hz) (show basic 3 z ∉ liftIdeal W from hD)
  have hv' := h₁.lift he (preserve (unlimited hP hv) he₁ q₀) h₂
  have hq' := hv'.lift he (preserve (preserve (unlimited hP hq) hqv q₀) hqu e) hqD
  rw [show (1+1+1)*e*((1+1)*e*(1*q₀*1))=6*q₀*e*e by ring] at hq'
  have ht : At (W:=W) (push (push (Ladder.labelStart hP q₀) (basic u) e) D e) R₀ n :=
    At.push (W:=W) (D:=D) (At.push (h.labelStart hP hn hb) hy hn (D:=basic u) (.inr ⟨_,rfl⟩)) hy hn hD'
  have hpos : 0 < 10000*((n+1)*(n+1-a)*(n+1-b)) :=
    (show 0 < 10001*q₀*e*e*j by positivity).trans_le hpay
  have ha : 0 < n+1-a := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hbb : 0 < n+1-b := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  apply hL.length hp
  rw [of_three,trio_span,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  exact hq'.fee3 hq₀ he (ht h₀.head (by omega)) (Nat.succ_pos n)
    (ht h₀.mid (by omega)) ha (ht h₀.tail (by omega)) hbb (by omega) hpay hj




end Ladder
end Rect

end
end Koala7054

end RectTowerColumn7054
