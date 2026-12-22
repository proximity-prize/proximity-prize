import ProximityPrize.SubmissionLower.BookRectRideOrder7054
import ProximityPrize.SubmissionLower.LiftFixed7049

set_option autoImplicit false
set_option Elab.async false

section RectScreenFork7054

set_option maxHeartbeats 660000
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


set_option maxSynthPendingDepth 22
set_option synthInstance.maxSize 215
namespace Screen
variable {r s u v : Fin 5} {d D w : ℕ} {z g : Jets5}
open Polynomial (constantCoeff natDegree derivative)

lemma pivot (ha : Axes W x y) (hd : dim W = 3) (hu : flip u v)
    (hf : f ∈ W) (hz : z ∈ W)
    (hv : pderiv v f ∈ W) (hw : pderiv v z ∈ W) :
    pderiv u f * pderiv 2 z - pderiv u z * pderiv 2 f ∈ W := by
  let g := pderiv u f * z - pderiv u z * f
  have hm : g ∈ W := W.sub_mem (W.mul_mem_left _ hz) (W.mul_mem_left _ hf)
  have hr (i : Fin 5) :
      pderiv i g ∈ W ↔ pderiv u f * pderiv i z - pderiv u z * pderiv i f ∈ W := by
    dsimp only [g]
    rw [map_sub,pderiv_mul,pderiv_mul,add_sub_add_comm]
    exact W.add_mem_iff_right (W.sub_mem (W.mul_mem_left _ hz) (W.mul_mem_left _ hf))
  have h1 : pderiv u g ∈ W := (hr u).mpr (by rw [mul_comm,sub_self];exact W.zero_mem)
  have h2 : pderiv v g ∈ W := (hr v).mpr (W.sub_mem (W.mul_mem_left _ hw) (W.mul_mem_left _ hv))
  apply (hr 2).mp
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ha.singular hd hm h1 h2 2
  · exact ha.singular hd hm h2 h1 2

lemma first_zero (ha : Axes W x y) (hd : dim W = 3) (hu : flip u v)
    (hz : z ∈ W) (hu' : pderiv u z ∉ W) (hv : pderiv v z ∈ W) (he : pderiv 2 z ∈ W)
    {p : Jets5} (hp : p ∈ W) (hpv : pderiv v p ∈ W) : pderiv 2 p ∈ W :=
  (ha.prime.mem_or_mem ((W.sub_mem_iff_left (W.mul_mem_left _ he)).mp
    (pivot ha hd hu hz hp hv hpv))).resolve_left hu'

lemma beside (ha : Axes W x y) (hd : dim W = 3) (hu : flip u v)
    (hz : z ∈ W) (hu' : pderiv u z ∉ W) (hv : pderiv v z ∈ W) (he : pderiv 2 z ∈ W)
    (hq : q ∈ W) :
    ∀ f ∈ W, pderiv v q * pderiv 2 f - pderiv v f * pderiv 2 q ∈ W := by
  intro f hf
  let a := pderiv v q * f - pderiv v f * q
  have h₀ : a ∈ W := W.sub_mem (W.mul_mem_left _ hf) (W.mul_mem_left _ hq)
  have hr (i : Fin 5) :
      pderiv i a ∈ W ↔ pderiv v q * pderiv i f - pderiv v f * pderiv i q ∈ W := by
    dsimp only [a]
    rw [map_sub,pderiv_mul,pderiv_mul,add_sub_add_comm]
    exact W.add_mem_iff_right (W.sub_mem (W.mul_mem_left _ hf) (W.mul_mem_left _ hq))
  exact (hr 2).mp (first_zero ha hd hu hz hu' hv he h₀ ((hr v).mpr
    (by rw [mul_comm,sub_self];exact W.zero_mem)))


lemma choose_lock (ha : Axes W x y) (hd : dim W = 3) (hu : flip u v)
    (hz : z ∈ W) (hu' : pderiv u z ∉ W) (hv : pderiv v z ∈ W) (he : pderiv 2 z ∈ W)
    (hq : q ∈ W) (hqv : pderiv v q ∉ W) (hl : movingAt W 2) : Lock W v := by
  have hp := beside ha hd hu hz hu' hv he hq
  have hq' : pderiv 2 q ∉ W := by
    intro hh
    obtain ⟨r,hr,hr'⟩ := hl
    exact hr' ((ha.prime.mem_or_mem ((W.sub_mem_iff_left (W.mul_mem_left _ hh)).mp
      (hp r hr))).resolve_left hqv)
  intro f hf
  refine ⟨first_zero ha hd hu hz hu' hv he hf, fun h => ?_⟩
  exact (ha.prime.mem_or_mem ((W.sub_mem_iff_right (W.mul_mem_left _ h)).mp
    (hp f hf))).resolve_right hq'

lemma fork (ha : Axes W x y) (hd : dim W = 3) (hl : movingAt W 2) :
    ClearAxes W x y ∨ (∃ u v, flip u v ∧ Lock W v) := by
  by_cases hz : pderiv 2 x ∈ W
  · have hu : flip 3 4 := .inl ⟨rfl,rfl⟩
    exact .inr ⟨3,4,hu,choose_lock ha hd hu ha.xmem ha.zx ha.vx hz ha.ymem ha.vy hl⟩
  by_cases hv : pderiv 2 y ∈ W
  · have hu : flip 4 3 := .inr ⟨rfl,rfl⟩
    exact .inr ⟨4,3,hu,choose_lock ha hd hu ha.ymem ha.vy ha.zy hv ha.xmem ha.zx hl⟩
  exact .inl ⟨ha,hd,hz,hv⟩

end Screen
end Rect

end
end Koala7054

end RectScreenFork7054

section RectScreenFree7054

set_option maxHeartbeats 590000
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
local instance denseRingScreenFree : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


open Contact Screen
variable {r v : Fin 5} {d₀ w a₀ b₀ g : ℕ} {q z : Jets5}

theorem Tuned.away {q₀ : ℕ} (h : Tuned (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m)
      d₀ w a₀ b₀ g g)
    (hp : W.IsPrime) (ha : Axes (liftIdeal W) x y) (h₃ : d5 W = 3)
    (ht : movingAt (liftIdeal W) 2) (hm : OpenThree (liftIdeal W))
    (hq₀ : 0 < q₀) (hqe : q₀ ≤ e) (hn : 2*(m/q₀+1) ≤ g+1) (hg : g < p7000) (hw : w ≤ g+g)
    (hd : d₀+a₀+b₀ < p7000) : ¬baseOf (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m) W := by
  have hw' : w/2 ≤ g := by omega
  rcases Screen.fork ha h₃ ht with hs|⟨u,v,hu,hl⟩
  · exact h.clear hd hw hw' hw' hs hm
  · exact h.avoid_lock hp ha h₃ hu hl hm hq₀ hqe hn hg hw' hd

theorem Tuned.no_peak {q₀ : ℕ} (h : Tuned (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m)
      d₀ w a₀ b₀ g g)
    (hp : W.IsPrime) (h₃ : d5 W = 3)
    (hq₀ : 0 < q₀) (hqe : q₀ ≤ e) (hn : 2*(m/q₀+1) ≤ g+1) (hg : g < p7000) (hw : w ≤ g+g)
    (hd : d₀+a₀+b₀ < p7000)
    (hb : baseOf (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m) W) :
    (¬∃ x y, Axes (liftIdeal W) x y) ∨ (¬movingAt (liftIdeal W) 2) ∨
    ¬ OpenThree (liftIdeal W) := by
  by_contra! hh
  obtain ⟨⟨x,y,ha⟩,ht,hm⟩ := hh
  exact h.away hp ha h₃ ht hm hq₀ hqe hn hg hw hd hb


end Ladder
end Rect

end
end Koala7054

end RectScreenFree7054

section RectPlaneImage7054

set_option maxHeartbeats 910000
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
def blockCaps (c : Caps) : Fin 4 → Class4 := ![c 4,c 3,c 0,c 1]
lemma diag_enlarge (c : Caps) (n N : ℕ) :
    diagonalExponents (Koala7044.Five.flat (blockCaps c)) (gs n N) +
      N • baseSet c 2 = diagonalExponents (baseSet c) (gt n N) := by
  rw [diagonal_sum,diagonal_sum,Fin.sum_univ_castSucc,flat_last]
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,flat_first,family4_castSucc,
    nsmul_zero,add_zero]
  change (n • baseSet c 4 + (N • baseSet c 3 + (N • baseSet c 0 + N • baseSet c 1))) +
    N • baseSet c 2 =
    (N • baseSet c 0 + (N • baseSet c 1 + (N • baseSet c 2 + (N • baseSet c 3 + n • baseSet c 4))))
  ac_rfl

lemma rank_above (D : Bounds) (S : Ideal Poly4) (z : Poly4) (n N : ℕ) :
    rankQ (diagonalExponents (family4 (blockCaps D.c)) (gs n N)) (ext5 S) ≤
    rankQ (diagonalExponents D.shape.B (gt n N)) (geo (locus z S)) := by
  let t := gt n N
  let A := diagonalExponents (Koala7044.Five.flat (blockCaps D.c)) (gs n N)
  have hs : A ⊆ diagonalExponents (prism D.c D.b) t := by
    rw [diag_prism D.valid,←(sum_base D.valid t univ).2,←diagonal_sum]
    dsimp only [t]
    rw [←diag_enlarge]
    intro m hm
    have hz : (0 : Exponent) ∈ N • baseSet D.c 2 := by
      rw [baseSet,support4Cap5_nsmul (chamber4_scale (D.valid 2) 2)]
      exact zero_mem_support4Cap5 _
    exact ⟨m,⟨m,hm,0,hz,add_zero _⟩,0,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
  rw [←layers_simple,layers_eq]
  unfold rankQ
  rw [expand_base]
  exact (rank_locus S z (Koala7044.Five.flat_eq (blockCaps D.c) (gs n N))).symm.le.trans (rank_mono hs _)


lemma grow_left (B : Family) (N n : ℕ) :
    diagonalExponents B (gs (N+n) N) = diagonalExponents B (gs N N) + n • B 0 := by
  rw [diagonal_sum,diagonal_sum,Fin.sum_univ_five,Fin.sum_univ_five]
  simp only [add_assoc]
  change (N+n) • B 0 + (N • B 1 + (N • B 2 + (N • B 3 + N • B 4))) =
    N • B 0 + (N • B 1 + (N • B 2 + (N • B 3 + (N • B 4 + n • B 0))))
  rw [add_smul,add_assoc,add_comm (n • B 0)]
  simp only [add_assoc]

lemma grow_right (B : Family) (N n : ℕ) :
    diagonalExponents B (gt (N+n) N) = diagonalExponents B (gt N N) + n • B 4 := by
  rw [diagonal_sum,diagonal_sum,Fin.sum_univ_five,Fin.sum_univ_five]
  simp only [add_assoc]
  change N • B 0 + (N • B 1 + (N • B 2 + (N • B 3 + (N+n) • B 4))) =
    N • B 0 + (N • B 1 + (N • B 2 + (N • B 3 + (N • B 4 + n • B 4))))
  rw [add_smul]


end Ladder
end Rect

end
end Koala7054

end RectPlaneImage7054

section RectPlaneMass7054

set_option maxHeartbeats 1100000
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

open Koala7014.CascadePair (mixedDeg4_surf_indep)
lemma mass_surface (D : Bounds) (cov : leClass4 unitClass4 (D.c 0))
    (he : D.c 3 = D.c 4) (h3 : D.b 3 = 0) (h4 : D.b 4 = 0)
    {S : Ideal Poly4} (z : Poly4) (hd : DimLE4 S 2) (hl : Bound (locus z S) 2) :
    md S (D.c 4) (D.c 4) ≤ mass D.shape (locus z S) {3,4} := by
  let U := baseSet D.c 4
  let B := family4 (blockCaps D.c)
  let I : Finset (Fin 5) := {0,1}
  let J : Finset (Fin 5) := {3,4}
  have ic : I.card = 2 := by decide
  have jc : J.card = 2 := by decide
  have hb : ∀ i ∈ I, B i = U := by
    simp only [I,mem_insert,mem_singleton]
    rintro i (rfl|rfl)
    · exact family4_castSucc _ 0
    · change family4 _ (Fin.castSucc (1:Fin 4)) = _
      rw [family4_castSucc]
      change Support4Cap5 (scaleClass4 2 (D.c 3)) = _
      rw [he]; rfl
  have ht : ∀ i ∈ J, D.shape.B i = U := by
    simp only [J,mem_insert,mem_singleton]
    rintro i (rfl|rfl)
    · change baseSet D.c 3 + (2*D.b 3) • lastSlotSet = _
      simp only [h3,mul_zero,zero_smul,add_zero,baseSet,he,U]
    · change baseSet D.c 4 + (2*D.b 4) • lastSlotSet = _
      simp only [h4,mul_zero,zero_smul,add_zero,U]
  have hcov : leClass4 unitClass4 (addClass4 (D.c 0) (D.c 1)) := by
    simp only [leClass4,leCap4,addClass4,addCap4] at cov ⊢
    omega
  have hmd : md S (D.c 4) (D.c 4) = mixedDegree B (ext5 S) I := by
    let e : Fin 4 ≃ Fin 4 := ⟨![2,3,0,1],![2,3,0,1],
      by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩
    have h := Koala7000.StaticDiff.mixedDeg4_comp_equiv e ![D.c 0,D.c 1,D.c 4,D.c 4] S {2,3}
    rw [show (![D.c 0,D.c 1,D.c 4,D.c 4] : Fin 4 → Class4) ∘ e = blockCaps D.c by
          change _ = ![D.c 4,D.c 3,D.c 0,D.c 1]
          rw [he]; funext i; fin_cases i <;> rfl,
        show ({2,3} : Finset (Fin 4)).map e.symm.toEmbedding = {0,1} by decide] at h
    unfold md
    rw [mixedDeg4_surf_indep hd (D.valid 4) (D.valid 4) (D.valid 0) (D.valid 1) hcov, ←h,
      mixedDeg4,show ({0,1} : Finset (Fin 4)).image Fin.castSucc = I by decide]
  have := D.shape.finite
  obtain ⟨N,hN⟩ := top (I:=I) (zero_mem_family4 (blockCaps D.c)) hd (by decide) hb
  obtain ⟨M,hM⟩ := top (I:=J) D.shape.zero hl (by decide) ht
  let L := max N M
  have hs := hN (gs L L) (by intro i; fin_cases i <;> exact le_max_left _ _)
  have hr := hM (gt L L) (by intro i; fin_cases i <;> exact le_max_right _ _)
  rw [ic] at hs
  rw [jc] at hr
  rw [hmd]
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < 2^2 by norm_num)
  refine limit 2 (N:=0) (fun n _ => hs n) (fun n _ => hr n) ?_
  intro n _
  have h := rank_above D S z (L+n) L
  rw [grow_left,grow_right,ht 4 (by decide)] at h
  change rankQ (diagonalExponents B _ + n • B 0) _ ≤ _ at h
  rw [hb 0 (by decide)] at h
  exact Nat.cast_le.mpr h


end Ladder
end Rect

end
end Koala7054

end RectPlaneMass7054

section RectPlanePrice7054

set_option maxHeartbeats 1100000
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

open Koala7049.Lift
variable {W : Ideal Poly5} {S : Ideal Poly4} {D : Bounds}
theorem blocked (hn : ¬ OpenThree (liftIdeal W)) (hl : W ≤ locus parameter S) :
    ¬ FreeYZ S := by
  intro h
  apply hn
  intro f hf hs hz he hw
  exact bare h hf hs hz he (Ideal.map_mono hl hw)

def yard (t : ℕ) := addClass4 J0Class4 (scaleClass4 t UClass4)
lemma yard_ok (t : ℕ) : Chamber4 (yard t).1 :=
  chamber4_add chamber4_J0 (chamber4_scale chamber4_U _)

def planeMass (D : Bounds) (S : Ideal Poly4) :=
  mass D.shape (locus parameter S) {3,4}

structure Level (D : Bounds) (A : Class4) : Prop where
  cov : leClass4 unitClass4 (D.c 0)
  eq3 : D.c 3 = A
  eq4 : D.c 4 = A
  h3 : D.b 3 = 0
  h4 : D.b 4 = 0

lemma Level.pays {A : Class4} (h : Level D A) (hd : DimLE4 S 2) (hl : Bound (locus parameter S) 2) :
    md S A A ≤ planeMass D S := by
  have h1 := mass_surface D h.cov (h.eq3.trans h.eq4.symm) h.h3 h.h4 parameter hd hl
  rw [h.eq4] at h1
  exact h1

lemma Level.cross {t : ℕ} (h : Level D (yard t)) (hd : DimLE4 S 2) (hl : Bound (locus parameter S) 2) :
    2 * (t:ℚ) * md S J0Class4 UClass4 ≤ planeMass D S := by
  refine le_trans ?_ (h.pays hd hl)
  have hh := md_add (B:=J0Class4) (C:=scaleClass4 t UClass4) hd (yard_ok t) chamber4_J0 (chamber4_scale chamber4_U t)
  change md S (yard t) (yard t) = _ at hh
  rw [hh,
      swap S (yard t) J0Class4,swap S (yard t) (scaleClass4 t UClass4)]
  unfold yard
  rw [md_add hd chamber4_J0 chamber4_J0 (chamber4_scale chamber4_U t),
      md_add hd (chamber4_scale chamber4_U t) chamber4_J0 (chamber4_scale chamber4_U t),
      swap S (scaleClass4 t UClass4) J0Class4,md_scale hd chamber4_J0 chamber4_U]
  linarith only [nn hd J0Class4 J0Class4,nn hd (scaleClass4 t UClass4) (scaleClass4 t UClass4)]

variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {Δ : Finset K} {H : ℕ} {E : Bounds}
theorem Level.invoice (h : Level D unitClass4) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4351)
    (hp : S.IsPrime) (hd : DimLE4 S 2 ∧ ¬DimLE4 S 1) (hl : Bound (locus parameter S) 2)
    (hn : ¬ FreeYZ S)
    (hU : md S J0Class4 UClass4 ≤ H) (hH : H ≤ 140)
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, S ≤ pointKer4 (jetPoint M F γ)) :
    (Δ.card : ℚ) ≤ 2774 * planeMass D S := by
  have h0 := fixed_bound M F hlo (hhi.trans (by decide)) hp hd hn hU hH hs hon
  have h1 := h.pays hd.1 hl
  have h2 := md_mono hd.1 chamber4_J0 chamber4_Y0 chamber4_J0
    (by simp [leClass4,leCap4,Y0Class4,J0Class4])
  have h3 : (H:ℚ) ≤ 140 := by exact_mod_cast hH
  have h4 := mul_le_mul_of_nonneg_right h3 (nn hd.1 J0Class4 Y0Class4)
  have hj : leClass4 J0Class4 unitClass4 := by
    simp [leClass4,leCap4,J0Class4,unitClass4,unitCap4]
  have h5 := md_mono hd.1 chamber4_J0 chamber4_J0 chamber4_unit hj
  have h6 := md_mono (C:=unitClass4) hd.1 chamber4_J0 chamber4_U chamber4_unit
    (by simp [leClass4,leCap4,UClass4,unitClass4,unitCap4])
  have h7 := md_mono (A:=unitClass4) hd.1 chamber4_unit chamber4_J0 chamber4_unit hj
  rw [swap S unitClass4 J0Class4] at h7
  linarith only [h0,h1,h2,h4,h5,h6,h7]


end Ladder
end Rect

end
end Koala7054

end RectPlanePrice7054

section RectPlaneTriple7054

set_option maxHeartbeats 650000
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
open MvPolynomial
variable {k : Type} [Field k] {l : ℕ} {J : Ideal (MvPolynomial (Fin l) k)}

lemma triple_gen {i : Fin l} (hp : J.IsPrime) (hd : 2 < (affineHilbertPolynomial J).natDegree)
    (hg : Transcendental k (gen J i)) :
    ∃ j t, AlgebraicIndependent k ![gen J j,gen J t,gen J i] := by
  let H := MvPolynomial (Fin l) k ⧸ J
  let S := Set.range (gen J)
  have ha : Algebra.IsAlgebraic (Algebra.adjoin k S) H := by
    unfold S
    rw [generate]
    refine ⟨fun x => ?_⟩
    let T := (⊤:Subalgebra k H)
    have hz : IsIntegral T (algebraMap T H (⟨x,trivial⟩)) := isIntegral_algebraMap
    exact hz.isAlgebraic
  have ht : AlgebraicIndepOn k id ({gen J i} : Set H) := by
    exact algebraicIndependent_unique_type_iff.mpr hg
  obtain ⟨u,hu,hs,hb⟩ := exists_isTranscendenceBasis_between ({gen J i} : Set H) S
    (Set.singleton_subset_iff.mpr ⟨i,rfl⟩) ht
  have hi : gen J i ∈ u := hu (Set.mem_singleton _)
  have he : ∃ x ∈ u, x ≠ gen J i := by
    by_contra! h
    have he : u = {gen J i} := Set.Subset.antisymm (fun x hx => h x hx) hu
    have hc := hb.cardinalMk_eq_trdeg
    rw [he,Cardinal.mk_singleton,trdeg hp] at hc
    exact (ne_of_lt (show (1:Cardinal) < ((affineHilbertPolynomial J).natDegree:Cardinal)
      by exact_mod_cast (show 1 < (affineHilbertPolynomial J).natDegree by omega))) hc
  obtain ⟨x,hx,hne⟩ := he
  obtain ⟨j,rfl⟩ := hs hx

  have he : ∃ y ∈ u, y ≠ gen J i ∧ y ≠ gen J j := by
    by_contra! h
    have he : u = {gen J j, gen J i} := by
      ext y
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · exact fun hy => or_iff_not_imp_right.mpr (h y hy)
      · rintro (rfl|rfl)
        · exact hx
        · exact hi
    have hc := hb.cardinalMk_eq_trdeg
    rw [he,Cardinal.mk_insert (show gen J j ∉ ({gen J i}:Set H) from hne),
        Cardinal.mk_singleton,trdeg hp,one_add_one_eq_two] at hc
    exact (ne_of_lt (show (2:Cardinal) < ((affineHilbertPolynomial J).natDegree:Cardinal)
      by exact_mod_cast hd)) hc
  obtain ⟨y,hy,h₁,h₂⟩ := he
  obtain ⟨t,rfl⟩ := hs hy
  let v : Fin 3 → u := ![⟨gen J j,hx⟩,⟨gen J t,hy⟩,⟨gen J i,hi⟩]
  have hv : Function.Injective v := by
    intro a b he
    have e := congrArg Subtype.val he
    fin_cases a <;> fin_cases b <;> first | rfl | exact (hne e).elim | exact (hne e.symm).elim | exact (h₁ e).elim | exact (h₁ e.symm).elim | exact (h₂ e).elim | exact (h₂ e.symm).elim
  have h := hb.1.comp v hv
  rw [←FinVec.map_eq] at h
  exact ⟨j,t,h⟩


end Ladder
end Rect

end
end Koala7054

end RectPlaneTriple7054

section RectPlaneKernel7054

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
open MvPolynomial
namespace GraphThree
abbrev Bin := MvPolynomial (Fin 4) BaseField
abbrev Uno := MvPolynomial (Fin 3) BaseField
def gate (n : ℕ) : Bin := MvPolynomial.X 3 - MvPolynomial.X 2 ^ n
def down (n : ℕ) : Bin →ₐ[BaseField] Uno :=
  aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,(MvPolynomial.X 2)^n]
def up : Uno →ₐ[BaseField] Bin := aeval ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
variable {n : ℕ}
lemma gate_mem (f : Bin) : f - up ((down n) f) ∈ Ideal.span {(gate n)} := by
  let I := Ideal.span {(gate n)}
  let π := Ideal.Quotient.mkₐ BaseField I
  have he : π = π.comp (up.comp (down n)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [up,down]
    · simp [up,down]
    · simp [up,down]
    · change π (MvPolynomial.X 3) = π (up (down n (MvPolynomial.X 3)))
      rw [down,aeval_X]
      change π (MvPolynomial.X 3) = π (up ((MvPolynomial.X 2)^n))
      rw [map_pow,up,aeval_X]
      change Ideal.Quotient.mk I (MvPolynomial.X 3) = Ideal.Quotient.mk I ((MvPolynomial.X 2)^n)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self (gate n))
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he f)

lemma gate_large (hn : 1 < n) : n ≤ (gate n).totalDegree := by
  have h : (MvPolynomial.X 2 : Bin) ^ n = MvPolynomial.X 3 - (gate n) := by simp [gate]
  have h1 := totalDegree_sub (MvPolynomial.X 3 : Bin) (gate n)
  rw [←h,totalDegree_X_pow,totalDegree_X] at h1
  exact (le_max_iff.mp h1).resolve_left (by omega)


lemma kernel {j t : Fin 5} {P : Ideal Jets5} (hg : gen P 4 = gen P 3 ^ n)
    (ht : AlgebraicIndependent BaseField ![gen P j,gen P t,gen P 3]) :
    P.comap (rename ![j,t,3,4]).toRingHom = Ideal.span {gate n} := by
  have he (f : Bin) : f ∈ P.comap (rename ![j,t,3,4]).toRingHom ↔
      aeval ![gen P j,gen P t,gen P 3] (down n f) = 0 := by
    change rename ![j,t,3,4] f ∈ P ↔ _
    have eq : (aeval ![gen P j,gen P t,gen P 3]).comp (down n) =
        aeval (gen P ∘ ![j,t,3,4]) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [down,hg]
    rw [←Ideal.Quotient.eq_zero_iff_mem,eval_gen,←eq]
    rfl
  apply le_antisymm
  · intro f hf
    have h := algebraicIndependent_iff.mp ht _ ((he f).mp hf)
    simpa only [h,map_zero,sub_zero] using gate_mem (n:=n) f
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply (he _).mpr
    simp [gate,down]

end GraphThree


end Ladder
end Rect

end
end Koala7054

end RectPlaneKernel7054

section RectPlaneGate7054

set_option maxHeartbeats 950000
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

open MvPolynomial
variable {W : Ideal Poly5} {D : Bounds} {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ : Finset K}

def Horizon (D : Bounds) :=
  ∀ i ∈ ({2,3,4} : Finset (Fin 5)), D.c i = unitClass4 ∧ D.b i = 1

lemma graph_floor3 (hp : W.IsPrime) (hw : Bound W 3) (hd : d5 W = 3) (hc : Horizon D)
    (hh : 1 < Δ.card) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (hg : graph parameter ∈ W) : (p7000:ℚ) ≤ mass D.shape W {2,3,4} := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨j,t,ht⟩ := triple_gen hP (by change 2 < d5 W;omega) (z_varies hp hon hh)
  have he := GraphThree.kernel (graph_identity hg) ht
  have h₀ : (1:ℕ) < p7000 := by decide
  have hne : GraphThree.gate p7000 ≠ 0 := by
    intro hz
    have h := GraphThree.gate_large h₀
    rw [hz,totalDegree_zero] at h
    omega
  have htop : Ideal.span {GraphThree.gate p7000} ≠ ⊤ := by
    rw [←he];exact (hP.comap _).ne_top
  have hi := natDegree_affineHilbertPolynomial_span_singleton_add_one hne htop
  rw [Nat.card_fin] at hi
  let I : Finset (Fin 5) := {2,3,4}
  have hcI : I.card = 3 := by decide
  have fit : FitsProjection D.shape I ![j,t,3,4] := by
    apply FitsProjection.of_slab (by decide) _ (fun i => survey_unit _) hc
    intro a b hab
    by_contra hn
    let f : GraphThree.Bin := MvPolynomial.X a - MvPolynomial.X b
    have h0 : f ≠ 0 := sub_ne_zero.mpr (fun h => hn (MvPolynomial.X_injective h))
    have h : f ∈ Ideal.span {GraphThree.gate p7000} := by
      rw [←he]
      change rename ![j,t,3,4] f ∈ liftIdeal W
      simp only [f,map_sub,rename_X,hab,sub_self]
      exact Ideal.zero_mem _
    have h1 := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp h) h0
    have h2 := totalDegree_sub (MvPolynomial.X a : GraphThree.Bin) (MvPolynomial.X b)
    rw [totalDegree_X,totalDegree_X,max_self] at h2
    exact h₀.not_ge ((GraphThree.gate_large h₀).trans (h1.trans h2))
  refine le_trans ?_ (projection (I:=I) hw fit (by omega) he)
  rw [affineDegree_span_singleton hne]
  exact_mod_cast GraphThree.gate_large h₀


end Ladder
end Rect

end
end Koala7054

end RectPlaneGate7054

section RectPlaneFree7054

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

open Koala7049.Lift MvPolynomial
variable {W : Ideal Poly5} {D : Bounds} {S : Ideal Poly4}
lemma no_gate (hp : W.IsPrime) (hg : graph parameter ∉ W)
    (hl : W ≤ locus parameter S) (hf : FreeYZ S) :
    ∀ f : Tri, rename arrow f ∈ liftIdeal W ↔ f ∈ (⊥:Ideal Tri) := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  let I := (liftIdeal W).comap (rename arrow).toRingHom
  have hi : I.IsPrime := hP.comap _
  have hle : I ≤ Ideal.span {gate p7000} := by
    rw [←gate_contraction hf]
    exact Ideal.comap_mono (Ideal.map_mono hl)
  have hmiss : gate p7000 ∉ I := by
    intro hh
    change rename arrow (gate p7000) ∈ liftIdeal W at hh
    rw [gate,map_sub,map_pow,rename_X,rename_X] at hh
    apply hg
    apply (mem_pack (I:=W)).mp
    rw [graph,map_sub,pack_X,pack_C,parameter,map_pow,rename_X]
    exact hh
  have hz (n : ℕ) (f : Tri) (hb : f.totalDegree ≤ n) (hh : f ∈ I) : f = 0 := by
    induction n using Nat.strong_induction_on generalizing f with
    | ind n ih =>
      by_contra hn
      obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp (hle hh)
      rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hb
      have hp' : 1 < p7000 := by decide
      have ht := gate_large hp'
      exact (right_ne_zero_of_mul hn) (ih g.totalDegree (by omega) g le_rfl
        ((hi.mem_or_mem hh).resolve_left hmiss))
  intro f
  rw [Ideal.mem_bot]
  refine ⟨hz _ f le_rfl, ?_⟩
  rintro rfl
  rw [map_zero]
  exact Ideal.zero_mem _

lemma dormant (hp : W.IsPrime) (hw : Bound W 3) (hc : Horizon D)
    (holt : mass D.shape W {2,3,4} < (p7000:ℚ)) (hg : graph parameter ∉ W)
    (hl : W ≤ locus parameter S) (hn : ¬ movingAt (liftIdeal W) 2) :
    ¬ FreeYZ S := by
  intro hf
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  have hs : simple (liftIdeal W) 2 1 := fun f h _ => by
    by_contra hm
    exact hn ⟨f,h,hm⟩
  have hsep := simple.separate hP hs (by decide)
    (free_deriv (φ:=arrow) (by decide)) (free_deriv (φ:=arrow) (by decide))
    (no_gate hp hg hl hf) (le_refl p7000)
  have fit : FitsProjection D.shape {2,3,4} arrow := by
    apply FitsProjection.of_slab (by decide) _ (fun i => survey_unit _) hc
    intro i j
    fin_cases i <;> fin_cases j <;> simp [arrow]
  exact holt.not_ge (hsep.price_bot fit hw (by rw [Nat.card_fin];decide))


end Ladder
end Rect

end
end Koala7054

end RectPlaneFree7054

section RectPlaneSecond7054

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

def walk2 (π : Pilot R₀ n) := [π.move,π.move]
def times2 (π : Pilot R₀ n) (W : Ideal Poly5) := visit W (walk2 π) ⊥
def twoRows (R₀ : Ramp) (D : Bounds) := rows R₀ D 0 ∧ rows R₀ D 1
lemma twoRows.fund (h : twoRows R₀ D) (π : Pilot R₀ n) : Funds D (walk2 π) {2,3,4} := by
  intro T
  rw [show (univ:Finset (Fin 5)) = {0,1,2,3,4} by decide]
  exact ((Offer.vacant D {2,3,4} T).step (by decide) (h.2.move π)).step (by decide) (h.1.move π)

structure Second (R₀ : Ramp) (d b : ℕ) (W : Ideal Poly5) : Prop where
  prime : W.IsPrime
  dim : d5 W = 3
  here : baseOf (R₀.floor b) W
  early : OpenAt R₀ 4 d W
  step : d ≤ b

lemma Second.climb2 (h : Second R₀ d b W) (π : Pilot R₀ n) : climb π W [0,d] := by
  simp only [climb,h.dim,List.length_cons,List.length_nil]
  exact ⟨(R₀.top _).arrive π (base_weaken h.here (Nat.zero_le _)),
    h.early.arrive π (base_weaken h.here h.step),trivial⟩

lemma Second.pass (h : Second R₀ d b W) (π : Pilot R₀ n) : Pass W (walk2 π) ⊥ :=
  (h.climb2 π).pass h.prime (by rw [h.dim];rfl)
lemma Second.bound (h : Second R₀ d b W) (π : Pilot R₀ n) : Bound W 3 :=
  ((h.pass π).from_bot (n:=3) h.prime rfl).2.1
lemma Second.choose (h : Second R₀ d b W) (π : Pilot R₀ n) (hp : BelowPoint W) :
    ∃ f r, f ∈ R₀.floor 0 ∧ r ∈ R₀.floor d ∧ Warrants W [f,r] (times2 π W) := by
  obtain ⟨l,hl,hm⟩ := (h.climb2 π).chosen h.prime (by rw [h.dim];rfl) hp
  obtain ⟨f,t,rfl,hf,ht⟩ := hl.split
  obtain ⟨r,t',rfl,hr,ht'⟩ := ht.split
  obtain rfl := ht'.none
  exact ⟨f,r,hf,hr,hm⟩
lemma Second.weight (h : Second R₀ d b W) (π : Pilot R₀ n) (hp : BelowPoint W)
    (hh : Deep R₀ e 1 m) (ht : b ≤ m) (hc : b+1 ≤ 500)
    (hx : ∃ x y, Axes (liftIdeal W) x y) :
    (b+1)*(b+1-d) ≤ times2 π W := by
  obtain ⟨f,r,hf,hr,hL⟩ := h.choose π hp
  obtain ⟨x,y,ha⟩ := hx
  exact hL.pair ha (hh.order ht h.here hf) (hh.order ht h.here hr) hc (by omega)

lemma Second.scaled (h : Second R₀ d b W) (hr : twoRows R₀ D) (hw : w ≤ times2 π W) :
    (w:ℚ) * mass D.shape W {2,3,4} ≤ area D :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw)
    (mass_nonneg D.shape W {2,3,4} (h.bound π))).trans ((hr.fund π).bound (h.pass π))


end Ladder
end Rect

end
end Koala7054

end RectPlaneSecond7054
