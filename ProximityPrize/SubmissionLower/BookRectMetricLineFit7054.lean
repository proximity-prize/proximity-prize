import ProximityPrize.SubmissionLower.BookFullClearLine7054
import ProximityPrize.SubmissionLower.BookRectRoofSingle7054
import ProximityPrize.SubmissionLower.BookRectMetricViewWiden7054
import ProximityPrize.SubmissionLower.BookRectMetricPoolPillar7054
import ProximityPrize.SubmissionLower.BookFullRounded7054

set_option autoImplicit false
set_option Elab.async false

section RectMetricLineFit7054

set_option maxHeartbeats 920000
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
local instance clearLineFit : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

structure Economical (c L : Cap4) (n : ℕ) where
  i : ℕ
  j : ℕ
  d : ℕ
  w : ℕ
  a : ℕ
  hL : 64 ≤ L.1
  ha : a ≤ 64
  hc : Chamber4 c
  hij : j ≤ i
  hd : w + a + 1 ≤ d
  h₁ : n < Slim.count (Slim.box i j)
  h₂ : n + max (Slim.count (Slim.box (d-a-1) w)) (Slim.count (Slim.box d (w-1))) <
    Slim.count (Slim.box d w)
  hsum : leCap4 (addCap4 (addCap4 (Slim.box i j) (Slim.box d w)) c) (addCap4 L (3,2,1,3))

theorem Economical.fit (ρ : Economical c L n) : Fit c L n := by
  refine ⟨?_⟩
  intro u del M κ D C hq hv ht hn h
  have := ht.finite
  obtain ⟨v,hv',hv0⟩ := first_row (P:=C.map toPoly3Z) (chamber_box ρ.hij) (hn.trans_lt ρ.h₁)
  obtain ⟨f,hf,hfp,hfv⟩ := Slim.prime_part ht.prime hv'.2 hv0
  by_cases hs : f ∈ room (Slim.box ρ.a 0)
  · exact ⟨C,L,rfl,hq.scalar hv.ch ρ.hL hs ρ.ha hf.ne_zero hfp,hv.cap,hv.price⟩
  obtain ⟨b,hb,hnb⟩ := another (P := C.map toPoly3Z) hf hs ρ.hd
    (lt_of_le_of_lt (Nat.add_le_add_right hn _) ρ.h₂)
  obtain ⟨q,hq',hend⟩ := (pair_bound hf hnb).step h
  exact hq.offer hv ht (combine (chamber_box ρ.hij) (chamber_box (by have := ρ.hd;omega))
    ρ.hc ρ.hsum ⟨f,box_dvd hv'.1 hv0 hfv,b,hb.1,q,hq'.1,finish hfp hb.2 hq'.2 ht.prime hend⟩)


end Ladder
end Rect

end
end Koala7054

end RectMetricLineFit7054

section RectMetricRoutePanel7054

set_option maxHeartbeats 1450000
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

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

structure Panel where
  D : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  e : ℕ
  m : ℕ
  i : ℕ
  j : ℕ
  g : ℕ
  l : ℕ
  z : ℕ
  k : ℕ

abbrev Panel.slot (p : Panel) := cutBox p.D p.w p.a

def Panel.price (p : Panel) : ℚ :=
  ((20*p.k*(p.a+p.b*p7000)+p.D:ℕ):ℚ) / (p.i+1:ℚ)

structure Good (p : Panel) : Prop where
  pos : 0 < p.e
  small : p.D+p.a+p.b < p7000
  ij : p.i ≤ p.j
  jm : p.j ≤ p.m
  four : p.j < 4000
  kp : 0 < p.k
  kh : p.k ≤ 140
  kd : p.D ≤ (p.g+1)*p.k
  gp : p.g < p7000
  gw : p.w / 2 ≤ p.g
  gi : 2*((p.m-p.i)+1) ≤ p.g+1
  lp : p.l < p7000
  zw : p.z ≤ p.w
  lz : p.z ≤ p.l+p.l
  lj : 2*((p.m-p.j)+1) ≤ p.l+1

structure Views (M : P1.ModelAt 35561 u del) {Γ : Finset K} (F : P1.FamilyAt 178827 M Γ)
    (p : Panel) : Prop where
  top : ¬baseOf (dense M F Γ p.slot p.b p.e p.m) ⊥
  side : TwinTuned (dense M F Γ p.slot p.b p.e (p.m-p.i)) p.D p.w p.a p.b p.g
  endcap : Tuned (dense M F Γ (cutBox p.D p.z p.a) p.b p.e (p.m-p.j))
    p.D p.z p.a p.b p.l p.l

variable {p : Panel}

lemma tuned_small (hs : A ⊆ Γ) (h : Tuned (dense M F Γ (cutBox d₀ w a) b₀ e t)
    d₀ w a b₀ g l) : Tuned (dense M F A (cutBox d₀ w a) b₀ e t) d₀ w a b₀ g l := by
  obtain ⟨q,hq,hq',ha⟩ := h.sample
  refine ⟨fun _ hh => hh.1,q,hq,dense.steady hs hq',?_⟩
  intro i hi j hj
  obtain ⟨z,hz,hz'⟩ := ha _ hi _ hj
  exact ⟨z,dense.steady hs hz,hz'⟩

structure Lights (M : P1.ModelAt 35561 u del) {Γ : Finset K} (F : P1.FamilyAt 178827 M Γ)
    (A : Finset K) (p : Panel) : Prop where
  side : ∀ γ ∈ A, Lit (dense M F A p.slot p.b p.e (p.m-p.i)) (mark M F γ)
  double : ∃ f ∈ dense M F A p.slot p.b p.e (2*(p.m-p.j)),
    (∀ k, HasCap4 (f.coeff k) (cutBox p.D p.w p.b)) ∧ ∀ γ ∈ A, Visible f (mark M F γ)
  single : ∃ q : Poly4, Polynomial.C q ∈ dense M F A p.slot p.b p.e (p.m-p.j) ∧
    ∀ γ ∈ A, Signal q (mark M F γ)

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRoutePanel7054

section RectMetricRouteLight7054

set_option maxHeartbeats 1450000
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

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel} {y : Poly5}

structure Fits (p : Panel) (c L : Cap4) (a₀ b₀ t v : ℕ) : Prop where
  cq : leCap4 c (Slim.box p.D p.w)
  cf : leCap4 L (Slim.box p.D p.w)
  aq : a₀ ≤ p.a
  af : b₀ ≤ p.a
  bf : b₀ ≤ p.b
  top : p.m-p.i ≤ max t v
  q : p.m-p.j ≤ t
  f : 2*(p.m-p.j) ≤ v

theorem Fits.light (h : Fits p c L a₀ b₀ t v) (hq : Grant M F A c a₀ 0 p.e t f)
    (hf : Grant M F A L b₀ b₀ p.e v y) : Lights M F A p := by
  obtain ⟨q,he,hh⟩ := hq.single
  refine ⟨?_,⟨y,hf.share h.cf h.af h.bf h.f,?_,hf.lit⟩,⟨q,he.symm ▸ hq.share h.cq h.aq
    (Nat.zero_le _) h.q,hh⟩⟩
  · intro γ hγ
    rcases le_max_iff.mp h.top with h₁|h₂
    · exact hq.light h.cq h.aq (Nat.zero_le _) h₁ hγ
    · exact hf.light h.cf h.af h.bf h₂ hγ
  · exact (hf.share h.cf h.bf h.bf h.f).1.cap

lemma Lights.open_loss (h : Lights M F A p) (hp : Good p) (hm : RangeOK M) (hs : A ⊆ Γ)
    (hv : Views M F p) : Loss A (fun γ => OpenAt
      (weightedRamp M F A p.slot p.b p.e p.m (dense.fewer hs hv.top)) 4 p.i (mark M F γ))
      p.price := by
  intro Δ hΔ ho
  unfold Panel.price
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  have hl := hp.ij.trans_lt hp.four
  exact_mod_cast TwinTuned.expense (dense.fewer hs hv.top) hm hp.kp hp.kh hp.kd
    (hp.ij.trans hp.jm) (hl.trans (by decide)) hp.gp hp.pos hp.gw hp.gi hp.small
    ⟨tuned_small hs hv.side.1, tuned_small hs hv.side.2⟩ (hΔ.trans hs)
    (fun _ hγ => h.side _ (hΔ hγ)) ho

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteLight7054

section RectMetricRouteLedger7054

set_option maxHeartbeats 1720000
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

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel}

structure Holds (p : Panel) (R₀ : Ramp) : Prop where
  depth : Deep R₀ p.e p.m
  strong : Strong R₀ p.e p.m
  size : ∀ i, ∀ f ∈ R₀.floor i, Size f p.slot p.b

lemma Holds.make (hp : Good p) (h : ¬baseOf (dense M F A p.slot p.b p.e p.m) ⊥) :
    Holds p (weightedRamp M F A p.slot p.b p.e p.m h) :=
  ⟨weightedRamp.deep h,weightedRamp.strong hp.pos h,fun _ _ hf => hf.1⟩

lemma Holds.pool (hp : Good p) (h : ¬baseOf (dense M F A p.slot p.b p.e p.m) ⊥)
    (V : Ideal Poly5) : Holds p ((groupPool p.j h).atV V) := by
  simp only [groupPool,unionPool]
  split
  · exact Holds.make hp _
  · exact Holds.make hp h

structure Schema (p : Panel) (M : P1.ModelAt 35561 u del) where
  tbl : Tables
  n : ℕ
  n2 : ℕ
  v : ℕ
  book : ∀ R₀, Holds p R₀ → JointBook R₀ M tbl p.m p.e n n2 p.i p.j
  cap : ∀ R₀, Holds p R₀ → RingCap R₀ p.e p.m n p.i p.j tbl
  save : ∀ R₀, Holds p R₀ → Rescue R₀ tbl.B.surface.D tbl.B.surface.rate p.m p.e n2
  same : ∀ R₀ h, (cap R₀ h).v = v
  D : Bounds
  E : Bounds
  G : Bounds
  w : ℕ
  t : ℕ
  low : 10001*w ≤ 10000*((p.j+1)*(p.j+1-p.i))
  slice : ∀ R₀, Holds p R₀ → SliceBudget R₀ D E G w t

def Schema.plane (s : Schema p M) := (2774 * area s.D + area s.G) / s.w

def Schema.total (s : Schema p M) := p.price + s.plane + jointTotal s.tbl s.v

def Schema.covering (s : Schema p M) (hp : Good p)
    (h : ¬baseOf (dense M F A p.slot p.b p.e p.m) ⊥) :
    Pool.Covering (groupPool p.j h) M s.tbl p.m p.e s.n s.n2 p.i p.j s.v :=
  ⟨fun V => s.book _ (Holds.pool hp h V),fun V => s.cap _ (Holds.pool hp h V),
    fun V => (Holds.pool hp h V).depth,fun V => s.save _ (Holds.pool hp h V),
    fun V => s.same _ (Holds.pool hp h V)⟩

lemma Schema.limit (s : Schema p M) (hp : Good p) (hm : RangeOK M) (hs : A ⊆ Γ)
    (h : ¬baseOf (dense M F A p.slot p.b p.e p.m) ⊥) :
    Loss A (fun γ => ¬cloud (weightedRamp M F A p.slot p.b p.e p.m h)
      p.i p.j (mark M F γ)) s.plane := by
  intro Δ hΔ ho
  have hb := s.slice _ (Holds.make hp h)
  obtain ⟨π⟩ := (weightedRamp M F A p.slot p.b p.e p.m h).pilot p.m
  unfold Schema.plane
  apply (le_div_iff₀ (Nat.cast_pos.mpr hb.pos)).mpr
  rw [mul_comm]
  exact hb.large (F:=F) π hm (weightedRamp.deep h) hp.jm hp.four s.low (hΔ.trans hs)
    (fun _ hγ => not_not.mp (ho _ hγ))

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteLedger7054

section RectMetricRouteCount7054

set_option maxHeartbeats 1850000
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

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel}

theorem Schema.count (s : Schema p M) (rule : IsolatedJet22JSpec7014)
    (hp : Good p) (hm : RangeOK M) (hs : A ⊆ Γ) (hv : Views M F p) (h : Lights M F A p) :
    (A.card:ℚ) ≤ s.total := by
  have h₀ := dense.fewer hs hv.top
  obtain ⟨Δ,hΔ,ho,hc⟩ := ((h.open_loss hp hm hs hv).both (s.limit hp hm hs h₀)).take
  apply hc.trans
  refine add_le_add le_rfl ((s.covering hp h₀).count (F:=F) rule hm (hΔ.trans hs) ?_)
  intro γ hγ
  obtain ⟨y,hy,hy',hy''⟩ := h.double
  obtain ⟨q,hq,hq'⟩ := h.single
  exact groupPool.widen h₀ hs (hΔ hγ) hy hy' (hy'' _ (hΔ hγ)) hq (hq' _ (hΔ hγ))
    hp.ij hp.pos hp.lj hp.lp hp.zw hp.lz hp.small (tuned_small hs hv.endcap)
    (ho γ hγ).1 (ho γ hγ).2

structure Bid (M : P1.ModelAt 35561 u del) {Γ : Finset K} (F : P1.FamilyAt 178827 M Γ)
    (c L : Cap4) (a₀ b₀ e t v : ℕ) (κ : ℚ) where
  data : Panel
  eq : data.e = e
  good : Good data
  fits : Fits data c L a₀ b₀ t v
  views : Views M F data
  scheme : Schema data M
  low : scheme.total ≤ κ

lemma Bid.count {y : Poly5} (s : Bid M F c L a₀ b₀ e t v κ)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hs : A ⊆ Γ)
    (hq : Grant M F A c a₀ 0 e t f) (hf : Grant M F A L b₀ b₀ e v y) : (A.card:ℚ) ≤ κ := by
  rw [←s.eq] at hq hf
  exact (s.scheme.count rule s.good hm hs s.views (s.fits.light hq hf)).trans s.low

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteCount7054

section RectMetricRouteSlab7054

set_option maxHeartbeats 1450000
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

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel}

structure Slab where
  c : Cap4
  a : ℕ
  b : ℕ
  ch : Chamber4 c

abbrev Slab.cls (z : Slab) : Class4 := (z.c,z.a)

def point (u v : ℕ) : Slab := ⟨zeroCap4,u,v,by simp [Chamber4,zeroCap4]⟩
def basic (u v : ℕ) : Slab := ⟨ray3,u,v,chamber4_ray3⟩
def panel (d w a b : ℕ) (hle : w ≤ d) : Slab := ⟨Slim.box d w,a,b,chamber_box hle⟩

structure Stock (p : Panel) : Prop where
  width : 2 ≤ p.w
  even : p.w = 2*(p.w/2)
  wide : p.w ≤ p.D
  left : 0 < p.a
  right : 0 < p.b

abbrev Stock.self (h : Stock p) := panel p.D p.w p.a p.b h.wide

lemma Stock.lead (h : Stock p) : leClass4 unitClass4 p.slot := by
  have := h.width
  have := h.wide
  have := h.left
  simp only [leClass4,leCap4,unitClass4,unitCap4]
  omega

def Stock.frame (h : Stock p) (r s t : Slab) : Bounds where
  c := ![p.slot,p.slot,r.cls,s.cls,t.cls]
  b := ![p.b,p.b,r.b,s.b,t.b]
  valid := by
    intro i
    fin_cases i
    · exact h.self.ch
    · exact h.self.ch
    · exact r.ch
    · exact s.ch
    · exact t.ch
  covers := coversCoords4_of_unit (i:=0) h.lead
  extra := ⟨0,h.right⟩

lemma Stock.pair (h : Stock p) (hh : Holds p R₀) (r s t : Slab) : twoRows R₀ (h.frame r s t) :=
  ⟨hh.size,hh.size⟩

lemma Stock.tri (h : Stock p) (hh : Holds p R₀) (s t : Slab) :
    threeRows R₀ (h.frame h.self s t) :=
  ⟨hh.size,hh.size,hh.size⟩

lemma Stock.quad (h : Stock p) (hh : Holds p R₀) (t : Slab) :
    fourRows R₀ (h.frame h.self h.self t) :=
  ⟨⟨hh.size,hh.size,hh.size⟩,hh.size⟩

lemma Stock.all (h : Stock p) (hh : Holds p R₀) :
    ∀ i, rows R₀ (h.frame h.self h.self h.self) i := by
  intro i
  fin_cases i <;> exact hh.size

lemma point_graph : Size (graph parameter) (point p7000 1).cls 1 := by
  have hpow : HasCap4 parameter (point p7000 1).cls :=
    hasCap4_mono (by simp [UClass4,point,leClass4,leCap4,scaleClass4,scaleCap4,zeroCap4])
      (hasCap4_pow hasCap4_X_3 _)
  unfold graph
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans ?_,fun j => ?_⟩
  · simp
  rw [Polynomial.coeff_sub,Polynomial.coeff_C,Polynomial.coeff_X]
  apply hasCap4_sub
  · split
    · exact hasCap4_C _ _
    · exact hasCap4_zero _
  · split
    · exact hpow
    · exact hasCap4_zero _

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteSlab7054

section RectMetricRouteArea7054

set_option maxHeartbeats 1900000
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

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel}

def prod5 (u v r s t : Slab) : ℤ :=
  (u.b:ℤ)*I4 v.cls r.cls s.cls t.cls +
  (v.b:ℤ)*I4 u.cls r.cls s.cls t.cls +
  (r.b:ℤ)*I4 u.cls v.cls s.cls t.cls +
  (s.b:ℤ)*I4 u.cls v.cls r.cls t.cls +
  (t.b:ℤ)*I4 u.cls v.cls r.cls s.cls

lemma Stock.area (h : Stock p) (r s t : Slab) :
    Ladder.area (h.frame r s t) = (prod5 h.self h.self r s t:ℚ) := by
  have he : volume (h.frame r s t).c (h.frame r s t).b =
      prod5 h.self h.self r s t := by
    unfold volume
    rw [Fin.sum_univ_five]
    let z := h.self.cls
    change (p.b:ℤ)*I4 t.cls z r.cls s.cls + (p.b:ℤ)*I4 z t.cls r.cls s.cls +
      (r.b:ℤ)*I4 z z t.cls s.cls + (s.b:ℤ)*I4 z z r.cls t.cls +
      (t.b:ℤ)*I4 z z r.cls s.cls = _
    rw [I4_symm01 t.cls z,I4_symm12 z t.cls r.cls s.cls,
        I4_symm23 z r.cls t.cls s.cls,I4_symm23 z z t.cls s.cls]
    rfl
  exact congrArg (Int.cast : ℤ → ℚ) he

def Panel.cr (p : Panel) := p.w/2
def Panel.triple (p : Panel) := 3*p.cr*p.cr*(2*p.D-p.w)
def Panel.square (p : Panel) := p.w*(2*p.D-p.w)
def Panel.mix (p : Panel) (d w : ℕ) :=
  2*d*p.cr*p.cr + (2*(p.D-p.w)+p.cr)*p.cr*w

lemma Stock.triple (h : Stock p) :
    M4 h.self.c h.self.c h.self.c = (p.triple:ℤ) := by
  rw [M4_diag]
  have hd := h.wide
  have he : (p.w:ℤ) = 2*(p.cr:ℤ) := by exact_mod_cast h.even
  change J4 (p.D,p.w,p.cr,p.w) = _
  simp only [J4,J4Z,Panel.triple,Nat.cast_mul,Nat.cast_sub (by omega : p.w ≤ 2*p.D)]
  push_cast
  rw [he]
  ring

lemma Stock.square (h : Stock p) :
    M4 h.self.c h.self.c ray3 = (p.square:ℤ) := by
  change M4 (p.D,p.w,p.cr,p.w) (p.D,p.w,p.cr,p.w) ray3 = _
  have hd := h.wide
  change _ = ((p.w * (2*p.D-p.w):ℕ):ℤ)
  rw [Nat.cast_mul,Nat.cast_sub (by omega : p.w ≤ 2*p.D)]
  unfold M4 M4Z cap4Z ray3
  push_cast
  ring

lemma Stock.cross (h : Stock p) (d w : ℕ) :
    M4 h.self.c h.self.c (Slim.box d w) = (p.mix d w:ℤ) := by
  have he : (p.w:ℤ) = 2*(p.cr:ℤ) := by exact_mod_cast h.even
  change M4 (p.D,p.w,p.cr,p.w) (p.D,p.w,p.cr,p.w) (d,w,w/2,w) = _
  simp only [M4,M4Z,cap4Z,Panel.mix,Nat.cast_mul,Nat.cast_add,Nat.cast_sub h.wide]
  push_cast
  rw [he]
  ring

lemma Stock.linear (h : Stock p) : M4 h.self.c ray3 ray3 = (p.D:ℤ) := by
  change M4 (p.D,p.w,p.cr,p.w) ray3 ray3 = _
  unfold M4 M4Z cap4Z ray3
  push_cast
  ring

lemma zero3 (L c : Cap4) : M4 L c zeroCap4 = 0 := by
  simp [M4,M4Z,cap4Z,zeroCap4]

lemma pure3 : M4 ray3 ray3 ray3 = 1 := by decide

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteArea7054

section RectMetricRoutePrism7054

set_option maxHeartbeats 2220000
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

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel}

lemma Stock.ab (h : Stock p) : h.self.a = p.a := rfl
lemma Stock.bb (h : Stock p) : h.self.b = p.b := rfl
lemma ab0 (i j : ℕ) : (point i j).a = i := rfl
lemma bb0 (i j : ℕ) : (point i j).b = j := rfl
lemma cb0 (i j : ℕ) : (point i j).c = zeroCap4 := rfl
lemma ab1 (i j : ℕ) : (basic i j).a = i := rfl
lemma bb1 (i j : ℕ) : (basic i j).b = j := rfl
lemma cb1 (i j : ℕ) : (basic i j).c = ray3 := rfl
lemma zero32 (L c : Cap4) : M4 L zeroCap4 c = 0 := by rw [M4_symm23,zero3]
lemma zero31 (L c : Cap4) : M4 zeroCap4 L c = 0 := by rw [M4_symm12,zero32]

def Panel.dual (p : Panel) := p.a + p.b*p7000
def Panel.horizon (p : Panel) := 2*p.a*p.b + 6*(p.a+p.b)*p.D + 6*p.square
def Panel.slice (p : Panel) (z : ℕ) := 2*(p.dual*p.D + z*p.square)
def Panel.trip (p : Panel) := 6*p.a*p.b*p.D
def Panel.tri (p : Panel) (s t : ℕ) :=
  p.trip + 6*(s*p.b+t*p.a)*p.square + 2*s*t*p.triple
def Panel.quad (p : Panel) (z : ℕ) :=
  12*z*p.a*p.b*p.square + 4*(p.a+p.b)*p.triple
def Panel.all (p : Panel) := 20*p.a*p.b*p.triple
def Panel.edition (p : Panel) (u v : ℕ) := (u*p.b+v*p.a)*p.triple
def Panel.prism (p : Panel) (d w a b u : ℕ) :=
  3*(p.a+p.b*u)*p.mix d w + (a+b*u)*p.triple

lemma Stock.sky_fee (h : Stock p)  :
    Ladder.area (h.frame (basic 1 1) (basic 1 1) (basic 1 1)) = (p.horizon:ℚ) := by
  rw [h.area]
  simp only [prod5,I4,h.ab,h.bb,ab1,bb1,cb1,h.linear,h.square,pure3]
  unfold Panel.horizon
  push_cast
  ring

lemma Stock.pair_fee (h : Stock p) (t : ℕ) :
    Ladder.area (h.frame (point p7000 1) (basic t 0) (basic t 0)) = (p.slice t:ℚ) := by
  rw [h.area]
  simp only [prod5,I4,h.ab,h.bb,ab0,bb0,cb0,ab1,bb1,cb1,h.linear,h.square,zero3,zero32,zero31]
  unfold Panel.slice Panel.dual
  push_cast
  ring

lemma Stock.triple_fee (h : Stock p) (i j : ℕ) :
    Ladder.area (h.frame h.self (basic i j) (basic i j)) = (p.tri i j:ℚ) := by
  rw [h.area]
  simp only [prod5,I4,h.ab,h.bb,ab1,bb1,cb1,h.linear,h.square,h.triple]
  unfold Panel.tri Panel.trip
  push_cast
  ring

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRoutePrism7054

section RectMetricRouteSums7054

set_option maxHeartbeats 2770000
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

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178827 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route
variable {p : Panel}

lemma Stock.quad_fee (h : Stock p)  :
    Ladder.area (h.frame h.self h.self (basic 1 1)) = (p.quad 1:ℚ) := by
  rw [h.area]
  simp only [prod5,I4,h.ab,h.bb,ab1,bb1,cb1,h.square,h.triple]
  unfold Panel.quad
  push_cast
  ring

lemma Stock.bare_fee (h : Stock p)  :
    Ladder.area (h.frame h.self h.self (point 1 1)) = (p.quad 0:ℚ) := by
  rw [h.area]
  simp only [prod5,I4,h.ab,h.bb,ab0,bb0,cb0,h.triple,zero3]
  unfold Panel.quad
  push_cast
  ring

lemma Stock.all_fee (h : Stock p)  :
    Ladder.area (h.frame h.self h.self h.self) = (p.all:ℚ) := by
  rw [h.area]
  simp only [prod5,I4,h.ab,h.bb,h.triple]
  unfold Panel.all
  push_cast
  ring


lemma Stock.cut_fee (h : Stock p) (i : ℕ) :
    Ladder.area (h.frame h.self (point i 1) (point 1 0)) = (p.triple:ℚ) := by
  rw [h.area]
  simp only [prod5,I4,h.ab,h.bb,ab0,bb0,cb0,h.triple,zero3]
  unfold Panel.triple
  push_cast
  ring

lemma Stock.prism_fee (h : Stock p) (i d w a b : ℕ) (hw : w ≤ d) :
    Ladder.area (h.frame h.self (point i 1) (panel d w a b hw)) = (p.prism d w a b i:ℚ) := by
  rw [h.area]
  simp only [prod5,I4,h.ab,h.bb,ab0,bb0,cb0,show (panel d w a b hw).a = a from rfl,show (panel d w a b hw).b = b from rfl,show (panel d w a b hw).c = Slim.box d w from rfl,h.cross,h.triple,zero3,zero32]
  unfold Panel.prism
  push_cast
  ring

lemma Stock.wind_fee (h : Stock p) (d w : ℕ) (hw : w ≤ d) :
    Ladder.area (h.frame h.self h.self (panel d w 0 0 hw)) = (12 * p.a * p.b * p.mix d w : ℚ) := by
  rw [h.area]
  simp only [prod5,I4,h.ab,h.bb,
    show (panel d w 0 0 hw).a = 0 from rfl,
    show (panel d w 0 0 hw).b = 0 from rfl,
    show (panel d w 0 0 hw).c = Slim.box d w from rfl,
    h.cross,h.triple]
  push_cast
  ring

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteSums7054
