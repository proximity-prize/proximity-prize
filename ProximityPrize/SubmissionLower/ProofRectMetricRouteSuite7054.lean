import ProximityPrize.SubmissionLower.ProofRectMetricRouteSlab7054

set_option autoImplicit false
set_option Elab.async false

section RectMetricRouteSuite7054

set_option maxHeartbeats 1600000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

structure Suite where
  p : Panel
  n : ℕ
  start : ℕ
  marks : ℕ
  extra : ℕ
  mu : ℕ
  w₂ : ℕ
  w₃ : ℕ
  col : ℕ
  eta : ℕ
  tail : ℕ
  thin : ℕ
  surface : Iso
  pillar : Iso
  D : ℕ
  W : ℕ
  df : ℕ
  dt : ℕ

abbrev index : ℕ := 1000000000000000
def Suite.volume3 (s : Suite) (j : ℕ) := (j+1)*(j+1-s.p.i)*(j+1-s.p.j)
def Suite.volume4 (s : Suite) := s.volume3 s.p.m * (s.p.m+1-s.n)
def Suite.num (s : Suite) (hi : ℕ) := s.surface.K hi*s.eta
def Suite.den (s : Suite) := 10000*s.w₃

structure BaseOK (s : Suite) : Prop where
  ep : 0 < s.p.e
  small : s.p.D+s.p.a+s.p.b < p7000
  order : s.p.i ≤ s.p.j
  late : s.p.j ≤ s.start
  fit : s.start+s.p.e*s.marks ≤ s.n
  step : s.n ≤ s.p.m
  ms : s.p.m < 4000
  ml : s.marks < p7000
  extra : s.n+s.p.e*s.extra ≤ s.p.m
  xl : s.extra < p7000
  kp : 0 < s.p.k
  kh : s.p.k ≤ 140
  kd : s.p.D ≤ (s.p.g+1)*s.p.k
  gp : s.p.g < p7000
  gw : s.p.w / 2 ≤ s.p.g
  gi : 2*((s.p.m-s.p.i)+1) ≤ s.p.g+1
  lp : s.p.l < p7000
  zw : s.p.z ≤ s.p.w
  lz : s.p.z ≤ s.p.l+s.p.l
  lj : 2*((s.p.m-s.p.j)+1) ≤ s.p.l+1
  wp : 2 ≤ s.p.w
  we : s.p.w = 2*(s.p.w/2)
  wd : s.p.w ≤ s.p.D
  ap : 0 < s.p.a
  bp : 0 < s.p.b

def BaseOK.run (s : Suite) : Bool :=
  ((((decide (0 < s.p.e) &&
    (decide (s.p.D+s.p.a+s.p.b < p7000) &&
    decide (s.p.i ≤ s.p.j))) &&
    (decide (s.p.j ≤ s.start) &&
    (decide (s.start+s.p.e*s.marks ≤ s.n) &&
    decide (s.n ≤ s.p.m)))) &&
    ((decide (s.p.m < 4000) &&
    (decide (s.marks < p7000) &&
    decide (s.n+s.p.e*s.extra ≤ s.p.m))) &&
    (decide (s.extra < p7000) &&
    (decide (0 < s.p.k) &&
    decide (s.p.k ≤ 140))))) &&
    (((decide (s.p.D ≤ (s.p.g+1)*s.p.k) &&
    (decide (s.p.g < p7000) &&
    decide (s.p.w / 2 ≤ s.p.g))) &&
    (decide (2*((s.p.m-s.p.i)+1) ≤ s.p.g+1) &&
    (decide (s.p.l < p7000) &&
    decide (s.p.z ≤ s.p.w)))) &&
    ((decide (s.p.z ≤ s.p.l+s.p.l) &&
    (decide (2*((s.p.m-s.p.j)+1) ≤ s.p.l+1) &&
    decide (2 ≤ s.p.w))) &&
    ((decide (s.p.w = 2*(s.p.w/2)) &&
    decide (s.p.w ≤ s.p.D)) &&
    (decide (0 < s.p.a) &&
    decide (0 < s.p.b))))))

lemma BaseOK.ok (s : Suite) (h : BaseOK.run s = true) : BaseOK s := by
  simp only [BaseOK.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ep,⟨small,order⟩⟩,⟨late,⟨fit,step⟩⟩⟩,⟨⟨ms,⟨ml,extra⟩⟩,⟨xl,⟨kp,kh⟩⟩⟩⟩,⟨⟨⟨kd,⟨gp,gw⟩⟩,⟨gi,⟨lp,zw⟩⟩⟩,⟨⟨lz,⟨lj,wp⟩⟩,⟨⟨we,wd⟩,⟨ap,bp⟩⟩⟩⟩⟩ := h
  exact ⟨ep,small,order,late,fit,step,ms,ml,extra,xl,kp,kh,kd,gp,gw,gi,lp,zw,lz,lj,wp,we,wd,ap,bp⟩

structure RateList (s : Suite) : Prop where
  gate : 10001*s.p.e*s.p.e*s.mu ≤ 10000*s.volume3 s.start
  short : s.p.tri 0 index < s.mu*(p7000*(2*index))
  wide : 0 < s.w₂
  sl : 10001*s.w₂ ≤ 10000*((s.p.j+1)*(s.p.j+1-s.p.i))
  trim : s.p.slice index ≤ s.w₂*(2*index*140)
  clear : s.p.horizon < s.w₂*p7000
  side : 10001*s.p.e*s.p.e*s.col ≤ 10000*s.volume3 s.n
  space : s.p.tri 0 0 < s.col*p7000
  ceiling : 10001*s.p.e*s.w₃ ≤ 10000*s.volume3 s.n
  tailp : 0 < s.tail
  last : 10001*s.p.e*s.p.e*s.p.e*s.tail ≤ 10000*s.volume4
  thinp : 0 < s.thin
  thin : 10001*s.p.e*s.p.e*s.p.e*s.p.e*s.thin ≤ 10000*s.volume4
  total : 10001*s.p.e*s.p.e*s.eta ≤ 10000*s.volume4
  wind : s.p.quad 0 < s.eta*p7000
  etap : 0 < s.eta
  rescue : s.eta ≤ s.w₃*(s.extra+1)

def RateList.run (s : Suite) : Bool :=
  ((((decide (10001*s.p.e*s.p.e*s.mu ≤ 10000*s.volume3 s.start) &&
    decide (s.p.tri 0 index < s.mu*(p7000*(2*index)))) &&
    (decide (0 < s.w₂) &&
    decide (10001*s.w₂ ≤ 10000*((s.p.j+1)*(s.p.j+1-s.p.i))))) &&
    ((decide (s.p.slice index ≤ s.w₂*(2*index*140)) &&
    decide (s.p.horizon < s.w₂*p7000)) &&
    (decide (10001*s.p.e*s.p.e*s.col ≤ 10000*s.volume3 s.n) &&
    decide (s.p.tri 0 0 < s.col*p7000)))) &&
    (((decide (10001*s.p.e*s.w₃ ≤ 10000*s.volume3 s.n) &&
    decide (0 < s.tail)) &&
    (decide (10001*s.p.e*s.p.e*s.p.e*s.tail ≤ 10000*s.volume4) &&
    decide (0 < s.thin))) &&
    ((decide (10001*s.p.e*s.p.e*s.p.e*s.p.e*s.thin ≤ 10000*s.volume4) &&
    decide (10001*s.p.e*s.p.e*s.eta ≤ 10000*s.volume4)) &&
    (decide (s.p.quad 0 < s.eta*p7000) &&
    (decide (0 < s.eta) &&
    decide (s.eta ≤ s.w₃*(s.extra+1)))))))

lemma RateList.ok (s : Suite) (h : RateList.run s = true) : RateList s := by
  simp only [RateList.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨gate,short⟩,⟨wide,sl⟩⟩,⟨⟨trim,clear⟩,⟨side,space⟩⟩⟩,⟨⟨⟨ceiling,tailp⟩,⟨last,thinp⟩⟩,⟨⟨thin,total⟩,⟨wind,⟨etap,rescue⟩⟩⟩⟩⟩ := h
  exact ⟨gate,short,wide,sl,trim,clear,side,space,ceiling,tailp,last,thinp,thin,total,wind,etap,rescue⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteSuite7054

section RectMetricRouteSound7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

def box3 (d : ℕ) := (d+3)*(d+2)*(d+1)

lemma box3.eq (d : ℕ) : box3 d = 6*(d+3).choose 3 := by
  rw [show 6 = Nat.factorial 3 by decide,← Nat.descFactorial_eq_factorial_mul_choose]
  simp [box3,Nat.descFactorial,mul_assoc]
  ring


structure Sound (s : Suite) (hi : ℕ) : Prop where
  base : BaseOK s
  fees : RateList s
  main : IsoOK s.p hi s.w₃ s.marks s.surface
  col : IsoOK s.p hi s.col s.marks s.pillar
  big : s.W ≤ s.D
  reach : s.p.D ≤ s.D
  width : s.p.w ≤ s.W
  even : s.W = 2*(s.W/2)
  d : s.num hi*s.surface.D ≤ s.den*s.D
  w : s.num hi*s.surface.W ≤ s.den*s.W
  a : s.num hi ≤ s.den*s.p.a
  fpos : 0 < s.df
  fhi : s.df < p7000
  tpos : 0 < s.dt
  thi : s.dt < p7000
  tlim : 542000*s.dt ≤ p7000
  ample : 6*(s.dt*s.p.quad 1+p7000*s.thin) < box3 s.dt*(p7000*s.thin)
  flex : 6*(s.df*s.p.tri index 0+s.col*(2*index)) < box3 s.df*(s.col*(2*index))

def Sound.run (s : Suite) (hi : ℕ) : Bool :=
  ((((BaseOK.run s &&
    RateList.run s) &&
    (IsoOK.run s.p hi s.w₃ s.marks s.surface &&
    IsoOK.run s.p hi s.col s.marks s.pillar)) &&
    ((decide (s.W ≤ s.D) &&
    decide (s.p.D ≤ s.D)) &&
    (decide (s.p.w ≤ s.W) &&
    (decide (s.W = 2*(s.W/2)) &&
    decide (s.num hi*s.surface.D ≤ s.den*s.D))))) &&
    (((decide (s.num hi*s.surface.W ≤ s.den*s.W) &&
    decide (s.num hi ≤ s.den*s.p.a)) &&
    (decide (0 < s.df) &&
    decide (s.df < p7000))) &&
    ((decide (0 < s.dt) &&
    decide (s.dt < p7000)) &&
    (decide (542000*s.dt ≤ p7000) &&
    (decide (6*(s.dt*s.p.quad 1+p7000*s.thin) < box3 s.dt*(p7000*s.thin)) &&
    decide (6*(s.df*s.p.tri index 0+s.col*(2*index)) < box3 s.df*(s.col*(2*index))))))))

lemma Sound.ok (s : Suite) (hi : ℕ) (h : Sound.run s hi = true) : Sound s hi := by
  simp only [Sound.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨base,fees⟩,⟨main,col⟩⟩,⟨⟨big,reach⟩,⟨width,⟨even,d⟩⟩⟩⟩,⟨⟨⟨w,a⟩,⟨fpos,fhi⟩⟩,⟨⟨tpos,thi⟩,⟨tlim,⟨ample,flex⟩⟩⟩⟩⟩ := h
  exact ⟨BaseOK.ok _ base,RateList.ok _ fees,IsoOK.ok _ _ _ _ _ main,IsoOK.ok _ _ _ _ _ col,big,reach,width,even,d,w,a,fpos,fhi,tpos,thi,tlim,ample,flex⟩

lemma BaseOK.stock (h : BaseOK s) : Stock s.p := ⟨h.wp,h.we,h.wd,h.ap,h.bp⟩
lemma BaseOK.sn (h : BaseOK s) : s.start ≤ s.n := (Nat.le_add_right _ _).trans h.fit
lemma BaseOK.jn (h : BaseOK s) : s.p.j ≤ s.n := h.late.trans h.sn
lemma BaseOK.good (h : BaseOK s) : Good s.p :=
  ⟨h.ep,h.small,h.order,h.jn.trans h.step,(h.jn.trans h.step).trans_lt h.ms,
   h.kp,h.kh,h.kd,h.gp,h.gw,h.gi,h.lp,h.zw,h.lz,h.lj⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteSound7054

section RectMetricRouteGuards7054

set_option maxHeartbeats 1750000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

abbrev Sound.stock (u : Sound s hi) := u.base.stock
abbrev Stock.ray (x : Stock p) (i j : ℕ) := x.frame x.self (basic i j) (basic i j)
abbrev Stock.post (x : Stock p) (i : ℕ) :=
  x.frame (point p7000 1) (basic i 0) (basic i 0)
abbrev Stock.sky (x : Stock p) := x.frame (basic 1 1) (basic 1 1) (basic 1 1)

lemma Stock.ends (x : Stock p) (i j : ℕ) :
    ∀ k ∈ ({3,4} : Finset (Fin 5)), (x.ray i j).c k = (ray3,i) ∧
      (x.ray i j).b k = j := by
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl <;> exact ⟨rfl,rfl⟩

def Sound.wall (u : Sound s hi) (h : Holds s.p R₀) :
    Wall R₀ s.p.m s.p.e s.p.i s.p.j s.start := by
  have hb := u.base
  refine ⟨u.stock.ray 0 index,index,s.mu,hb.order.trans hb.late,hb.late,hb.sn.trans hb.step,
    (hb.sn.trans hb.step).trans_lt hb.ms,hb.ep,h.strong,u.stock.tri h _ _,
    u.stock.ends _ _,u.fees.gate,?_⟩
  rw [Stock.ray,u.stock.triple_fee]
  exact_mod_cast u.fees.short

lemma Sound.slice (u : Sound s hi) (h : Holds s.p R₀) :
    SliceBudget R₀ (u.stock.post 1) (u.stock.post index) u.stock.sky s.w₂ index := by
  have ht : 0 < index := by decide
  refine ⟨⟨u.stock.pair h _ _ _,⟨u.stock.lead,rfl,rfl,rfl,rfl⟩,point_graph⟩,
    ⟨u.stock.pair h _ _ _,⟨u.stock.lead,?_,?_,rfl,rfl⟩,point_graph⟩,?_,
    u.stock.pair h _ _ _,u.fees.wide,ht,?_,?_⟩
  · change (ray3,index) = yard index
    simp [yard,addClass4,scaleClass4,J0Class4,ray3,addCap4,scaleCap4,UClass4]
  · change (ray3,index) = yard index
    simp [yard,addClass4,scaleClass4,J0Class4,ray3,addCap4,scaleCap4,UClass4]
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  · rw [Stock.post,u.stock.pair_fee]
    exact_mod_cast u.fees.trim
  rw [Stock.sky,u.stock.sky_fee]
  exact_mod_cast u.fees.clear

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteGuards7054

section RectMetricRouteBooks7054

set_option maxHeartbeats 2150000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

def Sound.one (u : Sound s hi) : Ledger :=
  ⟨u.stock.ray 1 1,1,1,by decide,by norm_num⟩

def Sound.flat (u : Sound s hi) : Ledger :=
  ⟨u.stock.ray index 0,s.col,542000*s.df/(2*index:ℚ),u.col.pos,by positivity⟩

def Sound.shared (u : Sound s hi) : Ledger :=
  ⟨u.stock.frame u.stock.self (point p7000 1) (panel s.D s.W s.p.a s.p.b u.big),
    s.w₃,(s.w₃:ℚ)/s.eta,u.main.pos,by positivity⟩

def Sound.thin (u : Sound s hi) : Ledger :=
  ⟨u.stock.frame u.stock.self u.stock.self (basic 1 1),s.thin,1,u.fees.thinp,by norm_num⟩

def Sound.endFee (u : Sound s hi) : Ledger :=
  ⟨u.stock.frame u.stock.self u.stock.self (point 1 1),s.eta,1,u.fees.etap,by norm_num⟩

def Sound.tables (u : Sound s hi) : Tables :=
  ⟨⟨u.one,u.flat,u.col.original u.stock 0,u.shared⟩,u.thin,u.endFee,
    u.stock.frame u.stock.self u.stock.self u.stock.self⟩

lemma Sound.fourth (u : Sound s hi) (h : Holds s.p R₀) : rows R₀ u.shared.D 4 := by
  intro j f hf
  exact (h.size j f hf).mono
    ⟨⟨u.reach,u.width,Nat.div_le_div_right u.width,u.width⟩,le_rfl⟩ le_rfl

lemma Sound.ex_scale (u : Sound s hi) :
    leClass4 (scaleClass4 (s.num hi) ((u.main.original u.stock p7000).D.c 4))
      (scaleClass4 s.den (u.shared.D.c 4)) := by
  change leClass4 (scaleClass4 _ (s.surface.big,1))
    (scaleClass4 _ (Slim.box s.D s.W,s.p.a))
  simp only [scaleClass4,scaleCap4,leClass4,leCap4,Iso.big,Slim.box,mul_one]
  refine ⟨⟨u.d,u.w,?_,u.w⟩,u.a⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [mul_left_comm,mul_left_comm 2 s.den,←u.even]
  exact (Nat.mul_le_mul_left _ (Nat.mul_div_le s.surface.W 2)).trans u.w

def Sound.exchange (u : Sound s hi) :
    Exchange (u.main.original u.stock p7000).D u.shared.D
      (u.main.original u.stock p7000).rate u.shared.rate := by
  have hw := u.main.pos
  have he := u.fees.etap
  refine ⟨s.num hi,s.den,u.stock.lead,u.ex_scale,Nat.mul_pos (by decide) hw,u.shared.nn,?_⟩
  change (↑(10000*s.w₃:ℕ):ℚ)*(s.surface.K hi/10000:ℚ) ≤
    (↑(s.surface.K hi*s.eta):ℚ)*(s.w₃/s.eta:ℚ)
  push_cast
  field_simp
  exact le_rfl

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteBooks7054

section RectMetricRouteScale7054

set_option maxHeartbeats 1800000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

open Koala7000.StaticDiff (Cstat b7000)

lemma box3.test {V W : ℕ} (h : 6*(d*V+W) < box3 d * W) :
    d*(V:ℚ)+W < ((d+3).choose 3:ℚ)*W := by
  rw [box3.eq,mul_assoc] at h
  exact_mod_cast Nat.lt_of_mul_lt_mul_left h

lemma Sound.zone (u : Sound s hi) (hm : RangeOK M) :
    FlatRate M u.flat index s.df := by
  refine ⟨?_,u.fhi,⟨u.fpos,by decide⟩,?_,u.stock.ends _ _⟩
  · change s.df * area (u.stock.ray index 0) + weight index s.col <
      ((s.df+3).choose 3:ℚ) * weight index s.col
    rw [Stock.ray,u.stock.triple_fee]
    have hh := box3.test u.flex
    push_cast at hh
    exact hh
  change (Cstat (b7000+M.overhead.toNat):ℚ)*s.df ≤
    (542000*s.df/(2*index:ℚ))*(2*index:ℚ)
  rw [div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast constant_le hm) (Nat.cast_nonneg _)

lemma Sound.survey (u : Sound s hi) (hm : RangeOK M) :
    ScaledCeiling u.thin.D M s.dt s.thin := by
  refine ⟨⟨rfl,rfl⟩,u.tpos,u.thi,?_,?_⟩
  · change s.dt * (area (u.stock.frame u.stock.self u.stock.self (basic 1 1)) / s.thin)
        + p7000 < ((s.dt+3).choose 3:ℚ)*p7000
    rw [u.stock.quad_fee,←mul_div_assoc,div_add' _ _ _ (by exact_mod_cast u.fees.thinp.ne'),
      div_lt_iff₀ (by exact_mod_cast u.fees.thinp),mul_assoc]
    have hh := box3.test u.ample
    push_cast at hh
    exact hh
  exact_mod_cast (Nat.mul_le_mul_right s.dt (constant_le hm)).trans u.tlim

def Sound.main_metric (u : Sound s hi) (h : Holds s.p R₀) (hm : M.overhead.toNat ≤ hi) :
    SharedMetric R₀ M u.shared s.p.m s.p.e s.n s.p.i s.p.j :=
  ⟨u.main.original u.stock p7000,u.main.metric u.stock h hm u.base.step u.base.ml
      (u.wall h) u.base.fit,rfl,u.stock.tri h _ _,u.fourth h,u.exchange,point_graph⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteScale7054

section RectMetricRouteBundle7054

set_option maxHeartbeats 2290000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

def Sound.portfolio (u : Sound s hi) (h : Holds s.p R₀)
    (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    Portfolio R₀ M u.tables.B s.p.m s.p.e s.n s.p.i s.p.j := by
  refine ⟨u.stock.tri h _ _,u.stock.tri h _ _,u.stock.ray 0 0,u.stock.tri h _ _,
    u.stock.ends _ _,?_,u.stock.ends _ _,rfl,le_rfl,index,s.df,u.zone hm,
    u.col.column u.stock h hs u.base.step u.base.ml (u.wall h) u.base.fit,
    u.main_metric h hs,u.fees.side,?_,?_⟩
  · change area (u.stock.ray 0 0) < (s.col:ℚ)*p7000
    rw [Stock.ray,u.stock.triple_fee]
    exact_mod_cast u.fees.space
  · intro j f hf
    exact (h.size j f hf).deg.trans_lt (lt_of_le_of_lt (Nat.le_add_left _ _) u.base.small)
  intro j f hf
  exact (box_total (h.size j f hf)).trans_lt u.base.small

def Sound.book (u : Sound s hi) (h : Holds s.p R₀)
    (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    JointBook R₀ M u.tables s.p.m s.p.e s.n s.p.i s.p.j := by
  refine ⟨u.portfolio h hm hs,u.stock.quad h _,s.dt,u.survey hm,u.fees.thin,rfl,?_,
    u.endFee.D,u.stock.quad h _,⟨rfl,rfl⟩,?_,u.stock.all h⟩
  · change 1 ≤ ((s.w₃:ℚ)/s.eta)/s.w₃*s.eta
    have hw := u.main.pos
    have he := u.fees.etap
    field_simp
    exact le_rfl
  change area (u.stock.frame u.stock.self u.stock.self (point 1 1)) < (s.eta:ℚ)*p7000
  rw [u.stock.bare_fee]
  exact_mod_cast u.fees.wind

def Sound.cap (u : Sound s hi) (h : Holds s.p R₀) :
    RingCap R₀ s.p.e s.p.m s.n s.p.i s.p.j u.tables :=
  ⟨u.base.ms,u.base.ep,u.base.order.trans u.base.jn,u.base.jn,u.base.step,u.fees.side,
    s.tail,u.fees.tailp,u.fees.last,u.fees.ceiling,u.fees.total,h.strong⟩

def Sound.save (u : Sound s hi) (h : Holds s.p R₀) :
    Rescue R₀ u.shared.D u.shared.rate s.p.m s.p.e s.n := by
  refine ⟨s.extra,u.base.ep,u.base.extra,u.base.xl,?_,u.fourth h⟩
  change 1 ≤ (s.w₃:ℚ)/s.eta*(s.extra+1:ℚ)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast u.fees.etap),one_mul]
  exact_mod_cast u.fees.rescue

def Sound.schema (u : Sound s hi) (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    Schema s.p M :=
  ⟨u.tables,s.n,s.tail,fun _ h => u.book h hm hs,fun _ h => u.cap h,
    fun _ h => u.save h,fun _ _ => rfl,u.stock.post 1,u.stock.post index,u.stock.sky,
    s.w₂,index,u.fees.sl,fun _ h => u.slice h⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteBundle7054

section RectMetricRouteCharge7054

set_option maxHeartbeats 1800000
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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

def up (n d : ℕ) := n/d + 1

lemma up_bound (n : ℕ) (h : 0 < d) : (n:ℚ)/d ≤ up n d := by
  have ht : n < (n/d+1)*d := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
  apply (div_le_iff₀ (Nat.cast_pos.mpr h)).mpr
  exact_mod_cast ht.le

def Panel.hyp (p : Panel) := up (20*p.k*(p.a+p.b*p7000)+p.D) (p.i+1)
def Suite.plane (s : Suite) := up (2774*s.p.slice 1+s.p.horizon) s.w₂
def Suite.flat (s : Suite) := up (542000*s.df*s.p.tri index 0) (2*index*s.col)
def Suite.column (s : Suite) (hi : ℕ) :=
  up (s.pillar.K hi*s.p.prism s.pillar.D s.pillar.W 1 0 0) (10000*s.col)
def Suite.shared (s : Suite) := up (s.p.prism s.D s.W s.p.a s.p.b p7000) s.eta

def Suite.charge (s : Suite) (hi : ℕ) :=
  s.p.hyp+s.plane + (s.p.tri 1 1 + (s.flat + (s.column hi + s.shared)) +
    (up (s.p.quad 1) s.thin + up s.p.all s.tail))

lemma cost_mul (a b : ℕ) (hd : 0 < d) (hw : 0 < w) :
    (a:ℚ)/d*b/w ≤ up (a*b) (d*w) := by
  apply le_trans _ (up_bound (a*b) (Nat.mul_pos hd hw))
  rw [div_mul_eq_mul_div,div_div, Nat.cast_mul,Nat.cast_mul]

lemma Sound.flat_cost (u : Sound s hi) : u.flat.total ≤ s.flat := by
  change 542000*(s.df:ℚ)/(2*index:ℚ) * area (u.stock.ray index 0) / s.col ≤ _
  rw [Stock.ray,u.stock.triple_fee]
  exact_mod_cast cost_mul (542000*s.df) (s.p.tri index 0) (by decide : 0 < 2*index) u.col.pos

lemma Sound.column_cost (u : Sound s hi) :
    (u.col.original u.stock 0).total ≤ s.column hi := by
  change (s.pillar.K hi:ℚ)/10000 * area (u.stock.frame u.stock.self (point 0 1)
    (panel s.pillar.D s.pillar.W 1 0 u.col.box)) / s.col ≤ _
  rw [u.stock.prism_fee]
  exact_mod_cast cost_mul (s.pillar.K hi) (s.p.prism s.pillar.D s.pillar.W 1 0 0)
    (by decide : 0 < 10000) u.col.pos


lemma Sound.shared_cost (u : Sound s hi) : u.shared.total ≤ s.shared := by
  change (s.w₃:ℚ)/s.eta * area (u.stock.frame u.stock.self (point p7000 1)
      (panel s.D s.W s.p.a s.p.b u.big)) / s.w₃ ≤ _
  rw [u.stock.prism_fee,div_mul_eq_mul_div,mul_comm (↑s.w₃:ℚ),mul_div_right_comm,
    mul_div_cancel_right₀ _ (by exact_mod_cast u.main.pos.ne')]
  exact up_bound _ u.fees.etap

lemma Sound.once (u : Sound s hi) : u.one.total = (s.p.tri 1 1:ℚ) := by
  change 1 * area (u.stock.ray 1 1) / 1 = _
  rw [Stock.ray,u.stock.triple_fee,one_mul,div_one]

lemma Sound.last_two (u : Sound s hi) : u.thin.total + area u.tables.last/s.tail ≤
    (up (s.p.quad 1) s.thin:ℚ) + up s.p.all s.tail := by
  change 1 * area (u.stock.frame u.stock.self u.stock.self (basic 1 1))/s.thin +
    area (u.stock.frame u.stock.self u.stock.self u.stock.self)/s.tail ≤ _
  rw [one_mul,u.stock.quad_fee,u.stock.all_fee]
  exact add_le_add (up_bound _ u.fees.thinp) (up_bound _ u.fees.tailp)

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteCharge7054

section RectMetricRouteSum7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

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

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

lemma Sound.plane_cost (u : Sound s hi) (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    (u.schema hm hs).plane ≤ s.plane := by
  change (2774 * area (u.stock.post 1)+area u.stock.sky)/s.w₂ ≤ _
  rw [Stock.post,Stock.sky,u.stock.pair_fee,u.stock.sky_fee]
  exact_mod_cast up_bound (2774*s.p.slice 1+s.p.horizon) u.fees.wide

lemma Panel.price_le (p : Panel) : p.price ≤ p.hyp := by
  unfold Panel.price Panel.hyp
  exact_mod_cast up_bound _ (Nat.succ_pos p.i)

lemma Sound.bound (u : Sound s hi) (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    (u.schema hm hs).total ≤ s.charge hi := by
  simp only [Suite.charge,Nat.cast_add]
  exact add_le_add (add_le_add s.p.price_le (u.plane_cost hm hs))
    (add_le_add (add_le_add (le_of_eq u.once)
      (add_le_add u.flat_cost (add_le_add u.column_cost u.shared_cost))) u.last_two)

def Sound.bid (u : Sound s hi) (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi)
    (hv : Views M F s.p) (ht : Fits s.p c L a₀ b₀ t v) :
    Bid M F c L a₀ b₀ s.p.e t v (s.charge hi) :=
  ⟨s.p,rfl,u.base.good,ht,hv,u.schema hm hs,u.bound hm hs⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteSum7054
