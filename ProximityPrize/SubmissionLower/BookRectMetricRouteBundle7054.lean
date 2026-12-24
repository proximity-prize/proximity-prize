import ProximityPrize.SubmissionLower.BookRectMetricRouteIso7054

set_option autoImplicit false
set_option Elab.async false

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

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

def Sound.portfolio (u : Sound s hi) (h : Holds s.p R₀)
    (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    Portfolio R₀ M u.tables.B s.p.m s.p.e s.n s.n2 s.p.i s.p.j := by
  refine ⟨u.stock.tri h _ _,u.stock.tri h _ _,u.stock.ray 0 0,u.stock.tri h _ _,
    u.stock.ends _ _,?_,u.stock.ends _ _,rfl,le_rfl,index,s.df,u.zone hm,
    u.col.column u.stock h hs u.base.step u.base.mlCol (u.wall h) u.base.fitCol,
    u.main_metric h hs,u.base.sn,u.fees.side,?_,?_⟩
  · change area (u.stock.ray 0 0) < (s.col:ℚ)*p7000
    rw [Stock.ray,u.stock.triple_fee]
    exact_mod_cast u.fees.space
  · intro j f hf
    exact (h.size j f hf).deg.trans_lt (lt_of_le_of_lt (Nat.le_add_left _ _) u.base.small)
  intro j f hf
  exact (box_total (h.size j f hf)).trans_lt u.base.small

def Sound.book (u : Sound s hi) (h : Holds s.p R₀)
    (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    JointBook R₀ M u.tables s.p.m s.p.e s.n s.n2 s.p.i s.p.j := by
  refine ⟨u.portfolio h hm hs,u.stock.quad h _,s.dt,u.survey hm,u.fees.thin,rfl,?_,
    u.windCap,u.stock.quad h _,⟨rfl,rfl⟩,u.endFee_rows h,u.wind_ok hs,u.stock.all h⟩
  change 1 ≤ ((s.w₃:ℚ)/s.eta)/s.w₃ * (u.endFee.w : ℚ)
  rw [u.endFee_w]
  have hw := u.main.pos
  have he := u.fees.etap
  field_simp
  exact le_rfl

def Sound.cap (u : Sound s hi) (h : Holds s.p R₀) :
    RingCap R₀ s.p.e s.p.m s.n s.p.i s.p.j u.tables :=
  ⟨u.base.ms,u.base.ep,u.base.order.trans u.base.jn,u.base.jn,u.base.step,u.fees.side,
    s.tail,u.fees.tailp,u.fees.last,u.fees.ceiling,by rw [Sound.tables,u.endFee_w]; exact u.fees.total,h.strong⟩

def Sound.save (u : Sound s hi) (h : Holds s.p R₀) :
    Rescue R₀ u.shared.D u.shared.rate s.p.m s.p.e s.n2 := by
  refine ⟨s.extra,u.base.ep,u.base.extra,u.base.xl,?_,u.fourth h⟩
  change 1 ≤ (s.w₃:ℚ)/s.eta*(s.extra+1:ℚ)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast u.fees.etap),one_mul]
  exact_mod_cast u.fees.rescue

def Sound.schema (u : Sound s hi) (hm : RangeOK M) (hs : M.overhead.toNat ≤ hi) :
    Schema s.p M :=
  ⟨u.tables,s.n,s.n2,s.tail,fun _ h => u.book h hm hs,fun _ h => u.cap h,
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
def Suite.windCost (s : Suite) (hi : ℕ) :=
  if s.dmax = 0 then 0
  else up (s.windK hi * (12 * s.p.a * s.p.b * s.p.mix s.windL s.windL)) (10000 * s.eta)

def Suite.charge (s : Suite) (hi : ℕ) :=
  s.p.hyp+s.plane + (s.p.tri 1 1 + (s.flat + (s.column hi + s.shared)) +
    (up (s.p.quad 1) s.thin + (s.windCost hi + up s.p.all s.tail)))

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

lemma Sound.wind_cost (u : Sound s hi) : u.endFee.total ≤ s.windCost hi := by
  unfold Sound.endFee Sound.endSlab Suite.windCost Ledger.total
  dsimp only
  split
  · simp
  · rw [u.stock.wind_fee]
    exact_mod_cast cost_mul (s.windK hi) (12 * s.p.a * s.p.b * s.p.mix s.windL s.windL)
      (by decide : 0 < 10000) u.fees.etap

lemma Sound.last_two (u : Sound s hi) :
    u.thin.total + (u.endFee.total + area u.tables.last/s.tail) ≤
    (up (s.p.quad 1) s.thin:ℚ) + ((s.windCost hi : ℚ) + up s.p.all s.tail) := by
  refine add_le_add ?_ (add_le_add u.wind_cost ?_)
  · change 1 * area (u.stock.frame u.stock.self u.stock.self (basic 1 1))/s.thin ≤ _
    rw [one_mul,u.stock.quad_fee]
    exact up_bound _ u.fees.thinp
  · change area (u.stock.frame u.stock.self u.stock.self u.stock.self)/s.tail ≤ _
    rw [u.stock.all_fee]
    exact up_bound _ u.fees.tailp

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
