import ProximityPrize.SubmissionLower.ProofFullClearLine7054

set_option autoImplicit false
set_option Elab.async false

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

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteSums7054

section RectMetricRouteLattice7054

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

lemma sum_line (a b : ℤ) (m : ℕ) : 2*(∑ i ∈ range m, (a-b*i)) =
    m*(2*a-b*((m:ℤ)-1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

def points (d w : ℕ) := (w/2+1)*(w+1-w/2)*(2*d+2-w)

lemma layer (hw : w ≤ d) (hi : i ≤ w/2) :
    2*(∑ j ∈ range (min (w-i) (w-2*i)+1), ((d-j-i+1:ℕ):ℤ)) =
    ((w:ℤ)+1-2*i)*(2*d+2-w) := by
  have ht : w-2*i ≤ w-i := by omega
  rw [min_eq_right ht]
  have he (j) (hj : j ∈ range (w-2*i+1)) :
      ((d-j-i+1:ℕ):ℤ) = ((d:ℤ)+1-i)-1*j := by
    have h₁ := mem_range.mp hj
    omega
  rw [sum_congr rfl he,sum_line,Nat.cast_add,Nat.cast_sub (by omega : 2*i ≤ w)]
  push_cast
  ring

lemma twice_count (hw : w ≤ d) : 2*Slim.count (Slim.box d w) = points d w := by
  apply Nat.cast_injective (R:=ℤ)
  unfold Slim.count Slim.box count4 points
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : w/2 ≤ w+1),
    Nat.cast_sub (by omega : w ≤ 2*d+2)]
  rw [mul_sum]
  have hh (i) (hi : i ∈ range (w/2+1)) := layer hw (show i ≤ w/2 by
    exact Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_congr rfl hh,←sum_mul]
  have ha := sum_line ((w:ℤ)+1) 2 (w/2+1)
  push_cast at ha ⊢
  congr 1
  linarith only [ha]

def roomy (d w a n : ℕ) :=
  2*n+max (points (d-a-1) w) (points d (w-1)) < points d w

lemma roomy.eq (h : roomy d w a n) (hd : w+a+1 ≤ d) :
    n + max (Slim.count (Slim.box (d-a-1) w)) (Slim.count (Slim.box d (w-1))) <
      Slim.count (Slim.box d w) := by
  unfold roomy at h
  rw [←twice_count (by omega : w ≤ d-a-1),←twice_count (by omega : w-1 ≤ d),
    ←twice_count (by omega : w ≤ d)] at h
  omega

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteLattice7054

section RectMetricRouteIso7054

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

structure Iso where
  n : ℕ
  j : ℕ
  deg : ℕ
  g : ℕ
  k : ℕ
  i : ℕ
  u : ℕ
  d : ℕ
  w : ℕ
  a : ℕ
  D : ℕ
  W : ℕ

def Iso.block (z : Iso) : Cap4 := (z.j,2,1,2)
def Iso.small (z : Iso) := scaleCap4 z.g z.block
def Iso.big (z : Iso) := Slim.box z.D z.W
def Iso.lam (z : Iso) (hi : ℕ) := lamMode1 178914 (131071+hi) z.big
def Iso.K (z : Iso) (hi : ℕ) := Kcost1 178914 (131071+hi) z.big

structure IsoOK (p : Panel) (hi w r : ℕ) (z : Iso) : Prop where
  large : 2 ≤ z.j
  dCap : p.D ≤ z.deg*z.j
  wCap : p.w ≤ 2*z.deg
  step : z.k ≤ z.g
  bound : 2*z.n+(z.k+1)*(z.k+1) < (z.k+1)*(2*z.g+3)
  gain : 2*z.deg+(r+1)*z.k < (r+1)*(2*z.g+3)
  deg : 64 ≤ z.D
  width : 2 ≤ z.W
  box : z.W ≤ z.D
  low : z.a ≤ 64
  first : z.u ≤ z.i
  second : z.w + z.a + 1 ≤ z.d
  co : 2*z.n < points z.i z.u
  inc : 2*z.n+max (points (z.d-z.a-1) z.w) (points z.d (z.w-1)) < points z.d z.w
  xfit : z.i+z.d+z.g*z.j ≤ z.D+3
  yfit : z.u+z.w+z.g*2 ≤ z.W+2
  zfit : z.u/2+z.w/2+z.g ≤ z.W/2+1
  guard : 1000*z.lam hi < 129*p7000
  size : z.n < p7000
  coast : p.triple ≤ w*z.n
  pos : 0 < w

def IsoOK.run (p : Panel) (hi w r : ℕ) (z : Iso) : Bool :=
  ((((decide (2 ≤ z.j) &&
    decide (p.D ≤ z.deg*z.j)) &&
    (decide (p.w ≤ 2*z.deg) &&
    (decide (z.k ≤ z.g) &&
    decide (2*z.n+(z.k+1)*(z.k+1) < (z.k+1)*(2*z.g+3))))) &&
    ((decide (2*z.deg+(r+1)*z.k < (r+1)*(2*z.g+3)) &&
    decide (64 ≤ z.D)) &&
    (decide (2 ≤ z.W) &&
    (decide (z.W ≤ z.D) &&
    decide (z.a ≤ 64))))) &&
    (((decide (z.u ≤ z.i) &&
    decide (z.w + z.a + 1 ≤ z.d)) &&
    (decide (2*z.n < points z.i z.u) &&
    (decide (2*z.n+max (points (z.d-z.a-1) z.w) (points z.d (z.w-1)) < points z.d z.w) &&
    decide (z.i+z.d+z.g*z.j ≤ z.D+3)))) &&
    ((decide (z.u+z.w+z.g*2 ≤ z.W+2) &&
    (decide (z.u/2+z.w/2+z.g ≤ z.W/2+1) &&
    decide (1000*z.lam hi < 129*p7000))) &&
    (decide (z.n < p7000) &&
    (decide (p.triple ≤ w*z.n) &&
    decide (0 < w))))))

lemma IsoOK.ok (p : Panel) (hi w r : ℕ) (z : Iso) (h : IsoOK.run p hi w r z = true) : IsoOK p hi w r z := by
  simp only [IsoOK.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨large,dCap⟩,⟨wCap,⟨step,bound⟩⟩⟩,⟨⟨gain,deg⟩,⟨width,⟨box,low⟩⟩⟩⟩,⟨⟨⟨first,second⟩,⟨co,⟨inc,xfit⟩⟩⟩,⟨⟨yfit,⟨zfit,guard⟩⟩,⟨size,⟨coast,pos⟩⟩⟩⟩⟩ := h
  exact ⟨large,dCap,wCap,step,bound,gain,deg,width,box,low,first,second,co,inc,xfit,yfit,zfit,guard,size,coast,pos⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteIso7054

section RectMetricRouteShort7054

set_option maxHeartbeats 1650000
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

lemma IsoOK.src (v : IsoOK p hi w r z) : Chamber4 z.block := by
  have := v.large
  unfold Chamber4 Iso.block
  dsimp
  omega

lemma IsoOK.placed (v : IsoOK p hi w r z) :
    leCap4 (Slim.box p.D p.w) (scaleCap4 z.deg z.block) := by
  have := v.wCap
  unfold leCap4 Slim.box scaleCap4 Iso.block
  dsimp
  exact ⟨v.dCap,by omega,by omega,by omega⟩

def IsoOK.compress (v : IsoOK p hi w r z) (h : Holds p R₀) (hr : r < p7000) :
    Compress R₀ z.n r z.small := by
  have := v.large
  refine ⟨z.block,z.deg,z.g,v.src,?_,?_,⟨z.k,v.step,v.bound,v.gain⟩,
    ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,hr⟩
  · simp only [leCap4,unitCap4,Iso.block]
    omega
  intro i f hf
  exact ⟨p.a,p.b,(h.size _ _ hf).mono ⟨v.placed,le_rfl⟩ le_rfl⟩

def IsoOK.reduction (v : IsoOK p hi w r z) : Economical z.small z.big z.n := by
  refine ⟨z.i,z.u,z.d,z.w,z.a,v.deg,v.low,chamber4_scale v.src _,v.first,v.second,?_,
    roomy.eq v.inc v.second,?_⟩
  · have hl := v.co
    rw [←twice_count v.first] at hl
    omega
  · have hy := v.yfit
    have hz := v.zfit
    simp only [leCap4,addCap4,Slim.box,Iso.big,Iso.small,Iso.block,scaleCap4]
    exact ⟨v.xfit,hy,by omega,by omega⟩

abbrev IsoOK.last (v : IsoOK p hi w r z) := panel z.D z.W 1 0 v.box

def IsoOK.original (v : IsoOK p hi w r z) (s : Stock p) (u : ℕ) : Ledger :=
  ⟨s.frame s.self (point u 1) v.last,w,(z.K hi:ℚ)/10000,v.pos,by positivity⟩

lemma IsoOK.rate (v : IsoOK p hi w r z) (s : Stock p) (u : ℕ) :
    RateOK (v.original s u).D (v.original s u).rate := by
  refine ⟨s.lead,?_,?_⟩
  · change leClass4 unitClass4 (z.big,1)
    have := v.deg
    have := v.width
    simp only [leClass4,unitClass4,unitCap4,leCap4,Iso.big,Slim.box]
    omega
  change 1 ≤ (z.K hi:ℚ)/10000
  have hh : 89000 ≤ z.K hi := le_max_left _ _
  rw [le_div_iff₀ (by norm_num),one_mul]
  exact_mod_cast (show 10000 ≤ z.K hi by omega)

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteShort7054

section RectMetricRouteOrigin7054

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

lemma IsoOK.guardM (v : IsoOK p hi w r z) (hs : M.overhead.toNat ≤ hi) :
    1000*lamMode1 178914 (131071+M.overhead.toNat) z.big < 129*p7000 ∧
    Rect.cost M z.big ≤ (z.K hi:ℚ)/10000 := by
  have hk := Nat.add_le_add_left hs 131071
  refine ⟨(Nat.mul_le_mul_left 1000 (lamMode1_mono_k hk)).trans_lt v.guard,?_⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Kcost1_mono_k hk v.guard)) (by norm_num)

lemma IsoOK.val (v : IsoOK p hi w r z) (s : Stock p) (u : ℕ) (hs : M.overhead.toNat ≤ hi) :
    Valid (v.original s u).D M (v.original s u).rate z.big :=
  ⟨chamber_box v.box,(by exact le_trans (by decide : 1 ≤ 64) v.deg),
    (v.guardM hs).1,⟨⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,Nat.zero_le _⟩,(v.guardM hs).2⟩

lemma IsoOK.crown (v : IsoOK p hi w r z) (s : Stock p) (h : Holds p R₀) (u : ℕ) :
    Crown R₀ (s.frame s.self (point u 1) (point 1 0)) w z.n := by
  refine ⟨s.tri h _ _,s.lead,rfl,?_,v.pos,v.size⟩
  rw [s.cut_fee]
  exact_mod_cast v.coast

def IsoOK.metric (v : IsoOK p hi w r z) (s : Stock p) (h : Holds p R₀)
    (hs : M.overhead.toNat ≤ hi) (hn : n ≤ p.m) (hr : r < p7000)
    (b₁ : Wall R₀ p.m p.e p.i p.j l) (hl : l+p.e*r ≤ n) :
    Metric R₀ M (v.original s p7000) p.m p.e n p.i p.j :=
  ⟨_,z.n,l,r,z.small,z.big,s.tri h _ _,v.rate s p7000,v.crown s h p7000,b₁,
    v.compress h hr,hn,hl,v.val s p7000 hs,v.reduction.fit,point_graph,point_graph⟩

def IsoOK.column (v : IsoOK p hi w r z) (s : Stock p) (h : Holds p R₀)
    (hs : M.overhead.toNat ≤ hi) (hn : n ≤ p.m) (hr : r < p7000)
    (b₁ : Wall R₀ p.m p.e p.i p.j l) (hl : l+p.e*r ≤ n) :
    ColumnMetric R₀ M (v.original s 0) p.m p.e n p.i p.j :=
  ⟨_,z.n,l,r,z.small,z.big,s.tri h _ _,v.rate s 0,v.crown s h 0,b₁,
    v.compress h hr,hn,hl,v.val s 0 hs,v.reduction.fit,le_rfl,le_rfl⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteOrigin7054
