import ProximityPrize.SubmissionLower.BookRectAbsolutePay7054

set_option autoImplicit false
set_option Elab.async false

section RectTowerFlow7054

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
local instance denseRingTowerFlow : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Absolute Tower


variable {I : Layer (liftIdeal W)} {D : Op}

def At (I : Layer (liftIdeal W)) (R₀ : Ramp) (n : ℕ) :=
  ∀ {l k : ℕ} {f : Poly5}, f ∈ R₀.floor k → k+l ≤ n+1 → pack BaseField f ∈ I.part l

lemma At.push (ha : At (W:=W) I R₀ n) (hs : Strong R₀ e m) (hn : n ≤ m)
    (hd : allowed D) : At (W:=W) (Tower.push I D e) R₀ n := by
  intro l k f hf hl
  apply push_iff.mpr
  intro j
  by_cases he : k+e*j ≤ n
  · rw [←act_repeat]
    exact ha (hs.repeated hd hf (he.trans hn)) (by omega)
  rw [show l-e*j = 0 by omega,I.zero]
  exact Submodule.mem_top

def seed (hp : (liftIdeal W).IsPrime) (q : ℕ) := Tower.push (start hp) (basic 4) q
def seeds (hp : (liftIdeal W).IsPrime) (q : ℕ) := Tower.push (seed hp q) (basic 3) q

lemma base_mem_push {c q : ℕ} {z : Jets5} (hz : z ∈ I.part q) (hqc : q ≤ c) :
    z ∈ (Tower.push I D c).part q := by
  apply push_iff.mpr
  intro i
  cases i with
  | zero => simpa using hz
  | succ i =>
    have h0 : q - c * (i + 1) = 0 := by rw [Nat.mul_succ]; omega
    rw [h0, I.zero]
    exact Submodule.mem_top

lemma Deep.seed {q : ℕ} (hh : Deep R₀ e q m) (hp : (liftIdeal W).IsPrime) (hn : n ≤ m)
    (hw : baseOf (R₀.floor n) W) : At (W:=W) (seed hp q) R₀ n := by
  intro l k f hf hl
  apply push_iff.mpr
  intro j
  by_cases he : l-q*j = 0
  · rw [he,(start hp).zero];exact Submodule.mem_top
  simp only [start,ite_eq_right he]
  exact hh.order hn hw hf 0 j (by omega)

lemma Deep.seeds {q : ℕ} (hh : Deep R₀ e q m) (hp : (liftIdeal W).IsPrime) (hn : n ≤ m)
    (hw : baseOf (R₀.floor n) W) : At (W:=W) (seeds hp q) R₀ n := by
  intro l k f hf hl
  apply push_iff.mpr
  intro i
  apply push_iff.mpr
  intro j
  by_cases he : l-q*i-q*j = 0
  · rw [he,(start hp).zero];exact Submodule.mem_top
  simp only [start,ite_eq_right he]
  have h := hh.order hn hw hf i j (by omega)
  rw [mix,((commute5 3 4).iterate_left i).iterate_right j _] at h
  exact h


end Ladder
end Rect

end
end Koala7054

end RectTowerFlow7054

section RectTowerFlat7054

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
namespace Ladder
local instance denseRingTowerFlat : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Absolute Tower


lemma Deep.flat {q : ℕ} (h : Deep R₀ e q m) (hy : Strong R₀ e m) (hq : 0 < q) (hqe : q ≤ e)
    (h₀ : RecordAt R₀ W a b f r s) (hn : n ≤ m)
    (hb : baseOf (R₀.floor n) W) (hL : Warrants W [f,r,s] l)
    (hv : movingAt (liftIdeal W) 4) (hw : d5 W = 2) (hmax : n < 4000)
    (hpay : 10001*q*e*e*j ≤ 10000*((n+1)*(n+1-a)*(n+1-b))) : j ≤ l := by
  by_cases hj : 0 < j
  swap
  · omega
  have he : 0 < e := by omega
  have hp := hL.path.stop
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨z,hz,hD⟩ := hv
  obtain ⟨u,hu,v,hv,he₁,h₂⟩ := Tower.Four.first hP hw.le
  obtain ⟨D,hD',q',hq',hqv,hqu,hqD⟩ := Tower.Four.second hP hw.le hu
  have h₁ : Paid hP (Ladder.seed hP q) 1 (1*q*1) :=
    (Tower.ready hP).lift hq (unlimited hP hz) (show basic 4 z ∉ liftIdeal W from hD)
  have hv' := h₁.lift he (preserve (unlimited hP hv) he₁ q) h₂
  have hq'' := hv'.lift he (preserve (preserve (unlimited hP hq') hqv q) hqu e) hqD
  rw [show (1+1+1)*e*((1+1)*e*(1*q*1))=6*q*e*e by ring] at hq''
  have ht : At (W:=W) (push (push (Ladder.seed hP q) (basic u) e) D e) R₀ n :=
    At.push (W:=W) (D:=D) (At.push (h.seed hP hn hb) hy hn (D:=basic u) (.inr ⟨_,rfl⟩)) hy hn hD'
  have hpos : 0 < 10000*((n+1)*(n+1-a)*(n+1-b)) :=
    (show 0 < 10001*q*e*e*j by positivity).trans_le hpay
  have ha : 0 < n+1-a := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hbb : 0 < n+1-b := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  apply hL.length hp
  rw [of_three,trio_span,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  exact hq''.fee3 hq he (ht h₀.head (by omega)) (Nat.succ_pos n)
    (ht h₀.mid (by omega)) ha (ht h₀.tail (by omega)) hbb (by omega) hpay hj


end Ladder
end Rect

end
end Koala7054

end RectTowerFlat7054

section RectTowerPoint7054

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
local instance denseRingTowerPoint : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Absolute Tower


variable {γ : K}

def pin (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ) (γ : K) (i : Fin 5) :
    Jets5 := MvPolynomial.X i - MvPolynomial.C (lifted parameter (jetPoint M F γ) i)

lemma pin_mem (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ) (γ : K)
    (i : Fin 5) : pin M F γ i ∈ liftIdeal (mark M F γ) := by
  rw [mark,in_mark,pin,map_sub,eval_X,eval_C,sub_self]

lemma pin_move (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ) (γ : K)
    (i j : Fin 5) : basic j (pin M F γ i) = if j = i then 1 else 0 := by
  rw [pin,map_sub,basic_X,basic_apply,pderiv_C,sub_zero]

lemma point_rank {q : ℕ} (hp : (liftIdeal (mark M F γ)).IsPrime) (hq : 0 < q) (he : 0 < e) :
    Paid hp (push (push (push (seeds hp q) (basic 2) e) (basic 1) e) (basic 0) e) 5 (120*q*q*e*e*e) := by
  have hl (i) : basic i (pin M F γ i) ∉ liftIdeal (mark M F γ) := by
    rw [pin_move,ite_eq_left rfl];exact Ideal.IsPrime.one_notMem hp
  have hn (i j : Fin 5) (hne : i ≠ j) : basic j (pin M F γ i) = 0 := by
    rw [pin_move,ite_eq_right hne.symm]
  have hz (i) := unlimited hp (pin_mem M F γ i)
  have h₁ := (Tower.ready hp).lift hq (hz 4) (hl 4)
  have h₂ := h₁.lift hq (preserve (hz 3) (hn 3 4 (by decide)) q) (hl 3)
  have h₃ := h₂.lift he (preserve (preserve (hz 2) (hn 2 4 (by decide)) q)
    (hn 2 3 (by decide)) q) (hl 2)
  have h₄ := h₃.lift he (preserve (preserve (preserve (hz 1) (hn 1 4 (by decide)) q)
    (hn 1 3 (by decide)) q) (hn 1 2 (by decide)) e) (hl 1)
  have h₅ := h₄.lift he (preserve (preserve (preserve (preserve (hz 0) (hn 0 4 (by decide)) q)
    (hn 0 3 (by decide)) q) (hn 0 2 (by decide)) e) (hn 0 1 (by decide)) e) (hl 0)
  have h : 5*e*(4*e*(3*e*(2*q*(1*q*1)))) = 120*q*q*e*e*e := by ring
  rw [←h]; exact h₅


end Ladder
end Rect

end
end Koala7054

end RectTowerPoint7054

section RectTowerFiveFee7054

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
namespace Ladder
local instance denseRingTowerFiveFee : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Absolute Tower


variable {p₀ q₀ : Poly5} {γ : K}

lemma Deep.five {q : ℕ} (h : Deep R₀ e q m) (hy : Strong R₀ e m)
    (hq : 0 < q) (hqe : q ≤ e) (hqs : q ≤ 4000)
    (h₀ : RecordAt R₀ (mark M F γ) a b f r s)
    (hp₀ : p₀ ∈ R₀.floor n) (hq₀ : q₀ ∈ R₀.floor m)
    (hb : baseOf (R₀.floor m) (mark M F γ))
    (hL : Warrants (mark M F γ) [f,r,s,p₀,q₀] l) (hmax : m < 4000)
    (hpay : 10001*q*e*e*e*j ≤ 10000*((m+1)*(m+1-a)*(m+1-b)*(m+1-n))) : j ≤ l := by
  by_cases hj : 0 < j
  swap
  · omega
  have he : 0 < e := by omega
  have hp := hL.path.stop
  have hP : (liftIdeal (mark M F γ)).IsPrime := Ideal.map_isPrime_of_equiv _
  have ht : At (W:=mark M F γ) (push (push (push (Ladder.seeds hP q) (basic 2) e)
      (basic 1) e) (basic 0) e) R₀ m := by
    exact At.push (At.push (At.push (h.seeds hP le_rfl hb) hy le_rfl (.inr ⟨2,rfl⟩)) hy
      le_rfl (.inr ⟨1,rfl⟩)) hy le_rfl (.inr ⟨0,rfl⟩)
  have hqmem : pack BaseField q₀ ∈ (push (push (push (Ladder.seeds hP q) (basic 2) e)
      (basic 1) e) (basic 0) e).part q :=
    base_mem_push (base_mem_push (base_mem_push (base_mem_push (base_mem_push
      (unlimited hP (mem_pack.mpr (hb q₀ hq₀)) q) le_rfl) le_rfl) hqe) hqe) hqe
  have hpos : 0 < 10000*((m+1)*(m+1-a)*(m+1-b)*(m+1-n)) :=
    (show 0 < 10001*q*e*e*e*j by positivity).trans_le hpay
  have ha : 0 < m+1-a := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hbb : 0 < m+1-b := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hn : 0 < m+1-n := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  apply hL.length hp
  have ht5 : Ideal.ofList [f,r,s,p₀,q₀] = Ideal.span {f,r,s,p₀,q₀} := by
    rw [show [f,r,s,p₀,q₀] = [f,r,s,p₀] ++ [q₀] from rfl,Ideal.ofList_append,
      of_four,Ideal.ofList_singleton,Rect.quad,trio_span,←Ideal.span_union,←Ideal.span_union]
    congr 1;ext z;simp;tauto
  rw [ht5,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
  exact (point_rank hP hq he).fee5 hq he (ht h₀.head (by omega)) (Nat.succ_pos m)
    (ht h₀.mid (by omega)) ha (ht h₀.tail (by omega)) hbb (ht hp₀ (by omega)) hn hqmem
    (by omega) hpay hj


end Ladder
end Rect

end
end Koala7054

end RectTowerFiveFee7054

section RectTowerCaps7054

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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance stemTowerCaps : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


variable {α β N e : ℕ} {x y q : Jets5} {t₀ : Fin 5}
variable {T₀ : Tables} {γ : K}
structure RingCap (R₀ : Ramp) (e q₀ m n d b : ℕ) (T₀ : Tables) where
  small : m < 4000
  positive : 0 < e
  qpos : 0 < q₀
  qe : q₀ ≤ e
  qsmall : q₀ ≤ 4000
  four : d ≤ n
  three : b ≤ n
  step : n ≤ m
  flat : 10001*q₀*e*e*T₀.B.flat.w ≤ 10000*((n+1)*(n+1-d)*(n+1-b))
  v : ℕ
  vp : 0 < v
  last : 10001*q₀*e*e*e*v ≤ 10000*((m+1)*(m+1-d)*(m+1-b)*(m+1-n))
  cost3 : 10001*q₀*q₀*e*T₀.B.surface.w ≤ 10000*((n+1)*(n+1-d)*(n+1-b))
  cost4 : 10001*q₀*q₀*e*e*T₀.endFee.w ≤ 10000*((m+1)*(m+1-d)*(m+1-b)*(m+1-n))
  flow : Strong R₀ e m

lemma RingCap.primary {q₀ : ℕ} (h : RingCap R₀ e q₀ m n d b T₀)
    (hh : Deep R₀ e q₀ m) (hw : Port π m W)
    (ha : OpenAt R₀ 4 d W) (hb : OpenAt R₀ 3 b W) (hp : BelowPoint W) :
    strongAt T₀.B π W := by
  obtain ⟨a,k,f,r,s,_,_,hr,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha le_rfl
  have h2 := hr.second.le hb le_rfl
  have ht := h.step
  have hm := h.small
  constructor
  · intro hv
    apply hh.flat h.flow h.qpos h.qe hr h.step hw.here hL hv hw.dim (by omega)
    exact h.flat.trans (by gcongr)
  · intro hv
    apply hh.bill3 h.qpos h.qe hr h.step hw.here hL hv (by omega)
    exact h.cost3.trans (by gcongr)


lemma RingCap.secondary {q₀ : ℕ} (h : RingCap R₀ e q₀ m n d b T₀)
    (hh : Deep R₀ e q₀ m) (hw : Quay π m W)
    (ha : OpenAt R₀ 4 d W) (hb : OpenAt R₀ 3 b W) (hp : BelowPoint W)
    (hx : ∃ x y, Axes (liftIdeal W) x y) : T₀.endFee.w ≤ times4 π W := by
  obtain ⟨a,i,f,r,s,g,_,hr,hg,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha le_rfl
  have h2 := hr.second.le hb le_rfl
  apply hh.unconditional h.flow h.qpos h.qe hr hg hw.here hL hw.dim hx h.small
  exact h.cost4.trans (by gcongr)

lemma RingCap.at_mark {q₀ : ℕ} (h : RingCap R₀ e q₀ m n d b T₀)
    (hh : Deep R₀ e q₀ m) (hA : A ⊆ Γ)
    (ha : OpenAt R₀ 4 d (mark M F γ)) (hb : OpenAt R₀ 3 b (mark M F γ))
    (ht : baseOf (R₀.floor m) (mark M F γ)) :
    CountsAt π m T₀ A M F γ := by
  refine ⟨⟨point_prime _ _,dim_point _ _,ht,ha.raise h.four le_rfl,
    hb.raise (h.three.trans h.step) le_rfl,h.step⟩,?_,?_⟩
  · exact fun W hw hl _ => h.primary hh hw (ha.along hl) (hb.along hl) ⟨_,_,hl⟩
  exact fun W hw hl _ => h.secondary hh hw (ha.along hl) (hb.along hl) ⟨_,_,hl⟩



end Ladder
end Rect

end
end Koala7054

end RectTowerCaps7054

section RectTowerLast7054

set_option maxHeartbeats 790000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance stemTowerLast : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


variable {α β N e : ℕ} {x y q : Jets5} {t₀ : Fin 5}

variable {T₀ : Tables} {γ : K}

def stopPaid (P : Ideal Poly5) (s₀ : List Move) (v : ℕ) :=
  Pass P s₀ ⊥ ∧ v ≤ visit P s₀ ⊥

lemma RingCap.final_fee {q₀ : ℕ} (h : RingCap R₀ e q₀ m n d b T₀) (hh : Deep R₀ e q₀ m)
    (hr : Harbor π m (mark M F γ))
    (ha : OpenAt R₀ 4 d (mark M F γ)) (hb : OpenAt R₀ 3 b (mark M F γ))
    (h₂ : OpenAt R₀ 2 n (mark M F γ)) (h₁ : OpenAt R₀ 1 m (mark M F γ)) :
    stopPaid (mark M F γ) (walk4 π ++ [π.move]) h.v := by
  refine ⟨hr.last h₂ h₁,?_⟩
  obtain ⟨i,hi,hI⟩ := ha.peak
  obtain ⟨k,hk,hK⟩ := hb.peak
  have hc : climb π (mark M F γ) [0,i,k,n,m] := by
    simp only [climb,hr.dim,List.length_cons,List.length_nil]
    exact ⟨(R₀.top _).arrive π (base_weaken hr.here (Nat.zero_le _)),
      hI.1.arrive π (base_weaken hr.here (hi.trans (h.four.trans hr.bound))),
      hK.1.arrive π (base_weaken hr.here (hk.trans (h.three.trans hr.bound))),
      h₂.arrive π (base_weaken hr.here hr.bound),h₁.arrive π hr.here,trivial⟩
  obtain ⟨l,hl,hm⟩ := hc.chosen hr.prime (by rw [hr.dim];rfl) ⟨_,_,le_rfl⟩
  obtain ⟨f,t,rfl,hf,ht⟩ := hl.split
  obtain ⟨r,t',rfl,hrr,ht'⟩ := ht.split
  obtain ⟨s,t'',rfl,hs,ht''⟩ := ht'.split
  obtain ⟨a,t₃,rfl,hu,ht₃⟩ := ht''.split
  obtain ⟨z,t₄,rfl,hz,ht₄⟩ := ht₃.split
  obtain rfl := ht₄.none
  have hx : RecordAt R₀ (mark M F γ) i k f r s :=
    ⟨hI.le hK.1 (by decide),hI,hK,hf,hrr,hs⟩
  exact hh.five h.flow h.qpos h.qe h.qsmall hx hu hz hr.here hm h.small (h.last.trans (by gcongr))


end Ladder
end Rect

end
end Koala7054

end RectTowerLast7054

section RectTowerBudget7054

set_option maxHeartbeats 715000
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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance stemTowerBudget : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


variable {α β N e : ℕ} {x y q : Jets5} {t₀ : Fin 5}
variable {T₀ : Tables} {γ : K}
lemma Funds.weighted {v : ℕ} (hv : 0 < v) (h : Funds D s₀ ∅) (hl : s₀.length = 5)
    (hd : Δ ⊆ Γ) (hp : ∀ γ ∈ Δ, stopPaid (mark M F γ) s₀ v) :
    (Δ.card:ℚ) ≤ area D / v := by
  apply (le_div_iff₀ (by exact_mod_cast hv : 0 < (v:ℚ))).mpr
  have hi : Set.InjOn (mark M F) (Δ : Set K) :=
    (point_inj parameter).comp_injOn ((Koala7000.StaticDiff.jetPoint_injOn M F).mono
      (show (Δ : Set K) ⊆ Γ from hd))
  let T := Δ.image (mark M F)
  have ht (W) (hw : W ∈ T) : Pass W s₀ ⊥ := by
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hw
    exact (hp γ hγ).1
  refine le_trans ?_ ((h T).total ht)
  rw [←show T.card = Δ.card from card_image_of_injOn hi]
  rw [show (T.card:ℚ)*v = ∑ _ ∈ T, (v:ℚ) by simp]
  apply sum_le_sum
  intro W hw
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hw
  obtain ⟨_,hb,hh⟩ := (hp _ hγ).1.from_bot (point_prime _ _) (by rw [hl] : 0+s₀.length = 5)
  have hh' : (v:ℚ) ≤ (visit (mark M F γ) s₀ ⊥:ℚ) := by exact_mod_cast (hp γ hγ).2
  exact hh'.trans (le_mul_of_one_le_right (by positivity) (mass_one _ hb (point_proper parameter _)))


def paidTotal (T₀ : Tables) (v : ℕ) := T₀.B.total + (T₀.thin.total + (T₀.endFee.total + area T₀.last / v))

def receiptV (v : ℕ) (π : Pilot R₀ n) (m : ℕ) (T₀ : Tables) (A : Finset K)
    (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ) (γ : K) :=
  let η := linkAt R₀ m M F
  sheetCharge π T₀.B A η γ ∨ ticket (walk4 π) {4} T₀.thin A η γ ∨
    ticket (walk4 π) {4} T₀.endFee A η γ ∨ stopPaid (mark M F γ) (walk4 π ++ [π.move]) v

lemma DirectEdition.costV {v : ℕ} (hv : 0 < v) (h : DirectEdition R₀ M T₀) (hA : A ⊆ Γ) :
    Costs A (receiptV v π m T₀ A M F) (paidTotal T₀ v) :=
  (h.first.cost).add (((h.thin.fund π).ticket_cost).add
    (((h.cover.fund π).ticket_cost).add (fun _ hΔ he =>
      (fiveFunds (fun i => (h.last i).move π)).weighted hv rfl (hΔ.trans hA) he)))

lemma DirectEdition.curveV {v : ℕ} (h : DirectEdition R₀ M T₀)
    (hm : RangeOK M) (hA : A ⊆ Γ) (hw : Quay π m W) (hl : W ≤ mark M F γ)
    (ht : Many R₀ m M F A W → (∃ x y, Axes (liftIdeal W) x y) → T₀.endFee.w ≤ times4 π W) :
    receiptV v π m T₀ A M F γ := by
  have he : linkAt R₀ m M F W γ := ⟨hl,fun hd => absurd hd (by rw [hw.dim];decide)⟩
  by_cases ha : Many R₀ m M F A W ∧ (∃ x y, Axes (liftIdeal W) x y)
  · have H := ht ha.1 ha.2
    obtain ⟨E,_,_,hc,ho⟩ := ha.1.some hA
    have hg := hw.proper h.along h.tail h.block H hc ho
    refine .inr (.inr (.inl (ticket.get hw.pass he hw.limit H ?_)))
    intro E hE ho
    rw [h.price,one_mul]
    have hx : Proper T₀.endFee.D M F E W := ⟨_,h.full,hg,fun _ _ => graph_mem _ _⟩
    exact hx.count hw.prime hw.dim hw.limit (hE.trans hA) (fun _ hu => (ho _ hu).1)
  refine .inr (.inl (ticket.get hw.pass he hw.limit (by rw [h.low];exact hw.one) ?_))
  intro E hE ho
  rw [h.one,one_mul]
  refine h.lim.pass hm hw.prime hw.limit hw.dim (by simpa using hw.scaled h.thin hw.one)
    (hE.trans hA) (fun _ hu => (ho _ hu).1) ?_
  exact fun hc hx => ha ⟨hc.trans_le (card_le_card (fun γ hγ =>
    mem_filter.mpr ⟨hE hγ,ho γ hγ⟩)),hx⟩





end Ladder
end Rect

end
end Koala7054

end RectTowerBudget7054

section RectTowerCount7054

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
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance stemTowerCount : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


variable {α β N e : ℕ} {x y q : Jets5} {t₀ : Fin 5}
variable {T₀ : Tables} {γ : K}

theorem RingCap.count {q₀ : ℕ} (h : RingCap R₀ e q₀ m n d b T₀) (hh : Deep R₀ e q₀ m)
    (book : DirectEdition R₀ M T₀)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hA : A ⊆ Γ) (hs : Δ ⊆ A)
    (hf : ∀ γ ∈ Δ, baseOf (R₀.floor m) (mark M F γ))
    (ha : ∀ γ ∈ Δ, OpenAt R₀ 4 d (mark M F γ))
    (hb : ∀ γ ∈ Δ, OpenAt R₀ 3 b (mark M F γ)) :
    (Δ.card:ℚ) ≤ paidTotal T₀ h.v := by
  obtain ⟨π⟩ := R₀.pilot n
  apply book.costV h.vp (π:=π) (m:=m) (F:=F) hA Δ hs
  intro γ hγ
  have hr := h.at_mark (π:=π) hh hA (ha γ hγ) (hb γ hγ) (hf γ hγ)
  rcases hr.safe.cases with ⟨W,hw,hq,hl⟩|⟨W,hw,hl⟩|⟨h₂,h₁⟩
  · exact .inl (book.first.enter rule hm hA hw ⟨hl,fun _ => hq⟩ (hr.surface _ hw hl))
  · exact book.curveV hm hA hw hl (hr.curve _ hw hl)
  exact .inr (.inr (.inr (h.final_fee hh hr.safe (ha γ hγ) (hb γ hγ) h₂ h₁)))


end Ladder
end Rect

end
end Koala7054

end RectTowerCount7054
