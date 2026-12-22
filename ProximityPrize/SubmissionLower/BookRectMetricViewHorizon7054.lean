import ProximityPrize.SubmissionLower.BookRectMetricViewFiber7054
import ProximityPrize.SubmissionLower.GraphSurface7044
import ProximityPrize.SubmissionLower.Multiplicity7024
import ProximityPrize.SubmissionLower.LiftOrder7049

set_option autoImplicit false
set_option Elab.async false

section RectMetricViewHorizon7054

set_option maxHeartbeats 1370000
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
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

lemma TwinTuned.expense {q₀ : ℕ} (h : ¬baseOf (dense M F A (cutBox d₀ w a) b₀ e q₀ m) ⊥)
    (hm : RangeOK M) (hk : 0 < k) (hk' : k ≤ 140) (hy : d₀ ≤ (g+1)*k)
    (hd : d ≤ m) (hl : d/q₀ < p7000) (hg : g < p7000) (hq : 0 < q₀) (hqe : q₀ ≤ e)
    (hw : w/2 ≤ g) (hn : 2*((m-d)/q₀+1) ≤ g+1) (hx : d₀+a+b₀ < p7000)
    (ht : TwinTuned (dense M F A (cutBox d₀ w a) b₀ e q₀ (m-d)) d₀ w a b₀ g)
    (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, Lit (dense M F A (cutBox d₀ w a) b₀ e q₀ (m-d)) (mark M F γ))
    (ho : ∀ γ ∈ Δ, ¬OpenAt (weightedRamp M F A (cutBox d₀ w a) b₀ e q₀ m h) 4 d (mark M F γ)) :
    (d/q₀+1)*Δ.card ≤ 20*k*(a+b₀*p7000)+d₀ := by
  let R := weightedRamp M F A (cutBox d₀ w a) b₀ e q₀ m h
  obtain ⟨f,hf,hf'⟩ : ∃ f ∈ dense M F A (cutBox d₀ w a) b₀ e q₀ m, f ≠ 0 := by
    by_contra! hu
    exact h (fun z hz => Ideal.mem_bot.mpr (hu z hz))
  have hf0 : pack BaseField f ≠ 0 := (pack BaseField).injective.ne (by simpa using hf')
  refine le_trans (aggregate_fee (F:=F) hm hk hk' hf0 hs ?_) (lineFee.cap hf.1)
  intro γ hγ
  have hh := ho γ hγ
  unfold OpenAt at hh
  push Not at hh
  obtain ⟨V,hp,hv',hd',hb⟩ := hh
  have ha := (hv _ hγ).wake hv' hp hb ht.1.size (by omega) (by omega)
  have hh' := le_antisymm (Ramp.cap_bot hb hp) hd'
  obtain ⟨x,hx',hx0,hx1,hx2,hx3,hx4,_⟩ := ht.low hp hh' hb ha hg hq hqe hw hn hx
  have hx5 : x.degreeOf 0 ≤ k :=
    Nat.le_of_mul_le_mul_left (hx4.trans hy) (Nat.succ_pos _)
  have hP : (liftIdeal V).IsPrime := Ideal.map_isPrime_of_equiv _
  have hx6 : Prime x := (Ideal.span_singleton_prime hx0).mp (hx' ▸ hP)
  have hx7 : x ∈ liftIdeal V := hx'.symm ▸ Ideal.mem_span_singleton_self x
  exact ⟨x,hx6,hx1,hx5,hx2,hx3,Ideal.map_mono hv' hx7,
    Deep.large (weightedRamp.deep h) hq hd hl hp hb hx' ha hf⟩


end Ladder
end Rect

end
end Koala7054

end RectMetricViewHorizon7054

section RectMetricFieldValuation7054

set_option maxHeartbeats 880000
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
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

lemma high.weaken {q₀ : ℕ} (hx : high J e q₀ m x) (hn : n ≤ m) : high J e q₀ n x :=
  fun w hw => hx w (hw.trans_le hn)

lemma high.sum {q₀ : ℕ} (hx : high J e q₀ m x) (hy : high J e q₀ m y) : high J e q₀ m (x+y) := by
  intro w hw
  rw [iterateD_add]
  exact J.add_mem (hx w hw) (hy w hw)

lemma high.negate {q₀ : ℕ} (hx : high J e q₀ m x) (he : 0 < e) (hq : 0 < q₀) : high J e q₀ m (-x) := by
  convert hx.mul he hq (-1) using 1
  ring

lemma high.remove {q₀ : ℕ} (hx : high J e q₀ m x) (he : 0 < e) (hq : 0 < q₀) (hy : high J e q₀ m y) : high J e q₀ m (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.sum (hy.negate he hq)

lemma high.addOrder {q₀ : ℕ} (hx : high J e q₀ m x) (hy : high J e q₀ n y) : high J e q₀ (m+n) (x*y) := by
  intro w
  induction w using List.reverseRecOn generalizing m n x y with
  | nil =>
    intro h
    change 0 < m+n at h
    rcases Nat.eq_zero_or_pos m with h0|hm
    · exact J.mul_mem_left _ (hy.here (by omega))
    exact J.mul_mem_right _ (hx.here hm)
  | append_singleton w i ih =>
    intro hw
    rw [wordWt_append] at hw
    simp only [wordWt,List.map_singleton,List.sum_singleton] at hw
    rw [iterateD_append,iterateD,iterateD,pderiv_mul,iterateD_add]
    exact J.add_mem (ih (hx.step i) hy (by unfold wordWt;omega))
      (ih hx (hy.step i) (by unfold wordWt;omega))

lemma high.repeated {q₀ : ℕ} (hx : high J e q₀ m x) (u : Fin 5) (i : ℕ) :
    high J e q₀ (m-i*stepWt e q₀ u) ((pderiv u)^[i] x) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,←Nat.sub_sub]
    exact ih.step u

def exactAt (J : Ideal Jets5) (e q₀ m : ℕ) (x : Jets5) := high J e q₀ m x ∧ ¬high J e q₀ (m+1) x

lemma exactAt.find {q₀ : ℕ} (h : ¬high J e q₀ (m+1) x) : ∃ i ≤ m, exactAt J e q₀ i x := by
  induction m with
  | zero => exact ⟨0,le_rfl,(fun w hw => (Nat.not_lt_zero _ hw).elim),h⟩
  | succ m ih =>
    by_cases hm : high J e q₀ (m+1) x
    · exact ⟨m+1,le_rfl,hm,h⟩
    obtain ⟨j,hj,he⟩ := ih hm
    exact ⟨j,by omega,he⟩


end Ladder
end Rect

end
end Koala7054

end RectMetricFieldValuation7054

section RectMetricFieldEdge7054

set_option maxHeartbeats 1120000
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
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

abbrev iterF (u : Fin 5) (m : ℕ) (x : Jets5) := (pderiv u)^[m] x

structure Edge (J : Ideal Jets5) (e q₀ : ℕ) (u : Fin 5) (a i : ℕ) (x : Jets5) : Prop where
  start : high J e q₀ (a+i*stepWt e q₀ u) x
  endpt : exactAt J e q₀ a (iterF u i x)
  after : high J e q₀ (a+1-stepWt e q₀ u) (iterF u (i+1) x)

lemma Edge.next {q₀ : ℕ} (h : Edge J e q₀ u' a (i+1) x) : Edge J e q₀ u' a i (pderiv u' x) := by
  refine ⟨(h.start.step u').weaken (by rw [Nat.succ_mul];omega),h.endpt,h.after⟩

lemma exactAt.leading {q₀ : ℕ} (h : exactAt J e q₀ m x) (he : 0 < e) (hq : 0 < q₀) (u : Fin 5) :
    ∃ a i, m = a+i*stepWt e q₀ u ∧ Edge J e q₀ u a i x := by
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    have hs := step_pos he hq u
    by_cases hv : high J e q₀ (m+1-stepWt e q₀ u) (pderiv u x)
    · exact ⟨m,0,by simp,by exact ⟨by simpa using h.1,h,hv⟩⟩
    have hw : stepWt e q₀ u ≤ m := by
      by_contra! ht
      exact hv (by intro w he;omega)
    rw [show m+1-stepWt e q₀ u = m-stepWt e q₀ u+1 by omega] at hv
    obtain ⟨a,i,ha,hi⟩ := ih (m-stepWt e q₀ u) (by omega) ⟨h.1.step u,hv⟩
    have hm : m = a+(i+1)*stepWt e q₀ u := by rw [Nat.succ_mul];omega
    exact ⟨a,i+1,hm,⟨by rw [←hm];exact h.1,hi.endpt,hi.after⟩⟩

lemma exactAt.front {q₀ : ℕ} (h : exactAt J e q₀ m x) (he : 0 < e) (hq : 0 < q₀) (hm : 0 < m) :
    ∃ u a i, m = a+i*stepWt e q₀ u ∧ Edge J e q₀ u a i x ∧ 0 < i := by
  have hn := h.2
  unfold high at hn
  push Not at hn
  obtain ⟨w,hw,hx⟩ := hn
  induction w using List.reverseRecOn with
  | nil => exact (hx (h.1.here hm)).elim
  | append_singleton w u _ =>
    obtain ⟨a,i,ha,hi⟩ := h.leading he hq u
    refine ⟨u,a,i,ha,hi,?_⟩
    by_contra! ho
    obtain rfl : i = 0 := by omega
    simp only [zero_mul,add_zero] at ha
    rw [wordWt_append] at hw
    rw [iterateD_append] at hx
    exact hx (hi.after w (by simp [wordWt] at hw ⊢;omega))

lemma iterF.sum (u : Fin 5) (n : ℕ) (x y : Jets5) :
    iterF u n (x+y) = iterF u n x + iterF u n y := by
  rw [iterF,iterF,iterF,←iterateD_copies,←iterateD_copies,←iterateD_copies,iterateD_add]


end Ladder
end Rect

end
end Koala7054

end RectMetricFieldEdge7054

section RectMetricFieldBinomial7054

set_option maxHeartbeats 1180000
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
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

lemma Edge.left0 {q₀ : ℕ} (hx : Edge J e q₀ u' a 0 x) (hy : Edge J e q₀ u' b j y) :
    high J e q₀ (a+b+1) (iterF u' j (x*y) - x * iterF u' j y) := by
  induction j generalizing y with
  | zero =>
    change high J _ _ _ (x*y - x*y)
    rw [sub_self]
    intro w _
    rw [iterateD_zero]
    exact J.zero_mem
  | succ j ih =>
    have ht := (hx.after.addOrder hy.start).repeated u' j
    have hl : high J e q₀ (a+b+1) (iterF u' j (pderiv u' x*y)) := by
      apply ht.weaken
      rw [Nat.succ_mul]
      omega
    rw [iterF,iterF,Function.iterate_succ_apply,Function.iterate_succ_apply,pderiv_mul,
      ←iterF,iterF.sum,add_sub_assoc]
    exact hl.sum (ih hy.next)

lemma Edge.coeff {q₀ : ℕ} (hx : Edge J e q₀ u' a i x) (hy : Edge J e q₀ u' b j y) :
    high J e q₀ (a+b+1) (iterF u' (i+j) (x*y) -
      ((Nat.choose (i+j) j:ℕ):Jets5) * (iterF u' i x * iterF u' j y)) := by
  induction i generalizing x j y with
  | zero =>
    simp only [zero_add,Nat.choose_self,Nat.cast_one,one_mul]
    exact hx.left0 hy
  | succ i ih =>
    induction j generalizing y with
    | zero =>
      simp only [add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul]
      rw [mul_comm x y,mul_comm (iterF _ _ x),add_comm a b]
      exact hy.left0 hx
    | succ j hj =>
      have h1 := ih hx.next hy
      have h2 := hj hy.next
      rw [show i+(j+1)=i+1+j by omega] at h1
      let n := i+1+j
      rw [show i+1+(j+1)=n+1 by omega,iterF,Function.iterate_succ_apply,pderiv_mul,
        ←iterF,iterF.sum,Nat.choose,Nat.cast_add,add_mul,
        add_comm ((n.choose j:Jets5)*_),add_sub_add_comm]
      exact h1.sum h2


end Ladder
end Rect

end
end Koala7054

end RectMetricFieldBinomial7054

section RectMetricFieldProduct7054

set_option maxHeartbeats 1180000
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
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

lemma factorial_notin (hp : J.IsPrime) (hn : n < p7000) : (n.factorial:Jets5) ∉ J := by
  induction n with
  | zero =>
    rw [Nat.factorial_zero,Nat.cast_one]
    exact hp.one_notMem
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact fun h => (ih (by omega)) ((hp.mem_or_mem h).resolve_left (small_cast5 J (by simp) hn))

lemma binomial_notin (hp : J.IsPrime) (hn : i+j < p7000) : ((i+j).choose j:Jets5) ∉ J := by
  intro h
  apply factorial_notin hp hn
  rw [←Nat.add_choose_mul_factorial_mul_factorial,Nat.cast_mul,Nat.cast_mul]
  exact J.mul_mem_right _ (J.mul_mem_right _ h)

lemma exactAt.times {q₀ : ℕ} (hx : exactAt J e q₀ m x) (hy : exactAt J e q₀ n y)
    (hp : J.IsPrime) (he : 0 < e) (hq : 0 < q₀) (hl : m+n < p7000) : exactAt J e q₀ (m+n) (x*y) := by
  refine ⟨hx.1.addOrder hy.1,?_⟩
  suffices ∀ k, m+n = k → ¬high J e q₀ (m+n+1) (x*y) from this _ rfl
  intro k
  induction k using Nat.strong_induction_on generalizing x y m n with
  | ind k ih =>
    intro hk h
    by_cases hm : m = 0
    · subst m
      rw [zero_add] at h
      have hx' : x ∉ J := fun h => hx.2 (high.first he hq h)
      exact hy.2 (h.cancel he hq hp hx')
    obtain ⟨u,a,i,ha,hi,hi'⟩ := hx.front he hq (by omega)
    obtain ⟨b,j,hb,hj⟩ := hy.leading he hq u
    have hh := step_pos he hq u
    have hle := Nat.le_mul_of_pos_right i hh
    have hle' := Nat.le_mul_of_pos_right j hh
    have hs : high J e q₀ (a+b+1) (iterF u (i+j) (x*y)) := by
      apply (h.repeated u (i+j)).weaken
      rw [add_mul]
      omega
    have ht := hs.remove he hq (hi.coeff hj)
    rw [sub_sub_cancel] at ht
    have hv := ht.cancel he hq hp (binomial_notin (i:=i) (j:=j) hp (by omega))
    exact ih (a+b) (by omega) hi.endpt hj.endpt (by omega) rfl hv

lemma high.divide {q₀ : ℕ} (hh : high J e q₀ (m+n+1) (x*y)) (hx : ¬high J e q₀ (m+1) x)
    (hp : J.IsPrime) (he : 0 < e) (hq : 0 < q₀) (hl : m+n < p7000) : high J e q₀ (n+1) y := by
  by_contra hy
  obtain ⟨a,ha,h1⟩ := exactAt.find hx
  obtain ⟨b,hb,h2⟩ := exactAt.find hy
  exact (h1.times h2 hp he hq (by omega)).2 (hh.weaken (by omega))


end Ladder
end Rect

end
end Koala7054

end RectMetricFieldProduct7054

section RectMetricFieldTransfer7054

set_option maxHeartbeats 880000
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
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

def reserve (J : Ideal Jets5) (s t n : ℕ) (x : Jets5) :=
  ∀ i j d : ℕ, s*d+t*(i+j) ≤ n → high J 1 1 (d+1) (mix i j x)

lemma mul_static (h3 : pderiv 3 x = 0) (h4 : pderiv 4 x = 0) (i j : ℕ) :
    mix i j (x*y) = x*mix i j y := by
  have hu (u : Fin 5) (h : pderiv u x = 0) (n : ℕ) (z : Jets5) :
      (pderiv u)^[n] (x*z) = x*(pderiv u)^[n] z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,pderiv_mul,h,zero_mul,zero_add]
  rw [mix,mix,hu 4 h4,hu 3 h3]

lemma reserve.drop (h : reserve J a' t n (x*y)) (hp : J.IsPrime)
    (h3 : pderiv 3 x = 0) (h4 : pderiv 4 x = 0) (hs : 0 < a')
    (hx : ¬high J 1 1 (r+1) x) (hn : a'*r+v ≤ n) (hl : n < p7000) : reserve J a' t v y := by
  intro i j d hd
  have hr := h i j (r+d) (by rw [mul_add];omega)
  rw [mul_static h3 h4] at hr
  exact hr.divide hx hp (by decide) (by decide) (by
    have := Nat.le_mul_of_pos_left (r+d) hs
    rw [mul_add] at this
    omega)

lemma reserve.uniform {q₀ : ℕ} (h : reserve J e q₀ m x) : high J e q₀ (m+1) x := by
  intro w hw
  induction w using List.reverseRecOn generalizing x m with
  | nil => exact (h 0 0 0 (by simp)).here (by simp)
  | append_singleton w i ih =>
    rw [wordWt_append] at hw
    have ht : wordWt e q₀ [i] = stepWt e q₀ i := by simp [wordWt]
    rw [ht] at hw
    rw [iterateD_append]
    apply ih (x:=pderiv i x) (m:=m-stepWt e q₀ i) _ (by omega)
    intro a b d hd
    rw [←dmix]
    by_cases hi : i.val < 3
    · rw [stepWt,if_pos hi] at hd hw
      have hs := (h a b (d+1) (by rw [Nat.mul_succ];omega)).step i
      simpa [stepWt] using hs
    rw [stepWt,if_neg hi] at hd hw
    rcases (show i = 3 ∨ i = 4 by omega) with rfl|rfl
    · rw [z_mix];exact h (a+1) b d (by rw [show a+1+b = a+b+1 by omega,Nat.mul_succ];omega)
    rw [v_mix];exact h a (b+1) d (by rw [show a+(b+1) = a+b+1 by omega,Nat.mul_succ];omega)


end Ladder
end Rect

end
end Koala7054

end RectMetricFieldTransfer7054

section RectMetricFieldRound7054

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
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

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

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

def spend (s t e q₀ m : ℕ) := (t*m + (q₀*s-t*e)*(m/e)) / q₀

lemma spend.fits (s t : ℕ) {q₀ : ℕ} (hq : 0 < q₀) (he : 0 < e) (h : e*d+q₀*(i+j) ≤ m) :
    s*d+t*(i+j) ≤ spend s t e q₀ m := by
  have h1 : d ≤ m/e := (Nat.le_div_iff_mul_le he).mpr (by rw [mul_comm];omega)
  have h2 := Nat.mul_le_mul_right d (show q₀*s ≤ t*e + (q₀*s-t*e) by omega)
  have h3 := Nat.mul_le_mul_left t h
  rw [add_mul] at h2
  rw [mul_add] at h3
  have h4 := Nat.mul_le_mul_left (q₀*s-t*e) h1
  unfold spend
  apply (Nat.le_div_iff_mul_le hq).mpr
  have h5 : (s*d + t*(i+j))*q₀ = q₀*s*d + t*(q₀*(i+j)) := by ring
  have h6 : t*e*d = t*(e*d) := mul_assoc t e d
  omega

lemma reserve.budget {q₀ : ℕ} (h : reserve J a' t n x) (hq : 0 < q₀) (he : 0 < e)
    (hm : spend a' t e q₀ m ≤ n) : high J e q₀ (m+1) x := by
  apply reserve.uniform
  intro i j d ht
  exact h i j d ((spend.fits a' t hq he ht).trans hm)

open Contact
lemma reserve.of_motion (ht : t ≤ a')
    (h : ∀ i j d : ℕ, a'*d+t*(i+j) ≤ n →
      ∃ P : Koala6971.Order2.Source2, mix i j x = entry P ∧
        K1_13.OrderAt (specialize P (M.label γ)) (K1_14.liftPoly (F.scalar γ)) (d+1)) :
    reserve (liftIdeal (mark M F γ)) a' t n x := by
  intro i j d hd w hw
  have hp : Propagates (M.label γ) (F.scalar γ) 1 1 d (mix i j x) := by
    intro l r k hk
    have aux : mix l r (mix i j x) = mix (i+l) (j+r) x := by
      unfold mix
      rw [((commute5 4 3).iterate_left r).iterate_right i _,Nat.add_comm i l,Nat.add_comm j r,
        Function.iterate_add_apply,Function.iterate_add_apply]
    rw [aux]
    apply h
    have h1 := Nat.mul_le_mul_left a' (show k+(l+r) ≤ d by omega)
    have h2 := Nat.mul_le_mul_right (l+r) ht
    rw [mul_add a' k] at h1
    rw [show i+l+(j+r)=i+j+(l+r) by omega,mul_add t (i+j)]
    omega
  exact (hp.word w (n:=0) (by omega)).here


end Ladder
end Rect

end
end Koala7054

end RectMetricFieldRound7054

section RectMetricFieldDepth7054

set_option maxHeartbeats 1130000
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
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7000.Bezout3Cap (LengthAt4 one_le_lengthAt4)
open Koala7024.Contact (Factors factors_exist)
namespace LocalCount
variable {I T : Ideal Poly4} {S : Poly4} {u₀ : Fin 4} {l₀ : List (Fin 4)}

def jet : List (Fin 4) → Poly4 → Poly4
  | [], f => f
  | i::l, f => pderiv i (jet l f)

lemma concat (l l' : List (Fin 4)) (f : Poly4) :
    jet (l++l') f = jet l (jet l' f) := by
  induction l <;> simp only [jet,List.nil_append,List.cons_append, *]

lemma total_static (h : HasCap4 p (c,0)) : p.totalDegree ≤ c.1 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun t ht => ?_
  obtain ⟨h0,_,_,_,h4⟩ := h _ ht
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
  dsimp only at h0 h4
  omega

lemma static_deriv (h : HasCap4 p (c,0)) (j : Fin 4) : HasCap4 (pderiv j p) (c,0) := by
  fin_cases j
  · exact hasCap4_mono (by simp [leClass4,leCap4]) (hasCap4_pderiv_0 h)
  · exact hasCap4_mono (by simp [leClass4,leCap4]) (hasCap4_pderiv_1 h)
  · exact hasCap4_mono (by simp [leClass4,leCap4]) (hasCap4_pderiv_2 h)
  have hz : p.degreeOf 3 = 0 := Nat.eq_zero_of_le_zero (slice_degree h)
  rw [show (⟨3,by decide⟩:Fin 4)=3 by rfl,pderiv_eq_zero_of_degreeOf_eq_zero hz]
  exact hasCap4_zero _

lemma static_jet (h : HasCap4 p (c,0)) (l : List (Fin 4)) : HasCap4 (jet l p) (c,0) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact static_deriv ih i

lemma can_fall (hp : I.IsPrime) (hn : p ≠ 0) (hi : p ∈ I) (hl : p.totalDegree < p7000) :
    ∃ i : Fin 4, pderiv i p ≠ 0 ∧ (pderiv i p).totalDegree < p.totalDegree := by
  have hh : 0 < p.totalDegree := by
    by_contra! he
    have hq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
    have hc : p.coeff 0 ≠ 0 := fun h => hn (hq.trans (by rw [h,map_zero]))
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem I hi
      (hq.symm ▸ ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)))
  obtain ⟨i,hi⟩ : ∃ i, pderiv i p ≠ 0 := by
    by_contra! ha
    refine hh.not_ge ?_
    rw [totalDegree]
    refine Finset.sup_le fun r hr => ?_
    have hz : r = 0 := by
      ext i
      exact Nat.eq_zero_of_le_zero ((power_up hr i).trans_eq
        (flat4 ((degreeOf_le_totalDegree p i).trans_lt hl) (ha i)))
    simp [hz]
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
    simpa only [weightedTotalDegree_one,Pi.one_apply] using
      weightedTotalDegree_pderiv_le_sub (1 : Fin 4 → ℕ) i p
  exact ⟨i,hi,by omega⟩


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldDepth7054

section RectMetricFieldEscape7054

set_option maxHeartbeats 1130000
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
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

variable {a' b' : ℕ} {u' : Fin 5} {z : Jets5}

open Koala7000.StaticDiff
open Koala7000.StaticSurface
open Koala7000.Bezout3Cap (LengthAt4 one_le_lengthAt4)
open Koala7024.Contact (Factors factors_exist)
namespace LocalCount
variable {I T : Ideal Poly4} {S : Poly4} {u₀ : Fin 4} {l₀ : List (Fin 4)}

def Depth (I : Ideal Poly4) (p : Poly4) (n : ℕ) :=
  ∃ l : List (Fin 4), l.length = n ∧ jet l p ∉ I

def level (I : Ideal Poly4) (p : Poly4) :=
  if h : ∃ n, Depth I p n then Nat.find h else 0

lemma Depth.some (hp : I.IsPrime) (hn : p ≠ 0) (hl : p.totalDegree < p7000) :
    ∃ n ≤ p.totalDegree, Depth I p n := by
  induction p using WellFounded.induction (_root_.measure (fun q : Poly4 => q.totalDegree)).wf with
  | h p ih =>
    by_cases hi : p ∈ I
    · obtain ⟨i,he,hj⟩ := can_fall hp hn hi hl
      obtain ⟨n,hk,l,rfl,hr⟩ := ih _ hj he (hj.trans hl)
      exact ⟨l.length+1,by omega,l++[i],by simp,by rw [concat];exact hr⟩
    exact ⟨0,Nat.zero_le _,[],rfl,hi⟩

lemma Depth.le (h : Depth I p n) : level I p ≤ n := by
  rw [level,dite_eq_left (show ∃ n, Depth I p n from ⟨_,h⟩)]
  exact Nat.find_min' _ h

lemma level.upper (hp : I.IsPrime) (hn : p ≠ 0) (hl : p.totalDegree < p7000) :
    level I p ≤ p.totalDegree := by
  obtain ⟨n,he,h⟩ := Depth.some hp hn hl
  exact h.le.trans he

lemma level.exists (hp : I.IsPrime) (hn : p ≠ 0) (hl : p.totalDegree < p7000) :
    Depth I p (level I p) := by
  obtain ⟨n,_,h⟩ := Depth.some hp hn hl
  rw [level,dite_eq_left (show ∃ n, Depth I p n from ⟨_,h⟩)]
  exact Nat.find_spec _

lemma level.below (h : l₀.length < level I p) : jet l₀ p ∈ I :=
  Classical.byContradiction fun hn => h.not_ge (Depth.le ⟨l₀,rfl,hn⟩)

lemma level.pos (hp : I.IsPrime) (hn : p ≠ 0) (hl : p.totalDegree < p7000) :
    0 < level I p ↔ p ∈ I := by
  constructor
  · exact fun h => level.below (l₀:=[]) h
  intro h
  obtain ⟨l,he,hx⟩ := level.exists hp hn hl
  by_contra! ht
  have hz : l = [] := List.length_eq_zero_iff.mp (by omega)
  exact hx (hz.symm ▸ h)

lemma level.pivot (hp : I.IsPrime) (hn : p ≠ 0) (hl : p.totalDegree < p7000) (hi : p ∈ I)
    (hc : HasCap4 p (c,0)) : ∃ x ∈ I, ∃ i : Fin 4, i ≠ 3 ∧ pderiv i x ∉ I := by
  obtain ⟨l,he,hx⟩ := level.exists hp hn hl
  have hh := (level.pos hp hn hl).mpr hi
  cases l with
  | nil => simp at he;omega
  | cons i l =>
    refine ⟨jet l p,level.below (by simp at he;omega),i,?_,hx⟩
    rintro rfl
    have hz := Nat.eq_zero_of_le_zero (slice_degree (static_jet hc l))
    exact hx (by rw [jet,pderiv_eq_zero_of_degreeOf_eq_zero hz];exact I.zero_mem)


end LocalCount

end Ladder
end Rect

end
end Koala7054

end RectMetricFieldEscape7054
