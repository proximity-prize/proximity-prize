import ProximityPrize.SubmissionLower.BookRectHyperplane7054
import ProximityPrize.SubmissionLower.LiftPack7049

set_option autoImplicit false
set_option Elab.async false

section RectClearOpen7054

set_option maxHeartbeats 430000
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


variable {g w : ℕ}

/-- The remaining coordinates have no low degree relation after removing
the two differentiated coordinates. -/
def OpenThree (W : Ideal Jets5) :=
  ∀ p : Jets5, p ≠ 0 → p.totalDegree < p7000 → pderiv 1 p = 0 → pderiv 2 p = 0 → p ∉ W

lemma ClearAxes.takeE (b : ClearAxes W x y) (h : FullRect W f (m+1) (g+1)) :
    FullRect W (pderiv 2 f) m g := by
  intro i hi j hj
  rw [←dmix]
  exact b.step 2 (h i (by omega) j (by omega))
    (by rw [z_mix];exact h _ (by omega) _ (by omega))
    (by rw [v_mix];exact h _ (by omega) _ (by omega))

lemma ClearAxes.takeZ₁ (b : ClearAxes W x y) (he : pderiv 2 f = 0) (h : FullRect W f (m+1) g) :
    FullRect W (pderiv 1 f) m g := by
  intro i hi j hj
  rw [←dmix]
  have h0 := h i (by omega) j hj
  have h1 : pderiv 3 (mix i j f) ∈ W := by rw [z_mix];exact h _ (by omega) _ hj
  exact b.step 1 h0 h1 (b.extendV h0 (emix he i j) h1)

lemma ClearAxes.takeZ₂ (b : ClearAxes W x y) (he : pderiv 2 f = 0) (h : FullRect W f m (g+1)) :
    FullRect W (pderiv 1 f) m g := by
  intro i hi j hj
  rw [←dmix]
  have h0 := h i hi j (by omega)
  have h1 : pderiv 4 (mix i j f) ∈ W := by rw [v_mix];exact h _ hi _ (by omega)
  exact b.step 1 h0 (b.extend h0 (emix he i j) h1) h1


lemma ClearAxes.escape (b : ClearAxes W x y) (hf : OpenThree W)
    (hs : f.totalDegree < p7000) (hn : f ≠ 0)
    (hc : Band f m g w) (hw : w ≤ m+g) : ¬ FullRect W f m g := by
  induction w using Nat.strong_induction_on generalizing f m g with
  | ind w ih =>
    intro hh
    by_cases he : pderiv 2 f = 0
    · by_cases hz : pderiv 1 f = 0
      · exact hf f hn hs hz he (hh 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      obtain ⟨a,ha,hpos⟩ := nonempty_d hz
      have h1 := (hc a ha).2.2
      have hs' := (dsmall 1 f).trans_lt hs
      cases m with
      | succ m => exact ih (w-1) (by omega) hs' hz (hc.dZ he hs m g) (by omega) (b.takeZ₁ he hh)
      | zero =>
        cases g with
        | zero => omega
        | succ g => exact ih (w-1) (by omega) hs' hz (hc.dZ he hs 0 g) (by omega) (b.takeZ₂ he hh)
    · obtain ⟨a,ha,hpos⟩ := nonempty_d he
      obtain ⟨hm,hg,h1⟩ := hc a ha
      cases m with
      | zero => omega
      | succ m =>
        cases g with
        | zero => omega
        | succ g =>
          exact ih (w-2) (by omega) ((dsmall 2 f).trans_lt hs) he hc.dE (by omega) (b.takeE hh)


end Rect

end
end Koala7054

end RectClearOpen7054

section RectNoBase7054

set_option maxHeartbeats 430000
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
local instance stemNoBase : CommRing Poly5 := inferInstance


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

structure Fan (R₀ : Ramp) (m d : ℕ) : Prop where
  square : SquareSteps R₀ m
  seed : ∃ f ∈ R₀.floor 0, f ≠ 0 ∧ (pack BaseField f).totalDegree < p7000 ∧
    Band (pack BaseField f) m m (m+m) ∧ ∀ r ∈ (pack BaseField f).support, r 2 ≤ d

theorem Fan.make {c : Class4}
    (ht : ¬baseOf (bank M F A c b m m) ⊥)
    (hc : c.1.1 + c.2 + b < p7000) (hu : c.1.2.2.1 ≤ d) (hd : d ≤ m)
    (hw : c.1.2.2.2 ≤ m + m) : Fan (staircase M F A c b m ht) m d := by
  refine ⟨staircase.square ht,?_⟩
  have ht' := ht
  unfold baseOf at ht'
  push Not at ht'
  obtain ⟨p,hp,hp0⟩ := ht'
  have pp := (mem_bank.mp hp).1
  refine ⟨p,hp,by simpa using hp0,(box_total pp).trans_lt hc,?_,?_⟩
  · intro r hr
    obtain ⟨_,he,hw',_⟩ := box5 pp hr
    exact ⟨he.trans (hu.trans hd),he.trans (hu.trans hd),hw'.trans hw⟩
  · intro r hr
    exact (box5 pp hr).2.1.trans hu

lemma Fan.no_base (h : Fan R₀ m d)
    (ha : ClearAxes (liftIdeal V) x y)
    (hf : OpenThree (liftIdeal V)) : ¬baseOf (R₀.floor m) V := by
  intro hb
  obtain ⟨f,hf',hf0,hfs,hfb,_⟩ := h.seed
  have hv := h.square (Nat.zero_le _) le_rfl hb hf'
  exact ha.escape hf hfs ((pack BaseField).injective.ne (by simpa using hf0)) hfb le_rfl hv


end Ladder
end Rect

end
end Koala7054

end RectNoBase7054

section RectHyperPow7054

set_option maxHeartbeats 430000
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


lemma height_generator (hp : W.IsPrime) (hd : dim W = 4) :
    ∃ g, W = Ideal.span {g} :=
  (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (hyper_height hp hd)).principal

lemma movingAt.generator {z : Fin 5} (h : movingAt W z) (he : W = Ideal.span {q}) :
    pderiv z q ∉ W := by
  obtain ⟨p,hp,hz⟩ := h
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp (show p ∈ Ideal.span {q} by rwa [←he])
  intro hv
  have hq : q ∈ W := he.symm ▸ Ideal.mem_span_singleton_self q
  apply hz
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact W.add_mem (W.mul_mem_right _ hq) (W.mul_mem_left _ hv)

lemma hyper_pow (hp : W.IsPrime) (he : W = Ideal.span {q}) (ha : movingAt W t)
    (hn : n ≤ p7000) (hf : ∀ k < n, ((pderiv t)^[k]) f ∈ W) : q^n ∣ f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hh := hf 0 (by omega)
    rw [Function.iterate_zero_apply,he] at hh
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hh
    rw [hu,mul_comm q] at hf ⊢
    rw [pow_succ]
    refine mul_dvd_mul (ih (by omega) ?_) dvd_rfl
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k hi =>
      have hlo : ∀ j < k, ((pderiv t)^[j]) u ∈ W := fun j hj => hi j hj (by omega)
      have hq : q ∈ W := he.symm ▸ Ideal.mem_span_singleton_self q
      have hz := first_order (pderiv t) k hlo hq
      have hv := (W.sub_mem_iff_right (hf (k+1) (by omega))).mp hz
      have hc : ((k:Jets5)+1) ∉ W := by
        rw [←Nat.cast_succ]
        exact small_cast5 W (by omega) (by omega)
      exact (hp.mem_or_mem ((hp.mem_or_mem hv).resolve_right (ha.generator he))).resolve_left hc

lemma awake.pow (h : awake W) (hp : W.IsPrime) (hd : dim W = 4) (he : W = Ideal.span {q})
    (hn : n ≤ p7000) (hf : front W 1 1 n f) : q^n ∣ f := by
  have hh (t : Fin 5) (ht : movingAt W t) : q^n ∣ f := by
    apply hyper_pow hp he ht hn
    intro i hi
    have he' := h.normal (t:=t) (c:=1) hp hd hf le_rfl le_rfl 0 0 i (by omega)
    simpa [diff,mix] using he'
  exact h.elim (hh 3) (hh 4)

end Rect

end
end Koala7054

end RectHyperPow7054

section RectHyperBound7054

set_option maxHeartbeats 430000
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


lemma hyper_linked (hp : W.IsPrime) (hd : dim W = 4)
    (hz : movingAt W 3) (hv : movingAt W 4) : linked W :=
  fun _ hf => ⟨fun hh => hyper_singular hp hd hz hf hh 4,fun hh => hyper_singular hp hd hv hf hh 3⟩

lemma hyper_power_size (hp : W.IsPrime) (hd : dim W = 4) (h : awake W)
    (hn : n ≤ p7000) (hf : front W 1 1 n f) (hf0 : f ≠ 0)
    (ht : movingAt W t) : n ≤ f.degreeOf t := by
  obtain ⟨z,hz⟩ := height_generator hp hd
  have hpos : 0 < z.degreeOf t := by
    by_contra! h0
    apply ht.generator hz
    rw [pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero h0)]
    exact Ideal.zero_mem _
  have hz0 : z ≠ 0 := by intro h0;simp [h0] at hpos
  obtain ⟨r,hr⟩ := h.pow hp hd hz hn hf
  have hr0 : r ≠ 0 := by intro h0;exact hf0 (by rw [hr,h0,mul_zero])
  rw [hr,degreeOf_mul_eq (pow_ne_zero _ hz0) hr0,degreeOf_pow_eq _ _ _ hz0]
  exact (Nat.le_mul_of_pos_right _ hpos).trans (Nat.le_add_right _ _)

theorem hyper_order {d : ℕ} (hp : W.IsPrime) (hd : dim W = 4) (he : movingAt W 2)
    (hn : n ≤ 100) (hf : FullRect W f n n) (hf0 : f ≠ 0)
    (hu : ∀ r ∈ f.support, r 2 ≤ d) :
    (awake W → n + 1 ≤ d) ∧ (movingAt W 3 → movingAt W 4 → n+n+1 ≤ d) := by
  have hb : f.degreeOf 2 ≤ d := by rw [degreeOf_eq_sup];exact Finset.sup_le hu
  constructor
  · intro h
    have hh : front W 1 1 (n+1) f := front.rectangle hf (by omega) (by omega)
    exact (hyper_power_size hp hd h (by unfold p7000;omega) hh hf0 he).trans hb
  · intro hz hv
    have hh := (hyper_linked hp hd hz hv).triangle hf
    exact (hyper_power_size hp hd (.inl hz) (by unfold p7000;omega) hh hf0 he).trans hb

end Rect

end
end Koala7054

end RectHyperBound7054

section RectRegular7054

set_option maxHeartbeats 570000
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
local instance stemRegular : CommRing Poly5 := inferInstance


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

/-- Exceptional divisors and components are separated by their
differential ranks, and by the projection on (Y,z,v). -/
structure Regular (R₀ : Ramp) (P : Ideal Poly5) (m b : ℕ) : Prop where
  divisors : ∀ V, V.IsPrime → V ≤ P → d5 V = 4 → baseOf (R₀.floor 0) V →
    movingAt (liftIdeal V) 3 ∧ movingAt (liftIdeal V) 4 ∧ movingAt (liftIdeal V) 2
  double : ∀ V, V.IsPrime → V ≤ P → d5 V = 3 → baseOf (R₀.floor b) V →
    ∃ x y, Axes (liftIdeal V) x y
  free : ∀ V, V.IsPrime → V ≤ P → d5 V = 3 → baseOf (R₀.floor m) V →
    OpenThree (liftIdeal V) ∧ ∃ x y, ClearAxes (liftIdeal V) x y

lemma Regular.cap (h : Regular R₀ P m b) (hf : Fan R₀ m j)
    (hd : j ≤ d+d) (hm : d ≤ m) (ht : m < 100) :
    ClearPeaks R₀ P d b := by
  refine ⟨?_,fun V hv hl he hb => .inl (h.divisors V hv hl he hb).1,h.double⟩
  intro V hv hl he hb
  have hu := R₀.cap_bot hb hv
  obtain ⟨hz,hw,ha⟩ := h.divisors V hv hl (by omega) (base_weaken hb (Nat.zero_le _))
  obtain ⟨f,hf',hf0,_,_,hfe⟩ := hf.seed
  have ho := hf.square (Nat.zero_le _) hm hb hf'
  have hp : (liftIdeal V).IsPrime := Ideal.map_isPrime_of_equiv _
  have hh := (hyper_order hp (show d5 V = 4 by omega) ha (by omega : d ≤ 100) ho
    ((pack BaseField).injective.ne (by simpa using hf0)) hfe).2 hz hw
  omega

lemma Regular.open_last (h : Regular R₀ P m b) (hf : Fan R₀ m j)
    (hc : ClearPeaks R₀ P d b) (hd : d ≤ m) : OpenAt R₀ 3 m P := by
  intro V hv hl he hbase
  have hu : ¬4 ≤ d5 V := fun hg => (hc.cap.raise hd le_rfl) _ hv hl hg hbase
  obtain ⟨ho,x,y,ha⟩ := h.free V hv hl (by omega) hbase
  exact hf.no_base ha ho hbase

lemma Regular.countsAt {γ : K} {T₀ : Tables}
    (h : Regular R₀ (mark M F γ) m b)
    (hf : Fan R₀ m j) (hd : j ≤ d+d)
    (ht : Multipliers m n d b T₀) (hh : baseOf (R₀.floor m) (mark M F γ)) :
    CountsAt π m T₀ A M F γ := by
  have hq := ht.qmax
  have he := ht.qle
  have hn := ht.step
  have hc := h.cap hf hd (by omega) ht.bound
  exact ht.countsAt hc hf.square ⟨point_prime _ _,dim_point _ _,hh,hc.cap.raise (by omega) le_rfl,
    h.open_last hf hc (by omega),ht.step⟩


end Ladder
end Rect

end
end Koala7054

end RectRegular7054

section RectRegularSum7054

set_option maxHeartbeats 430000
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
local instance stemRegularSum : CommRing Poly5 := inferInstance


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

variable {T₀ : Tables}

theorem Edition.regular (h : Edition R₀ M T₀) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hA : A ⊆ Γ) (hs : Δ ⊆ A)
    (hf : Fan R₀ m j) (hd : j ≤ d+d)
    (ht : Multipliers m n d b T₀)
    (hh : ∀ γ ∈ A, baseOf (R₀.floor m) (mark M F γ))
    (hr : ∀ γ ∈ Δ, Regular R₀ (mark M F γ) m b) :
    (Δ.card:ℚ) ≤ T₀.total := by
  obtain ⟨π⟩ := R₀.pilot n
  exact h.charge (π:=π) (F:=F) rule hm hA hs
    (fun γ hγ => (hr γ hγ).countsAt hf hd ht (hh γ (hs hγ)))

theorem bank_regular {c : Class4} {B₀ : ℕ}
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hA : A ⊆ Γ) (hs : Δ ⊆ A)
    (ht : ¬baseOf (bank M F A c B₀ m m) ⊥)
    (hc : c.1.1 + c.2 + B₀ < p7000) (hu : c.1.2.2.1 ≤ m)
    (hw : c.1.2.2.2 ≤ m + m)
    (he : Edition (staircase M F A c B₀ m ht) M T₀)
    (hd : c.1.2.2.1 ≤ d+d) (hh : Multipliers m n d b T₀)
    (hr : ∀ γ ∈ Δ, Regular (staircase M F A c B₀ m ht) (mark M F γ) m b) :
    (Δ.card:ℚ) ≤ T₀.total :=
  he.regular rule hm hA hs (Fan.make ht hc le_rfl hu hw) hd hh
    (fun _ hγ => bank_marks hγ) hr


end Ladder
end Rect

end
end Koala7054

end RectRegularSum7054

section RectDenseDeriv7054

set_option maxHeartbeats 570000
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
local instance denseRingDenseDeriv : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

lemma pderiv_size {g : Poly4} (h : HasCap4 g C) (i : Fin 4) :
    HasCap4 (pderiv i g) C := by
  intro m hm
  rw [mem_support_iff,coeff_pderiv] at hm
  have hn : g.coeff (m + Finsupp.single i 1) ≠ 0 := fun he => hm (by simp [he])
  have hh := h _ (mem_support_iff.mpr hn)
  simp only [Support4Cap,Set.mem_ofPred_eq,Finsupp.add_apply] at hh ⊢
  omega

def lower (t : Fin 5) (f : Poly5) : Poly5 := (pack BaseField).symm (pderiv t (pack BaseField f))

lemma packed_lower (t : Fin 5) (f : Poly5) :
    pack BaseField (lower t f) = pderiv t (pack BaseField f) := (pack BaseField).apply_symm_apply _

lemma lower_first (i : Fin 4) (f : Poly5) :
    lower i.castSucc f =
      ∑ j ∈ Finset.range (f.natDegree+1), Polynomial.C (pderiv i (f.coeff j)) * Polynomial.X ^ j := by
  apply (pack BaseField).injective
  rw [packed_lower]
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  rw [map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,pderiv_pow,
    pderiv_X_of_ne (show (4:Fin 5) ≠ i.castSucc from (Fin.castSucc_ne_last i).symm),
    pderiv_rename (Fin.castSucc_injective 4),map_mul,map_pow,pack_C,pack_X]
  simp [mul_comm]

lemma lower_size (hf : Size f C b) (i : Fin 5) : Size (lower i f) C b := by
  induction i using Fin.lastCases with
  | last =>
    have hv : lower 4 f = Polynomial.hasseDeriv 1 f := by
      apply (pack BaseField).injective
      rw [packed_lower,pack_v,Polynomial.hasseDeriv_one]
    rw [show Fin.last 4 = 4 by rfl,hv]
    exact hf.deriv 1
  | cast i =>
    rw [lower_first]
    have aux (j : ℕ) (hj : j ∈ range (f.natDegree+1)) :
        Size (Polynomial.C (pderiv i (f.coeff j)) * Polynomial.X ^ j) C b := by
      constructor
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow j).le.trans ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hf.deg))
      intro e
      rw [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial]
      simp only [Finsupp.single_apply]
      split
      · exact pderiv_size (hf.cap j) i
      · exact hasCap4_zero _
    generalize he : range (f.natDegree+1) = S at *
    clear he
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty];exact ⟨by simp,by intro j;simpa using hasCap4_zero C⟩
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj]
      exact sum_size (aux _ (Finset.mem_insert_self _ _)) (ih fun k hk => aux _ (Finset.mem_insert_of_mem hk))


end Ladder
end Rect

end
end Koala7054

end RectDenseDeriv7054

section RectDenseSteps7054

set_option maxHeartbeats 570000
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
local instance denseRingDenseSteps : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e q : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

/-- The two label coordinates have weight q. Each scalar jet coordinate has weight e. -/
def stepWt (e q : ℕ) (t : Fin 5) : ℕ := if t.val < 3 then e else q

def wordWt (e q : ℕ) (w : List (Fin 5)) := (w.map (stepWt e q)).sum

def iterateD : List (Fin 5) → Jets5 → Jets5
  | [], p => p
  | t::w, p => pderiv t (iterateD w p)

def partials (w : List (Fin 5)) (f : Poly5) :=
  (pack BaseField).symm (iterateD w (pack BaseField f))

variable {w w' : List (Fin 5)}

lemma wordWt_append (e q : ℕ) (w w' : List (Fin 5)) :
    wordWt e q (w++w') = wordWt e q w + wordWt e q w' := by simp [wordWt]

lemma iterateD_append (w w' : List (Fin 5)) (p : Jets5) :
    iterateD (w++w') p = iterateD w (iterateD w' p) := by
  induction w <;> simp [iterateD, *]

lemma packed_partials (w : List (Fin 5)) (f : Poly5) :
    pack BaseField (partials w f) = iterateD w (pack BaseField f) :=
  (pack BaseField).apply_symm_apply _

lemma partials_size (hf : Size f C b) (w : List (Fin 5)) : Size (partials w f) C b := by
  induction w with
  | nil => simpa [partials,iterateD] using hf
  | cons i w hw =>
    have he : partials (i::w) f = lower i (partials w f) := by
      apply (pack BaseField).injective
      rw [packed_partials,packed_lower,packed_partials,iterateD]
    exact he.symm ▸ lower_size hw i

lemma iterateD_zero (w : List (Fin 5)) : iterateD w 0 = 0 := by
  induction w <;> simp [iterateD, *]

lemma iterateD_add (w : List (Fin 5)) (p q : Jets5) :
    iterateD w (p+q) = iterateD w p + iterateD w q := by
  induction w <;> simp [iterateD, *]

lemma iterateD_smul (w : List (Fin 5)) (k : BaseField) (p : Jets5) :
    iterateD w (k • p) = k • iterateD w p := by
  induction w <;> simp only [iterateD, *]
  simp [MvPolynomial.smul_eq_C_mul,Derivation.leibniz]

def dense (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ)
    (A : Finset K) (C : Class4) (b e q m : ℕ) : System where
  carrier := {f | Size f C b ∧ ∀ γ ∈ A, ∀ w, wordWt e q w ≤ m →
    iterateD w (pack BaseField f) ∈ liftIdeal (mark M F γ)}
  zero_mem' := by
    refine ⟨⟨by simp,by intro i; simpa using hasCap4_zero C⟩,?_⟩
    intro γ hγ w hw
    rw [map_zero,iterateD_zero]
    exact Ideal.zero_mem _
  add_mem' := by
    intro f r hf hr
    refine ⟨sum_size hf.1 hr.1,?_⟩
    intro γ hγ w hw
    rw [map_add,iterateD_add]
    exact Ideal.add_mem _ (hf.2 γ hγ w hw) (hr.2 γ hγ w hw)
  smul_mem' := by
    intro k f hf
    refine ⟨smul_size hf.1 k,?_⟩
    intro γ hγ w hw
    rw [map_smul,iterateD_smul,MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (hf.2 γ hγ w hw)

lemma dense.marks {γ : K} (hγ : γ ∈ A) : baseOf (dense M F A C b e q m) (mark M F γ) :=
  fun _ hf => mem_pack.mp (hf.2 γ hγ [] (Nat.zero_le _))

lemma dense.shift (hf : f ∈ dense M F A C b e q m) (h : n + wordWt e q w ≤ m) :
    partials w f ∈ dense M F A C b e q n := by
  refine ⟨partials_size hf.1 _,?_⟩
  intro γ hγ l hl
  rw [packed_partials,←iterateD_append]
  exact hf.2 γ hγ _ (by rw [wordWt_append];omega)

def weightedRamp (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ)
    (A : Finset K) (C : Class4) (b e q m : ℕ)
    (h : ¬baseOf (dense M F A C b e q m) ⊥) : Ramp where
  floor := fun j => dense M F A C b e q (m-j)
  rises := by
    intro i j hij f hf
    exact ⟨hf.1,fun γ hγ w hw => hf.2 γ hγ w (by omega)⟩
  starts := h

def Deep (R₀ : Ramp) (e q m : ℕ) :=
  ∀ {i j : ℕ} {V : Ideal Poly5} {f : Poly5}, j ≤ m →
    baseOf (R₀.floor j) V → f ∈ R₀.floor i → ∀ w, i + wordWt e q w ≤ j →
      iterateD w (pack BaseField f) ∈ liftIdeal V

lemma weightedRamp.deep (h : ¬baseOf (dense M F A C b e q m) ⊥) :
    Deep (weightedRamp M F A C b e q m h) e q m := by
  intro i j V f hj hv hf w hw
  rw [←packed_partials,mem_pack]
  exact hv _ (dense.shift (m:=m-i) (n:=m-j) (w:=w) (M:=M) (F:=F) (A:=A)
    (C:=C) (b:=b) (e:=e) (q:=q) hf (by omega))


end Ladder
end Rect

end
end Koala7054

end RectDenseSteps7054

section RectDenseOrder7054

set_option maxHeartbeats 570000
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
local instance denseRingDenseOrder : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e q : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

lemma wordWt_copies (e q : ℕ) (i : Fin 5) (n : ℕ) :
    wordWt e q (List.replicate n i) = stepWt e q i * n := by
  simp [wordWt,mul_comm]

lemma iterateD_copies (i : Fin 5) (n : ℕ) (p : Jets5) :
    iterateD (List.replicate n i) p = (pderiv i)^[n] p := by
  induction n <;> simp [List.replicate_succ,iterateD,Function.iterate_succ_apply', *]

lemma stepWt_le (hqe : q ≤ e) (t : Fin 5) : stepWt e q t ≤ e := by
  unfold stepWt;split <;> omega

lemma stepWt_ge (hqe : q ≤ e) (t : Fin 5) : q ≤ stepWt e q t := by
  unfold stepWt;split <;> omega

lemma Deep.order (h : Deep R₀ e q m) (hj : j ≤ m)
    (hb : baseOf (R₀.floor j) V) (hf : f ∈ R₀.floor k) :
    front (liftIdeal V) q q (j+1-k) (pack BaseField f) := by
  intro r s hrs
  have h' := h hj hb hf (List.replicate r 3 ++ List.replicate s 4) (by
    rw [wordWt_append,wordWt_copies,wordWt_copies]
    change k + (q*r + q*s) ≤ j
    omega)
  rw [iterateD_append,iterateD_copies,iterateD_copies] at h'
  exact h'

lemma Deep.full (h : Deep R₀ e q m) (hqe : q ≤ e) (hj : j ≤ m)
    (hb : baseOf (R₀.floor j) V) (hf : f ∈ R₀.floor k) (t : Fin 5) :
    van t (liftIdeal V) q q e (j+1-k) (pack BaseField f) := by
  intro r s l hrs
  have h' := h hj hb hf (List.replicate l t ++ (List.replicate r 3 ++ List.replicate s 4)) (by
    rw [wordWt_append,wordWt_append,wordWt_copies,wordWt_copies,wordWt_copies]
    change k + (stepWt e q t * l + (q*r + q*s)) ≤ j
    have hw := Nat.mul_le_mul_right l (stepWt_le hqe t)
    omega)
  rw [iterateD_append,iterateD_append,iterateD_copies,iterateD_copies,iterateD_copies] at h'
  exact h'

lemma Deep.square (h : Deep R₀ e 1 m) (hj : j ≤ m)
    (hb : baseOf (R₀.floor j) V) (hf : f ∈ R₀.floor k) (ha : k + a + b ≤ j) :
    orderAt V a b f := fun _ _ _ _ => h.order hj hb hf _ _ (by omega)


end Ladder
end Rect

end
end Koala7054

end RectDenseOrder7054

section RectDenseCharge7054

set_option maxHeartbeats 570000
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
local instance denseRingDenseCharge : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e q : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

/-- The finite-characteristic correction costs at most one part in ten thousand. -/
lemma dense_correction (hn : d+m+l ≤ 12000)
    {w : ℕ} (hq : 0 < q) (he : 0 < e) (hw : 10001*q*q*e*w ≤ 10000*(l*m*d)) (hp : 0 < w) :
    (6*q*q*e)*(p7000+d+m+l)^3*(w-1) < p7000^3*(6*l*m*d) := by
  have h1 : p7000+d+m+l ≤ p7000+12000 := by omega
  have h2 : (p7000+d+m+l)^3 * 10000 ≤ p7000^3 * 10001 :=
    (Nat.mul_le_mul_right 10000 (Nat.pow_le_pow_left h1 3)).trans (by decide +kernel)
  apply Nat.lt_of_mul_lt_mul_right (a := 10000)
  calc
    _ = 6*((p7000+d+m+l)^3*10000)*(q*q*e*(w-1)) := by ring
    _ ≤ 6*(p7000^3*10001)*(q*q*e*(w-1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 6*p7000^3*(10001*q*q*e*(w-1)) := by ring
    _ < 6*p7000^3*(10001*q*q*e*w) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by decide)
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ 6*p7000^3*(10000*(l*m*d)) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

lemma Warrants.dense (h : Warrants W [f,r,s] n)
    (hx : Axes (liftIdeal W) x y) (ht : Axis (liftIdeal W) t p) (hq : 0 < q) (he : 0 < e)
    (hf : van t (liftIdeal W) q q e l (pack BaseField f))
    (hr : van t (liftIdeal W) q q e m (pack BaseField r))
    (hs : van t (liftIdeal W) q q e d (pack BaseField s))
    (hn : d+m+l ≤ 12000) (hw : 10001*q*q*e*j ≤ 10000*(l*m*d)) : j ≤ n := by
  have hp := h.path.stop
  apply h.length hp
  rw [of_three,trio_span,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  by_cases hj : 0 < j
  · have hpos : 0 < 10000*(l*m*d) := (show 0 < 10001*q*q*e*j by positivity).trans_le hw
    have h₁ : 0 < l := Nat.pos_of_ne_zero fun hl => by simp [hl] at hpos
    have h₂ : 0 < m := Nat.pos_of_ne_zero fun hm => by simp [hm] at hpos
    have h₃ : 0 < d := Nat.pos_of_ne_zero fun hd => by simp [hd] at hpos
    exact weighted_length hx ht hq hq he hf h₁ hr h₂ hs h₃
      (dense_correction hn hq he hw hj)
  simp [Nat.eq_zero_of_not_pos hj]

lemma Deep.bill3 (h : Deep R₀ e q m) (hq : 0 < q) (hqe : q ≤ e)
    (h₀ : RecordAt R₀ W a b f r s) (hn : n ≤ m)
    (hb : baseOf (R₀.floor n) W) (hL : Warrants W [f,r,s] l)
    (hw : transverse3 W) (hmax : n < 4000)
    (hpay : 10001*q*q*e*j ≤ 10000*((n+1)*(n+1-a)*(n+1-b))) : j ≤ l := by
  obtain ⟨⟨x,y,hxy⟩,t,_,p,ht⟩ := hw
  exact hL.dense hxy ht hq (by omega) (h.full hqe hn hb h₀.head t) (h.full hqe hn hb h₀.mid t)
    (h.full hqe hn hb h₀.tail t) (by omega) hpay


end Ladder
end Rect

end
end Koala7054

end RectDenseCharge7054
