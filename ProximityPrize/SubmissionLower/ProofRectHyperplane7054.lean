import ProximityPrize.SubmissionLower.ProofRectTriangle7054
import ProximityPrize.SubmissionLower.ProofRectEdition7054
import ProximityPrize.SubmissionLower.LiftTower7049

set_option autoImplicit false
set_option Elab.async false

section RectHyperplane7054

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


open IsLocalRing Koala6977.Shadow
open Koala6979.Link14 (dimensions ht_finite)

lemma hyper_height (hp : W.IsPrime) (hd : dim W = 4) : W.height = 1 := by
  have eq := ENat.natCast_toNat (ht_finite hp)
  have he : dim W + W.height.toNat = 5 := (dimensions hp _ eq.symm).1
  have he' : W.height.toNat = 1 := by omega
  rw [←eq,he']; rfl

lemma hyper_singular (hp : W.IsPrime) (hd : dim W = 4)
    {z : Fin 5} (hm : movingAt W z)
    (hf : f ∈ W) (hz : pderiv z f ∈ W) (t : Fin 5) : pderiv t f ∈ W := by
  have := hp
  let L := Localization.AtPrime W
  let E := ResidueField L
  let ev := evalAtPrime W
  obtain ⟨g,hg,hgm⟩ := hm
  have he : Module.finrank E (CotangentSpace L) = 1 := by
    have hr := (IsRegularLocalRing.iff_finrank_cotangentSpace L).mp inferInstance
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height W L,hyper_height hp hd] at hr
    exact_mod_cast hr
  by_contra hne
  let v : Fin 2 → Jets5 := ![g,f]
  have hv : ∀ i, v i ∈ W := by intro i; fin_cases i <;> assumption
  have hlin : LinearIndependent E (fun i => ct W (v i) (hv i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvan (r : Fin 5) :
        c 0 * ev (pderiv r g) + c 1 * ev (pderiv r f) = 0 := by
      have hh := differential_relation W (pderiv r) v hv c hc
      rw [Fin.sum_univ_two] at hh
      exact hh
    have h0 : c 0 = 0 := by
      have hz' := hvan z
      rw [show ev (pderiv z f) = 0 from (evalAtPrime_zero W _).mpr hz,mul_zero,add_zero] at hz'
      exact (mul_eq_zero.mp hz').resolve_right (fun hh => hgm ((evalAtPrime_zero W _).mp hh))
    have h1 : c 1 = 0 := by
      have ht := hvan t
      rw [h0,zero_mul,zero_add] at ht
      exact (mul_eq_zero.mp ht).resolve_right (fun hh => hne ((evalAtPrime_zero W _).mp hh))
    intro i
    fin_cases i <;> assumption
  have hc := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin,he] at hc
  omega

end Rect

end
end Koala7054

end RectHyperplane7054

section RectWake7054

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


def awake (W : Ideal Jets5) := movingAt W 3 ∨ movingAt W 4

lemma awake.singular (h : awake W) (hp : W.IsPrime) (hd : dim W = 4)
    (hf : f ∈ W) (hz : pderiv 3 f ∈ W) (hv : pderiv 4 f ∈ W) (t : Fin 5) :
    pderiv t f ∈ W :=
  h.elim (fun he => hyper_singular hp hd he hf hz t) (fun he => hyper_singular hp hd he hf hv t)

lemma awake.normal (h : awake W) (hp : W.IsPrime) (hd : dim W = 4) (hf : front W a b n f)
    (ha : a ≤ c) (hb : b ≤ c) : van t W a b c n f := by
  intro i j k
  induction k generalizing i j with
  | zero =>
    intro hs
    rw [diff_zero]
    exact hf _ _ (by omega)
  | succ k ih =>
    intro hs
    rw [Nat.mul_succ] at hs
    have hz : pderiv 3 (diff t i j k f) ∈ W := by
      rw [diff,(commute5 3 t).iterate_right k _,z_mix]
      exact ih _ _ (by rw [Nat.mul_succ];omega)
    have hv : pderiv 4 (diff t i j k f) ∈ W := by
      rw [diff,(commute5 4 t).iterate_right k _,v_mix]
      exact ih _ _ (by rw [Nat.mul_succ];omega)
    rw [diff,Function.iterate_succ_apply']
    exact h.singular hp hd (ih i j (by omega)) hz hv _

lemma front.extend_hyper {V : Ideal Jets5} (hh : front W a b n f) (hv : V ≤ W)
    (h : awake V) (hp : V.IsPrime) (hd : dim V = 4) (hf : front V a b l f)
    (ha : a ≤ c) (hb : b ≤ c) (hna : n+a ≤ l+c) (hnb : n+b ≤ l+c) :
    van t W a b c n f := by
  let d := max a b
  have hdc : d ≤ c := max_le ha hb
  have hnd : n+d ≤ l+c := by unfold d; omega
  intro i j k hk
  cases k with
  | zero =>
    rw [diff_zero]
    exact hh _ _ (by omega)
  | succ k =>
    rw [Nat.mul_succ] at hk
    apply hv
    apply h.normal hp hd hf (le_max_left _ _) (le_max_right _ _)
    rw [Nat.mul_succ]
    have he : d*k ≤ c*k := Nat.mul_le_mul_right _ hdc
    unfold d at *
    omega

end Rect

end
end Koala7054

end RectWake7054

section RectLaunch7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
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
local instance stemLaunch : CommRing Poly5 := inferInstance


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

/-- Conditions on the first two levels where a component can be avoided. -/
structure ClearPeaks (R₀ : Ramp) (P : Ideal Poly5) (d b : ℕ) : Prop where
  cap : OpenAt R₀ 4 d P
  first : ∀ V, V.IsPrime → V ≤ P → d5 V = 4 →
    baseOf (R₀.floor 0) V → awake (liftIdeal V)
  second : ∀ V, V.IsPrime → V ≤ P → d5 V = 3 →
    baseOf (R₀.floor b) V → ∃ x y, Axes (liftIdeal V) x y

def DoubleAxis (R₀ : Ramp) (W : Ideal Poly5) (j : ℕ) :=
  ∃ V, V.IsPrime ∧ V ≤ W ∧ d5 V = 3 ∧ baseOf (R₀.floor (j-1)) V ∧
    ∃ x y, Axes (liftIdeal V) x y

lemma ClearPeaks.split (h : ClearPeaks R₀ P d b) (hl : W ≤ P)
    (r₀ : RecordAt R₀ W α β f r s) :
    α ≤ d ∧ ((α < β ∧ DoubleAxis R₀ W β) ∨ β = α ∨ β ≤ b) := by
  refine ⟨r₀.first.le (h.cap.along hl) le_rfl,?_⟩
  have := r₀.order
  by_cases h1 : β = α
  · exact .inr (.inl h1)
  by_cases hb : β ≤ b
  · exact .inr (.inr hb)
  obtain ⟨V,hv,hw,hd,he⟩ := r₀.second.witness r₀.first.1 (by omega)
  exact .inl ⟨by omega,V,hv,hw,hd,he,h.second V hv (hw.trans hl) hd (base_weaken he (by omega))⟩

lemma DoubleAxis.weight (h : DoubleAxis R₀ W β)
    (hr : RecordAt R₀ W α β f r s) (ha : α < β)
    (hs : SquareSteps R₀ m) (hb : β ≤ m) (hm : m ≤ 100)
    (hw : Warrants W ([f,r]++l) w) (hd : d5 W + l.length = 3) : β * (β-α) ≤ w := by
  obtain ⟨V,hv,hl,hdv,he,x,y,hxy⟩ := h
  have hf := hs.lead _ (by omega : β-1 ≤ m) he hr.head
  have hr' := hs.lead _ (by omega : β-1 ≤ m) he hr.mid
  rw [show β-1+1 = β by omega,Nat.sub_zero] at hf
  rw [show β-1+1 = β by omega] at hr'
  exact hw.twin hv hl (hdv.trans hd.symm) hxy hf hr' (by omega) (by omega) (by omega) (by omega)

end Ladder
end Rect

end
end Koala7054

end RectLaunch7054

section RectFirstLine7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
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
local instance stemFirstLine : CommRing Poly5 := inferInstance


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

lemma ClearPeaks.head (h : ClearPeaks R₀ P d b) (hl : W ≤ P)
    (hr : RecordAt R₀ W α β f r s) (hs : SquareSteps R₀ m) (ha : α ≤ n) (hn : n ≤ m)
    (hw : baseOf (R₀.floor n) W) :
    thickAt W t₀ (n+1-α+1) (n+1) f := by
  have hf : leadAt W (n+1) f := hs.lead n hn hw hr.head
  by_cases hh : α = 0
  · exact hf.short (by omega)
  obtain ⟨V,hv,hwv,hd,he⟩ := hr.first.at_last (by omega)
  have hd' := R₀.cap_bot he hv
  have hms := h.first V hv (hwv.trans hl) (by omega) (base_weaken he (Nat.zero_le _))
  have hf' := hs.lead _ (by omega : α-1 ≤ m) he hr.head
  have hv' : (liftIdeal V).IsPrime := by exact Ideal.map_isPrime_of_equiv _
  exact hf.extend_hyper (Ideal.map_mono hwv) hms hv' (show d5 V = 4 by omega) hf'
    (by omega) (by omega) (by omega) (by omega)

lemma DoubleAxis.both (h : DoubleAxis R₀ W β)
    (hr : RecordAt R₀ W α β f r s) (hs : SquareSteps R₀ m) (ha : α < β) (hb : β ≤ n)
    (hn : n ≤ m) (hw : baseOf (R₀.floor n) W) :
    thickAt W t₀ (n+1-β+1) (n+1) f ∧ thickAt W t₀ (n+1-β+1) (n+1-α) r := by
  obtain ⟨V,hv,hl,hd,he,x,y,hxy⟩ := h
  have hf : leadAt W (n+1) f := hs.lead n hn hw hr.head
  have hr' := hs.lead n hn hw hr.mid
  have hfp := hs.lead _ (by omega : β-1 ≤ m) he hr.head
  have hrp := hs.lead _ (by omega : β-1 ≤ m) he hr.mid
  have hl' : liftIdeal V ≤ liftIdeal W := Ideal.map_mono hl
  exact ⟨hf.extend hl' hxy hd hfp (by omega) (by omega) (by omega) (by omega),
    hr'.extend hl' hxy hd hrp (by omega) (by omega) (by omega) (by omega)⟩


end Ladder
end Rect

end
end Koala7054

end RectFirstLine7054

section RectLightFee7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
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
local instance stemLightFee : CommRing Poly5 := inferInstance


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

lemma Warrants.light (h : Warrants W [f,r,s] w) (hxy : Axes (liftIdeal W) x y)
    (ha : Axis (liftIdeal W) t₀ q)
    (hn : N ≤ 100) (hab : α ≤ β) (hb : β < N)
    (hf : thickAt W t₀ (N-α+1) N f)
    (hr : leadAt W (N-α) r)
    (hs : leadAt W (N-β) s)
    (hw : (N-α+1)*j ≤ N*(N-α)*(N-β)) : j ≤ w := by
  have hp := h.path.stop
  apply h.length hp
  rw [of_three,trio_span,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  by_cases h0 : 0 < j
  · have hu : N*(N-α)*(N-β) ≤ 1000000 :=
      Nat.mul_le_mul (Nat.mul_le_mul hn (by omega : N-α ≤ 100)) (by omega : N-β ≤ 100)
    exact weighted_length hxy ha (by decide) (by decide) (Nat.succ_pos _)
      hf (by omega) (hr.short (by omega)) (by omega) (hs.short (by omega)) (by omega)
      (ratio_three (by omega) hu (by omega) hw h0)
  simp [Nat.eq_zero_of_not_pos h0]

lemma SquareSteps.line (h : SquareSteps R₀ m) (hr : RecordAt R₀ W α β f r s)
    (hn : n ≤ m) (hm : m < 100) (hb : β+j ≤ n+1)
    (hu : baseOf (R₀.floor n) W) (hw : Warrants W [f,r,s] w)
    (hv : movingAt (liftIdeal W) 4) : j ≤ w := by
  by_cases ht : 0 < j
  · have hv' : ∀ y ∈ R₀.floor β, orderAt W 0 (n-β) y := by
      intro y hy i _ z hz
      exact h (show β ≤ n by omega) hn hu hy i (by omega) z hz
    refine le_trans (show j ≤ n-β+1 by omega) (hw.line hv (by unfold p7000;omega) ?_)
    intro y hy
    apply hv'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact R₀.rises (Nat.zero_le _) hr.head
    · exact R₀.rises hr.order hr.mid
    · exact hr.tail
  omega


end Ladder
end Rect

end
end Koala7054

end RectLightFee7054

section RectLadderRate7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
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
local instance stemLadderRate : CommRing Poly5 := inferInstance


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

structure Multipliers (m n d b : ℕ) (T₀ : Tables) where
  bound : m < 100
  step : n ≤ m
  q : ℕ
  small : ℕ
  threshold : ℕ
  qmax : max d b ≤ q
  qle : q ≤ n
  len : T₀.B.surface.w ≤ (q+1)*(q+1-d)
  main : (n+1-q+1)*T₀.B.surface.w ≤ (n+1)*(n+1-d)*(n+1-q)
  weak : (n+1-d+1)*T₀.B.surface.w ≤ (n+1)*(n+1-d)*(n+1-max d b)
  smax : max d b ≤ small
  sline : small+T₀.B.flat.w ≤ n+1
  scol : T₀.B.flat.w ≤ (small+1)*(small+1-d)
  tmax : max d b ≤ threshold
  tle : threshold ≤ m
  tcol : T₀.endFee.w ≤ (threshold+1)*(threshold+1-d)
  cut : Slice (m-threshold) (m-threshold) (m-n) (m-n) T₀.endFee.w

variable {T₀ : Tables}

lemma rate_mono {w x x' y y' : ℕ} (hu : (x+1)*w ≤ y*x)
    (hx : x ≤ x') (hy : y ≤ y') : (x'+1)*w ≤ y'*x' := by
  have hw : w ≤ y := by nlinarith
  exact le_trans (by nlinarith only [hu,Nat.mul_le_mul_left (x'-x) hw,
    show (x'-x)*w + x*w = x'*w by rw [← Nat.add_mul, Nat.sub_add_cancel hx],
    show (x'-x)*y + x*y = x'*y by rw [← Nat.add_mul, Nat.sub_add_cancel hx]]
      : (x'+1)*w ≤ y*x') (Nat.mul_le_mul_right x' hy)

lemma Multipliers.pay_light (h : Multipliers m n d b T₀) (ha : α ≤ d) (hb : β ≤ max d b) :
    (n+1-α+1)*T₀.B.surface.w ≤ (n+1)*(n+1-α)*(n+1-β) := by
  rw [mul_right_comm (n+1)]
  have hh := h.weak
  rw [mul_right_comm (n+1)] at hh
  apply rate_mono hh (by omega)
  exact Nat.mul_le_mul_left _ (by omega)

lemma Multipliers.pay_main (h : Multipliers m n d b T₀) (ha : α ≤ d) (hb : β ≤ h.q) :
    (n+1-β+1)*T₀.B.surface.w ≤ (n+1)*(n+1-α)*(n+1-β) := by
  apply rate_mono h.main (by omega)
  exact Nat.mul_le_mul_left _ (by omega)


end Ladder
end Rect

end
end Koala7054

end RectLadderRate7054

section RectScalarPort7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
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
local instance stemScalarPort : CommRing Poly5 := inferInstance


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
lemma Multipliers.flat (h : Multipliers m n d b T₀)
    (hh : ClearPeaks R₀ P d b) (hl : W ≤ P)
    (hs : SquareSteps R₀ m) (hW : Port π m W)
    (hr : RecordAt R₀ W α β f r s) (hb : β ≤ m) (hw : Warrants W [f,r,s] w)
    (hv : movingAt (liftIdeal W) 4) : T₀.B.flat.w ≤ w := by
  obtain ⟨ha,hd⟩ := hh.split hl hr
  by_cases he : β ≤ h.small
  · exact hs.line hr h.step h.bound (le_trans (Nat.add_le_add_right he _) h.sline) hW.here hw hv
  have hg := h.smax
  obtain ⟨h',hh'⟩ := hd.resolve_right (by omega)
  refine h.scol.trans (le_trans ?_ (hh'.weight (l:=[s]) hr h' hs hb h.bound.le hw
    (by rw [hW.dim];rfl)))
  exact Nat.mul_le_mul (by omega) (by omega)

lemma Multipliers.main_fee (h : Multipliers m n d b T₀)
    (hh : ClearPeaks R₀ P d b) (hl : W ≤ P)
    (hs : SquareSteps R₀ m) (hW : Port π m W)
    (hr : RecordAt R₀ W α β f r s) (hb : β ≤ m) (hw : Warrants W [f,r,s] w)
    (hv : transverse3 W) : T₀.B.surface.w ≤ w := by
  obtain ⟨ha,hd⟩ := hh.split hl hr
  have hq := h.qmax
  have hn := h.qle
  have hu := h.bound
  have ho := hr.order
  by_cases hsmall : β ≤ h.q
  · obtain ⟨⟨u,v,hxy⟩,t,_,q,ht⟩ := hv
    have hs' := hs.lead n h.step hW.here hr.tail
    by_cases hlight : β ≤ max d b
    · exact hw.light hxy ht (by have := h.step;omega) hr.order (by omega)
        (hh.head hl hr hs (by omega) h.step hW.here)
        (hs.lead n h.step hW.here hr.mid) hs' (h.pay_light ha hlight)
    obtain ⟨h',hh'⟩ := hd.resolve_right (by omega)
    obtain ⟨hf,hr'⟩ := hh'.both (t₀:=t) hr hs h' (by omega) h.step hW.here
    exact hw.triad (e:=0) hxy ht (by have := h.step;omega) (Nat.zero_le _) hr.order (by omega)
      hf hr' hs' (h.pay_main ha hsmall)
  obtain ⟨h',hh'⟩ := hd.resolve_right (by omega)
  refine h.len.trans (le_trans ?_ (hh'.weight (l:=[s]) hr h' hs hb hu.le hw
    (by rw [hW.dim];rfl)))
  exact Nat.mul_le_mul (by omega) (by omega)


end Ladder
end Rect

end
end Koala7054

end RectScalarPort7054

section RectScalarQuay7054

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
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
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
local instance stemScalarQuay : CommRing Poly5 := inferInstance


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

lemma Multipliers.curve (h : Multipliers m n d b T₀)
    (hh : ClearPeaks R₀ P d b) (hl : W ≤ P)
    (hs : SquareSteps R₀ m) (hW : Quay π m W)
    (hr : RecordAt R₀ W α β f r s) (hb : β ≤ n)
    (ha : a ∈ R₀.floor n) (hw : Warrants W [f,r,s,a] w)
    (hv : ∃ x y, Axes (liftIdeal W) x y) : T₀.endFee.w ≤ w := by
  obtain ⟨hd,ho⟩ := hh.split hl hr
  have hq := h.tmax
  have hu := h.bound
  by_cases he : β ≤ h.threshold
  · obtain ⟨x,y,hxy⟩ := hv
    have hf : ∀ p ∈ R₀.floor β, orderAt W (m-h.threshold) (m-h.threshold) p :=
      fun _ hp => hs h.tle le_rfl hW.here (R₀.rises he hp)
    exact hw.quad hxy (by unfold p7000;omega)
      (hf _ (R₀.rises (Nat.zero_le _) hr.head)) (hf _ (R₀.rises hr.order hr.mid))
      (hf _ hr.tail) (hs h.step le_rfl hW.here ha) h.cut
  obtain ⟨h',hh'⟩ := ho.resolve_right (by omega)
  refine h.tcol.trans (le_trans ?_ (hh'.weight (l:=[s,a]) hr h' hs (hb.trans h.step) hu.le hw
    (by rw [hW.dim];rfl)))
  exact Nat.mul_le_mul (by omega) (by omega)

theorem Multipliers.countsAt {γ : K} (h : Multipliers m n d b T₀)
    (hh : ClearPeaks R₀ (mark M F γ) d b)
    (hs : SquareSteps R₀ m) (safe : Harbor π m (mark M F γ)) :
    CountsAt π m T₀ A M F γ := by
  refine ⟨safe,?_,?_⟩
  · intro W hW hl _
    obtain ⟨i,k,f,r,s,_,hk,hr,hw⟩ := hW.choose ⟨_,_,hl⟩
    exact ⟨h.flat hh hl hs hW hr hk hw,h.main_fee hh hl hs hW hr hk hw⟩
  · intro W hW hl _
    obtain ⟨i,k,f,r,s,a,hk,hr,ha,hw⟩ := hW.choose ⟨_,_,hl⟩
    exact h.curve hh hl hs hW hr hk ha hw


end Ladder
end Rect

end
end Koala7054

end RectScalarQuay7054

section RectClearAxes7054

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


structure ClearAxes (W : Ideal Jets5) (x y : Jets5) extends Axes W x y where
  dim3 : dim W = 3
  xe : pderiv 2 x ∉ W
  ye : pderiv 2 y ∉ W

variable {g w : ℕ}

lemma ClearAxes.step (b : ClearAxes W x y)
    (i : Fin 5) (hf : f ∈ W) (hz : pderiv 3 f ∈ W) (hv : pderiv 4 f ∈ W) :
    pderiv i f ∈ W := b.toAxes.singular b.dim3 hf hz hv i

lemma ClearAxes.extend (b : ClearAxes W x y) (hf : f ∈ W)
    (he : pderiv 2 f = 0) (hv : pderiv 4 f ∈ W) : pderiv 3 f ∈ W := by
  have h := b.step (f:=pderiv 3 f * x - pderiv 3 x * f) 2
    (W.sub_mem (W.mul_mem_left _ b.xmem) (W.mul_mem_left _ hf))
    (by
      simp only [map_sub,Derivation.leibniz,smul_eq_mul]
      rw [mul_comm (pderiv 3 f) (pderiv 3 x),add_sub_add_left_eq_sub]
      exact W.sub_mem (W.mul_mem_right _ b.xmem) (W.mul_mem_right _ hf))
    (by
      simp only [map_sub,Derivation.leibniz,smul_eq_mul]
      exact W.sub_mem (W.add_mem (W.mul_mem_left _ b.vx) (W.mul_mem_right _ b.xmem))
        (W.add_mem (W.mul_mem_left _ hv) (W.mul_mem_right _ hf)))
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,he,mul_zero,zero_add] at h
  exact (b.prime.mem_or_mem ((W.add_mem_iff_left (W.mul_mem_right _ b.xmem)).mp
    ((W.sub_mem_iff_left (W.mul_mem_right _ hf)).mp h))).resolve_right b.xe

lemma ClearAxes.extendV (b : ClearAxes W x y) (hf : f ∈ W)
    (he : pderiv 2 f = 0) (hz : pderiv 3 f ∈ W) : pderiv 4 f ∈ W := by
  have h := b.step (f:=pderiv 4 f * y - pderiv 4 y * f) 2
    (W.sub_mem (W.mul_mem_left _ b.ymem) (W.mul_mem_left _ hf))
    (by
      simp only [map_sub,Derivation.leibniz,smul_eq_mul]
      exact W.sub_mem (W.add_mem (W.mul_mem_left _ b.zy) (W.mul_mem_right _ b.ymem))
        (W.add_mem (W.mul_mem_left _ hz) (W.mul_mem_right _ hf)))
    (by
      simp only [map_sub,Derivation.leibniz,smul_eq_mul]
      rw [mul_comm (pderiv 4 f) (pderiv 4 y),add_sub_add_left_eq_sub]
      exact W.sub_mem (W.mul_mem_right _ b.ymem) (W.mul_mem_right _ hf))
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,he,mul_zero,zero_add] at h
  exact (b.prime.mem_or_mem ((W.add_mem_iff_left (W.mul_mem_right _ b.ymem)).mp
    ((W.sub_mem_iff_left (W.mul_mem_right _ hf)).mp h))).resolve_right b.ye

end Rect

end
end Koala7054

end RectClearAxes7054
