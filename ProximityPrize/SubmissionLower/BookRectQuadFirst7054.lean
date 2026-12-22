import ProximityPrize.SubmissionLower.BookRectQuadTests7054
import ProximityPrize.SubmissionLower.BookRectFreeAxis7054
import ProximityPrize.SubmissionLower.BookFullScalar7054
import ProximityPrize.SubmissionLower.BookRectEdition7054

set_option autoImplicit false
set_option Elab.async false

section RectQuadFirst7054

set_option maxHeartbeats 780000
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
local instance denseRingQuadFirst : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


variable {g : Poly5} {π : Pilot R₀ n}

lemma Warrants.firstFour (h : Warrants W [f,r,s,g] n)
    (hx : Axes (liftIdeal W) x y)
    (hl : 0 < l) (hlp : l ≤ p7000) (hk : 0 < k) (hkl : k ≤ l)
    (hf : leadAt W l f) (hr : leadAt W l r) (hs : leadAt W l s)
    (hg : leadAt W (l-k) g)
    (hw : k*(k+1)+2*j ≤ l*(l+1)) : j ≤ n := by
  have hp := h.path.stop
  apply h.length hp
  rw [of_four,Rect.quad,trio_span,pack_length _ hp,liftIdeal,Ideal.map_sup,Ideal.map_span,
    Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton,Set.image_singleton]
  apply Fourfold.loss hx hl hlp hk hkl _ hg hw
  intro u hu
  rcases hu with rfl|rfl|h'
  · exact hf
  · exact hr
  rw [Set.mem_singleton_iff.mp h']
  exact hs

lemma Deep.opening (h : Deep R₀ e 1 m) (h₀ : RecordAt R₀ W a b f r s)
    (hv : g ∈ R₀.floor n) (hb : baseOf (R₀.floor m) W)
    (hL : Warrants W [f,r,s,g] j) (hx : Axes (liftIdeal W) x y)
    (hl : 0 < l) (hlp : l ≤ p7000) (hk : 0 < k) (hkl : k ≤ l)
    (hu : l+b ≤ m+1) (hn : l-k+n ≤ m+1)
    {w : ℕ} (hw : k*(k+1)+2*w ≤ l*(l+1)) : w ≤ j := by
  have ho := h₀.order
  exact hL.firstFour hx hl hlp hk hkl
    (fshrink (h.order le_rfl hb h₀.head) (by omega))
    (fshrink (h.order le_rfl hb h₀.mid) (by omega))
    (fshrink (h.order le_rfl hb h₀.tail) (by omega))
    (fshrink (h.order le_rfl hb hv) (by omega)) hw

end Ladder
end Rect

end
end Koala7054

end RectQuadFirst7054

section RectQuadGate7054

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

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingQuadGate : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

variable {π : Pilot R₀ n} {D : Bounds}

lemma Quay.tight (h : Quay π m W)
    (hy : Transcendental BaseField (gen (liftIdeal W) 0))
    (hc : D.c 4 = Y0Class4 ∧ D.b 4 = 0)
    (hh : fourRows R₀ D) (ha : area D < (j:ℚ) * p7000)
    (hw : j ≤ times4 π W) : transverse4 W :=
  four_axes h.prime h.limit hc
    (lt_of_mul_lt_mul_left ((h.scaled hh hw).trans_lt ha) (Nat.cast_nonneg _)) hy

lemma Deep.lowerFour (h : Deep R₀ e 1 m) (hQ : Quay π m W) (hp : BelowPoint W)
    (hx : Axes (liftIdeal W) x y)
    (hb : ∀ i, Peak R₀ 3 i W → i ≤ b)
    (hl : 0 < l) (hlp : l ≤ p7000) (hk : 0 < k) (hkl : k ≤ l)
    (hu : l+b ≤ m+1) (hn : l-k+n ≤ m+1)
    (hw : k*(k+1)+2*j ≤ l*(l+1)) : j ≤ times4 π W := by
  obtain ⟨a,i,f,r,s,g,hi,hr,hg,ht⟩ := hQ.choose hp
  have he := hb _ hr.second
  exact h.opening hr hg hQ.here ht hx hl hlp hk hkl (by omega) hn hw

end Ladder
end Rect

end
end Koala7054

end RectQuadGate7054

section RectLineGraph7054

set_option maxHeartbeats 595000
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
local instance rtLineGraph : CommRing Poly5 := inferInstance


namespace GraphLine
abbrev Bin := MvPolynomial (Fin 2) BaseField
abbrev Uno := MvPolynomial (Fin 1) BaseField
def gate (n : ℕ) : Bin := MvPolynomial.X 1 - MvPolynomial.X 0 ^ n
def down (n : ℕ) : Bin →ₐ[BaseField] Uno :=
  aeval ![MvPolynomial.X 0,(MvPolynomial.X 0)^n]
def up : Uno →ₐ[BaseField] Bin := aeval (fun _ => MvPolynomial.X 0)
variable {n : ℕ}
lemma gate_mem (f : Bin) : f - up ((down n) f) ∈ Ideal.span {(gate n)} := by
  let I := Ideal.span {(gate n)}
  let π := Ideal.Quotient.mkₐ BaseField I
  have he : π = π.comp (up.comp (down n)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [up,down]
    · change π (MvPolynomial.X 1) = π (up (down n (MvPolynomial.X 1)))
      rw [down,aeval_X]
      change π (MvPolynomial.X 1) = π (up ((MvPolynomial.X 0)^n))
      rw [map_pow,up,aeval_X]
      change Ideal.Quotient.mk I (MvPolynomial.X 1) = Ideal.Quotient.mk I ((MvPolynomial.X 0)^n)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self (gate n))
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he f)

lemma gate_large (hn : 1 < n) : n ≤ (gate n).totalDegree := by
  have h : (MvPolynomial.X 0 : Bin) ^ n = MvPolynomial.X 1 - (gate n) := by simp [gate]
  have h1 := totalDegree_sub (MvPolynomial.X 1 : Bin) (gate n)
  rw [←h,totalDegree_X_pow,totalDegree_X] at h1
  exact (le_max_iff.mp h1).resolve_left (by omega)


lemma kernel {P : Ideal Jets5} (hg : gen P 4 = gen P 3 ^ n)
    (hi : Transcendental BaseField (gen P 3)) :
    P.comap (rename ![3,4]).toRingHom = Ideal.span {gate n} := by
  have ht : AlgebraicIndependent BaseField (fun _ : Fin 1 => gen P 3) :=
    algebraicIndependent_unique_type_iff.mpr hi
  have he (f : Bin) : f ∈ P.comap (rename ![3,4]).toRingHom ↔
      aeval (fun _ : Fin 1 => gen P 3) (down n f) = 0 := by
    change rename ![3,4] f ∈ P ↔ _
    have eq : (aeval (fun _ : Fin 1 => gen P 3)).comp (down n) =
        aeval (gen P ∘ ![3,4]) := by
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

end GraphLine

end Ladder
end Rect

end
end Koala7054

end RectLineGraph7054

section RectNarrowGate7054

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
local instance rtNarrowGate : CommRing Poly5 := inferInstance


lemma graph_line (hp : W.IsPrime) (hw : Bound W 1)
    (hc : D.c 4 = UClass4 ∧ D.b 4 = 1)
    (hh : 1 < Δ.card) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (hg : graph parameter ∈ W) : (p7000:ℚ) ≤ mass D.shape W {4} := by
  have he := GraphLine.kernel (graph_identity hg) (z_varies hp hon hh)
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  have h₀ : (1:ℕ) < p7000 := by decide
  have hne : GraphLine.gate p7000 ≠ 0 := by
    intro hz
    have h := GraphLine.gate_large h₀
    rw [hz,totalDegree_zero] at h
    omega
  have ht : Ideal.span {GraphLine.gate p7000} ≠ ⊤ := by
    rw [←he];exact (hP.comap _).ne_top
  have hi := natDegree_affineHilbertPolynomial_span_singleton_add_one hne ht
  rw [Nat.card_fin] at hi
  let I : Finset (Fin 5) := {4}
  have hcI : I.card = 1 := rfl
  have fit : FitsProjection D.shape I ![3,4] := by
    apply FitsProjection.of_slab (c:=UClass4) (b:=1) (by decide) _ _ (by simpa [I])
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    intro i
    fin_cases i
    · refine ⟨_,?_,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
      simp [Support4Cap5,UClass4]
    · refine ⟨_,zero_mem_support4Cap5 _,_,?_,zero_add _⟩
      exact (last_interval 1 _).mpr ⟨1,le_rfl,rfl⟩
  refine le_trans ?_ (projection (I:=I) hw fit (by simp [I];omega) he)
  rw [affineDegree_span_singleton hne]
  exact_mod_cast GraphLine.gate_large h₀

variable {R₀ : Ramp} {π : Pilot R₀ n}

lemma Quay.proper (h : Quay π m W) (hr : fourRows R₀ D)
    (hc : D.c 4 = UClass4 ∧ D.b 4 = 1)
    (hu : area D < (w:ℚ)*p7000) (ht : w ≤ times4 π W)
    (hh : 1 < Δ.card) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) :
    graph parameter ∉ W := by
  intro hg
  exact not_le_of_gt (lt_of_mul_lt_mul_left ((h.scaled hr ht).trans_lt hu) (Nat.cast_nonneg _))
    (graph_line h.prime h.limit hc hh hon hg)

end Ladder
end Rect

end
end Koala7054

end RectNarrowGate7054

section RectDirectSheet7054

set_option maxHeartbeats 975000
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
local instance stemDirectSheet : CommRing Poly5 := inferInstance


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
variable {η : Ideal Poly5 → K → Prop} {γ : K}
def sheetCharge (π : Pilot R₀ n) (B : Bills) (A : Finset K) (η : Ideal Poly5 → K → Prop)
    (γ : K) :=
  ticket (walk3 π) {3,4} B.one A η γ ∨ ticket (walk3 π) {3,4} B.flat A η γ ∨
  ticket (walk3 π) {3,4} B.column A η γ ∨ ticket (walk3 π) {3,4} B.surface A η γ

structure Direct (R₀ : Ramp) (M : P1.ModelAt 35523 u del) (B : Bills) where
  one : threeRows R₀ B.one.D
  flat : threeRows R₀ B.flat.D
  spatial : Bounds
  rows : threeRows R₀ spatial
  j : coversSpatial spatial
  small : area spatial < (B.flat.w:ℚ) * p7000
  uni : uniform B.one.D
  low : B.one.w = 1
  cheap : 1 ≤ B.one.rate
  b : ℕ
  d : ℕ
  zone : FlatRate M B.flat b d
  col : SurfaceFee R₀ M B.column
  free : col.frozen
  main : ValuePort R₀ M B.surface
  short : ∀ j f, f ∈ R₀.floor j → f.natDegree < p7000

lemma Direct.cost (h : Direct R₀ M B) : Costs A (sheetCharge π B A η) B.total :=
  ((h.one.fund π).ticket_cost).add (((h.flat.fund π).ticket_cost).add
    (((h.col.rows.fund π).ticket_cost).add ((h.main.rows.fund π).ticket_cost)))

lemma Direct.pillar (h : Direct R₀ M B) (hw : Port π m W)
    (hl : linkAt R₀ m M F W γ) (he : ¬movingAt (liftIdeal W) 4) : pillar W := by
  have hh : supports R₀ m W M F {γ} := hw.link (by simpa)
  obtain ⟨f,r,s,hf,hr,hs,hx,_⟩ := hh.obtain hw.prime hw.dim (singleton_nonempty _)
  apply pillar_of_frozen (l:=[f,r,s]) (by rw [of_three];exact hx.2) _ he
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact h.short _ _ hf
  · exact h.short _ _ hr
  · exact h.short _ _ hs


lemma Direct.enter (h : Direct R₀ M B) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hA : A ⊆ Γ)
    (hw : Port π m W) (hl : linkAt R₀ m M F W γ)
    (ht : Many R₀ m M F A W → strongAt B π W) :
    sheetCharge π B A (linkAt R₀ m M F) γ := by
  let E := A.filter (linkAt R₀ m M F W)
  have hE : E ⊆ Γ := (filter_subset _ _).trans hA
  have hh : supports R₀ m W M F E := hw.link (fun _ he => (mem_filter.mp he).2)
  have hon : ∀ γ ∈ E, W ≤ mark M F γ := fun _ he => (hh _ he).2
  by_cases he : 1 < E.card
  · have hy := y_varies hw.prime hon he hE
    obtain ⟨h1,h2⟩ := ht he
    by_cases hv : movingAt (liftIdeal W) 4
    · rcases hw.spatial h.rows (h1 hv) h.j B.flat.pos h.small hy with hx|hx
      · exact .inr (.inr (.inr (ticket.get hw.pass hl hw.bound (h2 hx)
          (Costs.filter_all (h.main.count hm hw (h2 hx) (h.main.proper hw (h2 hx) he hon) hE hon)))))
      exact .inr (.inl (ticket.get hw.pass hl hw.bound (h1 hv)
        (Costs.filter_all (h.zone.adaptive hm hE hw h.flat (h1 hv) hv hx hon))))
    exact .inr (.inr (.inl (ticket.get hw.pass hl hw.bound (by rw [h.free.2.2];exact hw.one)
      (Costs.filter_all (h.col.pillar_price h.free rule hm hw (h.pillar hw hl hv) hE he hh)))))
  refine .inl (ticket.get hw.pass hl hw.bound (by rw [h.low];exact hw.one)
    (Costs.filter_all ?_))
  exact (show (E.card:ℚ) ≤ 1 by exact_mod_cast le_of_not_gt he).trans
    (one_le_mul_of_one_le_of_one_le h.cheap (mass_minimum h.uni hw.prime hw.bound hw.dim))



end Ladder
end Rect

end
end Koala7054

end RectDirectSheet7054

section RectDirectCurve7054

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
local instance stemDirectCurve : CommRing Poly5 := inferInstance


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
variable {γ : K}
variable {T₀ : Tables}

structure DirectEdition (R₀ : Ramp) (M : P1.ModelAt 35523 u del) (T₀ : Tables) where
  first : Direct R₀ M T₀.B
  thin : fourRows R₀ T₀.thin.D
  d : ℕ
  lim : Ceiling T₀.thin.D M d
  low : T₀.thin.w = 1
  one : T₀.thin.rate = 1
  cover : fourRows R₀ T₀.endFee.D
  full : Size (graph parameter) (T₀.endFee.D.c 4) (T₀.endFee.D.b 4)
  price : T₀.endFee.rate = 1
  cap : Bounds
  along : fourRows R₀ cap
  tail : cap.c 4 = UClass4 ∧ cap.b 4 = 1
  block : area cap < (T₀.endFee.w:ℚ)*p7000
  last : ∀ i, rows R₀ T₀.last i

def receipt (π : Pilot R₀ n) (m : ℕ) (T₀ : Tables) (A : Finset K)
    (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ) (γ : K) :=
  let η := linkAt R₀ m M F
  sheetCharge π T₀.B A η γ ∨ ticket (walk4 π) {4} T₀.thin A η γ ∨
    ticket (walk4 π) {4} T₀.endFee A η γ ∨ Pass (mark M F γ) (walk4 π ++ [π.move]) ⊥

lemma DirectEdition.cost (h : DirectEdition R₀ M T₀) (hA : A ⊆ Γ) :
    Costs A (receipt π m T₀ A M F) T₀.total :=
  (h.first.cost).add (((h.thin.fund π).ticket_cost).add
    (((h.cover.fund π).ticket_cost).add (fun _ hΔ he =>
      (fiveFunds (fun i => (h.last i).move π)).points rfl (hΔ.trans hA) he)))

lemma DirectEdition.curve (h : DirectEdition R₀ M T₀)
    (hm : RangeOK M) (hA : A ⊆ Γ) (hw : Quay π m W) (hl : W ≤ mark M F γ)
    (ht : Many R₀ m M F A W → (∃ x y, Axes (liftIdeal W) x y) → T₀.endFee.w ≤ times4 π W) :
    receipt π m T₀ A M F γ := by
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

end RectDirectCurve7054

section RectMainCap7054

set_option maxHeartbeats 805000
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
local instance stemMainCap : CommRing Poly5 := inferInstance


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

theorem DirectEdition.charge (h : DirectEdition R₀ M T₀) (rule : IsolatedJet22JSpec7014)
    (hm : RangeOK M) (hA : A ⊆ Γ) (hs : Δ ⊆ A)
    (ht : ∀ γ ∈ Δ, CountsAt π m T₀ A M F γ) : (Δ.card:ℚ) ≤ T₀.total := by
  apply h.cost (π:=π) (m:=m) (F:=F) hA Δ hs
  intro γ hγ
  have hr := ht _ hγ
  rcases hr.safe.cases with ⟨W,hw,hq,hl⟩|⟨W,hw,hl⟩|⟨h₂,h₁⟩
  · exact .inl (h.first.enter rule hm hA hw ⟨hl,fun _ => hq⟩ (hr.surface _ hw hl))
  · exact h.curve hm hA hw hl (hr.curve _ hw hl)
  exact .inr (.inr (.inr (hr.safe.last h₂ h₁)))


structure MainCap (R₀ : Ramp) (e m n d b : ℕ) (T₀ : Tables) where
  small : m < 4000
  positive : 0 < e
  four : d ≤ n
  three : b ≤ n
  step : n ≤ m
  line : b+T₀.B.flat.w ≤ n+1
  cost3 : 10001*e*T₀.B.surface.w ≤ 10000*((n+1)*(n+1-d)*(n+1-b))
  cost4 : 10001*e*e*T₀.endFee.w ≤ 10000*((m+1)*(m+1-d)*(m+1-b)*(m+1-n))
  l : ℕ
  k : ℕ
  w : ℕ
  lp : 0 < l
  kp : 0 < k
  kl : k ≤ l
  lb : l+b ≤ m+1
  kn : l-k+n ≤ m+1
  opening : k*(k+1)+2*w ≤ l*(l+1)
  height : Bounds
  inputs : fourRows R₀ height
  y : height.c 4 = Y0Class4 ∧ height.b 4 = 0
  threshold : area height < (w:ℚ)*p7000

lemma MainCap.primary (h : MainCap R₀ e m n d b T₀)
    (hh : Deep R₀ e 1 m) (hw : Port π m W)
    (ha : OpenAt R₀ 4 d W) (hb : OpenAt R₀ 3 b W) (hp : BelowPoint W) :
    strongAt T₀.B π W := by
  obtain ⟨a,k,f,r,s,_,_,hr,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha le_rfl
  have h2 := hr.second.le hb le_rfl
  have ht := h.step
  have hl := h.line
  have hm := h.small
  constructor
  · intro hv
    have he : k ≤ n := h2.trans h.three
    refine le_trans (show T₀.B.flat.w ≤ n-k+1 by omega) (hL.line hv (by unfold p7000;omega) ?_)
    intro y hy
    apply hh.square h.step hw.here (k:=k) _ (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact R₀.rises (Nat.zero_le _) hr.head
    · exact R₀.rises hr.order hr.mid
    · exact hr.tail
  · intro hv
    apply hh.bill3 (by decide) (by have := h.positive; omega) hr h.step hw.here hL hv (by omega)
    exact h.cost3.trans (by gcongr)


end Ladder
end Rect

end
end Koala7054

end RectMainCap7054

section RectMainCount7054

set_option maxHeartbeats 735000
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
local instance stemMainCount : CommRing Poly5 := inferInstance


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

lemma MainCap.secondary (h : MainCap R₀ e m n d b T₀)
    (hh : Deep R₀ e 1 m) (hw : Quay π m W)
    (ha : OpenAt R₀ 4 d W) (hb : OpenAt R₀ 3 b W) (hp : BelowPoint W)
    (hy : Transcendental BaseField (gen (liftIdeal W) 0))
    (hx : ∃ x y, Axes (liftIdeal W) x y) : T₀.endFee.w ≤ times4 π W := by
  obtain ⟨x,y,hxy⟩ := hx
  have hl : h.l ≤ p7000 := by have := h.small;have := h.lb;unfold p7000;omega
  have hz := hh.lowerFour hw hp hxy (fun i hi => hi.le hb le_rfl)
    h.lp hl h.kp h.kl h.lb h.kn h.opening
  have ht := hw.tight hy h.y h.inputs h.threshold hz
  obtain ⟨a,i,f,r,s,g,_,hr,hg,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha le_rfl
  have h2 := hr.second.le hb le_rfl
  apply hh.bill4 h.positive hr hg hw.here hL ht h.small
  exact h.cost4.trans (by gcongr)

lemma MainCap.at_mark (h : MainCap R₀ e m n d b T₀)
    (hh : Deep R₀ e 1 m) (hA : A ⊆ Γ)
    (ha : OpenAt R₀ 4 d (mark M F γ)) (hb : OpenAt R₀ 3 b (mark M F γ))
    (ht : baseOf (R₀.floor m) (mark M F γ)) :
    CountsAt π m T₀ A M F γ := by
  refine ⟨⟨point_prime _ _,dim_point _ _,ht,ha.raise h.four le_rfl,
    hb.raise (h.three.trans h.step) le_rfl,h.step⟩,?_,?_⟩
  · exact fun W hw hl _ => h.primary hh hw (ha.along hl) (hb.along hl) ⟨_,_,hl⟩
  exact fun W hw hl hm => h.secondary hh hw (ha.along hl) (hb.along hl) ⟨_,_,hl⟩
      (hm.varies hA hw.prime)

theorem MainCap.count (h : MainCap R₀ e m n d b T₀) (hh : Deep R₀ e 1 m)
    (book : DirectEdition R₀ M T₀)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hA : A ⊆ Γ) (hs : Δ ⊆ A)
    (hf : ∀ γ ∈ Δ, baseOf (R₀.floor m) (mark M F γ))
    (ha : ∀ γ ∈ Δ, OpenAt R₀ 4 d (mark M F γ))
    (hb : ∀ γ ∈ Δ, OpenAt R₀ 3 b (mark M F γ)) :
    (Δ.card:ℚ) ≤ T₀.total := by
  obtain ⟨π⟩ := R₀.pilot n
  exact book.charge (π:=π) rule hm hA hs fun γ hγ =>
    h.at_mark hh hA (ha γ hγ) (hb γ hγ) (hf γ hγ)

end Ladder
end Rect

end
end Koala7054

end RectMainCount7054
