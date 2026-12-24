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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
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

lemma Deep.opening (h : Deep R₀ e m) (h₀ : RecordAt R₀ W a b f r s)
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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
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

lemma Deep.lowerFour (h : Deep R₀ e m) (hQ : Quay π m W) (hp : BelowPoint W)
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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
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

/-! ### Track 2D `no_wind`: Univariate Minimal-Poly Isolation & Frobenius-Graph Rank Bound -/

private def liftVar3Z (k : Fin 3) (q : Polynomial RatZ) : Poly3Z :=
  Polynomial.aeval (MvPolynomial.X k) q

private lemma liftVar3Z_support_subset (k : Fin 3) (q : Polynomial RatZ) :
    ∀ m ∈ (liftVar3Z k q).support, ∃ r ≤ q.natDegree, m = Finsupp.single k r := by
  intro m hm
  unfold liftVar3Z at hm
  rw [Polynomial.aeval_eq_sum_range] at hm
  have hm' := MvPolynomial.support_sum hm
  rcases Finset.mem_biUnion.mp hm' with ⟨r, hr, hmr⟩
  have hr_le : r ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  refine ⟨r, hr_le, ?_⟩
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, mul_one] at hmr
  exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmr)

private lemma maximal_of_gen_integral {F : Type*} [Field F]
    {Q : Ideal (MvPolynomial (Fin 3) F)} [Q.IsPrime]
    (hgen : ∀ k : Fin 3, IsIntegral F (Ideal.Quotient.mk Q (MvPolynomial.X k))) :
    Q.IsMaximal := by
  have hQ_int : Algebra.IsIntegral F (MvPolynomial (Fin 3) F ⧸ Q) := by
    constructor
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change IsIntegral F ((Ideal.Quotient.mkₐ F Q) f)
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact isIntegral_algebraMap
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add]
      exact ih₁.add ih₂
    | mul_X f₁ k ih =>
      rw [map_mul]
      exact ih.mul (hgen k)
  have hfield : IsField (MvPolynomial (Fin 3) F ⧸ Q) :=
    (Algebra.IsIntegral.isField_iff_isField (R := F) (S := MvPolynomial (Fin 3) F ⧸ Q)
      (RingHom.injective (algebraMap F (MvPolynomial (Fin 3) F ⧸ Q)))).mp (Field.toIsField F)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr hfield

lemma univariate_minimal_poly_isolates_box
    (P : Ideal Poly3Z) (hP : P.IsPrime)
    (hfin : Module.Finite RatZ (Poly3Z ⧸ P))
    {d_max L_d : ℕ} (hd : Module.finrank RatZ (Poly3Z ⧸ P) ≤ d_max)
    (hL : 3 * d_max ≤ L_d) :
    Slim.isolatedWith P (Slim.box L_d L_d) := by
  haveI := hP
  haveI := hfin
  haveI : Algebra.IsIntegral RatZ (Poly3Z ⧸ P) := Algebra.IsIntegral.of_finite RatZ (Poly3Z ⧸ P)
  let q : Fin 3 → Polynomial RatZ :=
    fun k => minpoly RatZ (Ideal.Quotient.mk P (MvPolynomial.X k))
  let p : Fin 3 → Poly3Z := fun k => liftVar3Z k (q k)
  let s : Fin 3 → Cap4 := fun
    | 0 => (d_max, 0, 0, 0)
    | 1 => (d_max, d_max, 0, d_max)
    | 2 => (d_max, d_max, d_max, 2 * d_max)
  have hint_P : ∀ k : Fin 3, IsIntegral RatZ (Ideal.Quotient.mk P (MvPolynomial.X k)) :=
    fun k => Algebra.IsIntegral.isIntegral _
  have hdeg : ∀ k : Fin 3, (q k).natDegree ≤ d_max := by
    intro k
    set x : Poly3Z ⧸ P := Ideal.Quotient.mk P (MvPolynomial.X k)
    have hli : LinearIndependent RatZ (fun i : Fin (q k).natDegree => x ^ (i : ℕ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let r : Polynomial RatZ :=
        ∑ i : Fin (q k).natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      have hr_eval : Polynomial.aeval x r = 0 := by
        simp only [r, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
        convert hc using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Algebra.smul_def]
      have hcoeff_r : ∀ n : ℕ, r.coeff n =
          ∑ i : Fin (q k).natDegree, if n = (i : ℕ) then c i else 0 := by
        intro n
        change (Polynomial.lcoeff RatZ n) r = _
        simp only [r, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Polynomial.coeff_C_mul_X_pow _ _ _
      have hr_zero : r = 0 := by
        by_contra hr_ne
        have hdvd : q k ∣ r := minpoly.dvd RatZ x hr_eval
        have hle : (q k).natDegree ≤ r.natDegree := Polynomial.natDegree_le_of_dvd hdvd hr_ne
        have hlc : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr_ne
        apply hlc
        rw [hcoeff_r]
        apply Finset.sum_eq_zero
        intro i _
        have hne : r.natDegree ≠ (i : ℕ) := by have := i.isLt; omega
        simp [hne]
      intro i
      have hcoeff : r.coeff (i : ℕ) = 0 := by rw [hr_zero]; simp
      rw [hcoeff_r] at hcoeff
      rw [Finset.sum_eq_single i] at hcoeff
      · simpa using hcoeff
      · intro j _ hj
        have hne : (i : ℕ) ≠ (j : ℕ) := fun heq => hj (Fin.ext heq.symm)
        simp [hne]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have hcard : (q k).natDegree ≤ Module.finrank RatZ (Poly3Z ⧸ P) := by
      simpa using hli.fintype_card_le_finrank
    exact hcard.trans hd
  have hp_mem : ∀ k : Fin 3, p k ∈ P := by
    intro k
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change (Ideal.Quotient.mkₐ RatZ P) (Polynomial.aeval (MvPolynomial.X k) (q k)) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact minpoly.aeval RatZ (Ideal.Quotient.mk P (MvPolynomial.X k))
  refine ⟨s, p, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> (unfold Chamber4 s; dsimp; omega)
  · unfold leCap4 addCap4 Slim.box s
    dsimp
    omega
  · intro i
    rw [Slim.room_iff]
    intro m hm
    obtain ⟨r, hr, rfl⟩ := liftVar3Z_support_subset i (q i) m hm
    have hdi := hdeg i
    fin_cases i <;>
      (dsimp only [Slim.exps, Support4Cap3, s, Set.mem_ofPred_eq]; simp [Finsupp.single_apply]; omega)
  · refine ⟨⟨hP, ?_⟩, ?_⟩
    · rw [Ideal.span_le]
      rintro x (rfl | rfl | rfl)
      · exact hp_mem 0
      · exact hp_mem 1
      · exact hp_mem 2
    · intro Q ⟨hQ_prime, hQ_le⟩ hQP
      haveI : Q.IsPrime := hQ_prime
      have hgen_int : ∀ k : Fin 3, IsIntegral RatZ (Ideal.Quotient.mk Q (MvPolynomial.X k)) := by
        intro k
        refine ⟨q k, minpoly.monic (hint_P k), ?_⟩
        have hkQ : p k ∈ Q := hQ_le (Ideal.subset_span (by fin_cases k <;> simp))
        have h0 : (Ideal.Quotient.mkₐ RatZ Q) (p k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hkQ
        unfold p liftVar3Z at h0
        rw [← Polynomial.aeval_algHom_apply] at h0
        simpa [Polynomial.aeval_def] using h0
      have hmax : Q.IsMaximal := maximal_of_gen_integral hgen_int
      exact (hmax.eq_of_le hP.ne_top hQP).ge

private def frobEvalGeo (p : ℕ) : GeoJets5 →ₐ[GeoField] Geo4 :=
  MvPolynomial.aeval (fun i : Fin 5 =>
    if h : i.val < 4 then MvPolynomial.X ⟨i.val, h⟩ else (MvPolynomial.X (3 : Fin 4)) ^ p)

private lemma frobEvalGeo_castSucc (p : ℕ) (f : Geo4) :
    frobEvalGeo p (MvPolynomial.rename Fin.castSucc f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [frobEvalGeo]
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X f₁ k ih =>
    simp only [map_mul, MvPolynomial.rename_X, ih]
    unfold frobEvalGeo
    rw [MvPolynomial.aeval_X]
    simp [Fin.val_castSucc, k.isLt]

private lemma frobEvalGeo_X3 (p : ℕ) :
    frobEvalGeo p (MvPolynomial.X (3 : Fin 5) : GeoJets5) = MvPolynomial.X (3 : Fin 4) := by
  simp [frobEvalGeo]

private lemma frobEvalGeo_X4 (p : ℕ) :
    frobEvalGeo p (MvPolynomial.X (4 : Fin 5) : GeoJets5) = (MvPolynomial.X (3 : Fin 4)) ^ p := by
  simp [frobEvalGeo]

private lemma geo_locus_le_comap_frob (S : Ideal Poly4) :
    geo (locus parameter S) ≤ (ground S).comap (frobEvalGeo p7000).toRingHom := by
  rw [geo_locus, geoSection, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  apply sup_le
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro f hf
    change frobEvalGeo p7000 (pack GeoField (Polynomial.C f)) ∈ ground S
    rw [pack_C, frobEvalGeo_castSucc]
    exact hf
  · rw [Ideal.span_singleton_le_iff_mem]
    change frobEvalGeo p7000 (pack GeoField (Polynomial.X - Polynomial.C (geoVal parameter))) ∈ ground S
    rw [map_sub, pack_X, pack_C, map_sub, frobEvalGeo_X4, frobEvalGeo_castSucc]
    have hp : geoVal parameter = (MvPolynomial.X (3 : Fin 4) : Geo4) ^ p7000 := by
      simp [geoVal, parameter]
    rw [hp, sub_self]
    exact Ideal.zero_mem _

private lemma frobenius_graph_linIndep_geo {p m B : ℕ} (hp : 0 < p)
    (C : Ideal Geo4) (f : Fin m → Geo4)
    (hind : ∀ c : Fin m → Polynomial GeoField,
      (∑ j : Fin m, Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) (c j) * f j) ∈ C →
      ∀ j, c j = 0) :
    let W : Ideal GeoJets5 := C.comap (frobEvalGeo p).toRingHom
    LinearIndependent GeoField (fun t : Fin m × Fin p × Fin B =>
      Ideal.Quotient.mk W
        (MvPolynomial.rename Fin.castSucc (f t.1) *
          (MvPolynomial.X (3 : Fin 5)) ^ (t.2.1 : ℕ) *
          (MvPolynomial.X (4 : Fin 5)) ^ (t.2.2 : ℕ))) := by
  intro W
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hmemW : (∑ t : Fin m × Fin p × Fin B,
      MvPolynomial.C (a t) *
        (MvPolynomial.rename Fin.castSucc (f t.1) *
          (MvPolynomial.X (3 : Fin 5)) ^ (t.2.1 : ℕ) *
          (MvPolynomial.X (4 : Fin 5)) ^ (t.2.2 : ℕ))) ∈ W := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    convert ha using 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    rfl
  have hmemC : (frobEvalGeo p) (∑ t : Fin m × Fin p × Fin B,
      MvPolynomial.C (a t) *
        (MvPolynomial.rename Fin.castSucc (f t.1) *
          (MvPolynomial.X (3 : Fin 5)) ^ (t.2.1 : ℕ) *
          (MvPolynomial.X (4 : Fin 5)) ^ (t.2.2 : ℕ))) ∈ C := hmemW
  let c : Fin m → Polynomial GeoField := fun j =>
    ∑ r : Fin p, ∑ b : Fin B,
      Polynomial.C (a (j, r, b)) * Polynomial.X ^ ((r : ℕ) + p * (b : ℕ))
  have heq_sum :
      (∑ j : Fin m, Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) (c j) * f j) =
      (frobEvalGeo p) (∑ t : Fin m × Fin p × Fin B,
        MvPolynomial.C (a t) *
          (MvPolynomial.rename Fin.castSucc (f t.1) *
            (MvPolynomial.X (3 : Fin 5)) ^ (t.2.1 : ℕ) *
            (MvPolynomial.X (4 : Fin 5)) ^ (t.2.2 : ℕ))) := by
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [c, map_sum, Finset.sum_mul, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, frobEvalGeo_castSucc, frobEvalGeo_X3, frobEvalGeo_X4,
      MvPolynomial.algebraMap_eq]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pow_add, pow_mul]
    have hcm : (frobEvalGeo p) (MvPolynomial.C (a (j, r, b))) = MvPolynomial.C (a (j, r, b)) := by
      simp [frobEvalGeo]
    rw [hcm]
    ring
  rw [← heq_sum] at hmemC
  have hc0 := hind c hmemC
  intro ⟨j, r₀, b₀⟩
  have hcoeff : (c j).coeff ((r₀ : ℕ) + p * (b₀ : ℕ)) = 0 := by rw [hc0 j]; simp
  have hcoeff_eq : (c j).coeff ((r₀ : ℕ) + p * (b₀ : ℕ)) =
      ∑ r : Fin p, ∑ b : Fin B,
        if (r₀ : ℕ) + p * (b₀ : ℕ) = (r : ℕ) + p * (b : ℕ) then a (j, r, b) else 0 := by
    change (Polynomial.lcoeff GeoField ((r₀ : ℕ) + p * (b₀ : ℕ))) (c j) = _
    simp only [c, map_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
    exact Polynomial.coeff_C_mul_X_pow _ _ _
  rw [hcoeff_eq] at hcoeff
  have huniq : ∀ (r : Fin p) (b : Fin B),
      (r : ℕ) + p * (b : ℕ) = (r₀ : ℕ) + p * (b₀ : ℕ) ↔ r = r₀ ∧ b = b₀ := by
    intro r b
    constructor
    · intro heq
      have hdiv : ((r : ℕ) + p * (b : ℕ)) / p = ((r₀ : ℕ) + p * (b₀ : ℕ)) / p := by rw [heq]
      have hmod : ((r : ℕ) + p * (b : ℕ)) % p = ((r₀ : ℕ) + p * (b₀ : ℕ)) % p := by rw [heq]
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt r.isLt, zero_add,
          Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt r₀.isLt, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₀.isLt] at hmod
      exact ⟨Fin.ext hmod, Fin.ext hdiv⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hcollapse : (∑ r : Fin p, ∑ b : Fin B,
      if (r₀ : ℕ) + p * (b₀ : ℕ) = (r : ℕ) + p * (b : ℕ) then a (j, r, b) else 0) =
      a (j, r₀, b₀) := by
    rw [Finset.sum_eq_single r₀]
    · rw [Finset.sum_eq_single b₀]
      · simp
      · intro b _ hb
        have hne : (r₀ : ℕ) + p * (b₀ : ℕ) ≠ (r₀ : ℕ) + p * (b : ℕ) :=
          fun heq => hb ((huniq r₀ b).mp heq.symm).2
        exact ite_eq_right_iff.mpr (fun heq => (hne heq).elim)
      · intro hb; exact (hb (Finset.mem_univ _)).elim
    · intro r _ hr
      apply Finset.sum_eq_zero
      intro b _
      have hne : (r₀ : ℕ) + p * (b₀ : ℕ) ≠ (r : ℕ) + p * (b : ℕ) :=
        fun heq => hr ((huniq r b).mp heq.symm).1
      exact ite_eq_right_iff.mpr (fun heq => (hne heq).elim)
    · intro hr; exact (hr (Finset.mem_univ _)).elim
  rw [hcollapse] at hcoeff
  exact hcoeff

private lemma ground_linIndep_of_base {m : ℕ} (S : Ideal Poly4) (f : Fin m → Poly4)
    (hind : ∀ c : Fin m → Polynomial BaseField,
      (∑ j : Fin m, Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) (c j) * f j) ∈ S →
      ∀ j, c j = 0) :
    ∀ c : Fin m → Polynomial GeoField,
      (∑ j : Fin m, Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) (c j) * geoVal (f j)) ∈ ground S →
      ∀ j, c j = 0 := by
  intro c hc
  let B := Module.Basis.ofVectorSpace BaseField GeoField
  let proj (φ : GeoField →ₗ[BaseField] BaseField) (g : Geo4) : Poly4 :=
    ∑ e ∈ g.support, MvPolynomial.monomial e (φ (g.coeff e))
  have hproj_coeff : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (g : Geo4) (e : Fin 4 →₀ ℕ),
      (proj φ g).coeff e = φ (g.coeff e) := by
    intro φ g e
    simp only [proj, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases he : e ∈ g.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h he).elim
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.mem_support_iff, not_not] at he; rw [he, map_zero]
      · intro b hb; simp [show b ≠ e from fun h => he (h ▸ hb)]
  have hproj_zero : ∀ (φ : GeoField →ₗ[BaseField] BaseField), proj φ 0 = 0 := by
    intro φ; ext e; simp [hproj_coeff]
  have hproj_add : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (g₁ g₂ : Geo4),
      proj φ (g₁ + g₂) = proj φ g₁ + proj φ g₂ := by
    intro φ g₁ g₂; ext e; simp [hproj_coeff, MvPolynomial.coeff_add, map_add]
  have hproj_sum : ∀ {ι : Type} (s : Finset ι) (φ : GeoField →ₗ[BaseField] BaseField) (h : ι → Geo4),
      proj φ (∑ i ∈ s, h i) = ∑ i ∈ s, proj φ (h i) := by
    intro ι s φ h; ext e; simp [hproj_coeff, MvPolynomial.coeff_sum]
  have hproj_mul : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (g : Geo4) (p : Poly4),
      proj φ (g * geoVal p) = (proj φ g) * p := by
    intro φ g p
    ext e
    rw [hproj_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [hproj_coeff]
    change φ (g.coeff uv.1 * (MvPolynomial.map (algebraMap BaseField GeoField) p).coeff uv.2) =
      φ (g.coeff uv.1) * p.coeff uv.2
    rw [MvPolynomial.coeff_map, mul_comm (g.coeff uv.1), ← Algebra.smul_def,
      map_smul, smul_eq_mul, mul_comm]
  have hproj_C_mul : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (r : GeoField) (g : Geo4),
      proj φ (MvPolynomial.C r * g) =
      proj (φ.comp (LinearMap.mulLeft BaseField r)) g := by
    intro φ r g
    ext e
    rw [hproj_coeff, hproj_coeff, MvPolynomial.coeff_C_mul]
    rfl
  have hproj_ground : ∀ (g : Geo4), g ∈ ground S →
      ∀ (φ : GeoField →ₗ[BaseField] BaseField), proj φ g ∈ S := by
    intro g hg
    rw [ground, Ideal.map] at hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨s, hs, rfl⟩ φ
      have h1 : (1 : Geo4) * geoVal s = MvPolynomial.map (algebraMap BaseField GeoField) s := one_mul _
      rw [← h1, hproj_mul]
      exact S.mul_mem_left _ hs
    · intro φ; rw [hproj_zero]; exact S.zero_mem
    · intro x y _ _ hx hy φ
      rw [hproj_add]
      exact S.add_mem (hx φ) (hy φ)
    · intro a x _ hx φ
      change proj φ (a * x) ∈ S
      rw [a.as_sum, Finset.sum_mul, hproj_sum]
      refine S.sum_mem fun e _ => ?_
      have hterm : MvPolynomial.monomial e (a.coeff e) * x =
          (MvPolynomial.C (a.coeff e) * x) * geoVal (MvPolynomial.monomial e (1 : BaseField)) := by
        rw [geoVal, MvPolynomial.map_monomial, map_one,
          show MvPolynomial.C (a.coeff e) * x * MvPolynomial.monomial e (1 : GeoField) =
            (MvPolynomial.C (a.coeff e) * MvPolynomial.monomial e (1 : GeoField)) * x by ring,
          MvPolynomial.C_mul_monomial, mul_one]
      rw [hterm, hproj_mul, hproj_C_mul]
      exact S.mul_mem_right _ (hx _)
  have hproj_aeval : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (q : Polynomial GeoField),
      proj φ (Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) q) =
      Polynomial.aeval (MvPolynomial.X (3 : Fin 4))
        (∑ d ∈ q.support, Polynomial.C (φ (q.coeff d)) * Polynomial.X ^ d) := by
    intro φ q
    conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
    rw [hproj_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hx : (MvPolynomial.X (3 : Fin 4) : Geo4) ^ d = geoVal ((MvPolynomial.X (3 : Fin 4) : Poly4) ^ d) := by
      simp [geoVal]
    have h1 : MvPolynomial.C (q.coeff d) * geoVal ((MvPolynomial.X (3 : Fin 4) : Poly4) ^ d) =
        (MvPolynomial.C (q.coeff d) * (1 : Geo4)) * geoVal ((MvPolynomial.X (3 : Fin 4) : Poly4) ^ d) := by
      rw [mul_one]
    rw [hx, h1, hproj_mul]
    congr 1
    ext e
    rw [hproj_coeff, mul_one, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    split <;> simp
  have hall : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (j : Fin m) (d : ℕ), φ ((c j).coeff d) = 0 := by
    intro φ
    let cφ : Fin m → Polynomial BaseField :=
      fun j => ∑ d ∈ (c j).support, Polynomial.C (φ ((c j).coeff d)) * Polynomial.X ^ d
    have hmem : (∑ j : Fin m, Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) (cφ j) * f j) ∈ S := by
      have h1 := hproj_ground _ hc φ
      rw [hproj_sum] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hproj_mul, hproj_aeval]
    have hc0 := hind cφ hmem
    intro j d
    by_cases hd : d ∈ (c j).support
    · have hcd : (cφ j).coeff d = 0 := by rw [hc0 j]; simp
      have hceq : (cφ j).coeff d = φ ((c j).coeff d) := by
        change (Polynomial.lcoeff BaseField d) (cφ j) = _
        simp only [cφ, map_sum]
        rw [Finset.sum_eq_single d]
        · change (Polynomial.C (φ ((c j).coeff d)) * Polynomial.X ^ d).coeff d = _
          rw [Polynomial.coeff_C_mul_X_pow]; simp
        · intro k _ hk
          change (Polynomial.C (φ ((c j).coeff k)) * Polynomial.X ^ k).coeff d = 0
          rw [Polynomial.coeff_C_mul_X_pow]; simp [hk.symm]
        · intro hnd; exact (hnd hd).elim
      rwa [← hceq]
    · rw [Polynomial.mem_support_iff, not_not] at hd
      rw [hd, map_zero]
  intro j
  ext d
  apply B.repr.injective
  ext α
  simpa using hall (B.coord α) j d

private lemma slope_half_lower_q {m p N₀ : ℕ} {c₀ c₄ : ℚ}
    (h : ∀ n : ℕ, N₀ ≤ n → ((m * p * (2 * n + 1) : ℕ) : ℚ) ≤ c₀ + c₄ * (n : ℚ)) :
    ((m * p : ℕ) : ℚ) ≤ c₄ / 2 := by
  by_contra! hlt
  have hpos : (0 : ℚ) < 2 * ((m * p : ℕ) : ℚ) - c₄ := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((c₀ - ((m * p : ℕ) : ℚ)) / (2 * ((m * p : ℕ) : ℚ) - c₄))
  have hk' : c₀ - ((m * p : ℕ) : ℚ) < (k : ℚ) * (2 * ((m * p : ℕ) : ℚ) - c₄) :=
    (div_lt_iff₀ hpos).mp hk
  set n := max N₀ k
  have hn := h n (le_max_left _ _)
  have hkn : (k : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr (le_max_right _ _)
  have hmul : (k : ℚ) * (2 * ((m * p : ℕ) : ℚ) - c₄) ≤ (n : ℚ) * (2 * ((m * p : ℕ) : ℚ) - c₄) :=
    mul_le_mul_of_nonneg_right hkn hpos.le
  push_cast at hk' hmul hn
  linarith

theorem graph_finrank_le_mass
    (D : Bounds) (cov : leClass4 unitClass4 (D.c 0))
    (hc : D.c 4 = UClass4 ∧ D.b 4 = 1)
    (hp : W.IsPrime) (hw : Bound W 1) (hd : d5 W = 1)
    (hdomZ : variesAt (ordinary W) 3) (hg : graph parameter ∈ W)
    {B : ℕ} (hB : mass D.shape W {4} < (((B + 1) * p7000 : ℕ) : ℚ)) :
    Module.Finite RatZ (Poly3Z ⧸ (ordinary W).map toPoly3Z) ∧
    1 ≤ Module.finrank RatZ (Poly3Z ⧸ (ordinary W).map toPoly3Z) ∧
    Module.finrank RatZ (Poly3Z ⧸ (ordinary W).map toPoly3Z) ≤ B := by
  classical
  let C : Ideal Poly4 := ordinary W
  have heqW : W = locus parameter C := on_graph hg
  have hC_prime : C.IsPrime := hp.comap _
  have hli_bound : ∀ {m : ℕ} (v : Fin m → Poly3Z ⧸ C.map toPoly3Z),
      LinearIndependent RatZ v → ((m * p7000 : ℕ) : ℚ) ≤ mass D.shape W {4} := by
    intro m v hv
    choose gOf hgOf using fun j : Fin m => Ideal.Quotient.mk_surjective (v j)
    choose dOf fOf hd_ne hf_eq using fun j : Fin m => exists_clear_denom_toPoly3Z (gOf j)
    have hind_base : ∀ c : Fin m → Polynomial BaseField,
        (∑ j : Fin m, Polynomial.aeval (MvPolynomial.X (3 : Fin 4)) (c j) * fOf j) ∈ C →
        ∀ j, c j = 0 := by
      intro c hcC
      have hsum_zero : ∑ j : Fin m, (algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) • v j = 0 := by
        have h1 : toPoly3Z (∑ j : Fin m, Polynomial.aeval (MvPolynomial.X 3) (c j) * fOf j) ∈ C.map toPoly3Z :=
          Ideal.mem_map_of_mem toPoly3Z hcC
        rw [map_sum] at h1
        have h2 : (∑ j : Fin m, MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) * gOf j) ∈ C.map toPoly3Z := by
          convert h1 using 1
          refine Finset.sum_congr rfl fun j _ => ?_
          symm
          rw [map_mul, ← hf_eq j, toPoly3Z_aeval_X3, toPoly3Z_aeval_X3, ← mul_assoc, ← MvPolynomial.C_mul, ← map_mul]
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum] at h2
        convert h2 using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hgOf j, ← MvPolynomial.smul_eq_C_mul]
        rfl
      have hcoeff0 := Fintype.linearIndependent_iff.mp hv
        (fun j => algebraMap (Polynomial BaseField) RatZ (c j * dOf j)) hsum_zero
      intro j
      have hj := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp (hcoeff0 j)
      exact (mul_eq_zero.mp hj).resolve_right (hd_ne j)
    have hind_geo := ground_linIndep_of_base C fOf hind_base
    have hleW : geo W ≤ (ground C).comap (frobEvalGeo p7000).toRingHom := by
      rw [heqW]; exact geo_locus_le_comap_frob C
    let M₀ : ℕ := Finset.univ.sup (fun j : Fin m => (fOf j).totalDegree)
    have := D.shape.finite
    obtain ⟨M_h, b_h, y_h, hy_h, hb_h⟩ := gradedHilbert_curve_linear D.shape.B D.shape.zero (geo W) hw
    change ((m * p7000 : ℕ) : ℚ) ≤ mixedDegree D.shape.B (geo W) {4}
    rw [hy_h]
    let L : ℕ := max M_h (M₀ + p7000)
    refine slope_half_lower_q (N₀ := L)
      (c₀ := b_h + y_h 0 * L + y_h 1 * L + y_h 2 * L + y_h 3 * L) (c₄ := y_h 4) ?_
    intro n hn
    let t := gt n L
    let A := diagonalExponents D.shape.B t
    have hgt : ∀ i, M_h ≤ t i := by
      intro i
      fin_cases i
      all_goals first | exact (le_max_left _ _) | exact (le_max_left _ _).trans hn
    have hli_frob := frobenius_graph_linIndep_geo (B := 2 * n + 1) (by decide : 0 < p7000)
      (ground C) (fun j => geoVal (fOf j)) hind_geo
    let gFam : Fin m × Fin p7000 × Fin (2 * n + 1) → GeoJets5 := fun x =>
      MvPolynomial.rename Fin.castSucc (geoVal (fOf x.1)) *
        (MvPolynomial.X (3 : Fin 5)) ^ (x.2.1 : ℕ) *
        (MvPolynomial.X (4 : Fin 5)) ^ (x.2.2 : ℕ)
    have hli_W : LinearIndependent GeoField (fun x => Ideal.Quotient.mk (geo W) (gFam x)) := by
      rw [Fintype.linearIndependent_iff] at hli_frob ⊢
      intro c hc
      apply hli_frob c
      have h0 := congrArg (Ideal.Quotient.factor hleW) hc
      simp only [map_sum, map_zero] at h0
      convert h0 using 1
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsm1 : c x • Ideal.Quotient.mk (geo W) (gFam x) =
          Ideal.Quotient.mk (geo W) (c x • gFam x) :=
        (map_smul (Ideal.Quotient.mkₐ GeoField (geo W)) (c x) (gFam x)).symm
      have hsm2 : c x • Ideal.Quotient.mk ((ground C).comap (frobEvalGeo p7000).toRingHom) (gFam x) =
          Ideal.Quotient.mk ((ground C).comap (frobEvalGeo p7000).toRingHom) (c x • gFam x) :=
        (map_smul (Ideal.Quotient.mkₐ GeoField ((ground C).comap (frobEvalGeo p7000).toRingHom)) (c x) (gFam x)).symm
      change c x • Ideal.Quotient.mk ((ground C).comap (frobEvalGeo p7000).toRingHom) (gFam x) =
        Ideal.Quotient.factor hleW (c x • Ideal.Quotient.mk (geo W) (gFam x))
      rw [hsm1, hsm2]
      rfl
    have hmem_space : ∀ x, gFam x ∈ space A := by
      intro ⟨j, r, b⟩
      rw [space, MvPolynomial.mem_restrictSupport_iff]
      intro e he
      have hA_eq : A = Support4Cap5 (agg D.c t univ) + (∑ i, t i * (2 * D.b i)) • lastSlotSet :=
        diag_prism D.valid D.b t
      rw [hA_eq]
      have hsupp_mul := MvPolynomial.support_mul (MvPolynomial.rename Fin.castSucc (geoVal (fOf j)) *
        (MvPolynomial.X (3 : Fin 5)) ^ (r : ℕ)) ((MvPolynomial.X (4 : Fin 5)) ^ (b : ℕ)) he
      rcases Finset.mem_add.mp hsupp_mul with ⟨e₁, he₁, e₂, he₂, rfl⟩
      have hsupp_mul2 := MvPolynomial.support_mul (MvPolynomial.rename Fin.castSucc (geoVal (fOf j)))
        ((MvPolynomial.X (3 : Fin 5)) ^ (r : ℕ)) he₁
      rcases Finset.mem_add.mp hsupp_mul2 with ⟨e₀, he₀, e₃, he₃, rfl⟩
      have he₃_eq : e₃ = Finsupp.single (3 : Fin 5) (r : ℕ) := by
        rw [MvPolynomial.X_pow_eq_monomial] at he₃
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he₃)
      have he₂_eq : e₂ = Finsupp.single (4 : Fin 5) (b : ℕ) := by
        rw [MvPolynomial.X_pow_eq_monomial] at he₂
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he₂)
      subst he₃_eq he₂_eq
      rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at he₀
      rcases Finset.mem_image.mp he₀ with ⟨u, hu, rfl⟩
      have hu_f : u ∈ (fOf j).support := MvPolynomial.support_map_subset _ _ hu
      have hu_deg : u 0 + u 1 + u 2 + u 3 ≤ M₀ := by
        have htd : u.sum (fun _ k => k) ≤ (fOf j).totalDegree :=
          Finset.le_sup (f := fun s => s.sum fun _ k => k) hu_f
        have hleM : (fOf j).totalDegree ≤ M₀ :=
          Finset.le_sup (f := fun j => (fOf j).totalDegree) (Finset.mem_univ j)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at htd
        exact htd.trans hleM
      refine ⟨Finsupp.mapDomain Fin.castSucc u + Finsupp.single (3 : Fin 5) (r : ℕ), ?_,
        Finsupp.single (4 : Fin 5) (b : ℕ), ?_, rfl⟩
      · have h0_le : 2 * L ≤ (agg D.c t univ).1.1 ∧ 2 * L ≤ (agg D.c t univ).1.2.1 ∧
            2 * L ≤ (agg D.c t univ).1.2.2.1 ∧ 4 * L ≤ (agg D.c t univ).1.2.2.2 ∧
            2 * L ≤ (agg D.c t univ).2 := by
          have ht0 : t 0 = L := rfl
          have hc0 := cov
          simp only [leClass4, leCap4, unitClass4, unitCap4] at hc0
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · exact le_trans (show 2 * L ≤ 2 * t 0 * (D.c 0).1.1 by rw [ht0]; nlinarith [hc0.1.1])
              (Finset.single_le_sum (f := fun i => 2 * t i * (D.c i).1.1) (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 5)))
          · exact le_trans (show 2 * L ≤ 2 * t 0 * (D.c 0).1.2.1 by rw [ht0]; nlinarith [hc0.1.2.1])
              (Finset.single_le_sum (f := fun i => 2 * t i * (D.c i).1.2.1) (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 5)))
          · exact le_trans (show 2 * L ≤ 2 * t 0 * (D.c 0).1.2.2.1 by rw [ht0]; nlinarith [hc0.1.2.2.1])
              (Finset.single_le_sum (f := fun i => 2 * t i * (D.c i).1.2.2.1) (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 5)))
          · exact le_trans (show 4 * L ≤ 2 * t 0 * (D.c 0).1.2.2.2 by rw [ht0]; nlinarith [hc0.1.2.2.2])
              (Finset.single_le_sum (f := fun i => 2 * t i * (D.c i).1.2.2.2) (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 5)))
          · exact le_trans (show 2 * L ≤ 2 * t 0 * (D.c 0).2 by rw [ht0]; nlinarith [hc0.2])
              (Finset.single_le_sum (f := fun i => 2 * t i * (D.c i).2) (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 5)))
        have hM_le : M₀ + p7000 ≤ L := le_max_right _ _
        have hr_lt : (r : ℕ) < p7000 := r.isLt
        have hmap (k : Fin 4) : (Finsupp.mapDomain Fin.castSucc u) k.castSucc = u k := by
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          rw [Finset.sum_eq_single k]
          · simp
          · intro a _ ha
            rw [Finsupp.single_eq_of_ne (fun h => ha ((Fin.castSucc_injective 4) h).symm)]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        have hmap4 : (Finsupp.mapDomain Fin.castSucc u) (4 : Fin 5) = 0 := by
          rw [Finsupp.mapDomain_notin_range]
          rintro ⟨k, hk⟩
          have := congrArg Fin.val hk
          dsimp at this; omega
        simp only [Support4Cap5, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 3),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 3),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 5) ≠ 3),
          Finsupp.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 3)]
        simp only [show (0 : Fin 5) = (0 : Fin 4).castSucc from rfl,
          show (1 : Fin 5) = (1 : Fin 4).castSucc from rfl,
          show (2 : Fin 5) = (2 : Fin 4).castSucc from rfl,
          show (3 : Fin 5) = (3 : Fin 4).castSucc from rfl,
          hmap, hmap4]
        omega
      · rw [last_interval]
        refine ⟨b, ?_, rfl⟩
        have hb_le : (b : ℕ) ≤ 2 * n := Nat.lt_succ_iff.mp b.isLt
        have h4 : 2 * n ≤ ∑ i, t i * (2 * D.b i) := by
          have ht4 : t 4 * (2 * D.b 4) = 2 * n := by
            change n * (2 * D.b 4) = 2 * n
            rw [hc.2]; ring
          rw [← ht4]
          exact Finset.single_le_sum (f := fun i => t i * (2 * D.b i)) (fun i _ => Nat.zero_le _) (Finset.mem_univ (4 : Fin 5))
        exact hb_le.trans h4
    have hcard_le : m * p7000 * (2 * n + 1) ≤ rankQ A (geo W) := by
      have hA_eq : A = Support4Cap5 (agg D.c t univ) + (∑ i, t i * (2 * D.b i)) • lastSlotSet :=
        diag_prism D.valid D.b t
      have hfinA : Finite A := by
        rw [hA_eq]
        infer_instance
      let _ := Fintype.ofFinite A
      have hVfin : Module.Finite GeoField (spanQ A (geo W)) := by
        have hSfin : Module.Finite GeoField (space A) :=
          Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField A)
        exact Module.Finite.map _ _
      let vSpan : Fin m × Fin p7000 × Fin (2 * n + 1) → spanQ A (geo W) :=
        fun x => ⟨Ideal.Quotient.mk (geo W) (gFam x), ⟨gFam x, hmem_space x, rfl⟩⟩
      have hli_span : LinearIndependent GeoField vSpan := hli_W.of_comp (spanQ A (geo W)).subtype
      have hle := hli_span.fintype_card_le_finrank
      simp only [Fintype.card_prod, Fintype.card_fin, ← mul_assoc] at hle
      exact hle
    have hhilb := hb_h t hgt
    simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero] at hhilb
    change ((rankQ A (geo W) : ℕ) : ℚ) =
      b_h + (y_h 0 * L + (y_h 1 * L + (y_h 2 * L + (y_h 3 * L + y_h 4 * n)))) at hhilb
    have hcast : ((m * p7000 * (2 * n + 1) : ℕ) : ℚ) ≤ ((rankQ A (geo W) : ℕ) : ℚ) :=
      Nat.cast_le.mpr hcard_le
    linarith
  let M3 := Poly3Z ⧸ C.map toPoly3Z
  let b := Module.Basis.ofVectorSpace RatZ M3
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex RatZ M3) := by
    by_contra hinf
    have : Infinite (Module.Basis.ofVectorSpaceIndex RatZ M3) := not_finite_iff_infinite.mp hinf
    let emb : Fin (B + 1) → Module.Basis.ofVectorSpaceIndex RatZ M3 :=
      fun i => Infinite.natEmbedding _ i.1
    have hemb_inj : Function.Injective emb := fun i j hij =>
      Fin.ext ((Infinite.natEmbedding _).injective hij)
    have hli : LinearIndependent RatZ (b ∘ emb) := b.linearIndependent.comp emb hemb_inj
    have hle := hli_bound (b ∘ emb) hli
    linarith
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex RatZ M3) := Fintype.ofFinite _
  have hfin : Module.Finite RatZ M3 := Module.Finite.of_basis b
  have hfinrank_le : Module.finrank RatZ M3 ≤ B := by
    let eFin : Fin (Fintype.card (Module.Basis.ofVectorSpaceIndex RatZ M3)) ≃
        Module.Basis.ofVectorSpaceIndex RatZ M3 := (Fintype.equivFin _).symm
    have hli : LinearIndependent RatZ (b ∘ eFin) := b.linearIndependent.comp eFin eFin.injective
    have hcard : Module.finrank RatZ M3 = Fintype.card (Module.Basis.ofVectorSpaceIndex RatZ M3) :=
      Module.finrank_eq_card_basis b
    have hle := hli_bound (b ∘ eFin) hli
    rw [← hcard] at hle
    have hlt : Module.finrank RatZ M3 * p7000 < (B + 1) * p7000 := by
      exact_mod_cast hle.trans_lt hB
    have hlt' : Module.finrank RatZ M3 < B + 1 := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hprime3 : (C.map toPoly3Z).IsPrime := isPrime_map_toPoly3Z hC_prime hdomZ
  have hdeg_pos : 1 ≤ Module.finrank RatZ M3 := by
    have : Nontrivial M3 := Ideal.Quotient.nontrivial_iff.mpr hprime3.ne_top
    exact Module.finrank_pos
  exact ⟨hfin, hdeg_pos, hfinrank_le⟩

/-- `WindOK`: either `area cap < R.w * p7000` (eliminating Frobenius-graph curves directly at zero
    extra cost), or `d_max ≥ 1` with `area cap < (d_max + 1) * R.w * p7000` and `R` valid on
    `Slim.box L_d L_d` (`3 * d_max ≤ L_d`), pricing Frobenius-graph curves via univariate minimal
    polynomials. -/
def WindOK (M : P1.ModelAt 35619 u del) (R : Ledger) (cap : Bounds) : Prop :=
  area cap < (R.w : ℚ) * p7000 ∨
  ∃ d_max L_d : ℕ, 1 ≤ d_max ∧ d_max < p7000 ∧ 3 * d_max ≤ L_d ∧
    area cap < ((d_max + 1 : ℕ) : ℚ) * ((R.w : ℚ) * p7000) ∧
    leClass4 unitClass4 (cap.c 0) ∧
    leClass4 unitClass4 (R.D.c 0) ∧
    Valid R.D M R.rate (Slim.box L_d L_d)

lemma WindOK.graph_count {R : Ledger} {cap : Bounds}
    (hW : WindOK M R cap) (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hq : Quay π m W) (hr : fourRows R₀ cap)
    (hc : cap.c 4 = UClass4 ∧ cap.b 4 = 1)
    (ht : R.w ≤ times4 π W)
    (hE : Δ ⊆ Γ) (hh : 1 < Δ.card) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ)
    (hg : graph parameter ∈ W) :
    (Δ.card : ℚ) ≤ R.rate * mass R.D.shape W {4} := by
  rcases hW with hblock | ⟨d_max, L_d, hd1, hd_lt, hL, harea, hcov_cap, hcov_R, hval⟩
  · exact (hq.proper hr hc hblock ht hh hon hg).elim
  have hmass : mass cap.shape W {4} < (((d_max + 1) * p7000 : ℕ) : ℚ) := by
    have hsc := (hq.scaled hr ht).trans_lt harea
    have hwpos : (0 : ℚ) < R.w := Nat.cast_pos.mpr R.pos
    have hmul : (R.w : ℚ) * mass cap.shape W {4} < (R.w : ℚ) * (((d_max + 1) * p7000 : ℕ) : ℚ) := by
      push_cast at hsc ⊢; linarith
    exact lt_of_mul_lt_mul_left hmul hwpos.le
  have heqW : W = locus parameter (ordinary W) := on_graph hg
  have hC_prime : (ordinary W).IsPrime := hq.prime.comap _
  have hC_dim : d4 (ordinary W) = 1 :=
    (locus_dim _ _).symm.trans ((congrArg d5 heqW.symm).trans hq.dim)
  have hsev : Several (ordinary W) :=
    several_of_many hC_prime hC_dim hE (fun γ hγ => at_ordinary (hon γ hγ)) hh
  obtain ⟨hfin, hpos, hle⟩ :=
    graph_finrank_le_mass cap hcov_cap hc hq.prime hq.limit hq.dim hsev.dz hg hmass
  have hP_prime : ((ordinary W).map toPoly3Z).IsPrime := isPrime_map_toPoly3Z hC_prime hsev.dz
  have hiso : Slim.isolatedWith ((ordinary W).map toPoly3Z) (Slim.box L_d L_d) :=
    univariate_minimal_poly_isolates_box ((ordinary W).map toPoly3Z) hP_prime hfin hle hL
  obtain ⟨s, x, hs, h1, h2, hmin⟩ := hiso
  have helig : Eligible R.D M R.rate W := by
    rw [heqW]
    exact ⟨ordinary W, Slim.box L_d L_d, rfl,
      PricedCurve.standard ⟨hsev.hp, hval.ch, hval.pos, hval.eps, hsev.dz, hsev.dy,
        hfin, hpos, hle.trans_lt hd_lt, s, x, hs, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
        fun i => Slim.room_iff.mp (h2 i), hmin⟩,
      hval.cap, hval.price⟩
  exact helig.count rule hm hcov_R hq.dim hq.limit hE hon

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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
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

structure Direct (R₀ : Ramp) (M : P1.ModelAt 35619 u del) (B : Bills) where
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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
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

structure DirectEdition (R₀ : Ramp) (M : P1.ModelAt 35619 u del) (T₀ : Tables) where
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
    (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ) (γ : K) :=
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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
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
    (hh : Deep R₀ e m) (hw : Port π m W)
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
    apply hh.bill3 h.positive hr h.step hw.here hL hv (by omega)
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
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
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
    (hh : Deep R₀ e m) (hw : Quay π m W)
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
    (hh : Deep R₀ e m) (hA : A ⊆ Γ)
    (ha : OpenAt R₀ 4 d (mark M F γ)) (hb : OpenAt R₀ 3 b (mark M F γ))
    (ht : baseOf (R₀.floor m) (mark M F γ)) :
    CountsAt π m T₀ A M F γ := by
  refine ⟨⟨point_prime _ _,dim_point _ _,ht,ha.raise h.four le_rfl,
    hb.raise (h.three.trans h.step) le_rfl,h.step⟩,?_,?_⟩
  · exact fun W hw hl _ => h.primary hh hw (ha.along hl) (hb.along hl) ⟨_,_,hl⟩
  exact fun W hw hl hm => h.secondary hh hw (ha.along hl) (hb.along hl) ⟨_,_,hl⟩
      (hm.varies hA hw.prime)

theorem MainCap.count (h : MainCap R₀ e m n d b T₀) (hh : Deep R₀ e m)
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
