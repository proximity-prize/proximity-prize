import ProximityPrize.SubmissionLower.ProofRectLadder7054
import ProximityPrize.SubmissionLower.ProofRectTriangle7054
import ProximityPrize.SubmissionLower.ProofRectBright7054

set_option autoImplicit false
set_option Elab.async false

section RectFreeAxis7054

set_option maxHeartbeats 615000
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
local instance explicit101 : CommRing Poly5 := inferInstance

open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K} {F : P1.FamilyAt 178914 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

variable {t s₀ : Fin 5}

def simple (P : Ideal Jets5) (t s₀ : Fin 5) :=
  ∀ f ∈ P, pderiv s₀ f = 0 → pderiv t f ∈ P

lemma free_deriv {φ : σ → Fin 5} (h : ∀ i, φ i ≠ t)
    (f : MvPolynomial σ BaseField) : pderiv t (rename φ f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f i hf =>
    rw [map_mul,rename_X,Derivation.leibniz,hf,pderiv_X_of_ne (h i)]
    simp

lemma flat_sum (ha : ∀ f, pderiv s₀ (a₀ f) = 0) (h : t ≠ s₀) (f : Fin r → MvPolynomial σ BaseField) :
    pderiv s₀ (∑ i : Fin r, MvPolynomial.X t ^ (i:ℕ) * a₀ (f i)) = 0 := by
  rw [map_sum]
  exact sum_eq_zero fun i _ => by
    rw [Derivation.leibniz,pderiv_pow,pderiv_X_of_ne h,ha]
    simp

lemma shift_powers (ha : ∀ f, pderiv t (a₀ f) = 0)
    (f : Fin (r+1) → MvPolynomial σ BaseField) :
    pderiv t (∑ i : Fin (r+1), MvPolynomial.X t ^ (i:ℕ) * a₀ (f i)) =
      ∑ i : Fin r, MvPolynomial.X t ^ (i:ℕ) * a₀ ((i.succ.val: MvPolynomial σ BaseField) * f i.succ) := by
  rw [Fin.sum_univ_succ,map_add,map_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,ha,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Derivation.leibniz,pderiv_pow,pderiv_X_self,ha,map_mul,map_natCast]
  simp only [Fin.val_succ,Nat.add_sub_cancel,smul_eq_mul]
  ring

lemma simple.separate (hP : P.IsPrime) (hs : simple P t s₀) (hne : t ≠ s₀)
    (ha : ∀ f, pderiv t (a₀ f) = 0) (hb : ∀ f, pderiv s₀ (a₀ f) = 0)
    (he : ∀ f, a₀ f ∈ P ↔ f ∈ R) (hr : r ≤ p7000) :
    Separate R P a₀ (fun i : Fin r => MvPolynomial.X t ^ (i:ℕ)) := by
  induction r with
  | zero => exact fun _ _ i => Fin.elim0 i
  | succ r ih =>
    intro f hf
    have hd := hs _ hf (flat_sum hb hne f)
    rw [shift_powers ha] at hd
    have hv (i : Fin r) : a₀ (f i.succ) ∈ P := by
      have hsub := ih (by omega) (fun j : Fin r => (j.succ.val: MvPolynomial σ BaseField) * f j.succ) hd i
      have hm := (he _).mpr hsub
      rw [map_mul,map_natCast] at hm
      exact (hP.mem_or_mem hm).resolve_left (small_cast5 P (by simp) (by simp;omega))
    intro i
    apply (he _).mp
    refine Fin.cases ?_ hv i
    simp only [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul] at hf
    exact (P.add_mem_iff_left (P.sum_mem fun i _ => P.mul_mem_left _ (hv i))).mp hf

end Ladder
end Rect

end
end Koala7054

end RectFreeAxis7054

section RectIndependence7054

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

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

variable {t s₀ : Fin 5}


lemma absent (hP : P.IsPrime) (ho : ¬ ∃ x y, Axes P x y) : simple P 3 4 ∨ simple P 4 3 := by
  by_cases hz : movingAt P 3
  · right
    obtain ⟨x,hx,hz⟩ := hz
    intro f hf he
    by_contra hv
    apply ho
    refine ⟨_,_,transverse hP hx hf ?_⟩
    rw [jac,he,mul_zero,sub_zero]
    exact fun ht => (hP.mem_or_mem ht).elim hz hv
  · left
    exact fun f hf _ => Classical.byContradiction fun hg => hz ⟨f,hf,hg⟩

variable {B : Shape} {I : Finset (Fin 5)} {φ : σ → Fin 5} [Finite σ]

lemma independent_axes
    (hp : (W.map (pack BaseField)).IsPrime) (hw : Bound W I.card)
    (hf : FitsProjection B I φ)
    (hr : (affineHilbertPolynomial R).natDegree = I.card)
    (he : ∀ f, rename φ f ∈ W.map (pack BaseField) ↔ f ∈ R)
    (hs : ∀ i, (φ i).val < 3)
    (hlt : mass B W I < (p7000:ℚ) * affineDegree R) :
    ∃ x y, Axes (W.map (pack BaseField)) x y := by
  have hz := free_deriv (t:=3) (φ:=φ) (fun i h => by have := hs i;rw [h] at this;revert this;decide)
  have hv := free_deriv (t:=4) (φ:=φ) (fun i h => by have := hs i;rw [h] at this;revert this;decide)
  by_contra hn
  apply not_le_of_gt hlt
  rcases absent hp hn with h|h
  · exact (h.separate hp (by decide) hz hv he (le_refl p7000)).price hf hw hr
  · exact (h.separate hp (by decide) hv hz he (le_refl p7000)).price hf hw hr

end Ladder
end Rect

end
end Koala7054

end RectIndependence7054

section RectSlab7054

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

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

open Koala7049.Lift
variable {u₀ : ℕ} {I : Finset (Fin 5)} {φ : σ → Fin 5}

def slab (c : Class4) (b : ℕ) := Support4Cap5 c + b • lastSlotSet

lemma doubled {c : Class4} (hc : Chamber4 c.1) (b : ℕ) :
    2 • slab c b = slab (scaleClass4 2 c) (2*b) := by
  rw [slab,slab,nsmul_add,support4Cap5_nsmul hc,mul_comm 2 b,mul_nsmul]

omit [Finite σ] in
lemma FitsProjection.of_slab {c : Class4} {b : ℕ}
    (hI : I.Nonempty) (hi : Function.Injective φ)
    (hs : ∀ i, Finsupp.single (φ i) 1 ∈ slab c b)
    (hb : ∀ i ∈ I, D.c i = c ∧ D.b i = b) : FitsProjection D.shape I φ := by
  refine ⟨hi,hI,slab c b,⟨_,zero_mem_support4Cap5 _,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩,hs,?_⟩
  intro i hi'
  obtain ⟨e,f⟩ := hb i hi'
  subst c b
  exact (doubled (D.valid i) (D.b i)).symm

lemma spatial_unit (i : Fin 5) (hi : i.val < 3) :
    Finsupp.single i 1 ∈ slab J0Class4 0 := by
  refine ⟨_,?_,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
  fin_cases i <;> simp [Support4Cap5,J0Class4] at hi ⊢

omit [Finite σ] in
lemma FitsProjection.spatial (hI : I.Nonempty) (hi : Function.Injective φ)
    (hs : ∀ i, (φ i).val < 3)
    (hb : ∀ i ∈ I, D.c i = J0Class4 ∧ D.b i = 0) : FitsProjection D.shape I φ :=
  .of_slab hI hi (fun i => spatial_unit _ (hs i)) hb

lemma FitsProjection.arrow (hI : I.Nonempty)
    (hb : ∀ i ∈ I, D.c i = (ray1,1) ∧ D.b i = 1) : FitsProjection D.shape I arrow := by
  apply FitsProjection.of_slab hI (by decide) _ hb
  intro i
  fin_cases i
  · refine ⟨_,?_,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
    simp [Support4Cap5,ray1,Koala7049.Lift.arrow]
  · refine ⟨_,?_,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
    simp [Support4Cap5,ray1,Koala7049.Lift.arrow]
  · refine ⟨_,zero_mem_support4Cap5 _,_,?_,zero_add _⟩
    exact (last_interval 1 _).mpr ⟨1,le_rfl,rfl⟩

end Ladder
end Rect

end
end Koala7054

end RectSlab7054

section RectGraphPrice7054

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

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

open Koala7049.Lift
variable {u₀ : ℕ} {I : Finset (Fin 5)} {φ : σ → Fin 5}

theorem projection (hw : Bound W I.card)
    (hf : FitsProjection D.shape I φ)
    (hr : (affineHilbertPolynomial R).natDegree = I.card)
    (he : ((W.map (pack BaseField)).comap (rename φ).toRingHom) = R) :
    affineDegree R ≤ mass D.shape W I := by
  have hz : Separate R (W.map (pack BaseField)) (rename φ) (fun _ : Fin 1 => 1) := by
    intro f hg i
    rw [←he]
    fin_cases i
    simp only [Fin.sum_univ_one,one_mul] at hg
    exact hg
  simpa using hz.price hf hw hr

theorem graph_charge {S : Ideal Poly4} (hs : S.IsPrime) (hfree : FreeYZ S)
    {n : ℕ} (hp : 1 < n)
    (hw : Bound (locus (powZ n) S) I.card)
    (hf : FitsProjection D.shape I arrow) (hi : I.card = 2) :
    (n:ℚ) ≤ mass D.shape (locus (powZ n) S) I := by
  have hn : (gate n) ≠ 0 := by
    intro hz
    have h := gate_large hp
    rw [hz,totalDegree_zero] at h
    omega
  have htop : Ideal.span {(gate n)} ≠ ⊤ := by
    intro ht
    have h := gate_contraction (n:=n) hfree
    rw [ht] at h
    have h1 : rename arrow (1 : Tri) ∈ (locus (powZ n) S).map (pack BaseField) :=
      show (1 : Tri) ∈ ((locus (powZ n) S).map (pack BaseField)).comap (rename arrow).toRingHom by
        rw [h];trivial
    rw [map_one,←map_one (pack BaseField),mem_pack,mem_locus,Polynomial.eval_one] at h1
    exact hs.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hi := natDegree_affineHilbertPolynomial_span_singleton_add_one hn htop
  rw [Nat.card_fin] at hi
  refine le_trans ?_ (projection hw hf (by omega) (gate_contraction hfree))
  rw [affineDegree_span_singleton hn]
  exact_mod_cast gate_large hp

theorem axes_of_base (hp : (W.map (pack BaseField)).IsPrime) (hw : Bound W I.card)
    (hf : FitsProjection D.shape I φ) (hc : Nat.card σ = I.card)
    (he : ∀ f : MvPolynomial σ BaseField, rename φ f ∈ W.map (pack BaseField) → f = 0)
    (hs : ∀ i, (φ i).val < 3) (hl : mass D.shape W I < (p7000:ℚ)) :
    ∃ x y, Axes (W.map (pack BaseField)) x y := by
  apply independent_axes (R:=⊥) hp hw hf (natDegree_affineHilbertPolynomial_bot.trans hc) _ hs
  · simpa only [affineDegree_bot,mul_one] using hl
  · intro f
    refine ⟨he f,fun e => ?_⟩
    rw [(show f = 0 from e),map_zero]
    exact Ideal.zero_mem _

end Ladder
end Rect

end
end Koala7054

end RectGraphPrice7054

section RectGenerators7054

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

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

variable {k : Type} [Field k] {l : ℕ} {J : Ideal (MvPolynomial (Fin l) k)}

lemma normalize {Q : Type} [CommRing Q] [IsDomain Q] [Algebra k Q]
    {d : ℕ} (ψ : MvPolynomial (Fin d) k →ₐ[k] Q)
    (hψ : Function.Injective ψ) (hfin : ψ.Finite) :
    Algebra.trdeg k Q = (d:Cardinal) := by
  let R₀ := MvPolynomial (Fin d) k
  let _ : Algebra R₀ Q := ψ.toRingHom.toAlgebra
  have : Module.Finite R₀ Q := hfin
  have : IsScalarTower k R₀ Q := IsScalarTower.of_algebraMap_eq (fun a => (ψ.commutes a).symm)
  have : FaithfulSMul R₀ Q := (faithfulSMul_iff_algebraMap_injective R₀ Q).mpr hψ
  have : Algebra.IsIntegral R₀ Q := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsAlgebraic R₀ Q := Algebra.IsIntegral.isAlgebraic
  rw [←trdeg_add_eq k R₀ (A:=Q),trdeg_eq_zero (R:=R₀),add_zero]
  simp [R₀,MvPolynomial.trdeg_of_isDomain]

theorem trdeg (hp : J.IsPrime) :
    Algebra.trdeg k (MvPolynomial (Fin l) k ⧸ J) =
      ((affineHilbertPolynomial J).natDegree : Cardinal) := by
  let Q := MvPolynomial (Fin l) k ⧸ J
  have : IsDomain Q := Ideal.Quotient.isDomain J
  obtain ⟨d,ψ,hψ,hfin⟩ := exists_finite_inj_algHom_of_fg k Q
  have hd : (affineHilbertPolynomial J).natDegree = d := by
    simpa only [Nat.card_fin] using natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective ψ hfin hψ
  rw [hd]
  exact normalize ψ hψ hfin

def gen (J : Ideal (MvPolynomial (Fin l) k)) (i : Fin l) :=
  Ideal.Quotient.mk J (MvPolynomial.X i)

lemma generate (J : Ideal (MvPolynomial (Fin l) k)) :
    Algebra.adjoin k (Set.range (gen J)) = ⊤ := by
  apply top_unique
  intro q hq
  clear hq
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective q
  induction f using MvPolynomial.induction_on with
  | C c => exact Subalgebra.algebraMap_mem _ c
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul_X f i hf =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hf (Algebra.subset_adjoin ⟨i,rfl⟩)

end Ladder
end Rect

end
end Koala7054

end RectGenerators7054

section RectPartner7054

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

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

variable {k : Type} [Field k] {l : ℕ} {J : Ideal (MvPolynomial (Fin l) k)}

lemma pair_gen {i : Fin l} (hp : J.IsPrime) (hd : 1 < (affineHilbertPolynomial J).natDegree)
    (hg : Transcendental k (gen J i)) :
    ∃ j, j ≠ i ∧ AlgebraicIndependent k ![gen J j,gen J i] := by
  let H := MvPolynomial (Fin l) k ⧸ J
  let S := Set.range (gen J)
  have ha : Algebra.IsAlgebraic (Algebra.adjoin k S) H := by
    unfold S
    rw [generate]
    refine ⟨fun x => ?_⟩
    let T := (⊤:Subalgebra k H)
    have hz : IsIntegral T (algebraMap T H (⟨x,trivial⟩)) := isIntegral_algebraMap
    exact hz.isAlgebraic
  have ht : AlgebraicIndepOn k id ({gen J i} : Set H) := by
    exact algebraicIndependent_unique_type_iff.mpr hg
  obtain ⟨u,hu,hs,hb⟩ := exists_isTranscendenceBasis_between ({gen J i} : Set H) S
    (Set.singleton_subset_iff.mpr ⟨i,rfl⟩) ht
  have hi : gen J i ∈ u := hu (Set.mem_singleton _)
  have he : ∃ x ∈ u, x ≠ gen J i := by
    by_contra! h
    have he : u = {gen J i} := Set.Subset.antisymm (fun x hx => h x hx) hu
    have hc := hb.cardinalMk_eq_trdeg
    rw [he,Cardinal.mk_singleton,trdeg hp] at hc
    exact (ne_of_lt (show (1:Cardinal) < ((affineHilbertPolynomial J).natDegree:Cardinal)
      by exact_mod_cast hd)) hc
  obtain ⟨x,hx,hne⟩ := he
  obtain ⟨j,rfl⟩ := hs hx
  let v : Fin 2 → u := ![⟨gen J j,hx⟩,⟨gen J i,hi⟩]
  have hv : Function.Injective v := by
    intro a b he
    have e := congrArg Subtype.val he
    fin_cases a <;> fin_cases b <;> first | rfl | exact (hne e).elim | exact (hne e.symm).elim
  have h := hb.1.comp v hv
  rw [←FinVec.map_eq] at h
  exact ⟨j,fun hj => hne (congrArg _ hj),h⟩

lemma eval_gen (J : Ideal (MvPolynomial (Fin l) k)) {τ : Type} (j : τ → Fin l)
    (f : MvPolynomial τ k) :
    Ideal.Quotient.mk J (rename j f) = aeval ((gen J) ∘ j) f := by
  rw [←aeval_rename]
  have h : aeval (gen J) = Ideal.Quotient.mkₐ k J := by
    ext
    rw [aeval_X]
    rfl
  rw [h]
  rfl

end Ladder
end Rect

end
end Koala7054

end RectPartner7054

section RectGated7054

set_option maxHeartbeats 604000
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

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

open Koala7049.Lift
variable {u₀ : ℕ} {I : Finset (Fin 5)} {φ : σ → Fin 5}

def collapse (n : ℕ) : Tri →ₐ[BaseField] MvPolynomial (Fin 2) BaseField :=
  aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (MvPolynomial.X 1)^n]

lemma folded (n : ℕ) (f : Tri) :
    foldYZ (forget n f) = rename (Fin.castSucc : Fin 2 → Fin 3) (collapse n f) := by
  have he : foldYZ.comp (forget n) = (rename Fin.castSucc).comp (collapse n) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [foldYZ,forget,collapse,Fin.castSucc]
  exact DFunLike.congr_fun he f

lemma collapse_val {H : Type} [CommRing H] [Algebra BaseField H] (y z : H)
    (n : ℕ) (f : Tri) :
    aeval ![y,z] (collapse n f) = aeval ![y,z,z^n] f := by
  have he : (aeval ![y,z]).comp (collapse n) = aeval ![y,z,z^n] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [collapse]
  exact DFunLike.congr_fun he _

lemma gated {P : Ideal Jets5} {j : Fin 5} {n : ℕ}
    (hg : gen P 4 = gen P 3 ^ n) (hi : AlgebraicIndependent BaseField ![gen P j,gen P 3]) :
    P.comap (rename ![j,3,4]).toRingHom = Ideal.span {gate n} := by
  have he (f : Tri) : f ∈ P.comap (rename ![j,3,4]).toRingHom ↔
      aeval ![gen P j,gen P 3] (collapse n f) = 0 := by
    change rename ![j,3,4] f ∈ P ↔ _
    rw [←Ideal.Quotient.eq_zero_iff_mem,eval_gen,collapse_val,
      show gen P ∘ ![j,3,4] = ![gen P j,gen P 3,gen P 3 ^ n] by
        funext i;fin_cases i <;> first | rfl | exact hg]
  apply le_antisymm
  · intro f hf
    have h := algebraicIndependent_iff.mp hi _ ((he f).mp hf)
    simpa only [folded,h,map_zero,sub_zero] using gate_mem (n:=n) f
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply (he _).mpr
    simp [gate,collapse]

end Ladder
end Rect

end
end Koala7054

end RectGated7054

section RectGatePair7054

set_option maxHeartbeats 600000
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

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

open Koala7049.Lift
variable {u₀ : ℕ} {I : Finset (Fin 5)} {φ : σ → Fin 5}

lemma gate_pair {P : Ideal Jets5} {n : ℕ} (hn : 1 < n)
    (hp : P.IsPrime) (hd : (affineHilbertPolynomial P).natDegree = 2)
    (hg : gen P 4 = gen P 3 ^ n) (ht : Transcendental BaseField (gen P 3)) :
    ∃ j : Fin 5, j.val < 3 ∧
      P.comap (rename ![j,3,4]).toRingHom = Ideal.span {gate n} := by
  obtain ⟨j,hj,hi⟩ := pair_gen hp (by omega) ht
  have h4 : j ≠ 4 := by
    rintro rfl
    let e : MvPolynomial (Fin 2) BaseField := MvPolynomial.X 0 - MvPolynomial.X 1 ^ n
    have he : e = 0 := algebraicIndependent_iff.mp hi e (by simp [e,hg])
    have hh := congrArg (eval ![(1:BaseField),0]) he
    simp [e,zero_pow (show n ≠ 0 by omega)] at hh
  exact ⟨j,by omega,gated hg hi⟩

lemma FitsProjection.full {j : Fin 5} (hj : j.val < 3) (hI : I.Nonempty)
    (hb : ∀ i ∈ I, D.c i = unitClass4 ∧ D.b i = 1) :
    FitsProjection D.shape I ![j,3,4] := by
  apply FitsProjection.of_slab hI _ _ hb
  · intro i k
    fin_cases i <;> fin_cases k <;> simp <;> omega
  intro i
  fin_cases i
  · refine ⟨_,?_,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
    fin_cases j <;> simp [Support4Cap5,unitClass4,unitCap4] at hj ⊢
  · refine ⟨_,?_,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
    simp [Support4Cap5,unitClass4,unitCap4]
  · refine ⟨_,zero_mem_support4Cap5 _,_,?_,zero_add _⟩
    exact (last_interval 1 _).mpr ⟨1,le_rfl,rfl⟩

lemma gate_full {n : ℕ} (hn : 1 < n) (hp : (liftIdeal W).IsPrime) (hd : d5 W = 2)
    (hg : gen (liftIdeal W) 4 = gen (liftIdeal W) 3 ^ n)
    (ht : Transcendental BaseField (gen (liftIdeal W) 3))
    (hw : Bound W I.card) (hc : I.card = 2)
    (hb : ∀ i ∈ I, D.c i = unitClass4 ∧ D.b i = 1) :
    (n:ℚ) ≤ mass D.shape W I := by
  obtain ⟨j,hj,he⟩ := gate_pair hn hp hd hg ht
  have hne : gate n ≠ 0 := by
    intro hz
    have h := gate_large hn
    rw [hz,totalDegree_zero] at h
    omega
  have ht' : Ideal.span {gate n} ≠ ⊤ := by rw [←he];exact (hp.comap _).ne_top
  have hi := natDegree_affineHilbertPolynomial_span_singleton_add_one hne ht'
  rw [Nat.card_fin] at hi
  have ne := Finset.card_pos.mp (show I.card > 0 by omega)
  refine le_trans ?_ (projection hw (FitsProjection.full hj ne hb) (by omega) he)
  rw [affineDegree_span_singleton hne]
  exact_mod_cast gate_large hn

end Ladder
end Rect

end
end Koala7054

end RectGatePair7054

section RectVary7054

set_option maxHeartbeats 540000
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

open K1_13_6_2_4_1 (backwardDiff previous backwardDiff_apply backwardDiff_coeff_squarefree
  backwardDiff_degree_le previous_eval)
open MvPolynomial
namespace Ladder

set_option synthInstance.maxHeartbeats 87000
variable {σ : Type} [Finite σ] {R : Ideal (MvPolynomial σ BaseField)} {P : Ideal Jets5}
    {a₀ : MvPolynomial σ BaseField →ₐ[BaseField] Jets5}
    {r : ℕ} {v : Fin r → Jets5} {S U : Set Exponent}

open Koala7049.Lift
variable {u₀ : ℕ} {I : Finset (Fin 5)} {φ : σ → Fin 5}

def ordinary (W : Ideal Poly5) := W.comap Polynomial.C

lemma at_ordinary {γ} (h : W ≤ mark M F γ) : ordinary W ≤ pointKer4 (jetPoint M F γ) := by
  intro f hf
  have h1 := h (show Polynomial.C f ∈ W from hf)
  change Polynomial.C f ∈ locus parameter _ at h1
  rwa [mem_locus,Polynomial.eval_C] at h1

lemma ordinary.eq (W : Ideal Poly5) :
    ordinary W = (liftIdeal W).comap (rename Fin.castSucc).toRingHom := by
  ext f
  change Polynomial.C f ∈ W ↔ rename Fin.castSucc f ∈ W.map (pack BaseField)
  rw [←pack_C,mem_pack]

lemma algebraic_ordinary {i : Fin 4} (ht : IsAlgebraic BaseField (gen (liftIdeal W) i.castSucc)) :
    ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X i) f ∈ ordinary W := by
  obtain ⟨f,hf,he⟩ := ht
  refine ⟨f,hf,?_⟩
  rw [ordinary.eq]
  change rename Fin.castSucc (Polynomial.aeval (MvPolynomial.X i) f) ∈ liftIdeal W
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  let e := (Ideal.Quotient.mkₐ BaseField (liftIdeal W)).comp (rename Fin.castSucc)
  change e (Polynomial.aeval (MvPolynomial.X i) f) = 0
  suffices h : e (MvPolynomial.X i) = gen (liftIdeal W) i.castSucc by
    simpa only [←Polynomial.aeval_algHom_apply,h] using
      (show Polynomial.aeval (gen (liftIdeal W) i.castSucc) f = 0 from he)
  simp [e,gen]

lemma z_varies (hp : W.IsPrime) (h : ∀ γ ∈ Δ, W ≤ mark M F γ) (hc : 1 < Δ.card) :
    Transcendental BaseField (gen (liftIdeal W) 3) :=
  fun he => (not_le_of_gt hc) (Koala7000.StaticDiff.vertical_prime_count M F (hp.comap _)
    (algebraic_ordinary (i:=3) he) (fun γ hγ => at_ordinary (h γ hγ)))

lemma y_varies (hp : W.IsPrime) (h : ∀ γ ∈ Δ, W ≤ mark M F γ) (hc : 1 < Δ.card)
    (hd : Δ ⊆ Γ) : Transcendental BaseField (gen (liftIdeal W) 0) :=
  fun he => (not_le_of_gt hc) (Koala7000.StaticDiff.constY_prime_count M F (hp.comap _)
    (algebraic_ordinary (i:=0) he) hd (fun γ hγ => at_ordinary (h γ hγ)))

end Ladder
end Rect

end
end Koala7054

end RectVary7054

section RectSeen7054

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
local instance chargeRing110 : CommRing Poly5 := inferInstance

def Seen (f r s : Poly5) (W : Ideal Poly5) :=
  visible f r s W ∧ (triple f r s).IsMinimalPrime W

lemma Seen.bounded (hh : Seen f r s W) (hd : Scheme D f r s) : Bound W 2 :=
  Bound.mono (hh.1.minimum hh.2).le hd.total.1

lemma Seen.weight (hh : Seen f r s W) (hd : Scheme D f r s)
    {n : ℕ} (hn : (n : ℕ∞) ≤ localLength (triple f r s) W hh.2.isPrime) :
    (n:ℚ) * mass D.shape W {3,4} ≤ (volume D.c D.b : ℚ) := by
  have h := hd.charge {W} (fun _ => n) (by
    intro V hv
    obtain rfl := Finset.mem_singleton.mp hv
    exact ⟨hh.1,hh.2,hn⟩)
  simpa only [Finset.sum_singleton] using h

lemma Seen.cost (hh : Seen f r s W) (hd : Scheme D f r s) :
    mass D.shape W {3,4} ≤ (volume D.c D.b : ℚ) := by
  simpa only [Nat.cast_one,one_mul] using hh.weight hd (n:=1) (by simpa using one_le_localLength hh.2)

lemma graph_identity (hg : graph parameter ∈ W) :
    gen (liftIdeal W) 4 = gen (liftIdeal W) 3 ^ p7000 := by
  have hx := (mem_pack (I:=W)).mpr hg
  rw [graph,map_sub,pack_X,pack_C,parameter,map_pow,rename_X] at hx
  change (MvPolynomial.X 4 - (MvPolynomial.X 3)^p7000 : Jets5) ∈ liftIdeal W at hx
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,map_pow,sub_eq_zero] at hx
  exact hx

theorem gate_small (hp : W.IsPrime) (hw : Bound W 2) (hd : d5 W = 2)
    (hs : ∀ i ∈ ({3,4} : Finset (Fin 5)), D.c i = unitClass4 ∧ D.b i = 1)
    (hlt : mass D.shape W {3,4} < (p7000:ℚ))
    (hm : ∀ γ ∈ Δ, W ≤ mark M F γ) (hg : graph parameter ∈ W) : Δ.card ≤ 1 := by
  by_contra! hc
  have ht := z_varies hp hm hc
  have : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  exact (not_le_of_gt hlt) (gate_full (n:=p7000) (by decide) this hd (graph_identity hg) ht hw
    (by decide) hs)

end Ladder
end Rect

end
end Koala7054

end RectSeen7054
