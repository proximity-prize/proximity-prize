import ProximityPrize.SubmissionLower.ProofRectFreeAxis7054
import ProximityPrize.SubmissionLower.ProofRectEarlier7054

set_option autoImplicit false
set_option Elab.async false

section RectClosed7054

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

lemma closed_separate (hP : P.IsPrime) (hs : ∀ q, ¬ Axis P t q) (ht : t.val < 3)
    (ha : ∀ f, pderiv t (a₀ f) = 0) (hb : ∀ f, pderiv 3 (a₀ f) = 0)
    (hc : ∀ f, pderiv 4 (a₀ f) = 0)
    (he : ∀ f, a₀ f ∈ P ↔ f ∈ R) (hr : r ≤ p7000) :
    Separate R P a₀ (fun i : Fin r => MvPolynomial.X t ^ (i:ℕ)) := by
  induction r with
  | zero => exact fun _ _ i => Fin.elim0 i
  | succ r ih =>
    intro f hf
    have hd : pderiv t (∑ i : Fin (r+1), MvPolynomial.X t ^ (i:ℕ) * a₀ (f i)) ∈ P := by
      by_contra hz
      exact hs _ ⟨hf,flat_sum hb (by omega) f,flat_sum hc (by omega) f,hz⟩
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

end RectClosed7054

section RectBasis7054

set_option maxHeartbeats 620000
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

def transverse3 (W : Ideal Poly5) :=
  (∃ x y, Axes (liftIdeal W) x y) ∧
  (∃ t : Fin 5, t.val < 3 ∧ ∃ q, Axis (liftIdeal W) t q)

def coversSpatial (D : Bounds) :=
  ∀ i ∈ ({3,4} : Finset (Fin 5)), D.c i = J0Class4 ∧ D.b i = 0

lemma basis_pair (hp : W.IsPrime) (hw : Bound W 2) (hc : coversSpatial D)
    (hl : mass D.shape W {3,4} < (p7000:ℚ))
    {j : Fin 5} (hj : j.val < 3) (hne : j ≠ 0)
    (hi : AlgebraicIndependent BaseField ![gen (liftIdeal W) j, gen (liftIdeal W) 0]) :
    transverse3 W := by
  let φ : Fin 2 → Fin 5 := ![j,0]
  have hs (i) : (φ i).val < 3 := by fin_cases i <;> first | exact hj | exact (show (0:ℕ) < 3 by decide)
  have he (f : MvPolynomial (Fin 2) BaseField) :
      rename φ f ∈ liftIdeal W ↔ f ∈ (⊥ : Ideal (MvPolynomial (Fin 2) BaseField)) := by
    rw [Ideal.mem_bot]
    refine ⟨fun h => ?_,by intro h;rw [h,map_zero];exact Ideal.zero_mem _⟩
    rw [←Ideal.Quotient.eq_zero_iff_mem,eval_gen,
      show gen (liftIdeal W) ∘ φ = ![gen (liftIdeal W) j,gen (liftIdeal W) 0] by
        funext i;fin_cases i <;> rfl] at h
    exact algebraicIndependent_iff.mp hi _ h
  let I : Finset (Fin 5) := {3,4}
  have hph : Function.Injective φ := by
    intro i l
    fin_cases i <;> fin_cases l <;> simp [φ,hne,Ne.symm hne]
  have hfit : FitsProjection D.shape I φ := FitsProjection.spatial (by decide) hph hs hc
  have hr : Nat.card (Fin 2) = I.card := by rw [Nat.card_fin];decide
  have hP : (liftIdeal W).IsPrime := by have := hp;exact Ideal.map_isPrime_of_equiv _
  refine ⟨axes_of_base (I:=I) hP hw hfit hr (fun f => (he f).mp) hs hl,?_⟩
  have hm : ∃ t : Fin 5, t.val < 3 ∧ ∀ i, φ i ≠ t := by
    by_cases eq : j = 1
    · exact ⟨2,by decide,fun i => by fin_cases i <;> simp [φ,eq]⟩
    · exact ⟨1,by decide,fun i => by fin_cases i <;> simp [φ,eq]⟩
  obtain ⟨t,ht,hf⟩ := hm
  refine ⟨t,ht,?_⟩
  by_contra! hn
  have hz := free_deriv (t:=3) (φ:=φ) (fun i h => by have := hs i;rw [h] at this;revert this;decide)
  have hv := free_deriv (t:=4) (φ:=φ) (fun i h => by have := hs i;rw [h] at this;revert this;decide)
  exact not_le_of_gt hl ((closed_separate hP hn ht (free_deriv hf) hz hv he
    (le_refl p7000)).price_bot hfit hw hr)

end Ladder
end Rect

end
end Koala7054

end RectBasis7054

section RectSpatial7054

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

open MvPolynomial Koala7049.Lift
namespace Ladder

def front3 : Fin 3 → Fin 5 := ![0,1,2]
abbrev flatIdeal (W : Ideal Poly5) := (liftIdeal W).comap (rename front3).toRingHom
abbrev liftFlat (W : Ideal Poly5) :=
  Ideal.quotientMapₐ (liftIdeal W) (rename front3) le_rfl

lemma lift_gen (W : Ideal Poly5) (j : Fin 3) :
    liftFlat W (gen (flatIdeal W) j) = gen (liftIdeal W) (front3 j) := by
  change Ideal.Quotient.mk (liftIdeal W) (rename front3 (MvPolynomial.X j)) = _
  rw [rename_X]
  rfl

lemma flat_prime (hp : W.IsPrime) : (flatIdeal W).IsPrime := by
  have : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  exact this.comap _

lemma y_flat (h : Transcendental BaseField (gen (liftIdeal W) 0)) :
    Transcendental BaseField (gen (flatIdeal W) 0) := by
  intro he
  have hv := he.algHom (liftFlat W)
  rw [lift_gen] at hv
  exact h hv

theorem spatial_alternative (hp : W.IsPrime) (hw : Bound W 2)
    (hc : coversSpatial D) (hl : mass D.shape W {3,4} < (p7000:ℚ))
    (hy : Transcendental BaseField (gen (liftIdeal W) 0)) :
    transverse3 W ∨ (affineHilbertPolynomial (flatIdeal W)).natDegree = 1 := by
  have ht := y_flat hy
  have H := flat_prime hp
  have h0 : (affineHilbertPolynomial (flatIdeal W)).natDegree ≠ 0 := by
    intro hh
    have := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hh
    exact ht ((Algebra.IsAlgebraic.of_finite _ _).isAlgebraic _)
  by_cases he : 1 < (affineHilbertPolynomial (flatIdeal W)).natDegree
  · left
    obtain ⟨j,hj,hi⟩ := pair_gen H he ht
    have hin : Function.Injective (liftFlat W) := Ideal.quotientMap_injective
    have ha := hi.map' hin
    have hh : AlgebraicIndependent BaseField ![gen (liftIdeal W) (front3 j),gen (liftIdeal W) 0] := by
      have e : (liftFlat W) ∘ ![gen (flatIdeal W) j,gen (flatIdeal W) 0] =
        ![gen (liftIdeal W) (front3 j),gen (liftIdeal W) 0] := by
          funext i
          fin_cases i <;> exact lift_gen _ _
      rw [←e]
      exact ha
    refine basis_pair hp hw hc hl ?_ ?_ hh
    · fin_cases j <;> decide
    · intro hj'
      exact hj ((show Function.Injective front3 by decide) hj')
  · exact Or.inr (by omega)

end Ladder
end Rect

end
end Koala7054

end RectSpatial7054

section RectLiftPower7054

set_option maxHeartbeats 750000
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

lemma lifts {S T : Type} [CommRing S] [CommRing T] [IsDomain S] [IsDomain T]
    [Algebra k S] [Algebra k T] (f : S →ₐ[k] T) (hf : Function.Injective f)
    (hs : Algebra.trdeg k S = 1) (ht : Algebra.trdeg k T = 2)
    (x : Fin 5 → T) (hgen : Algebra.adjoin k (Set.range x) = ⊤)
    (hy : ∀ i : Fin 3, x (front3 i) ∈ Set.range f) :
    ∃ j : Fin 5, (j = 3 ∨ j = 4) ∧ ∀ (m : ℕ) (a : Fin m → S),
      ∑ i : Fin m, x j ^ (i:ℕ) * f (a i) = 0 → ∀ i, a i = 0 := by
  let _ : Algebra S T := f.toRingHom.toAlgebra
  have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  have : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective S T).mpr hf
  have hnot : ¬ Algebra.IsAlgebraic S T := by
    intro hi
    have he := trdeg_add_eq k S (A:=T)
    rw [trdeg_eq_zero (R:=S),hs,ht,add_zero] at he
    norm_num at he
  have hne : ∃ j, (j = 3 ∨ j = 4) ∧ Transcendental S (x j) := by
    by_contra! h
    apply hnot
    have ha (i : Fin 3) : IsAlgebraic S (x (front3 i)) := by
      obtain ⟨a,he⟩ := hy i
      rw [←he]
      exact isAlgebraic_algebraMap a
    have hx (i) : IsAlgebraic S (x i) := by
      fin_cases i
      · exact ha 0
      · exact ha 1
      · exact ha 2
      · exact Classical.byContradiction (h 3 (.inl rfl))
      · exact Classical.byContradiction (h 4 (.inr rfl))
    refine ⟨fun y => ?_⟩
    have hm : y ∈ Algebra.adjoin k (Set.range x) := by rw [hgen];trivial
    induction hm using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha;exact hx i
    | algebraMap c => rw [IsScalarTower.algebraMap_apply k S T];exact isAlgebraic_algebraMap _
    | add a b _ _ h₁ h₂ => exact h₁.add h₂
    | mul a b _ _ h₁ h₂ => exact h₁.mul h₂
  obtain ⟨j,hj,htr⟩ := hne
  refine ⟨j,hj,fun m a ha i => ?_⟩
  let p := ∑ t : Fin m, Polynomial.monomial (t:ℕ) (a t)
  have hp : Polynomial.aeval (x j) p = 0 := by
    simp only [p,map_sum,Polynomial.aeval_monomial]
    simp only [mul_comm (algebraMap S T _)]
    exact ha
  have h0 : p = 0 := Classical.byContradiction fun hn => htr ⟨p,hn,hp⟩
  have hc := congrArg (fun q : Polynomial S => q.coeff i.val) h0
  simp only [p,Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hc
  rw [sum_eq_single i] at hc
  · simpa using hc
  · intro l _ hl
    simp [Polynomial.coeff_monomial,show (l:ℕ) ≠ (i:ℕ) from fun he => hl (Fin.ext he)]
  · simp

end Ladder
end Rect

end
end Koala7054

end RectLiftPower7054

section RectFreeSlot7054

set_option maxHeartbeats 586000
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

theorem free_slot (hp : W.IsPrime) (hd : d5 W = 2)
    (hs : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1) :
    ∃ j : Fin 5, (j = 3 ∨ j = 4) ∧ ∀ m, Separate (flatIdeal W) (liftIdeal W) (rename front3)
        (fun i : Fin m => MvPolynomial.X j ^ (i:ℕ)) := by
  have ht : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  have hr := flat_prime hp
  have h1 := trdeg hr
  have h2 := trdeg ht
  change (affineHilbertPolynomial (liftIdeal W)).natDegree = 2 at hd
  rw [hs,Nat.cast_one] at h1
  rw [hd,Nat.cast_ofNat] at h2
  obtain ⟨j,hj,h⟩ := lifts (liftFlat W) Ideal.quotientMap_injective h1 h2 (gen (liftIdeal W))
    (generate _) (fun i => ⟨_,lift_gen W i⟩)
  refine ⟨j,hj,fun m f hf i => ?_⟩
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  rw [map_sum] at he
  simp only [map_mul,map_pow] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h m (fun k => Ideal.Quotient.mk (flatIdeal W) (f k)) he i)

lemma line_lead {R : Ideal Tri} (hd : (affineHilbertPolynomial R).natDegree = 1) (b : ℕ) :
    ∃ N, ∀ n : ℕ, N ≤ n →
      (shiftD^[2] (fun n => (((2*n*b+1) * affineHilbertFunction R (2*n) : ℕ) : ℚ))) n =
        2 * b * affineDegree R * 2^2 := by
  obtain ⟨N,hN⟩ := exists_eval_affineHilbertPolynomial R
  have hv (n) (hn : N ≤ n) :
      (affineHilbertFunction R (2*n) : ℚ) =
       (affineDegree R) * (2*n) + (affineHilbertPolynomial R).coeff 0 := by
    have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one hd.le
    rw [← hN _ (by omega : N ≤ 2*n),affineDegree,Polynomial.leadingCoeff,hd]
    conv_lhs => rw [h1]
    simp
  refine ⟨N,fun n hn => ?_⟩
  rw [Function.iterate_succ_apply',Function.iterate_one]
  simp only [shiftD,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [hv _ (by omega : N ≤ n+1+1),hv _ (by omega : N ≤ n+1),hv n hn]
  push_cast
  ring

end Ladder
end Rect

end
end Koala7054

end RectFreeSlot7054

section RectSpanUp7054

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

def segment (j : Fin 5) : Set Exponent := {0,Finsupp.single j 1}

lemma pow_fit (j : Fin 5) {i k : ℕ} (hi : i ≤ k) :
    MvPolynomial.X j ^ i ∈ restrictSupport BaseField (k • segment j) := by
  have hu : MvPolynomial.X j ∈ restrictSupport BaseField (segment j) := by
    rw [mem_restrictSupport_iff,support_X,Finset.coe_singleton]
    exact Set.singleton_subset_iff.mpr (.inr rfl)
  apply restrictSupport_mono _ (Set.nsmul_subset_nsmul_right (show 0 ∈ segment j from .inl rfl) hi)
  induction i with
  | zero => simp;exact ⟨1,map_one _⟩
  | succ i ih =>
    rw [pow_succ,succ_nsmul]
    exact spread_product (ih (by omega)) hu

lemma span_up {j : Fin 5} {m n : ℕ}
    (h : Separate (flatIdeal W) (liftIdeal W) (rename front3)
        (fun i : Fin (m+1) => MvPolynomial.X j ^ (i:ℕ))) :
    (m+1) * affineHilbertFunction (flatIdeal W) n ≤
      rankQ (m • segment j + n • slab J0Class4 0) (geo W) := by
  have fm : Finite ↥(m • segment j) := by
    clear h
    induction m with
    | zero => rw [zero_smul];infer_instance
    | succ m ih =>
      have hf : (segment j).Finite := by unfold segment;exact (Set.finite_singleton _).insert _
      rw [succ_nsmul]
      exact ((Set.toFinite _).add hf).to_subtype
  have fn : Finite ↥(n • slab J0Class4 0) := by
    rw [slab,zero_smul,add_zero,support4Cap5_nsmul chamber4_J0]
    infer_instance
  have : Finite ↥(m • segment j + n • slab J0Class4 0) :=
    ((Set.toFinite _).add (Set.toFinite _)).to_subtype
  rw [rank_spread]
  apply h.lower (fun i => pow_fit j (Nat.le_of_lt_succ i.isLt))
  intro f hf
  rw [mem_restrictSupport_iff,support_rename_of_injective (show Function.Injective front3 by decide)]
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  have h0 : 0 ∈ slab J0Class4 0 := ⟨_,zero_mem_support4Cap5 _,_,zero_mem_nsmul_lastSlotSet _,add_zero _⟩
  refine Set.nsmul_subset_nsmul_right h0 ((le_totalDegree hx).trans hf) ?_
  change (∑ i ∈ x.support, Finsupp.single (front3 i) (x i)) ∈ (∑ i ∈ x.support, x i) • slab J0Class4 0
  rw [←Finset.sum_nsmul_assoc]
  apply Set.finsetSum_mem_finsetSum
  intro i _
  simpa [←Finsupp.single_smul] using Set.nsmul_mem_nsmul (n:=x i) (spatial_unit (front3 i) (by fin_cases i <;> decide))

end Ladder
end Rect

end
end Koala7054

end RectSpanUp7054

section RectSurfaceMass7054

set_option maxHeartbeats 605000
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

def extraBox (j : Fin 5) (b : ℕ) : Set Exponent := 2 • (b • segment j + slab J0Class4 0)

attribute [local instance] Shape.finite

lemma scaled (j : Fin 5) (b n : ℕ) :
    n • extraBox j b = (2*n*b) • segment j + (2*n) • slab J0Class4 0 := by
  rw [extraBox,←mul_nsmul,nsmul_add,←mul_nsmul,mul_comm b]

lemma surface_degree {j : Fin 5} {b : ℕ} {B : Shape}
    (hw : Bound W 2)
    (hc : ∀ i ∈ ({3,4} : Finset (Fin 5)), B.B i = extraBox j b)
    (hs : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1)
    (h : ∀ m, Separate (flatIdeal W) (liftIdeal W) (rename front3)
        (fun i : Fin m => MvPolynomial.X j ^ (i:ℕ))) :
    2 * b * affineDegree (flatIdeal W) ≤ mass B W {3,4} := by
  let I : Finset (Fin 5) := {3,4}
  have hi : I.card = 2 := by decide
  have hf : Finite (extraBox j b) := by rw [←hc 3 (by decide)];exact B.finite _
  obtain ⟨N,hN⟩ := top (I:=I) B.zero hw (by decide) hc
  let t : Grade := Finsupp.equivFunOnFinite.symm fun _ => N
  have hstep := hN t (fun i => le_rfl)
  rw [hi] at hstep
  obtain ⟨L,hL⟩ := line_lead hs b
  suffices h1 : 2 * (b:ℚ) * affineDegree (flatIdeal W) * 2^2 ≤ mass B W I * 2^2 from
    le_of_mul_le_mul_right h1 (by norm_num)
  refine limit 2 hL (fun n _ => hstep n) ?_
  intro n hn
  clear hn
  rw [sequence]
  apply Nat.cast_le.mpr
  have hfin : Finite ↥(n • extraBox j b) := by
    induction n with
    | zero => rw [zero_smul];infer_instance
    | succ n ih => rw [succ_nsmul];exact ((Set.toFinite _).add (Set.toFinite _)).to_subtype
  have hfin' : Finite ↥(diagonalExponents B.B t + n • extraBox j b) :=
    ((Set.toFinite _).add (Set.toFinite _)).to_subtype
  refine le_trans (span_up (j:=j) (m:=2*n*b) (n:=2*n) (h _)) ?_
  rw [←scaled]
  apply rank_mono
  intro m hm
  exact ⟨0,⟨fun _ _ => 0,fun i _ => B.zero i,by simp⟩,m,hm,zero_add _⟩

end Ladder
end Rect

end
end Koala7054

end RectSurfaceMass7054

section RectColumns7054

set_option maxHeartbeats 653000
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

lemma seg3 : segment 3 = Support4Cap5 UClass4 := by
  ext m
  constructor
  · rintro (rfl|h)
    · exact zero_mem_support4Cap5 _
    · change m = Finsupp.single 3 1 at h
      rw [h]
      simp [Support4Cap5,UClass4]
  · intro h
    change m 3 ≤ 1 ∧ m 2 ≤ 0 ∧ m 1 + m 2 ≤ 0 ∧ m 1 + 2*m 2 ≤ 0 ∧
      m 0 + m 1 + m 2 ≤ 0 ∧ m 4 = 0 at h
    by_cases hx : m 3 = 0
    · left
      ext i
      fin_cases i <;> simp <;> omega
    · right
      change m = Finsupp.single 3 1
      ext i
      fin_cases i <;> simp <;> omega

lemma seg4 : segment 4 = lastSlotSet := by
  ext m
  constructor <;> rintro (h|h) <;> first | exact Or.inl h | exact Or.inr h

lemma columnZ (b : ℕ) :
    extraBox 3 b = slab (scaleClass4 2 (ray3,b)) 0 := by
  rw [extraBox,seg3,slab,zero_smul,add_zero,support4Cap5_nsmul chamber4_U,
    support4Cap5_add (chamber4_scale chamber4_U b) chamber4_J0,
    support4Cap5_nsmul (chamber4_add (chamber4_scale chamber4_U b) chamber4_J0),slab,zero_smul,add_zero]
  simp [UClass4,addClass4,addCap4,scaleClass4,scaleCap4,ray3,J0Class4]

lemma columnV (b : ℕ) :
    extraBox 4 b = slab (scaleClass4 2 J0Class4) (2*b) := by
  rw [extraBox,seg4,slab,zero_smul,add_zero,add_comm,← doubled chamber4_J0]
  rfl

lemma surface_fork (hp : W.IsPrime) (hw : Bound W 2) (hd : d5 W = 2)
    (hs : (affineHilbertPolynomial (flatIdeal W)).natDegree = 1)
    (b : ℕ) (D₁ D₂ : Bounds)
    (hZ : ∀ i ∈ ({3,4} : Finset (Fin 5)), D₁.c i = (ray3,b) ∧ D₁.b i = 0)
    (hV : ∀ i ∈ ({3,4} : Finset (Fin 5)), D₂.c i = J0Class4 ∧ D₂.b i = b) :
    2 * b * affineDegree (flatIdeal W) ≤ mass D₁.shape W {3,4} ∨
    2 * b * affineDegree (flatIdeal W) ≤ mass D₂.shape W {3,4} := by
  obtain ⟨j,hj,h⟩ := free_slot hp hd hs
  rcases hj with rfl|rfl
  · left
    refine surface_degree hw ?_ hs h
    intro i hi
    rw [columnZ]
    change slab (scaleClass4 2 (D₁.c i)) (2 * D₁.b i) = _
    rw [(hZ i hi).1,(hZ i hi).2,mul_zero]
  · right
    refine surface_degree hw ?_ hs h
    intro i hi
    rw [columnV]
    change slab (scaleClass4 2 (D₂.c i)) (2 * D₂.b i) = _
    rw [(hV i hi).1,(hV i hi).2]

end Ladder
end Rect

end
end Koala7054

end RectColumns7054

section RectUnitSlope7054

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

lemma bounded_support {A : Set Exponent} [Finite A] (J : Ideal GeoJets5)
    (ha : ∀ m ∈ U, m.degree ≤ 2) :
    ∃ L : ℕ, ∀ n : ℕ, rankQ (A + n • U) J ≤ affineHilbertFunction J (2*(n+L)) := by
  let s := (Set.toFinite A).toFinset
  let L := s.sup Finsupp.degree
  have hu (n : ℕ) : ∀ m ∈ n • U, m.degree ≤ 2*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul]
      rintro _ ⟨a,ha',b,hb,rfl⟩
      rw [map_add]
      have := ha b hb
      have := ih a ha'
      omega
  refine ⟨L,fun n => ?_⟩
  have h : (A + n • U) ⊆ {m : Exponent | m.degree ≤ 2*(n+L)} := by
    rintro _ ⟨a,ha',b,hb,rfl⟩
    have hd : a.degree ≤ L := Finset.le_sup (f:=Finsupp.degree) (by simpa [s] using ha')
    change (a+b).degree ≤ _
    rw [map_add]
    have := hu n b hb
    omega
  exact Submodule.finrank_mono (Submodule.map_mono (restrictSupport_mono _ h))

lemma small_unit {B : Family} [∀ i, Finite (B i)] {J : Ideal GeoJets5}
    (h0 : ∀ i, 0 ∈ B i) (hd : DimLE J 1) (hz : (affineHilbertPolynomial J).natDegree = 1)
    {i : Fin 5} (ha : ∀ m ∈ B i, m.degree ≤ 2) :
    mixedDegree B J {i} ≤ affineDegree J := by
  obtain ⟨N,hN⟩ := top (I:={i}) h0 (by simpa using hd) (singleton_nonempty _) (U:=B i)
    (fun j hj => by rw [mem_singleton.mp hj])
  let t : Grade := Finsupp.equivFunOnFinite.symm fun _ => N
  have ht := hN t (fun j => le_rfl)
  rw [card_singleton] at ht
  obtain ⟨L,hL⟩ := bounded_support (A:=diagonalExponents B t) J ha
  obtain ⟨M,hM⟩ := exists_eval_affineHilbertPolynomial J
  let H (n : ℕ) : ℚ := affineHilbertFunction J (2*(n+L))
  have he (n : ℕ) (hn : M ≤ n) :
      H n = 1 * (affineHilbertPolynomial J).eval (2 * (n + (L:ℚ))) := by
    simpa [H] using (hM (2*(n+L)) (by omega)).symm
  have h := limit 1 (fun n _ => ht n) (double 1 hz he)
    (fun n _ => (Nat.cast_le.mpr (hL n)))
  have k := le_of_mul_le_mul_right h (by positivity)
  simpa only [affineDegree,hz,one_mul] using k

end Ladder
end Rect

end
end Koala7054

end RectUnitSlope7054

section RectLaid7054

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

open Koala7000.FloorBeforeFrob (proj43 emb34 emb34_injective proj43_emb34)
open Koala7000.StaticDiff (staticJetPoint staticJetPoint_injOn static_curve_count_of_mem
  affineHilbertPolynomial_ext5_direct_eq Cstat)
variable {S : Ideal Poly4} {R : Ideal Tri}

lemma cost_curve (hs : DimLE4 S 1) (hd : (affineHilbertPolynomial S).natDegree = 1) :
    curveDeg4 S J0Class4 ≤ affineDegree S := by
  let cs : Fin 4 → Class4 := ![J0Class4,unitClass4,unitClass4,unitClass4]
  change mixedDegree (family4 cs) (ext5 S) (({0} : Finset (Fin 4)).image Fin.castSucc) ≤ _
  rw [show ({0} : Finset (Fin 4)).image Fin.castSucc = {0} by decide]
  have he := affineHilbertPolynomial_ext5_direct_eq S
  have ha : affineDegree (ext5 S) = affineDegree S := by unfold affineDegree;rw [he]
  rw [←ha]
  apply small_unit (zero_mem_family4 _) hs (by rw [he,hd])
  intro m hm
  change m ∈ family4 cs (Fin.castSucc (0:Fin 4)) at hm
  rw [family4_castSucc] at hm
  change m 3 ≤ 0 ∧ m 2 ≤ 2 ∧ m 1 + m 2 ≤ 2 ∧ m 1 + 2*m 2 ≤ 4 ∧
      m 0 + m 1 + m 2 ≤ 2 ∧ m 4 = 0 at hm
  rw [Finsupp.degree_eq_sum]
  simp only [Fin.sum_univ_five]
  omega

abbrev laid (R : Ideal Tri) : Ideal Poly4 := R.comap proj43.toRingHom

lemma laid_prime (hr : R.IsPrime) : (laid R).IsPrime := hr.comap _

lemma laid_hilbert (R : Ideal Tri) : affineHilbertPolynomial (laid R) = affineHilbertPolynomial R := by
  let g := Ideal.quotientMapₐ R proj43 le_rfl
  have hg : Function.Injective g := Ideal.quotientMap_injective
  have he : (laid R).comap emb34.toRingHom = R := by
    ext x
    change proj43 (emb34 x) ∈ R ↔ x ∈ R
    rw [proj43_emb34]
  let a := Ideal.quotientMapₐ (laid R) emb34 he.ge
  have ha : Function.Injective a := Ideal.quotientMap_injective' (H:=he.ge) he.le
  have h1 (i : Fin 4) : g (Ideal.Quotient.mk (laid R) (MvPolynomial.X i)) ∈ quotientDegreeLE R 1 := by
    change Ideal.Quotient.mk R (proj43 (MvPolynomial.X i)) ∈ _
    fin_cases i <;> simp [proj43] <;> exact mk_X_mem_quotientDegreeLE R _
  have h2 (i : Fin 3) : a (Ideal.Quotient.mk R (MvPolynomial.X i)) ∈ quotientDegreeLE (laid R) 1 := by
    change Ideal.Quotient.mk (laid R) (emb34 (MvPolynomial.X i)) ∈ _
    fin_cases i <;> simp [emb34] <;> exact mk_X_mem_quotientDegreeLE _ _
  obtain ⟨N,hN⟩ := exists_eval_affineHilbertPolynomial (laid R)
  apply eq_affineHilbertPolynomial_of_eval_eq (N₀:=N)
  intro n hn
  rw [hN n hn]
  apply congrArg (Nat.cast : ℕ → ℚ)
  exact le_antisymm (by have hz := affineHilbertFunction_le_of_injective g hg h1 n
                        rw [one_mul] at hz
                        exact hz)
    (by simpa only [one_mul] using affineHilbertFunction_le_of_injective a ha h2 n)

end Ladder
end Rect

end
end Koala7054

end RectLaid7054
