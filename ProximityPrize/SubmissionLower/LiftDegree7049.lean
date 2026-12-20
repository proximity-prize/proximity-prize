import ProximityPrize.SubmissionLower.FiveTotal7044
import ProximityPrize.SubmissionLower.Jet4_Bezout5D

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 620000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftDegree7049 : CommRing Poly5 := inferInstance

open Koala6978.Jet4.AlgGeo

lemma degree_projection {n l : ℕ}
    {I : Ideal (MvPolynomial (Fin n) BaseField)}
    {J : Ideal (MvPolynomial (Fin l) BaseField)}
    (f : Fin n → Fin l) (he : J.comap (rename f).toRingHom = I)
    {d : ℕ} (hi : (affineHilbertPolynomial I).natDegree = d)
    (hj : (affineHilbertPolynomial J).natDegree = d) :
    affineDegree I ≤ affineDegree J := by
  let g := Ideal.quotientMapₐ J (rename f) he.ge
  have hg : Function.Injective g := Ideal.quotientMap_injective' (H := he.ge) he.le
  have hgen (i : Fin n) : g (Ideal.Quotient.mk I (MvPolynomial.X i)) ∈ quotientDegreeLE J 1 := by
    change Ideal.quotientMap J (rename f).toRingHom he.ge (Ideal.Quotient.mk I (MvPolynomial.X i)) ∈ _
    rw [Ideal.quotientMap_mk]
    change Ideal.Quotient.mk J (rename f (MvPolynomial.X i)) ∈ _
    rw [rename_X]
    exact mk_X_mem_quotientDegreeLE J _
  have hc : (affineHilbertPolynomial I).coeff d ≤ (affineHilbertPolynomial J).coeff d := by
    refine Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hi.le hj.le ?_
    filter_upwards [eventually_eval_affineHilbertPolynomial I,
      eventually_eval_affineHilbertPolynomial J] with k hI hJ
    rw [hI,hJ]
    have h : affineHilbertFunction I k ≤ affineHilbertFunction J k := by
      simpa only [one_mul] using affineHilbertFunction_le_of_injective g hg hgen k
    exact_mod_cast h
  unfold affineDegree Polynomial.leadingCoeff
  rw [hi,hj]
  gcongr

lemma degree_cut {n : ℕ} {I J : Ideal (MvPolynomial (Fin n) BaseField)}
    (hi : I.IsPrime) {Q : MvPolynomial (Fin n) BaseField} (hn : Q ∉ I)
    (hm : (I ⊔ Ideal.span {Q}).IsMinimalPrime J) :
    affineDegree J ≤ affineDegree I * Q.totalDegree := by
  let cutI := I ⊔ Ideal.span {Q}
  let h := bezout_proper_cut hi hn
  letI := hm.isPrime
  have hw : 1 ≤ cycleWeight cutI J := by
    have he : cycleLength cutI J = (cycleWeight cutI J : ℕ∞) := by
      unfold cycleWeight
      rw [dite_eq_left hm.isPrime]
      exact (ENat.natCast_toNat (h.1 J hm)).symm
    have := cycleLength_pos hm.le
    rw [he] at this
    exact_mod_cast this
  refine le_trans ?_ h.2
  have hn' (K : Ideal (MvPolynomial (Fin n) BaseField)) (hk : K ∈ cutI.minimalPrimesFinset) :
      0 ≤ (cycleWeight cutI K : ℚ) * affineDegree K :=
    mul_nonneg (by positivity) (affineDegree_pos
      (Ideal.mem_minimalPrimesFinset.mp hk).isPrime.ne_top).le
  exact (le_mul_of_one_le_left (affineDegree_pos hm.isPrime.ne_top).le
    (show (1 : ℚ) ≤ cycleWeight cutI J by exact_mod_cast hw)).trans
      (Finset.single_le_sum hn' (Ideal.mem_minimalPrimesFinset.mpr hm))

abbrev Tri := MvPolynomial (Fin 3) BaseField
def arrow : Fin 3 → Fin 5 := ![0,3,4]
def forget (n : ℕ) : Tri →ₐ[BaseField] Poly4 := aeval ![MvPolynomial.X 0, MvPolynomial.X 3, (MvPolynomial.X 3)^n]
def foldYZ : Poly4 →ₐ[BaseField] Tri := aeval ![MvPolynomial.X 0,0,0,MvPolynomial.X 1]
def gate (n : ℕ) : Tri := MvPolynomial.X 2 - MvPolynomial.X 1 ^ n

variable {n : ℕ}

lemma gate_mem (f : Tri) : f - foldYZ ((forget n) f) ∈ Ideal.span {(gate n)} := by
  let I := Ideal.span {(gate n)}
  let π := Ideal.Quotient.mkₐ BaseField I
  have he : π = π.comp (foldYZ.comp (forget n)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [foldYZ,forget]
    · simp [foldYZ,forget]
    · change π (MvPolynomial.X 2) = π (foldYZ (forget n (MvPolynomial.X 2)))
      rw [forget,aeval_X]
      change π (MvPolynomial.X 2) = π (foldYZ ((MvPolynomial.X 3)^n))
      rw [map_pow,foldYZ,aeval_X]
      change Ideal.Quotient.mk I (MvPolynomial.X 2) = Ideal.Quotient.mk I ((MvPolynomial.X 1)^n)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self (gate n))
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he f)

lemma gate_large (hn : 1 < n) : n ≤ (gate n).totalDegree := by
  have h : (MvPolynomial.X 1 : Tri) ^ n = MvPolynomial.X 2 - (gate n) := by simp [gate]
  have h1 := totalDegree_sub (MvPolynomial.X 2 : Tri) (gate n)
  rw [←h,totalDegree_X_pow,totalDegree_X] at h1
  exact (le_max_iff.mp h1).resolve_left (by omega)

lemma forget_zero {f : Tri} (i : Fin 4) (h : i = 1 ∨ i = 2) :
    ((forget n) f).degreeOf i = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [forget]
  | add a b ha hb =>
    rw [map_add]
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_add_le _ _ _).trans (by rw [ha,hb];simp)
  | mul_X a j ha =>
    rw [map_mul]
    have he : ((forget n) (MvPolynomial.X j)).degreeOf i = 0 := by
      rcases h with rfl|rfl <;> fin_cases j <;>
        simp [forget,degreeOf_X_of_ne]
      all_goals apply Nat.eq_zero_of_le_zero; apply le_trans (degreeOf_pow_le _ _ _);simp [degreeOf_X_of_ne]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ha,he]))


def FreeYZ (S : Ideal Poly4) : Prop :=
  ∀ f : Poly4, f ≠ 0 → f.degreeOf 1 = 0 → f.degreeOf 2 = 0 → f ∉ S

abbrev powZ (n : ℕ) := (MvPolynomial.X 3 : Poly4)^n

lemma arrow_eval (f : Tri) :
    Polynomial.eval (powZ n) ((pack BaseField).symm (rename arrow f)) = (forget n) f := by
  let E : Poly5 →ₐ[BaseField] Poly4 :=
    Polynomial.eval₂AlgHom (AlgHom.id BaseField Poly4) (powZ n) (fun _ => Commute.all _ _)
  have h : E.comp ((pack BaseField).symm.toAlgHom.comp (rename arrow)) = (forget n) := by
    apply MvPolynomial.algHom_ext
    intro i
    have h0 (j : Fin 4) : (pack BaseField).symm (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
      apply (pack BaseField).injective
      rw [AlgEquiv.apply_symm_apply,pack_C,rename_X]
    have h4 : (pack BaseField).symm (MvPolynomial.X 4) = Polynomial.X := by
      apply (pack BaseField).injective
      rw [AlgEquiv.apply_symm_apply,pack_X]
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,rename_X,forget,aeval_X]
    fin_cases i
    · change E ((pack BaseField).symm (MvPolynomial.X (0:Fin 4).castSucc)) = _
      rw [h0]; exact Polynomial.eval_C
    · change E ((pack BaseField).symm (MvPolynomial.X (3:Fin 4).castSucc)) = _
      rw [h0]; exact Polynomial.eval_C
    · change E ((pack BaseField).symm (MvPolynomial.X 4)) = _
      rw [h4]
      change Polynomial.eval (powZ n) Polynomial.X = (powZ n)
      rw [Polynomial.eval_X]
  exact DFunLike.congr_fun h f

lemma gate_contraction {S : Ideal Poly4} (hfree : FreeYZ S) :
    ((locus (powZ n) S).map (pack BaseField)).comap (rename arrow).toRingHom = Ideal.span {(gate n)} := by
  have he (f : Tri) : rename arrow f ∈ (locus (powZ n) S).map (pack BaseField) ↔ (forget n) f ∈ S := by
    conv_lhs => rw [←(pack BaseField).apply_symm_apply (rename arrow f)]
    rw [mem_pack,mem_locus,arrow_eval]
  apply le_antisymm
  · intro f hf
    have hzero : (forget n) f = 0 := by
      by_contra hn
      exact hfree _ hn (forget_zero 1 (.inl rfl)) (forget_zero 2 (.inr rfl)) ((he f).mp hf)
    simpa only [hzero,map_zero,sub_zero] using gate_mem (n:=n) f
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply (he (gate n)).mpr
    have hg : (forget n) (gate n) = 0 := by simp [forget,gate]
    rw [hg];exact S.zero_mem

lemma graph_floor (hp : 1 < n) {S : Ideal Poly4} (hs : S.IsPrime) (hd : d4 S = 2) (hfree : FreeYZ S) :
    (n : ℚ) ≤ affineDegree ((locus (powZ n) S).map (pack BaseField)) := by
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
  have hj : d5 (locus (powZ n) S) = 2 := (locus_dim _ _).trans hd
  refine le_trans ?_ (degree_projection arrow (gate_contraction hfree) (by omega) hj)
  rw [affineDegree_span_singleton hn]
  exact_mod_cast gate_large hp

end
end Koala7049.Lift
