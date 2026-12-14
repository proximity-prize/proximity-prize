import ProximityPrize.SubmissionLower.Fast012
import ArkLib.Data.Polynomial.ResultantDegree
import ArkLib.Data.Polynomial.ResultantSpecialization
set_option Elab.async false
set_option maxHeartbeats 800000
noncomputable section
namespace Lower6960.ThirdPole
open Polynomial
open scoped Polynomial BigOperators Classical
abbrev Seeds (F : Type*) [CommRing F] := MvPolynomial (Fin 2) F
private def view {F : Type*} [CommRing F] (i : Fin 2) :=
  (MvPolynomial.optionEquivLeft F {j : Fin 2 // j≠i}).toRingHom.comp
    (MvPolynomial.rename (R:=F) (Equiv.optionSubtypeNe i).symm).toRingHom
theorem resultant_axis {F : Type*} [Field F] (f g : (Polynomial (Seeds F))) (m n a b : ℕ)
    (i : Fin 2) (hf : ∀ j, (f.coeff j).degreeOf i≤a) (hg : ∀ j, (g.coeff j).degreeOf i≤b) :
    (f.resultant g m n).degreeOf i≤n*a+m*b := by
  have deg (Q : Seeds F) : ((view i) Q).natDegree=Q.degreeOf i :=
    (MvPolynomial.degreeOf_eq_natDegree i Q).symm
  rw [← deg, ← Polynomial.resultant_map_map]
  apply Polynomial.natDegree_resultant_le_of_coeff_natDegree_le
  · intro j; rw [coeff_map,deg]; exact hf j
  · intro j; rw [coeff_map,deg]; exact hg j
theorem count_common {F : Type*} [Field F] (p : ℕ) (hp : 0<p)
    (f g : (Polynomial (Seeds F))) (a b c d : ℕ)
    (fb : ∀ j, (f.coeff j).degreeOf 0≤a ∧ (f.coeff j).degreeOf 1≤b)
    (gb : ∀ j, (g.coeff j).degreeOf 0≤c ∧ (g.coeff j).degreeOf 1≤d)
    (pos : f.natDegree≠0 ∨ g.natDegree≠0) (proper : f.resultant g ≠ 0)
    (small : g.natDegree*a+f.natDegree*c<p) (T : Finset F)
    (roots : ∀ z∈T, ∃ u : F, (f.map (MvPolynomial.eval ![z,z^p])).eval u=0 ∧
      (g.map (MvPolynomial.eval ![z,z^p])).eval u=0) :
    T.card≤(g.natDegree*a+f.natDegree*c)+p*(g.natDegree*b+f.natDegree*d) := by
  apply K1_10.frobenius_coefficient_exception_count p _ _ hp _ proper
    (resultant_axis f g _ _ _ _ 0 (fun j => (fb j).1) (fun j => (gb j).1)) small
    (resultant_axis f g _ _ _ _ 1 (fun j => (fb j).2) (fun j => (gb j).2))
  intro z hz
  obtain ⟨u,hu,hv⟩:=roots z hz
  exact Polynomial.map_resultant_eq_zero_of_common_root _ f g le_rfl le_rfl pos u hu hv
def pull {F : Type*} [Field F] (e : ℕ) (f : ℕ → Seeds F) (num den : (Polynomial F)) : (Polynomial (Seeds F)) :=
  ∑ j ∈ Finset.range (e+1), C (f j) * (num^j*den^(e-j)).map MvPolynomial.C




































































































end Lower6960.ThirdPole
