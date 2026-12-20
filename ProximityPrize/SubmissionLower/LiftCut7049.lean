import ProximityPrize.SubmissionLower.LiftFixed7049
import ProximityPrize.SubmissionLower.LiftConj7049
import ProximityPrize.SubmissionLower.IsolateContact7024

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

local instance ringLiftCut7049 : CommRing Poly5 := inferInstance

open K1 (K)
open Koala7014.CascadePair (mixedDeg4_surf_indep sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2
  minimalPrime_surfCut_dim1)
open Koala7014.CascadePair.Surface (md md_add md_scale md_mono md_strip swap nn)
open Koala7000.StaticDiff (vertical_prime_count one_le_mixedDeg4_J0J0_of_vertical_surf
  algY_equation one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
variable {S : Ideal Poly4} {A B C : Class4} {D : ℕ}

open Koala7000.FloorBeforeFrob (exists_not_mem_finset_proper_subspace isolatedCurve22J_of_minimalPrime)
open Koala7000.Bezout3Cap (one_le_lengthAt4)
open K1_14 (L)
open Koala7034 (plane_cost coordinate_free selZ_inj selY_inj)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1 IsolatedJet22JSpec7014)
open Koala7024.Contact (minimal_triple)

/-- Combine different auxiliary polynomials over the infinite constant field. -/
lemma combine {y : Class4} (T : Finset (Ideal Poly4)) {V : Ideal Poly4}
    (hT : ∀ S ∈ T, ∃ f : Poly4, HasCap4 f y ∧ f ∈ V ∧ f ∉ S) :
    ∃ f : Poly4, HasCap4 f y ∧ f ∈ V ∧ ∀ S ∈ T, f ∉ S := by
  classical
  have hall (i : ↥T) := hT i.val i.property
  choose D hcap hV hne using hall
  haveI : Infinite L := Koala7000.StaticDiff.infinite_L
  let ι : L →+* BaseField := algebraMap L BaseField
  let W (S : Ideal Poly4) : Submodule L (↥T → L) :=
    { carrier := { c | (∑ i : ↥T, MvPolynomial.C (ι (c i)) * D i) ∈ S }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change (∑ i : ↥T, MvPolynomial.C (ι ((a+b) i)) * D i) ∈ S
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        exact S.add_mem ha hb
      smul_mem' := fun t {a} ha => by
        change (∑ i : ↥T, MvPolynomial.C (ι ((t • a) i)) * D i) ∈ S
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
        exact S.mul_mem_left _ ha }
  have hproper : ∀ S ∈ T, W S ≠ ⊤ := by
    intro S hS htop
    let i : ↥T := ⟨S,hS⟩
    have hn := hne i
    let e : ↥T → L := Pi.single i 1
    have he : e ∈ W S := htop ▸ Submodule.mem_top
    change (∑ j : ↥T, MvPolynomial.C (ι (e j)) * D j) ∈ S at he
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [e, Pi.single_eq_of_ne hk])
      (fun h => (h (Finset.mem_univ _)).elim)] at he
    exact hn (by simpa [e] using he)
  obtain ⟨c,hc⟩ := exists_not_mem_finset_proper_subspace T W hproper

  refine ⟨∑ i : ↥T, MvPolynomial.C (ι (c i)) * D i, ?_, ?_, hc⟩
  · exact hasCap4_sum _ _ fun i _ => hasCap4_C_mul _ (hcap i)
  · exact V.sum_mem fun i _ => V.mul_mem_left _ (hV i)

def money (l : Cap4) : Class4 :=
  addClass4 (addClass4 (scaleClass4 10 J0Class4) (scaleClass4 10 UClass4)) (scaleClass4 89 (l,0))

lemma money_ch {l : Cap4} (hl : Chamber4 l) : Chamber4 (money l).1 :=
  chamber4_add (chamber4_add (chamber4_scale chamber4_J0 _) (chamber4_scale chamber4_U _))
    (chamber4_scale hl _)

lemma money_curve {l : Cap4} (hl : Chamber4 l) (h : DimLE4 S 1) :
    curveDeg4 S (money l) = 10 * curveDeg4 S J0Class4 + 10 * curveDeg4 S UClass4 +
      89 * curveDeg4 S (l,0) := by
  rw [money,curveDeg4_add h (chamber4_add (chamber4_scale chamber4_J0 10)
    (chamber4_scale chamber4_U 10)) (chamber4_scale hl 89),
    curveDeg4_add h (chamber4_scale chamber4_J0 10) (chamber4_scale chamber4_U 10),
    curveDeg4_scale h chamber4_J0,curveDeg4_scale h chamber4_U,curveDeg4_scale h hl]
  norm_num

lemma cut_div {g : Poly4} (hP : S.IsPrime) (hd : DimLE4 S 2) (hnd : ¬ DimLE4 S 1)
    {y : Class4} (hy : Chamber4 y.1) (hgy : HasCap4 g y) (hg : g ∉ S)
    (T : Finset (Ideal Poly4))
    (hT : ∀ C ∈ T, (S ⊔ Ideal.span {g}).IsMinimalPrime C)
    (v : Class4) (hv : Chamber4 v.1) :
    ∑ C ∈ T, curveDeg4 C v ≤ md S y v := by
  let P := S
  let cs : Fin 4 → Class4 := ![v,y,unitClass4,unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 2) (by simp [cs,leClass4,leCap4])
  have hc : ∀ i, Chamber4 (cs i).1 := fun i => by
    fin_cases i <;> first | exact hv | exact hy | exact chamber4_unit
  have hdiv := divisorBound4_poly4 hcov P {0} 1 hP (by decide) (by simpa using hd)
    g (by simpa [cs] using hgy) hg T id (fun _ => 1) (Set.injOn_id _)
    (fun C hC => ⟨hT C hC, one_le_lengthAt4 (hT C hC)⟩)
  have hsum : ∑ C ∈ T, ((1 : ℕ) : ℚ) * mixedDeg4 cs C {0} = ∑ C ∈ T, curveDeg4 C v := by
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Nat.cast_one, one_mul]
    have hdim := (minimalPrime_surfCut_dim1 hP hd hnd hg (hT C hC)).1
    exact mixedDeg4_curve_eq_curveDeg4 hdim hc
      (by simp [cs,leClass4,leCap4,addClass4,addCap4,unitClass4,unitCap4])
  dsimp only [id] at hdiv
  rw [hsum,show insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0,1} by decide] at hdiv

  rw [swap]
  exact hdiv

end
end Koala7049.Lift
