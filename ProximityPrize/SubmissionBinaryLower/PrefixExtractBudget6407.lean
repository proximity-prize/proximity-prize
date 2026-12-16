import ProximityPrize.SubmissionBinaryLower.PrefixExtract6407
import ProximityPrize.SubmissionBinaryLower.PrefixForestMap6407
import ProximityPrize.SubmissionBinaryLower.PrefixResultantPadding6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

private abbrev red : PowerSeries K →+* K := PowerSeries.constantCoeff
private abbrev φ : K[X] →+* PowerSeries K := coeToPowerSeries.ringHom

private theorem red_phi : (red : PowerSeries K→+*K).comp φ=evalRingHom 0 := by
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply,coeToPowerSeries.ringHom_apply,Polynomial.constantCoeff_coe,
    coe_evalRingHom,coeff_zero_eq_eval_zero]

private theorem ps_unit (a : PowerSeries K) (h : red a≠0) : IsUnit a :=
  PowerSeries.isUnit_iff_constantCoeff.mpr h.isUnit

theorem localForest_resultant_budget_left {B : ℕ} {p q : BiPoly K} {d e : ℕ}
    (trees : List (JetTree K[X] B))
    (adm : ∀ t∈trees,t.admissible (evalRingHom 0 : K[X]→+*K))
    (dist : trees.Pairwise (fun t u => t.center.eval 0≠u.center.eval 0))
    (mass : (trees.map JetTree.mass).sum≤e)
    (left : ∀ t∈trees,t.satisfies (X:K[X]) p)
    (right : ∀ t∈trees,t.satisfies (X:K[X]) q)
    (dp : 0<d) (ep : 0<e)
    (pd : p.natDegree≤d) (qd : q.natDegree≤e) (pn : p≠0)
    (c : K) (reg : (residue q).eval c≠0) :
    (X : K[X])^((trees.map JetTree.squareMass).sum)∣resultant p q d e := by
  classical
  let F (i : Fin trees.length) := (trees.get i).map (φ : K[X]→+*PowerSeries K)
  have mem (i : Fin trees.length) : trees.get i∈trees := List.get_mem _ _
  have ad (i : Fin trees.length) : (F i).admissible red :=
    JetTree.map_admissible (φ : K[X]→+*PowerSeries K) (red : PowerSeries K→+*K)
      (trees.get i) (by rw [red_phi]; exact adm _ (mem i))
  have sep : Pairwise fun i j => red (F i).center≠red (F j).center := by
    intro i j ne
    have h (i : Fin trees.length) : red (F i).center=(trees.get i).center.eval 0 := by
      rw [JetTree.map_center,←RingHom.comp_apply,red_phi]
      rfl
    rw [h,h]
    rcases lt_or_gt_of_ne ne with l | l
    · exact List.pairwise_iff_get.mp dist _ _ l
    · exact Ne.symm (List.pairwise_iff_get.mp dist _ _ l)
  have ms : (∑ i,(F i).mass)=(trees.map JetTree.mass).sum := by
    simp only [F,JetTree.map_mass]
    rw [←List.sum_ofFn]
    congr 1
    exact (List.ofFn_getElem_eq_map trees JetTree.mass)
  have sq : (∑ i,(F i).squareMass)=(trees.map JetTree.squareMass).sum := by
    simp only [F,JetTree.map_squareMass]
    rw [←List.sum_ofFn]
    congr 1
    exact (List.ofFn_getElem_eq_map trees JetTree.squareMass)
  have hπ : φ (X:K[X])=PowerSeries.X := Polynomial.coe_X
  have pF (i : Fin trees.length) : (F i).satisfies PowerSeries.X (p.map φ) := by
    rw [←hπ]
    exact JetTree.map_satisfies φ _ _ _ (left _ (mem i))
  have qF (i : Fin trees.length) : (F i).satisfies PowerSeries.X (q.map φ) := by
    rw [←hπ]
    exact JetTree.map_satisfies φ _ _ _ (right _ (mem i))
  have n : p.map φ≠0 := fun z => pn ((Polynomial.map_injective φ (Polynomial.coe_injective K))
      (by simpa only [Polynomial.map_zero] using z))
  have eQ : red ((q.map (φ : K[X]→+*PowerSeries K)).eval (PowerSeries.C c)) =
      (residue q).eval c := by
    rw [←eval₂_at_apply (p := q.map (φ : K[X]→+*PowerSeries K)) red,eval₂_map,red_phi,←eval_map]
    simp
  have H := forest_resultant_budget_pad_left PowerSeries.X PowerSeries.X_ne_zero red
    (by simp) ps_unit F ad sep _ _ d e dp ep (natDegree_map_le.trans pd)
    (natDegree_map_le.trans qd) n (PowerSeries.C c) (ps_unit _ (eQ ▸ reg))
    (by rw [ms]; exact mass) pF qF
  rw [resultant_map_map,sq] at H
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  simpa only [coeToPowerSeries.ringHom_apply,Polynomial.coeff_coe] using
    (PowerSeries.X_pow_dvd_iff.mp H) j hj

theorem Extraction.resultant_budget_left {B : ℕ} {p q : BiPoly K} {d e : ℕ}
    (E : Extraction B p q e) (dp : 0<d) (ep : 0<e)
    (pd : p.natDegree≤d) (qd : q.natDegree≤e) (pn : p≠0)
    (c : K) (reg : (residue q).eval c≠0) :
    (X : K[X])^((E.trees.map JetTree.squareMass).sum)∣resultant p q d e :=
  localForest_resultant_budget_left E.trees E.admissible E.distinct E.mass E.left E.right
    dp ep pd qd pn c reg

theorem Extraction.resultant_budget_right {B : ℕ} {p q : BiPoly K} {d e : ℕ}
    (E : Extraction B p q d) (dp : 0<d) (ep : 0<e)
    (pd : p.natDegree≤d) (qd : q.natDegree≤e) (qn : q≠0)
    (c : K) (reg : (residue p).eval c≠0) :
    (X : K[X])^((E.trees.map JetTree.squareMass).sum)∣resultant p q d e := by
  have H := localForest_resultant_budget_left E.trees E.admissible E.distinct E.mass E.right E.left
    ep dp qd pd qn c reg
  rw [resultant_comm q p e d] at H
  exact (IsUnit.dvd_mul_left (isUnit_one.neg.pow _)).mp H


theorem extract_local_budget_roots [Infinite K] (B : ℕ) (p q : BiPoly K) (d e : ℕ)
    (dp : 0<d) (ep : 0<e) (pd : p.natDegree≤d) (qd : q.natDegree≤e)
    (pn : p≠0) (qn : q≠0) (prim : residue p≠0 ∨ residue q≠0) :
    ∃ cap,cap≤max d e ∧ ∃ E : ExtractionRoots B p q cap,
      (X:K[X])^((E.core.trees.map JetTree.squareMass).sum)∣resultant p q d e := by
  have site (s : K[X]) (ne : s≠0) : ∃ c,s.eval c≠0 := by
    by_contra! all
    exact ne (zero_of_eval_zero _ all)
  rcases prim with h | h
  · let E := extractForestRoots B p q d pn qn (Or.inl ⟨h,natDegree_map_le.trans pd⟩)
    obtain ⟨c,reg⟩ := site (residue p) h
    exact ⟨d,le_max_left _ _,E,E.core.resultant_budget_right dp ep pd qd qn c reg⟩
  · let E := extractForestRoots B p q e pn qn (Or.inr ⟨h,natDegree_map_le.trans qd⟩)
    obtain ⟨c,reg⟩ := site (residue q) h
    exact ⟨e,le_max_right _ _,E,E.core.resultant_budget_left dp ep pd qd pn c reg⟩

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
