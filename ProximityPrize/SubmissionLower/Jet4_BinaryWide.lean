import ProximityPrize.SubmissionLower.Jet4_BinaryGeom
import ProximityPrize.SubmissionLower.Jet4_BinarySum
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

namespace Koala6977.BinaryLayers
open MvPolynomial Module
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCertBase24k
open K1_13_2_2 (gradeWeight oldWeight)
noncomputable section

variable {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
local notation "A" => MvPolynomial (Fin 4) k
local notation "Der" => Derivation k A A

open Koala6978.Jet4.Subcase2b Koala6978.Jet4.AlgGeo

def ok (P : Ideal A) (f g : A) : Prop := g ∈ P ∨
  (∀ y ∈ P, (shape4 y).b ≤ 32160 → f ∣ y)

def Wide (P : Ideal A) : Prop :=
  ∃ (f g : A) (j l : Fin 4), f ∈ P ∧ ok P f g ∧ det (pderiv j) (pderiv l) f g ∉ P

theorem pairWide (T : Finset ι) (P : ι → Ideal A)
    (sep : ∀ i ∈ T, ∃ (f g : A) (j l : Fin 4), f ∈ P i ∧ ok (P i) f g ∧
      det (pderiv j) (pderiv l) f g ∉ P i) :
    ∃ D ∈ directions k, ∃ E ∈ directions k, ∀ i ∈ T, ∃ f ∈ P i, ∃ g, ok (P i) f g ∧
      det D E f g ∉ P i := by
  classical
  let B (i : ι) (D : Der) (E : Der) := ∀ f ∈ P i, ∀ g, ok (P i) f g → det D E f g ∈ P i
  let W (i : ι) (D : Der) : Submodule k (directions k) := {
    carrier := {E | B i D E}
    zero_mem' := fun f _ g _ => by change D f * 0 - D g * 0 ∈ P i; simp
    add_mem' := by
      intro E F hE hF f hf g hg
      change D f * ((E.val g) + (F.val g)) - D g * ((E.val f) + (F.val f)) ∈ P i
      convert (P i).add_mem (hE f hf g hg) (hF f hf g hg) using 1
      unfold det
      ring
    smul_mem' := by
      intro a E hE f hf g hg
      change D f * (a • E.val g) - D g * (a • E.val f) ∈ P i
      rw [mul_smul_comm, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_of_tower_mem (P i) a (hE f hf g hg)
  }
  let U (i : ι) := ⨅ E : directions k, W i E
  have proper (i : ι) (hi : i ∈ T) : U i ≠ ⊤ := by
    obtain ⟨f,g,j,l,hf,hg,h⟩ := sep i hi
    intro top
    have h' : (⟨pderiv l,inDirs l⟩ : directions k) ∈ U i := top ▸ Submodule.mem_top
    have le : U i ≤ W i (pderiv j) := iInf_le (fun E : directions k => W i E) ⟨pderiv j,inDirs j⟩
    exact h (le h' f hf g hg)
  obtain ⟨D,hD⟩ := exists_notMem_biUnion_proper_submodules_infinite (k := k) (V := ↥(directions k)) T U proper
  have proper' (i : ι) (hi : i ∈ T) : W i D ≠ ⊤ := by
    intro top
    apply hD i hi
    suffices hle : Submodule.span k {D} ≤ U i from hle (Submodule.subset_span (Set.mem_singleton D))
    apply le_iInf
    intro E
    rw [Submodule.span_le]
    intro z hz
    have hz' : z = D := hz
    subst z
    intro f hf g hg
    have h' : E ∈ W i D := top ▸ Submodule.mem_top
    simpa only [det, neg_sub, mul_comm] using (P i).neg_mem (h' f hf g hg)
  obtain ⟨E,hE⟩ := exists_notMem_biUnion_proper_submodules_infinite (k := k) (V := ↥(directions k)) T (fun i => W i D) proper'
  refine ⟨D,D.property,E,E.property,fun i hi => ?_⟩
  by_contra! h
  exact hE i hi h

theorem small {y : A} (h : y ∈ jetSubmodule24000 k) : (shape4 y).b ≤ 32160 := by
  rw [jetSubmodule24000, mem_restrictSupport_iff] at h
  change y.totalDegree ≤ 32160
  refine Finset.sup_le fun m hm => ?_
  have hg : m.sum (fun _ c => c) = m.weight gradeWeight := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
  rw [hg]
  exact (h hm).1

theorem detect_low (P : Ideal GenJets) [P.IsPrime] (ht : P.height = 2)
    (f : GenJets) (hf : f ∈ P) (hdiv : ∀ y ∈ P, (shape4 y).b ≤ 32160 → f ∣ y)
    (D : Derivation K1_13_6.GenericField GenJets GenJets) (hD : D ∈ directions _) (hdf : D f ∉ P)
    {n : ℕ} (hn : ((n+1 : ℕ) : K1_13_6.GenericField) ≠ 0)
    {x : GenJets} (hx : x ∈ jetSubmodule24000 K1_13_6.GenericField)
    (hm : MemSymbolicPower P (n+1) x) (hdm : MemSymbolicPower P (n+1) (D x)) :
    MemSymbolicPower P (n+1+1) x := by
  have hf0 : f ≠ 0 := by intro h; exact hdf (by rw [h,map_zero]; exact P.zero_mem)
  have hv : orderAtPrimeGen P f = 1 := by
    have h1 := orderAtPrimeGen_pos_of_mem P hf hf0
    by_contra h
    have h2 : MemSymbolicPower P (1+1) f :=
      Ideal.pow_le_pow_right (by omega) (orderAtPrimeGen_mem_symPow P f)
    have h3 := down P D h2
    unfold MemSymbolicPower at h3
    rw [pow_one] at h3
    exact hdf ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mp h3)
  have allpow (r : ℕ) : ∀ y : GenJets, (shape4 y).b ≤ 32160 → MemSymbolicPower P r y → f^r ∣ y := by
    induction r with
    | zero => simp
    | succ m ih =>
      intro y hy hy'
      by_cases hz : y = 0
      · rw [hz]; exact dvd_zero _
      have hge := orderAtPrimeGen_ge_of_mem_symPow P _ y hz hy'
      have hmem : y ∈ P := by
        by_contra h
        rw [orderAtPrimeGen_zero_of_not_mem P h] at hge; omega
      obtain ⟨q,rfl⟩ := hdiv y hmem hy
      have hq0 := right_ne_zero_of_mul hz
      rw [orderAtPrimeGen_mul P ht hf0 hq0,hv] at hge
      have hsmall := (shape4_mul_eq hf0 hq0).1
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih q (by omega)
        (Ideal.pow_le_pow_right (by omega) (orderAtPrimeGen_mem_symPow P q)))
  obtain ⟨q,hq⟩ := allpow _ x (small hx) hm
  obtain ⟨a,ha⟩ := allpow _ (D x) (small (closed jet_closed hD hx)) hdm
  rw [hq,Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ] at ha
  have he : q * ((↑(n+1 : ℕ) : GenJets) * D f) = f * (a - D q) := by
    apply mul_left_cancel₀ (pow_ne_zero n hf0)
    linear_combination ha
  have hu : IsUnit (↑(n+1 : ℕ) : GenJets) := by
    simpa using (isUnit_iff_ne_zero.mpr hn).map (algebraMap K1_13_6.GenericField GenJets)
  have hqP : q ∈ P := by
    have hmem := (inferInstance : P.IsPrime).mem_or_mem (show q * ((↑(n+1 : ℕ) : GenJets) * D f) ∈ P by
      rw [he]; exact Ideal.mul_mem_right _ P hf)
    exact hmem.resolve_right fun h => ((inferInstance : P.IsPrime).mem_or_mem h).elim
      (fun hh => (inferInstance : P.IsPrime).ne_top (P.eq_top_of_isUnit_mem hh hu)) hdf
  unfold MemSymbolicPower
  rw [hq,map_mul,map_pow,pow_succ]
  exact Ideal.mul_mem_mul
    (Ideal.pow_mem_pow ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mpr hf) _)
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mpr hqP)

open K1_13_6

theorem wide_ratio (T : Finset ι) (P : ι → Ideal GenJets) (hp : ∀ i ∈ T, (P i).IsPrime)
    (ht : ∀ i ∈ T, (P i).height = 2)
    (sep : ∀ i ∈ T, Wide (P i))
    {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ maxOrder24000) :
    r * (r+1) * (S4_24000 - dim T P hp s) ≤ s * (s+1) * (S4_24000 - dim T P hp r) := by
  let V := jetSubmodule24000 GenericField
  haveI : Module.Finite K1_13_6.GenericField V := jetSubmodule24000_finite
  obtain ⟨D,hd,E,he,hsep⟩ := pairWide T P sep
  let U (n : ℕ) := (symPowSubmodule T P hp n).comap V.subtype
  let B : Data K1_13_6.GenericField V := {
    U := U
    D := D.toLinearMap.restrict (p := V) (q := V) (fun _ h => closed jet_closed hd h)
    E := E.toLinearMap.restrict (p := V) (q := V) (fun _ h => closed jet_closed he h)
    top := by
      apply eq_top_iff.mpr
      intro x _ i hi
      unfold MemSymbolicPower
      simp [Ideal.one_eq_top]
    mono := by
      intro a b hab x hx i hi
      exact Ideal.pow_le_pow_right hab (hx i hi)
    comm := fun x => Subtype.ext (comm hd he x.val)
    downD := by
      intro n x hx i hi
      haveI := hp i hi
      exact down _ D (hx i hi)
    downE := by
      intro n x hx i hi
      haveI := hp i hi
      exact down _ E (hx i hi)
    limit := maxOrder24000
    detect := by
      intro n hn x hx hdx hex i hi
      haveI := hp i hi
      obtain ⟨f,hf,g,hg,hfg⟩ := hsep i hi
      have ne : ((n+1 : ℕ) : K1_13_6.GenericField) ≠ 0 := by
        rw [Ne,CharP.cast_eq_zero_iff K1_13_6.GenericField K1.p]
        intro dv
        have t : maxOrder24000 < K1.p := by decide
        have := Nat.le_of_dvd (by omega : 0 < n+1) dv
        omega
      rcases hg with hg | hg
      · obtain ⟨u,hu,v,hv,gen⟩ := generators _ (ht i hi).le
        have nd := det_generators _ hu hv gen D E hf hg hfg
        exact detect_of_generators _ hu hv gen D E nd ne (hx i hi) (hdx i hi) (hex i hi)
      · by_cases hdf : D f ∈ P i
        · have hef : E f ∉ P i := fun h => hfg ((P i).sub_mem
            (Ideal.mul_mem_right _ _ hdf) (Ideal.mul_mem_left _ _ h))
          exact detect_low _ (ht i hi) f hf hg E he hef ne x.property (hx i hi) (hex i hi)
        · exact detect_low _ (ht i hi) f hf hg D hd hdf ne x.property (hx i hi) (hdx i hi)
  }
  have eq (n : ℕ) : B.codim n = S4_24000 - dim T P hp n := by
    have h := Submodule.finrank_map_subtype_eq V (U n)
    unfold U at h
    rw [Submodule.map_comap_subtype] at h
    change finrank K1_13_6.GenericField V - finrank K1_13_6.GenericField (U n) = _
    rw [← h, jetSubmodule24000_finrank]
    rfl
  rw [← eq,← eq]
  exact B.ratio hrs (hs.trans (Nat.le_succ _))

end
end Koala6977.BinaryLayers
