import ProximityPrize.SubmissionLower.Jet4_BinaryDirections
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k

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

theorem jet_closed (i : Fin 4) (x : A) (hx : x ∈ jetSubmodule24000 k) :
    pderiv i x ∈ jetSubmodule24000 k := by
  rw [jetSubmodule24000, mem_restrictSupport_iff] at hx ⊢
  intro m hm
  have hm' : m + Finsupp.single i 1 ∈ x.support := by
    by_contra h
    apply mem_support_iff.mp hm
    rw [coeff_pderiv,notMem_support_iff.mp h]
    simp
  have h := hx hm'
  simp only [jetExponents24000, Set.mem_setOf_eq, map_add, Finsupp.add_apply, cap24000] at h ⊢
  split_ifs at h ⊢ <;> omega

def dim (T : Finset ι) (P : ι → Ideal A) (hp : ∀ i ∈ T, (P i).IsPrime) (r : ℕ) :=
  finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hp r)

theorem jet_ratio (T : Finset ι) (P : ι → Ideal A) (hp : ∀ i ∈ T, (P i).IsPrime)
    (ht : ∀ i ∈ T, (P i).height ≤ 2)
    (sep : ∀ i ∈ T, ∃ (f g : A) (j l : Fin 4), f ∈ P i ∧ g ∈ P i ∧
      det (pderiv j) (pderiv l) f g ∉ P i)
    {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ maxOrder24000) :
    r * (r+1) * (S4_24000 - dim T P hp s) ≤ s * (s+1) * (S4_24000 - dim T P hp r) := by
  let V := jetSubmodule24000 k
  haveI : Module.Finite k V := jetSubmodule24000_finite
  obtain ⟨D,hd,E,he,hsep⟩ := pair T P sep
  let U (n : ℕ) := (symPowSubmodule T P hp n).comap V.subtype
  let B : Data k V := {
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
      obtain ⟨u,hu,v,hv,gen⟩ := generators _ (ht i hi)
      obtain ⟨f,hf,g,hg,hfg⟩ := hsep i hi
      have nd := det_generators _ hu hv gen D E hf hg hfg
      have ne : ((n+1 : ℕ) : k) ≠ 0 := by
        rw [Ne,CharP.cast_eq_zero_iff k K1.p]
        intro dv
        have t : maxOrder24000 < K1.p := by decide
        have := Nat.le_of_dvd (by omega : 0 < n+1) dv
        omega
      exact detect_of_generators _ hu hv gen D E nd ne (hx i hi) (hdx i hi) (hex i hi)
  }
  have eq (n : ℕ) : B.codim n = S4_24000 - dim T P hp n := by
    have h := Submodule.finrank_map_subtype_eq V (U n)
    unfold U at h
    rw [Submodule.map_comap_subtype] at h
    change finrank k V - finrank k (U n) = _
    rw [← h, jetSubmodule24000_finrank]
    rfl
  rw [← eq,← eq]
  exact B.ratio hrs (hs.trans (Nat.le_succ _))

end
end Koala6977.BinaryLayers
