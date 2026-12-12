import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.P0Profile6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceDegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407TerminalResultant B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407ExteriorHasse B6407P0Profile B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem simple_order_one6419 {F : Type*} [Field F] (p : F[X]) (x : F)
    (zero : p.eval x=0) (unit : p.derivative.eval x≠0) : p.rootMultiplicity x=1 := by
  have dn : p.derivative≠0 := fun e => unit (by rw [e,eval_zero])
  have pn : p≠0 := fun e => dn (by rw [e,derivative_zero])
  have sub := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero p x dn
  rw [rootMultiplicity_eq_zero unit] at sub
  have h := (rootMultiplicity_pos pn).mpr zero
  omega

theorem native_exterior_simple_count6419 (D : KerD45Data) :
    ∃ F : Finset L,
      (∀ x∈F, (∀ i : I, jK (BinaryIRSProfile.domain i) ≠ x) ∧
        ord x (ext (planeMap (D.gj 2))) = 1) ∧
      3*((denominator (D.gj 2)).natDegree : ℤ) ≤
        (D.W_F:ℤ) - 5242874 + 2*((D.n0+D.n1+D.n3+(nativeExceptionalTwoSites D).card:ℕ):ℤ) +
          2*(F.card:ℤ) := by
  classical
  let a := (D.gj 2).map jK
  let d := (denominator (D.gj 2)).map jK
  have ain := D.g2_ne_zero
  have na : a≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr ain
  obtain ⟨g,ng,gFlat,factor⟩ := denominator_factor (D.gj 2) ain
  have nf : g.map jK≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr ng
  have nd : d≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr
    (denominator_nonzero_and_relation _ ain).1
  have cp : IsCoprime d d.derivative := by
    rw [show d.derivative=(derivative (denominator (D.gj 2))).map jK by rw [derivative_map]]
    exact (reduced_coprime _ ain).map (mapRingHom jK)
  have ff : g.map jK*d=a := by
    change g.map jK*(denominator (D.gj 2)).map jK=(D.gj 2).map jK
    rw [←Polynomial.map_mul,factor]
  have gZ : (g.map jK).derivative=0 := by rw [derivative_map,gFlat,Polynomial.map_zero]
  have ad : a.natDegree≤(D.W_F-5242874) := natDegree_map_le.trans (by simpa [wY] using D.natDegree_gj_le 2)
  obtain ⟨E,size,selected⟩ := simple_roots_of_factorization a 1 (g.map jK) d na one_ne_zero nf nd gZ ff cp
    (D.W_F-5242874) 0 ad (by simp) (IsAlgClosed.splits _)
  have dt : d.natDegree=(denominator (D.gj 2)).natDegree := natDegree_map_eq_of_injective (jK).injective _
  rw [dt] at size
  let bad := Finset.univ.filter (fun i : I => (D.gj 2).eval (BinaryIRSProfile.domain i)=0)
  let em : I ↪ L := ⟨fun i => jK (BinaryIRSProfile.domain i),
    fun _ _ e => BinaryIRSProfile.domain.injective ((jK).injective e)⟩
  let E' := E \ bad.map em
  have count : E.card≤E'.card+(exceptionalSites D).card := by
    simpa only [E',exceptionalSites,bad,Finset.card_map] using (show E.card≤(E \ bad.map em).card+(bad.map em).card from Finset.card_le_card_sdiff_add_card)
  have away (x : L) (hx : x∈E') (i : I) : jK (BinaryIRSProfile.domain i)≠x := by
    intro eq
    have xa := (selected x (Finset.mem_sdiff.mp hx).1).1
    have iz : (D.gj 2).eval (BinaryIRSProfile.domain i)=0 := by
      rw [←eq] at xa
      exact (jK).injective (by simpa only [a,eval_map_apply,map_zero] using xa)
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,iz⟩,eq⟩)
  refine ⟨E', ?_, ?_⟩
  · intro x hx
    obtain ⟨hval,hder,_⟩ := selected x (Finset.mem_sdiff.mp hx).1
    refine ⟨away x hx, ?_⟩
    unfold planeMap
    rw [extend_algebraMap, ord_algebraMap, simple_order_one6419 _ _ hval hder]
    norm_num
  · have exc := native_all_exceptional_count D
    have dw := D.hWF_lo
    change 5242875≤D.W_F+1 at dw
    have small := D.natDegree_gj_le 2
    have red : (denominator (D.gj 2)).natDegree ≤ (D.gj 2).natDegree := by
      obtain ⟨g,gn,_,eq⟩ := B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
      have e := congrArg natDegree eq
      rw [natDegree_mul gn (denominator_nonzero_and_relation _ D.g2_ne_zero).1] at e
      omega
    change (D.gj 2).natDegree≤D.W_F+1-5242875 at small
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
