import ProximityPrize.SubmissionBinaryLower.SpatialVariation6407
import ProximityPrize.SubmissionBinaryLower.ScalarDirectionCounts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarConcentration

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407HybridP64 (A)
open B6401FactorBound (G_val cLiftZ)
open B6407Density B6407ScalarDirectionCount
open B6407HardScalarResidual (fits)
open B6407SpatialStationary (SpatialStationary)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

theorem overlap_bound (u : I→K) (P Q : K[X]) (p : P.natDegree≤wY) (q : Q.natDegree≤wY)
    (ne : P≠Q) : (fits u P∩fits u Q).card≤1048575 := by
  classical
  have nz : P-Q≠0 := sub_ne_zero.mpr ne
  have d : (P-Q).natDegree≤1048575 := (natDegree_sub_le _ _).trans (max_le p q)
  have sub : (fits u P∩fits u Q).map BinaryIRSProfile.domain ⊆(P-Q).roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hP,hQ⟩ := Finset.mem_inter.mp hi
    have p0 := (Finset.mem_filter.mp hP).2
    have q0 := (Finset.mem_filter.mp hQ).2
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by simp [eval_sub,p0,q0]))
  have cap := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans d))
  simpa only [Finset.card_map] using cap

def distant (u : I→K) (P Q : K[X]) : Prop :=
  Q≠P ∧ (fits u P∩fits u Q).card≤922202

noncomputable section

local instance (u : I→K) (P : K[X]) : DecidablePred (distant u P) :=
  fun Q => Classical.propDecidable (distant u P Q)

/-- Every 91,681-element scalar family has an anchor with at most 660 distant peers. -/
theorem native_anchor (u : I→K) (S : Finset (K[X])) (size : S.card=91681)
    (deg : ∀ P∈S,P.natDegree≤wY) (many : ∀ P∈S,A≤(fits u P).card) :
    ∃ P∈S, (S.filter (distant u P)).card≤660 := by
  classical
  let e : Fin 91681 ≃ S :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans size)).symm
  let ψ : Fin 91681 ↪ K[X] := ⟨fun j => (e j).val,Subtype.val_injective.comp e.injective⟩
  let fit (j : Fin 91681) : Finset I := fits u (ψ j)
  have domain : (Finset.univ : Finset I).card≤2097152 := by
    simp only [Finset.card_univ,BinaryLargeGap.index_card]
    decide
  obtain ⟨i,hi⟩ := anchor_of_full_fits (Finset.univ : Finset I) fit domain
    (fun _ => Finset.subset_univ _) (fun j => many (ψ j) (e j).property)
    (fun j l ne => overlap_bound u (ψ j) (ψ l)
      (deg (ψ j) (e j).property) (deg (ψ l) (e l).property) (ψ.injective.ne ne))
  let g := Finset.univ.filter fun j => j≠i ∧ (fit i∩fit j).card≤1048575-126373
  have hmap : g.map ψ=S.filter (distant u (ψ i)) := by
    ext P
    constructor
    · intro hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hp
      have h := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨(e j).property,ψ.injective.ne h.1,h.2⟩
    · intro hp
      obtain ⟨hS,hfar⟩ := Finset.mem_filter.mp hp
      let j := e.symm ⟨P,hS⟩
      have eq : ψ j=P := congrArg Subtype.val (e.apply_symm_apply ⟨P,hS⟩)
      have ne : j≠i := by intro h; exact hfar.1 (eq ▸ congrArg ψ h)
      apply Finset.mem_map.mpr
      refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,?_⟩,eq⟩
      change (fits u (ψ i)∩fits u (ψ j)).card≤922202
      rw [eq]
      exact hfar.2
  refine ⟨ψ i,(e i).property,?_⟩
  rw [←hmap,Finset.card_map]
  exact hi





/-- It suffices to rule out a concentrated family of exactly 91,681
native strictly dense low-gap scalar witnesses. -/
def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → B6407UniformProtocol.Outside f → ¬ SpatialStationary f →
    ∀ (S : Finset (K[X])) (anchor : K[X]),
      S.card=91681 → anchor∈S → (S.filter (distant u anchor)).card≤660 →
      (∀ P∈S,P.natDegree≤wY) → (∀ P∈S,A≤(fits u P).card) →
      (∀ P∈S,evalContact F₀ P=0) → (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<density f.k (fits u P)) → False

theorem scalar_reduction (rest : RemainingScalar) : B6407SpatialStationary.RemainingScalar := by
  intro u F₀ f lift lo hi res outside spatial S deg many van gap dense
  by_contra no
  obtain ⟨T,sub,exactSize⟩ := Finset.exists_subset_card_eq (show 91681≤S.card by omega)
  have d P (h : P∈T) := deg P (sub h)
  have a P (h : P∈T) := many P (sub h)
  obtain ⟨anchor,member,count⟩ := native_anchor u T exactSize d a
  exact rest u F₀ f lift lo hi res outside spatial T anchor exactSize member count d a
    (fun P hp => van P (sub hp)) (fun P hp => gap P (sub hp)) (fun P hp => dense P (sub hp))


end
end ProximityPrize.SubmissionBinaryLower.B6407ScalarConcentration
