import ProximityPrize.SubmissionBinaryLower.TangentCapture6407
import ProximityPrize.SubmissionBinaryLower.NativeLabelAssembly6407
import ProximityPrize.SubmissionBinaryLower.GradedTailBox6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407LowTangent

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6402HardFactor B6402MixedDegree
open B6401ListAndMCA (evalZBiPoly)
open B6407OffPlaneTangent B6407Prefix B6407NativeLabelAssembly
open P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def seedJet (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (k j a : ℕ) :
    K[X] := ((lineShift (F.coeff k) x y).coeff j).coeff a

theorem seedJet_degree (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (q H k j a : ℕ)
    (hf : mixed q F≤H) (hy : y.natDegree≤q) :
    (seedJet F x y k j a).natDegree≤H := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n nn
  by_contra nz
  have slice : P64Found.WtLE 0 q 1 H (F.coeff k) := by
    intro a b l hc
    let p := ((F.coeff k).coeff b).coeff a
    have ne : p.coeff l≠0 := hc
    have low := le_natDegree_of_ne_zero ne
    have hi := (mixed_le_iff q H F).mp hf k b a (fun e : p=0 => ne (by rw [e,coeff_zero]))
    change p.natDegree+q*(b+k)≤H at hi
    simp only [zero_mul,zero_add,one_mul]
    rw [Nat.mul_add] at hi
    omega
  have cap := P64C6Weights.lineShift_weight (F.coeff k) x y q H slice hy a j n nz
  simp only [zero_mul,zero_add,one_mul] at cap
  omega

theorem seedJet_specialize (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
    (z : K) (k j a : ℕ) :
    (seedJet F x y k j a).eval z=
      ((shiftBi x (y.eval z) (evalZBiPoly (F.coeff k) z)).coeff j).coeff a := by
  rw [←seed_line_shift]
  simp only [evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,seedJet]

noncomputable def tangentAt (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (m : ℕ) :
    K[X][X] := initial (lineShift (F.coeff 0) x y) m+X*initial (lineShift (F.coeff 1) x y) m

theorem tangentAt_specialize (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
    (z : K) (m : ℕ) :
    (tangentAt F x y m).map (evalRingHom z)=
      initial (shiftBi x (y.eval z) (evalZBiPoly (F.coeff 0) z)) m+
      X*initial (shiftBi x (y.eval z) (evalZBiPoly (F.coeff 1) z)) m := by
  unfold tangentAt
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,initial_map,initial_map]
  change initial (evalZBiPoly (lineShift _ x y) z) m+X*initial (evalZBiPoly (lineShift _ x y) z) m=_
  rw [seed_line_shift,seed_line_shift]

theorem tangentAt_box (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (q H m : ℕ)
    (hf : mixed q F≤H) (hy : y.natDegree≤q) : B6407GradedTailBox.InBox (tangentAt F x y m) (m+1) H := by
  unfold tangentAt
  constructor
  · apply (natDegree_add_le _ _).trans
    exact max_le ((initial_degree _ _).trans (Nat.le_succ _))
      (natDegree_mul_le.trans (by rw [natDegree_X]; have := initial_degree (lineShift (F.coeff 1) x y) m; omega))
  · intro j
    rw [coeff_add]
    apply (natDegree_add_le _ _).trans
    have jet (k b : ℕ) : ((initial (lineShift (F.coeff k) x y) m).coeff b).natDegree≤H := by
      rw [initial_coeff]
      split_ifs
      · exact seedJet_degree F x y q H k b (m-b) hf hy
      · simp
    apply max_le (jet 0 j)
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul]; exact jet 1 j

def LowerJetsStable {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (z : K) : Prop :=
  ∀ i : I,∀ k j a : ℕ,k<2 → j+a<2 →
    (seedJet f.F (BinaryIRSProfile.domain i) (B6407HybridP64.linePow u₀ u₁ q i) k j a).eval z=0 →
    seedJet f.F (BinaryIRSProfile.domain i) (B6407HybridP64.linePow u₀ u₁ q i) k j a=0

private theorem drop_polynomials {J : Type} [Fintype J] (p : J→K[X]) (H : ℕ)
    (cap : ∀ j,(p j).natDegree≤H) :
    ∃ E : Finset K,E.card≤Fintype.card J*H ∧ ∀ z∉E,∀ j,(p j).eval z=0 → p j=0 := by
  classical
  let E := (Finset.univ : Finset J).biUnion fun ij => (p ij).roots.toFinset
  refine ⟨E,?_,?_⟩
  · calc
      E.card≤∑ ij : J,(p ij).roots.toFinset.card := Finset.card_biUnion_le
      _≤∑ _ij : J,H := Finset.sum_le_sum
        (fun j _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (cap j)))
      _=_ := by simp [nsmul_eq_mul]
  · intro z hz j root
    by_contra n
    apply hz
    apply Finset.mem_biUnion.mpr
    exact ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots n).mpr root)⟩

/-- A clean seed preserves whether each of the six lower jet coefficients is
identically zero. The drop is taken before selecting the representative. -/
theorem stable_lower_jets {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤106*q) :
    ∃ E : Finset K,E.card≤1400000000*q ∧ ∀ z∉E,LowerJetsStable f z := by
  classical
  let J := I × Fin 2 × Fin 3
  let p (ij : J) := seedJet f.F (BinaryIRSProfile.domain ij.1) (B6407HybridP64.linePow u₀ u₁ q ij.1)
    ij.2.1.val (if ij.2.2.val=2 then 1 else 0) (if ij.2.2.val=1 then 1 else 0)
  have degree (ij : J) : (p ij).natDegree≤106*q :=
    seedJet_degree f.F _ _ q _ _ _ _ height ((B6407HybridP64.linePow_natDegree_le u₀ u₁ q) _)
  obtain ⟨E,loss,prop⟩ := drop_polynomials p (106*q) degree
  refine ⟨E,?_,?_⟩
  · refine loss.trans ?_
    change Fintype.card (I × Fin 2 × Fin 3)*(106*q)≤1400000000*q
    simp only [Fintype.card_prod,Fintype.card_fin,BinaryLargeGap.index_card]
    omega
  · intro z hz i k j a hk ja eval
    have shape : (j=0 ∧ a=0) ∨ (j=0 ∧ a=1) ∨ (j=1 ∧ a=0) := by omega
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact prop z hz (i,⟨k,hk⟩,0) eval
    · exact prop z hz (i,⟨k,hk⟩,1) eval
    · exact prop z hz (i,⟨k,hk⟩,2) eval

end ProximityPrize.SubmissionBinaryLower.B6407LowTangent
