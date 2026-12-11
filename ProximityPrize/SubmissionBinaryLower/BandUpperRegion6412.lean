import ProximityPrize.SubmissionBinaryLower.Band1bComplement6410
import ProximityPrize.SubmissionBinaryLower.BandEdgeArith6412
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412BandEdges
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407GateOrdinary (count)
open B6407HybridP64 (A BadOn6407)
open B6407MixedTotal (three)
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 900000

theorem upper_of_large_fiber {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (lo : 5516282≤f.WF) (hi : f.WF≤5523449)
    (chg : B6407LabelAlphabet.charge f≤47821) (Az : Finset I)
    (many : A≤Az.card) (forced : three f⊆Az) (gap : 27000≤G_val f.WF f.k Az) :
    ∀ upper : Bool, 0<B6410Band1b.encodedMargin q upper f.WF (count f.k 0)
      (count f.k 1) (count f.k 3) (B6407LabelAlphabet.exceptions f).card := by
  have cap (i : I) : f.k i≤3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have fit := B6410Band1b.edge_gap_fit f cap Az many forced
  have f3 : (B6407LabelAlphabet.forced f).card=count f.k 3 := rfl
  unfold B6407LabelAlphabet.charge at chg
  rw [f3] at chg
  have ch : ((B6407LabelAlphabet.exceptions f).card:ℤ)+3*(count f.k 3:ℤ)≤47821 := by omega
  intro up
  rcases hq with rfl | rfl <;> cases up
  · exact upper0 _ _ _ _ _ _ (by exact_mod_cast lo) (by exact_mod_cast hi) gap
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ch fit
  · exact upper1 _ _ _ _ _ _ (by exact_mod_cast lo) (by exact_mod_cast hi) gap
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ch fit
  · exact upper2 _ _ _ _ _ _ (by exact_mod_cast lo) (by exact_mod_cast hi) gap
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ch fit
  · exact upper3 _ _ _ _ _ _ (by exact_mod_cast lo) (by exact_mod_cast hi) gap
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) ch fit

theorem hard_fiber_bound {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (lo : 5516282≤f.WF) (hi : f.WF≤5523449) (ht : mixed q f.F≤106*q)
    (chg : B6407LabelAlphabet.charge f≤47821)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) (forced : ∀ z∈S,three f⊆Az z)
    (low : (S.filter (fun z => G_val f.WF f.k (Az z)<20972)).card≤5000000000000000000*q)
    (high : (S.filter (fun z => 27500≤G_val f.WF f.k (Az z))).card≤200490000000000000*q)
    (large : ∃ z∈S,27000≤G_val f.WF f.k (Az z)) :
    S.card≤5321490000000000000*q := by
  classical
  obtain ⟨z,hz,gl⟩ := large
  have pass := upper_of_large_fiber hq f lo hi chg (Az z) (many z hz) (forced z hz) gl
  let L := S.filter (fun z => G_val f.WF f.k (Az z)<20972)
  let M := S.filter (fun z => 20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤27499)
  let U := S.filter (fun z => 27500≤G_val f.WF f.k (Az z))
  have sub : M⊆S := Finset.filter_subset _ _
  have middle := B6410Band1b.labels hq f ht (by omega) (by omega) pass chg M P Az
    (fun z h => deg z (sub h)) (fun z h => van z (sub h)) (fun z h => many z (sub h))
    (fun z h => agree z (sub h)) (fun z h => bad z (sub h)) (fun z h => (Finset.mem_filter.mp h).2)
  have cl : L.card≤5000000000000000000*q := low
  have cu : U.card≤200490000000000000*q := high
  have cover : S⊆L∪(M∪U) := by
    intro z hz
    by_cases sm : G_val f.WF f.k (Az z)<20972
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,sm⟩)
    by_cases big : 27500≤G_val f.WF f.k (Az z)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,big⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,by omega,by omega⟩))
  have total := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega
#print axioms upper_of_large_fiber
#print axioms hard_fiber_bound
end ProximityPrize.SubmissionBinaryLower.B6412BandEdges
