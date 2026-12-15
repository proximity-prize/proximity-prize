import ProximityPrize.SubmissionLower.TrimBankCore
import ProximityPrize.SubmissionLower.PoleSeed84

/-!
## Debit after sharing the seed strip

This specializes the separable-to-arbitrary-poles deformation and the
physical-space dimension proof of Koala6971.PoleRanks (public 9c7c362a).
Only the linear map at a simple pole changes.
-/
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Koala6984.Rank
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_2
open Koala6971 Koala6971.PolePower Koala6971.TrimBank
open Koala6971.PoleRanks (Good testDebit)
open Koala6984.Seed
open scoped Polynomial BigOperators

def stripCost (a : Shape) (C δ total : ℕ) : ℕ :=
  (a.b + a.j) * count a.j a.t a.b * (δ*(δ+1)/2) +
    total

theorem all_poles {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C δ : ℕ) (hδ : δ ≤ C) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C) :
    codimIn V (poleCondition P L (shorter a u) (liftX P.H)) ≤ P.H.natDegree * stripCost a C δ (testDebit a (C-δ) tests) := by
  have deform : K1_13_4_2.c4 :=
    K1_13_4_2_4.of_children K1_13_4_2_4_1.proof K1_13_4_2_4_2.proof
  apply deform Γ s P L (shorter a u) V _ hV
  intro P' L' _ hdeg hsep
  rw [← hdeg]
  have h := SeedRank.separable_bound P' L' a u C δ hδ V tests test clear hsep
  unfold SeedRank.stripCost at h
  rw [grade_count] at h
  exact h

theorem rank_shared {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (w : I → K) (u C δ t n nodeDebit : ℕ) (hδ : δ ≤ C) (hu : u ≤ a.b+a.j)
    (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C)
    (fit : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C ∧
      TrueCut P.H.natDegree (t+(a.b+a.j-u)*P.H.natDegree) F)
    (each : ∀ i : I, codimIn V (contactAt (embed (node i)) (embed (w i))) ≤ nodeDebit)
    (enough : n + 262144*nodeDebit + P.H.natDegree*stripCost a C δ (testDebit a (C-δ) tests) ≤ Module.finrank Geom V) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Source w P L a t (f i) ∧ seedDegree (f i) ≤ C := by
  classical
  let A : I → Submodule Geom PhysicalRow := fun i => contactAt (embed (node i)) (embed (w i))
  let U : Submodule Geom PhysicalRow := ⨅ i, A i
  let W := poleCondition P L (shorter a u) (liftX P.H)
  have hU : codimIn V U ≤ 262144*nodeDebit := by
    have h := codim_finset_inf_le V (Finset.univ : Finset I) A nodeDebit (fun i _ => each i)
    have hc : (Finset.univ : Finset I).card = 262144 := Fintype.card_fin (2^18)
    rwa [hc, Finset.inf_univ_eq_iInf] at h
  have hW := all_poles P L a u C δ hδ V tests test clear
  let S : Submodule Geom PhysicalRow := V ⊓ (U ⊓ W)
  have hd : n ≤ Module.finrank Geom S :=
    dimension_of_debits enough ((codim_inf_le V U W).trans (Nat.add_le_add hU hW))
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := Geom) (M := ↥S) hd
  let g : Fin n → PhysicalRow := fun i => (b i).val
  have hg : LinearIndependent Geom g := hb.map_injOn S.subtype Subtype.val_injective.injOn
  refine ⟨fun i => PoleSource.timesPole P.H u (g i), PoleSource.independent P.monic.ne_zero u hg, ?_⟩
  intro i
  have hm := Submodule.mem_inf.mp (b i).property
  have hw' : g i ∈ U ⊓ W := hm.2
  obtain ⟨hc, hs, ht⟩ := fit (g i) hm.1
  refine ⟨PoleSource.source P L hu hc ht ?_ ((mem_poleCondition P L (shorter a u) _ _).mp
    (Submodule.mem_inf.mp hw').2), (PoleSource.seed_eq P.monic.ne_zero u _).le.trans hs⟩
  intro j
  exact (mem_contactAt _ _ _).mp ((Submodule.mem_iInf A).mp (Submodule.mem_inf.mp hw').1 j)

open K1_13_4_2_1 K1_13_4_2_3_1

theorem shared_physical {Γ s} (b : Bank) (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (W : Window b P.H.natDegree) (u t n δ : ℕ) (hδ : δ ≤ W.seed) (hu : u≤b.box.b+b.box.j)
    (huFull : u+b.box.j ≤ b.box.b)
    (hC : W.seed=16950 ∨ W.seed=29700)
    (cut : P0_9_4_1.cut b+(b.box.b+b.box.j)*P.H.natDegree-W.loss ≤
      t+(b.box.b+b.box.j-u)*P.H.natDegree)
    (enough : n + 262144*((W.seed+1)*b.nodeRank) + P.H.natDegree*stripCost b.box W.seed δ (LayerCard.cost b.box u (W.seed-δ)) ≤
       (W.seed+1)*moment b.box.b (P0_9_4_1.rawBase b+2300*P.H.natDegree-W.loss) 1 (131071+P.H.natDegree) 0) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Source w P L b.box t (f i) ∧ seedDegree (f i)≤W.seed := by
  classical
  obtain ⟨V,hV,fit,dimV⟩ := ambient W
  letI : Module.Finite Geom V := hV
  have nodeBound (i : I) : codimIn V (contactAt (embed (node i)) (embed (w i))) ≤ (W.seed+1)*b.nodeRank := by
    rcases hC with hc|hc
    · rw [hc]
      exact Low6969FatBank24000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Low6969FatBank24000.Caps27, Low6969FatBank24000.seedCap,hc] using (fit F m).1)
    · rw [hc]
      exact Low6969FatBank32000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Low6969FatBank32000.Caps27, Low6969FatBank32000.seedCap,hc] using (fit F m).1)
  refine rank_shared P L b.box w u W.seed δ t n _ hδ hu V (fun q => LayerTests b.box (b.box.b+b.box.j-u) q.val (LayerCard.center b.box (b.box.b+b.box.j-u) q.val))
    (fun α => layer_tests b.box α (b.box.b+b.box.j-u) (Nat.sub_le ..) (LayerCard.center b.box _) (LayerCard.center_le b.box _)) (fun F m => (fit F m).1) ?_ nodeBound ?_
  · intro F m
    have h := fit F m
    exact ⟨h.1.1,h.1.2,fun e he => (h.2 e he).trans cut⟩
  · rw [dimV,volume W,LayerCard.debit _ _ _ huFull]
    exact enough

end
end Koala6984.Rank
