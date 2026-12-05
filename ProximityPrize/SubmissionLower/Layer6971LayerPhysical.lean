import ProximityPrize.SubmissionLower.Layer6971PoleAmbient
import ProximityPrize.SubmissionLower.Layer6971LayerCard
import ProximityPrize.SubmissionLower.Layer6971PolePhysical

set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

theorem layer_physical {Γ s} (b : Bank) (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (W : Window b P.H.natDegree) (u t n : ℕ) (hu : u≤b.box.b+b.box.j)
    (huFull : u+b.box.j ≤ b.box.b)
    (hC : W.seed=24400 ∨ W.seed=35200)
    (cut : P0_9_4_1.cut b+(b.box.b+b.box.j)*P.H.natDegree-W.loss ≤
      t+(b.box.b+b.box.j-u)*P.H.natDegree)
    (enough : n + 262144*((W.seed+1)*b.nodeRank) + P.H.natDegree*LayerCard.cost b.box u W.seed ≤
       (W.seed+1)*moment b.box.b (P0_9_4_1.rawBase b+2300*P.H.natDegree-W.loss) 1 (131071+P.H.natDegree) 0) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Source w P L b.box t (f i) ∧ seedDegree (f i)≤W.seed := by
  classical
  obtain ⟨V,hV,fit,dimV⟩ := ambient W
  letI : Module.Finite Geom V := hV
  have clear : Clearing b.box W.seed V := by
    intro α N D hd hn he
    rcases hC with hc|hc
    · rw [hc]
      obtain ⟨v,hv⟩ := Low6969FatBank24000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Low6969FatBank24000.Caps27,Low6969FatBank24000.seedCap, hc] using (fit F m).1)⟩
    · rw [hc]
      obtain ⟨v,hv⟩ := Low6969FatBank32000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Low6969FatBank32000.Caps27,Low6969FatBank32000.seedCap, hc] using (fit F m).1)⟩
  have nodeBound (i : I) : codimIn V (contactAt (embed (node i)) (embed (w i))) ≤ (W.seed+1)*b.nodeRank := by
    rcases hC with hc|hc
    · rw [hc]
      exact Low6969FatBank24000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Low6969FatBank24000.Caps27, Low6969FatBank24000.seedCap,hc] using (fit F m).1)
    · rw [hc]
      exact Low6969FatBank32000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Low6969FatBank32000.Caps27, Low6969FatBank32000.seedCap,hc] using (fit F m).1)
  refine PoleRanks.rank P L b.box w u W.seed t n _ hu V (fun q => LayerTests b.box (b.box.b+b.box.j-u) q.val (LayerCard.center b.box (b.box.b+b.box.j-u) q.val))
    (fun α => layer_tests b.box α (b.box.b+b.box.j-u) (Nat.sub_le ..) (LayerCard.center b.box _) (LayerCard.center_le b.box _)) clear ?_ nodeBound ?_
  · intro F m
    have h := fit F m
    exact ⟨h.1.1,h.1.2,fun e he => (h.2 e he).trans cut⟩
  · rw [dimV,volume W,LayerCard.debit _ _ _ huFull]
    exact enough
end
end Koala6971.TrimBank
#print axioms Koala6971.TrimBank.layer_physical
