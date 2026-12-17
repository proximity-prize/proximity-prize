import ProximityPrize.SubmissionLower.Card85
import ProximityPrize.SubmissionLower.Low93Pole

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/

-- Layer6971PolePhysical
set_option autoImplicit false
section
set_option Elab.async false
namespace Koala6993.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
theorem volume {b h} (W : Window b h) :
    jetSum (P0_9_4_1_5032.bankBox b).b (width b h W.loss) =
      moment (P0_9_4_1_5032.bankBox b).b (P0_9_4_1_5032.rawBase b+2300*h-W.loss) 1 (131071+h) 0 := by
  unfold moment
  congr 1
  funext q k l
  have hw := W.room
  unfold width P0_9_4_1_5032.width
  simp only [Nat.add_mul,Nat.zero_mul,Nat.one_mul,Nat.add_zero]
  rw [Nat.mul_comm h ((P0_9_4_1_5032.bankBox b).b-q)]
  omega
end
end Koala6993.TrimBank
end

section
set_option Elab.async false
namespace Koala6993.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2
open Koala6971.PolePower (shorter Clearing)
open Koala6971.PoleRanks (Good testDebit all_poles)
open Koala6971.PoleSource (timesPole independent caps trueCut seed_eq contact restore_mul)
open scoped Polynomial BigOperators
noncomputable section

theorem source5032 {Γ s} (P : PoleData Γ s) (L : ResidueChart P) {a : Shape} {u t : ℕ}
    (hu : u ≤ a.b + a.j) {w : I → K} {F : PhysicalRow}
    (hc : Caps a F)
    (ht : TrueCut P.H.natDegree (t + (a.b + a.j - u) * P.H.natDegree) F)
    (hn : PhysicalContact w F 5160)
    (hd : (MvPolynomial.C (K1_13_4.liftX P.H)) ^ (a.b + a.j - u) ∣ restore P L F) :
    Low93Node5032.Source5032 w P L a t (timesPole P.H u F) := by
  have hsum : u + (a.b + a.j - u) = a.b + a.j := by omega
  refine ⟨caps P.monic.ne_zero u hc, ?_, contact P.H u hn, ?_⟩
  · have h := trueCut P.monic.ne_zero u P.H.natDegree _ ht
    have he : t + (a.b + a.j - u) * P.H.natDegree + u * P.H.natDegree = t + (a.b + a.j) * P.H.natDegree := by
      rw [Nat.add_assoc, ← Nat.add_mul, show a.b + a.j - u + u = a.b + a.j by omega]
    simpa only [he] using h
  · rw [restore_mul, ← hsum, pow_add]
    exact mul_dvd_mul_left _ hd

theorem rank5032 {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (w : I → K) (u C z t n nodeDebit : ℕ) (hu : u ≤ a.b + a.j)
    (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b + 1), Type) [∀ q, Fintype (tests q)] (disc : ∀ q, tests q → ℕ)
    (test : Good a u z tests disc) (clear : Clearing a C V)
    (fit : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C ∧
      TrueCut P.H.natDegree (t + (a.b + a.j - u) * P.H.natDegree) F)
    (each : ∀ i : I, codimIn V (contactAt (embed (node i)) (embed (w i)) 5160) ≤ nodeDebit)
    (enough : n + 262144 * nodeDebit + P.H.natDegree * testDebit a u C z tests disc ≤ Module.finrank Geom V) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Low93Node5032.Source5032 w P L a t (f i) ∧ seedDegree (f i) ≤ C := by
  classical
  let A : I → Submodule Geom PhysicalRow := fun i =>
    contactAt (embed (node i)) (embed (w i)) 5160
  let U : Submodule Geom PhysicalRow := ⨅ i, A i
  let W := poleCondition P L (shorter a u) (liftX P.H)
  have hU : codimIn V U ≤ 262144 * nodeDebit := by
    have h := codim_finset_inf_le V (Finset.univ : Finset I) A nodeDebit (fun i _ => each i)
    have hc : (Finset.univ : Finset I).card = 262144 := Fintype.card_fin (2 ^ 18)
    rwa [hc, Finset.inf_univ_eq_iInf] at h
  have hW := all_poles P L a u C z V tests disc test (fun F m => ⟨(fit F m).1, (fit F m).2.1⟩) clear
  let S : Submodule Geom PhysicalRow := V ⊓ (U ⊓ W)
  have hd : n ≤ Module.finrank Geom S :=
    dimension_of_debits enough ((codim_inf_le V U W).trans (Nat.add_le_add hU hW))
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := Geom) (M := ↥S) hd
  let g : Fin n → PhysicalRow := fun i => (b i).val
  have hg : LinearIndependent Geom g := hb.map_injOn S.subtype Subtype.val_injective.injOn
  refine ⟨fun i => timesPole P.H u (g i), independent P.monic.ne_zero u hg, ?_⟩
  intro i
  have hm := Submodule.mem_inf.mp (b i).property
  have hw' : g i ∈ U ⊓ W := hm.2
  obtain ⟨hc, hs, ht⟩ := fit (g i) hm.1
  refine ⟨source5032 P L hu hc ht ?_ ((mem_poleCondition P L (shorter a u) _ _).mp
    (Submodule.mem_inf.mp hw').2), (seed_eq P.monic.ne_zero u _).le.trans hs⟩
  intro j
  exact (mem_contactAt _ _ _ 5160).mp ((Submodule.mem_iInf A).mp (Submodule.mem_inf.mp hw').1 j)

end
end Koala6993.TrimBank
end

-- Layer6971LayerPhysical
section
set_option Elab.async false
namespace Koala6993.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
theorem layer_physical {Γ s} (b : Bank) (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (W : Window b P.H.natDegree) (u t n z : ℕ) (hu : u≤(P0_9_4_1_5032.bankBox b).b+(P0_9_4_1_5032.bankBox b).j)
    (huFull : u+(P0_9_4_1_5032.bankBox b).j ≤ (P0_9_4_1_5032.bankBox b).b)
    (hC : W.seed=10690 ∨ W.seed=15205)
    (cut : P0_9_4_1_5032.cut b+((P0_9_4_1_5032.bankBox b).b+(P0_9_4_1_5032.bankBox b).j)*P.H.natDegree-W.loss ≤
      t+((P0_9_4_1_5032.bankBox b).b+(P0_9_4_1_5032.bankBox b).j-u)*P.H.natDegree)
    (enough : n + 262144*((W.seed+1)*Low93Node5032.nodeRank5032 b) + P.H.natDegree*LayerCard.cost (P0_9_4_1_5032.bankBox b) u W.seed z ≤
       (W.seed+1)*moment (P0_9_4_1_5032.bankBox b).b (P0_9_4_1_5032.rawBase b+2300*P.H.natDegree-W.loss) 1 (131071+P.H.natDegree) 0) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Low93Node5032.Source5032 w P L (P0_9_4_1_5032.bankBox b) t (f i) ∧ seedDegree (f i)≤W.seed := by
  classical
  obtain ⟨V,hV,fit,dimV⟩ := ambient W
  letI : Module.Finite Geom V := hV
  have clear : Clearing (P0_9_4_1_5032.bankBox b) W.seed V := by
    intro α N D hd hn he
    rcases hC with hc|hc
    · rw [hc]
      obtain ⟨v,hv⟩ := Low6993FatBank24000Seed.proof27 (P0_9_4_1_5032.bankBox b) α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Low6993FatBank24000.Caps27,Low6993FatBank24000.seedCap, hc] using (fit F m).1)⟩
    · rw [hc]
      obtain ⟨v,hv⟩ := Low6993FatBank32000Seed.proof27 (P0_9_4_1_5032.bankBox b) α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Low6993FatBank32000.Caps27,Low6993FatBank32000.seedCap, hc] using (fit F m).1)⟩
  have eqBox : Low93Node5032.bankBox b = P0_9_4_1_5032.bankBox b := by cases b <;> rfl
  have nodeBound (i : I) : codimIn V (contactAt (embed (node i)) (embed (w i)) 5160) ≤ (W.seed+1)*Low93Node5032.nodeRank5032 b := by
    rcases hC with hc|hc
    · rw [hc]
      exact Low6993FatBank24000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [eqBox, Low6993FatBank24000.Caps27, Low6993FatBank24000.seedCap,hc] using (fit F m).1)
    · rw [hc]
      exact Low6993FatBank32000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [eqBox, Low6993FatBank32000.Caps27, Low6993FatBank32000.seedCap,hc] using (fit F m).1)
  have hg (q : ℕ) : LayerCard.gate (P0_9_4_1_5032.bankBox b) ((P0_9_4_1_5032.bankBox b).b+(P0_9_4_1_5032.bankBox b).j-u) q z = 0 ∨
      Koala6984.Shift.count (P0_9_4_1_5032.bankBox b) ((P0_9_4_1_5032.bankBox b).b+(P0_9_4_1_5032.bankBox b).j-u) q = 0 := by
    by_cases h : 0 < Koala6984.Shift.count (P0_9_4_1_5032.bankBox b) ((P0_9_4_1_5032.bankBox b).b+(P0_9_4_1_5032.bankBox b).j-u) q
    · left; unfold LayerCard.gate LayerCard.center; rw [ite_eq_left (Or.inr h)]; simp
    · exact Or.inr (by omega)
  have hc : (P0_9_4_1_5032.bankBox b).b ≤ W.seed := by
    rcases hC with hc|hc <;> rw [hc] <;> cases b <;> decide
  refine rank5032 P L (P0_9_4_1_5032.bankBox b) w u W.seed z t n _ hu V (fun q => Stored (P0_9_4_1_5032.bankBox b) ((P0_9_4_1_5032.bankBox b).b+(P0_9_4_1_5032.bankBox b).j-u) q.val (LayerCard.gate (P0_9_4_1_5032.bankBox b) ((P0_9_4_1_5032.bankBox b).b+(P0_9_4_1_5032.bankBox b).j-u) q.val z) z)
    (fun _ ix => discount ix)
    (fun α => layer_tests (P0_9_4_1_5032.bankBox b) α ((P0_9_4_1_5032.bankBox b).b+(P0_9_4_1_5032.bankBox b).j-u) z (Nat.sub_le ..) (fun q => LayerCard.gate (P0_9_4_1_5032.bankBox b) _ q z) (fun q => (min_le_left _ _).trans (LayerCard.center_le (P0_9_4_1_5032.bankBox b) _ q)) hg) clear ?_ nodeBound ?_
  · intro F m
    have h := fit F m
    exact ⟨h.1.1,h.1.2,fun e he => (h.2 e he).trans cut⟩
  · rw [dimV,volume W]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (LayerCard.debit _ _ _ _ huFull (by cases b <;> decide) hc (by cases b <;> decide))) _).trans enough
end
end Koala6993.TrimBank
end
-- Layer6971MomentLinear
section
set_option Elab.async false
namespace Koala6993.TrimBank
open K1_13_4_2 K1_13_4_2_1
open scoped BigOperators
set_option maxRecDepth 40000
theorem moment_linear (B c d : ℕ) :
    moment B c 1 d 0 = c*moment B 1 0 0 0 + moment B 0 1 0 0 + d*moment B 0 0 1 0 := by
  unfold moment jetSum
  simp only [zero_mul,one_mul,zero_add,add_zero,Finset.mul_sum,Finset.sum_add_distrib,mul_one]
theorem affine6789 (c d : ℕ) : moment 7003 c 1 d 0 = c*7755385054+11597782914150+d*22842392390931 := by
  rw [moment_linear,
    moment_eq 7003 1 0 0 0 7755385054 (by decide) (by decide +kernel),
    moment_eq 7003 0 1 0 0 11597782914150 (by decide) (by decide +kernel),
    moment_eq 7003 0 0 1 0 22842392390931 (by decide) (by decide +kernel)]
theorem affine6820 (c d : ℕ) : moment 7025 c 1 d 0 = c*7784530676+11642468014500+d*23013316891150 := by
  rw [moment_linear,
    moment_eq 7025 1 0 0 0 7784530676 (by decide) (by decide +kernel),
    moment_eq 7025 0 1 0 0 11642468014500 (by decide) (by decide +kernel),
    moment_eq 7025 0 0 1 0 23013316891150 (by decide) (by decide +kernel)]
end Koala6993.TrimBank
end
