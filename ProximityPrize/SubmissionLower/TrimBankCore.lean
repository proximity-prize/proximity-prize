import ProximityPrize.SubmissionLower.Card85
-- Layer6971PolePhysical
set_option autoImplicit false
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
theorem volume {b h} (W : Window b h) :
    jetSum b.box.b (width b h W.loss) =
      moment b.box.b (P0_9_4_1.rawBase b+2300*h-W.loss) 1 (131071+h) 0 := by
  unfold moment
  congr 1
  funext q k l
  have hw := W.room
  unfold width P0_9_4_1.width
  simp only [Nat.add_mul,Nat.zero_mul,Nat.one_mul,Nat.add_zero]
  rw [Nat.mul_comm h (b.box.b-q)]
  omega
end
end Koala6971.TrimBank
end
-- Layer6971LayerPhysical
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
def newNodeRank : Bank → ℕ
  | .first => 10799701022121
  | .second => 10902608280594
theorem layer_physical {Γ s} (b : Bank) (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (W : Window b P.H.natDegree) (u t n z : ℕ) (hu : u≤b.box.b+b.box.j)
    (huFull : u+b.box.j ≤ b.box.b)
    (hSeed : W.seed = Low6969Fat.seedCap b.box)
    (cut : P0_9_4_1.cut b+(b.box.b+b.box.j)*P.H.natDegree-W.loss ≤
      t+(b.box.b+b.box.j-u)*P.H.natDegree)
    (enough : n + 262144*((W.seed+1)*newNodeRank b) + P.H.natDegree*LayerCard.cost b.box u W.seed z ≤
       (W.seed+1)*moment b.box.b (P0_9_4_1.rawBase b+2300*P.H.natDegree-W.loss) 1 (131071+P.H.natDegree) 0) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Source w P L b.box t (f i) ∧ seedDegree (f i)≤W.seed := by
  classical
  have hC : W.seed=10300 ∨ W.seed=14200 := by cases b <;> simp_all [Low6969Fat.seedCap, Bank.box, firstBox, secondBox]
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
  have nodeBound (i : I) : codimIn V
      (contactAt (embed (node i)) (embed (w i)) (physicalMultiplicity b.box)) ≤ (W.seed+1)*newNodeRank b := by
    cases b with
    | first =>
      have hs : W.seed = 10300 := hSeed
      change codimIn V (contactAt (embed (node i)) (embed (w i)) 5020) ≤ (W.seed+1)*10799701022121
      rw [hs]
      exact Low6969FatBank24000Seed.contact_bound27 _ _ V (fun F m =>
        ⟨(fit F m).1.1, by simpa only [hs] using (fit F m).1.2⟩)
    | second =>
      have hs : W.seed = 14200 := hSeed
      change codimIn V (contactAt (embed (node i)) (embed (w i)) 5040) ≤ (W.seed+1)*10902608280594
      rw [hs]
      exact Low6969FatBank32000Seed.contact_bound27 _ _ V (fun F m =>
        ⟨(fit F m).1.1, by simpa only [hs] using (fit F m).1.2⟩)
  have hg (q : ℕ) : LayerCard.gate b.box (b.box.b+b.box.j-u) q z = 0 ∨
      Koala6984.Shift.count b.box (b.box.b+b.box.j-u) q = 0 := by
    by_cases h : 0 < Koala6984.Shift.count b.box (b.box.b+b.box.j-u) q
    · left; unfold LayerCard.gate LayerCard.center; rw [ite_eq_left (Or.inr h)]; simp
    · exact Or.inr (by omega)
  have hc : b.box.b ≤ W.seed := by
    rcases hC with hc|hc <;> rw [hc] <;> cases b <;> decide
  refine PoleRanks.rank P L b.box w u W.seed z t n _ hu V (fun q => Stored b.box (b.box.b+b.box.j-u) q.val (LayerCard.gate b.box (b.box.b+b.box.j-u) q.val z) z)
    (fun _ ix => discount ix)
    (fun α => layer_tests b.box α (b.box.b+b.box.j-u) z (Nat.sub_le ..) (fun q => LayerCard.gate b.box _ q z) (fun q => (min_le_left _ _).trans (LayerCard.center_le b.box _ q)) hg) clear ?_ nodeBound ?_
  · intro F m
    have h := fit F m
    exact ⟨h.1.1,h.1.2,fun e he => (h.2 e he).trans cut⟩
  · rw [dimV,volume W]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (LayerCard.debit _ _ _ _ huFull (by cases b <;> decide) hc (by cases b <;> decide))) _).trans enough
end
end Koala6971.TrimBank
end
-- Layer6971MomentLinear
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1_13_4_2 K1_13_4_2_1
open scoped BigOperators
set_option maxRecDepth 40000
theorem moment_linear (B c d : ℕ) :
    moment B c 1 d 0 = c*moment B 1 0 0 0 + moment B 0 1 0 0 + d*moment B 0 0 1 0 := by
  unfold moment jetSum
  simp only [zero_mul,one_mul,zero_add,add_zero,Finset.mul_sum,Finset.sum_add_distrib,mul_one]
theorem affine6789 (c d : ℕ) : moment 6789 c 1 d 0 = c*7471877640+11163118756200+d*21213217036380 := by
  rw [moment_linear,
    moment_eq 6789 1 0 0 0 7471877640 (by decide) (by decide +kernel),
    moment_eq 6789 0 1 0 0 11163118756200 (by decide) (by decide +kernel),
    moment_eq 6789 0 0 1 0 21213217036380 (by decide) (by decide +kernel)]
theorem affine6820 (c d : ℕ) : moment 6820 c 1 d 0 = c*7512946471+11226084124875+d*21445461275685 := by
  rw [moment_linear,
    moment_eq 6820 1 0 0 0 7512946471 (by decide) (by decide +kernel),
    moment_eq 6820 0 1 0 0 11226084124875 (by decide) (by decide +kernel),
    moment_eq 6820 0 0 1 0 21445461275685 (by decide) (by decide +kernel)]
end Koala6971.TrimBank
end
-- Layer6971Tropical
section
set_option Elab.async false
namespace Koala6971.DiscreteResultant
open Polynomial
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
def slopeValue (u v c i : ℕ) := (c + v - 1 - u*i)/v
def volumePrefix (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => volumePrefix v n + v n
theorem prefix_fin (v : ℕ → ℕ) (n : ℕ) :
    volumePrefix v n = ∑ i ∈ Finset.range n, v i := by
  induction n with
  | zero => simp [volumePrefix]
  | succ n ih => rw [volumePrefix, ih, Finset.sum_range_succ]
theorem sum_trim (v : ℕ → ℕ) (n k cap : ℕ) (hk : k≤n)
    (hv : ∀ (i : ℕ), k ≤ i → v i = 0) (value : volumePrefix v k = cap) :
    (∑ i : Fin n, v i.val) = cap := by
  rw [Fin.sum_univ_eq_sum_range, ← value, prefix_fin]
  symm
  apply Finset.sum_subset (Finset.range_mono hk)
  intro i _ hi
  exact hv i (by simpa using hi)
theorem determinant {R : Type*} [CommRing R] {N D : ℕ}
    (M : Matrix (Fin N) (Fin N) (Polynomial R)) (r c : Fin N → ℕ)
    (hm : ∀ i j, (Polynomial.X : Polynomial R)^(r i-c j) ∣ M i j)
    (hb : (∑ i, c i) + D ≤ ∑ i, r i) :
    (Polynomial.X : Polynomial R)^D ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  let a (j : Fin N) := r (σ j)-c j
  have hp : (Polynomial.X : Polynomial R)^(∑ j, a j) ∣ ∏ j, M (σ j) j := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => hm (σ j) j)
  have hs : (∑ i, r i) ≤ (∑ j, c j) + ∑ j, a j := by
    rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp [a]
    omega
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (show D ≤ ∑ j, a j by omega)).trans hp) _
end Koala6971.DiscreteResultant
end
