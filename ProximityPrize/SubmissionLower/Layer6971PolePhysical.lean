import ProximityPrize.SubmissionLower.Layer6971IndexPrefix

set_option Elab.async true
-- merged module: Layer6971PoleAmbient
section
set_option Elab.async true
namespace Koala6971.TrimBank
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open P0_9_4_1 (Column colExp colX column column_li coordinate coordinate_column column_bounds space space_bounds exponent_none)
open scoped Polynomial BigOperators
open Function
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000

def width (b : Bank) (h loss q k l : ℕ) : ℕ := P0_9_4_1.width b h q k l - loss
abbrev Columns (b : Bank) (h loss C : ℕ) :=
  Σ q : Fin (b.box.b+1), Σ k : Fin (min q.val 1150+1),
    Σ l : Fin (min (q.val-k.val) (2300-2*k.val)+1),
      Fin (width b h loss q k l) × Fin (C+1)

structure Window (b : Bank) (h : ℕ) where
  loss : ℕ
  seed : ℕ
  seedCap : seed ≤ 70000
  room : loss ≤ P0_9_4_1.rawBase b + 2300*h

variable {b : Bank} {h : ℕ} (W : Window b h)

private theorem width_restore (q k l : ℕ) :
    width b h W.loss q k l+W.loss = P0_9_4_1.width b h q k l := by
  apply Nat.sub_add_cancel
  have := W.room
  unfold P0_9_4_1.width
  rw [Nat.add_mul]
  omega

private def shiftColumn (d : ℕ) (hd : d≤W.loss) : Columns b h W.loss W.seed ↪ Column b h :=
  (Embedding.refl _).sigmaMap fun q =>
    (Embedding.refl _).sigmaMap fun k =>
      (Embedding.refl _).sigmaMap fun l =>
        ((Fin.addNatEmb d).trans (Fin.castLEEmb
          ((Nat.add_le_add_left hd _).trans_eq (width_restore W q.val k.val l.val)))).prodMap
          (Fin.castLEEmb (by have := W.seedCap; omega))
private abbrev base := shiftColumn W 0 (Nat.zero_le _)
private def trimmed : Submodule Geom PhysicalRow := Submodule.span Geom (Set.range (column ∘ base W))
private theorem occurs {F : PhysicalRow}
    (hF : F ∈ trimmed W) {e : SeedVar →₀ ℕ} {x : ℕ} (hne : (F.coeff e).coeff x ≠ 0) :
    ∃ c : Columns b h W.loss W.seed, colExp (base W c) = e ∧ colX (base W c) = x := by
  classical
  by_contra! hn
  have hle : trimmed W ≤ LinearMap.ker (coordinate e x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    change coordinate e x (column (base W c)) = 0
    rw [coordinate_column, ite_eq_right]
    exact fun hc => (hn c hc.1 hc.2).elim
  exact hne (LinearMap.mem_ker.mp (hle hF))
private theorem seed_fits (F : PhysicalRow) (hF : F ∈ trimmed W) :
    seedDegree F ≤ W.seed := by
  unfold seedDegree
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨c, hc, _⟩ := occurs W hF (x := (F.coeff m).natDegree) (by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    exact MvPolynomial.mem_support_iff.mp hm)
  rcases c with ⟨q,k,l,x,u⟩
  have hu := u.isLt
  have h0 : colExp (base W ⟨q,k,l,x,u⟩) none = u.val := by
    simp only [colExp, exponent_none]
    rfl
  rw [← hc, h0]
  omega
private theorem fits (F : PhysicalRow) (hF : F ∈ trimmed W) :
    (Caps b.box F ∧ seedDegree F≤W.seed) ∧ TrueCut h (P0_9_4_1.cut b + (b.box.b + b.box.j) * h-W.loss) F := by
  have hle : trimmed W ≤ space b h := Submodule.span_mono (by
    rintro _ ⟨c, rfl⟩
    exact ⟨base W c, rfl⟩)
  refine ⟨⟨(space_bounds b h F (hle hF)).1, seed_fits W F hF⟩, ?_⟩
  intro e he
  obtain ⟨c, hc, hx⟩ := occurs W hF (by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    exact MvPolynomial.mem_support_iff.mp he)
  rcases c with ⟨q,k,l,x,u⟩
  let shifted := shiftColumn W W.loss le_rfl ⟨q,k,l,x,u⟩
  have hw := (column_bounds shifted).2.2.2.2
  have he' : colExp shifted = e := hc
  have hx' : colX shifted = (F.coeff e).natDegree + W.loss :=
    congrArg (· + W.loss) hx
  rw [he', hx'] at hw
  omega
theorem ambient :
    ∃ V : Submodule Geom PhysicalRow, Module.Finite Geom V ∧
      (∀ F ∈ V, (Caps b.box F ∧ seedDegree F≤W.seed) ∧ TrueCut h (P0_9_4_1.cut b + (b.box.b + b.box.j) * h-W.loss) F) ∧
      Module.finrank Geom V = (W.seed+1) * jetSum b.box.b (width b h W.loss) := by
  refine ⟨trimmed W, Module.Finite.span_of_finite _ (Set.finite_range _), fits W, ?_⟩
  rw [trimmed, finrank_span_eq_card ((column_li b h).comp _ (base W).injective)]
  simp only [Columns, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_comm _ (W.seed+1)]
  unfold jetSum
  simp only [Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
end
end Koala6971.TrimBank
#print axioms Koala6971.TrimBank.ambient

end

-- merged module: Layer6971PolePhysical
section
set_option Elab.async true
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

theorem physical {Γ s} (b : Bank) (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (W : Window b P.H.natDegree) (u t n : ℕ) (hu : u≤b.box.b+b.box.j)
    (hC : W.seed=24400 ∨ W.seed=35200)
    (cut : P0_9_4_1.cut b+(b.box.b+b.box.j)*P.H.natDegree-W.loss ≤
      t+(b.box.b+b.box.j-u)*P.H.natDegree)
    (enough : n + 262144*((W.seed+1)*b.nodeRank) + P.H.natDegree*actualDebit b.box u W.seed ≤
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
  refine PoleRanks.rank P L b.box w u W.seed t n _ hu V (fun q => SmallerTests b.box u q.val)
    (fun α => reduced_tests b.box α u) clear ?_ nodeBound ?_
  · intro F m
    have h := fit F m
    exact ⟨h.1.1,h.1.2,fun e he => (h.2 e he).trans cut⟩
  · rw [dimV,volume W,simple_debit_eq]
    exact enough
end
end Koala6971.TrimBank
#print axioms Koala6971.TrimBank.physical

end
