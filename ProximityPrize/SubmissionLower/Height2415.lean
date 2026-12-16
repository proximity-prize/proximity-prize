import ProximityPrize.SubmissionLower.Finish14Joint
import ProximityPrize.SubmissionLower.Cover87

-- Local specialization of the FrontBranch3 column and Card85 and TrimBankCore window proofs for the two physical multiplicities.
section PhysicalColumns6991
set_option autoImplicit true
set_option maxHeartbeats 2400000
section
namespace Column6991
open K1_13_4_2 (Bank)
def cut : Bank → ℕ
  | .first => Bank.first.cut
  | .second => Bank.second.cut
theorem cut_large (b : Bank) : 131071 * b.box.b ≤ cut b + 1 := by
  cases b <;> decide
def rawBase (b : Bank) : ℕ := cut b + 1 - 131071 * b.box.b
def width (b : Bank) (h q k l : ℕ) : ℕ :=
  rawBase b + 131071 * (b.box.b - q) + (l + 2 * k) + (2300 + (b.box.b - q)) * h
end Column6991
end
section
namespace Column6991
open K1 K1_13 K1_13_4 K1_13_4_2
open K1_13_4_2_1 (box_index jetSum)
open scoped BigOperators Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev Column (b : Bank) (h : ℕ) :=
  Σ q : Fin (b.box.b + 1), Σ k : Fin (min q.val 1150 + 1),
    Σ l : Fin (min (q.val - k.val) (2300 - 2 * k.val) + 1),
      Fin (width b h q.val k.val l.val) × Fin 70001
private def exponent (u i l k : ℕ) : SeedVar →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => j.elim u (![i, l, k] ·))
@[simp] theorem exponent_none (u i l k : ℕ) : exponent u i l k none = u := by
  simp [exponent]
@[simp] private theorem exponent_zero (u i l k : ℕ) : exponent u i l k (some 0) = i := by
  simp [exponent]
@[simp] private theorem exponent_one (u i l k : ℕ) : exponent u i l k (some 1) = l := by
  simp [exponent]
@[simp] private theorem exponent_two (u i l k : ℕ) : exponent u i l k (some 2) = k := by
  simp [exponent]
def colExp {b : Bank} {h : ℕ} (c : Column b h) : SeedVar →₀ ℕ :=
  exponent c.2.2.2.2.val (c.1.val - c.2.1.val - c.2.2.1.val) c.2.2.1.val c.2.1.val
def colX {b : Bank} {h : ℕ} (c : Column b h) : ℕ := c.2.2.2.1.val
private theorem column_injective (b : Bank) (h : ℕ) :
    Function.Injective (fun c : Column b h => (colExp c, colX c)) := by
  rintro ⟨q,k,l,x,u⟩ ⟨q',k',l',x',u'⟩ he
  have he₀ := congrArg (fun p : (SeedVar →₀ ℕ) × ℕ => p.1 (some 0)) he
  have he₁ := congrArg (fun p : (SeedVar →₀ ℕ) × ℕ => p.1 (some 1)) he
  have he₂ := congrArg (fun p : (SeedVar →₀ ℕ) × ℕ => p.1 (some 2)) he
  have heu := congrArg (fun p : (SeedVar →₀ ℕ) × ℕ => p.1 none) he
  have hex := congrArg Prod.snd he
  simp only [colExp, colX, exponent_zero, exponent_one, exponent_two, exponent_none] at *
  have hk := k.isLt
  have hl := l.isLt
  have hk' := k'.isLt
  have hl' := l'.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at hk hl hk' hl'
  have hq : q = q' := Fin.ext (by omega)
  subst q'
  have hkk : k = k' := Fin.ext he₂
  subst k'
  have hll : l = l' := Fin.ext he₁
  subst l'
  have hxx : x = x' := Fin.ext hex
  have huu : u = u' := Fin.ext heu
  subst x'
  subst u'
  rfl
def coordinate (e : SeedVar →₀ ℕ) (x : ℕ) : PhysicalRow →ₗ[Geom] Geom :=
  (Polynomial.lcoeff Geom x).comp ((MvPolynomial.lcoeff (Polynomial Geom) e).restrictScalars Geom)
def column {b : Bank} {h : ℕ} (c : Column b h) : PhysicalRow :=
  MvPolynomial.monomial (colExp c) (Polynomial.monomial (colX c) 1)
theorem coordinate_column {b : Bank} {h : ℕ} (c : Column b h)
    (e : SeedVar →₀ ℕ) (x : ℕ) :
    coordinate e x (column c) = if colExp c = e ∧ colX c = x then 1 else 0 := by
  classical
  change ((column c).coeff e).coeff x = _
  by_cases he : colExp c = e <;> simp [column, he, Polynomial.coeff_monomial, Finsupp.single_apply]
theorem column_li (b : Bank) (h : ℕ) :
    LinearIndependent Geom (column (b := b) (h := h)) := by
  classical
  let L : PhysicalRow →ₗ[Geom] (Column b h → Geom) :=
    LinearMap.pi (fun c : Column b h => coordinate (colExp c) (colX c))
  apply LinearIndependent.of_comp L
  have he : L ∘ column = (Pi.basisFun Geom (Column b h) : Column b h → Column b h → Geom) := by
    funext c d
    rw [Function.comp_apply, Pi.basisFun_apply, Pi.single_apply]
    change coordinate (colExp d) (colX d) (column c) = _
    simp only [coordinate_column, ← Prod.mk.injEq, (column_injective b h).eq_iff, eq_comm]
  rw [he]
  exact (Pi.basisFun Geom (Column b h)).linearIndependent
def space (b : Bank) (h : ℕ) : Submodule Geom PhysicalRow :=
  Submodule.span Geom (Set.range (column (b := b) (h := h)))
private theorem occurs_in_column {b : Bank} {h : ℕ} {F : PhysicalRow}
    (hF : F ∈ space b h) {e : SeedVar →₀ ℕ} {x : ℕ} (hne : (F.coeff e).coeff x ≠ 0) :
    ∃ c : Column b h, colExp c = e ∧ colX c = x := by
  classical
  by_contra! hn
  have hle : space b h ≤ LinearMap.ker (coordinate e x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    change coordinate e x (column c) = 0
    rw [coordinate_column, ite_eq_right]
    exact fun hc => (hn c hc.1 hc.2).elim
  exact hne (LinearMap.mem_ker.mp (hle hF))
theorem column_bounds {b : Bank} {h : ℕ} (c : Column b h) :
    let e := colExp c
    Finsupp.weight (fun i : SeedVar => i.elim 0 (fun _ => 1)) e ≤ b.box.b ∧
    Finsupp.weight (fun i : SeedVar => i.elim 0 Fin.val) e ≤ b.box.j ∧
    e (some 2) ≤ b.box.t ∧ e none ≤ 70000 ∧
    colX c + e.sum (fun i n => i.elim 0 (fun j => (131071 + h - j.val) * n)) ≤
      cut b + (b.box.b + b.box.j) * h := by
  rcases c with ⟨q,k,l,x,u⟩
  have hq := q.isLt
  have hk := k.isLt
  have hl := l.isLt
  have hx := x.isLt
  have hu := u.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at hq hk hl
  have hs : q.val - k.val - l.val + l.val + k.val = q.val := by omega
  have hi : l.val + 2 * k.val ≤ 2300 := by omega
  have hraw : rawBase b + 131071 * b.box.b = cut b + 1 := by
    unfold rawBase
    have := cut_large b
    omega
  have hcredit : (2300 + (b.box.b - q.val)) * h + h * q.val = (b.box.b + 2300) * h := by
    rw [mul_comm h q.val, ← Nat.add_mul]
    congr 1
    omega
  have hweight :
      (131071 + h - 0) * (q.val - k.val - l.val) +
        (131071 + h - 1) * l.val + (131071 + h - 2) * k.val + (l.val + 2 * k.val) =
      131071 * q.val + h * q.val := by
    have h₁ : 131071 + h - 1 + 1 = 131071 + h := by omega
    have h₂ : 131071 + h - 2 + 2 = 131071 + h := by omega
    calc
      _ = (131071 + h) * (q.val - k.val - l.val) +
          (131071 + h - 1 + 1) * l.val + (131071 + h - 2 + 2) * k.val := by
        simp only [Nat.sub_zero]
        ring
      _ = _ := by rw [h₁, h₂, ← Nat.mul_add, ← Nat.mul_add, hs, Nat.add_mul]
  have hsum :
      (exponent u.val (q.val - k.val - l.val) l.val k.val).sum
        (fun i n => i.elim 0 (fun j => (131071 + h - j.val) * n)) =
      (131071 + h - 0) * (q.val - k.val - l.val) +
        (131071 + h - 1) * l.val + (131071 + h - 2) * k.val := by
    rw [Finsupp.sum_fintype _ _ (fun i => by cases i <;> simp),
      Fintype.sum_option, Fin.sum_univ_three]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option, Fin.sum_univ_succ,
      colExp, smul_eq_mul, ← Nat.add_assoc, hs] using hq
  · simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option, Fin.sum_univ_succ,
      colExp, smul_eq_mul, Nat.mul_comm] using hi
  · simpa [colExp] using hk.2
  · simpa [colExp] using Nat.le_of_lt_succ hu
  · change x.val + (exponent u.val (q.val - k.val - l.val) l.val k.val).sum
      (fun i n => i.elim 0 (fun j => (131071 + h - j.val) * n)) ≤
        cut b + (b.box.b + b.box.j) * h
    rw [hsum, box_index]
    change x.val < width b h q.val k.val l.val at hx
    unfold width at hx
    omega
theorem space_bounds (b : Bank) (h : ℕ) (F : PhysicalRow) (hF : F ∈ space b h) :
    Caps b.box F ∧ TrueCut h (cut b + (b.box.b + b.box.j) * h) F := by
  have he (e : SeedVar →₀ ℕ) (hm : e ∈ F.support) :
      ∃ c : Column b h, colExp c = e ∧ colX c = (F.coeff e).natDegree := by
    exact occurs_in_column hF (by
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      exact MvPolynomial.mem_support_iff.mp hm)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · apply Finset.sup_le
    intro e hm
    obtain ⟨c, rfl, _⟩ := he e hm
    exact (column_bounds c).1
  · apply Finset.sup_le
    intro e hm
    obtain ⟨c, rfl, _⟩ := he e hm
    exact (column_bounds c).2.1
  · apply MvPolynomial.degreeOf_le_iff.mpr
    intro e hm
    obtain ⟨c, rfl, _⟩ := he e hm
    exact (column_bounds c).2.2.1
  · apply MvPolynomial.degreeOf_le_iff.mpr
    intro e hm
    obtain ⟨c, rfl, _⟩ := he e hm
    exact (column_bounds c).2.2.2.1
  · intro e hm
    obtain ⟨c, rfl, hx⟩ := he e hm
    rw [← hx]
    exact (column_bounds c).2.2.2.2
end
end Column6991
end
-- Layer6971PoleAmbient
set_option autoImplicit false
section
set_option Elab.async false
namespace Koala6971.TrimWindow6991
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open Column6991 (Column colExp colX column column_li coordinate coordinate_column column_bounds space space_bounds exponent_none)
open scoped Polynomial BigOperators
open Function
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
def width (b : Bank) (h loss q k l : ℕ) : ℕ := Column6991.width b h q k l - loss
abbrev Columns (b : Bank) (h loss C : ℕ) :=
  Σ q : Fin (b.box.b+1), Σ k : Fin (min q.val 1150+1),
    Σ l : Fin (min (q.val-k.val) (2300-2*k.val)+1),
      Fin (width b h loss q k l) × Fin (C+1)
structure Window (b : Bank) (h : ℕ) where
  loss : ℕ
  seed : ℕ
  seedCap : seed ≤ 70000
  room : loss ≤ Column6991.rawBase b + 2300*h
variable {b : Bank} {h : ℕ} (W : Window b h)
private theorem width_restore (q k l : ℕ) :
    width b h W.loss q k l+W.loss = Column6991.width b h q k l := by
  apply Nat.sub_add_cancel
  have := W.room
  unfold Column6991.width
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
    (Caps b.box F ∧ seedDegree F≤W.seed) ∧ TrueCut h (Column6991.cut b + (b.box.b + b.box.j) * h-W.loss) F := by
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
      (∀ F ∈ V, (Caps b.box F ∧ seedDegree F≤W.seed) ∧ TrueCut h (Column6991.cut b + (b.box.b + b.box.j) * h-W.loss) F) ∧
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
end Koala6971.TrimWindow6991
end
-- Layer6971PolePhysical
set_option autoImplicit false
section
set_option Elab.async false
namespace Koala6971.TrimWindow6991
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
theorem volume {b h} (W : Window b h) :
    jetSum b.box.b (width b h W.loss) =
      moment b.box.b (Column6991.rawBase b+2300*h-W.loss) 1 (131071+h) 0 := by
  unfold moment
  congr 1
  funext q k l
  have hw := W.room
  unfold width Column6991.width
  simp only [Nat.add_mul,Nat.zero_mul,Nat.one_mul,Nat.add_zero]
  rw [Nat.mul_comm h (b.box.b-q)]
  omega
end
end Koala6971.TrimWindow6991
end
-- Layer6971LayerPhysical
section
set_option Elab.async false
namespace Koala6971.TrimWindow6991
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
    (cut : Column6991.cut b+(b.box.b+b.box.j)*P.H.natDegree-W.loss ≤
      t+(b.box.b+b.box.j-u)*P.H.natDegree)
    (enough : n + 262144*((W.seed+1)*newNodeRank b) + P.H.natDegree*LayerCard.cost b.box u W.seed z ≤
       (W.seed+1)*moment b.box.b (Column6991.rawBase b+2300*P.H.natDegree-W.loss) 1 (131071+P.H.natDegree) 0) :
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
end Koala6971.TrimWindow6991
end

end PhysicalColumns6991

/-! For agreement 179526 use the two sharp physical cuts at height 2392.
The row and column potentials all use the original ray 7176 i + 48457 t.
A lower requested order leaves more height for the middle window. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace Koala6980.Height2415

section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7176 48457 3240035 i
private def rightHeight (i:ℕ):=slopeValue 7176 48457 936284 i
private def rowHeight (i:ℕ):=slopeValue 7176 48457 4176319 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3240035 ≤ 7176*i + 48457*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:936284 ≤ 7176*j + 48457*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10300,leftHeight i.val) = 15352:=
  sum_trim _ _ 452 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 14200,rightHeight i.val) = 1335:=
  sum_trim _ _ 131 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10300 + 14200),rowHeight i.val) = 25415:=
  sum_trim _ _ 582 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7176 * i + 48457 * l < 3240035 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7176 * i + 48457 * l < 936284 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 8728 ∣ Polynomial.resultant F G 10300 14200:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10300) (n:=14200))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants


namespace Main88_1
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7176 48457 3240035 i
private def rightHeight (i:ℕ):=slopeValue 7176 48457 1225227 i
private def rowHeight (i:ℕ):=slopeValue 7176 48457 4465262 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3240035 ≤ 7176*i + 48457*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:1225227 ≤ 7176*j + 48457*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10300,leftHeight i.val) = 15352:=
  sum_trim _ _ 452 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 14200,rightHeight i.val) = 2255:=
  sum_trim _ _ 171 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10300 + 14200),rowHeight i.val) = 29028:=
  sum_trim _ _ 623 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7176 * i + 48457 * l < 3240035 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7176 * i + 48457 * l < 1225227 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 11421 ∣ Polynomial.resultant F G 10300 14200:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10300) (n:=14200))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants


end Main88_1

namespace Main88_2
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7176 48457 3240035 i
private def rightHeight (i:ℕ):=slopeValue 7176 48457 1300081 i
private def rowHeight (i:ℕ):=slopeValue 7176 48457 4540116 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3240035 ≤ 7176*i + 48457*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:1300081 ≤ 7176*j + 48457*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10300,leftHeight i.val) = 15352:=
  sum_trim _ _ 452 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 14200,rightHeight i.val) = 2535:=
  sum_trim _ _ 182 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10300 + 14200),rowHeight i.val) = 30003:=
  sum_trim _ _ 633 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7176 * i + 48457 * l < 3240035 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7176 * i + 48457 * l < 1300081 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 12116 ∣ Polynomial.resultant F G 10300 14200:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10300) (n:=14200))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants


end Main88_2

namespace Main88_3
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7176 48457 3240035 i
private def rightHeight (i:ℕ):=slopeValue 7176 48457 1326793 i
private def rowHeight (i:ℕ):=slopeValue 7176 48457 4566828 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3240035 ≤ 7176*i + 48457*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:1326793 ≤ 7176*j + 48457*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10300,leftHeight i.val) = 15352:=
  sum_trim _ _ 452 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 14200,rightHeight i.val) = 2639:=
  sum_trim _ _ 185 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10300 + 14200),rowHeight i.val) = 30355:=
  sum_trim _ _ 637 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7176 * i + 48457 * l < 3240035 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7176 * i + 48457 * l < 1326793 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 12364 ∣ Polynomial.resultant F G 10300 14200:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10300) (n:=14200))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants


end Main88_3

namespace Main88_4
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7176 48457 3240035 i
private def rightHeight (i:ℕ):=slopeValue 7176 48457 1159432 i
private def rowHeight (i:ℕ):=slopeValue 7176 48457 4399467 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3240035 ≤ 7176*i + 48457*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:1159432 ≤ 7176*j + 48457*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10300,leftHeight i.val) = 15352:=
  sum_trim _ _ 452 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 14200,rightHeight i.val) = 2028:=
  sum_trim _ _ 162 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10300 + 14200),rowHeight i.val) = 28184:=
  sum_trim _ _ 614 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7176 * i + 48457 * l < 3240035 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7176 * i + 48457 * l < 1159432 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 10804 ∣ Polynomial.resultant F G 10300 14200:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10300) (n:=14200))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants


end Main88_4

private theorem shiftCut6991 (x y n : ℕ) (hy : y ≤ x) : x + n - (x - y) ≤ y + n := by omega

section Banks2415
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open Koala6971.TrimWindow6991
open Koala6971.TrimBank (layerFee6789 layerFee6820 affine6789 affine6820)

private theorem firstLayer2415 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2392) :
    Low6969Fat.HasRank27 w P L (Bank.first).box 897980485 1:=by
  let h:=P.H.natDegree
  let loss:=898943945 - 897980485
  have room:loss ≤ Column6991.rawBase .first + 2300 * h:=by
    change 898943945 - 897980485 ≤ 9102927 + 2300 * h
    omega
  let W:Window .first h:= ⟨loss,10300,by decide,room⟩
  have rwBase:Column6991.rawBase .first + 2300 * h - W.loss = 8139467 + 2300 * h:=by
    change 9102927 + 2300 * h - (898943945 - 897980485) = _
    omega
  apply layer_physical .first w P L W 0 897980485 1 0 (by decide) (by decide) (by rfl)
  · exact shiftCut6991 898943945 897980485 (9089 * h) (by decide)
  · change 1 + 262144 * ((10300 + 1) * 10799701022121) + h * Koala6971.LayerCard.cost (Bank.first).box 0 10300 0 ≤
      (10300 + 1) * moment 6789 (Column6991.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6789,affine6789]
    change h ≤ 2392 at hh
    omega

private theorem secondLayer2415 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2392) :
    Low6969Fat.HasRank27 w P L (Bank.second).box 903874756 287407096794328485001:=by
  let h:=P.H.natDegree
  let loss:=905525606 - 903874756
  have room:loss ≤ Column6991.rawBase .second + 2300 * h:=by
    change 905525606 - 903874756 ≤ 11621387 + 2300 * h
    omega
  let W:Window .second h:= ⟨loss,14200,by decide,room⟩
  have rwBase:Column6991.rawBase .second + 2300 * h - W.loss = 9970537 + 2300 * h:=by
    change 11621387 + 2300 * h - (905525606 - 903874756) = _
    omega
  apply layer_physical .second w P L W 0 903874756 287407096794328485001 0 (by decide) (by decide) (by rfl)
  · exact shiftCut6991 905525606 903874756 (9120 * h) (by decide)
  · change 287407096794328485001 + 262144 * ((14200 + 1) * 10902608280594) + h * Koala6971.LayerCard.cost (Bank.second).box 0 14200 0 ≤
      (14200 + 1) * moment 6820 (Column6991.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h ≤ 2392 at hh
    omega

private def cfg2415:Koala6971.HeightFactors.Profile:=
  ⟨2392,903874756,287407096794328485001,0,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩


namespace Main88_1
private theorem secondLayer2415 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2392) :
    Low6969Fat.HasRank27 w P L (Bank.second).box 903585813 256579365558959980681:=by
  let h:=P.H.natDegree
  let loss:=905525606 - 903585813
  have room:loss ≤ Column6991.rawBase .second + 2300 * h:=by
    change 905525606 - 903585813 ≤ 11621387 + 2300 * h
    omega
  let W:Window .second h:= ⟨loss,14200,by decide,room⟩
  have rwBase:Column6991.rawBase .second + 2300 * h - W.loss = 9681594 + 2300 * h:=by
    change 11621387 + 2300 * h - (905525606 - 903585813) = _
    omega
  apply layer_physical .second w P L W 0 903585813 256579365558959980681 0 (by decide) (by decide) (by rfl)
  · exact shiftCut6991 905525606 903585813 (9120 * h) (by decide)
  · change 256579365558959980681 + 262144 * ((14200 + 1) * 10902608280594) + h * Koala6971.LayerCard.cost (Bank.second).box 0 14200 0 ≤
      (14200 + 1) * moment 6820 (Column6991.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h ≤ 2392 at hh
    omega

private def cfg2415:Koala6971.HeightFactors.Profile:=
  ⟨2392,903585813,256579365558959980681,1,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩


end Main88_1

namespace Main88_2
private theorem secondLayer2415 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2392) :
    Low6969Fat.HasRank27 w P L (Bank.second).box 903510959 248593148491542109321:=by
  let h:=P.H.natDegree
  let loss:=905525606 - 903510959
  have room:loss ≤ Column6991.rawBase .second + 2300 * h:=by
    change 905525606 - 903510959 ≤ 11621387 + 2300 * h
    omega
  let W:Window .second h:= ⟨loss,14200,by decide,room⟩
  have rwBase:Column6991.rawBase .second + 2300 * h - W.loss = 9606740 + 2300 * h:=by
    change 11621387 + 2300 * h - (905525606 - 903510959) = _
    omega
  apply layer_physical .second w P L W 0 903510959 248593148491542109321 0 (by decide) (by decide) (by rfl)
  · exact shiftCut6991 905525606 903510959 (9120 * h) (by decide)
  · change 248593148491542109321 + 262144 * ((14200 + 1) * 10902608280594) + h * Koala6971.LayerCard.cost (Bank.second).box 0 14200 0 ≤
      (14200 + 1) * moment 6820 (Column6991.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h ≤ 2392 at hh
    omega

private def cfg2415:Koala6971.HeightFactors.Profile:=
  ⟨2392,903510959,248593148491542109321,2,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩


end Main88_2

namespace Main88_3
private theorem secondLayer2415 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2392) :
    Low6969Fat.HasRank27 w P L (Bank.second).box 903484247 245743204679036056201:=by
  let h:=P.H.natDegree
  let loss:=905525606 - 903484247
  have room:loss ≤ Column6991.rawBase .second + 2300 * h:=by
    change 905525606 - 903484247 ≤ 11621387 + 2300 * h
    omega
  let W:Window .second h:= ⟨loss,14200,by decide,room⟩
  have rwBase:Column6991.rawBase .second + 2300 * h - W.loss = 9580028 + 2300 * h:=by
    change 11621387 + 2300 * h - (905525606 - 903484247) = _
    omega
  apply layer_physical .second w P L W 0 903484247 245743204679036056201 0 (by decide) (by decide) (by rfl)
  · exact shiftCut6991 905525606 903484247 (9120 * h) (by decide)
  · change 245743204679036056201 + 262144 * ((14200 + 1) * 10902608280594) + h * Koala6971.LayerCard.cost (Bank.second).box 0 14200 0 ≤
      (14200 + 1) * moment 6820 (Column6991.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h ≤ 2392 at hh
    omega

private def cfg2415:Koala6971.HeightFactors.Profile:=
  ⟨2392,903484247,245743204679036056201,3,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩


end Main88_3

namespace Main88_4
private theorem secondLayer2415 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2392) :
    Low6969Fat.HasRank27 w P L (Bank.second).box 903651608 263599158442732811401:=by
  let h:=P.H.natDegree
  let loss:=905525606 - 903651608
  have room:loss ≤ Column6991.rawBase .second + 2300 * h:=by
    change 905525606 - 903651608 ≤ 11621387 + 2300 * h
    omega
  let W:Window .second h:= ⟨loss,14200,by decide,room⟩
  have rwBase:Column6991.rawBase .second + 2300 * h - W.loss = 9747389 + 2300 * h:=by
    change 11621387 + 2300 * h - (905525606 - 903651608) = _
    omega
  apply layer_physical .second w P L W 0 903651608 263599158442732811401 0 (by decide) (by decide) (by rfl)
  · exact shiftCut6991 905525606 903651608 (9120 * h) (by decide)
  · change 263599158442732811401 + 262144 * ((14200 + 1) * 10902608280594) + h * Koala6971.LayerCard.cost (Bank.second).box 0 14200 0 ≤
      (14200 + 1) * moment 6820 (Column6991.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h ≤ 2392 at hh
    omega

private def cfg2415:Koala6971.HeightFactors.Profile:=
  ⟨2392,903651608,263599158442732811401,4,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩


end Main88_4

end
end Banks2415
section ContactElimRay80
noncomputable section
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair toGeneric
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6971.HeightContact (seed_motion)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

private def weightAt80 (cap:ℕ) (a:SeedVar →₀ ℕ):ℕ:=
  (3 * cap) * a none + 48457 * a.some.degree

private theorem weightAt80_add (cap:ℕ) (a b:SeedVar →₀ ℕ) :
    weightAt80 cap (a + b) = weightAt80 cap a + weightAt80 cap b:=by
  have hd: (a + b).some.degree = a.some.degree + b.some.degree:=by
    change ((a + b).some.sum fun _ n => n) = (a.some.sum fun _ n => n) + (b.some.sum fun _ n => n)
    have hs: (a + b).some = a.some + b.some:=by ext i; rfl
    rw [hs,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  unfold weightAt80
  rw [Finsupp.add_apply,hd,Nat.mul_add,Nat.mul_add]
  omega

private theorem weightAt80_le_71 (cap:ℕ) (a:SeedVar →₀ ℕ) :
    weightAt80 cap a ≤ Koala6971.HeightContact.weightAt cap a:=by
  change (3 * cap) * a none + 48457 * a.some.degree ≤ (3 * cap) * a none + 48651 * a.some.degree
  omega

private def OrderAtHeight80 (cap:ℕ) (F:GenericRow) (z:GenericX) (y:Fin 3 → GenericX) (d:ℕ):Prop:=
  ∀ a ∈ (K1_13_4.translate (atPoint z y) F).support,d ≤ weightAt80 cap a

private theorem orderAtHeight80_iff_coeff {cap d:ℕ} {F:GenericRow} {z:GenericX}
    {y:Fin 3 → GenericX} :
    OrderAtHeight80 cap F z y d ↔
      ∀ a,weightAt80 cap a < d → (K1_13_4.translate (atPoint z y) F).coeff a = 0:=by
  constructor
  · intro h a ha
    by_contra hne
    exact (Nat.not_lt_of_ge (h a (MvPolynomial.mem_support_iff.mpr hne))) ha
  · intro h a ha
    by_contra! hlt
    exact (MvPolynomial.mem_support_iff.mp ha) (h a hlt)

private theorem mixedHasse_order80 {cap d:ℕ} {F:PhysicalRow} {z:GenericX}
    {y:Fin 3 → GenericX} (a:SeedVar →₀ ℕ)
    (hF:OrderAtHeight80 cap (K1_13_4.toGeneric F) z y (d + weightAt80 cap a)) :
    OrderAtHeight80 cap (K1_13_4.toGeneric (mixedHasse a F)) z y d:=by
  apply orderAtHeight80_iff_coeff.mpr
  intro b hb
  have hlt:weightAt80 cap (a + b) < d + weightAt80 cap a:=by rw [weightAt80_add]; omega
  have hz:=orderAtHeight80_iff_coeff.mp hF _ hlt
  rw [← partial_eq_mixedHasse,K1_13_4.toGeneric,map_partial,translate_partial]
  exact coeff_partial_eq_zero _ _ _ hz

private def Bounded80L (F:Polynomial (Polynomial Geom)) (b:ℕ):Prop:=
  ∀ j,(F.coeff j).natDegree ≤ b + 48457 * j

private theorem bounded80L_mul {F G:Polynomial (Polynomial Geom)} {a b:ℕ}
    (hF:Bounded80L F a) (hG:Bounded80L G b):Bounded80L (F * G) (a + b):=by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum,Nat.mul_add]
  omega

private theorem bounded80L_C (f:Polynomial Geom) {a:ℕ} (hf:f.natDegree ≤ a) :
    Bounded80L (Polynomial.C f) a:=by
  intro j
  by_cases h:j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C,h]

private theorem bounded80L_prod {ι:Type*} (A:Finset ι)
    (f:ι → Polynomial (Polynomial Geom)) (b:ι → ℕ) (hf: ∀ i ∈ A,Bounded80L (f i) (b i)) :
    Bounded80L (∏ i ∈ A,f i) (∑ i ∈ A,b i):=by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded80L_C (1:Polynomial Geom) (a:=0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact bounded80L_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded80L_pow {f:Polynomial (Polynomial Geom)} {b:ℕ}
    (hf:Bounded80L f b) (n:ℕ):Bounded80L (f ^ n) (b * n):=by
  induction n with
  | zero => simpa using bounded80L_C (1:Polynomial Geom) (a:=0) (by simp)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact bounded80L_mul ih hf

private theorem line_degree_80L (Q:Row 3) (T U:Polynomial Geom) (t:ℕ)
    (hQ:RawCut t Q) (hT:T.natDegree ≤ 131071) (hU:U.natDegree ≤ 179528)
    (j:ℕ): ((line Q T U).coeff j).natDegree ≤ t + 48457 * j:=by
  let b (i:Fin 3):ℕ:=131071 - i.val
  let F (i:Fin 3):Polynomial (Polynomial Geom):=
    Polynomial.C (K1_13.jet T i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i:Fin 3):Bounded80L (F i) (b i):=by
    intro k
    have ht: (K1_13.jet T i).natDegree ≤ b i:=
      (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
    have hu: (K1_13.jet U i).natDegree ≤ b i + 48457:=by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi:=i.isLt
      change 179528 - i.val ≤ (131071 - i.val) + 48457
      omega
    change ((F i).coeff k).natDegree ≤ b i + 48457 * k
    rw [show F i = _ from rfl,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
    by_cases h0:k = 0
    · simpa [h0] using ht
    · by_cases h1:k = 1
      · simpa [h1] using hu
      · simp [h0,h1]
  unfold line
  rw [MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hterm:=bounded80L_mul (bounded80L_C (Q.coeff a) le_rfl)
    (bounded80L_prod a.support (fun i => F i ^ a i) (fun i => b i * a i)
      (fun i _ => bounded80L_pow (hF i) (a i))) j
  exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)

private theorem raw_locator_order_80L (mult : ℕ) (w:I → K) (H res T:Polynomial Geom) (t k:ℕ) (Q:Row 3)
    (hT:T.natDegree ≤ 131071)
    (hhits: ∃ A:Finset I,179526 ≤ A.card ∧
      ∀ i ∈ A,(H * T + res).eval (embed (node i)) = embed (w i))
    (hc:RawContact mult w H res Q) (hQ:RawCut t Q)
    (hcut:t + 48457 * k < mult * 179526) :
    LowerOrder (MvPolynomial.map inclX Q) (trajectory T) (k + 1):=by
  classical
  obtain ⟨B,hB,hhits⟩:=hhits
  obtain ⟨A,hAB,hA⟩:=Finset.exists_subset_card_eq hB
  let x (i:I):=embed (node i)
  have ho:OrderAt Q T (k + 1):=by
    apply order_of_locator_lines Q T (locator x A) (locator_monic x A).ne_zero
    intro V hV j hj
    let L:=locator x A
    let U:=L * V
    have hU:U.natDegree ≤ 179528:=
      natDegree_mul_le.trans (by rw [locator_natDegree,hA]; omega)
    have hcontact (i:I) (hi:i ∈ A) (c:Geom) :
        (Polynomial.X - C (x i)) ^ mult ∣ (line Q T U).eval (C c):=by
      rw [eval_line]
      apply hc i
      have hL:L.eval (x i) = 0:=locator_eval_zero x A i hi
      have hU0:U.eval (x i) = 0:=by simp [U,hL]
      have ht: (T + c • U).eval (x i) = T.eval (x i):=by simp [eval_smul,hU0]
      change (H * (T + c • U) + res).eval (x i) = _
      rw [eval_add,eval_mul,ht,← eval_mul,← eval_add]
      exact hhits i (hAB hi)
    have hx:Function.Injective x:=
      (RingHom.injective embed).comp IRSProfile.domain.injective
    apply K1_11.eq_zero_of_many_contacts A x hx mult
    · exact fun i hi => coeff_contact _ _ _ (hcontact i hi) j
    · rw [hA]
      exact (line_degree_80L Q T U t hQ hT hU j).trans_lt (by omega)
  intro a
  rw [translate_map]
  intro ha
  exact ho a (MvPolynomial.support_map_subset _ _ ha)

private theorem source_order_80L {cap:ℕ} {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P)
    {box t F} (hF:Source w P L box t F) {γ} (hγ:γ ∈ Γ)
    (hh:P.H.natDegree ≤ cap) {d:ℕ} (hd:t + d ≤ physicalMultiplicity box * 179526) :
    OrderAtHeight80 cap (K1_13_4.toGeneric F) (inclConst (P.z γ)) (trajectory (extend (s γ))) d:=by
  set z:=inclConst (P.z γ)
  set y:=trajectory (extend (s γ))
  apply orderAtHeight80_iff_coeff.mpr
  intro m hm
  let a:SeedVar →₀ ℕ:=Finsupp.single none (m none)
  let b:SeedVar →₀ ℕ:=m.some.optionElim 0
  have hab:a + b = m:=by
    ext i; cases i <;> simp [a,b]
  have hdis: ∀ i,i ∉ a.support ∨ i ∉ b.support:=by
    intro i; cases i <;> simp [a,b,Finsupp.mem_support_iff]
  have hlt:t + (3 * cap) * m none + 48457 * m.some.degree < physicalMultiplicity box * 179526:=by
    change (3 * cap) * m none + 48457 * m.some.degree < d at hm
    omega
  have hD:=seed_motion w P L hh box t F hF (m none)
  let res:=residueAt L.numerator L.denominator (P.z γ)
  obtain ⟨Q,hQ,hrestore⟩:=K1_13_4_3_2.proof w Γ s P L _ _ _ hD γ hγ
  obtain ⟨T,hT,hST⟩:=L.quotient γ hγ
  change extend (s γ) = P.H * T + res at hST
  obtain ⟨A,hA,hhits⟩:=hw γ hγ
  have hhit: ∃ B:Finset I,179526 ≤ B.card ∧
      ∀ i ∈ B,(P.H * T + res).eval (embed (node i)) = embed (w i):=by
    refine ⟨A,hA,fun i hi => ?_⟩
    rw [← hST,extend,Polynomial.eval_map,Polynomial.eval₂_at_apply,hhits i hi]
  have hcontact:=rawContact_of_restore (physicalMultiplicity box) w P.H res (P.z γ) (box.b + box.j) _ Q
    P.nodes hD.2.2.1 hrestore
  have ho_raw:=raw_locator_order_80L (physicalMultiplicity box) w P.H res T _ m.some.degree Q hT hhit hcontact hQ hlt
  have ho:LowerOrder (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) y (m.some.degree + 1):=by
    rw [show y = trajectory (P.H * T + res) by rw [← hST]]
    exact trueOrder_of_raw P.H res T (P.z γ) (box.b + box.j) (m.some.degree + 1) _ Q
      P.monic.ne_zero hrestore ho_raw
  have hc:=coeff_eq_zero_of_lowerOrder ho m.some (Nat.lt_succ_self _)
  change (K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F)))).coeff m.some = 0 at hc
  have hmap :
      K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) =
        MvPolynomial.C (inclX (P.H ^ (3 * m none))) *
          K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (mixedHasse a F))):=by
    simp [clearedSeed,K1_13_4.toGeneric,a,atSeed,K1_13_4.translate]
  rw [hmap,MvPolynomial.coeff_C_mul] at hc
  have hn:inclX (P.H ^ (3 * m none)) ≠ 0:=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericX)).mpr (pow_ne_zero _ P.monic.ne_zero)
  have hcoef:= (mul_eq_zero.mp hc).resolve_left hn
  rw [translate_atSeed,coeff_atSeed_zero,← partial_eq_mixedHasse,K1_13_4.toGeneric,map_partial,
    translate_partial] at hcoef
  change (hasse a (K1_13_4.translate (atPoint z y) (K1_13_4.toGeneric F))).coeff b = 0 at hcoef
  rw [coeff_partial_eq_of_disjoint _ _ _ hdis,hab] at hcoef
  exact hcoef

private theorem filtered_order_80L {cap cut d:ℕ} {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P) (hh:P.H.natDegree ≤ cap)
    (bound:cut + d ≤ 5040 * 179526) (G:PhysicalRow)
    (hG:G ∈ Koala6971.HeightContact.filteredRows w P L cap cut) {γ} (hγ:γ ∈ Γ) :
    OrderAtHeight80 cap (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) d:=by
  let z:=inclConst (P.z γ)
  let y:=trajectory (extend (s γ))
  change G ∈ Submodule.span Geom _ at hG
  induction hG using Submodule.span_induction with
  | mem Q hQ =>
      obtain ⟨t,F,a,hF,ht,rfl⟩:=hQ
      apply mixedHasse_order80
      apply source_order_80L hw P L hF.1 hγ hh
      have hle:=weightAt80_le_71 cap a
      change t + Koala6971.HeightContact.weightAt cap a ≤ cut at ht
      change _ ≤ physicalMultiplicity secondBox * 179526
      have he : physicalMultiplicity secondBox = 5040 := by decide
      rw [he]
      omega
  | zero =>
    exact orderAtHeight80_iff_coeff.mpr (fun _ _ => by simp [K1_13_4.toGeneric])
  | add Q R _ _ hQ hR =>
    exact orderAtHeight80_iff_coeff.mpr (fun a ha => by
      simp only [K1_13_4.toGeneric,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
      exact (congrArg₂ (· + ·)
        (orderAtHeight80_iff_coeff.mp hQ a ha) (orderAtHeight80_iff_coeff.mp hR a ha)).trans (add_zero 0))
  | smul c Q _ hQ =>
    apply orderAtHeight80_iff_coeff.mpr
    intro a ha
    have hsmul:c • Q = MvPolynomial.C (Polynomial.C c) * Q:=by
      rw [Algebra.smul_def]; rfl
    rw [hsmul]
    simp only [K1_13_4.toGeneric,map_mul,MvPolynomial.map_C,K1_13_4.translate,MvPolynomial.eval₂Hom_C,
      MvPolynomial.coeff_C_mul]
    exact mul_eq_zero.mpr (Or.inr (orderAtHeight80_iff_coeff.mp hQ a ha))

private theorem mixedWeight80_pos {cap:ℕ} (positive:0 < 3 * cap) {a:SeedVar →₀ ℕ} (ha:a ≠ 0) :
    0 < weightAt80 cap a:=by
  by_contra! h
  change (3 * cap) * a none + 48457 * a.some.degree ≤ 0 at h
  have hn:a none = 0:=by
    by_contra hn
    have:=Nat.mul_pos positive (Nat.pos_of_ne_zero hn)
    omega
  have hd:a.some.degree = 0:=by omega
  have hs:= (Finsupp.degree_eq_zero_iff _).mp hd
  apply ha
  ext i
  cases i with
  | none => simpa using hn
  | some i => simpa using DFunLike.congr_fun hs i

private theorem order80_cancel_coeff {cap:ℕ} (positive:0 < 3 * cap) (A B:GenericRow) (d:ℕ)
    (hA:A.coeff 0 ≠ 0) (hAB: ∀ a,weightAt80 cap a < d → (A * B).coeff a = 0) :
    ∀ a,weightAt80 cap a < d → B.coeff a = 0:=by
  classical
  suffices h: ∀ n a,weightAt80 cap a = n → n < d → B.coeff a = 0 from fun a ha => h _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hd
    have hab:=hAB a (ha.symm ▸ hd)
    rw [MvPolynomial.coeff_mul,Finset.sum_eq_single_of_mem (0,a) (by simp)] at hab
    · exact (mul_eq_zero.mp hab).resolve_left hA
    · intro b hb hbne
      have hs:=Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hb₁:b.1 ≠ 0:=by
        intro hz; apply hbne; exact Prod.ext hz (by simpa [hz] using hs)
      have hw:=weightAt80_add cap b.1 b.2
      rw [hs,ha] at hw
      have hpos:=mixedWeight80_pos positive hb₁
      rw [ih (weightAt80 cap b.2) (by omega) b.2 rfl (by omega),mul_zero]

private theorem translated_const80 (F:GenericRow) (z:GenericX) (y:Fin 3 → GenericX) :
    (K1_13_4.translate (atPoint z y) F).coeff 0 = MvPolynomial.eval (atPoint z y) F:=by
  let e:GenericRow →+* GenericX:=MvPolynomial.eval (fun _ => 0)
  have he:e.comp (K1_13_4.translate (atPoint z y)) = MvPolynomial.eval (atPoint z y):=by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [e,K1_13_4.translate]
    · intro i; simp [e,K1_13_4.translate]
  rw [← MvPolynomial.constantCoeff_eq,← MvPolynomial.eval_zero']
  exact DFunLike.congr_fun he F

private theorem mixedOrder80_cancel {cap:ℕ} (positive:0 < 3 * cap) (A B:GenericRow)
    (z:GenericX) (y:Fin 3 → GenericX) (d:ℕ)
    (hA:MvPolynomial.eval (atPoint z y) A ≠ 0) (h:OrderAtHeight80 cap (A * B) z y d) :
    OrderAtHeight80 cap B z y d:=by
  intro a ha
  by_contra! hlt
  refine (MvPolynomial.mem_support_iff.mp ha) (order80_cancel_coeff positive
    (K1_13_4.translate (atPoint z y) A) (K1_13_4.translate (atPoint z y) B) d ?_ ?_ a hlt)
  · rwa [translated_const80]
  · intro b hb
    rw [← map_mul]
    by_contra hne
    exact (Nat.not_lt_of_ge (h b (MvPolynomial.mem_support_iff.mpr hne))) hb

private theorem eliminate_common_80 {cap first second:ℕ} (positive:0 < 3 * cap)
    (Γ:Finset K) (z:K → Geom) (S:K → Polynomial Geom) (hzinj:Function.Injective z)
    {F G:GenericRow} {allow:ℕ} (D:CommonPair F G allow)
    (g:Koala6987.Four) (ok:0 < allow → Koala6987.StrongHead allow g)
    (hOrders: ∀ γ ∈ Γ,
      OrderAtHeight80 cap F (inclConst (z γ)) (trajectory (S γ)) first ∧
      OrderAtHeight80 cap G (inclConst (z γ)) (trajectory (S γ)) second) :
    ∃ (Q:Lower),Q ≠ 0 ∧
      Q.totalDegree ≤ 452 ∧ lowerIndex Q ≤ 160 ∧
      (∃ top : Bool, (top = true → 0 < allow) ∧
        Q.totalDegree ≤ commonTotalAt allow g.totalDegree (g.weightedTotalDegree Fin.val) top ∧
        lowerIndex Q ≤ commonIndexAt allow (g.weightedTotalDegree Fin.val) top) ∧
      ∀ γ ∈ Γ,γ ∉ seedBook Γ z D.pure → Koala6987.Read g (S γ) → MvPolynomial.eval (trajectory (S γ)) Q = 0 ∨
        (OrderAtHeight80 cap D.left (inclConst (z γ)) (trajectory (S γ)) first ∧
         OrderAtHeight80 cap D.right (inclConst (z γ)) (trajectory (S γ)) second):=by
  classical
  have fix_ne (f:GenericRow) (hf:f ∈ D.fixed):f ≠ 0:= (D.fixed_kind f hf).1.ne_zero
  choose! q qn qt qi qe using (fun f hf => fixed_lower f (fix_ne f hf) (D.fixed_kind f hf).2.2)
  obtain ⟨R,Rn,Rt,Ri,⟨top,hTop,hRt,hRi⟩,avoid⟩ := Koala6987.cover87 D g ok
  let P:Lower:= ∏ f ∈ D.fixed,q f
  have Pn:P ≠ 0:=Finset.prod_ne_zero_iff.mpr qn
  have Pt:P.totalDegree ≤ 60:=by
    change (∏ f ∈ D.fixed,q f).totalDegree ≤ 60
    rw [total_prod _ _ qn]
    calc _ = ∑ f ∈ D.fixed,jetTotal f:=Finset.sum_congr rfl qt
      _ ≤ _:=by simpa only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using D.fixed_total
  have Pi:lowerIndex P ≤ 17:=by
    change lowerIndex (∏ f ∈ D.fixed,q f) ≤ 17
    rw [index_prod _ _ qn]
    calc _ = ∑ f ∈ D.fixed,jetIndex f:=Finset.sum_congr rfl qi
      _ ≤ _:=by simpa only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using D.fixed_index
  refine ⟨P * R,mul_ne_zero Pn Rn,?_,?_,?_,?_⟩
  · simp only [← MvPolynomial.weightedTotalDegree_one] at Pt Rt ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pt Rt).trans (show 60 + 392 ≤ 452 by decide)
  · simp only [lowerIndex_eq_weighted] at Pi Ri ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pi Ri).trans (show 17 + 143 ≤ 160 by decide)
  · refine ⟨top,hTop,?_,?_⟩
    · exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add_right Pt _).trans hRt)
    · simp only [lowerIndex_eq_weighted] at Pi hRi ⊢
      exact (MvPolynomial.weightedTotalDegree_mul_le Fin.val _ _).trans ((Nat.add_le_add_right Pi _).trans hRi)
  · intro γ hγ hnot hit
    let a:=inclConst (z γ)
    let y:=trajectory (S γ)
    change MvPolynomial.eval y (P * R) = 0 ∨ _
    by_cases hn:MvPolynomial.eval y (P * R) = 0
    · exact Or.inl hn
    rw [map_mul] at hn
    have hfixed (f:GenericRow) (hf:f ∈ D.fixed):MvPolynomial.eval (atPoint a y) f ≠ 0:=by
      rw [qe f hf]; exact eval_prod_factor_ne_zero (left_ne_zero_of_mul hn) hf
    have hmoving (f:GenericRow) (hf:f ∈ D.moving):MvPolynomial.eval (atPoint a y) f ≠ 0:=by
      exact avoid (z γ) (S γ) hit (right_ne_zero_of_mul hn) f hf
    have hp:D.pure.eval a ≠ 0:=fun he => hnot (mem_seedBook.mpr ⟨hγ,he⟩)
    let A:=pureSeed D.pure * (∏ f ∈ D.fixed,f ^ D.exponent f) * (∏ f ∈ D.moving,f ^ D.exponent f)
    have hA:MvPolynomial.eval (atPoint a y) A ≠ 0:=by
      simp only [A,map_mul,map_prod,map_pow,pure_eval]
      exact mul_ne_zero (mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hfixed f hf))) (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hmoving f hf))
    refine Or.inr ⟨mixedOrder80_cancel positive A D.left a y _ hA ?_,
      mixedOrder80_cancel positive A D.right a y _ hA ?_⟩
    · simpa only [A,← D.left_eq] using (hOrders γ hγ).1
    · simpa only [A,← D.right_eq] using (hOrders γ hγ).2

private def ray80 (v:Fin 3 → GenericX):Lower →+* Polynomial GenericX:=
  MvPolynomial.eval₂Hom C (fun i => C (v i) * Polynomial.X)

private theorem ray80_monomial (v:Fin 3 → GenericX) (a:Fin 3 →₀ ℕ) (c:GenericX) :
    ray80 v (MvPolynomial.monomial a c) =
      monomial a.degree (MvPolynomial.eval v (MvPolynomial.monomial a c)):=by
  rw [← C_mul_X_pow_eq_monomial]
  simp only [ray80,MvPolynomial.eval₂Hom_monomial,MvPolynomial.eval_monomial,mul_pow,Finsupp.prod]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply,← mul_assoc]
  simp only [map_mul,map_prod,map_pow]

private theorem ray80_coeff (v:Fin 3 → GenericX) (Q:Lower) (j:ℕ) :
    (ray80 v Q).coeff j = MvPolynomial.eval v (MvPolynomial.homogeneousComponent j Q):=by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [ray80_monomial,coeff_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
    by_cases h:a.degree = j
    · simp [h]
    · simp [Ne.symm h]
  | add Q R hQ hR =>
    rw [map_add,coeff_add,hQ,hR,map_add,map_add]

private theorem line_translation80 (F:GenericRow) (z:GenericX) (y v:Fin 3 → GenericX) :
    ((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).comp (Polynomial.X + C (C z)) =
      (asSeedPoly (K1_13_4.translate (atPoint z y) F)).map (ray80 v):=by
  let e:= (MvPolynomial.optionEquivLeft GenericX (Fin 3)).toRingHom
  let left:= (compRingHom (Polynomial.X + C (C z))).comp
    ((mapRingHom ((ray80 v).comp (K1_13_4.translate y))).comp e)
  let right:= (mapRingHom (ray80 v)).comp (e.comp (K1_13_4.translate (atPoint z y)))
  have he:left = right:=by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [left,right,e,K1_13_4.translate,ray80]
    · intro i; cases i <;> simp [left,right,e,K1_13_4.translate,ray80,atPoint]
  exact DFunLike.congr_fun he F

private theorem line_order80 (cap:ℕ) (F:GenericRow) (z:GenericX) (y v:Fin 3 → GenericX)
    (d:ℕ) (hF:OrderAtHeight80 cap F z y d) :
    ∀ i j,(3 * cap) * i + 48457 * j < d →
      ((((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).taylor (C z)).coeff i).coeff j = 0:=by
  intro i j h
  change ((((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).comp
    (Polynomial.X + C (C z))).coeff i).coeff j = 0
  rw [line_translation80,coeff_map,ray80_coeff]
  suffices hc:MvPolynomial.homogeneousComponent j
      ((asSeedPoly (K1_13_4.translate (atPoint z y) F)).coeff i) = 0 by
    rw [hc,map_zero]
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro a ha hj
  have hmem:a.optionElim i ∈ (K1_13_4.translate (atPoint z y) F).support:=by
    rw [← MvPolynomial.mem_support_coeff_optionEquivLeft]; exact ha
  have hb:=hF _ hmem
  have hweight:weightAt80 cap (a.optionElim i) = (3 * cap) * i + 48457 * j:=by
    change (3 * cap) * a.optionElim i none + 48457 * (a.optionElim i).some.degree = _
    rw [Finsupp.optionElim_apply_none,Finsupp.some_optionElim,hj]
  rw [hweight] at hb
  exact (Nat.not_lt_of_ge hb) h

private theorem order_of_rays80 (Q:Lower) (y:Fin 3 → GenericX) (d:ℕ)
    (h: ∀ v,Polynomial.X ^ d ∣ ray80 v (K1_13_4.translate y Q)) :
    LowerOrder Q y d:=by
  let _:Infinite GenericX:=Infinite.of_injective inclConst inclConst.injective
  intro a ha
  change d ≤ a.degree
  by_contra! ha'
  have hm:MvPolynomial.homogeneousComponent a.degree (K1_13_4.translate y Q) = 0:=by
    apply MvPolynomial.funext
    intro v
    rw [map_zero,← ray80_coeff]
    exact (X_pow_dvd_iff (n:=d) (f:=ray80 v (K1_13_4.translate y Q))).mp (h v) a.degree ha'
  have hc:=congrArg (fun P:Lower => P.coeff a) hm
  simp [MvPolynomial.coeff_homogeneousComponent] at hc
  exact (MvPolynomial.mem_support_iff.mp ha) hc

private theorem order80_pad {cap d:ℕ} {F:GenericRow} {z:GenericX} {y:Fin 3 → GenericX}
    (a:Polynomial Geom) (h:OrderAtHeight80 cap F z y d) :
    OrderAtHeight80 cap (pad F a) z y d:=by
  classical
  intro m hm
  rw [pad,map_mul] at hm
  obtain ⟨u,hu,v,_,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  exact (h u hu).trans (by rw [weightAt80_add]; exact Nat.le_add_right _ _)

def RayOrder (h a b r:ℕ):Prop:=
  ∀ F G:Polynomial (Polynomial GenericX),
    (∀ i t:ℕ,(3*h)*i + 48457*t < a → (F.coeff i).coeff t = 0) →
    (∀ i t:ℕ,(3*h)*i + 48457*t < b → (G.coeff i).coeff t = 0) →
    (Polynomial.X:Polynomial GenericX)^r ∣ resultant F G 10300 14200

def Uniform87 (Γ:Finset K) (s:K → Polynomial K) (r:ℕ) (allow:ℕ):Prop :=
  ∃ E ⊆ Γ, E.card ≤ 59600 ∧
  ∀ g:Koala6987.Four, (0 < allow → Koala6987.StrongHead allow g) →
    ∃ (Q:Lower) (F G:GenericRow) (J:PaddedPair27 F G),
      Q ≠ 0 ∧ Q.totalDegree ≤ 452 ∧ MvPolynomial.weightedTotalDegree Fin.val Q ≤ 160 ∧ IsRelPrime F G ∧
      (∃ top : Bool, (top = true → 0 < allow) ∧
        Q.totalDegree ≤ commonTotalAt allow g.totalDegree (g.weightedTotalDegree Fin.val) top ∧
        MvPolynomial.weightedTotalDegree Fin.val Q ≤ commonIndexAt allow (g.weightedTotalDegree Fin.val) top) ∧
      ∀ a ∈ Γ,a ∉ E → Koala6987.Read g (extend (s a)) →
       MvPolynomial.eval (trajectory (extend (s a))) Q = 0 ∨
         LowerOrder (seedResultant27 (pad F J.a) (pad G J.b)) (trajectory (extend (s a))) r

theorem common_contact {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P) (cfg:Koala6971.HeightFactors.Profile)
    (hh:P.H.natDegree ≤ cfg.height) {cut a b r:ℕ}
    (left:HasRank27 w P L firstBox cut 1)
    (right:HasRank27 w P L secondBox cfg.cut cfg.rank)
    (ca:cut + a ≤ 5020 * 179526) (cb:cfg.cut + b ≤ 5040 * 179526)
    (det:RayOrder cfg.height a b r):Uniform87 Γ s r cfg.allow:=by
  obtain ⟨f,ind,memb⟩:=left
  let i:Fin 1:=0
  have src:=memb i
  obtain ⟨G,hG,⟨D⟩⟩:=Koala6971.HeightFactors.select cfg w Γ s P L
    (f i) (ind.ne_zero i) ⟨src.1.1,src.2⟩ right
  have hOrders: ∀ γ ∈ Γ,
      OrderAtHeight80 cfg.height (K1_13_4.toGeneric (f i)) (inclConst (P.z γ)) (trajectory (extend (s γ))) a ∧
      OrderAtHeight80 cfg.height (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) b:=
    fun γ hγ =>
      ⟨source_order_80L hw P L src.1 hγ hh ca,
       filtered_order_80L hw P L hh cb G hG hγ⟩
  refine ⟨seedBook Γ P.z D.pure,fun _ h => (mem_seedBook.mp h).1,
    (count_seed_roots Γ P.z P.injective D.pure D.pure_ne).trans D.pure_degree,?_⟩
  intro g ok
  obtain ⟨Q,hQ,htQ,hiQ,⟨top,hTop,hbTop,hjTop⟩,hcover⟩:=
    eliminate_common_80 cfg.positive Γ P.z (fun γ => extend (s γ)) P.injective D g ok hOrders
  obtain ⟨J⟩:=padded27 D.left_ne D.right_ne D.proper D.left_caps D.right_caps
  let R:=seedResultant27 (pad D.left J.a) (pad D.right J.b)
  refine ⟨Q,D.left,D.right,J,hQ,htQ,?_,D.proper,⟨top,hTop,hbTop,?_⟩,?_⟩
  · rwa [← lowerIndex_eq_weighted]
  · rwa [← lowerIndex_eq_weighted]
  intro γ hγ hb hit
  rcases hcover γ hγ hb hit with he | ho
  · exact Or.inl he
  · refine Or.inr ?_
    change LowerOrder R (trajectory (extend (s γ))) r
    apply order_of_rays80
    intro v
    have hline :
        resultant ((asSeedPoly (pad D.left J.a)).map ((ray80 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          ((asSeedPoly (pad D.right J.b)).map ((ray80 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          10300 14200 =
        ray80 v (K1_13_4.translate (trajectory (extend (s γ))) R):=by
      unfold R seedResultant27
      rw [resultant_map_map,RingHom.comp_apply]
    rw [← hline,← resultant_taylor_formal _ _ (C (inclConst (P.z γ)))
      (natDegree_map_le.trans J.degree_left.le) (natDegree_map_le.trans J.degree_right.le)]
    exact det _ _
      (line_order80 cfg.height (pad D.left J.a) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order80_pad J.a ho.1))
      (line_order80 cfg.height (pad D.right J.b) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order80_pad J.b ho.2))

theorem contact2415 {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 2392):Koala6979.Finish14.Contact Γ s 8728:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  have h := common_contact hw P L cfg2415 hh (a:=3240035) (b:=936284) (r:=8728)
    (firstLayer2415 w P L hh) (secondLayer2415 w P L hh) (by decide) (by decide)
    (resultant_order_2415 (R:=GenericX))

  obtain ⟨E,sub,sz,hh⟩ := h
  obtain ⟨Q,F,G,J,hq,ht,hi,hf,⟨top,hTop,hTb,hTi⟩,hall⟩ := hh 0 (by intro hn; exact False.elim ((by decide : ¬ 0 < (0:ℕ)) hn))
  have hfalse : top = false := by
    cases top
    · rfl
    · exact False.elim ((by decide : ¬ 0 < (0 : ℕ)) (hTop rfl))
  refine ⟨E,Q,F,G,J,sub,sz,hq,?_,?_,hf,?_⟩
  · simpa [commonTotalAt,hfalse] using hTb
  · simpa [commonIndexAt,hfalse] using hTi
  intro γ hγ hem
  exact hall γ hγ hem (by unfold Koala6987.Read;rw [map_zero])

theorem contact88_1 {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 2392):Koala6979.Finish14.Strong87 Γ s 1 13 11421:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  have h := common_contact hw P L Main88_1.cfg2415 hh (a:=3240035) (b:=1225227) (r:=11421)
    (firstLayer2415 w P L hh) (Main88_1.secondLayer2415 w P L hh) (by decide) (by decide)
    (Main88_1.resultant_order_2415 (R:=GenericX))

  obtain ⟨E,sub,sz,hh⟩ := h
  refine ⟨E,sub,sz,?_⟩
  intro g gi gl gb tiny gj gt
  obtain ⟨Q,F,G,J,hq,ht,hi,_,⟨top,_,hTb,hTi⟩,hall⟩ := hh g (fun _ => ⟨gi,gl,gb,tiny,by omega,gj,gt⟩)
  refine ⟨Q,seedResultant27 (pad F J.a) (pad G J.b),hq,J.nonzero,ht,hi,J.total,?_,⟨top,hTb,hTi⟩,hall⟩
  exact (lowerIndex_eq_weighted _).symm.le.trans J.index

theorem contact88_2 {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 2392):Koala6979.Finish14.Strong87 Γ s 2 17 12116:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  have h := common_contact hw P L Main88_2.cfg2415 hh (a:=3240035) (b:=1300081) (r:=12116)
    (firstLayer2415 w P L hh) (Main88_2.secondLayer2415 w P L hh) (by decide) (by decide)
    (Main88_2.resultant_order_2415 (R:=GenericX))

  obtain ⟨E,sub,sz,hh⟩ := h
  refine ⟨E,sub,sz,?_⟩
  intro g gi gl gb tiny gj gt
  obtain ⟨Q,F,G,J,hq,ht,hi,_,⟨top,_,hTb,hTi⟩,hall⟩ := hh g (fun _ => ⟨gi,gl,gb,tiny,by omega,gj,gt⟩)
  refine ⟨Q,seedResultant27 (pad F J.a) (pad G J.b),hq,J.nonzero,ht,hi,J.total,?_,⟨top,hTb,hTi⟩,hall⟩
  exact (lowerIndex_eq_weighted _).symm.le.trans J.index

theorem contact88_3 {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 2392):Koala6979.Finish14.Strong87 Γ s 3 21 12364:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  have h := common_contact hw P L Main88_3.cfg2415 hh (a:=3240035) (b:=1326793) (r:=12364)
    (firstLayer2415 w P L hh) (Main88_3.secondLayer2415 w P L hh) (by decide) (by decide)
    (Main88_3.resultant_order_2415 (R:=GenericX))

  obtain ⟨E,sub,sz,hh⟩ := h
  refine ⟨E,sub,sz,?_⟩
  intro g gi gl gb tiny gj gt
  obtain ⟨Q,F,G,J,hq,ht,hi,_,⟨top,_,hTb,hTi⟩,hall⟩ := hh g (fun _ => ⟨gi,gl,gb,tiny,by omega,gj,gt⟩)
  refine ⟨Q,seedResultant27 (pad F J.a) (pad G J.b),hq,J.nonzero,ht,hi,J.total,?_,⟨top,hTb,hTi⟩,hall⟩
  exact (lowerIndex_eq_weighted _).symm.le.trans J.index

theorem contact88_4 {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 2392):Koala6979.Finish14.Strong87 Γ s 4 9 10804:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  have h := common_contact hw P L Main88_4.cfg2415 hh (a:=3240035) (b:=1159432) (r:=10804)
    (firstLayer2415 w P L hh) (Main88_4.secondLayer2415 w P L hh) (by decide) (by decide)
    (Main88_4.resultant_order_2415 (R:=GenericX))

  obtain ⟨E,sub,sz,hh⟩ := h
  refine ⟨E,sub,sz,?_⟩
  intro g gi gl gb tiny gj gt
  obtain ⟨Q,F,G,J,hq,ht,hi,_,⟨top,_,hTb,hTi⟩,hall⟩ := hh g (fun _ => ⟨gi,gl,gb,tiny,by omega,gj,gt⟩)
  refine ⟨Q,seedResultant27 (pad F J.a) (pad G J.b),hq,J.nonzero,ht,hi,J.total,?_,⟨top,hTb,hTi⟩,hall⟩
  exact (lowerIndex_eq_weighted _).symm.le.trans J.index

end
end ContactElimRay80

noncomputable section
open Polynomial Finset
open P1 (K I node)
open K1_13 (Geom embed extend PoleData)
open ProximityPrize.Benchmark
open scoped Polynomial BigOperators Classical

section Family
variable {u:P1.Words} {del:Finset I} {Γ:Finset K}
variable (M:P1.ModelAt 34163 u del) (F:P1.FamilyAt 179526 M Γ)

/-- The bound is valid even if a marked scalar is zero. -/
theorem scalar_degree (γ:K) (hγ:γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat:=by
  rcases (F.mark γ hγ).scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at hd
    omega

/-- The same pole works for every mark. Only divisibility of the pole is
used, so repeated roots of the original denominator are allowed. -/
theorem pole_of_family (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2392) :
    ∃ P:PoleData Γ F.scalar,P.H.natDegree = M.overhead.toNat ∧
      P.H ∣ extend M.E ∧ P.z = (fun γ => embed (M.label γ)) ∧
      P.c = extend M.factor ∧ P.q = extend M.Q ∧
      P.a₀ = extend M.A₀ ∧ P.a₁ = extend M.A₁:=by
  have room:M.overhead.toNat ≤ (extend M.E).natDegree:=by
    rw [extend,natDegree_map]
    unfold P1.ModelAt.overhead
    omega
  obtain ⟨H,mon,deg,div⟩:=K1_13.trim_divisor _ (M.E_monic.map embed) _ room
  have unit {B:Polynomial K} (h:IsCoprime B M.E):IsCoprime (extend B) H:=
    (h.map (Polynomial.mapRingHom embed)).of_isCoprime_of_dvd_right div
  have amp (γ:K) :
      extend (M.amplitude γ) = extend M.A₀ + C (embed (M.label γ)) * extend M.A₁:=by
    simp only [P1.ModelAt.amplitude,extend,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_C]
  have regular (i:I):H.eval (embed (node i)) ≠ 0:=by
    intro hz
    have hn: (extend M.E).eval (embed (node i)) ≠ 0:=by
      rw [extend,Polynomial.eval_map_apply]
      exact (map_ne_zero embed).mpr (M.E_nodes i)
    obtain ⟨U,hu⟩:=div
    apply hn
    change (M.E.map embed).eval (embed (node i)) = 0
    rw [hu,eval_mul,hz,zero_mul]
  have inj:Function.Injective (fun γ => embed (M.label γ)):=by
    intro a b hab
    exact sub_left_inj.mp (embed.injective hab)
  refine ⟨⟨H,mon,⟨by omega,by omega⟩,regular,?_,fun γ => embed (M.label γ),inj,
    extend M.factor,extend M.Q,extend M.A₀,extend M.A₁,
    unit M.coprime_factor.symm,unit M.offset_reduced,unit M.first_amplitude_unit,
    ?_,?_⟩,deg,div,rfl,rfl,rfl,rfl,rfl⟩
  · intro γ hγ
    rw [deg]
    exact scalar_degree M F γ hγ
  · intro γ hγ
    rw [← amp]
    exact unit (F.mark γ hγ).pole_unit
  · intro γ hγ
    rw [← amp]
    have hd:M.E ∣ M.factor * M.amplitude γ * F.scalar γ + C (M.label γ) * M.Q:=by
      refine ⟨M.decoder (F.mark γ hγ).bad,?_⟩
      rw [← (F.mark γ hγ).identity,sub_add_cancel]
    simpa only [extend,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
      using div.trans (Polynomial.map_dvd embed hd)

theorem family_contact2415 (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2392) :
    Koala6979.Finish14.Contact Γ F.scalar 8728:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo hi
  exact contact2415 (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,(F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

theorem family_contact88_1 (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2392) :
    Koala6979.Finish14.Strong87 Γ F.scalar 1 13 11421:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo hi
  exact contact88_1 (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,(F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

theorem family_contact88_2 (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2392) :
    Koala6979.Finish14.Strong87 Γ F.scalar 2 17 12116:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo hi
  exact contact88_2 (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,(F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

theorem family_contact88_3 (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2392) :
    Koala6979.Finish14.Strong87 Γ F.scalar 3 21 12364:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo hi
  exact contact88_3 (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,(F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

theorem family_contact88_4 (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2392) :
    Koala6979.Finish14.Strong87 Γ F.scalar 4 9 10804:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo hi
  exact contact88_4 (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,(F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

end Family
end
end Koala6980.Height2415
