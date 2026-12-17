import ProximityPrize.SubmissionLower.Fee86
import ProximityPrize.SubmissionLower.Average85

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/

set_option autoImplicit true
section
namespace P0_9_4_1_5032
open K1_13_4_2 (Bank)
abbrev box1 : K1_13.Shape := ⟨7003, 2300, 1150⟩
abbrev box2 : K1_13.Shape := ⟨7025, 2300, 1150⟩
abbrev bankBox : Bank → K1_13.Shape
  | .first => box1
  | .second => box2
theorem bankBox_index (b : Bank) : (bankBox b).j = 2300 := by cases b <;> rfl
def cut : Bank → ℕ
  | .first => 923017379
  | .second => 926204520
theorem cut_large (b : Bank) : 131071 * (bankBox b).b ≤ cut b + 1 := by
  cases b <;> decide
def rawBase (b : Bank) : ℕ := cut b + 1 - 131071 * (bankBox b).b
def width (b : Bank) (h q k l : ℕ) : ℕ :=
  rawBase b + 131071 * ((bankBox b).b - q) + (l + 2 * k) + (2300 + ((bankBox b).b - q)) * h
end P0_9_4_1_5032
end
section
namespace P0_9_4_1_5032
open K1 K1_13 K1_13_4 K1_13_4_2
open K1_13_4_2_1 (jetSum)
open scoped BigOperators Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev Column (b : Bank) (h : ℕ) :=
  Σ q : Fin ((bankBox b).b + 1), Σ k : Fin (min q.val 1150 + 1),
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
    Finsupp.weight (fun i : SeedVar => i.elim 0 (fun _ => 1)) e ≤ (bankBox b).b ∧
    Finsupp.weight (fun i : SeedVar => i.elim 0 Fin.val) e ≤ (bankBox b).j ∧
    e (some 2) ≤ (bankBox b).t ∧ e none ≤ 70000 ∧
    colX c + e.sum (fun i n => i.elim 0 (fun j => (131071 + h - j.val) * n)) ≤
      cut b + ((bankBox b).b + (bankBox b).j) * h := by
  rcases c with ⟨q,k,l,x,u⟩
  have hq := q.isLt
  have hk := k.isLt
  have hl := l.isLt
  have hx := x.isLt
  have hu := u.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at hq hk hl
  have hs : q.val - k.val - l.val + l.val + k.val = q.val := by omega
  have hi : l.val + 2 * k.val ≤ 2300 := by omega
  have hraw : rawBase b + 131071 * (bankBox b).b = cut b + 1 := by
    unfold rawBase
    have := cut_large b
    omega
  have hcredit : (2300 + ((bankBox b).b - q.val)) * h + h * q.val = ((bankBox b).b + 2300) * h := by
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
      colExp, smul_eq_mul, Nat.mul_comm, bankBox_index] using hi
  · simpa [colExp, show (bankBox b).t = 1150 by cases b <;> rfl] using hk.2
  · simpa [colExp] using Nat.le_of_lt_succ hu
  · change x.val + (exponent u.val (q.val - k.val - l.val) l.val k.val).sum
      (fun i n => i.elim 0 (fun j => (131071 + h - j.val) * n)) ≤
        cut b + ((bankBox b).b + (bankBox b).j) * h
    rw [hsum, bankBox_index]
    change x.val < width b h q.val k.val l.val at hx
    unfold width at hx
    omega
theorem space_bounds (b : Bank) (h : ℕ) (F : PhysicalRow) (hF : F ∈ space b h) :
    Caps (bankBox b) F ∧ TrueCut h (cut b + ((bankBox b).b + (bankBox b).j) * h) F := by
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
end P0_9_4_1_5032
end

-- Layer6971PoleAmbient
set_option autoImplicit false
section
set_option Elab.async false
namespace Koala6993.TrimBank
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open P0_9_4_1_5032 (Column colExp colX column column_li coordinate coordinate_column column_bounds space space_bounds exponent_none)
open scoped Polynomial BigOperators
open Function
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
def width (b : Bank) (h loss q k l : ℕ) : ℕ := P0_9_4_1_5032.width b h q k l - loss
abbrev Columns (b : Bank) (h loss C : ℕ) :=
  Σ q : Fin ((P0_9_4_1_5032.bankBox b).b+1), Σ k : Fin (min q.val 1150+1),
    Σ l : Fin (min (q.val-k.val) (2300-2*k.val)+1),
      Fin (width b h loss q k l) × Fin (C+1)
structure Window (b : Bank) (h : ℕ) where
  loss : ℕ
  seed : ℕ
  seedCap : seed ≤ 70000
  room : loss ≤ P0_9_4_1_5032.rawBase b + 2300*h
variable {b : Bank} {h : ℕ} (W : Window b h)
private theorem width_restore (q k l : ℕ) :
    width b h W.loss q k l+W.loss = P0_9_4_1_5032.width b h q k l := by
  apply Nat.sub_add_cancel
  have := W.room
  unfold P0_9_4_1_5032.width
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
    (Caps (P0_9_4_1_5032.bankBox b) F ∧ seedDegree F≤W.seed) ∧ TrueCut h (P0_9_4_1_5032.cut b + ((P0_9_4_1_5032.bankBox b).b + (P0_9_4_1_5032.bankBox b).j) * h-W.loss) F := by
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
      (∀ F ∈ V, (Caps (P0_9_4_1_5032.bankBox b) F ∧ seedDegree F≤W.seed) ∧ TrueCut h (P0_9_4_1_5032.cut b + ((P0_9_4_1_5032.bankBox b).b + (P0_9_4_1_5032.bankBox b).j) * h-W.loss) F) ∧
      Module.finrank Geom V = (W.seed+1) * jetSum (P0_9_4_1_5032.bankBox b).b (width b h W.loss) := by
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
end Koala6993.TrimBank
end
-- Layer6971PoleCounts
section
set_option Elab.async false
namespace Koala6993.TrimBank
open Finset K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open scoped BigOperators
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
def tri (n : ℕ) := n*(n-1)/2
def affine (n a d : ℕ) := n*a - d*tri n
private theorem affine_eq (n a d : ℕ) (h : ∀ i<n, d*i≤a) :
    ∑ i ∈ range n, (a-d*i) = affine n a d := by
  have eq : (∑ i ∈ range n, (a-d*i)) + d*(∑ i ∈ range n, i) = n*a := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ range n, a := Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (h i (mem_range.mp hi))
      _ = n*a := by simp
  rw [Finset.sum_range_id] at eq
  unfold affine tri
  omega
def count (J T q : ℕ) : ℕ :=
  let n := min q (min T (J/2))+1
  let l := min n (J+1-q)
  affine l (q+1) 1 + affine (n-l) (J+1-2*l) 2
theorem grade_count (a : Shape) (q : ℕ) : gradeCount a q=count a.j a.t q := by
  let n := min q (min a.t (a.j/2))+1
  let l := min n (a.j+1-q)
  have hl : l≤n := min_le_left ..
  have hq : ∀ i<n, i≤q ∧ 2*i≤a.j := by
    intro i hi; dsimp [n] at hi; omega
  change (∑ k ∈ range n, (min (q-k) (a.j-2*k)+1))=_
  rw [show n=l+(n-l) by omega,Finset.sum_range_add]
  change _=affine l (q+1) 1 + affine (n-l) (a.j+1-2*l) 2
  congr 1
  · rw [←affine_eq _ _ _ (by intro i hi; have := hq i (hi.trans_le hl); omega)]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have h := hq i (hi'.trans_le hl)
    dsimp [l] at hi'
    omega
  · rw [←affine_eq _ _ _ (by intro i hi; have := hq (l+i) (by omega); omega)]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hh := hq (l+i) (by omega)
    have hm : l=n ∨ l=a.j+1-q := by dsimp [l]; omega
    omega
def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n
theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n=∑ i∈range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,Finset.sum_range_succ,ih]
theorem sumN_add (f : ℕ → ℕ) (m n : ℕ) :
    sumN f (m+n)=sumN f m+sumN (fun i=>f (m+i)) n := by
  simp only [sumN_eq,Finset.sum_range_add]
end Koala6993.TrimBank
end
-- Layer6971LayerCard
section
section Merged_Layer6971IndexPrefix
section Merged_Layer6971IndexCard
set_option Elab.async false
namespace Koala6971.IndexCard
open Finset K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open Koala6993.TrimBank
open scoped BigOperators
theorem excess_prefix (n s : ℕ) : (∑ i ∈ range n, (i-s)) = tri (n-s) := by
  by_cases h : n≤s
  · rw [Nat.sub_eq_zero_of_le h]
    exact sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le ((mem_range.mp hi).le.trans h)
  · have eq : n=s+(n-s) := by omega
    conv_lhs => rw [eq,sum_range_add]
    have hz : (∑ i∈range s,(i-s))=0 := sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (mem_range.mp hi).le
    rw [hz,zero_add]
    simp only [Nat.add_sub_cancel_left,tri,Finset.sum_range_id]
theorem excess_slice (a n s : ℕ) :
    (∑ i ∈ range n, (a+i-s)) + tri (a-s) = tri (a+n-s) := by
  rw [←excess_prefix,←excess_prefix,Finset.sum_range_add,add_comm]
theorem slice (a n s : ℕ) :
    (∑ i ∈ range n, max s (a+i)) = n*s+(tri (a+n-s)-tri (a-s)) := by
  have h : (∑ i∈range n, (a+i-s)) = tri (a+n-s)-tri (a-s) := by
    have := excess_slice a n s
    omega
  calc
    _ = ∑ i ∈ range n, (s+(a+i-s)) := sum_congr rfl fun i _ => by omega
    _ = _ := by rw [sum_add_distrib,h]; simp
def row (a : Shape) (q s : ℕ) := ∑ k ∈ range (min q (min a.t (a.j/2))+1),
  ∑ l ∈ range (min (q-k) (a.j-2*k)+1), max s (2*k+l)
def fast (a : Shape) (q s : ℕ) : ℕ :=
  let n := min q (min a.t (a.j/2))+1
  if a.j ≤ s then count a.j a.t q*s else
    count a.j a.t q*s + (n*tri (a.j+1-s) - sumN (fun k => tri (2*k-s)) n)
theorem row_eq (a : Shape) (q s : ℕ) (full : s<a.j → a.j ≤ q) : row a q s=fast a q s := by
  let n := min q (min a.t (a.j/2))+1
  let len (k : ℕ) := min (q-k) (a.j-2*k)+1
  have kfit (k : ℕ) (hk : k∈range n) : 2*k≤a.j := by
    have := mem_range.mp hk
    dsimp [n] at this
    omega
  have hcount : (∑ k∈range n,len k)=count a.j a.t q := grade_count a q
  change (∑ k∈range n, ∑ l∈range (len k),max s (2*k+l))=_
  by_cases lt : a.j≤s
  · rw [fast,if_pos lt,←hcount,Finset.sum_mul]
    apply sum_congr rfl
    intro k hk
    have h := kfit k hk
    calc
      _ = ∑ _l∈range (len k),s := by
        apply sum_congr rfl
        intro l hl
        have hh := mem_range.mp hl
        dsimp [len] at hh
        exact max_eq_left (by omega)
      _ = _ := by simp
  · have fq := full (by omega)
    have cap (k : ℕ) (hk : k∈range n) : 2*k+len k=a.j+1 := by
      have h := kfit k hk
      dsimp [len]
      omega
    let base := tri (a.j+1-s)
    have one (k : ℕ) (hk : k∈range n) :
        (∑ l∈range (len k),max s (2*k+l)) + tri (2*k-s) = len k*s + base := by
      rw [slice,cap k hk]
      have hb := excess_slice (2*k) (len k) s
      rw [cap k hk] at hb
      dsimp [base]
      omega
    have total := Finset.sum_congr rfl one
    simp only [Finset.sum_add_distrib,←Finset.sum_mul,hcount,Finset.sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at total
    rw [fast,if_neg lt,sumN_eq]
    change _=count a.j a.t q*s+(n*base-∑ k∈range n,tri (2*k-s))
    have costs : (∑ k∈range n,tri (2*k-s)) ≤ n*base := by
      have h := sum_le_sum (s:=range n) (f:=fun k => tri (2*k-s)) (g:=fun _=>base) fun k hk => by
        have hb:=excess_slice (2*k) (len k) s
        rw [cap k hk] at hb
        dsimp [base]
        omega
      simpa using h
    omega
end Koala6971.IndexCard
end Merged_Layer6971IndexCard
set_option Elab.async false
namespace Koala6971.IndexCard
open K1_13 Koala6993.TrimBank
private theorem tri_choose (n : ℕ) : tri n = n.choose 2 := (Nat.choose_two_right n).symm
private theorem tri_succ (n : ℕ) : tri (n+1) = tri n+n := by
  rw [tri_choose,tri_choose,Nat.choose_succ_succ',Nat.choose_one_right,add_comm]
private theorem twice (n : ℕ) : tri (2*n) = 4*tri n+n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=(2*n+1)+1 by omega,tri_succ,tri_succ,ih,tri_succ]
    omega
def choose3 (n : ℕ) := n.descFactorial 3 / 6
theorem choose3_eq (n : ℕ) : choose3 n=n.choose 3 := (Nat.choose_eq_descFactorial_div_factorial n 3).symm
def pref (d n : ℕ) := 4*choose3 n+(1+2*d)*tri n
theorem pref_succ (d n : ℕ) (hd : d≤1) : pref d (n+1) = pref d n + tri (2*n+d) := by
  rcases (by omega : d=0 ∨ d=1) with rfl|rfl
  · simp only [pref,choose3_eq,Nat.choose_succ_succ',←tri_choose,tri_succ,Nat.mul_zero,Nat.add_zero,one_mul,twice]
    rw [show (2 : ℕ) + 1 = 3 by rfl]
    omega
  · simp only [pref,choose3_eq,Nat.choose_succ_succ',←tri_choose,tri_succ,Nat.mul_one,twice]
    rw [show (2 : ℕ) + 1 = 3 by rfl]
    omega
def correction (s n : ℕ) : ℕ :=
  let k := (s+1)/2
  pref (2*k-s) (n-k)
theorem correction_eq (s n : ℕ) : sumN (fun i => tri (2*i-s)) n=correction s n := by
  let k := (s+1)/2
  have hd : 2*k-s≤1 := by dsimp [k]; omega
  induction n with
  | zero => simp [sumN, correction, pref, choose3, tri]
  | succ n ih =>
    rw [sumN,ih]
    change pref (2*k-s) (n-k)+tri (2*n-s) = pref (2*k-s) ((n+1)-k)
    by_cases small : n<k
    · have z1 : (n+1)-k=0 := by omega
      have z2 : 2*n-s=0 := by dsimp [k] at small; omega
      rw [z1,z2,show n-k=0 by omega]; rfl
    · rw [show n+1-k=(n-k)+1 by omega,pref_succ _ _ hd]
      congr 2
      dsimp [k] at *
      omega
def feeRow (a : Shape) (q s : ℕ) : ℕ :=
  let k := min q (min a.t (a.j/2))+1
  if a.j ≤ s then count a.j a.t q*s else
    count a.j a.t q*s + (k*tri (a.j+1-s) - correction s k)
theorem feeRow_eq (a : Shape) (q s : ℕ) : fast a q s=feeRow a q s := by
  simp only [fast,feeRow,correction_eq]
end Koala6971.IndexCard
end Merged_Layer6971IndexPrefix
set_option Elab.async false
namespace Koala6971.LayerCard
open K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1 Finset
open Koala6993.TrimBank Koala6971.IndexCard
open scoped BigOperators
private noncomputable def w (a : Shape) (q : ℕ) (s : Slot a q) : ℕ := weight (exponent a q s)
private theorem bound (a : Shape) (q : ℕ) (s : Slot a q) : w a q s ≤ a.j := by
  have h := s.2.isLt
  have k := s.1.isLt
  simp only [Nat.lt_succ_iff,le_min_iff] at h k
  simp [w,weight,exponent]
  omega
private theorem slots (a : Shape) (q : ℕ) : Fintype.card (Slot a q)=count a.j a.t q := by
  rw [←grade_count]
  simp only [Slot,Fintype.card_sigma,Fintype.card_fin,gradeCount]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => min (q-k) (a.j-2*k)+1) _
private theorem max_sum (a : Shape) (q s : ℕ) :
    (∑ x : Slot a q, max s (w a q x)) = row a q s := by
  unfold row
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  simp [w,weight,exponent,Nat.add_comm]
def charge (a : Shape) (T q c : ℕ) : ℕ :=
  if q<a.j then count a.j a.t q*(T-q) else
    feeRow a q c + feeRow a q (T+c-q) - (count a.j a.t q*c + feeRow a q 0)
open Koala6985.Raw
abbrev LayerTests (a : Shape) (T q c : ℕ) :=
  (Σ s : Slot a q, Fin (weight (exponent a q s)-c)) ⊕
  (Σ s : Slot a q, Fin (T-(q+weight (exponent a q s)-c)))
theorem card (a : Shape) (T q c : ℕ) (hc : c≤q)
    (small : q<a.j → c=0 ∧ a.j≤T-q) :
    Fintype.card (LayerTests a T q c) = charge a T q c := by
  classical
  change Fintype.card ((Σ x : Slot a q, Fin (w a q x-c)) ⊕
    (Σ x : Slot a q, Fin (T-(q+w a q x-c)))) = _
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,charge]
  split
  · rename_i h
    obtain ⟨rfl,hq⟩ := small h
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x : Slot a q, (T - q) := by
        apply sum_congr rfl
        intro x _
        have := bound a q x
        omega
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, slots]
  · rename_i h
    have full : ∀ s, row a q s=feeRow a q s := fun s =>
      (row_eq a q s (by omega)).trans (feeRow_eq ..)
    have eq : ∀ x : Slot a q,
        ((w a q x-c)+(T-(q+w a q x-c)))+(c+w a q x) =
          max c (w a q x)+max (T+c-q) (w a q x) := by
      intro x
      omega
    have tot := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => eq x)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      slots, max_sum, full] at tot
    have wsum : (∑ x : Slot a q, w a q x) = feeRow a q 0 := by
      simpa using (max_sum a q 0).trans (full 0)
    rw [wsum] at tot
    omega
def cdf (J n : ℕ) := ((min (J+1) n +1)^2)/4
def locate (J T q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | n+1, l, r =>
    if l≥r then l else
    let m := (l+r)/2
    if cdf J (J+1) - cdf J (m+1) ≤ cdf J (T+m+1-q) then locate J T q n l m
    else locate J T q n (m+1) r
def center (a : Shape) (T q : ℕ) :=
  if q<a.j ∨ 0 < Koala6984.Shift.count a T q then 0 else min q (locate a.j T q 12 0 a.j)
theorem center_le (a : Shape) (T q : ℕ) : center a T q≤q := by
  unfold center; split
  · omega
  · exact min_le_left ..

def gate (a : Shape) (T q z : ℕ) := min (center a T q) z
/-- Exact raw debit, split where the weight ceiling first binds. -/
def base (a : Shape) (q z : ℕ) :=
  let n := min q (min a.t (a.j/2))+1
  let m := min n (a.j-q)
  (choose3 (q+m+1-z) - choose3 (q+1-z)) + (n-m)*tri (a.j+1-z) - correction z n

private theorem tri_seq (q z m : ℕ) :
    (∑ k ∈ range m, tri (q+k+1-z)) + choose3 (q+1-z) = choose3 (q+m+1-z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,add_right_comm,ih]
    by_cases h : q+m+1 < z
    · simp [Nat.sub_eq_zero_of_le h.le,
        Nat.sub_eq_zero_of_le (by omega : q+(m+1)+1 ≤ z),tri]
    rw [show q+(m+1)+1-z=(q+m+1-z)+1 by omega,choose3_eq,choose3_eq,
      Nat.choose_succ_succ' _ 2,Nat.choose_two_right]
    rw [add_comm]
    rfl

private theorem upper_sum (q J z n : ℕ) :
    (∑ k ∈ range n, tri (min (q+k) J + 1 - z)) =
      (choose3 (q+min n (J-q)+1-z)-choose3 (q+1-z)) + (n-min n (J-q))*tri (J+1-z) := by
  let m := min n (J-q)
  have he : n = m + (n-m) := by unfold m;omega
  have ha : (∑ k ∈ range m, tri (min (q+k) J + 1 - z)) =
      choose3 (q+m+1-z) - choose3 (q+1-z) := by
    refine Eq.trans ?_ (Nat.eq_sub_of_add_eq (tri_seq q z m))
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [min_eq_left (by unfold m at *;omega : q+k ≤ J)]
  have hb : (∑ k ∈ range (n-m), tri (min (q+(m+k)) J + 1 - z)) =
      (n-m)*tri (J+1-z) := by
    conv_rhs => rw [← card_range (n-m),← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [min_eq_right (by unfold m at *;omega : J ≤ q+(m+k))]
  conv_lhs => rw [he,sum_range_add]
  rw [ha,hb]

theorem base_card (a : Shape) (q z : ℕ) :
    Fintype.card (Free a q z) = base a q z := by
  classical
  let n := min q (min a.t (a.j/2))+1
  let len (k : ℕ) := min (q-k) (a.j-2*k)+1
  have hcard : Fintype.card (Free a q z) =
      ∑ k ∈ range n, ∑ l ∈ range (len k), (2*k+l-z) := by
    unfold Free
    simp only [Fintype.card_sigma,Fintype.card_fin]
    unfold thresh
    rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro l _
    simp [weight,exponent,Nat.add_comm]
  have h : ∀ k ∈ range n, (∑ l ∈ range (len k), (2*k+l-z)) + tri (2*k-z) =
      tri (min (q+k) a.j+1-z) := by
    intro k hk
    have hn := mem_range.mp hk
    have he : 2*k+len k = min (q+k) a.j + 1 := by unfold n len at *; omega
    rw [excess_slice,he]
  have all := sum_congr rfl h
  rw [sum_add_distrib,← hcard, ← sumN_eq (fun k => tri (2*k-z)), correction_eq, upper_sum] at all
  exact Nat.eq_sub_of_add_eq all

theorem total_card (a : Shape) (T q z : ℕ) (hu : 2*a.j ≤ T) :
    Fintype.card (Stored a T q (gate a T q z) z) + Fintype.card (Free a q z) +
      Fintype.card (Slot a q)*Koala6984.Shift.count a T q =
      charge a T q (gate a T q z) := by
  classical
  have hc : gate a T q z ≤ q := (min_le_left _ _).trans (center_le ..)
  have he : gate a T q z ≤ thresh a q z := by
    exact min_le_right _ _
  rw [← card _ _ _ _ hc (fun h => ⟨by simp [gate, center, h], by omega⟩)]
  have heq : Fintype.card (Slot a q) * Koala6984.Shift.count a T q =
      ∑ _s : Slot a q, Koala6984.Shift.count a T q := by
    rw [sum_const,card_univ,smul_eq_mul]
  rw [heq]
  unfold Stored Free LayerTests
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have hx := bound a q x
  unfold w at hx
  unfold Koala6984.Shift.count
  omega

/-- For q below the index limit, each slice first fills an ordinary triangle,
then joins the part whose index truncation is active. -/
def rebate (a : Shape) (q : ℕ) :=
  let n := min q (min a.t (a.j/2))+1
  let l := min n (a.j+1-q)
  (choose3 (q+2) - choose3 (q+2-l)) + affine (n-l) (a.j+1-2*l) 2 * (q-1150)

private theorem descending (q l : ℕ) (hl : l ≤ q+1) :
    (∑ k ∈ range l, tri (q-k+1)) = choose3 (q+2) - choose3 (q+2-l) := by
  apply Nat.eq_sub_of_add_eq
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,add_assoc]
    have eq : tri (q-l+1) + choose3 (q+2-(l+1)) = choose3 (q+2-l) := by
      rw [show q+2-l=(q-l+1)+1 by omega, show q+2-(l+1)=q-l+1 by omega,
        choose3_eq, choose3_eq, Nat.choose_succ_succ' (q-l+1) 2, Nat.choose_two_right]
      rfl
    rw [eq]
    exact ih (by omega)

private theorem short_sum (m n v : ℕ) (hm : n ≤ m) (hv : 2*m = n+2*v) :
    ∑ i ∈ range (n+1), (m-i) = (n+1)*v := by
  have hh : ∀ i ∈ range (n+1), (m-i)+(m-(n+1-1-i)) = 2*v := by
    intro i hi
    have := mem_range.mp hi
    omega
  have eq := sum_congr (s₁:=range (n+1)) rfl hh
  rw [sum_add_distrib,Finset.sum_range_reflect (fun i => m-i),sum_const,card_range,smul_eq_mul] at eq
  rw [mul_left_comm _ 2] at eq
  omega

private theorem rebate_sum (a : Shape) (q : ℕ) (hJ : a.j = 2300) :
    (∑ s : Slot a q, (q-s.1.val-s.2.val)) = rebate a q := by
  let n := min q (min a.t (a.j/2))+1
  let l := min n (a.j+1-q)
  let len (k : ℕ) := min (q-k) (a.j-2*k)+1
  have hl : l ≤ n := min_le_left _ _
  have hn : n ≤ q+1 := by unfold n;omega
  have hq : ∀ i<n, i≤q ∧ 2*i≤a.j := by
    intro i hi; unfold n at hi;omega
  have he : (∑ s : Slot a q, (q-s.1.val-s.2.val)) =
      ∑ k ∈ range n, ∑ i ∈ range (len k), (q-k-i) := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    rw [← Fin.sum_univ_eq_sum_range]
  rw [he]
  have hs : (∑ k ∈ range l, ∑ i ∈ range (len k), (q-k-i)) =
      choose3 (q+2) - choose3 (q+2-l) := by
    rw [← descending q l (hl.trans hn)]
    apply sum_congr rfl
    intro k hk
    have h := mem_range.mp hk
    have hx := hq k (h.trans_le hl)
    have ht : len k = q-k+1 := by unfold len; unfold l at h;omega
    rw [ht]
    have hsum := Finset.sum_range_reflect (fun i : ℕ => i) (q-k+1)
    rw [Nat.add_sub_cancel,Finset.sum_range_id] at hsum
    exact hsum
  have ht : (∑ k ∈ range (n-l), ∑ i ∈ range (len (l+k)), (q-(l+k)-i)) =
      affine (n-l) (a.j+1-2*l) 2 * (q-1150) := by
    rw [← affine_eq _ _ _ (by intro i hi; have := hq (l+i) (by omega);omega),sum_mul]
    apply sum_congr rfl
    intro k hk
    have hi := mem_range.mp hk
    have h := hq (l+k) (by omega)
    have he : l=n ∨ l=a.j+1-q := by unfold l;omega
    have hm : len (l+k) = a.j + 1 - 2*l - 2*k := by unfold len;omega
    have hv : a.j + 1 - 2*l - 2*k = (a.j-2*(l+k))+1 := by omega
    rw [hm,hv]
    exact short_sum _ _ _ (by omega) (by omega)
  conv_lhs => rw [show n=l+(n-l) by omega,sum_range_add]
  rw [hs,ht]
  rfl

private theorem average (a : Shape) (q C : ℕ) (hJ : a.j = 2300) (hC : a.b ≤ C) (hq : q ≤ a.b) :
    (∑ s : Slot a q, Koala6984.Shift.span a q C s) +
        rebate a q = Fintype.card (Slot a q)*(C+1+(a.b-q)) := by
  rw [← rebate_sum a q hJ, ← sum_add_distrib]
  calc
    _ = ∑ _s : Slot a q, (C+1+(a.b-q)) := by
      refine sum_congr rfl fun s _ => ?_
      unfold Koala6984.Shift.span
      omega
    _ = _ := by rw [sum_const,card_univ, smul_eq_mul]

theorem saved (a : Shape) (T q C : ℕ) (hJ : a.j = 2300) (hC : a.b ≤ C) (hq : q ≤ a.b) :
    Fintype.card (Koala6984.Shift.Stored a T q C) +
        Koala6984.Shift.count a T q * rebate a q =
      Fintype.card (Slot a q)*Koala6984.Shift.count a T q * (C+1+(a.b-q)) := by
  classical
  unfold Koala6984.Shift.Stored
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin]
  rw [← mul_sum, mul_comm (Fintype.card (Slot a q)), mul_assoc, ← mul_add, average a q C hJ hC hq]

open Koala6985.Mean
def tailRebate (a:Shape) (T q z:ℕ) :=
  if z=0 then floorSaving (min a.j (T-q)) q a.j else 0

private theorem tail_sum (a:Shape) (T q z:ℕ) (hT:a.j ≤ 2*a.t) :
    tailRebate a T q z ≤ ∑ ix : Stored a T q (gate a T q z) z, discount ix:=by
  classical
  unfold tailRebate
  split
  · rename_i h
    subst z
    rw [show gate a T q 0=0 by simp [gate]]
    unfold Stored
    rw [Fintype.sum_sum_type]
    refine le_trans ?_ (Nat.le_add_left _ _)
    rw [Fintype.sum_sigma]
    let v := min a.j (T-q)
    let n := min q (min a.t (a.j/2))+1
    have r (x:Slot a q):
        (∑ i:Fin (T-(q+weight (exponent a q x)-0+Koala6984.Shift.count a T q)),
          discount (a:=a) (T:=T) (q:=q) (c:=0) (z:=0) (.inr ⟨x,i⟩)) =
        ∑ s ∈ range (v-2*x.1.val-x.2.val),excess v q a.j x.1.val x.2.val s:=by
      simp only [discount,and_self,ite_true]
      rw [Fin.sum_univ_eq_sum_range
        (fun s => Koala6986.Promote.gain (min a.j (T-q)) q a.j s)]
      rw [show T-(q+weight (exponent a q x)-0+Koala6984.Shift.count a T q) =
          v-2*x.1.val-x.2.val from by
          simp [weight,exponent,Koala6984.Shift.count,v]; omega]
      rfl
    simp_rw [r]
    refine (saving v q a.j n (by unfold v n;omega)).trans ?_
    unfold Slot
    rw [Fintype.sum_sigma]
    unfold n
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_le_sum (fun m _ => by
      unfold Koala6985.Mean.slice
      rw [Fin.sum_univ_eq_sum_range
        (fun j => ∑ s ∈ range (v-2*m.val-j),excess v q a.j m.val j s)]
      apply sum_le_sum_of_subset
      apply range_mono
      unfold v
      omega)
  · exact Nat.zero_le _

private theorem cap_row (a:Shape) (T q C z:ℕ) (hT:a.j ≤ 2*a.t) (hC:a.b ≤ C) (hq:q ≤ a.b):
    Fintype.card (Σ ix:Stored a T q (gate a T q z) z,Fin (C+1+(a.b-q)-discount ix))
        + tailRebate a T q z ≤
      Fintype.card (Stored a T q (gate a T q z) z) * (C+1+(a.b-q)) := by
  classical
  rw [Fintype.card_sigma]
  refine (Nat.add_le_add_left (tail_sum a T q z hT) _).trans ?_
  rw [←sum_add_distrib,←card_univ,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro ix _
  rw [Fintype.card_fin]
  apply le_of_eq
  apply Nat.sub_add_cancel
  cases ix with
  | inl x => exact Nat.zero_le _
  | inr x =>
    have h := x.1.1.isLt
    simp only [Nat.lt_succ_iff,le_min_iff] at h
    simp only [discount]
    split
    · have hv:=min_le_left a.j (T-q)
      unfold Koala6986.Promote.gain Koala6986.Promote.credit
      generalize min a.j (T-q) = v at hv ⊢
      omega
    · omega

def debitRow (a : Shape) (T C z q : ℕ) :=
  charge a T q (gate a T q z)*(C+1+(a.b-q)) - base a q z * (a.b-q) -
    Koala6984.Shift.count a T q * rebate a q - tailRebate a T q z + Koala6986.Promote.fee a T q z
def cost (a : Shape) (u C z : ℕ) := sumN (debitRow a (a.b+a.j-u) C z) (a.b+1)
theorem debit (a : Shape) (u C z : ℕ) (hu : u+a.j≤a.b) (hJ : a.j = 2300) (hC : a.b ≤ C) (hT : a.j ≤ 2*a.t) :
    Koala6971.PoleRanks.testDebit a u C z
      (fun q => Stored a (a.b+a.j-u) q.val (gate a (a.b+a.j-u) q.val z) z) (fun _ ix => discount ix) ≤
      cost a u C z := by
  unfold Koala6971.PoleRanks.testDebit cost
  rw [sumN_eq,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro q _
  unfold debitRow
  dsimp only
  rw [← total_card _ _ _ _ (by omega), ← base_card, add_mul, add_mul,
    mul_add (Fintype.card (Free a q.val z)) (C+1),
    ← saved a _ q.val C hJ hC (Nat.le_of_lt_succ q.isLt)]
  have h := cap_row a (a.b+a.j-u) q.val C z hT hC (Nat.le_of_lt_succ q.isLt)
  have hmore := Koala6986.Promote.charge a (a.b+a.j-u) q.val z
  omega
end Koala6971.LayerCard
end
