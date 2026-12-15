import ProximityPrize.SubmissionLower.Fast050

/-!
## Shared seed constraints at a simple pole

The public 9c7c362a construction clears the denominator of the centred
Taylor row separately in every grade. Group its summands by the original
grade b-s. Each fixed source coefficient then contributes a *single*
seed polynomial across many tests. Its denominator already carries s
powers of D. Removing just δ-s coefficients when s < δ therefore saves δ
equations in every target test.
-/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Koala6984.Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_2
open scoped Polynomial BigOperators

private abbrev M := SeedVar →₀ ℕ
private abbrev Poly := Polynomial Geom

private def matchSlot (a : Shape) (s i j : ℕ) (m : M) : Prop :=
  a.b - grade m = s ∧ m (some 1) = i ∧ m (some 2) = j

private def term (a : Shape) (α : Geom) (n s i j : ℕ) (m : M) : Poly →ₗ[Geom] Poly := by
  classical
  exact if matchSlot a s i j m then
    ((Polynomial.lcoeff Geom n).comp (Polynomial.taylor α)).smulRight
      (Polynomial.X ^ m none)
    else 0

/-- Source grade b-s, X-Taylor order n, Y₁ exponent i and Y₂ exponent j. -/
def slice (a : Shape) (α : Geom) (n s i j : ℕ) : PhysicalRow →ₗ[Geom] Poly :=
  (Finsupp.lsum Geom (term a α n s i j)).comp
    (AddMonoidAlgebra.coeffLinearEquiv Geom).toLinearMap

open Classical in
private theorem slice_eq (a : Shape) (α : Geom) (n s i j : ℕ) (F : PhysicalRow) :
    slice a α n s i j F = ∑ m ∈ F.support,
      if matchSlot a s i j m then ((F.coeff m).taylor α).coeff n •
        (Polynomial.X ^ m none : Poly) else 0 := by
  change Finsupp.lsum Geom (term a α n s i j) F.coeff = _
  rw [Finsupp.lsum_apply]
  apply Finset.sum_congr rfl
  intro m _
  change term a α n s i j m (F.coeff m) = _
  by_cases h : matchSlot a s i j m <;> simp [term, h]

private theorem slice_degree {C : ℕ} {F : PhysicalRow} (hc : seedDegree F ≤ C)
    (a : Shape) (α : Geom) (n s i j : ℕ) : (slice a α n s i j F).natDegree ≤ C := by
  classical
  rw [slice_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  split
  · exact (Polynomial.natDegree_smul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans
        ((MvPolynomial.monomial_le_degreeOf none hm).trans hc))
  · simp

private def shift (m : M) (k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 (m (some 1)) + Finsupp.single 2 (m (some 2))

private theorem shift_iff (m : M) (k : ℕ) (e : Fin 3 →₀ ℕ) :
    shift m k = e ↔ k = e 0 ∧ m (some 1) = e 1 ∧ m (some 2) = e 2 := by
  constructor
  · rintro rfl
    simp [shift, Finsupp.add_apply]
  · rintro ⟨h₀,h₁,h₂⟩
    ext l
    fin_cases l <;> simp [shift, Finsupp.add_apply, h₀, h₁, h₂]

private def factor (a : Shape) (N D : Poly) (q s : ℕ) (e : Fin 3 →₀ ℕ) : Poly :=
  Polynomial.C ((e 0 + (a.b - q - s)).choose (e 0) : Geom) *
    N ^ (a.b - q - s) * D ^ s

open Classical in
private theorem entry (a : Shape) (N D : Poly) (q : ℕ) (e : Fin 3 →₀ ℕ)
    (he : e 0 + e 1 + e 2 = q) (hqmax : q ≤ a.b) (m : M) (hb : grade m ≤ a.b) (v : Geom) :
    (∑ k ∈ Finset.range (m (some 0) + 1),
        if shift m k = e then v • clearedFactor a N D m k else 0) =
      ∑ s ∈ Finset.range (a.b - q + 1),
        (if matchSlot a s (e 1) (e 2) m then v • (Polynomial.X ^ m none : Poly)
          else 0) * factor a N D q s e := by
  by_cases h : e 0 ≤ m (some 0) ∧ m (some 1) = e 1 ∧ m (some 2) = e 2
  · have hq : q ≤ grade m := by unfold grade; omega
    have h₁ : e 0 ∈ Finset.range (m (some 0) + 1) := Finset.mem_range.mpr (by omega)
    have h₂ : a.b - grade m ∈ Finset.range (a.b - q + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem _ h₁]
    · rw [Finset.sum_eq_single_of_mem _ h₂]
      · rw [ite_eq_left ((shift_iff ..).mpr ⟨rfl, h.2⟩), ite_eq_left (show
          matchSlot a (a.b - grade m) (e 1) (e 2) m from ⟨rfl,h.2⟩)]
        have hr : a.b - q - (a.b - grade m) = m (some 0) - e 0 := by
          unfold grade at *; omega
        rw [clearedFactor, factor, hr, Nat.add_sub_of_le h.1, Polynomial.smul_eq_C_mul,
          Polynomial.smul_eq_C_mul]
        ring
      · intro s _ hs
        rw [ite_eq_right (show ¬matchSlot a s (e 1) (e 2) m from fun h' => hs h'.1.symm), zero_mul]
    · intro k _ hk
      exact ite_eq_right (fun hh => hk ((shift_iff ..).mp hh).1)
  · rw [Finset.sum_eq_zero]
    · symm
      apply Finset.sum_eq_zero
      intro s hs
      have hn : ¬matchSlot a s (e 1) (e 2) m := by
        intro hh
        have ht := Finset.mem_range.mp hs
        unfold matchSlot grade at hh
        unfold grade at hb
        omega
      rw [ite_eq_right hn, zero_mul]
    · intro k hk
      refine ite_eq_right (fun hh => h ?_)
      have ht := Finset.mem_range.mp hk
      have hh' := (shift_iff ..).mp hh
      exact ⟨by omega, hh'.2⟩

private theorem regroup {a : Shape} (α : Geom) (N D : Poly) (q : Fin (a.b + 1))
    {F : PhysicalRow} (hF : Caps a F) (c : JetCoeff a q.val) :
    cleared a α N D q F c = ∑ s ∈ Finset.range (a.b - q.val + 1),
      slice a α c.1.val s c.2.2.val c.2.1.val F *
        factor a N D q.val s (exponent a q.val c.2) := by
  classical
  rw [cleared_apply]
  simp only [slice_eq, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  have he : exponent a q.val c.2 0 + exponent a q.val c.2 1 +
      exponent a q.val c.2 2 = q.val := by
    have h₂ : c.2.1.val ≤ q.val :=
      (Nat.le_of_lt_succ c.2.1.isLt).trans (min_le_left ..)
    have h₁ : c.2.2.val ≤ q.val - c.2.1.val :=
      (Nat.le_of_lt_succ c.2.2.isLt).trans (min_le_left ..)
    change q.val - c.2.1.val - c.2.2.val + c.2.2.val + c.2.1.val = q.val
    omega
  exact entry a N D _ _ he (Nat.le_of_lt_succ q.isLt) m (support_bounds hF hm).1 (((F.coeff m).taylor α).coeff c.1.val)

/-- At a finite zero of D the savings occur at low Taylor orders.
For constant D they occur at the upper end of the degree interval. -/
structure Frame (D : Poly) (δ : ℕ) where
  ρ : Geom
  lo : ℕ
  hi : ℕ
  total : lo + hi = δ
  lower : lo = 0 ∨ Polynomial.X ∣ D.taylor ρ
  upper : hi = 0 ∨ D.natDegree = 0

theorem frame (D : Poly) (δ : ℕ) (hne : D ≠ 0) : Nonempty (Frame D δ) := by
  by_cases hd : D.natDegree = 0
  · exact ⟨⟨0, 0, δ, Nat.zero_add _, Or.inl rfl, Or.inr hd⟩⟩
  have hdeg : D.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hne]
    exact_mod_cast hd
  obtain ⟨ρ,hρ⟩ := IsAlgClosed.exists_root D hdeg
  refine ⟨⟨ρ, δ, 0, Nat.add_zero _, Or.inr ?_, Or.inl rfl⟩⟩
  apply Polynomial.X_dvd_iff.mpr
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.taylor_eval, zero_add]
  exact hρ

variable {D : Poly} {δ : ℕ}

def boundary (f : Frame D δ) (C s : ℕ) (r : Fin (δ-s)) : ℕ :=
  if r.val < f.lo - s then r.val else C + 1 - (δ-s) + r.val

abbrev Triangle (δ : ℕ) := Σ s : Fin δ, Fin (δ-s.val)

abbrev SourceIndex (a : Shape) (δ : ℕ) :=
  JetCoeff a a.b × Triangle δ

private theorem triangleSum (δ : ℕ) :
    (∑ s : Fin δ, (δ-s.val)) * 2 = δ * (δ+1) := by
  induction δ with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    have eq : (∑ s : Fin d, (d+1-s.succ.val)) = ∑ s : Fin d, (d-s.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ]
      omega
    rw [eq, Fin.val_zero, Nat.sub_zero, Nat.add_mul, ih]
    ring

theorem triangleCard (δ : ℕ) : Fintype.card (Triangle δ) = δ*(δ+1)/2 := by
  unfold Triangle
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← triangleSum, Nat.mul_div_cancel _ (by decide : 0 < 2)]

def shared (a : Shape) (α : Geom) (C : ℕ) (f : Frame D δ) :
    PhysicalRow →ₗ[Geom] (SourceIndex a δ → Geom) :=
  LinearMap.pi fun i =>
    (Polynomial.lcoeff Geom (boundary f C i.2.1.val i.2.2)).comp
      ((Polynomial.taylor f.ρ).comp
        (slice a α i.1.1.val i.2.1.val i.1.2.2.val i.1.2.1.val))

private def extendSlot {a : Shape} (q : Fin (a.b + 1)) (e : Slot a q.val) :
    Slot a a.b :=
  ⟨⟨e.1.val, by
      have h := e.1.isLt
      have := q.isLt
      omega⟩, ⟨e.2.val, by
      change e.2.val < min (a.b - e.1.val) (a.j - 2 * e.1.val) + 1
      have h := e.2.isLt
      have := q.isLt
      omega⟩⟩

private theorem top_slice {a : Shape} {α : Geom} {C : ℕ} {F : PhysicalRow}
    {f : Frame D δ} (hc : seedDegree F ≤ C) (hδ : δ ≤ C)
    (h : shared a α C f F = 0) (q : Fin (a.b + 1)) (c : JetCoeff a q.val)
    (s : ℕ) (hs : s < δ) :
    let p := slice a α c.1.val s c.2.2.val c.2.1.val F
    (Polynomial.X ^ (f.lo-s) ∣ p.taylor f.ρ) ∧ p.natDegree + (f.hi-s) ≤ C := by
  let p := slice a α c.1.val s c.2.2.val c.2.1.val F
  have hz (r : Fin (δ-s)) : (p.taylor f.ρ).coeff (boundary f C s r) = 0 :=
    congrFun h ((c.1, extendSlot q c.2), ⟨⟨s,hs⟩, r⟩)
  have ht := f.total
  change (Polynomial.X ^ (f.lo-s) ∣ p.taylor f.ρ) ∧ p.natDegree + (f.hi-s) ≤ C
  constructor
  · apply Polynomial.X_pow_dvd_iff.mpr
    intro k hk
    have hv := hz ⟨k, by omega⟩
    simpa only [boundary, ite_eq_left hk] using hv
  · have hp : (p.taylor f.ρ).natDegree ≤ C := by
      rw [Polynomial.natDegree_taylor]
      exact slice_degree hc _ _ _ _ _ _
    have hd : (p.taylor f.ρ).natDegree ≤ C - (f.hi-s) := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      by_cases hle : k ≤ C
      · let r : Fin (δ-s) := ⟨k - (C + 1 - (δ-s)), by omega⟩
        have hb : boundary f C s r = k := by
          unfold boundary
          simp only [r]
          split <;> omega
        rw [← hb]
        exact hz r
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Polynomial.natDegree_taylor] at hd
    omega

private theorem product_bound {N : Poly} {f : Frame D δ} {C : ℕ}
    (hn : N.natDegree ≤ 1) (hd : D.natDegree ≤ 1)
    (a : Shape) (q s : ℕ) (e : Fin 3 →₀ ℕ) (p : Poly)
    (hs : s ≤ a.b - q) (hp : p.natDegree ≤ C)
    (htop : s < δ → Polynomial.X ^ (f.lo-s) ∣ p.taylor f.ρ ∧ p.natDegree + (f.hi-s) ≤ C) :
    (Polynomial.X ^ f.lo ∣ (p * factor a N D q s e).taylor f.ρ) ∧
      (p * factor a N D q s e).natDegree + f.hi ≤ C + (a.b - q) := by
  have ht := f.total
  constructor
  · rw [Polynomial.taylor_mul]
    have hleft : Polynomial.X ^ (f.lo-s) ∣ p.taylor f.ρ := by
      by_cases h : s < δ
      · exact (htop h).1
      · simp [show f.lo-s = 0 by omega]
    rcases f.lower with hl|hl
    · simp [hl]
    have hright : Polynomial.X ^ s ∣ (factor a N D q s e).taylor f.ρ := by
      rw [factor, Polynomial.taylor_mul, Polynomial.taylor_pow]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hl s) _
    exact (pow_dvd_pow (Polynomial.X : Poly) (by omega : f.lo ≤ (f.lo-s)+s)).trans
      (by rw [pow_add]; exact mul_dvd_mul hleft hright)
  · have hN : (N ^ (a.b - q - s)).natDegree ≤ a.b - q - s :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (a.b - q - s) hn)
    have hD : (D ^ s).natDegree ≤ s :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left s hd)
    have hb : (p * factor a N D q s e).natDegree ≤
        p.natDegree + ((a.b - q - s) + (D ^ s).natDegree) := by
      unfold factor
      apply Polynomial.natDegree_mul_le.trans
      apply Nat.add_le_add_left
      apply Polynomial.natDegree_mul_le.trans
      exact Nat.add_le_add_right ((Polynomial.natDegree_C_mul_le _ _).trans hN) _
    have trim : p.natDegree + (f.hi-s) ≤ C := by
      by_cases h : s < δ
      · exact (htop h).2
      · simpa [show f.hi-s = 0 by omega] using hp
    rcases f.upper with hu|hu
    · omega
    have hzero : (D ^ s).natDegree ≤ 0 :=
      Polynomial.natDegree_pow_le.trans (by simp [hu])
    omega

private theorem entry_bound {a : Shape} {α : Geom} {C : ℕ} {F : PhysicalRow}
    {N : Poly} {f : Frame D δ} (hF : Caps a F) (hc : seedDegree F ≤ C) (hδ : δ ≤ C)
    (hn : N.natDegree ≤ 1) (hd : D.natDegree ≤ 1)
    (h : shared a α C f F = 0) (q : Fin (a.b + 1)) (c : JetCoeff a q.val) :
    Polynomial.X ^ f.lo ∣ (cleared a α N D q F c).taylor f.ρ ∧
      (cleared a α N D q F c).natDegree + f.hi ≤ C + (a.b - q.val) := by
  have ht := f.total
  rw [regroup α N D q hF c]
  have each (s : ℕ) (hs : s ∈ Finset.range (a.b - q.val + 1)) :=
    product_bound (f := f) hn hd a q.val s (exponent a q.val c.2)
      (slice a α c.1.val s c.2.2.val c.2.1.val F)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hs)) (slice_degree hc _ _ _ _ _ _)
      (top_slice hc hδ h q c s)
  constructor
  · rw [map_sum]
    exact Finset.dvd_sum fun s hs => (each s hs).1
  · apply (Nat.le_sub_iff_add_le (by omega : f.hi ≤ C + (a.b - q.val))).mp
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro s hs
    have := (each s hs).2
    omega

/-- It suffices to read the remaining interval of seed coefficients. -/
theorem test_zero {a : Shape} {α : Geom} {C : ℕ} {F : PhysicalRow}
    {N : Poly} {f : Frame D δ} (hF : Caps a F) (hc : seedDegree F ≤ C) (hδ : δ ≤ C)
    (hD : D ≠ 0) (hn : N.natDegree ≤ 1) (hd : D.natDegree ≤ 1)
    (h : shared a α C f F = 0) (q : Fin (a.b + 1)) (w : JetCoeff a q.val → Geom)
    (hz : ∀ k : Fin (C+1+(a.b-q.val)-δ),
      ((clearedTest w (cleared a α N D q) F).taylor f.ρ).coeff (f.lo+k.val) = 0) :
    dot a α q.val w (centered (seedMap N / seedMap D) F) = 0 := by
  classical
  let p := clearedTest w (cleared a α N D q) F
  have each := entry_bound (N := N) hF hc hδ hn hd h q
  have ht := f.total
  have hl : Polynomial.X ^ f.lo ∣ p.taylor f.ρ := by
    rw [show p = _ from clearedTest_apply w (cleared a α N D q) F, map_sum]
    apply Finset.dvd_sum
    intro c _
    rw [Polynomial.smul_eq_C_mul, Polynomial.taylor_mul]
    exact dvd_mul_of_dvd_right (each c).1 _
  have hu : (p.taylor f.ρ).natDegree ≤ C + (a.b - q.val) - f.hi := by
    rw [Polynomial.natDegree_taylor, show p = _ from clearedTest_apply w (cleared a α N D q) F]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro c _
    apply (Polynomial.natDegree_smul_le _ _).trans
    have := (each c).2
    omega
  have hp : p = 0 := by
    apply Polynomial.taylor_injective f.ρ
    rw [map_zero]
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < f.lo
    · exact Polynomial.X_pow_dvd_iff.mp hl k hk
    by_cases hk' : C + (a.b - q.val) - f.hi < k
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hv := hz ⟨k - f.lo, by omega⟩
    simpa only [Nat.add_sub_of_le (le_of_not_gt hk)] using hv
  have hne : seedMap D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD
  have hmap : seedMap p = seedMap D ^ (a.b - q.val) *
      dot a α q.val w (centered (seedMap N / seedMap D) F) := by
    unfold p
    rw [clearedTest_apply, dot, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Algebra.smul_def, map_mul, map_cleared hne hF q c,
      IsScalarTower.algebraMap_apply Geom (Polynomial Geom) GenericSeed]
    unfold seedMap
    ring
  rw [hp, map_zero] at hmap
  exact (mul_eq_zero.mp hmap.symm).resolve_left (pow_ne_zero _ hne)

#print axioms test_zero

end
end Koala6984.Seed


/- The local rank estimate is independent of the global interpolation bank.
The test-space convention follows Koala6971.PoleRanks in TrimBankCore. -/
namespace Koala6984.SeedRank
noncomputable section
set_option maxHeartbeats 1500000
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_2
open Koala6984.Seed
open scoped Polynomial BigOperators

def shorter (a : Shape) (u : ℕ) : Shape := ⟨a.b+a.j-u,0,0⟩
def Good (a : Shape) (u : ℕ) (tests : ∀ q : Fin (a.b+1), Type) : Prop :=
  ∀ α : Geom, ∃ w : ∀ q : Fin (a.b+1), tests q → JetCoeff a q.val → Geom,
    ∀ G : RawRow, (∀ e ∈ G.support, admissible a e) →
      (∀ (q : Fin (a.b+1)) (i : tests q), dot a α q.val (w q i) G = 0) →
      (MvPolynomial.C (localPole α) : RawRow)^(a.b+a.j-u) ∣ canonical (localPole α) G
def testDebit (a : Shape) (C : ℕ) (tests : ∀ q : Fin (a.b+1), Type)
    [∀ q, Fintype (tests q)] : ℕ := ∑ q, Fintype.card (tests q) * (C+1+(a.b-q.val))
def stripCost (a : Shape) (C δ total : ℕ) : ℕ :=
  (a.b + a.j) * gradeCount a a.b * (δ*(δ+1)/2) +
    total

private theorem shorter_sum (a : Shape) (C δ : ℕ) (hδ : δ ≤ C)
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)] :
    (∑ q, Fintype.card (tests q) * (C + 1 + (a.b - q.val) - δ)) ≤
      testDebit a (C-δ) tests := by
  apply Finset.sum_le_sum
  intro q _
  exact Nat.mul_le_mul_left _ (by omega)

private theorem slots (a : Shape) (q : ℕ) :
    Fintype.card (Slot a q) = gradeCount a q := by
  simp only [Slot,Fintype.card_sigma,Fintype.card_fin,gradeCount]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => min (q-k) (a.j-2*k)+1) _

private theorem simple_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C δ : ℕ) (hδ : δ ≤ C) (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (fit : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C)
    (α : Geom) (hr : P.H.IsRoot α) (hs : P.H.derivative.eval α ≠ 0) :
    codimIn V (poleCondition P L (shorter a u) (localPole α)) ≤
      stripCost a C δ (testDebit a (C-δ) tests) := by
  classical
  obtain ⟨N,D,hD,hn,hd,hnorm⟩ := normalization P L α hr hs
  obtain ⟨w,hw⟩ := test α
  obtain ⟨fr⟩ := frame D δ hD
  let W := poleCondition P L (shorter a u) (localPole α)
  let E := (SourceIndex a δ → Geom) ×
    (∀ q : Fin (a.b+1), (tests q × Fin (C+1+(a.b-q.val)-δ)) → Geom)
  let f : V →ₗ[Geom] E := ((shared a α C fr).comp V.subtype).prod
    (LinearMap.pi fun q => LinearMap.pi fun ix =>
      (Polynomial.lcoeff Geom (fr.lo + ix.2.val)).comp ((Polynomial.taylor fr.ρ).comp
        ((clearedTest (w q ix.1) (cleared a α N D q)).comp V.subtype)))
  have hker : LinearMap.ker f ≤ W.comap V.subtype := by
    intro F hf
    obtain ⟨hc, hseed⟩ := fit F.val F.property
    have h0 := LinearMap.mem_ker.mp hf
    have htop : shared a α C fr F.val = 0 := congrArg Prod.fst h0
    change F.val ∈ poleCondition P L (shorter a u) (localPole α)
    apply (hnorm _ _).2
    change (MvPolynomial.C (localPole α) : RawRow)^(a.b+a.j-u) ∣ _
    apply hw _ (centered_admissible _ hc)
    intro q ix
    apply test_zero hc hseed hδ hD hn hd htop q (w q ix)
    intro k
    exact congrFun (congrFun (congrArg Prod.snd h0) q) (ix,k)
  have he := (V.equivSubtypeMap (W.comap V.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at he
  have ht : Module.finrank Geom (LinearMap.ker f) ≤ Module.finrank Geom (W.comap V.subtype) :=
    Cardinal.toNat_le_toNat (Submodule.rank_mono hker)
      ((Submodule.rank_le (W.comap V.subtype)).trans_lt (Module.rank_lt_aleph0 Geom ↥V))
  have h := LinearMap.finrank_range_add_finrank_ker (K := Geom) (V := ↥V) (V₂ := E) f
  have hrange := Submodule.finrank_le (LinearMap.range f)
  have hdim : Module.finrank Geom E ≤ stripCost a C δ (testDebit a (C-δ) tests) := by
    unfold E stripCost
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp only [SourceIndex, JetCoeff, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
      slots, triangleCard]
    exact Nat.add_le_add_left (shorter_sum a C δ hδ tests) _
  change codimIn V W ≤ _
  unfold codimIn
  omega

theorem separable_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C δ : ℕ) (hδ : δ ≤ C) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C) (hsep : P.H.Separable) :
    codimIn V (poleCondition P L (shorter a u) (liftX P.H)) ≤ P.H.natDegree * stripCost a C δ (testDebit a (C-δ) tests) := by
  classical
  let T : Finset Geom := ⟨P.H.roots, Polynomial.nodup_roots hsep⟩
  have hcard : T.card = P.H.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hroot (α : Geom) (hα : α ∈ T) : P.H.IsRoot α :=
    (Polynomial.mem_roots P.monic.ne_zero).mp hα
  have hprod : (∏ α ∈ T, localPole α) = liftX P.H := by
    have he : (∏ α ∈ T, (Polynomial.X - Polynomial.C α)) = P.H :=
      ((IsAlgClosed.splits P.H).eq_prod_roots_of_monic P.monic).symm
    change _ = Polynomial.mapRingHom (algebraMap Geom GenericSeed) P.H
    rw [← he, map_prod]
    simp [localPole]
  let W : Geom → Submodule Geom PhysicalRow := fun α => poleCondition P L (shorter a u) (localPole α)
  have hlocal (α : Geom) (hα : α ∈ T) : codimIn V (W α) ≤ stripCost a C δ (testDebit a (C-δ) tests) := by
    apply simple_bound P L a u C δ hδ V tests test clear α (hroot α hα)
    exact hsep.eval₂_derivative_ne_zero (RingHom.id Geom) (hroot α hα)
  have hsub : T.inf W ≤ poleCondition P L (shorter a u) (liftX P.H) := by
    intro F hF
    have hd (α : Geom) (hα : α ∈ T) :
        (MvPolynomial.C (localPole α) : RawRow) ^ (((shorter a u).b + (shorter a u).j)) ∣ restore P L F := by
      have hle : T.inf W ≤ W α := Finset.inf_le hα
      exact (mem_poleCondition P L (shorter a u) _ _).mp (hle hF)
    have hcop (α β : Geom) (hne : α ≠ β) :
        IsCoprime ((MvPolynomial.C (localPole α) : RawRow) ^ (((shorter a u).b + (shorter a u).j)))
          ((MvPolynomial.C (localPole β) : RawRow) ^ (((shorter a u).b + (shorter a u).j))) := by
      apply IsCoprime.pow
      apply IsCoprime.map (f := MvPolynomial.C)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr ((FaithfulSMul.algebraMap_injective Geom GenericSeed).ne hne)).isUnit
    have h := Finset.prod_dvd_of_coprime (t := T) (fun α _ β _ hne => hcop α β hne) hd
    rw [Finset.prod_pow, ← map_prod (MvPolynomial.C : Polynomial GenericSeed →+* RawRow), hprod] at h
    exact (mem_poleCondition P L (shorter a u) _ _).mpr h
  have hdim := codim_finset_inf_le V T W (stripCost a C δ (testDebit a (C-δ) tests)) hlocal
  rw [hcard] at hdim
  exact (codim_antitone V hsub).trans hdim


#print axioms separable_bound
end
end Koala6984.SeedRank
