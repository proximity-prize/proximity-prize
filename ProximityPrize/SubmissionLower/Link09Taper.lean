import ProximityPrize.SubmissionLower.Link09Pole

-- Contact83Low48BentSupport
set_option Elab.async false
section
set_option Elab.async false
section Merged_Low48BentLattice
set_option autoImplicit false
namespace Contact83Low48BentLattice
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise
def Add (a b : Cap) : Cap := (a.1.plus b.1, a.2 + b.2)
def Scale (n : ℕ) (a : Cap) : Cap := (a.1.scale n, n * a.2)
def Allowed (a : Cap) (m : Exponent) : Prop :=
  m 0 + m 1 + m 2 + m 3 + m 4 ≤ a.1.b ∧
  m 1 + 2 * m 2 + 3 * m 3 + 4 * m 4 ≤ a.1.j ∧
  m 3 + 2 * m 4 ≤ a.1.t ∧ m 4 ≤ a.2
def latticePoints (a : Cap) : Set Exponent := {m | Allowed (Scale 2 a) m}
theorem coords (a : Cap) (m : Exponent) : m ∈ latticePoints a ↔
    m 0 + m 1 + m 2 + m 3 + m 4 ≤ 2 * a.1.b ∧
    m 1 + 2 * m 2 + 3 * m 3 + 4 * m 4 ≤ 2 * a.1.j ∧
    m 3 + 2 * m 4 ≤ 2 * a.1.t ∧ m 4 ≤ 2 * a.2 := Iff.rfl
theorem finite (a : Cap) : (latticePoints a).Finite := by
  refine (Finsupp.finite_of_degree_le (2 * a.1.b)).subset ?_
  intro m hm
  rw [Set.mem_ofPred_eq, Finsupp.degree_eq_sum, Fin.sum_univ_five]
  exact ((coords a m).mp hm).1
instance (a : Cap) : Finite (latticePoints a) := (finite a).to_subtype
theorem zero_mem (a : Cap) : 0 ∈ latticePoints a := by simp [coords]
theorem lattice_add {a b : Cap} (ha : Chamber a) (hb : Chamber b) :
    latticePoints a + latticePoints b = latticePoints (Add a b) := by
  ext m
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp only [coords, Add, Shape.plus, Finsupp.add_apply] at *
    omega
  · intro hm
    obtain ⟨haB, haJ, haT⟩ := ha
    obtain ⟨hbB, hbJ, hbT⟩ := hb
    simp only [coords, Add, Shape.plus] at hm
    obtain ⟨hmB, hmJ, hmT, hmH⟩ := hm
    let h := min (m 4) (2 * a.2)
    let h' := m 4 - h
    have hh : h + h' = m 4 ∧ h ≤ 2 * a.2 ∧ h' ≤ 2 * b.2 := by dsimp [h, h']; omega
    let t := min (m 3) (2 * a.1.t - 2 * h)
    let t' := m 3 - t
    have ht : t + t' = m 3 ∧ t + 2 * h ≤ 2 * a.1.t ∧ t' + 2 * h' ≤ 2 * b.1.t := by
      dsimp [t, t']
      omega
    let j := 2 * a.1.j - 4 * h - 3 * t
    let j' := 2 * b.1.j - 4 * h' - 3 * t'
    have hj : j + 4 * h + 3 * t = 2 * a.1.j ∧ j' + 4 * h' + 3 * t' = 2 * b.1.j := by
      dsimp [j, j']
      omega
    have hhalf : (j + j') / 2 = j / 2 + j' / 2 := by
      by_cases ht₀ : m 3 ≤ 2 * a.1.t - 2 * h
      · have ht'₀ : t' = 0 := by dsimp [t, t']; omega
        omega
      · have ht₁ : t = 2 * a.1.t - 2 * h := min_eq_right (by omega)
        omega
    let y := min (m 2) (j / 2)
    let y' := m 2 - y
    have hy : y + y' = m 2 ∧ 2 * y ≤ j ∧ 2 * y' ≤ j' := by dsimp [y, y']; omega
    let x := min (m 1) (j - 2 * y)
    let x' := m 1 - x
    have hx : x + x' = m 1 ∧ x + 2 * y ≤ j ∧ x' + 2 * y' ≤ j' := by
      dsimp [x, x']
      omega
    let u := min (m 0) (2 * a.1.b - (x + y + t + h))
    let u' := m 0 - u
    have hu : u + u' = m 0 ∧ u + x + y + t + h ≤ 2 * a.1.b ∧
        u' + x' + y' + t' + h' ≤ 2 * b.1.b := by
      dsimp [u, u']
      omega
    let v : Exponent := Finsupp.equivFunOnFinite.symm ![u, x, y, t, h]
    let v' : Exponent := Finsupp.equivFunOnFinite.symm ![u', x', y', t', h']
    refine ⟨v, (coords a v).mpr ?_, v', (coords b v').mpr ?_, ?_⟩
    · change u + x + y + t + h ≤ 2 * a.1.b ∧ x + 2 * y + 3 * t + 4 * h ≤ 2 * a.1.j ∧
        t + 2 * h ≤ 2 * a.1.t ∧ h ≤ 2 * a.2
      omega
    · change u' + x' + y' + t' + h' ≤ 2 * b.1.b ∧
        x' + 2 * y' + 3 * t' + 4 * h' ≤ 2 * b.1.j ∧ t' + 2 * h' ≤ 2 * b.1.t ∧ h' ≤ 2 * b.2
      omega
    · ext i
      fin_cases i
      · exact hu.1
      · exact hx.1
      · exact hy.1
      · exact ht.1
      · exact hh.1
theorem chamber_scale {a : Cap} (ha : Chamber a) (n : ℕ) : Chamber (Scale n a) := by
  refine ⟨Nat.mul_le_mul_left n ha.1, ?_, ?_⟩
  · simpa only [Scale, Shape.scale, ← Nat.mul_left_comm n 3] using
      Nat.mul_le_mul_left n ha.2.1
  · simpa only [Scale, Shape.scale, ← Nat.mul_left_comm n 2] using
      Nat.mul_le_mul_left n ha.2.2
theorem lattice_zero : latticePoints (⟨0, 0, 0⟩, 0) = 0 := by
  ext m
  simp only [coords, Nat.mul_zero, Set.mem_zero]
  constructor
  · rintro ⟨hm, _, _, _⟩
    ext i
    fin_cases i
    · change m 0 = 0
      omega
    · change m 1 = 0
      omega
    · change m 2 = 0
      omega
    · change m 3 = 0
      omega
    · change m 4 = 0
      omega
  · rintro rfl
    simp
theorem lattice_scale (a : Cap) (ha : Chamber a) (n : ℕ) :
    n • latticePoints a = latticePoints (Scale n a) := by
  induction n with
  | zero => simpa [Scale, Shape.scale] using lattice_zero.symm
  | succ n ih =>
    rw [succ_nsmul, ih, lattice_add (chamber_scale ha n) ha]
    cases a
    simp [Add, Scale, Shape.scale, Shape.plus, Nat.succ_mul]
def Sum {ι : Type*} (s : Finset ι) (a : ι → Cap) : Cap :=
  (⟨∑ i ∈ s, (a i).1.b, ∑ i ∈ s, (a i).1.j, ∑ i ∈ s, (a i).1.t⟩, ∑ i ∈ s, (a i).2)
theorem chamber_sum {ι : Type*} (s : Finset ι) (a : ι → Cap)
    (ha : ∀ i ∈ s, Chamber (a i)) : Chamber (Sum s a) := by
  refine ⟨Finset.sum_le_sum (fun i hi => (ha i hi).1), ?_, ?_⟩
  · exact (Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum (fun i hi => (ha i hi).2.1))
  · exact (Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum (fun i hi => (ha i hi).2.2))
theorem lattice_sum {ι : Type*} (s : Finset ι) (a : ι → Cap)
    (ha : ∀ i ∈ s, Chamber (a i)) :
    (∑ i ∈ s, latticePoints (a i)) = latticePoints (Sum s a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Sum] using lattice_zero.symm
  | insert i s hi ih =>
    have hs (j : ι) (hj : j ∈ s) : Chamber (a j) := ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, ih hs, lattice_add (ha i (Finset.mem_insert_self i s)) (chamber_sum s a hs)]
    simp [Add, Sum, Shape.plus, Finset.sum_insert hi]
end Contact83Low48BentLattice
end Merged_Low48BentLattice
section Merged_Low48BentSupport
set_option autoImplicit false
namespace Contact83Low48BentSupport
open Polynomial MvPolynomial
open Contact83Low48BentLattice
open K1_13 (Row Shape InBox shape indexDegree)
open K1_13_1 (indexDegree_eq)
open K1_13_6 (genericCoeffs)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_2 (generic5 rawGraph denominator padded)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_2_1 (support_bounds topWeight fifthWeight)
noncomputable section
def Box (a : Cap) (D : GeoJets5) : Prop := ∀ m ∈ D.support, Allowed a m
theorem raw_add {a : Cap} {x y : Exponent} (hx : Allowed a x) (hy : Allowed a y) :
    x + y ∈ latticePoints a := by
  simp only [coords, Finsupp.add_apply]
  unfold Allowed at hx hy
  omega
private theorem box_of_weights (P : Row 5) {b j t d : ℕ}
    (hb : MvPolynomial.weightedTotalDegree 1 P ≤ b) (hj : MvPolynomial.weightedTotalDegree Fin.val P ≤ j) (ht : MvPolynomial.weightedTotalDegree topWeight P ≤ t)
    (hd : MvPolynomial.weightedTotalDegree fifthWeight P ≤ d) :
    Box (⟨b, j, t⟩, d) (generic5 P) := by
  intro m hm
  have hm' := MvPolynomial.support_map_subset genericCoeffs P hm
  have hb' := (le_weightedTotalDegree (1 : Fin 5 → ℕ) hm').trans hb
  have hj' := (le_weightedTotalDegree Fin.val hm').trans hj
  have ht' := (le_weightedTotalDegree topWeight hm').trans ht
  have hd' := (le_weightedTotalDegree fifthWeight hm').trans hd
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_castSucc] at hb' hj' ht' hd'
  simp only [Fin.sum_univ_four, Pi.one_apply, smul_eq_mul, mul_one] at hb'
  simp only [Fin.sum_univ_four, Fin.val_castSucc, smul_eq_mul, Fin.val_last] at hj'
  simp only [topWeight, Fin.lastCases_last, Fin.lastCases_castSucc] at ht'
  simp [Pi.single_apply] at ht'
  have hzero (i : Fin 4) : fifthWeight i.castSucc = 0 := by
    simp only [fifthWeight, Pi.single_apply, Fin.castSucc_ne_last, ite_false]
  simp only [hzero, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add,
    show fifthWeight (Fin.last 4) = 1 by decide, mul_one] at hd'
  change m 0 + m 1 + m 2 + m 3 + m 4 ≤ b ∧ m 1 + 2 * m 2 + 3 * m 3 + 4 * m 4 ≤ j ∧
    m 3 + 2 * m 4 ≤ t ∧ m 4 ≤ d
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hb'
  · simpa [Nat.mul_comm] using hj'
  · simpa [Nat.mul_comm] using ht'
  · exact hd'
theorem chart_support {p : Shape} {g : Row 4}
    (hp : p.j ≤ p.b ∧ 3 * p.t ≤ p.j) (htpos : 1 ≤ p.t)
    (hG : InBox (shape g) p) :
    Box (graph p) (generic5 (rawGraph g)) ∧
      ∀ k : ℕ, Box (lifted p k) (generic5 (denominator g k)) ∧
        ∀ i ≤ k + 4, Box (lifted p k) (generic5 (padded g k i)) := by
  have ht : 1 ≤ p.t := htpos
  have hj : 3 ≤ p.j := by have := hp.2; change 3 * p.t ≤ p.j at this; omega
  have hb : 1 ≤ p.b := by have := hp.1; change p.j ≤ p.b at this; omega
  change g.totalDegree ≤ p.b ∧ indexDegree g ≤ p.j ∧
    g.degreeOf 3 ≤ p.t at hG
  have hTotal : MvPolynomial.weightedTotalDegree ((1 : Fin 5 → ℕ) ∘ Fin.castSucc) g ≤ p.b := by
    change MvPolynomial.weightedTotalDegree (1 : Fin 4 → ℕ) g ≤ p.b
    rw [weightedTotalDegree_one]
    exact hG.1
  have hIndex : MvPolynomial.weightedTotalDegree ((Fin.val : Fin 5 → ℕ) ∘ Fin.castSucc) g ≤ p.j := by
    change MvPolynomial.weightedTotalDegree (Fin.val : Fin 4 → ℕ) g ≤ p.j
    rw [← indexDegree_eq]
    exact hG.2.1
  have hTop : MvPolynomial.weightedTotalDegree (topWeight ∘ Fin.castSucc) g ≤ p.t := by
    have hw : topWeight ∘ Fin.castSucc = (Pi.single (3 : Fin 4) 1 : Fin 4 → ℕ) := by
      funext i
      simp [topWeight]
    rw [hw, weightedTotalDegree_piSingle]
    exact hG.2.2
  have hFifth : MvPolynomial.weightedTotalDegree (fifthWeight ∘ Fin.castSucc) g ≤ 0 := by
    have hw : fifthWeight ∘ Fin.castSucc = (0 : Fin 4 → ℕ) := by
      funext i
      change (Pi.single (Fin.last 4) 1 : Fin 5 → ℕ) i.castSucc = 0
      rw [Pi.single_apply, ite_eq_right (Fin.castSucc_ne_last i)]
    rw [hw]
    apply Finset.sup_le
    intro m _
    simp [Finsupp.weight_eq_sum]
  have wt := support_bounds (1 : Fin 5 → ℕ) 0 (fun _ => le_rfl) (by decide)
    (fun _ => le_rfl) hTotal hb
  have wi := support_bounds (Fin.val : Fin 5 → ℕ) 1 (fun i => by rfl) (by decide)
    (fun i => i.isLt.le) hIndex hj
  have ws := support_bounds topWeight 1 (fun i => by fin_cases i <;> decide) (by decide)
    (fun i => by fin_cases i <;> decide) hTop ht
  have wf := support_bounds fifthWeight 1 (fun i => by fin_cases i <;> decide) (by decide)
    (fun i => by fin_cases i <;> decide) hFifth (by decide)
  constructor
  · apply box_of_weights
    · exact (wt.1.trans (by simp only [add_zero]; exact le_max_left _ _))
    · exact wi.1
    · exact ws.1
    · exact wf.1
  · intro k
    have hJ : p.j - 3 + 1 = p.j - 2 := by omega
    have hT : p.t - 1 + 1 = p.t := by omega
    have wTotal := wt.2 k
    have wIndex := wi.2 k
    have wTop := ws.2 k
    have wFifth : MvPolynomial.weightedTotalDegree fifthWeight (denominator g k) ≤ 1 + k ∧
        (∀ i ≤ k + 4, MvPolynomial.weightedTotalDegree fifthWeight (padded g k i) ≤ 1 + k) := by
      simpa only [show fifthWeight (Fin.last 4) = 1 by decide,
        show fifthWeight ((3 : Fin 4).castSucc) = 0 by decide, Nat.sub_zero, zero_add, Nat.mul_one]
        using wf.2 k
    simp only [Pi.one_apply, add_zero] at wTotal
    change MvPolynomial.weightedTotalDegree Fin.val (denominator g k) ≤ 4 + k * (p.j - 3 + 1) ∧ _ at wIndex
    change MvPolynomial.weightedTotalDegree topWeight (denominator g k) ≤ 2 + k * (p.t - 1 + 1) ∧ _ at wTop
    simp only [show (Fin.last 4).val = 4 by rfl, show ((3 : Fin 4).castSucc).val = 3 by rfl,
      show topWeight (Fin.last 4) = 2 by decide, show topWeight ((3 : Fin 4).castSucc) = 1 by decide,
      hJ, hT] at wIndex wTop
    have box (P : Row 5) (h1 : MvPolynomial.weightedTotalDegree 1 P ≤ 1 + k * (p.b - 1))
        (h2 : MvPolynomial.weightedTotalDegree Fin.val P ≤ 4 + k * (p.j - 2)) (h3 : MvPolynomial.weightedTotalDegree topWeight P ≤ 2 + k * p.t)
        (h4 : MvPolynomial.weightedTotalDegree fifthWeight P ≤ 1 + k) :
        Box (lifted p k) (generic5 P) := by
      intro m hm
      have hs := box_of_weights P h1 h2 h3 h4 m hm
      have h4' : m 4 ≤ (2 + k * p.t) / 2 := by
        have htop := hs.2.2.1
        change m 3 + 2 * m 4 ≤ 2 + k * p.t at htop
        omega
      exact ⟨hs.1, hs.2.1, hs.2.2.1, le_min hs.2.2.2 h4'⟩
    exact ⟨box _ wTotal.1 wIndex.1 wTop.1 wFifth.1,
      fun i hi => box _ (wTotal.2 i hi) (wIndex.2 i hi) (wTop.2 i hi) (wFifth.2 i hi)⟩
end
end Contact83Low48BentSupport
end Merged_Low48BentSupport
end
-- Z6970ExpandedRankBudget
section
set_option Elab.async false
section Merged_Z6970ExpandedNormalize
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace ExpandedTaper6970
noncomputable section
open K1_13 K1_13_2 K1_13_2_2
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
def SourceEligible (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 4024 ∧
  e.weight jetDerivativeWeight ≤ 1679 ∧
  e.weight topWeight ≤ 500 ∧
  e.weight (differentialWeight 133671) ≤ 3000 * 180265 - 1
def sourceExponents : Set SourceExponent := { e | SourceEligible e }
theorem sourceExponents_finite : sourceExponents.Finite := by
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 3) 133671)
    ?_ (3000 * 180265 - 1)).subset (fun e he => he.2.2.2)
  intro v
  cases v with
  | none => decide
  | some j =>
    exact (differentialWeight_some_pos_of_order_lt_degree (by decide : 3 < 133671) j).ne'
def SourceSpace : Submodule Geom SourcePolynomial :=
  MvPolynomial.restrictSupport Geom sourceExponents
instance : Module.Finite Geom SourceSpace :=
  MvPolynomial.restrictSupport_finite sourceExponents_finite
abbrev BlockIndex := Fin 4025 × Fin 4679
def offset (i : BlockIndex) : ℤ := (i.2.val : ℤ) - 1679
def sourceBlock (i : BlockIndex) : Set SourceExponent :=
  { e | SourceEligible e ∧ e none < 3000 ∧
    e.weight jetDegreeWeight = i.1.val ∧ (e none : ℤ) - e.weight jetDerivativeWeight = offset i }
def rawFlag (i : BlockIndex) : Flag :=
  ⟨min i.1.val 1679, -offset i, 1679,500,3000 - (i.1.val : ℤ) - offset i⟩
def blockExponents (k : ℕ) (i : BlockIndex) : Set SourceExponent :=
  {e | e ∈ sourceBlock i ∧ e (some 1) + e (some 2) + e (some 3) ≤ k}
def BlockSpace (k : ℕ) (i : BlockIndex) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom (blockExponents k i)
instance (k : ℕ) (i : BlockIndex) : Module.Finite Geom (BlockSpace k i) :=
  restrictSupport_finite (sourceExponents_finite.subset (fun _ h => h.1.1))
def originBlock (k : ℕ) (i : BlockIndex) : BlockSpace k i →ₗ[Geom] Local :=
  (localConstraintAt 3000 0 0).domRestrict (BlockSpace k i)
variable (k : ℕ)
def residualDegree (k : ℕ) (i : BlockIndex) : ℕ := min i.1.val k
def activeFlag (i : BlockIndex) : Flag :=
      {rawFlag i with
      upper := min (rawFlag i).upper (2999 - offset i)
      degree := (residualDegree k i : ℤ)}
private theorem active_degree (i : BlockIndex) :
    (activeFlag k i).degree = (residualDegree k i : ℤ) := by
  rfl
private def removed (i : BlockIndex) : ℕ := i.1.val - residualDegree k i
private def stripped (i : BlockIndex) (e : SourceExponent) : JetExp :=
  Finsupp.equivFunOnFinite.symm
    ![e (some 0) - removed k i, e (some 1), e (some 2), e (some 3)]
private theorem source_grade (e : SourceExponent) :
    e.weight jetDegreeWeight = e (some 0) + e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]
private theorem source_index (e : SourceExponent) :
    e.weight jetDerivativeWeight = e (some 1) + 2 * e (some 2) + 3 * e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
    smul_eq_mul, Nat.mul_comm]
private theorem removed_le (i : BlockIndex) (e : blockExponents k i) :
    removed k i ≤ e.val (some 0) := by
  have hd := e.property.1.2.2.1
  have hcap := e.property.2
  rw [source_grade] at hd
  simp only [removed, residualDegree]
  omega
private theorem stripped_mem (i : BlockIndex) (e : blockExponents k i) :
    stripped k i e ∈ oldExponents (activeFlag k i) := by
  have hd := e.property.1.2.2.1
  have hj := e.property.1.1.2.1
  have hc := e.property.1.1.2.2.1
  have hx := e.property.1.2.1
  have hg := e.property.1.2.2.2
  have ha := removed_le k i e
  rw [source_grade] at hd
  rw [source_index] at hj hg
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight, Pi.single_apply,
    smul_eq_mul] at hc
  change ((stripped k i e).weight gradeWeight : ℤ) = (activeFlag k i).degree ∧
    -offset i ≤ ((stripped k i e).weight oldWeight : ℤ) ∧
    ((stripped k i e).weight oldWeight : ℤ) ≤ min 1679 (2999 - offset i) ∧
    ((stripped k i e) 3 : ℤ) ≤ 500
  rw [active_degree]
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, oldWeight, stripped,
    smul_eq_mul, Nat.mul_comm]
  simp only [removed, residualDegree] at *
  omega
private def encodeColumn (i : BlockIndex) (e : blockExponents k i) : oldSpace (activeFlag k i) := by
  refine ⟨monomial (stripped k i e) 1, ?_⟩
  change monomial (stripped k i e) 1 ∈ restrictSupport Geom (oldExponents (activeFlag k i))
  exact (monomial_mem_restrictSupport Geom).mpr (Or.inl (stripped_mem k i e))
private def encode (i : BlockIndex) : BlockSpace k i →ₗ[Geom] oldSpace (activeFlag k i) :=
  (basisRestrictSupport Geom (blockExponents k i)).constr Geom (encodeColumn k i)
private theorem encode_basis (i : BlockIndex) (e : blockExponents k i) :
    ((encode k i (basisRestrictSupport Geom (blockExponents k i) e)) : JetPoly) =
      monomial (stripped k i e) 1 :=
  congrArg Subtype.val
    ((basisRestrictSupport Geom (blockExponents k i)).constr_basis Geom (encodeColumn k i) e)
private def jetVar (j : Fin 3) : Local := MvPolynomial.X (localY j)
private def valueImage : Local := unscaledLocalImage 3 0 0 (some 0)
private def scaledImage : Fin 4 → Local :=
  ![(MvPolynomial.X (localT 3) : Local) * (MvPolynomial.X (localE 3) : Local), (MvPolynomial.X (localT 3) : Local) * jetVar 0, (MvPolynomial.X (localT 3) : Local) ^ 2 * jetVar 1, (MvPolynomial.X (localT 3) : Local) ^ 3 * jetVar 2]
private def originSubst : SourcePolynomial →ₐ[Geom] Local := unscaledLocalSubstitution 3 0 0
private theorem scaled_shear_zero : bind₁ scaledImage (shearImage 0) = valueImage := by
  simp [shearImage, scaledImage, valueImage, unscaledLocalImage, localCorrection, Fin.sum_univ_three, jetVar]
  ring
private theorem scaled_shear_succ (j : Fin 3) :
    bind₁ scaledImage (shearImage j.succ) = (MvPolynomial.X (localT 3) : Local) ^ j.succ.val * jetVar j := by
  fin_cases j <;> simp [shearImage, scaledImage]
private theorem bind_monomial_one {σ τ : Type*} [Fintype σ]
    (f : σ → MvPolynomial τ Geom) (e : σ →₀ ℕ) :
    bind₁ f (monomial e 1) = ∏ j, f j ^ e j := by
  rw [bind₁_monomial, C_1, one_mul]
  exact Finsupp.prod_fintype e (fun j n => f j ^ n) (fun _ => pow_zero _)
private theorem origin_monomial (e : SourceExponent) :
    originSubst (monomial e 1) = (MvPolynomial.X (localT 3) : Local) ^ e none *
      (valueImage ^ e (some 0) * (jetVar 0) ^ e (some 1) * (jetVar 1) ^ e (some 2) * (jetVar 2) ^ e (some 3)) := by
  rw [originSubst, unscaledLocalSubstitution, bind_monomial_one, Fintype.prod_option, Fin.prod_univ_four]
  change (C (0 : Geom) + (MvPolynomial.X (localT 3) : Local)) ^ e none *
    (valueImage ^ e (some 0) * (jetVar 0) ^ e (some 1) * (jetVar 1) ^ e (some 2) * (jetVar 2) ^ e (some 3)) = _
  simp
private theorem stripped_monomial (i : BlockIndex) (e : SourceExponent) :
    bind₁ scaledImage (coordinateChange (monomial (stripped k i e) 1)) =
    valueImage ^ (e (some 0) - removed k i) *
      ((MvPolynomial.X (localT 3) : Local) * jetVar 0) ^ e (some 1) * ((MvPolynomial.X (localT 3) : Local) ^ 2 * jetVar 1) ^ e (some 2) * ((MvPolynomial.X (localT 3) : Local) ^ 3 * jetVar 2) ^ e (some 3) := by
  rw [coordinateChange, bind₁_bind₁, bind_monomial_one, Fin.prod_univ_four]
  have h1 := scaled_shear_succ (0 : Fin 3)
  have h2 := scaled_shear_succ (1 : Fin 3)
  have h3 := scaled_shear_succ (2 : Fin 3)
  change bind₁ scaledImage (shearImage 1) = (MvPolynomial.X (localT 3) : Local) ^ 1 * jetVar 0 at h1
  change bind₁ scaledImage (shearImage 2) = (MvPolynomial.X (localT 3) : Local) ^ 2 * jetVar 1 at h2
  change bind₁ scaledImage (shearImage 3) = (MvPolynomial.X (localT 3) : Local) ^ 3 * jetVar 2 at h3
  simp [scaled_shear_zero, h1, h2, h3, stripped]
private theorem shifted_origin_monomial (i : BlockIndex) (e : blockExponents k i) :
    (MvPolynomial.X (localT 3) : Local) ^ (-offset i).toNat * originSubst (monomial e.val 1) =
    (MvPolynomial.X (localT 3) : Local) ^ (offset i).toNat * valueImage ^ removed k i *
      bind₁ scaledImage (coordinateChange (monomial (stripped k i e) 1)) := by
  have hx := e.property.1.2.2.2
  rw [source_index] at hx
  have ht : (-offset i).toNat + e.val none =
      (offset i).toNat + e.val (some 1) + 2 * e.val (some 2) + 3 * e.val (some 3) := by omega
  have ha : removed k i + (e.val (some 0) - removed k i) = e.val (some 0) := by
    have := removed_le k i e
    omega
  have hT : (MvPolynomial.X (localT 3) : Local) ^ (-offset i).toNat * (MvPolynomial.X (localT 3) : Local) ^ e.val none =
      (MvPolynomial.X (localT 3) : Local) ^ (offset i).toNat * (MvPolynomial.X (localT 3) : Local) ^ e.val (some 1) * (MvPolynomial.X (localT 3) : Local) ^ (2 * e.val (some 2)) *
        (MvPolynomial.X (localT 3) : Local) ^ (3 * e.val (some 3)) := by
    simpa only [pow_add] using congrArg ((MvPolynomial.X (localT 3) : Local) ^ ·) ht
  have hA : valueImage ^ e.val (some 0) =
      valueImage ^ removed k i * valueImage ^ (e.val (some 0) - removed k i) := by
    rw [← pow_add, ha]
  rw [origin_monomial, stripped_monomial]
  simp only [mul_pow, ← pow_mul]
  calc
    _ = ((MvPolynomial.X (localT 3) : Local) ^ (-offset i).toNat * (MvPolynomial.X (localT 3) : Local) ^ e.val none) *
        (valueImage ^ e.val (some 0) * (jetVar 0) ^ e.val (some 1) *
          (jetVar 1) ^ e.val (some 2) * (jetVar 2) ^ e.val (some 3)) := by ring
    _ = _ := by rw [hT, hA]; ring
private theorem shifted_origin (i : BlockIndex) (p : BlockSpace k i) :
    (MvPolynomial.X (localT 3) : Local) ^ (-offset i).toNat * originSubst (p : SourcePolynomial) =
    (MvPolynomial.X (localT 3) : Local) ^ (offset i).toNat * valueImage ^ removed k i *
      bind₁ scaledImage (coordinateChange ((encode k i p : oldSpace (activeFlag k i)) : JetPoly)) := by
  let l := (LinearMap.mulLeft Geom ((MvPolynomial.X (localT 3) : Local) ^ (-offset i).toNat)).comp
    (originSubst.toLinearMap.comp (BlockSpace k i).subtype)
  let r := (LinearMap.mulLeft Geom ((MvPolynomial.X (localT 3) : Local) ^ (offset i).toNat * valueImage ^ removed k i)).comp
    ((bind₁ scaledImage).toLinearMap.comp
      (coordinateChange.toLinearMap.comp ((oldSpace (activeFlag k i)).subtype.comp (encode k i))))
  have h : l = r := by
    apply (basisRestrictSupport Geom (blockExponents k i)).ext
    intro e
    change (MvPolynomial.X (localT 3) : Local) ^ (-offset i).toNat *
      originSubst (↑(basisRestrictSupport Geom (blockExponents k i) e) : SourcePolynomial) =
      (MvPolynomial.X (localT 3) : Local) ^ (offset i).toNat * valueImage ^ removed k i *
        bind₁ scaledImage (coordinateChange
          (↑(encode k i (basisRestrictSupport Geom (blockExponents k i) e)) : JetPoly))
    rw [encode_basis, coe_basisRestrictSupport_apply]
    exact shifted_origin_monomial k i e
  exact LinearMap.congr_fun h p
private def scaledWeight (j : Fin 4) : ℕ := contactWeight j + gradeWeight j
private theorem weight_scaled (e : JetExp) :
    e.weight scaledWeight = e.weight contactWeight + e.weight gradeWeight := by
  simp [Finsupp.weight_eq_sum, scaledWeight, smul_eq_mul, Nat.mul_add, Finset.sum_add_distrib]
private theorem t_power_order (n : ℕ) :
    (MvPolynomial.X (localT 3) : Local) ^ n ∈ restrictWeightedOrder (localContactWeight 3) n := by
  simpa using pow_mem_restrictWeightedOrder
    (X_mem_restrictWeightedOrder (R := Geom) (localContactWeight 3) (localT 3) (m := 1) le_rfl) n
private theorem scaled_image_order (j : Fin 4) :
    scaledImage j ∈ restrictWeightedOrder (localContactWeight 3) (scaledWeight j) := by
  have hY (k : Fin 3) : jetVar k ∈ restrictWeightedOrder (localContactWeight 3) 0 := by simp
  have hE : (MvPolynomial.X (localE 3) : Local) ∈ restrictWeightedOrder (localContactWeight 3) 3 :=
    X_mem_restrictWeightedOrder _ _ le_rfl
  fin_cases j
  · simpa [scaledImage, scaledWeight, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order 1) hE
  · simpa [scaledImage, scaledWeight, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order 1) (hY 0)
  · simpa [scaledImage, scaledWeight, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order 2) (hY 1)
  · simpa [scaledImage, scaledWeight, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order 3) (hY 2)
private theorem value_order :
    valueImage ∈ restrictWeightedOrder (localContactWeight 3) 1 := by
  have h (j : Fin 4) : scaledImage j ∈ restrictWeightedOrder (localContactWeight 3) 1 :=
    restrictWeightedOrder_anti _ (Nat.succ_le_succ (Nat.zero_le _)) (scaled_image_order j)
  rw [← scaled_shear_zero]
  simp only [shearImage, ite_true, map_add, map_sub, bind₁_X_right]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (h 0) (h 1)) (h 2)) (h 3)
private theorem order_of_t_power_mul {n m : ℕ} {p : Local}
    (h : (MvPolynomial.X (localT 3) : Local) ^ n * p ∈ restrictWeightedOrder (localContactWeight 3) (m + n)) :
    p ∈ restrictWeightedOrder (localContactWeight 3) m := by
  rw [MvPolynomial.X_pow_eq_monomial] at h
  intro e he
  have hh := mem_restrictWeightedOrder.mp h (Finsupp.single (localT 3) n + e) (by
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp he)
  change m ≤ e.weight (localContactWeight 3)
  simp only [map_add, Finsupp.weight_single, localContactWeight_T, smul_eq_mul, mul_one] at hh
  omega
private theorem kernel_le (i : BlockIndex) :
    LinearMap.ker ((flagContact (activeFlag k i)).comp (encode k i)) ≤ LinearMap.ker (originBlock k i) := by
  intro p hp
  let q : oldSpace (activeFlag k i) := encode k i p
  let shear : JetPoly := coordinateChange (q : JetPoly)
  let cut := (activeFlag k i).order.toNat
  have hz : weightedTruncation contactWeight cut shear = 0 := LinearMap.mem_ker.mp hp
  have hcontact := (weightedTruncation_eq_zero_iff _ _ _).mp hz
  have hgrade : (q : JetPoly).IsWeightedHomogeneous gradeWeight (residualDegree k i) := by
    intro e he
    have hd := (q.property (mem_support_iff.mpr he)).1
    change (e.weight gradeWeight : ℤ) = (activeFlag k i).degree at hd
    rw [active_degree] at hd
    omega
  have hshear : shear.IsWeightedHomogeneous gradeWeight (residualDegree k i) :=
    hgrade.bind₁ shearImage_grade
  have hscaled : shear ∈ restrictWeightedOrder scaledWeight (cut + residualDegree k i) := by
    intro e he
    have hg := hshear (mem_support_iff.mp he)
    have hc := mem_restrictWeightedOrder.mp hcontact e he
    change cut + residualDegree k i ≤ e.weight scaledWeight
    rw [weight_scaled, hg]
    exact Nat.add_le_add_right hc _
  have hprod := mul_mem_restrictWeightedOrder
    (mul_mem_restrictWeightedOrder (t_power_order (offset i).toNat)
      (by simpa using pow_mem_restrictWeightedOrder value_order (removed k i)))
    (bind₁_mem_restrictWeightedOrder scaled_image_order hscaled)
  have hbound : 3000 + (-offset i).toNat ≤
      (offset i).toNat + removed k i + (cut + residualDegree k i) := by
    change 3000 + (-offset i).toNat ≤ (offset i).toNat + removed k i +
      ((3000 - (i.1.val : ℤ) - offset i).toNat + residualDegree k i)
    simp only [removed, residualDegree]
    omega
  have hshift : (MvPolynomial.X (localT 3) : Local) ^ (-offset i).toNat * originSubst (p : SourcePolynomial) ∈
      restrictWeightedOrder (localContactWeight 3) (3000 + (-offset i).toNat) := by
    rw [shifted_origin]
    exact restrictWeightedOrder_anti _ hbound hprod
  apply LinearMap.mem_ker.mpr
  change weightedTruncation (localContactWeight 3) 3000 (originSubst (p : SourcePolynomial)) = 0
  exact (weightedTruncation_eq_zero_iff _ _ _).mpr (order_of_t_power_mul hshift)
theorem origin_block_rank (i : BlockIndex) :
    Module.finrank Geom (LinearMap.range (originBlock k i)) ≤
      Module.finrank Geom (LinearMap.range (flagContact (activeFlag k i))) := by
  let f := (flagContact (activeFlag k i)).comp (encode k i)
  have hker := Submodule.finrank_mono (kernel_le k i)
  change Module.finrank Geom (LinearMap.ker f) ≤
    Module.finrank Geom (LinearMap.ker (originBlock k i)) at hker
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (originBlock k i).finrank_range_add_finrank_ker
  exact (show Module.finrank Geom (LinearMap.range (originBlock k i)) ≤
      Module.finrank Geom (LinearMap.range f) by omega).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
open K1_13_2_2 (rank_zero_of_order_nonpos lower_le_kernel)
def initialFlag (i : BlockIndex) : Flag :=
  {rawFlag i with degree := (residualDegree k i : ℤ)}
theorem taper_active_range_le (i : BlockIndex) :
    LinearMap.range (flagContact (activeFlag k i)) ≤
      LinearMap.range (flagContact (initialFlag k i)) := by
  rintro _ ⟨p, rfl⟩
  refine ⟨⟨p.1, ?_⟩, rfl⟩
  intro e he
  obtain ⟨hgrade, hlow, hupp, hcap⟩ := p.2 he
  exact ⟨hgrade, hlow, hupp.trans (min_le_left _ _), hcap⟩
def bound (i : BlockIndex) (power : Fin 11 → ℕ) : ℕ :=
  let F := initialFlag k i
  if F.order ≤ 0 then 0 else
    let active := oldCount (activeFlag k i)
    let lower := max 0 (max (kernelLower F) (kernelLower (residualFlag F power)))
    (min active (oldCount F - lower)).toNat
theorem origin_block_rank_bound (h2 : K1_13_2_2.c2) (h3 : K1_13_2_2.c3) (h4 : K1_13_2_2.c4) (h5 : K1_13_2_2.c5)
    (i : BlockIndex) (power : Fin 11 → ℕ) :
    Module.finrank Geom (LinearMap.range (originBlock k i)) ≤ bound k i power := by
  let F := initialFlag k i
  let A := activeFlag k i
  have hOrigin := origin_block_rank k i
  change Module.finrank Geom (LinearMap.range (originBlock k i)) ≤
    Module.finrank Geom (LinearMap.range (flagContact A)) at hOrigin
  by_cases ho : F.order ≤ 0
  · have hz := rank_zero_of_order_nonpos A (show A.order ≤ 0 from ho)
    have h := hOrigin.trans (le_of_eq hz)
    have horder : (initialFlag k i).order ≤ 0 := ho
    simpa [bound, horder] using h
  have hActive := (flagContact A).finrank_range_le
  rw [finrank_oldSpace] at hActive
  have hCols := h3 h2
  have hRows := h4 h2
  have hKernel0 := lower_le_kernel F (hCols F) (hRows F)
  have hKernel1 := lower_le_kernel (residualFlag F power)
    (hCols (residualFlag F power)) (hRows (residualFlag F power))
  obtain ⟨f, hf⟩ := h5 F power
  have hInj := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hRank := Submodule.finrank_mono (taper_active_range_le k i)
  change Module.finrank Geom (LinearMap.range (flagContact A)) ≤
    Module.finrank Geom (LinearMap.range (flagContact F)) at hRank
  have hNullity := (flagContact F).finrank_range_add_finrank_ker
  rw [finrank_oldSpace] at hNullity
  have hFullCols := hCols F
  have hActiveCols := hCols A
  have hbound :
      (Module.finrank Geom (LinearMap.range (originBlock k i)) : ℤ) ≤
      min (oldCount A)
        (oldCount F - max 0 (max (kernelLower F) (kernelLower (residualFlag F power)))) := by
    apply le_min
    · omega
    · have hMax :
          max 0 (max (kernelLower F) (kernelLower (residualFlag F power))) ≤
            (Module.finrank Geom (LinearMap.ker (flagContact F)) : ℤ) := by
        exact max_le (Int.natCast_nonneg _) (max_le hKernel0 (by omega))
      omega
  unfold bound
  change Module.finrank Geom (LinearMap.range (originBlock k i)) ≤
    (if F.order ≤ 0 then 0 else
      (min (oldCount A)
        (oldCount F - max 0 (max (kernelLower F) (kernelLower (residualFlag F power))))).toNat)
  rw [ite_eq_right ho]
  omega
open P0_9_2 (high_monomial_vanishes)
open K1_13_2 (finrank_finset_sup_le)
def differentiated : JetVariable 3 → ℕ := fun v => v.elim 0 (fun j => if j = 0 then 0 else 1)
def Eligible (cap : ℕ → ℕ) (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 4024 ∧ e.weight jetDerivativeWeight ≤ 1679 ∧
    e.weight topWeight ≤ 500 ∧ e.weight differentiated ≤ cap (e.weight jetDegreeWeight)
def space (cap : ℕ → ℕ) : Submodule Geom SourcePolynomial := restrictSupport Geom {e | Eligible cap e}
private theorem differentiated_eq (e : SourceExponent) :
    e.weight differentiated = e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated]
private theorem translate_monomial {cap : ℕ → ℕ} (hc : Antitone cap)
    (x y : Geom) (e : SourceExponent) (c : Geom) (he : Eligible cap e) :
    globalPointTranslation x y (monomial e c) ∈ space cap := by
  have preserve {w : JetVariable 3 → ℕ} {n : ℕ} (h : e.weight w ≤ n) :
      ∀ a ∈ (globalPointTranslation x y (monomial e c)).support, a.weight w ≤ n :=
    mem_restrictWeightAtMost.mp
      (globalPointTranslation_mem_restrictWeightAtMost (Nat.zero_le _) (Nat.zero_le _)
        x y ((monomial_mem_restrictWeightAtMost _ _ _ _).mpr (Or.inl h)))
  intro a ha
  have hgrade := preserve (w := jetDegreeWeight) (le_refl _) a ha
  exact ⟨hgrade.trans he.1, preserve he.2.1 a ha, preserve he.2.2.1 a ha,
    (preserve he.2.2.2 a ha).trans (hc hgrade)⟩
theorem translate {cap : ℕ → ℕ} (hc : Antitone cap) (x y : Geom) (Q : space cap) :
    globalPointTranslation x y Q.1 ∈ space cap := by
  rw [congrArg (globalPointTranslation x y) Q.1.as_sum, map_sum]
  exact Submodule.sum_mem _ fun e he => translate_monomial hc x y e (Q.1.coeff e) (Q.2 he)
private theorem finrank_of_column_cover {ι : Type*} [Fintype ι]
    (source : Set SourceExponent) (f f' : SourcePolynomial →ₗ[Geom] Local)
    (shift : SourcePolynomial → SourcePolynomial)
    (hshift : ∀ Q ∈ restrictSupport Geom source, shift Q ∈ restrictSupport Geom source)
    (heval : ∀ Q, f' Q = f (shift Q)) (p : ι → Submodule Geom Local)
    [∀ i, Module.Finite Geom (p i)] (bound : ι → ℕ)
    (hcol : ∀ e ∈ source, ∀ c, f (MvPolynomial.monomial e c) = 0 ∨
      ∃ i, f (MvPolynomial.monomial e c) ∈ p i)
    (hbound : ∀ i, Module.finrank Geom (p i) ≤ bound i) :
    Module.finrank Geom (LinearMap.range (f'.domRestrict (restrictSupport Geom source))) ≤ ∑ i, bound i := by
  classical
  have cover : LinearMap.range (f'.domRestrict (restrictSupport Geom source)) ≤ Finset.univ.sup p := by
    intro L hL
    obtain ⟨Q, hQ⟩ := LinearMap.mem_range.mp hL
    rw [← hQ]
    change f' Q.1 ∈ Finset.univ.sup p
    rw [heval]
    let R := shift Q.1
    have hR : R ∈ restrictSupport Geom source := hshift _ Q.2
    have expand := congrArg f R.as_sum
    rw [map_sum] at expand
    rw [expand]
    refine Submodule.sum_mem _ fun e he => ?_
    rcases hcol e (hR he) (R.coeff e) with hzero | ⟨i, hi⟩
    · rw [hzero]
      exact Submodule.zero_mem _
    · exact (Finset.le_sup (f := p) (Finset.mem_univ i)) hi
  exact (Submodule.finrank_mono cover).trans
    ((finrank_finset_sup_le p _).trans (Finset.sum_le_sum fun i _ => hbound i))
theorem rank_le_of_blocks {cap : ℕ → ℕ} (hc : Antitone cap) (x y : Geom)
    (budget : BlockIndex → ℕ)
    (hbudget : ∀ i, Module.finrank Geom (LinearMap.range (originBlock (cap i.1.val) i)) ≤ budget i) :
    Module.finrank Geom (LinearMap.range ((localConstraintAt 3000 x y).domRestrict (space cap))) ≤
      ∑ i : BlockIndex, budget i := by
  let ranges : BlockIndex → Submodule Geom Local :=
    fun i => LinearMap.range (originBlock (cap i.1.val) i)
  have (i : BlockIndex) : Module.Finite Geom (ranges i) := by dsimp only [ranges]; infer_instance
  refine finrank_of_column_cover {e | Eligible cap e}
    (localConstraintAt 3000 0 0) (localConstraintAt 3000 x y) (globalPointTranslation x y)
    (fun Q hQ => translate hc x y ⟨Q, hQ⟩)
    (fun Q => localConstraintAt_eq_zero_globalPointTranslation x y Q)
    ranges budget ?_ hbudget
  intro e he c
  by_cases hx : e none < 3000
  · have he' : Eligible cap e := he
    let grade := e.weight jetDegreeWeight
    let idx := e.weight jetDerivativeWeight
    have hb : grade ≤ 4024 := he'.1
    have hj : idx ≤ 1679 := he'.2.1
    let i : BlockIndex := (⟨grade, by omega⟩, ⟨e none + (1679 - idx), by omega⟩)
    have hw := weight_le_add_mul_totalJetDegree 133671 e
    change e.weight (differentialWeight 133671) ≤ e none + 133671 * grade at hw
    have hold : SourceEligible e := ⟨hb, hj, he'.2.2.1, by omega⟩
    have hi : e ∈ blockExponents (cap i.1.val) i := by
      refine ⟨⟨hold, hx, rfl, ?_⟩, ?_⟩
      · change (e none : ℤ) - idx = ((e none + (1679 - idx) : ℕ) : ℤ) - 1679
        omega
      · simpa only [← differentiated_eq] using he'.2.2.2
    have hm : monomial e c ∈ BlockSpace (cap i.1.val) i :=
      (monomial_mem_restrictSupport Geom).mpr (Or.inl hi)
    exact Or.inr ⟨i, ⟨⟨_, hm⟩, rfl⟩⟩
  · exact Or.inl (high_monomial_vanishes _ _ (Nat.le_of_not_gt hx))
end
end ExpandedTaper6970
end Merged_Z6970ExpandedNormalize
section Merged_Z6970ExpandedPivotOptRows
set_option Elab.async false
section Merged_ExpandedPivotOpt6970Rows
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace ExpandedPivotOpt6970
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace backShift targetOrder)
open Contact83AnchorPivot82180 (E mon poly Term sound_monomial)
open Contact83AnchorPivot82180 (src0 src3 src6 src7 spec0 spec3 spec6 spec7)
open K1_13_2 K1_13_2_2 MvPolynomial
open scoped BigOperators
open Contact83AnchorPivot82180 (independent)
def key (e : E) : ℕ :=
  8467200*e.a + 5644800*e.b + 2822401*e.c + 1680*e.f
noncomputable def encode : Form →ₐ[Geom] Polynomial Geom :=
  aeval (fun i => (Polynomial.X : Polynomial Geom)^(![8467200,5644800,2822401,1680] i : ℕ))
private theorem encode_mon (e : E) : encode (mon e) = Polynomial.X ^ key e := by
  simp [mon, encode, key, ← pow_mul, ← pow_add]
private theorem degree_le (xs : List Term) (v : ℕ)
    (h : xs.all (fun t => decide (key t.2 ≤ v)) = true) :
    (encode (poly xs)).degree ≤ (v : ℕ) := by
  induction xs with
  | nil => simp [poly]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp,hr⟩ := h
    rw [poly, map_add, map_zsmul, encode_mon]
    apply Polynomial.degree_add_le_of_degree_le _ (ih hr)
    rw [← Int.cast_smul_eq_zsmul (R := Geom)]
    exact (Polynomial.degree_smul_le _ _).trans ((Polynomial.degree_X_pow_le _).trans
      (WithBot.coe_le_coe.mpr (of_decide_eq_true hp)))
private theorem leading {e : E} {v : ℕ} (xs : List Term) (h : v < key e)
    (ht : xs.all (fun t => decide (key t.2 ≤ v)) = true) :
    (encode (poly ((1,e)::xs))).degree = (key e : ℕ) := by
  rw [poly, one_zsmul, map_add, encode_mon, Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact (degree_le xs _ ht).trans_lt (WithBot.coe_lt_coe.mpr h)
private theorem leading0 : (encode (poly src0)).degree = (key ⟨1,0,0,0⟩ : ℕ) := by
  unfold src0
  exact leading _ (v := key ⟨0,1,0,0⟩) (by decide) (by decide)
private theorem leading3 : (encode (poly src3)).degree = (key ⟨1,1,0,0⟩ : ℕ) := by
  unfold src3
  exact leading _ (v := key ⟨1,0,1,0⟩) (by decide) (by decide)
private theorem leading6 : (encode (poly src6)).degree = (key ⟨2,0,1,0⟩ : ℕ) := by
  unfold src6
  exact leading _ (v := key ⟨1,2,0,0⟩) (by decide) (by decide)
private theorem leading7 : (encode (poly src7)).degree = (key ⟨1,3,0,0⟩ : ℕ) := by
  unfold src7
  exact leading _ (v := key ⟨2,1,0,1⟩) (by decide) (by decide)
structure Triple where
  b : ℕ
  c : ℕ
  f : ℕ
  deriving DecidableEq
def Triple.index (p : Triple) := p.b+2*p.c+3*p.f
def Triple.exponent (p : Triple) : E := ⟨1679-p.b-p.c-p.f,p.b,p.c,p.f⟩
def Triple.room (p : Triple) := 1679-p.index
structure Groups where
  fourth : ℕ
  first : ℕ
  second : ℕ
def Groups.width (g : Groups) : ℕ := g.fourth+g.first+g.second
def Groups.gain (g : Groups) : ℕ := 2*g.fourth+g.first+g.second
def Triple.gainAt (p : Triple) (q : ℕ) : ℕ :=
  min (p.room + q) (min (p.b + p.c - q) (p.b + (500-p.f) - 2*q))
def Triple.fourthCap (p : Triple) : ℕ := min (min (p.b/3) p.room) (500-p.f)
def Triple.fourth (p : Triple) : ℕ :=
  let u := min p.fourthCap
    (min ((p.b+p.c-p.room)/2) ((p.b + (500-p.f)-p.room)/3))
  if u < p.fourthCap ∧ p.gainAt u < p.gainAt (u+1) then u+1 else u
private theorem fourth_le (p : Triple) : p.fourth ≤ p.fourthCap := by
  unfold Triple.fourth
  dsimp
  split <;> omega
def Triple.packet (p : Triple) : Groups :=
  let q := p.fourth
  let first := min (p.room-q) (p.b-3*q)
  ⟨q,first,min (min p.c (p.room-q-first)) (500-p.f-q)⟩
def Triple.contact (p : Triple) : ℕ := p.c+2*p.f+p.room+p.packet.gain
private theorem packet_valid (p : Triple) :
    p.packet.width ≤ p.room ∧ 3*p.packet.fourth+p.packet.first ≤ p.b ∧
      p.packet.second ≤ p.c ∧ p.packet.second + p.packet.fourth ≤ 500-p.f := by
  have h := fourth_le p
  simp only [Triple.fourthCap] at h
  simp only [Triple.packet, Groups.width]
  omega
private def linear (p : Triple) := p.room-p.packet.width
private def remainder (p : Triple) : E :=
  let g := p.packet
  ⟨p.exponent.a-(linear p+g.fourth+g.first+2*g.second),
    p.b-(3*g.fourth+g.first),p.c-g.second,p.f⟩
noncomputable def polynomial (p : Triple) : Form :=
  mon (remainder p) * poly src0 ^ linear p *
    poly src3 ^ p.packet.first * poly src6 ^ p.packet.second *
    poly src7 ^ p.packet.fourth
private theorem bot_nsmul (n k : ℕ) :
    k • (n : WithBot ℕ) = ((k*n : ℕ) : WithBot ℕ) := by
  have hn : k • n = k*n := rfl
  exact (WithBot.coe_nsmul n k).symm.trans (congrArg WithBot.some hn)
private theorem bot_add (n k : ℕ) :
    (n : WithBot ℕ) + (k : WithBot ℕ) = ((n+k : ℕ) : WithBot ℕ) := rfl
private theorem row_bounds (p : Triple) (h : p.index ≤ 1679) (hf : p.f ≤ 500) :
    polynomial p ∈ bandSpace 1679 (p.index : ℤ) 1679 500 ∧
      backShift (polynomial p) ∈ restrictWeightedOrder targetOrder p.contact := by
  obtain ⟨hu,hb,hc,ht⟩ := packet_valid p
  have hs := ((((sound_monomial (remainder p)).mul (spec0.pow (linear p))).mul
    (spec3.pow p.packet.first)).mul (spec6.pow p.packet.second)).mul
    (spec7.pow p.packet.fourth)
  have hp : linear p + p.packet.width = p.room := by unfold linear; omega
  have hTotal : p.exponent.a + p.b + p.c + p.f = 1679 := by
    simp only [Triple.exponent, Triple.index] at *
    omega
  have ha : linear p+p.packet.fourth+p.packet.first+
      2*p.packet.second ≤ p.exponent.a := by
    simp only [Groups.width, Triple.exponent, Triple.room, Triple.index] at *
    omega
  have helpDegree : (remainder p).deg + linear p + p.packet.first*2 + p.packet.second*3 +
      p.packet.fourth*4 = 1679 := by
    simp only [remainder, E.deg]
    omega
  have helpIndex : (remainder p).index + p.packet.first + 2*p.packet.second +
      3*p.packet.fourth = p.index := by
    simp only [remainder, E.index, Triple.index]
    omega
  have helpTop : p.f + p.packet.second+p.packet.fourth ≤ 500 := by
    simp only [Groups.width, Triple.room, Triple.index] at *
    omega
  have helpUpper : (remainder p).index + linear p + 2*p.packet.first +3*p.packet.second +
      4*p.packet.fourth = 1679 := by
    simp only [Groups.width, Triple.room] at hp
    omega
  have helpOrder : (remainder p).c+2*(remainder p).f + linear p +
      p.packet.first*2+p.packet.second*3+p.packet.fourth*3 = p.contact := by
    simp only [remainder, Triple.contact, Groups.gain]
    unfold Groups.width at hp
    omega
  have hd := hs.band
  simp only [Contact83AnchorPivot82180.Data.plus, Contact83AnchorPivot82180.Data.times,
    Contact83AnchorPivot82180.monoData, Contact83AnchorPivot82180.data0, Contact83AnchorPivot82180.data3,
    Contact83AnchorPivot82180.data6, Contact83AnchorPivot82180.data7] at hd
  have he (f : Fin 4 →₀ ℕ) (hf : f ∈ (polynomial p).support) :=
    (mem_restrictSupport_iff Geom).mp hd hf
  refine ⟨(mem_restrictSupport_iff Geom).mpr ?_, ?_⟩
  · intro e helem
    obtain ⟨h0,h1,h2,h3⟩ := he e helem
    refine ⟨?_,?_,?_,?_⟩
    · simpa [Nat.mul_comm] using (h0.trans (by omega))
    · omega
    · have := helpUpper
      omega
    · exact h3.trans (by simpa [remainder,Nat.mul_comm] using helpTop)
  · have hContact := hs.contact
    simp only [Contact83AnchorPivot82180.Data.plus, Contact83AnchorPivot82180.Data.times,
      Contact83AnchorPivot82180.monoData, Contact83AnchorPivot82180.data0, Contact83AnchorPivot82180.data3,
      Contact83AnchorPivot82180.data6, Contact83AnchorPivot82180.data7] at hContact
    exact restrictWeightedOrder_anti _ (by omega) hContact
private theorem degree_products (A B C D E : Polynomial Geom) (k l m n a b c d e : ℕ)
    (hA : A.degree = (a : WithBot ℕ)) (hB : B.degree = (b : WithBot ℕ))
    (hC : C.degree = (c : WithBot ℕ)) (hD : D.degree = (d : WithBot ℕ))
    (hE : E.degree = (e : WithBot ℕ)) :
    (A*B^k*C^l*D^m*E^n).degree = ((a+k*b+l*c+m*d+n*e : ℕ) : WithBot ℕ) := by
  simp only [Polynomial.degree_mul, Polynomial.degree_pow, hA, hB, hC, hD, hE,
    bot_nsmul, bot_add]
private theorem row_key (p : Triple) (h : p.index ≤ 1679) :
    key (remainder p) + linear p * key ⟨1,0,0,0⟩ +
      p.packet.first * key ⟨1,1,0,0⟩ + p.packet.second * key ⟨2,0,1,0⟩ +
      p.packet.fourth * key ⟨1,3,0,0⟩ = key p.exponent := by
  obtain ⟨hu,hb,hc,ht⟩ := packet_valid p
  have hp : linear p + p.packet.width = p.room := by unfold linear; omega
  have ha : linear p+p.packet.fourth+p.packet.first+2*p.packet.second ≤ p.exponent.a := by
    simp only [Groups.width, Triple.exponent, Triple.room, Triple.index] at *
    omega
  have hA : (remainder p).a + (linear p+p.packet.fourth+p.packet.first+2*p.packet.second) =
      p.exponent.a := Nat.sub_add_cancel ha
  have hB : (remainder p).b + (3*p.packet.fourth+p.packet.first) =
      p.exponent.b := Nat.sub_add_cancel hb
  have hC : (remainder p).c + p.packet.second = p.exponent.c := Nat.sub_add_cancel hc
  have hF : p.exponent.f = (remainder p).f := rfl
  unfold key
  rw [← hA, ← hB, ← hC, hF]
  ring
private theorem deg_remainder (p : Triple) :
    (encode (mon (remainder p))).degree = (key (remainder p) : WithBot ℕ) := by
  rw [encode_mon, Polynomial.degree_X_pow]
private theorem row_degree (p : Triple) (h : p.index ≤ 1679) :
    (encode (polynomial p)).degree = (key p.exponent : ℕ) := by
  rw [polynomial, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  exact (degree_products _ _ _ _ _ (linear p) p.packet.first p.packet.second p.packet.fourth
    _ _ _ _ _ (deg_remainder p) leading0 leading3 leading6 leading7).trans
      (congrArg (fun n : ℕ => (n : WithBot ℕ)) (row_key p h))
theorem row_sound (p : Triple) (h : p.index ≤ 1679) (hf : p.f ≤ 500) :
    polynomial p ∈ bandSpace 1679 (p.index : ℤ) 1679 500 ∧
      backShift (polynomial p) ∈ restrictWeightedOrder targetOrder p.contact ∧
      (encode (polynomial p)).degree = (key p.exponent : ℕ) :=
  ⟨(row_bounds p h hf).1, (row_bounds p h hf).2, row_degree p h⟩
theorem key_injective (p q : Triple) (hp : p.index ≤ 1679) (hq : q.index ≤ 1679)
    (h : key p.exponent = key q.exponent) : p = q := by
  have hform (r : Triple) (hr : r.index ≤ 1679) :
      key r.exponent = 2822400*(5037-r.index) + 1680*r.f + r.c := by
    simp only [key, Triple.exponent, Triple.index] at *
    omega
  rw [hform p hp,hform q hq] at h
  have hi : p.index=q.index := by unfold Triple.index at *; omega
  rw [hi] at h
  have hcf : p.c=q.c ∧ p.f=q.f := by unfold Triple.index at *; omega
  rcases p with ⟨pb,pc,pf⟩
  rcases q with ⟨qb,qc,qf⟩
  simp only [Triple.index] at hi
  simp only at hcf
  obtain ⟨rfl,rfl⟩ := hcf
  congr
  omega
end ExpandedPivotOpt6970
end Merged_ExpandedPivotOpt6970Rows
end Merged_Z6970ExpandedPivotOptRows
section Merged_Z6970ExpandedPivotCore
section Merged_ExpandedPivotOpt6970Core
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace ExpandedPivotOpt6970
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace backShift targetOrder)
open Contact83AnchorPivot82180 (E mon poly Term sound_monomial)
open Contact83AnchorPivot82180 (src0 src3 src6 src7 spec0 spec3 spec6 spec7)
open K1_13_2_2 MvPolynomial
open ExpandedTaper6970
open K1_13_2 (SourceExponent SourcePolynomial Local)
open scoped BigOperators
open Contact83AnchorPivot82180 (independent)
variable {k : ℕ}
private def ofExp (e : JetExp) : Triple := ⟨e 1,e 2,e 3⟩
private theorem old_jet_index (e : JetExp) :
    e.weight oldWeight = (ofExp e).index := by
  simp [oldWeight, ofExp, Triple.index, Finsupp.weight_eq_sum, Fin.sum_univ_four, smul_eq_mul, mul_comm]
private theorem old_jet_degree (e : JetExp) :
    e.weight gradeWeight = e 0 + e 1 + e 2 + e 3 := by
  simp [gradeWeight, Finsupp.weight_eq_sum, Fin.sum_univ_four]
private theorem source_data {i : BlockIndex} (hs : residualDegree k i = 1679)
    {e : JetExp} (he : e ∈ oldColumns (initialFlag k i)) :
    (ofExp e).index ≤ 1679 ∧ -(offset i) ≤ ((ofExp e).index : ℤ) ∧
      (e 0 + e 1 + e 2 + e 3 = 1679) ∧ (ofExp e).f ≤ 500 := by
  obtain ⟨hgrade,hlo,hhi,hcap⟩ := mem_oldColumns.mp he
  rw [old_jet_index] at hlo hhi
  rw [old_jet_degree] at hgrade
  have hg : (initialFlag k i).degree = 1679 := by
    change (residualDegree k i : ℤ) = 1679
    exact_mod_cast hs
  change ((ofExp e).index : ℤ) ≤ 1679 at hhi
  rw [hg] at hgrade
  push_cast at hgrade
  exact ⟨by omega,hlo,by omega,by
    change (e 3 : ℤ) ≤ 500 at hcap
    change e 3 ≤ 500
    exact_mod_cast hcap⟩
private theorem triple_injOn {i : BlockIndex} (hs : residualDegree k i = 1679) :
    Set.InjOn ofExp (↑(oldColumns (initialFlag k i)) : Set JetExp) := by
  intro e he f hf h
  have h1 := congrArg Triple.b h
  have h2 := congrArg Triple.c h
  have h3 := congrArg Triple.f h
  simp only [ofExp] at h1 h2 h3
  have hd : e 0 + e 1 + e 2 + e 3 = 1679 := (source_data hs he).2.2.1
  have hdf : f 0 + f 1 + f 2 + f 3 = 1679 := (source_data hs hf).2.2.1
  ext j
  fin_cases j
  · change e 0 = f 0
    omega
  · exact h1
  · exact h2
  · exact h3
private def good (i : BlockIndex) (e : JetExp) : Prop :=
  (initialFlag k i).order.toNat ≤ (ofExp e).contact
private instance (i : BlockIndex) (e : JetExp) : Decidable (good (k := k) i e) := by
  unfold good
  infer_instance
private theorem good_kernel {i : BlockIndex} (hs : residualDegree k i = 1679)
    (e : ↑((oldColumns (initialFlag k i)).filter (good (k := k) i))) :
    ∃ w : LinearMap.ker (flagContact (initialFlag k i)),
      (encode (w.val : Form)).degree = (key (ofExp e).exponent : ℕ) := by
  obtain ⟨he,hg⟩ := Finset.mem_filter.mp e.property
  let p := ofExp e
  obtain ⟨hi,hl,_,hf⟩ := source_data hs he
  obtain ⟨hBand,hContact,hKey⟩ := row_sound p hi hf
  have hOld : polynomial p ∈ oldSpace (initialFlag k i) := by
    intro e he
    have h := (mem_restrictSupport_iff Geom).mp hBand he
    change K1_13_1_1.BandExponent 1679 p.index 1679 500 e at h
    obtain ⟨hd,hlow,hupp,ht⟩ := h
    refine ⟨?_,hl.trans hlow,hupp,?_⟩
    · have hweight : gradeWeight = (fun _ : Fin 4 => (1 : ℕ)) := rfl
      have hg : (initialFlag k i).degree = 1679 := by
        change (residualDegree k i : ℤ) = 1679
        exact_mod_cast hs
      rw [hweight, ← Finsupp.degree_eq_weight_one, hg]
      exact_mod_cast hd
    · change (e 3 : ℤ) ≤ 500
      exact_mod_cast ht
  let q : oldSpace (initialFlag k i) := ⟨polynomial p,hOld⟩
  have hz : q ∈ LinearMap.ker (flagContact (initialFlag k i)) := by
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    exact restrictWeightedOrder_anti _ hg hContact
  exact ⟨⟨q,hz⟩,hKey⟩
private theorem rank_le_bad (i : BlockIndex) (hs : residualDegree k i = 1679) :
    Module.finrank Geom (LinearMap.range (originBlock k i)) ≤
      ((oldColumns (initialFlag k i)).filter (fun e => ¬ good (k := k) i e)).card := by
  classical
  let S := (oldColumns (initialFlag k i)).filter (good (k := k) i)
  let w : S → LinearMap.ker (flagContact (initialFlag k i)) :=
    fun e => Classical.choose (good_kernel hs e)
  let L : LinearMap.ker (flagContact (initialFlag k i)) →ₗ[Geom] Polynomial Geom :=
    encode.toLinearMap.comp ((oldSpace (initialFlag k i)).subtype.comp (LinearMap.ker _).subtype)
  have keyInj : Function.Injective (fun e : S => key (ofExp e).exponent) := by
    intro p q hkey
    have hp := (Finset.mem_filter.mp p.property).1
    have hq := (Finset.mem_filter.mp q.property).1
    exact Subtype.ext (triple_injOn hs hp hq
      (key_injective _ _ (source_data hs hp).1 (source_data hs hq).1 hkey))
  have hind := independent L w (fun e => key (ofExp e).exponent) keyInj
    (fun e => Classical.choose_spec (good_kernel hs e))
  have hdim := hind.fintype_card_le_finrank
  rw [Fintype.card_coe] at hdim
  have hnull := (flagContact (initialFlag k i)).finrank_range_add_finrank_ker
  rw [finrank_oldSpace] at hnull
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := oldColumns (initialFlag k i)) (good (k := k) i)
  have hbound := (origin_block_rank k i).trans (Submodule.finrank_mono (taper_active_range_le k i))
  change S.card ≤ _ at hdim
  change S.card + _ = _ at hpartition
  omega
abbrev Column := Fin 501 × Fin 840 × Fin 1680
def columnPoint (q : Column) : Triple := ⟨q.2.2.val,q.2.1.val,q.1.val⟩
private def slot (p : Triple) (h : p.index ≤ 1679) (hf : p.f ≤ 500) : Column :=
  ⟨⟨p.f,by omega⟩,
    ⟨p.c,by unfold Triple.index at h; omega⟩,
    ⟨p.b,by unfold Triple.index at h; omega⟩⟩
private theorem slot_inv (p : Triple) (h : p.index ≤ 1679) (hf : p.f ≤ 500) : columnPoint (slot p h hf) = p := by
  cases p
  rfl
def pays (i : BlockIndex) (q : Column) : Prop :=
  let p := columnPoint q
  p.index ≤ 1679 ∧ -offset i ≤ (p.index : ℤ) ∧ p.contact < (initialFlag k i).order.toNat
instance (i : BlockIndex) (q : Column) : Decidable (pays (k := k) i q) := by
  unfold pays
  infer_instance
def charge (i : BlockIndex) (q : Column) : ℕ := if pays (k := k) i q then 1 else 0
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 26000 in
theorem block_le_charge (i : BlockIndex) (hs : residualDegree k i = 1679) :
    Module.finrank Geom (LinearMap.range (originBlock k i)) ≤ ∑ q, charge (k := k) i q := by
  classical
  let f : JetExp → Column := fun e =>
    if hp : (ofExp e).index ≤ 1679 ∧ (ofExp e).f ≤ 500 then slot (ofExp e) hp.1 hp.2 else default
  let S : Finset JetExp := (oldColumns (initialFlag k i)).filter (fun e => ¬ good (k := k) i e)
  let T : Finset (Column) := Finset.univ.filter (pays (k := k) i)
  have hT : (∑ q, charge (k := k) i q) = T.card := by
    unfold charge T
    rw [Finset.sum_boole]
    rfl
  rw [hT]
  refine (rank_le_bad i hs).trans (Finset.card_le_card_of_injOn (s := S) (t := T) f ?_ ?_)
  · intro e he
    have helem : e ∈ (oldColumns (initialFlag k i)).filter (fun e => ¬ good (k := k) i e) := he
    obtain ⟨hm,hbad⟩ := Finset.mem_filter.mp helem
    obtain ⟨hi,hl,_,hf⟩ := source_data hs hm
    unfold f
    rw [dite_eq_left (show (ofExp e).index ≤ 1679 ∧ (ofExp e).f ≤ 500 from ⟨hi,hf⟩)]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    unfold pays
    rw [slot_inv]
    exact ⟨hi,hl,lt_of_not_ge hbad⟩
  · intro e he q hq h
    have hem := (Finset.mem_filter.mp
      (show e ∈ (oldColumns (initialFlag k i)).filter (fun e => ¬ good (k := k) i e) from he)).1
    have hqm := (Finset.mem_filter.mp
      (show q ∈ (oldColumns (initialFlag k i)).filter (fun e => ¬ good (k := k) i e) from hq)).1
    have hei : (ofExp e).index ≤ 1679 ∧ (ofExp e).f ≤ 500 :=
      ⟨(source_data hs hem).1,(source_data hs hem).2.2.2⟩
    have hqi : (ofExp q).index ≤ 1679 ∧ (ofExp q).f ≤ 500 :=
      ⟨(source_data hs hqm).1,(source_data hs hqm).2.2.2⟩
    simp only [f, dite_eq_left hei, dite_eq_left hqi] at h
    have heq := congrArg columnPoint h
    rw [slot_inv,slot_inv] at heq
    exact triple_injOn hs hem hqm heq
end ExpandedPivotOpt6970
end Merged_ExpandedPivotOpt6970Core
end Merged_Z6970ExpandedPivotCore
section Merged_Z6970ExpandedRankBudget
set_option Elab.async false
set_option autoImplicit false
namespace ExpandedTaper6970
open K1_13 (Geom)
open PolynomialDifferential ReedSolomon.HiddenDerivative
open K1_13_2_3 (Powers)
def cap (q : ℕ) : ℕ := if q < 3514 then 1679 else (131312-26*q)/25
theorem cap_antitone : Antitone cap := by
  intro a b hab
  unfold cap
  split <;> split <;> omega
def power (i : BlockIndex) : Fin 11 → ℕ :=
  let d := residualDegree (cap i.1.val) i
  let p := if 3514 ≤ i.1.val then min d (3000 + d - (i.1.val + 4*i.2.val)) else 0
  (⟨p,0,0⟩ : Powers).expand
def debit (i : BlockIndex) : ℕ :=
  let k := cap i.1.val
  let old := bound k i (power i)
  if residualDegree k i = 1679 then
    min old (∑ q, ExpandedPivotOpt6970.charge (k := k) i q)
  else old
theorem block_rank (i : BlockIndex) :
    Module.finrank Geom (LinearMap.range (originBlock (cap i.1.val) i)) ≤ debit i := by
  have h := origin_block_rank_bound (cap i.1.val) K1_13_2_2_2.proof
    K1_13_2_2_3.proof K1_13_2_2_4.proof K1_13_2_2_5.proof i (power i)
  unfold debit
  dsimp
  split
  · rename_i hh
    exact le_min h (ExpandedPivotOpt6970.block_le_charge i hh)
  · exact h
theorem local_rank (x y : Geom) :
    Module.finrank Geom (LinearMap.range
      ((localConstraintAt 3000 x y).domRestrict (space cap))) ≤ ∑ i : BlockIndex, debit i :=
  rank_le_of_blocks cap_antitone x y debit block_rank
end ExpandedTaper6970
end Merged_Z6970ExpandedRankBudget
end
-- Z6970ExpandedCappedArithmetic
section
set_option Elab.async false
section Merged_Z6970ExpandedColumns
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace ExpandedColumns6970
noncomputable section
open K1_13 (Geom)
open K1_13_2 (SourceExponent SourcePolynomial topWeight cumulative)
open K1_13_2_2 (JetExp oldWeight gradeWeight cumulativeColumns CumulativeCount)
open ExpandedTaper6970 (cap)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open PolynomialDifferential ReedSolomon.HiddenDerivative MvPolynomial Finset
open scoped BigOperators
def gradeCap (q : ℕ) : ℕ := min q (cap q)
private theorem memBand {d u t : ℤ} {e : JetExp} :
    e ∈ cappedColumns d u t ↔
      (e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u ∧ (e 3 : ℤ) ≤ t := by
  rw [mem_cappedColumns, K1_13_2_2.mem_cumulativeColumns]
  change (((e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u) ∧
    (e 3 : ℤ) ≤ t) ↔ _
  exact and_assoc
def Eligible (A D : ℕ) (e : SourceExponent) : Prop :=
  ExpandedTaper6970.Eligible cap e ∧ e.weight (differentialWeight D) ≤ 3000 * A - 1
def exponents (A D : ℕ) : Set SourceExponent := {e | Eligible A D e}
theorem finite_exponents (A D : ℕ) (hD : 3 < D) : (exponents A D).Finite := by
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 3) D) ?_
    (3000 * A - 1)).subset (fun e he => he.2)
  intro v
  cases v with
  | none => change 1 ≠ (0 : ℕ); decide
  | some j => exact (differentialWeight_some_pos_of_order_lt_degree hD j).ne'
noncomputable def columns (A D : ℕ) (hD : 3 < D) : Finset SourceExponent :=
  (finite_exponents A D hD).toFinset
noncomputable def Source (A D : ℕ) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom (exponents A D)
instance (A D : ℕ) [Fact (3 < D)] : Module.Finite Geom (Source A D) :=
  restrictSupport_finite (finite_exponents A D Fact.out)
theorem finrank_source (A D : ℕ) (hD : 3 < D) :
    Module.finrank Geom (Source A D) = (columns A D hD).card := by
  have h : (↑(columns A D hD) : Set SourceExponent) = exponents A D :=
    Set.Finite.coe_toFinset (finite_exponents A D hD)
  rw [Source, ← h]
  exact MvPolynomial.finrank_restrictSupport_finset (K := Geom) (columns A D hD)
abbrev vectors := Σ _ : ℕ, Σ _ : JetExp, ℕ
def width (A D q : ℕ) (m : JetExp) : ℕ :=
  3000*A + m.weight oldWeight - D*q
noncomputable def tuples (A D : ℕ) : Finset vectors :=
  (range 4025).sigma fun q =>
    (cappedColumns (gradeCap q) 1679 500).sigma fun m => range (width A D q m)
private def jetOf (e : SourceExponent) : JetExp := e.some
private def jetCount (e : SourceExponent) : ℕ := e.weight jetDegreeWeight
private def fill (q : ℕ) (m : JetExp) : JetExp := m + Finsupp.single 0 (q-gradeCap q)
private def trim (q : ℕ) (m : JetExp) : JetExp :=
  Finsupp.equivFunOnFinite.symm ![m 0 - (q-gradeCap q),m 1,m 2,m 3]
private def encode (u : vectors) : SourceExponent :=
  (fill u.1 u.2.1).optionElim u.2.2
private def decode (e : SourceExponent) : vectors :=
  ⟨jetCount e, trim (jetCount e) (jetOf e), e none⟩
theorem sumCount (e : SourceExponent) :
    e.weight jetDegreeWeight = e (some 0) + e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]
theorem sumIndex (e : SourceExponent) :
    e.weight jetDerivativeWeight = e (some 1) + 2 * e (some 2) + 3 * e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
    smul_eq_mul, Nat.mul_comm]
theorem sumDifferentiated (e : SourceExponent) :
    e.weight ExpandedTaper6970.differentiated = e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, ExpandedTaper6970.differentiated]
theorem sumTop (e : SourceExponent) : e.weight topWeight = e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight,
    Pi.single_apply, smul_eq_mul]
theorem sumOld (m : JetExp) : m.weight oldWeight = m 1 + 2*m 2 + 3*m 3 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
theorem sumGrade (m : JetExp) : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]
private theorem weight_add (D : ℕ) (hD : 3 < D) (e : SourceExponent) :
    e.weight (differentialWeight D) + e.weight jetDerivativeWeight =
      e none + D * (e.weight jetDegreeWeight) := by
  rw [sumIndex, sumCount]
  have hs (j a : ℕ) (hj : j ≤ D) : (D-j)*a + j*a = D*a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hj]
  simp only [Finsupp.weight_eq_sum, Fintype.sum_option, differentialWeight, smul_eq_mul, Nat.mul_one]
  rw [Fin.sum_univ_four]
  change e none + (e (some 0) * D + e (some 1) * (D-1) + e (some 2) * (D-2) +
    e (some 3) * (D-3)) + (e (some 1) + 2 * e (some 2) + 3 * e (some 3)) =
      e none + D * (e (some 0) + e (some 1) + e (some 2) + e (some 3))
  rw [Nat.mul_comm (e (some 0)) D, Nat.mul_comm (e (some 1)) (D-1), Nat.mul_comm (e (some 2)) (D-2),
    Nat.mul_comm (e (some 3)) (D-3)]
  simp only [Nat.mul_add]
  have h₁ := hs 1 (e (some 1)) (by omega)
  have h₂ := hs 2 (e (some 2)) (by omega)
  have h₃ := hs 3 (e (some 3)) (by omega)
  omega
private theorem eligible_iff (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (e : SourceExponent) :
    Eligible A D e ↔
      e.weight jetDegreeWeight ≤ 4024 ∧ e.weight jetDerivativeWeight ≤ 1679 ∧
      e (some 3) ≤ 500 ∧ e.weight ExpandedTaper6970.differentiated ≤ cap (e.weight jetDegreeWeight) ∧
      e none < 3000*A + e.weight jetDerivativeWeight - D*(e.weight jetDegreeWeight) := by
  unfold Eligible ExpandedTaper6970.Eligible
  have hw := weight_add D hD e
  have hj := sumIndex e
  have ht := sumTop e
  omega
private theorem fill_succ (q : ℕ) (m : JetExp) (i : Fin 4) (hi : i ≠ 0) : fill q m i = m i := by
  simp [fill, Finsupp.single_eq_of_ne hi]
private theorem fill_zero (q : ℕ) (m : JetExp) : fill q m 0 = m 0 + (q-gradeCap q) := by
  simp [fill]
private theorem trim_succ (q : ℕ) (m : JetExp) (i : Fin 4) (hi : i ≠ 0) : trim q m i = m i := by
  fin_cases i <;> simp_all [trim]
private theorem trim_zero (q : ℕ) (m : JetExp) : trim q m 0 = m 0 - (q-gradeCap q) := by
  simp [trim]
private theorem jetOf_some (e : SourceExponent) (i : Fin 4) : jetOf e i = e (some i) := by
  rfl
private theorem encode_some (u : vectors) (i : Fin 4) : encode u (some i) = fill u.1 u.2.1 i := by
  simp [encode]
private theorem encode_none (u : vectors) : encode u none = u.2.2 := by simp [encode]
private theorem encode_grade (q : ℕ) (m : JetExp) (x : ℕ)
    (hm : m.weight gradeWeight = gradeCap q) :
    (encode ⟨q,m,x⟩).weight jetDegreeWeight = q := by
  rw [sumGrade] at hm
  rw [sumCount, encode_some, encode_some, encode_some, encode_some,
    fill_zero, fill_succ _ _ 1 (by decide), fill_succ _ _ 2 (by decide), fill_succ _ _ 3 (by decide)]
  change (m 0+(q-gradeCap q))+m 1+m 2+m 3 = q
  have hq : gradeCap q ≤ q := min_le_left _ _
  omega
private theorem encode_index (q : ℕ) (m : JetExp) (x : ℕ) :
    (encode ⟨q,m,x⟩).weight jetDerivativeWeight = m.weight oldWeight := by
  rw [sumIndex, sumOld, encode_some, encode_some, encode_some,
    fill_succ _ _ 1 (by decide), fill_succ _ _ 2 (by decide), fill_succ _ _ 3 (by decide)]
private theorem decode_mem (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (e : SourceExponent)
    (he : e ∈ columns A D hD) : decode e ∈ tuples A D := by
  have he' : Eligible A D e := by
    change e ∈ exponents A D
    simpa only [columns, Set.Finite.mem_toFinset] using he
  obtain ⟨hq, hj, ht, hd, hx⟩ := (eligible_iff A D hA hD e).mp he'
  let q := jetCount e
  let m := trim q (jetOf e)
  change ⟨q,m,e none⟩ ∈ tuples A D
  have hv : e (some 1) + e (some 2) + e (some 3) ≤ gradeCap q := by
    rw [sumDifferentiated] at hd
    have h := sumCount e
    exact le_min (by unfold q jetCount; omega) hd
  have hdeg : m.weight gradeWeight = gradeCap q := by
    rw [sumGrade, show m = trim q (jetOf e) by rfl, trim_zero,
      trim_succ _ _ 1 (by decide), trim_succ _ _ 2 (by decide), trim_succ _ _ 3 (by decide)]
    simp only [jetOf_some]
    have h := sumCount e
    change q = _ at h
    have hcap : gradeCap q ≤ q := min_le_left _ _
    omega
  have hidx : m.weight oldWeight = e.weight jetDerivativeWeight := by
    rw [sumOld, sumIndex, show m = trim q (jetOf e) by rfl,
      trim_succ _ _ 1 (by decide), trim_succ _ _ 2 (by decide), trim_succ _ _ 3 (by decide)]
    simp only [jetOf_some]
  have hq' : q ∈ range 4025 := mem_range.mpr (Nat.lt_succ_of_le hq)
  refine mem_sigma.mpr ⟨hq', mem_sigma.mpr ⟨?_,?_⟩⟩
  · exact memBand.mpr ⟨by exact_mod_cast hdeg, by exact_mod_cast hidx.trans_le hj, by
      have htop : m 3 = e (some 3) := by simp [m, trim_succ _ _ 3 (by decide), jetOf_some]
      rw [htop]
      exact_mod_cast ht⟩
  · exact mem_range.mpr (by rwa [width, hidx])
private theorem encode_mem (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (u : vectors)
    (hu : u ∈ tuples A D) : encode u ∈ columns A D hD := by
  obtain ⟨q,m,x⟩ := u
  obtain ⟨hq, hm, hx⟩ := by simpa only [tuples, mem_sigma, mem_range] using hu
  have hme := memBand.mp hm
  have hgrade : m.weight gradeWeight = gradeCap q := by exact_mod_cast hme.1
  have hidx : m.weight oldWeight ≤ 1679 := by exact_mod_cast hme.2.1
  rw [columns, Set.Finite.mem_toFinset]
  change Eligible A D (encode ⟨q,m,x⟩)
  apply (eligible_iff A D hA hD _).mpr
  rw [encode_grade _ _ _ hgrade, encode_index, encode_none]
  refine ⟨by omega, hidx, ?_, ?_, hx⟩
  · rw [encode_some, fill_succ _ _ 3 (by decide)]
    exact_mod_cast hme.2.2
  · rw [sumDifferentiated, encode_some, encode_some, encode_some,
      fill_succ _ _ 1 (by decide), fill_succ _ _ 2 (by decide), fill_succ _ _ 3 (by decide)]
    rw [sumGrade] at hgrade
    have := min_le_right q (cap q)
    unfold gradeCap at hgrade
    change m 1+m 2+m 3 ≤ cap q
    omega
private theorem encode_decode (A D : ℕ) (hA : 0 < A) (hD : 3 < D)
    (e : SourceExponent) (he : e ∈ columns A D hD) : encode (decode e) = e := by
  have he' : Eligible A D e := by
    change e ∈ exponents A D
    simpa only [columns, Set.Finite.mem_toFinset] using he
  obtain ⟨_, _, _, hd, _⟩ := (eligible_iff A D hA hD e).mp he'
  have hv : e (some 1) + e (some 2) + e (some 3) ≤ gradeCap (jetCount e) := by
    rw [sumDifferentiated] at hd
    have h := sumCount e
    exact le_min (by unfold jetCount; omega) hd
  ext v
  cases v with
  | none => rw [encode_none]; rfl
  | some i =>
    rw [encode_some]
    change fill (jetCount e) (trim (jetCount e) (jetOf e)) i = _
    by_cases hi : i = 0
    · subst i
      rw [fill_zero, trim_zero, jetOf_some, Nat.sub_add_cancel]
      have h := sumCount e
      change jetCount e = _ at h
      omega
    · rw [fill_succ _ _ _ hi, trim_succ _ _ _ hi, jetOf_some]
private theorem decode_encode (A D : ℕ) (u : vectors) (hu : u ∈ tuples A D) :
    decode (encode u) = u := by
  obtain ⟨q,m,x⟩ := u
  obtain ⟨_, hm, _⟩ := by simpa only [tuples, mem_sigma, mem_range] using hu
  have hgrade : m.weight gradeWeight = gradeCap q :=
    by exact_mod_cast (memBand.mp hm).1
  have hq : jetCount (encode ⟨q,m,x⟩) = q := encode_grade _ _ _ hgrade
  have hm' : trim q (jetOf (encode ⟨q,m,x⟩)) = m := by
    ext i
    by_cases hi : i = 0
    · subst i
      rw [trim_zero, jetOf_some, encode_some, fill_zero, Nat.add_sub_cancel]
    · rw [trim_succ _ _ _ hi, jetOf_some, encode_some, fill_succ _ _ _ hi]
  simp [decode, hq, hm', encode_none]
theorem card_columns (A D : ℕ) (hA : 0 < A) (hD : 3 < D) :
    (columns A D hD).card = (tuples A D).card := by
  exact Finset.card_bij' (fun e _ => decode e) (fun u _ => encode u)
    (decode_mem A D hA hD) (encode_mem A D hA hD) (encode_decode A D hA hD) (decode_encode A D)
def jetExponents : Set JetExp :=
  {m | m.weight gradeWeight ≤ 4024 ∧ m.weight oldWeight ≤ 1679 ∧
    m 3 ≤ 500 ∧ m 1 + m 2 + m 3 ≤ cap (m.weight gradeWeight)}
theorem jetExponents_finite : jetExponents.Finite :=
  (Finsupp.finite_of_nat_weight_le gradeWeight (fun j => by simp [gradeWeight]) 4024).subset
    (fun _ h => h.1)
noncomputable def jetColumns : Finset JetExp := jetExponents_finite.toFinset
private noncomputable def jetTuples : Finset (Σ _ : ℕ, JetExp) :=
  (range 4025).sigma fun q => cappedColumns (gradeCap q) 1679 500
private theorem jet_mem_source_zero (m : JetExp) :
    (m.optionElim 0) ∈ columns 1000000 4 (by decide) ↔ m ∈ jetExponents := by
  rw [columns, Set.Finite.mem_toFinset]
  change Eligible 1000000 4 (m.optionElim 0) ↔ _
  rw [eligible_iff _ _ (by decide) (by decide), sumCount, sumIndex, sumDifferentiated]
  simp only [Finsupp.optionElim_apply_some, Finsupp.optionElim_apply_none]
  change m 0 + m 1 + m 2 + m 3 ≤ 4024 ∧ m 1 + 2*m 2 + 3*m 3 ≤ 1679 ∧
      m 3 ≤ 500 ∧ m 1 + m 2 + m 3 ≤ cap (m 0 + m 1 + m 2 + m 3) ∧
      0 < 3000*1000000 + (m 1+2*m 2+3*m 3) - 4*(m 0+m 1+m 2+m 3) ↔
    m.weight gradeWeight ≤ 4024 ∧ m.weight oldWeight ≤ 1679 ∧
      m 3 ≤ 500 ∧ m 1+m 2+m 3 ≤ cap (m.weight gradeWeight)
  rw [sumGrade, sumOld]
  omega
theorem jet_card_eq : (jetColumns.card : ℤ) = ∑ q ∈ range 4025, K1_13_2.cappedCount (gradeCap q) 1679 500 := by
  have h : jetColumns.card = jetTuples.card := by
    refine card_bij' (fun m _ => ⟨m.weight gradeWeight, trim (m.weight gradeWeight) m⟩)
      (fun u _ => fill u.1 u.2) ?_ ?_ ?_ ?_
    · intro m hm
      have hmem : m ∈ jetExponents := by simpa only [jetColumns, Set.Finite.mem_toFinset] using hm
      have he := (jet_mem_source_zero m).mpr hmem
      have ht := decode_mem 1000000 4 (by decide) (by decide) (m.optionElim 0) he
      have hg : jetCount (m.optionElim 0) = m.weight gradeWeight := by
        rw [jetCount, sumCount, sumGrade]
        simp only [Finsupp.optionElim_apply_some]
      have hj : jetOf (m.optionElim 0) = m := by ext i; rw [jetOf_some, Finsupp.optionElim_apply_some]
      change decode (m.optionElim 0) ∈ tuples 1000000 4 at ht
      simp only [decode, hg, hj, tuples, mem_sigma] at ht
      exact mem_sigma.mpr ⟨ht.1, ht.2.1⟩
    · rintro ⟨q,m⟩ hm
      have hq : q ∈ range 4025 := (mem_sigma.mp hm).1
      have hJ : m ∈ cappedColumns (gradeCap q) 1679 500 := (mem_sigma.mp hm).2
      have hwidth : 0 < width 1000000 4 q m := by
        have := mem_range.mp hq
        unfold width
        omega
      have h := encode_mem 1000000 4 (by decide) (by decide) ⟨q,m,0⟩
        (mem_sigma.mpr ⟨hq, mem_sigma.mpr ⟨hJ, mem_range.mpr hwidth⟩⟩)
      simpa only [jetColumns, Set.Finite.mem_toFinset] using (jet_mem_source_zero (fill q m)).mp h
    · intro m hm
      have h := encode_decode 1000000 4 (by decide) (by decide) (m.optionElim 0)
        ((jet_mem_source_zero m).mpr (by simpa only [jetColumns, Set.Finite.mem_toFinset] using hm))
      have hg : jetCount (m.optionElim 0) = m.weight gradeWeight := by
        rw [jetCount, sumCount, sumGrade]
        simp only [Finsupp.optionElim_apply_some]
      have hj : jetOf (m.optionElim 0) = m := by ext i; rw [jetOf_some, Finsupp.optionElim_apply_some]
      ext i
      have hi := congrArg (fun e : SourceExponent => e (some i)) h
      simpa only [decode, encode_some, hg, hj, Finsupp.optionElim_apply_some] using hi
    · rintro ⟨q,m⟩ hm
      have hq : q ∈ range 4025 := (mem_sigma.mp hm).1
      have hJ : m ∈ cappedColumns (gradeCap q) 1679 500 := (mem_sigma.mp hm).2
      have hwidth : 0 < width 1000000 4 q m := by
        have := mem_range.mp hq
        unfold width
        omega
      have h := decode_encode 1000000 4 ⟨q,m,0⟩
        (mem_sigma.mpr ⟨hq, mem_sigma.mpr ⟨hJ, mem_range.mpr hwidth⟩⟩)
      have hg : jetCount (encode ⟨q,m,0⟩) = (fill q m).weight gradeWeight := by
        rw [jetCount, sumCount, sumGrade]
        simp only [encode_some]
      have hj : jetOf (encode ⟨q,m,0⟩) = fill q m := by ext i; rw [jetOf_some, encode_some]
      simpa only [decode, hg, hj] using congrArg (fun u : vectors => (⟨u.1, u.2.1⟩ : Σ _ : ℕ, JetExp)) h
  rw [h, jetTuples, card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro q _
  exact capped_card K1_13_2_2_2.proof _ _ _
end
end ExpandedColumns6970
end Merged_Z6970ExpandedColumns
end
