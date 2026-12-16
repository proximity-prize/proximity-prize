import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearDivisibility6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407ScaledShearPullback
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {F L : Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]

/-- Base change of the reduced logarithmic denominator has one copy of each
odd-multiplicity root of the original leading coefficient. -/
theorem reduced_leading_root_order (f : F →+* L) (p : F[X]) (pn : p ≠ 0) (x : L) :
    ((denominator p).map f).rootMultiplicity x = (p.map f).rootMultiplicity x % 2 := by
  classical
  let g := EuclideanDomain.gcd p p.derivative
  let a := p.map f
  let d := (denominator p).map f
  let b := g.map f
  have gp : g ∣ p := EuclideanDomain.gcd_dvd_left _ _
  have gd : g ∣ p.derivative := EuclideanDomain.gcd_dvd_right _ _
  have gn : g ≠ 0 := fun z => pn (by simpa [z] using gp)
  have an : a ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr pn
  have bn : b ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr gn
  have dn : d ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr (denominator_nonzero_and_relation p pn).1
  have ba : b*d = a := by
    have fact : g*denominator p = p := EuclideanDomain.mul_div_cancel' gn gp
    simpa only [a, b, d, Polynomial.map_mul] using congrArg (Polynomial.map f) fact
  have bda : b ∣ a := ⟨d, ba.symm⟩
  have bd : b ∣ a.derivative := by
    simpa only [a, b, derivative_map, coe_mapRingHom] using _root_.map_dvd (Polynomial.mapRingHom f) gd
  have greatest (q : L[X]) (qa : q ∣ a) (qd : q ∣ a.derivative) : q ∣ b := by
    have e := congrArg (Polynomial.map f) (EuclideanDomain.gcd_eq_gcd_ab p p.derivative)
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map] at e
    change b = _ at e
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left qa _) (dvd_mul_of_dvd_left qd _)
  let m := a.rootMultiplicity x
  have e := congrArg (Polynomial.rootMultiplicity x) ba
  rw [rootMultiplicity_mul (mul_ne_zero bn dn)] at e
  have da := pow_rootMultiplicity_dvd a x
  obtain ⟨odd, even⟩ := derivative_local_orders x a an
  change (m % 2 = 1 → a.derivative ≠ 0 ∧ a.derivative.rootMultiplicity x = m-1) at odd
  change (m % 2 = 0 → (X-C x)^m ∣ a.derivative) at even
  change d.rootMultiplicity x = m%2
  change b.rootMultiplicity x + d.rootMultiplicity x = m at e
  by_cases he : m%2 = 0
  · have bge := (le_rootMultiplicity_iff bn).mpr (greatest _ da (even he))
    change m ≤ b.rootMultiplicity x at bge
    omega
  · have ho : m%2 = 1 := by omega
    obtain ⟨adn, adm⟩ := odd ho
    have b₁ := (le_rootMultiplicity_iff adn).mpr ((pow_rootMultiplicity_dvd b x).trans bd)
    rw [adm] at b₁
    have b₂ := (le_rootMultiplicity_iff bn).mpr (greatest ((X-C x)^(m-1))
      ((le_rootMultiplicity_iff an).mp (by change m-1 ≤ m; omega))
      ((le_rootMultiplicity_iff adn).mp (by rw [adm])))
    omega

open scoped Classical in
theorem reduced_leading_degree_eq_odd_sum [IsAlgClosed L] (f : F →+* L) (p : F[X]) (pn : p ≠ 0)
    (s : Finset L) (cover : (p.map f).roots.toFinset ⊆ s) :
    (denominator p).natDegree = ∑ x ∈ s, ((p.map f).rootMultiplicity x % 2) := by
  have dn := (Polynomial.map_ne_zero_iff f.injective).mpr (denominator_nonzero_and_relation p pn).1
  have an := (Polynomial.map_ne_zero_iff f.injective).mpr pn
  have sub : ((denominator p).map f).roots.toFinset ⊆ s := by
    intro x hx
    have hx' := (Multiset.mem_toFinset.mp hx)
    have pos := (rootMultiplicity_pos dn).mpr ((mem_roots dn).mp hx')
    rw [reduced_leading_root_order f p pn x] at pos
    have aPos : 0 < (p.map f).rootMultiplicity x := by omega
    exact cover (Multiset.mem_toFinset.mpr ((mem_roots an).mpr ((rootMultiplicity_pos an).mp aPos)))
  rw [← natDegree_map_eq_of_injective f.injective (denominator p),
    ← sum_multiplicities_eq_degree _ _ sub]
  exact Finset.sum_congr rfl (fun x _ => reduced_leading_root_order f p pn x)


open scoped Classical in
/-- The even part of each root multiplicity can pay either a pointwise
lower order or one unit below the aggregate order, on disjoint places. -/
theorem reduced_leading_degree_even_budgets [IsAlgClosed L]
    (f : F →+* L) (p : F[X]) (pn : p≠0) (explicit aggregate : Finset L)
    (disjoint : Disjoint explicit aggregate) (lower : L → ℕ)
    (hLower : ∀ x∈explicit, lower x≤(p.map f).rootMultiplicity x)
    (lowerTotal : ℤ) (hTotal : lowerTotal≤∑ x∈aggregate, ((p.map f).rootMultiplicity x : ℤ)) :
    ((denominator p).natDegree : ℤ)+
      (∑ x∈explicit, ((lower x : ℤ)-((lower x%2:ℕ):ℤ)))+
      (lowerTotal-aggregate.card)≤ p.natDegree := by
  let a := p.map f
  let points := explicit ∪ aggregate
  let all := points ∪ a.roots.toFinset
  let evenOrder (x : L) : ℤ := (a.rootMultiplicity x : ℤ)-((a.rootMultiplicity x%2:ℕ):ℤ)
  have direct : (∑ x∈explicit, ((lower x : ℤ)-((lower x%2:ℕ):ℤ))) ≤
      ∑ x∈explicit, evenOrder x := by
    apply Finset.sum_le_sum
    intro x hx
    have h := hLower x hx
    change lower x≤ a.rootMultiplicity x at h
    dsimp only [evenOrder]
    omega
  have agg : lowerTotal-aggregate.card ≤ ∑ x∈aggregate, evenOrder x := by
    have h : (∑ x∈aggregate, ((a.rootMultiplicity x : ℤ)-1)) ≤ ∑ x∈aggregate, evenOrder x := by
      apply Finset.sum_le_sum
      intro x _
      dsimp only [evenOrder]
      omega
    simp [Finset.sum_sub_distrib] at h
    change lowerTotal≤∑ x∈aggregate, (a.rootMultiplicity x : ℤ) at hTotal
    omega
  have card : (∑ x∈points, evenOrder x) ≤ ∑ x∈all, evenOrder x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (show points⊆all from Finset.subset_union_left)
    intro x _ _
    dsimp only [evenOrder]
    omega
  rw [show points=explicit∪aggregate from rfl,Finset.sum_union disjoint] at card
  have degree := sum_multiplicities_eq_degree a all (show a.roots.toFinset⊆all from Finset.subset_union_right)
  have tau := reduced_leading_degree_eq_odd_sum f p pn all Finset.subset_union_right
  change (denominator p).natDegree=∑ x∈all,a.rootMultiplicity x%2 at tau
  have even : (∑ x∈all, evenOrder x)= (p.natDegree : ℤ)-((denominator p).natDegree : ℤ) := by
    simp only [evenOrder,Finset.sum_sub_distrib,← Nat.cast_sum,degree,← tau,
      show a.natDegree=p.natDegree from natDegree_map_eq_of_injective f.injective p]
  omega



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
