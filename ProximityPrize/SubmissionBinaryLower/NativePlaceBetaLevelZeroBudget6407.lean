import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaZeroLevel6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaGeometricRows6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)

noncomputable def betaLevelZeroPlaceAllowance (D : KerD45Data) (x : L) : ℤ :=
  if h : ∃ i : I, jK (BinaryIRSProfile.domain i)=x then betaLevelZeroNodeAllowance (D.k (Classical.choose h))
  else 0

/-- Native level-zero derivative budget summed over the actual geometric
roots of the reduced numerator. -/
theorem native_beta_level_zero_gamma_budget {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (data : NativeFlatBetaData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (small : ∀ i, D.k i≤4)
    (diff : (data.d*data.e).derivative≠0) :
    let roots := (data.d.map jK).roots.toFinset
    2*(data.d.natDegree : ℤ) - (∑ x∈roots, ord x (extend jK data.rootK)) -
      (∑ x∈roots, betaLevelZeroPlaceAllowance D x) ≤
        8*(data.e.natDegree : ℤ)+((data.source.natDegree-8*data.e.natDegree)/2 : ℕ) := by
  dsimp only
  let d := data.d.map jK
  let e := data.e.map jK
  let roots := d.roots.toFinset
  have nz (P : K[X]) (Pn : P≠0) : P.map jK≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr Pn
  have dn : d≠0 := nz _ data.d_ne
  have en : e≠0 := nz _ data.e_ne
  have dp : (d*e).derivative≠0 := by
    unfold d e
    rw [←Polynomial.map_mul,derivative_map]
    exact nz _ diff
  have rootBudget := beta_level_zero_excess_root_budget d e dn en dp
  have deg_d : d.natDegree=data.d.natDegree := natDegree_map_eq_of_injective (jK).injective _
  have deg_de : (d*e).derivative.natDegree=(data.d*data.e).derivative.natDegree := by
    unfold d e
    rw [←Polynomial.map_mul,derivative_map,natDegree_map_eq_of_injective (jK).injective]
  rw [deg_d,deg_de] at rootBudget
  have degree := native_beta_level_zero_derivative_cap data.d data.e data.source data.e_ne data.source_form
  have item (x : L) (hx : x∈roots) :
      2*(d.rootMultiplicity x : ℤ)-ord x (extend jK data.rootK)-betaLevelZeroPlaceAllowance D x≤
        4*((d.rootMultiplicity x : ℤ)-1) := by
    have root := (mem_roots dn).mp (Multiset.mem_toFinset.mp hx)
    have positive := (rootMultiplicity_pos dn).mpr root
    unfold betaLevelZeroPlaceAllowance
    split_ifs with node
    · let i := Classical.choose node
      have hx : jK (BinaryIRSProfile.domain i)=x := Classical.choose_spec node
      have eqOrd : ord x (extend jK data.rootK)=ord (BinaryIRSProfile.domain i) data.rootK := by
        rw [←hx,ord_extend jK _ _ data.rootK_ne]
      have eqTau : d.rootMultiplicity x=data.d.rootMultiplicity (BinaryIRSProfile.domain i) := by
        unfold d
        rw [←hx,←eq_rootMultiplicity_map (jK).injective]
      rw [eqOrd,eqTau]
      rw [eqTau] at positive
      obtain ⟨liftY,flat,jets,non,row⟩ := native_beta_node_orders data i (small i) bn qn p2 q2 r2
      exact row.level_zero_root_charge (by exact_mod_cast positive)
    · have ext (i : I) : jK (BinaryIRSProfile.domain i)≠x := fun h => node ⟨i,h⟩
      obtain ⟨liftY,flat,row⟩ := native_beta_exterior_orders data bn qn p2 q2 r2 x ext
      have e := row.level_zero_root_charge (by exact_mod_cast positive)
      simpa only [sub_zero] using e
  have s := Finset.sum_le_sum item
  have exactDegree := sum_multiplicities_eq_degree d roots Finset.Subset.rfl
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum,exactDegree,deg_d,
    Finset.sum_const,nsmul_eq_mul,mul_one] at s
  change data.d.natDegree≤roots.card+(data.d*data.e).derivative.natDegree at rootBudget
  have lower := data.degree_source
  change 2*(data.d.natDegree : ℤ)-(∑ x∈roots,ord x (extend jK data.rootK))-
    (∑ x∈roots,betaLevelZeroPlaceAllowance D x)≤_
  omega



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
