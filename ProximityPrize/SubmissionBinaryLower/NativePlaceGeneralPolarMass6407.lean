import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleNative6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPolarMassLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

noncomputable def nativePolarQuotient {D : KerD45Data} (S : KerD45Syzygy D) (p q : K[X]) : E :=
  (planeMap q*planeValue S+planeMap p)/planeMap Ndom

noncomputable def nativePolarDenDegree {D : KerD45Data} (S : KerD45Syzygy D) (p q : K[X]) : ℕ :=
  (ratModel (ext (nativePolarQuotient S p q))).denom.natDegree

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem native_polar_mass_site {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (cap : ∀ i,D.k i≤3) (x : L) :
    2*max 0 (-ord x (ext (nativePolarQuotient S p q)))≤
      ord x (ext (nativeDeterminantValue p q r))+4*squarePolarAllowance D x := by
  let P := ext (planeMap p)
  let Q := ext (planeMap q)
  let R := ext (planeMap r)
  let M := ext (planeMap Ndom)
  let J := ext (nativePolarQuotient S p q)
  let v := ext (planeValue S)
  let k := ext (nativeDeterminantValue p q r)
  have Qn : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have Mne : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have kn : k≠0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero S p q r p2 q2 r2)
  have line : M*J=Q*v+P := by
    have h : planeMap Ndom*nativePolarQuotient S p q=planeMap q*planeValue S+planeMap p := by
      unfold nativePolarQuotient
      rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
    simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
  have det : M^2*k=P^2+Q*R := by
    have h : (planeMap Ndom)^2*nativeDeterminantValue p q r=
        (planeMap p)^2+planeMap q*planeMap r := by
      unfold nativeDeterminantValue
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,k,P,Q,R,map_mul,map_pow,map_add] using congrArg ext h
  have P0 : 0≤ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have Q0 : 0≤ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have R0 : 0≤ord x R := by dsimp only [R]; rw [extended_polynomial_order]; positivity
  have Pv : 0≤ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
  have Qv : 0≤ord x (Q^2*v) := polynomial_product_regular S 2 1 q q2 x
  have Rv : 0≤ord x (R^2*v) := polynomial_product_regular S 1 0 r r2 x
  change 2*max 0 (-ord x J)≤ord x k+4*squarePolarAllowance D x
  have off (e : ℤ) (e0 : 0≤e) (me : ord x M=e) (p : squarePolarAllowance D x=e) :
      2*max 0 (-ord x J)≤ord x k+4*squarePolarAllowance D x := by
    rw [p]
    exact general_polar_mass_off_high x Qn Mne kn line det e e0 me P0 Q0 R0 Pv Qv Rv
  by_cases loc : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := loc
    have Mo : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
    by_cases hi : 2≤D.k i
    · have al : squarePolarAllowance D x=0 := by
        unfold squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨n,h,eq⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain n)=x at eq
        have ni := BinaryIRSProfile.domain.injective ((jK).injective (eq.trans ix))
        have t := (Finset.mem_filter.mp h).2
        rw [ni] at t
        omega
      let y := C (D.y i)
      let V := ext (planeValue S+planeMap y)
      let P₀ := ext (planeMap (p+q*y))
      let R₀ := ext (planeMap (r+q*y^2))
      have Ve : V=v+ext (planeMap y) := by simp only [V,v,map_add]
      have Pe : P₀=P+Q*ext (planeMap y) := by simp only [P₀,P,Q,map_add,map_mul]
      have Re : R₀=R+Q*(ext (planeMap y))^2 := by simp only [R₀,R,Q,map_add,map_mul,map_pow]
      obtain ⟨e₁,e₂,_⟩ := translated_sums Q P R v (ext (planeMap y))
      have line' : M*J=Q*V+P₀ := by rw [Ve,Pe,e₁]; exact line
      have det' : M^2*k=P₀^2+Q*R₀ := by rw [Pe,Re,e₂]; exact det
      have P1 : P₀=0 ∨ 1≤ord x P₀ := by
        rw [ix]
        apply extended_order_at_least _ _ 1
        have d := (native_high_shifted_wronskian_orders i hi p q r p2 q2 r2).1
        exact d.imp (by intro z; rw [z,map_zero]) (by intro z; rw [ord_algebraMap]; exact_mod_cast z)
      obtain ⟨R2,mixed⟩ := shifted_mixture_of_extension S p q r qn bn p2 q2 r2 i hi (cap i) x ix
      have h := general_polar_mass_high x Qn Mne kn line' det' Mo Q0 P1 R2 mixed
      rw [al,mul_zero,add_zero]
      exact h
    · have al : squarePolarAllowance D x=1 := by
        unfold squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      exact off 1 (by decide) Mo al
  · have Mo := square_polar_order_locator_exterior x loc
    have al : squarePolarAllowance D x=0 := by
      unfold squarePolarAllowance
      apply if_neg
      intro h
      obtain ⟨n,_,eq⟩ := Finset.mem_map.mp h
      exact loc ⟨n,eq.symm⟩
    exact off 0 (by decide) Mo al

theorem native_polar_mass_signed_degree {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (cap : ∀ i,D.k i≤3) :
    2*(nativePolarDenDegree S p q:ℤ)≤
      spatialDegree (nativeDeterminantValue p q r)+4*((D.n0+D.n1:ℕ):ℤ) := by
  let J := ext (nativePolarQuotient S p q)
  let k := ext (nativeDeterminantValue p q r)
  let A := (ratModel J).denom.roots.toFinset
  let B := (ratModel k).num.roots.toFinset
  let C := (ratModel k).denom.roots.toFinset
  let U := A∪(B∪C)
  have row (x : L) (_ : x∈U) : 2*((-ord x J).toNat:ℤ)≤ord x k+4*squarePolarAllowance D x := by
    have h := native_polar_mass_site S p q r bn qn p2 q2 r2 cap x
    change 2*max 0 (-ord x J)≤ord x k+4*squarePolarAllowance D x at h
    omega
  have sum := Finset.sum_le_sum row
  have n : (ratModel J).denom.roots.toFinset⊆U := Finset.subset_union_left
  have b : (ratModel k).num.roots.toFinset⊆U := Finset.subset_union_left.trans Finset.subset_union_right
  have c : (ratModel k).denom.roots.toFinset⊆U := Finset.subset_union_right.trans Finset.subset_union_right
  rw [←Finset.mul_sum,←Nat.cast_sum,sum_neg_ord_eq_denom_degree J U n,Finset.sum_add_distrib,
    sum_ord_eq_intDegree k U b c,←Finset.mul_sum] at sum
  have g := sum_allowance_le D U
  rw [←spatialDegree_extend jK _ (native_determinant_nonzero S p q r p2 q2 r2)]
  change 2*((ratModel J).denom.natDegree:ℤ)≤(ratModel k).intDegree+4*((D.n0+D.n1:ℕ):ℤ)
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
