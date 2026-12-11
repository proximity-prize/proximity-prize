import ProximityPrize.SubmissionBinaryLower.ReceiverExteriorCount6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401Params B6407ScaledShearPullback B6407ExteriorNative B6407ZeroMiddle B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-- A monic base-field polynomial representing precisely the selected odd roots of a,
with all roots of b removed. Its roots remain simple over the algebraic closure. -/
theorem native_odd_root_polynomial6411 (a b:K[X]) (an:a≠0) :
    ∃ ρ:K[X], ρ.Monic ∧ (∀ x:L,((ρ.map jK).rootMultiplicity x ≤ 1)) ∧
    (∀ x:L,(ρ.map jK).eval x=0 ↔ (a.map jK).rootMultiplicity x%2=1 ∧ (b.map jK).eval x≠0) := by
  classical
  let t:=denominator a
  let g:=EuclideanDomain.gcd t b
  have tn : t≠0:=(denominator_nonzero_and_relation a an).1
  have gd:g∣t:=EuclideanDomain.gcd_dvd_left _ _
  have gb:g∣b:=EuclideanDomain.gcd_dvd_right _ _
  obtain ⟨r,tr⟩:=gd
  have gn:g≠0:=fun z => tn (by simp [tr,z])
  have rn:r≠0:=fun z => tn (by simp [tr,z])
  let c := r.leadingCoeff⁻¹
  have cn:c≠0:=inv_ne_zero (leadingCoeff_ne_zero.mpr rn)
  let ρ := C c*r
  have mon : ρ.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr rn))
  have jn (p:K[X]) (n:p≠0) : p.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n
  have ord (x:L) : (g.map jK).rootMultiplicity x + (r.map jK).rootMultiplicity x=(a.map jK).rootMultiplicity x%2 := by
    have e:=congrArg (fun v:K[X] => (v.map jK).rootMultiplicity x) tr
    simp only [Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (jn g gn) (jn r rn))] at e
    exact e.symm.trans (reduced_leading_root_order jK a an x)
  have cc : (jK c)≠0:=(_root_.map_ne_zero jK).mpr cn
  have ordr (x:L) : (ρ.map jK).rootMultiplicity x=(r.map jK).rootMultiplicity x := by
    simp only [ρ,Polynomial.map_mul,Polynomial.map_C,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr cc) (jn r rn)),
      rootMultiplicity_C,zero_add]
  refine ⟨ρ,mon,(fun x => by rw [ordr];have p:=ord x;omega),?_⟩
  intro x
  change (ρ.map jK).IsRoot x ↔ _
  rw [←rootMultiplicity_pos (jn ρ mon.ne_zero),ordr]
  have eq:=ord x
  constructor
  · intro rpos
    have gr : (g.map jK).eval x≠0 := fun z => by have q:=(rootMultiplicity_pos (jn g gn)).mpr z;omega
    have rt : (t.map jK).eval x=0 := by
      rw [tr,Polynomial.map_mul,eval_mul,(rootMultiplicity_pos (jn r rn)).mp rpos,mul_zero]
    refine ⟨by omega,?_⟩
    intro bx
    apply gr
    dsimp only [g]
    rw [EuclideanDomain.gcd_eq_gcd_ab]
    simp [rt,bx]
  · rintro ⟨h,bx⟩
    have gx : (g.map jK).eval x≠0 := by
      intro z
      obtain ⟨l,v⟩:=gb
      apply bx
      rw [v,Polynomial.map_mul,eval_mul,z,zero_mul]
    rw [rootMultiplicity_eq_zero gx] at eq
    omega

private theorem deg_simple_of_subset {F:Type*} [Field F] [IsAlgClosed F] (r a:F[X])
    (rn:r≠0) (an:a≠0) (simple:∀ x:F,r.rootMultiplicity x ≤ 1)
    (imp:∀ x:F,r.eval x=0 → a.eval x=0) : r.natDegree ≤ a.natDegree := by
  classical
  let R:=r.roots.toFinset
  let A:=a.roots.toFinset
  have sub:R⊆A:=by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots an).mpr (imp x ((mem_roots rn).mp (Multiset.mem_toFinset.mp hx))))
  have low:=sum_multiplicities_eq_degree r R (Finset.Subset.refl R)
  have hj : ∑ x∈R,r.rootMultiplicity x ≤ ∑ x∈R,a.rootMultiplicity x := by
    apply Finset.sum_le_sum
    intro x hx
    have e:= (rootMultiplicity_pos an).mpr (imp x ((mem_roots rn).mp (Multiset.mem_toFinset.mp hx)))
    exact (simple x).trans e
  have all:=sum_multiplicities_eq_degree a A (Finset.Subset.refl A)
  have compare : ∑ x∈R,a.rootMultiplicity x ≤ ∑ x∈A,a.rootMultiplicity x :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (by intros;omega)
  omega

/-- Complete external-root rank supply in units of base-field coefficients. -/
theorem native_exterior_rho6411 (D:KerD45Data) (mid:D.gj 1=0) :
    ∃ ρ:K[X],ρ.Monic ∧ ρ.natDegree ≤ (D.gj 2).natDegree ∧ (∀ x:L,(ρ.map jK).rootMultiplicity x ≤ 1) ∧
      (denominator (D.gj 2)).natDegree ≤ ρ.natDegree+D.n0+(nativeFiniteOneSites D).card+
        B6407H16Total.nativeExceptional D+D.n3+(D.W_F-B6401Params.wY+1-B6407P0Profile.fitLoad D) ∧
      ∀ x:L,(ρ.map jK).eval x=0 → ((D.gj 2).map jK).rootMultiplicity x%2=1 ∧
        (∀ i:I,jK (BinaryIRSProfile.domain i)≠x) ∧ ((D.gj 0).map jK).eval x≠0 := by
  classical
  obtain ⟨E,count,each⟩:=odd_exterior_supply6411 D mid
  obtain ⟨ρ,mon,simple,eq⟩:=native_odd_root_polynomial6411 (D.gj 2) (Ndom*D.gj 0) D.g2_ne_zero
  have rn : ρ.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
  have an := (Polynomial.map_ne_zero_iff (jK).injective).mpr D.g2_ne_zero
  have bound : ρ.natDegree ≤ (D.gj 2).natDegree := by
    have bd:=deg_simple_of_subset (ρ.map jK) ((D.gj 2).map jK) rn an simple (by
      intro x hx
      have o:=((eq x).mp hx).1
      exact (rootMultiplicity_pos an).mp (by omega))
    simpa only [natDegree_map] using bd
  have sub : E⊆(ρ.map jK).roots.toFinset := by
    intro x hx
    obtain ⟨o,far,c⟩:=each x hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots rn).mpr
    apply (eq x).mpr
    refine ⟨o,?_⟩
    rw [Polynomial.map_mul,eval_mul]
    apply mul_ne_zero _ c
    unfold Ndom
    rw [Polynomial.map_prod,eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (Ne.symm (far i))
  have le:= (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rw [natDegree_map] at le
  refine ⟨ρ,mon,bound,simple,by omega,?_⟩
  intro x hx
  obtain ⟨o,n⟩:=(eq x).mp hx
  rw [Polynomial.map_mul,eval_mul] at n
  refine ⟨o,?_,right_ne_zero_of_mul n⟩
  rintro i rfl
  have e := B6407ExteriorNative.locator_root i
  apply left_ne_zero_of_mul n
  rw [eval_map_apply,e,map_zero]

#print axioms native_odd_root_polynomial6411
#print axioms native_exterior_rho6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
