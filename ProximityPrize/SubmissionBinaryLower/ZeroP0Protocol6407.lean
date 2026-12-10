import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.GradedShearLine6407
set_option Elab.async false
-- merged module ZeroP0Specialization6407
section Merged_ZeroP0Specialization6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroP0P64

open Polynomial B6407GradedShear B6407ScaledShearPullback B6407HomogeneousShear
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
set_option Elab.async false

section Specialization
variable {K : Type*} [Field K] [CharP K 2]

private theorem primitive_coprime_fraction {d : K[X][X]}
    (dn : d≠0) (prim : (line d d.derivative).IsPrimitive) :
    IsCoprime (d.map (algebraMap K[X] (FractionRing K[X])))
      (d.derivative.map (algebraMap K[X] (FractionRing K[X]))) := by
  let J := FractionRing K[X]
  let j := algebraMap K[X] J
  have ji : Function.Injective j := IsFractionRing.injective _ _
  apply EuclideanDomain.isCoprime_of_dvd
  · exact fun h => ((Polynomial.map_ne_zero_iff ji).mpr dn) h.1
  intro p hp pn hd he
  letI : NormalizedGCDMonoid K[X] := Classical.choice inferInstance
  let P := (IsLocalization.integerNormalization (nonZeroDivisors K[X]) p).primPart
  have pd : P.map j∣p := by
    obtain ⟨c,cn,eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) p
    have cn' : j (c:K[X])≠0 := fun h => (nonZeroDivisors.ne_zero cn) (ji (h.trans (map_zero j).symm))
    rw [Algebra.smul_def,Polynomial.algebraMap_apply] at eq
    change (IsLocalization.integerNormalization (nonZeroDivisors K[X]) p).map j =
        C (j c) * p at eq
    have factor := congrArg (Polynomial.map j)
      (eq_C_content_mul_primPart (IsLocalization.integerNormalization (nonZeroDivisors K[X]) p))
    rw [eq,Polynomial.map_mul,Polynomial.map_C] at factor
    have d₀ : P.map j∣C (j c)*p := by rw [factor]; exact dvd_mul_left _ _
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr cn')).dvd_mul_left.mp d₀
  have Pprim : P.IsPrimitive := isPrimitive_primPart _
  have d₀ : P∣d := Pprim.dvd_of_fraction_map_dvd_fraction_map (K:=J) (pd.trans hd)
  have d₁ : P∣d.derivative := Pprim.dvd_of_fraction_map_dvd_fraction_map (K:=J) (pd.trans he)
  have PL : C P∣line d d.derivative := by
    unfold line
    have h₀ : C P∣C d := _root_.map_dvd (C : K[X][X] →+* K[X][X][X]) d₀
    have h₁ : C P∣C d.derivative := _root_.map_dvd (C : K[X][X] →+* K[X][X][X]) d₁
    exact dvd_add (dvd_mul_of_dvd_left h₀ _) h₁
  have u : IsUnit P := (isPrimitive_iff_isUnit_of_C_dvd.mp prim) P PL
  exact hp (isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R:=K[X]) pn u)

private theorem specialization_resultant_ne_zero {d : K[X][X]}
    (dn : d≠0) (prim : (line d d.derivative).IsPrimitive) :
    resultant d d.derivative d.natDegree d.derivative.natDegree≠0 := by
  let j := algebraMap K[X] (FractionRing K[X])
  have ji : Function.Injective j := IsFractionRing.injective _ _
  intro z
  have e := congrArg j z
  rw [map_zero,←resultant_map_map] at e
  rw [←natDegree_map_eq_of_injective ji d,←natDegree_map_eq_of_injective ji d.derivative] at e
  exact (resultant_eq_zero_iff.mp e).2 (primitive_coprime_fraction dn prim)

private theorem natDegree_reduced_specialization (a d : K[X][X]) (red : IsReduced a d)
    (z : K) (an : a.leadingCoeff.eval z≠0) (dn : d.leadingCoeff.eval z≠0)
    (en : d.derivative.leadingCoeff.eval z≠0)
    (rn : (resultant d d.derivative d.natDegree d.derivative.natDegree).eval z≠0) :
    (denominator (a.map (evalRingHom z))).natDegree=d.natDegree := by
  let j := evalRingHom z
  let a' := a.map j
  let d' := d.map j
  have aN : a'≠0 := leadingCoeff_ne_zero.mp (by rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ an]; exact an)
  have dN : d'≠0 := leadingCoeff_ne_zero.mp (by rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ dn]; exact dn)
  have dd : d'.natDegree=d.natDegree := natDegree_map_of_leadingCoeff_ne_zero j dn
  have de : d'.derivative.natDegree=d.derivative.natDegree := by
    rw [derivative_map]
    exact natDegree_map_of_leadingCoeff_ne_zero j en
  have cp : IsCoprime d' d'.derivative := by
    by_contra no
    apply rn
    change j (resultant d d.derivative d.natDegree d.derivative.natDegree)=0
    rw [←resultant_map_map,←dd,←de,←derivative_map]
    exact resultant_eq_zero_iff.mpr ⟨Or.inl dN,no⟩
  obtain ⟨g,_,ga,gd⟩ := red.2.2
  have aa : a'=g.map j*d' := by simpa [a',d',Polynomial.map_mul] using congrArg (Polynomial.map j) ga
  have ae : a'.derivative=g.map j*d'.derivative := by
    simpa [a',d',derivative_map,Polynomial.map_mul] using congrArg (Polynomial.map j) gd
  have rel : d'*a'.derivative=d'.derivative*a' := by rw [ae,aa]; ring
  obtain ⟨pN,rel'⟩ := denominator_nonzero_and_relation a' aN
  have e : denominator a' * d'.derivative=(denominator a').derivative*d' := by
    apply mul_left_cancel₀ aN
    calc
      _ = denominator a'*(d'*a'.derivative) := by rw [rel]; ring
      _ = _ := by linear_combination d'*rel'
  have dp : d'∣denominator a' := cp.dvd_of_dvd_mul_right (by rw [e]; exact dvd_mul_left _ _)
  have pc := reduced_coprime a' aN
  have divis : denominator a' ∣ (denominator a').derivative*d' := by
    rw [←e]
    exact dvd_mul_right _ _
  have pd : denominator a'∣d' := pc.dvd_of_dvd_mul_left divis
  exact (le_antisymm (natDegree_le_of_dvd pd dN) (natDegree_le_of_dvd dp pN)).trans dd

/-- Keep the spatial degree of a reduced logarithmic denominator under all
seed specializations except the zeros of a single polynomial. -/
theorem reduced_denominator_stable (a d : K[X][X]) (an : a≠0) (red : IsReduced a d)
    (h : ℕ) (ha : ∀ i,(a.coeff i).natDegree≤h) (hd : ∀ i,(d.coeff i).natDegree≤h) :
    ∃ E : Finset K,E.card≤(2*d.natDegree+3)*h ∧
      ∀ z∉E, a.map (evalRingHom z)≠0 ∧
        (denominator (a.map (evalRingHom z))).natDegree=d.natDegree := by
  classical
  have lc := ha a.natDegree
  rw [coeff_natDegree] at lc
  have lcn := leadingCoeff_ne_zero.mpr an
  by_cases zero : d.natDegree=0
  · refine ⟨a.leadingCoeff.roots.toFinset,
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (lc.trans ?_)),?_⟩
    · rw [zero]
      omega
    intro z hz
    have az : a.leadingCoeff.eval z≠0 := fun zz =>
      hz (Multiset.mem_toFinset.mpr ((mem_roots lcn).mpr zz))
    have ann : a.map (evalRingHom z)≠0 := leadingCoeff_ne_zero.mp
      (by rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ az]; exact az)
    have d0 : d.derivative=0 := by
      rw [eq_C_of_natDegree_eq_zero zero,derivative_C]
    obtain ⟨g,gn,ga,gd⟩ := red.2.2
    have aa : a.derivative=0 := by rw [gd,d0,mul_zero]
    have ap : (a.map (evalRingHom z)).derivative=0 := by simp [derivative_map,aa]
    obtain ⟨dn,rel⟩ := denominator_nonzero_and_relation _ ann
    have dz : (denominator (a.map (evalRingHom z))).derivative=0 := by
      rw [ap,mul_zero,eq_comm,mul_eq_zero] at rel
      exact rel.resolve_right ann
    have cop := reduced_coprime _ ann
    rw [dz,isCoprime_zero_right] at cop
    exact ⟨ann,(natDegree_eq_zero_of_isUnit cop).trans zero.symm⟩
  have ddn : d.derivative≠0 := by
    intro dz
    have hunit := (isPrimitive_iff_isUnit_of_C_dvd.mp red.2.1) d
    have dv : C d∣line d d.derivative := by simp only [dz,line,Polynomial.C_0,add_zero,dvd_mul_right]
    exact zero (natDegree_eq_zero_of_isUnit (hunit dv))
  let R := resultant d d.derivative d.natDegree d.derivative.natDegree
  let F := a.leadingCoeff*d.leadingCoeff*d.derivative.leadingCoeff*R
  have dn := red.1
  have rn : R≠0 := specialization_resultant_ne_zero dn red.2.1
  have fn : F≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero lcn (leadingCoeff_ne_zero.mpr dn))
      (leadingCoeff_ne_zero.mpr ddn)) rn
  have hd' (i : ℕ) : (d.derivative.coeff i).natDegree≤h := by
    rw [coeff_derivative]
    exact natDegree_mul_le.trans (by simp [natDegree_natCast]; exact hd _)
  have rh : R.natDegree≤(2*d.natDegree)*h := by
    have b (p : K[X][X]) (hp : ∀ i,(p.coeff i).natDegree≤h) :
        B6401KerD2.wdegBi 0 p≤h := by
      apply (B6401KerD2.wdegBi_le_iff 0 h p).mpr
      intro j i nz
      simpa only [Nat.mul_zero,Nat.add_zero] using (le_natDegree_of_ne_zero nz).trans (hp j)
    have e := B6401KerD2.natDegree_resultant_le_wdegBi 0 h h d.natDegree d.derivative.natDegree
      d d.derivative (b d hd) (b d.derivative hd') le_rfl le_rfl
    simp only [Nat.mul_zero,Nat.sub_zero] at e
    change R.natDegree≤d.derivative.natDegree*h+d.natDegree*h at e
    have dd : d.derivative.natDegree≤d.natDegree := (natDegree_derivative_le d).trans (Nat.sub_le _ _)
    have m := Nat.mul_le_mul_right h dd
    rw [two_mul,add_mul]
    omega
  have Fh : F.natDegree≤(2*d.natDegree+3)*h := by
    have l := hd d.natDegree
    have l' := hd' d.derivative.natDegree
    rw [coeff_natDegree] at l l'
    have x := natDegree_mul_le (p:=a.leadingCoeff) (q:=d.leadingCoeff)
    have y := natDegree_mul_le (p:=a.leadingCoeff*d.leadingCoeff) (q:=d.derivative.leadingCoeff)
    have z := natDegree_mul_le (p:=a.leadingCoeff*d.leadingCoeff*d.derivative.leadingCoeff) (q:=R)
    change F.natDegree≤_ at z
    rw [add_mul]
    omega
  refine ⟨F.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans Fh),?_⟩
  intro z hz
  have ne : F.eval z≠0 := fun zz => hz (Multiset.mem_toFinset.mpr ((mem_roots fn).mpr zz))
  simp only [F,eval_mul,mul_ne_zero_iff] at ne
  have az : a.map (evalRingHom z)≠0 := leadingCoeff_ne_zero.mp
    (by rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ ne.1.1.1]; exact ne.1.1.1)
  exact ⟨az,natDegree_reduced_specialization a d red z ne.1.1.1 ne.1.1.2 ne.1.2 ne.2⟩

end Specialization

end ProximityPrize.SubmissionBinaryLower.B6407ZeroP0P64

end Merged_ZeroP0Specialization6407
