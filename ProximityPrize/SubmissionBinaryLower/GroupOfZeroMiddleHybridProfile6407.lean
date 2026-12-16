import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import Mathlib.Algebra.Polynomial.RingDivision
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407

-- Source unit ZeroP0Protocol6407.lean
section UnitOfZeroP0Protocol6407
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
    (h : ℕ) (ha : ∀ i,(a.coeff i).natDegree≤ h) (hd : ∀ i,(d.coeff i).natDegree≤ h) :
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
  have hd' (i : ℕ) : (d.derivative.coeff i).natDegree≤ h := by
    rw [coeff_derivative]
    exact natDegree_mul_le.trans (by simp [natDegree_natCast]; exact hd _)
  have rh : R.natDegree≤(2*d.natDegree)*h := by
    have b (p : K[X][X]) (hp : ∀ i,(p.coeff i).natDegree≤ h) :
        B6401KerD2.wdegBi 0 p≤ h := by
      apply (B6401KerD2.wdegBi_le_iff 0 h p).mpr
      intro j i nz
      simpa only [Nat.mul_zero,Nat.add_zero] using (le_natDegree_of_ne_zero nz).trans (hp j)
    have e := B6401KerD2.natDegree_resultant_le_wdegBi 0 h h d.natDegree d.derivative.natDegree
      d d.derivative (b d hd) (b d.derivative hd') le_rfl le_rfl
    simp only [Nat.mul_zero,Nat.sub_zero] at e
    change R.natDegree≤ d.derivative.natDegree*h+d.natDegree*h at e
    have dd : d.derivative.natDegree≤ d.natDegree := (natDegree_derivative_le d).trans (Nat.sub_le _ _)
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
end UnitOfZeroP0Protocol6407

-- Source unit NativeDenominatorProtocol6407.lean
section UnitOfNativeDenominatorProtocol6407
set_option Elab.async false

-- merged module NativeDenominator6407
section Merged_NativeDenominator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback B6407ZeroP0P64
open B6401ListAndMCA (evalZBiPoly)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem NativeAt.leading_specialization {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 2=((f.F.coeff 1).coeff 4).map (evalRingHom z) := by
  have even : n.D.f1.coeff 4=n.D.gj 2 := by simpa only [Fin.val_two] using n.D.f1_coeff_even 2
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

theorem coefficient_mixed_height (F : ContactPoly (Polynomial K)) (q H k j a : ℕ)
    (height : mixed q F≤ H) : (((F.coeff k).coeff j).coeff a).natDegree≤ H := by
  by_cases zero : ((F.coeff k).coeff j).coeff a=0
  · simp [zero]
  · have h := (mixed_le_iff q H F).mp height k j a zero
    exact (Nat.le_add_right _ _).trans h

private theorem exception_bound (t q : ℕ) (ht : t≤367126) :
    (2*t+3)*(106*q)≤100000000*q := by
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right q (by omega : (2*t+3)*106≤100000000)

/-- The native degree of the logarithmic denominator is constant across the
remaining seeds after excluding a finite set of at most one hundred million per power. -/
theorem stable_denominator_small {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q)
    (weightHi : f.WF≤5610000) (height : mixed q f.F<106*q) :
    ∃ (den : K[X][X]) (E : Finset K), IsReduced ((f.F.coeff 1).coeff 4) den ∧
      E.card≤100000000*q ∧
      ∀ z∉E,∀ (P : K[X]) (Az : Finset I),∀ d : NativeAt f z P Az,
        (denominator (d.D.gj 2)).natDegree=den.natDegree := by
  let a := (f.F.coeff 1).coeff 4
  have an : a≠0 := by
    change (f.F.coeff 1).coeff 4≠0
    rw [←f.quartic,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    rw [←f.slope,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
  obtain ⟨g,d,gn,dn,_,ad,ae,prim⟩ := exists_primitive_denominator a an
  have red : IsReduced a d := ⟨dn,prim,g,gn,ad,ae⟩
  have part := factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red
  have ddeg : d.natDegree≤367126 := by
    have w := part.2.1
    rw [f.fw] at w
    change d.natDegree+4*1048575+(1048575-1)≤ f.WF at w
    omega
  have asd (i : ℕ) : (a.coeff i).natDegree≤106*q := coefficient_mixed_height f.F q _ 1 4 i height.le
  have dsd (i : ℕ) : (d.coeff i).natDegree≤106*q := by
    apply (seedDegree_le d (106*q)).mp
    have u := part.2.2
    omega
  obtain ⟨E,ec,keep⟩ := reduced_denominator_stable a d an red (106*q) asd dsd
  refine ⟨d,E,red,ec.trans (exception_bound _ _ ddeg),?_⟩
  intro z hz P Az n
  rw [n.leading_specialization]
  exact (keep z hz).2


theorem NativeAt.middle_specialization {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) :
    n.D.gj 1=((f.F.coeff 1).coeff 2).map (evalRingHom z) := by
  have even : n.D.f1.coeff 2=n.D.gj 1 := by simpa only [Fin.val_one] using n.D.f1_coeff_even 1
  have eq : n.D.f1=(evalZContact f.F z).coeff 1 := by
    rw [←n.contact]
    unfold B6407Table4Common.KerD45Data.f1
    rfl
  rw [←even,eq]
  simp only [evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]

def MiddleStable {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (z : K) : Prop :=
  (((f.F.coeff 1).coeff 2).map (evalRingHom z)=0) → (f.F.coeff 1).coeff 2=0

theorem stable_middle {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤106*q) :
    ∃ E : Finset K,E.card≤106*q ∧ ∀ z∉E,MiddleStable f z := by
  let b := (f.F.coeff 1).coeff 2
  by_cases zero : b=0
  · exact ⟨∅,by simp,fun _ _ _ => zero⟩
  let E := b.leadingCoeff.roots.toFinset
  have cap := coefficient_mixed_height f.F q (106*q) 1 2 b.natDegree height
  change (b.coeff b.natDegree).natDegree≤106*q at cap
  rw [coeff_natDegree] at cap
  refine ⟨E,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans cap),?_⟩
  intro z hz vanish
  have nz : b.leadingCoeff.eval z≠0 := fun h =>
    hz (Multiset.mem_toFinset.mpr ((mem_roots (leadingCoeff_ne_zero.mpr zero)).mpr h))
  have lead : (b.map (evalRingHom z)).leadingCoeff≠0 := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ nz]
    exact nz
  change b.map (evalRingHom z)=0 at vanish
  exact (lead (by rw [vanish,leadingCoeff_zero])).elim

theorem NativeAt.generic_middle_zero {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az)
    (clean : MiddleStable f z) (zero : n.D.gj 1=0) :
    (f.F.coeff 1).coeff 2=0 :=
  clean (n.middle_specialization.symm.trans zero)

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

end Merged_NativeDenominator6407

-- merged module NativeDenominatorProtocol6407
section Merged_NativeDenominatorProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev denominatorReserve (q : ℕ) := 2000000000*q


private theorem widen {u₀ u₁ : I→ K} {q : ℕ} {S E : Finset K}
    {P : K→ K[X]} {Az : K→ Finset I} {cap total : ℕ}
    (p : FamilyPayment u₀ u₁ q (S\E) P Az cap)
    (r : E.card+cap≤ total) : FamilyPayment u₀ u₁ q S P Az total := by
  classical
  obtain ⟨E',n,parts,cost,sub,cov,price,num⟩ := p
  refine ⟨E∪E',n,parts,cost,fun i => (sub i).trans Finset.sdiff_subset,?_,price,?_⟩
  · intro z hz
    by_cases he : z∈E
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
    · rcases Finset.mem_union.mp (cov (Finset.mem_sdiff.mpr ⟨hz,he⟩)) with h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
  · have h := Finset.card_union_le E E'
    omega

private theorem small_payment {u₀ u₁ : I→ K} {q : ℕ} {S : Finset K}
    {P : K→ K[X]} {Az : K→ Finset I} {cap : ℕ} (h : S.card≤ cap) :
    FamilyPayment u₀ u₁ q S P Az cap := by
  exact ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,
    fun i => Fin.elim0 i,by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩



end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

end Merged_NativeDenominatorProtocol6407
end UnitOfNativeDenominatorProtocol6407

-- Source unit ExteriorInterpolation6411.lean
section UnitOfExteriorInterpolation6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (BadRows)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
set_option Elab.async false
variable {K : Type} [Field K] [CharP K 2] {I R B : Type*} [Fintype I] [Fintype R] [Fintype B]

theorem interpolate_with_exterior_rows6411 {w W WF s q T H J JB : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hJB : W/(w-1)≤ JB ∨ J+s≤ JB)
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (orders primaryOrder : I→ℕ) (reg : R→ I) (bad : B→ I) (regularDepth regularPrimary : R→ℕ) (exceptionalDepth : B→ℕ)
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (hirr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (d : K[X][X]) (dn : d≠0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree=4)
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
    (exactOrd : ∀ i,∃ a b,a+b=orders i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (a L : B→ Fibre K) (db : B→ℕ)
    (hd : ∀ i,db i≤ JB) (hLne : ∀ i,L i≠0)
    (ha : ∀ i,Bounds (a i) 0 5 0) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    {A : Type*} [Fintype A] (externalRows : Global K w W s q T →ₗ[K] (A → K))
    (surplus : (∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
        (∑ r,Fintype.card (B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)))+
        Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+Fintype.card A+
        Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
    ∃ (u : Global K w W s q T) (v : Aux K primaryOrder orders s 1 q T H), externalRows u=0 ∧
      resultant F (source q T u) 1 s≠0 ∧ (changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
      (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
      (∀ r : R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤ J+4*s →
        ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
      (∀ r : B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
        (localSource (x (bad r)) (y (bad r)) u)) := by
  classical
  let U := GradedSlots w W s q T J d.natDegree (seedDegree d)→ K
  let V := Aux K primaryOrder orders s 1 q T H
  let C := ExceptionalColumns B s JB T H exceptionalDepth db→ K
  let bx := x ∘ bad
  let byv := y ∘ bad
  let bf (r : B) := localized (bx r) (byv r) fc
  let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
    ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
  let sourceRead := (gradedNative d w W s q T J).comp
    ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
  let primaryRows := (primary primaryOrder orders x y fc).comp
    (L₁.comp (LinearMap.fst K (U×V) C))
  let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K) :=
    LinearMap.pi (fun i =>
      (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
  let zread (i : B) : C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
    LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
  let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
    (B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
      (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
  let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth→ K) :=
    LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
  let rows := (primaryRows.prod (regularRows.prod BRows)).prod (externalRows.comp sourceRead)
  have bz (uvz : (U×V)×C) (h : BRows uvz=0) (i : B) : btests i uvz=0 := by
    funext j t
    exact congrFun h ⟨i,j,t⟩
  let out := (LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
  have hw0 : 0< w := by omega
  have hfc := heq ▸ height
  have hf r j : Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
    shifted_factor (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
  have unique : ∀ u,rows u=0 → out u=0 → u=0 := by
    rintro ⟨⟨u,v⟩,z⟩ both eu
    have eq := congrArg Prod.fst both
    have p : primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0 :=
      congrArg Prod.fst eq
    change u=0 at eu
    have uu : gradedNative d w W s q T J u=0 := by rw [eu,map_zero]
    have vz : v=0 := zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
      (gradedNative d w W s q T J u,v) p uu
    have ez : BRows ((u,v),z)=0 := congrArg (fun p => p.2.2) eq
    have zz : z=0 := by
      funext ⟨i,j,t⟩
      let g := localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
      have e : sourceRead ((u,v),z)=0 := uu
      have et := bz ((u,v),z) ez i
      change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g
        (sourceRead ((u,v),z),zread i z)=0 at et
      rw [e] at et
      have hG (j : ℕ) : Bounds ((g 0).coeff j) (s+3*j) JB T := by
        simp only [map_zero,coeff_zero]
        exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
      have h := B6402ExceptionalInterpolation.unique_aux (bf i) (a i) (L i) g (0,zread i z)
        hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
      exact congrFun (congrFun h j) t
    simp [eu,vz,zz]
  have sz :
      Module.finrank K ((Rows K primaryOrder s q T ×
        (((r : R)→ B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K)×(ExceptionalRows B s JB T H exceptionalDepth→ K))) × (A → K))+
        Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
          (J-4) d.natDegree (seedDegree d)→ K) < Module.finrank K ((U×V)×C) := by
    simp only [Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
      Finset.card_univ,nsmul_eq_mul]
    simpa only [Nat.add_assoc,Nat.cast_id] using surplus
  obtain ⟨co,inj⟩ := gradedBad_inj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
  obtain ⟨⟨⟨u,v⟩,z⟩,both,notBad⟩ := exists_outside_bad rows out _ co inj unique sz
  let U' := gradedNative d w W s q T J u
  have zero := congrArg Prod.fst both
  have hp : primary primaryOrder orders x y fc (U',v)=0 := congrArg Prod.fst zero
  have proper := graded_proper dn dp w W s q T J hw F hirr hirrK slope inv u notBad
  have cap' := (gradedSource_bounds dn dp w W s q T J hw u).2.2.2.2
  have r := reconstructed_native dn dp w W s q T J hw u
  refine ⟨U',v,congrArg Prod.snd both,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
  · exact kernel_contact primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
  · have er : regularRows ((u,v),z)=0 := congrArg (fun p => p.2.1) zero
    intro i l hl j lo hi
    have eo : B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
      congrFun er i
    exact B6402RegularSystem.tests_zero F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
      (hy (reg i)) height U' eo l j hl lo hi
  · have eb : BRows ((u,v),z)=0 := congrArg (fun p => p.2.2) zero
    intro i
    have e := bz ((u,v),z) eb i
    let g := localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
    change B6402ExceptionalInterpolation.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
    have gr j : Bounds ((g U').coeff j) (s+3*j) JB T := by
      rcases hJB with h | h
      · exact (shifted_source hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
      · exact (shifted_graded_native dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
    exact B6402ExceptionalInterpolation.detects (bf i) (a i) (L i) g (U',zread i z)
      hH (hd i) (hf i) (ha i) (hL i) gr e


#print axioms interpolate_with_exterior_rows6411
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end UnitOfExteriorInterpolation6411

-- Source unit ExteriorRemainder6411.lean
section UnitOfExteriorRemainder6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem
open scoped Classical BigOperators
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]
variable {w W s q T : ℕ}

abbrev ExteriorTests (b J s cap deg : ℕ) :=
  Σ h : Fin b, Fin (J+3*s+4*h.val+1) × Fin (cap+1) × Fin deg

noncomputable def nativeResMap6411 (F : ContactPoly (Polynomial K)) :
    Global K w W s q T →ₗ[K] BiPoly (Polynomial K) where
  toFun u := resultant F (source q T u) 1 s
  map_add' u v := by
    simp only [source_add,resultant_deg1_char2,coeff_add,add_mul,Finset.sum_add_distrib]
  map_smul' c u := by
    rw [source_smul]
    simp only [resultant_deg1_char2,cC,coeff_C_mul,mul_assoc,←Finset.mul_sum]
    rw [Algebra.smul_def]; rfl

noncomputable def exteriorTests6411 (F : ContactPoly (Polynomial K)) (rho : K[X]) (b J cap : ℕ) :
    Global K w W s q T →ₗ[K] (ExteriorTests b J s cap rho.natDegree → K) :=
  LinearMap.pi fun ⟨h,j,l,i⟩ =>
    (lcoeff K i.val).comp ((modByMonicHom rho).comp ((hasseDeriv (2*h.val)).comp
      (((lcoeff (Polynomial K) l.val).restrictScalars K).comp (Polynomial.Bivariate.swap.toLinearMap.comp
        (((lcoeff (Polynomial (Polynomial K)) j.val).restrictScalars K).comp (nativeResMap6411 F))))))

theorem exteriorTests_dvd6411 (F : ContactPoly (Polynomial K)) (rho : K[X]) (hm : rho.Monic)
    (b J cap : ℕ) (u : Global K w W s q T) (hu : exteriorTests6411 F rho b J cap u=0)
    {h j l : ℕ} (hh : h< b) (hj : j≤ J+3*s+4*h) (hl : l≤ cap) :
    rho ∣ hasseDeriv (2*h) ((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l) := by
  by_cases one : rho=1
  · rw [one]; exact one_dvd _
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  ext i
  rw [coeff_zero]
  by_cases hi : i< rho.natDegree
  · exact congrFun hu ⟨⟨h,hh⟩,⟨j,Nat.lt_succ_of_le hj⟩,⟨l,by omega⟩,⟨i,hi⟩⟩
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ hm one).trans_le (by omega))

theorem exteriorTests_root6411 {L : Type*} [Field L] (e : K →+* L)
    (F : ContactPoly (Polynomial K)) (rho : K[X]) (hm : rho.Monic) (b J cap : ℕ)
    (u : Global K w W s q T) (hu : exteriorTests6411 F rho b J cap u=0)
    {h j l : ℕ} (hh : h< b) (hj : j≤ J+3*s+4*h) (hl : l≤ cap)
    {x : L} (hx : (rho.map e).eval x=0) :
    (taylor x ((((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l)).map e)).coeff (2*h)=0 := by
  obtain ⟨v,hv⟩ := exteriorTests_dvd6411 F rho hm b J cap u hu hh hj hl
  rw [taylor_coeff,hasseDeriv_map,hv,Polynomial.map_mul,eval_mul,hx,zero_mul]

theorem exteriorTests_card6411 (b J s cap deg : ℕ) :
    Fintype.card (ExteriorTests b J s cap deg) =
    (∑ h : Fin b, (J+3*s+4*h.val+1))*(cap+1)*deg := by
  simp only [ExteriorTests,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  simp only [Finset.sum_mul,Nat.mul_assoc]

#print axioms exteriorTests_root6411
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end UnitOfExteriorRemainder6411

-- Source unit ExteriorPricedCapture6411.lean
section UnitOfExteriorPricedCapture6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K : Type} [Field K] [CharP K 2] {I R E : Type*} [Fintype I] [DecidableEq I] [Fintype R]


theorem cleared_from_exterior6411 {w W WF s q T H J : ℕ}
    (hw : 1< w) (hs : 1≤ s)
    (x : I↪K) (y : I→ K[X]) (reg : R→ I) (ex : E→ I)
    (regularSites : Finset I) (depth : ℕ)
    (k m b : I→ℕ) (br : R→ℕ) (be er : E→ℕ)
    (cover : ∀ i∈regularSites, ∃ r,reg r=i ∧ br r=depth)
    (mark : ∀ i,b i≠0 →
      (∃ r : R,reg r=i ∧ br r=b i) ∨ (∃ r : E,ex r=i ∧ be r=b i))
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (fweight : wdeg w F≤ WF) (hwf : w-1≤ WF)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (kreg : ∀ r,k (reg r)=2)
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (u : Global K w W s q T) (v : Aux K m k s 1 q T H)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i,rho.eval (x i)≠0) (extra old : ℕ)
    (wide : W=old+extra*rho.natDegree) (extDiv : spatialEmbed6411 (rho^extra) ∣ resultant F (source q T u) 1 s)
    (proper : resultant F (source q T u) 1 s≠0)
    (qcap : (resultant F (source q T u) 1 s).natDegree≤ J+4*s)
    (primary : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
    (regTests : ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s≤2*l+j → j≤ J+4*s →
      ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
    (L : E→ Fibre K)
    (exForm : ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
      (X:Fibre K)^(er r)*L r)
    (exTests : ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
      ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)) :
    ∃ (Q' : BiPoly (Polynomial K)) (excluded : Finset K),Q'≠0 ∧ Q'.natDegree≤ J+4*s ∧
      excluded.card≤ Fintype.card R*H ∧
      (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
      weightedSupportDegree Q' w+2*depth*regularSites.card≤ old+s*(WF-(w-1)) ∧
      (∀ i,resultantOrder (m i) (k i) s≤
        lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
      ∀ z∉excluded,∀ (P : K[X]) (fits : Finset I),P.natDegree≤ w → evalContact (evalZContact F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) →
        IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
        old<(∑ i,if i∈fits then 2*m i else 2*b i) →
        BCHKSSubstitutionVanish.triEval Q' z P=0 := by
  classical
  let G := source q T u
  let Q := resultant F G 1 s
  have hw0 : 0< w := by omega
  obtain ⟨Gi,Gs,Gw,Gz⟩ := source_bounds hw0 u
  have Ftop : F.coeff 1≠0 := by rw [←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr irr.ne_zero
  have ordR (i : I) : OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s) := by
    change OrdGE (resultant F G 1 s) (x i) (y i) _
    rw [heq]
    have p := ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
    simpa only [G,source,resultantOrder] using p
  have regOrd (r : R) : OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s) := by
    simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
      show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
  have loc (i : I) (hi : i∈regularSites) :
      C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q := by
    obtain ⟨r,hr,hb⟩ := cover i hi
    rw [←hr,←hb]
    apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
      slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
    rintro ⟨a,h⟩
    exact regF r (by simp [evalXAt,h])
  obtain ⟨excluded,loss,zcap,_,captures⟩ := capture_from_exterior6411 hw hs x y reg ex k m b br be er
    mark fc F heq height irr slope inv quartic ord kreg regF u v rho pn away extra extDiv proper qcap primary regTests L exForm exTests
  have oldLoc : locator x regularSites depth ∣ Q := by
    obtain ⟨u,_,eq⟩ := factored x regularSites depth Q proper loc
    exact ⟨u,eq⟩
  have weight : weightedSupportDegree Q w ≤ (old+s*(WF-(w-1)))+extra*rho.natDegree := by
    have h : weightedSupportDegree Q w≤ W+s*(WF-(w-1)) := by
      simpa only [one_mul] using
        weightedSupportDegree_resultant_le F G w WF W 1 s fweight Gw (by simpa using hwf)
    omega
  obtain ⟨U,un,eq,deg,wt,zs,ords,drop⟩ := exterior_clean6411 rho pn x regularSites depth extra w _
    (T+s*H) away Q proper oldLoc extDiv weight zcap
  refine ⟨U,excluded,un,deg.trans qcap,loss,zs,wt,?_,?_⟩
  · intro i
    have h : resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i) := (ordGE_iff proper _ _ _).mp (ordR i)
    have t := ords i (y i)
    omega
  · intro z hz P fits pd onF agree cop load
    have load' : old<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) := by
      refine load.trans_le (Finset.sum_le_sum ?_)
      intro i _
      by_cases h : i∈fits
      · simp only [ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
      · simp only [ite_eq_right h,ite_eq_right (fun e => h ((agree i).mpr e)),le_refl]
    exact drop z P (captures z hz P pd onF cop (by omega))

open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback B6402ExceptionalSupport
variable [Fintype E]
private theorem exterior_generic_power6411 (n : ℕ) (h : n≤5) :
    Bounds ((X:Fibre K)^n) 0 5 0 := by
  have o : B6402LocalSupport.Series (locW : LocalPoly (Polynomial K)) 0 1 0 :=
    B6402LocalSupport.ordinate
  have b := (o.pow n) 0
  change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
  rw [←map_pow,coeff_C_zero] at b
  exact b.mono (by simp) (by simpa using h) (by simp)

theorem interpolate_cleared_exterior6411 {w W WF s q T H J JB : ℕ}
    (hw : 1< w) (hs : 1≤ s) (hH : H≤ T) (hJB : W/(w-1)≤ JB ∨ J+s≤ JB)
    (x : I↪K) (y : I→ K[X]) (reg : R→ I) (ex : E→ I)
    (regularSites : Finset I) (depth : ℕ)
    (k m b : I→ℕ) (br : R→ℕ) (be er : E→ℕ)
    (cover : ∀ i∈regularSites, ∃ r,reg r=i ∧ br r=depth)
    (mark : ∀ i,b i≠0 →
      (∃ r : R,reg r=i ∧ br r=b i) ∨ (∃ r : E,ex r=i ∧ be r=b i))
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (fweight : wdeg w F≤ WF) (hwf : w-1≤ WF)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (hirrK : Irreducible (liftCRat F))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (hy : ∀ i,(y i).natDegree≤ q)
    (d : K[X][X]) (dn : d≠0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree=4)
    (kreg : ∀ r,k (reg r)=2)
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (L : E→ Fibre K) (db : E→ℕ)
    (hd : ∀ i,db i≤ JB) (hLne : ∀ i,L i≠0)
    (er5 : ∀ i,er i≤5) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (exForm : ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
      (X:Fibre K)^(er r)*L r)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i,rho.eval (x i)≠0) (depthE old : ℕ)
    (wide : W=old+2*depthE*rho.natDegree)
    (jetFactor : ∀ u : Global K w W s q T, (changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J →
      exteriorTests6411 F rho depthE J (T+s*H) u=0 →
      spatialEmbed6411 (rho^(2*depthE)) ∣ resultant F (source q T u) 1 s)
    (surplus : (∑ i,Fintype.card (Seeds (m i) s q T))+
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
        Fintype.card (ExceptionalRows E s JB T H be)+Fintype.card (ExteriorTests depthE J s (T+s*H) rho.natDegree)+
        Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns E s JB T H be db)) :
    ∃ (Q' : BiPoly (Polynomial K)) (excluded : Finset K),Q'≠0 ∧ Q'.natDegree≤ J+4*s ∧
      excluded.card≤ Fintype.card R*H ∧
      (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
      weightedSupportDegree Q' w+2*depth*regularSites.card≤ old+s*(WF-(w-1)) ∧
      (∀ i,resultantOrder (m i) (k i) s≤
        lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
      ∀ z∉excluded,∀ (P : K[X]) (fits : Finset I),P.natDegree≤ w → evalContact (evalZContact F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) →
        IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
        old<(∑ i,if i∈fits then 2*m i else 2*b i) →
        BCHKSSubstitutionVanish.triEval Q' z P=0 := by
  obtain ⟨u,v,paid,proper,capG,primary,rtests,etests⟩ := interpolate_with_exterior_rows6411 hw hs hH hJB x y hy k m reg ex br (fun r => m (reg r)) be
    fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i => (X:Fibre K)^er i) L db hd hLne
    (fun i => exterior_generic_power6411 (er i) (er5 i)) hL (exteriorTests6411 F rho depthE J (T+s*H)) surplus
  have gs := (source_bounds ((by decide : 0<1).trans hw) u).2.1
  have bound : (resultant F (source q T u) 1 s).natDegree≤ J+4*s :=
    B6407GradedShear.native_resultant_cap (R:=K[X][X]) (F:=FractionRing K[X][X])
      (shearRatio d) F (source q T u) s J slope gs cap.le capG
  exact cleared_from_exterior6411 hw hs x y reg ex regularSites depth k m b br be er cover mark
    fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v rho pn away (2*depthE) old wide (jetFactor u capG paid) proper bound primary rtests L exForm etests


#print axioms interpolate_cleared_exterior6411
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end UnitOfExteriorPricedCapture6411

-- Source unit ZeroMiddleHybridFibres6407.lean
section UnitOfZeroMiddleHybridFibres6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport B6407LabelFibre B6402RegularWitness
open P64LineOrder P64Found
open B6401Params (wY)
open B6407HybridP64 (linePow)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X


private theorem derivative_free_shape (F : ContactPoly (Polynomial K)) (slope : F.natDegree=1)
    (inv : contactDeriv F=0) :
    (F.coeff 1).derivative=0 ∧ (F.coeff 0).derivative=dXBi (F.coeff 1) := by
  have f2 : F.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have z : dXBi (0 : BiPoly (Polynomial K))=0 := by ext j a; simp [coeff_dXBi]
  constructor
  · have h := congrArg (fun g : ContactPoly (Polynomial K) => g.coeff 2) inv
    simpa [coeff_contactDeriv,f2,z] using h
  · have h := congrArg (fun g : ContactPoly (Polynomial K) => g.coeff 1) inv
    simp only [coeff_contactDeriv,one_ne_zero,ite_false,Nat.sub_self,coeff_zero] at h
    linear_combination h-CharTwo.add_self_eq_zero (dXBi (F.coeff 1))

private theorem quartic_shape {R : Type*} [CommRing R] [CharP R 2]
    (p : R[X]) (dg : p.natDegree≤4) (even : p.derivative=0) (middle : p.coeff 2=0) :
    p=C (p.coeff 0)+C (p.coeff 4)*X^4 := by
  have first : p.coeff 1=0 := by
    have h := congrArg (fun q : R[X] => q.coeff 0) even
    simpa [coeff_derivative] using h
  have third : p.coeff 3=0 := by
    have h := congrArg (fun q : R[X] => q.coeff 2) even
    simpa only [coeff_derivative,show 2+1=3 by decide,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add,mul_one,coeff_zero] using h
  rw [C_mul_X_pow_eq_monomial]
  apply Polynomial.ext
  intro n
  by_cases hi : n≤4
  · interval_cases n <;> simp [first,third,middle,coeff_monomial]
  · simp [coeff_eq_zero_of_natDegree_lt (dg.trans_lt (by omega : 4< n)),coeff_monomial,coeff_C,
      show n≠0 by omega,show n≠4 by omega,show 4≠n by omega]

private theorem shifted_quartic (x : K) (y : K[X]) (p : BiPoly (Polynomial K))
    (form : p=C (p.coeff 0)+C (p.coeff 4)*X^4) :
    ordinateHom x y p=
      C (((p.coeff 0).eval (C x))+((p.coeff 4).eval (C x))*y^4)+
      C ((p.coeff 4).eval (C x))*X^4 := by
  have t : (X+C y : K[X][X])^4=X^4+(C y)^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  calc
    ordinateHom x y p=ordinateHom x y (C (p.coeff 0)+C (p.coeff 4)*X^4) :=
      congrArg (ordinateHom x y) form
    _=_ := by
      unfold ordinateHom
      simp only [RingHom.comp_apply,coe_compRingHom,Polynomial.coe_mapRingHom,Polynomial.map_add,
        Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
        Polynomial.coe_evalRingHom,add_comp,mul_comp,C_comp,pow_comp,X_comp,t,map_mul,map_pow,map_add]
      ring

/-- With zero middle coefficient, the shifted slope fibre at either
positive order is a pure fourth power in the received coordinate. -/
theorem regular_fibre_of_zero_middle {w WF : ℕ} (hw : 0< w) (x : K) (y : K[X])
    (fc : KerDIdx w WF 1→ K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (ord : twOrdGE (localized x y fc) 1)
    (slope : F.natDegree=1) (inv : contactDeriv F=0) (deg : (F.coeff 1).natDegree≤4)
    (zeroMiddle : (F.coeff 1).coeff 2=0) :
    ordinateHom x y (F.coeff 1)=monomial 4 (quartic F x) := by
  have form := quartic_shape (F.coeff 1) deg (derivative_free_shape F slope inv).1 zeroMiddle
  have c0 : (ordinateHom x y (F.coeff 1)).coeff 0=0 := by
    have h := biOrdGE_sf0_sf1_of_twOrdGE (k:=1) hw x y fc ord
    rw [heq,ordinate_coeff]
    exact h.2 0 0 (by decide)
  have eq := shifted_quartic x y _ form
  have h (a b : K[X]) : (C a+C b*X^4 : K[X][X]).coeff 0=a := by
    rw [coeff_add,coeff_C_zero,coeff_C_mul_X_pow,ite_eq_right (by decide : (0:ℕ)≠4),add_zero]
  rw [eq,h] at c0
  rw [eq,c0,C_0,zero_add,C_mul_X_pow_eq_monomial]
  rfl

private theorem shifted_free_cubic (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
    (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (deg : (F.coeff 1).natDegree≤4) (mid : (F.coeff 1).coeff 2=0) :
    (ordinateHom x y (F.coeff 0)).coeff 3=0 := by
  have sd := derivative_free_shape F slope inv
  have form := quartic_shape (F.coeff 1) deg sd.1 mid
  have dx : dXBi (F.coeff 1)=C ((dXBi (F.coeff 1)).coeff 0)+C ((dXBi (F.coeff 1)).coeff 4)*X^4 := by
    rw [C_mul_X_pow_eq_monomial]
    apply Polynomial.ext
    intro j
    simp only [coeff_dXBi]
    have h := congrArg (fun p : BiPoly (Polynomial K) => p.coeff j) form
    rw [C_mul_X_pow_eq_monomial] at h
    by_cases a : j=0
    · subst j; simp
    by_cases b : j=4
    · subst j; simp
    · simp [a,b,show 4≠j from Ne.symm b] at h
      simp [h,coeff_C,a,b,show 4≠j from Ne.symm b]
  have ds : (ordinateHom x y (F.coeff 0)).derivative=ordinateHom x y ((F.coeff 0).derivative) := by
    change (taylor y (evalXAt (F.coeff 0) x)).derivative =
      taylor y (evalXAt ((F.coeff 0).derivative) x)
    unfold evalXAt
    rw [←taylor_derivative,derivative_map]
  rw [sd.2,shifted_quartic x y _ dx] at ds
  have h (a b : K[X]) : (C a+C b*X^4 : K[X][X]).coeff 2=0 := by
    rw [coeff_add,coeff_C,ite_eq_right (by decide : (2:ℕ)≠0),coeff_C_mul_X_pow,
      ite_eq_right (by decide : (2:ℕ)≠4),zero_add]
  have e := (congrArg (fun p : K[X][X] => p.coeff 2) ds).trans (h _ _)
  simpa [coeff_derivative,CharTwo.two_eq_zero] using e

/-- At an exceptional order-two node, the cubic coefficient of the free
fibre also vanishes, leaving a nonzero tail of degree at most one. -/
theorem exceptional_two_of_zero_middle {u₀ u₁ : I→ K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤ H) (mid : (f.F.coeff 1).coeff 2=0) (i : I)
    (two : f.k i=2) (exception : exceptional f i) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 1 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(X:Fibre K)^4*L := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  let g := ordinateHom x y (f.F.coeff 0)
  obtain ⟨A,ad,al,ae⟩ := tail_data f i exception
  have z : g.coeff 3=0 := shifted_free_cubic f.F x y f.slope f.invariant f.quartic.le mid
  have expr : g=X^3*A := by simpa only [two] using ae
  rw [expr,coeff_X_pow_mul',ite_eq_left le_rfl,show 3-3=0 by decide] at z
  obtain ⟨L,Lf⟩ := X_dvd_iff.mpr z
  have Ln : L≠0 := by
    intro h
    have a : A=0 := by rw [Lf,h,mul_zero]
    exact leading_ne f i exception (by rw [←al,a,leadingCoeff_zero])
  have hd : L.natDegree≤1 := by
    rw [Lf,natDegree_mul X_ne_zero Ln,natDegree_X,two] at ad
    omega
  have hz (j : ℕ) : (L.coeff j).natDegree≤ H := by
    have h := tail_seed_cap f i height exception A ae (j+1)
    rw [Lf,coeff_X_mul] at h
    exact h
  let Q : Fibre K := L.map C
  have hp : (localized x y f.fc).coeff 0=g.map C := by
    have ex : ordinateHom x y (f.F.coeff 1)=0 := by
      change taylor y (evalXAt (f.F.coeff 1) x)=0
      rw [show evalXAt (f.F.coeff 1) x=0 from exception,map_zero]
    change (localized x y f.fc).coeff 0=_
    rw [localized_slice,←f.eq,linear_slice _ _ f.F f.slope.le,ex,Polynomial.map_zero,zero_mul,add_zero]
  have eq : g=X^4*L := by
    rw [expr,Lf,←mul_assoc,←pow_succ]
  refine ⟨Q,(Polynomial.map_ne_zero_iff C_injective).mpr Ln,?_,?_⟩
  · have support (a j l : ℕ) (nz : c3 Q a j l≠0) : a=0 ∧ j≤1 ∧ l≤ H := by
      have a0 : a=0 := by
        by_contra n
        apply nz
        simp [Q,c3,coeff_map,coeff_C,n]
      have ne : (L.coeff j).coeff l≠0 := by
        simpa only [Q,c3,coeff_map,coeff_C_zero,a0] using nz
      exact ⟨a0,(le_natDegree_of_ne_zero (fun h => ne (by rw [h,coeff_zero]))).trans hd,
        (le_natDegree_of_ne_zero ne).trans (hz j)⟩
    exact ⟨fun a j l e => by simp [(support a j l e).1],
      fun a j l e => by simpa using (support a j l e).2.1,
      fun a j l e => by simpa using (support a j l e).2.2⟩
  · change (localized x y f.fc).coeff 0=_
    rw [hp,eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end UnitOfZeroMiddleHybridFibres6407

-- Source unit BetaMarkedProfile6407.lean
section UnitOfBetaMarkedProfile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407NativeLabelAssembly
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407MixedGradedShear (resultantOrder)
open B6401FactorBound (G_val)
open B6407GateOrdinary (fit_counts_sum forced_a3)
open scoped Classical BigOperators
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def finiteOnes {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (marks : Bool := true) : Finset I :=
  if marks then Finset.univ.filter (fun i => f.k i=1 ∧ exceptional f i) else ∅

theorem finiteOnes_spec {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q} {marks : Bool}
    {i : I} (hit : i∈finiteOnes f marks) : f.k i=1 ∧ exceptional f i := by
  unfold finiteOnes at hit
  split_ifs at hit
  · exact (Finset.mem_filter.mp hit).2
  · simp at hit

theorem all_three_fits {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    three f⊆Az := by
  intro i hi
  rw [←d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)

theorem charge_identity {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3) :
    G_val f.WF f.k Az=(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1)) := by
  have gp : G_val f.WF f.k Az=G_val d.D.W_F d.D.k d.D.Az := by rw [d.weight,d.orders,d.fitSet]
  rw [gp,gap_native]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,←Nat.cast_sum]
  have s := fit_counts_sum d cap id
  have a := d.D.a_sum_eq_card
  rw [d.fitSet] at a
  simp only [id_eq,zero_mul,zero_add,one_mul] at s
  rw [s,d.weight]
  push_cast
  have h3 := forced_a3 d cap
  omega

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
end UnitOfBetaMarkedProfile6407

-- Source unit LowTangentPayment6407.lean
section UnitOfLowTangentPayment6407
namespace ProximityPrize.SubmissionBinaryLower.B6407LowTangent
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407LabelFibre
open scoped Classical
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def regularOnes {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter (fun i => f.k i=1 ∧ ¬exceptional f i)

theorem regular_one_count {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regularOnes f).card=B6407GateOrdinary.count f.k 1-(B6407BetaMarked.finiteOnes f).card := by
  classical
  let allOnes := Finset.univ.filter (fun i : I => f.k i=1)
  have h := Finset.card_filter_add_card_filter_not (s:=allOnes) (exceptional f)
  have e₀ : allOnes.filter (exceptional f)=B6407BetaMarked.finiteOnes f := by
    simp only [allOnes,B6407BetaMarked.finiteOnes,Bool.true_eq,ite_true,Finset.filter_filter]
  have e₁ : allOnes.filter (fun i => ¬exceptional f i)=regularOnes f := by
    simp only [allOnes,regularOnes,Finset.filter_filter]
  rw [e₀,e₁] at h
  change (B6407BetaMarked.finiteOnes f).card+(regularOnes f).card=B6407GateOrdinary.count f.k 1 at h
  omega

end ProximityPrize.SubmissionBinaryLower.B6407LowTangent
end UnitOfLowTangentPayment6407

-- Source unit ZeroMiddleHybridProfile6407.lean
section UnitOfZeroMiddleHybridProfile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407NativeLabelAssembly
open B6407LabelFibre (exceptional)
open B6407MixedTotal (regular three)
open B6407MixedGradedShear (resultantOrder)
open B6401FactorBound (G_val)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

structure Plan where
  m : ℕ
  s : ℕ
  b : ℕ
  J : ℕ
  boost : ℕ
  seed : ℕ
  r : ℕ
  u : ℕ
  v : ℕ

def Plan.base (p : Plan) : ℕ := p.m-p.b

noncomputable def regularSites {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => (f.k i=1 ∨ f.k i=2) ∧ ¬exceptional f i

noncomputable def exceptionalSites {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => (f.k i=1 ∨ f.k i=2) ∧ exceptional f i

noncomputable def ex1 {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=1 ∧ exceptional f i

noncomputable def ex2 {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i=2 ∧ exceptional f i

noncomputable def missed {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i=1 then (if exceptional f i then p.u else p.r)
  else if f.k i=2 then (if exceptional f i then p.v else p.b) else 0

noncomputable def primary {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (i : I) : ℕ :=
  p.base+missed p f i+(if f.k i=3 then p.b+p.boost else 0)

noncomputable def primaryTest {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (i : I) : ℕ :=
  primary p f i-(if f.k i=1 then p.s else 0)

noncomputable def tailDegree {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i=1 then 4 else 1

noncomputable def tailPower {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i=1 then 1 else 4

noncomputable def spatialCap {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) : ℕ :=
  2*(p.base*1481948+(∑ i,missed p f i)+(p.b+p.boost)*(three f).card)-1

theorem missed_site {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (f : Model u₀ u₁ q) (i : I)
    (n : missed p f i≠0) : i∈regularSites f ∨ i∈exceptionalSites f := by
  have possible : f.k i=1 ∨ f.k i=2 := by
    by_contra h
    push_neg at h
    exact n (by simp [missed,h.1,h.2])
  by_cases a : exceptional f i
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,possible,a⟩)
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,possible,a⟩)

private theorem load {J : Type} [Fintype J] [DecidableEq J] (A B : Finset J)
    (subset : B⊆A) (fit : 1481948≤ A.card) (base boost : ℕ) (pos : 0< base) (miss : J→ℕ) :
    2*(base*1481948+(∑ i,miss i)+boost*B.card)-1 <
      ∑ i,if i∈A then 2*(base+miss i+(if i∈B then boost else 0)) else 2*miss i := by
  have h (i : J) :
      (if i∈A then 2*(base+miss i+(if i∈B then boost else 0)) else 2*miss i) =
      ((if i∈A then 2*base else 0)+2*miss i+(if i∈B then 2*boost else 0)) := by
    by_cases fit : i∈A
    · simp only [ite_eq_left fit]
      split_ifs <;> ring
    · have n : i∉B := fun x => fit (subset x)
      simp [fit,n]
  simp only [h,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,Finset.mul_sum,nsmul_eq_mul,Nat.cast_id]
  calc
    _ < 2*(base*1481948+(∑ i,miss i)+boost*B.card) := by
      apply Nat.sub_lt _ (by decide)
      positivity
    _ ≤ 2*(base*A.card+(∑ i,miss i)+boost*B.card) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ fit) _) _)
    _ = _ := by
      simp only [←Finset.mul_sum]
      ring

theorem native_load {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) {f : Model u₀ u₁ q} (pos : 0< p.base)
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (agreement : 1481948≤ Az.card) :
    spatialCap p f <∑ i,if i∈Az then 2*primary p f i else 2*missed p f i := by
  have agree (i : I) : i∈three f ↔ f.k i=3 := by simp [three]
  have root := load Az (three f) (B6407BetaMarked.all_three_fits d)
    agreement p.base (p.b+p.boost) pos (missed p f)
  unfold spatialCap primary
  simpa only [agree] using root

private theorem sum_ite_card {J : Type} [Fintype J] [DecidableEq J] (s : Finset J) (c : ℕ) :
    (∑ i : J, if i ∈ s then c else 0) = c * s.card := by
  classical
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]

theorem missed_sum_r0 {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (hr : p.r=0) (f : Model u₀ u₁ q)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,missed p f i)=p.b*(regular f).card+p.u*(ex1 f).card+p.v*(ex2 f).card := by
  have pt (i : I) : missed p f i=
      (if i∈regular f then p.b else 0)+(if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0) := by
    have hreg : i ∈ regular f ↔ f.k i = 2 ∧ ¬exceptional f i := by
      simp only [regular, Finset.mem_filter, Finset.mem_univ, true_and]
    have hex1 : i ∈ ex1 f ↔ f.k i = 1 ∧ exceptional f i := by
      simp only [ex1, Finset.mem_filter, Finset.mem_univ, true_and]
    have hex2 : i ∈ ex2 f ↔ f.k i = 2 ∧ exceptional f i := by
      simp only [ex2, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [hreg, hex1, hex2]
    have hk := cap i
    by_cases h1 : f.k i = 1
    · by_cases e : exceptional f i <;> simp [missed, hr, h1, e]
    · by_cases h2 : f.k i = 2
      · by_cases e : exceptional f i <;> simp [missed, hr, h1, h2, e]
      · simp [missed, hr, h1, h2]
  calc (∑ i, missed p f i)
      = ∑ i, ((if i ∈ regular f then p.b else 0) + (if i ∈ ex1 f then p.u else 0) + (if i ∈ ex2 f then p.v else 0)) :=
        Finset.sum_congr rfl fun i _ => pt i
    _ = (∑ i, if i ∈ regular f then p.b else 0) + (∑ i, if i ∈ ex1 f then p.u else 0) +
        (∑ i, if i ∈ ex2 f then p.v else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = p.b * (regular f).card + p.u * (ex1 f).card + p.v * (ex2 f).card := by
        rw [sum_ite_card, sum_ite_card, sum_ite_card]

theorem primary_r0_eq {u₀ u₁ : I→ K} {q : ℕ} (p : Plan) (hr : p.r=0) (hb : p.boost=0)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3) (i : I) :
    primary p f i=p.base+(if i∈regular f then p.b else 0)+(if i∈three f then p.b else 0)+
      ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)) := by
  have hreg : i ∈ regular f ↔ f.k i = 2 ∧ ¬exceptional f i := by
    simp only [regular, Finset.mem_filter, Finset.mem_univ, true_and]
  have hthr : i ∈ three f ↔ f.k i = 3 := by
    simp only [three, Finset.mem_filter, Finset.mem_univ, true_and]
  have hex1 : i ∈ ex1 f ↔ f.k i = 1 ∧ exceptional f i := by
    simp only [ex1, Finset.mem_filter, Finset.mem_univ, true_and]
  have hex2 : i ∈ ex2 f ↔ f.k i = 2 ∧ exceptional f i := by
    simp only [ex2, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [hreg, hthr, hex1, hex2]
  by_cases h1 : f.k i = 1
  · by_cases e : exceptional f i <;> simp [primary, missed, hr, hb, h1, e, Nat.add_assoc]
  · by_cases h2 : f.k i = 2
    · by_cases e : exceptional f i <;> simp [primary, missed, hr, hb, h1, h2, e, Nat.add_assoc]
    · by_cases h3 : f.k i = 3 <;> simp [primary, missed, hr, hb, h1, h2, h3, Nat.add_assoc]

private theorem order_at_zm (base s k r t e l : ℕ) (hk : k≤3)
    (eq : resultantOrder (base+r+t+e) k s≤ l+2*r) :
    (2*(base:ℤ))+2*t+(s:ℤ)*(2*(k:ℤ)-1)≤ l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem sum_ite_inter_card {J : Type} [DecidableEq J] (A B : Finset J) (hBA : B ⊆ A) (c : ℤ) :
    (∑ i ∈ A, if i ∈ B then c else 0) = c * (B.card : ℤ) := by
  classical
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBA,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem order_sum_zm {u₀ u₁ : I→ K} {q : ℕ} (p : Plan)
    (hboost : p.boost=0) (hr : p.r=0)
    {f : Model u₀ u₁ q} {z : K} {P : K[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3) (L : I→ℕ)
    (low : ∀ i,resultantOrder (primary p f i) (f.k i) p.s≤ L i+(if i∈regular f then 2*p.b else 0)) :
    (2*(p.base:ℤ))*Az.card+2*(p.b:ℤ)*(three f).card+(p.s:ℤ)*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤∑ i∈Az,(L i:ℤ) := by
  have site (i : I) :
      (2*(p.base:ℤ))+(if i∈three f then (2*(p.b:ℤ)) else 0)+(p.s:ℤ)*(2*(f.k i:ℤ)-1)≤ L i := by
    have li := low i
    rw [primary_r0_eq p hr hboost f cap i] at li
    have h := order_at_zm p.base p.s (f.k i) (if i∈regular f then p.b else 0)
      (if i∈three f then p.b else 0)
      ((if i∈ex1 f then p.u else 0)+(if i∈ex2 f then p.v else 0)) (L i) (cap i)
      (by simpa only [mul_ite,mul_zero] using li)
    push_cast at h
    simpa only [mul_ite,mul_zero] using h
  have h := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    sum_ite_inter_card Az (three f) (B6407BetaMarked.all_three_fits d) (2*(p.b:ℤ)),
    ← Finset.mul_sum] at h
  linarith only [h]

private theorem cleaned_weight_zm_aux (W base s b reg n3 WF Wcap : ℕ)
    (hpos : 1≤2*(base*1481948)) (hwf : WF≤5540540) (hn3 : n3≤15940)
    (raw : W+2*b*reg≤2*(base*1481948+b*reg+b*n3)-1+s*(WF-1048574))
    (hcap : 2*(base*1481948+b*15940)-1+s*(5540540-1048574)≤ Wcap) : W≤ Wcap := by
  have h1 : b*n3≤ b*15940 := Nat.mul_le_mul_left b hn3
  have h2 : s*(WF-1048574)≤ s*(5540540-1048574) := Nat.mul_le_mul_left s (Nat.sub_le_sub_right hwf _)
  have hpos' : 1 ≤ 2*(base*1481948+b*n3) := hpos.trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
  have h3 : 2*(base*1481948+b*reg+b*n3)-1 = 2*(base*1481948+b*n3)-1 + 2*b*reg := by
    have eq : 2*(base*1481948+b*reg+b*n3) = 2*(base*1481948+b*n3) + 2*b*reg := by ring
    rw [eq, Nat.sub_add_comm hpos']
  have h4 : W + 2*b*reg ≤ (2*(base*1481948+b*n3)-1 + s*(WF-1048574)) + 2*b*reg := by
    rw [h3] at raw
    calc W + 2*b*reg ≤ 2*(base*1481948+b*n3)-1 + 2*b*reg + s*(WF-1048574) := raw
      _ = (2*(base*1481948+b*n3)-1 + s*(WF-1048574)) + 2*b*reg := by ring
  have h5 : W ≤ 2*(base*1481948+b*n3)-1 + s*(WF-1048574) := Nat.le_of_add_le_add_right h4
  have h6 : 2*(base*1481948+b*n3)-1 ≤ 2*(base*1481948+b*15940)-1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left h1 _)) 1
  exact h5.trans ((Nat.add_le_add h6 h2).trans hcap)

private theorem base_pos_mul (b : ℕ) (hb : 1 ≤ b) : 1 ≤ 2 * (b * 1481948) := by omega
private theorem six_le_bound (a b c : ℕ) (h : a + 2 * b + 6 * c ≤ 81319) : c ≤ 15940 := by omega

theorem cleaned_weight_zm {u₀ u₁ : I→ K} {q : ℕ} (p : Plan)
    (hboost : p.boost=0) (hr : p.r=0) (hu : p.u=0) (hv : p.v=0) (hbase : 1≤ p.base)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3) {W WF Wcap : ℕ}
    (wf : WF≤5540540) (alphabet : (ex1 f).card+2*(ex2 f).card+6*(three f).card≤81319)
    (raw : W+2*p.b*(regular f).card≤ spatialCap p f+p.s*(WF-1048574))
    (hcap : 2*(p.base*1481948+p.b*15940)-1+p.s*(5540540-1048574)≤ Wcap) :
    W≤ Wcap := by
  have ms := missed_sum_r0 p hr f cap
  unfold spatialCap at raw
  rw [ms,hboost,hu,hv,add_zero,zero_mul,zero_mul,add_zero,add_zero] at raw
  exact cleaned_weight_zm_aux W p.base p.s p.b (regular f).card (three f).card WF Wcap
    (base_pos_mul p.base hbase) wf (six_le_bound _ _ _ alphabet) raw hcap

private theorem cleaned_deficit_zm_aux (W base s b reg n3 WF fits Gmax : ℕ) (lineSum G charge : ℤ)
    (hpos : 1≤2*(base*1481948)) (hwf : 1048574≤ WF)
    (raw : W+2*b*reg≤2*(base*1481948+b*reg+b*n3)-1+s*(WF-1048574))
    (gap : G≤(Gmax:ℤ)) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*(base:ℤ))*fits+2*(b:ℤ)*n3+(s:ℤ)*charge≤ lineSum) :
    (W:ℤ)-lineSum+2*(base:ℤ)*(fits-1481948)≤(s*Gmax:ℕ) := by
  have sp : 1≤2*(base*1481948+b*reg+b*n3) :=
    hpos.trans (Nat.mul_le_mul_left 2 ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have rawZ : (W:ℤ)+2*(b:ℤ)*reg≤2*((base:ℤ)*1481948+(b:ℤ)*reg+(b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := by
    zify [sp,hwf] at raw
    exact raw
  have sG : (s:ℤ)*G≤(s:ℤ)*(Gmax:ℤ) := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg s)
  have sRoot : (s:ℤ)*G=(s:ℤ)*((WF:ℤ)-1048574)-(s:ℤ)*charge := by rw [rootGap]; ring
  have hraw' : (W:ℤ)+2*(b:ℤ)*reg≤2*((base:ℤ)*1481948)+2*((b:ℤ)*reg)+2*((b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := by
    calc (W:ℤ)+2*(b:ℤ)*reg ≤ 2*((base:ℤ)*1481948+(b:ℤ)*reg+(b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := rawZ
    _ = 2*((base:ℤ)*1481948)+2*((b:ℤ)*reg)+2*((b:ℤ)*n3)-1+(s:ℤ)*((WF:ℤ)-1048574) := by ring
  have hgoal : (W:ℤ)-lineSum+2*(base:ℤ)*(fits-1481948) = (W:ℤ)-lineSum+2*((base:ℤ)*fits)-2*((base:ℤ)*1481948) := by ring
  have hord' : 2*((base:ℤ)*fits)+2*((b:ℤ)*n3)+(s:ℤ)*charge≤ lineSum := by
    calc 2*((base:ℤ)*fits)+2*((b:ℤ)*n3)+(s:ℤ)*charge = (2*(base:ℤ))*fits+2*(b:ℤ)*n3+(s:ℤ)*charge := by ring
    _ ≤ lineSum := order
  have hreg : 2*((b:ℤ)*reg) = 2*(b:ℤ)*reg := by ring
  rw [hgoal]
  push_cast
  linarith only [hraw',sG,sRoot,hord',hreg]

theorem cleaned_deficit_zm {u₀ u₁ : I→ K} {q : ℕ} (p : Plan)
    (hboost : p.boost=0) (hr : p.r=0) (hu : p.u=0) (hv : p.v=0) (hbase : 1≤ p.base)
    (f : Model u₀ u₁ q) (cap : ∀ i,f.k i≤3)
    (W WF fits Gmax : ℕ) (G lineSum charge : ℤ)
    (raw : W+2*p.b*(regular f).card≤ spatialCap p f+p.s*(WF-1048574))
    (wf : 1048574≤ WF)
    (gap : G≤(Gmax:ℤ)) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*(p.base:ℤ))*fits+2*(p.b:ℤ)*(three f).card+(p.s:ℤ)*charge≤ lineSum) :
    (W:ℤ)-lineSum+2*(p.base:ℤ)*(fits-1481948)≤(p.s*Gmax:ℕ) := by
  have ms := missed_sum_r0 p hr f cap
  unfold spatialCap at raw
  rw [ms,hboost,hu,hv,add_zero,zero_mul,zero_mul,add_zero,add_zero] at raw
  exact cleaned_deficit_zm_aux W p.base p.s p.b (regular f).card (three f).card WF fits Gmax
    lineSum G charge (base_pos_mul p.base hbase) wf raw gap rootGap order

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
end UnitOfZeroMiddleHybridProfile6407
