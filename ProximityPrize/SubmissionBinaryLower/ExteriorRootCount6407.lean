import ProximityPrize.SubmissionBinaryLower.ExteriorSimpleRoots6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearDivisibility6407
import Mathlib.FieldTheory.Separable
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

open Polynomial B6407ScaledShearPullback B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

theorem flat_roots_card (g : K[X]) (gn : g≠0) (flat : g.derivative=0) :
    g.roots.toFinset.card≤g.natDegree/2 := by
  have prod : (∏ x∈g.roots.toFinset,(X-C x)^2)∣g := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ z _ ne
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow
    · intro x hx
      have root := (mem_roots gn).mp (Multiset.mem_toFinset.mp hx)
      exact square_dvd_of_root_derivative_zero g x root flat
  have deg := natDegree_le_of_dvd prod gn
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at deg
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at deg
  omega

theorem denominator_factor (a : K[X]) (an : a≠0) :
    ∃ g : K[X],g≠0 ∧ g.derivative=0 ∧ g*denominator a=a := by
  let d := denominator a
  let g := EuclideanDomain.gcd a a.derivative
  have ga : g∣a := EuclideanDomain.gcd_dvd_left _ _
  have gn : g≠0 := fun z => an (by simpa [z] using ga)
  have fact : g*d=a := EuclideanDomain.mul_div_cancel' gn ga
  obtain ⟨dn,rel⟩ := denominator_nonzero_and_relation a an
  have df : d*a.derivative=d.derivative*a := rel
  have dg := congrArg derivative fact
  rw [derivative_mul] at dg
  have flat : g.derivative=0 := by
    have zero : g.derivative*d*d=0 := by
      have e : d.derivative*(g*d)=d.derivative*a := congrArg (d.derivative * ·) fact
      linear_combination d*dg+df-e
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right dn)).resolve_right dn)
  exact ⟨g,gn,flat,fact⟩

theorem simple_roots_of_factorization (a D g d : K[X]) (an : a≠0) (Dn : D≠0)
    (gn : g≠0) (dn : d≠0) (flat : g.derivative=0) (fact : g*d=a) (cop : IsCoprime d d.derivative)
    (T H : ℕ) (aDeg : a.natDegree≤T) (DDeg : D.natDegree≤H)
    (split : d.Splits) :
    ∃ S : Finset K,d.natDegree-(T-d.natDegree)/2-H≤S.card ∧
      ∀ x∈S,a.eval x=0 ∧ a.derivative.eval x≠0 ∧ D.eval x≠0 := by
  have gt : g.natDegree≤T-d.natDegree := by
    have e := congrArg natDegree fact
    rw [natDegree_mul gn (show d≠0 from dn)] at e
    omega
  have dsep : d.Separable := cop
  have dcard : d.roots.toFinset.card=d.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots dsep)]
    exact split.natDegree_eq_card_roots.symm
  let bad := g.roots.toFinset∪D.roots.toFinset
  let S := d.roots.toFinset \ bad
  have badg := (flat_roots_card _ gn flat).trans (Nat.div_le_div_right gt)
  have badD := (Multiset.toFinset_card_le D.roots).trans ((card_roots' _).trans DDeg)
  have boundBad : bad.card≤(T-d.natDegree)/2+H :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add badg badD)
  have covering : d.roots.toFinset⊆S∪bad := by
    intro x hx
    by_cases hb : x∈bad
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hb⟩)
  have count := (Finset.card_le_card covering).trans (Finset.card_union_le _ _)
  rw [dcard] at count
  refine ⟨S,?_,?_⟩
  · change d.natDegree-(T-d.natDegree)/2-H≤S.card
    omega
  intro x hx
  obtain ⟨dr,notBad⟩ := Finset.mem_sdiff.mp hx
  have dx : d.eval x=0 := (mem_roots dn).mp (Multiset.mem_toFinset.mp dr)
  have gx : g.eval x≠0 := fun h => notBad (Finset.mem_union_left _
    (Multiset.mem_toFinset.mpr ((mem_roots gn).mpr h)))
  have Dnz : D.eval x≠0 := fun h => notBad (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((mem_roots Dn).mpr h)))
  have dp : d.derivative.eval x≠0 := by
    intro z
    obtain ⟨P,Q,e⟩ := cop
    have ev := congrArg (fun u : K[X] => u.eval x) e
    change (P*d+Q*d.derivative).eval x=(1:K[X]).eval x at ev
    simpa [dx,z] using ev
  refine ⟨?_,?_,Dnz⟩
  · rw [←fact,eval_mul,dx,mul_zero]
  · rw [←fact,derivative_mul,flat,zero_mul,zero_add,eval_mul]
    exact mul_ne_zero gx dp


end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse
