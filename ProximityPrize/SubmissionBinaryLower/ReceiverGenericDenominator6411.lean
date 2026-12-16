import Mathlib
import Mathlib.FieldTheory.IsAlgClosed.Basic
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- All but at most one retained seed per distinct pole use exactly the whole reduced pencil denominator. -/
theorem seed_pencil_generic_denominator6411 {L : Type*} [Field L] [IsAlgClosed L]
    {κ : Type*} [DecidableEq κ] (S : Finset κ) (t : κ → L) (inj : Function.Injective t)
    (D U V : L[X]) (dn : D≠0) (primitive : ∀ x:L,D.eval x=0 → U.eval x≠0 ∨ V.eval x≠0)
    (a c : κ → L[X]) (identity : ∀ z∈S,(U+C (t z)*V)*a z=D*c z) :
    ∃ E : Finset κ, E⊆S ∧ E.card≤D.natDegree ∧
      ∀ z∈S, z∉E → IsCoprime D (U+C (t z)*V) ∧ D∣a z := by
  classical
  let roots := D.roots.toFinset
  let bad := roots.image (fun x => -U.eval x/V.eval x)
  let E := S.filter fun z => t z ∈ bad
  have ecard : E.card≤bad.card := Finset.card_le_card_of_injOn t
    (fun _ hz => (Finset.mem_filter.mp hz).2) (Set.injOn_of_injective inj)
  refine ⟨E,Finset.filter_subset _ _,ecard.trans ((Finset.card_image_le).trans
     ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))),?_⟩
  intro z hz good
  have cop : IsCoprime D (U+C (t z)*V) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L _ _).mpr
    intro x
    simp only [aeval_def,Algebra.algebraMap_self,eval₂_id]
    by_cases root : D.eval x=0
    · right
      intro zero
      have van : U.eval x + t z*V.eval x=0 := by simpa using zero
      have vn : V.eval x≠0 := by
        intro v
        rw [v,mul_zero,add_zero] at van
        exact (primitive x root).elim (fun u => u van) (fun n => n v)
      have bt : t z= -U.eval x/V.eval x := (eq_div_iff vn).mpr (by linear_combination van)
      apply good
      apply Finset.mem_filter.mpr ⟨hz,?_⟩
      apply Finset.mem_image.mpr
      exact ⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots dn).mpr root),bt.symm⟩
    · exact Or.inl root
  refine ⟨cop,cop.dvd_of_dvd_mul_left ?_⟩
  exact ⟨c z,identity z hz⟩

private theorem remove_common_factors {L : Type*} [Field L] [IsAlgClosed L]
    (D U V : L[X]) (dn : D≠0) : ∃ g d u v : L[X],g≠0 ∧ d≠0 ∧ D=g*d ∧ U=g*u ∧ V=g*v ∧
      ∀ x:L,d.eval x=0 → u.eval x≠0 ∨ v.eval x≠0 := by
  classical
  obtain ⟨u',v',hu,hv,huv⟩ := extract_gcd U V
  let h := gcd U V
  obtain ⟨d',h',hd,hh,hdh⟩ := extract_gcd D h
  let g := gcd D h
  have gn : g≠0 := fun eq => dn (by simpa [g,eq] using hd)
  have d'n : d'≠0 := fun eq => dn (by simpa [eq] using hd)
  refine ⟨g,d',h'*u',h'*v',gn,d'n,hd,?_,?_,?_⟩
  · change U=g*(h'*u'); rw [←mul_assoc,←hh]; exact hu
  · change V=g*(h'*v'); rw [←mul_assoc,←hh]; exact hv
  intro x dx
  have elim1 := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L d' h').mp
    ((gcd_isUnit_iff_isRelPrime.mp hdh).isCoprime) x
  have elim2 := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L u' v').mp
    ((gcd_isUnit_iff_isRelPrime.mp huv).isCoprime) x
  simp only [aeval_def,Algebra.algebraMap_self,eval₂_id] at elim1 elim2
  let n := elim1.resolve_left (not_not_intro dx)
  rw [eval_mul,eval_mul]
  exact elim2.imp (mul_ne_zero n) (mul_ne_zero n)

/-- A large family carrying a rational pencil of bounded degree admits a seed-independent reduced denominator of the original one-label degree. -/
theorem seed_pencil_primitive_cap6411 {L : Type*} [Field L] [IsAlgClosed L]
    {κ : Type*} [DecidableEq κ] (S : Finset κ) (t : κ → L) (inj : Function.Injective t)
    (D U V : L[X]) (dn : D≠0) (max : ℕ) (many : D.natDegree<S.card)
    (a c : κ → L[X]) (an : ∀ z∈S,a z≠0) (bound : ∀ z∈S,(a z).natDegree≤ max)
    (identity : ∀ z∈S,(U+C (t z)*V)*a z=D*c z) :
    ∃ (d u v : L[X]) (E:Finset κ),d≠0 ∧ d.natDegree≤ max ∧ E⊆S ∧ E.card≤d.natDegree ∧
      (∀ z∈S,(u+C (t z)*v)*a z=d*c z) ∧ (∀ z∈S, z∉E → IsCoprime d (u+C (t z)*v) ∧ d∣a z) := by
  classical
  obtain ⟨g,d,u,v,gn,dn',dd,uu,vv,prim⟩ := remove_common_factors D U V dn
  have rep (z:κ) (hz:z∈S) : (u+C (t z)*v)*a z=d*c z := by
    have h := identity z hz
    rw [dd,uu,vv] at h
    apply mul_left_cancel₀ gn
    linear_combination h
  obtain ⟨E,sub,card,good⟩ := seed_pencil_generic_denominator6411 S t inj d u v dn' prim a c rep
  have le : d.natDegree≤D.natDegree := natDegree_le_of_dvd ⟨g,dd.trans (mul_comm _ _)⟩ dn
  have alive : ∃ z∈S,z∉E := by
    by_contra! dead
    have all : S⊆E := fun _ hz => dead _ hz
    have hcard := Finset.card_le_card all
    omega
  obtain ⟨z,hz,keep⟩ := alive
  exact ⟨d,u,v,E,dn',(natDegree_le_of_dvd (good z hz keep).2 (an z hz)).trans
    (bound z hz),sub,card,rep,good⟩

#print axioms seed_pencil_primitive_cap6411
#print axioms seed_pencil_generic_denominator6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
