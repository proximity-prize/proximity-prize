import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407TerminalResultant
open B6407ExteriorNative B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
local notation "I" => BinaryIRSProfile.Index

/-- The quotient auxiliary polynomial uses the original locator as denominator, with numerator vanishing at all high sites. -/
theorem native_auxiliary_denominator_of_ratio {D : KerD45Data} (q d e : K[X]) (m : ℕ)
    (d_ne : d≠0) (e_ne : e≠0) (coprime : IsCoprime d e)
    (odd_ne : rationalOdd (nativeBetaCoefficient D)≠0)
    (qform : planeMap q=(rationalOdd (nativeBetaCoefficient D)/(planeMap e)^m)*(planeMap d)^m) :
    let f₁ := rationalOdd (nativeBetaCoefficient D)/(planeMap e)^m
    ∃ P : K[X], P≠0 ∧ f₁=planeMap P/planeMap Ndom ∧
      (∀ i : I, 2≤ D.k i → P.eval (BinaryIRSProfile.domain i)=0) ∧
      -((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree f₁ := by
  dsimp only
  let f₁ := rationalOdd (nativeBetaCoefficient D)/(planeMap e)^m
  let L := D.gj 2*D.gj 1
  have Mdeg := locator_degree
  have Mn : Ndom≠0 := fun z => by rw [z,natDegree_zero] at Mdeg; omega
  have nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
    fun z => pn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have Mne := nz _ Mn
  have ene := nz _ e_ne
  obtain ⟨O,On,Oder,Oform⟩ := quotient_derivative_square_root_polynomial L Ndom Mn
    (rationalOdd (nativeBetaCoefficient D)) odd_ne rfl
  have qFact := qform
  change planeMap q=f₁*(planeMap d)^m at qFact
  have f₁form : f₁=planeMap O/(planeMap Ndom*(planeMap e)^m) := by
    unfold f₁
    rw [Oform,div_div]
  have clear : O*d^m=q*Ndom*e^m := by
    apply IsFractionRing.injective K[X] E
    simp only [map_mul,map_pow]
    rw [f₁form] at qFact
    field_simp at qFact
    linear_combination -qFact
  have divides : e^m∣O*d^m := by
    rw [clear]
    exact dvd_mul_left _ _
  have cop : IsCoprime (e^m) (d^m) := coprime.symm.pow_left.pow_right
  obtain ⟨P,fac⟩ := cop.dvd_of_dvd_mul_right divides
  have Pn : P≠0 := fun z => On (by rw [fac,z,mul_zero])
  have Pf : f₁=planeMap P/planeMap Ndom := by
    rw [f₁form,fac,map_mul,map_pow]
    field_simp
  have Pq : P*d^m=q*Ndom := by
    apply IsFractionRing.injective K[X] E
    simp only [map_mul,map_pow]
    rw [Pf] at qFact
    field_simp at qFact
    linear_combination -qFact
  have highAt (i : I) (hi : 2≤ D.k i) : P.eval (BinaryIRSProfile.domain i)=0 := by
    let x := BinaryIRSProfile.domain i
    have lx : L.eval x=0 := by unfold L; rw [eval_mul,native_middle_root_of_high_site i hi,mul_zero]
    have mx : Ndom.eval x=0 := locator_root i
    have ox := congrArg (eval x) Oder
    rw [derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,lx,mx,zero_mul,mul_zero,add_zero] at ox
    have h : O.eval x=0 := sq_eq_zero_iff.mp ox.symm
    by_cases en : e.eval x=0
    · have dn : d.eval x≠0 := by
        rintro dz
        obtain ⟨U,V,bez⟩ := coprime
        have q := congrArg (eval x) bez
        rw [eval_add,eval_mul,eval_mul,eval_one,en,dz,mul_zero,mul_zero,add_zero] at q
        exact zero_ne_one q
      have e := congrArg (eval x) Pq
      rw [eval_mul,eval_mul,eval_pow,mx,mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero m dn)
    · have e := congrArg (eval x) fac
      rw [eval_mul,eval_pow,h] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero m en)
  let high := nativeHighSites D
  have roots (i : I) (hi : i∈high) : (X-C (BinaryIRSProfile.domain i))^1∣P := by
    rw [pow_one]
    exact dvd_iff_isRoot.mpr (highAt i (Finset.mem_filter.mp hi).2)
  have count := sum_ord_le_natDegree_of_dvd high BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
    P Pn (fun _ => 1) roots
  have degCount : D.n2+D.n3≤ P.natDegree := by
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,high,nativeHighSites_card] using count
  refine ⟨P,Pn,Pf,highAt,?_⟩
  change -((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree f₁
  rw [Pf,spatialDegree_div (nz _ Pn) Mne,spatialDegree_algebraMap,spatialDegree_algebraMap,Mdeg]
  have eq := D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at eq
  omega



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
