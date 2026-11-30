import ProximityPrize.SubmissionBinaryLower.HighThreeProfile6407
import ProximityPrize.SubmissionBinaryLower.ProfileTowerMinors6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407HighThreeProfile
open B6407ProfileTowerMinors B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407ScaledShearPullback
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def nativeHighSites (D : KerD45Data) : Finset I :=
  Finset.univ.filter fun i => 2≤D.k i

theorem nativeHighSites_card (D : KerD45Data) : (nativeHighSites D).card=D.n2+D.n3 := by
  let highTwo := (Finset.univ : Finset I).filter fun i => D.k i=2
  let highThree := (Finset.univ : Finset I).filter fun i => 3≤D.k i
  have highEq : nativeHighSites D = highTwo ∪ highThree := by
    ext i
    simp only [nativeHighSites,highTwo,highThree,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    omega
  have dis : Disjoint highTwo highThree := Finset.disjoint_left.mpr (fun i h₂ h₃ => by
    have p := (Finset.mem_filter.mp h₂).2
    have q := (Finset.mem_filter.mp h₃).2
    omega)
  rw [highEq,Finset.card_union_of_disjoint dis]
  have t : highTwo.card = D.n2 := by
    unfold n2
    apply congrArg Finset.card
    ext i
    simp only [highTwo,Finset.mem_filter]
  have h : highThree.card = D.n3 := by
    unfold n3
    apply congrArg Finset.card
    ext i
    simp only [highThree,Finset.mem_filter]
  rw [t,h]

theorem native_middle_root_of_high_site {D : KerD45Data} (i : I) (hi : 2≤D.k i) :
    (D.gj 1).eval (BinaryIRSProfile.domain i)=0 := by
  apply dvd_iff_isRoot.mp
  rw [← pow_one (X-C (BinaryIRSProfile.domain i))]
  exact (pow_dvd_pow _ (by omega : 1≤2*D.k i-3)).trans (native_middle_contact (D := D) i)

/-- If the leading-middle product were a square, its square root would
contain one root for every native high site. -/
theorem native_middle_wronskian_nonzero {D : KerD45Data} (bn : D.gj 1 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 433774) :
    (D.gj 2*D.gj 1).derivative ≠ 0 := by
  intro deriv
  let a := D.gj 2
  let b := D.gj 1
  obtain ⟨g, sq⟩ := (derivative_eq_zero_iff_sq (a*b)).mp deriv
  have gn : g ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2≠0)] at sq
    exact (mul_ne_zero D.g2_ne_zero bn) sq
  let high := nativeHighSites D
  have roots (i : I) (hi : i∈high) : (X-C (BinaryIRSProfile.domain i))^1 ∣ g := by
    let x := BinaryIRSProfile.domain i
    have oi : 2 ≤ D.k i := (Finset.mem_filter.mp hi).2
    have bv := native_middle_root_of_high_site i oi
    have v := congrArg (eval x) sq
    rw [eval_mul, eval_pow, bv, mul_zero] at v
    rw [pow_one]
    exact dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp v.symm)
  have rootCount := sum_ord_le_natDegree_of_dvd high BinaryIRSProfile.domain
    BinaryIRSProfile.domain.injective g gn (fun _ => 1) roots
  have rootCount' : D.n2+D.n3 ≤ g.natDegree := by
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,high,nativeHighSites_card] using rootCount
  have d := congrArg natDegree sq
  rw [natDegree_mul D.g2_ne_zero bn,natDegree_pow] at d
  have la := D.natDegree_gj_le 2
  have lb := D.natDegree_gj_le 1
  have lo := D.hWF_lo
  have num := D.n_sum_eq_N
  norm_num [wY,N] at gate la lb lo num
  omega

theorem native_M21_nonzero_of_middle {D : KerD45Data} (S : KerD45Syzygy D)
    (bn : D.gj 1 ≠ 0) (gate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 433774) : S.M21 ≠ 0 := by
  intro m
  have p := (native_Wronskians S).1
  rw [m,zero_comp,mul_zero] at p
  exact native_middle_wronskian_nonzero bn gate p

theorem native_P0_zero_of_middle_zero {D : KerD45Data} (S : KerD45Syzygy D) (bz : D.gj 1 = 0) :
    S.P0 = 0 := by
  let δ := S.p.comp (X^2)
  have dn : δ ≠ 0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  obtain ⟨ab,_,bc⟩ := native_Wronskians S
  change (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) at ab
  change (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2) at bc
  rw [bz,mul_zero,derivative_zero] at ab
  rw [bz,zero_mul,derivative_zero] at bc
  have m21 := (comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp ab.symm).resolve_left dn)
  have m10 := (comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp bc.symm).resolve_left dn)
  apply (comp_X_sq_eq_zero_iff _).mp
  simp only [native_P0_comp S,m21,m10,zero_comp,mul_zero,add_zero]

theorem native_nonzero_P0_requires_M21 {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 433774) : S.M21 ≠ 0 :=
  native_M21_nonzero_of_middle S (fun z => p0 (native_P0_zero_of_middle_zero S z)) gate

theorem native_wronskian_square_roots {D : KerD45Data} (bn : D.gj 1 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 433774) :
    ∃ p q r : K[X], q ≠ 0 ∧ p^2=(D.gj 2*D.gj 0).derivative ∧
      q^2=(D.gj 2*D.gj 1).derivative ∧ r^2=(D.gj 1*D.gj 0).derivative := by
  have square (A : K[X]) : ∃ Q : K[X], A.derivative=Q^2 :=
    (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero A)
  obtain ⟨p,hp⟩ := square (D.gj 2*D.gj 0)
  obtain ⟨q,hq⟩ := square (D.gj 2*D.gj 1)
  obtain ⟨r,hr⟩ := square (D.gj 1*D.gj 0)
  have qn : q ≠ 0 := fun z => native_middle_wronskian_nonzero bn gate (by rw [hq,z,zero_pow (by decide)])
  exact ⟨p,q,r,qn,hp.symm,hq.symm,hr.symm⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
