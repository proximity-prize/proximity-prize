import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalNativeResultant6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407

-- Source unit ProfileTowerMinors6407.lean
section UnitOfProfileTowerMinors6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ProfileTowerMinors

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open B6407Table4Common.KerD45Syzygy
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

private theorem gj_product_derivative (D : KerD45Data) (i j : Fin 3) :
    (D.gj i*D.gj j).derivative=(D.Cj i*D.Bj j+D.Cj j*D.Bj i).comp (X^2) := by
  rw [derivative_mul,gj_derivative,gj_derivative]
  unfold KerD45Data.gj
  rw [add_comp,mul_comp,mul_comp]
  linear_combination CharTwo.add_self_eq_zero (X*(D.Bj i).comp (X^2)*(D.Bj j).comp (X^2))

theorem native_Wronskians {D : KerD45Data} (S : KerD45Syzygy D) :
    let δ := S.p.comp (X^2)
    (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) ∧
    (D.gj 2*D.gj 0).derivative=δ*S.M20.comp (X^2) ∧
    (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [gj_product_derivative,←mul_comp,S.p_mul_M21]
  · rw [gj_product_derivative,←mul_comp,S.p_mul_M20]
  · rw [gj_product_derivative,←mul_comp,S.p_mul_M10]

theorem natDegree_square_Wronskian {D : KerD45Data} (S : KerD45Syzygy D)
    (q : K[X]) (qn : q≠0) (square : q^2=(D.gj 2*D.gj 1).derivative) :
    2*q.natDegree=(S.p.comp (X^2)).natDegree+2*S.M21.natDegree := by
  have e := square.trans (native_Wronskians S).1
  have ne : (S.p.comp (X^2))*S.M21.comp (X^2)≠0 := e ▸ pow_ne_zero 2 qn
  have n := congrArg natDegree e
  rw [natDegree_pow,natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),
    natDegree_comp_X_sq S.M21] at n
  exact n

section Abstract
variable {F : Type*} [Field F] [CharP F 2]

theorem k_square (d p q r M k m₂₁ m₂₀ m₁₀ Q : F)
    (hp : p^2=d*m₂₀) (hq : q^2=d*m₂₁) (hr : r^2=d*m₁₀)
    (qf : Q=m₂₀^2+m₂₁*m₁₀) (hk : M^2*k=p^2+q*r) :
    M^4*k^2=d^2*Q := by
  calc
    _ = (M^2*k)^2 := by ring
    _ = _ := by rw [hk,add_pow_char _ _ 2,mul_pow,hp,hq,hr,qf]; ring

theorem cleared_shifted_minor (d n q r v m₂₁ m₁₀ P : F)
    (dn : d≠0) (vp : v=n/d) (hq : q^2=d*m₂₁) (hr : r^2=d*m₁₀)
    (pf : P=d^4*m₁₀+n^4*m₂₁) :
    d^4*(r+q*v^2)^2=d*P := by
  rw [add_pow_char _ _ 2,mul_pow,hr,hq,vp,pf]
  field_simp

theorem shifted_minor_quotient (d n q r v m₂₁ m₁₀ P M e : F)
    (dn : d≠0) (Mn : M≠0) (vp : v=n/d)
    (hq : q^2=d*m₂₁) (hr : r^2=d*m₁₀)
    (pf : P=d^4*m₁₀+n^4*m₂₁) (ef : e=(r+q*v^2)/M^2) :
    d^3*M^4*e^2=P := by
  have h := cleared_shifted_minor d n q r v m₂₁ m₁₀ P dn vp hq hr pf
  apply mul_left_cancel₀ dn
  calc
    _=d^4*(r+q*v^2)^2 := by rw [ef]; field_simp
    _=_ := h

end Abstract

theorem native_Q2_comp {D : KerD45Data} (S : KerD45Syzygy D) :
    S.Q2.comp (X^2)=
      (S.M20.comp (X^2))^2+S.M21.comp (X^2)*S.M10.comp (X^2) := by
  unfold KerD45Syzygy.Q2
  rw [add_comp,pow_comp,mul_comp]

theorem native_P0_comp {D : KerD45Data} (S : KerD45Syzygy D) :
    S.P0.comp (X^2)=
      (S.p.comp (X^2))^4*S.M10.comp (X^2)+S.R^4*S.M21.comp (X^2) := by
  unfold KerD45Syzygy.P0
  rw [add_comp,mul_comp,mul_comp,pow_comp,pow_comp,S.q_comp_X_sq]
  ring

private theorem native_delta_ne_zero {D : KerD45Data} (S : KerD45Syzygy D) :
    planeMap (S.p.comp (X^2))≠0 := by
  intro z
  have zp : S.p.comp (X^2)=0 :=
    IsFractionRing.injective K[X] E (z.trans (map_zero planeMap).symm)
  exact S.hp ((comp_X_sq_eq_zero_iff _).mp zp)

theorem mapped_native_k_square {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r M k : E) (hp : p^2=planeMap (D.gj 2*D.gj 0).derivative)
    (hq : q^2=planeMap (D.gj 2*D.gj 1).derivative)
    (hr : r^2=planeMap (D.gj 1*D.gj 0).derivative)
    (hk : M^2*k=p^2+q*r) :
    M^4*k^2=(planeMap (S.p.comp (X^2)))^2*planeMap (S.Q2.comp (X^2)) := by
  obtain ⟨ab,ac,bc⟩ := native_Wronskians S
  rw [ac,map_mul] at hp
  rw [ab,map_mul] at hq
  rw [bc,map_mul] at hr
  have q2 := congrArg planeMap (native_Q2_comp S)
  simp only [map_add,map_mul,map_pow] at q2
  exact k_square _ p q r M k _ _ _ _ hp hq hr q2 hk

theorem mapped_native_shifted_minor {D : KerD45Data} (S : KerD45Syzygy D)
    (q r M e : E) (Mn : M≠0)
    (hq : q^2=planeMap (D.gj 2*D.gj 1).derivative)
    (hr : r^2=planeMap (D.gj 1*D.gj 0).derivative)
    (ef : e=(r+q*(planeValue S)^2)/M^2) :
    (planeMap (S.p.comp (X^2)))^3*M^4*e^2=planeMap (S.P0.comp (X^2)) := by
  obtain ⟨ab,_,bc⟩ := native_Wronskians S
  rw [ab,map_mul] at hq
  rw [bc,map_mul] at hr
  have p0 := congrArg planeMap (native_P0_comp S)
  simp only [map_add,map_mul,map_pow] at p0
  exact shifted_minor_quotient _ _ q r _ _ _ _ M e
    (native_delta_ne_zero S) Mn rfl hq hr p0 ef



end ProximityPrize.SubmissionBinaryLower.B6407ProfileTowerMinors
end UnitOfProfileTowerMinors6407

-- Source unit NativePlaceBranch6407.lean
section UnitOfNativePlaceBranch6407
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
  Finset.univ.filter fun i => 2≤ D.k i

theorem nativeHighSites_card (D : KerD45Data) : (nativeHighSites D).card=D.n2+D.n3 := by
  let highTwo := (Finset.univ : Finset I).filter fun i => D.k i=2
  let highThree := (Finset.univ : Finset I).filter fun i => 3≤ D.k i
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

theorem native_middle_root_of_high_site {D : KerD45Data} (i : I) (hi : 2≤ D.k i) :
    (D.gj 1).eval (BinaryIRSProfile.domain i)=0 := by
  apply dvd_iff_isRoot.mp
  rw [← pow_one (X-C (BinaryIRSProfile.domain i))]
  exact (pow_dvd_pow _ (by omega : 1≤2*D.k i-3)).trans (native_middle_contact (D := D) i)

/-- If the leading-middle product were a square, its square root would
contain one root for every native high site. -/
theorem native_middle_wronskian_nonzero {D : KerD45Data} (bn : D.gj 1 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 469000) :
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
    (bn : D.gj 1 ≠ 0) (gate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 469000) : S.M21 ≠ 0 := by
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
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 469000) : S.M21 ≠ 0 :=
  native_M21_nonzero_of_middle S (fun z => p0 (native_P0_zero_of_middle_zero S z)) gate

theorem native_wronskian_square_roots {D : KerD45Data} (bn : D.gj 1 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 469000) :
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
end UnitOfNativePlaceBranch6407

-- Source unit NativePlaceBetaSource6407.lean
section UnitOfNativePlaceBetaSource6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative
open B6407TerminalResultant B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

noncomputable def nativeBetaCoefficient (D : KerD45Data) : E :=
  planeMap (D.gj 2*D.gj 1)/planeMap Ndom

/-- Actual squarefree source polynomial and degrees for the native flat beta
ratio, using the high sites to bound the signed degree of its odd part. -/
theorem native_beta_source_polynomials {D : KerD45Data} (bn : D.gj 1≠0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (q : K[X]) (qd : q^2=(D.gj 2*D.gj 1).derivative)
    (nonsquare : rationalDerivative (nativeBetaCoefficient D)≠0)
    (L : E) (ratio : L^2=planeMap q/rationalOdd (nativeBetaCoefficient D))
    (flat : rationalDerivative L=0) :
    ∃ d e Mn : K[X], d≠0 ∧ e≠0 ∧ IsCoprime d e ∧ L=(planeMap d/planeMap e)^2 ∧
      Mn=Ndom*e^8+d^8 ∧ Mn.derivative=C (Ndom.coeff 1)*e^8 ∧ Squarefree Mn ∧
      d.natDegree=262144+e.natDegree ∧ 8*e.natDegree+1≤ Mn.natDegree ∧
      let f₁ := rationalOdd (nativeBetaCoefficient D)/(planeMap e)^4
      planeMap q=f₁*(planeMap d)^4 ∧
        planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D=f₁^2*planeMap Mn ∧
        (q.natDegree : ℤ)=1048576+spatialDegree f₁+4*e.natDegree := by
  let f := nativeBetaCoefficient D
  let O := rationalOdd f
  have On : O≠0 := fun z => nonsquare (by change O^2=0; simp [z])
  have nz (P : K[X]) (Pn : P≠0) : planeMap P≠0 :=
    fun z => Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have qn : q≠0 := fun z => native_middle_wronskian_nonzero bn gate (by rw [← qd,z,zero_pow (by decide)])
  have Mdeg := locator_degree
  have Mn : Ndom≠0 := fun z => by rw [z,natDegree_zero] at Mdeg; omega
  have Mn' := nz _ Mn
  have ABnon := mul_ne_zero D.g2_ne_zero bn
  have fn : f≠0 := div_ne_zero (nz _ ABnon) Mn'
  have prod : planeMap Ndom*f=planeMap (D.gj 2*D.gj 1) := by
    unfold f nativeBetaCoefficient
    field_simp
  have qform : rationalDerivative (planeMap Ndom*f)=(planeMap q)^2 := by
    rw [prod,rationalDerivative_algebraMap,← qd,map_pow]
  obtain ⟨Mdot,lam_ne,_⟩ := locator_structure
  obtain ⟨d,e,MnPoly,dn,en,cop,le,eq,Md,sqf,qform',src⟩ := beta_denominator_normal_form
    Ndom (Ndom.coeff 1) lam_ne (planeMap q) O f L On (nz _ qn) Mdot rfl qform ratio flat
  let f₁ := O/(planeMap e)^4
  have fdeg : spatialDegree f < (Ndom.natDegree : ℤ)+2*spatialDegree O := by
    let high := (nativeHighSites D).map BinaryIRSProfile.domain
    have ph (x : K) (hx : x∈high) : ((D.gj 2*D.gj 1)).eval x=0 := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      rw [eval_mul,native_middle_root_of_high_site i (Finset.mem_filter.mp hi).2,mul_zero]
    have mh (x : K) (hx : x∈high) : Ndom.eval x=0 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact locator_root i
    have degO := degree_of_quotient_derivative_square_root (D.gj 2*D.gj 1) Ndom Mn O On rfl high ph mh
    simp only [high,Finset.card_map,nativeHighSites_card,Mdeg] at degO
    have dega := D.natDegree_gj_le 2
    have degb := D.natDegree_gj_le 1
    have lo := D.hWF_lo
    have nsum := D.n_sum_eq_N
    change (D.gj 2).natDegree≤ D.W_F+1-5242875 at dega
    change (D.gj 1).natDegree≤ D.W_F+1-3145725 at degb
    change 5242875≤ D.W_F+1 at lo
    change D.n0+D.n1+D.n2+D.n3=2097152 at nsum
    change D.W_F+1-5242875+2*(D.n0+D.n1)<469000 at gate
    change spatialDegree (planeMap (D.gj 2*D.gj 1)/planeMap Ndom) < _
    rw [spatialDegree_div (nz _ ABnon) Mn',spatialDegree_algebraMap,spatialDegree_algebraMap,
      natDegree_mul D.g2_ne_zero bn,Mdeg]
    omega
  have qSq : (planeMap q)^2=planeMap (C (Ndom.coeff 1))*f+planeMap Ndom*O^2 := by
    rw [← qform,rationalDerivative_mul,rationalDerivative_algebraMap,Mdot]
    rfl
  have qr : planeMap q/O=(planeMap d/planeMap e)^4 := by
    rw [← ratio,le,← pow_mul]
  obtain ⟨dd,md,dq⟩ := beta_denominator_degree_links Ndom d e MnPoly (Ndom.coeff 1) lam_ne
    (planeMap q) O f (nz _ qn) On fn dn en Mn qSq qr Mdeg Md fdeg
  have f₁d : spatialDegree f₁=spatialDegree O-4*e.natDegree := by
    unfold f₁
    rw [spatialDegree_div On (pow_ne_zero 4 (nz _ en)),spatialDegree_pow (nz _ en),spatialDegree_algebraMap]
    norm_num
  rw [spatialDegree_algebraMap] at dq
  refine ⟨d,e,MnPoly,dn,en,cop,le,eq,Md,sqf,dd,md,qform',src,?_⟩
  change (q.natDegree : ℤ)=1048576+spatialDegree f₁+4*e.natDegree
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceBetaSource6407
