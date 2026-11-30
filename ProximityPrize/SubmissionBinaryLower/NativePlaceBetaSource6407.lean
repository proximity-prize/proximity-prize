import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaNormal6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBranch6407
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
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (q : K[X]) (qd : q^2=(D.gj 2*D.gj 1).derivative)
    (nonsquare : rationalDerivative (nativeBetaCoefficient D)≠0)
    (L : E) (ratio : L^2=planeMap q/rationalOdd (nativeBetaCoefficient D))
    (flat : rationalDerivative L=0) :
    ∃ d e Mn : K[X], d≠0 ∧ e≠0 ∧ IsCoprime d e ∧ L=(planeMap d/planeMap e)^2 ∧
      Mn=Ndom*e^8+d^8 ∧ Mn.derivative=C (Ndom.coeff 1)*e^8 ∧ Squarefree Mn ∧
      d.natDegree=262144+e.natDegree ∧ 8*e.natDegree+1≤Mn.natDegree ∧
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
    change (D.gj 2).natDegree≤D.W_F+1-5242875 at dega
    change (D.gj 1).natDegree≤D.W_F+1-3145725 at degb
    change 5242875≤D.W_F+1 at lo
    change D.n0+D.n1+D.n2+D.n3=2097152 at nsum
    change D.W_F+1-5242875+2*(D.n0+D.n1)<433774 at gate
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
