import ProximityPrize.SubmissionBinaryLower.LightIdentity54
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
open scoped BigOperators
attribute [local irreducible] Ndom
noncomputable section
namespace Light54

open B6407ExteriorHasse B6407Table4Common.KerD45Syzygy
local notation "∂" => rationalDerivative
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem nz {u:K[X]} (un:u≠0):planeMap u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr un
theorem nzL {u:K[X]} (un:u≠0):ext (planeMap u)≠0:=(_root_.map_ne_zero ext).mpr (nz un)
theorem wr (i j:Fin 3) {z:K[X]} (e:z^2=(D.gj i*D.gj j).derivative) :
 ∂ (ext (planeMap (D.gj i))*ext (planeMap (D.gj j)))=ext (planeMap z)^2:=by
 rw [←map_mul,←map_mul,rationalDerivative_extend,rationalDerivative_algebraMap,
  ←e,map_pow,map_pow]
theorem derivV (s:KerD45Syzygy D):∂ (planeValue s)=planeDerivative s:=by
 let δ:=s.p.comp (Polynomial.X^2)
 have dn:δ≠0:=fun z=> s.hp ((comp_X_sq_eq_zero_iff _).mp z)
 have non:=nz dn
 change ∂ (planeMap s.R/planeMap δ)=planeMap s.R.derivative/planeMap δ
 rw [rationalDerivative_div _ _ non,rationalDerivative_algebraMap,
  rationalDerivative_algebraMap,show δ.derivative=0 from derivative_comp_square s.p,
  map_zero,mul_zero,add_zero]
 field_simp
theorem hform (s:KerD45Syzygy D) (P:EL):
 form D.f1 P=ext (planeMap (D.gj 2))*P^4+ext (planeMap (D.gj 1))*P^2+ext (planeMap (D.gj 0)):=by
 rw [form,(mapped_native_contact_forms s).1]
 simp only [quartic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
theorem hfV (s:KerD45Syzygy D):form D.f1 (ext (planeValue s))=
  ext ((D.f1.map planeMap).eval (planeValue s)):=by
 rw [hform s,(mapped_native_contact_forms s).1]
 simp only [quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X,map_add,map_mul,map_pow]
theorem fform (s:KerD45Syzygy D) (P:EL):
 form D.f0 P=(P+ext (planeValue s))*∂ (form D.f1 P)+∂ (ext (planeValue s))*form D.f1 P:=by
 have t:∂ (P^4)=0:=by rw [show P^4=(P^2)^2 by ring,rationalDerivative_square]
 rw [form,(mapped_native_contact_forms s).2,hform s]
 simp only [quartic,(mapped_native_contact_forms s).1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
  Polynomial.map_pow,Polynomial.map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 simp only [rationalDerivative_add,rationalDerivative_mul,t,rationalDerivative_square,
  rationalDerivative_extend,rationalDerivative_algebraMap,derivV,mul_zero,add_zero]
theorem dform (s:KerD45Syzygy D) (P:EL):
 quad D P=∂ (ext (planeMap (D.gj 1))*(ext (planeValue s)+P)):=by
 have ph:D.f0.coeff 2=(D.Pj 1).comp (Polynomial.X^2):=D.f0_coeff_even 1
 rw [quad,mul_add,rationalDerivative_add,←map_mul,rationalDerivative_extend,
  native_plane_coefficient_derivative s,ph]
theorem onform (s:KerD45Syzygy D) {P:EL} (e:form D.f0 P=form D.f1 P*∂ P):
 (ext (planeValue s)+P)*∂ (form D.f1 P)=form D.f1 P*∂ (ext (planeValue s)+P):=by
 rw [fform s P,add_comm P] at e
 rw [rationalDerivative_add]
 linear_combination e-form D.f1 P*(CharTwo.add_self_eq_zero (∂ (ext (planeValue s))))
theorem dorder (data:A.TerminalData B r) (qn:q≠0) (x:L) :
 let v:=∂ (ext (planeMap (D.gj 1))*(ext (planeValue s)+ext (planeMap p)/ext (planeMap q)))
 v≠0∧ord x v=2*(ord x (ext (planeMap Ndom))+ord x (ext R)-
  ord x (ext (planeMap A.G))+ord x (ext A.P)):=by
 have ge:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have gn:planeMap A.G≠0:=fun z=> nz qn (by rw [ge,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have g:=en _ gn
 have sn:=nzL (C_ne_zero.mpr A.gamma_ne)
 have mn:=nzL (show Ndom≠0 by
  intro z
  have h:=locator_degree
  rw [z,natDegree_zero] at h
  omega)
 have pn:ext A.P≠0:=by
  apply en
  intro z
  have e:=A.cross_eq B
  rw [z] at e
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.cross_ne)) e.symm
 have rn:=en _ data.R_ne
 have d:∂ (planeMap (D.gj 1)*(planeValue s+planeMap p/planeMap q))=
   (planeMap (C A.gamma)*planeMap Ndom*R/planeMap A.G*A.P)^2:=by
  rw [mul_add,rationalDerivative_add,rationalDerivative,rationalDerivative,(A.plane_equations qn).1,
   add_pow_char _ _ 2,add_comm,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have z:=congrArg ext d
 rw [←rationalDerivative_extend,map_mul,map_add,map_div₀ ext (planeMap p) (planeMap q),map_pow,
  map_mul ext _ A.P,map_div₀ ext _ (planeMap A.G),map_mul ext _ R,map_mul ext _ (planeMap Ndom)] at z
 dsimp only
 rw [z]
 have u:=mul_ne_zero sn mn
 have w:=mul_ne_zero u rn
 have i:=div_ne_zero w g
 have l:=mul_ne_zero i pn
 refine ⟨pow_ne_zero 2 l,?_⟩
 rw [ord_pow x l,ord_mul x i pn,ord_div x w g,ord_mul x u rn,ord_mul x sn mn,extended_constant_order]
 simp only [zero_add,Nat.cast_ofNat]
def Limits (n:TerminalPointNumbers) (N O:ℤ):Prop:=
 let a:=n.leading
 let w:=n.secondNumerator-n.firstDirection
 let e:=n.finalSource
 let r:=2*n.terminalDenominator+e
 let q:=n.wronskianOrder
 let h:=a+3*N+e-4*w
 4*N≤O∧h≤O∧2*(N+n.secondNumerator-w+r)-e-q<O ∧
 4*q-2*a+h-(n.middle+N)≤2*O+1∧8*q-5*a+h≤4*O+3
theorem valid (data:A.TerminalData B r) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 {x:L} {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
 {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 {O:ℕ} (h:Limits (data.pointNumbers x m) kind.isNode O):Valid D x O:=by
 let n:=data.pointNumbers x m
 obtain ⟨me,_,_⟩:=atSite.site_values
 have av:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bv:ord x (ext (planeMap (D.gj 1)))=n.middle+kind.isNode:=by
  rw [←me];exact (sub_add_cancel _ _).symm
 have qv:ord x (ext (planeMap q))=n.wronskianOrder:=rfl
 have sv:=data.slope_order x
 dsimp only at sv
 rw [←hfV s,me] at sv
 let hv:=n.leading+3*kind.isNode+n.finalSource-4*(n.secondNumerator-n.firstDirection)
 have hvv:ord x (form D.f1 (ext (planeValue s)))=hv:=by
  rw [sv.2]
  change n.leading+3*kind.isNode+n.finalSource+4*(n.firstDirection-n.secondNumerator)=_
  dsimp [hv];ring
 obtain ⟨dn,de⟩:=dorder data qn x
 rw [me] at de
 have dval:2*(kind.isNode+n.firstDirection-n.firstNumerator+n.crossOrder)=
   2*(kind.isNode+n.secondNumerator-(n.secondNumerator-n.firstDirection)+
   (2*n.terminalDenominator+n.finalSource))-n.finalSource-n.wronskianOrder:=by
  have w:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=pr.wronskian
  have z:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
  have t:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
  have c:n.crossOrder=n.secondCoefficient+2*n.crossPolynomial:=pr.cross_formula
  clear * - w z t c
  omega
 have val:=de.trans dval
 obtain ⟨oc,hc,dc,rb,ra⟩:=h
 constructor
 ·rw [extended_polynomial_order] at me
  exact_mod_cast (show (4:ℤ)*((Ndom.map jK).rootMultiplicity x:ℤ)≤O by rw [me];exact oc)
 refine ⟨bn,?_⟩
 intro P hn e
 have eq:=onform s e
 have vn:=sv.1
 rw [hform s] at eq hn vn hvv ⊢
 rw [dform s]
 apply bound x (nzL D.g2_ne_zero) (nzL bn) (nzL qn) (wr 2 1 q2) (wr 2 0 p2) eq hn vn dn
 ·rw [hvv];exact hc
 ·rw [val];exact dc
 ·rw [hvv,av,bv,qv];exact rb
 ·rw [hvv,av,qv];exact ra
