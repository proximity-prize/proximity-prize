import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
set_option Elab.async false

set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private theorem mapped_nonzero (a:K[X]) (h:a≠0):planeMap a≠0:=
 fun z=> h ((IsFractionRing.injective K[X] E) (by simpa using z))
namespace NativeAlphaData
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem cross_zero_proportional (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Pzero:A.P=0):
  ∃ k:K,k≠0∧B.den=C k*A.layer.den∧B.num=C k*A.layer.num ∧
   A.secondG B=C k*A.G ∧
   alphaY (C A.eta) B.num B.den=(C k)^4*A.Y ∧
   A.secondPhi B=planeMap (C k)*A.phi:=by
 have zero:A.cross B=0:=by
  have mz:planeMap (A.cross B)=0:=
   sq_eq_zero_iff.mp ((mul_eq_zero.mp ((A.cross_eq B).symm.trans Pzero)).resolve_left B.next_ne)
  exact (IsFractionRing.injective K[X] E) (by simpa using mz)
 have cross:A.layer.num*B.den=B.num*A.layer.den:=
  (eq_neg_of_add_eq_zero_left zero).trans (CharTwo.neg_eq _)
 have d₁:A.layer.den∣B.den:=by
  apply A.layer.coprime.symm.dvd_of_dvd_mul_right
  rw[mul_comm,cross,mul_comm]
  exact dvd_mul_right _ _
 have d₂:B.den∣A.layer.den:=by
  apply B.coprime.symm.dvd_of_dvd_mul_right
  rw[mul_comm,←cross,mul_comm]
  exact dvd_mul_right _ _
 have deg:B.den.natDegree≤ A.layer.den.natDegree:=natDegree_le_of_dvd d₂ A.layer.den_ne
 obtain ⟨g,hg⟩:=d₁
 have gn:g≠0:=fun z=> B.den_ne (by rw[hg,z,mul_zero])
 have gd:g.natDegree=0:=by
  rw[hg,natDegree_mul A.layer.den_ne gn] at deg
  clear * - deg;omega
 let k:=g.coeff 0
 have gc:g=C k:=eq_C_of_natDegree_eq_zero gd
 have kn:k≠0:=fun z=> gn (by rw[gc,z,map_zero])
 have sd:B.den=C k*A.layer.den:=by rw[hg,gc,mul_comm]
 have sn:B.num=C k*A.layer.num:=by
  apply mul_right_cancel₀ A.layer.den_ne
  rw[←cross,sd]
  ring
 refine ⟨k,kn,sd,sn,?_,?_,?_⟩
 ·unfold secondG G alphaG
  rw[sd,sn]
  ring
 ·unfold NativeAlphaData.Y alphaY
  rw[sd,sn]
  ring
 ·unfold secondPhi phi secondG G alphaG
  rw[sd,sn]
  simp only[map_add,map_mul]
  ring
theorem second_phi_cross_zero (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Pzero:A.P=0) (PhiZ:A.secondPhi B≠0):
  B.den.natDegree=A.layer.den.natDegree∧A.phi≠0 ∧
   spatialDegree (A.secondPhi B)=spatialDegree A.phi ∧
   spatialDegree (rationalOdd A.layer.next)=spatialDegree B.next+2*(A.layer.den.natDegree:ℤ):=by
 obtain ⟨k,kn,hd,_,_,_,hp⟩:=A.cross_zero_proportional B Pzero
 have kd:=C_ne_zero.mpr kn
 have deg:B.den.natDegree=A.layer.den.natDegree:=by
  rw[hd,natDegree_mul kd A.layer.den_ne,natDegree_C,zero_add]
 have ph:A.phi≠0:=fun z=> PhiZ (by rw[hp,z,mul_zero])
 have pd:spatialDegree (A.secondPhi B)=spatialDegree A.phi:=by
  rw[hp,spatialDegree_mul (mapped_nonzero _ kd) ph,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add]
 have u:=congrArg spatialDegree B.odd_eq
 have bn:=mapped_nonzero _ B.den_ne
 rw[spatialDegree_mul B.next_ne (pow_ne_zero 2 bn),spatialDegree_pow bn,spatialDegree_algebraMap,deg] at u
 refine ⟨deg,ph,pd,?_⟩
 omega
theorem second_phi_cross_zero_infinity (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Pzero:A.P=0) (PhiZ:A.secondPhi B≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  -2*spatialDegree (A.secondPhi B)=
   2*(524288+spatialDegree A.layer.next+A.layer.den.natDegree)-
    spatialDegree (planeMap q*nativeShiftedQuotient s q r):=by
 obtain ⟨_,yn,yd,_⟩:=A.second_phi_cross_zero B Pzero PhiZ
 have qe:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have gn:planeMap A.G≠0:=fun z=> mapped_nonzero q qn
  (by rw[qe,z,zero_pow (by decide),mul_zero])
 have eq:planeMap q*nativeShiftedQuotient s q r=(A.layer.next*planeMap A.G*A.phi)^2:=by
  rw[A.shifted_eq r p2 q2 r2 normal]
  linear_combination (A.layer.next*A.phi^2)*qe
 rw[eq,spatialDegree_pow (mul_ne_zero (mul_ne_zero A.layer.next_ne gn) yn),
  spatialDegree_mul (mul_ne_zero A.layer.next_ne gn) yn,spatialDegree_mul A.layer.next_ne gn,
  spatialDegree_algebraMap,A.G_degree bn qn q2 width,yd]
 push_cast
 ring
end NativeAlphaData
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:Ndom≠0:=fun z=> by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega
private theorem node_source_order (x:L) (γ:K) (γn:γ≠0) (d source G₀:K[X])
  (sep:source.Separable) (Gn:G₀≠0)
  (loc:Ndom*d^4=(C γ)^4*source+G₀^4) (node:ord x (ext (planeMap Ndom))=1):
  ord x (ext (planeMap source))=(if 0<ord x (ext (planeMap G₀)) then 1 else 0):=by
 let μ:=jK γ
 let yy:=(source.map jK).eval x
 let gg:=(G₀.map jK).eval x
 have μn:μ≠0:=(_root_.map_ne_zero jK).mpr γn
 have Mp:(Ndom.map jK).rootMultiplicity x=1:=by
  rw[extended_polynomial_order] at node
  exact_mod_cast node
 have mzero:(Ndom.map jK).eval x=0:=
  (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn)).mp (by omega)
 have h:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
  eval_mul,eval_add,eval_pow,eval_C,mzero,zero_mul] at h
 change 0=μ^4*yy+gg^4 at h
 have Yhi:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
 have YN:=(sep.map (f:=jK)).ne_zero
 have Gmap:=(Polynomial.map_ne_zero_iff (jK).injective).mpr Gn
 rw[extended_polynomial_order,extended_polynomial_order]
 by_cases z:gg=0
 ·have yp:yy=0:=(mul_eq_zero.mp (by simpa only [z,zero_pow (by decide:(4:ℕ)≠0),add_zero] using h.symm)).resolve_left
   (pow_ne_zero _ μn)
  have yval:=(rootMultiplicity_pos YN).mpr yp
  have gval:=(rootMultiplicity_pos Gmap).mpr z
  rw[if_pos (by exact_mod_cast gval)]
  omega
 ·have yp:yy≠0:=fun e=> pow_ne_zero 4 z (by rw[e,mul_zero,zero_add] at h;exact h.symm)
  rw[rootMultiplicity_eq_zero yp,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]
private theorem slope_eval_shifted {D:KerD45Data} (s:KerD45Syzygy D) (y:K):
  let v:=planeValue s+planeMap (C y)
  (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
   planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)):=by
 rw[(mapped_native_contact_forms s).1,native_quartic_at_scalar]
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact (quartic_translate_unchanged _ _ _ _ _).symm

/-- When the orders of the coefficients are 1 and 1 modulo 4, moving the fourth power to the other
side leaves a term whose order lies in a forbidden residue class modulo four. -/
private theorem simple_zero_order66 (x:L) {a b c V H M R T:G} {m j:ℤ}
  (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (Vn:V≠0)
  (nm:H/a=M^3*R^4+M^4*T^4) (line:H=a*V^4+b*V^2+c)
  (oa:ord x a=1) (ob:ord x b=1+4*j) (om:ord x M=1)
  (ov:ord x V=1-m) (oc:c=0∨3≤ord x c) (hm:2*j<m) (ev:(2-m)%2=0):False:=by
 have low:ord x (b*V^2)=1+4*j+2*(1-m):=by
  rw[ord_mul x bn (pow_ne_zero _ Vn),ord_pow x Vn,ob,ov] <;>
  rfl
 have left:ord x (b*V^2+c)=1+4*j+2*(1-m):=by
  by_cases cn:c=0
  ·rw[cn,add_zero,low]
  have high:=oc.resolve_left cn
  exact (ord_add_of_lt x (mul_ne_zero bn (pow_ne_zero _ Vn)) cn
   (by clear * - high low hm;omega)).2.trans low
 have eq:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have hh:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp nm
  calc
   b*V^2+c = H+a*V^4 := by
    rw[line,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _ = _ :=by
    rw[hh,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[eq] at left
 have fn:=mul_ne_zero an (mul_ne_zero (pow_ne_zero 3 Mn) (pow_ne_zero 4 Rn))
 have first:ord x (a*(M^3*R^4))=4+4*ord x R:=by
  rw[ord_mul x an (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Rn)),
   ord_mul x (pow_ne_zero _ Mn) (pow_ne_zero _ Rn),ord_pow x Mn,ord_pow x Rn,oa,om]
  norm_num <;> ring
 by_cases zero:M*T+V=0
 ·rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear * - left ev;omega
 have sn:=mul_ne_zero an (pow_ne_zero 4 zero)
 have second:ord x (a*(M*T+V)^4)=1+4*ord x (M*T+V):=by
  rw[ord_mul x an (pow_ne_zero _ zero),ord_pow x zero,oa] <;>
  rfl
 rcases lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4)) with lt|ge
 ·rw[(ord_add_of_lt x fn sn lt).2,first] at left
  clear * - left ev;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear * - ge first second;omega
 rw[add_comm (a*(M^3*R^4)),(ord_add_of_lt x sn fn lt).2,second] at left
 clear * - left ev;omega

/-- The normalized mixed term has order in a different residue class
from either summand when the first layer has even order. -/
private theorem paired_zero_order72 (x:L) {a b c V H M R T:G} {m j α h:ℤ}
  (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (Vn:V≠0)
  (nm:H/a=M^3*R^4+M^4*T^4) (line:H=a*V^4+b*V^2+c)
  (oa:ord x a=α) (ob:ord x b=1+h) (om:ord x M=1)
  (ov:ord x V=1-m) (oc:c=0∨3≤ord x c) (hm:h<2*m)
  (ev:(α+1-m)%2=0) (pair:α+h=4*j∨α+h=4*j+1):False:=by
 have low:ord x (b*V^2)=1+h+2*(1-m):=by
  rw[ord_mul x bn (pow_ne_zero _ Vn),ord_pow x Vn,ob,ov] <;>
  rfl
 have left:ord x (b*V^2+c)=1+h+2*(1-m):=by
  by_cases cn:c=0
  ·rw[cn,add_zero,low]
  have high:=oc.resolve_left cn
  exact (ord_add_of_lt x (mul_ne_zero bn (pow_ne_zero _ Vn)) cn
   (by clear * - high low hm;omega)).2.trans low
 have eq:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have hh:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp nm
  calc
   b*V^2+c = H+a*V^4 := by
    rw[line,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _ = _ :=by
    rw[hh,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[eq] at left
 have fn:=mul_ne_zero an (mul_ne_zero (pow_ne_zero 3 Mn) (pow_ne_zero 4 Rn))
 have first:ord x (a*(M^3*R^4))=α+3+4*ord x R:=by
  rw[ord_mul x an (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Rn)),
   ord_mul x (pow_ne_zero _ Mn) (pow_ne_zero _ Rn),ord_pow x Mn,ord_pow x Rn,oa,om]
  norm_num <;> ring
 by_cases zero:M*T+V=0
 ·rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear * - left ev pair;omega
 have sn:=mul_ne_zero an (pow_ne_zero 4 zero)
 have second:ord x (a*(M*T+V)^4)=α+4*ord x (M*T+V):=by
  rw[ord_mul x an (pow_ne_zero _ zero),ord_pow x zero,oa] <;>
  rfl
 rcases lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4)) with lt|ge
 ·rw[(ord_add_of_lt x fn sn lt).2,first] at left
  clear * - left ev pair;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear * - ge first second;omega
 rw[add_comm (a*(M^3*R^4)),(ord_add_of_lt x sn fn lt).2,second] at left
 clear * - left ev pair;omega

theorem native_alpha_companion_order_rows66 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  ∃ (e m piBound:ℤ),
   let a:=ord x (ext (planeMap (D.gj 2)))
   let h:=ord x (ext (planeMap (D.gj 1)))-e
   let g:=ord x (ext (planeMap A.G))
   let g₁:=ord x (ext (planeMap (A.secondG B)))
   let z:=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
   let y:=ord x (ext (planeMap A.Y))
   let i:=squarePolarAllowance D x
   let θ:=ord x (ext (planeMap q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
   let pole:=max 0 (-ord x (ext (A.secondPhi B)))
   AlphaCompanionOrderRows (ord x (ext A.layer.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (nativeShiftedQuotient s q r))) ρ (ord x (ext T)) θ g₁ z
    (ord x (ext B.next)) pole piBound (ord x (ext (planeMap B.den))) i e ∧
   ord x (ext A.layer.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤ord x (ext A.Q) ∧
   (-piBound-1+e≤4*ρ) ∧
   (0<g→m+i-e≤ a+2*ord x (ext A.Q)) ∧
   ord x (ext (planeMap Ndom))=e ∧
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ord x (ext A.P)) ∧
   (e=1→y=(if 0< g then 1 else 0)∧z=(if 0< g₁ then 1 else 0)) ∧
   (e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1) ∧
   (e=1→i=0→∀ j:ℤ,ord x (ext A.layer.next)=2*j→m≤a∨2*m≤h) ∧
   (orderOneCredit D x=1→(a=0∨0< m)→m+1≤k+2*i):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let Q₀:=ext (planeMap q)
 let M:=ext (planeMap Ndom)
 let H:=ext ((D.f1.map planeMap).eval (planeValue s))
 let g:=ext (planeMap A.G)
 let G₁:=ext (planeMap (A.secondG B))
 let yf:=ext (planeMap A.Y)
 let Y₁:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let f₁:=ext A.layer.next
 let f₂:=ext B.next
 let α:=ord x a
 let i:=squarePolarAllowance D x
 let c:=alphaThreeCredit D x
 let γ:=ext (planeMap (C A.gamma))
 let R₀:=ext R
 let T₀:=ext T
 let W:=R₀^4+M*T₀^4
 let zd:=ext (planeMap B.den)
 let Φ:=ext (A.secondPhi B)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have Q₀n:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have fN:f₁≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne
 have f₂n:f₂≠0:=(_root_.map_ne_zero ext).mpr B.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=extended_constant_order x _
 have Rne:R₀≠0:=(_root_.map_ne_zero ext).mpr Rn
 have Tne:T₀≠0:=(_root_.map_ne_zero ext).mpr Tn
 have Φne:Φ≠0:=(_root_.map_ne_zero ext).mpr Φn
 have zdN:zd≠0:=(_root_.map_ne_zero ext).mpr (nz _ B.den_ne)
 have g₁n:=(A.second_G_degree B bn width).1
 have G₁n:G₁≠0:=(_root_.map_ne_zero ext).mpr (nz _ g₁n)
 have Qn:ext A.Q≠0:=(_root_.map_ne_zero ext).mpr (A.second_Q_degree bn width).1
 have yp:A.Y.Separable:=alphaY_separable A.layer.coprime
 have y1p:(alphaY (C A.eta) B.num B.den).Separable:=alphaY_separable B.coprime
 have yn:yf≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
 have y1n:Y₁≠0:=(_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
 have qR:Q₀=f₁*g^2:=by
  have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  simpa only [Q₀,f₁,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=> Q₀n (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have qOrd:=congrArg (ord x) qR
 rw[ord_mul x fN (pow_ne_zero _ gn),ord_pow x gn] at qOrd
 change ord x Q₀=ord x f₁+2*ord x g at qOrd
 have q₁R:ext A.Q=f₂*G₁^2:=by
  have h:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian
  simpa only [f₂,G₁,map_mul,map_pow] using congrArg ext h
 have q₁Ord:=congrArg (ord x) q₁R
 rw[ord_mul x f₂n (pow_ne_zero _ G₁n),ord_pow x G₁n] at q₁Ord
 change ord x (ext A.Q)=ord x f₂+2*ord x G₁ at q₁Ord
 have f₂R:f₁=f₂^2*Y₁:=by
  have h:=B.factor
  simpa only [f₁,f₂,Y₁,map_mul,map_pow] using congrArg ext h
 have f₂Ord:=congrArg (ord x) f₂R
 rw[ord_mul x (pow_ne_zero _ f₂n) y1n,ord_pow x f₂n] at f₂Ord
 change ord x f₁=2*ord x f₂+ord x Y₁ at f₂Ord
 have ab:a*b=M*(f₁^2*yf):=by
  have aa:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*nativeBetaCoefficient D:=by
   unfold nativeBetaCoefficient
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.layer.factor] at aa
  have h:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next^2*planeMap A.Y):=aa
  simpa only [a,b,M,f₁,yf,map_mul,map_pow] using congrArg ext h
 have abO:=congrArg (ord x) ab
 rw[ord_mul x aN bN,ord_mul x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  ord_mul x (pow_ne_zero _ fN) yn,ord_pow x fN] at abO
 change ord x a+ord x b=ord x M+(2*ord x f₁+ord x yf) at abO
 have md:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M]
  rw[rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
 have Md:rationalDerivative M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
 have Md0:ord x (rationalDerivative M)=0:=by rw[md,extended_constant_order]
 have Hnorm:H/a=M^3*R₀^4+M^4*T₀^4:=by
  simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have φlin:Φ=zd*R₀+G₁*T₀:=by
  simp only[Φ,zd,R₀,G₁,T₀,NativeAlphaData.secondPhi,map_add,map_mul]
 have φfour:Φ^4+γ^4*Y₁*T₀^4=zd^4*W:=by
  have h:(A.secondPhi B)^4+(planeMap (C A.gamma))^4*planeMap (alphaY (C A.eta) B.num B.den)*T^4=
    (planeMap B.den)^4*(R^4+planeMap Ndom*T^4):=alpha_phi_fourth B.locator R T
  simpa only [Φ,γ,Y₁,T₀,zd,W,R₀,M,map_add,map_mul,map_pow] using congrArg ext h
 have lam0:ord x (γ^4)=0:=by rw[ord_pow x γN,γ0,mul_zero]
 have z0 (p:K[X]):0≤ord x (ext (planeMap p)):=by rw[extended_polynomial_order];positivity
 have a0:0≤ord x a:=z0 _
 have bo (P:K[X]) (sep:P.Separable):
   ord x (ext (planeMap P))=0∨ord x (ext (planeMap P))=1:=by
  rw[extended_polynomial_order]
  have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  clear * - h; omega
 obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  native_alpha_shifted_plane_geometry s p0 bn p q r qn p2 q2 r2 cap primitive x
 let V:=ext (planeValue s+planeMap (C y))
 let P:=ext (planeMap (p+q*C y))
 let cY:=ext (planeMap (D.f1.eval (C y)))
 let h:=ord x b-e
 let piBound:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 have Hform:H=a*V^4+b*V^2+cY:=by
  simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (slope_eval_shifted s y)
 obtain ⟨Wn,Wl,To⟩:=alpha_second_quartic_orders (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=R₀) (T:=T₀) x aN bN MN Tne Md Md0 Hnorm Hform e i m me vO cO
 have cb:=alpha_second_companion_pole_local (R:=R₀) (T:=T₀) (W:=W) (d:=zd) (num:=G₁)
  (source:=Y₁) (lam:=γ^4) (Φ:=Φ) x Rne Tne Wn zdN G₁n y1n (pow_ne_zero 4 γN) Φne
  φlin φfour lam0 piBound Wl
 obtain ⟨l₀,b₀,a₀⟩:=A.shifted_odd_plane_equations qn y
 have line:Q₀*V+P=M*a*(γ*R₀)^2:=by
  simpa only [Q₀,V,P,M,a,γ,R₀,map_add,map_mul,map_pow] using congrArg ext l₀
 have pO':P=0∨(m+1)/2+(e-i)≤ ord x P:=by simpa only [add_sub_assoc] using pO
 have polar:=alpha_polar_order_rows (a:=a) (p:=P) (q:=Q₀) (v:=V) (M:=M) (gamma:=γ) (R:=R₀)
  x aN Q₀n MN γN Rne γ0 line e i m me m0 (z0 q) vO pO' positive
 have sh:i≤e:=by
  change (e=0∧i=0)∨(e=1∧i=0)∨(e=1∧i=1) at site
  rcases site with h|h|h
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
 have ad:rationalOdd (a*V)=rationalOdd (a*P/Q₀)+γ*a*R₀/(f₁*g)*ext A.Q:=by
  have e:=congrArg ext a₀
  simp only[map_mul,map_add,map_div₀,←rationalOdd_extend] at e
  rw[mul_div_assoc a P Q₀]
  simpa only [a,V,P,Q₀,γ,R₀,f₁,g,map_add,map_mul,map_div₀] using e
 have bd:rationalOdd (b*V)=rationalOdd (b*P/Q₀)+γ*M*R₀/g*ext A.P:=by
  have e:=congrArg ext b₀
  simp only[map_mul,map_add,map_div₀,←rationalOdd_extend] at e
  rw[mul_div_assoc b P Q₀]
  simpa only [b,V,P,Q₀,γ,M,R₀,g,map_add,map_mul,map_div₀] using e
 have pay:=alpha_leading_payer_order x aN Q₀n gn γN fN Rne Qn γ0 ad e i m sh pO' aD
 have hard:=alpha_leading_payer_order x aN Q₀n gn γN fN Rne Qn γ0 ad i i (m+2*(e-i))
   le_rfl (pO'.imp_right (by intro hp;clear * - hp;omega)) aD
 rw[show (m+2*(e-i)+1)/2=(m+1)/2+(e-i) by clear * - m e i; omega,
   show ord x Q₀-((m+1)/2+(e-i))-ord x a=ord x Q₀-(m+1)/2-ord x a-e+i by ring] at hard
 have payB (Pn:A.P≠0):=
  alpha_middle_payer_order x bN Q₀n MN gn γN Rne ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   pO' bD
 have factor:α+h=2*ord x f₁+ord x yf:=by
  rw[me] at abO
  unfold α h
  linarith only[abO]
 change 2*((m+1)/2)-2*i+4*alphaThreeCredit D x≤ord x (ext (nativeDeterminantValue p q r)) at kC
 have parity37:0 < m→α+e-i < m→(α+e-i-m)%2=0:=by
  intro pos low
  obtain ⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  change rationalDerivative (a*V)=0∨0≤ord x (rationalDerivative (a*V)) at aD
  have eq:ord x (a*V)=α+e-i-m:=by rw[ord_mul x aN vn,vo];unfold α;ring
  by_contra bad
  have odd:(α+e-i-m)%2=1:=by clear * - bad;omega
  have v:=rational_derivative_odd_order x (mul_ne_zero aN vn) (by rw[eq];exact odd)
  rcases aD with h|h
  ·exact v.1 h
  ·rw[v.2,eq] at h
   clear * - low h
   omega
 have pole66:e=1→i=0→α=1→∀ j:ℤ,h=4*j→2*j<m→m≤1:=by
  intro en iz ao j ho jm
  by_contra! large
  have hn:ord x b=1+4*j:=by unfold h at ho;clear * - en ho;omega
  obtain ⟨vn,vo⟩:=positive (by clear * - large;omega)
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have even:(2-m)%2=0:=by
   by_cases mx:m=2
   ·rw[mx];decide
   have hh:=parity37 (by clear * - large;omega) (by clear * - en iz ao mx large;omega)
   clear * - en iz ao hh;omega
  refine simple_zero_order66 x (m:=m) (j:=j) aN bN MN Rne vn Hnorm Hform ao hn
   (me.trans en) (by clear * - en iz vo;omega) ?_ jm even
  rcases cO with cz|cg
  ·exact .inl cz
  ·right
   change 3*(e-i)≤ord x cY at cg
   clear * - en iz cg;omega
 have pair72:e=1→i=0→∀ j:ℤ,ord x f₁=2*j→m≤α∨2*m≤h:=by
  intro en iz j oj
  by_contra! bad
  have pos:0<m:=by change 0≤α at a0;clear * - bad a0;omega
  obtain ⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have hn:ord x b=1+h:=by unfold h;clear * - en;omega
  have even:(α+1-m)%2=0:=by
   by_cases stop:α+1=m
   ·rw[stop,sub_self];decide
   have pa:=parity37 pos (by clear * - en iz bad stop;omega)
   clear * - en iz pa;omega
  have pair:α+h=4*j∨α+h=4*j+1:=by
   have bo2:ord x yf=0∨ord x yf=1:=bo _ yp
   clear * - factor oj bo2;omega
  refine paired_zero_order72 x (m:=m) (j:=j) (α:=α) (h:=h) aN bN MN Rne vn Hnorm Hform rfl hn
   (me.trans en) (by clear * - en iz vo;omega) ?_ bad.2 even pair
  rcases cO with cz|cg
  ·exact .inl cz
  ·right
   change 3*(e-i)≤ord x cY at cg
   clear * - en iz cg;omega
 have right41:=right_quartic_order41 x M R₀ T₀ MN Rne Tne e piBound me
  (by clear * - site;omega) Wn Wl To
 have sharp41:0< ord x g→m+i-e≤α+2*ord x (ext A.Q):=by
  intro gp
  let d:=ext (planeMap A.layer.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
  have loc:M*d^4=γ^4*yf+g^4:=by
   have l:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
   simpa only [M,d,γ,yf,g,map_mul,map_add,map_pow] using congrArg (fun w=> ext (planeMap w)) l
  have d0:=z0 A.layer.den
  have mpos:=z0 Ndom
  have unit:ord x d=0:=polar_den_unit41 x M γ yf d g MN γN yn dn gn loc mpos γ0 d0 (bo _ yp) gp
  have dq:rationalDerivative (M*f₁)= (ext A.Q)^2:=by
   dsimp only[M,f₁,NativeAlphaData.Q]
   rw[←map_mul,rationalDerivative_extend,←map_pow]
   rfl
  have mf0:0≤ ord x M+ord x f₁:=by
   have hy:ord x yf=0∨ord x yf=1:=bo _ yp
   have hb:0≤ ord x b:=z0 _
   have hm:0≤ ord x M:=mpos
   change 0≤ ord x a at a0
   clear * - abO hy hb hm a0
   omega
  by_cases mp:0< m
  ·obtain ⟨vn,vo⟩:=positive mp
   change V≠0 at vn
   change ord x V=e-i-m at vo
   have da:0≤ ord x (rationalDerivative (a*V)):=by
    rcases aD with h|h
    ·change rationalDerivative (a*V)=0 at h
     rw[h,general_ord_zero]
    exact h
   rw[Hform] at Hnorm
   have h:=polar_second_order41 x a b cY M γ R₀ T₀ Q₀ P V g yf d f₁ (ext A.Q)
    aN MN fN dn Qn ab loc qR Hnorm line dq a0 mpos γ0.ge (z0 _) (z0 _) d0 mf0 da vn
   rw[unit,vo] at h
   unfold α
   clear * - h
   omega
  ·have hq:0≤2*ord x (ext A.Q):=by
    have h:0≤ ord x (rationalDerivative (M*f₁)):=by
     by_cases h:rationalDerivative (M*f₁)=0
     ·rw[h,general_ord_zero]
     have low:=rational_derivative_lower_order x (mul_ne_zero MN fN) h
     rw[ord_mul _ MN fN] at low
     clear * - low mf0
     omega
    rw[dq,ord_pow _ Qn] at h
    exact h
   clear * - mp sh a0 hq
   omega
 refine ⟨e,m,piBound,⟨site,parity37,a0,bh,factor,qOrd,m0,mθ,?_,uC,bo _ yp,bo _ y1p,z0 _,f₂Ord,q₁Ord,
  polar.2,polar.1,pay,rfl,To,cb⟩,hard,right41,sharp41,me,payB,?_,pole66,pair72,?_⟩
 ·linarith only[kC]
 ·intro en
  have order:ord x M=1:=me.trans en
  have loc₀:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
  have loc₁:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  exact ⟨node_source_order x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
   (fun z=> gn (by dsimp only[g];rw[z,map_zero,map_zero])) loc₀ order,
   node_source_order x A.gamma A.gamma_ne B.den _ _ y1p g₁n loc₁ order⟩
 ·exact one_determinant48 s p q r qn p2 q2 r2 R T norm x y e m me m0 mθ positive

theorem native_alpha_companion_order_rows40 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  ∃ (e m piBound:ℤ),
   let a:=ord x (ext (planeMap (D.gj 2)))
   let h:=ord x (ext (planeMap (D.gj 1)))-e
   let g:=ord x (ext (planeMap A.G))
   let g₁:=ord x (ext (planeMap (A.secondG B)))
   let z:=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
   let y:=ord x (ext (planeMap A.Y))
   let i:=squarePolarAllowance D x
   let θ:=ord x (ext (planeMap q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
   let pole:=max 0 (-ord x (ext (A.secondPhi B)))
   AlphaCompanionOrderRows (ord x (ext A.layer.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (nativeShiftedQuotient s q r))) ρ (ord x (ext T)) θ g₁ z
    (ord x (ext B.next)) pole piBound (ord x (ext (planeMap B.den))) i e ∧
   ord x (ext A.layer.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤ord x (ext A.Q) ∧
   (-piBound-1+e≤4*ρ) ∧
   (0<g→m+i-e≤ a+2*ord x (ext A.Q)) ∧
   ord x (ext (planeMap Ndom))=e ∧
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ord x (ext A.P)) ∧
   (e=1→y=(if 0< g then 1 else 0)∧z=(if 0< g₁ then 1 else 0)) ∧
   (orderOneCredit D x=1→(a=0∨0< m)→m+1≤k+2*i):=by
 obtain ⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,_,_,boost⟩:=
  native_alpha_companion_order_rows66 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x
 exact ⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,boost⟩

theorem native_alpha_companion_order_rows {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  ∃ (e m piBound:ℤ),
   let a:=ord x (ext (planeMap (D.gj 2)))
   let h:=ord x (ext (planeMap (D.gj 1)))-e
   let g:=ord x (ext (planeMap A.G))
   let g₁:=ord x (ext (planeMap (A.secondG B)))
   let z:=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
   let y:=ord x (ext (planeMap A.Y))
   let i:=squarePolarAllowance D x
   let θ:=ord x (ext (planeMap q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
   let pole:=max 0 (-ord x (ext (A.secondPhi B)))
   AlphaCompanionOrderRows (ord x (ext A.layer.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (nativeShiftedQuotient s q r))) ρ (ord x (ext T)) θ g₁ z
    (ord x (ext B.next)) pole piBound (ord x (ext (planeMap B.den))) i e ∧
   ord x (ext (planeMap Ndom))=e ∧
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ord x (ext A.P)) ∧
   (e=1→y=(if 0< g then 1 else 0)∧z=(if 0< g₁ then 1 else 0)) ∧
   (orderOneCredit D x=1→a=0→m+1≤k+2*i):=by
 obtain ⟨e,m,piBound,rows,_,_,_,me,pay,node,boost⟩:=native_alpha_companion_order_rows40 A B p0 bn qn r
  p2 q2 r2 Rn Tn Φn norm width cap primitive x
 exact ⟨e,m,piBound,rows,me,pay,node,fun b z=> boost b (.inl z)⟩
theorem tiny_determinant6430 {D:KerD45Data} (s:KerD45Syzygy D)
  (p0:s.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Rn:R≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  (a:ord x (ext (planeMap (D.gj 2)))=3)
  (th:2≤ord x (ext (planeMap q)))
  (uo:0≤ord x (ext (nativeShiftedQuotient s q r)))
  (ro:0≤3+2*ord x (ext R)):
  2≤ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x:=by
 have cc:alphaThreeCredit D x=0:=by
  unfold alphaThreeCredit
  apply if_neg
  intro h
  obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp h
  have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
  have three:D.k j=3:=(Finset.mem_filter.mp hj).2
  have lead:=(B6407HighThreeProfile.order_three_fibre j three (primitive j)).2.2.2
  rw[ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective,lead] at a
  clear * - a;omega
 have kn:=(_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
 have un:=(_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
 have zn:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
 have an:=(_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
 have rn:=(_root_.map_ne_zero ext).mpr Rn
 have qn':=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have eq:=congrArg ext (native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm)
 simp only[map_add,map_mul,map_pow] at eq
 have h:=(ord_triangle_of_add x kn
  (mul_ne_zero (mul_ne_zero zn (pow_ne_zero 2 an)) (pow_ne_zero 4 rn))
  (mul_ne_zero qn' un) eq.symm).2.2
 rw[ord_mul x qn' un,ord_mul x (mul_ne_zero zn (pow_ne_zero 2 an)) (pow_ne_zero 4 rn),
  ord_mul x zn (pow_ne_zero 2 an),ord_pow x an,ord_pow x rn,extended_constant_order] at h
 omega
theorem native_alpha_nonzero_phi_places6430 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  let k:=ord x (ext (nativeDeterminantValue p q r))
  let u:=ord x (ext (nativeShiftedQuotient s q r))
  let pole:=max 0 (-ord x (ext (A.secondPhi B)))
  let i:=squarePolarAllowance D x
  let c:=alphaThreeCredit D x
  (A.P≠0 → -2*u+2*pole≤4*k+ord x (ext A.P)+ord x (ext B.next)+14*i-16*c) ∧
  (let a:=ord x (ext (planeMap (D.gj 2)));
   -u+2*pole+ord x (ext A.layer.next)-2*ord x (ext B.next)≤3*k+10*i-12*c+a-a%2) ∧
  (A.P=0 →
   let a:=ord x (ext (planeMap (D.gj 2)))
   let b:=orderOneCredit D x;
   -3*u+18*pole+max (4*b) (b+3*(a%2))≤18*k+4*a+6*ord x (ext B.next)+60*i-72*c):=by
 obtain ⟨e,m,piBound,data,_,pay,node,boost⟩:=native_alpha_companion_order_rows A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm width cap primitive x
 have phin:=(_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 q2 r2 norm)
 have ueq:=congrArg ext (A.shifted_eq r p2 q2 r2 norm)
 rw[map_mul,map_pow] at ueq
 have uord:=congrArg (ord x) ueq
 rw[ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 phin),ord_pow x phin] at uord
 refine ⟨?_,?_,?_⟩
 ·intro Pn
  have cross:=A.cross_eq B
  have Wn:ext (planeMap (A.cross B))≠0:=by
   intro z
   have aux:=congrArg ext cross
   simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
   exact (_root_.map_ne_zero ext).mpr Pn aux
  have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))):=by
   have h:=congrArg ext cross
   simp only[map_mul,map_pow] at h
   rw[h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
   rfl
  have pos:0≤ord x (ext (planeMap (A.cross B))):=by rw[extended_polynomial_order];positivity
  have h:=data.nonzero_cross _ _ pos order (pay Pn)
  try dsimp only
  linarith only[h]
 ·have fact:=data.second_factor
  have src:=data.second_source
  have h:=data.nonzero_cross_add6430 (by clear * - fact src uord; omega)
  try dsimp only
  linarith only[fact,h]
 ·intro Pzero
  obtain ⟨u,un,_,_,Gprop,Yprop,phiProp⟩:=A.cross_zero_proportional B Pzero
  have uN:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr un))
  have u0:ord x (ext (planeMap (C u)))=0:=extended_constant_order x u
  have Gn:ext (planeMap A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz _
   (fun z=> qn ((IsFractionRing.injective K[X] E) (by
    have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
    rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
  have Yn:ext (planeMap A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz _ (alphaY_separable A.layer.coprime).ne_zero)
  have gEq:ord x (ext (planeMap A.G))=ord x (ext (planeMap (A.secondG B))):=by
   rw[Gprop,map_mul,map_mul,ord_mul x uN Gn,u0,zero_add]
  have yEq:ord x (ext (planeMap A.Y))=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ uN) Yn,ord_pow x uN,u0,mul_zero,zero_add]
  have phiEq:ord x (ext (A.secondPhi B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,ord_mul x uN phin,u0,zero_add]
  have rel: -ord x (ext (nativeShiftedQuotient s q r)) ≤
    2*max 0 (-ord x (ext (A.secondPhi B)))-ord x (ext A.layer.next):=by clear * - uord phiEq; omega
  have g0:0≤ord x (ext (planeMap A.G)):=by rw[extended_polynomial_order];positivity
  have h:=data.zero_cross_add6430 (orderOneCredit D x) (one_allowance6430 D x) g0 gEq yEq node rel boost
   (by
    intro i0 m0 a3 h1 z1
    have f:=data.factor
    have so:=data.source
    have wr:=data.wronskian
    have pol:=data.polar_lower
    apply tiny_determinant6430 s p0 p q r qn p2 q2 r2 R T Rn norm primitive x a3<;>(clear * - f so wr pol i0 m0 a3 h1 z1 yEq gEq g0 uord phiEq; omega))
  try dsimp only
  linarith only[h]
