import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.FirstOrder41
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option linter.all false


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
theorem second_Q_degree (A:NativeAlphaData s p q R T) (bn:D.gj 1≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<508141):
  A.Q≠0∧spatialDegree A.Q=1048576+spatialDegree (rationalOdd A.layer.next):=by
 let M:=planeMap Ndom
 let lam:=planeMap (C (Ndom.coeff 1))
 let f:=A.layer.next
 let u:=rationalOdd f
 have un:u≠0:=A.nextOdd_ne
 have fn:f≠0:=A.layer.next_ne
 have ln:lam≠0:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 have eq:A.Q^2=lam*f+M*u^2:=by
  change rationalDerivative (M*f)=_
  rw[rationalDerivative_mul]
  change rationalDerivative (planeMap Ndom)*f+M*u^2=_
  rw[rationalDerivative_algebraMap,locator_structure.1]
 have ed:spatialDegree (lam*f)=spatialDegree f:=by
  rw[spatialDegree_mul ln fn]
  dsimp only[lam]
  rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add]
 have ud:spatialDegree (M*u^2)=2097152+2*spatialDegree u:=by
  rw[spatialDegree_mul Mn (pow_ne_zero _ un),spatialDegree_pow un]
  rw[spatialDegree_algebraMap,locator_degree]
  rfl
 have fcap:=native_beta_coefficient_degree bn
 have fa:nativeBetaCoefficient D=f^2*planeMap A.Y:=A.layer.factor
 have yn:planeMap A.Y≠0:=nz _ (alphaY_separable (c:=C A.eta) A.layer.coprime).ne_zero
 rw[fa,spatialDegree_mul (pow_ne_zero _ fn) yn,spatialDegree_pow fn,spatialDegree_algebraMap] at fcap
 have fmin:=A.odd_source_degree_lower bn
 change -((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree u at fmin
 have lo:=D.hWF_lo
 change 5242875≤ D.W_F+1 at lo
 change D.W_F+1-5242875+2*(D.n0+D.n1)<508141 at width
 have step:spatialDegree (lam*f)< spatialDegree (M*u^2):=by
  rw[ed,ud]
  omega
 have h:=spatialDegree_add_of_lt (mul_ne_zero ln fn) (mul_ne_zero Mn (pow_ne_zero _ un)) step
 have qn:A.Q≠0:=fun z=> h.1 (by rw[←eq,z,zero_pow (by decide)])
 have dd:=h.2
 rw[←eq,spatialDegree_pow qn,ud] at dd
 refine ⟨qn,?_⟩
 change spatialDegree A.Q=1048576+spatialDegree u
 omega
theorem second_G_degree (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<508141):
  A.secondG B≠0∧(A.secondG B).natDegree=524288+B.den.natDegree:=by
 obtain ⟨qn,eq⟩:=A.second_Q_degree bn width
 have e:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian
 have gn:A.secondG B≠0:=fun z=> qn (by rw[e,z,map_zero,zero_pow (by decide),mul_zero])
 have qd:=congrArg spatialDegree e
 rw[spatialDegree_mul B.next_ne (pow_ne_zero _ (nz _ gn)),
  spatialDegree_pow (nz _ gn),spatialDegree_algebraMap] at qd
 have od:=congrArg spatialDegree B.odd_eq
 rw[spatialDegree_mul B.next_ne (pow_ne_zero _ (nz _ B.den_ne)),
  spatialDegree_pow (nz _ B.den_ne),spatialDegree_algebraMap] at od
 exact ⟨gn,by omega⟩
theorem second_plane_degree_cap (A:NativeAlphaData s p q R T)
  (bn:D.gj 1≠0) (qn:q≠0) (Rn:R≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<508141):
  let a:ℤ:=(D.gj 2).natDegree
  let t:ℤ:=(D.W_F:ℤ)-5242874
  let d1:=spatialDegree A.layer.next
  let dy:ℤ:=A.layer.den.natDegree
  let fo:=spatialDegree (rationalOdd A.layer.next)
  let phi:=spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let e:=max 0 (spatialDegree (planeValue s)-wY)
  let x:=a+spatialDegree R+fo-d1-dy
  2*x≤ t-2∨4*x≤2*(a+t-phi)-e-7:=by
 let a:=planeMap (D.gj 2)
 let v:=planeValue s
 let v₀:=planeMap p/planeMap q
 let γ:=planeMap (C A.gamma)
 let G:=planeMap A.G
 let left:=rationalOdd (a*v)
 let right:=rationalOdd (a*v₀)
 let term:=γ*a*R/(A.layer.next*G)*A.Q
 have eq:left=right+term:=(A.plane_equations qn).2
 have sum:term=left+right:=by rw[eq,add_comm right term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have an:=nz _ D.g2_ne_zero
 have γn:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have gn:G≠0:=by
  have e:planeMap q=A.layer.next*G^2:=A.layer.wronskian
  intro z
  exact nz _ qn (by rw[e,z,zero_pow (by decide),mul_zero])
 obtain ⟨Qn,Qd⟩:=A.second_Q_degree bn width
 have tn:term≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn)
  (mul_ne_zero A.layer.next_ne gn)) Qn
 have dg:=A.G_degree bn qn q2 width
 have td:spatialDegree term=524288+((D.gj 2).natDegree:ℤ)+spatialDegree R+
   spatialDegree (rationalOdd A.layer.next)-spatialDegree A.layer.next-A.layer.den.natDegree:=by
  unfold term
  rw[spatialDegree_mul (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn)
   (mul_ne_zero A.layer.next_ne gn)) Qn,
   spatialDegree_div (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero A.layer.next_ne gn),
   spatialDegree_mul (mul_ne_zero γn an) Rn,spatialDegree_mul γn an,
   spatialDegree_mul A.layer.next_ne gn,Qd]
  dsimp only[γ,a,G]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,dg]
  push_cast
  ring
 have w:(wY:ℤ)=1048575:=by decide
 have On:rationalOdd (nativeBetaCoefficient D)≠0:=by
  rw[A.layer.odd_eq]
  exact mul_ne_zero A.layer.next_ne (pow_ne_zero 2 (nz _ A.layer.den_ne))
 have leftB (ln:left≠0):2*spatialDegree left≤(D.W_F:ℤ)-4*wY:=by
  have ld:left^2=planeMap ((D.Pj 2).comp (X^2)):=native_plane_coefficient_derivative s 2
  have h:=congrArg spatialDegree ld
  rw[spatialDegree_pow ln,spatialDegree_algebraMap,natDegree_comp_X_sq] at h
  have f:=D.two_mul_natDegree_Pj_le 2
  change 2*(D.Pj 2).natDegree≤ D.W_F-4*wY at f
  have wf:=D.hWF_lo
  change 5242875≤ D.W_F+1 at wf
  omega
 have p_nonzero (rn:right≠0):p≠0:=fun z=> rn (by
  unfold right v₀
  rw[z,map_zero,zero_div,mul_zero]
  exact alpha_odd_zero_of_flat general_derivative_zero)
 have rightB (rn:right≠0):
   2*spatialDegree right≤((D.gj 2).natDegree:ℤ)+p.natDegree-q.natDegree-1:=by
  have pN:=p_nonzero rn
  have d:=rationalOdd_spatial_cap (a*v₀) rn
  unfold v₀ at d
  rw[spatialDegree_mul an (div_ne_zero (nz _ pN) (nz _ qn)),
   spatialDegree_div (nz _ pN) (nz _ qn),spatialDegree_algebraMap,
   spatialDegree_algebraMap,spatialDegree_algebraMap] at d
  change 2*spatialDegree right+1≤((D.gj 2).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d
  omega
 have maxB:(left≠0∧spatialDegree term≤ spatialDegree left) ∨
   (right≠0∧spatialDegree term≤ spatialDegree right):=by
  by_cases lz:left=0
  ·have rn:right≠0:=fun z=> tn (by rw[sum,lz,z,zero_add])
   exact Or.inr ⟨rn,by rw[sum,lz,zero_add]⟩
  by_cases rz:right=0
  ·exact Or.inl ⟨lz,by rw[sum,rz,add_zero]⟩
  have h:=spatialDegree_add_le (sum ▸ tn)
  rw[←sum] at h
  exact (le_max_iff.mp h).elim (fun h=> Or.inl ⟨lz,h⟩) (fun h=> Or.inr ⟨rz,h⟩)
 rcases maxB with ⟨ln,h⟩|⟨rn,h⟩
 ·left
  have l:=leftB ln
  omega
 ·right
  have pc:=native_wronskian_cap_with_excess s 2 0 p (p_nonzero rn) p2
  change 2*(p.natDegree:ℤ)+max 0 (spatialDegree (planeValue s)-wY)≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at pc
  have qd:=native_nonsquare_q_degree bn q qn q2 width On
  have rb:=rightB rn
  omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)
namespace NativeAlphaData
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
noncomputable def terminalK (A:NativeAlphaData s p q R T):E:=
 A.layer.next*planeMap A.G*A.phi+(planeMap (C A.gamma))^2*planeMap (D.gj 2)*R^2
noncomputable def terminalCross (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):E:=
 planeMap (C A.gamma)*planeMap (A.cross B)
noncomputable def terminalD (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):E:=
 B.next*A.terminalCross B
noncomputable def terminalV (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):E:=
 A.terminalK/(A.terminalD B)^2
noncomputable def terminalZ (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):E:=
 planeMap (A.secondG B)/(A.terminalD B)^3
structure TerminalData (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (r:K[X]) where
 direction:E
 direction_ne:direction≠0
 R_eq:R=planeMap (A.secondG B)*direction
 T_eq:T=planeMap B.den*direction
 phi_eq:A.phi=A.terminalCross B*direction
 root_ne:A.terminalK≠0
 den_ne:A.terminalD B≠0
 secondG_ne:A.secondG B≠0
 cross_ne:A.cross B≠0
 det:nativeDeterminantValue p q r=A.terminalK^2
 E_eq:planeMap q*nativeShiftedQuotient s q r=(A.layer.next*planeMap A.G*A.phi)^2
 cross_eq:A.terminalCross B=planeMap A.G*planeMap B.den+planeMap (A.secondG B)*planeMap A.layer.den
 K_eq:A.terminalK=(planeMap (C A.gamma))^2*planeMap (D.gj 2)*(planeMap (A.secondG B))^2*direction^2+
  A.layer.next*planeMap A.G*A.terminalCross B*direction
 slope_eq:(D.f1.map planeMap).eval (planeValue s)=
  (planeMap (C A.gamma))^4*planeMap (D.gj 2)*(planeMap Ndom)^3*
   planeMap (alphaY (C A.eta) B.num B.den)*direction^4
noncomputable def TerminalData.S {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:TerminalData A B r):E:=nativeDeterminantValue p q r*data.direction
theorem native_terminal_data (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (zero:A.secondPhi B=0)
  (normal:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<508141):
  Nonempty (TerminalData A B r):=by
 obtain ⟨U,rr,tt,ph⟩:=A.common_companion_of_secondPhi_zero B zero
 have Un:U≠0:=fun e=> Tn (by rw[tt,e,mul_zero])
 have phiN:=A.phi_ne r p0 p2 q2 r2 normal
 have Pn:=A.cross_ne_of_secondPhi_zero B zero phiN
 have Wn:A.cross B≠0:=fun e=> Pn (by rw[A.cross_eq B,e,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have Dn:A.terminalD B≠0:=mul_ne_zero B.next_ne
  (mul_ne_zero (nz _ (C_ne_zero.mpr A.gamma_ne)) (nz _ Wn))
 have Gn:=(A.second_G_degree B bn width).1
 have qeq:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have eEq:planeMap q*nativeShiftedQuotient s q r=(A.layer.next*planeMap A.G*A.phi)^2:=by
  rw[A.shifted_eq r p2 q2 r2 normal]
  calc
   _=(A.layer.next*(planeMap A.G)^2)*(A.layer.next*A.phi^2):=
    congrArg (fun q0:E=> q0*(A.layer.next*A.phi^2)) qeq
   _=_:=by ring
 have gamma:(planeMap (C A.gamma))^4=planeMap (C (Ndom.coeff 1)):=by
  rw[←map_pow,←C_pow,A.gamma_eq]
 have pol:=native_shifted_main_polar_relation s p q r p2 q2 r2 R T normal
 have det:nativeDeterminantValue p q r=A.terminalK^2:=by
  unfold terminalK
  rw[add_pow_char _ _ 2,←eEq,mul_pow,mul_pow,←pow_mul,←pow_mul,gamma,pol]
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have Kn:A.terminalK≠0:=fun z=>
  native_determinant_nonzero s p q r p2 q2 r2 (by rw[det,z,zero_pow (by decide:(2:ℕ)≠0)])
 have cross:A.terminalCross B=planeMap A.G*planeMap B.den+planeMap (A.secondG B)*planeMap A.layer.den:=by
  unfold terminalCross
  simpa only [map_mul,map_add] using congrArg planeMap (A.cross_locator B)
 have Keq:A.terminalK=(planeMap (C A.gamma))^2*planeMap (D.gj 2)*(planeMap (A.secondG B))^2*U^2+
   A.layer.next*planeMap A.G*A.terminalCross B*U:=by
  unfold terminalK
  calc
   _=A.layer.next*planeMap A.G*(A.terminalCross B*U)+
     planeMap (C A.gamma)^2*planeMap (D.gj 2)*(planeMap (A.secondG B)*U)^2:=
    congrArg₂ (fun x y:E=> A.layer.next*planeMap A.G*x+
     planeMap (C A.gamma)^2*planeMap (D.gj 2)*y^2) ph rr
   _=_:=by ring
 let M:=planeMap Ndom
 let Y₁:=planeMap (alphaY (C A.eta) B.num B.den)
 let g:=planeMap (C A.gamma)
 have loc:M*(planeMap B.den)^4=g^4*Y₁+(planeMap (A.secondG B))^4:=by
  have h:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  simpa only [M,Y₁,g,map_mul,map_add,map_pow] using congrArg planeMap h
 have w:R^4+M*T^4=g^4*Y₁*U^4:=by
  calc
   _=(planeMap (A.secondG B)*U)^4+M*(planeMap B.den*U)^4:=
    congrArg₂ (fun x y:E=> x^4+M*y^4) rr tt
   _=_:=by
    linear_combination U^4*loc+((planeMap (A.secondG B))^4*U^4)*CharTwo.two_eq_zero (R:=E)
 have aN:planeMap (D.gj 2)≠0:=nz _ D.g2_ne_zero
 have h:=(div_eq_iff aN).mp normal
 have eq:(D.f1.map planeMap).eval (planeValue s)=
   g^4*planeMap (D.gj 2)*M^3*Y₁*U^4:=by
  calc
   _=(M^3*(R^4+M*T^4))*planeMap (D.gj 2):=by
    change _=(M^3*(R^4+M*T^4))*_
    rw[h]
    dsimp only[M]
    ring
   _=_:=by rw[w];ring
 exact ⟨⟨U,Un,rr,tt,ph,Kn,Dn,Gn,Wn,det,eEq,cross,Keq,eq⟩⟩
theorem TerminalData.resultant {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:TerminalData A B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  planeMap D.ResY=(planeMap (C A.gamma))^4*(planeMap Ndom)^11*planeMap (D.gj 2)*
   planeMap (alphaY (C A.eta) B.num B.den)*data.S^4:=by
 have d:(planeMap p)^2+planeMap q*planeMap r=
   (planeMap Ndom)^2*nativeDeterminantValue p q r:=by
  unfold nativeDeterminantValue
  rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
 exact mapped_native_terminal_factorization s (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom)
  (nativeDeterminantValue p q r) ((planeMap (C A.gamma))^4) (planeMap (alphaY (C A.eta) B.num B.den))
  data.direction (by rw[←map_pow,p2]) (by rw[←map_pow,q2]) (by rw[←map_pow,r2]) d data.slope_eq
theorem TerminalData.companion {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:TerminalData A B r):
  let V:=A.terminalV B
  let S:=data.S
  let row:=A.terminalD B
  let ratio:=A.terminalZ B
  let a:=(planeMap (C A.gamma))^2*planeMap (D.gj 2)
  let Y₁:=planeMap (alphaY (C A.eta) B.num B.den)
  V*S*Y₁+planeMap B.den*(row*V)^4=
   planeMap B.den*a*ratio^2*S^2/V+
    (planeMap (A.secondG B)/row)*S*Y₁*planeMap A.layer.den*B.next*V:=by
 exact B6407TerminalCompanion.identity A.terminalK (nativeDeterminantValue p q r) data.S
  (A.terminalD B) (A.terminalV B) (A.terminalZ B) (planeMap A.G) (planeMap (A.secondG B))
  (planeMap (alphaY (C A.eta) B.num B.den)) data.direction A.layer.next B.next
  (A.terminalCross B) ((planeMap (C A.gamma))^2*planeMap (D.gj 2))
  (planeMap A.layer.den) (planeMap B.den) data.root_ne data.den_ne data.det rfl rfl rfl rfl
  B.factor data.cross_eq data.K_eq
