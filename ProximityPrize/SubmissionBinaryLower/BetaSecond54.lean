import ProximityPrize.SubmissionBinaryLower.BetaKTwo43
set_option Elab.async false
/-! A second logarithmic derivative at a pole of the beta plane. -/
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom

private theorem second_square54 (a b c M s R d e V q U g:E)
  (dn:d≠0) (Mn:M≠0)
  (form:s=M*e^8+d^8)
  (f:g^4*(a*b/M)=U^2*s) (fq:q=U*d^4)
  (quartic:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8):
  ((g*e^2*d^2*(a*(V+M*R*e^2/d^2)))^2+s*q*(a*V))^2=
   ((g*e^2*d^2)^4*a^3*c+(g*e^2*d^2*a)^4*M^3*R^4)+(a*V*q*d^4)^2*s:=by
 have eq:g^4*a*b=M*U^2*s:=by
  field_simp [Mn] at f
  linear_combination f
 have corr:a*(V+M*R*e^2/d^2)^4=c+b*V^2+a*M^3*R^4:=by
  have frac:a*M^3*s*R^4/d^8=a*(M*R*e^2/d^2)^4+a*M^3*R^4:=by
   rw [form]
   field_simp [dn]
  rw [show (V+M*R*e^2/d^2)^4=V^4+(M*R*e^2/d^2)^4 from
   add_pow_char_pow V (M*R*e^2/d^2) 2 2,quartic,frac]
  linear_combination -(CharTwo.add_self_eq_zero (b*V^2)) - (CharTwo.add_self_eq_zero (a*M^3*R^4))
 rw [add_sq,(CharTwo.two_eq_zero:(2:E)=0),zero_mul,zero_mul,add_zero,fq]
 generalize V+M*R*e^2/d^2=W at corr ⊢
 linear_combination (g*e^2*d^2)^4*a^3 * corr +
  a^2*V^2*e^8*d^8 * eq+a^2*V^2*U^2*d^8*s * form +
  (a^2*V^2*U^2*d^8*s*M*e^8) * (CharTwo.two_eq_zero:(2:E)=0)

private theorem second_pole54 (x:K) (a b c M s R d e V q U g:E)
  (an:a≠0) (Mn:M≠0) (sn:s≠0) (Rn:R≠0) (dn:d≠0) (en:e≠0) (vn:V≠0) (qn:q≠0) (gn:g≠0)
  (form:s=M*e^8+d^8)
  (f:g^4*(a*b/M)=U^2*s) (fq:q=U*d^4)
  (quartic:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8)
  (α τ m:ℤ) (ha:ord x a=α) (hd:ord x d=τ) (hm:ord x V= -m)
  (hs:ord x s=1) (hM:ord x M=1) (hC:0≤ord x c) (he:ord x e=0) (hg:ord x g=0)
  (hq:ord x q=α+4*τ) (alo:5≤α) (lo:0≤α+3+4*ord x R)
  (hi:m≤4*τ) (gap:α+5≤m)
  (nd:∂ (a*V)≠0) (dz:ord x (∂ (a*V))=0):
  ∂ (s*q)≠0∧5≤ ord x (∂ (s*q)/(s*q)):=by
 let P:=g*e^2*d^2
 let W:=V+M*R*e^2/d^2
 let auxY:=(P*(a*W))^2+s*q*(a*V)
 have pn:P≠0:=mul_ne_zero (mul_ne_zero gn (pow_ne_zero _ en)) (pow_ne_zero _ dn)
 have pd:ord x P=2*τ:=by
  unfold P
  rw [ord_mul _ (mul_ne_zero gn (pow_ne_zero 2 en)) (pow_ne_zero 2 dn),ord_mul _ gn (pow_ne_zero 2 en),
    ord_pow _ en,ord_pow _ dn,he,hd,hg]
  norm_num
 have budget:auxY^2=0∨3*α+8*τ≤ord x (auxY^2):=by
  have eq:auxY^2=(P^4*a^3*c+(P*a)^4*M^3*R^4)+(a*V*q*d^4)^2*s:=
   second_square54 a b c M s R d e V q U g dn Mn form f fq quartic
  rw [eq]
  have one:P^4*a^3*c=0∨3*α+8*τ≤ord x (P^4*a^3*c):=by
   by_cases cn:c=0
   ·left;rw [cn,mul_zero]
   right
   rw [ord_mul _ (mul_ne_zero (pow_ne_zero 4 pn) (pow_ne_zero 3 an)) cn,
    ord_mul _ (pow_ne_zero 4 pn) (pow_ne_zero 3 an),ord_pow _ pn,ord_pow _ an]
   omega
  have two:3*α+8*τ≤ord x ((P*a)^4*M^3*R^4):=by
   rw [ord_mul _ (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero pn an)) (pow_ne_zero 3 Mn)) (pow_ne_zero 4 Rn),
    ord_mul _ (pow_ne_zero 4 (mul_ne_zero pn an)) (pow_ne_zero 3 Mn),ord_pow _ (mul_ne_zero pn an),
    ord_mul _ pn an,ord_pow _ Mn,ord_pow _ Rn]
   omega
  have three:3*α+8*τ≤ord x ((a*V*q*d^4)^2*s):=by
   have av:=mul_ne_zero an vn
   have avq:=mul_ne_zero av qn
   have avd:=mul_ne_zero avq (pow_ne_zero 4 dn)
   rw [ord_mul _ (pow_ne_zero 2 avd) sn,ord_pow _ avd,ord_mul _ avq (pow_ne_zero 4 dn),
    ord_mul _ av qn,ord_mul _ an vn,ord_pow _ dn]
   omega
  apply or_iff_not_imp_left.mpr
  intro ne
  have four:P^4*a^3*c+(P*a)^4*M^3*R^4=0∨3*α+8*τ≤ord x (P^4*a^3*c+(P*a)^4*M^3*R^4):=by
   apply or_iff_not_imp_left.mpr
   intro n
   simpa only [min_self] using general_ord_add_lower x n one (Or.inr two)
  simpa only [min_self] using general_ord_add_lower x ne four (Or.inr three)
 have low:∂ auxY=0∨α+4*τ+1<ord x (∂ auxY):=by
  apply or_iff_not_imp_left.mpr
  intro dy
  have yn:auxY≠0:=fun h=>dy (by rw [h,general_derivative_zero])
  have e:=budget.resolve_left (pow_ne_zero 2 yn)
  rw [ord_pow _ yn] at e
  have f:=rational_derivative_lower_order x yn dy
  omega
 have der:∂ auxY=∂ (s*q)*(a*V)+s*q*∂ (a*V):=by
  unfold auxY
  rw [rationalDerivative_add,rationalDerivative_square,zero_add,rationalDerivative_mul]
 let auxZ:=s*q
 have zn:auxZ≠0:=mul_ne_zero sn qn
 have zo:ord x auxZ=α+4*τ+1:=by rw [show auxZ=s*q from rfl,ord_mul _ sn qn,hs,hq];ring
 have cost:ord x (auxZ*∂ (a*V))=α+4*τ+1:=by rw [ord_mul _ zn nd,zo,dz,add_zero]
 have pZ:auxZ*∂ (a*V)≠0:=mul_ne_zero zn nd
 have eq:∂ (s*q)*(a*V)=∂ auxY+auxZ*∂ (a*V):=by
  rw [der,add_assoc,show auxZ=s*q from rfl,CharTwo.add_self_eq_zero,add_zero]
 have cap:∂ (s*q)*(a*V)≠0∧ord x (∂ (s*q)*(a*V))=α+4*τ+1:=by
  rw [eq]
  rcases low with h|h
  ·rw [h,zero_add]
   exact ⟨pZ,cost⟩
  by_cases n:∂ auxY=0
  ·rw [n,zero_add]
   exact ⟨pZ,cost⟩
  rw [add_comm]
  exact (ord_add_of_lt x pZ n (by omega)).imp_right (fun h=>h.trans cost)
 have dd:∂ (s*q)≠0:=fun h=>cap.1 (by rw [h,zero_mul])
 have eo:=cap.2
 rw [ord_mul _ dd (mul_ne_zero an vn),ord_mul _ an vn] at eo
 refine ⟨dd,?_⟩
 rw [ord_div _ dd zn]
 omega
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
private theorem nz54 (f:K[X]) (h:f≠0):planeMap f≠0:=
 fun v=> h ((IsFractionRing.injective K[X] E) (by simpa using v))
noncomputable def NativeFlatBetaData.Z54 (B:NativeFlatBetaData S p q r):E:=
 planeMap B.source*planeMap q
theorem NativeFlatBetaData.Z54ne (B:NativeFlatBetaData S p q r) (qn:q≠0):B.Z54≠0:=by
 have sn:B.source≠0:=by
  intro z
  have d:=B.degree_source
  rw [z,natDegree_zero] at d
  omega
 exact mul_ne_zero (nz54 _ sn) (nz54 _ qn)
noncomputable def NativeFlatBetaData.phi54 (B:NativeFlatBetaData S p q r) (x:L):ℤ:=
 if ∂ B.Z54=0 then 0 else ord x (ext (∂ B.Z54/B.Z54))
theorem NativeFlatBetaData.Zord54 (B:NativeFlatBetaData S p q r) (qn:q≠0) (x:L):
 ord x (ext B.Z54)=((B.source.map jK).rootMultiplicity x:ℤ)+(q.map jK).rootMultiplicity x:=by
 have h:=B.Z54ne qn
 unfold Z54 at h ⊢
 rw [map_mul,ord_mul _ ((_root_.map_ne_zero ext).mpr (left_ne_zero_of_mul h))
   ((_root_.map_ne_zero ext).mpr (nz54 _ qn)),extend_algebraMap,extend_algebraMap,ord_algebraMap,ord_algebraMap]
theorem NativeFlatBetaData.low54 (B:NativeFlatBetaData S p q r) (qn:q≠0) (x:L):
 -((((B.source.map jK).rootMultiplicity x:ℤ)+(q.map jK).rootMultiplicity x)%2)≤B.phi54 x:=by
 unfold phi54
 split_ifs with dl
 ·omega
 have b:=(_root_.map_ne_zero ext).mpr (B.Z54ne qn)
 have h:=terminal_log_lower x b (by rw [rationalDerivative_extend];exact (_root_.map_ne_zero ext).mpr dl)
 rw [B.Zord54 qn,rationalDerivative_extend,←map_div₀] at h
 exact h
theorem NativeFlatBetaData.sum54 (B:NativeFlatBetaData S p q r) (qn:q≠0) (s:Finset L)
 (support:∀ x∉s,ord x (ext B.Z54)=0):
 (∑ x∈s,B.phi54 x)≤0:=by
 by_cases dl:∂ B.Z54=0
 ·simp [phi54,dl]
 simpa only [phi54,ite_eq_right dl] using log_base_sum41 _ (B.Z54ne qn) dl s support
theorem NativeFlatBetaData.second54 (B:NativeFlatBetaData S p q r) (x:K) (lift:K[X])
 (qn:q≠0) (ms:Ndom.rootMultiplicity x=1)
 (a τ m:ℤ) (ha:((D.gj 2).rootMultiplicity x:ℤ)=a)
 (hd:(B.d.rootMultiplicity x:ℤ)=τ) (hm: -ord x (planeValue S+planeMap lift)=m)
 (hs:(B.source.rootMultiplicity x:ℤ)=1)
 (hq:(q.rootMultiplicity x:ℤ)=a+4*τ) (alo:5≤a) (lo:0≤a+3+4*ord x B.R)
 (hd0:8≤τ) (hi:m≤4*τ) (gap:a+5≤m):
 (D.f0.map (evalRingHom x)).coeff 4=0∨5≤B.phi54 (jK x):=by
 let V:=planeValue S
 have vp:ord x (V+planeMap lift)<0:=by unfold V;omega
 have nv:V+planeMap lift≠0:=by
  intro h
  rw [h] at vp
  have z:ord x (0:E)=0:=by rw [←map_zero planeMap,ord_algebraMap,rootMultiplicity_zero,Nat.cast_zero]
  omega
 have vn:V≠0∧ord x V= -m:=by
  have eq:V+planeMap lift+planeMap lift=V:=by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  by_cases ln:planeMap lift=0
  ·rw [ln,add_zero] at nv hm
   exact ⟨nv,by unfold V;omega⟩
  have u:0≤ord x (planeMap lift):=by rw [ord_algebraMap];positivity
  have h:=ord_add_of_lt x nv ln (lt_of_lt_of_le vp u)
  rw [eq] at h
  exact ⟨h.1,by unfold V at *;omega⟩
 have mn:Ndom≠0:=fun h=> locator_structure.2.1 (by rw [h,coeff_zero])
 have sn:B.source≠0:=fun h=>by rw [h,rootMultiplicity_zero,Nat.cast_zero] at hs;omega
 have ez:=beta_source_root_classification _ _ _ _ _ locator_structure.2.1
  B.coprime B.source_form B.source_derivative x
 have ev:=(ez.1 ((rootMultiplicity_pos B.d_ne).mp (by omega))).1
 obtain ⟨g,gc,_⟩:=B.rootK_form
 have gn:g≠0:=fun h=> locator_structure.2.1 (by rw [←gc,h,zero_pow (by decide)])
 apply or_iff_not_imp_left.mpr
 intro cn
 have ph:D.f0.coeff 4=(D.Pj 2).comp (Polynomial.X^2):=D.f0_coeff_even 2
 rw [coeff_map,ph] at cn
 change ((D.Pj 2).comp (Polynomial.X^2)).eval x≠0 at cn
 have ne:∂ (planeMap (D.gj 2)*planeValue S)≠0:=by
  rw [native_plane_coefficient_derivative]
  exact nz54 _ (fun h=>cn (by rw [h,eval_zero]))
 have oe:ord x (∂ (planeMap (D.gj 2)*planeValue S))=0:=by
  rw [native_plane_coefficient_derivative,ord_algebraMap,rootMultiplicity_eq_zero cn,Nat.cast_zero]
 have frm:(planeMap (C g))^4*(planeMap (D.gj 2)*planeMap (D.gj 1)/planeMap Ndom)=
   (rationalOdd (nativeBetaCoefficient D)/(planeMap B.e)^4)^2*planeMap B.source:=by
  rw [←map_pow,←C_pow,gc,←map_mul]
  exact B.coefficient_form
 have mv:ord x (planeMap Ndom)=1:=by rw [ord_algebraMap,ms,Nat.cast_one]
 have se:ord x (planeMap B.source)=1:=by rwa [ord_algebraMap]
 have ex:ord x (planeMap B.e)=0:=by rw [ord_algebraMap,rootMultiplicity_eq_zero ev,Nat.cast_zero]
 have ge:ord x (planeMap (C g))=0:=by rw [ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have ve:ord x (planeMap (D.gj 0))≥0:=by rw [ord_algebraMap];positivity
 have f:=second_pole54 x (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0))
  (planeMap Ndom) (planeMap B.source) B.R (planeMap B.d) (planeMap B.e) (planeValue S)
  (planeMap q) (rationalOdd (nativeBetaCoefficient D)/(planeMap B.e)^4) (planeMap (C g))
  (nz54 _ D.g2_ne_zero) (nz54 _ mn) (nz54 _ sn) B.R_ne (nz54 _ B.d_ne) (nz54 _ B.e_ne)
  vn.1 (nz54 _ qn) (nz54 _ (C_ne_zero.mpr gn))
  (by simpa only [map_add,map_mul,map_pow] using congrArg planeMap B.source_form)
  frm B.wronskian_form B.quartic_value a τ m
  ((ord_algebraMap ..).trans ha) ((ord_algebraMap ..).trans hd) vn.2 se mv ve ex ge
  ((ord_algebraMap ..).trans hq) alo lo hi gap ne oe
 change ∂ B.Z54≠0∧5≤ord x (∂ B.Z54/B.Z54) at f
 rw [phi54,ite_eq_right f.1,ord_extend _ _ _ (div_ne_zero f.1 (B.Z54ne qn))]
 exact f.2
