import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayers6407
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.PureInfinity65
open Polynomial B6401Params B6407Table4Common B6407Table4NonK
open B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "ι" => planeMap
local notation "δ" => rationalDerivative
local notation "d" => spatialDegree
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem nz (p:K[X]) (pn:p≠0):ι p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem plus {a b:E} (bn:b≠0) (h:d a<d b):
  a+b≠0 ∧ d (a+b)=d b:=by
 by_cases az:a=0
 ·simpa only[az,zero_add] using And.intro bn (rfl:d b=d b)
 exact spatialDegree_add_of_lt az bn h

private theorem smallPlus (a b:E) (l:ℤ) (az:0≤l) (ha:d a≤l) (hb:d b≤l):d (a+b)≤l:=by
 by_cases h:a+b=0
 ·rw[h,show d (0:E)=0 by simp[spatialDegree]]
  exact az
 exact (spatialDegree_add_le h).trans (max_le ha hb)

private theorem smallMul (a b:E) (l:ℤ) (z:0≤l) (ha:d a+d b≤l):d (a*b)≤l:=by
 by_cases h:a=0
 ·rw[h,zero_mul,show d (0:E)=0 by simp[spatialDegree]]
  exact z
 by_cases u:b=0
 ·rw[u,mul_zero,show d (0:E)=0 by simp[spatialDegree]]
  exact z
 rwa[spatialDegree_mul h u]

private theorem trunc (lam:E) (eq:lam=ι (C (Ndom.coeff 1))):
  ∃ L:E,L≠0 ∧ d L=1048576 ∧ d (δ L)≤0 ∧ ι Ndom=L^2+lam*ι X:=by
 obtain ⟨c₀,c₁,ν,_,form,_,_,mn,md,_,_,_⟩:=Ndom_decomp
 have he:Ndom.coeff 1=c₀:=C_injective (locator_structure.1.symm.trans md)
 let μ:K:=(frobeniusEquiv K 2).symm c₁
 have hh:μ^2=c₁:=frobeniusEquiv_symm_pow_p _ _ _
 let L:E:=(ι ν)^2+ι (C μ)*ι X
 have ff:ι Ndom=L^2+lam*ι X:=by
  rw[eq,he,form]
  dsimp only[L]
  rw[add_pow_char _ _ 2,mul_pow,←map_pow planeMap (C μ),←C_pow,hh]
  simp only[map_add,map_mul,map_pow]
  ring
 have high:d (ι Ndom)=2097152:=by rw[spatialDegree_algebraMap,locator_degree];rfl
 have lo:d (lam*ι X)=1:=by
  rw[eq,spatialDegree_mul (nz _ (C_ne_zero.mpr locator_structure.2.1)) (nz _ X_ne_zero),
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,natDegree_X]
  norm_num
 have ep:=plus (nz _ mn) (show d (lam*ι X)<d (ι Ndom) by omega)
 have lr:lam*ι X+ι Ndom=L^2:=by rw[ff,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 rw[lr] at ep
 have ln:L≠0:=fun h=>ep.1 (by rw[h,zero_pow (by decide)])
 rw[spatialDegree_pow ln] at ep
 refine ⟨L,ln,by omega,?_,ff⟩
 dsimp only[L]
 rw[rationalDerivative_add,rationalDerivative_square,rationalDerivative_mul,
  rationalDerivative_algebraMap,rationalDerivative_algebraMap,derivative_C,derivative_X,
  map_zero,map_one,zero_mul,mul_one,zero_add,zero_add,spatialDegree_algebraMap,natDegree_C]
 simp

private theorem at_infinity (A B C₀ V M R:E) (a t k:ℤ)
  (an:A≠0) (bn:B≠0) (mn:M≠0) (rn:R≠0) (ad:d A=a) (md:d M=2097152)
  (bc:d B≤2097150+t) (cc:d C₀≤4194300+t) (rd:k=a+2*d R)
  (ac:0≤a) (ah:a≤52000) (th:t≤267000) (kl: -45000≤k) (kh:k≤12000)
  (form:C₀=A*V^4+B*V^2+A*M^3*R^4):
  V≠0 ∧ 4*d V=6291456+2*k-2*a:=by
 have nn:=mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn)
 have high:d (A*M^3*R^4)=6291456+2*k-a:=by
  rw[spatialDegree_mul (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn),
   spatialDegree_mul an (pow_ne_zero 3 mn),spatialDegree_pow mn,spatialDegree_pow rn]
  omega
 have vn:V≠0:=by
  intro h
  rw[h,zero_pow (by decide),zero_pow (by decide),mul_zero,mul_zero,zero_add,zero_add] at form
  rw[form] at cc
  omega
 have left:d (A*V^4)=a+4*d V:=by rw[spatialDegree_mul an (pow_ne_zero 4 vn),spatialDegree_pow vn,ad];rfl
 have middle:d (B*V^2)≤2097150+t+2*d V:=by
  rw[spatialDegree_mul bn (pow_ne_zero 2 vn),spatialDegree_pow vn]
  omega
 refine ⟨vn,?_⟩
 rcases lt_trichotomy (4*d V) (6291456+2*k-2*a) with h|h|h
 ·have lo:=smallPlus (A*V^4) (B*V^2) (6291456+2*k-a-1) (by omega) (by omega) (by omega)
  have u:=(plus nn (show d (A*V^4+B*V^2)<d (A*M^3*R^4) by omega)).2
  rw[form] at cc
  omega
 ·exact h
 ·have lo:=smallPlus (B*V^2) (A*M^3*R^4) (a+4*d V-1) (by omega) (by omega) (by omega)
  have u:=(plus (mul_ne_zero an (pow_ne_zero 4 vn))
   (show d (B*V^2+A*M^3*R^4)<d (A*V^4) by omega)).2
  rw[form,add_assoc,add_comm (A*V^4)] at cc
  omega
/-- The derivative of the product with the leading coefficient cannot be
small when the two Wronskian summands have different degrees. -/
private theorem first (A P V H C₀:E) (a t k:ℤ)
  (an:A≠0) (pn:P≠0) (vn:V≠0)
  (ad:d A=a) (pd:d P=2097152+k) (vd:1519000≤d V)
  (cc:d C₀≤4194300+t) (h0:d H≤5242874+t)
  (th:t≤267000) (tl:190000≤t) (ah:a≤52000) (kl: -45000≤k) (al:0≤a)
  (wr:P^2*V=A*H+C₀*δ (A*V)):
  δ (A*V)≠0 ∧ 4+2*k+d V-t≤d (δ (A*V)):=by
 have high:d (P^2*V)=4194304+2*k+d V:=by
  rw[spatialDegree_mul (pow_ne_zero 2 pn) vn,spatialDegree_pow pn];omega
 have low:=smallMul A H (a+5242874+t) (by omega) (by omega)
 have nn:δ (A*V)≠0:=by
  intro h
  rw[h,mul_zero,add_zero] at wr
  rw[wr] at high
  omega
 have f:=smallMul C₀ (δ (A*V)) (4194300+t+max 0 (d (δ (A*V)))) (by omega) (by omega)
 have e:=spatialDegree_add_le (wr ▸ mul_ne_zero (pow_ne_zero 2 pn) vn)
 rw[←wr] at e
 refine ⟨nn,?_⟩
 omega

private theorem high_derivative (U Q M W L g lam:E) (a k:ℤ)
  (un:U≠0) (qn:Q≠0) (ln:L≠0) (du:δ U≠0)
  (ud:1519000≤d U) (qd:0≤d Q) (qh:d Q≤163000)
  (dd:1162000≤d (δ U)) (dh:d (δ U)≤1316000)
  (wd:d W=a+k) (ah:a≤52000) (kh:k≤12000)
  (ld:d L=1048576) (sd:d (δ L)≤0) (md:δ M=lam) (lc:d lam=0)
  (small:d (M*W+Q*U)≤2162000)
  (flat:δ W=0) (gd:δ g=0)
  (pq:δ Q≠0→0≤d (δ Q)):
  let B:=g*U^2+L*(M*W+Q*U)
  δ B≠0 ∧ 1048576+d (δ U)≤d (δ B):=by
 intro B
 have main:δ Q*U+Q*δ U≠0 ∧ d (δ U)≤d (δ Q*U+Q*δ U):=by
  have qq:=mul_ne_zero qn du
  have eq:=spatialDegree_mul qn du
  by_cases q0:δ Q=0
  ·rw[q0,zero_mul,zero_add]
   exact ⟨qq,by omega⟩
  have positive:=pq q0
  have he:=spatialDegree_mul q0 un
  have v:=plus (mul_ne_zero q0 un) (show d (Q*δ U)<d (δ Q*U) by omega)
  rw[add_comm]
  exact ⟨v.1,by omega⟩
 have lo:=smallMul lam W 65000 (by omega) (by omega)
 have e:=plus main.1 (show d (lam*W)<d (δ Q*U+Q*δ U) by omega)
 have hw:=spatialDegree_mul ln e.1
 have small':=smallMul (δ L) (M*W+Q*U) 2162000 (by omega) (by omega)
 have v:=plus (mul_ne_zero ln e.1)
  (show d (δ L*(M*W+Q*U))<d (L*(lam*W+(δ Q*U+Q*δ U))) by omega)
 unfold B
 rw[rationalDerivative_add,rationalDerivative_mul,gd,rationalDerivative_square,zero_mul,mul_zero,zero_add,zero_add,
  rationalDerivative_mul,rationalDerivative_add,rationalDerivative_mul,md,flat,mul_zero,add_zero,
  rationalDerivative_mul]
 exact ⟨v.1,by omega⟩

private theorem last (U Q M W L g lam A C₀:E) (a t k v:ℤ)
  (un:U≠0) (qn:Q≠0) (ln:L≠0) (du:δ U≠0)
  (ud:1519000≤d U) (qd:0≤d Q) (qh:d Q≤163000)
  (dd:4+2*k+v-t≤d (δ U)) (dh:d (δ U)≤1316000)
  (wd:d W=a+k) (ah:a≤52000) (kh:k≤12000) (kl: -45000≤k)
  (ld:d L=1048576) (sd:d (δ L)≤0) (md:δ M=lam) (lc:d lam=0)
  (small:d (M*W+Q*U)=2097152+k+a)
  (flat:δ W=0) (gd:δ g=0)
  (pq:δ Q≠0→0≤d (δ Q))
  (ad:d A=a) (ac:0≤a) (an:A≠0) (cc:d C₀≤4194300+t)
  (th:t≤267000) (tl:190000≤t) (vd:1519000≤v) (ve:4*v=6291456+2*k-2*a)
  (sq:(g*U^2+L*(M*W+Q*U))^2=lam*A^3*C₀+lam*ι X*(M*W+Q*U)^2):
  1048576≤3*t+4*a-5*k:=by
 let B:=g*U^2+L*(M*W+Q*U)
 obtain ⟨dn,dh'⟩:=high_derivative U Q M W L g lam a k un qn ln du ud qd qh
  (by omega) dh wd ah kh ld sd md lc (by omega) flat gd pq
 have bn:B≠0:=by
  intro h
  apply dn
  change δ B=0
  rw[h,show (0:E)=0^2 by simp,rationalDerivative_square]
  simp
 have derived:=rational_derivative_spatial_degree_le B dn
 have l:=smallMul lam (A^3) (3*a) (by omega) (by rw[spatialDegree_pow an];omega)
 have ll:=smallMul (lam*A^3) C₀ (3*a+4194300+t) (by omega) (by omega)
 have lx:=smallMul lam (ι X) 1 (by omega)
  (by rw[spatialDegree_algebraMap,natDegree_X];omega)
 have hi:d ((M*W+Q*U)^2)≤2*(2097152+k+a):=by
  rw[pow_two]
  exact smallMul _ _ _ (by omega) (by omega)
 have rr:=smallMul (lam*ι X) ((M*W+Q*U)^2) (3*a+4194300+t) (by omega) (by omega)
 have res:=smallPlus _ _ (3*a+4194300+t) (by omega) ll rr
 rw[←sq,spatialDegree_pow bn] at res
 change 1048576+d (δ U)≤d (δ B) at dh'
 omega


private theorem folded (A B C₀ V M R Q W L g lam:E)
  (ff:M=L^2+lam*ι X) (gl:g^2=lam) (form:C₀=A*V^4+B*V^2+A*M^3*R^4)
  (w:W^2=A^4*lam*R^4) (q:Q^2*M=lam*(A*B)):
  (g*(A*V)^2+L*(M*W+Q*(A*V)))^2=
    lam*A^3*C₀+lam*ι X*(M*W+Q*(A*V))^2:=by
 have l:L^2=M+lam*ι X:=by rw[ff,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have aux:M*(M*W+Q*(A*V))^2=lam*A^3*(B*V^2+A*M^3*R^4):=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,w]
  linear_combination (A*V)^2*q
 rw[add_pow_char _ _ 2,mul_pow,gl,mul_pow L,l,add_mul,aux,form]
 ring

/-- An extra degree constraint from the even part of the pure quartic.
The large derivative comes from the Wronskian with the constant term. -/
theorem bound {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]}
  (data:NativePureSquareData s p q r) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (a t k:ℤ) (ad:((D.gj 2).natDegree:ℤ)=a) (td:(D.W_F:ℤ)-5242874=t) (kd:d data.rootK=k)
  (ah:a≤52000) (tl:190000≤t) (th:t≤267000) (kl: -45000≤k) (kh:k≤12000):
  1048576≤3*t+4*a-5*k:=by
 let A:=ι (D.gj 2)
 let B:=ι (D.gj 1)
 let C₀:=ι (D.gj 0)
 let M:=ι Ndom
 let P:=ι p
 let Q:=ι q
 let V:=planeValue s
 let U:=A*V
 let W:=A*data.rootK
 let lam:=ι (C (Ndom.coeff 1))
 have ac:0≤a:=by omega
 have an:A≠0:=nz _ D.g2_ne_zero
 have mn:M≠0:=nz _ (fun h=>by have e:=locator_degree;rw[h,natDegree_zero] at e;omega)
 have md:d M=2097152:=by dsimp only[M];rw[spatialDegree_algebraMap,locator_degree];rfl
 have mm:δ M=lam:=by dsimp only[M,lam];rw[rationalDerivative_algebraMap,locator_structure.1]
 have ld:d lam=0:=by dsimp only[lam];rw[spatialDegree_algebraMap,natDegree_C];rfl
 have Ad:d A=a:=by dsimp only[A];rw[spatialDegree_algebraMap,ad]
 have bc:d B≤2097150+t:=by
  dsimp only[B];rw[spatialDegree_algebraMap]
  have f:=D.natDegree_gj_le 1
  change (D.gj 1).natDegree≤D.W_F+1-3145725 at f
  omega
 have cc:d C₀≤4194300+t:=by
  dsimp only[C₀];rw[spatialDegree_algebraMap]
  have f:=D.natDegree_gj_le 0
  change (D.gj 0).natDegree≤D.W_F+1-1048575 at f
  omega
 have Qn:Q≠0:=nz _ qn
 have qd:0≤d Q:=by dsimp only[Q];rw[spatialDegree_algebraMap];positivity
 have qh:d Q≤163000:=by
  have h:=data.q_degree bn qn
  dsimp only[B] at bc
  dsimp only[Q]
  rw[spatialDegree_algebraMap] at bc ⊢
  omega
 obtain ⟨γ,hγ,kform⟩:=data.root_form
 let G:=ι (C γ)
 have gn:G≠0:=nz _ (C_ne_zero.mpr (fun z=>locator_structure.2.1 (by rw[←hγ,z,zero_pow (by decide)])))
 have ge:G^4=lam:=by dsimp only[G,lam];rw[←map_pow,←C_pow,hγ]
 have rd:k=a+2*d data.R:=by
  change data.rootK=A*(G*data.R)^2 at kform
  rw[←kd,kform,spatialDegree_mul an (pow_ne_zero _ (mul_ne_zero gn data.R_ne)),
    spatialDegree_pow (mul_ne_zero gn data.R_ne),spatialDegree_mul gn data.R_ne,Ad,
    show d G=0 by dsimp only[G];rw[spatialDegree_algebraMap,natDegree_C];rfl]
  ring
 obtain ⟨vn,ve⟩:=at_infinity A B C₀ V M data.R a t k an (nz _ bn) mn data.R_ne Ad md
   bc cc rd ac ah th kl kh data.quartic
 have vd:1519000≤d V:=by omega
 have un:U≠0:=mul_ne_zero an vn
 have ud:d U=a+d V:=by dsimp only[U];rw[spatialDegree_mul an vn,Ad]
 have wd:d W=a+k:=by dsimp only[W];rw[spatialDegree_mul an data.rootK_ne,Ad,kd]
 have pEq:P=M*data.rootK+Q*V:=by
  have h:P^2+Q*(Q*V^2)=M^2*data.rootK^2:=by
   have e:=data.det
   rw[data.centre] at e
   exact e
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp (show P^2=(M*data.rootK+Q*V)^2 from ?_)).elim id
   (fun e=>e.trans (CharTwo.neg_eq _))
  rw[add_pow_char _ _ 2,mul_pow,mul_pow]
  linear_combination h-Q^2*V^2*CharTwo.two_eq_zero (R:=E)
 have high:=spatialDegree_mul mn data.rootK_ne
 have low:=spatialDegree_mul Qn vn
 have pp:=plus (mul_ne_zero mn data.rootK_ne) (show d (Q*V)<d (M*data.rootK) by omega)
 rw[add_comm,←pEq] at pp
 have pd:d P=2097152+k:=by omega
 have hr:d (ι ((D.Pj 0).comp (X^2)))≤5242874+t:=by
  rw[spatialDegree_algebraMap,natDegree_comp_X_sq]
  have z:=D.two_mul_natDegree_Pj_le 0
  change 2*(D.Pj 0).natDegree≤D.W_F-0 at z
  omega
 have wr:P^2*V=A*ι ((D.Pj 0).comp (X^2))+C₀*δ U:=by
  have h:=native_plane_wronskian_product s 2 0
  rw[←p2,map_pow,map_add,map_mul,map_mul] at h
  dsimp only[U,A]
  rw[native_plane_coefficient_derivative s 2]
  exact h
 obtain ⟨du,dd⟩:=first A P V _ C₀ a t k an pp.1 vn Ad pd vd cc hr th tl ah kl ac wr
 have dh:d (δ U)≤1316000:=by
  dsimp only[U,A]
  rw[native_plane_coefficient_derivative s 2,spatialDegree_algebraMap,natDegree_comp_X_sq]
  have z:=D.two_mul_natDegree_Pj_le 2
  change 2*(D.Pj 2).natDegree≤D.W_F-4194300 at z
  omega
 have sum:d (M*W+Q*U)=2097152+k+a:=by
  rw[show M*W+Q*U=P*A by rw[pEq];unfold W U;ring,spatialDegree_mul pp.1 an,pd,Ad]
 have ws:W=(A*(G*data.R))^2:=by
  change data.rootK=A*(G*data.R)^2 at kform
  dsimp only[W];rw[kform];ring
 have flat:δ W=0:=by rw[ws,rationalDerivative_square]
 have prod:Q^2*M=lam*(A*B):=by
  have h:=data.q_form
  unfold nativeBetaCoefficient at h
  rw[map_mul] at h
  change Q^2=lam*(A*B/M) at h
  rw[h,mul_assoc,div_mul_cancel₀ _ mn]
 obtain ⟨L,ln,Ld,Ls,ff⟩:=trunc lam rfl
 have pq:δ Q≠0→0≤d (δ Q):=by
  intro _
  dsimp only[Q];rw[rationalDerivative_algebraMap,spatialDegree_algebraMap];positivity
 apply last U Q M W L (G^2) lam A C₀ a t k (d V) un Qn ln du (by omega) qd qh dd dh wd ah kh
  kl Ld Ls mm ld sum flat (rationalDerivative_square _) pq Ad ac an cc th tl vd ve
 apply folded A B C₀ V M data.R Q W L _ lam ff (by rw[←pow_mul];exact ge) data.quartic _ prod
 rw[ws,←ge]
 ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.PureInfinity65
