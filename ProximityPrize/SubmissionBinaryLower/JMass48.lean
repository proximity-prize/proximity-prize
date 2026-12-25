import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Jet
set_option linter.all false


set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6422Locator
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
theorem vanishing_between_powers (h:K[X]) (j i:ℕ)
  (hi:0 < i) (hlt:i<2^j):(h^(2^j)).coeff i=0:=by
 have eq:h = ∑ n∈h.support,monomial n (h.coeff n):=h.sum_monomial_eq.symm
 rw[eq,sum_pow_char_pow,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro n _
 have ne:n*2^j≠i:=by
  by_cases z:n=0
  ·simpa [z] using hi.ne
  have:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero z)
  omega
 rw[monomial_pow,coeff_monomial]
 simp[Ne.symm ne]
private theorem low_degree (f low high:K[X]) (j:ℕ) (hj:j≤19)
  (spec:allCoeffs f) (lin:IsLinearized f)
  (small:0<low.natDegree∧low.natDegree<2^(j+2))
  (split:f=low+high^(2^(j+2))):low.natDegree=2^(j+1):=by
 have hc (i:ℕ) (hi:0 < i) (hlt:i<2^(j+2)):f.coeff i=low.coeff i:=by
  rw[split,coeff_add,vanishing_between_powers _ _ _ hi hlt,add_zero]
 apply le_antisymm
 ·have nz:f.coeff low.natDegree≠0:=by
   rw[hc _ small.1 small.2]
   exact leadingCoeff_ne_zero.mpr (fun z => small.1.ne' (by rw[z,natDegree_zero]))
  obtain ⟨n,hn⟩:=lin _ nz
  have ht:=small.2
  rw[hn] at ht ⊢
  have hle:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp ht
  exact Nat.pow_le_pow_right (by decide) (by omega)
 ·have nz:=spec (j+1) (by omega)
  rw[hc _ (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega))] at nz
  exact le_natDegree_of_ne_zero nz
theorem native_locator_exact_split (j:ℕ) (hj:j≤19):∃ low high:K[X],
  low.natDegree=2^(j+1)∧high.derivative.natDegree≤0∧Ndom=low+high^(2^(j+2)):=by
 obtain ⟨low,high,lo,hi,d,split⟩:=native_locator_power_split (j+2) (by omega)
 have lin:IsLinearized Ndom:=Eq.mp (congrArg IsLinearized subDomPoly_21)
  (subDomPoly_linearized_and_coeff1 21 le_rfl).1
 exact ⟨low,high,low_degree Ndom low high j hj locator_coeff_ne lin ⟨lo,hi⟩ split,d,split⟩
private theorem source_exact (j:ℕ) (M low high a e source:K[X]) (en:e≠0)
  (ld:low.natDegree=2^(j+1)) (split:M=low+high^(2^(j+2)))
  (eq:source=M*e^(2^(j+2))+a^(2^(j+2))) :
  source.natDegree=max (2^(j+1)+2^(j+2)*e.natDegree)
   (2^(j+2)*(a+high*e).natDegree):=by
 let u:=low*e^(2^(j+2))
 let v:=(a+high*e)^(2^(j+2))
 have lt:(2:ℕ)^(j+1)<2^(j+2):=Nat.pow_lt_pow_right (by decide) (by omega)
 have pos:0<(2:ℕ)^(j+1):=by positivity
 have ln:low≠0:=fun z => pos.ne (by rw[← ld,z,natDegree_zero])
 have du:u.natDegree=2^(j+1)+2^(j+2)*e.natDegree:=by
  unfold u
  rw[natDegree_mul ln (pow_ne_zero _ en),natDegree_pow,ld]
 have dv:v.natDegree=2^(j+2)*(a+high*e).natDegree:=natDegree_pow _ _
 have form:source=u+v:=by
  rw[eq,split]
  unfold u v
  rw[add_pow_char_pow _ _ 2 (j+2),mul_pow]
  ring
 have diff:u.natDegree≠v.natDegree:=by
  intro h
  have he:=congrArg (fun n:ℕ => n%(2^(j+2))) h
  rw[du,dv,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,Nat.mul_mod_right] at he
  exact pos.ne' he
 rw[form,← du,← dv]
 rcases lt_or_gt_of_ne diff with h|h
 ·rw[natDegree_add_eq_right_of_natDegree_lt h,max_eq_right h.le]
 ·rw[natDegree_add_eq_left_of_natDegree_lt h,max_eq_left h.le]
namespace NativeAlphaData
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem locator_height_le_6422 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<508141)
  (j:ℕ) (a e:K[X]) (gd:A.secondG B=a ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j)) :
  j≤19:=by
 have dg:=(A.second_G_degree B bn width).2
 rw[gd,ed,natDegree_pow,natDegree_pow] at dg
 have hf:2^j*(a.natDegree-e.natDegree)=524288:=by
  rw[Nat.mul_sub,dg]
  omega
 have bound:(2:ℕ)^j≤2^19 :=
  Nat.le_of_dvd (by decide:0<524288) ⟨_,hf.symm⟩
 exact (Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp bound
theorem locator_degree_exact_6422 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (a e:K[X]) (gd:A.secondG B=a ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (low high:K[X]) (ld:low.natDegree=2^(j+1)) (split:Ndom=low+high^(2^(j+2))) :
  (alphaY (C A.eta) B.num B.den).natDegree =
   max (2*2^j+4*B.den.natDegree) (2^(j+2)*(a+high*e).natDegree):=by
 let H:=(2:ℕ) ^ j
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have en:e≠0:=fun z => B.den_ne (by rw[ed,z,zero_pow (by positivity)])
 have Y_ne:Y₁≠0:=(alphaY_separable (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have powEq:(2:ℕ) ^ (j+2)=H*4:=by
  unfold H
  rw[pow_add]
  rfl
 have eq:source=Ndom*e ^ (2 ^ (j+2))+a ^ (2 ^ (j+2)):=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← powEq] at loc
  linear_combination -loc-(a ^ (2 ^ (j+2)))*CharTwo.two_eq_zero (R:=K[X])
 have deg:=source_exact j Ndom low high a e source en ld split eq
 have de:2^(j+1)+2^(j+2)*e.natDegree=2*2^j+4*B.den.natDegree:=by
  rw[ed,natDegree_pow,pow_succ,powEq]
  unfold H
  ring
 rw[sd,de] at deg
 exact deg
end NativeAlphaData
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 500000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
theorem one_le_allowance_6436 {D:KerD45Data} (x:L) :
  orderOneCredit D x ≤ squarePolarAllowance D x:=by
 unfold orderOneCredit squarePolarAllowance
 by_cases h:x∈orderOneSites D
 ·obtain ⟨i,hi,hx⟩:=Finset.mem_map.mp h
  have hki:D.k i=1:=(Finset.mem_filter.mp hi).2
  rw[ite_eq_left h,ite_eq_left]
  exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,hx⟩
 ·rw[ite_eq_right h]
  split<;>decide
theorem extended_constant_zero_6436 (x:L) (P:K[X]) (d:P.natDegree=0) :
  ord x (ext (planeMap P))=0:=by
 rw[extended_polynomial_order]
 have h:=(sum_rootMultiplicity_le_natDegree (W:=P.map jK) {x}).trans natDegree_map_le
 rw[Finset.sum_singleton,d] at h
 omega
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
def Mass (G U:K[X]) (sites:Finset L):ℤ :=
 ∑ x∈sites,if 0<ord x (ext (planeMap G)) then ord x (ext (planeMap U)) else 0
def Witness (S:Source K) (B:ℕ):Prop :=
 ∃ (r:ℕ),0< r∧∃ q:L[X],q≠0∧q.natDegree<(B+1)*r ∧
  ∀ x:L,(S.J.map jK).eval x=0 → (S.U.map jK).eval x=0 → r≤ q.rootMultiplicity x
variable {S:Source K} {P D:ℕ} {h l p:K[X]}
theorem Frame.witness (f:Frame S P D h l p) {B:ℕ} (a:Cut S B) :
  Witness S B:=by
 obtain ⟨r,rp,q,qn,qd,eq⟩:=a
 have ne:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 refine ⟨r,rp,q.map jK,ne,natDegree_map_le.trans_lt qd,?_⟩
 intro x hx hy
 have en:(S.e.map jK).eval x≠0:=by
  intro z
  obtain ⟨u,v,w⟩:=f.red
  have wz:=congrArg (fun A:K[X] => (A.map jK).eval x) w
  simp[hx,z] at wz
 exact (le_rootMultiplicity_iff ne).mpr (Universal.mul S r q eq jK x hx hy en)
theorem Frame.single {xs ys:List BF64}
  (f:Frame S P D (linear emb xs) (linear emb ys) p)
  (dx:S.e.natDegree=0) (dp:p.natDegree=0)
  (inj:∀ x:L,leval ((jK).comp emb) ys x=0 → leval ((jK).comp emb) xs x=0 → x=0) :
  Witness S 1:=by
 let common (x:L):=(S.J.map jK).eval x=0∧(S.U.map jK).eval x=0
 by_cases hn:∃ x:L,common x
 ·obtain ⟨x,hx⟩:=hn
  obtain ⟨q,dq,_,_,hv,hu⟩:=normalize f dx
  obtain ⟨b,hb⟩:=natDegree_eq_zero.mp (show q.natDegree=0 by omega)
  rw[←hb] at hv hu
  have unit (y:L) (hy:common y):IsUnit (S.e.eval₂ jK y):=by
   obtain ⟨d,hd⟩:=natDegree_eq_zero.mp dx
   have nd:d≠0:=by intro z;apply f.en; rw[←hd,z,map_zero]
   rw[←hd,eval₂_C]
   exact (isUnit_iff_ne_zero.mpr nd).map jK
  have value (y:L) (hy:common y) :
    leval ((jK).comp emb) ys y= -jK b ^ P∧leval ((jK).comp emb) xs y= -jK b:=by
   have jz:S.J.eval₂ jK y=0:=by rw[←eval_map];exact hy.1
   have uz:S.U.eval₂ jK y=0:=by rw[←eval_map];exact hy.2
   have a:=hu L jK y 0 (by simp) jz uz (unit y hy)
   have c:=hv L jK y 0 (by simp) jz uz (unit y hy)
   simp only[add_zero,map_add,map_pow,eval₂RingHom] at a c
   constructor
   ·apply eq_neg_of_add_eq_zero_left
    rw[←linear_eval]
    simpa using a
   ·apply eq_neg_of_add_eq_zero_left
    rw[←linear_eval]
    simpa using c
  have pn:(Polynomial.X:L[X])-C x≠0:=X_sub_C_ne_zero _
  refine ⟨1,by decide,Polynomial.X-C x,pn,by rw[natDegree_X_sub_C];decide,?_⟩
  intro y jy uy
  have a:=value x hx
  have b':=value y ⟨jy,uy⟩
  have zero:x+y=0:=by
   apply inj
   ·rw[ladd,a.1,b'.1,CharTwo.add_self_eq_zero]
   rw[ladd,a.2,b'.2,CharTwo.add_self_eq_zero]
  have eq:y=x:=by
   have e:=eq_neg_of_add_eq_zero_left (by rw[add_comm];exact zero:y+x=0)
   simpa only [CharTwo.neg_eq] using e
  rw[eq,le_rootMultiplicity_iff pn,pow_one]
 refine ⟨1,by decide,1,one_ne_zero,by rw[natDegree_one];decide,?_⟩
 exact fun x hx hy => (hn ⟨x,hx,hy⟩).elim
theorem Frame.bound (f:Frame S P D h l p) (j:ℕ) (U:K[X])
  (ys:U.Separable) (γ:K) (eq:S.U=C γ*U) {B:ℕ} (w:Witness S B)
  (sites:Finset L):Mass (S.J^(2^j)) U sites≤(B:ℤ):=by
 obtain ⟨r,rp,q,qn,qd,cut⟩:=w
 have cap:(r:ℤ)*Mass (S.J^(2^j)) U sites≤(q.natDegree:ℤ):=by
  unfold Mass
  rw[Finset.mul_sum]
  apply le_trans (b := ∑ x∈sites,((q.rootMultiplicity x):ℤ))
  ·apply Finset.sum_le_sum
   intro x _
   rw[extended_polynomial_order,extended_polynomial_order]
   split
   ·next pos =>
     have pos':0<((S.J ^ (2^j)).map jK).rootMultiplicity x:=by omega
     have hr:(((S.J ^ (2^j)).map jK).eval x)=0 :=
      (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
       (pow_ne_zero _ f.jn))).mp pos'
     rw[Polynomial.map_pow,eval_pow] at hr
     have jz:(S.J.map jK).eval x=0:=by
      by_contra ne
      exact (pow_ne_zero _ ne) hr
     by_cases hy:0<(U.map jK).rootMultiplicity x
     ·have yz:(U.map jK).eval x=0 :=
       (rootMultiplicity_pos (ys.map (f:=jK)).ne_zero).mp hy
      have up:=cut x jz (by simp[eq,yz])
      have yp:=rootMultiplicity_le_one_of_separable (ys.map (f:=jK)) x
      rw[show (U.map jK).rootMultiplicity x=1 by omega]
      simpa using (Int.ofNat_le.mpr up)
     rw[show (U.map jK).rootMultiplicity x=0 by omega]
     simp
   simp
  ·exact_mod_cast sum_rootMultiplicity_le_natDegree (W:=q) sites
 have upper:(q.natDegree:ℤ)<((B:ℤ)+1)*r:=by exact_mod_cast qd
 by_contra! h
 have h1:(B:ℤ)+1≤Mass (S.J^(2^j)) U sites:=by omega
 linarith only[cap,upper,mul_le_mul_of_nonneg_left h1 (show 0≤(r:ℤ) by omega)]
end
section
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem scaleSeparable64 {F:Type*} [Field F] {u:F[X]} {g:F}
   (h:u.Separable) (gn:g≠0) : (C g*u).Separable:=by
 apply Separable.of_mul_right (f:=C (g⁻¹))
 rw[←mul_assoc,←map_mul,inv_mul_cancel₀ gn,map_one,one_mul]
 exact h
set_option maxHeartbeats 2600000 in
theorem prepareExact66 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L)
  (lo hi:List BF64) (D0:ℕ) (hD:2^j*D0=524288)
  (ld:(linear emb lo).natDegree=2^(j+1))
  (split:Ndom=linear emb lo+(linear emb hi)^(2^(j+2))) :
  let U:=alphaY (C A.eta) B.num B.den
  ∃ (S:Source K) (a:K[X]),
   Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a ∧
   S.J=J ∧ S.U=C (A.gamma^4)*U ∧
   S.U.natDegree=U.natDegree∧S.U.Separable∧B.den.natDegree=2^j*S.e.natDegree ∧
   ∀ M:ℕ,Witness S M → Mass (A.secondG B) U sites≤(M:ℤ):=by
 intro U
 let a:=J+linear emb hi*e
 let g:=A.gamma^4
 let V:=C g*U
 let S:Source K:=⟨e,J,V,2^(j+2)⟩
 have ys:U.Separable:=alphaY_separable (c:=C A.eta) B.coprime
 have gn:g≠0:=pow_ne_zero _ A.gamma_ne
 have un:V≠0:=mul_ne_zero (C_ne_zero.mpr gn) ys.ne_zero
 have vd:V.natDegree=U.natDegree:=natDegree_C_mul gn
 have de:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 have jd:J.natDegree=e.natDegree+D0:=by
  apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^j by positivity)
  rw[num,Nat.mul_add,hD,de,Nat.add_comm]
 have red:IsCoprime J e:=by
  have rr:=A.second_G_reduced B
  rw[gd,ed] at rr
  exact (IsCoprime.pow_iff (by positivity) (by positivity)).mp rr
 have loc:V=Ndom*e^(2^(j+2))+J^(2^(j+2)):=by
  have loc:Ndom*B.den ^ 4=(C A.gamma)^4*U+(A.secondG B)^4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,show (2:ℕ)^j*4=2^(j+2) by rw[pow_add];rfl] at loc
  unfold V g
  rw[map_pow]
  linear_combination -loc-J ^ (2 ^ (j+2))*CharTwo.two_eq_zero (R:=K[X])
 have redU:IsCoprime V (e^(2^(j+2))):=by
  have r:IsCoprime (J^(2^(j+2))) (e^(2^(j+2))):=red.pow
  obtain ⟨u,v,eq⟩:=r
  refine ⟨u,v-u*Ndom,?_⟩
  rw[loc]
  linear_combination eq
 have ej:J=linear emb hi*e+a:=by
  unfold a
  linear_combination -(linear emb hi*e)*CharTwo.two_eq_zero (R:=K[X])
 have eu:V=linear emb lo*e^(2^(j+2))+a^(2^(j+2)):=by
  unfold a
  rw[loc,split,add_pow_char_pow _ _ 2,mul_pow]
  ring
 have du:V.natDegree=max (2^(j+2)*e.natDegree+2^(j+2)/2) (2^(j+2)*a.natDegree):=by
  have dx:=A.locator_degree_exact_6422 B j J e gd ed (linear emb lo) (linear emb hi) ld split
  rw[vd]
  change (alphaY (C A.eta) B.num B.den).natDegree=_
  rw[dx,de,show (2:ℕ)^(j+2)=2^j*4 by rw[pow_add];rfl,
   show (2:ℕ)^j*4/2=2*2^j by omega,show 2^j*4*e.natDegree=4*(2^j*e.natDegree) by ring,
   Nat.add_comm]
 have frame:Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a :=
  ⟨rfl,⟨j+2,rfl⟩,jn,en,un,red,redU,add_linear _ _,add_linear _ _,ej,eu,jd,du⟩
 have fresh:V.Separable:=scaleSeparable64 ys gn
 refine ⟨S,a,frame,rfl,rfl,vd,fresh,de,?_⟩
 intro M hm
 rw[gd]
 exact frame.bound j U ys g rfl hm sites
theorem prepareFresh64 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L)
  (lo hi:List BF64) (D0:ℕ) (hD:2^j*D0=524288)
  (ld:(linear emb lo).natDegree=2^(j+1))
  (split:Ndom=linear emb lo+(linear emb hi)^(2^(j+2))) :
  let U:=alphaY (C A.eta) B.num B.den
  ∃ (S:Source K) (a:K[X]),
   Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a ∧
   S.U.natDegree=U.natDegree∧S.U.Separable∧B.den.natDegree=2^j*S.e.natDegree ∧
   ∀ M:ℕ,Witness S M → Mass (A.secondG B) U sites≤(M:ℤ):=by
 intro U
 obtain ⟨S,a,f,_,_,dy,sep,de,bound⟩:=
   prepareExact66 A B j J e jn en gd ed num sites lo hi D0 hD ld split
 exact ⟨S,a,f,dy,sep,de,bound⟩
theorem prepare (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L)
  (lo hi:List BF64) (D0:ℕ) (hD:2^j*D0=524288)
  (ld:(linear emb lo).natDegree=2^(j+1))
  (split:Ndom=linear emb lo+(linear emb hi)^(2^(j+2))) :
  let U:=alphaY (C A.eta) B.num B.den
  ∃ (S:Source K) (a:K[X]),
   Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a ∧
   S.U.natDegree=U.natDegree∧B.den.natDegree=2^j*S.e.natDegree ∧
   ∀ M:ℕ,Witness S M → Mass (A.secondG B) U sites≤(M:ℤ):=by
 intro U
 obtain ⟨S,a,h,d,_,v,m⟩:=prepareFresh64 A B j J e jn en gd ed num sites lo hi D0 hD ld split
 exact ⟨S,a,h,d,v,m⟩
end
section
structure Caps (H z y m:ℤ):Prop where
 level32:H=32→y≤15104→3*m≤17408+y
 level64:H=64→y≤7808→3*m≤8448+y
 level128:H=128→(y≤4096∧100*m≤43000+59*y)∨4352≤ y
 level256:H=256 →
  (y=512∧z=0∧m≤1)∨(y=1024∧z=0∧m≤128) ∨
  (y=1536∧z=256∧m≤480)∨(y=2048∧m≤880) ∨
  (y=2560∧z=512∧m≤1600)∨3072≤ y
 level512:H=512 →
  (y=1024∧z=0∧m≤1)∨(y=2048∧z=0∧m≤256)∨3072≤ y
 level1024:H=1024→(y=2048∧z=0∧m≤1)∨4096≤ y
 pow:1024< H→2048≤ H
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem caps (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 constructor
 ·intro hh
  have h5:j=5:=pow_eq _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have shape:=f.top
  intro h
  have:=bound _ (f.witness (f.cap32 (by omega)))
  omega
 ·intro hh
  have h6:j=6:=pow_eq _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have shape:=f.top
  intro h
  have:=bound _ (f.witness (f.cap64 (by omega)))
  omega
 ·intro hh
  have h7:j=7:=pow_eq _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have shape:=f.top
  by_cases h:S.U.natDegree≤4096
  ·have:=bound _ (f.witness (cap128 emb f h))
   exact Or.inl (by omega)
  exact Or.inr (by omega)
 ·intro hh
  have h8:j=8:=pow_eq _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (linear_degree emb low8 9 (by decide) (by decide +kernel)) split8
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have shape:=f.top
  by_cases h:S.U.natDegree=512
  ·have:=bound _ (f.single (by omega) (by omega) (inject8 _))
   exact Or.inl (by omega)
  right
  by_cases h1:S.U.natDegree=1024
  ·have:=bound _ (f.witness (rank81 emb f (by omega) (by omega)))
   exact Or.inl (by omega)
  right
  by_cases h2:S.U.natDegree=1536
  ·obtain ⟨de,cut⟩:=cap256a emb f h2
   have:=bound _ (f.witness cut)
   exact Or.inl (by omega)
  right
  by_cases h3:S.U.natDegree=2048
  ·have:=bound _ (f.witness (cap256b emb f h3))
   exact Or.inl (by omega)
  right
  by_cases h4:S.U.natDegree=2560
  ·obtain ⟨de,cut⟩:=cap256c emb f h4
   have:=bound _ (f.witness cut)
   exact Or.inl (by omega)
  exact Or.inr (by omega)
 ·intro hh
  have h9:j=9:=pow_eq _ 9 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
   (by decide) (linear_degree emb low9 10 (by decide) (by decide +kernel)) split9
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have shape:=f.top
  by_cases h:S.U.natDegree=1024
  ·have:=bound _ (f.single (by omega) (by omega) (inject9 _))
   exact Or.inl (by omega)
  right
  by_cases h1:S.U.natDegree=2048
  ·have:=bound _ (f.witness (rank91 emb f (by omega) (by omega)))
   exact Or.inl (by omega)
  exact Or.inr (by omega)
 ·intro hh
  have h10:j=10:=pow_eq _ 10 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 10 J e jn en gd ed num sites low10 high10 512
   (by decide) (linear_degree emb low10 11 (by decide) (by decide +kernel)) split10
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have shape:=f.top
  by_cases h:S.U.natDegree=2048
  ·have:=bound _ (f.single (by omega) (by omega) (inject10 _))
   exact Or.inl (by omega)
  exact Or.inr (by omega)
 ·intro hi
  have jj:11≤ j:=by
   by_contra! h
   have up:(2:ℕ)^j≤1024:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j≤10 by omega)
   omega
  exact_mod_cast (show 2048≤(2:ℕ)^j from Nat.pow_le_pow_right (by decide:0<(2:ℕ)) jj)
end
section
section NewGrid
variable {F:Type} [Field F] {S:Source F} {a b p:F[X]}
private theorem short46 (f:Frame S 256 8192 a b p)
  (dd:S.e.natDegree≤32) (dt:S.U.natDegree=256*S.e.natDegree+128):
  Cut S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤64:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 3 31 0 127 51 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem long46 (f:Frame S 256 8192 a b p)
  (lt:7808< S.U.natDegree)
  (upper:8*S.U.natDegree<65536+64*S.e.natDegree)
  (dt:S.U.natDegree=256*p.natDegree):
  Cut S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 let T:=S.U.natDegree-256*S.e.natDegree
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤63:=by omega
 have low:256≤ T:=by unfold T;omega
 have high:T≤7936:=by unfold T;omega
 have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
 obtain ⟨u,v⟩:=f.axes rfl step cc
 apply grid u v (flat S) 1 1 0 192 3 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
   simp only[hj,hj',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem cap64_46 (f:Frame S 256 8192 a b p)
  (upper:8*S.U.natDegree<65536+64*S.e.natDegree):
  S.U.natDegree≤8320∧Cut S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 refine ⟨by omega,?_⟩
 by_cases sm:S.U.natDegree≤7808
 ·exact f.cap64 sm
 by_cases dt:S.U.natDegree=256*S.e.natDegree+128
 ·exact short46 f (by omega) dt
 exact long46 f (by omega) upper (by omega)
private theorem cap128_46 (f:Frame S 512 4096 a b p)
  (dt:S.U.natDegree=4352):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤16:=by omega
 have step:S.U.natDegree=512*S.e.natDegree+256:=by omega
 obtain ⟨u,v⟩:=f.axes rfl step cc
 apply grid u v (flat S) 1 3 0 127 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem cap32_50 (f:Frame S 128 16384 a b p) (y:S.U.natDegree≤15744):
  Cut S ((17408+S.U.natDegree)/3):=by
 by_cases sm:S.U.natDegree≤15104
 ·exact f.cap32 sm
 have t:=f.top
 have j:=f.jd
 exact f.smallSquare (S.e.natDegree+123) (3*(S.e.natDegree+123)) _
  (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
private theorem short50 (f:Frame S 256 8192 a b p)
  (dd:S.e.natDegree≤33) (dt:S.U.natDegree=256*S.e.natDegree+128):
  Cut S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤66:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 7 63 0 127 111 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem long50 (f:Frame S 256 8192 a b p)
  (dt:S.U.natDegree=8448) (lo:2≤S.e.natDegree):
  Cut S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 let T:=S.U.natDegree-256*S.e.natDegree
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤65:=by omega
 have low:256≤ T:=by unfold T;omega
 have high:T≤7936:=by unfold T;omega
 have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
 obtain ⟨u,v⟩:=f.axes rfl step cc
 apply grid u v (flat S) 1 1 0 198 3 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
   simp only[hj,hj',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem cap64_50 (f:Frame S 256 8192 a b p)
  (small:67*S.U.natDegree<548864+16*(64*S.e.natDegree)):
  S.U.natDegree≤8576∧Cut S ((8448+S.U.natDegree)/3):=by
 have t:=f.top
 refine ⟨by omega,?_⟩
 by_cases upper:8*S.U.natDegree<65536+64*S.e.natDegree
 ·exact (cap64_46 f upper).2
 by_cases dt:S.U.natDegree=256*S.e.natDegree+128
 ·exact short50 f (by omega) dt
 exact long50 f (by omega) (by omega)
end NewGrid
structure Caps46 (H z y m:ℤ):Prop extends Caps H z y m where
 level64_46:H=64→(y≤8320∧3*m≤8448+y)∨65536+z≤8*y
 level128_46:H=128→(y≤4352∧100*m≤43000+59*y)∨4608≤ y
 level32_50:H=32→(y≤15744∧3*m≤17408+y)∨15808≤ y
 level64_50:H=64→(y≤8576∧3*m≤8448+y)∨548864+16*z≤67*y
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq46 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem caps46 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps46 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 refine ⟨caps A B j J e jn en gd ed num sites,?_,?_,?_,?_⟩
 ·intro hh
  have h6:j=6:=pow_eq46 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  by_cases large:65536+B.den.natDegree≤8*U.natDegree
  ·exact .inr (by omega)
  obtain ⟨upper,cut⟩:=cap64_46 f (by omega)
  have:=bound _ (f.witness cut)
  exact .inl (by omega)
 ·intro hh
  have h7:j=7:=pow_eq46 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases h:S.U.natDegree≤4096
  ·have:=bound _ (f.witness (cap128 emb f h))
   exact .inl (by omega)
  by_cases h1:S.U.natDegree=4352
  ·have:=bound _ (f.witness (cap128_46 f h1))
   exact .inl (by omega)
  exact .inr (by omega)
 ·intro hh
  have h5:j=5:=pow_eq46 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤15744
  ·have:=bound _ (f.witness (cap32_50 f sm))
   exact .inl (by omega)
  exact .inr (by omega)
 ·intro hh
  have h6:j=6:=pow_eq46 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  by_cases large:548864+16*B.den.natDegree≤67*U.natDegree
  ·exact .inr (by omega)
  obtain ⟨upper,cut⟩:=cap64_50 f (by omega)
  have:=bound _ (f.witness cut)
  exact .inl (by omega)
end
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section NewGrid
variable {F:Type} [Field F] {S:Source F} {a b p:F[X]}
variable [CharP F 2] (η:BF64 →+* F)
local notation "Lo" => (linear η low7)
local notation "Hi" => (linear η high7)
def Limit48 (y:ℕ):=if y≤2048 then (4100+y)/5 else (500+3*y)/5
private theorem axis256
  (f:Frame S 512 4096 a b p)
  (lo:1024< S.U.natDegree) (hi:S.U.natDegree≤3328)
  (dt:S.U.natDegree=512*S.e.natDegree+256):
  Cut S (Limit48 S.U.natDegree):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤12:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 4 6 0 162 27 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·unfold Limit48
  split<;>omega
 ·decide
private theorem axis512
  (f:Frame S 512 4096 a b p)
  (lo:1024< S.U.natDegree) (hi:S.U.natDegree≤3072)
  (dt:S.U.natDegree=512*S.e.natDegree+512):
  Cut S (Limit48 S.U.natDegree):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤11:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 4 4 0 323 22 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·unfold Limit48
  split<;>omega
 ·decide
private theorem axis1024
  (f:Frame S 512 4096 a b p)
  (lo:1024< S.U.natDegree) (hi:S.U.natDegree≤2048)
  (dt:S.U.natDegree=512*S.e.natDegree+1024):
  Cut S (Limit48 S.U.natDegree):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤6:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 5 3 0 690 23 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·unfold Limit48
  split<;>omega
 ·decide
private theorem axis1536
  (f:Frame S 512 4096 a b p)
  (lo:1024< S.U.natDegree) (hi:S.U.natDegree≤3072)
  (dt:S.U.natDegree=512*S.e.natDegree+1536):
  Cut S (Limit48 S.U.natDegree):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤9:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 2 5 0 306 17 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·unfold Limit48
  split<;>omega
 ·decide
private theorem axis2560
  (f:Frame S 512 4096 a b p)
  (lo:1024< S.U.natDegree) (hi:S.U.natDegree≤3072)
  (dt:S.U.natDegree=512*S.e.natDegree+2560):
  Cut S (Limit48 S.U.natDegree):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤7:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 2 4 0 196 14 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·unfold Limit48
  split<;>omega
 ·decide
private theorem axis3072
  (f:Frame S 512 4096 a b p)
  (lo:1024< S.U.natDegree) (hi:S.U.natDegree≤3072)
  (dt:S.U.natDegree=512*S.e.natDegree+3072):
  Cut S (Limit48 S.U.natDegree):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤6:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 2 3 0 132 11 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·unfold Limit48
  split<;>omega
 ·decide
private theorem axis1024top
  (f:Frame S 512 4096 a b p)
  (lo:2048< S.U.natDegree) (hi:S.U.natDegree≤3072)
  (dt:S.U.natDegree=512*S.e.natDegree+1024):
  Cut S (Limit48 S.U.natDegree):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤10:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 2 3 0 220 11 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·unfold Limit48
  split<;>omega
 ·decide
private theorem axis2048d0
  (f:Frame S 512 4096 Hi Lo p)
  (ed:S.e.natDegree=0)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):
  Cut S (Limit48 S.U.natDegree):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤4:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=extra7_2048 η f rfl cc (by omega) dt
 by_cases sm:V≤2304
 ·
  apply grid u v w 1 1 1 56 7 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  ·unfold Limit48
   split<;>omega
  ·decide
 ·
  apply grid u v w 3 1 1 240 15 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  ·unfold Limit48
   split<;>omega
  ·decide
private theorem axis2048d1
  (f:Frame S 512 4096 Hi Lo p)
  (ed:S.e.natDegree=1)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):
  Cut S (Limit48 S.U.natDegree):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤6:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=extra7_2048 η f rfl cc (by omega) dt
 by_cases sm:V≤2304
 ·
  apply grid u v w 2 1 1 54 9 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  ·unfold Limit48
   split<;>omega
  ·decide
 ·
  apply grid u v w 3 1 1 192 14 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  ·unfold Limit48
   split<;>omega
  ·decide
private theorem axis2048d2
  (f:Frame S 512 4096 Hi Lo p)
  (ed:S.e.natDegree=2)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):
  Cut S (Limit48 S.U.natDegree):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤8:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=extra7_2048 η f rfl cc (by omega) dt
 by_cases sm:V≤2176
 ·
  apply grid u v w 2 1 1 48 8 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  ·unfold Limit48
   split<;>omega
  ·decide
 ·
  apply grid u v w 3 1 1 96 12 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  ·unfold Limit48
   split<;>omega
  ·decide
private theorem limit48 (f:Frame S 512 4096 Hi Lo p)
  (hi:S.U.natDegree<3584):Cut S (Limit48 S.U.natDegree):=by
 by_cases sm:S.U.natDegree≤1024
 ·exact f.direct _ (by unfold Limit48;split<;>omega)
 have:=f.top
 have t:S.U.natDegree=512*S.e.natDegree+256 ∨
   S.U.natDegree=512*S.e.natDegree+512∨S.U.natDegree=512*S.e.natDegree+1024 ∨
   S.U.natDegree=512*S.e.natDegree+1536∨S.U.natDegree=512*S.e.natDegree+2048 ∨
   S.U.natDegree=512*S.e.natDegree+2560∨S.U.natDegree=512*S.e.natDegree+3072:=by omega
 rcases t with t|t|t|t|t|t|t
 ·exact axis256 f (by omega) (by omega) t
 ·exact axis512 f (by omega) (by omega) t
 ·by_cases lo:S.U.natDegree≤2048
  ·exact axis1024 f (by omega) (by omega) t
  exact axis1024top f (by omega) (by omega) t
 ·exact axis1536 f (by omega) (by omega) t
 ·have x:S.e.natDegree=0∨S.e.natDegree=1∨S.e.natDegree=2:=by omega
  rcases x with x|x|x
  ·exact axis2048d0 η f x t
  ·exact axis2048d1 η f x t
  exact axis2048d2 η f x t
 ·exact axis2560 f (by omega) (by omega) t
 exact axis3072 f (by omega) (by omega) t
end NewGrid
structure Caps48 (H z y m:ℤ):Prop extends Caps46 H z y m where
 level128_48:H=128→(y≤2048∧5*m≤4100+y)∨(2304≤ y∧5*m≤500+3*y) ∨
  (3584≤ y∧100*m≤43000+59*y)∨4608≤ y
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_eq48 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem caps48 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps48 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 have cap:=caps46 A B j J e jn en gd ed num sites
 refine ⟨cap,?_⟩
 intro hh
 have h7:j=7:=pow_eq48 _ 7 hh
 subst j
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
  (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
 by_cases big:3584≤ U.natDegree
 ·have old:=cap.level128_46 hh
  dsimp only[U] at old big ⊢
  omega
 have cut:=bound _ (f.witness (limit48 emb f (by omega)))
 unfold Limit48 at cut
 split at cut<;>omega
