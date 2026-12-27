import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Jet
set_option Elab.async false

set_option linter.all false

section UnitJMass48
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
  (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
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
   (by decide) (linear_degree emb low5 6 degreeCheck67low5.1 degreeCheck67low5.2) split5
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
   (by decide) (linear_degree emb low6 7 degreeCheck67low6.1 degreeCheck67low6.2) split6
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
   (by decide) (linear_degree emb low7 8 degreeCheck67low7.1 degreeCheck67low7.2) split7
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
   (by decide) (linear_degree emb low8 9 degreeCheck67low8.1 degreeCheck67low8.2) split8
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
   (by decide) (linear_degree emb low9 10 degreeCheck67low9.1 degreeCheck67low9.2) split9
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
   (by decide) (linear_degree emb low6 7 degreeCheck67low6.1 degreeCheck67low6.2) split6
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
   (by decide) (linear_degree emb low7 8 degreeCheck67low7.1 degreeCheck67low7.2) split7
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
   (by decide) (linear_degree emb low5 6 degreeCheck67low5.1 degreeCheck67low5.2) split5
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
   (by decide) (linear_degree emb low6 7 degreeCheck67low6.1 degreeCheck67low6.2) split6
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
  (by decide) (linear_degree emb low7 8 degreeCheck67low7.1 degreeCheck67low7.2) split7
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
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitJMass48

section UnitJGrid53
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option maxHeartbeats 2400000
section
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {P D r:ℕ} {h l p:F[X]}
def Offset52 (S:Source F) (P r:ℕ) (h:F[X]) (η:BF64 →+* F)
  (w:List BF64) (v:ℕ):Prop:=
 ∃ q g:F[X],Packed S 0 (r*S.ℓ) 0 q ∧
  Pattern P (denom S r) (denom S r*h+q) g∧readVec η 5 w g=1 ∧
  (denom S r*h+q).natDegree≤(denom S r).natDegree+v
variable {η:BF64 →+* F} {w:List BF64}
theorem Frame.start52 (f:Frame S P D h l p) (sh:Sparse h)
  (hd:h.natDegree≤D) (id:readVec η 5 w h=1) (r:ℕ):Offset52 S P r h η w D:=by
 have z:Packed S 0 (r*S.ℓ) 0 (0:F[X]):=by simpa using (f.denom_pack r).scale 0
 refine ⟨0,h,z,by simpa using f.pattern sh r,id,?_⟩
 rw[add_zero]
 exact natDegree_mul_le.trans (Nat.add_le_add_left hd _)
theorem Frame.reduce52 (f:Frame S P D h l p) (sl:Sparse l) {T v:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T) (i:ℕ) (le:2^i≤ r)
  (drop:readVec η 5 w (l^(2^i))=0)
  (u:ℕ) (off:Offset52 S P r h η w v) (eq:v=2^i*T) (pos:0< v)
  (gap: ∀ m:ℕ,u < m→m<v → ¬P∣m∧¬∃ j,m=2^j):
  Offset52 S P r h η w u:=by
 obtain ⟨q,g,z,pt,rd,d⟩:=off
 obtain ⟨a,da⟩:=pt.cancel (f.jet_pattern sl i r le) u v d (by rw[eq,f.jet_deg dt le]) pos gap
 let Q:=jet S r (2^i)
 refine ⟨q+C a*Q,g+C a*(l^(2^i)),z.add ((f.jet_pack le).scale a),?_,?_,?_⟩
 ·rw[←add_assoc]
  exact pt.add ((f.jet_pattern sl i r le).scale a)
 ·rw[read_add,rd,read_scale,drop,mul_zero,add_zero]
 rw[←add_assoc]
 exact da
end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {P D r:ℕ} {h l p:F[X]} {η:BF64 →+* F} {w:List BF64}
theorem Frame.finish52 (f:Frame S P D h l p) {d c v:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<32)
  (len:2^(5+w.length)≤ P) (off:Offset52 S P r h η w v):
  ∃ T:ℕ,32≤ T∧T≤ v∧Offset52 S P r h η w T∧Axis S 1 (r*P) c (d+r*(P*d)) T:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=off
 let E:=denom S r
 let H:=E*h+q
 have en:E≠0:=denom_ne S r f.en
 have de:E.natDegree=r*(P*d):=by unfold E;rw[denom_deg,f.len,ed]
 have low:E.natDegree+32≤ H.natDegree:=by
  by_contra! sm
  have eq:readVec η 5 w g=readVec η 5 w 0:=by
   apply read_agree
   intro i lo hi
   have m:(2:ℕ)^i<P:=(Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hi).trans_le len
   have np: ¬P∣2^i:=fun u=> (not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
   have ll:32≤(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
   have top:H.coeff (E.natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   have c0:E.leadingCoeff*g.coeff (2^i)=0:=(pt.at_off _ np).symm.trans top
   rw[coeff_zero]
   exact (mul_eq_zero.mp c0).resolve_left (leadingCoeff_ne_zero.mpr en)
  rw[rd,read_zero] at eq
  exact one_ne_zero eq
 let T:=H.natDegree-E.natDegree
 have hd:H.natDegree=E.natDegree+T:=by unfold T;omega
 have tlo:32≤ T:=by omega
 have thi:T≤ v:=by change H.natDegree≤ E.natDegree+v at dg;omega
 have hn:H≠0:=by intro z;rw[z,natDegree_zero] at low;omega
 obtain ⟨a,b,_,_⟩:=f.pack (c:=c) (by rwa [ed])
 have base:Packed S 1 (r*P) c (S.e*E):=by
  simpa only [add_zero,zero_add,f.len] using b.mul (f.denom_pack r)
 have both:Packed S 1 (r*P) c (S.J*E+S.e*q):=by
  simpa only [add_zero,zero_add,f.len] using (a.mul (f.denom_pack r)).add (b.mul z)
 have top:(S.J*E+S.e*q).natDegree=d+r*(P*d)+T:=by
  have id:S.J*E+S.e*q=S.e*H+p*E:=by unfold H;rw[f.ej];ring
  have dl:(S.e*H).natDegree=d+r*(P*d)+T:=by
   rw[natDegree_mul f.en hn,hd,ed,de,add_assoc]
  have lt:(p*E).natDegree<(S.e*H).natDegree:=
   natDegree_mul_le.trans_lt (by rw[dl,de];omega)
  rw[id,natDegree_add_eq_left_of_natDegree_lt lt,dl]
 have nz:S.J*E+S.e*q≠0:=by intro ht;rw[ht,natDegree_zero] at top;omega
 exact ⟨T,tlo,thi,⟨q,g,z,pt,rd,hd.le⟩,⟨_,mul_ne_zero f.en en,by rw[natDegree_mul f.en en,ed,de],base⟩,⟨_,nz,top,both⟩⟩
theorem Offset52.skip {u v:ℕ} (a:Offset52 S P r h η w u) (k:ℕ) (lt:u<v)
  (gap: ∀ i:ℕ,k < i→i<v → ¬P∣i∧¬∃ j,i=2^j):
  Offset52 S P r h η w k:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=a
 exact ⟨q,g,z,pt,rd,pt.skip k v (by omega) gap⟩
end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
private def vec6:List BF64:=[elt 9189679522729037190,elt 9095027375779743277,elt 3835939462963569642]
private theorem hi6:readVec η 5 vec6 (linear η high6)=1:=by
 rw[read_linear,show dot 5 vec6 high6=1 by decide +kernel,map_one]
private theorem lo6_0:readVec η 5 vec6 ((linear η low6)^(2^0))=0:=by
 rw[linear_shift,read_linear,show dot 5 vec6 (shift 0 low6)=0 by decide +kernel,map_zero]
private theorem lo6_1:readVec η 5 vec6 ((linear η low6)^(2^1))=0:=by
 rw[linear_shift,read_linear,show dot 5 vec6 (shift 1 low6)=0 by decide +kernel,map_zero]
private def bigVec6:List BF64:=[elt 1337159863974963634,elt 16724387586854035051]
private theorem bigHi6:readVec η 6 bigVec6 (linear η high6)=1:=by
 rw[read_linear,show dot 6 bigVec6 high6=1 by decide +kernel,map_one]
private theorem bigLo6_0:readVec η 6 bigVec6 ((linear η low6)^(2^0))=0:=by
 rw[linear_shift,read_linear,show dot 6 bigVec6 (shift 0 low6)=0 by decide +kernel,map_zero]
private def vec7:List BF64:=[elt 1023422884874218265,elt 9407229660284169416,elt 7806951999081927768,elt 2382128017496103213]
private theorem hi7:readVec η 5 vec7 (linear η high7)=1:=by
 rw[read_linear,show dot 5 vec7 high7=1 by decide +kernel,map_one]
private theorem lo7_0:readVec η 5 vec7 ((linear η low7)^(2^0))=0:=by
 rw[linear_shift,read_linear,show dot 5 vec7 (shift 0 low7)=0 by decide +kernel,map_zero]
private theorem lo7_1:readVec η 5 vec7 ((linear η low7)^(2^1))=0:=by
 rw[linear_shift,read_linear,show dot 5 vec7 (shift 1 low7)=0 by decide +kernel,map_zero]
private theorem lo7_2:readVec η 5 vec7 ((linear η low7)^(2^2))=0:=by
 rw[linear_shift,read_linear,show dot 5 vec7 (shift 2 low7)=0 by decide +kernel,map_zero]
theorem step6 (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<32)
  (dt:S.U.natDegree=256*S.e.natDegree+4096):
  ∃ V:ℕ,32≤ V∧(V≤3840∨4352≤V∧V≤7936)∧Axis S 1 (2*256) c (d+2*(256*d)) V:=by
 have hd:(linear η high6).natDegree≤8192:=linear_degree_le η high6 13 (by decide)
 have st:=f.start52 (sparse_linear η high6) hd (hi6 η) 2
 have st1:=f.reduce52 (sparse_linear η low6) dt 1 (by decide)
  (lo6_1 η) 7936 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 12 m (by omega) hi⟩)
 by_cases sm:Offset52 S 256 2 (linear η high6) η vec6 4096
 ·have st0:=f.reduce52 (sparse_linear η low6) dt 0 (by decide)
   (lo6_0 η) 3840 sm (by decide) (by decide) (by
    intro m lo hi
    exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
  obtain ⟨V,l,u,_,a⟩:=f.finish52 ed cc pd (by decide) st0
  exact ⟨V,l,Or.inl u,a⟩
 obtain ⟨V,l,u,off,a⟩:=f.finish52 ed cc pd (by decide) st1
 refine ⟨V,l,Or.inr ⟨?_,u⟩,a⟩
 by_contra! hV
 exact sm (off.skip 4096 hV (by
  intro m lo hi
  exact ⟨by omega,power_gap 12 m lo (by omega)⟩))
theorem step6big (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  {d c:ℕ} (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=256*S.e.natDegree+8192):
  ∃ V:ℕ,64≤ V∧V≤7936∧Axis S 1 256 c (d+256*d) V:=by
 have hd:(linear η high6).natDegree≤8192:=linear_degree_le η high6 13 (by decide)
 have st:=f.start (sparse_linear η high6) hd (bigHi6 η) 1
 have st0:=f.reduce (sparse_linear η low6) dt 0 (by decide)
  (bigLo6_0 η) 7936 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 12 m (by omega) hi⟩)
 simpa using (show ∃ V:ℕ,64≤ V∧V≤7936∧Axis S 1 (1*256) c (d+1*(256*d)) V from by
  obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
  exact ⟨V,l,u,a⟩)
private theorem digit52 {x y u v n:ℕ} (a:u<n) (b:v<n)
  (eq:x*n+u=y*n+v):x=y∧u=v:=by
 have e:x=y:=by
  rcases lt_trichotomy x y with l|e|g
  ·have h:=Nat.mul_le_mul_right n (show x+1≤y by omega)
   rw[Nat.add_mul,one_mul] at h
   omega
  ·exact e
  have h:=Nat.mul_le_mul_right n (show y+1≤x by omega)
  rw[Nat.add_mul,one_mul] at h
  omega
 rw[e] at eq
 exact ⟨e,by omega⟩
private theorem sep52 {m n l k D T V:ℕ}
  (s₁:k<V) (s₂:l*V+k<T) (s₃:n*T+l*V+k<D):
  Function.Injective (fun z:Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1) =>
   z.1.val*D+z.2.1.val*T+z.2.2.1.val*V+z.2.2.2.val):=by
 rintro ⟨i,j,a,x⟩ ⟨i',j',a',x'⟩ eq
 dsimp only at eq
 have ha:=Nat.mul_le_mul_right V (show a.val≤l by omega)
 have ha':=Nat.mul_le_mul_right V (show a'.val≤l by omega)
 have hj:=Nat.mul_le_mul_right T (show j.val≤n by omega)
 have hj':=Nat.mul_le_mul_right T (show j'.val≤n by omega)
 simp only[Nat.add_assoc] at eq
 obtain ⟨ei,ej⟩:=digit52 (by omega) (by omega) eq
 obtain ⟨ej,ea⟩:=digit52 (by omega) (by omega) ej
 obtain ⟨ea,ex⟩:=digit52 (by omega) (by omega) ea
 ext<;>dsimp only<;>omega
theorem price64mid (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (limit:S.U.natDegree≤6528):Cut S ((3*S.U.natDegree+11880-64*S.e.natDegree)/6):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤50:=by omega
 by_cases dt:S.U.natDegree=256*S.e.natDegree+128
 ·obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 7 63 0 127 137 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases dt4:S.U.natDegree=256*S.e.natDegree+4096
 ·by_cases big:3≤S.e.natDegree
  ·let c:=S.e.natDegree+p.natDegree
   apply f.smallSquare c (3*c) _ (by unfold c;omega) (by unfold c;omega)
    (by rw[f.jd];unfold c;omega) (by decide) (by rw[f.jd];unfold c;omega) (by omega)
  have cc':S.e.natDegree+max S.e.natDegree p.natDegree≤20:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt4 cc'
  obtain ⟨V,lV,uV,w⟩:=step6 η f rfl cc' (by omega) dt4
  by_cases sm:V≤255
  ·apply grid u v w 1 1 5 31 5 _ (by decide) (by rw[f.len];decide)
    (sep52 (by omega) (by omega) (by omega)) (by omega) (by decide)
  apply grid u v w 1 1 1 255 6 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 let t₀:=S.U.natDegree-256*S.e.natDegree
 have dt':S.U.natDegree=256*S.e.natDegree+t₀:=by unfold t₀;omega
 have lo:256≤t₀:=by omega
 have hi:2*t₀≤7680∨8704≤2*t₀:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt' cc
 apply grid u v (flat S) 1 2 0 255 5 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1∨j.val=2:=by omega
  have hj':j'.val=0∨j'.val=1∨j'.val=2:=by omega
  rcases hj with hj|hj|hj<;>rcases hj' with hj'|hj'|hj' <;>
   simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem price64big (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (lo:8192≤S.U.natDegree) (hi:S.U.natDegree<9216):Cut S ((8900+S.U.natDegree)/3):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤70:=by omega
 by_cases dt:S.U.natDegree=256*S.e.natDegree+128
 ·obtain ⟨u,v⟩:=f.axes rfl dt cc
  apply grid u v (flat S) 7 63 0 127 106 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases dt8:S.U.natDegree=256*S.e.natDegree+8192
 ·have cc':S.e.natDegree+max S.e.natDegree p.natDegree≤38:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt8 cc'
  obtain ⟨V,lV,uV,w⟩:=step6big η f rfl cc' (by omega) dt8
  by_cases sm:V≤255
  ·apply grid u v w 1 0 2 63 2 _ (by decide) (by rw[f.len];decide)
    (sep52 (by omega) (by omega) (by omega)) (by omega) (by decide)
  apply grid u (flat S) w 1 0 1 255 3 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 let t₀:=S.U.natDegree-256*S.e.natDegree
 have dt':S.U.natDegree=256*S.e.natDegree+t₀:=by unfold t₀;omega
 have ha:256≤t₀:=by omega
 have hb:t₀≤7936∨8448≤t₀:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt' cc
 apply grid u v (flat S) 1 1 0 210 3 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
   simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
local notation "Lo" => (linear η low7)
local notation "Hi" => (linear η high7)
private def w7:List BF64:=[elt 3749696054181710260,elt 7573532065838105382,elt 12873321131225831073]
private theorem wH7:readVec η 6 w7 Hi=1:=by
 rw[read_linear,show dot 6 w7 high7=1 by decide +kernel,map_one]
private theorem wL7_0:readVec η 6 w7 (Lo^(2^0))=0:=by
 rw[linear_shift,read_linear,show dot 6 w7 (shift 0 low7)=0 by decide +kernel,map_zero]
private theorem wL7_1:readVec η 6 w7 (Lo^(2^1))=0:=by
 rw[linear_shift,read_linear,show dot 6 w7 (shift 1 low7)=0 by decide +kernel,map_zero]
private theorem step7_2048 (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):
  ∃ V:ℕ,64≤ V∧(V≤1536∨2560≤ V∧V≤3584)∧Axis S 1 (2*512) c (d+2*(512*d)) V:=by
 have hd:(Hi).natDegree≤4096:=linear_degree_le η high7 12 (by decide)
 have st:=f.start (sparse_linear η high7) hd (wH7 η) 2
 have st1:=f.reduce (sparse_linear η low7) dt 1 (by decide)
  (wL7_1 η) 3584 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
 by_cases sm:Offset S 512 2 Hi η w7 2048
 ·have st0:=f.reduce (sparse_linear η low7) dt 0 (by decide)
    (wL7_0 η) 1536 sm (by decide) (by decide) (by
     intro m lo hi
     exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
  obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
  exact ⟨V,l,Or.inl u,a⟩
 obtain ⟨V,l,u,off,a⟩:=f.finish ed cc pd (by decide) st1
 refine ⟨V,l,Or.inr ⟨?_,u⟩,a⟩
 by_contra! hV
 exact sm (off.skip 2048 hV (by
  intro m lo hi
  exact ⟨by omega,power_gap 11 m lo (by omega)⟩))
theorem step7_4096 (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+4096):
  ∃ V:ℕ,64≤ V∧V≤3584∧Axis S 1 (1*512) c (d+1*(512*d)) V:=by
 have hd:(Hi).natDegree≤4096:=linear_degree_le η high7 12 (by decide)
 have st:=f.start (sparse_linear η high7) hd (wH7 η) 1
 have st0:=f.reduce (sparse_linear η low7) dt 0 (by decide)
  (wL7_0 η) 3584 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,by omega,a⟩
private theorem start1024 (f:Frame S 512 4096 Hi Lo p)
  (dt:S.U.natDegree=512*S.e.natDegree+1024):
  Offset52 S 512 4 Hi η vec7 2048:=by
 have hd:(Hi).natDegree≤4096:=linear_degree_le η high7 12 (by decide)
 have a:Pattern 2048 (denom S 4) (denom S 4*Hi) Hi:=by
  rw[denom,f.len,←pow_mul]
  exact pattern_pow S.e Hi 11 (sparse_linear η high7)
 have b:Pattern 2048 (denom S 4) (jet S 4 (2^2)) (Lo^(2^2)):=by
  have e:jet S 4 (2^2)=denom S 4*Lo^(2^2)+p^(2^11):=by
   rw[jet,show 4-2^2=0 by decide,pow_zero,one_mul,f.eu,add_pow_char_pow _ _ 2,
    mul_pow,denom,←pow_mul p,f.len,mul_comm (Lo^(2^2))]
   rfl
  rw[e]
  have ev:Pattern 2048 (denom S 4) (p^(2^11)) 0:=by
   refine ⟨fun i _ ne=> False.elim (ne (coeff_zero _)),?_⟩
   intro i ni
   rw[coeff_zero,mul_zero]
   apply pure_coeff
   rw[denom_deg,f.len]
   omega
  have al:Pattern 2048 (denom S 4) (denom S 4*Lo^(2^2)) (Lo^(2^2)):=by
   rw[denom,f.len,←pow_mul]
   exact pattern_pow S.e _ 11 ((sparse_linear η low7).twist 2)
  simpa only [add_zero] using al.add ev
 obtain ⟨z,u⟩:=a.cancel b 2048 4096
  (natDegree_mul_le.trans (Nat.add_le_add_left hd _)) (f.jet_deg dt (by decide))
  (by decide) (by intro m lo hi;exact ⟨by omega,power_gap 11 m lo hi⟩)
 refine ⟨C z*jet S 4 (2^2),Hi+C z*(Lo^(2^2)),(f.jet_pack (by decide)).scale z,
  (f.pattern (sparse_linear η high7) 4).add ((f.jet_pattern (sparse_linear η low7) 2 4 (by decide)).scale z),?_,u⟩
 rw[read_add,hi7,read_scale,lo7_2,mul_zero,add_zero]
private theorem step7_1024 (f:Frame S 512 4096 Hi Lo p)
  (ed:S.e.natDegree=0) (dt:S.U.natDegree=512*S.e.natDegree+1024):
  ∃ V:ℕ,32≤V∧(V≤512∨V=1536)∧Axis S 1 (4*512) 2 (0+4*(512*0)) V:=by
 have t:=f.top
 have cc:0+max 0 p.natDegree≤2:=by omega
 have pd:p.natDegree<32:=by omega
 have st:=start1024 η f dt
 have st1:=f.reduce52 (sparse_linear η low7) dt 1 (by decide)
  (lo7_1 η) 1536 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 by_cases sm:Offset52 S 512 4 Hi η vec7 1024
 ·have st0:=f.reduce52 (sparse_linear η low7) dt 0 (by decide)
    (lo7_0 η) 512 sm (by decide) (by decide) (by
     intro m lo hi
     exact ⟨by omega,power_gap 9 m lo hi⟩)
  obtain ⟨V,l,u,_,ax⟩:=f.finish52 ed cc pd (by decide) st0
  exact ⟨V,l,Or.inl u,ax⟩
 obtain ⟨V,l,u,off,ax⟩:=f.finish52 ed cc pd (by decide) st1
 refine ⟨V,l,Or.inr ?_,ax⟩
 by_contra! ht
 exact sm (off.skip 1024 (show V<1536 by omega) (by
  intro m lo hi
  exact ⟨by omega,power_gap 10 m lo (by omega)⟩))
theorem price128 (f:Frame S 512 4096 Hi Lo p) (M:ℕ)
  (level:S.U.natDegree≤4352∧S.U.natDegree+680≤2*M+1 ∨
    4608≤S.U.natDegree∧S.U.natDegree<5376∧S.U.natDegree+520≤2*M+1):Cut S M:=by
 have t:=f.top
 by_cases dt256:S.U.natDegree=512*S.e.natDegree+256
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤18:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt256 cc
  apply grid u v (flat S) 2 15 0 255 42 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases dt512:S.U.natDegree=512*S.e.natDegree+512
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤19:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt512 cc
  apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases dt1024:S.U.natDegree=512*S.e.natDegree+1024
 ·by_cases zero:S.e.natDegree=0
  ·have cc:0+max 0 p.natDegree≤2:=by omega
   obtain ⟨u,v⟩:=f.axes zero (show S.U.natDegree=512*0+1024 by omega) cc
   obtain ⟨V,lV,uV,w⟩:=step7_1024 η f zero dt1024
   apply grid u v w 2 3 1 31 20 _ (by decide)
    (by rw[f.len];decide)
   ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    have hk:k.val=0∨k.val=1:=by omega
    have hk':k'.val=0∨k'.val=1:=by omega
    rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
     simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
   ·omega
   ·decide
  by_cases one:S.e.natDegree=1
  ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤4:=by omega
   obtain ⟨u,v⟩:=f.axes rfl dt1024 cc
   apply grid u v (flat S) 7 3 0 1023 31 _ (by decide)
    (by rw[f.len];decide)
   ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   ·omega
   ·decide
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤18:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt1024 cc
  apply grid u v (flat S) 3 3 0 1023 15 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases dt1536:S.U.natDegree=512*S.e.natDegree+1536
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤17:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt1536 cc
  apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases dt2048:S.U.natDegree=512*S.e.natDegree+2048
 ·by_cases big:4≤S.e.natDegree
  ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤16:=by omega
   obtain ⟨u,v⟩:=f.axes rfl dt2048 cc
   apply grid u v (flat S) 7 1 0 2047 15 _ (by decide)
    (by rw[f.len];decide)
   ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   ·omega
   ·decide
  have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤10:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt2048 cc
  obtain ⟨V,lV,uV,w⟩:=step7_2048 η f rfl cc (by omega) dt2048
  by_cases sm:V≤511
  ·apply grid u v w 1 1 3 63 9 _ (by decide) (by rw[f.len];decide)
    (sep52 (by omega) (by omega) (by omega)) (by omega) (by decide)
  apply grid u v w 2 1 1 511 11 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases dt2560:S.U.natDegree=512*S.e.natDegree+2560
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤15:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt2560 cc
  apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases dt3072:S.U.natDegree=512*S.e.natDegree+3072
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤14:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt3072 cc
  apply grid u v (flat S) 2 3 0 1023 11 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases dt3584:S.U.natDegree=512*S.e.natDegree+3584
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤13:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt3584 cc
  apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases dt4096:S.U.natDegree=512*S.e.natDegree+4096
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤12:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt4096 cc
  obtain ⟨V,lV,uV,w⟩:=step7_4096 η f rfl cc (by omega) dt4096
  by_cases sm:V≤511
  ·apply grid u v w 1 0 4 63 5 _ (by decide) (by rw[f.len];decide)
    (sep52 (by omega) (by omega) (by omega)) (by omega) (by decide)
  apply grid u v w 3 0 1 511 7 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases dt4608:S.U.natDegree=512*S.e.natDegree+4608
 ·have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤11:=by omega
  obtain ⟨u,v⟩:=f.axes rfl dt4608 cc
  apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 have dt5120:S.U.natDegree=512*S.e.natDegree+5120:=by omega
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤10:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt5120 cc
 apply grid u v (flat S) 2 3 0 1023 11 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
end
end
end
section
set_option maxRecDepth 5300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {P D r:ℕ} {h l p:F[X]}
def Offset53 (S:Source F) (P r:ℕ) (h:F[X]) (η:BF64 →+* F)
  (w:List BF64) (v:ℕ):Prop:=
 ∃ q g:F[X],Packed S 0 (r*S.ℓ) 0 q ∧
  Pattern P (denom S r) (denom S r*h+q) g∧readVec η 4 w g=1 ∧
  (denom S r*h+q).natDegree≤(denom S r).natDegree+v
variable {η:BF64 →+* F} {w:List BF64}
theorem Frame.start53 (f:Frame S P D h l p) (sh:Sparse h)
  (hd:h.natDegree≤D) (id:readVec η 4 w h=1) (r:ℕ):Offset53 S P r h η w D:=by
 have z:Packed S 0 (r*S.ℓ) 0 (0:F[X]):=by simpa using (f.denom_pack r).scale 0
 refine ⟨0,h,z,by simpa using f.pattern sh r,id,?_⟩
 rw[add_zero]
 exact natDegree_mul_le.trans (Nat.add_le_add_left hd _)
theorem Frame.reduce53 (f:Frame S P D h l p) (sl:Sparse l) {T v:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T) (i:ℕ) (le:2^i≤ r)
  (drop:readVec η 4 w (l^(2^i))=0)
  (u:ℕ) (off:Offset53 S P r h η w v) (eq:v=2^i*T) (pos:0< v)
  (gap: ∀ m:ℕ,u < m→m<v → ¬P∣m∧¬∃ j,m=2^j):
  Offset53 S P r h η w u:=by
 obtain ⟨q,g,z,pt,rd,d⟩:=off
 obtain ⟨a,da⟩:=pt.cancel (f.jet_pattern sl i r le) u v d (by rw[eq,f.jet_deg dt le]) pos gap
 let Q:=jet S r (2^i)
 refine ⟨q+C a*Q,g+C a*(l^(2^i)),z.add ((f.jet_pack le).scale a),?_,?_,?_⟩
 ·rw[←add_assoc]
  exact pt.add ((f.jet_pattern sl i r le).scale a)
 ·rw[read_add,rd,read_scale,drop,mul_zero,add_zero]
 rw[←add_assoc]
 exact da
end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {P D r:ℕ} {h l p:F[X]} {η:BF64 →+* F} {w:List BF64}
theorem Frame.axis53 (f:Frame S P D h l p) {d c T:ℕ} {q:F[X]}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<16)
  (tlo:16≤ T) (z:Packed S 0 (r*S.ℓ) 0 q)
  (hd:(denom S r*h+q).natDegree=(denom S r).natDegree+T):
  Axis S 1 (r*P) c (d+r*(P*d)) T:=by
 let E:=denom S r
 let H:=E*h+q
 have en:E≠0:=denom_ne S r f.en
 have de:E.natDegree=r*(P*d):=by unfold E;rw[denom_deg,f.len,ed]
 change H.natDegree=E.natDegree+T at hd
 have low:E.natDegree+16≤ H.natDegree:=by omega
 have hn:H≠0:=by intro z;rw[z,natDegree_zero] at low;omega
 obtain ⟨a,b,_,_⟩:=f.pack (c:=c) (by rwa [ed])
 have base:Packed S 1 (r*P) c (S.e*E):=by
  simpa only [add_zero,zero_add,f.len] using b.mul (f.denom_pack r)
 have both:Packed S 1 (r*P) c (S.J*E+S.e*q):=by
  simpa only [add_zero,zero_add,f.len] using (a.mul (f.denom_pack r)).add (b.mul z)
 have top:(S.J*E+S.e*q).natDegree=d+r*(P*d)+T:=by
  have id:S.J*E+S.e*q=S.e*H+p*E:=by unfold H;rw[f.ej];ring
  have dl:(S.e*H).natDegree=d+r*(P*d)+T:=by
   rw[natDegree_mul f.en hn,hd,ed,de,add_assoc]
  have lt:(p*E).natDegree<(S.e*H).natDegree:=
   natDegree_mul_le.trans_lt (by rw[dl,de];omega)
  rw[id,natDegree_add_eq_left_of_natDegree_lt lt,dl]
 have nz:S.J*E+S.e*q≠0:=by intro ht;rw[ht,natDegree_zero] at top;omega
 exact ⟨⟨_,mul_ne_zero f.en en,by rw[natDegree_mul f.en en,ed,de],base⟩,⟨_,nz,top,both⟩⟩
theorem Frame.finish53 (f:Frame S P D h l p) {d c v:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<16)
  (len:2^(4+w.length)≤ P) (off:Offset53 S P r h η w v):
  ∃ T:ℕ,16≤ T∧T≤ v∧Offset53 S P r h η w T∧Axis S 1 (r*P) c (d+r*(P*d)) T:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=off
 let E:=denom S r
 let H:=E*h+q
 have en:E≠0:=denom_ne S r f.en
 have de:E.natDegree=r*(P*d):=by unfold E;rw[denom_deg,f.len,ed]
 have low:E.natDegree+16≤ H.natDegree:=by
  by_contra! sm
  have eq:readVec η 4 w g=readVec η 4 w 0:=by
   apply read_agree
   intro i lo hi
   have m:(2:ℕ)^i<P:=(Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hi).trans_le len
   have np: ¬P∣2^i:=fun u=> (not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
   have ll:16≤(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
   have top:H.coeff (E.natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   have c0:E.leadingCoeff*g.coeff (2^i)=0:=(pt.at_off _ np).symm.trans top
   rw[coeff_zero]
   exact (mul_eq_zero.mp c0).resolve_left (leadingCoeff_ne_zero.mpr en)
  rw[rd,read_zero] at eq
  exact one_ne_zero eq
 let T:=H.natDegree-E.natDegree
 have hd:H.natDegree=E.natDegree+T:=by unfold T;omega
 have tlo:16≤ T:=by omega
 have thi:T≤ v:=by change H.natDegree≤ E.natDegree+v at dg;omega
 exact ⟨T,tlo,thi,⟨q,g,z,pt,rd,hd.le⟩,f.axis53 ed cc pd tlo z hd⟩
theorem Offset53.skip {u v:ℕ} (a:Offset53 S P r h η w u) (k:ℕ) (lt:u<v)
  (gap: ∀ i:ℕ,k < i→i<v → ¬P∣i∧¬∃ j,i=2^j):
  Offset53 S P r h η w k:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=a
 exact ⟨q,g,z,pt,rd,pt.skip k v (by omega) gap⟩
end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Lo" => (linear η low6)
local notation "Hi" => (linear η high6)
private theorem high53 (f:Frame S 256 8192 Hi Lo p) {c:ℕ}
  (cc:max S.e.natDegree p.natDegree≤c):Axis S 1 0 c 0 8192:=by
 have hd:(Hi).natDegree=8192:=linear_degree η high6 13 degreeCheck67high6.1 degreeCheck67high6.2
 have hn:Hi≠0:=by intro e;rw[e,natDegree_zero] at hd;omega
 refine ⟨⟨1,one_ne_zero,natDegree_one,here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩,
  ⟨Hi,hn,hd,here S.e*C Hi-here p,?_,?_⟩⟩
 ·intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 ·apply (natDegree_sub_le _ _).trans
  apply le_trans _ cc
  apply max_le_max _ (here_deg p)
  exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C Hi).le)
 intro R _ _ σ x y nil hJ hU he
 rw[f.ej,eval₂_add,eval₂_mul] at hJ
 simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
 change S.e.eval₂ σ x*(Hi).eval₂ σ (x+y)=_
 rw[f.high R σ x y]
 linear_combination hJ
private def vec53:List BF64:=[elt 10791671675667486613,elt 15333871742774600047,
 elt 4559076489600499328,elt 13685908500578007561]
private theorem hi53:readVec η 4 vec53 Hi=1:=by
 rw[read_linear,show dot 4 vec53 high6=1 by decide +kernel,map_one]
private theorem lo53_0:readVec η 4 vec53 (Lo^(2^0))=0:=by
 rw[linear_shift,read_linear,show dot 4 vec53 (shift 0 low6)=0 by decide +kernel,map_zero]
private theorem lo53_1:readVec η 4 vec53 (Lo^(2^1))=0:=by
 rw[linear_shift,read_linear,show dot 4 vec53 (shift 1 low6)=0 by decide +kernel,map_zero]
private theorem lo53_2:readVec η 4 vec53 (Lo^(2^2))=0:=by
 rw[linear_shift,read_linear,show dot 4 vec53 (shift 2 low6)=0 by decide +kernel,map_zero]
private theorem split53 (f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048):
  ∃ w:F[X],jet S 4 3=(S.e*p^3)^256+w ∧
   w.natDegree=(denom S 4).natDegree+4224:=by
 let a:=S.e^S.ℓ
 let b:=p^S.ℓ
 let c:=a*b*(Lo*a)^2
 refine ⟨jet S 4 2*Lo+c,?_,?_⟩
 ·have uc:S.U^2=(Lo*a)^2+b^2:=by rw[f.eu,add_pow_char _ _ 2]
  have pure:(S.e*p^3)^256=a*b^3:=by
   unfold a b
   rw[f.len,mul_pow,←pow_mul,←pow_mul,show 3*256=256*3 by decide]
  rw[pure,jet,jet,show 4-3=1 by decide,pow_one,show 4-2=2 by decide,
   pow_succ S.U 2,uc,f.eu]
  change a*((((Lo*a)^2+b^2)*(Lo*a+b)))=a*b^3+(a^2*((Lo*a)^2+b^2)*Lo+c)
  unfold c
  ring
 have ld:(Lo).natDegree=128:=linear_degree η low6 7 degreeCheck67low6.1 degreeCheck67low6.2
 have ln:Lo≠0:=by intro e;rw[e,natDegree_zero] at ld;omega
 have jd:(jet S 4 2).natDegree=(denom S 4).natDegree+4096:=
  f.jet_deg dt (by decide)
 have jn:jet S 4 2≠0:=by intro e;rw[e,natDegree_zero] at jd;omega
 have left:(jet S 4 2*Lo).natDegree=(denom S 4).natDegree+4224:=by
  rw[natDegree_mul jn ln,ld,jd]
 have right:c.natDegree<(denom S 4).natDegree+4224:=by
  have t:=f.top
  have da:a.natDegree=256*S.e.natDegree:=by unfold a;rw[natDegree_pow,f.len]
  have db:b.natDegree=256*p.natDegree:=by unfold b;rw[natDegree_pow,f.len]
  have ab:(a*b).natDegree≤a.natDegree+b.natDegree:=natDegree_mul_le
  have la:(Lo*a).natDegree≤128+a.natDegree:=natDegree_mul_le.trans (by rw[ld])
  unfold c
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow,denom_deg,f.len]
  omega
 rw[natDegree_add_eq_left_of_natDegree_lt (right.trans_eq left.symm),left]
private theorem mixed53 (f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048) (d:S.e.natDegree≤1)
  (off:Offset53 S 256 4 Hi η vec53 6144) (no:¬Offset53 S 256 4 Hi η vec53 5888):
  ∃ V:ℕ,4224≤V∧V≤5888∧Axis S 1 (4*256) 10 (S.e.natDegree+4*(256*S.e.natDegree)) V:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=off
 let E:=denom S 4
 let P:=(S.e*p^3)^256
 let H:=E*Hi+q
 have t:=f.top
 have pd:p.natDegree=S.e.natDegree+8:=by omega
 have pn:p≠0:=by intro e;rw[e,natDegree_zero] at pd;omega
 have dp:P.natDegree=E.natDegree+6144:=by
  unfold P E
  rw[natDegree_pow,natDegree_mul f.en (pow_ne_zero _ pn),natDegree_pow,pd,denom_deg,f.len]
  omega
 have pt0:Pattern 256 E P 0:=by
  refine ⟨fun i _ h=>False.elim (h (coeff_zero _)),?_⟩
  intro i ni
  rw[coeff_zero,mul_zero]
  apply pure_coeff (S.e*p^3) 8
  unfold E
  rw[denom_deg,f.len]
  omega
 obtain ⟨a,ad⟩:=pt.cancel pt0 5888 6144 dg dp (by decide)
  (by intro i lo hi;exact ⟨by omega,power_gap 12 i (by omega) (by omega)⟩)
 have an:a≠0:=by
  intro ha
  apply no
  refine ⟨q,g,z,pt,rd,?_⟩
  simpa only [ha,map_zero,zero_mul,add_zero] using ad
 obtain ⟨w,eq,wd⟩:=split53 η f dt
 let W:=H+C a*P
 let Q:=q+C a*jet S 4 3
 let A:=E*Hi+Q
 have id:A=W+C a*w:=by
  unfold A Q W H P
  rw[eq,mul_add]
  abel
 have mid:(C a*w).natDegree=E.natDegree+4224:=by rw[natDegree_C_mul an,wd]
 have ne:W.natDegree≠E.natDegree+4224:=by
  intro he
  exact power_gap 12 4224 (by decide) (by decide)
   ((pt.add (pt0.scale a)).degree 4224 he (by decide) (by decide))
 have low:E.natDegree+4224≤A.natDegree:=by
  rw[id]
  rcases lt_or_gt_of_ne ne with sm|lg
  ·rw[natDegree_add_eq_right_of_natDegree_lt (sm.trans_eq mid.symm),mid]
  rw[natDegree_add_eq_left_of_natDegree_lt (mid.trans_lt lg)]
  exact lg.le
 have high:A.natDegree≤E.natDegree+5888:=by
  rw[id]
  exact (natDegree_add_le _ _).trans (max_le ad (by rw[mid];omega))
 have qpack:Packed S 0 (4*S.ℓ) 0 Q:=z.add ((f.jet_pack (by decide)).scale a)
 let V:=A.natDegree-E.natDegree
 have hd:A.natDegree=E.natDegree+V:=by unfold V;omega
 exact ⟨V,by omega,by omega,f.axis53 rfl (by omega) (by omega) (by omega) qpack hd⟩
private theorem step53 (f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048) (d:S.e.natDegree≤1):
  ∃ V:ℕ,16≤V∧(V≤1792∨2304≤V∧V≤3840∨4224≤V∧V≤5888∨6400≤V∧V≤7936)∧
   Axis S 1 (4*256) 10 (S.e.natDegree+4*(256*S.e.natDegree)) V:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤10:=by omega
 have pd:p.natDegree<16:=by omega
 have hd:(Hi).natDegree≤8192:=linear_degree_le η high6 13 (by decide)
 have st:=f.start53 (sparse_linear η high6) hd (hi53 η) 4
 have st2:=f.reduce53 (sparse_linear η low6) dt 2 (by decide)
  (lo53_2 η) 7936 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 12 m (by omega) hi⟩)
 by_cases mid:Offset53 S 256 4 Hi η vec53 4096
 ·have st1:=f.reduce53 (sparse_linear η low6) dt 1 (by decide)
   (lo53_1 η) 3840 mid (by decide) (by decide) (by
    intro m lo hi
    exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
  by_cases sm:Offset53 S 256 4 Hi η vec53 2048
  ·have st0:=f.reduce53 (sparse_linear η low6) dt 0 (by decide)
    (lo53_0 η) 1792 sm (by decide) (by decide) (by
     intro m lo hi
     exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
   obtain ⟨V,l,u,_,a⟩:=f.finish53 rfl cc pd (by decide) st0
   exact ⟨V,l,Or.inl u,a⟩
  obtain ⟨V,l,u,off,a⟩:=f.finish53 rfl cc pd (by decide) st1
  refine ⟨V,l,.inr (.inl ⟨?_,u⟩),a⟩
  by_contra! hV
  exact sm (off.skip 2048 hV (by
   intro m lo hi
   exact ⟨by omega,power_gap 11 m lo (by omega)⟩))
 by_cases upper:Offset53 S 256 4 Hi η vec53 5888
 ·obtain ⟨V,l,u,off,a⟩:=f.finish53 rfl cc pd (by decide) upper
  refine ⟨V,l,.inr (.inr (.inl ⟨?_,u⟩)),a⟩
  by_contra! hV
  exact mid (off.skip 4096 hV (by
   intro m lo hi
   exact ⟨by omega,power_gap 12 m lo (by omega)⟩))
 by_cases special:Offset53 S 256 4 Hi η vec53 6144
 ·obtain ⟨V,l,u,a⟩:=mixed53 η f dt d special upper
  exact ⟨V,by omega,.inr (.inr (.inl ⟨l,u⟩)),a⟩
 obtain ⟨V,l,u,off,a⟩:=f.finish53 rfl cc pd (by decide) st2
 refine ⟨V,l,.inr (.inr (.inr ⟨?_,u⟩)),a⟩
 by_contra! hV
 exact special (off.skip 6144 hV (by
  intro m lo hi
  exact ⟨by omega,power_gap 12 m (by omega) (by omega)⟩))
private theorem digit53 {x y u v n:ℕ} (a:u<n) (b:v<n)
  (eq:x*n+u=y*n+v):x=y∧u=v:=by
 have e:x=y:=by
  rcases lt_trichotomy x y with l|e|g
  ·have h:=Nat.mul_le_mul_right n (show x+1≤y by omega)
   rw[Nat.add_mul,one_mul] at h
   omega
  ·exact e
  have h:=Nat.mul_le_mul_right n (show y+1≤x by omega)
  rw[Nat.add_mul,one_mul] at h
  omega
 rw[e] at eq
 exact ⟨e,by omega⟩
private theorem permute53 {m n k T a:ℕ} (div:(n+1)*(k+1)=8192)
  (offset:T=a*(k+1)) (cop:Nat.Coprime (n+1) a):
  Function.Injective (fun z:Fin (m+1) × Fin (n+1) × Fin (0+1) × Fin (k+1) =>
   z.1.val*8192+z.2.1.val*T+z.2.2.1.val*0+z.2.2.2.val):=by
 rintro ⟨i,j,u,x⟩ ⟨i',j',u',x'⟩ eq
 dsimp only at eq
 simp only[Nat.mul_zero,Nat.add_zero,←div,offset,←Nat.mul_assoc,←Nat.add_mul] at eq
 obtain ⟨e,ex⟩:=digit53 x.isLt x'.isLt eq
 have h:Nat.ModEq (n+1) (i.val*(n+1)+j.val*a) (i'.val*(n+1)+j'.val*a):=by rw[e]
 rw[Nat.mul_modulus_add_modEq_iff,Nat.modEq_mul_modulus_add_iff] at h
 have je:=(Nat.ModEq.cancel_right_of_coprime cop h).eq_of_lt_of_lt j.isLt j'.isLt
 rw[je] at e
 have ie:=Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) (Nat.add_right_cancel e)
 ext<;>dsimp only<;>omega
private theorem price2_53 (f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+2048) (d:S.e.natDegree≤1):
  Cut S ((3*S.U.natDegree+1072)/4):=by
 have t:=f.top
 have u:=high53 η f (c:=9) (by omega)
 have v:=(f.axes rfl dt le_rfl).2
 obtain ⟨V,lo,hi,w⟩:=step53 η f dt d
 by_cases sm:V≤127
 ·apply grid (flat S) (flat S) w 0 0 1 15 1 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid u v w 2 3 1 127 19 _ (by decide) (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0∨k.val=1:=by omega
  have hk':k'.val=0∨k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem price4_53 (f:Frame S 256 8192 Hi Lo p)
  (dt:S.U.natDegree=256*S.e.natDegree+4096) (d:S.e.natDegree≤5):
  Cut S ((3*S.U.natDegree+1072)/4):=by
 have t:=f.top
 have u:=high53 η f (c:=21) (by omega)
 have v:=(f.axes rfl dt le_rfl).2
 obtain ⟨V,lo,hi,w⟩:=step6 η f (c:=26) rfl (by omega) (by omega) dt
 by_cases sm:V≤255
 ·apply grid (flat S) (flat S) w 0 0 1 31 1 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hk:k.val=0∨k.val=1:=by omega
   have hk':k'.val=0∨k'.val=1:=by omega
   rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
    simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid u v w 2 1 1 255 9 _ (by decide) (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0∨k.val=1:=by omega
  have hk':k'.val=0∨k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem price64_53 (f:Frame S 256 8192 Hi Lo p) (limit:S.U.natDegree≤6144):
  Cut S ((3*S.U.natDegree+1072)/4):=by
 have t:=f.top
 by_cases sm:S.U.natDegree≤1072
 ·exact f.direct _ (by omega)
 by_cases dt:S.U.natDegree=256*S.e.natDegree+128
 ·have u:=high53 η f (c:=23) (by omega)
  have v:=(f.axes rfl dt le_rfl).2
  exact grid u v (flat S) 9 63 0 127 244 _ (by decide) (by rw[f.len];decide)
   (permute53 (a:=1) (by decide) (by decide) (by decide)) (by omega) (by decide)
 let T:=S.U.natDegree-256*S.e.natDegree
 have eq:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
 have v:=(f.axes rfl eq le_rfl).2
 have u:=high53 η f (c:=24) (by omega)
 by_cases h:T%512≠0
 ·have od:Odd (T/256):=⟨T/512,by omega⟩
  exact grid u v (flat S) 11 31 0 255 189 _ (by decide) (by rw[f.len];decide)
   (permute53 (a:=T/256) (by decide) (by omega) (od.coprime_two_left.pow_left 5))
   (by omega) (by decide)
 by_cases h2:T%1024≠0
 ·have od:Odd (T/512):=⟨T/1024,by omega⟩
  exact grid u v (flat S) 12 15 0 511 133 _ (by decide) (by rw[f.len];decide)
   (permute53 (a:=T/512) (by decide) (by omega) (od.coprime_two_left.pow_left 4))
   (by omega) (by decide)
 by_cases h3:T%2048≠0
 ·have od:Odd (T/1024):=⟨T/2048,by omega⟩
  exact grid u v (flat S) 4 7 0 1023 36 _ (by decide) (by rw[f.len];decide)
   (permute53 (a:=T/1024) (by decide) (by omega) (od.coprime_two_left.pow_left 3))
   (by omega) (by decide)
 by_cases h4:T%4096≠0
 ·have od:Odd (T/2048):=⟨T/4096,by omega⟩
  by_cases small:S.U.natDegree<2560
  ·exact price2_53 η f (by omega) (by omega)
  by_cases mid:S.U.natDegree≤3072
  ·have u':=high53 η f (c:=12) (by omega)
   exact grid u' v (flat S) 6 3 0 2047 27 _ (by decide) (by rw[f.len];decide)
    (permute53 (a:=T/2048) (by decide) (by omega) (od.coprime_two_left.pow_left 2))
    (by omega) (by decide)
  exact grid u v (flat S) 17 3 0 2047 60 _ (by decide) (by rw[f.len];decide)
   (permute53 (a:=T/2048) (by decide) (by omega) (od.coprime_two_left.pow_left 2))
   (by omega) (by decide)
 have ht:T=4096:=by omega
 by_cases small:S.e.natDegree≤5
 ·exact price4_53 η f (by omega) small
 exact grid u v (flat S) 8 1 0 4095 17 _ (by decide) (by rw[f.len];decide)
  (permute53 (a:=1) (by decide) (by omega) (by decide)) (by omega) (by decide)
end
end
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitJGrid53
