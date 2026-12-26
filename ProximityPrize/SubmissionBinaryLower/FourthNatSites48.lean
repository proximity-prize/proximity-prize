import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
import ProximityPrize.SubmissionBinaryLower.FourthRoofDet48
import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNativeFour51

set_option Elab.async false
section Batch68BlockDarbouxPushRank51
set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
section
theorem m4_discr51 (a b c y l:K[X])
  (mb:l^2∣b) (mc:l^4∣a*y^4+b*y^2+c):
  l^8∣(a*c).derivative^2+(a*b).derivative*(b*c).derivative:=by
 let d:=a*y^4+b*y^2+c
 have sq (u v:K[X]):(u^2*v).derivative=u^2*v.derivative:=by
  rw[derivative_mul,derivative_square,zero_mul,zero_add]
 have lift {u v:K[X]} (h:u^2∣v):u^2∣v.derivative:=by
  obtain ⟨z,rfl⟩:=h
  rw[sq];exact dvd_mul_right _ _
 have ea:(a*d).derivative=(a*c).derivative+y^2*(a*b).derivative:=by
  rw[show a*d=(a*y^2)^2*1+(y^2*(a*b)+a*c) by unfold d;ring,
   map_add,map_add,sq,sq,derivative_one,mul_zero,zero_add,add_comm]
 have eb:(b*d).derivative=(b*c).derivative+(y^2)^2*(a*b).derivative:=by
  rw[show b*d=(b*y)^2*1+((y^2)^2*(a*b)+b*c) by unfold d;ring,
   map_add,map_add,sq,sq,derivative_one,mul_zero,zero_add,add_comm]
 have eq:(a*c).derivative^2+(a*b).derivative*(b*c).derivative=
   (a*d).derivative^2+(a*b).derivative*(b*d).derivative:=by
  rw[ea,eb,add_pow_char _ _ 2]
  linear_combination -CharTwo.two_eq_zero (R:=K[X])*y^4*(a*b).derivative^2
 rw[eq]
 apply dvd_add
 ·have l4:l^4∣(a*d).derivative:=by
   rw[show (4:ℕ)=2*2 by decide,pow_mul];apply lift
   rw[←pow_mul];exact dvd_mul_of_dvd_right mc _
  simpa only [←pow_mul] using pow_dvd_pow_of_dvd l4 2
 ·have l6:l^6∣(b*d).derivative:=by
   rw[show (6:ℕ)=3*2 by decide,pow_mul];apply lift
   rw[←pow_mul,show (3:ℕ)*2=2+4 by decide,pow_add]
   exact mul_dvd_mul mb mc
  rw[show (8:ℕ)=2+6 by decide,pow_add]
  exact mul_dvd_mul (lift (dvd_mul_of_dvd_right mb _)) l6
theorem vtag_m4 (a b c δ R M κ:K[X]) (x y:K)
  (hκ:hasseDeriv 2 M=κ*M.derivative) (flat:δ.derivative=0)
  (dom:M.eval x=0) (lead:(X-C x)∣a) (mid:(X-C x)^2∣b)
  (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2)) ∧
  (R.eval x=δ.eval x*y→(X-C x)^7∣op a κ (M*(b*R^2+c*δ^2))):=by
 let ℓ:=X-C x
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have mid1:ℓ∣b:=(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans mid
 have low:ℓ∣c:=by
  have d:=dvd_sub ((dvd_pow_self ℓ (by decide:(4:ℕ)≠0)).trans root)
   (dvd_add (dvd_mul_of_dvd_left lead ((C y)^4)) (dvd_mul_of_dvd_left mid1 ((C y)^2)))
  rwa [add_sub_cancel_left] at d
 obtain ⟨A,ha⟩: ∃ A,a=ℓ*A:=lead
 obtain ⟨B,hb⟩: ∃ B,b=ℓ*B:=mid1
 obtain ⟨G,hc⟩: ∃ G,c=ℓ*G:=low
 have mb:ℓ∣B:=by
  rw[hb,pow_two] at mid
  exact (mul_dvd_mul_iff_left ln).mp mid
 have rc:ℓ^3∣A*(C y)^4+B*(C y)^2+G:=by
  apply (mul_dvd_mul_iff_left ln).mp
  rw[mul_add,mul_add,← mul_assoc,← mul_assoc ℓ B,← ha,← hb,← hc,← pow_succ']
  exact root
 rw[ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
  B6407ZeroMiddle.op_common_factor]
 refine ⟨dvd_mul_right _ _,fun on=> ?_⟩
 rw[show (7:ℕ)=3+4 by decide,pow_add]
 exact mul_dvd_mul dvd_rfl (op_local_dvd A B G δ R M κ hκ flat x y dom on
  (dvd_iff_isRoot.mp mb) rc)
theorem vop_m4 (a b c δ R M κ:K[X]) (x y:K) (hκ:hasseDeriv 2 M=κ*M.derivative)
  (flat:δ.derivative=0) (dom:M.eval x=0) (on:R.eval x=δ.eval x*y)
  (zr:δ.eval x=0) (aligned:δ∣(a*R).derivative)
  (mid:(X-C x)^2∣b) (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^5∣op a κ (M*(b*R^2+c*δ^2)):=by
 by_cases az:a.eval x=0
 ·exact (pow_dvd_pow _ (by decide:(5:ℕ)≤7)).trans
   ((vtag_m4 a b c δ R M κ x y hκ flat dom (dvd_iff_isRoot.mpr az) mid root).2 on)
 let l:=X-C x
 have lod:l∣M:=dvd_iff_isRoot.mpr dom
 have d2:l^2∣δ:=square_dvd_of_root_derivative_zero δ x zr flat
 have rr:R.eval x=0:=by rw[on,zr,zero_mul]
 have rd:R.derivative.eval x=0:=by
  have e:l∣(a*R).derivative:=(dvd_iff_isRoot.mpr (show IsRoot δ x from zr)).trans aligned
  have ev:=dvd_iff_isRoot.mp e
  rw[IsRoot,derivative_mul,eval_add,eval_mul,eval_mul,rr,mul_zero,zero_add] at ev
  exact (mul_eq_zero.mp ev).resolve_left az
 have r2:l^2∣R:=by
  obtain ⟨P,ep⟩:=(dvd_iff_isRoot.mpr (show IsRoot R x from rr))
  rw[ep,derivative_mul] at rd
  simp at rd
  rw[ep,pow_two]
  exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr rd)
 have shifted:l^2∣R+δ*C y:=dvd_add r2 (dvd_mul_of_dvd_left d2 _)
 let d:=a*(C y)^4+b*(C y)^2+c
 let J:=M*(b*(R+δ*C y)^2+d*δ^2)
 have h7:l^7∣J:=by
  rw[show (7:ℕ)=1+6 by decide,pow_add,pow_one]
  apply mul_dvd_mul lod
  apply dvd_add
  ·rw[show (6:ℕ)=2+2*2 by decide,pow_add,pow_mul]
   exact mul_dvd_mul mid (pow_dvd_pow_of_dvd shifted 2)
  ·apply (pow_dvd_pow _ (by decide:(6:ℕ)≤8)).trans
   rw[show (8:ℕ)=4+2*2 by decide,pow_add,pow_mul]
   exact mul_dvd_mul root (pow_dvd_pow_of_dvd d2 2)
 have eq:J=M*(b*R^2+c*δ^2)+(δ*C y^2)^2*(a*M):=by
  unfold J d
  rw[add_pow_char _ _ 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*M*b*δ^2*C y^2
 have e:op a κ J=op a κ (M*(b*R^2+c*δ^2)):=by
  have d0:(δ*C y^2).derivative=0:=by rw[derivative_mul,flat,derivative_square];ring
  rw[eq,op_add,op_mul_flat a κ _ _ (derivative_square _) (by rw[hasse2_square,d0];simp),
   op_aM _ _ _ hκ,mul_zero,add_zero]
 rw[←e]
 rw[show (7:ℕ)=4+3 by decide,pow_add] at h7
 obtain ⟨Wx,hz⟩:=h7
 rw[hz,mul_assoc,op_mul_flat a κ _ _ (derivative_fourth _) (hasse2_fourth _),
   show (5:ℕ)=4+1 by decide,pow_add,pow_one]
 apply mul_dvd_mul (dvd_refl _)
 rw[show l^3*Wx=l^2*(l*Wx) by ring,op,hasse2_mul,hasse2_square,derivative_square,derivative_mul (f:=l^2),derivative_square]
 apply dvd_iff_isRoot.mpr
 simp[IsRoot,l]
end
section
attribute [local irreducible] Ndom
namespace Twin
variable {s:KerD45Syzygy D} (f:Twin s)
theorem rootCancel51 {u a:ℕ} (x:K) {M P:K[X]} (md:M.derivative=C f.μ)
  (div:(X-C x)^(u+a)∣ M^u*P) (z:M.eval x=0):(X-C x)^a∣P:=by
 obtain ⟨G,eq⟩:=dvd_iff_isRoot.mpr (show IsRoot M x from z)
 have cp:IsCoprime (X-C x) G:=by
  apply (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  intro dt
  have rr:G.eval x=0:=dvd_iff_isRoot.mp dt
  have h:=congrArg (fun p:K[X]=>p.eval x) md
  rw[eq,derivative_mul] at h
  simp[rr,Ne.symm f.mn] at h
 rw[pow_add,eq,mul_pow,mul_assoc] at div
 exact (cp.pow).dvd_of_dvd_mul_left
  ((mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero _))).mp div)
theorem m4cut51 (i:I) (hi:i∈highPlaneSites s)
  (mid:(X-C (BinaryIRSProfile.domain i))^2∣D.gj 1)
  (root:(X-C (BinaryIRSProfile.domain i))^4∣D.gj 2*C (D.y i)^4+D.gj 1*C (D.y i)^2+D.gj 0):
  (X-C (BinaryIRSProfile.domain i))∣f.E ∨
  (X-C (BinaryIRSProfile.domain i))^2∣f.C0:=by
 let x:=BinaryIRSProfile.domain i
 let l:=X-C x
 have xn:Ndom.eval x=0:=locator_root i
 have gd:l∣loc (highPlaneSites s):=loc_factor _ _ hi
 have gn: ¬ l∣loc (off s):=by
  intro od
  have d:l^2∣Ndom:=by
   rw[loc_split s,pow_two]
   exact mul_dvd_mul (dvd_mul_of_dvd_right od _) gd
  obtain ⟨P,e⟩:=d
  have u:=f.md
  rw[e,derivative_mul,derivative_square,zero_mul,zero_add] at u
  have pc:=congrArg (fun p:K[X]=>p.eval x) u
  simp[l,Ne.symm f.mn] at pc
 by_cases dz:(delta s).eval x=0
 ·have dw:(delta s).derivative=0:=by rw[←f.dd,derivative_square]
  have on:s.R.eval x=(delta s).eval x*D.y i:=by
   have hp:=(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
   rw[KerD45Syzygy.isU0,U_eval] at hp
   unfold x
   rw[eq_neg_of_add_eq_zero_right hp,CharTwo.neg_eq,delta,eval_comp,eval_pow,eval_X]
  have v:l^5∣OpSite s f.κ:=vop_m4 (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
   x (D.y i) f.mh dw xn on dz ⟨_,syzygy_derivative s 2⟩ mid root
  rw[f.oe] at v
  left
  change l∣f.E
  rw[←pow_one l]
  refine f.rootCancel51 (u:=4) x f.md ?_ xn
  rw[loc_split s,mul_pow,mul_assoc]
  exact dvd_mul_of_dvd_right v _
 right
 have si:l^8∣(f.p^2+f.q*f.r)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2]
  exact m4_discr51 _ _ _ _ _ mid root
 have tf:l^4∣f.p^2+f.q*f.r:=by
  exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:(2:ℕ)≠0)).mp
   (by rw[←pow_mul];exact si)
 rw[f.ck] at tf
 have cp1:IsCoprime l (delta s):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  (fun h=>dz (dvd_iff_isRoot.mp h))
 have cp2:IsCoprime l (loc (off s)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr gn
 rw[show delta s*loc (highPlaneSites s)^2*loc (off s)^4*f.C0=
   (delta s*loc (off s)^4)*(loc (highPlaneSites s)^2*f.C0) by ring] at tf
 have df:=((cp1.mul_right cp2.pow_right).pow_left).dvd_of_dvd_mul_left tf
 refine f.rootCancel51 (u:=2) x f.md ?_ xn
 rw[loc_split s,mul_pow,mul_assoc];exact dvd_mul_of_dvd_right df _
end Twin
def markFour51 (D:KerD45Data) (i:I):Prop:=
  (X-C (BinaryIRSProfile.domain i))^2∣D.gj 1 ∧
  (X-C (BinaryIRSProfile.domain i))^4∣D.gj 2*C (D.y i)^4+D.gj 1*C (D.y i)^2+D.gj 0
noncomputable def baseFour51 {D:KerD45Data} (s:KerD45Syzygy D):Finset I:=
  (highPlaneSites s).filter fun i=> D.k i<3∧markFour51 D i
theorem Twin.baseFour51_dvd {s:KerD45Syzygy D} (f:Twin s):
  loc (baseFour51 s)∣f.E*f.C0^2:=by
 rw[←pow_one (loc _)]
 apply loc_dvd_pow
 intro i hi
 rw[pow_one]
 obtain ⟨inc,_,mb,mc⟩:=Finset.mem_filter.mp hi
 rcases f.m4cut51 i inc mb mc with a|b
 ·exact dvd_mul_of_dvd_left a _
 exact dvd_mul_of_dvd_right (((dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans b).trans
  (dvd_pow_self _ (by decide:(2:ℕ)≠0))) _
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common
open B6407Prefix B6407NativePlace.Fourth47 B6407Prefix.N47
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
variable {D:KerD45Data}
private theorem weightRaise (W j b i:ℕ)
  (a:j≤4) (e:b+j*1048575≤ W-1048574):
  b+j*(1048575+i)≤4*(1048575+i)+(W+1-5*1048575):=by
  have h:=Nat.mul_le_mul_right i a
  simp only[Nat.mul_add,show j*1048575=1048575*j from Nat.mul_comm _ _] at e ⊢
  norm_num at e ⊢
  omega
private theorem weightRaiseF (W j b i:ℕ)
  (a:j≤5) (e:b+j*1048575≤ W):
  b+j*(1048575+i)≤4*(1048575+i)+(W+1-5*1048575)+(1048575+i)-1:=by
  have h:=Nat.mul_le_mul_right i a
  simp only[Nat.mul_add,show j*1048575=1048575*j from Nat.mul_comm _ _] at e ⊢
  norm_num at e ⊢
  omega
theorem capNative51 (ct:ChartNative47 D) (ix:ℕ):
  let w:=1048575+ix
  let H:=4*w+cost D
  (h D).natDegree≤4∧(f D).natDegree≤5∧WeightedCap w H (h D) ∧
   WeightedCap w (H+w-1) (f D):=by
  dsimp only
  refine ⟨ct.hc.le,ct.fc,?_,?_⟩
  ·intro j ne
   have e:=ct.hw j ne
   have a:j≤4:=(le_natDegree_of_ne_zero ne).trans ct.hc.le
   exact weightRaise D.W_F j _ ix a e
  ·intro j ne
   have e:=ct.fw j ne
   have a:j≤5:=(le_natDegree_of_ne_zero ne).trans ct.fc
   exact weightRaiseF D.W_F j _ ix a e
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end Batch68BlockDarbouxPushRank51

section Batch68DarbouxM4Lift51
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s:KerD45Syzygy D} {t:K[X]}
section
private theorem order46 (a b c δ R M κ:K[X]) (x y:K)
  (hκ:hasseDeriv 2 M=κ*M.derivative) (flat:δ.derivative=0)
  (dom:M.eval x=0) (lead:(X-C x)∣a) (mid:(X-C x)^2∣b)
  (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2)) ∧
  (R.eval x=δ.eval x*y→(X-C x)^7∣op a κ (M*(b*R^2+c*δ^2))):=by
 let ℓ:=X-C x
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have mid1:ℓ∣b:=(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans mid
 have low:ℓ∣c:=by
  have d:=dvd_sub ((dvd_pow_self ℓ (by decide:(4:ℕ)≠0)).trans root)
   (dvd_add (dvd_mul_of_dvd_left lead ((C y)^4)) (dvd_mul_of_dvd_left mid1 ((C y)^2)))
  rwa [add_sub_cancel_left] at d
 obtain ⟨A,ha⟩: ∃ A,a=ℓ*A:=lead
 obtain ⟨B,hb⟩: ∃ B,b=ℓ*B:=mid1
 obtain ⟨G,hc⟩: ∃ G,c=ℓ*G:=low
 have mb:ℓ∣B:=by
  rw[hb,pow_two] at mid
  exact (mul_dvd_mul_iff_left ln).mp mid
 have rc:ℓ^3∣A*(C y)^4+B*(C y)^2+G:=by
  apply (mul_dvd_mul_iff_left ln).mp
  rw[mul_add,mul_add,← mul_assoc,← mul_assoc ℓ B,← ha,← hb,← hc,← pow_succ']
  exact root
 rw[ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
  B6407ZeroMiddle.op_common_factor]
 refine ⟨dvd_mul_right _ _,fun on=> ?_⟩
 rw[show (7:ℕ)=3+4 by decide,pow_add]
 exact mul_dvd_mul dvd_rfl (op_local_dvd A B G δ R M κ hκ flat x y dom on
  (dvd_iff_isRoot.mp mb) rc)
theorem peaks_E (f:Twin s):loc (peaks D)^3∣f.E:=by
 let S:=s
 let κ:=f.κ
 have hκ:=f.mh
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let G:=highPlaneSites S
 let H:=Ndom*(b*S.R^2+c*δ^2)
 let P:=op a κ H
 let w (i:I):=(if i∈G then 4 else 0)+(if 3≤ D.k i then 3 else 0)
 have dv (i:I) (_:i∈(Finset.univ:Finset I)):
   (X-C (BinaryIRSProfile.domain i))^(w i)∣P:=by
  have rb:=recv47 D i
  have md:=B6407HighThreeProfile.native_middle_contact (D:=D) i
  by_cases three:3≤ D.k i
  ·have ad:(X-C (BinaryIRSProfile.domain i))∣a:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1≤2*D.k i-5)).trans (D.pow_dvd_g2_of_k i)
   have dd:=order46 a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) hκ
    (derivative_comp_square _) (locator_root i) ad
    ((pow_dvd_pow _ (by omega:2≤2*D.k i-3)).trans md)
    ((pow_dvd_pow _ (by omega:4≤2*D.k i-1)).trans rb)
   by_cases good:i∈G
   ·simp only[w,if_pos good,if_pos three]
    exact dd.2 (in_plane_value S (Finset.mem_filter.mp good).1)
   ·simp only[w,if_neg good,if_pos three]
    exact dd.1
  by_cases good:i∈G
  ·obtain ⟨on,high⟩:=Finset.mem_filter.mp good
   have bd:(X-C (BinaryIRSProfile.domain i))∣b:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1≤2*D.k i-3)).trans md
   simp only[w,if_pos good,if_neg three]
   exact op_local_dvd a b c δ S.R Ndom κ hκ (derivative_comp_square _)
    (BinaryIRSProfile.domain i) (D.y i) (locator_root i) (in_plane_value S on)
    (dvd_iff_isRoot.mp bd) ((pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans rb)
  ·simp[w,good,three]
 have he:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i) =
   (loc G)^4*(loc (peaks D))^3:=by
  have gfil:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have pi (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
    x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[pi]
  rw[← Finset.prod_filter,← Finset.prod_filter,gfil,Finset.prod_pow,Finset.prod_pow]
  rfl
 apply (mul_dvd_mul_iff_left (pow_ne_zero 4 (loc_nonzero G))).mp
 change _∣loc (highPlaneSites s)^4*f.E
 rw[←f.oe,←he]
 apply Finset.prod_dvd_of_coprime
 ·intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have hn:y-x≠0:=sub_ne_zero.mpr (fun h=> hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹, ?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[← map_mul,inv_mul_cancel₀ hn,map_one]
 exact dv
theorem peaks_C (f:Twin s):loc (peaks D)^8∣f.C0^2:=by
 obtain ⟨ab,ac,bc⟩:=native_Wronskians s
 have hh:(f.p^2+f.q*f.r)^2=(delta s)^2*s.Q2.comp (X^2):=by
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2,ab,ac,bc]
  unfold delta KerD45Syzygy.Q2
  rw[add_comp,mul_comp,pow_comp]
  ring
 obtain ⟨R,e⟩:=peaks_Q s
 rw[f.ck,e] at hh
 refine ⟨R,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero
  (mul_ne_zero (delta_nonzero s) (pow_ne_zero 2 (loc_nonzero (highPlaneSites s))))
  (pow_ne_zero 4 (loc_nonzero (off s)))))
 rw[←mul_pow,hh]
 ring
theorem peaks_both (f:Twin s):loc (peaks D)^11∣f.E*f.C0^2:=
 by rw[show (11:ℕ)=3+8 by decide,pow_add];exact mul_dvd_mul (peaks_E f) (peaks_C f)
end
section
open B6407Prefix.Sphere47
theorem loc_coprime (g:K[X]) (A:Finset I) (hn:∀i∈A,g.eval (BinaryIRSProfile.domain i)≠0):
  IsCoprime g (loc A):=by
 apply IsCoprime.prod_right
 intro i hi
 let x:=BinaryIRSProfile.domain i
 have n:g.eval x≠0:=hn i hi
 refine ⟨C (g.eval x)⁻¹,-C (g.eval x)⁻¹*(g /ₘ (X-C x)),?_⟩
 have e:=modByMonic_add_div g (X-C x)
 rw[modByMonic_X_sub_C_eq_C_eval] at e
 change C (g.eval x)⁻¹*g+ -C (g.eval x)⁻¹*(g /ₘ (X-C x))*(X-C x)=1
 calc
  _=C (g.eval x)⁻¹*C (g.eval x):=by linear_combination -C (g.eval x)⁻¹*e
  _=1:=by rw[←map_mul,inv_mul_cancel₀ n,map_one]
end
section
def base (a b c:K[X]):=(a*c).derivative^2+(a*b).derivative*(b*c).derivative
def mix (a b c l m n:K[X]):=(a*l+c*n)^2+(a*m+b*n)*(b*l+c*m)
theorem base_pow (t h A B F:K[X]):
  base (t^4*(h*A)) (t^2*(h*B)) (h*F) =
  t^8*h^4*base A B F:=by
 have law (v W:K[X]):(v^2*W).derivative=v^2*W.derivative:=
  by rw[derivative_mul,derivative_square,zero_mul,zero_add]
 unfold base
 rw[show t^4*(h*A)*(h*F)=(t^2*h)^2*(A*F) by ring,
   show t^4*(h*A)*(t^2*(h*B))=(t^3*h)^2*(A*B) by ring,
   show t^2*(h*B)*(h*F)=(t*h)^2*(B*F) by ring,law,law,law]
 ring
theorem mix_pow (t h A B F l m n:K[X]):
  mix (t^4*(h*A)) (t^2*(h*B)) (h*F) l (t*m) (t^3*n) =
   t^6*h^2*mix A B F (t*l) m n:=by
 unfold mix
 ring
theorem jet (s:KerD45Syzygy D) (i j:Fin 3):
  (D.gj i*D.gj j).derivative*s.R=delta s*(D.gj i*Mi D j+D.gj j*Mi D i):=by
 have u:=syzygy_derivative s i
 have v:=syzygy_derivative s j
 rw[derivative_mul] at u v
 rw[derivative_mul]
 unfold delta Mi
 linear_combination D.gj i*v+D.gj j*u-CharTwo.two_eq_zero (R:=K[X])*D.gj i*D.gj j*s.R.derivative
def cap (s:KerD45Syzygy D) (f:Twin s):=loc (highPlaneSites s)^2*loc (off s)^4*f.C0
theorem flat_cap (f:Twin s) (fc:f.C0.derivative=0):
  (cap s f).derivative=0:=by
 simp only[cap,derivative_mul,derivative_square,derivative_fourth,fc,mul_zero,
  zero_mul,zero_add]
theorem base_wit (f:Twin s):base (D.gj 2) (D.gj 1) (D.gj 0)=(delta s)^2*(cap s f)^2:=by
 rw[base,←f.p2,←f.q2,←f.r2,←mul_pow,←add_pow_char _ _ 2,f.ck]
 unfold cap
 ring
theorem mix_wit (f:Twin s):
  mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)=s.R^2*(cap s f)^2:=by
 have e:base (D.gj 2) (D.gj 1) (D.gj 0)*s.R^2=(delta s)^2*
   mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2):=by
  unfold base mix
  rw[add_mul,←mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
   jet s 2 0,jet s 2 1,jet s 1 0]
  ring
 apply mul_left_cancel₀ (pow_ne_zero 2 (delta_nonzero s))
 rw[←e,base_wit]
 ring
end
section
open B6407Prefix.Sphere47
theorem clear_high (tp:TInput47 D t):
  IsCoprime t (loc (nativeHighSites D)):=
 loc_coprime t _ (fun i hi=>tp.clear i (Finset.mem_filter.mp hi).2)
theorem clear_peak (a:K[X]) (cp:IsCoprime a (loc (nativeHighSites D))):
  IsCoprime a (loc (peaks D)):=by
 apply cp.of_isCoprime_of_dvd_right
 rw[←pow_one (loc (peaks D))]
 apply loc_dvd_pow
 intro i hi
 rw[pow_one]
 exact loc_factor i _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans (by decide:2≤3)
  (Finset.mem_filter.mp hi).2⟩)
theorem site_low (f:Twin s) (fc:f.C0.derivative=0):
  op (D.gj 2) f.κ (Ndom*(D.gj 1*mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)
   +D.gj 0*base (D.gj 2) (D.gj 1) (D.gj 0))) =
   (loc (highPlaneSites s)^8*loc (off s)^8)*(f.E*f.C0^2):=by
 have hh:hasseDeriv 2 ((cap s f)^2)=0:=by rw[hasse2_square,flat_cap f fc,zero_pow (by decide:2≠0)]
 rw[mix_wit f,base_wit f,←mul_assoc (D.gj 1) (s.R^2),←mul_assoc (D.gj 0) ((delta s)^2),
   ←add_mul,←mul_assoc Ndom,mul_comm _ ((cap s f)^2),
   op_mul_flat _ _ _ _ (derivative_square _) hh]
 change (cap s f)^2*OpSite s f.κ=_
 rw[f.oe]
 unfold cap
 ring
end
section
theorem jet_deriv50 {A B H:K[X]} (tn:t≠0) (cp:IsCoprime t H)
  (pa:t^2∣(t*H*A).derivative) (pb:t^2∣(t*H*B).derivative):t∣(A*B).derivative:=by
 apply cp.dvd_of_dvd_mul_left
 apply (mul_dvd_mul_iff_left tn).mp
 rw[←pow_two,show t*(H*(A*B).derivative) =
   B*(t*H*A).derivative+A*(t*H*B).derivative by
  simp only[derivative_mul]
  linear_combination -(t.derivative*H+t*H.derivative)*A*B*CharTwo.two_eq_zero (R:=K[X])]
 exact dvd_add (dvd_mul_of_dvd_right pa _) (dvd_mul_of_dvd_right pb _)
theorem jet_base50 {A B F H:K[X]} (tn:t≠0) (cp:IsCoprime t H)
  (pa:t^2∣(t*H*A).derivative) (pb:t^2∣(t*H*B).derivative) (pc:t^2∣(t*H*F).derivative):
  t^2∣base A B F:=by
 exact dvd_add (pow_dvd_pow_of_dvd (jet_deriv50 tn cp pa pc) 2)
  (by rw[pow_two];exact mul_dvd_mul (jet_deriv50 tn cp pa pb) (jet_deriv50 tn cp pb pc))
theorem jet_mix50 {A B F H L m n:K[X]} (l:K[X]) (cp:IsCoprime t H)
  (pm:t∣H*m+L*F) (pn:t∣H*n+L*B) (pz:t∣L*A):
  t^2∣A*mix A B F (t*l) m n:=by
 obtain ⟨U,pu⟩:=pm
 obtain ⟨V,pv⟩:=pn
 obtain ⟨Z₀,hz⟩:=pz
 have pm:H*m=t*U+L*F:=by linear_combination pu-L*F*CharTwo.two_eq_zero (R:=K[X])
 have pn:H*n=t*V+L*B:=by linear_combination pv-L*B*CharTwo.two_eq_zero (R:=K[X])
 have num:H^2*(A*mix A B F (t*l) m n)=A*mix A B F (t*(H*l)) (H*m) (H*n):=by unfold mix;ring
 have cy:IsCoprime (t^2) (H^2):=cp.pow_left.pow_right
 apply cy.dvd_of_dvd_mul_left
 rw[num,pm,pn,mix,show A*(t*U+L*F)+B*(t*V+L*B)=
  t*(A*U+B*V+Z₀*F)+L*B^2 by linear_combination F*hz,
  show A*(t*(H*l))+F*(t*V+L*B)=t*(A*H*l+F*V)+F*L*B by ring,add_pow_char _ _ 2]
 refine ⟨A*((A*H*l+F*V)^2+(A*U+B*V+Z₀*F)*(B*H*l+F*U))+
  Z₀*(F^2*(A*U+B*V+Z₀*F)+B^2*(B*H*l+F*U)),?_⟩
 linear_combination t*(F^2*(A*U+B*V+Z₀*F)+B^2*(B*H*l+F*U))*hz +
  A*F^2*L^2*B^2*CharTwo.two_eq_zero (R:=K[X])
theorem jet_op50 {A H J:K[X]} (κ:K[X]) (tn:t≠0) (cp:IsCoprime t H)
  (pa:t^2∣(t*H*A).derivative) (pj:t^2∣A*J):t^2∣op A κ J:=by
 obtain ⟨W,hw⟩:=pa
 obtain ⟨Z₀,hz⟩:=pj
 have h2:=congrArg (fun x:K[X]=>x^2) hw
 simp only[derivative_mul,add_pow_char _ _ 2,mul_pow] at h2
 have sq:L κ (t^2)=t.derivative^2:=by rw[L,hasse2_square,derivative_square,mul_zero,add_zero]
 have cy:IsCoprime (t^2) (H^2):=cp.pow_left.pow_right
 apply cy.dvd_of_dvd_mul_left
 apply (mul_dvd_mul_iff_left (pow_ne_zero 2 tn)).mp
 rw[Span47.Square.op_L47,hz,Span47.delta_product,sq,derivative_square,zero_mul,add_zero]
 refine ⟨H^2*A*L κ Z₀+J*W^2+A*H.derivative^2*Z₀,?_⟩
 linear_combination J*h2-A*(t.derivative^2*H^2+t^2*H.derivative^2)*hz-
  t^4*A*H.derivative^2*Z₀*CharTwo.two_eq_zero (R:=K[X])
end
end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6407Prefix B6407Prefix.N47 B6407Prefix.Sphere47
open Darboux51.Push
theorem peakOrd51 (ct:ChartNative47 D) (i:I) (k:D.k i=3):
  (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 have b:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0:=by
  by_contra! h
  have a:residue (sh D i)=0:=by
   rw[shMap,resMap47,shifted_fibre,h.2]
   simp
  apply ct.fr i a
  rw[sfMap,resMap47,shifted_fibre,h.1]
  simp
 exact (B6407HighThreeProfile.order_three_fibre i k b).2.2.2
/-- The residual quartic needs just three orders at the marked direction.
The simple locator contributes the fourth order required by the operator. -/
def deepFour54 (D:KerD45Data) (i:I) (d:ℕ):Prop:=
  (X-C (BinaryIRSProfile.domain i))^(d+1)∣D.gj 1 ∧
  (X-C (BinaryIRSProfile.domain i))^(d+3)∣D.gj 2*C (D.y i)^4+D.gj 1*C (D.y i)^2+D.gj 0
namespace Twin
theorem m4Base54 (a b c δ R M κ:K[X]) (x y:K) (hκ:hasseDeriv 2 M=κ*M.derivative)
  (flat:δ.derivative=0) (dom:M.eval x=0)
  (mid:(X-C x)^2∣b) (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  X-C x∣op a κ (M*(b*R^2+c*δ^2)):=by
 let l:=X-C x
 have lod:l∣M:=dvd_iff_isRoot.mpr dom
 let d:=a*(C y)^4+b*(C y)^2+c
 let J:=M*(b*(R+δ*C y)^2+d*δ^2)
 have h3:l^3∣J:=by
  rw[show (3:ℕ)=1+2 by decide,pow_add,pow_one]
  exact mul_dvd_mul lod (dvd_add (dvd_mul_of_dvd_left mid _)
   (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide:(2:ℕ)≤4)).trans root) _))
 have eq:J=M*(b*R^2+c*δ^2)+(δ*C y^2)^2*(a*M):=by
  unfold J d
  rw[add_pow_char _ _ 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*M*b*δ^2*C y^2
 have e:op a κ J=op a κ (M*(b*R^2+c*δ^2)):=by
  have d0:(δ*C y^2).derivative=0:=by rw[derivative_mul,flat,derivative_square];ring
  rw[eq,op_add,op_mul_flat a κ _ _ (derivative_square _) (by rw[hasse2_square,d0];simp),
   op_aM _ _ _ hκ,mul_zero,add_zero]
 obtain ⟨W,hz⟩:=h3
 rw[←e,hz,show l^3*W=l^2*(l*W) by ring,op,hasse2_mul,hasse2_square,
  derivative_square,derivative_mul (f:=l^2),derivative_square]
 apply dvd_iff_isRoot.mpr
 simp[IsRoot,l]
theorem m4LowOp (a b c δ R M κ:K[X]) (x y:K) (hκ:hasseDeriv 2 M=κ*M.derivative)
  (flat:δ.derivative=0) (dom:M.eval x=0)
  (mid:(X-C x)^3∣b*(R+δ*C y)^2) (root:(X-C x)^3∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^4∣op a κ (M*(b*R^2+c*δ^2)):=by
 let l:=X-C x
 have lod:l∣M:=dvd_iff_isRoot.mpr dom
 let d:=a*(C y)^4+b*(C y)^2+c
 let J:=M*(b*(R+δ*C y)^2+d*δ^2)
 have h3:l^4∣J:=by
  rw[show (4:ℕ)=1+3 by decide,pow_add,pow_one]
  exact mul_dvd_mul lod (dvd_add mid
   (dvd_mul_of_dvd_left root _))
 have eq:J=M*(b*R^2+c*δ^2)+(δ*C y^2)^2*(a*M):=by
  unfold J d
  rw[add_pow_char _ _ 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*M*b*δ^2*C y^2
 have e:op a κ J=op a κ (M*(b*R^2+c*δ^2)):=by
  have d0:(δ*C y^2).derivative=0:=by rw[derivative_mul,flat,derivative_square];ring
  rw[eq,op_add,op_mul_flat a κ _ _ (derivative_square _) (by rw[hasse2_square,d0];simp),
   op_aM _ _ _ hκ,mul_zero,add_zero]
 rw[←e]
 exact op_fourth_dvd _ _ _ _ h3
variable {s:KerD45Syzygy D} (f:Twin s)
include f
theorem paid51 (i:I) (n:ℕ)
  (div:(X-C (BinaryIRSProfile.domain i))^n∣f.E*f.C0^2):
  n≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=
 (le_rootMultiplicity_iff (mul_ne_zero f.en (pow_ne_zero _ f.cn))).mpr div
theorem m4Triple (i:I) (hi:2≤ D.k i) (m:markFour51 D i)
  (lead:(X-C (BinaryIRSProfile.domain i))∣D.gj 2):
  3≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=by
  let x:=BinaryIRSProfile.domain i
  let l:=X-C x
  have xn:Ndom.eval x=0:=locator_root i
  have dw:(delta s).derivative=0:=by rw[←f.dd,derivative_square]
  have b:=vtag_m4 (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
   x (D.y i) f.mh dw xn lead m.1 m.2
  refine f.paid51 i 3 (dvd_mul_of_dvd_left (f.rootCancel51 (u:=4) x f.md ?_ xn) _)
  rw[loc_split s,mul_pow,mul_assoc,←f.oe]
  by_cases good:i∈planeIndices s
  ·exact dvd_mul_of_dvd_right (b.2 (in_plane_value s good)) _
  have od:l∣loc (off s):=loc_factor _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,good⟩)
  rw[pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right od _) _) b.1
theorem m4Tall (i:I) (d:ℕ)
  (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
  3*d≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)+4:=by
  by_cases dd:3*d≤4
  ·omega
  let x:=BinaryIRSProfile.domain i
  let l:=X-C x
  have b:l^(d*3)∣OpSite s f.κ:=by
   obtain ⟨A,u⟩:=div 2
   obtain ⟨B,v⟩:=div 1
   obtain ⟨C,w⟩:=div 0
   unfold OpSite
   rw[u,v,w]
   change _∣op (l^d*A) f.κ (Ndom*(l^d*B*s.R^2+l^d*C*(delta s)^2))
   rw[show Ndom*(l^d*B*s.R^2+l^d*C*(delta s)^2)=l^d*(Ndom*(B*s.R^2+C*(delta s)^2)) by ring,
     B6407ZeroMiddle.op_common_factor,pow_mul]
   exact dvd_mul_right _ _
  have u:3*d-4≤(f.E*f.C0^2).rootMultiplicity x:=by
   refine f.paid51 i _ (dvd_mul_of_dvd_left (f.rootCancel51 (u:=4) x f.md ?_ (locator_root i)) _)
   rw[loc_split s,mul_pow,mul_assoc,←f.oe,show 4+(3*d-4)=d*3 by omega]
   exact dvd_mul_of_dvd_right b _
  exact Nat.sub_le_iff_le_add.mp u
theorem deepCost54 (i:I) (hi:2≤D.k i) (d:ℕ) (deep:deepFour54 D i d)
  (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
  3*d≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=by
  let x:=BinaryIRSProfile.domain i
  let y:=D.y i
  let l:=X-C x
  obtain ⟨A,u⟩:=div 2
  obtain ⟨B,v⟩:=div 1
  obtain ⟨D₀,w⟩:=div 0
  have b:OpSite s f.κ=l^(3*d)*op A f.κ (Ndom*(B*s.R^2+D₀*(delta s)^2)):=by
   unfold OpSite
   rw[u,v,w]
   change op (l^d*A) f.κ (Ndom*(l^d*B*s.R^2+l^d*D₀*(delta s)^2))=_
   rw[show Ndom*(l^d*B*s.R^2+l^d*D₀*(delta s)^2)=l^d*(Ndom*(B*s.R^2+D₀*(delta s)^2)) by ring,
     B6407ZeroMiddle.op_common_factor,mul_comm 3 d,pow_mul]
  refine f.paid51 i _ (dvd_mul_of_dvd_left (f.rootCancel51 (u:=4) x f.md ?_ (locator_root i)) _)
  rw[loc_split s,mul_pow,mul_assoc,←f.oe,b,pow_add]
  by_cases good:i∈planeIndices s
  case neg=>
   have od:l∣loc (off s):=loc_factor _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,good⟩)
   exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right od _) _) (dvd_mul_right _ _)
  rw[mul_comm (l^4)]
  refine dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl ?_) _
  have dw:(delta s).derivative=0:=by rw[←f.dd,derivative_square]
  refine m4LowOp A B D₀ (delta s) s.R Ndom f.κ x y f.mh dw (locator_root i) ?_ ?_
  ·have m:l^1∣B:=by
    apply (mul_dvd_mul_iff_left (pow_ne_zero d (X_sub_C_ne_zero x))).mp
    rw[←pow_add,←v]
    exact deep.1
   have val:s.R.eval x=(delta s).eval x*y:=in_plane_value s good
   have n:l∣s.R+delta s*C y:=dvd_iff_isRoot.mpr (by
    rw[IsRoot,eval_add,eval_mul,eval_C,val,CharTwo.add_self_eq_zero])
   rw[show (3:ℕ)=1+2 by decide,pow_add,pow_one]
   rw[pow_one] at m
   exact mul_dvd_mul m (pow_dvd_pow_of_dvd n _)
  apply (mul_dvd_mul_iff_left (pow_ne_zero d (X_sub_C_ne_zero x))).mp
  rw[←pow_add,mul_add,mul_add,←mul_assoc,←mul_assoc _ B,←u,←v,←w]
  exact deep.2
end Twin
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end Batch68DarbouxM4Lift51

section Batch68FourthNatSites48
set_option linter.all false

section UnitBlockFourthPoleDuoCount50
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem joint_jet50 (x:Pin f w g P Az) {a₀:K} (h₀:a₀∈u.V) (hq:q=1∨q=2) (rt:IsCoprime (p.r a₀) v.t):
  Jet50 (x.d a₀ (u.good a₀ h₀).mem).D v.t:=by
 let d:=x.d a₀ (u.good a₀ h₀).mem
 obtain ⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.joint_charge47 x h₀ hq rt
 rw[x.m2 _ (u.good a₀ h₀).mem] at pe
 rw[x.m1 _ (u.good a₀ h₀).mem] at pm
 rw[x.c _ (u.good a₀ h₀).mem] at dc
 have l:7≤ u.V.card:=le_trans (by decide) u.size
 let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(e l).val
 let m:=fun l:Fin 7=>u.shift47 a₀ (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (i l:Fin 7) (h:i≠l):IsCoprime (v.t^2) (m l*n i-m i*n l):=by
  exact (u.joint_comp47 a₀ hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
 have ok (i:Fin 7):=T47.divis50 d.D v.t (p.r a₀) v.V p.r₁ A B M E m n i
  ((x.a a₀ (u.good a₀ h₀).mem).symm.trans pa) ((x.b a₀ (u.good a₀ h₀).mem).symm.trans pb) pm pe v.tn
  ((x.cform p a₀ (u.good a₀ h₀).mem _ _).symm.trans (u.shift_contact47 x h₀ (e i).property)) da db dc
  (p.r a₀*w.P (z i)) (C (a₀^q)+C ((z i)^q)) (by simp only[map_add,derivative_C,zero_add]) (by unfold m shift47 denom Reduced.u LinearJet.x;ring)
  (by unfold n Pencil.r LinearJet.x;linear_combination -C (a₀^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have sols:=T47.solve m n _ _ cop ok
 have one (R:K[X]) (h:v.t^2∣v.t*R):v.t∣R:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [←pow_two])
 exact ⟨A,B,M,E,_,_,(x.a a₀ (u.good a₀ h₀).mem).symm.trans pa,(x.b a₀ (u.good a₀ h₀).mem).symm.trans pb,
  pm,pe,rt.symm.mul_right v.cop,sols 5,sols 3,sols 1,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
structure Relief50 (t:K[X]) (f h H:BiPoly K):Prop where
 td:Taper t H 0
 hd:H.natDegree≤4
 cop:IsCoprime t (H.coeff 0)
 lift: ∃(g:K[X]) (A Z₀:BiPoly K),h=C g*H∧f=A+Z₀*H ∧
    Taper t A 0∧A.natDegree≤6∧Taper t Z₀ 1∧Z₀.natDegree≤2
def Part50 (t:K[X]) (H:BiPoly K) (m U D:ℕ) (Q:BiPoly K):Prop:=
 ∃P R:BiPoly K,Q=H^m*P+R∧P.natDegree≤ U∧Taper t R D
variable {t:K[X]} {H f h:BiPoly K} {s n J m U D:ℕ}
theorem Part50.sum {ι:Type} {I:Finset ι} (F:ι→ BiPoly K)
  (all:∀i∈I,Part50 t H m U D (F i)):Part50 t H m U D (∑i∈I,F i):=by
 classical
 induction I using Finset.induction_on with
 | empty=> exact ⟨0,0,by simp,by simp,fun _=>by simp⟩
 | @insert a S ha ih=>
  obtain ⟨P₁,R₁,p₁,d₁,t₁⟩:=all a (Finset.mem_insert_self _ _)
  obtain ⟨P₂,R₂,p₂,d₂,t₂⟩:=ih (fun i hi=>all i (Finset.mem_insert_of_mem hi))
  refine ⟨P₁+P₂,R₁+R₂,?_,(natDegree_add_le _ _).trans (max_le d₁ d₂),?_⟩
  ·rw[Finset.sum_insert ha,p₁,p₂];ring
  ·intro k;rw[coeff_add];exact dvd_add (t₁ k) (t₂ k)
theorem Relief50.slab (p:Relief50 t f h H) (ns:n≤ s) (sj:s≤ J)
  (j:ℕ) (js:j≤ s) (W:BiPoly K) (wd:W.natDegree≤ J-j):
  Part50 t H (s-n) (J+s+4*n) (J-n) (W*f^j*h^(s-j)):=by
 obtain ⟨g,A,Z₀,hg,fg,at₀,ad,zt,zd⟩:=p.lift
 rw[hg,fg,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply Part50.sum
 intro i hi
 have ij:i≤ j:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 let P:=W*A^i*Z₀^(j-i)*(↑(j.choose i):BiPoly K)*(C g)^(s-j)
 have e:W*(A^i*(Z₀*H)^(j-i)*↑(j.choose i))*(C g*H)^(s-j)=H^(s-i)*P:=by
  unfold P
  rw[mul_pow,mul_pow,show s-i=(j-i)+(s-j) by omega,pow_add]
  ring
 rw[e]
 by_cases lt:i≤ n
 ·refine ⟨H^(n-i)*P,0,by rw[add_zero,←mul_assoc (H^(s-n)) (H^(n-i)),←pow_add,show s-n+(n-i)=s-i by omega],?_,fun _=>by simp⟩
  have d1:(A^i).natDegree≤ i*6:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ ad
  have d2:(Z₀^(j-i)).natDegree≤(j-i)*2:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ zd
  have d3:(H^(n-i)).natDegree≤(n-i)*4:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ p.hd
  unfold P
  refine natDegree_mul_le.trans ((Nat.add_le_add d3 ?_).trans (show (n-i)*4+(J-j+i*6+(j-i)*2+0+0)≤ J+s+4*n by omega))
  repeat' first | exact d1 | exact d2 | exact wd | refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  all_goals simp[natDegree_pow]
 ·refine ⟨0,H^(s-i)*P,by rw[mul_zero,zero_add],by simp,?_⟩
  have tn:Taper t (↑(j.choose i):BiPoly K) 0:=Taper.small (by simp)
  have tg:Taper t (C g) 0:=Taper.small (by simp)
  have tap:=(p.td.pow (s-i)).mul ((((Taper.small (t:=t) wd).mul (at₀.pow i)).mul (zt.pow (j-i))).mul tn |>.mul (tg.pow (s-j)))
  intro k
  exact (pow_dvd_pow _ (by omega)).trans (tap k)
theorem Relief50.res {F G:ContactPoly K} (p:Relief50 t (F.coeff 0) (F.coeff 1) H)
  (ns:n≤ s) (sj:s≤ J) (gd:∀j,(G.coeff j).natDegree≤ J-j):
  Part50 t H (s-n) (J+s+4*n) (J-n) (F.resultant G 1 s):=by
 rw[resultant_deg1_char2]
 apply Part50.sum
 intro j hj
 exact p.slab ns sj j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _ (gd j)
end Fixed
end
end ProximityPrize.SubmissionBinaryLower.Pole48
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48 Pole48.Fixed
namespace Motion48
noncomputable section
section
set_option maxHeartbeats 2000000
variable {t:K[X]}
structure PoleJet50 (D:KerD45Data) (t:K[X]) where
 g:K[X]
 A:K[X]
 B:K[X]
 C₀:K[X]
 ρ:K[X]
 κ:K[X]
 cop:IsCoprime t C₀
 a:D.gj 2=t^4*(g*A)
 b:D.gj 1=t^2*(g*B)
 c:D.gj 0=g*C₀
 m:∃m:K[X],Mi D 1=t*m∧t∣m-κ*C₀
 n:∃n:K[X],Mi D 2=t^3*n∧t∣n-κ*B
 k:t∣κ*A
 da:t∣(g*A).derivative-ρ*A
 db:t∣(g*B).derivative-ρ*B
 dc:t∣(g*C₀).derivative-ρ*C₀
theorem pole_reduce50 (tn:t≠0) (jet:Jet50 D t)
  (simple:∀x:L₀,zmap x t=0→zmap x (D.gj 0)=0→zmap x (D.gj 0).derivative≠0):
  Nonempty (PoleJet50 D t):=by
 obtain ⟨A,B,m,n,H,W,ha,hb,hm,hn,cp,da,db,dc,pm,pn,pk⟩:=jet
 let g:=EuclideanDomain.gcd t (D.gj 0)
 have gt:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have gc:g∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 have gg:IsCoprime g (D.gj 0).derivative:=by
  apply (zcop _ _).mpr
  intro x
  by_cases h:zmap x g=0
  ·have van {p:K[X]} (d:g∣p):zmap x p=0:=by obtain ⟨u,rfl⟩:=d;rw[map_mul,h,zero_mul]
   exact .inr (simple x (van gt) (van gc))
  exact .inl h
 have div (a:K[X]) (da:t^2∣(t*H*a).derivative):g∣a:=by
  have d:=gt.trans (AbForce48.jet_deriv50 tn cp da dc)
  rw[derivative_mul] at d
  exact gg.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right gc a.derivative)).mp d)
 obtain ⟨a,rfl⟩:=div A da
 obtain ⟨b,rfl⟩:=div B db
 obtain ⟨c,hc⟩:=gc
 have cg:IsCoprime t c:=by
  apply (zcop _ _).mpr
  intro x
  by_contra! h
  have cn:zmap x (D.gj 0)=0:=by rw[hc,map_mul,h.2,mul_zero]
  have gn:zmap x g=0:=by
   unfold g
   rw[EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,h.1,cn]
   ring
  apply simple x h.1 cn
  rw[hc,derivative_mul,map_add,map_mul,map_mul,h.2,gn]
  ring
 rw[hc] at dc pm
 have dh:t∣(t*H).derivative*g:=by
  apply cg.dvd_of_dvd_mul_right
  rw[mul_assoc]
  rw[derivative_mul] at dc
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right t H) (g*c).derivative)).mp
   ((dvd_pow_self _ (by decide:2≠0)).trans dc)
 obtain ⟨L,hl⟩:=dh
 obtain ⟨U,V,uv⟩:=cp
 have inv (p r:K[X]) (d:t∣H*p+r):t∣p-(-V)*r:=by
  rw[show p-(-V)*r=V*(H*p+r)+t*(U*p) by linear_combination -p*uv]
  exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_right _ _)
 have der (p:K[X]) (dp:t^2∣(t*H*(g*p)).derivative):t∣(g*p).derivative-(-V*L)*p:=by
  rw[derivative_mul,←mul_assoc (t*H).derivative g,hl,pow_two,add_comm]
   at dp
  rw[mul_assoc t H,mul_assoc t L,←mul_add] at dp
  rw[mul_assoc (-V) L]
  exact inv _ _ ((mul_dvd_mul_iff_left tn).mp dp)
 refine ⟨⟨g,a,b,c,-V*L,-V*(W*g),cg,ha,hb,hc,⟨m,hm,?_⟩,⟨n,hn,?_⟩,?_,der _ da,der _ db,der _ dc⟩⟩
 ·rw[mul_assoc (-V),mul_assoc W]
  exact inv _ _ pm
 ·rw[mul_assoc (-V),mul_assoc W]
  exact inv _ _ pn
 ·rw[mul_assoc (-V),mul_assoc W]
  exact dvd_mul_of_dvd_right pk _
end
section
set_option maxHeartbeats 700000
variable {t:K[X]}
theorem taper_sum50 {A B:BiPoly K} {d:ℕ} (a:Taper t A d) (b:Taper t B d):
  Taper t (A+B) d:=fun k=>by rw[coeff_add];exact dvd_add (a k) (b k)
theorem taper_mono50 {d i:ℕ} {u:K[X]} (h:t^(i-d)∣u):
  Taper t (C u*X^i) d:=by
 intro k
 rw[coeff_C_mul_X_pow]
 split_ifs with e
 ·subst k;exact h
 ·exact dvd_zero _
theorem taper_gen50 (t:K[X]) (k:ℕ) (u:K[X]):Taper t (C (t^k*u)*X^k) 0:=by
 apply taper_mono50
 rw[Nat.sub_zero]
 exact dvd_mul_right _ _
theorem tap_const50 (u t:K[X]):Taper t (C u) 0:=Taper.small (by simp)
theorem deg_mono50 (d:ℕ) (u:K[X]) {i:ℕ} (id:i≤ d):
  (C u*X^i).natDegree≤ d:=by
 apply natDegree_mul_le.trans
 simpa using id
theorem pole_expand50 (p:PoleJet50 D t):
  ∃H,Relief50 t D.f0 D.f1 H:=by
 obtain ⟨m,hm,α₂,hα₂⟩:=p.m
 obtain ⟨n,hn,α₄,hα₄⟩:=p.n
 obtain ⟨α₆,hα₆⟩:=p.k
 obtain ⟨α₅,hα₅⟩:=p.da
 obtain ⟨α₃,hα₃⟩:=p.db
 obtain ⟨α₁,hα₁⟩:=p.dc
 let H:BiPoly K:=C (t^4*p.A)*X^4+C (t^2*p.B)*X^2+C p.C₀
 let A:BiPoly K:=C (Mi D 0)+C (t^1*α₁)*X^1+C (t^2*α₂)*X^2+C (t^3*α₃)*X^3+
  C (t^4*α₄)*X^4+C (t^5*α₅)*X^5+C (t^6*(-α₆))*X^6
 let W:BiPoly K:=C p.ρ*X^1+C (t*p.κ)*X^2
 refine ⟨H,?_,?_,?_,⟨p.g,A,W,?_,?_,?_,?_,?_,?_⟩⟩
 ·unfold H
  exact taper_sum50 (taper_sum50 (taper_mono50 (dvd_mul_right _ _)) (taper_mono50 (dvd_mul_right _ _))) (tap_const50 _ _)
 ·unfold H
  exact (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (deg_mono50 _ _ (by decide)) (deg_mono50 _ _ (by decide)))) (by simp))
 ·simpa [H,coeff_add,coeff_C_mul_X_pow] using p.cop
 ·rw[h0,p.a,p.b,p.c]
  unfold H
  simp only[map_mul]
  ring
 ·rw[Projective47.f0,p.c,p.b,p.a,hm,hn,show derivative (t^2*(p.g*p.B))=t^2*(p.g*p.B).derivative by rw[derivative_mul,derivative_square,zero_mul,zero_add],
   show derivative (t^4*(p.g*p.A))=t^4*(p.g*p.A).derivative by rw[derivative_mul,derivative_fourth,zero_mul,zero_add]]
  rw[sub_eq_iff_eq_add.mp hα₁,sub_eq_iff_eq_add.mp hα₂,sub_eq_iff_eq_add.mp hα₃,
   sub_eq_iff_eq_add.mp hα₄,sub_eq_iff_eq_add.mp hα₅]
  unfold H W A
  simp only[map_mul,map_add,map_neg,map_pow]
  have q:=congrArg (C:K[X]→+*(BiPoly K)) hα₆
  simp only[map_mul] at q
  linear_combination -(C t)^5*(X:BiPoly K)^6*q
 ·exact taper_sum50 (taper_sum50 (taper_sum50 (taper_sum50 (taper_sum50 (taper_sum50 (tap_const50 (Mi D 0) t) (taper_gen50 t 1 α₁)) (taper_gen50 t 2 α₂)) (taper_gen50 t 3 α₃)) (taper_gen50 t 4 α₄)) (taper_gen50 t 5 α₅)) (taper_gen50 t 6 (-α₆))
 ·have plus {u v:BiPoly K}:u.natDegree≤6→v.natDegree≤6→(u+v).natDegree≤6:=fun a b=>(natDegree_add_le _ _).trans (max_le a b)
  exact plus (plus (plus (plus (plus (plus (show (C (Mi D 0):BiPoly K).natDegree≤6 by simp) (deg_mono50 6 (t^1*α₁) (i:=1) (by decide))) (deg_mono50 6 (t^2*α₂) (i:=2) (by decide))) (deg_mono50 6 (t^3*α₃) (i:=3) (by decide))) (deg_mono50 6 (t^4*α₄) (i:=4) (by decide))) (deg_mono50 6 (t^5*α₅) (i:=5) (by decide))) (deg_mono50 6 (t^6*(-α₆)) (i:=6) (by decide))
 ·unfold W
  apply taper_sum50
  ·exact taper_mono50 (i:=1) (u:=p.ρ) (one_dvd _)
  ·exact taper_mono50 (i:=2) (u:=t*p.κ) (by change t^1∣t*p.κ;rw[pow_one];exact dvd_mul_right _ _)
 ·unfold W
  exact (natDegree_add_le _ _).trans (max_le (deg_mono50 _ _ (by decide)) (deg_mono50 _ _ (by decide)))
theorem relief_down50 {F G H:BiPoly K} (h:Relief50 t F G H) {u:K[X]} (ut:u∣t):Relief50 u F G H:=by
 have act {q:ℕ} {A:BiPoly K} (v:Taper t A q):Taper u A q:=fun k=>(pow_dvd_pow_of_dvd ut _).trans (v k)
 obtain ⟨g,A,Z₀,hm,fm,at₀,ad,zt,zd⟩:=h.lift
 exact ⟨act h.td,h.hd,h.cop.of_isCoprime_of_dvd_left ut,⟨g,A,Z₀,hm,fm,act at₀,ad,act zt,zd⟩⟩
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
section
variable {t:K[X]} {H f h P Q R:BiPoly K} {s n J m U D:ℕ}
theorem Taper.pull50 (tap:Taper t H 0) (cp:IsCoprime t (H.coeff 0))
  (pd:P.natDegree≤ U)
  (part:∀l≤ U,t^(l-D)∣(H*P).coeff l):Taper t P D:=by
 intro l
 induction l using Nat.strong_induction_on with
 | ind l ih=>
  by_cases ok:l≤ U
  ·have h:=part l ok
   rw[coeff_mul,←Finset.sum_erase_add _ _ (show (0,l)∈_root_.Finset.HasAntidiagonal.antidiagonal l by simp)] at h
   apply cp.pow_left.dvd_of_dvd_mul_left
   refine (dvd_add_right ?_).mp h
   apply Finset.dvd_sum
   intro jk hj
   have ⟨ne,hj⟩:=Finset.mem_erase.mp hj
   obtain ⟨j,k⟩:=jk
   have e:j+k=l:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hj
   have lt:k< l:=by by_contra! h;exact ne (by simp[show j=0 by omega,show k=l by omega])
   have a:=mul_dvd_mul (tap j) (ih k lt)
   rw[←pow_add] at a
   exact (pow_dvd_pow _ (by omega)).trans a
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< l)]
   exact dvd_zero _
theorem proj_taper50 (e:K[X]) (rt:Taper t R D):Taper t (projection e R) (D+1):=by
 intro k
 rw[proj_coeff]
 have dp:=span_dvd e _ t ((k-D)/2) ((pow_dvd_pow _ (by omega:2*((k-D)/2)≤ k-D)).trans (rt k))
 exact (pow_dvd_pow _ (by omega:k-(D+1)≤2*((k-D)/2))).trans dp
theorem part_order50 (e:K[X]) (part:Part50 t H m U D Q) (even:m%2=0)
  (ht:Taper t H 0) (cp:IsCoprime t (H.coeff 0))
  (low:∀l≤ U,t^(l-(D+1))∣(projection e Q).coeff l):
  Taper t (projection e Q) (D+1):=by
 obtain ⟨P,R,eQ,pd,rt⟩:=part
 have hp:dXBi (H^m)=0:=by
  rw[show m=m/2+m/2 by omega,pow_add,dXBi_mul,mul_comm (H^(m/2)),CharTwo.add_self_eq_zero]
 have eq:projection e Q= H^m*projection e P+projection e R:=by
  have d:dXBi (H^m*P+R)=dXBi (H^m*P)+dXBi R:=by apply Polynomial.ext;intro k;rw[coeff_dXBi,coeff_add,derivative_add,coeff_add,coeff_dXBi,coeff_dXBi]
  rw[eQ,projection,d,dXBi_mul,hp,projection,projection]
  ring
 have ht0:Taper t (H^m) 0:=by simpa using ht.pow m
 have cp0:IsCoprime t ((H^m).coeff 0):=by rw[coeff_zero_eq_eval_zero,eval_pow,←coeff_zero_eq_eval_zero];exact cp.pow_right
 have dp:(projection e P).natDegree≤ U:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw[proj_coeff,coeff_eq_zero_of_natDegree_lt (pd.trans_lt hk),derivative_zero,mul_zero,zero_add]
 have at₀:=proj_taper50 e rt
 have pt:Taper t (projection e P) (D+1):=by
  apply ht0.pull50 cp0 dp
  intro l hl
  have hy:=low l hl
  rw[eq,coeff_add] at hy
  exact (dvd_add_left (at₀ l)).mp hy
 intro k
 rw[eq,coeff_add]
 exact dvd_add (by simpa using (ht0.mul pt) k) (at₀ k)
end
section
def bonus50 (s J k:ℕ):=min (3*s/10-1) ((k-J-(s+16))/8)
def steps50 (s J k:ℕ):=(k-J)/2+bonus50 s J k
def Col50 (s J d:ℕ):=
 Σ k:Fin (J+4*s+1),Fin ((2*s-steps50 s J k.val)*d)
instance (s J d:ℕ):Fintype (Col50 s J d):=by unfold Col50;infer_instance
def equations50 (e t:K[X]) (s J:ℕ):
  BiPoly K →ₗ[K] (Col50 s J t.natDegree→ K) where
 toFun Q k:=((span e (Q.coeff k.1))%ₘ(t^(4*s))).coeff
  (2*(steps50 s J k.1.val*t.natDegree+k.2))
 map_add' Q R:=by
  funext k
  simp only[coeff_add,span,derivative_add,mul_add,add_add_add_comm,
   add_modByMonic,Pi.add_apply]
 map_smul' c Q:=by
  funext k
  simp only[Polynomial.coeff_smul,span,derivative_smul,mul_smul_comm,←smul_add,
   smul_modByMonic,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
open B6402MissedFibres
theorem span50 (e t:K[X]) (s J:ℕ) (monic:Monic t) (de:e.derivative=1)
  (Q:BiPoly K) (qd:Q.natDegree≤ J+4*s)
  (base:∀k,(∀l< k,t^(4*s)∣(projection e Q).coeff l)→
    t^(2*steps50 s J k)∣(projection e Q).coeff k)
  (zero:equations50 e t s J Q=0):
  C (t^(4*s))∣projection e Q:=by
 refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases kn:k≤ J+4*s
  ·have h:=base k ih
   rw[show 4*s=2*(2*s) by omega]
   have dl:t^(2*steps50 s J k)∣span e (Q.coeff k):=by rw[proj_coeff] at h;exact h
   have ei:span e (span e (Q.coeff k))=span e (Q.coeff k):=by
    rw[span,span_flat _ _ de,mul_zero,add_zero]
   have pp:=slice_cancel e (span e (Q.coeff k)) t (steps50 s J k) (2*s) de dl monic (by
    intro i
    rw[ei,show 2*(2*s)=4*s by omega]
    exact congrFun zero ⟨⟨k,Nat.lt_succ_of_le kn⟩,i⟩)
   rw[ei] at pp
   rw[proj_coeff]
   exact pp
  ·rw[proj_coeff,coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),derivative_zero,mul_zero,zero_add]
   exact dvd_zero _
theorem tests50 (e t:K[X]) (s J:ℕ) (monic:Monic t) (de:e.derivative=1)
  (h f H Q:BiPoly K) (fl:flow f h Q=0)
  (fx:dXBi f=0) (cop:IsCoprime (C t) (projection e h))
  (qd:Q.natDegree≤ J+4*s) (tap:Taper t Q J)
  (even:s%2=0) (sj:s≤ J) (cp:Relief50 t f h H)
  (part:∀n≤ s,Part50 t H (s-n) (J+s+4*n) (J-n) Q)
  (zero:equations50 e t s J Q=0):
  C (t^(4*s))∣Q:=by
 apply recover t e h f Q fl fx cop
 refine span50 e t s J monic de Q qd ?_ zero
 intro k ih
 by_cases hb:bonus50 s J k=0
 ·rw[proj_coeff,steps50,hb,add_zero]
  exact span_dvd e _ t _ ((pow_dvd_pow _ (by omega:2*((k-J)/2)≤ k-J)).trans (tap k))
 let n:=2*(bonus50 s J k+1)
 have bd:n≤ s∧J+s+4*n< k∧s+5*n≤4*s:=by
  unfold n
  unfold bonus50 at *
  omega
 have ep:=part_order50 e (part n bd.1) (by unfold n;omega) cp.td cp.cop (by
  intro l hl
  exact (pow_dvd_pow _ (by omega:l-(J-n+1)≤4*s)).trans (ih l (by omega)))
 exact (pow_dvd_pow _ (by unfold steps50;unfold n;omega:2*steps50 s J k≤ k-(J-n+1))).trans (ep k)
end
section
structure Duo50 (t e:K[X]) (f h H:BiPoly K):Prop where
 td:Taper t H 0
 hd:H.natDegree≤4
 cop:IsCoprime t (H.coeff 0)
 lift: ∃(g:K[X]) (A Z₀:BiPoly K),h=C g*H∧f=C (e^2)*A+Z₀*H ∧
    Taper t A 0∧A.natDegree≤5∧Taper t Z₀ 1∧Z₀.natDegree≤1
def Pair50 (t e:K[X]) (H:BiPoly K) (m U D n:ℕ) (Q:BiPoly K):Prop:=
 ∃P R:BiPoly K,Q=H^m*P+C (e^(2*n))*R∧P.natDegree≤ U∧Taper t R D
variable {t e:K[X]} {H f h:BiPoly K} {s n J m U D:ℕ}
theorem Pair50.sum {ι:Type} {I:Finset ι} (F:ι→ BiPoly K)
  (all:∀i∈I,Pair50 t e H m U D n (F i)):Pair50 t e H m U D n (∑i∈I,F i):=by
 classical
 induction I using Finset.induction_on with
 | empty=> exact ⟨0,0,by simp,by simp,fun _=>by simp⟩
 | @insert a S ha ih=>
  obtain ⟨P₁,R₁,p₁,d₁,t₁⟩:=all a (Finset.mem_insert_self _ _)
  obtain ⟨P₂,R₂,p₂,d₂,t₂⟩:=ih (fun i hi=>all i (Finset.mem_insert_of_mem hi))
  refine ⟨P₁+P₂,R₁+R₂,?_,(natDegree_add_le _ _).trans (max_le d₁ d₂),?_⟩
  ·rw[Finset.sum_insert ha,p₁,p₂];ring
  ·intro k;rw[coeff_add];exact dvd_add (t₁ k) (t₂ k)
theorem Duo50.slab (p:Duo50 t e f h H) (ns:n≤ s) (sj:s≤ J)
  (j:ℕ) (js:j≤ s) (W:BiPoly K) (wd:W.natDegree≤ J-j):
  Pair50 t e H (s-n) (J+4*n) (J-n) n (W*f^j*h^(s-j)):=by
 obtain ⟨g,A,Z₀,hg,fg,at₀,ad,zt,zd⟩:=p.lift
 rw[hg,fg,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply Pair50.sum
 intro i hi
 have ij:i≤ j:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 let P₀:=W*A^i*Z₀^(j-i)*(↑(j.choose i):BiPoly K)*(C g)^(s-j)
 let P:=(C (e^2))^i*P₀
 have ei:W*((C (e^2)*A)^i*(Z₀*H)^(j-i)*↑(j.choose i))*(C g*H)^(s-j)=H^(s-i)*P:=by
  unfold P P₀
  rw[mul_pow,mul_pow,show s-i=(j-i)+(s-j) by omega,pow_add]
  ring
 rw[ei]
 by_cases lt:i≤ n
 ·refine ⟨H^(n-i)*P,0,by rw[mul_zero,add_zero,←mul_assoc (H^(s-n)) (H^(n-i)),←pow_add,show s-n+(n-i)=s-i by omega],?_,fun _=>by simp⟩
  have d1:(A^i).natDegree≤ i*5:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ ad
  have d2:(Z₀^(j-i)).natDegree≤(j-i)*1:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ zd
  have d3:(H^(n-i)).natDegree≤(n-i)*4:=by rw[natDegree_pow];exact Nat.mul_le_mul_left _ p.hd
  unfold P P₀
  refine natDegree_mul_le.trans ((Nat.add_le_add d3 ?_).trans (show (n-i)*4+(0+(J-j+i*5+(j-i)*1+0+0))≤ J+4*n by omega))
  repeat' first | exact d1 | exact d2 | exact wd | refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  all_goals simp[natDegree_pow]
 ·refine ⟨0,H^(s-i)*P₀*(C (e^2))^(i-n),?_,by simp,?_⟩
  ·rw[mul_zero,zero_add,pow_mul,map_pow]
   unfold P
   rw[show (C (e^2))^i=(C (e^2))^n*(C (e^2))^(i-n) by rw[←pow_add,Nat.add_sub_of_le (by omega)]]
   ring
  have tn:Taper t (↑(j.choose i):BiPoly K) 0:=Taper.small (by simp)
  have tg:Taper t (C g) 0:=Taper.small (by simp)
  have tap:=(p.td.pow (s-i)).mul ((((Taper.small (t:=t) wd).mul (at₀.pow i)).mul (zt.pow (j-i))).mul tn |>.mul (tg.pow (s-j)))
  have ta:Taper t ((C (e^2))^(i-n)) 0:=Taper.small (by simp[natDegree_pow])
  intro k
  exact (pow_dvd_pow _ (by omega)).trans ((tap.mul ta) k)
theorem Duo50.res {F G:ContactPoly K} (p:Duo50 t e (F.coeff 0) (F.coeff 1) H)
  (ns:n≤ s) (sj:s≤ J) (gd:∀j,(G.coeff j).natDegree≤ J-j):
  Pair50 t e H (s-n) (J+4*n) (J-n) n (F.resultant G 1 s):=by
 rw[resultant_deg1_char2]
 apply Pair50.sum
 intro j hj
 exact p.slab ns sj j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) _ (gd j)
end
section
variable {t T E:K[X]} {H f h P Q R:BiPoly K} {s n J m U D:ℕ}
theorem Taper.pullDuo (tap:Taper t H 0) (cp:IsCoprime t (H.coeff 0))
  (et:E∣t) (d:ℕ) (pd:P.natDegree≤ U)
  (part:∀l≤ U,t^(l-D)*E^d∣(H*P).coeff l): ∀l,t^(l-D)*E^d∣P.coeff l:=by
 intro l
 induction l using Nat.strong_induction_on with
 | ind l ih=>
  by_cases ok:l≤ U
  ·have h:=part l ok
   rw[coeff_mul,←Finset.sum_erase_add _ _ (show (0,l)∈_root_.Finset.HasAntidiagonal.antidiagonal l by simp)] at h
   apply (cp.pow_left.mul_left (cp.of_isCoprime_of_dvd_left et).pow_left).dvd_of_dvd_mul_left
   refine (dvd_add_right ?_).mp h
   apply Finset.dvd_sum
   intro jk hj
   have ⟨ne,hj⟩:=Finset.mem_erase.mp hj
   obtain ⟨j,k⟩:=jk
   have e:j+k=l:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hj
   have lt:k< l:=by by_contra! h;exact ne (by simp[show j=0 by omega,show k=l by omega])
   have a:=mul_dvd_mul (tap j) (ih k lt)
   rw[←mul_assoc,←pow_add] at a
   exact (mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_refl _)).trans a
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< l)]
   exact dvd_zero _
theorem pair_order50 (e:K[X]) (part:Pair50 t E H m U D n Q) (et:E∣t) {r:ℕ} (rn:r≤ n) (even:m%2=0)
  (ht:Taper t H 0) (cp:IsCoprime t (H.coeff 0))
  (low:∀l≤ U,t^(l-(D+1))*E^(2*r)∣(projection e Q).coeff l):
  ∀l,t^(l-(D+1))*E^(2*r)∣(projection e Q).coeff l:=by
 obtain ⟨P,R,eQ,pd,rt⟩:=part
 have hp:dXBi (H^m)=0:=by
  rw[show m=m/2+m/2 by omega,pow_add,dXBi_mul,mul_comm (H^(m/2)),CharTwo.add_self_eq_zero]
 have eq:projection e Q= H^m*projection e P+C (E^(2*n))*projection e R:=by
  let b:BiPoly K:=C (E^(2*n))
  have d:dXBi (H^m*P+b*R)=dXBi (H^m*P)+dXBi (b*R):=by apply Polynomial.ext;intro k;rw[coeff_dXBi,coeff_add,derivative_add,coeff_add,coeff_dXBi,coeff_dXBi]
  have hb:dXBi b=0:=by
   apply Polynomial.ext;intro k
   simp only[b,coeff_dXBi,coeff_C,coeff_zero]
   split<;>simp only[even_pow,derivative_zero]
  rw[eQ,projection,d,dXBi_mul,dXBi_mul b,hp,hb,projection,projection]
  unfold b
  ring
 have ht0:Taper t (H^m) 0:=by simpa using ht.pow m
 have cp0:IsCoprime t ((H^m).coeff 0):=by rw[coeff_zero_eq_eval_zero,eval_pow,←coeff_zero_eq_eval_zero];exact cp.pow_right
 have dp:(projection e P).natDegree≤ U:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw[proj_coeff,coeff_eq_zero_of_natDegree_lt (pd.trans_lt hk),derivative_zero,mul_zero,zero_add]
 have at₀(l:ℕ):t^(l-(D+1))*E^(2*r)∣(C (E^(2*n))*projection e R).coeff l:=by
  rw[coeff_C_mul,mul_comm (E^(2*n))]
  exact mul_dvd_mul (proj_taper50 e rt l) (pow_dvd_pow _ (by omega))
 have pt:∀l,t^(l-(D+1))*E^(2*r)∣(projection e P).coeff l:=by
  apply ht0.pullDuo cp0 et _ dp
  intro l hl
  have hy:=low l hl
  rw[eq,coeff_add] at hy
  exact (dvd_add_left (at₀ l)).mp hy
 intro k
 rw[eq,coeff_add]
 refine dvd_add ?_ (at₀ k)
 rw[coeff_mul]
 apply Finset.dvd_sum
 intro jk hj
 obtain ⟨j,l⟩:=jk
 have e:j+l=k:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hj
 have a:=mul_dvd_mul (ht0 j) (pt l)
 rw[←mul_assoc,←pow_add] at a
 exact (mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_refl _)).trans a
end
section
theorem slice_duo (e P t a:K[X]) (n:ℕ) (de:e.derivative=1)
  (an:a≠0) (dl:a^2∣P) (at₀:a∣t^n) (monic:Monic t)
  (test:∀i:Fin (n*t.natDegree-a.natDegree),
   ((span e P)%ₘ(t^(2*n))).coeff (2*(a.natDegree+i))=0):
  t^(2*n)∣span e P:=by
 have hd:=span_dvd e P a 1 (by rwa [mul_one])
 let R:=(span e P)%ₘ(t^(2*n))
 have mon:=monic.pow (2*n)
 have flat:R.derivative=0:=mod_flat _ _ mon (span_flat _ _ de) (even_pow _ _)
 apply (modByMonic_eq_zero_iff_dvd mon).mp
 change R=0
 by_contra rn
 have div:a^2∣R:=by
  unfold R
  rw[modByMonic_eq_sub_mul_div]
  exact dvd_sub hd (dvd_mul_of_dvd_left (show a^2∣t^(2*n) by rw[mul_comm 2 n,pow_mul];exact pow_dvd_pow_of_dvd at₀ _) _)
 have low:=natDegree_le_of_dvd div rn
 have high:degree R< degree (t^(2*n)):=degree_modByMonic_lt _ mon
 rw[degree_eq_natDegree rn,degree_eq_natDegree mon.ne_zero,Nat.cast_lt,natDegree_pow] at high
 rw[natDegree_pow] at low
 have eq:R.coeff R.natDegree=0:=by
  rcases (show ∃m:ℕ,R.natDegree=2*m∨R.natDegree=2*m+1 from ⟨R.natDegree/2,by omega⟩)
    with ⟨m,hm|hm⟩
  ·rw[mul_assoc] at high
   have h:m-a.natDegree< n*t.natDegree-a.natDegree:=by omega
   have e:=test ⟨_,h⟩
   change R.coeff (2*(a.natDegree+(m-a.natDegree)))=0 at e
   rwa [show 2*(a.natDegree+(m-a.natDegree))=R.natDegree by omega] at e
  ·have h:=congrArg (fun Q:K[X]=>Q.coeff (2*m)) flat
   simp only[coeff_derivative,coeff_zero,Nat.cast_mul,Nat.cast_ofNat,
    CharTwo.two_eq_zero (R:=K),zero_mul,zero_add,mul_one] at h
   rwa [hm]
 exact leadingCoeff_ne_zero.mpr rn eq
def unit50 (s J k:ℕ):=min (2*s/5) ((k-J)/8-1)
def lo50 (s J k:ℕ):=5*unit50 s J k
def hi50 (s J k:ℕ):=min (2*s) (7*unit50 s J k)
def debit50 (s J k d l:ℕ):=lo50 s J k*d+(hi50 s J k-lo50 s J k)*l
def Price50 (s J d l:ℕ):=
 Σ k:Fin (J+4*s+1),Fin (2*s*d-debit50 s J k.val d l)
instance (s J d l:ℕ):Fintype (Price50 s J d l):=by unfold Price50;infer_instance
def bar50 (t E:K[X]) (s J k:ℕ):=t^(lo50 s J k)*E^(hi50 s J k-lo50 s J k)
theorem bound50 (t E:K[X]) (et:E∣t) (s J k:ℕ):
  bar50 t E s J k∣t^(2*s):=by
 refine (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd et _)).trans ?_
 rw[←pow_add]
 apply pow_dvd_pow
 unfold lo50 hi50 unit50
 omega
def equationsDuo (e t E:K[X]) (s J:ℕ):
  BiPoly K →ₗ[K] (Price50 s J t.natDegree E.natDegree→ K) where
 toFun Q k:=((span e (Q.coeff k.1))%ₘ(t^(4*s))).coeff
  (2*(debit50 s J k.1.val t.natDegree E.natDegree+k.2))
 map_add' Q R:=by
  funext k
  simp only[coeff_add,span,derivative_add,mul_add,add_add_add_comm,
   add_modByMonic,Pi.add_apply]
 map_smul' c Q:=by
  funext k
  simp only[Polynomial.coeff_smul,span,derivative_smul,mul_smul_comm,←smul_add,
   smul_modByMonic,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
open B6402MissedFibres
theorem spanDuo (e t E:K[X]) (et:E∣t) (s J:ℕ) (monic:Monic t) (de:e.derivative=1)
  (Q:BiPoly K) (qd:Q.natDegree≤ J+4*s)
  (base:∀k,(∀l< k,t^(4*s)∣(projection e Q).coeff l)→
    (bar50 t E s J k)^2∣(projection e Q).coeff k)
  (zero:equationsDuo e t E s J Q=0):
  C (t^(4*s))∣projection e Q:=by
 refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases kn:k≤ J+4*s
  ·have h:=base k ih
   rw[show 4*s=2*(2*s) by omega]
   have dl:(bar50 t E s J k)^2∣span e (Q.coeff k):=by rw[proj_coeff] at h;exact h
   have ei:span e (span e (Q.coeff k))=span e (Q.coeff k):=by
    rw[span,span_flat _ _ de,mul_zero,add_zero]
   have bound:=bound50 t E et s J k
   have bn:=ne_zero_of_dvd_ne_zero (pow_ne_zero _ monic.ne_zero) bound
   have en:=ne_zero_of_dvd_ne_zero monic.ne_zero et
   have bd:(bar50 t E s J k).natDegree=debit50 s J k t.natDegree E.natDegree:=by
    rw[bar50,natDegree_mul (pow_ne_zero _ monic.ne_zero) (pow_ne_zero _ en),natDegree_pow,natDegree_pow]
    rfl
   have pp:=slice_duo e (span e (Q.coeff k)) t (bar50 t E s J k) (2*s) de bn dl bound monic (by
    rw[bd]
    intro i
    rw[ei,show 2*(2*s)=4*s by omega]
    exact congrFun zero ⟨⟨k,Nat.lt_succ_of_le kn⟩,i⟩)
   rw[ei] at pp
   rw[proj_coeff]
   exact pp
  ·rw[proj_coeff,coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),derivative_zero,mul_zero,zero_add]
   exact dvd_zero _
end
section
open B6402MissedFibres
theorem testDuo (e t E:K[X]) (et:E∣t) (s J:ℕ) (monic:Monic t) (de:e.derivative=1)
  (h f H Q:BiPoly K) (fl:flow f h Q=0)
  (fx:dXBi f=0) (cop:IsCoprime (C t) (projection e h))
  (qd:Q.natDegree≤ J+4*s) (tap:Taper t Q J)
  (even:s%2=0) (sj:s≤ J) (cp:Duo50 t E f h H)
  (part:∀n≤ s,Pair50 t E H (s-n) (J+4*n) (J-n) n Q)
  (zero:equationsDuo e t E s J Q=0):
  C (t^(4*s))∣Q:=by
 apply recover t e h f Q fl fx cop
 refine spanDuo e t E et s J monic de Q qd ?_ zero
 intro k ih
 let a:=unit50 s J k
 let d:=hi50 s J k-lo50 s J k
 by_cases hb:unit50 s J k=0
 ·simp[bar50,hi50,lo50,hb]
 have bd:2*a≤ s∧J+4*(2*a)< k∧d≤2*a ∧
   2*lo50 s J k≤ k-(J-2*a+1)∧J+4*(2*a)-(J-2*a+1)+2*d≤4*s:=by
  unfold d hi50 lo50 a unit50;unfold unit50 at hb
  omega
 have ep:=pair_order50 e (part (2*a) bd.1) et bd.2.2.1 (by omega) cp.td cp.cop (by
  intro l hl
  apply dvd_trans _ (ih l (by omega))
  refine (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd et _)).trans ?_
  rw[←pow_add]
  exact pow_dvd_pow _ (by omega))
 rw[bar50,mul_pow,←pow_mul,←pow_mul]
 exact (mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by unfold d;omega))).trans (ep k)
end
section
theorem batches50 (n:ℕ):(∑k∈Finset.range (8*n),(k/8+1))=4*n*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[show 8*(n+1)=8*n+8 by omega,Finset.sum_range_add,ih]
  have v:(∑k∈Finset.range 8,((8*n+k)/8+1))=8*(n+1):=by
   calc
    _ = ∑_∈Finset.range 8,(n+1):=by
     apply Finset.sum_congr rfl
     intro k hk;replace hk:=Finset.mem_range.mp hk;omega
    _=_:=by simp
  rw[v];ring
theorem block50 (f:ℕ→ℕ) (n k r a:ℕ) (size:8*n+k=8785) (bound:∀j∈Finset.range 22338,f j≤4400)
  (start:∀i<13553,f i=0)
  (mid:∀i<8*n,f (13553+i)=r*(i/8+1))
  (last:∀i< k,f (13553+(8*n+i))=a):
  (∑i∈Finset.range 22338,(4400-f i))+r*(4*n*(n+1))+k*a=22338*4400:=by
 have eq:(∑i∈Finset.range 22338,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 22338=13553+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 13553) (fun i hi=>start i (Finset.mem_range.mp hi)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[←batches50,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i hi=>mid i (Finset.mem_range.mp hi))
  calc
   _ = ∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i hi=>last i (Finset.mem_range.mp hi))
   _=_:=by simp
 rw[add_assoc,←eq,←Finset.sum_add_distrib]
 calc
  _ = ∑_∈Finset.range 22338,(4400:ℕ):=Finset.sum_congr rfl (fun j hj=>Nat.sub_add_cancel (bound j hj))
  _=_:=by simp
theorem prices50 (d l:ℕ) (le:l≤ d):
  Fintype.card (Price50 2200 13537 d l)=75103600*(d-l)+70678464*l:=by
 have lo:(∑i∈Finset.range 22338,(4400-lo50 2200 13537 i))=75103600:=by
  have:=block50 (lo50 2200 13537) 879 1753 5 4400 (by decide)
   (by intros;unfold lo50 unit50;omega)
   (by intros;unfold lo50 unit50;omega) (by intros;unfold lo50 unit50;omega)
   (by intros;unfold lo50 unit50;omega)
  exact (show ∀u:ℕ,u+5*(4*879*(879+1))+1753*4400=22338*4400→u=75103600 by intro u;omega) _ this
 have hi:(∑i∈Finset.range 22338,(4400-hi50 2200 13537 i))=70678464:=by
  have:=block50 (hi50 2200 13537) 628 3761 7 4400 (by decide)
   (by intros;unfold hi50 unit50;omega)
   (by intros;unfold hi50 unit50;omega) (by intros;unfold hi50 unit50;omega)
   (by intros;unfold hi50 unit50;omega)
  exact (show ∀u:ℕ,u+7*(4*628*(628+1))+3761*4400=22338*4400→u=70678464 by intro u;omega) _ this
 unfold Price50
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*2200*d-debit50 2200 13537 k d l
 rw[Fin.sum_univ_eq_sum_range f,←lo,←hi,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 unfold f debit50
 have E:lo50 2200 13537 i≤ hi50 2200 13537 i∧hi50 2200 13537 i≤4400:=by
  unfold lo50 hi50 unit50;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*2200=4400 by decide]
 zify [le,E.1,E.2,E.1.trans E.2]
 ring
end
end Fixed
end
end ProximityPrize.SubmissionBinaryLower.Pole48
end
end UnitBlockFourthPoleDuoCount50

section UnitFourthPoleJoint48
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
theorem choose_shift [Fintype K] (t c:K[X]) (tn:t≠0) (room:t.natDegree< Fintype.card K)
  (pr:∀g:K[X],g∣t→ g∣c→ g∣c.derivative→IsUnit g):
  ∃e:K[X],e.derivative=1∧IsCoprime t (c+e*c.derivative):=by
 let f:=fun z:K=>c+(X+C z)*c.derivative
 let b:=fun z:K=>EuclideanDomain.gcd t (f z)
 have bt (z:K):b z∣t:=EuclideanDomain.gcd_dvd_left _ _
 have bf (z:K):b z∣f z:=EuclideanDomain.gcd_dvd_right _ _
 have nz (z:K):b z≠0:=ne_zero_of_dvd_ne_zero tn (bt z)
 have cmp (z y:K) (ne:z≠y):IsCoprime (b z) (b y):=by
  let d:=EuclideanDomain.gcd (b z) (b y)
  have l:d∣b z:=EuclideanDomain.gcd_dvd_left _ _
  have r:d∣b y:=EuclideanDomain.gcd_dvd_right _ _
  have eq:f z-f y=C (z-y)*c.derivative:=by unfold f;rw[map_sub];ring
  have div:=dvd_sub (l.trans (bf z)) (r.trans (bf y))
  rw[eq] at div
  have h:IsUnit (C (z-y)):=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map C
  have cp:IsCoprime d (C (z-y)):=by
   obtain ⟨b,hb⟩:=h.exists_left_inv
   exact ⟨0,b,by rw[zero_mul,zero_add,hb]⟩
  have dc:d∣c.derivative:=cp.dvd_of_dvd_mul_left div
  have d0:d∣c:=(dvd_add_left (dvd_mul_of_dvd_right dc (X+C z))).mp (l.trans (bf z))
  exact EuclideanDomain.gcd_isUnit_iff.mp (pr _ (l.trans (bt z)) d0 dc)
 have H: ∃z:K,IsCoprime t (f z):=by
  by_contra! h
  have pos (z:K):1≤(b z).natDegree:=by
   by_contra! d
   apply h z
   apply EuclideanDomain.gcd_isUnit_iff.mp
   apply isUnit_iff_degree_eq_zero.mpr
   change degree (b z)=0
   rw[degree_eq_natDegree (nz z),show (b z).natDegree=0 by omega]
   rfl
  have dv:(∏z:K,b z)∣t:=
   Finset.prod_dvd_of_coprime (fun z _ y _ h=>cmp z y h) (fun z _=>bt z)
  have cap:=natDegree_le_of_dvd dv tn
  rw[natDegree_prod _ _ (fun z _=>nz z)] at cap
  have count:=(Finset.sum_le_sum (s:=Finset.univ) (f:=fun _:K=>1)
   (g:=fun z=> (b z).natDegree) (fun z _=>pos z)).trans cap
  simp only[Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Nat.cast_id] at count
  exact room.not_ge count
 obtain ⟨z,hz⟩:=H
 exact ⟨X+C z,by simp,hz⟩
structure Shape (t:K[X]) (F:ContactPoly K):Prop where
 relief50: ∃H,Relief50 t (F.coeff 0) (F.coeff 1) H
 th:Taper t (F.coeff 1) 0
 tf:Taper t (F.coeff 0) 1
 high: ∀k:ℕ,k≠0→ t^2∣(F.coeff 1).coeff k
 pr: ∀g:K[X],g∣t→ g∣(F.coeff 1).coeff 0→ g∣((F.coeff 1).coeff 0).derivative→IsUnit g
theorem point [Fintype K] (t:K[X]) (F:ContactPoly K) (s J:ℕ)
  (mon:Monic t) (room:t.natDegree< Fintype.card K) (shape:Shape t F):
  ∃T:BiPoly K →ₗ[K] (Col50 s J t.natDegree→ K), ∀G:ContactPoly K,
   s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
   (∀j,(G.coeff j).natDegree≤ J-j) →
   ∀Q:BiPoly K,Q=F.resultant G 1 s→Q.natDegree≤ J+4*s→T Q=0 →
   C (t^(4*s))∣Q:=by
 obtain ⟨e,de,cop⟩:=choose_shift _ _ mon.ne_zero room shape.pr
 refine ⟨equations50 e t s J,?_⟩
 intro G sj even fd gd df dg td Q eq cap zero
 have fx:dXBi (F.coeff 0)=0:=by
  simpa [coeff_contactDeriv] using congrArg (fun p:ContactPoly K=>p.coeff 0) df
 obtain ⟨H,hs⟩:=shape.relief50
 exact tests50 e t s J mon de _ _ H Q (by rw[eq];exact even_flow F G s fd gd df dg even)
  fx (proj_coprime _ _ _ shape.high cop) cap
  (by rw[eq];exact Taper.res _ _ _ _ sj shape.th shape.tf td) even sj hs
   (fun n hn=>by rw[eq];exact hs.res hn sj td) zero
end Fixed
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
open Tangent47
theorem gate [Fintype K] (t:K[X]) (F:ContactPoly (Polynomial K)) (s J top:ℕ)
  (mon:Monic t) (room:t.natDegree< Fintype.card K)
  (z:Fin (top+1)↪K) (shape:∀i,Shape t (evalZContact F (z i))):
  ∃T:BiPoly (Polynomial K) →ₗ[K] (Fin (top+1)×Col50 s J t.natDegree→ K),
   ∀G:ContactPoly (Polynomial K),
   s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
   totalDegree G≤ J →
   ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s →
   Q.natDegree≤ J+4*s→(∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
   T Q=0→ C ((t^(4*s)).map C)∣Q:=by
 have plan:=fun i:Fin (top+1)=>point t (evalZContact F (z i)) s J mon room (shape i)
 refine ⟨LinearMap.pi (fun i:Fin (top+1)×Col50 s J t.natDegree=>
  (LinearMap.proj i.2).comp ((plan i.1).choose.comp (specL (z i.1)))),?_⟩
 intro G sj even fd gd df dg td Q eq cap zm zero
 refine interpolate z Q _ (fun k i=>by rw[Fintype.card_fin];exact Nat.lt_succ_of_le (zm k i)) ?_
 intro i
 refine (plan i).choose_spec (evalZContact G (z i)) sj even
  (natDegree_map_le.trans fd) (natDegree_map_le.trans gd) (sd_d _ _ df) (sd_d _ _ dg)
  ?_ (specialize Q (z i)) (by rw[eq,spec_res]) (natDegree_map_le.trans cap) ?_
 ·intro j
  rw[evalZContact,coeff_map,Polynomial.coe_mapRingHom]
  refine natDegree_map_le.trans ?_
  by_cases h:G.coeff j=0
  ·simp[h]
  have:=totalCap_coeff (totalDegree_le.mp td) j h
  omega
 ·ext v
  exact congrFun zero (i,v)
theorem twos50 (n:ℕ):(∑k∈Finset.range (2*n),(k+1)/2)=n*n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[show 2*(n+1)=2*n+2 by omega,Finset.sum_range_add,ih]
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rw[show (2*n+0+1)/2=n by omega,show (2*n+1+1)/2=n+1 by omega]
  ring
theorem eights50 (n:ℕ):(∑k∈Finset.range (8*n),(k+1)/8)+3*n=4*n*n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[show 8*(n+1)=8*n+8 by omega,Finset.sum_range_add]
  have v:(∑k∈Finset.range 8,(8*n+k+1)/8)=8*n+1:=by
   simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
   omega
  rw[v]
  nlinarith only[ih]
theorem col_count (d:ℕ):Fintype.card (Col50 2200 13537 d)=76761722*d:=by
 unfold Col50
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin,←Finset.sum_mul]
 apply congrArg (·*d)
 let f:=fun k:ℕ=>2*2200-steps50 2200 13537 k
 rw[Fin.sum_univ_eq_sum_range f]
 change (∑k∈Finset.range (13538+(7480+(3+1317))),f k)=_
 rw[Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
 have first:(∑k∈Finset.range 13538,f k)=13538*4400:=by
  calc
   _ = ∑_∈Finset.range 13538,4400:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f steps50 bonus50;omega
   _=_:=by simp
 have mid3:(∑k∈Finset.range 3,f (13538+(7480+k)))=4:=by
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold f steps50 bonus50;omega
 have last:(∑k∈Finset.range 1317,f (13538+(7480+(3+k))))=0:=by
  apply Finset.sum_eq_zero
  intro k hk
  unfold f steps50 bonus50;omega
 have rest:(∑k∈Finset.range 7480,(f (13538+k)+(k+1)/2+(k+1-2216)/8))=7480*4400:=by
  calc
   _ = ∑_∈Finset.range 7480,4400:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f steps50 bonus50;omega
   _=_:=by simp
 have ee:(∑k∈Finset.range 7480,(k+1-2216)/8)+3*658=4*658*658:=by
  rw[show 7480=2216+8*658 by decide,Finset.sum_range_add,Finset.sum_eq_zero (s:=Finset.range 2216)
   (by intro k hk;replace hk:=Finset.mem_range.mp hk;omega),zero_add]
  simp only[show ∀k,2216+k+1-2216=k+1 by intro k;omega]
  exact eights50 658
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib] at rest
 have tt:(∑k∈Finset.range 7480,(k+1)/2)=3740*3740:=twos50 3740
 omega
end Fixed
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Mandatory
section
def Order (R:K[X]) (P:BiPoly K) (n:ℕ) := ∀k,R^(n-k)∣P.coeff k
theorem low_dvd (P Q:K[X][X]) (d k:ℕ) (r:K[X]) (pl:∀i,i<d → P.coeff i=0)
  (lo:∀i,i<k → r∣Q.coeff i) :
  r∣(P*Q).coeff (d+k)-P.coeff d*Q.coeff k:=by
 have mem:(d,k)∈_root_.Finset.HasAntidiagonal.antidiagonal (d+k):=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
 rw[coeff_mul,←Finset.sum_erase_eq_sub (f:=fun i:ℕ×ℕ => P.coeff i.1*Q.coeff i.2) mem]
 apply Finset.dvd_sum
 intro i e
 obtain ⟨ne,en⟩:=Finset.mem_erase.mp e
 have eq:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp en
 by_cases h:i.1<d
 ·rw[pl _ h,zero_mul]
  exact dvd_zero _
 apply dvd_mul_of_dvd_right
 apply lo
 by_contra! h2
 exact ne (Prod.ext (by omega) (by omega))
theorem flow_order (H F V:BiPoly K) (R:K[X]) (n k:ℕ)
  (fl:H*dXBi V=F*V.derivative) (fz:F.coeff 0=0)
  (F1:F.coeff 1=(H.coeff 0).derivative)
  (low:∀i,i<k → R^(n-i)∣V.coeff i) :
  R^(n-k)∣(H.coeff 0)*(V.coeff k).derivative-
   (H.coeff 0).derivative*(V.coeff k*k):=by
 have hh:=low_dvd H (dXBi V) 0 k (R^(n-k)) (by simp) (fun i ei=>by
  obtain ⟨U,hu⟩:=low i ei
  rw[coeff_dXBi,hu,derivative_mul,derivative_pow]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
   (pow_dvd_pow _ (by omega:n-k≤ n-i-1)) _) _) _)
   (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _))
 have ff:=low_dvd F (X*V.derivative) 1 k (R^(n-k)) (fun i hi=>by rwa [show i=0 by omega])
  (fun i ei=>by
   rw[euler_Y]
   exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega:n-k≤ n-i)).trans (low i ei)) _)
 rw[zero_add,coeff_dXBi,fl] at hh
 rw[show F*(X*V.derivative)=X*(F*V.derivative) by ring,
  show 1+k=k+1 by omega,coeff_X_mul,euler_Y,F1] at ff
 have e:=dvd_sub ff hh
 rw[sub_sub_sub_cancel_left] at e
 exact e
theorem odd_step (R B v:K[X]) (j k:ℕ) (rn:R≠0)
  (cop:IsCoprime R (R*B).derivative)
  (fl:R^(j+1)∣(R*B)*v.derivative-(R*B).derivative*(v*k))
  (prior:R^j∣v) (odd:j%2≠k%2):R^(j+1)∣v:=by
 obtain ⟨w,rfl⟩:=prior
 have e:R*(R^j).derivative=(j:K[X])*R^j*R.derivative:=by
  cases j with
  | zero => simp
  | succ i =>
   rw[derivative_pow,Nat.succ_sub_one,pow_succ,map_natCast]
   ring
 have h:(R*B)*(R^j*w).derivative-(R*B).derivative*(R^j*w*k)=
   R^j*(R*(B*w.derivative-(j:K[X])*B.derivative*w)+
    (R*B).derivative*w*((j:K[X])-k)):=by
  rw[derivative_mul (f:=R^j),derivative_mul (f:=R)]
  linear_combination B*w*e
 rw[h,pow_succ] at fl
 have div:=(mul_dvd_mul_iff_left (pow_ne_zero _ rn)).mp fl
 have d:=(dvd_add_right (dvd_mul_right _ _)).mp div
 rw[CharTwo.natCast_eq_mod j,CharTwo.natCast_eq_mod k] at d
 have eq: ((j%2:ℕ):K[X])-((k%2:ℕ):K[X])=1:=by
  rcases (show (j%2=1∧k%2=0)∨(j%2=0∧k%2=1) by omega) with ⟨a,b⟩|⟨a,b⟩ <;>
   rw[a,b]<;>simp[CharTwo.neg_eq]
 rw[eq,mul_one] at d
 rw[pow_succ]
 exact mul_dvd_mul (dvd_refl _) (cop.dvd_of_dvd_mul_left d)
end
section
abbrev Box (n d:ℕ):=(Σ p:Fin n,Fin (2*p.val+1)) × Fin d
theorem count (n d:ℕ):Fintype.card (Box n d)=n^2*d:=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i:ℕ=>2*i+1)]
 congr 1
 induction n with
 | zero => simp
 | succ n ih =>rw[Finset.sum_range_succ,ih];ring
def record (R:K[X]) (n:ℕ) : BiPoly K →ₗ[K] (Box n R.natDegree→ K) where
 toFun Q a:=(Q.coeff (2*a.1.1.val-a.1.2.val)%ₘ(R^(a.1.2.val+1))).coeff
  (a.1.2.val*R.natDegree+a.2.val)
 map_add' P Q:=by funext i;simp only[coeff_add,add_modByMonic,Pi.add_apply]
 map_smul' c Q:=by
  funext i
  simp only[Polynomial.coeff_smul,smul_modByMonic,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
theorem even_step (R:K[X]) (n j k:ℕ) (Q:BiPoly K) (m:Monic R)
  (test:record R n Q=0) (jk:j+k<2*n) (e:j%2=k%2)
  (div:R^j∣Q.coeff k):R^(j+1)∣Q.coeff k:=by
 let V:=Q.coeff k%ₘ(R^(j+1))
 have prior:R^j∣V:=by
  unfold V
  rw[modByMonic_eq_sub_mul_div,pow_succ]
  exact dvd_sub div (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
 have vs:∀i,j*R.natDegree ≤ i → i<(j+1)*R.natDegree → V.coeff i=0:=by
  intro i hi lo
  let a:Fin n:=⟨(j+k)/2,by omega⟩
  let b:Fin (2*a.val+1):=⟨j,by dsimp[a];omega⟩
  let c:Fin R.natDegree:=⟨i-j*R.natDegree,by rw[Nat.succ_mul] at lo;omega⟩
  have H:=congrFun test (⟨a,b⟩,c)
  change (Q.coeff (2*((j+k)/2)-j)%ₘ(R^(j+1))).coeff (j*R.natDegree+(i-j*R.natDegree))=0 at H
  rw[Nat.add_sub_of_le hi,show 2*((j+k)/2)-j=k by omega] at H
  exact H
 apply (modByMonic_eq_zero_iff_dvd (m.pow (j+1))).mp
 change V=0
 by_contra vn
 have hd:degree V< degree (R^(j+1)):= degree_modByMonic_lt _ (m.pow _)
 rw[degree_eq_natDegree vn,degree_eq_natDegree (m.pow _).ne_zero,Nat.cast_lt,natDegree_pow] at hd
 have ld:=natDegree_le_of_dvd prior vn
 rw[natDegree_pow] at ld
 exact leadingCoeff_ne_zero.mpr vn (vs _ ld hd)
theorem euler (H F V:BiPoly K) (R:K[X]) (n:ℕ)
  (fl:H*dXBi V=F*V.derivative) (fz:F.coeff 0=0)
  (F1:F.coeff 1=(H.coeff 0).derivative)
  (hf:R∣H.coeff 0) (cop:IsCoprime R (H.coeff 0).derivative)
  (m:Monic R) (test:record R n V=0):Order R V (2*n):=by
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  have foc:=flow_order H F V R (2*n) k fl fz F1 ih
  obtain ⟨B,hb⟩:=hf
  rw[hb] at cop foc
  have go (j:ℕ) (hj:j≤2*n-k):R^j∣V.coeff k:=by
   induction j with
   | zero => rw[pow_zero];exact one_dvd _
   | succ j ih =>
    have prev:=ih (by omega)
    by_cases e:j%2=k%2
    ·exact even_step R n j k V m test (by omega) e prev
    exact odd_step R B _ j k m.ne_zero cop ((pow_dvd_pow _ hj).trans foc) prev e
  exact go _ le_rfl
end
end Mandatory
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Mandatory
section
open Tangent47 B6402MissedFibres
def translated (P:K[X]):BiPoly K →ₗ[K] BiPoly K where
 toFun Q:=taylor P Q
 map_add' Q V:=by rw[map_add]
 map_smul' c Q:=by
  simp only[taylor_apply,RingHom.id_apply,Algebra.smul_def]
  change (C (C c)*Q).comp _=C (C c)*_
  rw[mul_comp,C_comp]
theorem local_order (R P:K[X]) (F:ContactPoly K) (Q:BiPoly K) (n:ℕ)
  (lf:F.natDegree≤1) (df:contactDeriv F=0)
  (onF:(F.coeff 0).eval P=(F.coeff 1).eval P*P.derivative)
  (fl:flow (F.coeff 0) (F.coeff 1) Q=0)
  (m:Monic R) (hf:R∣(F.coeff 1).eval P) (cop:IsCoprime R ((F.coeff 1).eval P).derivative)
  (test:record R n (taylor P Q)=0):Order R (taylor P Q) (2*n):=by
 let f:=F.coeff 0
 let h:=F.coeff 1
 let Z₁:=X+C P
 have inv:dXBi h+f.derivative=0:=by
  simpa [h,f,coeff_contactDeriv] using congrArg (fun p:ContactPoly K=>p.coeff 1) df
 have fy:f.derivative=dXBi h:=(eq_neg_of_add_eq_zero_right inv).trans (CharTwo.neg_eq _)
 have hy:h.derivative=0:=by
  have e:=coeff_eq_zero_of_natDegree_lt (show F.natDegree<2 by omega)
  have z:dXBi (0:BiPoly K)=0:=by ext j;simp[coeff_dXBi]
  simpa [h,coeff_contactDeriv,e,z] using congrArg (fun p:ContactPoly K=>p.coeff 2) df
 have e0 (G:BiPoly K):(G.comp Z₁).coeff 0=G.eval P:=by
  rw[coeff_zero_eq_eval_zero,eval_comp]
  simp[Z₁]
 let hs:=h.comp Z₁
 let fs:=f.comp Z₁+hs*C P.derivative
 have gen:fs.derivative=dXBi hs:=by
  unfold fs hs
  rw[derivative_add,derivative_mul,derivative_C,mul_zero,add_zero,derivative_comp,
   derivative_comp,hy,zero_comp,mul_zero,zero_mul,add_zero,fy,dcomp,hy,zero_comp,zero_mul,add_zero]
  simp[Z₁]
 have lift:h*dXBi Q=f*Q.derivative:=
  (eq_neg_of_add_eq_zero_left fl).trans (CharTwo.neg_eq _)
 have ge:hs*dXBi (taylor P Q)=fs*(taylor P Q).derivative:=by
  have hZ:dXBi Z₁=C P.derivative:=by rw[show Z₁=X+C P from rfl,dXBi_add,dxX,dxC,zero_add]
  have zY:Z₁.derivative=1:=by simp[Z₁]
  unfold fs hs
  rw[taylor_apply,dcomp,derivative_comp,hZ,zY,one_mul,mul_add,←mul_comp,lift,mul_comp]
  ring
 have hc:hs.coeff 0=h.eval P:=e0 h
 refine euler hs fs (taylor P Q) R n ge ?_ ?_ (by rw[hc];exact hf) (by rw[hc];exact cop) m test
 ·rw[show fs=f.comp Z₁+hs*C P.derivative from rfl,coeff_add,coeff_mul_C,e0,hc]
  change (F.coeff 0).eval P+(F.coeff 1).eval P*P.derivative=0
  rw[onF,CharTwo.add_self_eq_zero]
 ·have hh:=congrArg (fun W:BiPoly K=>W.coeff 0) gen
  simpa only [coeff_dXBi,coeff_derivative,Nat.cast_zero,zero_add,mul_one] using hh
end
section
def scale (Q:BiPoly K) (B:K[X]) (J:ℕ):BiPoly K:=
 C (B^(J-Q.natDegree))*Q.scaleRoots B
theorem scale_coeff (Q:BiPoly K) (B:K[X]) (J k:ℕ) (qd:Q.natDegree≤ J):
  (scale Q B J).coeff k=Q.coeff k*B^(J-k):=by
 rw[scale,coeff_C_mul,coeff_scaleRoots]
 by_cases h:k≤ Q.natDegree
 ·rw[mul_left_comm,←pow_add,show J-Q.natDegree+(Q.natDegree-k)=J-k by omega]
 rw[coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),zero_mul,mul_zero,zero_mul]
theorem scale_shift (Q:BiPoly K) (B P:K[X]) (J:ℕ) (qd:Q.natDegree≤ J) (bn:B≠0):
  scale (taylor P Q) B J=taylor (B*P) (scale Q B J):=by
 apply eq_of_infinite_eval_eq
 have inj:Function.Injective (fun b:K[X]=>B*b):=fun _ _ h=>mul_left_cancel₀ bn h
 apply (Set.infinite_range_of_injective inj).mono
 rintro _ ⟨b,rfl⟩
 change (scale (taylor P Q) B J).eval (B*b)=(taylor (B*P) (scale Q B J)).eval (B*b)
 rw[taylor_apply (B*P),eval_comp,eval_add,eval_X,eval_C,←mul_add,
  scale,scale,eval_mul,eval_mul,eval_C,eval_C,
  scaleRoots_eval_mul,scaleRoots_eval_mul,natDegree_taylor,
  taylor_apply,eval_comp,eval_add,eval_X,eval_C]
theorem translate_sum (Q:BiPoly K) (A:K[X]) (J k:ℕ) (qd:Q.natDegree≤ J):
  (taylor A Q).coeff k=∑i∈Finset.range (J+1),(i.choose k:K[X])*Q.coeff i*A^(i-k):=by
 conv_lhs=> rw[Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le qd)]
 simp only[map_sum,finset_sum_coeff]
 apply Finset.sum_congr rfl
 intro i _
 rw[C_mul_X_pow_eq_monomial,taylor_coeff,hasseDeriv_monomial,eval_monomial]
theorem translate (Q:BiPoly K) (A R:K[X]) (n:ℕ) (dv:R∣A) (ord:Order R Q n):
  Order R (taylor A Q) n:=by
 intro k
 rw[translate_sum _ _ _ _ le_rfl]
 refine Finset.dvd_sum fun i _=>?_
 have h:=mul_dvd_mul (dvd_mul_of_dvd_right (ord i) (i.choose k:K[X])) (pow_dvd_pow_of_dvd dv (i-k))
 rw[←pow_add] at h
 exact (pow_dvd_pow _ (by omega:n-k≤ n-i+(i-k))).trans h
theorem transport (Q:BiPoly K) (A B R P:K[X]) (J n:ℕ) (qd:Q.natDegree≤ J)
  (cop:IsCoprime R B) (dv:R∣A-B*P):
  Order R (taylor P Q) n↔Order R (taylor A (scale Q B J)) n:=by
 by_cases bn:B=0
 ·have u:IsUnit R:=cop.isUnit_of_dvd (by rw[bn];exact dvd_zero _)
  exact ⟨fun _ k=>(u.pow _).dvd,fun _ k=>(u.pow _).dvd⟩
 have cap:(taylor P Q).natDegree≤ J:=by rwa [natDegree_taylor]
 constructor
 ·intro h
  have H:Order R (scale (taylor P Q) B J) n:=by
   intro k
   rw[scale_coeff _ _ _ _ cap]
   exact dvd_mul_of_dvd_left (h k) _
  rw[scale_shift _ _ _ _ qd bn] at H
  simpa only [taylor_taylor,sub_add_cancel] using translate _ _ _ _ dv H
 intro h
 have H:=translate _ _ _ _ (dvd_sub_comm.mp dv) h
 rw[taylor_taylor,sub_add_cancel,←scale_shift _ _ _ _ qd bn] at H
 intro k
 have e:=H k
 rw[scale_coeff _ _ _ _ cap] at e
 exact cop.pow.dvd_of_dvd_mul_right e
end
section
def Cap (P:K[X][X]) (n:ℕ):= ∀i,(P.coeff i).natDegree≤ n
theorem Cap.iff (P:K[X][X]) (n:ℕ):
  Cap P n↔(Bivariate.swap P).natDegree≤ n:=by
 refine ⟨Graph.swap_bd P n,?_⟩
 intro h i
 rw[natDegree_le_iff_coeff_eq_zero]
 intro j hj
 rw[←Graph.swap_coeff,coeff_eq_zero_of_natDegree_lt (h.trans_lt hj),coeff_zero]
theorem Cap.mul {P Q:K[X][X]} {m n:ℕ} (p:Cap P m) (q:Cap Q n):Cap (P*Q) (m+n):=by
 rw[Cap.iff,map_mul]
 exact natDegree_mul_le.trans (Nat.add_le_add ((Cap.iff _ _).mp p) ((Cap.iff _ _).mp q))
theorem Cap.pow {P:K[X][X]} {m:ℕ} (p:Cap P m) (n:ℕ):Cap (P^n) (n*m):=by
 rw[Cap.iff,map_pow,natDegree_pow]
 exact Nat.mul_le_mul_left _ ((Cap.iff _ _).mp p)
def twist (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J k:ℕ):=
 ∑i∈Finset.range (J+1),(i.choose k:K[X][X])*
  (Q.coeff i*B^(J-i))*A^(i-k)
theorem twist_cap (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J k top H:ℕ)
  (qc:∀i,Cap (Q.coeff i) top) (ac:Cap A H) (bc:Cap B H):
  Cap (twist Q A B J k) (top+J*H):=by
 intro l
 rw[twist,finset_sum_coeff]
 apply natDegree_sum_le_of_forall_le
 intro i hi
 replace hi:=Finset.mem_range.mp hi
 have ncap:Cap (i.choose k:K[X][X]) 0:=by rw[Cap.iff,map_natCast,natDegree_natCast]
 have e:=(ncap.mul ((qc i).mul (bc.pow (J-i)))).mul (ac.pow (i-k)) l
 apply e.trans
 rw[zero_add,add_assoc,←Nat.add_mul]
 exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (by omega))
theorem twist_eval (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J k:ℕ) (z:K)
  (qd:Q.natDegree≤ J):
  (twist Q A B J k).map (evalRingHom z) =
   (taylor (A.map (evalRingHom z)) (scale (specialize Q z) (B.map (evalRingHom z)) J)).coeff k:=by
 have qs:(specialize Q z).natDegree≤ J:=natDegree_map_le.trans qd
 have h:(scale (specialize Q z) (B.map (evalRingHom z)) J).natDegree≤ J:=
  (natDegree_C_mul_le _ _).trans (by rw[natDegree_scaleRoots];exact qs)
 rw[twist,Polynomial.map_sum,translate_sum _ _ J _ h]
 apply Finset.sum_congr rfl
 intro i _
 rw[scale_coeff _ _ _ _ qs,spec_coeff]
 simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_natCast]
theorem mix {ι:Type*} [Fintype ι] (z:ι↪K) (Q:BiPoly (Polynomial K)) (A B:K[X][X]) (J n top H:ℕ)
  (qc:∀i,Cap (Q.coeff i) top) (ac:Cap A H) (bc:Cap B H)
  (qd:Q.natDegree≤ J) (size:top+J*H< Fintype.card ι)
  (R:K[X]) (P:ι→ K[X])
  (cop:∀i,IsCoprime R (B.map (evalRingHom (z i))))
  (center:∀i,R∣A.map (evalRingHom (z i))-B.map (evalRingHom (z i))*P i)
  (ord:∀i,Order R (taylor (P i) (specialize Q (z i))) n):
  ∀w:K,∀p:K[X],IsCoprime R (B.map (evalRingHom w)) →
   R∣A.map (evalRingHom w)-B.map (evalRingHom w)*p →
   Order R (taylor p (specialize Q w)) n:=by
 intro w p hc eq
 apply (transport (specialize Q w) _ _ _ _ J _ (natDegree_map_le.trans qd) hc eq).mpr
 intro k
 rw[←twist_eval _ _ _ _ _ _ qd]
 have tdiv:(R^(n-k)).map C∣twist Q A B J k:=by
  rw[Fixed.reconstruction z _ (fun j=>(twist_cap Q A B J k top H qc ac bc j).trans_lt size)]
  apply Finset.dvd_sum
  intro i _
  apply dvd_mul_of_dvd_left
  have d:=(transport (specialize Q (z i)) _ _ _ _ J n (natDegree_map_le.trans qd) (cop i) (center i)).mp (ord i) k
  rw[←twist_eval _ _ _ _ _ _ qd] at d
  obtain ⟨V,h⟩:=d
  rw[h,Polynomial.map_mul]
  exact dvd_mul_right _ _
 obtain ⟨V,v⟩:=tdiv
 rw[v,Polynomial.map_mul,Polynomial.map_map]
 have e:(evalRingHom w).comp C=RingHom.id K:=by ext x;simp
 rw[e,Polynomial.map_id]
 exact dvd_mul_right _ _
end
end Mandatory
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres Tangent47
section
abbrev Tri (K:Type) [Field K]:=BiPoly (Polynomial K)
theorem divider (t:K[X]) (tn:t≠0):
  ∃f:Tri K →ₗ[K] Tri K,∀Q:Tri K,C (t.map C)∣Q→Q=C (t.map C)*f Q:=by
 let L:Tri K:=C (t.map C)
 have ln:L≠0:=C_ne_zero.mpr ((Polynomial.map_eq_zero_iff C_injective).not.mpr tn)
 let m:Tri K →ₗ[K] Tri K:=
  {toFun:=fun Q=>L*Q
   map_add':=fun _ _=>mul_add _ _ _
   map_smul':=fun c Q=>mul_smul_comm c L Q }
 have inj:Function.Injective m:=fun _ _ h=>mul_left_cancel₀ ln h
 obtain ⟨f,e⟩:=m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
 refine ⟨f,?_⟩
 rintro Q ⟨V,rfl⟩
 have E:=LinearMap.congr_fun e V
 change f (C (t.map C)*V)=V at E
 rw[E]
theorem spec_multiple (Q R:Tri K) (z:K) (t:K[X])
  (e:Q=C (t.map C)*R):specialize Q z=C t*specialize R z:=by
 rw[e,specialize,Polynomial.map_mul,map_C,Polynomial.coe_mapRingHom,Polynomial.map_map]
 have h:(evalRingHom z).comp C=RingHom.id K:=by ext x;simp
 rw[h,Polynomial.map_id]
 rfl
theorem subflow (h f Q:BiPoly K) (t:K[X]) (tn:t≠0) (td:t.derivative=0)
  (fl:flow f h (C t*Q)=0):flow f h Q=0:=by
 rw[flow,dXBi_mul,dxC,td,map_zero,zero_mul,zero_add,derivative_C_mul] at fl
 rw[flow]
 apply mul_left_cancel₀ (C_ne_zero.mpr tn)
 rw[mul_zero]
 linear_combination fl
theorem reduced_flow (F G:ContactPoly (Polynomial K)) (s:ℕ)
  (hF:F.natDegree≤1) (hG:G.natDegree≤ s)
  (dF:contactDeriv F=0) (dG:contactDeriv G=0) (even:s%2=0)
  (t:K[X]) (tn:t≠0) (R:Tri K) (e:F.resultant G 1 s=C ((t^(4*s)).map C)*R)
  (z:K):flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize R z)=0:=by
 have E:=spec_flow F G s hF hG dF dG even z
 rw[spec_multiple _ R z _ e] at E
 exact subflow _ _ _ _ (pow_ne_zero _ tn)
  (by rw[show 4*s=2*(2*s) by omega];exact Fixed.even_pow _ _) E
end
namespace Mandatory
section
structure Center (R:K[X]) (A B:K[X][X]) (F:ContactPoly (Polynomial K)) (z:K) (P:K[X]):Prop where
 cop:IsCoprime R (B.map (evalRingHom z))
 center:R∣A.map (evalRingHom z)-B.map (evalRingHom z)*P
 hf:R∣((evalZContact F z).coeff 1).eval P
 unit:IsCoprime R (((evalZContact F z).coeff 1).eval P).derivative
 contact:((evalZContact F z).coeff 0).eval P=((evalZContact F z).coeff 1).eval P*P.derivative
theorem gate (R:K[X]) (F:ContactPoly (Polynomial K)) (A B:K[X][X])
  (n J top H:ℕ)
  (mon:Monic R) (ac:Cap A H) (bc:Cap B H)
  (z:Fin (top+J*H+1)↪K) (pc:∀i,∃P,Center R A B F (z i) P):
  ∃T:Tri K →ₗ[K] (Fin (top+J*H+1)×Box n R.natDegree→ K),
   ∀Q:Tri K,
   F.natDegree≤1→ contactDeriv F=0 →
   (∀w:K,flow ((evalZContact F w).coeff 0) ((evalZContact F w).coeff 1) (specialize Q w)=0) →
   Q.natDegree≤ J→(∀i,Cap (Q.coeff i) top) →
   T Q=0 → ∀w:K,∀p:K[X],Center R A B F w p →
    Order R (taylor p (specialize Q w)) (2*n):=by
 let P:=fun i=> (pc i).choose
 have Cn (i):Center R A B F (z i) (P i):=(pc i).choose_spec
 refine ⟨LinearMap.pi (fun i:Fin (top+J*H+1)×Box n R.natDegree=>
  (LinearMap.proj i.2).comp ((record R n).comp
   ((translated (P i.1)).comp (Fixed.specL (z i.1))))),?_⟩
 intro Q fd df fl qd qc zero w p hp
 refine mix z Q A B J (2*n) top H qc ac bc qd (by simp) R P
  (fun i=>(Cn i).cop) (fun i=>(Cn i).center) ?_ w p hp.cop hp.center
 intro i
 exact local_order R (P i) (evalZContact F (z i)) _ _
  (natDegree_map_le.trans fd) (sd_d _ _ df) (Cn i).contact (fl _) mon
  (Cn i).hf (Cn i).unit (funext fun b=>congrFun zero (i,b))
theorem Order.dvd (R:K[X]) (P:K[X]) (Q:BiPoly K) (m:ℕ)
  (ord:Order R (taylor P Q) m):R^m∣Q.eval P:=by
 simpa only [Nat.sub_zero,taylor_apply,coeff_zero_eq_eval_zero,eval_comp,
  eval_add,eval_X,eval_C,zero_add] using ord 0
end
section
theorem hit (Q:Tri K) (R:K[X]) (P:K[X]) (x z:K) (y:K[X]) (n:ℕ)
  (xr:X-C x∣R) (fit:P.eval x=y.eval z)
  (ord:Order R (taylor P (specialize Q z)) n):
  ∀k,(X-C x)^(n-k)∣(shiftCol Q y k).map (evalRingHom z):=by
 have div:X-C x∣C (y.eval z)-P:=dvd_iff_isRoot.mpr (by simp[IsRoot,fit])
 have e:=translate (taylor P (specialize Q z)) _ _ n div (fun k=>
  (pow_dvd_pow_of_dvd xr _).trans (ord k))
 rw[taylor_taylor,sub_add_cancel] at e
 intro k
 rw[shiftSpec]
 exact e k
theorem clip_ord (Q:Tri K) (x:K) (y:K[X]) (n:ℕ)
  (div:∀k,((X-C x)^(n-k)).map C∣shiftCol Q y k):OrdGE Q x y n:=by
 intro i k hi
 rw[←lineShiftHom_apply]
 unfold lineShiftHom
 rw[RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map]
 change ((shiftCol Q y k).comp (X+C (C x))).coeff i=0
 apply X_pow_dvd_iff.mp _ i (show i< n-k by omega)
 obtain ⟨U,hu⟩:=div k
 rw[hu,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,mul_comp,pow_comp,sub_comp,X_comp,C_comp,
  add_sub_cancel_right]
 exact dvd_mul_right _ _
theorem hit_mixed {ι:Type*} [Fintype ι] (z:ι↪K) (Q:Tri K) (R:K[X]) (P:ι→ K[X])
  (x:K) (y:K[X]) (n top J q:ℕ)
  (xr:X-C x∣R) (fit:∀i,(P i).eval x=y.eval (z i))
  (ord:∀i,Order R (taylor (P i) (specialize Q (z i))) n)
  (size:top+q*J< Fintype.card ι) (qd:Q.natDegree≤ J) (yd:y.natDegree≤ q)
  (zz:∀k l,((Q.coeff k).coeff l).natDegree≤ top):
  OrdGE Q x y n:=by
 apply clip_ord
 intro k
 let m:=(Q.coeff k).natDegree+(Q.support.sup (fun i=>(Q.coeff i).natDegree))
 have bd:∀i,(Q.coeff i).natDegree≤ m:=by
  intro i
  by_cases h:Q.coeff i=0
  ·simp[h]
  exact (Finset.le_sup (f:=fun i=>(Q.coeff i).natDegree) (mem_support_iff.mpr h)).trans
   (Nat.le_add_left _ _)
 have qc:=(shiftBounds Q y k m top J q qd yd bd zz).2
 rw[Fixed.reconstruction z _ (fun j=>(qc j).trans_lt size)]
 refine Finset.dvd_sum fun i _=>dvd_mul_of_dvd_left ?_ _
 obtain ⟨V,h⟩:=hit Q R (P i) x (z i) y n xr (fit i) (ord i) k
 rw[h,Polynomial.map_mul]
 exact dvd_mul_right _ _
theorem multiple_order (Q R:Tri K) (L:K[X][X]) (x:K) (y:K[X]) (n:ℕ)
  (eq:Q=C L*R) (ord:OrdGE R x y n):OrdGE Q x y n:=by
 apply clip_ord
 intro k
 rw[eq,shiftCol,taylor_mul,taylor_C,coeff_C_mul]
 exact dvd_mul_of_dvd_right (shiftClip _ x y k n ord) _
end
end Mandatory
namespace Mandatory
theorem joint_cancel (D I t L H V W:K[X]) (s b:ℕ)
  (it:I∣t) (cop:IsCoprime D I) (hn:H≠0)
  (eq:t^(4*s)*V=H^s*W)
  (fac:H=D*I*L) (free:IsCoprime t L)
  (dD:D^s∣V) (dI:I^(s+2*b)∣V):
  t^(4*s)*I^(2*b)∣W:=by
 obtain ⟨P,hP⟩:=cop.pow.mul_dvd dD dI
 have E:(D*I)^s*(t^(4*s)*I^(2*b)*P)=(D*I)^s*(L^s*W):=by
  rw[fac,hP,mul_pow (D*I),pow_add] at eq
  rw[mul_pow D I] at eq ⊢
  linear_combination eq
 have nd:D*I≠0:=left_ne_zero_of_mul (fac ▸ hn)
 have lift:IsCoprime (t^(4*s)*I^(2*b)) (L^s):=free.pow.mul_left (free.of_isCoprime_of_dvd_left it).pow
 exact lift.dvd_of_dvd_mul_left ⟨P,(mul_left_cancel₀ (pow_ne_zero _ nd) E).symm⟩
theorem raw_pay (z:K) (P D I t L:K[X]) (F G:ContactPoly (Polynomial K)) (s b:ℕ) (Q:Tri K)
  (fd:F.natDegree≤1) (gd:G.natDegree≤ s)
  (onF:evalContact (evalZContact F z) P=0)
  (it:I∣t) (cop:IsCoprime D I) (hn:((evalZContact F z).coeff 1).eval P≠0)
  (eq:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
  (fac:((evalZContact F z).coeff 1).eval P=D*I*L) (free:IsCoprime t L)
  (dD:Order D (taylor P (specialize Q z)) s)
  (dI:Order I (taylor P (specialize Q z)) (s+2*b)):
  t^(4*s)*I^(2*b)∣evalContact (evalZContact G z) P:=by
 have e:=resultant_on_witness _ (evalZContact G z) P s (natDegree_map_le.trans fd)
   (natDegree_map_le.trans gd) onF
 change ((evalZContact F z).resultant _ 1 s).eval P=_ at e
 rw[←spec_res,spec_multiple _ _ _ _ eq,eval_mul,eval_C] at e
 exact joint_cancel D I t L _ _ _ s b it cop hn e fac free
  (Order.dvd _ _ _ _ dD) (Order.dvd _ _ _ _ dI)
end Mandatory
theorem shift_cap (Q R M:Tri K) (x:K) (y:K[X]) {q h:ℕ}
  (hy:y.natDegree≤ q) (hp:WtLE 0 q 1 h Q)
  (qn:Q≠0) (eq:Q=M*R):
  ∀j i,(((lineShiftHom x y R).coeff j).coeff i).natDegree≤ h:=by
 apply B6402LocatorDivision.quotient_seed (lineShiftHom x y Q) (lineShiftHom x y M)
 ·exact (lineShift_eq_zero_iff Q x y).not.mpr qn
 ·rw[eq,map_mul]
 intro j i
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro l hl
 by_contra hn
 have hh:=P64C6Weights.lineShift_weight Q x y q h hp hy i j l hn
 simp only[zero_mul,zero_add,one_mul] at hh
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.Pole48
end UnitFourthPoleJoint48

section UnitFourthPoleSweep48
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Tangent
section
open B6402MissedFibres Tangent47
def equations (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (d cap:ℕ):Tri K →ₗ[K] (Box d cap→K) where
 toFun Q r:=(powerShear (fibre F x y 0) (fibre F x y 1)
  (lineShiftHom x y Q) (2*r.1.2.val) (r.1.1.val-r.1.2.val)).coeff r.2.val
 map_add' u v:=by
  funext r
  simp only[map_add,powerShear,coeff_add,mul_add,add_mul,Finset.sum_add_distrib,Pi.add_apply]
 map_smul' c Q:=by
  have e:lineShiftHom x y (c • Q)=c • lineShiftHom x y Q:=by
   rw[Algebra.smul_def,Algebra.smul_def]
   change lineShiftHom x y (C (C (C c))*Q)=C (C (C c))*lineShiftHom x y Q
   rw[map_mul,lineShiftHom_CC]
  funext r
  simp only[e,powerShear,Polynomial.coeff_smul,mul_smul_comm,smul_mul_assoc,
   ←Finset.smul_sum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
def Sheared (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (Q:Tri K) (d:ℕ):Prop:=
 ∀a b:ℕ,a+b< d→ powerShear (fibre F x y 0) (fibre F x y 1) (lineShiftHom x y Q) (2*a) b=0
theorem sufficient (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (Q:Tri K) (d top q H:ℕ)
  (hy:y.natDegree≤ q) (hf:mixed q F≤ H)
  (zz:∀j i,(((lineShiftHom x y Q).coeff j).coeff i).natDegree≤ top)
  (test:equations F x y d (top+2*d*H) Q=0):
  Sheared F x y Q d:=by
 intro a b hab
 ext l
 rw[coeff_zero]
 by_cases hl:l< top+2*d*H+1
 ·have h:=congrFun test ⟨⟨⟨a+b,hab⟩,⟨a,by simp⟩⟩,⟨l,hl⟩⟩
  change (powerShear _ _ (lineShiftHom x y Q) (2*a) (a+b-a)).coeff l=0 at h
  simpa only [Nat.add_sub_cancel_left] using h
 apply coeff_eq_zero_of_natDegree_lt
 refine lt_of_le_of_lt ?_ (Nat.lt_of_succ_le (Nat.le_of_not_gt hl))
 unfold powerShear
 apply natDegree_sum_le_of_forall_le
 intro j hj
 replace hj:=Finset.mem_range.mp hj
 refine le_trans (b:=0+top+j*H+(2*a-j)*H) ?_ ?_
 ·refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
   (add_le_add (natDegree_mul_le.trans (add_le_add ?_ (zz _ _)))
     (by rw[natDegree_pow];exact Nat.mul_le_mul_left j (fibre_cap x y hy hf 0))))
     (by rw[natDegree_pow];exact Nat.mul_le_mul_left (2*a-j) (fibre_cap x y hy hf 1)))
  simp
 rw[zero_add,add_assoc,←Nat.add_mul]
 exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (by omega))
end
section
open B6407OffPlaneTangent B6402MissedFibres Tangent47 B6407Prefix B6401KerDOrders B6401ListAndMCA
theorem shifted (Q:Tri K) (x:K) (y:K[X]) (z:K):
  sd47 x y z Q=shiftBi x (y.eval z) (specialize Q z):=by
 rw[sd47,lineShiftHom_apply]
 exact seed_line_shift Q x y z
theorem solved (F:ContactPoly (Polynomial K)) (Q:Tri K) (x:K) (y:K[X]) (d:ℕ)
  (lf:F.natDegree≤1) (df:contactDeriv F=0) (test:Sheared F x y Q d)
  (z:K) (hn:(fibre F x y 1).eval z≠0)
  (fl:flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0):
  OrdinaryOrder (sd47 x y z Q) d∧∀P:K[X],P.eval x=y.eval z →
   evalContact (evalZContact F z) P=0 →
   (X-C x)^(2*d)∣(specialize Q z).eval P:=by
 let A:=evalZContact F z
 have fd:A.natDegree≤1:=natDegree_map_le.trans lf
 have fl':(A.coeff 1)*dXBi (specialize Q z)=(A.coeff 0)*(specialize Q z).derivative:=
  (eq_neg_of_add_eq_zero_left fl).trans (CharTwo.neg_eq _)
 have e:sd47 x y z (F.coeff 1)*dXBi (sd47 x y z Q)=
   sd47 x y z (F.coeff 0)*(sd47 x y z Q).derivative:=by
  rw[sd_F,sd_F,shifted,(shiftD _ _ _).1,(shiftD _ _ _).2,←shiftBi_mul,←shiftBi_mul,fl']
 have dz:=sd_d F z df
 have H:=shifts47 A A x (y.eval z) 2 fd (fd.trans (by decide)) (by decide) dz dz
 dsimp only[A] at H
 rw[←sd_F,←sd_F] at H
 have t:=local47 _ _ _ d (by rw[sd_coeff];exact hn) H.1 H.2.1 H.2.2.1 e
  (by intro a b hab;rw[sd_coeff,sd_coeff];exact powerShear_eval _ _ _ _ _ z hn (test a b hab))
 refine ⟨t.1,?_⟩
 intro P fit onF
 let V:=P.comp (C x+X)-C (y.eval z)
 have v:V.eval 0=0:=by simp[V,eval_comp,fit]
 have aa:(A.coeff 0).eval P=(A.coeff 1).eval P*P.derivative:=by
  have r:=resultant_on_witness A (X:ContactPoly K) P 1 fd (by simp) onF
  simp[resultant_deg1_char2,Finset.sum_range_succ,evalContact] at r
  exact r
 have eq:(sd47 x y z (F.coeff 0)).eval V=(sd47 x y z (F.coeff 1)).eval V*V.derivative:=by
  rw[sd_F,sd_F,sd_e,sd_e,aa,mul_comp]
  simp[V,derivative_comp,A]
 have tv:=t.2 V v eq
 rw[shifted,sd_e] at tv
 have ts:=map_dvd (compRingHom (X-C x)) tv
 simp only[map_pow,coe_compRingHom,X_comp,comp_assoc,add_comp,C_comp,X_comp,
   add_sub_cancel,comp_X] at ts
 exact ts
end
section
open B6402MissedFibres Tangent47 B6407Prefix B6401KerDOrders B6401ListAndMCA
theorem lift [Fintype K] (F:ContactPoly (Polynomial K)) (Q:Tri K) (x:K) (y:K[X])
  (q H top d:ℕ)
  (lf:F.natDegree≤1) (df:contactDeriv F=0) (test:Sheared F x y Q d)
  (hy:y.natDegree≤ q) (hf:mixed q F≤ H)
  (zz:∀j i,(((lineShiftHom x y Q).coeff j).coeff i).natDegree≤ top)
  (fl:∀z:K,flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0)
  (room:top+H< Fintype.card K)
  (hn:fibre F x y 1≠0):OrdGE Q x y d:=by
 intro i j ij
 let a:=((lineShiftHom x y Q).coeff j).coeff i
 suffices h:a*fibre F x y 1=0 from (mul_eq_zero.mp h).resolve_right hn
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
 ·intro z
  rw[id_eq,eval_mul]
  by_cases hz:(fibre F x y 1).eval z=0
  ·rw[hz,mul_zero]
  have o:=(solved F Q x y d lf df test z hz (fl z)).1 i j ij
  simp only[sd47,coeff_map,coe_mapRingHom,coe_evalRingHom] at o
  exact mul_eq_zero_of_left o _
 exact natDegree_mul_le.trans_lt ((Nat.add_le_add (zz j i) (fibre_cap x y hy hf 1)).trans_lt room)
theorem slope_unit (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (z:K) (P:K[X]) (fit:P.eval x=y.eval z) (hn:(fibre F x y 1).eval z≠0):
  IsCoprime (X-C x) (((evalZContact F z).coeff 1).eval P):=by
 let A:=evalZContact F z
 let V:=P.comp (C x+X)-C (y.eval z)
 have v:V.eval 0=0:=by simp[V,eval_comp,fit]
 refine (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp ?_)
 change ((A.coeff 1).eval P).eval x≠0
 have r:=congrArg (fun p:K[X]=>p.eval 0) (sd_e x (y.eval z) P (A.coeff 1))
 change ((shiftBi x _ (A.coeff 1)).eval V).eval 0=_ at r
 have b (R:BiPoly K):(R.eval V).eval 0=(R.map (evalRingHom 0)).eval (V.eval 0):=
  (Polynomial.eval_map_apply (f:=evalRingHom 0) (p:=R) V).symm
 rw[b,v,←coeff_zero_eq_eval_zero,
  coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at r
 unfold A at r ⊢
 rw[←r,←sd_F,sd_coeff]
 exact hn
theorem fitted (F G:ContactPoly (Polynomial K)) (Q:Tri K) (x:K) (y:K[X]) (z:K)
  (s d:ℕ) (P W t:K[X]) (lf:F.natDegree≤1) (lg:G.natDegree≤ s)
  (df:contactDeriv F=0) (test:Sheared F x y Q d)
  (fl:flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0)
  (eq:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
  (tn:t≠0) (we:evalContact (evalZContact G z) P=t^(4*s)*W)
  (hit:P.eval x=y.eval z) (hn:(fibre F x y 1).eval z≠0) (onF:evalContact (evalZContact F z) P=0):
  (X-C x)^(2*d)∣W:=by
 have ord:=(solved F Q x y d lf df test z hn fl).2 P hit onF
 have e:=resultant_on_witness (evalZContact F z) (evalZContact G z) P s
  (natDegree_map_le.trans lf) (natDegree_map_le.trans lg) onF
 rw[←spec_res,spec_multiple _ _ _ _ eq,eval_mul,eval_C,we,mul_left_comm _ (t^(4*s))] at e
 have q:=mul_left_cancel₀ (pow_ne_zero _ tn) e
 rw[q] at ord
 exact (slope_unit F x y z P hit hn).pow.dvd_of_dvd_mul_left ord
end
end Tangent
end
end ProximityPrize.SubmissionBinaryLower.Pole48
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed
def DuoRows50 (tight:Bool) (s J d l:ℕ):Type:=if tight then Price50 s J d l else Col50 s J d
instance (tight:Bool) (s J d l:ℕ):Fintype (DuoRows50 tight s J d l):=by
 cases tight<;>unfold DuoRows50<;>simp only[Bool.false_eq_true,if_false,if_true]<;>infer_instance
abbrev DuoIn50 (t E:K[X]) (F:ContactPoly K):=
 ∃H,Duo50 t E (F.coeff 0) (F.coeff 1) H
theorem pointDuo [Fintype K] (t E:K[X]) (et:E∣t) (F:ContactPoly K) (s J:ℕ)
  (mon:Monic t) (room:t.natDegree< Fintype.card K) (shape:Shape t F) (p:DuoIn50 t E F):
  ∃T:BiPoly K →ₗ[K] (Price50 s J t.natDegree E.natDegree→ K), ∀G:ContactPoly K,
   s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
   (∀j,(G.coeff j).natDegree≤ J-j) →
   ∀Q:BiPoly K,Q=F.resultant G 1 s→Q.natDegree≤ J+4*s→T Q=0 →
   C (t^(4*s))∣Q:=by
 obtain ⟨e,de,cop⟩:=choose_shift _ _ mon.ne_zero room shape.pr
 refine ⟨equationsDuo e t E s J,?_⟩
 intro G sj even fd gd df dg td Q eq cap zero
 have fx:dXBi (F.coeff 0)=0:=by
  simpa [coeff_contactDeriv] using congrArg (fun p:ContactPoly K=>p.coeff 0) df
 obtain ⟨H,hs⟩:=p
 exact testDuo e t E et s J mon de _ _ H Q (by rw[eq];exact even_flow F G s fd gd df dg even)
  fx (proj_coprime _ _ _ shape.high cop) cap
  (by rw[eq];exact Taper.res _ _ _ _ sj shape.th shape.tf td) even sj hs
   (fun n hn=>by rw[eq];exact hs.res hn sj td) zero
open Tangent47
theorem gateDuo [Fintype K] (t E:K[X]) (et:E∣t) (tight:Bool) (F:ContactPoly (Polynomial K)) (s J top:ℕ)
  (mon:Monic t) (room:t.natDegree< Fintype.card K)
  (z:Fin (top+1)↪K) (shape:∀i,Shape t (evalZContact F (z i)))
  (p:tight=true→∀i,DuoIn50 t E (evalZContact F (z i))):
  ∃T:BiPoly (Polynomial K) →ₗ[K] (Fin (top+1)×DuoRows50 tight s J t.natDegree E.natDegree→ K),
   ∀G:ContactPoly (Polynomial K),
   s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
   totalDegree G≤ J →
   ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s →
   Q.natDegree≤ J+4*s→(∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
   T Q=0→ C ((t^(4*s)).map C)∣Q:=by
 cases tight with
 | false=> exact gate t F s J top mon room z shape
 | true=>
  have plan:=fun i:Fin (top+1)=>pointDuo t E et (evalZContact F (z i)) s J mon room (shape i) (p rfl i)
  refine ⟨LinearMap.pi (fun i:Fin (top+1)×DuoRows50 true s J t.natDegree E.natDegree=>
   (LinearMap.proj i.2).comp ((plan i.1).choose.comp (specL (z i.1)))),?_⟩
  intro G sj even fd gd df dg td Q eq cap zm zero
  refine interpolate z Q _ (fun k i=>by rw[Fintype.card_fin];exact Nat.lt_succ_of_le (zm k i)) ?_
  intro i
  refine (plan i).choose_spec (evalZContact G (z i)) sj even
   (natDegree_map_le.trans fd) (natDegree_map_le.trans gd) (sd_d _ _ df) (sd_d _ _ dg)
   ?_ (specialize Q (z i)) (by rw[eq,spec_res]) (natDegree_map_le.trans cap) ?_
  ·intro j
   rw[evalZContact,coeff_map,Polynomial.coe_mapRingHom]
   refine natDegree_map_le.trans ?_
   by_cases h:G.coeff j=0
   ·simp[h]
   have:=totalCap_coeff (totalDegree_le.mp td) j h
   omega
  ·ext v
   exact congrFun zero (i,v)
end Fixed
section
open B6402FibreSlice B6402LocatorDivision BCHKSSubstitutionVanish
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def stack {A B V:Type} [AddCommMonoid V] [Module K V]
  (f:V →ₗ[K] (A→ K)) (g:V →ₗ[K] (B→ K)):V →ₗ[K] (A⊕B→ K) where
 toFun x:=Sum.elim (f x) (g x)
 map_add' x y:=by funext a;cases a<;>simp
 map_smul' c x:=by funext a;cases a<;>simp
omit [CharP K 2] in
theorem stack_zero {A B V:Type} [AddCommMonoid V] [Module K V]
  (f:V →ₗ[K] (A→ K)) (g:V →ₗ[K] (B→ K)) (x:V)
  (test:stack f g x=0):f x=0∧g x=0:=
 ⟨funext (fun a=>congrFun test (.inl a)),funext (fun b=>congrFun test (.inr b))⟩
structure FixedData (F:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X])
  (k:ι→ℕ) (U:Finset ι) (S:Finset K) (P:K→ K[X]) (t:K[X]) (H:ℕ) where
 D:K[X]
 E:K[X]
 A:K[X][X]
 B:K[X][X]
 dm:D.Monic
 em:E.Monic
 tm:t.Monic
 it:E∣t
 cop:IsCoprime D E
 ac:Mandatory.Cap A H
 bc:Mandatory.Cap B H
 shape: ∀z∈S,Fixed.Shape t (evalZContact F z)
 dc: ∀z∈S,Mandatory.Center D A B F z (P z)
 ec: ∀z∈S,Mandatory.Center E A B F z (P z)
 fac: ∀z∈S,∃L:K[X],((evalZContact F z).coeff 1).eval (P z)=D*E*L∧IsCoprime t L
 hn: ∀z∈S,((evalZContact F z).coeff 1).eval (P z)≠0
 te: ∀i∈U,X-C (x i)∣E
 force: ∀i∈U,∀z∈S,(P z).eval (x i)=(y i).eval z
 tight:Bool
 strong:tight=true→∀z∈S,Fixed.DuoIn50 t E (evalZContact F z)
 free: ∀i,k i≠0→i∉U→IsCoprime (X-C (x i)) t
def FixedPrize (F G:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X])
  (k:ι→ℕ) (U:Finset ι) (S:Finset K) (P:K→ K[X]) (t:K[X]) (s d b:ℕ):Prop:=
 (∀i,k i=0→Tangent47.fibre F (x i) (y i) 1≠0 →
  OrdGE (F.resultant G 1 s) (x i) (y i) d) ∧
 (∀i∈U,OrdGE (F.resultant G 1 s) (x i) (y i) (s+2*b)) ∧
 ∀z∈S,evalContact (evalZContact F z) (P z)=0 →
  ∃W:K[X],evalContact (evalZContact G z) (P z)=t^(4*s)*W ∧
   (∀i,k i=0→(P z).eval (x i)=(y i).eval z→(Tangent47.fibre F (x i) (y i) 1).eval z≠0 →
     (X-C (x i))^(2*d)∣W) ∧
   (∀i∈U,(X-C (x i))^(2*b)∣W)
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
  {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
namespace FixedData
variable (p:FixedData F x y k U S P t H)
abbrev Charge (s J top d b:ℕ):=
 (Fin (top+1) × Fixed.DuoRows50 p.tight s J t.natDegree p.E.natDegree) ⊕
 (Fin (top+(J+4*s)*H+1) × Mandatory.Box (s/2) p.D.natDegree) ⊕
 (Fin (top+(J+4*s)*H+1) × Mandatory.Box (s/2+b) p.E.natDegree) ⊕
 ({i // k i=0} × Tangent47.Box d (top+2*d*H))
end FixedData
end
section
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
section
variable {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
namespace FixedData
variable (p:FixedData F x y k U S P t H)
include p
theorem prize [Fintype K] (s J top d b q:ℕ) (G:ContactPoly (Polynomial K)) (Q:Tri K)
  (lf:F.natDegree≤1) (df:contactDeriv F=0) (lg:G.natDegree≤ s)
  (hy:∀i,(y i).natDegree≤ q) (hf:mixed q F≤ H)
  (eq:F.resultant G 1 s=C ((t^(4*s)).map C)*Q)
  (zd:∀i j,((Q.coeff i).coeff j).natDegree≤ top)
  (zz:∀i j l,(((lineShiftHom (x i) (y i) Q).coeff j).coeff l).natDegree≤ top)
  (qd:Q.natDegree≤ J) (room:top+H< Fintype.card K)
  (fl:∀z:K,flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1) (specialize Q z)=0)
  (z:Fin (top+J*H+1)↪K) (zs:∀i,z i∈S) (qh:q≤ H)
  (dD:∀z∈S,Mandatory.Order p.D (taylor (P z) (specialize Q z)) s)
  (dE:∀z∈S,Mandatory.Order p.E (taylor (P z) (specialize Q z)) (s+2*b))
  (sh:∀i,k i=0→Tangent.Sheared F (x i) (y i) Q d):
  FixedPrize F G x y k U S P t s d b:=by
 refine ⟨?_,?_,?_⟩
 ·intro i hi hn
  exact Mandatory.multiple_order _ _ _ _ _ _ eq
   (Tangent.lift F Q (x i) (y i) q H top d lf df (sh i hi) (hy i) hf (zz i) fl room hn)
 ·intro i hi
  apply Mandatory.multiple_order _ _ _ _ _ _ eq
  refine Mandatory.hit_mixed z Q p.E (fun j=>P (z j)) (x i) (y i) (s+2*b) top J q
   (p.te i hi) (fun j=>p.force i hi _ (zs j)) (fun j=>dE _ (zs j)) ?_ qd (hy i) zd
  rw[Fintype.card_fin,mul_comm q J]
  exact Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_left J qh) top)
 intro w hw onF
 obtain ⟨L,fac,free⟩:=p.fac w hw
 obtain ⟨V,hV⟩:=Mandatory.raw_pay w (P w) p.D p.E t L F G s b Q lf lg onF p.it p.cop (p.hn w hw)
  eq fac free (dD w hw) (dE w hw)
 rw[mul_assoc] at hV
 refine ⟨p.E^(2*b)*V,hV,?_,?_⟩
 ·intro i hi fit unit
  exact Tangent.fitted F G Q (x i) (y i) w s d (P w) _ t lf lg df (sh i hi) (fl w)
   eq p.tm.ne_zero hV fit unit onF
 ·intro i hi
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (p.te i hi) _) _
end FixedData
end
section
variable {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
namespace FixedData
variable (p:FixedData F x y k U S P t H)
theorem samples {A:Finset K} {n:ℕ} (size:n≤ A.card):
  ∃z:Fin n ↪ K,∀i,z i∈A:=by
 let f:Fin n ↪ A:=(Fin.castLEEmb (show n≤ Fintype.card A by simpa using size)).trans
  (Fintype.equivFin A).symm.toEmbedding
 exact ⟨⟨fun i=>(f i).val,fun _ _ h=>f.injective (Subtype.ext h)⟩,fun i=>(f i).property⟩
set_option maxHeartbeats 1300000 in
theorem gate [Fintype K] (s J top d b q:ℕ)
  (lf:F.natDegree≤1) (df:contactDeriv F=0)
  (hy:∀i,(y i).natDegree≤ q) (hf:mixed q F≤ H)
  (room:top+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
  (size:top+(J+4*s)*H< S.card) (qh:q≤ H) (sj:s≤ J) (even:s%2=0):
  ∃T:Tri K →ₗ[K] (p.Charge s J top d b→ K),
   ∀G:ContactPoly (Polynomial K),G.natDegree≤ s→ contactDeriv G=0→totalDegree G≤ J →
   ∀Q:Tri K,Q=F.resultant G 1 s→Q≠0→Q.natDegree≤ J+4*s →
   (∀k i,((Q.coeff k).coeff i).natDegree≤ top)→WtLE 0 q 1 top Q →
   T Q=0→FixedPrize F G x y k U S P t s d b:=by
 obtain ⟨z,zs⟩:=samples size
 obtain ⟨w,ws⟩:=samples (show top+1≤ S.card by omega)
 obtain ⟨Tf,lfixed⟩:=Fixed.gateDuo t p.E p.it p.tight F s J top p.tm tr w (fun i=>p.shape _ (ws i)) (fun e i=>p.strong e _ (ws i))
 obtain ⟨Td,ld⟩:=Mandatory.gate p.D F p.A p.B (s/2) (J+4*s) top H p.dm p.ac p.bc z
  (fun i=>⟨_,p.dc _ (zs i)⟩)
 obtain ⟨Te,le⟩:=Mandatory.gate p.E F p.A p.B (s/2+b) (J+4*s) top H p.em p.ac p.bc z
  (fun i=>⟨_,p.ec _ (zs i)⟩)
 let Tk:Tri K →ₗ[K] (({i // k i=0} × Tangent47.Box d (top+2*d*H))→K):=
  LinearMap.pi (fun r=>(LinearMap.proj r.2).comp (Tangent.equations F (x r.1.val) (y r.1.val) d _))
 obtain ⟨cut,clear⟩:=divider (t^(4*s)) (pow_ne_zero _ p.tm.ne_zero)
 refine ⟨stack Tf ((stack Td (stack Te Tk)).comp cut),?_⟩
 intro G gs dg td Q eq qn qd zd wt test
 obtain ⟨tf,tests⟩:=stack_zero _ _ _ test
 obtain ⟨td0,tests⟩:=stack_zero Td (stack Te Tk) (cut Q) tests
 obtain ⟨te,tk⟩:=stack_zero Te Tk (cut Q) tests
 have E:=clear Q (lfixed G sj even lf gs df dg td Q eq qd zd tf)
 have fl:=reduced_flow F G s lf gs df dg even t p.tm.ne_zero (cut Q) (eq.symm.trans E)
 have zz:=quotient_seed Q _ (cut Q) qn E _ zd
 have ss:=(fun i=>shift_cap Q (cut Q) _ (x i) (y i) (hy i) wt qn E)
 have qq:(cut Q).natDegree≤ J+4*s:=(natDegree_le_of_dvd ⟨_,E.trans (mul_comm _ _)⟩ qn).trans qd
 apply p.prize s (J+4*s) top d b q G (cut Q) lf df gs hy hf (eq.symm.trans E) zz ss qq
  room fl z zs qh
 ·intro l hl
  have:=ld _ lf df fl qq zz td0 l _ (p.dc l hl)
  rwa [show 2*(s/2)=s by omega] at this
 ·intro l hl
  have:=le _ lf df fl qq zz te l _ (p.ec l hl)
  rwa [show 2*(s/2+b)=s+2*b by omega] at this
 intro i hi
 apply Tangent.sufficient F _ _ _ d top q H (hy i) hf (ss i)
 exact funext fun r=>congrFun tk (⟨i,hi⟩,r)
end FixedData
end
end
section
open B6402MissedFibres BCHKSSubstitutionVanish
variable {ι:Type} {q d:ℕ}
def Moved (x:ι↪K) (S:Finset K) (P:K→ K[X]) (t:K[X]) (bonus:K→ℕ)
  (F G:ContactPoly (Polynomial K)):Prop:=
 ∀z∈S,evalContact (evalZContact F z) (P z)=0 →
  ∃R:K[X],R≠0∧bonus z≤ R.natDegree∧IsCoprime R t ∧
   (∀i,IsCoprime (X-C (x i)) R)∧R∣evalContact (evalZContact G z) (P z)
def Travel (E:Type) (F:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι)
  (S:Finset K) (P:K→ K[X]) (t:K[X]) (s J w W top h:ℕ) (bonus:K→ℕ):Prop:=
 ∃T:Tri K →ₗ[K] (E→ K),
  ∀G:ContactPoly (Polynomial K),G.natDegree≤ s→ contactDeriv G=0 →
  ∀Q:Tri K,Q=F.resultant G 1 s→Q.natDegree≤ J→(∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
  (∀k,(Q.coeff k).natDegree≤ W-w*k)→(∀i∈U,OrdGE Q (x i) (y i) h) →
  T Q=0→Moved x S P t bonus F G
omit [CharP K 2] in
theorem travel_zero (F:ContactPoly (Polynomial K)) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι)
  (S:Finset K) (P:K→ K[X]) (t:K[X]) (s J w W top h:ℕ):
  Travel Empty F x y U S P t s J w W top h 0:=
 ⟨0,fun _ _ _ _ _ _ _ _ _ _ _ _ _=>⟨1,one_ne_zero,Nat.zero_le _,isCoprime_one_left,
  fun _=>isCoprime_one_right,one_dvd _⟩⟩
namespace Graph
variable (g:Graph K q d)
def Passage (A:K[X]) (F:ContactPoly (Polynomial K)) (x:ι↪K)
  (P:K→ K[X]) (t:K[X]) (a:ℕ) (bonus:K→ℕ):Prop:=
 ∀z∈g.S,∃μ b e h:K[X],Nonempty (Frame (g.r z) A μ (evalZContact F z)) ∧
  IsCoprime (g.r z) t∧(∀i,IsCoprime (X-C (x i)) (g.r z)) ∧
  g.r z=b*e∧b∣P z-μ∧IsCoprime (g.r z) h∧((evalZContact F z).coeff 1).eval (P z)=b^4*h ∧
  bonus z≤ a*d+4*a*e.natDegree
theorem travel [Fintype K] (D s a J w W top h:ℕ) (bonus:K→ℕ) (A:K[X]) (n:ℕ→ℕ)
  (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
  (dt:top+q*J≤ q*D) (nz:A≠0)
  (room:∀k≤ J,A.natDegree+(h-k)*U.card+n k≤ Fintype.card K)
  (size:d+2*(A.natDegree+(W+D*d))< g.S.card*d) (hd:5*a≤ D)
  (capacity:∀k≤ J,(W-w*k)+D*d<(h-k)*U.card+2*n k)
  (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
  (fd:F.natDegree≤1) (df:contactDeriv F=0) (even:s%2=0) (al:a≤ s)
  (pa:g.Passage A F x P t a bonus):
  Travel (rows s a J q n) F x y U g.S P t s J w W top h bonus:=by
 obtain ⟨T,law⟩:=g.gate D s a J w W top h A n x y U yd dt nz room size hd capacity
 refine ⟨T,?_⟩
 intro G gd dg Q eq deg zc wc ord test z hz onF
 have all:=law F G fd gd df dg even (fun i hi=>by
  obtain ⟨μ,_,_,_,p,_⟩:=pa i hi
  exact ⟨μ,p⟩) Q eq deg zc wc ord test z hz
 obtain ⟨μ,b,e,h',⟨p⟩,ct,cx,br,bp,ch,eh,bon⟩:=pa z hz
 have en:e≠0:=right_ne_zero_of_mul (br ▸ p.rn)
 have re:e∣g.r z:=⟨b,by rw[br,mul_comm]⟩
 refine ⟨g.r z^a*e^(4*a),mul_ne_zero (pow_ne_zero _ p.rn) (pow_ne_zero _ en),?_,
  ct.pow_left.mul_left (ct.of_isCoprime_of_dvd_left re).pow_left,
  fun i=>(cx i).pow_right.mul_right ((cx i).of_isCoprime_of_dvd_right re).pow_right,?_⟩
 ·rw[natDegree_mul (pow_ne_zero _ p.rn) (pow_ne_zero _ en),natDegree_pow,natDegree_pow]
  have rd:(g.r z).natDegree=d:=g.rd z hz
  rwa [rd]
 ·have ew:=resultant_on_witness (evalZContact F z) (evalZContact G z) (P z) s (natDegree_map_le.trans fd)
   (natDegree_map_le.trans gd) onF
  rw[eh] at ew
  rw[eq] at all
  simp only[spec_res] at all
  exact (p.cone (evalZContact G z) s).boost a al all (P z) b e h' _ br bp ch ew
end Graph
end
section
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
  {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
open B6402QuotientSpace
def raw (F:ContactPoly (Polynomial K)) (w W s q T:ℕ):Global K w W s q T →ₗ[K] Tri K where
 toFun u:=F.resultant (source q T u) 1 s
 map_add' u v:=by
  simp only[source_add,resultant_deg1_char2,coeff_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by
  simp only[source_smul,resultant_deg1_char2,cC,coeff_C_mul,mul_assoc,← Finset.mul_sum]
  rw[RingHom.id_apply,Algebra.smul_def];rfl
namespace FixedData
variable (p:FixedData F x y k U S P t H)
end FixedData
end
end
end ProximityPrize.SubmissionBinaryLower.Pole48
end UnitFourthPoleSweep48

section UnitFlexRow60
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
  {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
def bill (k m s d b:ℕ) (u:Prop) [Decidable u]:ℕ :=
 if k=0 then d else if u then s+2*b else resultantOrder m k s
def fitted (k m d b:ℕ) (u:Prop) [Decidable u]:ℕ :=
 if k=0 then d else if u then b else m
namespace FixedData
variable (p:FixedData F x y k U S P t H)
include p
theorem line (s d b:ℕ) (G:ContactPoly (Polynomial K))
  (fp:FixedPrize F G x y k U S P t s d b)
  (i:ι) (m:ℕ)
  (u:k i=0→ Tangent47.fibre F (x i) (y i) 1≠0)
  (ordinary:OrdGE (F.resultant G 1 s) (x i) (y i) (resultantOrder m (k i) s)) :
  OrdGE (F.resultant G 1 s) (x i) (y i) (bill (k i) m s d b (i∈U)):=by
 by_cases hk:k i=0
 ·rw[bill,ite_eq_left hk]
  exact fp.1 i hk (u hk)
 rw[bill,ite_eq_right hk]
 split
 ·exact fp.2.1 i (by assumption)
 ·exact ordinary
set_option maxHeartbeats 1300000 in
theorem vanish (s d b W:ℕ) (bonus:K→ℕ) (G:ContactPoly (Polynomial K))
  (fp:FixedPrize F G x y k U S P t s d b) (mv:Moved x S P t bonus F G)
  (z:K) (hz:z∈S) (onF:evalContact (evalZContact F z) (P z)=0)
  (A:Finset ι) (m r:ι→ℕ)
  (agree:∀i,i∈A↔(P z).eval (x i)=(y i).eval z)
  (unitfit:∀i,k i=0 → i∈A → (Tangent47.fibre F (x i) (y i) 1).eval z≠0)
  (miss:∀i,k i=0 → r i=0)
  (ordinary:∀i,(X-C (x i))^(if i∈A then 2*m i else 2*r i)∣evalContact (evalZContact G z) (P z))
  (deg:(evalContact (evalZContact G z) (P z)).natDegree≤ W)
  (load:W<(∑i,if i∈A then 2*fitted (k i) (m i) d b (i∈U) else 2*r i)+4*s*t.natDegree+bonus z) :
  evalContact (evalZContact G z) (P z)=0:=by
 obtain ⟨R,rn,rd,ct,cx,rs⟩:=mv z hz onF
 obtain ⟨V,ve,v0,v1⟩:=fp.2.2 z hz onF
 rw[ve] at rs deg ⊢
 obtain ⟨L,le⟩:=ct.pow_right.dvd_of_dvd_mul_left rs
 rw[le] at deg v0 v1 ⊢
 by_cases ln:L=0
 ·simp[ln]
 rw[natDegree_mul (pow_ne_zero _ p.tm.ne_zero) (mul_ne_zero rn ln),
  natDegree_mul rn ln,natDegree_pow] at deg
 let n (i:ι):=if i∈A then 2*fitted (k i) (m i) d b (i∈U) else 2*r i
 have div (i:ι):(X-C (x i))^(n i)∣L:=by
  refine (cx i).pow_left.dvd_of_dvd_mul_left ?_
  by_cases hk:k i=0
  ·by_cases hi:i∈A
   ·simp only[n,hi,ite_true,fitted,hk]
    exact v0 i hk ((agree i).mp hi) (unitfit i hk hi)
   simp[n,hi,miss i hk]
  by_cases hi:i∈U
  ·have h: i∈A:=(agree i).mpr (p.force i hi z hz)
   simp only[n,h,ite_true,fitted,hk,ite_false,hi]
   exact v1 i hi
  refine IsCoprime.dvd_of_dvd_mul_left (y:=t^(4*s)) (p.free i hk hi).pow ?_
  specialize ordinary i
  rw[ve,le] at ordinary
  simpa only [n,fitted,hk,hi,ite_false] using ordinary
 change W<(∑i,n i)+_+_ at load
 exact False.elim (ln (B6407MixedRegular.zero_of_root_orders x L n div (by omega)))
end FixedData
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Count
section
def height (d k:ℕ):ℕ:=
 -- These indices contribute no rows in either count.
 if k<2768 then
  (24256740000+532114800*d-1048575*k-2065700*(15776-k))/2+1
 else if k<10776 then
  (24231740000+532114800*d-1048575*k-2065700*(15776-k))/2+1
 else
  (24330000000+532114800*d-1048575*k-2094152*(15776-k))/2+1
def charge (d k:ℕ):ℤ:=(5250-free 2200 1050 k:ℕ)*(height d k:ℤ)
def ant (a b c e:ℤ) (k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
theorem delta (a b c e:ℤ) (k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i≤ j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5250-free 2200 1050 k:ℕ)≤ a*k+b∧2*(height d k:ℤ)≤ c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)≤ ant a b c e j-ant a b c e i:=by
 rw[←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36≤ d):
  ∑ k∈Finset.range 22338,charge d k≤146505400209579688+21842481110625000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4600,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5250-free 2200 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=24330000002+532114800*(d:ℤ)
 let f:ℤ:=e-2094152*15776
 let g:ℤ:=24231740002+532114800*(d:ℤ)-2065700*15776
 have t1:=chunk d 4600 8800 5 (-23000) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk d 8800 10776 0 21000 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk d 10776 15776 0 21000 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk d 15776 22338 0 21000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (charge d) (show 15776≤22338 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 10776≤15776 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 8800≤10776 by decide),
  ←Finset.sum_range_add_sum_Ico (charge d) (show 4600≤8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev Rows (q d:ℕ):=rows 2200 1050 22337 q (height d)
theorem price (q d:ℕ) (lo:36≤ d):
  (2:ℤ)*Fintype.card (Rows q d)≤ q*(293010800419159376+43684962221250000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 22338,(5250-free 2200 1050 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
/-- For the low cost range we truncate at 1508. The free rows then
    stop at 2768, so the first affine segment must start earlier. -/
def chargeWide64 (d k:ℕ):ℤ:=(7540-free 2200 1508 k:ℕ)*(height d k:ℤ)
theorem chunkWide64 (d i j:ℕ) (a b c e:ℤ) (ij:i≤ j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(7540-free 2200 1508 k:ℕ)≤ a*k+b∧2*(height d k:ℤ)≤ c*k+e):
  48*(∑k∈Finset.Ico i j,chargeWide64 d k)≤ ant a b c e j-ant a b c e i:=by
 rw[←Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold chargeWide64
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem totalWide64 (d:ℕ) (lo:36≤ d):
  ∑ k∈Finset.range 22338,chargeWide64 d k≤200480959618168515+33207526028586000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 2768,chargeWide64 d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:7540-free 2200 1508 k=0:=by unfold free;omega
  simp[chargeWide64,e]
 let e:ℤ:=24330000002+532114800*(d:ℤ)
 let f:ℤ:=e-2094152*15776
 let g:ℤ:=24231740002+532114800*(d:ℤ)-2065700*15776
 have t1:=chunkWide64 d 2768 8800 5 (-13840) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunkWide64 d 8800 10776 0 30160 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunkWide64 d 10776 15776 0 30160 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunkWide64 d 15776 22338 0 30160 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 15776≤22338 by decide),
  ←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 10776≤15776 by decide),
  ←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 8800≤10776 by decide),
  ←Finset.sum_range_add_sum_Ico (chargeWide64 d) (show 2768≤8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev RowsWide64 (q d:ℕ):=rows 2200 1508 22337 q (height d)
theorem priceWide64 (q d:ℕ) (lo:36≤ d):
  (2:ℤ)*Fintype.card (RowsWide64 q d)≤ q*(400961919236337030+66415052057172000*(d:ℤ)):=by
 have E:Fintype.card (RowsWide64 q d)=(∑ k∈Finset.range 22338,(7540-free 2200 1508 k)*height d k)*q:=by
  unfold RowsWide64 rows
  rw[Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,←mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (totalWide64 d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold chargeWide64 at h
 linarith only[h]
def charged53 (lite:Bool) (d:ℕ):ℕ:=
 if lite then d else if d=0 then 0 else d
def factor53 (lite:Bool):ℕ:=if lite then 1050 else 1508
end
section
theorem costRows60 (lite:Bool) (q d:ℕ) (lo:36≤d):
  (2:ℤ)*Fintype.card (rows 2200 (factor53 lite) 22337 q (height (d+1)))≤
   q*(467376971293509030+66415052057172000*(charged53 lite d:ℤ)):=by
 cases lite
 ·apply (priceWide64 q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[charged53,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 ·apply (price q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[charged53,if_true]
  omega
private theorem padAffine60 (x a b u m W C:ℕ) (ax:a≤x) (xb:x≤b)
  (ha:a*m+W≤C+a*u) (hb:b*m+W≤C+b*u):
  x*m+W≤C+x*u:=by
 rcases le_total m u with h|h
 ·have hh:=Nat.mul_le_mul_left (x-a) h
  rw[Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m ax
  have hu:=Nat.mul_le_mul_right u ax
  omega
 ·have hh:=Nat.mul_le_mul_left (b-x) h
  rw[Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m xb
  have hu:=Nat.mul_le_mul_right u xb
  omega
theorem forcePad60 (a:ℕ) (al:a≤1508) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K→ℕ) (A:K[X]) (x:ι↪K) (y:ι→ K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree≤ q)
  (lo:36≤ d) (hi:d≤7400) (nz:A≠0) (ad:A.natDegree≤352548)
  (sz:100000000000≤ g.S.card) (room:1000000000000000≤ Fintype.card K)
  (hd:W+15776*2097152≤24522000000+463000000+15776*13000+15776*U.card)
  (hm:W+5000*2097152≤24200000000+380000000+5000*13000+5000*U.card)
  (low:1940000≤ U.card) (hiU:U.card≤2097152) (wc:W≤24330000000+75000000)
  (hw:w=1048575) (jh:j=22337) (hh:h=15738)
  (F:ContactPoly (Polynomial K)) (P:K→ K[X]) (t:K[X])
  (fd:F.natDegree≤1) (df:contactDeriv F=0)
  (pa:g.Passage A F x P t a B)
  (top:ℕ) (tt:top≤532092400*q):
  Travel (rows 2200 a 22337 q (height (d+1))) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.travel 532114800 2200 a 22337 1048575 W top 15738 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 15738-k≤15776 by omega) hiU
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (15776-k) low
 -- The charged rows keep their original envelope. The new local order
 -- loses at most 38 per point, covered by the extra interpolation layer.
 have loss : (15776-k)*U.card ≤ (15738-k)*U.card+79691776 := by
  have t := Nat.mul_le_mul_right U.card (show 15776-k≤15738-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=padAffine60 (15776-k) 5000 15776 U.card 2065700 W (24231740000+463000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2065700] at e
  omega
 -- On the charged rows the interpolation stops at 15776 - 2768.
 split
 ·have e:=padAffine60 (15776-k) 5000 13008 U.card 2065700 W (24231740000+443000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hm,hd])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=padAffine60 (15776-k) 0 5000 U.card 2094152 W (24330000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear * - wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2094152] at e
  omega
end
end Count
end
end
end ProximityPrize.SubmissionBinaryLower.Pole48
end UnitFlexRow60

section UnitFourthMotionToll48
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open Tangent47
namespace Motion48
section
def A48:ℕ:=1477460
noncomputable def gate2Weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (L:ℕ):ℕ:=
 9138*A48+392*(regular f).card+6262*L+2200*(three f).card+10384*(U).card-1
noncomputable def gate2Depth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4569)
 else if f.k i=2 then (if i∈regular f then 4765 else 4569)
 else 5669
noncomputable def gate2Miss {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 196 else 0
def gate2LocalCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2200:ℤ)*(T+1)-q*localMoment m 2200 -
  ((rankKerD (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2199)
def gate2GroupedCost (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ M:ℕ):ℤ:=
 (n₀:ℤ)*gate2LocalCost q T H 0 0 +
 (n₁:ℤ)*gate2LocalCost q T H 4569 1 +
 (nₑ:ℤ)*gate2LocalCost q T H 4569 2 +
 (nᵣ:ℤ)*gate2LocalCost q T H 4765 2 +
 (n₃:ℤ)*gate2LocalCost q T H 5669 3 +
 (M:ℤ)*(gate2LocalCost q T H 0 1-gate2LocalCost q T H 4569 1)
theorem gate2_local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (U:Finset I) (u1:∀i∈U,f.k i=1) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
  (∑ i:I,gate2LocalCost q T H (gate2Depth f U i) (f.k i)) =
   gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (U).card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   gate2LocalCost q T H (gate2Depth f U i) (f.k i) =
   (if i∈s0 then gate2LocalCost q T H 0 0 else 0) +
   (if i∈s1 then gate2LocalCost q T H 4569 1 else 0) +
   (if i∈s2e then gate2LocalCost q T H 4569 2 else 0) +
   (if i∈s2r then gate2LocalCost q T H 4765 2 else 0) +
   (if i∈s3 then gate2LocalCost q T H 5669 3 else 0) +
   (if i∈U then gate2LocalCost q T H 0 1-gate2LocalCost q T H 4569 1 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,gate2Depth,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
theorem gate2_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap: ∀ i,f.k i≤3) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5595422)
  (L:ℕ) (Az:Finset I) (low:L≤(Az.filter fun i=>f.k i=0).card) (many:A48≤ Az.card) (forced:three f ⊆ Az) (joint:U ⊆ Az)
  :
  gate2Weight f U L < ∑ i:I,if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 7700 (9761) (i∈U) else 2*gate2Miss f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 7700 (9761) (i∈U) else 2*gate2Miss f i:ℕ):ℤ) =
    (if i∈regular f then (392:ℤ) else 0) +
    (if i∈three f then (2200:ℤ) else 0) +
    (if i∈Az then (9138:ℤ)+(if f.k i=0 then 6262 else 0) else 0) +
    (if i∈U then (10384:ℤ) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   have hA:=joint hj
   simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,gate2Depth,Pole48.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,gate2Miss,hj]
 have hsum:((∑ i:I,if i∈Az then 2*Pole48.fitted (f.k i) (gate2Depth f U i) 7700 (9761) (i∈U) else 2*gate2Miss f i:ℕ):ℤ) =
   392*((regular f).card:ℤ)+2200*((three f).card:ℤ)+9138*(Az.card:ℤ) +
   6262*((Az.filter fun i=> f.k i=0).card:ℤ)+10384*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[hsum]
 unfold gate2Weight A48 at *
 omega
def Gate2Certificate (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤22337 ∧
  E.card≤2097152*(42*q) ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤532092400*q) ∧
  weightedSupportDegree Q wY≤24100000000 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4569:ℤ)*((Az z).card-(A48:ℤ))≤205100000)
def gateWitness (q:ℕ):CapWitness:=
 ⟨true,785,10282643839,150,159,428726,8045094107,(if q=1 then 18325640794 else 32629829077),0,0⟩
open B6407NativeLabelAssembly
theorem pay47 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (4282000000000000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (4281999999900000000*q):=
  SliceTicket.lineOrder Q 4569 22337 (532092400*q) 24100000000 205100000
   (gateWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> by
    have h:=deficit z (Finset.mem_sdiff.mp hz).1
    have ha:A48≤ B6407HybridP64.A:=by decide
    omega)
 refine ⟨E,1,fun _=> S \ E,fun _=> 4281999999900000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
private theorem g2_src_early:
  affineMoments 1048575 2200 13538 2201 =
   ![2423301,3554174800,0,3726817063822600,6150179859573245650,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_long:
  affineMoments 1048575 2200 13538 13537 =
   ![27368169,199832871492,0,209539724014516500,1905692947762274567050,0,0,0]:=by
 apply extendPairReceipt 1048575 2200 13538 2201 5668 0 2200 0 2201 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_full:
  affineMoments 1048575 2200 13538 13538 =
   ![27370369,199862652892,0,209570952043602600,1906115681592013102750,0,0,0]:=by
 rw[show (13538:ℕ)=13537+1 by decide,momentsNext,g2_src_long]
 decide +kernel
private theorem g2_src_moments:
  moments 1048575 2200 13538 =
   (27370369,199862652892,209570952043602600,1906115681592013102750):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 2199 13533 2200 =
   ![2421100,3549332600,0,3721739656378700,6139009563196665650,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_long:
  affineMoments 1048575 2199 13533 13532 =
   ![27345834,199594830710,0,209290120438556684,1902717455624716511660,0,0,0]:=by
 apply extendPairReceipt 1048575 2199 13533 2200 5666 0 2199 0 2200 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_full:
  affineMoments 1048575 2199 13533 13533 =
   ![27348033,199624587578,0,209321322744003083,1903139685222017182928,0,0,0]:=by
 rw[show (13533:ℕ)=13532+1 by decide,momentsNext,g2_cof_long]
 decide +kernel
private theorem g2_cof_moments:
  moments 1048575 2199 13533 =
   (27348033,199624587578,209321322744003083,1903139685222017182928):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*13537≤ W) (r:q*13537≤ T+1):
  (linearDimension 1048575 W 2200 q T 13537 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*27370369-q*199862652892) -
    (((T:ℤ)+1)*209570952043602600-q*1906115681592013102750):=by
 have ss:=dimension_eq_moments 1048575 W 2200 q T 13537 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[g2_src_moments] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤ W) (hT:H≤ T)
  (h:1048575*13532≤ W-WF) (r:q*13532≤ T-H+1):
  (linearDimension 1048575 (W-WF) 2199 q (T-H) 13532 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*27348033-q*199624587578) -
    (((T:ℤ)-H+1)*209321322744003083-q*1903139685222017182928):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 2199 q (T-H) 13532 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[g2_cof_moments] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
end
section
def slot (q H n₀ M dt:ℕ):ℤ:=
 let T:=532000000*q
 (n₀:ℤ)*29648850*((T:ℤ)+17600*H+1)+
 (dt:ℤ)*76761722*((T:ℤ)+2200*H+1)+
 ((dt:ℤ)*1100^2+(M:ℤ)*(10861^2-1100^2))*((T:ℤ)+24537*H+1)
def graphBill (q o d:ℕ):ℤ:=
 (q:ℤ)*(467376971293509030*o+66415052057172000*d)
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d:ℕ):ℤ:=
 let T:=532000000*q
 ((W+1)*(((T:ℤ)+1)*27370369-q*199862652892) -
  (((T:ℤ)+1)*209570952043602600-q*1906115681592013102750)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*27348033-q*199624587578) -
  (((T:ℤ)-H+1)*209321322744003083-q*1903139685222017182928)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ M +
  (nᵣ:ℤ)*(feeRows 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1) +
  slot q H n₀ M dt)-graphBill q o d
def Pressure (t n₀ n₁ n₃ L M dt B o d:ℕ):Prop:=
 31248133288497+120384272*n₃+3212444070*o+456493694*d <
 100000000*t+138335700*n₀+129265986*n₁+511439926*L+218885834*M+148448064*dt+81673*B
end
section
theorem local_0_2200:
  rankKerD 0 2200=0∧localMoment 0 2200=0:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_0_2199:
  rankKerD 0 2199=0∧localMoment 0 2199=0:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4569_2200:
  rankKerD 4569 2200=36659826565∧localMoment 4569 2200=140910677832230:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4568_2199:
  rankKerD 4568 2199=36628899004∧localMoment 4568 2199=140753493175562:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4567_2199:
  rankKerD 4567 2199=36611223272∧localMoment 4567 2199=140661718572318:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4765_2200:
  rankKerD 4765 2200=40211457795∧localMoment 4765 2200=159702021265470:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4763_2199:
  rankKerD 4763 2199=40159731634∧localMoment 4763 2199=159428430035622:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5669_2200:
  rankKerD 5669 2200=58780628015∧localMoment 5669 2200=268258447495630:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5666_2199:
  rankKerD 5666 2199=58690993789∧localMoment 5666 2199=267711301981640:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
section
abbrev Data (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]):=
 Pole48.FixedData f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) f.k U S P t (mixed q f.F)
theorem charge50 (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
  (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
  {β:ℕ} (bl:β≤1) (tight:β=0→ p.tight=true):
  (Fintype.card (p.Charge 2200 13537 (532000000*q+2200*mixed q f.F) 7700 9761):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)*(532000000*q+2200*mixed q f.F+1)
   ≤ slot q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=532000000*q
 have le:p.E.natDegree≤ t.natDegree:=by omega
 have cap:(Fintype.card (Pole48.Fixed.DuoRows50 p.tight 2200 13537 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)≤76761722*t.natDegree:=by
  rcases (show β=0∨β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Price50 2200 13537 t.natDegree p.E.natDegree) by rfl,
    Pole48.Fixed.prices50 _ _ le]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 false 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Col50 2200 13537 t.natDegree) by rfl,
    Pole48.Fixed.col_count]
   omega
  | true=>
   rw[show Fintype.card (Pole48.Fixed.DuoRows50 true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (Pole48.Fixed.Price50 2200 13537 t.natDegree p.E.natDegree) by rfl,
    Pole48.Fixed.prices50 _ _ le]
   omega
 have pc:=mul_le_mul_of_nonneg_right cap
  (show (0:ℤ)≤532000000*q+2200*mixed q f.F+1 by positivity)
 unfold Pole48.FixedData.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,Pole48.Mandatory.count,
  Fintype.card_prod,Pole48.Mandatory.count,Fintype.card_prod,box_card,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold slot count
 rw[ed] at dd
 have v:((p.D.natDegree:ℤ)+U.card)≤ t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)≤1100^2*((532000000:ℤ)*q+24537*H+1) by positivity)
 dsimp only[H] at h
 rw[show (7700*(7700+1)/2:ℕ)=29648850 by decide,show (2200/2:ℕ)=1100 by decide]
 push_cast
 rw[ed] at pc ⊢
 linarith only[h,pc]
end
section
noncomputable def workload (U:Finset I) (L dt B:ℕ):=gate2Weight f U L+8800*dt+B
noncomputable def effective (U:Finset I) (L dt B:ℕ):=workload f U L dt B +2200*(f.WF-1048574)
noncomputable def exceptional:=(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card
theorem part (kcap:∀i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptional f=2097152:=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2∧i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 exact hpart
end
section
noncomputable def high:=Finset.univ.filter fun i:I=>f.k i=2
theorem floor (kcap:∀i,f.k i≤3):
  2097152=(high f).card+count f.k 0+count f.k 1+count f.k 3∧(high f).card≤2097152:=by
 refine ⟨?_,(Finset.card_le_univ _).trans BinaryLargeGap.index_card.le⟩
 have hp (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
   (if f.k i=3 then 1 else 0)+(if f.k i=2 then 1 else 0)=1:=by
  have:=kcap i
  interval_cases v:f.k i<;>simp[v]
 have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
  Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at h
 unfold high
 rw[show N=2097152 by decide] at h
 unfold count
 omega
theorem high_ord (U:Finset I) (i:I) (hi:i∈high f):
  15738≤ resultantOrder (gate2Depth f U i) (f.k i) 2200:=by
 have h:f.k i=2:=(Finset.mem_filter.mp hi).2
 simp[gate2Depth,resultantOrder,h]
 split_ifs<;>decide
def Toll (dt B:ℕ):Prop:=
 2200*(f.WF-5242874+4*count f.k 0+2*count f.k 1)+0*count f.k 0+8800*dt+B ≤
  2200*(238080+2*count f.k 3)+205100000
theorem toll (wfLo:5242874≤ f.WF) (kcap:∀i,f.k i≤3) (dt B:ℕ) (tl:Toll f dt B)
  (Az:Finset I) (many:A48≤ Az.card) (forced:three f⊆Az):
  2200*G_val f.WF f.k Az+0*(count f.k 0:ℤ)+8800*dt+B≤205100000:=by
 let a i:=(Az.filter fun j=>f.k j=i).card
 have cnt (i:ℕ):a i≤ count f.k i:=Finset.card_le_card fun j hj=>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
 have a3:count f.k 3≤ a 3:=Finset.card_le_card fun i hi=>
  Finset.mem_filter.mpr ⟨forced hi,(Finset.mem_filter.mp hi).2⟩
 have x3:(Az.filter fun j=>3≤ f.k j).card=a 3:=by
  unfold a
  apply congrArg Finset.card
  ext j
  simp only[Finset.mem_filter]
  exact and_congr_right fun _=>⟨fun h=>le_antisymm (kcap j) h,fun h=>h.ge⟩
 have hpart:a 0+a 1+a 2+a 3=Az.card:=by
  have hp (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=2 then 1 else 0)+(if f.k i=3 then 1 else 0)=1:=by
   have:=kcap i
   interval_cases v:f.k i<;>simp[v]
  have h:=Finset.sum_congr (s₁:=Az) rfl (fun i (_:i∈Az)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at h
  exact h
 unfold G_val
 rw[x3]
 have h0:=cnt 0
 have h1:=cnt 1
 unfold Toll at tl
 unfold A48 at many
 unfold a at h0 h1 a3 hpart ⊢
 rw[show wY-1=1048574 by decide]
 omega
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end UnitFourthMotionToll48

section UnitFourthNatSites48
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
section
theorem van_dvd {a b:K[X]} {x:L₀} (xa:zmap x a=0) (ab:a∣b):zmap x b=0:=
 zero_dvd_iff.mp (xa ▸ map_dvd (zmap x) ab)
theorem dsq (a:K[X]):(a^2).derivative=0:=by
 rw[derivative_pow,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,zero_mul]
theorem derivative_flat_dvd (t g:K[X]) (k:ℕ) (h:t^(2*k)∣g):t^(2*k)∣g.derivative:=by
 obtain ⟨b,hb⟩:=h
 rw[hb,derivative_mul,show (t^(2*k)).derivative=0 by
  rw[mul_comm,pow_mul,dsq],zero_mul,zero_add]
 exact dvd_mul_right _ _
structure Charges (D:KerD45Data) (t:K[X]):Prop where
 a:t^4∣D.gj 2
 b:t^2∣D.gj 1
 m1:t∣Mi D 1
 m2:t^3∣Mi D 2
 ct:ChartNative47 D
 jet: ∃u:K[X],t∣u∧u∣t∧u≠0∧Jet50 D u
namespace Charges
variable {t:K[X]} (c:Charges D t)
include c
theorem ad:t^4∣(D.gj 2).derivative:=derivative_flat_dvd t _ 2 c.a
theorem bd:t^2∣(D.gj 1).derivative:=derivative_flat_dvd t _ 1 c.b
theorem simple (x:L₀) (tx:zmap x t=0) (cx:zmap x (D.gj 0)=0):
  zmap x (D.gj 0).derivative≠0:=by
 have v {r:K[X]} {k:ℕ} (h:0< k) (v:t^k∣r):zmap x r=0:=van_dvd tx ((dvd_pow_self _ h.ne').trans v)
 exact primitive_at c.ct x (v (by decide) c.a) (v (by decide) c.b) cx
  (v (by decide) c.ad) (v (by decide) c.bd) (van_dvd tx c.m1) (v (by decide) c.m2)
theorem shape:Pole48.Fixed.Shape t D.F:=by
 have e1:D.F.coeff 1=D.f1:=by rw[KerD45Data.f1]
 have e0:D.F.coeff 0=D.f0:=by rw[KerD45Data.f0]
 have th (k:ℕ):t^(k-0)∣D.f1.coeff k:=by
  rw[h0]
  simp only[coeff_add,coeff_C_mul_X_pow,coeff_C]
  refine dvd_add (dvd_add ?_ ?_) ?_
  ·split_ifs with h
   ·subst k;exact c.a
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact c.b
   ·exact dvd_zero _
  split_ifs with h
  ·subst k;exact one_dvd _
  ·exact dvd_zero _
 constructor
 ·rw[e1,e0]
  obtain ⟨u,tu,ut,un,jet⟩:=c.jet
  obtain ⟨pj⟩:=pole_reduce50 un jet (fun x ex=>c.simple x (van_dvd ex ut))
  obtain ⟨H,hp⟩:=pole_expand50 pj
  exact ⟨H,relief_down50 hp tu⟩
 ·rw[e1];exact th
 ·intro k
  rw[e0,Projective47.f0,show C (D.gj 0).derivative*X=C (D.gj 0).derivative*(X:K[X][X])^1 by simp]
  simp only[coeff_add,coeff_C_mul_X_pow,coeff_C]
  refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
  ·split_ifs with h
   ·subst k;exact one_dvd _
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;rw[show 2-1=1 by decide,pow_one];exact c.m1
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact c.m2
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact one_dvd _
   ·exact dvd_zero _
  ·split_ifs with h
   ·subst k;exact c.bd
   ·exact dvd_zero _
  split_ifs with h
  ·subst k;exact c.ad
  ·exact dvd_zero _
 ·intro k hk
  rw[e1]
  by_cases h:k=1
  ·subst k;rw[h0];simp only[coeff_add,coeff_C_mul_X_pow,coeff_C];norm_num
  ·exact (pow_dvd_pow t (show 2≤ k-0 by omega)).trans (th k)
 ·intro u ut h du
  have z:(D.F.coeff 1).coeff 0=D.gj 0:=by rw[e1,h0];simp only[coeff_add,coeff_C_mul_X_pow,coeff_C];norm_num
  rw[z] at h du
  apply isCoprime_self.mp
  rw[zcop]
  intro x
  left
  intro ux
  exact c.simple x (van_dvd ux ut) (van_dvd ux h) (van_dvd ux du)
end Charges
end
namespace Charges
variable {t:K[X]} (c:Charges D t)
include c
theorem germ (W:K[X]):t^2∣D.f1.eval W-D.gj 0:=by
 rw[h0,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_C,add_sub_cancel_right]
 exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow t (show 2≤4 by decide)).trans c.a) _)
  (dvd_mul_of_dvd_left c.b _)
theorem gd (W:K[X]):t^2∣(D.f1.eval W).derivative-(D.gj 0).derivative:=by
 rw[←derivative_sub]
 exact derivative_flat_dvd _ _ 1 (c.germ W)
theorem fg (W:K[X]):t∣D.f0.eval W-(Mi D 0+(D.gj 0).derivative*W):=by
 rw[Projective47.f0]
 simp only[eval_add,eval_mul,eval_C,eval_pow,eval_X]
 rw[show ∀a b c d e f:K[X],a+b+c+d+e+f-(a+d)=b+c+e+f by intros;ring]
 exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left c.m1 _)
  (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:3≠0)).trans c.m2) _))
  (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:2≠0)).trans c.bd) _))
  (dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide:4≠0)).trans c.ad) _)
theorem simple_cop {R:K[X]} (rt:R∣t) (rc:R∣D.gj 0):
  IsCoprime R (D.gj 0).derivative:=by
 rw[zcop]
 intro x
 by_cases h:zmap x R=0
 ·exact Or.inr (c.simple x (van_dvd h rt) (van_dvd h rc))
 ·exact Or.inl h
theorem simple_h {R:K[X]} (rt:R∣t) (rc:R∣D.gj 0) (W:K[X]):
  IsCoprime R (D.f1.eval W).derivative:=by
 rw[zcop]
 intro x
 by_cases h:zmap x R=0
 ·right
  have e:=van_dvd h (rt.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.gd W)))
  rw[map_sub] at e
  rw[sub_eq_zero.mp e]
  exact c.simple x (van_dvd h rt) (van_dvd h rc)
 ·exact Or.inl h
end Charges
namespace Charges
variable {t:K[X]} (c:Charges D t)
theorem hf (D:KerD45Data):D.f0.eval D.P=D.f1.eval D.P*D.P.derivative:=by
 rw[mul_comm]
 exact (eq_neg_of_add_eq_zero_left (at_real47 D)).trans (CharTwo.neg_eq _)
include c
theorem center {z:K} {A B:K[X][X]} {F:ContactPoly (Polynomial K)}
  (ae:A.map (evalRingHom z)=Mi D 0) (be:B.map (evalRingHom z)=(D.gj 0).derivative)
  (fe:evalZContact F z=D.F)
  {R:K[X]} (rt:R∣t) (rc:R∣D.gj 0):
  Mandatory.Center R A B F z D.P:=by
 have he:R∣D.f1.eval D.P:=by
  exact (dvd_sub_left rc).mp (rt.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.germ D.P)))
 have hc:R∣Mi D 0-(D.gj 0).derivative*D.P:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  exact (dvd_sub_right (by rw[hf];exact dvd_mul_of_dvd_left he _:R∣D.f0.eval D.P)).mp
   (rt.trans (c.fg D.P))
 constructor
 ·rw[be];exact c.simple_cop rt rc
 ·rw[ae,be];exact hc
 ·rw[fe,←KerD45Data.f1];exact he
 ·rw[fe,←KerD45Data.f1];exact c.simple_h rt rc _
 ·rw[fe,←KerD45Data.f1,←KerD45Data.f0];exact hf D
end Charges
noncomputable def ca (F:ContactPoly (Polynomial K)):=(F.coeff 0).coeff 0
noncomputable def cb (F:ContactPoly (Polynomial K)):=(F.coeff 0).coeff 1
theorem coeff_cap (F:ContactPoly (Polynomial K)) (q j:ℕ):
  Mandatory.Cap ((F.coeff 0).coeff j) (mixed q F):=by
 intro i
 by_cases h:((F.coeff 0).coeff j).coeff i=0
 ·simp[h]
 exact (Nat.le_add_right _ _).trans ((mixed_le_iff q _ F).mp (le_refl _) 0 j i h)
theorem coords {z:K} (d:NativeAt g z (P z) (Az z)):
  (ca g.F).map (evalRingHom z)=Mi d.D 0 ∧
  (cb g.F).map (evalRingHom z)=(d.D.gj 0).derivative:=by
 have e (k:ℕ):((g.F.coeff 0).coeff k).map (evalRingHom z)=d.D.f0.coeff k:=by
  rw[KerD45Data.f0,d.contact]
  simp only[evalZContact,coeff_map,coe_mapRingHom]
 unfold ca cb
 rw[e,e,Projective47.f0]
 simp only[coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_mul_X]
 norm_num
theorem charges (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1∨q=2)
  {z:K} (h:z∈u.V) (rt:IsCoprime (p.r z) v.t):
  Charges (x.d z (u.good z h).mem).D (normalize v.t):=by
 let hz:=(u.good z h).mem
 obtain ⟨m2,m1,A,B,pa,pb,_⟩:=u.joint_charge47 x h hq rt
 rw[x.m1 z hz] at m1
 rw[x.m2 z hz] at m2
 rw[x.a z hz] at pa
 rw[x.b z hz] at pb
 have n:normalize v.t∣v.t:=(normalize_associated _).dvd
 exact ⟨(pow_dvd_pow_of_dvd n 4).trans ⟨_,pa⟩,(pow_dvd_pow_of_dvd n 2).trans ⟨_,pb⟩,
  n.trans m1,(pow_dvd_pow_of_dvd n 3).trans m2,x.chart z hz,
  ⟨v.t,n,(normalize_associated _).symm.dvd,v.tn,u.joint_jet50 x h hq rt⟩⟩
section
open Family47.LinearJet.Pencil.Reduced.Equiv
section
theorem cp (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g):
  Span47.Param47 S 84 f.c:=
 (joint_param47 hq win 1 0 S).congr fun z hz=>by
  rw[x.c z hz]
  exact (joint_special47 (x.d z hz) 0).1.symm
def GCD (t h A:K[X]):Prop:=
 A∣t∧A∣h∧∀b:K[X],b∣t→b∣h→b∣A
theorem cohort (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g)
  {V:Finset K} (sub:V⊆S) (t:K[X]) (tn:t≠0) (large:t.natDegree*84< V.card):
  ∃U⊆V,V.card≤ U.card+t.natDegree*84∧∃A:K[X],A.Monic∧∀z∈U,GCD t (f.c z) A:=by
 have n (z:K) (h:z∈V):f.c z≠0:=fun e=>f.noRoot z (sub h) 0 1 one_ne_zero (by simp[e])
 obtain ⟨U,us,cc,A,an,at₁,gc⟩:=(cp x hq win).select_gcd sub n t tn large
 refine ⟨U,us,cc,normalize A,monic_normalize an,?_⟩
 intro z hz
 obtain ⟨ca,l⟩:=gc z hz
 exact ⟨normalize_dvd_iff.mpr at₁,normalize_dvd_iff.mpr ca,
  fun b bt bc=>dvd_normalize_iff.mpr (l b bt bc)⟩
namespace GCD
variable {t h A:K[X]} (f0:GCD t h A)
include f0
theorem dual {R:K[X]} (th:t∣R-h):GCD t R A:=by
 refine ⟨f0.1,(dvd_sub_left f0.2.1).mp (f0.1.trans th),?_⟩
 exact fun b bt br=>f0.2.2 b bt ((dvd_sub_right br).mp (bt.trans th))
theorem vanish (x:L₀) (tx:zmap x t=0) (hx:zmap x h=0):zmap x A=0:=by
 have a:EuclideanDomain.gcd t h∣A:=f0.2.2 _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
 have e:EuclideanDomain.gcd t h=t*EuclideanDomain.gcdA t h+h*EuclideanDomain.gcdB t h:=
  EuclideanDomain.gcd_eq_gcd_ab _ _
 apply van_dvd _ a
 rw[e,map_add,map_mul,map_mul,tx,hx,zero_mul,zero_mul,zero_add]
theorem split (unit:IsCoprime A h.derivative):
  ∃L:K[X],h=A*L∧IsCoprime t L:=by
 obtain ⟨L,eq⟩:=f0.2.1
 refine ⟨L,eq,(zcop _ _).mpr ?_⟩
 intro x
 by_contra! h
 have a:=f0.vanish x h.1 (by rw[eq,map_mul,h.2,mul_zero])
 have b:=((zcop _ _).mp unit x).resolve_left (not_not.mpr a)
 apply b
 rw[eq,derivative_mul,map_add,map_mul,map_mul,h.2,a,mul_zero,zero_mul,zero_add]
end GCD
end
section
def sites (g:Model u₀ u₁ q) (t:K[X]):=
 Finset.univ.filter fun i:I=> g.k i=1∧t.eval (BinaryIRSProfile.domain i)=0
theorem at_sites {z:K} (d:NativeAt g z (P z) (Az z)) {t:K[X]} (c:Charges d.D t)
  (i:I) (hi:i∈sites g t) (T:Finset K) (sz:6≤ T.card):
  i∈Az z∧X-C (BinaryIRSProfile.domain i)∣d.D.gj 0:=by
 obtain ⟨_,hk,ti⟩:=Finset.mem_filter.mp hi
 refine ⟨joint_force47 d i hk ti ((pow_dvd_pow t (show 2≤4 by decide)).trans c.a)
  c.b ((dvd_pow_self _ (by decide:3≠0)).trans c.m2) c.m1 T sz,?_⟩
 have hit:=Fibre47.receiver d.D i (by rw[d.orders,hk])
 have e:(liftH d.D (C (d.D.y i)) 1).eval (BinaryIRSProfile.domain i)=0:=by
  rw[hOne,Fibre47.evalbi,eval_C];exact hit.2
 have tdiv:X-C (BinaryIRSProfile.domain i)∣t:=dvd_iff_isRoot.mpr ti
 have h:=tdiv.trans ((dvd_pow_self _ (by decide:2≠0)).trans (c.germ (C (d.D.y i))))
 rw[hOne] at e
 exact (dvd_sub_right (dvd_iff_isRoot.mpr e)).mp h
theorem et {t A:K[X]} {z:K} (d:NativeAt g z (P z) (Az z)) (c:Charges d.D t)
  (ga:GCD t (d.D.gj 0) A) (am:A.Monic) (T:Finset K) (sz:6≤ T.card):
  ∃R:K[X],A=R*loc (sites g t)∧R.Monic∧IsCoprime R (loc (sites g t)):=by
 let E:=loc (sites g t)
 have em:E.Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _
 have ea:E∣A:=by
  rw[←pow_one E]
  apply loc_dvd_pow
  intro i hi
  rw[pow_one]
  exact ga.2.2 _ (dvd_iff_isRoot.mpr (Finset.mem_filter.mp hi).2.2) (at_sites d c i hi T sz).2
 obtain ⟨R,hr⟩:=ea
 have eq:A=R*E:=hr.trans (mul_comm _ _)
 have rm:R.Monic:=by
  have e:=(show leadingCoeff A=1 from am)
  rw[eq,leadingCoeff_mul,em.leadingCoeff,mul_one] at e
  exact e
 refine ⟨R,eq,rm,(zcop R E).mpr ?_⟩
 intro x
 by_contra! h
 have ax:zmap x A=0:=by rw[eq,map_mul,h.1,zero_mul]
 have nz:=c.simple x (van_dvd ax ga.1) (van_dvd ax ga.2.1)
 obtain ⟨L,hl⟩:=ga.2.1
 apply nz
 rw[hl,derivative_mul,map_add,map_mul,map_mul,ax,zero_mul,add_zero,eq,derivative_mul,
  map_add,map_mul,map_mul,h.1,h.2,zero_mul,mul_zero,zero_add,zero_mul]
theorem free_sites {z:K} (d:NativeAt g z (P z) (Az z)) {t:K[X]} (c:Charges d.D t)
  (i:I) (hk:g.k i≠0) (hi:i∉sites g t) (T:Finset K) (sz:6≤ T.card):
  IsCoprime (X-C (BinaryIRSProfile.domain i)) t:=by
 apply (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
 rw[dvd_iff_isRoot]
 intro hx
 have hi1:g.k i≠1:=fun e=>hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,hx⟩)
 exact Fibre47.thole d.D i (by rw[d.orders];omega) _ c.m1 c.m2 c.a c.b
  (Fibre47.witness d i T sz) hx
end
end
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFourthNatSites48
end Batch68FourthNatSites48
