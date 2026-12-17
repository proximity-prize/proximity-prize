import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPanel47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushQuota51
import ProximityPrize.SubmissionBinaryLower.PackOfFourthOverlay47
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}
theorem m4_discr51 (a b c y l:K[X])
    (mb:l^2∣b) (mc:l^4∣a*y^4+b*y^2+c):
    l^8∣(a*c).derivative^2+(a*b).derivative*(b*c).derivative:=by
  let d:=a*y^4+b*y^2+c
  have sq (u v:K[X]):(u^2*v).derivative=u^2*v.derivative:=by
    rw [derivative_mul,derivative_square,zero_mul,zero_add]
  have lift {u v:K[X]} (h:u^2∣v):u^2∣v.derivative:=by
    obtain ⟨z,rfl⟩:=h
    rw [sq];exact dvd_mul_right _ _
  have ea:(a*d).derivative=(a*c).derivative+y^2*(a*b).derivative:=by
    rw [show a*d=(a*y^2)^2*1+(y^2*(a*b)+a*c) by unfold d;ring,
      map_add,map_add,sq,sq,derivative_one,mul_zero,zero_add,add_comm]
  have eb:(b*d).derivative=(b*c).derivative+(y^2)^2*(a*b).derivative:=by
    rw [show b*d=(b*y)^2*1+((y^2)^2*(a*b)+b*c) by unfold d;ring,
      map_add,map_add,sq,sq,derivative_one,mul_zero,zero_add,add_comm]
  have eq:(a*c).derivative^2+(a*b).derivative*(b*c).derivative=
      (a*d).derivative^2+(a*b).derivative*(b*d).derivative:=by
    rw [ea,eb,add_pow_char _ _ 2]
    linear_combination -CharTwo.two_eq_zero (R:=K[X])*y^4*(a*b).derivative^2
  rw [eq]
  apply dvd_add
  · have l4:l^4∣(a*d).derivative:=by
      rw [show (4:ℕ)=2*2 by decide,pow_mul];apply lift
      rw [←pow_mul];exact dvd_mul_of_dvd_right mc _
    simpa only [←pow_mul] using pow_dvd_pow_of_dvd l4 2
  · have l6:l^6∣(b*d).derivative:=by
      rw [show (6:ℕ)=3*2 by decide,pow_mul];apply lift
      rw [←pow_mul,show (3:ℕ)*2=2+4 by decide,pow_add]
      exact mul_dvd_mul mb mc
    rw [show (8:ℕ)=2+6 by decide,pow_add]
    exact mul_dvd_mul (lift (dvd_mul_of_dvd_right mb _)) l6
theorem vtag_m4 (a b c δ R M κ:K[X]) (x y:K)
    (hκ:hasseDeriv 2 M=κ*M.derivative) (flat:δ.derivative=0)
    (dom:M.eval x=0) (lead:(X-C x)∣a) (mid:(X-C x)^2∣b)
    (root:(X-C x)^4 ∣ a*(C y)^4+b*(C y)^2+c):
    (X-C x)^3 ∣ op a κ (M*(b*R^2+c*δ^2)) ∧
    (R.eval x=δ.eval x*y→(X-C x)^7 ∣ op a κ (M*(b*R^2+c*δ^2))):=by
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
    rw [hb,pow_two] at mid
    exact (mul_dvd_mul_iff_left ln).mp mid
  have rc:ℓ^3∣A*(C y)^4+B*(C y)^2+G:=by
    apply (mul_dvd_mul_iff_left ln).mp
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc ℓ B,← ha,← hb,← hc,← pow_succ']
    exact root
  rw [ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
    B6407ZeroMiddle.op_common_factor]
  refine ⟨dvd_mul_right _ _,fun on=> ?_⟩
  rw [show (7:ℕ)=3+4 by decide,pow_add]
  exact mul_dvd_mul dvd_rfl (op_local_dvd A B G δ R M κ hκ flat x y dom on
    (dvd_iff_isRoot.mp mb) rc)
theorem vop_m4 (a b c δ R M κ:K[X]) (x y:K) (hκ:hasseDeriv 2 M=κ*M.derivative)
    (flat:δ.derivative=0) (dom:M.eval x=0) (on:R.eval x=δ.eval x*y)
    (zr:δ.eval x=0) (aligned:δ∣(a*R).derivative)
    (mid:(X-C x)^2∣b) (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
    (X-C x)^5∣op a κ (M*(b*R^2+c*δ^2)):=by
  by_cases az:a.eval x=0
  · exact (pow_dvd_pow _ (by decide:(5:ℕ)≤7)).trans
      ((vtag_m4 a b c δ R M κ x y hκ flat dom (dvd_iff_isRoot.mpr az) mid root).2 on)
  let l:=X-C x
  have lod:l∣M:=dvd_iff_isRoot.mpr dom
  have d2:l^2∣δ:=square_dvd_of_root_derivative_zero δ x zr flat
  have rr:R.eval x=0:=by rw [on,zr,zero_mul]
  have rd:R.derivative.eval x=0:=by
    have e:l∣(a*R).derivative:=(dvd_iff_isRoot.mpr (show IsRoot δ x from zr)).trans aligned
    have ev:=dvd_iff_isRoot.mp e
    rw [IsRoot,derivative_mul,eval_add,eval_mul,eval_mul,rr,mul_zero,zero_add] at ev
    exact (mul_eq_zero.mp ev).resolve_left az
  have r2:l^2∣R:=by
    obtain ⟨P,ep⟩:=(dvd_iff_isRoot.mpr (show IsRoot R x from rr))
    rw [ep,derivative_mul] at rd
    simp at rd
    rw [ep,pow_two]
    exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr rd)
  have shifted:l^2∣R+δ*C y:=dvd_add r2 (dvd_mul_of_dvd_left d2 _)
  let d:=a*(C y)^4+b*(C y)^2+c
  let J:=M*(b*(R+δ*C y)^2+d*δ^2)
  have h7:l^7∣J:=by
    rw [show (7:ℕ)=1+6 by decide,pow_add,pow_one]
    apply mul_dvd_mul lod
    apply dvd_add
    · rw [show (6:ℕ)=2+2*2 by decide,pow_add,pow_mul]
      exact mul_dvd_mul mid (pow_dvd_pow_of_dvd shifted 2)
    · apply (pow_dvd_pow _ (by decide:(6:ℕ)≤8)).trans
      rw [show (8:ℕ)=4+2*2 by decide,pow_add,pow_mul]
      exact mul_dvd_mul root (pow_dvd_pow_of_dvd d2 2)
  have eq:J=M*(b*R^2+c*δ^2)+(δ*C y^2)^2*(a*M):=by
    unfold J d
    rw [add_pow_char _ _ 2]
    linear_combination CharTwo.two_eq_zero (R:=K[X])*M*b*δ^2*C y^2
  have e:op a κ J=op a κ (M*(b*R^2+c*δ^2)):=by
    have d0:(δ*C y^2).derivative=0:=by rw [derivative_mul,flat,derivative_square];ring
    rw [eq,op_add,op_mul_flat a κ _ _ (derivative_square _) (by rw [hasse2_square,d0];simp),
      op_aM _ _ _ hκ,mul_zero,add_zero]
  rw [←e]
  rw [show (7:ℕ)=4+3 by decide,pow_add] at h7
  obtain ⟨Wx,hz⟩:=h7
  rw [hz,mul_assoc,op_mul_flat a κ _ _ (derivative_fourth _) (hasse2_fourth _),
      show (5:ℕ)=4+1 by decide,pow_add,pow_one]
  apply mul_dvd_mul (dvd_refl _)
  rw [show l^3*Wx=l^2*(l*Wx) by ring,op,hasse2_mul,hasse2_square,derivative_square,derivative_mul (f:=l^2),derivative_square]
  apply dvd_iff_isRoot.mpr
  simp [IsRoot,l]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}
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
    rw [eq,derivative_mul] at h
    simp [rr,Ne.symm f.mn] at h
  rw [pow_add,eq,mul_pow,mul_assoc] at div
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
      rw [loc_split s,pow_two]
      exact mul_dvd_mul (dvd_mul_of_dvd_right od _) gd
    obtain ⟨P,e⟩:=d
    have u:=f.md
    rw [e,derivative_mul,derivative_square,zero_mul,zero_add] at u
    have pc:=congrArg (fun p:K[X]=>p.eval x) u
    simp [l,Ne.symm f.mn] at pc
  by_cases dz:(delta s).eval x=0
  · have dw:(delta s).derivative=0:=by rw [←f.dd,derivative_square]
    have on:s.R.eval x=(delta s).eval x*D.y i:=by
      have hp:=(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      rw [KerD45Syzygy.isU0,U_eval] at hp
      unfold x
      rw [eq_neg_of_add_eq_zero_right hp,CharTwo.neg_eq,delta,eval_comp,eval_pow,eval_X]
    have v:l^5∣OpSite s f.κ:=vop_m4 (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
      x (D.y i) f.mh dw xn on dz ⟨_,syzygy_derivative s 2⟩ mid root
    rw [f.oe] at v
    left
    change l∣f.E
    rw [←pow_one l]
    refine f.rootCancel51 (u:=4) x f.md ?_ xn
    rw [loc_split s,mul_pow,mul_assoc]
    exact dvd_mul_of_dvd_right v _
  right
  have si:l^8∣(f.p^2+f.q*f.r)^2:=by
    rw [add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2]
    exact m4_discr51 _ _ _ _ _ mid root
  have tf:l^4∣f.p^2+f.q*f.r:=by
    exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:(2:ℕ)≠0)).mp
      (by rw [←pow_mul];exact si)
  rw [f.ck] at tf
  have cp1:IsCoprime l (delta s):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
    (fun h=>dz (dvd_iff_isRoot.mp h))
  have cp2:IsCoprime l (loc (off s)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr gn
  rw [show delta s*loc (highPlaneSites s)^2*loc (off s)^4*f.C0=
      (delta s*loc (off s)^4)*(loc (highPlaneSites s)^2*f.C0) by ring] at tf
  have df:=((cp1.mul_right cp2.pow_right).pow_left).dvd_of_dvd_mul_left tf
  refine f.rootCancel51 (u:=2) x f.md ?_ xn
  rw [loc_split s,mul_pow,mul_assoc];exact dvd_mul_of_dvd_right df _
end Twin
def markFour51 (D:KerD45Data) (i:I):Prop:=
    (X-C (BinaryIRSProfile.domain i))^2∣D.gj 1 ∧
    (X-C (BinaryIRSProfile.domain i))^4∣D.gj 2*C (D.y i)^4+D.gj 1*C (D.y i)^2+D.gj 0

noncomputable def baseFour51 {D:KerD45Data} (s:KerD45Syzygy D):Finset I:=
    (highPlaneSites s).filter fun i=> D.k i<3∧markFour51 D i
theorem Twin.baseFour51_dvd {s:KerD45Syzygy D} (f:Twin s):
    loc (baseFour51 s)∣f.E*f.C0^2:=by
  rw [←pow_one (loc _)]
  apply loc_dvd_pow
  intro i hi
  rw [pow_one]
  obtain ⟨inc,_,mb,mc⟩:=Finset.mem_filter.mp hi
  rcases f.m4cut51 i inc mb mc with a|b
  · exact dvd_mul_of_dvd_left a _
  exact dvd_mul_of_dvd_right (((dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans b).trans
    (dvd_pow_self _ (by decide:(2:ℕ)≠0))) _
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option autoImplicit false
set_option Elab.async false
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
theorem rankNative51 (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (i:I):
    RankGrid (x i) (y D i) (if D.k i=0 then 0 else if D.k i=1 then 4 else 10) (h D):=by
   have hn:=cap i
   by_cases z:D.k i=0
   · exact Or.inl (by simp [z])
   by_cases a:D.k i=1
   · obtain ⟨m,hm,_,u,_⟩:=ct.low i a.le
     refine Or.inr ⟨0,rfl,by simp [a],?_,ct.hodd i⟩
     intro k j v;exact u k j (by omega)
   refine Or.inr ⟨2,rfl,by simp [z,a],?_,ct.hodd i⟩
   by_cases e:D.k i=2
   · exact (ct.two i e).2.2.1
   have q:=(ct.three i (by omega)).1
   intro k j v;exact q k j (by omega)
private theorem weightRaise (W j b i:ℕ)
   (a:j≤4) (e:b+j*1048575≤ W-1048574):
   b+j*(1048575+i)≤4*(1048575+i)+(W+1-5*1048575):=by
   have h:=Nat.mul_le_mul_right i a
   simp only [Nat.mul_add,show j*1048575=1048575*j from Nat.mul_comm _ _] at e ⊢
   norm_num at e ⊢
   omega
private theorem weightRaiseF (W j b i:ℕ)
   (a:j≤5) (e:b+j*1048575≤ W):
   b+j*(1048575+i)≤4*(1048575+i)+(W+1-5*1048575)+(1048575+i)-1:=by
   have h:=Nat.mul_le_mul_right i a
   simp only [Nat.mul_add,show j*1048575=1048575*j from Nat.mul_comm _ _] at e ⊢
   norm_num at e ⊢
   omega

theorem capNative51 (ct:ChartNative47 D) (ix:ℕ):
    let w:=1048575+ix
    let H:=4*w+cost D
    (h D).natDegree≤4∧(f D).natDegree≤5∧WeightedCap w H (h D) ∧
      WeightedCap w (H+w-1) (f D):=by
   dsimp only
   refine ⟨ct.hc.le,ct.fc,?_,?_⟩
   · intro j ne
     have e:=ct.hw j ne
     have a:j≤4:=(le_natDegree_of_ne_zero ne).trans ct.hc.le
     exact weightRaise D.W_F j _ ix a e
   · intro j ne
     have e:=ct.fw j ne
     have a:j≤5:=(le_natDegree_of_ne_zero ne).trans ct.fc
     exact weightRaiseF D.W_F j _ ix a e
#print axioms capNative51
#print axioms rankNative51
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
