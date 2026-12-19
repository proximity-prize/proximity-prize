import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushRank51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNativeFour51
import ProximityPrize.SubmissionBinaryLower.FourthABHigh48
set_option Elab.async false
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
   rw [shMap,resMap47,shifted_fibre,h.2]
   simp
  apply ct.fr i a
  rw [sfMap,resMap47,shifted_fibre,h.1]
  simp
 exact (B6407HighThreeProfile.order_three_fibre i k b).2.2.2
def deepFour54 (D:KerD45Data) (i:I) (d:ℕ):Prop:=
  (X-C (BinaryIRSProfile.domain i))^(d+2)∣D.gj 1 ∧
  (X-C (BinaryIRSProfile.domain i))^(d+4)∣D.gj 2*C (D.y i)^4+D.gj 1*C (D.y i)^2+D.gj 0
def lowFour54 (D:KerD45Data) (i:I):Prop:=
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 1 ∧
  (X-C (BinaryIRSProfile.domain i))^4∣D.gj 2*C (D.y i)^4+D.gj 1*C (D.y i)^2+D.gj 0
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
  rw [show (3:ℕ)=1+2 by decide,pow_add,pow_one]
  exact mul_dvd_mul lod (dvd_add (dvd_mul_of_dvd_left mid _)
   (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide:(2:ℕ)≤4)).trans root) _))
 have eq:J=M*(b*R^2+c*δ^2)+(δ*C y^2)^2*(a*M):=by
  unfold J d
  rw [add_pow_char _ _ 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*M*b*δ^2*C y^2
 have e:op a κ J=op a κ (M*(b*R^2+c*δ^2)):=by
  have d0:(δ*C y^2).derivative=0:=by rw [derivative_mul,flat,derivative_square];ring
  rw [eq,op_add,op_mul_flat a κ _ _ (derivative_square _) (by rw [hasse2_square,d0];simp),
   op_aM _ _ _ hκ,mul_zero,add_zero]
 obtain ⟨W,hz⟩:=h3
 rw [←e,hz,show l^3*W=l^2*(l*W) by ring,op,hasse2_mul,hasse2_square,
  derivative_square,derivative_mul (f:=l^2),derivative_square]
 apply dvd_iff_isRoot.mpr
 simp [IsRoot,l]
theorem m4LowOp (a b c δ R M κ:K[X]) (x y:K) (hκ:hasseDeriv 2 M=κ*M.derivative)
  (flat:δ.derivative=0) (dom:M.eval x=0)
  (mid:(X-C x)^3∣b*(R+δ*C y)^2) (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^4∣op a κ (M*(b*R^2+c*δ^2)):=by
 let l:=X-C x
 have lod:l∣M:=dvd_iff_isRoot.mpr dom
 let d:=a*(C y)^4+b*(C y)^2+c
 let J:=M*(b*(R+δ*C y)^2+d*δ^2)
 have h3:l^4∣J:=by
  rw [show (4:ℕ)=1+3 by decide,pow_add,pow_one]
  exact mul_dvd_mul lod (dvd_add mid
   (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide:(3:ℕ)≤4)).trans root) _))
 have eq:J=M*(b*R^2+c*δ^2)+(δ*C y^2)^2*(a*M):=by
  unfold J d
  rw [add_pow_char _ _ 2]
  linear_combination CharTwo.two_eq_zero (R:=K[X])*M*b*δ^2*C y^2
 have e:op a κ J=op a κ (M*(b*R^2+c*δ^2)):=by
  have d0:(δ*C y^2).derivative=0:=by rw [derivative_mul,flat,derivative_square];ring
  rw [eq,op_add,op_mul_flat a κ _ _ (derivative_square _) (by rw [hasse2_square,d0];simp),
   op_aM _ _ _ hκ,mul_zero,add_zero]
 rw [←e]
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
  have dw:(delta s).derivative=0:=by rw [←f.dd,derivative_square]
  have b:=vtag_m4 (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
   x (D.y i) f.mh dw xn lead m.1 m.2
  refine f.paid51 i 3 (dvd_mul_of_dvd_left (f.rootCancel51 (u:=4) x f.md ?_ xn) _)
  rw [loc_split s,mul_pow,mul_assoc,←f.oe]
  by_cases good:i∈planeIndices s
  ·exact dvd_mul_of_dvd_right (b.2 (in_plane_value s good)) _
  have od:l∣loc (off s):=loc_factor _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,good⟩)
  rw [pow_add]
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
   rw [u,v,w]
   change _∣op (l^d*A) f.κ (Ndom*(l^d*B*s.R^2+l^d*C*(delta s)^2))
   rw [show Ndom*(l^d*B*s.R^2+l^d*C*(delta s)^2)=l^d*(Ndom*(B*s.R^2+C*(delta s)^2)) by ring,
     B6407ZeroMiddle.op_common_factor,pow_mul]
   exact dvd_mul_right _ _
  have u:3*d-4≤(f.E*f.C0^2).rootMultiplicity x:=by
   refine f.paid51 i _ (dvd_mul_of_dvd_left (f.rootCancel51 (u:=4) x f.md ?_ (locator_root i)) _)
   rw [loc_split s,mul_pow,mul_assoc,←f.oe,show 4+(3*d-4)=d*3 by omega]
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
   rw [u,v,w]
   change op (l^d*A) f.κ (Ndom*(l^d*B*s.R^2+l^d*D₀*(delta s)^2))=_
   rw [show Ndom*(l^d*B*s.R^2+l^d*D₀*(delta s)^2)=l^d*(Ndom*(B*s.R^2+D₀*(delta s)^2)) by ring,
     B6407ZeroMiddle.op_common_factor,mul_comm 3 d,pow_mul]
  refine f.paid51 i _ (dvd_mul_of_dvd_left (f.rootCancel51 (u:=4) x f.md ?_ (locator_root i)) _)
  rw [loc_split s,mul_pow,mul_assoc,←f.oe,b,pow_add]
  by_cases good:i∈planeIndices s
  case neg=>
   have od:l∣loc (off s):=loc_factor _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,good⟩)
   exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right od _) _) (dvd_mul_right _ _)
  rw [mul_comm (l^4)]
  refine dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl ?_) _
  have dw:(delta s).derivative=0:=by rw [←f.dd,derivative_square]
  refine m4LowOp A B D₀ (delta s) s.R Ndom f.κ x y f.mh dw (locator_root i) ?_ ?_
  ·have m:l^2∣B:=by
    apply (mul_dvd_mul_iff_left (pow_ne_zero d (X_sub_C_ne_zero x))).mp
    rw [←pow_add,←v]
    exact deep.1
   have val:s.R.eval x=(delta s).eval x*y:=in_plane_value s good
   have n:l∣s.R+delta s*C y:=dvd_iff_isRoot.mpr (by
    rw [IsRoot,eval_add,eval_mul,eval_C,val,CharTwo.add_self_eq_zero])
   rw [show (3:ℕ)=1+2 by decide,pow_add,pow_one]
   exact mul_dvd_mul ((dvd_pow_self l (by decide:2≠0)).trans m) (pow_dvd_pow_of_dvd n _)
  apply (mul_dvd_mul_iff_left (pow_ne_zero d (X_sub_C_ne_zero x))).mp
  rw [←pow_add,mul_add,mul_add,←mul_assoc,←mul_assoc _ B,←u,←v,←w]
  exact deep.2
set_option maxHeartbeats 760000 in
theorem m4All (ct:ChartNative47 D) (i:I) (hi:2≤ D.k i) (cap:D.k i≤3) (d e:ℕ) (he:13≤e)
  (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
  (if 0< d then tagFee e else 0)+(if markFour51 D i then debt d (deepFour54 D i d) else 0) ≤
   tagFee e*(if i∈tags47 D then (1:ℝ) else 0)+
   55/4*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):ℝ)-
    11*(if 3≤ D.k i then 1 else 0))+
    28*(if 3≤ D.k i then 1 else 0):=by
  let x:=BinaryIRSProfile.domain i
  let l:=X-C x
  let q:=(f.E*f.C0^2).rootMultiplicity x
  have nn:=(tagFeePay he).1
  have ht:(if 0< d then tagFee e else 0)≤tagFee e*(if i∈tags47 D then (1:ℝ) else 0):=by
   split_ifs with v n
   ·norm_num
   ·exact False.elim (n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,
     dvd_iff_isRoot.mp ((dvd_pow_self _ v.ne').trans (div 2))⟩))
   all_goals norm_num<;>assumption
  rw [add_assoc (tagFee e*_)]
  refine add_le_add ht ?_
  by_cases h3:3≤ D.k i
  ·have hq:11≤ q:=f.paid51 i 11
    ((pow_dvd_pow_of_dvd (loc_factor i (AbForce48.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,h3⟩)) _).trans (AbForce48.peaks_both f))
   have ed:d≤1:=by
    rw [←peakOrd51 ct i (by omega)]
    exact (le_rootMultiplicity_iff D.g2_ne_zero).mpr (div 2)
   have hq':(11:ℝ)≤ q:=by exact_mod_cast hq
   dsimp only [q,x] at hq'
   rw [if_pos h3]
   rcases show d=0∨d=1 by omega with rfl|rfl<;>norm_num [debt]<;>split_ifs<;>linarith only [hq']
  rw [if_neg h3]
  by_cases m:markFour51 D i
  case neg=>
   rw [if_neg m]
   norm_num<;>positivity
  rw [if_pos m]
  by_cases hd:d=0
  ·have hq:1≤ q:=by
    refine f.paid51 i 1 ?_
    rw [pow_one]
    by_cases os:i∈off s
    ·exact dvd_mul_of_dvd_left ((loc_factor _ _ os).trans (Twin.Cool.Link.Root.Route51.off_dvd f)) _
    have inc:i∈baseFour51 s:=Finset.mem_filter.mpr
     ⟨Finset.mem_filter.mpr ⟨by
     by_contra nf
     exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,nf⟩),hi⟩,by omega,m⟩
    exact (loc_factor _ _ inc).trans f.baseFour51_dvd
   have hq':(1:ℝ)≤ q:=by exact_mod_cast hq
   dsimp only [q,x] at hq'
   rw [hd]
   norm_num [debt]
   linarith
  have hh:3≤ q:=f.m4Triple i hi m ((dvd_pow_self _ hd).trans (div 2))
  have ht:3*d≤ q+4:=f.m4Tall i d div
  have hq':(3:ℝ)≤ q:=by exact_mod_cast hh
  have ht':3*(d:ℝ)≤ q+4:=by exact_mod_cast ht
  dsimp only [q,x] at hq' ht'
  by_cases d1:d=1
  ·norm_num [debt,d1];linarith only [hq']
  by_cases deep:deepFour54 D i d
  ·have s0:(3:ℝ)*d≤q:=by exact_mod_cast f.deepCost54 i hi d deep div
   dsimp only [q,x] at s0
   norm_num [debt,hd,d1,deep]
   linarith only [s0]
  norm_num [debt,hd,d1,deep]
  split_ifs<;>linarith only [hq',ht']
