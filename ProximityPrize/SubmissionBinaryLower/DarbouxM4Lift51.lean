import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNativeFour51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushRank51
import ProximityPrize.SubmissionBinaryLower.FourthABHigh48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTaylor51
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
namespace Twin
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
   · exact dvd_mul_of_dvd_right (b.2 (in_plane_value s good)) _
   have od:l∣loc (off s):=loc_factor _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,good⟩)
   rw [pow_add]
   exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right od _) _) b.1
theorem m4Tall (i:I) (d:ℕ)
    (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
    3*d≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)+4:=by
   by_cases dd:3*d≤4
   · omega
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
set_option maxHeartbeats 480000 in
theorem m4All (ct:ChartNative47 D) (i:I) (hi:2≤ D.k i) (cap:D.k i≤3) (d:ℕ)
    (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
    (if 0< d then (2:ℝ) else 0)+(if markFour51 D i then debt d else 0) ≤
     2*(if i∈tags47 D then (1:ℝ) else 0)+
      16*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):ℝ)-
        11*(if 3≤ D.k i then 1 else 0))+
       28*(if 3≤ D.k i then 1 else 0):=by
   let x:=BinaryIRSProfile.domain i
   let l:=X-C x
   let q:=(f.E*f.C0^2).rootMultiplicity x
   have ht:(if 0< d then (2:ℝ) else 0)≤2*(if i∈tags47 D then (1:ℝ) else 0):=by
      split_ifs with v n
      · norm_num
      · exact False.elim (n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,
          dvd_iff_isRoot.mp ((dvd_pow_self _ v.ne').trans (div 2))⟩))
      all_goals norm_num
   rw [add_assoc (2*_)]
   refine add_le_add ht ?_
   by_cases h3:3≤ D.k i
   · have hq:11≤ q:=f.paid51 i 11
       ((pow_dvd_pow_of_dvd (loc_factor i (AbForce48.peaks D) (Finset.mem_filter.mpr
         ⟨Finset.mem_univ i,h3⟩)) _).trans (AbForce48.peaks_both f))
     have ed:d≤1:=by
       rw [←peakOrd51 ct i (by omega)]
       exact (le_rootMultiplicity_iff D.g2_ne_zero).mpr (div 2)
     have hq':(11:ℝ)≤ q:=by exact_mod_cast hq
     dsimp only [q,x] at hq'
     rw [if_pos h3]
     rcases show d=0∨d=1 by omega with rfl|rfl <;> norm_num [debt] <;> split_ifs <;> linarith only [hq']
   rw [if_neg h3]
   by_cases m:markFour51 D i
   case neg=>
     rw [if_neg m]
     norm_num <;> positivity
   rw [if_pos m]
   by_cases hd:d=0
   · by_cases os:i∈off s
     · have hq:1≤ q:=f.paid51 i 1 (by
         rw [pow_one]
         exact dvd_mul_of_dvd_left ((loc_factor _ _ os).trans (Cool.Link.Root.Route51.off_dvd f)) _)
       rw [hd]
       norm_num [debt]
       exact hq
     have hq:1≤ q:=by
       refine f.paid51 i 1 ?_
       rw [pow_one]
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
   unfold debt
   split_ifs <;> linarith only [hq',ht']
