import ProximityPrize.SubmissionBinaryLower.BlockDarbouxScaledData51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxScaledClear51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPoint51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxRank51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSceneLoad51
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

variable {D : KerD45Data}

attribute [local irreducible] Ndom
namespace Twin.Cool.Link.Root.Shift51
noncomputable section

open ProximityPrize.SubmissionBinaryLower.Darboux51 (Wform Draft Raw proportional)
open Family47 (Mi)
open Family47.Span47 Family47.Span47.Square
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
variable {S : KerD45Syzygy D} {f : Twin S} {k : Cool f} {v : Link k}

section

end
section

end
section
end
end
end Twin.Cool.Link.Root.Shift51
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

variable {D : KerD45Data}

attribute [local irreducible] Ndom
namespace Twin.Cool.Link.Root
noncomputable section

open ProximityPrize.SubmissionBinaryLower.Darboux51
open Jet51
variable {S : KerD45Syzygy D} {B g : BiPoly K}

def height51 (D:KerD45Data) := cost D < 1048575 ∧
  B6407Prefix.WeightedCap 1048575 (4*1048575+cost D) D.f1 ∧
  B6407Prefix.WeightedCap 1048575 (5*1048575+cost D) D.f0

def residual51 (S : KerD45Syzygy D) (B g : BiPoly K) (J : K[X]) :=
  GoodFactor (algebraMap K (AlgebraicClosure K)) B g (D.gj 2) (D.gj 1)
    (D.gj 0) (delta S) S.R J

structure Route51 (S : KerD45Syzygy D) (B g : BiPoly K) where
  jet : Jet51 D.f1 D.f0 B g
  height : height51 D
  T : Finset I
  sub : T⊆highPlaneSites S
  ord : ∀j∈T, GoodPoint D.f1 D.f0 B g (BinaryIRSProfile.domain j) (D.y j)
  J : K[X]
  U : K[X]
  nz : J*U≠0
  rel : IsCoprime (loc T) J
  fact : ph S=loc (highPlaneSites S)^3*(J*U)
  res : residual51 S B g J

def Route51.extra (v : Route51 S B g) :=
  loc (low D)*loc (off S)*loc (highPlaneSites S \ v.T)*v.U

theorem Route51.eqH (v : Route51 S B g) :
    loc (highPlaneSites S)=loc v.T*loc (highPlaneSites S \ v.T) := by
  unfold loc
  simpa only [Finset.inter_eq_right.mpr v.sub] using (Finset.prod_inter_mul_prod_sdiff (highPlaneSites S) v.T (fun i=>X-C (BinaryIRSProfile.domain i))).symm
end
end Twin.Cool.Link.Root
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

variable {D : KerD45Data}

attribute [local irreducible] Ndom
namespace Twin.Cool.Link.Root
noncomputable section

open ProximityPrize.SubmissionBinaryLower.Darboux51
open Jet51
variable {S : KerD45Syzygy D} {B g : BiPoly K}

namespace Route51
variable (v : Route51 S B g)

def badU := v.T.filter (fun i=>v.U.eval (BinaryIRSProfile.domain i)=0)
def goodT := v.T \ (tags47 D ∪ v.badU)
def M := loc v.goodT
def fee := loc (highPlaneSites S \ v.T)*v.U

theorem feeDeg : v.fee.natDegree=(highPlaneSites S \ v.T).card+v.U.natDegree := by
  rw [fee,natDegree_mul (loc_nonzero _) (right_ne_zero_of_mul v.nz),loc_deg]

theorem many : 2097152≤ v.M.natDegree+(loc (low D)).natDegree+
    (loc (off S)).natDegree+(tags47 D).card+v.fee.natDegree := by
  have bu : loc v.badU∣v.U := by
    rw [←pow_one (loc _)]
    apply loc_dvd_pow
    intro i hi
    rw [pow_one,dvd_iff_isRoot,IsRoot]
    exact (Finset.mem_filter.mp hi).2
  have n:=natDegree_le_of_dvd bu (right_ne_zero_of_mul v.nz)
  rw [loc_deg] at n
  have a : v.T.card ≤ (v.T \ (tags47 D ∪ v.badU)).card+(tags47 D ∪ v.badU).card:=Finset.card_le_card_sdiff_add_card
  have := Finset.card_union_le (tags47 D) v.badU
  have := loc_sum S
  rw [M,goodT,loc_deg,loc_deg,loc_deg,feeDeg,Finset.card_sdiff_of_subset v.sub]
  omega

theorem clean_loc (g:K[X]) (A:Finset I) (hn:∀i∈A,g.eval (BinaryIRSProfile.domain i)≠0) :
    IsCoprime g (loc A) := by
  apply IsCoprime.prod_right
  intro i hi
  let x:=BinaryIRSProfile.domain i
  have n:g.eval x≠0:=hn i hi
  refine ⟨C (g.eval x)⁻¹,-C (g.eval x)⁻¹ * (g /ₘ (X-C x)),?_⟩
  have e:=modByMonic_add_div g (X-C x)
  rw [modByMonic_X_sub_C_eq_C_eval] at e
  change C (g.eval x)⁻¹*g+ -C (g.eval x)⁻¹*(g /ₘ (X-C x))*(X-C x)=1
  calc
    _=C (g.eval x)⁻¹*C (g.eval x):=by linear_combination -C (g.eval x)⁻¹*e
    _=1:=by rw [←map_mul,inv_mul_cancel₀ n,map_one]
theorem off_dvd (f : Twin S) : loc (off S)∣f.E := by
  let i := algebraMap K (AlgebraicClosure K)
  apply at4_dvd47 i (loc_nonzero _)
  intro x _
  by_cases u : 0< v4 i x (loc (off S))
  case neg => have := vnn i x f.E;omega
  have o := voff i x S u
  by_contra! h
  have e := f.ve_bound i x
  have a : v4 i x (D.gj 2)=0 := by have := vnn i x (D.gj 2);omega
  have l := congrArg (v4 i x) f.Hsq
  have nn := mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero
  have al := mul_ne_zero nn f.en
  have n : f.H^2 + Ndom*f.J^2 ≠0 := f.Hsq ▸ al
  have b : At4 i x f.H 1 := by
    exact (((Fourth47.a4 i x (loc (off S))).pow 2).mul (a40 i x _)).weaken (by omega)
  have c : At4 i x (Ndom*f.J^2) 1 :=
    ((Fourth47.a4 i x Ndom).mul (a40 i x _)).weaken (by omega)
  have r := (((b.pow 2).weaken (by norm_num : (1:ℤ) ≤ (2:ℕ)*(1:ℤ))).add c) n
  rw [vmul i x nn f.en,vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst] at l
  omega

theorem md : IsCoprime v.M (delta S) := by
  apply IsCoprime.symm
  apply clean_loc
  intro i hi dz
  obtain ⟨it,ht⟩:=Finset.mem_sdiff.mp hi
  obtain ⟨ii,q⟩:=Finset.mem_filter.mp (v.sub it)
  have e := (Finset.mem_filter.mp ii).2
  rw [KerD45Syzygy.isU0,U_eval] at e
  have e0 : S.R.eval (BinaryIRSProfile.domain i)=0 := by
    unfold delta at dz
    rw [eval_comp,eval_pow,eval_X] at dz
    rwa [dz,zero_mul,zero_add] at e
  have dd : X-C (BinaryIRSProfile.domain i) ∣ Shift51.base S :=
    EuclideanDomain.dvd_gcd (dvd_iff_isRoot.mpr dz) (dvd_iff_isRoot.mpr e0)
  have z := dvd_iff_isRoot.mp (dd.trans (Shift51.baseCoeff S 2))
  exact ht (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,z⟩)))

theorem mt : v.M∣loc v.T := by
  rw [M,←pow_one (loc _)]
  apply loc_dvd_pow
  intro i hi
  rw [pow_one]
  exact loc_factor i _ (Finset.mem_sdiff.mp hi).1

theorem mn : v.M∣Ndom := by
  rw [loc_split S,v.eqH]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left v.mt _) _

theorem clean (f : Twin S) : IsCoprime v.M v.extra := by
  apply IsCoprime.symm
  apply clean_loc
  intro i hi h
  obtain ⟨it,ht⟩:=Finset.mem_sdiff.mp hi
  have u : v.U.eval (BinaryIRSProfile.domain i)≠0 := by
    intro t; exact ht (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨it,t⟩)))
  have dt := (dvd_iff_isRoot.mp (loc_factor i _ it))
  rw [extra,eval_mul] at h
  have d := (mul_eq_zero.mp h).resolve_right u
  have y : Ndom = loc (low D)*loc (off S)*loc (highPlaneSites S \ v.T)*loc v.T := by
    rw [loc_split S,v.eqH];ring
  have z:=congrArg (fun p:K[X]=>p.derivative.eval (BinaryIRSProfile.domain i)) y
  change (loc v.T).eval (BinaryIRSProfile.domain i)=0 at dt
  rw [f.md,eval_C,derivative_mul,eval_add,eval_mul,dt,mul_zero,eval_mul,d,zero_mul,add_zero] at z
  exact f.mn z
end Route51
end
end Twin.Cool.Link.Root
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

variable {D : KerD45Data}

attribute [local irreducible] Ndom
namespace Twin.Cool.Link.Root
noncomputable section
end
end Twin.Cool.Link.Root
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

variable {D : KerD45Data}

attribute [local irreducible] Ndom
namespace Twin.Cool.Link.Root
noncomputable section

open ProximityPrize.SubmissionBinaryLower.Darboux51 (Wform Draft Raw proportional)
open Family47 (Mi)
open Family47.Span47 Family47.Span47.Square
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
variable {S : KerD45Syzygy D} {B g:BiPoly K}

namespace Route51
variable (v:Route51 S B g)
def excess := (highPlaneSites S \ v.T) \ tags47 D

end Route51

end
end Twin.Cool.Link.Root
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

variable {D : KerD45Data}

attribute [local irreducible] Ndom
namespace Twin.Cool.Link.Root
noncomputable section

open ProximityPrize.SubmissionBinaryLower.Darboux51 (Wform Draft Raw proportional)
open Family47 (Mi)
open Family47.Span47 Family47.Span47.Square
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
variable {S : KerD45Syzygy D} {B g:BiPoly K}

open FifthJet Sections51

theorem nativePlane51 (D:KerD45Data) : Plane51 D.f1 D.f0 := by
  refine ⟨?_,?_,nativeDifferential51 D⟩
  · rw [nativeQuartic51,quartic_derivative]
  · apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
    rw [coeff_dXBi,coeff_zero]
    by_cases hj : 5< j
    · rw [coeff_eq_zero_of_natDegree_lt (D.f0_natDegree_le.trans_lt hj),derivative_zero]
    interval_cases j
    · have eq := D.f0_coeff_even 0; norm_num at eq; rw [eq,derivative_comp_square]
    · have eq := D.f0_coeff_odd 0; norm_num at eq; rw [eq,derivative_comp_square]
    · have eq := D.f0_coeff_even 1; norm_num at eq; rw [eq,derivative_comp_square]
    · have eq := D.f0_coeff_odd 1; norm_num at eq; rw [eq,derivative_comp_square]
    · have eq := D.f0_coeff_even 2; norm_num at eq; rw [eq,derivative_comp_square]
    · have eq := D.f0_coeff_odd 2; norm_num at eq; rw [eq,derivative_comp_square]

local notation "φ" => algebraMap K[X] RatK
local notation "V("y")" => eval₂RingHom φ y

end
end Twin.Cool.Link.Root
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

variable {D : KerD45Data}
open B6407Prefix B6407Prefix.Jet49 B6407Prefix.N47
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
namespace Twin.Cool.Link.Root
local notation "L" => AlgebraicClosure K
noncomputable section

theorem plainSyzygy51 (S : KerD45Syzygy D) :
    C (delta S)*D.f0+C S.R.derivative*D.f1=(C (delta S)*X+C S.R)*D.f0.derivative:=by
  have x : dXBi (line (delta S) S.R)=C S.R.derivative := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    rw [coeff_dXBi,line,coeff_add,coeff_C_mul_X,coeff_C,coeff_C]
    split <;> split <;> simp only [map_add,derivative_zero,zero_add,add_zero,delta,derivative_comp_square]
  have e:=nativeSyzygy51 S
  rw [x,line_derivative,line] at e
  rw [nativeDifferential51]
  linear_combination e

theorem shiftedDiffFour51 (p:BiPoly L) (x y:L) : shiftBi x y p.derivative=(shiftBi x y p).derivative:=by
  simp only [shiftBi,derivative_comp,derivative_add,derivative_C,derivative_X,zero_add,one_mul,
    derivative_map]

theorem nativeTiltFour51 (S : KerD45Syzygy D) (i:I)
    (u:S.isU0 i) (g:Curve L) (gf:g.f=sf D i) (gh:g.h=sh D i)
    (a:g.Core 4) (ha:g.a.eval 0 ≠0) :
    ∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5 := by
   let ζ:K[X] → L[X]:=fun p=>((mapRingHom N47.ι) p).comp (C (x i)+X)
   have value (q:K[X]) : (ζ q).eval 0=(q.map N47.ι).eval (x i):=by simp [ζ,eval_comp]
   let U:=ζ (delta S)*C (N47.y D i)+ζ S.R
   have un:U.eval 0=0:=by
     rw [show U=ζ (delta S)*C (N47.y D i)+ζ S.R from rfl,eval_add,eval_mul,eval_C,value,value]
     rw [veval,veval,N47.y,←map_mul,←map_add,delta,eval_comp,eval_pow,eval_X]
     exact (congrArg N47.ι u).trans (map_zero N47.ι)
   refine Curve.onFour51 a ha (δ:=ζ (delta S)) (V:=ζ S.R.derivative) un ?_ ?_
   · rw [value,value]
     intro dd
     apply dR N47.ι (x i) S ((vroot N47.ι (x i) (delta_nonzero S)).mpr dd)
     unfold U at un
     rwa [eval_add,eval_mul,value,value,dd,zero_mul,zero_add] at un
   · have lineeq:=congrArg (fun P:BiPoly K =>shiftBi (x i) (N47.y D i)
          (P.map (mapRingHom N47.ι))) (plainSyzygy51 S)
     simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
       shiftBi_add,shiftBi_mul,shiftBi_X,shiftBi_C,←derivative_map,shiftedDiffFour51] at lineeq
     rw [←g.dxEqFour51,gf,gh]
     unfold U ζ sf sh N47.f N47.h
     simp only [map_add,map_mul]
     linear_combination lineeq
#print axioms nativeTiltFour51
end
end Twin.Cool.Link.Root
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
