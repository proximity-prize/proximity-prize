import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertEarth51
import ProximityPrize.SubmissionBinaryLower.BlockFourthTNodeLedger50
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTrial51
import ProximityPrize.SubmissionBinaryLower.FourthRoofLift49
import ProximityPrize.SubmissionBinaryLower.FourthABHigh48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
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
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d : Hasse RatK} (N:Native (F:=K) d)

open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51

open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y

namespace Field44

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R Projective47
local notation "ordK("x","P")" => rootMultiplicity x (μ P)

theorem miss_loc {x:L} (hx:¬token D (some x)=1)
    {A:Finset I} (a:∀i∈A,2≤ D.k i):zmap x (loc A)≠0:=by
   rw [loc,map_prod]
   apply Finset.prod_ne_zero_iff.mpr
   intro i hi
   rw [zapply,Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   apply sub_ne_zero.mpr
   intro e
   apply hx
   change x=point i at e
   rw [token,e,marks_eq,badge,if_pos (a i hi)]

theorem over_op {s:KerD45Syzygy D} (f:Twin s)
   (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x)):
   (X-C x)^(3*c)∣μ (OpSite s f.κ):=by
   let J:=Ndom*(D.gj 1*s.R^2+D.gj 0*(s.p.comp (X^2))^2)
   have b:(X-C x)^c∣μ J:=by
      unfold J
      rw [map_mul,map_add,map_mul,map_mul]
      exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (divides_h x div 1) _)
         (dvd_mul_of_dvd_left (divides_h x div 0) _)) _
   have e:μ (OpSite s f.κ)=op (μ (D.gj 2)) (μ f.κ) (μ J):=by
      change (op (D.gj 2) f.κ J).map ι=op _ _ _
      simp only [op,coe_mapRingHom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
         hasseDeriv_map,derivative_map]
   obtain ⟨A,u⟩:=divides_h x div 2
   obtain ⟨B,v⟩:=b
   rw [e,u,v,B6407ZeroMiddle.op_common_factor,mul_comm 3 c,pow_mul]
   exact dvd_mul_right _ _

theorem anchor_ne {x:L} (p:L[X]) (n:p.eval x≠0):IsCoprime (X-C x) p:=by
   exact (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun z=>n (dvd_iff_isRoot.mp z))

theorem anchor_ne' {x:L} (p:K[X]) (n:zmap x p≠0):IsCoprime (X-C x) (μ p):=by
   rw [zapply] at n
   rw [coe_mapRingHom]
   exact anchor_ne (p.map ι) n

theorem over_E {s:KerD45Syzygy D} (f:Twin s)
   (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x))
   (hx:¬token D (some x)=1):
   (X-C x)^(3*c)∣μ (f.E*f.C0^2):=by
   have n:zmap x (loc (highPlaneSites s))≠0:=miss_loc (A:=highPlaneSites s) hx
      (fun i p=>(Finset.mem_filter.mp p).2)
   have cp:IsCoprime (X-C x) (μ (loc (highPlaneSites s))):=
      anchor_ne' _ n
   have e:=over_op f x div
   rw [f.oe,map_mul,map_pow] at e
   rw [map_mul]
   exact dvd_mul_of_dvd_left ((cp.pow_left.pow_right).dvd_of_dvd_mul_left e) _
#print axioms over_E
end Field44
end
end Family47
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
set_option maxHeartbeats 1050000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d : Hasse RatK} (N:Native (F:=K) d)

open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51

open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y

namespace Field44

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R Projective47
local notation "ordK("x","P")" => rootMultiplicity x (μ P)

open AbForce48
variable {s:KerD45Syzygy D} {r U:K[X]}
def earmark (D:KerD45Data) (T r U:K[X]) :=
    12*r.natDegree+3*U.natDegree+18*T.natDegree+5*(EuclideanDomain.gcd T (D.gj 0)).natDegree+5*Tloss47 D T
structure Clip (f:Twin s) (T r U:K[X]) where
   p:K[X]
   q:K[X]
   eq:f.E*f.C0^2=p*q
   clean:IsCoprime p (loc (nativeHighSites D))
   support:∀x:L,zmap x r≠0→ zmap x T≠0→ zmap x p≠0
   deg:earmark D T r U+q.natDegree=f.E.natDegree+2*f.C0.natDegree

theorem clip_of (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
    (ct:ChartNative47 D)
    (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
    (rn:r≠0) (un:U≠0) (ur:U∣r^93248)
    (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D))) (d:r^12*U^3∣f.E*f.C0^2):
    Nonempty (Clip f T r U):=by
   obtain ⟨A,at',ae,vd⟩:=nodeSummed f fc tp jet ct nodes
   let h:=EuclideanDomain.gcd T (D.gj 0)
   have ht:h∣T:=EuclideanDomain.gcd_dvd_left _ _
   have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
   have r1:IsCoprime (r^12*U^3) T:=rt.pow_left.mul_left
     (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
   have r2:IsCoprime (r^12*U^3) (T^18*h^5*(loc A)^5):=
     (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right
        (r1.of_isCoprime_of_dvd_right at').pow_right
   obtain ⟨q,eq⟩:=r2.mul_dvd d vd
   refine ⟨⟨_,q,eq,?_,?_,?_⟩⟩
   · have t:=clear_high tp
     exact (cp.pow_left.mul_left (cp.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
       ((t.pow_left.mul_left (t.of_isCoprime_of_dvd_left ht).pow_left).mul_left
         (t.of_isCoprime_of_dvd_left at').pow_left)
   · intro x xr xt
     have nz {q:K[X]} (d:q∣T):zmap x q≠0:=fun v=>xt (vanDiv v d)
     have nu:zmap x U≠0:=by
       intro u
       have z:=vanDiv u ur
       rw [map_pow] at z
       exact pow_ne_zero _ xr z
     simp only [map_mul,map_pow]
     exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ xr) (pow_ne_zero _ nu))
        (mul_ne_zero (mul_ne_zero (pow_ne_zero _ xt) (pow_ne_zero _ (nz ht))) (pow_ne_zero _ (nz at')))
   · have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 3 un)
     have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
     have c:=mul_ne_zero b (pow_ne_zero 5 (loc_nonzero A))
     have qn:q≠0:=by
       intro z
       rw [z,mul_zero] at eq
       exact mul_ne_zero f.en (pow_ne_zero _ f.cn) eq
     have m:=congrArg natDegree eq
     rw [natDegree_mul (mul_ne_zero a c) qn,natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (loc_nonzero A)),
        natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
        natDegree_mul f.en (pow_ne_zero _ f.cn)] at m
     simp only [natDegree_pow,loc_deg,ae] at m
     unfold earmark
     unfold h at m
     omega
#print axioms clip_of
end Field44
end
end Family47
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
set_option maxHeartbeats 1050000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d : Hasse RatK} (N:Native (F:=K) d)

open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51

open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y

namespace Field44

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R Projective47
local notation "ordK("x","P")" => rootMultiplicity x (μ P)

open AbForce48
variable {s:KerD45Syzygy D} {r U:K[X]}
namespace Clip
variable {f:Twin s} (m:Clip f T r U)
section
theorem ord_pair {p q:K[X]} (pn:p*q≠0) (x:L) (an:zmap x p≠0):
    ordK(x,p*q)=ordK(x,q):=by
   have n:μ (p*q)≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr pn
   rw [map_mul] at n ⊢
   rw [zapply] at an
   rw [rootMultiplicity_mul n,rootMultiplicity_eq_zero (show (μ p).eval x≠0 from an),zero_add]

theorem ord_eq (x:L) (an:zmap x m.p≠0):
    ordK(x,f.E*f.C0^2)=ordK(x,m.q):=by
   have n:=mul_ne_zero f.en (pow_ne_zero 2 f.cn)
   rw [m.eq] at n ⊢
   exact ord_pair n x an

theorem finite (ct:ChartNative47 D) (tp:TInput47 D T)
    (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
    (x:L) (hx:¬token D (some x)=1)
    (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x)):
    3*c≤3*ordK(x,U)+3*ordK(x,T)+ordK(x,m.q):=by
   by_cases xr:zmap x r=0
   · have k:=smallR aux x div xr;omega
   by_cases xt:zmap x T=0
   · have k:=smallT ct tp x div xt;omega
   have n:μ (f.E*f.C0^2)≠0:=
       (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr
         (mul_ne_zero f.en (pow_ne_zero _ f.cn))
   have e:3*c≤ ordK(x,f.E*f.C0^2):=(le_rootMultiplicity_iff n).mpr (over_E f x div hx)
   rw [m.ord_eq x (m.support x xr xt)] at e
   omega

theorem low_marker (rn:r≠0) (i:I) (hx:¬token D (some (point i))=1)
    (cl:T.eval (BinaryIRSProfile.domain i)≠0) (mark:markFour51 D i):
    1≤ordK(point i,r)+ordK(point i,m.q):=by
   have dn:zmap (point i) T≠0:=by
      rw [zapply,point,eval_map_apply]
      exact (_root_.map_ne_zero_iff ι (ι).injective).mpr cl
   by_cases xr:zmap (point i) r=0
   · have hr:μ r≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr rn
     have p:0<ordK(point i,r):=(rootMultiplicity_pos hr).mpr xr
     omega
   rw [←m.ord_eq _ (m.support _ xr dn)]
   have d0:(delta s).derivative=0:=by rw [←f.dd,derivative_square]
   have w:X-C (BinaryIRSProfile.domain i)∣OpSite s f.κ:=Twin.m4LowOp
       (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
       _ (D.y i) f.mh d0 (locator_root i) mark.1 mark.2
   have z:zmap (point i) (OpSite s f.κ)=0:=by
     rw [zapply,point,eval_map_apply,show eval (BinaryIRSProfile.domain i) (OpSite s f.κ)=0
        from dvd_iff_isRoot.mp w,map_zero]
   rw [f.oe,map_mul,map_pow] at z
   have hn:zmap (point i) (loc (highPlaneSites s))≠0:=miss_loc (A:=highPlaneSites s) hx
      (fun j p=>(Finset.mem_filter.mp p).2)
   have pe:zmap (point i) f.E=0:=(mul_eq_zero.mp z).resolve_left (pow_ne_zero _ hn)
   have n:μ (f.E*f.C0^2)≠0:=
       (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr
         (mul_ne_zero f.en (pow_ne_zero _ f.cn))
   have p:0<ordK(point i,f.E*f.C0^2):=by
      apply (rootMultiplicity_pos n).mpr
      change zmap (point i) (f.E*f.C0^2)=0
      rw [map_mul,pe,zero_mul]
   omega

theorem on_grid (i:I) (hi:i∈nativeHighSites D):
   rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2)=ordK(point i,m.q):=by
   have n:zmap (point i) m.p≠0:=by
      apply ((zcop _ _).mp m.clean (point i)).resolve_right
      rw [zapply,point,eval_map_apply]
      have r:eval (BinaryIRSProfile.domain i) (loc (nativeHighSites D))=0:=dvd_iff_isRoot.mp
         (loc_factor i _ hi)
      rw [r,map_zero]
      exact not_not.mpr rfl
   rw [←m.ord_eq _ n,point,coe_mapRingHom,←eq_rootMultiplicity_map (ι).injective]
#print axioms finite
#print axioms on_grid
end
section
theorem ord_bound (W:Finset L) (q:K[X]):
    (∑x∈W,ordK(x,q))≤ q.natDegree:=by
   have le: W⊆W∪(μ q).roots.toFinset:=Finset.subset_union_left
   have inc:(μ q).roots.toFinset⊆W∪(μ q).roots.toFinset:=Finset.subset_union_right
   have k:=sumRoot _ (μ q) inc
   rw [coe_mapRingHom,natDegree_map] at k
   exact (Finset.sum_le_sum_of_subset le).trans k.le

theorem pool (W:Finset L) (no:∀x∈W,¬token D (some x)=1):
    (∑x∈W,ordK(x,m.q))+
    (∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
     ≤ m.q.natDegree:=by
   let B:=(nativeHighSites D).image point
   have dis:Disjoint W B:=by
     apply Finset.disjoint_left.mpr
     intro x hx b
     obtain ⟨i,u,rfl⟩:=Finset.mem_image.mp b
     apply no _ hx
     rw [token,marks_eq,badge,if_pos (Finset.mem_filter.mp u).2]
   have q:=ord_bound (W∪B) m.q
   rw [Finset.sum_union dis] at q
   have p:(∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))=
       ∑x∈B,ordK(x,m.q):=by
      unfold B
      rw [Finset.sum_image point_inj.injOn]
      exact Finset.sum_congr rfl m.on_grid
   rwa [p]

include m in
theorem finite_budget (ct:ChartNative47 D) (tp:TInput47 D T)
    (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
    (W:Finset L) (no:∀x∈W,¬token D (some x)=1)
    (c:L→ℕ)
    (d:∀x∈W,(C (X^(c x)):BiPoly L)∣chart W₀ H₀ h₀ (some x)):
    3*(∑x∈W,c x)+earmark D T r U+
    (∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
     ≤3*U.natDegree+3*T.natDegree+f.E.natDegree+2*f.C0.natDegree:=by
   have b:=Finset.sum_le_sum (s:=W) (fun x hx=>m.finite ct tp aux x (no x hx) (d x hx))
   rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at b
   have w:=m.pool W no
   have u:=ord_bound W U
   have q:=ord_bound W T
   have y:=m.deg
   clear * - b w u q y
   omega
#print axioms finite_budget
end
end Clip
end Field44
end
end Family47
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
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s : KerD45Syzygy D} {t:K[X]}

open Family47.LinearJet.Pencil.Reduced.Roof47 B6407Prefix.Sphere47

private theorem area_raised51 (W e L l R O G d P Q R0 A B C x y z C0 E Z₁:ℕ)
    (mm:5242874≤ W)
    (k:G+O+l=2097152)
    (a:A+4*e+5242874+L+Z₁≤ W) (b:B+2*e+3145724+L+Z₁≤ W) (c:C+1048574+Z₁≤ W)
    (m0:x≤ W)
    (m1:y+2*(1048575+e)+A+4*(1048575+e)+1048575≤2*W+1)
    (m2:z+4*(1048575+e)+A+4*(1048575+e)+1048575+L≤2*W+1)
    (pb:P≤ max (A+x) (C+z))
    (qb:Q≤ max (A+y) (B+z))
    (rb:R0≤ max (B+x) (C+y))
    (h:d+2*G+4*O+C0+5*e+6*1048575≤2*W+1)
    (hr:R=0 ∨ 2*(d+2*G+4*O+C0)+2*R≤2*d+max (2*P) (Q+R0))
    (he:4*G+E≤2*A+2097152+max (B+2*R) (C+2*d)):
    E+2*C0+18*e+2*L+2097166+3*Z₁≤7*(W-5242874)+8*l:=by
  have hp:A+P+8*e+L+10485750+Z₁≤3*W+2:=by
    clear * - a c m0 m2 pb
    omega
  have hq:A+Q+10*e+L+12582900+Z₁≤3*W+2:=by
    clear * - a b m1 m2 qb
    omega
  have hr0:A+R0+6*e+8388600+Z₁≤3*W+2:=by
    clear * - a b c m0 m1 rb
    omega
  have hu:2*A+max (2*P) (Q+R0)+16*e+L+20971500+2*Z₁≤6*W+4:=by
    clear * - hp hq hr0
    omega
  clear * - a b c h hr he k mm hu
  omega

private def flip_vert51 (D:KerD45Data) (i j:Fin 3) := D.gj i*Mi D j+D.gj j*Mi D i
private theorem flipdeg_vert51 (D:KerD45Data) (i j:Fin 3) :
    (flip_vert51 D i j).natDegree≤ max ((D.gj i).natDegree+(Mi D j).natDegree)
      ((D.gj j).natDegree+(Mi D i).natDegree) :=
  (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)

private theorem flip_id_vert51 (s:KerD45Syzygy D) (i j:Fin 3) (z:K[X])
    (h:z^2=(D.gj i*D.gj j).derivative) : z^2*s.R=delta s*flip_vert51 D i j:=by
  have g : (D.gj i*s.R).derivative=delta s*Mi D i:=syzygy_derivative s i
  have t : (D.gj j*s.R).derivative=delta s*Mi D j:=syzygy_derivative s j
  rw [h,derivative_mul]
  rw [derivative_mul] at g t
  unfold flip_vert51
  linear_combination D.gj j*g+D.gj i*t-D.gj i*D.gj j*s.R.derivative*CharTwo.two_eq_zero (R:=K[X])

private theorem roof_det_vert51 (f:Twin s) :
    s.R.natDegree=0 ∨ 2*((delta s).natDegree+2*(highPlaneSites s).card+4*(off s).card+f.C0.natDegree)+
      2*s.R.natDegree≤2*(delta s).natDegree+
        max (2*(flip_vert51 D 2 0).natDegree) ((flip_vert51 D 2 1).natDegree+(flip_vert51 D 1 0).natDegree):=by
  by_cases z:s.R=0
  · exact .inl (by rw [z,natDegree_zero])
  right
  have id:(f.p^2+f.q*f.r)^2*s.R^2=(delta s)^2*((flip_vert51 D 2 0)^2+flip_vert51 D 2 1*flip_vert51 D 1 0):=by
    rw [add_pow_char _ _ 2,mul_pow,add_mul,mul_add,
      show (f.p^2)^2*s.R^2=(f.p^2*s.R)^2 from (mul_pow _ _ _).symm,
      show f.q^2*f.r^2*s.R^2=(f.q^2*s.R)*(f.r^2*s.R) by ring,
      flip_id_vert51 s 2 0 _ f.p2,flip_id_vert51 s 2 1 _ f.q2,flip_id_vert51 s 1 0 _ f.r2]
    ring
  rw [f.ck] at id
  have m:=(congrArg natDegree id).le.trans
    ((natDegree_mul_le).trans (Nat.add_le_add (le_refl _)
      ((natDegree_add_le _ _).trans (max_le_max le_rfl natDegree_mul_le))))
  have t:=mul_ne_zero (delta_nonzero s) (pow_ne_zero 2 (loc_nonzero (highPlaneSites s)))
  have o:=mul_ne_zero t (pow_ne_zero 4 (loc_nonzero (off s)))
  rw [natDegree_mul (pow_ne_zero _ (mul_ne_zero o f.cn)) (pow_ne_zero _ z),
    natDegree_pow,natDegree_mul o f.cn,natDegree_mul t (pow_ne_zero _ (loc_nonzero _)),
    natDegree_mul (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _))] at m
  simp only [natDegree_pow,loc_deg] at m
  exact m
theorem roof_raised51 (f:Twin s) {ix:ℕ} (H:JetRoof48 D ix) (M:Mirror49 D ix)
   (ct:B6407Prefix.ChartNative47 D) {c:ℕ}
   (div:(C (X^c):BiPoly (AlgebraicClosure K))∣Darboux51.Push.chart (1048575+ix)
     (4*(1048575+ix)+cost D) (D.f1.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) none) :
    (f.E.natDegree:ℤ)+2*f.C0.natDegree +18*ix+2*HeightSlack47 D ix + 3*((c-5*ix:ℕ):ℤ) ≤
      7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1) := by
  have n:f.p^2+f.q*f.r≠0:=by
    rw [f.ck]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (delta_nonzero s)
      (pow_ne_zero _ (loc_nonzero _))) (pow_ne_zero _ (loc_nonzero _))) f.cn
  have h:=native_wronskian_sum_cap48 s H n f.p2 f.q2 f.r2
  rw [f.ck,natDegree_mul (mul_ne_zero (mul_ne_zero (delta_nonzero s)
    (pow_ne_zero _ (loc_nonzero _))) (pow_ne_zero _ (loc_nonzero _))) f.cn,
    natDegree_mul (mul_ne_zero (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _)))
    (pow_ne_zero _ (loc_nonzero _)),natDegree_mul (delta_nonzero s)
    (pow_ne_zero _ (loc_nonzero _)),natDegree_pow,natDegree_pow,loc_deg,loc_deg] at h

  have ls:=loc_sum s
  rw [low_card] at ls
  let J := Ndom*(D.gj 1*s.R^2+D.gj 0*(delta s)^2)
  have dj : J.natDegree ≤ 2097152+max ((D.gj 1).natDegree+2*s.R.natDegree)
      ((D.gj 0).natDegree+2*(delta s).natDegree):= by
    refine natDegree_mul_le.trans ?_
    rw [locator_degree]
    apply Nat.add_le_add_left
    apply (natDegree_add_le _ _).trans
    apply max_le_max
    · exact natDegree_mul_le.trans (by rw [natDegree_pow])
    exact natDegree_mul_le.trans (by rw [natDegree_pow])
  have od := op_degree (D.gj 2) f.κ J (D.gj 2).natDegree J.natDegree le_rfl f.kd le_rfl
  change (OpSite s f.κ).natDegree ≤ _ at od
  rw [f.oe,natDegree_mul (pow_ne_zero _ (loc_nonzero _)) f.en,natDegree_pow,loc_deg] at od
  have wh:=D.hWF_lo
  have ha:=H.1
  have hb:=H.2.1
  let L:=HeightSlack47 D ix
  have ea:(D.gj 2).natDegree+4*ix+5242874+L≤ D.W_F:=by clear * - ha; unfold L HeightSlack47;omega
  have eb:(D.gj 1).natDegree+2*ix+3145724+L≤ D.W_F:=by clear * - hb; unfold L HeightSlack47;omega
  have ec:=(roofheight48 H 0).1
  have h0:=mf_cap48 D 0
  simp only [wY,Fin.val_zero,Nat.mul_zero,Nat.zero_mul,add_zero] at ec wh h h0
  have wa:=Field44.upper_inc ct div 2
  have wb:=Field44.upper_inc ct div 1
  have wc:=Field44.upper_inc ct div 0
  norm_num [cost,wY] at wa wb wc
  have ll:L ≤ ix:=min_le_left _ _
  have v:=area_raised51 D.W_F ix L (D.n0+D.n1) s.R.natDegree
    (off s).card (highPlaneSites s).card (delta s).natDegree
    (flip_vert51 D 2 0).natDegree (flip_vert51 D 2 1).natDegree (flip_vert51 D 1 0).natDegree
    (D.gj 2).natDegree (D.gj 1).natDegree (D.gj 0).natDegree
    (Mi D 0).natDegree (Mi D 1).natDegree (Mi D 2).natDegree
    f.C0.natDegree f.E.natDegree (c-5*ix)
    (by clear * - wh; omega) (by clear * - ls; omega) (by clear * - ea wa ll;omega) (by clear * - eb wb ll wh;omega) (by clear * - ec wc wh;omega) h0 M.1 M.2
    (flipdeg_vert51 D 2 0) (flipdeg_vert51 D 2 1) (flipdeg_vert51 D 1 0) (by clear * - h; omega) (roof_det_vert51 f) (by clear * - od dj; omega)
  clear * - v
  unfold cost wY
  unfold L at v
  omega

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

#print axioms ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.AbForce48.roof_raised51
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
set_option maxHeartbeats 1450000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51 hiding derivative_square
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d : Hasse RatK} (N:Native (F:=K) d)

open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51

open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y

namespace Field44

variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}

namespace Survey
section
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
def lowSet (D:KerD45Data):Finset L:=(Finset.univ.filter (fun j=>D.k j=1)).image point

include NL in
theorem finite_one (z:ℝ) (ze:z=13/2 ∨ z=7)
   {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
   (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
   (x:L) (hx:¬token D (some x)=1):
   t.excess44 z (some x)≤(if x∈lowSet D then lowCharge z else 0)+
     ((48*ordK(x,U)+61*ordK(x,T)+16*ordK(x,r)+16*ordK(x,m.q):ℕ):ℝ):=by
   by_cases hx':∃j:I,point j=x ∧ D.k j=1 ∧ T.eval (BinaryIRSProfile.domain j)≠0
   · obtain ⟨j,rfl,hj,cl⟩:=hx'
     have hj':point j∈lowSet D:=Finset.mem_image.mpr
       ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
     rw [if_pos hj']
     obtain ⟨d,div,fee⟩:=t.lowSingle44 NL z ze j hj cl
     have b:=m.finite t.ct tp aux (point j) hx div
     refine fee.trans ?_
     split_ifs with md
     · obtain ⟨rfl,mt⟩:=md
       have p:=m.low_marker rn j hx cl mt
       rw [Nat.cast_zero,mul_zero,add_zero]
       apply add_le_add le_rfl
       exact_mod_cast (show 16≤48*ordK(point j,U)+61*ordK(point j,T)+
         16*ordK(point j,r)+16*ordK(point j,m.q) by omega)
     rw [add_zero]
     apply add_le_add le_rfl
     exact_mod_cast (show 48*d≤48*ordK(point j,U)+61*ordK(point j,T)+
       16*ordK(point j,r)+16*ordK(point j,m.q) by omega)
   have zero:∀y,some x=some y→marksLow D T y=0:=by
     intro y eq
     obtain rfl:=Option.some.inj eq
     by_cases ongrid:∃j:I,point j=x
     case neg=>exact off_marksLow D T ongrid
     obtain ⟨j,rfl⟩:=ongrid
     rw [marksLow_eq,badgeLow,if_neg]
     rintro (k|ll)
     · apply hx
       rw [token,marks_eq,badge,if_pos k]
     exact hx' ⟨j,rfl,ll⟩
   obtain ⟨d,div,pay⟩:=t.unsite NL z ze (some x) hx zero
   have b:=m.finite t.ct tp aux x hx div
   have dc:0≤(if x∈lowSet D then lowCharge z else 0):=by
     unfold lowCharge;split_ifs<;>norm_num
   refine pay.trans (le_trans ?_ (le_add_of_nonneg_left dc))
   change 29*(d:ℝ)+13*ordK(x,T)≤_
   exact_mod_cast (show 29*d+13*ordK(x,T)≤48*ordK(x,U)+61*ordK(x,T)+
      16*ordK(x,r)+16*ordK(x,m.q) by omega)

include NL in
theorem finite_out (z:ℝ) (ze:z=13/2 ∨ z=7)
   {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
   (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
    let S:=t.W.filter (fun x=>¬token D (some x)=1)
    ∃C₁:ℕ,(∑x∈S,t.excess44 z (some x))≤lowCharge z*D.n1+
      48*U.natDegree+61*T.natDegree+16*r.natDegree+16*(C₁:ℝ) ∧
     earmark D T r U+C₁+
     (∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
     ≤f.E.natDegree+2*f.C0.natDegree:=by
   intro S₁
   have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
   refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
   · have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.finite_one NL z ze m tp rn aux x (no x hx))
     have b:(∑x∈S₁,if x∈lowSet D then lowCharge z else 0)≤lowCharge z*D.n1:=by
       rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
       apply mul_le_mul_of_nonneg_left _ (by unfold lowCharge;split<;>norm_num)
       have c:S₁.filter (fun x=>x∈lowSet D)⊆lowSet D:=fun _ h=>(Finset.mem_filter.mp h).2
       apply Nat.cast_le.mpr
       refine (Finset.card_le_card c).trans ?_
       unfold lowSet n1
       exact Finset.card_image_le
     rw [Finset.sum_add_distrib,←Nat.cast_sum] at a
     refine a.trans ?_
     rw [add_assoc,add_assoc,add_assoc]
     refine add_le_add b ?_
     simp only [Finset.sum_add_distrib,←Finset.mul_sum]
     exact_mod_cast (show 48*(∑x∈S₁,ordK(x,U))+61*(∑x∈S₁,ordK(x,T))+
       16*(∑x∈S₁,ordK(x,r))+16*(∑x∈S₁,ordK(x,m.q))≤48*U.natDegree+
       (61*T.natDegree+(16*r.natDegree+16*(∑x∈S₁,ordK(x,m.q)))) by
       have:=Clip.ord_bound S₁ U
       have:=Clip.ord_bound S₁ T
       have:=Clip.ord_bound S₁ r
       omega)
   rw [add_assoc]
   exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le

theorem unmarked_split (z:ℝ) :
   (∑x∈(places t.W).filter (fun x=>¬token D x=1), t.excess44 z x)=
   t.excess44 z none + ∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.excess44 z (some x):=by
   rw [Finset.sum_filter,places,Finset.sum_insert (by simp),Finset.sum_image
      (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn,
      Finset.sum_filter,if_pos (show ¬token D none=1 by rw [token];omega)]
#print axioms finite_out
#print axioms unmarked_split
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
theorem merge_prices (u b t i a h j f n e c g v q l:ℕ)
   (x y z:ℝ)
   (fee:x≤lowCharge z*n+48*u+61*t+16*b+16*(q:ℝ))
   (fin:12*b+3*u+18*t+5*g+5*j+q+l≤e+2*c)
   (sky:y≤29*(v:ℝ))
   (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ) ≤ 7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
   y+x+16*(l:ℝ)≤48*((u:ℝ)+t)+145*i+13*t+16*b+
    16*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+3*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+lowCharge z*n:=by
   have r:29*(v:ℤ)+16*q+16*l≤145*i+
       16*(7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+3*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
   have r':29*(v:ℝ)+16*q+16*l≤145*i+
       16*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+3*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
       exact_mod_cast r
   linarith only [fee,sky,r']
include NL in
theorem unmarked44 (z:ℝ) (ze:z=13/2 ∨ z=7)
    (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
    (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
    (rn:r≠0) (un:U≠0) (ur:U∣r^93248) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
    (d:r^12*U^3∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
    (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
    (∑x∈(places t.W).filter (fun x=>¬token D x=1), t.excess44 z x)+
      16*((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
     ≤48*((U.natDegree:ℝ)+T.natDegree)+145*ix+13*T.natDegree+16*r.natDegree+
      16*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
        (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
         5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+lowCharge z*D.n1:=by
   obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
   obtain ⟨q,fee,fin⟩:=t.finite_out NL z ze m tp rn aux
   obtain ⟨v,dv,sky⟩:=t.unsite NL z ze none (by rw [token];omega) (by simp)
   rw [show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
   have u:=roof_raised51 f H M t.ct dv
   rw [t.unmarked_split]
   exact merge_prices U.natDegree r.natDegree T.natDegree ix (cost D) (HeightSlack47 D ix)
      (Tloss47 D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
      v q _ _ _ z fee fin sky u
#print axioms unmarked44
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
theorem mark_sum_grid (z:ℝ):
   (∑x∈(places t.W).filter (fun x=>token D x=1), t.excess44 z x)=
   ∑i∈nativeHighSites D, t.excess44 z (some (point i)):=by
   rw [Finset.sum_filter,Field44.on_grid t.inc _ (by simp [token])
     (fun x n=>by simp [token,off_marks D n]),←Finset.sum_filter]
   have e:Finset.univ.filter (fun i:I=>token D (some (point i))=1)=nativeHighSites D:=by
     ext i
     simp only [token,marks_eq,badge,nativeHighSites,Finset.mem_filter]
     split_ifs <;> simp [*]
   rw [e]

theorem hit_mass {α:Type} [DecidableEq α] (A B:Finset α):
    (∑x∈A,if x∈B then (1:ℝ) else 0)≤(B.card:ℝ):=by
   rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
   exact_mod_cast Finset.card_le_card (show A.filter (fun x=>x∈B)⊆B from
      fun _ h=>(Finset.mem_filter.mp h).2)

theorem high_gen {α:Type} [Fintype α] (k:α→ℕ):
    (∑i∈Finset.univ.filter (fun i=>2≤ k i),if 3≤ k i then (1:ℝ) else 0)=
    ((Finset.univ.filter (fun i=>3≤ k i)).card:ℝ):=by
   have e:(Finset.univ.filter (fun i=>2≤ k i)).filter (fun i=>3≤ k i)=
        Finset.univ.filter (fun i=>3≤ k i):=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      omega
   rw [←Finset.sum_filter,e,Finset.sum_const,nsmul_eq_mul,mul_one]
theorem high_mass (D:KerD45Data):
    (∑i∈nativeHighSites D,if 3≤ D.k i then (1:ℝ) else 0)=(D.n3:ℝ):=by
   unfold n3 nativeHighSites
   exact high_gen D.k

theorem markedSum51 (z:ℝ) (f:Twin s)
   (single:∀j:I,2≤ D.k j→ t.excess44 z (some (point j)) ≤
      2*(if j∈tags47 D then (1:ℝ) else 0)+
      16*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
        11*(if 3≤ D.k j then 1 else 0))+
      28*(if 3≤ D.k j then 1 else 0)):
   (∑x∈(places t.W).filter (fun x=>token D x=1), t.excess44 z x)≤
   2*((tags47 D).card:ℝ)+16*(((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
     -11*D.n3)+28*D.n3:=by
   rw [t.mark_sum_grid z]
   have b:=Finset.sum_le_sum (s:=nativeHighSites D) fun i hi=>single i (Finset.mem_filter.mp hi).2
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,high_mass,←Nat.cast_sum] at b
   have p:=hit_mass (nativeHighSites D) (tags47 D)
   exact b.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p (by norm_num)) le_rfl) le_rfl)
#print axioms markedSum51
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
include NL in
theorem priced44 (z:ℝ) (ze:z=13/2 ∨ z=7)
    (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
    (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
    (rn:r≠0) (un:U≠0) (ur:U∣r^93248) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
    (d:r^12*U^3∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
    (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
   (single:∀j:I,2≤ D.k j→ t.excess44 z (some (point j)) ≤
      2*(if j∈tags47 D then (1:ℝ) else 0)+
      16*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
        11*(if 3≤ D.k j then 1 else 0))+
      28*(if 3≤ D.k j then 1 else 0)):
    (∑x∈places t.W,t.excess44 z x)
     ≤48*((U.natDegree:ℝ)+T.natDegree)+145*ix+13*T.natDegree+16*r.natDegree+
      16*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
        (12*(r.natDegree:ℝ)+3*U.natDegree+18*T.natDegree+18*ix+2*HeightSlack47 D ix+
         5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*Tloss47 D T)+
      2*(tags47 D).card+28*D.n3+lowCharge z*D.n1:=by
   have a:=t.unmarked44 NL z ze f fc tp jet nodes rn un ur rt cp d H M aux
   have b:=t.markedSum51 z f single
   have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
       (fun x=>token D x=1) (t.excess44 z)
   linarith only [a,b,c]
#print axioms priced44
end
section
variable {ix b:ℕ} {a A:BiPoly L} 
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]} (t:Survey D T ix r.natDegree dL a A)
include NL t in
theorem solve44
    (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
    (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
    (rn:r≠0) (un:U≠0) (ur:U∣r^93248) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
    (d:r^12*U^3∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix)
    (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
    (fund:Funds44 (cost D) r.natDegree T.natDegree ix)
    (price:2400*cost D+26200*D.n0+8160*D.n1+51042*r.natDegree+51042*T.natDegree+
          30281*ix+36200*Tloss47 D T<809691425)
    (quota520:98000*cost D+155720*D.n0+131003*D.n1+2000*(tags47 D).card+43435*Tloss47 D T <
         29668410000+148000*D.n3+78500*r.natDegree+129500*T.natDegree+120250*ix)
    (quota521:101390*cost D+165208*D.n0+130938*D.n1+2000*(tags47 D).card+82540*Tloss47 D T <
         30708800000+148000*D.n3+50000*r.natDegree+101000*T.natDegree+113795*ix)
   :False:=by
   apply t.impossible44 (U:=U) fund price quota520 quota521
   intro z hz
   exact t.priced44 NL z hz f fc tp jet nodes rn un ur rt cp d H M aux (t.single44 NL tp.clear z hz f)
#print axioms solve44
end
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
