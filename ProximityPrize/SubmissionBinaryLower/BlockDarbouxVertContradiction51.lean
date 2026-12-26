import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertEarth51

set_option Elab.async false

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
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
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
  rw[loc,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw[zapply,Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
  apply sub_ne_zero.mpr
  intro e
  apply hx
  change x=point i at e
  rw[token,e,marks_eq,badge,if_pos (a i hi)]
theorem over_op {s:KerD45Syzygy D} (f:Twin s)
  (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x)):
  (X-C x)^(3*c)∣μ (OpSite s f.κ):=by
  let J:=Ndom*(D.gj 1*s.R^2+D.gj 0*(s.p.comp (X^2))^2)
  have b:(X-C x)^c∣μ J:=by
   unfold J
   rw[map_mul,map_add,map_mul,map_mul]
   exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (divides_h x div 1) _)
     (dvd_mul_of_dvd_left (divides_h x div 0) _)) _
  have e:μ (OpSite s f.κ)=op (μ (D.gj 2)) (μ f.κ) (μ J):=by
   change (op (D.gj 2) f.κ J).map ι=op _ _ _
   simp only[op,coe_mapRingHom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
     hasseDeriv_map,derivative_map]
  obtain ⟨A,u⟩:=divides_h x div 2
  obtain ⟨B,v⟩:=b
  rw[e,u,v,B6407ZeroMiddle.op_common_factor,mul_comm 3 c,pow_mul]
  exact dvd_mul_right _ _
theorem anchor_ne {x:L} (p:L[X]) (n:p.eval x≠0):IsCoprime (X-C x) p:=by
  exact (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun z=>n (dvd_iff_isRoot.mp z))
theorem anchor_ne' {x:L} (p:K[X]) (n:zmap x p≠0):IsCoprime (X-C x) (μ p):=by
  rw[zapply] at n
  rw[coe_mapRingHom]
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
  rw[f.oe,map_mul,map_pow] at e
  rw[map_mul]
  exact dvd_mul_of_dvd_left ((cp.pow_left.pow_right).dvd_of_dvd_mul_left e) _
end Field44
end
end Family47
end
section
set_option maxHeartbeats 1050000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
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
section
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
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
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
  ·have t:=clear_high tp
   exact (cp.pow_left.mul_left (cp.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
    ((t.pow_left.mul_left (t.of_isCoprime_of_dvd_left ht).pow_left).mul_left
     (t.of_isCoprime_of_dvd_left at').pow_left)
  ·intro x xr xt
   have nz {q:K[X]} (d:q∣T):zmap x q≠0:=fun v=>xt (vanDiv v d)
   have nu:zmap x U≠0:=by
    intro u
    have z:=vanDiv u ur
    rw[map_pow] at z
    exact pow_ne_zero _ xr z
   simp only[map_mul,map_pow]
   exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ xr) (pow_ne_zero _ nu))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ xt) (pow_ne_zero _ (nz ht))) (pow_ne_zero _ (nz at')))
  ·have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 3 un)
   have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
   have c:=mul_ne_zero b (pow_ne_zero 5 (loc_nonzero A))
   have qn:q≠0:=by
    intro z
    rw[z,mul_zero] at eq
    exact mul_ne_zero f.en (pow_ne_zero _ f.cn) eq
   have m:=congrArg natDegree eq
   rw[natDegree_mul (mul_ne_zero a c) qn,natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (loc_nonzero A)),
    natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
    natDegree_mul f.en (pow_ne_zero _ f.cn)] at m
   simp only[natDegree_pow,loc_deg,ae] at m
   unfold earmark
   unfold h at m
   omega
end
namespace Clip
variable {f:Twin s} (m:Clip f T r U)
section
theorem ord_pair {p q:K[X]} (pn:p*q≠0) (x:L) (an:zmap x p≠0):
  ordK(x,p*q)=ordK(x,q):=by
  have n:μ (p*q)≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr pn
  rw[map_mul] at n ⊢
  rw[zapply] at an
  rw[rootMultiplicity_mul n,rootMultiplicity_eq_zero (show (μ p).eval x≠0 from an),zero_add]
theorem ord_eq (x:L) (an:zmap x m.p≠0):
  ordK(x,f.E*f.C0^2)=ordK(x,m.q):=by
  have n:=mul_ne_zero f.en (pow_ne_zero 2 f.cn)
  rw[m.eq] at n ⊢
  exact ord_pair n x an
theorem finite (ct:ChartNative47 D) (tp:TInput47 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x)):
  3*c≤3*ordK(x,U)+3*ordK(x,T)+ordK(x,m.q):=by
  by_cases xr:zmap x r=0
  ·have k:=smallR aux x div xr;omega
  by_cases xt:zmap x T=0
  ·have k:=smallT ct tp x div xt;omega
  have n:μ (f.E*f.C0^2)≠0:=
    (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr
     (mul_ne_zero f.en (pow_ne_zero _ f.cn))
  have e:3*c≤ ordK(x,f.E*f.C0^2):=(le_rootMultiplicity_iff n).mpr (over_E f x div hx)
  rw[m.ord_eq x (m.support x xr xt)] at e
  omega
theorem on_grid (i:I) (hi:i∈nativeHighSites D):
  rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2)=ordK(point i,m.q):=by
  have n:zmap (point i) m.p≠0:=by
   apply ((zcop _ _).mp m.clean (point i)).resolve_right
   rw[zapply,point,eval_map_apply]
   have r:eval (BinaryIRSProfile.domain i) (loc (nativeHighSites D))=0:=dvd_iff_isRoot.mp
     (loc_factor i _ hi)
   rw[r,map_zero]
   exact not_not.mpr rfl
  rw[←m.ord_eq _ n,point,coe_mapRingHom,←eq_rootMultiplicity_map (ι).injective]
end
section
theorem ord_bound (W:Finset L) (q:K[X]):
  (∑x∈W,ordK(x,q))≤ q.natDegree:=by
  have le: W⊆W∪(μ q).roots.toFinset:=Finset.subset_union_left
  have inc:(μ q).roots.toFinset⊆W∪(μ q).roots.toFinset:=Finset.subset_union_right
  have k:=sumRoot _ (μ q) inc
  rw[coe_mapRingHom,natDegree_map] at k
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
   rw[token,marks_eq,badge,if_pos (Finset.mem_filter.mp u).2]
  have q:=ord_bound (W∪B) m.q
  rw[Finset.sum_union dis] at q
  have p:(∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))=
    ∑x∈B,ordK(x,m.q):=by
   unfold B
   rw[Finset.sum_image point_inj.injOn]
   exact Finset.sum_congr rfl m.on_grid
  rwa [p]
end
end Clip
end Field44
end
end Family47
end
section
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
  (hr:R=0∨2*(d+2*G+4*O+C0)+2*R≤2*d+max (2*P) (Q+R0))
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
private def flip_vert51 (D:KerD45Data) (i j:Fin 3):=D.gj i*Mi D j+D.gj j*Mi D i
private theorem flipdeg_vert51 (D:KerD45Data) (i j:Fin 3) :
  (flip_vert51 D i j).natDegree≤ max ((D.gj i).natDegree+(Mi D j).natDegree)
   ((D.gj j).natDegree+(Mi D i).natDegree) :=
 (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
private theorem flip_id_vert51 (s:KerD45Syzygy D) (i j:Fin 3) (z:K[X])
  (h:z^2=(D.gj i*D.gj j).derivative):z^2*s.R=delta s*flip_vert51 D i j:=by
 have g:(D.gj i*s.R).derivative=delta s*Mi D i:=syzygy_derivative s i
 have t:(D.gj j*s.R).derivative=delta s*Mi D j:=syzygy_derivative s j
 rw[h,derivative_mul]
 rw[derivative_mul] at g t
 unfold flip_vert51
 linear_combination D.gj j*g+D.gj i*t-D.gj i*D.gj j*s.R.derivative*CharTwo.two_eq_zero (R:=K[X])
private theorem roof_det_vert51 (f:Twin s) :
  s.R.natDegree=0∨2*((delta s).natDegree+2*(highPlaneSites s).card+4*(off s).card+f.C0.natDegree)+
   2*s.R.natDegree≤2*(delta s).natDegree+
    max (2*(flip_vert51 D 2 0).natDegree) ((flip_vert51 D 2 1).natDegree+(flip_vert51 D 1 0).natDegree):=by
 by_cases z:s.R=0
 ·exact .inl (by rw[z,natDegree_zero])
 right
 have id:(f.p^2+f.q*f.r)^2*s.R^2=(delta s)^2*((flip_vert51 D 2 0)^2+flip_vert51 D 2 1*flip_vert51 D 1 0):=by
  rw[add_pow_char _ _ 2,mul_pow,add_mul,mul_add,
   show (f.p^2)^2*s.R^2=(f.p^2*s.R)^2 from (mul_pow _ _ _).symm,
   show f.q^2*f.r^2*s.R^2=(f.q^2*s.R)*(f.r^2*s.R) by ring,
   flip_id_vert51 s 2 0 _ f.p2,flip_id_vert51 s 2 1 _ f.q2,flip_id_vert51 s 1 0 _ f.r2]
  ring
 rw[f.ck] at id
 have m:=(congrArg natDegree id).le.trans
  ((natDegree_mul_le).trans (Nat.add_le_add (le_refl _)
   ((natDegree_add_le _ _).trans (max_le_max le_rfl natDegree_mul_le))))
 have t:=mul_ne_zero (delta_nonzero s) (pow_ne_zero 2 (loc_nonzero (highPlaneSites s)))
 have o:=mul_ne_zero t (pow_ne_zero 4 (loc_nonzero (off s)))
 rw[natDegree_mul (pow_ne_zero _ (mul_ne_zero o f.cn)) (pow_ne_zero _ z),
  natDegree_pow,natDegree_mul o f.cn,natDegree_mul t (pow_ne_zero _ (loc_nonzero _)),
  natDegree_mul (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _))] at m
 simp only[natDegree_pow,loc_deg] at m
 exact m
theorem roof_raised51 (f:Twin s) {ix:ℕ} (H:JetRoof48 D ix) (M:Mirror49 D ix)
  (ct:B6407Prefix.ChartNative47 D) {c:ℕ}
  (div:(C (X^c):BiPoly (AlgebraicClosure K))∣Darboux51.Push.chart (1048575+ix)
   (4*(1048575+ix)+cost D) (D.f1.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) none) :
  (f.E.natDegree:ℤ)+2*f.C0.natDegree +18*ix+2*HeightSlack47 D ix+3*((c-5*ix:ℕ):ℤ) ≤
   7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have n:f.p^2+f.q*f.r≠0:=by
  rw[f.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (delta_nonzero s)
   (pow_ne_zero _ (loc_nonzero _))) (pow_ne_zero _ (loc_nonzero _))) f.cn
 have h:=native_wronskian_sum_cap48 s H n f.p2 f.q2 f.r2
 rw[f.ck,natDegree_mul (mul_ne_zero (mul_ne_zero (delta_nonzero s)
  (pow_ne_zero _ (loc_nonzero _))) (pow_ne_zero _ (loc_nonzero _))) f.cn,
  natDegree_mul (mul_ne_zero (delta_nonzero s) (pow_ne_zero _ (loc_nonzero _)))
  (pow_ne_zero _ (loc_nonzero _)),natDegree_mul (delta_nonzero s)
  (pow_ne_zero _ (loc_nonzero _)),natDegree_pow,natDegree_pow,loc_deg,loc_deg] at h
 have ls:=loc_sum s
 rw[low_card] at ls
 let J:=Ndom*(D.gj 1*s.R^2+D.gj 0*(delta s)^2)
 have dj:J.natDegree≤2097152+max ((D.gj 1).natDegree+2*s.R.natDegree)
   ((D.gj 0).natDegree+2*(delta s).natDegree):= by
  refine natDegree_mul_le.trans ?_
  rw[locator_degree]
  apply Nat.add_le_add_left
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
  exact natDegree_mul_le.trans (by rw[natDegree_pow])
 have od:=op_degree (D.gj 2) f.κ J (D.gj 2).natDegree J.natDegree le_rfl f.kd le_rfl
 change (OpSite s f.κ).natDegree≤_ at od
 rw[f.oe,natDegree_mul (pow_ne_zero _ (loc_nonzero _)) f.en,natDegree_pow,loc_deg] at od
 have wh:=D.hWF_lo
 have ha:=H.1
 have hb:=H.2.1
 let L:=HeightSlack47 D ix
 have ea:(D.gj 2).natDegree+4*ix+5242874+L≤ D.W_F:=by clear * - ha; unfold L HeightSlack47;omega
 have eb:(D.gj 1).natDegree+2*ix+3145724+L≤ D.W_F:=by clear * - hb; unfold L HeightSlack47;omega
 have ec:=(roofheight48 H 0).1
 have h0:=mf_cap48 D 0
 simp only[wY,Fin.val_zero,Nat.mul_zero,Nat.zero_mul,add_zero] at ec wh h h0
 have wa:=Field44.upper_inc ct div 2
 have wb:=Field44.upper_inc ct div 1
 have wc:=Field44.upper_inc ct div 0
 norm_num[cost,wY] at wa wb wc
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
end
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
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
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
theorem hit_mass {α:Type} [DecidableEq α] (A B:Finset α):
  (∑x∈A,if x∈B then (1:ℝ) else 0)≤(B.card:ℝ):=by
  rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast Finset.card_le_card (show A.filter (fun x=>x∈B)⊆B from
   fun _ h=>(Finset.mem_filter.mp h).2)
theorem high_gen {α:Type} [Fintype α] (k:α→ℕ):
  (∑i∈Finset.univ.filter (fun i=>2≤ k i),if 3≤ k i then (1:ℝ) else 0)=
  ((Finset.univ.filter (fun i=>3≤ k i)).card:ℝ):=by
  have e:(Finset.univ.filter (fun i=>2≤ k i)).filter (fun i=>3≤ k i)=
    Finset.univ.filter (fun i=>3≤ k i):=by
   ext i
   simp only[Finset.mem_filter,Finset.mem_univ,true_and]
   omega
  rw[←Finset.sum_filter,e,Finset.sum_const,nsmul_eq_mul,mul_one]
theorem high_mass (D:KerD45Data):
  (∑i∈nativeHighSites D,if 3≤ D.k i then (1:ℝ) else 0)=(D.n3:ℝ):=by
  unfold n3 nativeHighSites
  exact high_gen D.k
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
