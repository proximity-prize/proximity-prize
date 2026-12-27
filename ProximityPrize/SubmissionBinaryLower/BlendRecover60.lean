import ProximityPrize.SubmissionBinaryLower.FlexLowSingle60
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertContradiction51
import ProximityPrize.SubmissionBinaryLower.BlendIntake60
set_option Elab.async false

set_option linter.all false
section UnitBlendRoof60
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
open Graph47 B6430Wall1R B6407Table4Common.KerD45Syzygy
attribute [local irreducible] Ndom
variable {s:KerD45Syzygy D} (f:Twin s)
include f in
theorem outlay60 (r t:K[X]) (cap:∀i,D.k i≤3):
  (∑v∈Graph47.strip44 D r t,capAt60 D v)+56*D.n0+44*D.n1+264*D.n3 ≤
    56*2097152+40*D.n3+24*∑i∈nativeHighSites D,
      (f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):=by
 let M:=Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset
 have e:Graph47.strip44 D r t⊆M:=Finset.filter_subset _ _
 apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
   (Finset.sum_le_sum_of_subset e) _) _) _).trans
 rw[split_fin M Finset.subset_union_left]
 have p0 (v:L) (hv:v∈away M):capAt60 D v=0:=by
  have no:¬∃i:I,x i=v:=by
   rintro ⟨i,rfl⟩
   exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  unfold capAt60 Function.extend
  rw[dif_neg no]
 rw[Finset.sum_eq_zero p0,add_zero]
 let q (i:I):=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)
 have p (i:I):capAt60 D (x i)+56*zero D i+44*one D i+264*three D i≤
    56+40*three D i+24*(if 2≤D.k i then q i else 0):=by
  rw[capAt60,x_inj.extend_apply]
  by_cases h3:3≤D.k i
  ·have hq:11≤q i:=f.paid51 i 11
    ((pow_dvd_pow_of_dvd (loc_factor i (AbForce48.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,h3⟩)) _).trans (AbForce48.peaks_both f))
   have:=cap i
   unfold unitCap60 zero one three flag
   split_ifs<;>omega
  by_cases hi:2≤D.k i
  ·by_cases m:markFour51 D i
   ·have hq:1≤q i:=by
     refine f.paid51 i 1 ?_
     rw[pow_one]
     by_cases os:i∈off s
     ·exact dvd_mul_of_dvd_left ((loc_factor _ _ os).trans (Twin.Cool.Link.Root.Route51.off_dvd f)) _
     have inc:i∈baseFour51 s:=Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by
      by_contra nf
      exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,nf⟩),hi⟩,by omega,m⟩
     exact (loc_factor _ _ inc).trans f.baseFour51_dvd
    unfold unitCap60 zero one three flag
    split_ifs<;>omega
   unfold unitCap60 zero one three flag
   split_ifs<;>omega
  unfold unitCap60 zero one three flag
  split_ifs<;>omega
 have c:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>p i
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,
    Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at c
 rw[nativeHighSites,Finset.sum_filter]
 exact c
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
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
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {T r U:K[X]} {ix:ℕ}
theorem roofCost60
  (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (nativeHighSites D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:JetRoof48 D ix) (M:Mirror49 D ix):
  (∑v∈Graph47.strip44 D r T,capAt60 D v)+56*D.n0+44*D.n1+224*D.n3+
    24*(2097166+12*r.natDegree+7*U.natDegree+18*T.natDegree+18*ix+5*Tloss47 D T+
    5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)≤56*2097152+24*(7*cost D+8*(D.n0+D.n1)):=by
  obtain ⟨m⟩:=clip_of f fc tp jet ct nodes rn un ur rt cp d
  have p:=m.pool ∅ (by simp)
  rw[Finset.sum_empty,zero_add] at p
  have b:=m.deg
  unfold earmark at b
  have u:=roof_raised51 f H M ct (c:=0) (by simp)
  have k:=outlay60 f r T cap
  clear * - p b u k
  omega
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitBlendRoof60

section UnitBlendTrim60
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
theorem scaleBlend60 (N d z r G w k L budget:ℝ)
  (n:72000000≤ N) (dl:0≤ d) (du:d≤8) (sl:0≤ z) (su:z≤4*d+18)
  (rl:0≤ r) (ru:r≤9030) (wl:0≤ w) (wu:w≤1052760)
  (gn:0≤G) (gl:-18000≤ G-d*w) (ll:0≤ L) (lu:L≤15100000) (kl:N*L≤ k)
  (win:2*(z/N)*(4*(N*G+d*(N*r))+k) ≤
    budget+(z/N)^2*(2*(N*G+d*(N*r))+k+(N-1)*(N*w+2*(N*r)))):
  2*z*(4*(G+d*r)+L) ≤
    budget+z^2*(w+2*r)+(G-d*w)/10000+150*d+200:=by
 have nn:0< N:=by linarith
 have dn:0≤ d:=by linarith
 have z1:0≤ z/N:=div_nonneg sl nn.le
 have z2:z/N≤2:=(div_le_iff₀ nn).mpr (by linarith)
 have f:=mul_nonneg (sub_nonneg.mpr z2) z1
 have base:2*(z/N)*(4*(N*G+d*(N*r))+N*L) ≤
    budget+(z/N)^2*(2*(N*G+d*(N*r))+N*L+N*(N*w+2*(N*r))):=by
  linarith only[win,mul_nonneg f (sub_nonneg.mpr kl),
   mul_nonneg (sq_nonneg (z/N)) (show 0≤ N*w+2*(N*r) by positivity)]
 have norm:2*z*(4*(G+d*r)+L)≤budget+z^2*(w+2*r)+(z^2/N)*(2*(G+d*r)+L):=by
  field_simp at base ⊢
  linarith only[base]
 have dec:z^2/N≤ (4*d+5)/1000000:=by
  apply (div_le_iff₀ nn).mpr
  have q:=mul_nonneg (sub_nonneg.mpr du) (sub_nonneg.mpr dl)
  have h:=mul_le_mul su su sl (by positivity)
  linarith only[q,h,mul_le_mul_of_nonneg_right n (sub_nonneg.mpr dl),n,dl]
 have prod:=mul_le_mul_of_nonneg_right dec (show 0≤2*(G+d*r)+L by positivity)
 have bot:2*(G+d*r)+L≤2*(G-d*w)+32500000:=by
  linarith only[lu,mul_le_mul_of_nonneg_left (show w+r≤1061800 by linarith) dn,du]
 have end1:=mul_le_mul_of_nonneg_left bot dn
 linarith only[norm,prod,end1,bot,mul_le_mul_of_nonneg_right du (show 0≤G-d*w+18000 by linarith),gl,dl]
structure Rates60 (t w r L C:ℝ):Prop where
 lo:0≤L
 hi:L+8*r≤15100000
 slope:104*w+24*t+80*r+500≤8*L
 flat:C+200+324*w+360*r<36*L+23999900
 easy:10000*C+4000000+3056400*w+2256800*r+240000*t<364000*L
 edge:2*(10000*C+4000000+3056400*w+2256800*r+240000*t)<2*(364000*L)+15999*(w-3*t-6)
 hard:100*C+80000+36321*w+32562*r+2400*t<4020*L+439*(2*w-3*t-6)
theorem choose60 {t w r L C:ℝ} (price:Rates60 t w r L C)
 (N d e G J k f:ℝ)
 (nn:72000000≤N) (dl:d=0∨1≤d) (du:d≤8)
 (fl:0≤f) (fr:f≤r) (ru:r≤9030) (wl:0≤ w) (wu:w≤1052760)
 (gn:0≤G) (gl:-18000≤ G-d*w) (lead:d*w≤G ∨ 2*(d*w)+w≤2*G+3*t+6) (em:e=2*d+14∨e=2*d+15∧2*(d*w)+2*w≤2*G+3*t+6)
 (jl:J≤2*G+13*w+3*t+5)
 (kl:N*(L+8*f)≤k)
 (win:∀s:ℝ,2*s*(4*(N*G+d*(N*f))+k)≤
    8*(e*G+d*J-d*e*w)+C+s^2*(2*(N*G+d*(N*f))+k+(N-1)*(N*w+2*(N*f)))):
 d=0∧G≤1000000∧G+t≤1120000:=by
 have dn:0≤d:=by rcases dl with h|h<;>linarith only[h]
 have rr:=fl.trans fr
 have ll:=price.lo
 have small (x:ℝ) (lo:0≤x) (hi:x≤18):=
   scaleBlend60 N d (4*d+x) f G w k (L+8*f) (8*(e*G+d*J-d*e*w)+C)
    nn dn du (by positivity) (by linarith) fl (fr.trans ru) wl wu gn gl (by positivity)
    (by linarith only[price.hi,fr]) kl (win _)
 rcases dl with dz|dl
 ·subst d
  refine ⟨rfl,?_⟩
  have el:e≤15:=by rcases em with h|⟨h,_⟩<;>linarith only[h]

  have i:=small 18 (by norm_num) le_rfl
  have b:=mul_le_mul_of_nonneg_right el gn
  have g:G≤1000000:=by linarith only[i,price.flat,fr,b]
  refine ⟨g,?_⟩
  linarith only[i,price.easy,fr,b,price.hi,wu,ru,g]
 have j0:=mul_le_mul_of_nonneg_left jl dn
 have jr:=mul_le_mul_of_nonneg_left fr dn
 exfalso
 rcases em with eq|⟨eq,bg⟩
 ·subst e
  have sl:0≤8*L-104*w-24*t-40-8*(1420/100-8)*r-150:=by linarith only[price.slope,rr]
  have peak:=small (1420/100) (by norm_num) (by norm_num)
  have delta:=mul_nonneg sl (sub_nonneg.mpr dl)
  rcases lead with h|h
  ·linarith only[peak,price.easy,fr,jr,j0,delta,h]
  ·linarith only[peak,price.edge,fr,jr,j0,delta,h]
 subst e
 have sl:0≤8*L-104*w-24*t-40-8*(161/10-8)*r-150:=by linarith only[price.slope,rr]
 linarith only[small (161/10) (by norm_num) (by norm_num),price.hard,bg,gl,fr,jr,j0,
   mul_nonneg sl (sub_nonneg.mpr dl)]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
set_option maxHeartbeats 1850000
noncomputable def minimum60 (t b u z ℓ J credit fee:ℝ):ℝ:=(2*(4*1048575+t-4*b-u-5*z)+4*1477060-4*ℓ-4*J+credit-fee+11*(b+z))
noncomputable def ceiling60 (t n m v i b u z J hG:ℝ):ℝ:=(4*(20*1048575+9*t+20*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))
def Criteria60 (credit fee t n m v b u z i J ℓ hG limit:ℕ):Prop:=
 ℓ+J≤1477060∧Rates60 t (1048575+(i:ℝ)) ((b:ℝ)+z-limit)
   (minimum60 t b u z ℓ J credit fee) (ceiling60 t n m v i b u z J hG)
theorem rates60 (credit fee t n m v b u z i J ℓ hG limit:ℤ) (h:ℓ+J≤1477060∧0≤(2*(4*1048575+t-4*b-u-5*z)+4*1477060-4*ℓ-4*J+credit-fee+11*(b+z))∧(2*(4*1048575+t-4*b-u-5*z)+4*1477060-4*ℓ-4*J+credit-fee+11*(b+z))+8*(b+z-limit)≤15100000∧
  104*(1048575+i)+24*t+80*(b+z-limit)+500≤8*(2*(4*1048575+t-4*b-u-5*z)+4*1477060-4*ℓ-4*J+credit-fee+11*(b+z))∧
  (4*(20*1048575+9*t+20*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+200+324*(1048575+i)+360*(b+z-limit)<36*(2*(4*1048575+t-4*b-u-5*z)+4*1477060-4*ℓ-4*J+credit-fee+11*(b+z))+23999900∧
  10000*(4*(20*1048575+9*t+20*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-limit)+240000*t<364000*(2*(4*1048575+t-4*b-u-5*z)+4*1477060-4*ℓ-4*J+credit-fee+11*(b+z))∧
  2*(10000*(4*(20*1048575+9*t+20*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+4000000+3056400*(1048575+i)+2256800*(b+z-limit)+240000*t)<2*(364000*(2*(4*1048575+t-4*b-u-5*z)+4*1477060-4*ℓ-4*J+credit-fee+11*(b+z)))+15999*((1048575+i)-3*t-6)∧
  100*(4*(20*1048575+9*t+20*i+14-20*b-9*u-19*z)+56*2097152-56*n-44*m-224*v+24*(7*t-2097166+8*(n+m)-12*b-7*u-18*z-18*i-5*J-5*hG)+121*(b+z))+80000+36321*(1048575+i)+32562*(b+z-limit)+2400*t<4020*(2*(4*1048575+t-4*b-u-5*z)+4*1477060-4*ℓ-4*J+credit-fee+11*(b+z))+439*(2*(1048575+i)-3*t-6)):
 ℓ+J≤1477060∧Rates60 t (1048575+(i:ℝ)) ((b:ℝ)+z-limit)
   (minimum60 t b u z ℓ J credit fee) (ceiling60 t n m v i b u z J hG):=by
 rcases h with ⟨j,a,c,d,e,f,edge,g⟩
 unfold minimum60 ceiling60
 refine ⟨j,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast a
 ·exact_mod_cast c
 ·exact_mod_cast d
 ·exact_mod_cast e
 ·exact_mod_cast f
 ·exact_mod_cast edge
 exact_mod_cast g
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open scoped Classical BigOperators
variable {L I:Type} [Field L] [CharP L 2] [Fintype I]
local notation (priority:=high) "X" => Polynomial.X
theorem force60 {credit fee t n m v b u z i J ℓ hG limit:ℕ}
 {g A:L[X][X]} (c:Tier (1048575+i) (t+2) g A)
 (price:Criteria60 credit fee t n m v b u z i J ℓ hG limit)
 (sz:b+z≤9030) (ix:i≤4180)
 (Q:I→ L[X]) (M:I→ℕ) (cp:ℕ) (large:72000000≤Fintype.card I)
 (dq:∀j,(Q j).natDegree+limit≤b+z)
 (signal:∀j,2*(4*1048575+t)+4*1477060+credit+8*(Q j).natDegree+11*(b+z)≤M j+2*(4*b+u+5*z)+4*(ℓ+J)+fee)
 (charge:cp+56*n+44*m+224*v+24*(2097166+12*b+7*u+18*z+18*i+5*J+5*hG)≤
    56*2097152+24*(7*t+8*(n+m)))
 (win:∀s:ℝ,2*s*(4*massV c.G c.d Q+(∑j,(M j:ℝ)))≤
    8*((c.e:ℝ)*c.G+c.d*c.J-c.d*c.e*(1048575+(i:ℝ)))+4*(20*1048575+9*(t:ℝ)+20*i+14-((20*b+9*u+19*z:ℕ):ℝ))+
     (cp+121*((b:ℝ)+z))+s^2*(2*massV c.G c.d Q+(∑j,(M j:ℝ))+areaD (1048575+i) Q)):
 c.d=0∧c.G≤1000000∧c.G+t≤1120000:=by
 let N:ℝ:=Fintype.card I
 let f:ℝ:=(∑j,((Q j).natDegree:ℝ))/N
 have nn:72000000≤N:=by unfold N;exact_mod_cast large
 have np:0<N:=by linarith
 have fe:N*f=∑j,((Q j).natDegree:ℝ):=mul_div_cancel₀ _ np.ne'
 have s (j:I):((Q j).natDegree:ℝ)≤(b:ℝ)+z-limit:=
  le_sub_iff_add_le.mpr (by exact_mod_cast dq j)
 have fr:f≤(b:ℝ)+z-limit:=by
  apply (div_le_iff₀ np).mpr
  rw[mul_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N] using
    Finset.sum_le_sum (s:=Finset.univ) (fun j _=>s j)
 have a (j:I):minimum60 t b u z ℓ J credit fee+8*((Q j).natDegree:ℝ)≤(M j:ℝ):=by
  have p:2*(4*1048575+(t:ℝ))+4*1477060+credit+8*(Q j).natDegree+11*((b:ℝ)+z)≤
    (M j:ℝ)+2*(4*(b:ℝ)+u+5*z)+4*((ℓ:ℝ)+J)+fee:=by exact_mod_cast signal j
  unfold minimum60
  linarith only[p]
 have p:N*(minimum60 t b u z ℓ J credit fee+8*f)≤∑j,(M j:ℝ):=by
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>a j)
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←fe,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw[mul_add,mul_left_comm N 8]
  exact h
 have cc:4*(20*1048575+9*(t:ℝ)+20*i+14-((20*b+9*u+19*z:ℕ):ℝ))+((cp:ℝ)+121*((b:ℝ)+z))≤ceiling60 t n m v i b u z J hG:=by
  have q:(cp:ℝ)+56*n+44*m+224*v+24*(2097166+12*(b:ℝ)+7*u+18*z+18*i+5*J+5*hG)≤
    56*2097152+24*(7*(t:ℝ)+8*((n:ℝ)+m)):=by exact_mod_cast charge
  unfold ceiling60
  push_cast
  linarith only[q]
 have dj:(c.d:ℝ)=0∨1≤(c.d:ℝ):=by exact_mod_cast (by omega:c.d=0∨1≤c.d)
 have ee:(c.e:ℝ)=2*c.d+14∨(c.e:ℝ)=2*c.d+15∧2*((c.d:ℝ)*(1048575+(i:ℝ)))+2*(1048575+(i:ℝ))≤2*c.G+3*t+6:=by
  have e0:=c.low
  have e1:=c.high
  exact_mod_cast (show c.e=2*c.d+14∨c.e=2*c.d+15∧2*(c.d*(1048575+i))+2*(1048575+i)≤2*c.G+3*t+6 from
    (by by_cases h:c.e=2*c.d+15;exact Or.inr ⟨h,by have:=c.bg h;omega⟩;left;omega))
 have jl:(c.J:ℝ)≤2*c.G+13*(1048575+(i:ℝ))+3*t+5:=by
  have h:=c.le
  exact_mod_cast (show c.J≤2*c.G+13*(1048575+i)+3*t+5 by omega)
 have ru:(b:ℝ)+z-limit≤9030:=by
  have k:(b:ℝ)+z≤9030:=by exact_mod_cast sz
  linarith only[k,Nat.cast_nonneg (α:=ℝ) limit]
 have h:=choose60 price.2 N c.d c.e c.G c.J _ f nn dj (by exact_mod_cast c.dm)
   (by unfold f;positivity) fr ru (by positivity) (by exact_mod_cast (by omega:1048575+i≤1052760))
   (by positivity) (by
     have hh:(c.d:ℝ)*(1048575+(i:ℝ))≤(c.G:ℝ)+18000:=by exact_mod_cast c.lead.1
     linarith only[hh]) (by
     rcases c.lead.2 with hh|hh
     ·left;exact_mod_cast hh
     ·right
      have h:(2:ℝ)*(c.d*(1048575+(i:ℝ)))+(1048575+(i:ℝ))≤2*c.G+3*((t:ℝ)+2):=by exact_mod_cast hh
      linarith only[h]) ee jl p
 have g:=h (by
  intro s
  have y:=win s
  have y' : 2*s*(4*massV c.G c.d Q+(∑j,(M j:ℝ))) ≤
    8*((c.e:ℝ)*c.G+c.d*c.J-c.d*c.e*(1048575+(i:ℝ)))+ceiling60 t n m v i b u z J hG+
    s^2*(2*massV c.G c.d Q+(∑j,(M j:ℝ))+areaD (1048575+i) Q) := by
    linarith only [y, cc]
  simpa only [massV, areaD, Nat.cast_add, Nat.cast_ofNat, fe] using y')
 exact_mod_cast g
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
open Darboux51.Push
open Darboux51.Push.Blend
open B6430Wall1R
attribute [local irreducible] Ndom
local notation "μ" => mapRingHom ι
variable {U U₀:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss ℓ:ℕ}
variable (a:Graph47 D U P S r t u g ix loss)
include NL a in
theorem globalBound60 {limit credit fee:ℕ} {B A:BiPoly L}
 (ct:ChartNative47 D) (s:KerD45Syzygy D) (cap:∀i,D.k i≤3)
 (clean:∀j∈U,IsCoprime (S j) D.ResY)
 (red:∀j∈U,(S j).natDegree+limit≤r.natDegree)
 (sub:U₀⊆U) (large:72000000≤U₀.card)
 (strong:∀j∈U₀,4*1477060+credit≤(∑i∈fitsProjective47 D (P j) (S j*t) t,unitFee60 D i)+4*(ℓ+Tloss47 D t)+fee)
 (costs:(∑v∈Graph47.strip44 D r t,capAt60 D v)+56*D.n0+44*D.n1+224*D.n3+
    24*(2097166+12*r.natDegree+7*u.natDegree+18*t.natDegree+18*ix+5*Tloss47 D t+
    5*(EuclideanDomain.gcd t (D.gj 0)).natDegree)≤56*2097152+24*(7*cost D+8*(D.n0+D.n1)))
 (price:Criteria60 credit fee (cost D) D.n0 D.n1 D.n3 r.natDegree u.natDegree t.natDegree ix
   (Tloss47 D t) ℓ (EuclideanDomain.gcd t (D.gj 0)).natDegree limit)
 (fund:Funds44 (cost D) r.natDegree t.natDegree ix)
 (c:Tier (1048575+ix) (cost D+2) B A)
 (sh:Sheet (1048575+ix) c.G c.J c.d c.e B A
   (fun j:↥U₀=>μ (P j)) (fun j:↥U₀=>μ (S j*t)))
 (eq:∀j:↥U₀,let y:=ψ (μ (P j))/ψ (μ (S j*t))
    V(y) (f D)=V(y) (h D)*dL.d1 y∧V(y) A=(V(y) B)^2*(V(y) (h D))^3*dL.d2 y):
 c.d=0∧c.G≤1000000∧c.G+cost D≤1120000:=by
 let W:=Graph47.strip44 D r t
 let R:=μ (r*t)
 have rd:R.natDegree=r.natDegree+t.natDegree:=by
  unfold R
  rw[coe_mapRingHom,natDegree_map,natDegree_mul a.rn a.tn]
 have zR:∀v∈W,R.rootMultiplicity v=0:=by
  intro v hv
  obtain ⟨_,hr,ht⟩:=Finset.mem_filter.mp hv
  apply rootMultiplicity_eq_zero
  change (μ (r*t)).eval v≠0
  rw[map_mul,eval_mul]
  exact mul_ne_zero hr ht
 have qR (v:L) (pos:0<R.rootMultiplicity v) (j:↥U₀):
    (μ (S j*t)).rootMultiplicity v≤R.rootMultiplicity v:=by
  have x:=a.base _ (sub j.property)
  have rn:R≠0:=Graph47.mapped (mul_ne_zero a.rn a.tn)
  have nv:R.eval v=0:=(rootMultiplicity_pos rn).mp pos
  have sn:(μ (S j)).eval v≠0:=by
   obtain ⟨i,k,eq⟩:=(x.2.2.2.2.2.mul_right x.2.2.2.2.1).map μ
   intro h
   have c:=congrArg (eval v) eq
   unfold R at nv
   simp only[eval_add,eval_mul,h,nv,mul_zero,add_zero,eval_one,zero_ne_one] at c
  have nz:μ (S j*t)≠0:=Graph47.mapped (mul_ne_zero x.1 a.tn)
  rw[map_mul] at nz ⊢
  rw[rootMultiplicity_mul nz,rootMultiplicity_eq_zero (show ¬(μ (S j)).IsRoot v from sn),zero_add]
  exact (le_rootMultiplicity_iff rn).mpr ((pow_rootMultiplicity_dvd _ _).trans
    (map_dvd μ (dvd_mul_left t r)))
 have hR (j:↥U₀):R^4∣form (h D) 4 (μ (P j)) (μ (S j*t)):=by
  rw[image60 D _ _ (mul_ne_zero (a.base _ (sub j.property)).1 a.tn)]
  unfold R
  rw[←map_pow]
  apply _root_.map_dvd μ
  rw[mul_pow]
  have cop:IsCoprime (r^4) (t^4):=a.rt.pow_left.pow_right
  apply cop.mul_dvd
  ·obtain ⟨M,hm,_⟩:=a.rm _ (sub j.property)
   rw[hm,mul_assoc];exact dvd_mul_right _ _
  obtain ⟨M,hm,_⟩:=a.tm _ (sub j.property)
  rw[hm,mul_assoc];exact dvd_mul_right _ _
 have dR (j k:↥U₀):R∣μ (P j)*μ (S k*t)-μ (S j*t)*μ (P k):=by
  rw[←map_mul,←map_mul,←map_sub]
  apply _root_.map_dvd μ
  by_cases z:j=k
  ·rw[z,mul_comm (P k) (S k*t),sub_self];exact dvd_zero _
  have dv:=(a.pair _ (sub j.property) _ (sub k.property) (fun h=>z (Subtype.ext h))).2
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  convert mul_dvd_mul dv (dvd_refl t) using 1
  ring
 obtain ⟨δ,_,win⟩:=collect60 (P:=P) (Q:=fun j=>S j*t) (U:=U₀) NL ct s cap ix sh c.low c.ge eq
  W (20*r.natDegree+9*u.natDegree+19*t.natDegree) (fun _ hv j hj=>a.strip_ne44 clean hv j (sub hj)) (fun j hj=>a.graph j (sub hj))
  ((Nat.add_le_add_left (by omega) _).trans a.strip_spend44) R zR qR hR dR
 let M (j:↥U₀):=intake60 D (4*1048575+cost D+δ) W (P j) (S j*t)+11*(r.natDegree+t.natDegree)
 refine force60 c price fund.mix fund.ilo (fun j:↥U₀=>μ (S j*t)) M _ (by simpa using large)
    ?_ ?_ costs ?_
 ·intro j
  rw[coe_mapRingHom,natDegree_map,natDegree_mul (a.base _ (sub j.property)).1 a.tn]
  have:=red _ (sub j.property)
  omega
 ·intro j
  rw[coe_mapRingHom,natDegree_map]
  have k:=intake_lower60 a (sub j.property) δ (strong j j.property)
  unfold M W
  omega
 intro z
 rw[Nat.cast_sum]
 have w:=win z
 rw[rd, Nat.cast_add r.natDegree t.natDegree] at w
 exact w
end Crop51
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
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
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open Field44
open Projective47 (zcop zmap)
theorem thin60 (U:Finset K) (P S:K→ K[X]) (t:K[X]) (nn:t≠0)
 (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i)):
 ∃V⊆U,U.card≤ V.card+t.natDegree∧∀y∈V,IsCoprime t (P y):=by
 let roots:=(t.map ι).roots.toFinset
 let bad (x:L):=U.filter fun y=>zmap x (P y)=0
 have tn:t.map ι≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr nn
 have bound (x:L) (hx:x∈roots):(bad x).card≤1:=by
  have tx:zmap x t=0:=(mem_roots tn).mp (Multiset.mem_toFinset.mp hx)
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra ne
  have a:=((zcop _ _).mp (pair i (Finset.mem_filter.mp hi).1 j
    (Finset.mem_filter.mp hj).1 ne) x).resolve_left (not_not.mpr tx)
  apply a
  rw[map_add,map_mul,map_mul,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2,
    zero_mul,zero_mul,zero_add]
 have count:roots.card≤t.natDegree:=(Multiset.toFinset_card_le _).trans
  ((card_roots' _).trans natDegree_map_le)
 have cut:(roots.biUnion bad).card≤t.natDegree:=
  (Finset.card_biUnion_le.trans (Finset.sum_le_sum bound)).trans (by simpa using count)
 refine ⟨U \ roots.biUnion bad,Finset.sdiff_subset,?_,?_⟩
 ·have c:U.card≤(U \ roots.biUnion bad).card+(roots.biUnion bad).card:=
   Finset.card_le_card_sdiff_add_card
  omega
 intro i hi
 obtain ⟨hu,ne⟩:=Finset.mem_sdiff.mp hi
 apply (zcop _ _).mpr
 intro x
 by_cases tx:zmap x t=0
 ·right
  intro hz
  exact ne (Finset.mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots tn).mpr tx),
   Finset.mem_filter.mpr ⟨hu,hz⟩⟩)
 ·exact Or.inl tx
theorem moreHits73  {p q A B c T:K[X]} (D:KerD45Data)
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
 :
  fitsProjective47 D p (q*T) T⊆fitsProjective47 D A B T:=by
   intro i hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (grid_unit47 unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,←mul_assoc,mul_comm (D.y i),mul_assoc] at a
   exact Finset.mem_filter.mpr ⟨m,tn,mul_left_cancel₀ (left_ne_zero_of_mul n) a⟩
theorem strong60 {ℓ:ℕ} {p q A B c T:K[X]} (D:KerD45Data)
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
  (many:4*1477060+cost D≤(∑i∈fitsProjective47 D p (q*T) T,unitFee60 D i)+4*(ℓ+Tloss47 D T)+(317381+2*D.n3)):
  4*1477060+cost D≤(∑i∈fitsProjective47 D A B T,unitFee60 D i)+4*(ℓ+Tloss47 D T)+(317381+2*D.n3):=by
  have sub:fitsProjective47 D p (q*T) T⊆fitsProjective47 D A B T:=by
   intro i hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (grid_unit47 unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,←mul_assoc,mul_comm (D.y i),mul_assoc] at a
   exact Finset.mem_filter.mpr ⟨m,tn,mul_left_cancel₀ (left_ne_zero_of_mul n) a⟩
  exact le_trans many (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum_of_subset sub) _) _)
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitBlendTrim60

section UnitBlendRecover60
section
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
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open Field44
include N NL in
theorem recover60 {ℓ bonus:ℕ} (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
  (U:Finset K) (sub:U⊆u.V) (many:60000000000≤ U.card)
  (inj:Set.InjOn u.tag47 ↑U)
  (M:K[X])
  (ct:ChartNative47 (x.d u.z u.hz.mem).D)
  (tp:B6430Wall1R.TInput47 (x.d u.z u.hz.mem).D v.t)
  (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
  (k:∀i,(x.d u.z u.hz.mem).D.k i≤3)
  (res50:∀n:Projective47.Normal (x.d u.z u.hz.mem).D v.t,
    Power52 (x.d u.z u.hz.mem).D v.t n.G)
  (pr:Projective47 (x.d u.z u.hz.mem).D U u.numer p.r (p.r u.z) v.t M
     (Roof47.excess v u.z) (2001+ℓ+Tloss47 (x.d u.z u.hz.mem).D v.t))
  (pair:∀i∈U,∀l∈U,i≠l→ IsCoprime v.t (u.numer i*p.r l+u.numer l*p.r i))
  (clean:∀y∈U,IsCoprime (p.r y) (x.d u.z u.hz.mem).D.ResY)
  (cut:ℕ) (red:∀y∈U,cut≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (price:let D:=(x.d u.z u.hz.mem).D;Criteria60 (cost D) (317381+2*D.n3) (cost D) D.n0 D.n1 D.n3 (p.r u.z).natDegree M.natDegree v.t.natDegree (Roof47.excess v u.z)
   (Tloss47 D v.t) ℓ (EuclideanDomain.gcd v.t (D.gj 0)).natDegree cut)
  (costs:let D:=(x.d u.z u.hz.mem).D;(∑v∈Graph47.strip44 D (p.r u.z) v.t,capAt60 D v)+56*D.n0+44*D.n1+224*D.n3+
    24*(2097166+12*(p.r u.z).natDegree+7*M.natDegree+18*v.t.natDegree+18*(Roof47.excess v u.z)+5*Tloss47 D v.t+
    5*(EuclideanDomain.gcd v.t (D.gj 0)).natDegree)≤56*2097152+24*(7*cost D+8*(D.n0+D.n1)))
  (strong:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,4*1477060+cost D≤(∑i∈fitsProjective47 D (u.numer y) (p.r y*v.t) v.t,unitFee60 D i)+
        4*(ℓ+Tloss47 D v.t)+(317381+2*D.n3))
  (gain:let D:=(x.d u.z u.hz.mem).D
      ∀y∈U,5*1479061+8*(cut+bonus)≤
       5*((fitsProjective47 D (u.numer y) (p.r y*v.t) v.t).card+loss44 D ℓ v.t)+
       8*(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree)
  (ok:Ready44 s (p.r u.z) v.t M (Roof47.excess v u.z) cut ℓ bonus):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.tag47∧73000000≤ V.card ∧U.card≤V.card+1250000 ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree=0∧A.natDegree≤15∧(g.coeff 0).natDegree≤1000000∧(A.coeff 14).natDegree+(g.coeff 0).natDegree+cost D≤2700000∧(A.coeff 14).natDegree≤1600000:=by
  intro D
  obtain ⟨W,sw,m,A,E',G,a,divs⟩:=normalize44 ct tp res50 pr pair
  have n:59000000000≤ W.card:=by have:=ok.funds.zlo;omega
  have di (y:K) (hy:y∈W):u.cancel44 y (A y) (E' y*v.t):=by
   obtain ⟨c,cn,cp,ea,eb⟩:=divs y hy
   refine ⟨c,cn,cp,ea,?_⟩
   change p.r y*v.t=_
   rw[eb,mul_assoc]
  have safe (y:K) (hy:y∈W):IsCoprime (E' y) D.ResY:=by
   obtain ⟨c,_,_,_,eb⟩:=divs y hy
   exact (clean y (sw hy)).of_isCoprime_of_dvd_left ⟨c,eb.trans (mul_comm _ _)⟩
  have entire (y:K) (hy:y∈W):(E' y).natDegree+(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree≤(p.r u.z).natDegree:=by
   obtain ⟨c,cn,_,ea,eb⟩:=divs y hy
   let h:=EuclideanDomain.gcd (p.r y) (u.numer y)
   have ha:h∣c*A y:=by rw[←ea];exact EuclideanDomain.gcd_dvd_right _ _
   have hb:h∣c*E' y:=by rw[←eb];exact EuclideanDomain.gcd_dvd_left _ _
   have hc:h∣c:=by
     obtain ⟨m,n,eq⟩:=a.cop y hy
     have w:=dvd_add (dvd_mul_of_dvd_right ha m) (dvd_mul_of_dvd_right hb n)
     rwa [show m*(c*A y)+n*(c*E' y)=c*(m*A y+n*E' y) by ring,eq,mul_one] at w
   have lm:=natDegree_le_of_dvd hc cn
   unfold h at lm
   have dd:=(pr.base y (sw hy)).2.1
   rw[eb,natDegree_mul cn (a.base y hy).1] at dd
   omega
  have cap (y:K) (hy:y∈W):(E' y).natDegree+cut≤(p.r u.z).natDegree:=
   (Nat.add_le_add_left (red y (sw hy)) _).trans (entire y hy)
  have pay73 (y:K) (hy:y∈W):5*1479061+8*(cut+bonus)+8*(E' y).natDegree≤
        5*((fitsProjective47 D (A y) (E' y*v.t) v.t).card+loss44 D ℓ v.t)+8*(p.r u.z).natDegree:=by
   obtain ⟨l,_,_,ea,eb⟩:=di y hy
   have step:=Finset.card_le_card (moreHits73 D ea (show p.r y*v.t=l*(E' y*v.t) from eb)
    (pr.base y (sw hy)).2.2.1)
   have paid:=gain y (sw hy)
   have room:=entire y hy
   clear * - step paid room
   dsimp only [D] at *
   omega
  obtain ⟨V,sv,mv,keep71,B₀,a₀,recov,ad,bd⟩:=u.recoverGraph44 N NL x ch W (sw.trans sub) n (inj.mono (show (↑W:Set K)⊆↑U from sw))
    A E' di M G ct s k a safe cut cap pay73 ok
  change Recovered d D.f1 D.f0 B₀ a₀ 1300 V at recov
  obtain ⟨T,ts,nt,tracked⟩:=recov.clean
  have iw:=inj.mono (show (↑W:Set K)⊆↑U from sw)
  obtain ⟨Y₁,ys₁,cy,ys'⟩:=labels iw (ts.trans sv)
  obtain ⟨Y₀,yy,ny,pure⟩:=thin60 Y₁ u.numer p.r v.t a.tn (fun i hi j hj=>
   pair i (sw (ys₁ hi)) j (sw (ys₁ hj)))
  have ys:=yy.trans ys₁
  have large:72000000≤Y₀.card:=by have:=ok.funds.zlo;omega
  let R:=fun i:↥Y₀=>μ (A i)
  let S':=fun i:↥Y₀=>μ (E' i*v.t)
  let y:=fun i:↥Y₀=>ψ (R i)/ψ (S' i)
  have valid (i:↥Y₀):=u.cancel_eq44 (sub (sw (ys i.property))) (di i (ys i.property))
  have up (i:↥Y₀):
    y i=liftRat K L (u.tag47 i) ∧
    V(y i) (a₀.map μ)≠0 ∧
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
    V(y i) (B₀.map μ)=(V(y i) (a₀.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   promote N NL (valid i).2.1 (valid i).1 (u.tagD51 N x (sub (sw (ys i.property))))
    (tracked _ (ys' i (yy i.property)))
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have gn:a₀.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
  obtain ⟨c⟩:=tier_of gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
    (show 1048575≤1048575+Roof47.excess v u.z from Nat.le_add_right _ _)
    (show cost D+2≤361402 from Nat.add_le_add_right ok.funds.thi 2)
  have sh:Sheet (1048575+Roof47.excess v u.z) c.G c.J c.d c.e (a₀.map μ) (B₀.map μ) R S':=by
   refine c.assemble recov.jet.gn recov.rel
    (fun i=>(_root_.map_ne_zero_iff μ mi).mpr (valid i).2.1)
    ?_ ?_ (fun i=>(up i).2.1) ?_
   ·intro i
    obtain ⟨l,_,_,ea,_⟩:=di i (ys i.property)
    have cop:IsCoprime (A i) v.t:=(pure i i.property).symm.of_isCoprime_of_dvd_left
      ⟨l,ea.trans (mul_comm _ _)⟩
    exact ((a.cop i (ys i.property)).mul_right cop).map μ
   ·intro i
    change ((A i).map ι).natDegree≤_+((E' i*v.t).map ι).natDegree
    rw[natDegree_map,natDegree_map]
    exact (valid i).2.2
   intro i j e
   change y i=y j at e
   rw[(up i).1,(up j).1] at e
   exact Subtype.ext (iw (ys i.property) (ys j.property) ((liftRat K L).injective e))
  have better (i:K) (hi:i∈Y₀):4*1477060+cost D≤
     (∑j∈fitsProjective47 D (A i) (E' i*v.t) v.t,unitFee60 D j)+4*(ℓ+Tloss47 D v.t)+(317381+2*D.n3):=by
   obtain ⟨l,_,_,ea,eb⟩:=di i (ys hi)
   exact strong60 (ℓ:=ℓ) D ea (show p.r i*v.t=l*(E' i*v.t) from eb)
    (pr.base i (sw (ys hi))).2.2.1 (strong _ (sw (ys hi)))
  obtain ⟨h,sz⟩:=globalBound60 NL a ct s k safe cap ys large better costs price ok.funds c sh
   (fun i=>(up i).2.2)
  have ad':=c.gd
  have bd':=c.bd.trans c.high
  rw[natDegree_map_eq_of_injective mi,h] at ad' bd'
  refine ⟨V,sv.trans (Finset.image_mono _ sw),mv,by have:=ok.funds.zlo;omega,B₀,a₀,recov,Nat.eq_zero_of_le_zero ad',bd',?_⟩
  have alpha:(a₀.coeff 0).natDegree≤c.G:=by
   by_cases na:a₀.coeff 0=0
   ·rw[na,natDegree_zero];exact Nat.zero_le _
   have nz:(a₀.map μ).coeff 0≠0:=by
    rw[coeff_map];exact (_root_.map_ne_zero_iff μ mi).mpr na
   have z:=c.gc 0 nz
   rw[coeff_map,zero_mul,add_zero,coe_mapRingHom,natDegree_map] at z
   exact z
  refine ⟨alpha.trans sz.1,?_⟩
  dsimp only [D]
  have upper71:=ok.funds.thi
  by_cases top:B₀.coeff 14=0
  ·rw[top,natDegree_zero]
   omega
  have nz:(B₀.map μ).coeff 14≠0:=by
   rw[coeff_map];exact (_root_.map_ne_zero_iff μ mi).mpr top
  have z:=c.bc 14 nz
  rw[coeff_map,coe_mapRingHom,natDegree_map] at z
  have le:=c.le
  dsimp only [D] at le
  omega
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitBlendRecover60
