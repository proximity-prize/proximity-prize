import ProximityPrize.SubmissionBinaryLower.FourthAbLift49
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
attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
noncomputable section
namespace Span47
variable {s:f.Span47}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open B6407NativeLabelAssembly
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
namespace Pen
variable {b:Batch g p i} (l:Pen b)
theorem point49 (hq:q=1∨q=2) {z y:K} (hz:z∈l.V) (hy:y∈l.V)
  (dn:b.cross z y≠0) (U:Finset K) (card:U.card=2000) (sub:U⊆(l.V.erase z).erase y)
  (same:∀j∈U,∀k∈U,(b.m j).natDegree=(b.m k).natDegree)
  (x:F):
   1995*(2*v4 i x (b.row z (l.sub hz)).J+2*v4 i x (b.row z (l.sub hz)).Δ+12*v4 i x (loc (Twin.triple49 (b.row z (l.sub hz)).D))) ≤
   1995*(4*v4 i x (b.cross z y)+3*v4 i x b.B+5*v4 i x r.l+
    5*v4 i x (b.row z (l.sub hz)).E+4*v4 i x (p.BB z))+
    ∑w∈U,l.flux49 x w:=by
 let a:=b.row z (l.sub hz)
 have vtr:=b.triple_score50 (l.sub hz) x
 dsimp only at vtr
 have e:=vnn i x a.E
 have d:=vnn i x a.Δ
 have w:=vnn i x (p.BB z)
 have t:=vnn i x b.T
 have cc:=vnn i x (b.cross z y)
 have ll:=vnn i x r.l
 have bb:=vnn i x b.B
 have nn:0≤∑w∈U,l.flux49 x w:=Finset.sum_nonneg fun w _=>l.flux_nn x w
 have n:=vnode i x
 have j:=a.j_even i x
 by_cases h:0< v4 i x b.T
 ·by_cases s:v4 i x Ndom+v4 i x a.E< v4 i x a.J
  ·obtain ⟨A,an,fd,dd,dv,pay⟩:=l.cheap49 hq hz hy dn U card sub same x h
   obtain ⟨M,eM⟩:=dv
   let T:=loc (Twin.triple49 a.D)
   have mn:M≠0:=right_ne_zero_of_mul (show T*M≠0 by rw [←eM];exact an)
   have tn:T≠0:=loc_nonzero _
   rw [eM,mul_assoc,mul_comm g.t] at fd dd
   rw [eM,vmul i x tn mn] at pay
   have u:=a.high i x s mn ((mul_dvd_mul_iff_left tn).mp fd) ((mul_dvd_mul_iff_left tn).mp dd)
   have v:=b.bv z (l.sub hz) x h
   unfold T at pay
   unfold a at *
   omega
  have pay:=b.cross_inside (l.sub hz) (l.sub hy) dn x h
  by_cases trp:0<v4 i x (loc (Twin.triple49 a.D))
  ·obtain ⟨bm,bm3⟩:=b.triple_b52 (l.sub hz) x h trp
   have bh:=b.bv z (l.sub hz) x h
   unfold a at *
   by_cases thr:v4 i x (b.row z (l.sub hz)).E=3
   ·have:=bm3 thr;omega
   omega
  unfold a at *
  omega
 ·have h0:v4 i x b.T=0:=by omega
  have u:=b.outside_flux (l.sub hz) x h0
  rw [b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn] at h0
  have g0:=vnn i x (p.FF b.y)
  have g1:=vnn i x g.t
  have v:=a.vj i x
  unfold a at *
  omega
theorem flux_sum49 (U:Finset K) (card:U.card=2000) (sub:U⊆l.V) (G:Finset F):
  (∑x∈G,∑w∈U,l.flux49 x w)≤280436000:=by
 rw [Finset.sum_comm]
 have bd (w:K) (hw:w∈U):(∑x∈G,l.flux49 x w)≤140218:=by
  have h:=sub hw
  have m:=l.ld _ h
  have e:=(b.row _ (l.sub h)).acaps.2.2.1
  unfold flux49 e49
  simp only [dite_eq_left h,Finset.sum_add_distrib,←Finset.mul_sum]
  have:=vSum i (l.L w) G
  have:=vSum i (b.row _ (l.sub h)).E G
  omega
 exact (Finset.sum_le_sum bd).trans (by rw [Finset.sum_const,card];norm_num)
theorem bound49 (hq:q=1∨q=2) {z y:K} (hz:z∈l.V) (hy:y∈l.V)
  (dn:b.cross z y≠0) (U:Finset K) (card:U.card=2000) (sub:U⊆(l.V.erase z).erase y)
  (same:∀j∈U,∀k∈U,(b.m j).natDegree=(b.m k).natDegree):
  1995*(2*(b.row z (l.sub hz)).J.natDegree+2*(b.row z (l.sub hz)).Δ.natDegree+12*(b.row z (l.sub hz)).D.n3) ≤
  1995*(4*(b.cross z y).natDegree+3*b.B.natDegree+5*r.l.natDegree+
   5*(b.row z (l.sub hz)).E.natDegree+4*(p.BB z).natDegree)+280436000:=by
 let a:=b.row z (l.sub hz)
 let T:=loc (Twin.triple49 a.D)
 let G:Finset F:=((a.J.map i).roots.toFinset ∪ (a.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>l.point49 hq hz hy dn U card sub same x)
 simp only [Finset.sum_add_distrib,←Finset.mul_sum] at fr
 have hs:U⊆l.V:=fun v h=>Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (sub h))
 have fl:=l.flux_sum49 U card hs G
 have jj:=vFull i a.J G (Finset.subset_union_left.trans Finset.subset_union_left)
 have dd:=vFull i a.Δ G (Finset.subset_union_right.trans Finset.subset_union_left)
 have tr:=vFull i T G Finset.subset_union_right
 unfold T at tr
 rw [Twin.triple_degree49] at tr
 have:=vSum i (b.cross z y) G
 have:=vSum i b.B G
 have:=vSum i r.l G
 have:=vSum i a.E G
 have:=vSum i (p.BB z) G
 unfold a at *
 omega
