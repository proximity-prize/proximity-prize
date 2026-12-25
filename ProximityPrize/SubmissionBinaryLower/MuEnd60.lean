import ProximityPrize.SubmissionBinaryLower.MuFour65
import ProximityPrize.SubmissionBinaryLower.MuTangent65
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} {s:f.Span47}
namespace Square
open B6407NativeLabelAssembly
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
namespace Batch
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
def van65 (w:Fin 4→K):Prop:=l.hit60 w (fun j=>C ((w j)^q)^4)=0
def good65 (U:Finset K):Prop:=∀w:Fin 4→K,(∀j,w j∈U)→l.van65 w
theorem orth_std (w:Fin 4→K) (hw:∀j,w j∈l.V)
 (same:l.van65 w):
 Orth g p (l.m0 w (l.X2 w)) (l.m1 w (l.X2 w)) g.t:=by
 have h:g.t∣l.m0 w (l.X2 w)*g.h 0+l.m1 w (l.X2 w)*g.h 1:=by
  refine μlin _ _ _ _ _ l.u0 l.u1 l.u2 _ _ _ _ g.tn ?_
  intro j;rw[←sq];exact l.second _ (hw j)
 have bb:l.m0 w (l.X2 w)*p.B 0+l.m1 w (l.X2 w)*p.B 1=0:=
  same
 refine ⟨h,bb,?_⟩
 apply mul_right_cancel₀ (b.row _ (l.sub (hw 0))).bb
 rw[zero_mul,Parts.BB,part]
 linear_combination (p.A 0+C ((w 0)^q)*p.A 1)*bb+
   (l.m0 w (l.X2 w)*C ((w 0)^q)-l.m1 w (l.X2 w))*p.pair_AB g 0 1
theorem scaleMask60 (w:Fin 4→K) (a:Fin 4→K[X]):
 μ (l.X0 w) (l.X1 w) (l.col60 w mask) a=l.L (w 3)^2*μ (l.X0 w) (l.X1 w) mask a:=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,l.X0 w j,l.X1 w j,mask j]
 have eq (c:Fin 4→K[X]):(R.updateCol 3 c).det=μ (l.X0 w) (l.X1 w) c a:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[←eq,←eq,show l.col60 w mask=l.L (w 3)^2 • mask by funext j;fin_cases j<;>simp[col60,mask],
   Matrix.det_updateCol_smul]
theorem interpolate3 (k:l.a1=0∧l.c1=0)
 {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
 (sy:(l.L z).natDegree=(l.L y).natDegree) (sv:(l.L z).natDegree=(l.L v).natDegree):
 Rz (b:=b) z*l.weight y v+Rz (b:=b) y*l.weight v z+Rz (b:=b) v*l.weight z y=0:=by
 let w:Fin 4→ K:=![z,y,v,z]
 have hw (j:Fin 4):w j∈l.V:=by fin_cases j<;>simp[w,hz,hy,hv]
 have md (j:Fin 4):(mask j).natDegree=0:=by fin_cases j<;>simp[mask]
 have zero:l.u2=0:=by simp[u2,k.1,k.2]
 have si:∀j,(l.L (w j)).natDegree=(l.L z).natDegree:=by
  intro j;fin_cases j<;>simp[w,←sy,←sv]
 let d:Fin 4→ℤ:=![4,4,4,0]
 have pr (k:Fin 4):∃j,w j=w k∧4≤d j:=by
  fin_cases k
  ·exact ⟨0,rfl,by decide⟩
  ·exact ⟨1,rfl,by decide⟩
  ·exact ⟨2,rfl,by decide⟩
  ·exact ⟨0,rfl,by decide⟩
 have wt:l.weights65 w d:=by
  refine ⟨by intro j;fin_cases j<;>decide,by decide,?_,.inl pr⟩
  intro k;obtain ⟨j,h,h1⟩:=pr k;exact ⟨j,h,by omega⟩
 have eq:=l.vanish65 w hw d wt (fun j t=>(si j).trans (si t).symm) mask md (by simp[zero])
 rw[hitEq60,scaleMask60] at eq
 have e:=(mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (l.ln (hw 3)))
 rw[minor] at e
 simp[X0,X1,w,Rz,weight,-map_pow] at e ⊢
 linear_combination e
theorem subset60 (hq:q=1∨q=2):
 ∃U⊆l.V,3000≤U.card∧(∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)∧l.good65 U:=by
 obtain ⟨U,u,bd⟩:=l.hasBand65
 obtain ⟨V,sv,sz,alt⟩:=l.resolve65 hq bd
 let M:=fun j=>(l.L j).natDegree-u
 obtain ⟨a,_,big⟩:∃a∈Finset.range 1001,2999<(V.filter fun j=>M j=a).card:=by
  by_contra! h
  have c:=Finset.sum_le_sum h
  rw[←Finset.card_eq_sum_card_fiberwise (s:=V) (t:=Finset.range 1001) (f:=M)
    (fun {j} hj=>Finset.mem_range.mpr (by have:=bd.2.2 _ (sv hj);unfold M;omega)),
    Finset.sum_const,Finset.card_range,smul_eq_mul] at c
  omega
 let W:=V.filter fun j=>M j=a
 have sw:W⊆V:=Finset.filter_subset ..
 have sub:V⊆l.V:=sv.trans bd.1
 have same (z:K) (hz:z∈W) (y:K) (hy:y∈W):(l.L z).natDegree=(l.L y).natDegree:=by
  have e:=(Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hy).2.symm
  have:=bd.2.2 _ (sv (sw hz))
  have:=bd.2.2 _ (sv (sw hy))
  unfold M at e;omega
 refine ⟨W,sw.trans sub,big,same,?_⟩
 intro w hw
 rcases alt with al|⟨G,M,N,a,d,c,fit⟩
 ·have wt:l.weights65 w (fun _=>3):=by
   refine ⟨fun _=>by norm_num,by decide,fun j=>⟨j,rfl,by norm_num⟩,.inr ?_⟩
   exact fun j k x=>al _ (sw (hw j)) _ (sw (hw k)) x
  exact l.vanish65 w (fun j=>sub (sw (hw j))) _ wt (fun j k=>same _ (hw j) _ (hw k))
    _ (by intro j;rw[natDegree_pow,natDegree_C,mul_zero]) (fun _=>rfl)
 exact l.fitHit65 sub hq fit (by omega) w (fun j=>sw (hw j))
theorem interpolation (hq:q=1∨q=2) (k:l.a1=0∧l.c1=0):
  ∃U⊆l.V,100≤U.card∧∃R X0p X1p:K[X],R≠0∧∀z∈U,R*(b.m z*p.BB z)=l.L z^2*(X0p+C (z^q)^2*X1p):=by
 obtain ⟨U,sub,sz,same,_⟩:=l.subset60 hq
 refine ⟨U,sub,by omega,?_⟩
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< U.card)
 have:=Finset.card_erase_of_mem hy
 obtain ⟨v,hv⟩:=Finset.card_pos.mp (by omega:0<(U.erase y).card)
 obtain ⟨ne,hv⟩:=Finset.mem_erase.mp hv
 have nz:l.weight y v≠0:=by
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (l.ln (sub hy))) (pow_ne_zero _ (l.ln (sub hv)))) ?_
  exact (zc47_unit hq ne).ne_zero
 let d:=b.m y*p.BB y*l.L v^2
 let e:=b.m v*p.BB v*l.L y^2
 refine ⟨l.weight y v,d*C (v^q)^2-e*C (y^q)^2,e-d,nz,?_⟩
 intro z hz
 have q0:=l.interpolate3 k (sub hz) (sub hy) (sub hv) (same _ hz _ hy) (same _ hz _ hv)
 unfold d e weight
 unfold Rz weight at q0
 linear_combination q0
