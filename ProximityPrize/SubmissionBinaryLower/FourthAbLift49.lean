import ProximityPrize.SubmissionBinaryLower.FourthAbScale49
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
theorem pierce (hq:q=1∨q=2) {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
  (vy:y≠v) (vz:v≠z) (Q:K[X]) (ok:Q=p.FF z∨Q=p.dd g z)
  (m n:K[X]) (o:Orth g p m n):
  g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)∣b.cross z y*l.L v*Q*n∧g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)∣b.cross z y*l.L v*Q*m:=by
 have c (w:K) (h:w∈l.V):g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)∣(n+C (w^q)*m)*b.cross z w*Q:=by
  have e:=o.carry (l.sub hz) (l.sub h)
  rcases ok with rfl|rfl
  ·exact e.1
  ·exact e.2
 apply Mob47.two_points _ _ _ _ _ (Mob47.unit_diff hq vy)
 ·convert dvd_mul_of_dvd_right (c _ hy) (l.L v) using 1
  ring
 ·apply (Mob47.unit_diff hq vz).dvd_mul_left.mp
  convert dvd_mul_of_dvd_right (c _ hv) ((C (y^q)-C (z^q))*l.L y) using 1
  rw [l.cross_formula hz hy,l.cross_formula hz hv]
  ring
private theorem scaleMu51 (L u v a c:Fin 4→K[X]) (P:K[X]) (pc:∀j,P=L j*c j):
  (∏j,L j)*μ (fun _=>1) u v (fun j=>c j*a j)=
   P*μ L (fun j=>u j*L j) (fun j=>v j*L j) a:=by
 let A:=Matrix.of fun j:Fin 4=> ![c j*a j,1,u j,v j]
 let B:=Matrix.of fun j:Fin 4=> ![a j,L j,u j*L j,v j*L j]
 let C:Fin 4→K[X]:=![P,1,1,1]
 have prod : ∏j,C j=P:=by simp [C,Fin.prod_univ_succ]
 have e:(Matrix.of fun j k=>L j*A j k)=(Matrix.of fun j k=>C k*B j k):=by
  ext j k:1
  fin_cases k<;>simp [A,B,C,pc j]<;>ring
 have d:=congrArg Matrix.det e
 rw [Matrix.det_mul_column,Matrix.det_mul_row,prod] at d
 exact d
theorem orthScaled51 (w:Fin 4→K) (hw:∀j,w j∈l.V) (c:Fin 4→K[X])
  (P:K[X]) (pc:∀j,P=l.L (w j)^2*c j)
  (same:∀j k,(b.m (w j)).natDegree=(b.m (w k)).natDegree):
  let u:=fun j=>C ((w j)^q)^2
  let v:=fun j=>C ((w j)^q)^4
  let a:=fun j=>c j*b.m (w j)
  Orth g p (μ (fun _=>1) u v a) (μ (fun _=>1) u v (fun j=>C ((w j)^q)*a j)):=by
 intro u v a
 let L:=fun j=>l.L (w j)^2
 let a':=fun j=>C ((w j)^q)*a j
 let m:=μ (fun _=>1) u v a
 let n:=μ (fun _=>1) u v a'
 have hh:g.t∣m*g.h 0+n*g.h 1:=by
  refine μlin _ _ _ a a' (P*l.u0) (P*l.u1) (P*l.u2) _ _ _ g.tn ?_
  intro j
  rw [pc j]
  have d:=dvd_mul_of_dvd_left (l.second _ (hw j)) (c j)
  convert d using 1
  unfold a' a u v
  ring
 have e:=l.orth_std w hw same
 have dm:(∏j,L j)*m=P*l.m0 w (l.X2 w):=
  scaleMu51 L u v (P0 (b:=b) w) c P pc
 have dn:(∏j,L j)*n=P*l.m1 w (l.X2 w):=by
  have ea:a'=(fun j=>c j*P1 (b:=b) w j):=by
   ext j:1
   unfold a' a P1
   ring
  unfold n
  rw [ea]
  exact scaleMu51 L u v (P1 (b:=b) w) c P pc
 have ne:(∏j,L j)≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>pow_ne_zero _ (l.ln (hw j))
 change Orth g p m n
 refine ⟨hh,?_,?_⟩
 ·apply mul_left_cancel₀ ne
  rw [mul_zero,mul_add,←mul_assoc,←mul_assoc _ n,dm,dn,mul_assoc,mul_assoc,←mul_add,e.bb,mul_zero]
 ·apply mul_left_cancel₀ ne
  rw [mul_zero,mul_add,←mul_assoc,←mul_assoc _ n,dm,dn,mul_assoc,mul_assoc,←mul_add,e.ff,mul_zero]
theorem six (hq:q=1∨q=2) {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
  (vy:y≠v) (vz:v≠z) (Q:K[X]) (ok:Q=p.FF z∨Q=p.dd g z)
  (w:Fin 6→ K) (hw:∀j,w j∈l.V) (inj:Function.Injective w)
  (same:∀j k,(b.m (w j)).natDegree=(b.m (w k)).natDegree)
  (R:K[X]) (rv: ∀j,l.L (w j)^2∣l.L (w 0)^2*R):
  g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)∣b.cross z y*l.L v*b.m (w 0)*R*Q:=by
 let G:=b.cross z y*l.L v*Q
 choose c hc using rv
 have h0:c 0=R:=mul_left_cancel₀ (pow_ne_zero _ (l.ln (hw 0))) (hc 0).symm
 have e (k:Fin 4→Fin 6):=l.pierce hq hz hy hv vy vz Q ok _ _
  (l.orthScaled51 (fun j=>w (k j)) (fun j=>hw _) (fun j=>c (k j)) _ (fun j=>hc (k j))
   (fun j h=>same _ _))
 have s:=ab_six47 hq w inj (fun j=>c j*b.m (w j)) (fun _=>1) (g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)) G 1 (by simp)
  (fun _=>one_ne_zero)
  (fun k=>by simpa only [one_pow,mul_one,μ] using (e k).2)
  (fun k=>by simpa only [one_pow,mul_one,μ] using (e k).1)
 simp only [Six47.mass,one_pow,Finset.prod_const_one,mul_one,h0] at s
 convert s using 1
 unfold G
 ring
def e49 (y:K):=if hy:y∈l.V then (b.row y (l.sub hy)).E else 0
def flux49 (x:F) (w:K):ℤ:=4*v4 i x (l.L w)+2*v4 i x (l.e49 w)
theorem flux_nn (x:F) (w:K):0≤ l.flux49 x w:=by
 have:=vnn i x (l.L w)
 have:=vnn i x (l.e49 w)
 unfold flux49
 omega
theorem cheap49 (hq:q=1∨q=2) {z y:K} (hz:z∈l.V) (hy:y∈l.V)
  (dn:b.cross z y≠0) (U:Finset K) (card:U.card=2000) (sub:U⊆(l.V.erase z).erase y)
  (same:∀j∈U,∀k∈U,(b.m j).natDegree=(b.m k).natDegree)
  (x:F) (ht:0< v4 i x b.T):
  ∃A:K[X],A≠0∧g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)∣A*p.FF z∧g.t*loc (Twin.triple49 (b.row z (l.sub hz)).D)∣A*p.dd g z∧loc (Twin.triple49 (b.row z (l.sub hz)).D)∣A ∧
    1995*(4*v4 i x A)≤1995*(4*v4 i x (b.cross z y)+2*v4 i x b.B+2*v4 i x r.l)
     +∑w∈U,l.flux49 x w:=by
 obtain ⟨w,inj,su,lim,pay⟩:=choose_six49 U card (l.flux49 x) (fun y=>v4 i x (l.L y)) (l.flux_nn x)
 have hw (j:Fin 6):w j∈l.V:=Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (sub (su j)))
 have wy:y≠w 0:=(Finset.mem_erase.mp (sub (su 0))).1.symm
 have wz:w 0≠z:=(Finset.mem_erase.mp (Finset.mem_of_mem_erase (sub (su 0)))).1
 let L:=fun j=>l.L (w j)
 have n (j:Fin 6):L j≠0:=l.ln (hw j)
 obtain ⟨R,rn,rv,rd⟩:=scale49 i x L n lim
 have m0:=b.mn (l.sub (hw 0))
 have a0:=mul_ne_zero (mul_ne_zero dn (n 0)) m0
 have ph:=l.six hq hz hy (hw 0) wy wz
 have co (j k:Fin 6):=(same _ (su j) _ (su k))
 refine ⟨_,mul_ne_zero a0 rn,ph _ (Or.inl rfl) w hw inj co R rd,
   ph _ (Or.inr rfl) w hw inj co R rd,?_,?_⟩
 ·have a:=b.common54 (l.sub hz) (l.sub hz)
  have t:loc (Twin.triple49 (b.row z (l.sub hz)).D)∣b.cross z y:=
   dvd_sub (dvd_mul_of_dvd_left a.1 _) (dvd_mul_of_dvd_right a.2 _)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left t _) _) _
 rw [vmul i x a0 rn,vmul i x (mul_ne_zero dn (n 0)) m0,vmul i x dn (n 0),rv]
 have c1:=b.bv (w 0) (l.sub (hw 0)) x ht
 have m:=(b.row _ (l.sub (hw 0))).vmb i x
 rw [←b.me (l.sub (hw 0))] at m
 rw [flux49,e49,dite_eq_left (hw 0)] at pay
 unfold L at *
 omega
