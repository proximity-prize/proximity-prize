import ProximityPrize.SubmissionBinaryLower.AbRank60
set_option linter.all false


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
namespace Measure
variable {t B j d o β m w k l v c z:ℤ} (h:Measure t B j d o β m w k l v)
 (hc:c+z≤k-l) (hn:0≤c)
 (unpaid:1000000*(k-l)+1189100*l-1098466*v-78933*z<287672000000)
include h hc hn unpaid
theorem six60 (mu:1000000*(k-l)+1175133*l-1103560*v-85519*z<285247000000)
 (bd:4*β+l≤k+m) :
  48*k+24*β+12*B+12*l+24*w+8*m+2*c<8*j+12*d+124*v+12582978:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
theorem five60 (tt:t≤702994) {W:ℤ} (wu:4*W+2097156+B≤2*t+4*k) :
  4*(3*111695+2*β+2*W)+5*B+4*l+8*w+3*m+2*c<2*j+4*d+33*v+2097152:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
theorem four60 (mu:1000000*(k-l)+1175133*l-1103560*v-85519*z<285247000000) (bd:4*β+l≤k+m) :
  16*k+8*β+2*B+3*l+4*w+3*m+2*c<2*j+4*d+35*v+4194326:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end Measure
namespace Cut60
structure Info (j d B l e yy:ℤ):Prop where
 nn:0≤d∧0≤B∧0≤l∧0≤yy
 high:3*yy≤e
 bonus:0<yy→yy=1∧4≤B∧(e%2=1→5≤B+l)
 even:j%2=0
 odd:e%2=1→1≤B+l
variable {j d B l e yy D:ℤ} (h:Info j d B l e yy)
include h
theorem six (low: j≤1+e → 6*d+27*yy≤4*D+3*B)
 (hi:1+e<j → 4*d+2*j+11*yy≤2*D+B+3*l+2*e) :
  8*j+12*d+76*yy≤8*D+12*B+12*l+8*e:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hx:j≤1+e
 ·have a:=low hx
  by_cases hY:0<yy
  ·obtain ⟨_,_,bo⟩:=p hY
   by_cases he:e%2=1
   ·have:=bo he;omega
   omega
  by_cases he:e%2=1
  ·have odd:=hx1 he
   by_cases hb:B=1
   ·have : 6*d≤4*D+2:=by omega
    omega
   omega
  omega
 have:=hi (by omega)
 by_cases hY:0<yy
 ·obtain ⟨_,_,_⟩:=p hY;omega
 omega
theorem four (low:j≤1+e→4*d+18*yy≤4*D+2*B)
 (hi:1+e<j → 4*d+2*j+13*yy≤4*D+B+3*l+2*e):
  2*j+4*d+33*yy≤4*D+5*B+4*l+3*e:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hx:j≤1+e
 ·have:=low hx
  by_cases hY:0<yy
  ·obtain ⟨_,_,bo⟩:=p hY
   by_cases he:e%2=1
   ·have:=bo he;omega
   omega
  by_cases he:e%2=1
  ·have:=hx1 he;omega
  omega
 have:=hi (by omega)
 by_cases hY:0<yy
 ·obtain ⟨_,_,bo⟩:=p hY
  by_cases he:e=3
  ·have:=bo (by omega);omega
  omega
 omega
theorem four66 (low:j≤1+e→4*d+18*yy≤4*D+2*B)
 (odd:e%2=1→yy=0→4*d+2≤4*D+2*B)
 (hi:1+e<j→4*d+2*j+12*yy≤4*D+B+3*l+2*e):
  2*j+4*d+19*yy≤4*D+2*B+3*l+3*e:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,_⟩:=h
 by_cases hx:j≤1+e
 ·have:=low hx
  by_cases hY:0<yy
  ·obtain ⟨_,_,_⟩:=p hY;omega
  by_cases he:e%2=1
  ·have:=odd he (by omega);omega
  omega
 have:=hi (by omega)
 by_cases hY:0<yy
 ·obtain ⟨_,_,_⟩:=p hY;omega
 omega

end Cut60
namespace Measure
theorem bill60 {t B j d o β m w k l v c z:ℤ} (h:Measure t B j d o β m w k l v)
 (hc:c+z≤k-l) (hn:0≤c)
 (unpaid:1000000*(k-l)+1189100*l-1098466*v-78933*z<287672000000)
 (bd:4*β+l≤k+m) (bound:4*v+2*t+2097156+B≤10*k+4*l):
 8*k+4*β+3*B+5*l+4*m+4*w+4000<2*j+2*d+27*v+2097163:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end Measure
namespace AbRow
variable {z:K} (y:AbRow g p z) (i:K→+*F) (x:F)
theorem high60 (hi:1+v4 i x y.E<v4 i x y.J) {m:ℤ}
 (fm:At4 i x (p.FF z) m) (dm:At4 i x (p.dd g z) m):
  4*v4 i x y.Δ+2*v4 i x y.J ≤
  4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+3*v4 i x r.l+2*v4 i x y.E:=by
 have hv:=vnode i x
 obtain ⟨hn,hc⟩:=y.hcharge i x (by omega)
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at e
 have u:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.jet g z]
  exact (fm.pow 4).add (((a40 i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=u (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[vmul i x (pow_ne_zero 2 g.tn) n,vpow i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*max 0 (v4 i x g.t-m)
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=vdvd i x n e
  rw[vpow i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((a40 i x r.l).mul ab).weaken (by omega)).add
    (((a40 i x _).mul v).weaken (by unfold L;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn))
 rw[vmul i x (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn),vmul i x n y.b_ne,vpow i x hn] at b
 unfold L at b
 omega
theorem high64 (hi:1+v4 i x y.E<v4 i x y.J) {M:K[X]} (mn:M≠0)
 (fd:g.t∣M*p.FF z) (dd:g.t∣M*p.dd g z)
 (reserve:v4 i x (loc (Twin.triple49 y.D))≤v4 i x M)
:
  2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (Twin.triple49 y.D))≤
   4*v4 i x M+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 -- Keep one order from a at each triple site. The other summand
 -- has four spare orders there since M vanishes as well.
 let m:=v4 i x g.t-v4 i x M
 have fm:At4 i x (p.FF z) m:=by
  intro n
  have h:=vdvd i x (mul_ne_zero mn n) fd
  rw[vmul i x mn n] at h
  unfold m;omega
 have dm:At4 i x (p.dd g z) m:=by
  intro n
  have h:=vdvd i x (mul_ne_zero mn n) dd
  rw[vmul i x mn n] at h
  unfold m;omega
 let u:=v4 i x (loc (Twin.triple49 y.D))
 have un:0≤u:=vnn ..
 have aa:At4 i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  ·have h:=(y.w.v_bound49 i x pos).1
   have e:=(Twin.vtriple49 i x pos).2
   rw[y.a];unfold u;omega
  have:=vnn i x (f.a z);omega
 change u≤_ at reserve
 have hv:=vnode i x
 obtain ⟨hn,hc⟩:=y.hcharge i x (by omega)
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at e
 have pow64:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.jet g z]
  exact (fm.pow 4).add (((a40 i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=pow64 (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[vmul i x (pow_ne_zero 2 g.tn) n,vpow i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*v4 i x M+u
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=vdvd i x n e
  rw[vpow i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((a40 i x r.l).mul ab).weaken (by omega)).add
    ((aa.mul v).weaken (by unfold L m;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn))
 rw[vmul i x (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn),vmul i x n y.b_ne,vpow i x hn] at b
 unfold L at b
 unfold u at *
 omega
-- The pivot construction supplies a local order instead of a polynomial.
theorem high67 (hi:1+v4 i x y.E<v4 i x y.J) {m:ℤ}
 (fm:At4 i x (p.FF z) m) (dm:At4 i x (p.dd g z) m)
 (reserve:v4 i x (loc (Twin.triple49 y.D))≤max 0 (v4 i x g.t-m)):
  2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (Twin.triple49 y.D))≤
   4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 let u:=v4 i x (loc (Twin.triple49 y.D))
 have un:0≤u:=vnn ..
 have aa:At4 i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  ·have h:=(y.w.v_bound49 i x pos).1
   have e:=(Twin.vtriple49 i x pos).2
   rw[y.a];unfold u;omega
  have:=vnn i x (f.a z);omega
 change u≤_ at reserve
 have hv:=vnode i x
 obtain ⟨hn,hc⟩:=y.hcharge i x (by omega)
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at e
 have pow64:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.jet g z]
  exact (fm.pow 4).add (((a40 i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=pow64 (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[vmul i x (pow_ne_zero 2 g.tn) n,vpow i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*(max 0 (v4 i x g.t-m))+u
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=vdvd i x n e
  rw[vpow i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((a40 i x r.l).mul ab).weaken (by omega)).add
    ((aa.mul v).weaken (by unfold L;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn))
 rw[vmul i x (mul_ne_zero n y.b_ne) (pow_ne_zero 2 hn),vmul i x n y.b_ne,vpow i x hn] at b
 unfold L at b
 unfold u at *
 omega
theorem moving65 (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0)
 {D:ℤ} (row:min (v4 i x y.A) (v4 i x y.β)≤D):
 12*v4 i x y.Δ+8*v4 i x y.J≤24*v4 i x (p.FF z)+8*v4 i x y.E+8*D+2*v4 i x (Twin.core47 (f.a z)):=by
 have dn:0≤D:=by have:=vnn i x y.A;have:=vnn i x y.β;omega
 by_cases d:0<v4 i x y.Δ
 case neg=>have h:=y.vj i x;have:=vnn i x y.E;have:=vnn i x (p.FF z);have:=vnn i x (Twin.core47 (f.a z));omega
 have d2:0< v4 i x (delta y.σ):=by rw[←y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
 have an:=f.an z y.hz
 have cr:v4 i x (f.a z)-1≤v4 i x (Twin.core47 (f.a z)):=by
  apply (show At4 i x (Twin.core47 (f.a z)) (v4 i x (f.a z)-1) from ?_) (cgne an)
  obtain ⟨g₁,g₂,h₁⟩:=cgbez53 (f.a z)
  rw[h₁]
  apply At4.add
  ·apply At4.weaken ((a4 i x (f.a z)).mul (a40 i x _))
   omega
  apply At4.weaken ((a4 i x (f.a z)).deriv.mul (a40 i x _))
  omega
 have cn:=vnn i x (Twin.core47 (f.a z))
 have bound:v4 i x y.J+v4 i x y.σ.R≤v4 i x y.E:=by
  have h:At4 i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply At4.add
   ·apply At4.weaken ((a4 i x y.σ.R).mul (a40 i x g.t))
    omega
   apply At4.weaken ((a4 i x (delta y.σ)).mul (a40 i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN)
  rw[vmul i x (mul_ne_zero g.tn y.en) ndomN,vmul i x g.tn y.en] at b
  omega
 have a:=y.va i x
 have nn:=vnn i x y.σ.R
 have mn:=vnn i x y.m
 have vn:=vnn i x (f.a z)
 have ee:=vnn i x y.E
 have m:=y.vmb i x
 have bl:=vnn i x (f.b z)
 have ll:=vnn i x r.l
 have ev:=y.j_even i x
 have ar:=vparity i x y.σ d2
 rw[←y.a] at ar
 have ce:v4 i x (Twin.core47 (f.a z))%2=0:=by
  obtain ⟨H,e⟩:=(derivative_eq_zero_iff_sq _).mp (Twin.core47_flat (f.a z))
  have hn:H≠0:=by intro t;have h:=cgne an;rw[e,t,sq,zero_mul] at h;contradiction
  rw[e,vpow i x hn]
  omega
 have mn2:=pow_ne_zero 2 ndomN
 have ff:=pow_ne_zero 4 fn
 have dv:=vdvd i x (mul_ne_zero (mul_ne_zero an rn) (mul_ne_zero mn2 ff)) y.move_div
 rw[←y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an rn) (mul_ne_zero mn2 ff),
   vmul i x an rn,vmul i x mn2 ff,vpow i x fn,vpow i x ndomN] at dv
 -- Both fourth powers contain the entire product a E up to one
 -- derivative. The selected determinant row retains this common order.
 have common:v4 i x (f.a z)+v4 i x y.E-1≤4*D:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,E,β,←y.w.js,y.c.jj,←pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[←bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[vpow i x y.bn] at vb
  have u:y.A^4=Ndom.derivative*f.a z*y.E+Ndom*y.β^4:=by
   rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have va0:At4 i x (y.A^4) (v4 i x (f.a z)+v4 i x y.E-1):=by
   rw[u]
   exact At4.add ((((a40 i x Ndom.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken (by omega))
     (((a40 i x _).mul vb0).weaken (by omega))
  have va:=va0 (pow_ne_zero _ y.an)
  rw[vpow i x y.an] at va
  omega
 by_cases zr:v4 i x y.σ.R=0
 ·have parity:2*v4 i x y.Δ≤4*v4 i x (p.FF z)+v4 i x (Twin.core47 (f.a z)):=by omega
  by_cases sm:v4 i x (f.a z)≤1
  ·omega
  by_cases two:v4 i x (f.a z)≤3 <;> omega
 omega
theorem moving60 (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0)
 {D:ℤ} (row:min (v4 i x y.A) (v4 i x y.β)≤D)
 (pos:0<v4 i x (p.BB z)) (ab:v4 i x y.A≤v4 i x y.β):
  4*v4 i x y.Δ+2*v4 i x y.J≤3*v4 i x y.E+4*v4 i x (p.BB z)+4*D:=by
 have nn:=C_ne_zero.mpr y.w.mn
 have ag:=f.an z y.hz
 have aeq:=y.aeq
 rw[y.w.md] at aeq
 have h:=vtri i x (mul_ne_zero (mul_ne_zero nn ag) y.en)
  (pow_ne_zero 4 y.an) (mul_ne_zero ndomN (pow_ne_zero 4 y.bn)) aeq
 rw[vpow i x y.an,vmul i x ndomN (pow_ne_zero 4 y.bn),vpow i x y.bn,
  vmul i x (mul_ne_zero nn ag) y.en,vmul i x nn ag,vconst] at h
 have v:=y.vqa i x
 rw[←y.qeq,vpow i x y.qn] at v
 have d:=vdvd i x y.qn y.qd
 have n:=y.vmb i x
 have j:=y.vj i x
 have a:=y.va i x
 have nn0:=vnn i x (f.a z)
 have ll:=vnn i x r.l
 omega
end AbRow
namespace Batch
variable (b:Batch g p i) {z:K} (hz0:z∈b.W)
include hz0
theorem info60 (x:F) (ht:0<v4 i x b.T):
  Cut60.Info (v4 i x (b.row z hz0).J) (v4 i x (b.row z hz0).Δ) (v4 i x b.B)
  (v4 i x r.l) (v4 i x (b.row z hz0).E) (v4 i x (loc (Twin.triple49 (b.row z hz0).D))):=by
 have h:=b.bv z hz0 x ht
 refine ⟨⟨vnn ..,vnn ..,vnn ..,vnn ..⟩,(b.triple_score50 hz0 x).2,?_,(b.row _ _).j_even i x,?_⟩
 ·intro a
  obtain ⟨m,k⟩:=b.triple_b52 hz0 x ht a
  have bo:=b.extra60 z hz0 x ht
  have yo:=(Twin.vtriple49 i x a).2
  have ev:=(b.row z hz0).vmb i x
  have ll:=vnn i x r.l
  exact ⟨yo,by omega,fun _=>by omega⟩
 ·intro m
  have e:=(b.row z hz0).vmb i x
  have n:=vnn i x (f.b z)
  have l:=vnn i x r.l
  omega
end Batch
namespace Batch
variable (b:Batch g p i) {z:K}
def Ready60 (z:K):Prop:=∀x:F,v4 i x b.T=0→0<v4 i x (p.FF z)→v4 i x (b.A z)≤v4 i x (b.β z)
theorem external60 (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0):
 v4 i x Ndom=0∧v4 i x g.t=0∧v4 i x (loc (Twin.triple49 (b.row z hz).D))=0 ∧
 v4 i x (p.FF z)≤v4 i x (p.BB z):=by
 have n:=p.fn g _ b.hy
 have f0:=vnn i x (p.FF b.y)
 have t:=vnn i x g.t
 have u:=vnn i x Ndom
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn] at ht
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have e:=vdvd i x (mul_ne_zero n (b.row z hz).bb) dv
 rw[vmul i x n (b.row z hz).bb] at e
 have h:=(b.triple_score50 hz x).1
 have m:=vnn i x (loc (Twin.triple49 (b.row z hz).D))
 omega
-- The same b valuation makes the parities of E agree throughout the family.
theorem detOdd66 (w:Fin 4→K) (hw:∀j,w j∈b.W)
 (dn:(b.mat w b.A).det≠0) (hz:z∈b.W) (x:F) (h:0<v4 i x b.T)
 (odd:v4 i x (b.row z hz).E%2=1)
 (_tr:v4 i x (loc (Twin.triple49 (b.row z hz).D))=0):
 4*v4 i x (b.row z hz).Δ+2≤4*v4 i x (b.mat w b.A).det+2*v4 i x b.B:=by
 let y:=b.row z hz
 let n:ℤ:=(2*v4 i x y.Δ+1-v4 i x b.B+3)/4
 have cap (j:Fin 4):2*v4 i x y.Δ+1≤4*v4 i x (b.A (w j))+v4 i x b.B:=by
  have a:=(b.row _ (hw j)).vqa i x
  rw[←b.ae (hw j)] at a
  have vz:=y.vmb i x
  have v:=(b.row _ (hw j)).vmb i x
  have he:=vnn i x (b.row _ (hw j)).E
  have hl:=vnn i x r.l
  have d:=vdvd i x y.qn y.qd
  obtain ⟨s1,s2⟩:=b.same z hz _ (hw j) x h
  rw[←y.qeq,vpow i x y.qn] at s2
  have bound:=b.bv _ (hw j) x h
  change v4 i x y.E%2=1 at odd
  omega
 have c (j:Fin 4):At4 i x (b.A (w j)) n:=by
  have:=cap j
  exact (a4 _ _ _).weaken (by unfold n;omega)
 have e:=detA (i:=i) x (b.mat w b.A) n 0 c
  (fun j=> ((a40 i x (C ((w j)^q))).mul (c j)).weaken (by omega))
  (fun j=>a40 i x (b.β (w j)))
  (fun j=>a40 i x (C ((w j)^q)*b.β (w j))) dn
 unfold n y at e;omega

theorem row66 {n:ℕ} (R:Matrix (Fin n) (Fin n) K[X]) (a:Fin n) {q₀:ℤ}
 (x:F) (e:∀j,At4 i x (R a j) q₀):At4 i x R.det q₀:=by
 rw[Matrix.det_apply']
 apply Batch.sumA
 intro σ _
 let c:Fin n→ℤ:=fun j=>if j=a then q₀ else 0
 have h:=Order60.prodA (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>c (σ j))
  (by
   intro j _
   unfold c
   split
   ·rename_i h;rw[h];exact e j
   exact a40 i x (R (σ j) j))
 rw[Equiv.sum_comp σ] at h
 simp only[c,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
 simpa only[zero_add] using (a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul h

theorem select4_66 (w:Fin 4→K) (dn:(b.mat w b.A).det≠0) (hz:z∈b.W)
 (x:F) (idx:Fin 4) (he:w idx=z):
 min (v4 i x (b.row z hz).A) (v4 i x (b.row z hz).β)≤v4 i x (b.mat w b.A).det:=by
 rw[←b.ae hz,←b.βe hz]
 apply row66 (b.mat w b.A) idx x _ dn
 intro j
 fin_cases j<;>simp[mat,he,-map_pow]
 ·exact (a4 i x (b.A z)).weaken (min_le_left ..)
 ·exact ((a40 i x (C (z^q))).mul (a4 i x (b.A z))).weaken (by omega)
 ·exact (a4 i x (b.β z)).weaken (min_le_right ..)
 ·exact ((a40 i x (C (z^q))).mul (a4 i x (b.β z))).weaken (by omega)

theorem point4 (hz:z∈b.W) (ready:b.Ready60 z)
 (w:Fin 4→K) (hw:∀j,w j∈b.W) (hit:∃j,w j=z) (dn:(b.mat w b.A).det≠0) (x:F):
 let y:=b.row z hz
 2*v4 i x y.J+4*v4 i x y.Δ+19*v4 i x (loc (Twin.triple49 y.D))≤
 4*v4 i x (b.mat w b.A).det+2*v4 i x b.B+3*v4 i x r.l+3*v4 i x y.E+4*v4 i x (p.BB z)+
  2*v4 i x (Twin.core47 (f.a z)):=by
 intro y
 have cg:=vnn i x (Twin.core47 (f.a z))
 have e:=vnn i x y.E
 have wb:=vnn i x (p.BB z)
 have a:=vnn i x (b.mat w b.A).det
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 have B:=vnn i x b.B
 by_cases h:0<v4 i x b.T
 ·have pay:2*v4 i x y.J+4*v4 i x y.Δ+19*v4 i x (loc (Twin.triple49 y.D))≤
   4*v4 i x (b.mat w b.A).det+2*v4 i x b.B+3*v4 i x r.l+3*v4 i x y.E:=by
   apply Cut60.four66 (b.info60 hz x h)
   ·exact fun _=>b.det_v w hw dn hz x h
   ·exact fun odd tt=>b.detOdd66 w hw dn hz x h odd tt
   intro hi
   change 1+v4 i x y.E<v4 i x y.J at hi
   have N:=vnode i x
   have bv:=b.bv z hz x h
   have tr:=vnn i x (loc (Twin.triple49 y.D))
   have high:v4 i x Ndom+v4 i x y.E<v4 i x y.J:=by clear * - N hi;omega
   by_cases tt:0<v4 i x (loc (Twin.triple49 y.D))
   ·obtain ⟨L,n,eq,fd,dd⟩:=b.triple_det51 w hw dn hz x tt
    have hh:=y.high i x high n fd dd
    have tu:=(Twin.vtriple49 i x tt).2
    unfold y at *
    clear * - bv hh tu eq;omega
   obtain ⟨fd,dd⟩:=b.det_clear w hw z
   have hh:=y.high i x high dn fd dd
   unfold y at *
   clear * - bv tr tt hh;omega
  omega
 have t0:v4 i x b.T=0:=by omega
 obtain ⟨nm,nt,tr,hf⟩:=b.external60 hz x t0
 change v4 i x (loc (Twin.triple49 y.D))=0 at tr
 by_cases ff:0<v4 i x (p.FF z)
 ·have ab:=ready x t0 ff
  rw[b.ae hz,b.βe hz] at ab
  obtain ⟨idx,he⟩:=hit
  have row:=b.select4_66 w dn hz x idx he
  have h1:=y.moving60 i x nt nm row (lt_of_lt_of_le ff hf) ab
  omega
 have h1:=y.moving i x nt nm (p.fn g _ y.hz)
 omega
theorem cheap60 (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 let c:ℤ:=(Twin.core47 (f.a z)).natDegree
 c+d≤(b.κ:ℤ)-r.l.natDegree ∧
 1000000*((b.κ:ℤ)-r.l.natDegree)+1189100*(r.l.natDegree:ℤ)-1098466*(y.D.n3:ℤ)-78933*d<287672000000:=by
 intro y d c
 have un:=y.unpaid
 unfold FourthRow47 at un
 have core:=Twin.deggcd47 _ y.D.g2_ne_zero
 have ca:=(degABC y.D).1
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
 have lo:=y.D.hWF_lo
 unfold cost at ca same
 norm_num[wY] at lo ca same
 unfold c d
 rw[y.a]
 omega
theorem cheap63 (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 (b.κ:ℤ)-r.l.natDegree-d+2097166+8*y.D.n3≤7*(b.κ:ℤ)+r.l.natDegree ∧
 1000000*((b.κ:ℤ)-r.l.natDegree)+1175133*(r.l.natDegree:ℤ)-1103560*(y.D.n3:ℤ)-85519*d<285247000000:=by
 intro y d
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
 have lo:=y.D.hWF_lo
 unfold cost at same
 norm_num[wY] at lo same
 unfold d
 constructor
 ·have ev:=y.w.even60
  have eq63:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  omega
 by_contra h
 apply y.nop63
 unfold CrossObjective6430
 iterate 9 right
 left
 iterate 6 right
 left
 have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional y.D)
 omega
theorem cheap64 (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 (b.κ:ℤ)-r.l.natDegree-d+2097166+8*y.D.n3≤7*(b.κ:ℤ)+r.l.natDegree ∧
 1000000*((b.κ:ℤ)-r.l.natDegree)+1146645*(r.l.natDegree:ℤ)-1113552*(y.D.n3:ℤ)-96480*d<282024000000:=by
 intro y d
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
 have lo:=y.D.hWF_lo
 unfold cost at same
 norm_num[wY] at lo same
 unfold d
 constructor
 ·have ev:=y.w.even60
  have eq63:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  omega
 by_contra h
 apply y.nop63
 unfold CrossObjective6430
 iterate 9 right
 left
 iterate 8 right
 have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional y.D)
 omega
theorem det_bound60 (w:Fin 4→ K) (hw:∀j,w j∈b.W) {z:K} (hz:z∈b.W)
  (maxb:∀j,(b.β (w j)).natDegree≤(b.β z).natDegree) :
  4*(b.mat w b.A).det.natDegree+4194326+16*(b.row z hz).D.n3≤16*b.κ+8*(b.β z).natDegree:=by
 obtain ⟨j,_,ge⟩:=Finset.exists_max_image Finset.univ (fun j=>(b.u (w j)).natDegree) Finset.univ_nonempty
 have cap:=b.det_max54 w hw _ _ (fun u=>ge u (Finset.mem_univ u)) (maxb)
 have h:=(b.row _ (hw j)).uprice54 b.k
 have eq:(b.row _ (hw j)).D.n3=(b.row z hz).D.n3:=by
  unfold KerD45Data.n3
  rw[b.orders _ (hw j) z hz]
 rw[eq,b.sameκ _ (hw j),←b.ue (hw j)] at h
 clear * - cap h
 omega
theorem four_zero {U:Finset K} (hU:U⊆b.W) (ready:∀z∈U,b.Ready60 z)
 (w:Fin 4→K) (hw:∀j,w j∈U):(b.mat w b.u).det=0:=by
 have ww:=fun j=>hU (hw j)
 rw[b.shear w ww]
 by_contra dn
 obtain ⟨idx,_,maxb⟩:=Finset.exists_max_image Finset.univ (fun j=>(b.β (w j)).natDegree) Finset.univ_nonempty
 let z:=w idx
 have hz:z∈U:=hw idx
 let y:=b.row z (hU hz)
 let T:=loc (Twin.triple49 y.D)
 let G:Finset F:=((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.point4 (hU hz) (ready z hz) w ww ⟨idx,rfl⟩ dn x)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans Finset.subset_union_left)
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans Finset.subset_union_left)
 have tr:=vFull i T G Finset.subset_union_right
 unfold T at tr
 rw[Twin.triple_degree49] at tr
 have vg:=vSum i (b.mat w b.A).det G
 have vb:=vSum i b.B G
 have vl:=vSum i r.l G
 have ve:=vSum i y.E G
 have vw:=vSum i (p.BB z) G
 have vc:=vSum i (Twin.core47 (f.a z)) G
 have bound:=b.det_bound60 w ww (hU hz) (fun j=>maxb j (Finset.mem_univ _))
 have localbd:4*(b.β z).natDegree+r.l.natDegree≤b.κ+y.E.natDegree:=by
  rw[b.βe (hU hz)]
  change 4*y.β.natDegree+_≤_
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,AbRow.E,AbRow.β,←y.w.js,y.c.jj,←pow_mul]
  have bd:=natDegree_derivative_le (f.a z*y.E)
  rw[←bp,natDegree_pow] at bd
  have deg:=(degABC y.D).1
  rw[←y.a] at deg
  have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z (hU hz)
  have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
  omega
 have pay:=(b.meas z (hU hz)).four60 (b.cheap60 (hU hz)).1 (by positivity) (b.cheap60 (hU hz)).2 (b.cheap63 (hU hz)).2 (by unfold y at localbd;omega)
 unfold y at *
 omega
end Batch
section
open Order60
namespace Batch
variable (b:Batch g p i) {z:K}
section
def real60 (a:Fin 6) (d:Bool):Prop:=a≠5∨d=false
def Shape (R:Six) (d:Bool):Prop:=∀j,real60 j d→∃z∈b.W,R j=pt (b.A z) (b.β z) (C (z^q))
theorem amounts60 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.triple49 y.D))
 ∃n:ℤ,u≤n∧2*v4 i x y.Δ+5*u≤4*n+v4 i x b.B ∧
  ∀z∈b.W,At4 i x (b.A z) n∧At4 i x (b.β z) u:=by
 intro y u
 let n:=max u ((2*v4 i x y.Δ+5*u-v4 i x b.B+3)/4)
 refine ⟨n,le_max_left ..,by unfold n;omega,?_⟩
 intro w hw
 have e:=b.inside52 hz hw x ht
 change 2*v4 i x y.Δ+5*u≤_ at e
 by_cases t:0<u
 ·have h:=b.triple_row53 hz hw x t
  have:= (Twin.vtriple49 i x t).2
  change u=1 at this
  constructor<;>intro nz<;>unfold n at *<;>omega
 have a:=vnn i x (b.A w)
 have b1:=vnn i x (b.β w)
 constructor<;>intro nz<;>unfold n at *<;>omega
theorem low60 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {d:Bool} {R:Six} (fit:b.Shape R d) (dn:R.det≠0):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.triple49 y.D))
 5*u≤v4 i x R.det ∧
 (d=false→6*v4 i x y.Δ+27*u≤4*v4 i x R.det+3*v4 i x b.B) ∧
 4*v4 i x y.Δ+18*u≤4*v4 i x R.det+2*v4 i x b.B:=by
 intro y u
 obtain ⟨n,un,c,e⟩:=b.amounts60 hz x ht
 change u≤n at un
 change 2*v4 i x y.Δ+5*u≤_ at c
 have u0:0≤u:=vnn ..
 let a:Fin 6→ℤ:=fun j=>if j=5 then -(if d then n else 0) else 0
 have ge:∀j k,At4 i x (R j k) ((if k.val<3 then n else u)+a j):=by
  intro j k
  by_cases h:real60 j d
  ·obtain ⟨w,hw,rw0⟩:=fit j h
   have e0:a j=0:=by unfold a;unfold real60 at h;rcases h with h|h<;>simp[h]
   rw[rw0,e0,add_zero]
   exact pte x _ (e _ hw).1 (e _ hw).2 k
  apply (a40 i x _).weaken
  simp[a,real60] at h ⊢
  simp[h.1,h.2]
  split<;>omega
 have t:=pos6 R x n u a ge dn
 rw[show (∑j,a j)= -(if d then n else 0) by simp[a]] at t
 cases d<;>simp at t ⊢<;>omega
def dual60 (g:s.Square) (p:Parts (s:=s) r):Fin 4→K[X]:=
 ![g.h 0+p.B 0,g.h 1+p.B 1,p.A 0,p.A 1]
theorem due60 {z:K} (hz:z∈b.W):
 let R:=pt (b.A z) (b.β z) (C (z^q))
 g.t∣(R ⬝ᵥ left6 (dual60 g p))∧g.t∣(R ⬝ᵥ right6 (dual60 g p)):=by
 intro R
 have t:=(b.row z hz).first.1
 rw[←b.ae hz,←b.βe hz] at t
 constructor
 ·convert t using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,left6,dual60,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
 ·convert dvd_mul_of_dvd_left t (C (z^q)) using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,right6,dual60,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
theorem pos_dual60 (hz:z∈b.W) (x:F):
  ∃j:Fin 4,dual60 g p j≠0∧∀k,At4 i x (dual60 g p k) (v4 i x (dual60 g p j)):=by
 let V:=(Finset.univ.filter fun j=>dual60 g p j≠0)
 have ne:V.Nonempty:=by
  by_contra n
  have e (j:Fin 4):dual60 g p j=0:=by
   by_contra h
   exact n ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have a:p.A 0=0:=e 2
  have c:p.A 1=0:=e 3
  exact p.fn g z (b.sub hz) (by simp[Parts.FF,part,a,c])
 obtain ⟨j,hj,mi⟩:=Finset.exists_min_image V (fun j=>v4 i x (dual60 g p j)) ne
 exact ⟨j,(Finset.mem_filter.mp hj).2,fun k h=>mi _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
theorem hi60 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {d:Bool} {R:Six} (fit:b.Shape R d) (dn:R.det≠0)
 (hi:1+v4 i x (b.row z hz).E<v4 i x (b.row z hz).J):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.triple49 y.D))
 let v:=4*v4 i x y.Δ+2*v4 i x y.J
 let e:=v4 i x b.B+3*v4 i x r.l+2*v4 i x y.E
 (d=false→v+11*u≤2*v4 i x R.det+e)∧v+13*u≤4*v4 i x R.det+e:=by
 intro y u v e
 obtain ⟨j,nj,lo⟩:=b.pos_dual60 hz x
 let c:=dual60 g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:At4 i x (p.FF z) m:=by
  exact (lo 2).add (((a40 i x (C (z^q))).mul (lo 3)).weaken (by change m≤0+m;omega))
 have d0:At4 i x (p.dd g z) m:=by
  rw[show p.dd g z=c 0+C (z^q)*c 1 by
   simp[c,dual60,Parts.dd,Square.hz,Parts.BB,part];ring]
  exact (lo 0).add (((a40 i x (C (z^q))).mul (lo 1)).weaken (by change m≤0+m;omega))
 -- At a triple site two powers paid for in the common divisor are
 -- available in addition to the pointwise order of the row.
 have cost:v+2*u≤4*h+e:=by
  have bv:=b.extra60 z hz x ht
  have t:=y.high60 i x hi f0 d0
  unfold v h e u
  unfold y at *
  clear * - bv t
  omega
 have low:= (b.low60 hz x ht fit dn).1
 change 5*u≤_ at low
 have u0:0≤u:=vnn ..
 have u1:u≤1:=by
  by_cases pos:0<u
  ·exact (Twin.vtriple49 i x pos).2.le
  omega
 by_cases small:h<u
 ·have ds:d=false→6*u≤v4 i x R.det:=by
   intro d0
   obtain ⟨n,un,_,rows⟩:=b.amounts60 hz x ht
   change u≤n at un
   have p0:=pos6 R x n u (fun _=>0) (i:=i) (by
    intro j k
    obtain ⟨w,hw,eq⟩:=fit j (.inr d0)
    rw[eq,add_zero]
    exact pte x _ (rows _ hw).1 (rows _ hw).2 k) dn
   simp at p0;omega
  constructor
  ·intro hd;have:=ds hd;omega
  omega
 have cost67:v+3*u≤4*h+e:=by
  have bv:=b.extra60 z hz x ht
  have t:=y.high67 i x hi f0 d0 (le_of_not_gt small)
  unfold v h e u
  unfold y at *
  clear * - bv t
  omega
 let δ:=if d then h else 0
 have hn:0≤h:=le_max_left ..
 have ok:∀a,At4 i x (R a ⬝ᵥ left6 c) (h+m-(if a=5 then δ else 0)) ∧
   At4 i x (R a ⬝ᵥ right6 c) (h+m-(if a=5 then δ else 0)):=by
  intro a
  have e0:=atLR (i:=i) x c lo (R a)
  by_cases ar:real60 a d
  ·obtain ⟨w,hw,k⟩:=fit a ar
   rw[k] at e0 ⊢
   obtain ⟨p1,p2⟩:=b.due60 hw
   have t0:0≤ if a=5 then δ else 0:=by unfold δ;split_ifs<;>omega
   constructor
   ·intro ne
    have l:m≤_:=e0.1 ne
    have a:=vdvd i x ne p1
    unfold h;omega
   intro ne
   have l:m≤_:=e0.2 ne
   have a:=vdvd i x ne p2
   unfold h;omega
  simp[real60] at ar
  rw[if_pos ar.1,show δ=h by simp[δ,ar.2],add_sub_cancel_left]
  exact e0
 obtain ⟨n,un,_,rows⟩:=b.amounts60 hz x ht
 change u≤n at un
 have entry:∀a k,At4 i x (R a k) (u-(if a=5 then δ else 0)):=by
  intro a k
  by_cases ar:real60 a d
  ·obtain ⟨w,hw,k0⟩:=fit a ar
   rw[k0]
   apply (pte x _ (rows w hw).1 (rows w hw).2 k).weaken
   change u-_≤ if k.val<3 then n else u
   unfold δ;split_ifs<;>omega
  simp[real60] at ar
  rw[if_pos ar.1,show δ=h by simp[δ,ar.2]]
  exact (a40 i x _).weaken (by omega)
 have q:=pivot (i:=i) (m:=m) (h:=h) (y:=u) (δ:=δ) x R dn c j nj rfl ok entry
 clear * - q cost67 u0 small δ hn
 unfold δ at *
 cases d<;>simp at *<;>omega
end
section
def su60 (R:Six) (d:Bool):Prop:=∀j,j≠5∨d=false→∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q))
theorem switch60 (R:Six) (d:Bool) (h:b.su60 R d):
 ∃L:Six,L.det=R.det∧∀j,j≠5∨d=false→∃z∈b.W,L j=pt (b.A z) (b.β z) (C (z^q)):=by
 let L:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 3
 let M:=L.updateCol 1 fun j=>L j 1+b.k.m • L j 4
 have d0:L.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 6)≠3) _
 have d1:M.det=L.det:=Matrix.det_updateCol_add_smul_self L (by decide:(1:Fin 6)≠4) b.k.m
 have d2:=Matrix.det_updateCol_add_smul_self M (by decide:(2:Fin 6)≠5) b.k.m
 refine ⟨_,d2.trans (d1.trans d0),?_⟩
 intro j hj
 obtain ⟨w,hw,e⟩:=h j hj
 refine ⟨w,hw,?_⟩
 funext k
 fin_cases k<;>simp[M,L,e,b.au hw,pt,-map_pow]<;>ring
theorem max6 (R:Six) (fit:b.su60 R false) (hz:z∈b.W)
 (maxb:∀j,(R j 3).natDegree≤(b.β z).natDegree):
  4*R.det.natDegree+6291489+24*(b.row z hz).D.n3≤24*b.κ+12*(b.β z).natDegree:=by
 obtain ⟨w,hw,ge⟩:=Finset.exists_max_image b.W (fun j=>(b.u j).natDegree) ⟨z,hz⟩
 have h:=(b.row w hw).uprice54 b.k
 have eq:(b.row w hw).D.n3=(b.row z hz).D.n3:=by
  unfold KerD45Data.n3
  rw[b.orders w hw z hz]
 rw[eq,b.sameκ w hw,←b.ue hw] at h
 let a:Fin 6→ℕ:=fun _=>0
 let c:Fin 6→ℕ:=fun k=>if k.val<3 then (b.u w).natDegree else (b.β z).natDegree
 have d:=det_deg R a c (by
  intro j k
  obtain ⟨v,hv,e⟩:=fit j (.inr rfl)
  have mb:=maxb j
  rw[e] at mb
  rw[e,show a j=0 from rfl,zero_add]
  exact ptd _ _ _ _ _ (ge _ hv) mb (natDegree_C _) k)
 simp[a,c,Fin.sum_univ_succ] at d
 omega
theorem bound5 (R:Six) (fit:b.su60 R true) (hz:z∈b.W)
 (maxb:∀w∈b.W,(b.β w).natDegree≤(b.β z).natDegree)
 (W:ℕ) (u:∀k,(R 5 k).natDegree≤2*W):
 R.det.natDegree≤3*111695+2*(b.β z).natDegree+2*W:=by
 let B:=(b.β z).natDegree
 let a:Fin 6→ℕ:=fun j=>if j=5 then 2*W else B
 let c:Fin 6→ℕ:=fun k=>if k.val<3 then 111695-B else 0
 have ub:B≤111695:=b.βdg hz
 have d:=det_deg R a c (by
  intro j k
  by_cases t:j=5
  ·subst j;exact (u k).trans (by simp[a])
  obtain ⟨v,hv,e⟩:=fit j (.inl t)
  rw[e]
  refine (ptd _ _ _ _ _ (b.udg hv) (maxb _ hv) (natDegree_C _) k).trans ?_
  change (if k.val<3 then 111695 else B)≤a j+c k
  simp[a,c,t];split<;>omega)
 simp only[Fin.sum_univ_succ] at d
 simp[a,c] at d
 unfold B at *
 omega
end
section
theorem point5 (hz:z∈b.W) {R:Six} (fit:b.Shape R true) (dn:R.det≠0) (x:F):
 let y:=b.row z hz
 2*v4 i x y.J+4*v4 i x y.Δ+33*v4 i x (loc (Twin.triple49 y.D))≤
 4*v4 i x R.det+5*v4 i x b.B+4*v4 i x r.l+3*v4 i x y.E+8*v4 i x (p.BB z)+2*v4 i x (Twin.core47 (f.a z)):=by
 intro y
 have cg:=vnn i x (Twin.core47 (f.a z))
 have e:=vnn i x y.E
 have wb:=vnn i x (p.BB z)
 have a:=vnn i x R.det
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 have B:=vnn i x b.B
 have tr:=vnn i x (loc (Twin.triple49 y.D))
 by_cases h:0<v4 i x b.T
 ·have pay:=Cut60.four (D:=v4 i x R.det) (b.info60 hz x h)
    (fun _=>(b.low60 hz x h fit dn).2.2)
    (fun g0=>by have h0:=(b.hi60 hz x h fit dn g0).2;omega)
  unfold y at *
  omega
 have t0:v4 i x b.T=0:=by omega
 obtain ⟨nm,nt,tr0,_⟩:=b.external60 hz x t0
 have j:=y.vj i x
 have h1:=b.outside hz x t0
 unfold y at *
 omega
theorem select6_66 (hz:z∈b.W) {R:Six}
 (hit:∃j,R j=pt (b.A z) (b.β z) (C (z^q))) (dn:R.det≠0) (x:F):
 min (v4 i x (b.row z hz).A) (v4 i x (b.row z hz).β)≤v4 i x R.det:=by
 rw[←b.ae hz,←b.βe hz]
 obtain ⟨j,e⟩:=hit
 apply row66 R j x _ dn
 intro k
 rw[e]
 exact (pte x (C (z^q)) (a4 i x (b.A z)) (a4 i x (b.β z)) k).weaken (by split<;>omega)

theorem point6 (hz:z∈b.W) {R:Six} (fit:b.Shape R false) (hit:∃j,R j=pt (b.A z) (b.β z) (C (z^q))) (dn:R.det≠0) (x:F):
 let y:=b.row z hz
 8*v4 i x y.J+12*v4 i x y.Δ+76*v4 i x (loc (Twin.triple49 y.D))≤
 8*v4 i x R.det+12*v4 i x b.B+12*v4 i x r.l+8*v4 i x y.E+24*v4 i x (p.BB z)+2*v4 i x (Twin.core47 (f.a z)):=by
 intro y
 have cg:=vnn i x (Twin.core47 (f.a z))
 have e:=vnn i x y.E
 have wb:=vnn i x (p.BB z)
 have a:=vnn i x R.det
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 have B:=vnn i x b.B
 have tr:=vnn i x (loc (Twin.triple49 y.D))
 by_cases h:0<v4 i x b.T
 ·have pay:=Cut60.six (D:=v4 i x R.det) (b.info60 hz x h)
    (fun _=>(b.low60 hz x h fit dn).2.1 rfl)
    (fun g0=>by have h0:=(b.hi60 hz x h fit dn g0).1 rfl;omega)
  unfold y at *
  omega
 have t0:v4 i x b.T=0:=by omega
 obtain ⟨nm,nt,tr0,_⟩:=b.external60 hz x t0
 have n:=p.fn g _ b.hy
 have m:=p.fn g _ (b.sub hz)
 have row:=b.select6_66 hz hit dn x
 have h1:=y.moving65 i x nt nm m row
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have h2:=vdvd i x (mul_ne_zero n y.bb) dv
 rw[vmul i x n y.bb] at h2
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn] at t0
 have h3:=vnn i x (p.FF b.y)
 unfold y at *
 omega
theorem five_deg (R:Six) (fit:b.su60 R true) (dn:R.det≠0) (hz:z∈b.W) {W:ℕ}
 (wu:4*W+2097156+b.B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*b.κ):
 3*111695+2*(b.β z).natDegree+2*W<524288+R.det.natDegree:=by
 obtain ⟨L,eq,ha⟩:=b.switch60 R _ fit
 have d0:L.det≠0:=eq.symm ▸ dn
 let y:=b.row z hz
 let T:=loc (Twin.triple49 y.D)
 let G:Finset F:=((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.point5 hz (R:=L) ha d0 x)
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans Finset.subset_union_left)
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans Finset.subset_union_left)
 have tr:=vFull i T G Finset.subset_union_right
 unfold T at tr
 rw[Twin.triple_degree49] at tr
 have vg:=vSum i R.det G
 have vb:=vSum i b.B G
 have vl:=vSum i r.l G
 have ve:=vSum i y.E G
 have vw:=vSum i (p.BB z) G
 have vc:=vSum i (Twin.core47 (f.a z)) G
 have pay:=(b.meas z hz).five60 (b.cheap60 hz).1 (by positivity) (b.cheap60 hz).2 (by have:=g.tt60;have:=rl60 r;omega) (W:=W) (by omega)
 unfold y at *
 omega
theorem localbd65 (hz:z∈b.W):4*(b.β z).natDegree+r.l.natDegree≤b.κ+(b.row z hz).E.natDegree:=by
  let y:=b.row z hz
  rw[b.βe hz]
  change 4*y.β.natDegree+_≤b.κ+y.E.natDegree
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,AbRow.E,AbRow.β,←y.w.js,y.c.jj,←pow_mul]
  have bd:=natDegree_derivative_le (f.a z*y.E)
  rw[←bp,natDegree_pow] at bd
  have deg:=(degABC y.D).1
  rw[←y.a] at deg
  have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
  omega
theorem six_zero (R:Six) (fit:b.su60 R false):R.det=0:=by
 by_contra dn
 -- Pick an actual row with maximum beta degree, and keep its index after the shear.
 choose w hw hr using (show ∀j,∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q)) from
  fun j=>fit j (.inr rfl))
 obtain ⟨idx,_,big⟩:=Finset.exists_max_image Finset.univ (fun j=>(b.β (w j)).natDegree) Finset.univ_nonempty
 let z:=w idx
 have hz:z∈b.W:=hw idx
 have maxb (j:Fin 6):(R j 3).natDegree≤(b.β z).natDegree:=by
  rw[hr j]
  exact big j (Finset.mem_univ _)
 let L₀:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 3
 let M:=L₀.updateCol 1 fun j=>L₀ j 1+b.k.m • L₀ j 4
 let L:=M.updateCol 2 fun j=>M j 2+b.k.m • M j 5
 have eq:L.det=R.det:=by
  have d0:L₀.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 6)≠3) _
  have d1:M.det=L₀.det:=Matrix.det_updateCol_add_smul_self L₀ (by decide:(1:Fin 6)≠4) b.k.m
  exact (Matrix.det_updateCol_add_smul_self M (by decide:(2:Fin 6)≠5) b.k.m).trans (d1.trans d0)
 have hl (j:Fin 6):L j=pt (b.A (w j)) (b.β (w j)) (C ((w j)^q)):=by
  funext k
  fin_cases k<;>simp[L,M,L₀,hr j,b.au (hw j),pt,-map_pow]<;>ring
 have ha:b.Shape L false:=fun j _=>⟨w j,hw j,hl j⟩
 have d0:L.det≠0:=eq.symm ▸ dn
 let y:=b.row z hz
 let T:=loc (Twin.triple49 y.D)
 let G:Finset F:=((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.point6 hz (R:=L) ha ⟨idx,hl idx⟩ d0 x)
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans Finset.subset_union_left)
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans Finset.subset_union_left)
 have tr:=vFull i T G Finset.subset_union_right
 unfold T at tr
 rw[Twin.triple_degree49] at tr
 have vg:=vSum i R.det G
 have vb:=vSum i b.B G
 have vl:=vSum i r.l G
 have ve:=vSum i y.E G
 have vw:=vSum i (p.BB z) G
 have vc:=vSum i (Twin.core47 (f.a z)) G
 have bound:=b.max6 R fit hz maxb
 have localbd:=b.localbd65 hz
 have pay:=(b.meas z hz).six60 (b.cheap60 hz).1 (by positivity) (b.cheap60 hz).2 (b.cheap63 hz).2 (by omega)
 unfold y at *
 omega
end
end Batch
end
namespace Batch
variable (b:Batch g p i) {z:K}
theorem pick60 (hq:q=1∨q=2) (H:K[X]) (hn:H≠0) (hd:H.natDegree≤5000000):
 ∃U⊆b.W,2000000000≤U.card∧∀z∈U,∀x:F,v4 i x b.T=0→0<v4 i x (p.FF z)→(H.map i).eval x≠0:=by
 have ff:Param47 S 2 p.FF:=by
  apply ((Param47.const (S:=S) (p.A 0)).add ((Param47.scalar q).mul (Param47.const (p.A 1)))).mono
  omega
 have ne:b.W.Nonempty:=Finset.card_pos.mp (by have:=b.card;omega)
 obtain ⟨U,sub,sz,same⟩:=Param47.select_v4roots i ff b.sub ne (fun z hz=>p.fn g z (b.sub hz)) H
 have card:=b.card
 refine ⟨U,sub,by omega,?_⟩
 intro z hz x nt pos e
 have hx:x∈(H.map i).roots.toFinset:=Multiset.mem_toFinset.mpr ((mem_roots (mapN i hn)).mpr e)
 have ey:((p.FF b.y).map i).eval x=0:=by
  rw[ff.interpolate (sub.trans b.sub) (by omega) b.y b.hy,Polynomial.map_sum,eval_finsetSum]
  apply Finset.sum_eq_zero
  intro w hw
  have v:0<v4 i x (p.FF w):=by
   unfold v4 mult at pos ⊢;rw[←same z hz w hw x hx];exact pos
  rw[Polynomial.map_mul,eval_mul,(vroot i x (p.fn g w (b.sub (sub hw)))).mp v,mul_zero]
 have ef:=p.fn g b.y b.hy
 have pv:=(vroot i x ef).mpr ey
 have g0:=vnn i x (Ndom*g.t)
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) ef] at nt
 omega
theorem W60 (hz:z∈b.W):
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 W≤1000000∧4*W+2097156+b.B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
 intro W
 have bd (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases w:p.B j=0
  ·have e:=p.bz48 g b.B b.κ b.bn b.vd (b.row z hz)
   rw[w,natDegree_zero];omega
  exact p.bdegree48 g b.B b.κ b.bn b.vd j w
 have d0:=bd 0
 have d1:=bd 1
 have h:=b.cap
 have c:=(b.row z hz).acaps
 have q:=b.sameκ z hz
 unfold W;omega
theorem mdeg60 (k:Root4):k.m.natDegree=524288:=by
 have d:=congrArg natDegree k.eq
 rw[locator_degree] at d
 have b:=natDegree_add_le k.l (k.m^4)
 have u:=k.ln
 rw[natDegree_pow] at b
 have lt:k.l.natDegree<(k.m^4).natDegree:=by rw[natDegree_pow];omega
 rw[natDegree_add_eq_right_of_natDegree_lt lt,natDegree_pow] at d
 omega
end Batch
namespace MuCut60
theorem out (a u e n c:ℤ) (au:4*u≤a+e) (cn:a≤c+1) (ev:c%2=0) (a0:0≤a)
 (nn:0≤n) (ne:e≤2*n) (e0:0≤e) (cu:0≤u) (lo:a+n≤e+1):32*(2*u-n)≤16*u+8*c:=by
 by_cases t:4≤n
 ·by_cases g:4≤a <;> omega
 interval_cases n<;>interval_cases e<;>omega
theorem ins (a b l y u e d r:ℤ) (an:0≤a) (bn:0≤b) (ln:0≤l) (nn:0≤u)
 (hi:2*y+b+l≤a) (ee:(b+l+e)%2=0) (ue:4*u≤a+e) (de:d≤e) (dn:0≤d)
 (de0:(b+l+d)%2=0) (ter:r=0∨(r=1∧2≤b∧3≤d∧(d=3→3≤b))):
  16*y+16*(2*u-e/2)+40*r≤8*b+16*u+32*(2*(a/2)):=by
 rcases ter with s|⟨_,_,_,z⟩
 ·by_cases k:4≤a
  ·omega
  interval_cases a<;>by_cases m:b+l=0<;>omega
 by_cases k:d=3
 ·have:=z k;omega
 omega
theorem global60 (k l v e c:ℤ)
 (p:921067*(k-l)+1189100*l+78933*c≤287672000000+1098466*v)
 (ev:c+2097166+8*v≤7*k+l)
 (mu:903520*(k-l)+1146645*l+96480*c≤282024000000+1113552*v)
 (cross:914481*(k-l)+1175133*l+85519*c≤285247000000+1103560*v)
 (large:5*(2097156+4*v)+6*v≤5*(6*k+4*l+2*e+2000+c)+2*e)
 (q:1000*k+289*l≤311701000+1210*v) (h:e+2097166+8*v≤7*k+l)
 (r:3*v≤e) (cn:0≤c) (ln:0≤l) (vn:0≤v):
 12*k+8*l+4*e+8*c≤4194310+22*v:=by
 linarith

end MuCut60
section
open Order60
namespace Batch
variable (b:Batch g p i)
theorem basis60 (hq:q=1∨q=2) (w:Fin 4→K) (hw:∀j,w j∈b.W) (nw:(b.mat w b.u).det≠0):
 ∃R:Six,b.su60 R true∧∃v:Col,(R.updateRow 5 v).det≠0:=by
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<(b.W\Finset.univ.image w).card by
  have c:=Finset.le_card_sdiff (t:=b.W) (s:=Finset.univ.image w)
  have d: (Finset.univ.image w).card≤4:=Finset.card_image_le.trans (by simp)
  have e:=b.card;omega)
 obtain ⟨hz,not⟩:=Finset.mem_sdiff.mp hz
 let a:Fin 6→K:=![w 0,w 1,w 2,w 3,z,z]
 have h4 (j:Fin 4):a (j4 j)=w j:=by fin_cases j<;>rfl
 have aw (j:Fin 6):a j∈b.W:=by fin_cases j<;>simp[a,hw,hz]
 let R:Six:=Matrix.of fun j=>if j=5 then Pi.single 5 1 else pt (b.u (a j)) (b.β (a j)) (C ((a j)^q))
 have row (j:Fin 6) (n:j≠5):R j=pt (b.u (a j)) (b.β (a j)) (C ((a j)^q)):=by
  change (if j=5 then _ else _)=_
  rw[if_neg n]
 refine ⟨R,fun j hj=>⟨a j,aw j,row j (hj.resolve_right (by decide))⟩,?_⟩
 apply Order60.rank R (by rfl) _ (fun j=>C ((a j)^q))
 ·intro j
  rw[h4]
  exact (Mob47.unit_diff hq (show w j≠z by intro e;exact not (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩))).ne_zero
 ·intro j ne k
  rw[row j ne]
  fin_cases k<;>norm_num[k4,pt,-map_pow]<;>ring
 ·rw[row 4 (by decide)]
  exact b.βn hz
 rw[show R.submatrix j4 k4=b.mat w b.u by
  ext j k:1
  rw[Matrix.submatrix_apply,row _ (by fin_cases j<;>decide),h4]
  fin_cases k<;>rfl]
 exact nw
theorem js60 (R:Six) (good:b.su60 R true) (v:Col):b.su60 (R.updateRow 5 v) true:=by
 intro j hj
 rw[Matrix.updateRow_ne (hj.resolve_right (by decide))]
 exact good _ hj
theorem fill60 (R:Six) (good:b.su60 R true) (z:K) (hz:z∈b.W):
 (R.updateRow 5 (pt (b.u z) (b.β z) (C (z^q)))).det=0:=by
 apply b.six_zero
 intro j _
 by_cases n:j=5
 ·subst j;exact ⟨z,hz,Matrix.updateRow_self ..⟩
 rw[Matrix.updateRow_ne n]
 exact good j (.inl n)
end Batch
end
namespace Order60
def P (L:Col) (a b:K[X]):K[X]:=b^2*L 0+a*b*L 1+a^2*L 2
def Q (L:Col) (a b:K[X]):K[X]:=b^2*L 3+a*b*L 4+a^2*L 5
def pv (a b:K[X]):Col:=![b^2,a*b,a^2,0,0,0]
def qv (a b:K[X]):Col:=![0,0,0,b^2,a*b,a^2]
def cof (R:Six):Col:=R.transpose.adjugate 5
theorem update (R:Six) (v:Col):(R.updateRow 5 v).det=cof R ⬝ᵥ v:=by
 rw[←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem peq (R:Six) (a b:K[X]):(R.updateRow 5 (pv a b)).det=P (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,pv,P];ring
theorem qeq (R:Six) (a b:K[X]):(R.updateRow 5 (qv a b)).det=Q (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,qv,Q];ring
theorem eq_pt (L:Col) (u β t:K[X]):
 L ⬝ᵥ pt u β t=0↔u*P L t 1=β*Q L t 1:=by
 rw[show L ⬝ᵥ pt u β t=u*P L t 1+β*Q L t 1 by
  simp[dotProduct,Fin.sum_univ_succ,pt,P,Q];ring]
 exact CharTwo.add_eq_zero
def divB (L:Col) (a b:K[X]):Fin 4→K[X]:=
 ![b*L 1+a*L 2,b*L 2,b*L 4+a*L 5,b*L 5]
theorem div_pt (L:Col) (a b u β t:K[X])
 (n:a+t*b≠0) (e:u*P L t 1=β*Q L t 1)
 (p:P L a b=0) (q:Q L a b=0):
 (![u,t*u,β,t*β]:Fin 4→K[X]) ⬝ᵥ divB L a b=0:=by
 apply mul_left_cancel₀ n
 rw[mul_zero]
 simp[divB,dotProduct,Fin.sum_univ_succ,-mul_eq_zero]
 unfold P Q at *
 linear_combination b^2*e-u*p+β*q+
  (u*(a*b*L 1+a^2*L 2+t*a*b*L 2)+β*(b^2*t*L 4+b^2*t^2*L 5+a*b*t*L 5))*CharTwo.two_eq_zero (R:=K[X])
theorem div_zero (L:Col) (a b:K[X]) (n:b≠0) (p:P L a b=0) (q:Q L a b=0)
 (e:divB L a b=0):L=0:=by
 have d2:L 2=0:=(mul_eq_zero.mp (congrFun e 1:b*L 2=0)).resolve_left n
 have d5:L 5=0:=(mul_eq_zero.mp (congrFun e 3:b*L 5=0)).resolve_left n
 have d1:L 1=0:=(mul_eq_zero.mp (show b*L 1=0 by simpa [divB,d2] using congrFun e 0)).resolve_left n
 have d4:L 4=0:=(mul_eq_zero.mp (show b*L 4=0 by simpa [divB,d5] using congrFun e 2)).resolve_left n
 simp[P,Q,d1,d2,d4,d5,n] at p q
 funext j;fin_cases j<;>simp[d1,d2,d4,d5,p,q]
