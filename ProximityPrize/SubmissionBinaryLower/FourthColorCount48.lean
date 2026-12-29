import ProximityPrize.SubmissionBinaryLower.FourthRoofShift48
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
def ulC (a w:ℤ) (B:ℕ) (lo:ℤ):Prop:=
 ∀z:ℤ,lo<=z-> z<=16500->
  ∃ (N:ℕ),2097152<=(N:ℤ)+z/\∃ (s d m e:ℤ) (x y p:ℝ),m<=765000/\s<=516/\2*d+z<=872794/\
   1000*w+1000*s+2726*z<=m*1000/\10000*s<=e+7*z/\
   10*a-18*z<=10000*s/\
   umd.level (B-7651) d ((e:ℝ)/10000) m x y p N
def uAot (l c B:ℕ):Prop:=
 ∃ (a:ℤ) (r:ℕ),l<=r/\8100000*(l:ℤ)+10000*a<=2420250*(c:ℤ)/\
 ulC (454735-a) (505049+2*r) B c/\
 ulC (455905-a) (502959+2*r) B c/\
 ulC (457120-a) (500595+2*r) B c/\
 ulC (458300-a) (498140+2*r) B c
def uvC (l c B:ℕ):Prop:=
 (∃B'≤B,uBRB l c B')/\(c<=16500-> uAot l c B)
theorem unZ {a w:ℤ} {B:ℕ}:ulC a w B 16501:=by
 intro z l h;omega
theorem una {a w c c':ℤ} {B:ℕ} (lo:c<=c') (t:ulC a w B c):ulC a w B c':=
 fun z l h=>t z (lo.trans l) h
def uBPq (N:ℕ) (a w:ℤ) (B:ℕ) (lo hi s d m e x y p:ℤ):Bool:=
 let c4:=2*x*10000-e
 let c3:=(x^2+2*y+p)*10000-2*x*e
 let c2:=2*x*y*10000-e*(x^2+2*y)+p*c4
 let c1:=y^2*10000-2*x*y*e+p*c3
 decide (2097152<=(N:ℤ)+lo/\m<=765000/\s<=516/\2*d+hi<=872794/\
  1000*w+1000*s+2726*hi<=m*1000/\10000*s<=e+7*lo/\
  10*a-18*lo<=10000*s/\
  0<d/\0<=e/\0<=m/\0<=x/\0<=y/\((N:ℤ)+2)*p<=3*d^2/\
  0<=c4/\0<=c3/\0<=c2/\0<=c1/\
  (N:ℤ)*(m*(m^2+x*m+y)^2)*10000<((B-7651:ℕ):ℤ)*(c2*d^2-(N:ℤ)*e*y^2))
set_option maxHeartbeats 3500000 in
theorem udZ {a w:ℤ} {B:ℕ} {lo:ℤ} (N:ℕ) (hi s d m e x y p:ℤ)
  (v:uBPq N a w B lo hi s d m e x y p=true) (t:ulC a w B (hi+1)):ulC a w B lo:=by
 intro z hz zu
 by_cases h:z<=hi
 case neg=>exact t z (by omega) zu
 simp only[uBPq,decide_eq_true_eq] at v
 obtain ⟨u0,u1,u2,u3,u4,u5,u6,dt,en,mn,xn,yn,pp,c4,c3,c2,c1,top⟩:=v
 refine ⟨N,by omega,s,d,m,e,x,y,p,u1,u2,by omega,by omega,by omega,by clear*-hz u6;omega,?_⟩
 unfold umd.level umd.cap umd.c1 umd.c2 umd.c3 umd.c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast dt
 ·exact div_nonneg (by exact_mod_cast en) (by norm_num)
 ·exact_mod_cast mn
 ·exact_mod_cast xn
 ·exact_mod_cast yn
 ·exact_mod_cast pp
 ·have hc:=Int.cast_nonneg (R:=ℝ) c4
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) c3
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) c2
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) c1
  push_cast at hc
  linarith only[hc]
 ·have hc:=(Int.cast_lt (R:=ℝ)).mpr top
  push_cast at hc
  linarith only[hc]
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
section UnitFourthRoofNative48
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.ubN
open ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
local notation (priority:=high) "X" =>Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
open ub2 ub2.ubr ub2.ubr.LinearJet.Pencil.Reduced.uez
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uCDo (A:NativeAlphaData s p q R T) {ix:ℕ} (H:uj3 D ix)
  (bn:D.gj 1≠0) (qn:q≠0) (Pn:A.P≠0) (Rn:R≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
  (On:rationalOdd (udN D)≠0):
  let dp:=spatialDegree A.P
  let dy:ℤ:=A.layer.den.natDegree
  let t:ℤ:=(D.W_F:ℤ)-5242874
  let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
  let φ:=spatialDegree (rationalOdd (udN D))
  let ε:=max 0 (spatialDegree (planeValue s)-wY)
  2*(dp+spatialDegree R)+ix<=2*dy+t-4\/
   4*(dp+spatialDegree R)+3*ix<=4*dy+2*(h+t-φ)-ε-7:=by
 let b:=planeMap (D.gj 1)
 let v:=planeValue s
 let v0:=planeMap p/planeMap q
 let P:=A.P
 let G:=planeMap A.G
 let γ:=planeMap (C A.gamma)
 let left:=rationalOdd (b*v)
 let right:=rationalOdd (b*v0)
 let term:=γ*planeMap Ndom*R/G*P
 have eq:left=right+term:=(A.uAHD qn).1
 have sum:term=left+right:=by
  rw[eq,add_comm right term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have w:(wY:ℤ)=1048575:=by decide
 have γn:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have Gn:G≠0:=by
  have e:planeMap q=A.layer.next*G^2:=A.layer.wronskian
  intro z
  exact nz _ qn (by rw[e,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have termN:term≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn) Pn
 have gd:=A.G_degree bn qn q2 width
 have td:spatialDegree term=(1572864:ℤ)-(A.layer.den.natDegree:ℤ)+spatialDegree R+spatialDegree P:=by
  unfold term
  rw[uc8 (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn) Pn,
   ufz (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn,
   uc8 (mul_ne_zero γn Mn) Rn,uc8 γn Mn]
  dsimp only[γ,G]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,udu,gd]
  push_cast
  ring
 have leftB (ln:left≠0):
   2*spatialDegree left+ix<=(D.W_F:ℤ)-2*wY:=by
  have ld:left^2=planeMap ((D.Pj 1).comp (X^2)):=us8 s 1
  have h:=congrArg spatialDegree ld
  rw[udA ln,spatialDegree_algebraMap,ujX] at h
  have f:=H.2.2.1
  rw[Mi,ujX] at f
  change 2*(D.Pj 1).natDegree+2*wY+ix<= D.W_F at f
  have wf:5*wY<= D.W_F+1:=D.hWF_lo
  omega
 have rightB (rn:right≠0):
   2*spatialDegree right<=((D.gj 1).natDegree:ℤ)+p.natDegree-q.natDegree-1:=by
  have pN:p≠0:=fun z=>rn (by
   unfold right v0
   rw[z,map_zero,zero_div,mul_zero]
   exact uwc umm)
  have d:=u5M (b*v0) rn
  unfold v0 at d
  rw[uc8 (nz _ bn) (div_ne_zero (nz _ pN) (nz _ qn)),
   ufz (nz _ pN) (nz _ qn),spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap] at d
  change 2*spatialDegree right+1<=((D.gj 1).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d
  omega
 have plane:(left≠0/\spatialDegree term<= spatialDegree left)\/
   (right≠0/\spatialDegree term<= spatialDegree right):=by
  by_cases lz:left=0
  ·have rn:right≠0:=fun z=>termN (by rw[sum,lz,z,zero_add])
   right
   refine ⟨rn,?_⟩
   rw[sum,lz,zero_add]
  by_cases rz:right=0
  ·left
   refine ⟨lz,?_⟩
   rw[sum,rz,add_zero]
  have h:=ukm (sum ▸ termN)
  rw[<-sum] at h
  exact (le_max_iff.mp h).elim (fun h=>Or.inl ⟨lz,h⟩) (fun h=>Or.inr ⟨rz,h⟩)
 rcases plane with ⟨ln,h⟩|⟨rn,h⟩
 ·left
  have k:=leftB ln
  change 2*(spatialDegree P+spatialDegree R)+ix<=2*(A.layer.den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)-4
  omega
 ·right
  have pN:p≠0:=fun z=>rn (by
   unfold right v0
   rw[z,map_zero,zero_div,mul_zero]
   exact uwc umm)
  have pc:=uA9w s H 2 0 p pN p2
  change 2*(p.natDegree:ℤ)+2*(2:ℤ)*ix+2*(0:ℤ)*ix+max 0 (spatialDegree v-wY)<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at pc
  have qd:=utm bn q qn q2 width On
  have rb:=rightB rn
  change 4*(spatialDegree P+spatialDegree R)+3*ix<=4*(A.layer.den.natDegree:ℤ)+
   2*((((D.gj 1).natDegree:ℤ)-2097152)+((D.W_F:ℤ)-5242874)-
     spatialDegree (rationalOdd (udN D)))-max 0 (spatialDegree v-wY)-7
  omega
end NativeAlphaData
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open Polynomial ubl ubY ucB ubQ
open ube BetaKernel.Table ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ub2 ub2.ubr ub2.ubr.LinearJet.Pencil.Reduced.uez
theorem uCad {ix:ℕ} (H:uj3 D ix) (data:A.TerminalData B r) (input:NativeInputs A r):
  RoofRows48 (terminalCoordinates A B r) ix:=by
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have On:rationalOdd (udN D)≠0:=by
  rw[A.layer.odd_eq]
  exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (plane_ne A.layer.den_ne))
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*ud5 s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (udN D))
 let ρ:=spatialDegree R
 let dy:ℤ:=A.layer.den.natDegree
 let dp:=spatialDegree A.P
 have w:(wY:ℤ)=1048575:=by decide
 have w0:5242874<= D.W_F:=by
  have h:=D.hWF_lo
  change 5242875<= D.W_F+1 at h
  omega
 have qdeg:=utm bn q qn q2 width On
 have kN:Kd≠0:=data.det_ne
 have phiPair:2*φ+max (2*(ix:ℤ)) ε+5*ix+3<=2*t:=by
  have u:=uA9x s H 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+2*(2:ℤ)*ix+2*(1:ℤ)*ix+max (2*(ix:ℤ)) ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY+ix at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kPair:k+max (2*(ix:ℤ)) ε+3*ix+5<=2*t:=by
  have h:=uCaz s H kN p2 q2 r2
  change k+max (2*(ix:ℤ)) ε+3*ix+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have kcap:k+ε+3*ix+5<=2*t:=by omega
 have phiCap:2*φ+ε+5*ix+3<=2*t:=by omega
 have Pn:A.P≠0:=by
  intro z
  have eq:=A.cross_eq B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (plane_ne data.cross_ne)) eq.symm
 have Rn:R≠0:=data.R_ne
 have qcap:2*φ+1<= a+h:=by
  have d:=uDH2 q qn q2
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold a h
  omega
 have bcap:h+2*ix+2<= t:=by
  have z:=H.2.1
  unfold h t
  omega
 refine ⟨by positivity,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·change (k:ℚ)+(ε:ℚ)+3*ix+5<=2*(t:ℚ)
  exact_mod_cast kcap
 ·change 2*(φ:ℚ)+(ε:ℚ)+5*ix+3<=2*(t:ℚ)
  exact_mod_cast phiCap
 ·change 2*(φ:ℚ)+1<=(a:ℚ)+(h:ℚ)
  exact_mod_cast qcap
 ·change (h:ℚ)+2*ix+2<=(t:ℚ)
  exact_mod_cast bcap
 ·
  have lim:=A.uCDo H bn qn Pn Rn p2 q2 width On
  rcases lim with lim|lim
  ·left
   change 2*((dp:ℚ)+(ρ:ℚ))+ix<=2*(dy:ℚ)+(t:ℚ)-4
   have h:2*(dp+ρ)+ix<=2*dy+t-4:=lim
   have b:=Int.cast_le (R:=ℚ).mpr h
   push_cast at b
   linarith only[b]
  ·right
   change 4*((dp:ℚ)+(ρ:ℚ))+3*ix<=4*(dy:ℚ)+2*((h:ℚ)+(t:ℚ)-(φ:ℚ))-(ε:ℚ)-7
   have z:4*(dp+ρ)+3*ix<=4*dy+2*(h+t-φ)-ε-7:=lim
   have b:=Int.cast_le (R:=ℚ).mpr z
   push_cast at b
   linarith only[b]
 ·
  have rcap:=uDH3 H r r2
  have nzShift:=ukT s p0 q r q2 r2
  have h:=uCai s ix q r qn nzShift qdeg rcap
  rcases h with first|second
  ·left
   change (e:ℚ)+ix<=(φ:ℚ)+(t:ℚ)-4
   have h:e+ix<=φ+t-4:=first
   exact_mod_cast h
  ·right
   change (e:ℚ)<=2*(φ:ℚ)+2*(ε:ℚ)-2
   exact_mod_cast second
 ·change (k:ℚ)+5*ix+5<=2*(t:ℚ)
  have h:k+5*ix+5<=2*t:=by omega
  exact_mod_cast h
 ·change 2*(φ:ℚ)+7*ix+3<=2*(t:ℚ)
  have h:2*φ+7*ix+3<=2*t:=by omega
  exact_mod_cast h
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitFourthRoofNative48
end
section
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open umd (level c1 c2 c3 c4 cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300
def uwJ (n m v:ℕ):ℤ:=if 103000 <= n+m+v then 500 else if 102875 <= n+m+v then 503 else if 42000<n+m+v then 504 else 515
def uz2 (H n m v width:ℕ):Prop:=
 (n+m+v<=42000/\(width<=40000\/
   1000*(H+4*(n+m)+width)<=4553000000+2680*(n+m+v)))\/
 1000*(H+4*(n+m)+width)<=4552800000+2341*(n+m+v)
def wcM (z:ℕ):ℕ:=if z<=42000 then 0x2985b825cff8000 else 0x2a9691573eb8000
namespace u9h
theorem uCRX {wf n m v r t i j:ℕ}
 (short:1000*((wf:ℤ)-5242874)+1300*(2*(n:ℤ)+(m:ℤ))<=317720000+1197*(v:ℤ))
 (few:n+m<=19610) (third:v<=21750) (loss:j<=t)
 (budget:150*r+230*t+90*n+183*i<=1640000):
 uz2 (wf-1048574) n m v (3*(r+t+i)+2*(2241+n+j)):=by
 left
 refine ⟨by omega,?_⟩
 have width:23*(3*(r+t+i)+2*(2241+n+j))<=923086+n:=by omega
 clear budget loss
 omega
theorem uDK1 (t n m v d r u h i j c w back cut:ℤ)
  (nd:12*r+18*h+18*i+11*v+5*j+2097166 <= 7*t+8*(n+m))
  (ur:u <= r) (jl:j <= h) (ln:w <= n) (dt:d <= t)
  (low:1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 295336000000)
  (hi:102875 <= n+m+v)
  (n0:0 <= n) (v0:0 <= v) (h0:0 <= h) (i0:0 <= i) (r0:0 <= r)
  (c0:0 <= c) (bk:0<=back) (cu:0<=cut):
  330408028000000-1100000000*t-3050000000*n-1420000000*m+
   1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
   1100000000*u+8100000000*(2241+w+j) <=
   820250000*n+20000000*back+1400000000*cut+
   (if 103000<=n+m+v then 500 else 503)*10000000000+
   12000000000*c+2580250000*j:=by
  split<;>linarith
theorem VkO (t n m v d r h i j:ℤ)
  (nd:12*r+18*h+18*i+11*v+5*j+2097166 <= 7*t+8*(n+m))
  (jl:j <= h) (dt:d <= t)
  (low:1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 295336000000)
  (n0:0 <= n) (m0:0 <= m) (v0:0 <= v) (h0:0 <= h) (i0:0 <= i) (r0:0 <= r):
  1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(2241+n+j)) <=
    4552800000+2341*(n+m+v):=by
  linarith
theorem uCRD {H n m v width:ℕ} (w:uz2 H n m v width)
 (top:1000*(H+4*(n+m))<=4515000000+2680*(n+m+v)):
 (n+m+v<=42000-> 1000*(H+4*(n+m)+width)<=4555000000+2680*(n+m+v))/\
 (42000<n+m+v-> 1000*(H+4*(n+m)+width)<=4552800000+2341*(n+m+v)):=by
 unfold uz2 at w
 constructor<;>intro h<;>omega
private def wdZ (z:ℕ):ℕ:=if 98000<=z then 1477360 else if z<=42000 then 1477517 else 1477461
private def uik (B N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d/\0<=e/\0 <= m/\0<=a/\0 <= b/\(N+2:ℤ)*p<=3*d^2/\
 0<=2*a*10000-e/\0<=(a^2+2*b+p)*10000-2*a*e/\
 0<=2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)/\
 0 <= b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)/\
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<(B:ℤ)*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem wjd {B:ℕ} (N:ℕ) (d m e a b p:ℤ) (h:uik B N d m e a b p):
 level B d ((e:ℝ)/10000) m a b p N:=by
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=h
 unfold level cap c1 c2 c3 c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast h0
 ·exact div_nonneg (by exact_mod_cast h1) (by norm_num)
 ·exact_mod_cast h2
 ·exact_mod_cast h3
 ·exact_mod_cast h4
 ·exact_mod_cast h5
 ·have hc:=Int.cast_nonneg (R:=ℝ) h6
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h7
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h8
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h9
  push_cast at hc
  linarith only[hc]
 ·have hc:=(Int.cast_lt (R:=ℝ)).mpr h10
  push_cast at hc
  norm_num
  linarith only[hc]
private theorem zzP {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=2400) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2097152,by omega,435362,555250,5150000,((531:ℤ):ℝ),((2806:ℤ):ℝ),((271138:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2097152 435362 555250 5150000 531 2806 271138:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zCC {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=5000) (lo:¬z<=2400) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2094751,by omega,434069,562218,5133193,((531:ℤ):ℝ),((3097:ℤ):ℝ),((269839:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2094751 434069 562218 5133193 531 3097 269839:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zCw {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=7800) (lo:¬z<=5000) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2092151,by omega,432678,569722,5114993,((530:ℤ):ℝ),((3235:ℤ):ℝ),((268446:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2092151 432678 569722 5114993 530 3235 268446:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zwt {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=10800) (lo:¬z<=7800) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2089351,by omega,431187,577762,5095393,((530:ℤ):ℝ),((3572:ℤ):ℝ),((266956:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2089351 431187 577762 5095393 530 3572 266956:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zx9 {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=13900) (lo:¬z<=10800) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2086351,by omega,429646,586070,5074393,((530:ℤ):ℝ),((3932:ℤ):ℝ),((265433:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2086351 429646 586070 5074393 530 3932 265433:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zxM {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=17100) (lo:¬z<=13900) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2083251,by omega,428055,594646,5052693,((530:ℤ):ℝ),((4303:ℤ):ℝ),((263862:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2083251 428055 594646 5052693 530 4303 263862:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zwx {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=20300) (lo:¬z<=17100) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2080051,by omega,426465,603222,5030293,((530:ℤ):ℝ),((4687:ℤ):ℝ),((262309:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2080051 426465 603222 5030293 530 4687 262309:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zw2 {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=23500) (lo:¬z<=20300) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2076851,by omega,424874,611798,5007893,((530:ℤ):ℝ),((5068:ℤ):ℝ),((260756:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2076851 424874 611798 5007893 530 5068 260756:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zv3 {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=26600) (lo:¬z<=23500) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2073651,by omega,423334,620106,4985493,((530:ℤ):ℝ),((5450:ℤ):ℝ),((259269:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2073651 423334 620106 4985493 530 5450 259269:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zvd {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=29500) (lo:¬z<=26600) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2070551,by omega,421892,627878,4963793,((530:ℤ):ℝ),((5821:ℤ):ℝ),((257891:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2070551 421892 627878 4963793 530 5821 257891:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zxD {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=32200) (lo:¬z<=29500) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2067651,by omega,420550,635114,4943493,((531:ℤ):ℝ),((6340:ℤ):ℝ),((256613:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2067651 420550 635114 4943493 531 6340 256613:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zyn {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=34700) (lo:¬z<=32200) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2064951,by omega,419308,641814,4924593,((531:ℤ):ℝ),((6662:ℤ):ℝ),((255433:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2064951 419308 641814 4924593 531 6662 255433:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zxE {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=37000) (lo:¬z<=34700) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2062451,by omega,418165,647978,4907093,((532:ℤ):ℝ),((7133:ℤ):ℝ),((254350:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2062451 418165 647978 4907093 532 7133 254350:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zx5 {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=39000) (lo:¬z<=37000) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2060151,by omega,417171,653338,4890993,((532:ℤ):ℝ),((7408:ℤ):ℝ),((253425:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2060151 417171 653338 4890993 532 7408 253425:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zwN {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=40800) (lo:¬z<=39000) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2058151,by omega,416276,658162,4876993,((533:ℤ):ℝ),((7819:ℤ):ℝ),((252584:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2058151 416276 658162 4876993 533 7819 252584:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zwC {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=42000) (lo:¬z<=40800) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=515:=shade
  have hx:=lower (by omega)
  have ft:wdZ z=1477517:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2056351,by omega,415679,661378,4864393,((534:ℤ):ℝ),((8214:ℤ):ℝ),((252080:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2985b825ce58f60 2056351 415679 661378 4864393 534 8214 252080:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zv4 {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=57508) (lo:¬z<=42000) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477461:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2055151,by omega,407995,681193,4745993,((531:ℤ):ℝ),((9624:ℤ):ℝ),((242989:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 2055151 407995 681193 4745993 531 9624 242989:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zvo {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=70253) (lo:¬z<=57508) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477461:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2039643,by omega,401660,711021,4637437,((539:ℤ):ℝ),((12834:ℤ):ℝ),((237292:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 2039643 401660 711021 4637437 539 12834 237292:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zyR {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=80042) (lo:¬z<=70253) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477461:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2026898,by omega,396795,733930,4548222,((546:ℤ):ℝ),((15571:ℤ):ℝ),((233035:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 2026898 396795 733930 4548222 546 15571 233035:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zwq {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=87192) (lo:¬z<=80042) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477461:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2017109,by omega,393241,750663,4479699,((552:ℤ):ℝ),((17802:ℤ):ℝ),((229990:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 2017109 393241 750663 4479699 552 17802 229990:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zwf {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=92234) (lo:¬z<=87192) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477461:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2009959,by omega,390735,762463,4429649,((558:ℤ):ℝ),((19724:ℤ):ℝ),((227875:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 2009959 390735 762463 4429649 558 19724 227875:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zyw {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=95707) (lo:¬z<=92234) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477461:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2004917,by omega,389009,770591,4394355,((563:ℤ):ℝ),((21222:ℤ):ℝ),((226435:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 2004917 389009 770591 4394355 563 21222 226435:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zyq {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=97999) (lo:¬z<=95707) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477461:=by unfold wdZ;split_ifs<;>omega
  refine ⟨2001444,by omega,387870,775955,4370044,((566:ℤ):ℝ),((22186:ℤ):ℝ),((225501:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 2001444 387870 775955 4370044 566 22186 225501:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zyA {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=99649) (lo:¬z<=97999) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1999152,by omega,387091,779816,4354000,((569:ℤ):ℝ),((22997:ℤ):ℝ),((224854:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1999152 387091 779816 4354000 569 22997 224854:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zse {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=100747) (lo:¬z<=99649) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1997502,by omega,386545,782386,4342450,((570:ℤ):ℝ),((23383:ℤ):ℝ),((224405:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1997502 386545 782386 4342450 570 23383 224405:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zto {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=101474) (lo:¬z<=100747) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1996404,by omega,386184,784087,4334764,((571:ℤ):ℝ),((23699:ℤ):ℝ),((224109:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1996404 386184 784087 4334764 571 23699 224109:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zue {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=101955) (lo:¬z<=101474) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1995677,by omega,385945,785213,4329675,((571:ℤ):ℝ),((23794:ℤ):ℝ),((223914:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1995677 385945 785213 4329675 571 23794 223914:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zt0 {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102272) (lo:¬z<=101955) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1995196,by omega,385787,785955,4326308,((573:ℤ):ℝ),((24201:ℤ):ℝ),((223784:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1995196 385787 785955 4326308 573 24201 223784:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zsl {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102480) (lo:¬z<=102272) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994879,by omega,385684,786441,4324089,((572:ℤ):ℝ),((24070:ℤ):ℝ),((223700:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994879 385684 786441 4324089 572 24070 223700:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zsJ {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102619) (lo:¬z<=102480) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994671,by omega,385615,786767,4322633,((574:ℤ):ℝ),((24442:ℤ):ℝ),((223644:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994671 385615 786767 4322633 574 24442 223644:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zs8 {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102709) (lo:¬z<=102619) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994532,by omega,385570,786977,4321660,((573:ℤ):ℝ),((24288:ℤ):ℝ),((223607:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994532 385570 786977 4321660 573 24288 223607:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem ztB {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102768) (lo:¬z<=102709) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994442,by omega,385541,787115,4321030,((573:ℤ):ℝ),((24300:ℤ):ℝ),((223583:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994442 385541 787115 4321030 573 24300 223583:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zus {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102808) (lo:¬z<=102768) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994383,by omega,385521,787209,4320617,((574:ℤ):ℝ),((24480:ℤ):ℝ),((223567:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994383 385521 787209 4320617 574 24480 223567:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zsn {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102833) (lo:¬z<=102808) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994343,by omega,385508,787268,4320337,((574:ℤ):ℝ),((24485:ℤ):ℝ),((223556:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994343 385508 787268 4320337 574 24485 223556:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem ztI {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102850) (lo:¬z<=102833) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994318,by omega,385500,787307,4320162,((573:ℤ):ℝ),((24316:ℤ):ℝ),((223550:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994318 385500 787307 4320162 573 24316 223550:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zt9 {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102861) (lo:¬z<=102850) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994301,by omega,385494,787333,4320043,((574:ℤ):ℝ),((24491:ℤ):ℝ),((223545:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994301 385494 787333 4320043 574 24491 223545:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zt5 {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102868) (lo:¬z<=102861) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994290,by omega,385491,787349,4319966,((573:ℤ):ℝ),((24320:ℤ):ℝ),((223542:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994290 385491 787349 4319966 573 24320 223542:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem ztF {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102873) (lo:¬z<=102868) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994283,by omega,385488,787361,4319917,((574:ℤ):ℝ),((24493:ℤ):ℝ),((223540:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994283 385488 787361 4319917 574 24493 223540:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zsN {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102874) (lo:¬z<=102873) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994278,by omega,385488,787364,4319882,((573:ℤ):ℝ),((24322:ℤ):ℝ),((223540:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994278 385488 787364 4319882 573 24322 223540:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zuq {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=102999) (lo:¬z<=102874) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=503:=late (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994277,by omega,385426,787655,4309875,((575:ℤ):ℝ),((24889:ℤ):ℝ),((223469:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994277 385426 787655 4309875 575 24889 223469:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
private theorem zr6 {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (hi:z<=105441) (lo:¬z<=102999) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
  have hs:s<=500:=endShade (by omega)
  have hx:=upper (by omega)
  have ft:wdZ z=1477360:=by unfold wdZ;split_ifs<;>omega
  refine ⟨1994152,by omega,384212,793367,4279000,((579:ℤ):ℝ),((26139:ℤ):ℝ),((222077:ℤ):ℝ),by decide,hs.trans (by decide),by omega,by omega,by omega,?_⟩
  have chk:uik 0x2a9691573d18f60 1994152 384212 793367 4279000 579 26139 222077:=by unfold uik;decide +kernel
  have bu:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split_ifs<;>omega
  rw[bu]
  exact wjd _ _ _ _ _ _ _ chk
theorem uCeq {z x y:ℕ} {s:ℤ}
 (lower:z<=42000-> 1000*x<=4555000000+2680*z)
 (upper:42000<z-> 1000*x<=4552800000+2341*z)
 (high:z<=105441) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z-> s<=504)
 (late:102875<=z-> s<=503) (endShade:103000<=z-> s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
 by_cases b2400:z<=2400
 ·exact zzP lower upper b2400 cnt shade mid late endShade
 by_cases b5000:z<=5000
 ·exact zCC lower upper b5000 b2400 cnt shade mid late endShade
 by_cases b7800:z<=7800
 ·exact zCw lower upper b7800 b5000 cnt shade mid late endShade
 by_cases b10800:z<=10800
 ·exact zwt lower upper b10800 b7800 cnt shade mid late endShade
 by_cases b13900:z<=13900
 ·exact zx9 lower upper b13900 b10800 cnt shade mid late endShade
 by_cases b17100:z<=17100
 ·exact zxM lower upper b17100 b13900 cnt shade mid late endShade
 by_cases b20300:z<=20300
 ·exact zwx lower upper b20300 b17100 cnt shade mid late endShade
 by_cases b23500:z<=23500
 ·exact zw2 lower upper b23500 b20300 cnt shade mid late endShade
 by_cases b26600:z<=26600
 ·exact zv3 lower upper b26600 b23500 cnt shade mid late endShade
 by_cases b29500:z<=29500
 ·exact zvd lower upper b29500 b26600 cnt shade mid late endShade
 by_cases b32200:z<=32200
 ·exact zxD lower upper b32200 b29500 cnt shade mid late endShade
 by_cases b34700:z<=34700
 ·exact zyn lower upper b34700 b32200 cnt shade mid late endShade
 by_cases b37000:z<=37000
 ·exact zxE lower upper b37000 b34700 cnt shade mid late endShade
 by_cases b39000:z<=39000
 ·exact zx5 lower upper b39000 b37000 cnt shade mid late endShade
 by_cases b40800:z<=40800
 ·exact zwN lower upper b40800 b39000 cnt shade mid late endShade
 by_cases b42000:z<=42000
 ·exact zwC lower upper b42000 b40800 cnt shade mid late endShade
 by_cases b57508:z<=57508
 ·exact zv4 lower upper b57508 b42000 cnt shade mid late endShade
 by_cases b70253:z<=70253
 ·exact zvo lower upper b70253 b57508 cnt shade mid late endShade
 by_cases b80042:z<=80042
 ·exact zyR lower upper b80042 b70253 cnt shade mid late endShade
 by_cases b87192:z<=87192
 ·exact zwq lower upper b87192 b80042 cnt shade mid late endShade
 by_cases b92234:z<=92234
 ·exact zwf lower upper b92234 b87192 cnt shade mid late endShade
 by_cases b95707:z<=95707
 ·exact zyw lower upper b95707 b92234 cnt shade mid late endShade
 by_cases b97999:z<=97999
 ·exact zyq lower upper b97999 b95707 cnt shade mid late endShade
 by_cases b99649:z<=99649
 ·exact zyA lower upper b99649 b97999 cnt shade mid late endShade
 by_cases b100747:z<=100747
 ·exact zse lower upper b100747 b99649 cnt shade mid late endShade
 by_cases b101474:z<=101474
 ·exact zto lower upper b101474 b100747 cnt shade mid late endShade
 by_cases b101955:z<=101955
 ·exact zue lower upper b101955 b101474 cnt shade mid late endShade
 by_cases b102272:z<=102272
 ·exact zt0 lower upper b102272 b101955 cnt shade mid late endShade
 by_cases b102480:z<=102480
 ·exact zsl lower upper b102480 b102272 cnt shade mid late endShade
 by_cases b102619:z<=102619
 ·exact zsJ lower upper b102619 b102480 cnt shade mid late endShade
 by_cases b102709:z<=102709
 ·exact zs8 lower upper b102709 b102619 cnt shade mid late endShade
 by_cases b102768:z<=102768
 ·exact ztB lower upper b102768 b102709 cnt shade mid late endShade
 by_cases b102808:z<=102808
 ·exact zus lower upper b102808 b102768 cnt shade mid late endShade
 by_cases b102833:z<=102833
 ·exact zsn lower upper b102833 b102808 cnt shade mid late endShade
 by_cases b102850:z<=102850
 ·exact ztI lower upper b102850 b102833 cnt shade mid late endShade
 by_cases b102861:z<=102861
 ·exact zt9 lower upper b102861 b102850 cnt shade mid late endShade
 by_cases b102868:z<=102868
 ·exact zt5 lower upper b102868 b102861 cnt shade mid late endShade
 by_cases b102873:z<=102873
 ·exact ztF lower upper b102873 b102868 cnt shade mid late endShade
 by_cases b102874:z<=102874
 ·exact zsN lower upper b102874 b102873 cnt shade mid late endShade
 by_cases b102999:z<=102999
 ·exact zuq lower upper b102999 b102874 cnt shade mid late endShade
 by_cases b105441:z<=105441
 ·exact zr6 lower upper b105441 b102999 cnt shade mid late endShade
 exact (b105441 high).elim
end u9h
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
section
set_option maxHeartbeats 350000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
def zbu (D:ubN) (t:K[X]):=
 t.natDegree-(EuclideanDomain.gcd t (D.gj 0)).natDegree
def uij (D:ubN) (r t u:K[X]) (ix loss c:ℕ) (s:ℤ):Prop:=
 330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+1100000000*(u.natDegree:ℤ)+
  8100000000*(loss:ℤ)<=820250000*(D.n0:ℤ)+20000000*(back49 D r t u:ℤ)+1400000000*(zbu D t:ℤ)+s*10000000000+12000000000*(c:ℤ)+2580250000*(ucL D t:ℤ)+1000*wg8 D r t u ix D.n0 11
variable {s:ℤ} (ct:ChartNative47 D) (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s/\2241<=l/\
  c+(S j).natDegree<= r.natDegree/\1479061<= good D P S t j C+l)
variable (fm:∀j∈U,1479061<= good D P S t j C+loss)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
theorem uAeO (j:K) (hj:j∈U):
  b.bill M j+8100000000*(max 0 ((good D P S t j C:ℤ)+2241-1479061)) <=
   s*10000000000-7000000*(bad D:ℤ)+1000*wg8 D r t u ix D.n0 11:=by
 have sp:=b.zcJ w ct
 have er:=(b.right w j hj).1
 have sz:=D.hWF_lo
 norm_num[wY] at sz
 unfold R N47.H at sp
 unfold wkd cover N47.H at er
 have lc:=b.lc
 have gd:=natDegree_le_of_dvd a.gt a.tn
 have sd:=(a.base j hj).2.1
 obtain ⟨l,c,z,l0,c1,c2⟩:=ok j hj
 have gd50:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
  (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
 have cap50:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) a.tn
 unfold uij zbu at z
 unfold bill bad width
 lia
theorem FTo (shade:s=uwJ D.n0 D.n1 D.n3) (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (j:K) (hj:j∈U)
  (k:K) (hk:k∈U) (ne:j≠k):
  gram (b.sites M) (b.wuS (wlT D r t u ix C.card 11)) j k<= 10000*(s*10000000000-7000000*(bad D:ℤ))/\
  (u9h.wdZ (bad D)<good D P S t j C->u9h.wdZ (bad D)<good D P S t k C->
   gram (b.sites M) (b.wuS (wlT D r t u ix C.card 11)) j k <= -0x5af3107a4000):=by
 have jp:=b.uAeO a w ct ok fm cn j hj
 have kp:=b.uAeO a w ct ok fm cn k hk
 have pair:=b.pair a w j hj k hk ne
 unfold bill width at jp kp
 unfold width at pair
 have ad:=b.zoq a w ct cap loC cn.le j hj k hk 11 (by decide)
 rw[gs] at ad
 rw[cn] at ad ⊢
 constructor
 ·clear*-jp kp pair ad;split at ad<;>first | lia | omega
 intro hj hk
 have su:s<=515:=by rw[shade];unfold uwJ;split_ifs<;>decide
 have mid:42000<bad D->s<=504:=by
  intro e
  rw[shade]
  unfold uwJ
  unfold bad at e
  clear*-e
  split_ifs<;>omega
 unfold u9h.wdZ at hj hk
 clear*-jp kp pair ad su mid hj hk
 split_ifs at hj hk ad<;>first | lia | omega
end Ledger
end
end udI
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
section
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
def VLk (D:ubN) (span:ℕ) (s:ℤ) (B:ℕ):Prop:=
 ∃ (N:ℕ),(targets D).card<=N/\
 ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\s<=516/\2*l+(bad D:ℤ)<=871000/\
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s<= m+2*1479061+1048575/\
  s*10000<=e*10000+7*(bad D:ℤ)/\
  umd.level B l e m h k p N
include a b w
theorem zko (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (cl:C.card<=D.n0) (wide:2241<=loss) (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:VLk D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061<=good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card):
  U.card<=B+8001:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C<=1480000
 let W:=U.filter fun j=>¬good D P S t j C<=1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) (b.wuS (wlT D r t u ix C.card 8)) j j<= m*0x5af3107a4000:=by
  have jp:=b.wxu a w ct ok fm j hj
  have js:1479061<=good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold wkd cover at er
  have ad:=b.zoq a w ct cap loC cl j hj j hj 8 (by decide)
  rw[gs] at ad
  clear*-ad jp js er sd tl wide
  split at ad<;>first | lia | omega
 have edge:=b.side a w ct ok fm cap loC cl wide
 have hi:W.card<=8001:=by
  apply u3i.high W (b.sites M) (b.wuS (wlT D r t u ix C.card 8))
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear*-ml;omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card<=B:=by
  apply umd.scale V _ (b.wuS (wlT D r t u ix C.card 8)) _ (b.sub w) bound (l*0x5af3107a4000) (e*0x5af3107a4000)
    (m*0x5af3107a4000) B (a:=h) (b:=k) (p:=p)
  ·simpa only [Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ (by norm_num:(0x5af3107a4000:ℝ)≠0)] using lv
  ·intro i hi
   rw[b.xiR a]
   have bd:=b.diag i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear*-bd dl
   omega
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear*-el;omega)
 clear*-hi lo split;omega
end Ledger
end
end udI
theorem uCR6 (ct:ChartNative47 D) (cap:∀i,D.k i<=3)
  (U:Finset K) (P:K-> K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
  (loss:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061<=((uff D (P y) 1 1)\C).card+loss)
  (s:ℤ) (B:ℕ) (qt:udI.Ledger.VLk D (2*loss) s B)
  (ok:udI.Ledger.rate D 1 1 1 0 loss s C.card) (cl:C.card<=D.n0) (wide:2241<=loss):
  U.card<= B+8001:=by
 have a:=udI.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.ledger ct cap (udI.zUa ct) C loC
 obtain ⟨M,w⟩:=udI.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.zko a w cap loC cl wide ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [udI.Ledger.good,one_mul] using fits) (by simpa only [natDegree_one] using ok)
end
section
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
open umd (level c1 c2 c3 c4 cap)
private theorem uDBK {span:ℕ} (ar:Area D) (bound:uz2 (H D) D.n0 D.n1 D.n3 span):
  ∃ (N:ℕ),(targets D).card<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=800000/\uwJ D.n0 D.n1 D.n3<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*(bad D:ℤ)-4100000000*(u9h.wdZ (bad D):ℤ)/\
   10000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+uwJ D.n0 D.n1 D.n3)<=
     10000*(m+2*1479061+1048575)+7*(bad D:ℤ)/\
   uwJ D.n0 D.n1 D.n3*10000<=e+7*(bad D:ℤ)/\
   umd.level (wcM (bad D)-1700000) l ((e:ℝ)/10000) m h k p N:=by
 have top:=ar.ok.2
 have ex:=jBV ar
 have rg:(targets D).card+bad D<=2097152:=by
  have u:(targets D).card<=(regular D).card:=Finset.card_image_le
  have v:=wvs D
  unfold bad
  clear*-u v;omega
 obtain ⟨low,hi⟩:=u9h.uCRD bound (by omega)
 have su:uwJ D.n0 D.n1 D.n3<=515:=by unfold uwJ;split_ifs<;>decide
 have edge:103000<=D.n0+D.n1+D.n3-> uwJ D.n0 D.n1 D.n3<=500:=by
  intro h;unfold uwJ;rw[if_pos h]
 have late:102875<=D.n0+D.n1+D.n3-> uwJ D.n0 D.n1 D.n3<=503:=by
  intro h;clear*-h;unfold uwJ;split_ifs<;>omega
 have mid:42000<D.n0+D.n1+D.n3-> uwJ D.n0 D.n1 D.n3<=504:=by
  intro h;clear*-h;unfold uwJ;split_ifs<;>omega
 obtain ⟨N,u,l,m,e,a,b,p,ml,sl,dl,tl,el,lv⟩:=
  u9h.uCeq low hi (by unfold bad at ex;clear*-ex;omega) rg su mid late edge
 refine ⟨N,u,l,m,e,a,b,p,ml,sl,dl,?_,el,lv⟩
 push_cast at tl
 exact tl
private theorem qMb (j:K) (hj:j∈U) (fit:good D P S t j C<=u9h.wdZ (bad D)):
  0x2507ffe2000000-4970250000*(bad D:ℤ)-4100000000*(u9h.wdZ (bad D):ℤ)<=
   gram (targets D) b.row j j:=by
 have sz:=wvs D
 have g:=Finset.sum_le_sum (s:=regular D) fun i hi=>(b.mark i hi).2.2 j hj
 have hits:(∑i∈regular D,wks D P S t j C i)<=good D P S t j C:=by
  rw[<-fits_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have hits':(∑i∈regular D,(wks D P S t j C i:ℤ))<=(u9h.wdZ (bad D):ℤ):=by
  exact_mod_cast hits.trans fit
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at g
 unfold gram targets
 rw[Finset.sum_image (zoo D).injOn,bad]
 change _<=∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i]
 unfold bad at hits'
 clear*-hits' sz g;omega
include a b w
theorem Fsj (wide:2241<=loss) (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (ct:ChartNative47 D) (ar:Area D)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (cn:C.card=D.n0) (s:ℤ) (B:ℕ) (hs:s=uwJ D.n0 D.n1 D.n3) (hb:B=wcM (bad D)-900000)
  (fm:∀j∈U,1479061<= good D P S t j C+loss)
  (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s/\2241<=l/\
  c+(S j).natDegree<= r.natDegree/\1479061<= good D P S t j C+l):
  U.card<= B+7651:=by
 subst s B
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=uDBK ar (span)
 let V:=U.filter fun j=>good D P S t j C<=u9h.wdZ (bad D)
 let W:=U.filter fun j=>¬good D P S t j C<=u9h.wdZ (bad D)
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) (b.wuS (wlT D r t u ix C.card 11)) j j<= m*0x5af3107a4000:=by
  have jp:=b.uAeO a w ct ok fm cn j hj
  have js:1479061<=good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold wkd cover at er
  have ad:=b.zoq a w ct cap loC cn.le j hj j hj 11 (by decide)
  rw[gs] at ad
  rw[cn] at ad ⊢
  clear*-ad jp js er sd tl wide
  split at ad<;>first | lia | omega
 have edge:=b.FTo a w ct ok fm cn rfl cap loC
 have sc (i j:K):
   gram (b.sites M) (fun k a=>10*(b.wuS (wlT D r t u ix C.card 11)) k a) i j=100*gram (b.sites M) (b.wuS (wlT D r t u ix C.card 11)) i j:=by
  unfold gram
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring
 have hi:W.card<=800001:=by
  apply u3i.high W (b.sites M) (fun k a=>10*(b.wuS (wlT D r t u ix C.card 11)) k a)
  ·intro i hi
   rw[sc]
   have h:=up i (Finset.mem_filter.mp hi).1
   clear*-h ml
   omega
  intro i hi j hj ne
  rw[sc]
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  have h:=(edge i im j jm ne).2 (not_le.mp ip) (not_le.mp jp)
  clear*-h;omega
 have lo:V.card<=wcM (bad D)-1700000:=by
  apply umd.scale V _ (b.wuS (wlT D r t u ix C.card 11)) _ (b.sub w) bound (l*0x5af3107a4000) (e*10000000000)
    (m*0x5af3107a4000) (wcM (bad D)-1700000) (a:=h) (b:=k) (p:=p)
  ·push_cast
   rw[show (e:ℝ)*10000000000/0x5af3107a4000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(0x5af3107a4000:ℝ)≠0)] using lv
  ·intro i hi
   rw[b.xiR a]
   have bd:=b.qMb i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear*-bd dl
   omega
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear*-el;omega)
 have budgetPos:1700000<=wcM (bad D):=by unfold wcM;split_ifs<;>decide
 clear*-hi lo split budgetPos;omega
end Ledger
end
end udI
section
theorem uBAG (ct:ChartNative47 D) (tp:uh7 D t)
  (res50:∀n:ugW.Normal D t,u3g D t n.G)
  (b:ugW D U P S r t u ix loss)
  (pair:∀i∈U,∀j∈U,i≠j-> IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card<= V.card+4*t.natDegree/\
   ∃ (A B:K-> K[X]) (g:K[X]),udI D V A B r t u g ix loss/\
   (∀i∈V,∃d:K[X],P i=d*A i/\S i=d*B i)/\
   ∀i∈V,(EuclideanDomain.gcd (S i) (P i)).natDegree+(B i).natDegree<= r.natDegree/\
   uff D (P i) (S i*t) t⊆uff D (A i) (B i*t) t:=by
 obtain ⟨n⟩:=ugW.uAi7 ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb cop using fun i (hi:i∈V)=>uAAk (P i) (S i) (b.base i (sub hi)).1
 have dn (i:K) (hi:i∈V):d i≠0/\B i≠0:=by
  have h:=(b.base i (sub hi)).1
  rw[sb i hi] at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have dd (i:K) (hi:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[<-natDegree_mul (dn i hi).1 (dn i hi).2,<-sb i hi,(b.base i (sub hi)).2.1]
 have dl (i:K) (hi:i∈V):d i∣S i:=⟨_,sb i hi⟩
 have hn (i:K) (hi:i∈V):weI D (P i) (S i*t)=(d i)^4*weI D (A i) (B i*t):=by
  rw[pa i hi,sb i hi,mul_assoc,xOu]
 have cr (i:K) (hi:i∈V):IsCoprime (d i) r:=
  (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
 refine ⟨V,sub,sz,A,B,n.G,⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  res50 n,⟨_,n.c⟩,?_,cop,?_,?_,?_,?_,?_,?_⟩,fun i hi=>⟨_,pa i hi,sb i hi⟩,?_⟩
 ·intro i hi
  obtain ⟨_,_,p,q,w,h⟩:=b.base i (sub hi)
  have div:B i∣S i:=⟨d i,(sb i hi).trans (mul_comm _ _)⟩
  exact ⟨(dn i hi).2,by have:=dd i hi;clear*-this;omega,p.of_isCoprime_of_dvd_left div,
   q.of_isCoprime_of_dvd_left div,w.of_isCoprime_of_dvd_left div,h.of_isCoprime_of_dvd_left div⟩
 ·intro i hi
  by_cases z:A i=0
  ·simp[z]
  have h:=b.deg i (sub hi)
  rw[pa i hi,natDegree_mul (dn i hi).1 z] at h
  have:=dd i hi
  clear*-h this;omega
 ·intro i hi
  obtain ⟨g,pn,_⟩:=b.graph i (sub hi)
  rw[pa i hi,sb i hi,mul_assoc,Vx7] at g
  rw[hn i hi] at pn
  exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
 ·intro i hi
  obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
  exact qBm (dn i hi).1 (cr i hi)
   ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
 ·intro i hi
  have cp:IsCoprime (d i) t:=(b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  exact qBm (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
   ((hn i hi).symm.trans (n.hform (P i) (S i))) (tm i hi).symm
 ·intro i hi
  have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  apply (b.many i (sub hi)).trans
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro k hk
  obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
  rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
  apply mul_left_cancel₀ (usH h k)
  rw[e]
  ring
 ·intro i hi j hj ne
  obtain ⟨nz,v⟩:=b.pair i (sub hi) j (sub hj) ne
  have eq:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
   rw[pa i hi,sb i hi,pa j hj,sb j hj]
   ring
  rw[eq] at nz v
  exact ⟨right_ne_zero_of_mul nz,((cr i hi).mul_left (cr j hj)).symm.dvd_of_dvd_mul_left v⟩
 ·intro i hi
  constructor
  ·have h:EuclideanDomain.gcd (S i) (P i)∣d i:=by
    obtain ⟨l,r,E⟩:=cop i hi
    have h1:=EuclideanDomain.gcd_dvd_left (S i) (P i)
    have h2:=EuclideanDomain.gcd_dvd_right (S i) (P i)
    have r0:=dvd_add (dvd_mul_of_dvd_right h2 l) (dvd_mul_of_dvd_right h1 r)
    convert r0 using 1
    rw[pa i hi,sb i hi]
    linear_combination -(d i)*E
   exact (Nat.add_le_add_right (natDegree_le_of_dvd h (dn i hi).1) _).trans (dd i hi).le
  ·have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
   intro k hk
   obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
   refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
   rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
   apply mul_left_cancel₀ (usH h k)
   rw[e]
   ring
end
section
theorem uDK2 (wide:2241<=loss) (ct:ChartNative47 D) (cap:∀i,D.k i<=3) (ar:Area D)
  (p:ugW D U P S r t u ix loss)
  (tp:uh7 D t) (res50:∀n:ugW.Normal D t,u3g D t n.G)
  (pair:∀i∈U,∀j∈U,i≠j-> IsCoprime t (P i*S j+P j*S i))
  (small:t.natDegree+ix<=10000)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (ha:(D.gj 2).natDegree+4*ix+5242874<= D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.W_F)
  (s:ℤ) (B:ℕ) (sl:s=uwJ D.n0 D.n1 D.n3) (ts:B=wcM (udI.Ledger.bad D)-900000)
  (excl50:Finset I) (cn:excl50.card=D.n0) (zero:∀i∈excl50,D.k i=0)
  (ok:∀i∈U,∃l:ℕ,udI.Ledger.uij D r t u ix l
   (EuclideanDomain.gcd (S i) (P i)).natDegree s/\
   2241<=l/\l<= loss/\1479061<=((uff D (P i) (S i*t) t)\excl50).card+l):
  U.card<= B+47651:=by
 obtain ⟨V,sub,sz,A,C,h,a,_,clean⟩:=uBAG ct tp res50 p pair
 obtain ⟨e⟩:=a.ledger ct cap (udI.uAhO ct (by clear*-small;omega) ha hb) excl50 zero
 obtain ⟨M,w⟩:=udI.ground (U:=V) (D:=D) (P:=A) (S:=C)
  (r:=r) (t:=t) (u:=u) (g:=h)
 have news(i:K)(hi:i∈V): ∃l c:ℕ,udI.Ledger.uij D r t u ix l c s/\2241<=l/\
   c+(C i).natDegree<= r.natDegree/\l<= loss/\1479061<= udI.Ledger.good D A C t i excl50+l:=by
  obtain ⟨l,pay,l0,fee,fit⟩:=ok i (sub hi)
  refine ⟨l,_,pay,l0,(clean i hi).1,fee,fit.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)⟩
  exact Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl _)
 have main:=e.Fsj a w wide cap zero ct ar span cn s B sl ts (fun i hi=>by
  obtain ⟨_,_,_,_,_,fee,fit⟩:=news i hi
  exact fit.trans (Nat.add_le_add_left fee _)) (fun i hi=>by
  obtain ⟨l,c,price,l0,de,_,fit⟩:=news i hi
  exact ⟨l,c,price,l0,de,fit⟩)
 clear*-sz main small;omega
end
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
