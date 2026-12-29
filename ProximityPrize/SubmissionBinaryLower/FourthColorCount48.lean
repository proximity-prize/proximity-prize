import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartLevels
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
 ∀z:ℤ,lo<=z->z<=16500->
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
 (∃B'≤B,uBRB l c B')/\(c<=16500->uAot l c B)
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
 (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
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
  change 2*(D.Pj 1).natDegree+2*wY+ix<=D.W_F at f
  have wf:5*wY<=D.W_F+1:=D.hWF_lo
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
 have plane:(left≠0/\spatialDegree term<=spatialDegree left)\/
  (right≠0/\spatialDegree term<=spatialDegree right):=by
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
 have w0:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  change 5242875<=D.W_F+1 at h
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
 have qcap:2*φ+1<=a+h:=by
  have d:=uDH2 q qn q2
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold a h
  omega
 have bcap:h+2*ix+2<=t:=by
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
def uwJ (n m v:ℕ):ℤ:=if 106262<=n+m+v then 500 else if 42000<n+m+v then 501 else 515
def uz2 (H n m v width:ℕ):Prop:=
 (n+m+v<=42000/\(width<=40000\/
  1000*(H+4*(n+m)+width)<=4555000000+2680*(n+m+v)))\/
 n+m+v<=108656/\1000*(H+4*(n+m)+width)<=4554459172+2341*(n+m+v)
def wcM (z:ℕ):ℕ:=if z<=42000 then 0x2985b825cff8000 else 0x2a9691573eb8000
namespace u9h
theorem uCRX {wf n m v r t i j:ℕ}
 (short:1000*((wf:ℤ)-5242874)+1300*(2*(n:ℤ)+(m:ℤ))<=318339000+1197*(v:ℤ))
 (few:n+m<=19610) (third:v<=21750) (loss:j<=t)
 (budget:150*r+230*t+90*n+183*i<=1640000):
 uz2 (wf-1048574) n m v (3*(r+t+i)+2*(2241+n+j)):=by
 left
 refine ⟨by omega,?_⟩
 have width:23*(3*(r+t+i)+2*(2241+n+j))<=923086+n:=by omega
 clear budget loss
 omega
theorem uDK1 (t n m v d r u h i j c w back cut:ℤ)
 (nd:12*r+18*h+18*i+11*v+5*j+2097166<=7*t+8*(n+m))
 (ur:u<=r) (jl:j<=h) (ln:w<=n) (dt:d<=t)
 (low:1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 295894000000)
 (hi:106262<=n+m+v)
 (n0:0<=n) (v0:0<=v) (h0:0<=h) (i0:0<=i) (r0:0<=r)
 (j0:0<=j) (m0:0<=m) (c0:0<=c) (bk:0<=back) (cu:0<=cut):
 331056028000000-1100000000*t-3050000000*n-1420000000*m+
  1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
  1100000000*u+8100000000*(2241+w+j)<=
  820250000*n+20000000*back+1400000000*cut+
  500*10000000000+
  12000000000*c+2580250000*j:=by
 have credit:0<=20000000*back+1400000000*cut+12000000000*c:=by clear*-bk cu c0;omega
 have cost:1100000000*u+8100000000*w<=1100000000*r+8100000000*n:=by clear*-ur ln;omega
 linarith only[nd,jl,dt,low,hi,v0,i0,r0,j0,cost,credit]
theorem VkO (t n m v d r h i j:ℤ)
 (nd:12*r+18*h+18*i+11*v+5*j+2097166<=7*t+8*(n+m))
 (jl:j<=h) (dt:d<=t)
 (low:1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 295894000000)
 (n0:0<=n) (m0:0<=m) (v0:0<=v) (h0:0<=h) (i0:0<=i) (r0:0<=r):
 1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(2241+n+j))<=
  4554459172+2341*(n+m+v):=by
 linarith only[nd,jl,dt,low,n0,v0,h0,i0,r0]
theorem few41 {t n m v h:ℕ}
 (nd:18*(h:ℤ)+11*v+2097166<=7*(t:ℤ)+8*((n:ℤ)+m))
 (sh41:1000*t+1278*(2*n+m)<=317345000+1210*v):n+h<=12560:=by omega
theorem uCRD {H n m v width:ℕ} (w:uz2 H n m v width)
 (top:1000*(H+4*(n+m))<=4515000000+2680*(n+m+v)):
 (n+m+v<=42000->1000*(H+4*(n+m)+width)<=4555000000+2680*(n+m+v))/\
 (42000<n+m+v->1000*(H+4*(n+m)+width)<=4554459172+2341*(n+m+v)):=by
 unfold uz2 at w
 constructor<;>intro h<;>omega
private def wdZ (z:ℕ):ℕ:=if 98000<=z then 1477280 else if z<=42000 then 1477437 else 1477381
private def uik (B N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d/\0<=e/\0<=m/\0<=a/\0<=b/\(N+2:ℤ)*p<=3*(d*d)/\
 0<=2*a*10000-e/\0<=((a*a)+2*b+p)*10000-2*a*e/\
 0<=2*a*b*10000-e*((a*a)+2*b)+p*(2*a*10000-e)/\
 0<=(b*b)*10000-2*a*b*e+p*(((a*a)+2*b+p)*10000-2*a*e)/\
 (N:ℤ)*(m*((m*m+a*m+b)*(m*m+a*m+b)))*10000<(B:ℤ)*
  ((2*a*b*10000-e*((a*a)+2*b)+p*(2*a*10000-e))*(d*d)-N*e*(b*b))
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
 ·rw[sq];exact_mod_cast h5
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
/-- Use the checked integer cells with the original real-valued level test.
    The marks and pairwise estimates must concern the same population. -/
theorem window77 {z x y:ℕ} {ce rate h:ℤ}
 (slots:Ledger77.Witness z x y ce rate h) :
 ∃ (N:ℕ) (d m e a b p:ℤ),y ≤ N/\m ≤ 800000/\
  100000000000000*d<=(7050000-h)^2*(2097152-(z:ℤ))-(4100000-2*h)*10000000*1477517/\
  100000*(x:ℤ)+1000*ce-rate*(z:ℤ)<=100000*(m+2*1478981+1048575)/\
  1000*ce-rate*(z:ℤ)<=10*e/\
  level 0x2985b825ce58f60 d ((e:ℝ)/10000) m a b p N:=by
 obtain ⟨N,d,m,e,a,b,p,ny,ma,lo,hi,ce',ok⟩:=slots
 refine ⟨N,d,m,e,a,b,p,ny,ma,lo,?_,?_,wjd N d m e a b p ?_⟩
 ·simpa only [neg_mul,sub_eq_add_neg] using hi
 ·simpa only [neg_mul,sub_eq_add_neg] using ce'
 ·simpa only [uik,Ledger77.feasible,sq] using ok
private theorem slot0:uik 0x2985b825ce58f60 2097152 435391 555428 5150000 533 3159 271175:=by
 unfold uik;decide +kernel
private theorem slot1:uik 0x2985b825ce58f60 2094744 434088 562452 5133144 532 3275 269864:=by
 unfold uik;decide +kernel
private theorem slot2:uik 0x2985b825ce58f60 2092123 432690 569991 5114797 532 3590 268464:=by
 unfold uik;decide +kernel
private theorem slot3:uik 0x2985b825ce58f60 2089309 431209 577973 5095099 532 3928 266989:=by
 unfold uik;decide +kernel
private theorem slot4:uik 0x2985b825ce58f60 2086330 429667 586284 5074246 531 4111 265461:=by
 unfold uik;decide +kernel
private theorem slot5:uik 0x2985b825ce58f60 2083228 428089 594791 5052532 531 4483 263907:=by
 unfold uik;decide +kernel
private theorem slot6:uik 0x2985b825ce58f60 2080053 426503 603344 5030307 531 4862 262355:=by
 unfold uik;decide +kernel
private theorem slot7:uik 0x2985b825ce58f60 2076861 424935 611796 5007963 531 5244 260830:=by
 unfold uik;decide +kernel
private theorem slot8:uik 0x2985b825ce58f60 2073706 423415 619990 4985878 532 5794 259361:=by
 unfold uik;decide +kernel
private theorem slot9:uik 0x2985b825ce58f60 2070648 421966 627797 4964472 532 6158 257970:=by
 unfold uik;decide +kernel
private theorem slot10:uik 0x2985b825ce58f60 2067734 420610 635106 4944074 532 6506 256676:=by
 unfold uik;decide +kernel
private theorem slot11:uik 0x2985b825ce58f60 2065006 419361 641839 4924978 533 7004 255490:=by
 unfold uik;decide +kernel
private theorem slot12:uik 0x2985b825ce58f60 2062493 418228 647950 4907387 533 7303 254421:=by
 unfold uik;decide +kernel
private theorem slot13:uik 0x2985b825ce58f60 2060212 417214 653416 4891420 534 7748 253470:=by
 unfold uik;decide +kernel
private theorem slot14:uik 0x2985b825ce58f60 2058172 416318 658246 4877140 535 8165 252632:=by
 unfold uik;decide +kernel
private theorem slot15:uik 0x2985b825ce58f60 2056369 415712 661510 4864519 536 8560 252118:=by
 unfold uik;decide +kernel
private theorem slot16:uik 0x2a9691573d18f60 2055151 406921 688229 4715993 536 11003 241711:=by
 unfold uik;decide +kernel
private theorem slot17:uik 0x2a9691573d18f60 2037418 399805 721737 4591862 544 14491 235362:=by
 unfold uik;decide +kernel
private theorem slot18:uik 0x2a9691573d18f60 2023099 394452 746938 4491629 553 17780 230723:=by
 unfold uik;decide +kernel
private theorem slot19:uik 0x2a9691573d18f60 2012330 390625 764958 4416246 562 20668 227479:=by
 unfold uik;decide +kernel
private theorem slot20:uik 0x2a9691573d18f60 2004629 387902 777774 4362339 568 22672 225180:=by
 unfold uik;decide +kernel
private theorem slot21:uik 0x2a9691573d18f60 1999152 386156 786189 4324000 574 24426 223769:=by
 unfold uik;decide +kernel
private theorem slot22:uik 0x2a9691573d18f60 1995556 384967 791790 4298828 578 25588 222794:=by
 unfold uik;decide +kernel
private theorem slot23:uik 0x2a9691573d18f60 1993162 384182 795485 4282070 580 26250 222153:=by
 unfold uik;decide +kernel
private theorem slot24:uik 0x2a9691573d18f60 1991583 383837 797107 4271017 583 27003 221930:=by
 unfold uik;decide +kernel
private theorem slot25:uik 0x2a9691573d18f60 1990890 383082 800663 4256166 584 27430 221134:=by
 unfold uik;decide +kernel
private theorem slot26:uik 0x2a9691573d18f60 1989370 382647 802710 4245526 586 27989 220801:=by
 unfold uik;decide +kernel
private theorem intSlots {z x y:ℕ} {s:ℤ}
 (lower:z<=42000->1000*x<=4555000000+2680*z)
 (upper:42000<z->1000*x<=4554459172+2341*z)
 (high:z<=108656) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z->s<=501)
 (endShade:106262<=z->s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℤ),m<=804000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1478981+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   uik (wcM z-1700000) N l m e h k p:=by
 by_cases b0:z<=2407
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2097152,?_,435391,555428,5150000,533,3159,271175,?_,?_,?_,?_,?_,slot0⟩<;>omega
 by_cases b1:z<=5028
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2094744,?_,434088,562452,5133144,532,3275,269864,?_,?_,?_,?_,?_,slot1⟩<;>omega
 by_cases b2:z<=7842
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2092123,?_,432690,569991,5114797,532,3590,268464,?_,?_,?_,?_,?_,slot2⟩<;>omega
 by_cases b3:z<=10821
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2089309,?_,431209,577973,5095099,532,3928,266989,?_,?_,?_,?_,?_,slot3⟩<;>omega
 by_cases b4:z<=13923
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2086330,?_,429667,586284,5074246,531,4111,265461,?_,?_,?_,?_,?_,slot4⟩<;>omega
 by_cases b5:z<=17098
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2083228,?_,428089,594791,5052532,531,4483,263907,?_,?_,?_,?_,?_,slot5⟩<;>omega
 by_cases b6:z<=20290
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2080053,?_,426503,603344,5030307,531,4862,262355,?_,?_,?_,?_,?_,slot6⟩<;>omega
 by_cases b7:z<=23445
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2076861,?_,424935,611796,5007963,531,5244,260830,?_,?_,?_,?_,?_,slot7⟩<;>omega
 by_cases b8:z<=26503
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2073706,?_,423415,619990,4985878,532,5794,259361,?_,?_,?_,?_,?_,slot8⟩<;>omega
 by_cases b9:z<=29417
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2070648,?_,421966,627797,4964472,532,6158,257970,?_,?_,?_,?_,?_,slot9⟩<;>omega
 by_cases b10:z<=32145
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2067734,?_,420610,635106,4944074,532,6506,256676,?_,?_,?_,?_,?_,slot10⟩<;>omega
 by_cases b11:z<=34658
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2065006,?_,419361,641839,4924978,533,7004,255490,?_,?_,?_,?_,?_,slot11⟩<;>omega
 by_cases b12:z<=36939
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2062493,?_,418228,647950,4907387,533,7303,254421,?_,?_,?_,?_,?_,slot12⟩<;>omega
 by_cases b13:z<=38979
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2060212,?_,417214,653416,4891420,534,7748,253470,?_,?_,?_,?_,?_,slot13⟩<;>omega
 by_cases b14:z<=40782
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2058172,?_,416318,658246,4877140,535,8165,252632,?_,?_,?_,?_,?_,slot14⟩<;>omega
 by_cases b15:z<=42000
 ·have w:wdZ z=1477437:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2985b825ce58f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2056369,?_,415712,661510,4864519,536,8560,252118,?_,?_,?_,?_,?_,slot15⟩<;>omega
 by_cases b16:z<=59733
 ·have w:wdZ z=1477381:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2055151,?_,406921,688229,4715993,536,11003,241711,?_,?_,?_,?_,?_,slot16⟩<;>omega
 by_cases b17:z<=74052
 ·have w:wdZ z=1477381:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2037418,?_,399805,721737,4591862,544,14491,235362,?_,?_,?_,?_,?_,slot17⟩<;>omega
 by_cases b18:z<=84821
 ·have w:wdZ z=1477381:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2023099,?_,394452,746938,4491629,553,17780,230723,?_,?_,?_,?_,?_,slot18⟩<;>omega
 by_cases b19:z<=92522
 ·have w:wdZ z=1477381:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2012330,?_,390625,764958,4416246,562,20668,227479,?_,?_,?_,?_,?_,slot19⟩<;>omega
 by_cases b20:z<=97999
 ·have w:wdZ z=1477381:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨2004629,?_,387902,777774,4362339,568,22672,225180,?_,?_,?_,?_,?_,slot20⟩<;>omega
 by_cases b21:z<=101595
 ·have w:wdZ z=1477280:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨1999152,?_,386156,786189,4324000,574,24426,223769,?_,?_,?_,?_,?_,slot21⟩<;>omega
 by_cases b22:z<=103989
 ·have w:wdZ z=1477280:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨1995556,?_,384967,791790,4298828,578,25588,222794,?_,?_,?_,?_,?_,slot22⟩<;>omega
 by_cases b23:z<=105568
 ·have w:wdZ z=1477280:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨1993162,?_,384182,795485,4282070,580,26250,222153,?_,?_,?_,?_,?_,slot23⟩<;>omega
 by_cases b24:z<=106261
 ·have w:wdZ z=1477280:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨1991583,?_,383837,797107,4271017,583,27003,221930,?_,?_,?_,?_,?_,slot24⟩<;>omega
 by_cases b25:z<=107781
 ·have w:wdZ z=1477280:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨1990890,?_,383082,800663,4256166,584,27430,221134,?_,?_,?_,?_,?_,slot25⟩<;>omega
 by_cases b26:z<=108656
 ·have w:wdZ z=1477280:=by unfold wdZ;split_ifs<;>omega
  have cost:wcM z-1700000=0x2a9691573d18f60:=by unfold wcM;split<;>omega
  rw[cost,w]
  refine ⟨1989370,?_,382647,802710,4245526,586,27989,220801,?_,?_,?_,?_,?_,slot26⟩<;>omega
 omega
theorem uCeq {z x y:ℕ} {s:ℤ}
 (lower:z<=42000->1000*x<=4555000000+2680*z)
 (upper:42000<z->1000*x<=4554459172+2341*z)
 (high:z<=108656) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z->s<=501)
 (endShade:106262<=z->s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=804000/\s<=516/\
   10000000000*l<=0x2507ffe2000000-4970250000*z-4100000000*wdZ z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1478981+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (wcM z-1700000) l ((e:ℝ)/10000) m h k p N:=by
 obtain ⟨N,yn,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=intSlots lower upper high cnt shade mid endShade
 exact ⟨N,yn,l,m,e,h,k,p,ml,sl,dl,tl,el,wjd N l m e h k p lv⟩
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
 331056028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+1100000000*(u.natDegree:ℤ)+
  8100000000*(loss:ℤ)<=820250000*(D.n0:ℤ)+20000000*(back49 D r t u:ℤ)+1400000000*(zbu D t:ℤ)+s*10000000000+12000000000*(c:ℤ)+2580250000*(ucL D t:ℤ)+1000*wg8 D r t u ix D.n0 11
variable {s:ℤ} (ct:ChartNative47 D) (ok:∀j∈U,∃l c:ℕ,
 uij D r t u ix l c s/\2241<=l/\
 c+(S j).natDegree<=r.natDegree/\1478981<=good D P S t j C+l)
variable (fm:∀j∈U,1478981<= good D P S t j C+loss)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
theorem uAeO (j:K) (hj:j∈U):
 b.bill M j+8100000000*(max 0 ((good D P S t j C:ℤ)+2241-1478981))<=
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
 gram (b.sites M) (b.wuS (wlT D r t u ix C.card 11)) j k<=10000*(s*10000000000-7000000*(bad D:ℤ))/\
 (u9h.wdZ (bad D)<good D P S t j C->u9h.wdZ (bad D)<good D P S t k C->
  gram (b.sites M) (b.wuS (wlT D r t u ix C.card 11)) j k<=-0x5af3107a4000):=by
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
 have mid:42000<bad D->s<=501:=by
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
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s<=m+2*1478981+1048575/\
  s*10000<=e*10000+7*(bad D:ℤ)/\
  umd.level B l e m h k p N
include a b w
theorem zko (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (cl:C.card<=D.n0) (wide:2241<=loss) (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
 (qt:VLk D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
 (fm:∀j∈U,1478981<=good D P S t j C+loss)
 (ok:rate D r t u ix loss s C.card):
 U.card<=B+8001:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C<=1480000
 let W:=U.filter fun j=>¬good D P S t j C<=1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) (b.wuS (wlT D r t u ix C.card 8)) j j<=m*0x5af3107a4000:=by
  have jp:=b.wxu a w ct ok fm j hj
  have js:1478981<=good D P S t j C+loss:=fm j hj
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
 (U:Finset K) (P:K->K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
 (loss:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
 (fits:∀y∈U,1478981<=((uff D (P y) 1 1)\C).card+loss)
 (s:ℤ) (B:ℕ) (qt:udI.Ledger.VLk D (2*loss) s B)
 (ok:udI.Ledger.rate D 1 1 1 0 loss s C.card) (cl:C.card<=D.n0) (wide:2241<=loss):
 U.card<=B+8001:=by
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
 ∃ (l m e:ℤ) (h k p:ℝ),m<=804000/\uwJ D.n0 D.n1 D.n3<=516/\
  10000000000*l<=0x2507ffe2000000-4970250000*(bad D:ℤ)-4100000000*(u9h.wdZ (bad D):ℤ)/\
  10000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+uwJ D.n0 D.n1 D.n3)<=
   10000*(m+2*1478981+1048575)+7*(bad D:ℤ)/\
  uwJ D.n0 D.n1 D.n3*10000<=e+7*(bad D:ℤ)/\
  umd.level (wcM (bad D)-1700000) l ((e:ℝ)/10000) m h k p N:=by
 have top:=ar.ok.2
 have ex:bad D<=108656:=by unfold bad;clear*-bound;unfold uz2 at bound;omega
 have rg:(targets D).card+bad D<=2097152:=by
  have u:(targets D).card<=(regular D).card:=Finset.card_image_le
  have v:=wvs D
  unfold bad
  clear*-u v;omega
 obtain ⟨low,hi⟩:=u9h.uCRD bound (by omega)
 have su:uwJ D.n0 D.n1 D.n3<=515:=by unfold uwJ;split_ifs<;>decide
 have edge:106262<=D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=500:=by
  intro h;unfold uwJ;rw[if_pos h]
 have mid:42000<D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=501:=by
  intro h;clear*-h;unfold uwJ;split_ifs<;>omega
 obtain ⟨N,u,l,m,e,a,b,p,ml,sl,dl,tl,el,lv⟩:=
  u9h.uCeq low hi (by unfold bad at ex;clear*-ex;omega) rg su mid edge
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
 (fm:∀j∈U,1478981<=good D P S t j C+loss)
 (ok:∀j∈U,∃l c:ℕ,
 uij D r t u ix l c s/\2241<=l/\
 c+(S j).natDegree<=r.natDegree/\1478981<=good D P S t j C+l):
 U.card<=B+7651:=by
 subst s B
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=uDBK ar (span)
 let V:=U.filter fun j=>good D P S t j C<=u9h.wdZ (bad D)
 let W:=U.filter fun j=>¬good D P S t j C<=u9h.wdZ (bad D)
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) (b.wuS (wlT D r t u ix C.card 11)) j j<=m*0x5af3107a4000:=by
  have jp:=b.uAeO a w ct ok fm cn j hj
  have js:1478981<=good D P S t j C+loss:=fm j hj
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
 have hi:W.card<=804001:=by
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
theorem uBAG77 (ct:ChartNative47 D) (tp:uh7 D t)
 (res50:∀n:ugW.Normal D t,u3g D t n.G)
 (b:ugW D U P S r t u ix loss)
 (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
 ∃V⊆U,U.card<=V.card+2*t.natDegree/\
  ∃ (A B:K->K[X]) (g:K[X]),udI D V A B r t u g ix loss/\
  (∀i∈V,∃d:K[X],P i=d*A i/\S i=d*B i)/\
  ∀i∈V,(EuclideanDomain.gcd (S i) (P i)).natDegree+(B i).natDegree<=r.natDegree/\
  uff D (P i) (S i*t) t⊆uff D (A i) (B i*t) t:=by
 obtain ⟨n⟩:=ugW.uAi7 ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim77 U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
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
theorem uBAG (ct:ChartNative47 D) (tp:uh7 D t)
 (res50:∀n:ugW.Normal D t,u3g D t n.G)
 (b:ugW D U P S r t u ix loss)
 (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
 ∃V⊆U,U.card<=V.card+4*t.natDegree/\
  ∃ (A B:K->K[X]) (g:K[X]),udI D V A B r t u g ix loss/\
  (∀i∈V,∃d:K[X],P i=d*A i/\S i=d*B i)/\
  ∀i∈V,(EuclideanDomain.gcd (S i) (P i)).natDegree+(B i).natDegree<=r.natDegree/\
  uff D (P i) (S i*t) t⊆uff D (A i) (B i*t) t:=by
 obtain ⟨V,sub,bound,rest⟩:=uBAG77 ct tp res50 b pair
 exact ⟨V,sub,by omega,rest⟩
end
section
theorem uDK2 (wide:2241<=loss) (ct:ChartNative47 D) (cap:∀i,D.k i<=3) (ar:Area D)
 (p:ugW D U P S r t u ix loss)
 (tp:uh7 D t) (res50:∀n:ugW.Normal D t,u3g D t n.G)
 (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i))
 (small:t.natDegree+ix<=10000)
 (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
 (ha:(D.gj 2).natDegree+4*ix+5242874<=D.W_F)
 (hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.W_F)
 (s:ℤ) (B:ℕ) (sl:s=uwJ D.n0 D.n1 D.n3) (ts:B=wcM (udI.Ledger.bad D)-900000)
 (excl50:Finset I) (cn:excl50.card=D.n0) (zero:∀i∈excl50,D.k i=0)
 (ok:∀i∈U,∃l:ℕ,udI.Ledger.uij D r t u ix l
  (EuclideanDomain.gcd (S i) (P i)).natDegree s/\
  2241<=l/\l<=loss/\1478981<=((uff D (P i) (S i*t) t)\excl50).card+l):
 U.card<=B+47651:=by
 obtain ⟨V,sub,sz,A,C,h,a,_,clean⟩:=uBAG ct tp res50 p pair
 obtain ⟨e⟩:=a.ledger ct cap (udI.uAhO ct (by clear*-small;omega) ha hb) excl50 zero
 obtain ⟨M,w⟩:=udI.ground (U:=V) (D:=D) (P:=A) (S:=C)
  (r:=r) (t:=t) (u:=u) (g:=h)
 have news(i:K)(hi:i∈V): ∃l c:ℕ,udI.Ledger.uij D r t u ix l c s/\2241<=l/\
  c+(C i).natDegree<=r.natDegree/\l<=loss/\1478981<=udI.Ledger.good D A C t i excl50+l:=by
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
