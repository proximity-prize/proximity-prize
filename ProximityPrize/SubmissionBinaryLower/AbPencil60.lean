import ProximityPrize.SubmissionBinaryLower.AbRank60
set_option Elab.async false
set_option linter.all false
section UnitAbRel60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
set_option maxHeartbeats 1550000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace AXl
open ucb
variable {r:f.ARE} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+*F}
variable {g:s.AXl} {p:Aga (s:=s) r}
namespace Measure
variable {t B j d o β m w k l v c z:ℤ} (h:Measure t B j d o β m w k l v)
 (hc:c+z<=k-l) (hn:0<=c)
 (A9E:1000000*(k-l)+1189100*l-1098466*v-78933*z<294264000000)
include h hc hn A9E
theorem PeU {f:ℤ} (offset:2*d+o+4*v+5+2*f<=2*k) (tr:4*v<=B) (wr:1000*k+275*l<=317986000+1200*v) (mu:1000000*(k-l)+1175133*l-1103560*v-85519*z<291180000000)
 (bd:4*β+l<=k+m)
 (δ:ℤ) (g1:2*t+B+2*δ<=4*k) (g2:4*β+l+o<=k+m+δ) (g3:0<=δ)
 (U:ℤ) (bu:4*U+l<=k+m+3) (X7:4*U+2097163+8*v<=8*k):
  48*U+48*β+24*B+44*l+48*w+m+8*f<16*j+24*d+140*v:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
theorem Foq (Gzo:1000000*(k-l)+1127000*l-1068800*v-95867*z<287931000000) (tr:4*v<=B) {U:ℤ} (pu:4*U+l<=k+m+3) (tt:t<=686000) {W:ℤ} (wu:4*W+2097156+B<=2*t+4*k):
  4*(3*U+2*β+2*W)+6*B+4*l+8*w+3*m+2*c<2*j+4*d+38*v+2097152:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end Measure
namespace Cut60
structure Info (j d B l e yy:ℤ):Prop where
 nn:0<=d/\0<=B/\0<=l/\0<=yy
 high:3*yy<=e
 AB3:0<yy->yy=1/\4<=B/\(e%2=1->5<=B+l)
 even:j%2=0
 odd:e%2=1->1<=B+l
variable {j d B l e yy D:ℤ} (h:Info j d B l e yy)
include h
set_option maxHeartbeats 4200000 in
theorem Pcv (small:j<=1+e) (K6:0<yy→e=3->j=4→d<=0) (K4:0<yy→e≠5) (zl:0<yy→l=0)
 (n u t:ℤ) (an:yy<=n) (nd:2*d+9*yy<=4*n+B)
 (Lw:n<=u) (ae:2*d+6*yy+l+e<=4*u+B)
 (bt:yy<=t) (bt0:e+yy-1<=4*t)
 (off:ℤ) (on:0<=off) (A5B:e=1→l=0->B<=2->j=2->1<=off)
 (Ov:(yy=0/\(e%4=2\/e%4=3))\/(yy=1/\(e%4=1\/e%4=2))->3*n+3*(yy+1)+(e-3*yy)/4<=D)
 (AAO:3*n+3*yy+min (u-n) (t-yy)<=D):
 16*j+24*d+140*yy<=16*D+24*B+44*l+e+80*((e-3*yy)/4)+8*off:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hY:0<yy
 .obtain ⟨y1,_,bo⟩:=p hY
  have:=K4 hY
  have hl0:=zl hY
  have Lo:=K6 hY
  by_cases h1:e%4=1
  .have:=Ov (.inr ⟨y1,.inl h1⟩);have:=bo (by omega);lia
  by_cases h2:e%4=2
  .have:=Ov (.inr ⟨y1,.inr h2⟩);lia
  by_cases h3:e%4=3
  .have:=bo (by omega);by_cases h:e=3<;>by_cases h2:j=4<;>lia
  lia
 by_cases s:e=1
 .have m:=hx1 (by omega)
  by_cases a:l=0
  .by_cases b:B<=2
   .by_cases f:j=2
    .have:=A5B s a b f;lia
    lia
   lia
  lia
 by_cases h2:e%4=2
 .have:=Ov (.inl ⟨by lia,.inl h2⟩);lia
 by_cases h3:e%4=3
 .have:=Ov (.inl ⟨by lia,.inr h3⟩);have:=hx1 (by omega);lia
 by_cases he:e%2=1
 .have:=hx1 he;lia
 lia
theorem O1m (Qm:1+e<j \/0<yy/\ e=3/\ j=4/\ 0<d) (K4:0<yy→e≠5) (zl:0<yy→l=0)
 (w:ℤ) (hw:0<=w) (B1G:2*w+6*yy+(e+2)/4-yy<=D)
 (Ov:(yy=0/\(e%4=2\/e%4=3))\/(yy=1/\e%4=2)->2*w+6*yy+(e+2)/4-yy+5<=D)
 (extra:0<yy→e=4->B=4->2*w+7<=D)
 (K2:4*d+2*j+(if w=0 then 2 else 3)*yy<=4*w+B+3*l+2*e):
 16*j+24*d+140*yy<=16*D+24*B+44*l+e+80*((e-3*yy)/4):=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hY:0<yy
 .obtain ⟨y1,_,bo⟩:=p hY
  have:=K4 hY
  have:=zl hY
  by_cases h2:e%4=2
  .have:=Ov (.inr ⟨y1,h2⟩);split_ifs at K2<;>lia
  by_cases he:e%2=1
  .have:=bo he;by_cases e3:e=3<;>split_ifs at K2<;>lia
  by_cases four:e=4/\B=4
  .have:=extra hY four.1 four.2;split_ifs at K2<;>lia
  by_cases hB:B<=4<;>split_ifs at K2<;>lia
 by_cases h2:e%4=2
 .have:=Ov (.inl ⟨by lia,.inl h2⟩);split_ifs at K2<;>lia
 by_cases h3:e%4=3
 .have:=Ov (.inl ⟨by lia,.inr h3⟩);have:=hx1 (by omega);split_ifs at K2<;>lia
 by_cases he:e%2=1
 .have:=hx1 he;split_ifs at K2<;>lia
 split_ifs at K2<;>lia
theorem six (low:j<=1+e ->6*d+27*yy<=4*D+3*B)
 (hi:1+e<j ->4*d+2*j+11*yy<=2*D+B+3*l+2*e):
  8*j+12*d+76*yy<=8*D+12*B+12*l+8*e:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hx:j<=1+e
 .have a:=low hx
  by_cases hY:0<yy
  .obtain ⟨_,_,bo⟩:=p hY
   by_cases he:e%2=1
   .have:=bo he;omega
   omega
  by_cases he:e%2=1
  .have odd:=hx1 he
   by_cases hb:B=1
   .have:6*d<=4*D+2:=by omega
    omega
   omega
  omega
 have:=hi (by omega)
 by_cases hY:0<yy
 .obtain ⟨_,_,_⟩:=p hY;omega
 omega
theorem four (zl:0<yy->l=0) (low:j<=1+e->4*d+18*yy<=4*D+2*B)
 (hi:1+e<j ->4*d+2*j+13*yy<=4*D+B+3*l+2*e):
  2*j+4*d+38*yy<=4*D+6*B+4*l+3*e:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hx:j<=1+e
 .have:=low hx
  by_cases hY:0<yy
  .obtain ⟨_,_,bo⟩:=p hY
   have hl:=zl hY
   by_cases he:e%2=1
   .have:=bo he;omega
   omega
  by_cases he:e%2=1
  .have:=hx1 he;omega
  omega
 have:=hi (by omega)
 by_cases hY:0<yy
 .obtain ⟨_,_,bo⟩:=p hY
  have hl:=zl hY
  by_cases he:e=3
  .have:=bo (by omega);omega
  omega
 omega
end Cut60
namespace Cut60
theorem O07 {j d B l e y b Q A D N:ℤ} (h:Info j d B l e y)
 (node:N<=1) (bb:0<=b) (bp:b+2*y<=B) (par:(b+l+e)%2=0)
 (dq:d+y<=Q) (ae:4*A+b=2*Q+l+e)
 (n:ℤ) (hn:n=(e-3*y)/4)
 (lo:4*(A-n)+4*((e-4*n+2)/4)+5*n<=D)
 (A5B:0<N->y=0→e%4=1->j=e+1→l=0→d+1<=Q\/4*(A-n)+4*((e-4*n+2)/4)+5*n+1<=D)
 (hi:N+e<j->∃w:ℤ,0<=w/\2*j+4*d<=4*w+b+3*l+2*e/\2*w+8*((e-4*n+2)/4)+5*n<=D):
 8*j+16*d+52*y<=8*D+8*B+20*l:=by
 obtain ⟨⟨_,_,_,_⟩,high,pos,even,odd⟩:=h
 have yy:y<=1:=by by_cases hy:0<y;exact (pos hy).1.le;omega
 have r:3*y<=e-4*n/\ e-4*n<=3*y+3:=by omega
 have nn:0<=n:=by omega
 by_cases bn:N+e<j
 .obtain ⟨w,_,a,q⟩:=hi bn
  by_cases hy:0<y
  .obtain ⟨_,_,bo⟩:=pos hy
   have rev:8*e+52*y+4*b<=64*((e-4*n+2)/4)+40*n+8*B+8*l:=by
    by_cases hr:e%2=1
    ·have:=bo hr;omega
    omega
   linarith only[rev,a,q]
  by_cases e1:e-4*n=1
  .by_cases b1:b=1
   ·omega
   omega
  omega
 by_cases hy:0<y
 .have:=pos hy;omega
 by_cases save:e%4=1∧j=e+1∧l=0
 .obtain ⟨m,jj,ll⟩:=save
  rcases A5B (by omega) (by omega) m jj ll with u|u<;>omega
 omega
theorem SKG {t B j d o β m w k l v:ℤ}
 (h:Measure t B j d o β m w k l v)
 (wr:1000*k+278*l<=317876000+1210*v)
 (tr:4*v<=B)
 (bd:4*β+l<=k+m)
 (U:ℤ) (bu:4*U+l<=k+m+3):
 32*U+32*β+8*B+20*l+16*w<8*j+16*d+52*v:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end Cut60
namespace Measure
theorem EYF {t B j d o β m w k l v c z:ℤ} (h:Measure t B j d o β m w k l v)
 (hc:c+z<=k-l) (hn:0<=c)
 (A9E:1000000*(k-l)+1189100*l-1098466*v-78933*z<294264000000)
 (FV5:1000000*(k-l)+1148640*l-1098530*v-95867*z<287460000000)
 (Gzo:1000000*(k-l)+1127000*l-1068800*v-95867*z<287931000000)
 (Hro:k-l-z+2097166+11*v<=7*k+l)
 (wr:1000*k+275*l<=317986000+1200*v) (bd:4*β+l<=k+m) (bound:4*v+2*t+2097156+B<=10*k+4*l):
 192*k+96*β+72*B+120*l+36*m+24*c+96*w+4800<48*j+48*d+576*v+50331912:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end Measure
namespace Ars
variable {z:K}
theorem uwi (y:Ars g p z) (i:K→+*F) (x:F):
 let k:=(v4 i x y.E+2)/4
 At4 i x y.A k/\At4 i x y.β k:=by
 intro k
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
 have vb0:=((jA i x (f.a z)).mul (a4 i x y.E)).deriv
 rw[<-bp] at vb0
 have vb:=vb0 (pow_ne_zero _ y.bn)
 rw[AJp i x y.bn] at vb
 have u:y.A^4=LY.derivative*f.a z*y.E+LY*y.β^4:=by
  rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have va0:At4 i x (y.A^4) (v4 i x y.E-1):=by
  rw[u]
  exact At4.add (((jA i x (LY.derivative*f.a z)).mul (a4 i x y.E)).weaken (by omega))
   (((jA i x LY).mul vb0).weaken (by omega))
 have va:=va0 (pow_ne_zero _ y.an)
 rw[AJp i x y.an] at va
 constructor<;>intro _<;>unfold k<;>omega
theorem Jq1 (y:Ars g p z) (i:K→+*F) (x:F):
 At4 i x (y.A*p.dd g z+y.β*p.FF z) (v4 i x g.t+(v4 i x y.E+2)/4):=by
 let L:=y.A*p.dd g z+y.β*p.FF z
 let γ:=C y.w.γ
 have ae:γ^2*f.a z*y.E=y.A^4+LY*y.β^4:=by
  unfold γ
  rw[<-map_pow,y.w.mg,<-y.w.md,y.aeq]
 have row:=s.Ci7 z y.hz
 rw[g.dn,g.Doz] at row
 obtain ⟨P,ep⟩:=row
 let M:=y.A^2*p.FF z^2+LY*y.β^2*(p.dd g z)^2+γ*y.c.n*g.hz z*g.t
 have eq:M^2+LY*L^4=g.t^4*(γ^2*y.E*r.l*P):=by
  unfold M L
  rw[Jmf,<-ae,<-p.oI g z,y.mm]
  linear_combination γ^2*y.E*r.l*g.t^2*ep
 have df:=congrArg derivative eq
 rw[derivative_add,uc9,zero_add,derivative_mul,ufG,
  mul_zero,add_zero,derivative_mul (f:=g.t^4),ufG,zero_mul,zero_add,y.w.md] at df
 have h:=(((((jA i x (γ^2)).mul (a4 i x y.E)).mul (jA i x r.l)).mul (jA i x P))).deriv
 have left:=((a4 i x g.t).pow 4).mul h
 rw[<-df] at left
 intro ln
 have n:=left (mul_ne_zero (C_ne_zero.mpr y.w.mn) (pow_ne_zero 4 ln))
 rw[AEW i x (C_ne_zero.mpr y.w.mn) (pow_ne_zero 4 ln),DFJ,AJp i x ln] at n
 omega
variable (y:Ars g p z) (i:K→+*F) (x:F)
theorem LKN (pos:0<v4 i x (loc (Yx.ueZ y.D))):v4 i x y.E≠5:=by
 have nn:=vnn i x (loc (ueL y.σ))
 have off:=vnn i x (loc (off y.σ))
 have low:=Yx.D9F i x pos
 have de:=vnn i x (delta y.σ)
 have na:=vnn i x (y.D.gj 2)
 have nb:=vnn i x (y.D.gj 1)
 have vs:=CC7 i x y.σ
 have vn:=(Yx.ukH i x pos).1
 obtain ⟨a,b,ov⟩:=y.w.u9E i x pos
 have p:=y.c
 have ta:=DUa i x (pow_ne_zero 4 p.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en)
  (mul_ne_zero ARA (pow_ne_zero _ p.bn)) p.a4
 rw[AJp i x p.an,AEW i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en,
   AEW i x (C_ne_zero.mpr y.w.mn) y.D.ucc,DFJ,AEW i x ARA (pow_ne_zero _ p.bn),AJp i x p.bn] at ta
 norm_num at ta
 change v4 i x y.w.E≠5
 lia
def Fn8:Prop:=1+v4 i x y.E<v4 i x y.J \/
 0<v4 i x (loc (Yx.ueZ y.D))/\ v4 i x y.E=3/\ v4 i x y.J=4/\ 0<v4 i x y.Δ
theorem LJr (hi:y.Fn8 i x):
  g.hz z≠0/\v4 i x g.t+v4 i x y.E+v4 i x r.l=
   2*v4 i x y.Δ+v4 i x y.J+v4 i x (g.hz z):=by
 rcases hi with hi | ⟨pos,ee,jj,dd⟩
 .have:=BXR i x
  exact y.Bc0 i x (by omega)
 have vn:=(Yx.ukH i x pos).1
 have o:=(y.w.IEk i x y.c pos).1
 change 3+_<=v4 i x y.E at o
 have l:=Yx.D9F i x pos
 have vs:=CC7 i x y.σ
 obtain ⟨j,hj,hx⟩:=Bwa i x pos
 have rr:=(y.w.Jt3 i x j hx (Finset.mem_filter.mp hj).2).1
 have dr:At4 i x (delta y.σ) 1:=by
  intro _
  rw[<-y.dd2,AJp i x y.dn]
  omega
 have rr':At4 i x (y.σ.R+delta y.σ*f.msg z) 1:=by
  have v:=(rr.weaken (show 1<=v4 i x (loc (ueL y.σ)) by omega)).add
    ((dr.mul (jA i x (C (y.D.y j)))).weaken (show (1:ℤ)<=1+0 by omega))
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at v
  exact v.add ((dr.mul (jA i x _)).weaken (by omega))
 have a:At4 i x (y.J*(y.σ.R+delta y.σ*f.msg z)) (v4 i x (y.E*LY)+1):=by
  rw[AEW i x y.en ARA]
  exact ((a4 i x y.J).mul rr').weaken (by omega)
 obtain ⟨n,b⟩:=M79 i x _ _ _ _ _ (mul_ne_zero (mul_ne_zero y.dn' y.jn) f.hn)
  g.tn y.M8E (mul_ne_zero y.en ARA) a
 rw[AEW i x (mul_ne_zero y.dn' y.jn) f.hn,AEW i x y.dn' y.jn,
  <-y.dd2,AJp i x y.dn,AEW i x y.en ARA,<-r.hl,AEW i x f.hn (low (r:=r))] at b
 exact ⟨n,by omega⟩
theorem Ilu (hi:y.Fn8 i x \/v4 i x LY+v4 i x y.E<v4 i x y.J) {m:ℤ}
 (fm:At4 i x (p.FF z) m) (dm:At4 i x (p.dd g z) m):
  4*v4 i x y.Δ+2*v4 i x y.J<=
  4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+3*v4 i x r.l+2*v4 i x y.E:=by
 have hv:=BXR i x
 obtain ⟨hn,hc⟩:=hi.elim (y.LJr i x) (y.Bc0 i x)
 have e:=s.Ci7 z y.hz
 rw[g.dn,g.Doz] at e
 have u:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.oI g z]
  exact (fm.pow 4).add (((jA i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=u (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[AEW i x (pow_ne_zero 2 g.tn) n,AJp i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*max 0 (v4 i x g.t-m)
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=Asa i x n e
  rw[AJp i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((jA i x r.l).mul ab).weaken (by omega)).add
    (((jA i x _).mul v).weaken (by unfold L;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.Bsc) (pow_ne_zero 2 hn))
 rw[AEW i x (mul_ne_zero n y.Bsc) (pow_ne_zero 2 hn),AEW i x n y.Bsc,AJp i x hn] at b
 unfold L at b
 omega
theorem O1l (hi:1+v4 i x y.E<v4 i x y.J) {M:K[X]} (mn:M≠0)
 (fd:g.t∣M*p.FF z) (dd:g.t∣M*p.dd g z)
 (B1G:v4 i x (loc (Yx.ueZ y.D))<=v4 i x M)
:
  2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (Yx.ueZ y.D))<=
   4*v4 i x M+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 let m:=v4 i x g.t-v4 i x M
 have fm:At4 i x (p.FF z) m:=by
  intro n
  have h:=Asa i x (mul_ne_zero mn n) fd
  rw[AEW i x mn n] at h
  unfold m;omega
 have dm:At4 i x (p.dd g z) m:=by
  intro n
  have h:=Asa i x (mul_ne_zero mn n) dd
  rw[AEW i x mn n] at h
  unfold m;omega
 let u:=v4 i x (loc (Yx.ueZ y.D))
 have un:0<=u:=vnn ..
 have aa:At4 i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  .have h:=(y.w.u9E i x pos).1
   have e:=(Yx.ukH i x pos).2
   rw[y.a];unfold u;omega
  have:=vnn i x (f.a z);omega
 change u<=_ at B1G
 have hv:=BXR i x
 obtain ⟨hn,hc⟩:=y.Bc0 i x (by omega)
 have e:=s.Ci7 z y.hz
 rw[g.dn,g.Doz] at e
 have K7:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.oI g z]
  exact (fm.pow 4).add (((jA i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=K7 (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[AEW i x (pow_ne_zero 2 g.tn) n,AJp i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*v4 i x M+u
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=Asa i x n e
  rw[AJp i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((jA i x r.l).mul ab).weaken (by omega)).add
    ((aa.mul v).weaken (by unfold L m;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.Bsc) (pow_ne_zero 2 hn))
 rw[AEW i x (mul_ne_zero n y.Bsc) (pow_ne_zero 2 hn),AEW i x n y.Bsc,AJp i x hn] at b
 unfold L at b
 unfold u at*
 omega
theorem Da6 (hi:y.Fn8 i x) {m:ℤ}
 (fm:At4 i x (p.FF z) m) (dm:At4 i x (p.dd g z) m)
 (B1G:v4 i x (loc (Yx.ueZ y.D))<=max 0 (v4 i x g.t-m)):
  2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (Yx.ueZ y.D))<=
   4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 let u:=v4 i x (loc (Yx.ueZ y.D))
 have un:0<=u:=vnn ..
 have aa:At4 i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  .have h:=(y.w.u9E i x pos).1
   have e:=(Yx.ukH i x pos).2
   rw[y.a];unfold u;omega
  have:=vnn i x (f.a z);omega
 change u<=_ at B1G
 have hv:=BXR i x
 obtain ⟨hn,hc⟩:=y.LJr i x hi
 have e:=s.Ci7 z y.hz
 rw[g.dn,g.Doz] at e
 have K7:At4 i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.oI g z]
  exact (fm.pow 4).add (((jA i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:At4 i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=K7 (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[AEW i x (pow_ne_zero 2 g.tn) n,AJp i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*(max 0 (v4 i x g.t-m))+u
 have ab:At4 i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=Asa i x n e
  rw[AJp i x g.tn] at t
  unfold L;omega
 have cost:At4 i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact (((jA i x r.l).mul ab).weaken (by omega)).add
    ((aa.mul v).weaken (by unfold L;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.Bsc) (pow_ne_zero 2 hn))
 rw[AEW i x (mul_ne_zero n y.Bsc) (pow_ne_zero 2 hn),AEW i x n y.Bsc,AJp i x hn] at b
 unfold L at b
 unfold u at*
 omega
theorem SRL (nt:v4 i x g.t=0) (nm:v4 i x LY=0) (fn:p.FF z≠0)
 {D:ℤ} (row:min (v4 i x y.A) (v4 i x y.β)<=D):
 12*v4 i x y.Δ+8*v4 i x y.J<=24*v4 i x (p.FF z)+48*D:=by
 have dn:0<=D:=by have:=vnn i x y.A;have:=vnn i x y.β;omega
 have vn:=vnn i x (f.a z)
 have ee:=vnn i x y.E
 have ev:=y.Fo9 i x
 have an:=f.an z y.hz
 have common:v4 i x (f.a z)+v4 i x y.E-1<=4*D:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[AJp i x y.bn] at vb
  have u:y.A^4=LY.derivative*f.a z*y.E+LY*y.β^4:=by
   rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have va0:At4 i x (y.A^4) (v4 i x (f.a z)+v4 i x y.E-1):=by
   rw[u]
   exact At4.add ((((jA i x LY.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken (by omega))
     (((jA i x _).mul vb0).weaken (by omega))
  have va:=va0 (pow_ne_zero _ y.an)
  rw[AJp i x y.an] at va
  omega
 by_cases d:0<v4 i x y.Δ
 case neg=>
  have v:=y.vj i x
  have f0:=vnn i x (p.FF z)
  omega
 have d2:0<v4 i x (delta y.σ):=by rw[<-y.dd2,AJp i x y.dn];omega
 obtain ⟨rn,rp⟩:=D1u i x y.σ d2
 have bound:v4 i x y.J+v4 i x y.σ.R<=v4 i x y.E:=by
  have h:At4 i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply At4.add
   .apply At4.weaken ((a4 i x y.σ.R).mul (jA i x g.t))
    omega
   apply At4.weaken ((a4 i x (delta y.σ)).mul (jA i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) ARA)
  rw[AEW i x (mul_ne_zero g.tn y.en) ARA,AEW i x g.tn y.en] at b
  omega
 have nn:=vnn i x y.σ.R
 have ar:=GXE i x y.σ d2
 rw[<-y.a] at ar
 have K3:=pow_ne_zero 2 ARA
 have ff:=pow_ne_zero 4 fn
 have dv:=Asa i x (mul_ne_zero (mul_ne_zero an rn) (mul_ne_zero K3 ff)) y.IfF
 rw[<-y.dd2,AJp i x y.dn,AEW i x (mul_ne_zero an rn) (mul_ne_zero K3 ff),
   AEW i x an rn,AEW i x K3 ff,AJp i x fn,AJp i x ARA] at dv
 have M5:=vnn i x (p.FF z)
 by_cases low:D=0<;>omega
private theorem LP {a b L e j d r D w A H M:ℤ}
 (n:0<=a) (nz:0<=w) (ll:0<=L) (mn:0<=M)
 (mm:2*M=b+L+e) (aa:a+M<=j+1) (jj:j<=e)
 (bound:j+r<=e) (move:2*d<=a+r+4*w)
 (sel:a+e-1<=4*D) (hd:d<=H) (eq:4*A+b=2*H+L+e)
 (ready:0<w->4*A<=a+e):
 4*d+2*j<=2*e+4*D+4*w:=by
 by_cases h:0<w
 .have ha:A<=D:=by have:=ready h;omega
  by_cases ht:2*a+4*w<=4*D<;>omega
 have p:2*a<=4*D+2:=by omega
 by_cases he:j=e<;>omega
theorem SRM (nt:v4 i x g.t=0) (nm:v4 i x LY=0) (fn:p.FF z≠0)
 {D:ℤ} (row:min (v4 i x y.A) (v4 i x y.β)<=D)
 (ready:0<v4 i x (p.FF z)->v4 i x y.A<=v4 i x y.β):
  4*v4 i x y.Δ+2*v4 i x y.J<=2*v4 i x y.E+4*D+4*v4 i x (p.FF z):=by
 have dn:0<=D:=by have:=vnn i x y.A;have:=vnn i x y.β;omega
 have nz:=vnn i x (p.FF z)
 have j:=y.vj i x
 by_cases d:0<v4 i x y.Δ
 case neg=>omega
 have an:=f.an z y.hz
 have common:v4 i x (f.a z)+v4 i x y.E-1<=4*D:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[AJp i x y.bn] at vb
  have u:y.A^4=LY.derivative*f.a z*y.E+LY*y.β^4:=by
   rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have va0:At4 i x (y.A^4) (v4 i x (f.a z)+v4 i x y.E-1):=by
   rw[u]
   exact At4.add ((((jA i x LY.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken (by omega))
     (((jA i x _).mul vb0).weaken (by omega))
  have va:=va0 (pow_ne_zero _ y.an)
  rw[AJp i x y.an] at va
  omega
 have d2:0<v4 i x (delta y.σ):=by rw[<-y.dd2,AJp i x y.dn];omega
 obtain ⟨rn,rp⟩:=D1u i x y.σ d2
 have bound:v4 i x y.J+v4 i x y.σ.R<=v4 i x y.E:=by
  have h:At4 i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply At4.add
   .apply At4.weaken ((a4 i x y.σ.R).mul (jA i x g.t))
    omega
   apply At4.weaken ((a4 i x (delta y.σ)).mul (jA i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) ARA)
  rw[AEW i x (mul_ne_zero g.tn y.en) ARA,AEW i x g.tn y.en] at b
  omega
 have K3:=pow_ne_zero 2 ARA
 have ff:=pow_ne_zero 4 fn
 have dv:=Asa i x (mul_ne_zero (mul_ne_zero an rn) (mul_ne_zero K3 ff)) y.IfF
 rw[<-y.dd2,AJp i x y.dn,AEW i x (mul_ne_zero an rn) (mul_ne_zero K3 ff),
   AEW i x an rn,AEW i x K3 ff,AJp i x fn,AJp i x ARA] at dv
 have nn:=C_ne_zero.mpr y.w.mn
 have ag:=f.an z y.hz
 have aeq:=y.aeq
 rw[y.w.md] at aeq
 have h:=DUa i x (mul_ne_zero (mul_ne_zero nn ag) y.en)
  (pow_ne_zero 4 y.an) (mul_ne_zero ARA (pow_ne_zero 4 y.bn)) aeq
 rw[AJp i x y.an,AEW i x ARA (pow_ne_zero 4 y.bn),AJp i x y.bn,
  AEW i x (mul_ne_zero nn ag) y.en,AEW i x nn ag,DFJ] at h
 have v:=y.vqa i x
 rw[<-y.qeq,AJp i x y.qn] at v
 have dh:=Asa i x y.qn y.qd
 have n:=y.vmb i x
 have ok:0<v4 i x (p.FF z)->4*v4 i x y.A<=v4 i x (f.a z)+v4 i x y.E:=by
  intro ff
  have:=ready ff
  omega
 exact LP (vnn i x (f.a z)) nz (vnn i x r.l) (vnn i x y.m) n
  (y.va i x) (by omega) bound (by omega) common dh v ok
end Ars
namespace Batch
variable (b:Batch g p i) {z:K} (hz0:z∈b.W)
include hz0
theorem HaK (x:F) (ht:0<v4 i x b.T):
  Cut60.Info (v4 i x (b.row z hz0).J) (v4 i x (b.row z hz0).Δ) (v4 i x b.B)
  (v4 i x r.l) (v4 i x (b.row z hz0).E) (v4 i x (loc (Yx.ueZ (b.row z hz0).D))):=by
 have h:=b.bv z hz0 x ht
 refine ⟨⟨vnn ..,vnn ..,vnn ..,vnn ..⟩,(b.uuz hz0 x).2,?_,(b.row _ _).Fo9 i x,?_⟩
 .intro a
  obtain ⟨m,k⟩:=b.u9A hz0 x ht a
  have bo:=b.uig z hz0 x ht
  have yo:=(Yx.ukH i x a).2
  have ev:=(b.row z hz0).vmb i x
  have ll:=vnn i x r.l
  exact ⟨yo,by omega,fun _=>by omega⟩
 .intro m
  have e:=(b.row z hz0).vmb i x
  have n:=vnn i x (f.b z)
  have l:=vnn i x r.l
  omega
end Batch
namespace Batch
variable (b:Batch g p i) {z:K}
def H90 (z:K):Prop:=∀x:F,v4 i x b.T=0->0<v4 i x (p.FF z)->v4 i x (b.A z)<=v4 i x (b.β z)
theorem u7I (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0):
 v4 i x LY=0/\v4 i x g.t=0/\v4 i x (loc (Yx.ueZ (b.row z hz).D))=0/\
 v4 i x (p.FF z)<=v4 i x (p.BB z):=by
 have n:=p.fn g _ b.hy
 have f0:=vnn i x (p.FF b.y)
 have t:=vnn i x g.t
 have u:=vnn i x LY
 rw[b.sp,AEW i x (mul_ne_zero ARA g.tn) n,AEW i x ARA g.tn] at ht
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have e:=Asa i x (mul_ne_zero n (b.row z hz).bb) dv
 rw[AEW i x n (b.row z hz).bb] at e
 have h:=(b.uuz hz x).1
 have m:=vnn i x (loc (Yx.ueZ (b.row z hz).D))
 omega
theorem DQi {n:ℕ} (R:Matrix (Fin n) (Fin n) K[X]) (a:Fin n) {q₀:ℤ}
 (x:F) (e:∀j,At4 i x (R a j) q₀):At4 i x R.det q₀:=by
 rw[Matrix.det_apply']
 apply Batch.FWM
 intro σ _
 let c:Fin n->ℤ:=fun j=>if j=a then q₀ else 0
 have h:=uzy.Hgg (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>c (σ j))
  (by
   intro j _
   unfold c
   split
   .rename_i h;rw[h];exact e j
   exact jA i x (R (σ j) j))
 rw[Equiv.sum_comp σ] at h
 simp only[c,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
 simpa only[zero_add] using (jA i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul h
theorem u6S (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(Px (y.D.gj 2)).natDegree
 let c:ℤ:=(Yx.A2k (f.a z)).natDegree
 c+d<=(b.κ:ℤ)-r.l.natDegree/\
 1000000*((b.κ:ℤ)-r.l.natDegree)+1189100*(r.l.natDegree:ℤ)-1098466*(y.D.n3:ℤ)-78933*d<294264000000:=by
 intro y d c
 have un:=y.A9E
 unfold uwT at un
 have core:=Yx.unP _ y.D.ucc
 have ca:=(Aiy y.D).1
 have oY:cost y.D+r.l.natDegree=b.κ:=b.B9O z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,AXZ,Bjm]
 have lo:=y.D.ARc
 unfold cost at ca oY
 norm_num[wY] at lo ca oY
 unfold c d
 rw[y.a]
 omega
theorem RoS (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(Px (y.D.gj 2)).natDegree
 (b.κ:ℤ)-r.l.natDegree-d+2097166+8*y.D.n3<=7*(b.κ:ℤ)+r.l.natDegree/\
 1000000*((b.κ:ℤ)-r.l.natDegree)+1175133*(r.l.natDegree:ℤ)-1103560*(y.D.n3:ℤ)-85519*d<291180000000:=by
 intro y d
 have oY:cost y.D+r.l.natDegree=b.κ:=b.B9O z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,AXZ,Bjm]
 have lo:=y.D.ARc
 unfold cost at oY
 norm_num[wY] at lo oY
 unfold d
 constructor
 .have ev:=y.w.Erh
  have L9:cost y.D+r.l.natDegree=b.κ:=b.B9O z hz
  omega
 by_contra h
 apply y.Lp5
 unfold ujH
 iterate 9 right
 left
 iterate 6 right
 left
 have ex:=Int.natCast_nonneg (ucu.sK y.D)
 omega
theorem Ih1 (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(Px (y.D.gj 2)).natDegree
 (b.κ:ℤ)-r.l.natDegree-d+2097166+11*y.D.n3<=7*(b.κ:ℤ)+r.l.natDegree/\
 1000000*((b.κ:ℤ)-r.l.natDegree)+1177491*(r.l.natDegree:ℤ)-1093916*(y.D.n3:ℤ)-82106*d<292537000000:=by
 intro y d
 have oY:cost y.D+r.l.natDegree=b.κ:=b.B9O z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,AXZ,Bjm]
 have lo:=y.D.ARc
 unfold cost at oY
 norm_num[wY] at lo oY
 unfold d
 constructor
 .have ev:=y.w.HZq
  have L9:cost y.D+r.l.natDegree=b.κ:=b.B9O z hz
  omega
 by_contra h
 apply y.Lp5
 unfold ujH
 iterate 12 right
 left
 have ex:=Int.natCast_nonneg (ucl.urW y.D).card
 omega
end Batch
section
open uzy
namespace Batch
variable (b:Batch g p i) {z:K}
section
def EsD (a:Fin 6) (d:Bool):Prop:=a≠5\/d=false
def Shape (R:Six) (d:Bool):Prop:=∀j,EsD j d->∃z∈b.W,R j=pt (b.A z) (b.β z) (C (z^q))
theorem Jix (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 let u:=v4 i x (loc (Yx.ueZ y.D))
 ∃n:ℤ,u<=n/\2*v4 i x y.Δ+5*u<=4*n+v4 i x b.B/\
  ∀z∈b.W,At4 i x (b.A z) n/\At4 i x (b.β z) u:=by
 intro y u
 let n:=max u ((2*v4 i x y.Δ+5*u-v4 i x b.B+3)/4)
 refine ⟨n,le_max_left ..,by unfold n;omega,?_⟩
 intro w hw
 have e:=b.MsX hz hw x ht
 change 2*v4 i x y.Δ+5*u<=_ at e
 by_cases t:0<u
 .have h:=b.GAx hz hw x t
  have:=(Yx.ukH i x t).2
  change u=1 at this
  constructor<;>intro nz<;>unfold n at*<;>omega
 have a:=vnn i x (b.A w)
 have b1:=vnn i x (b.β w)
 constructor<;>intro nz<;>unfold n at*<;>omega
theorem Dog (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {d:Bool} {R:Six} (SP:b.Shape R d) (dn:R.det≠0):
 let y:=b.row z hz
 let u:=v4 i x (loc (Yx.ueZ y.D))
 5*u<=v4 i x R.det/\
 (d=false->6*v4 i x y.Δ+27*u<=4*v4 i x R.det+3*v4 i x b.B)/\
 4*v4 i x y.Δ+18*u<=4*v4 i x R.det+2*v4 i x b.B:=by
 intro y u
 obtain ⟨n,un,c,e⟩:=b.Jix hz x ht
 change u<=n at un
 change 2*v4 i x y.Δ+5*u<=_ at c
 have u0:0<=u:=vnn ..
 let a:Fin 6->ℤ:=fun j=>if j=5 then -(if d then n else 0) else 0
 have ge:∀j k,At4 i x (R j k) ((if k.val<3 then n else u)+a j):=by
  intro j k
  by_cases h:EsD j d
  .obtain ⟨w,hw,rw0⟩:=SP j h
   have e0:a j=0:=by unfold a;unfold EsD at h;rcases h with h|h<;>simp[h]
   rw[rw0,e0,add_zero]
   exact pte x _ (e _ hw).1 (e _ hw).2 k
  apply (jA i x _).weaken
  simp[a,EsD] at h ⊢
  simp[h.1,h.2]
  split<;>omega
 have t:=FWB R x n u a ge dn
 rw[show (∑j,a j)= -(if d then n else 0) by simp[a]] at t
 cases d<;>simp at t ⊢<;>omega
def CWw (g:s.AXl) (p:Aga (s:=s) r):Fin 4->K[X]:=
 ![g.h 0+p.B 0,g.h 1+p.B 1,p.A 0,p.A 1]
theorem O81 {z:K} (hz:z∈b.W):
 let R:=pt (b.A z) (b.β z) (C (z^q))
 g.t∣(R ⬝ᵥ CRz (CWw g p))/\g.t∣(R ⬝ᵥ CRf (CWw g p)):=by
 intro R
 have t:=(b.row z hz).first.1
 rw[<-b.ae hz,<-b.βe hz] at t
 constructor
 .convert t using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,CRz,CWw,Aga.dd,Aga.FF,Aga.BB,part,AXl.hz,-map_pow]
  ring
 .convert dvd_mul_of_dvd_left t (C (z^q)) using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,CRf,CWw,Aga.dd,Aga.FF,Aga.BB,part,AXl.hz,-map_pow]
  ring
theorem FWs {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 let AE9:=v4 i x (loc (Yx.ueZ y.D))
 2*v4 i x y.Δ+6*AE9+v4 i x r.l+v4 i x (b.row w hw).E<=
   4*v4 i x (b.A w)+v4 i x b.B/\ 3*AE9<=v4 i x (b.row w hw).E:=by
 intro y AE9
 have oY:Yx.ueZ y.D=Yx.ueZ (b.row w hw).D:=by
  unfold Yx.ueZ
  rw[show y.D.k=(b.row w hw).D.k from b.orders z hz w hw]
 have te:3*AE9<=v4 i x (b.row w hw).E:=by
  unfold AE9;rw[oY];exact (b.uuz hw x).2
 refine ⟨?_,te⟩
 have Kw:=b.uig w hw x ht
 rw[<-oY] at Kw
 have eq:=(b.row w hw).vqa i x
 rw[<-b.ae hw,<-(b.oY z hz w hw x ht).2,<-y.qeq,AJp i x y.qn] at eq
 have hi:v4 i x y.Δ+2*AE9<=v4 i x y.Q:=by
  by_cases pos:0<AE9
  .have one:AE9=1:=(Yx.ukH i x pos).2
   rw[one,show (2:ℤ)*1=2 by decide];exact y.w.OoZ i x pos
  have d:=Asa i x y.qn y.qd
  omega
 unfold AE9 at*
 omega
theorem G4J {w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F) (ht:0<v4 i x b.T):
 v4 i x (b.row z hz).E % 4=v4 i x (b.row w hw).E % 4:=by
 obtain ⟨a,d⟩:=b.oY z hz w hw x ht
 have p:=(b.row z hz).vqa i x
 have q:=(b.row w hw).vqa i x
 omega
theorem O0i (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 v4 i x y.E=1 ->v4 i x r.l=0 ->v4 i x b.B<=2 ->v4 i x y.J=2 ->
 1<=v4 i x (loc (off y.σ)):=by
 intro y he hl hB hj
 have bv:=b.bv z hz x ht
 have nb:=vnn i x (f.b z)
 have mm:=y.vmb i x
 have vm:v4 i x y.m=1:=by omega
 have va:v4 i x (f.a z)=0:=by
  have d:=y.va i x
  have na:=vnn i x (f.a z)
  by_contra h
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,Ars.E,Ars.β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[AJp i x y.bn] at vb
  have pa:=f.an z y.hz
  have un:=C_ne_zero.mpr y.w.mn
  have eq:=y.aeq
  rw[y.w.md] at eq
  have eqv:=DUa i x (mul_ne_zero (mul_ne_zero un pa) y.en) (pow_ne_zero _ y.an)
   (mul_ne_zero ARA (pow_ne_zero _ y.bn)) eq
  rw[AEW i x (mul_ne_zero un pa) y.en,AEW i x un pa,DFJ,
    AJp i x y.an,AEW i x ARA (pow_ne_zero _ y.bn),AJp i x y.bn] at eqv
  have nn:=vnn i x LY
  omega
 let P:=f.a z*r.l*y.c.n
 have an:=f.an z y.hz
 have ln:=Ars.low (r:=r)
 have pn:P≠0:=mul_ne_zero (mul_ne_zero an ln) y.c.nn
 have simple:v4 i x P=1:=by
  unfold P
  rw[AEW i x (mul_ne_zero an ln) y.c.nn,AEW i x an ln,<-y.vmn i x,vm,va,hl]
  decide
 have unit:(P.derivative.map i).eval x≠0:=by
  intro KG
  have a:=(GB3 i x pn).mpr ⟨(BJ3 i x pn).mp (by omega),KG⟩
  omega
 have dn:P.derivative≠0:=by intro h;simp[h] at unit
 change v4 i x (loc (off y.σ)^2*P.derivative)=2 at hj
 have n:loc (off y.σ)≠0:=udS _
 rw[AEW i x (pow_ne_zero _ n) dn,AJp i x n,EJj i x unit] at hj
 omega
theorem SPa (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {R:Six} (SP:b.Shape R false) (idx:Fin 6) (K5:R idx=pt (b.A z) (b.β z) (C (z^q)))
 (e:Fin 6->ℤ)
 (rows:∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q))/\
   e a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Yx.ueZ (b.row z hz).D)))/4)
 (sel:e idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (Yx.ueZ (b.row z hz).D)))/4)
 (dn:R.det≠0) (small:¬(b.row z hz).Fn8 i x):
 let y:=b.row z hz
 16*v4 i x y.J+24*v4 i x y.Δ+140*v4 i x (loc (Yx.ueZ y.D))+16*(∑a,e a)<=
 16*v4 i x R.det+24*v4 i x b.B+44*v4 i x r.l+v4 i x y.E+96*e idx+8*v4 i x (loc (off y.σ)):=by
 intro y
 let u:=v4 i x (loc (Yx.ueZ y.D))
 let n:=max u ((2*v4 i x y.Δ+9*u-v4 i x b.B+3)/4)
 have cn:u<=n:=le_max_left ..
 have cu:0<=u:=vnn ..
 have rem (w:K) (hw:w∈b.W):
   let AE9:=(v4 i x (b.row w hw).E-3*u)/4
   n+AE9<=v4 i x (b.A w)/\u+AE9<=v4 i x (b.β w):=by
  have top (d u L E B A t:ℤ) (hu:u<=1) (ll:0<=L)
     (pa:2*d+6*u+L+E<=4*A+B) (va:(E+2)/4<=A) (vt:(E+2)/4<=t):
     max u ((2*d+9*u-B+3)/4)+(E-3*u)/4<=A/\u+(E-3*u)/4<=t:=by
    omega
  have ha:=((b.row w hw).uwi i x).1 (b.row w hw).an
  have hb:=((b.row w hw).uwi i x).2 (b.row w hw).bn
  rw[<-b.ae hw] at ha
  rw[<-b.βe hw] at hb
  have hu:u<=1:=by
   by_cases pos:0<u
   .exact (Yx.ukH i x pos).2.le
   exact (not_lt.mp pos).trans (by decide)
  exact top _ _ _ _ _ _ _ hu (vnn i x r.l) (b.FWs hz hw x ht).1 ha hb
 let U:=v4 i x (b.A z)
 let V:=v4 i x (b.β z)
 let δ:=min (U-n) (V-u)
 let extra:=fun a=>if a=idx then δ else e a
 have billpt (a:K) (AE9:ℤ) (ru:n+AE9<=v4 i x (b.A a)) (rt:u+AE9<=v4 i x (b.β a)) (k:Fin 6):
     At4 i x (pt (b.A a) (b.β a) (C (a^q)) k) ((if k.val<3 then n else u)+AE9):=by
  exact (pte x (C (a^q)) (a4 i x (b.A a)) (a4 i x (b.β a)) k).weaken
    (by by_cases z:k.val<3
        .rw[if_pos z,if_pos z];exact ru
        rw[if_neg z,if_neg z];exact rt)
 have col:∀j k,At4 i x (R j k) ((if k.val<3 then n else u)+extra j):=by
  intro j k
  unfold extra
  by_cases hj:j=idx
  .rw[if_pos hj,hj,K5]
   exact billpt z δ (by change n+min (U-n) (V-u)<=U;clear * - n U V u;omega)
     (by change u+min (U-n) (V-u)<=V;clear * - n U V u;omega) k
  obtain ⟨w,hw,hj',ee⟩:=rows j
  have hm:=rem w hw
  rw[if_neg hj,hj',ee]
  exact billpt w _ hm.1 hm.2 k
 have AAO:=FWB R x n u extra col dn
 have eq (d:ℤ) (E:Fin 6->ℤ) (k:Fin 6):
     (∑j,if j=k then d else E j)=(∑j,E j)+(d-E k):=by
  have tmp:(fun j=>if j=k then d else E j)=fun j=>E j+(if j=k then d-E k else 0):=by
   funext j
   by_cases ne:j=k
   .rw[ne,if_pos rfl,if_pos rfl];omega
   rw[if_neg ne,if_neg ne,add_zero]
  rw[show (∑j,if j=k then d else E j)=(∑j,(E j+(if j=k then d-E k else 0))) from congrArg (Finset.sum Finset.univ) tmp,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
 unfold extra at AAO
 rw[eq] at AAO
 have av:u<=v4 i x (f.a z):=by
  by_cases UZ:0<u
  .rw[y.a]
   exact (Yx.ukH i x UZ).2.le.trans (y.w.u9E i x UZ).1
  exact (not_lt.mp UZ).trans (vnn ..)
 have L6:v4 i x y.E+u-1<=4*V:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,Ars.E,Ars.β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[AJp i x y.bn] at vb
  unfold V
  rw[b.βe hz]
  change _<=4*v4 i x y.β
  omega
 have Ov (gen:(u=0/\(v4 i x y.E%4=2\/v4 i x y.E%4=3))\/(u=1/\(v4 i x y.E%4=1\/v4 i x y.E%4=2))):
    3*n+3*(u+1)+∑j,e j<=v4 i x R.det:=by
  have col' (j k:Fin 6):At4 i x (R j k) ((if k.val<3 then n else u+1)+e j):=by
   obtain ⟨w,hw,row,eq⟩:=rows j
   have ax:=rem w hw
   have bt:=((b.row w hw).uwi i x).2 (b.row w hw).bn
   rw[<-b.βe hw] at bt
   have cc:=b.G4J hz hw x ht
   change v4 i x y.E%4=_ at cc
   have bw:v4 i x (b.row w hw).E+u-1<=4*v4 i x (b.β w):=by
    let yw:=b.row w hw
    have bp:yw.β^4=(f.a w*yw.E).derivative:=by
     rw[yw.a,Ars.E,Ars.β,<-yw.w.js,yw.c.jj,<-pow_mul]
    have vb0:=((a4 i x (f.a w)).mul (a4 i x yw.E)).deriv
    rw[<-bp] at vb0
    have vb:=vb0 (pow_ne_zero _ yw.bn)
    rw[AJp i x yw.bn] at vb
    have sa:=b.EJg z hz w hw x ht
    have Lx:u<=v4 i x (f.a w):=sa ▸ av
    rw[b.βe hw];change v4 i x yw.E+u-1<=4*v4 i x yw.β;omega
   rw[row]
   apply (pte x _ (a4 i x (b.A w)) (a4 i x (b.β w)) k).weaken
   change e j=(v4 i x (b.row w hw).E-3*u)/4 at eq
   clear * - ax eq gen bt bw cc
   split_ifs<;>omega
  exact FWB R x n (u+1) e col' dn
 have zl:0<u->v4 i x r.l=0:=by
  intro pos
  have t:=Yx.D9F i x pos
  rwa[<-y.lh] at t
 have Gzs:=vnn i x (loc (off y.σ))
 have A5B:=b.O0i hz x ht
 have finish (j d B L m r A t D S BPi off:ℤ) (info:Cut60.Info j d B L m r)
     (sm:j<=1+m) (K6:0<r→m=3->j=4→d<=0) (K4:0<r→m≠5) (zl:0<r→L=0) (ps:2*d+6*r+L+m<=4*A+B) (ft:m+r-1<=4*t)
     (req:BPi=(m-3*r)/4) (on:0<=off) (A5B:m=1→L=0->B<=2->j=2->1<=off):
    let n:=max r ((2*d+9*r-B+3)/4)
    ((r=0/\(m%4=2\/m%4=3))\/(r=1/\(m%4=1\/m%4=2))->3*n+3*(r+1)+S<=D) ->
    n+(m-3*r)/4<=A/\r+(m-3*r)/4<=t ->
    3*n+3*r+(S+(min (A-n) (t-r)-BPi))<=D ->
    16*j+24*d+140*r+16*S<=16*D+24*B+44*L+m+96*BPi+8*off:=by
   intro n Ov rp pd
   have m3:=info.high
   have p:=Cut60.Pcv (D:=D-S+BPi) info sm K6 K4 zl n A t (le_max_left ..) (by unfold n;omega)
     (by omega) ps (by omega) (by omega) off on A5B
     (by intro gg;have:=Ov gg;omega) (by omega)
   omega
 exact finish _ _ _ _ _ _ U V _ _ _ _ (b.HaK hz x ht) (le_of_not_gt fun h=>small (.inl h))
   (fun a b c=>le_of_not_gt fun d=>small (.inr ⟨a,b,c,d⟩)) (y.LKN i x) zl
   (b.FWs hz hz x ht).1 L6 sel Gzs A5B Ov (rem z hz) AAO
theorem Jqm (hz:z∈b.W) (x:F):
  ∃j:Fin 4,CWw g p j≠0/\∀k,At4 i x (CWw g p k) (v4 i x (CWw g p j)):=by
 let V:=(Finset.univ.filter fun j=>CWw g p j≠0)
 have ne:V.Nonempty:=by
  by_contra n
  have e (j:Fin 4):CWw g p j=0:=by
   by_contra h
   exact n ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have a:p.A 0=0:=e 2
  have c:p.A 1=0:=e 3
  exact p.fn g z (b.sub hz) (by simp[Aga.FF,part,a,c])
 obtain ⟨j,hj,mi⟩:=Finset.exists_min_image V (fun j=>v4 i x (CWw g p j)) ne
 exact ⟨j,(Finset.mem_filter.mp hj).2,fun k h=>mi _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
theorem O82 {z:K} (hz:z∈b.W) (x:F):
 let y:=b.row z hz
 let R:=pt (b.A z) (b.β z) (C (z^q))
 let n:=v4 i x g.t+(v4 i x y.E+2)/4
 At4 i x (R ⬝ᵥ CRz (CWw g p)) n/\At4 i x (R ⬝ᵥ CRf (CWw g p)) n:=by
 intro y R n
 have t:=(b.row z hz).Jq1 i x
 rw[<-b.ae hz,<-b.βe hz] at t
 constructor
 .convert t using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,CRz,CWw,Aga.dd,Aga.FF,Aga.BB,part,AXl.hz,-map_pow]
  ring
 .have h:=((jA i x (C (z^q))).mul t)
  rw[zero_add] at h
  convert h using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,CRf,CWw,Aga.dd,Aga.FF,Aga.BB,part,AXl.hz,-map_pow]
  ring
theorem SLZ (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {R:Six} (SP:b.Shape R false) (idx:Fin 6) (K5:R idx=pt (b.A z) (b.β z) (C (z^q)))
 (e:Fin 6->ℤ)
 (rows:∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q))/\
   e a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Yx.ueZ (b.row z hz).D)))/4)
 (sel:e idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (Yx.ueZ (b.row z hz).D)))/4)
 (dn:R.det≠0) (hi:(b.row z hz).Fn8 i x):
 let y:=b.row z hz
 16*v4 i x y.J+24*v4 i x y.Δ+140*v4 i x (loc (Yx.ueZ y.D))+16*(∑a,e a)<=
 16*v4 i x R.det+24*v4 i x b.B+44*v4 i x r.l+v4 i x y.E+96*e idx+8*v4 i x (loc (off y.σ)):=by
 intro y
 let u:=v4 i x (loc (Yx.ueZ y.D))
 let AVr:=(v4 i x y.E+2)/4
 let δ:=u-AVr
 have u0:0<=u:=vnn ..
 have u1:u<=1:=by
  by_cases pos:0<u
  .exact (Yx.ukH i x pos).2.le
  omega
 obtain ⟨j,nj,lo⟩:=b.Jqm hz x
 let c:=CWw g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:At4 i x (p.FF z) m:=by
  exact (lo 2).add (((jA i x (C (z^q))).mul (lo 3)).weaken (by change m<=0+m;omega))
 have d0:At4 i x (p.dd g z) m:=by
  rw[show p.dd g z=c 0+C (z^q)*c 1 by
   simp[c,CWw,Aga.dd,AXl.hz,Aga.BB,part];ring]
  exact (lo 0).add (((jA i x (C (z^q))).mul (lo 1)).weaken (by change m<=0+m;omega))
 have zl:0<u->v4 i x r.l=0:=by
  intro pos
  have t:=Yx.D9F i x pos
  rwa[<-y.lh] at t
 obtain ⟨extra,ex⟩:∃a:ℤ,a=if (u=0/\(v4 i x y.E%4=2\/v4 i x y.E%4=3))\/(u=1/\v4 i x y.E%4=2) then 1 else 0:=⟨_,rfl⟩
 let adj:Fin 6->ℤ:=fun a=>(if a=idx then δ+e idx+extra else 0)-(e a+extra)
 have eq:(∑a,adj a)=δ+e idx-(∑a,e a)-5*extra:=by
  simp only [adj,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
   Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring
 have costs (a:Fin 6):
     (∀k,At4 i x (R a k) (u-adj a))/\
     At4 i x (R a ⬝ᵥ CRz c) (v4 i x g.t+u-adj a)/\
     At4 i x (R a ⬝ᵥ CRf c) (v4 i x g.t+u-adj a):=by
  have row (w:K) (hw:w∈b.W) (Bmq:R a=pt (b.A w) (b.β w) (C (w^q)))
      (KX:u-adj a<=(v4 i x (b.row w hw).E+2)/4):
      (∀k,At4 i x (R a k) (u-adj a))/\
      At4 i x (R a ⬝ᵥ CRz c) (v4 i x g.t+u-adj a)/\
      At4 i x (R a ⬝ᵥ CRf c) (v4 i x g.t+u-adj a):=by
   rw[Bmq]
   have vZ:=b.O82 hw x
   have tt:v4 i x g.t+u-adj a<=v4 i x g.t+(v4 i x (b.row w hw).E+2)/4:=by
    rw[add_sub_assoc]
    exact add_le_add le_rfl KX
   refine ⟨?_,vZ.1.weaken tt,vZ.2.weaken tt⟩
   intro k
   rw[b.ae hw,b.βe hw]
   have t:=(b.row w hw).uwi i x
   exact (pte x (C (w^q)) t.1 t.2 k).weaken (by split<;>exact KX)
  by_cases aa:a=idx
  .apply row z hz (aa.symm ▸ K5)
   rw[aa]
   change u-((if idx=idx then u-AVr+e idx+extra else 0)-(e idx+extra))<=AVr
   rw[if_pos rfl]
   exact (show ∀ p q c d:ℤ,p-(p-q+c+d-(c+d))<=q from by intros;omega) _ _ _ _
  obtain ⟨w,hw,k,ee⟩:=rows a
  apply row w hw k
  change e a=(v4 i x (b.row w hw).E-3*u)/4 at ee
  unfold adj
  rw[if_neg aa,ee]
  have cc:=b.G4J hz hw x ht
  change v4 i x y.E%4=_ at cc
  clear * - u1 cc ex
  rw[ex]
  split_ifs<;>omega
 have entry:∀a k,At4 i x (R a k) (u-adj a):=fun a=>(costs a).1
 have hn:0<=h:=le_max_left ..
 have B1G:2*h+6*u+AVr-u+5*extra<=v4 i x R.det-(∑a,e a)+e idx:=by
  by_cases h0:h=0
  .have col:∀a k,At4 i x (R a k) ((if k.val<3 then u else u)+(-adj a)):=by
    intro a k;exact (entry a k).weaken (by split_ifs<;>omega)
   have p0:=FWB R x u u (fun a=> -adj a) col dn
   rw[Finset.sum_neg_distrib,eq] at p0
   clear * - p0 h0
   unfold δ at p0
   omega
  have hm:h+u+m=v4 i x g.t+u:=by unfold h at*;omega
  have ok:∀a,At4 i x (R a ⬝ᵥ CRz c) (h+u+m-adj a)/\
    At4 i x (R a ⬝ᵥ CRf c) (h+u+m-adj a):=by
   rw[hm];exact fun a=>(costs a).2
  have p0:=M1e (i:=i) (m:=m) (h:=h+u) (y:=u) adj x R dn c j nj rfl ok entry
  rw[eq] at p0
  clear * - p0
  unfold δ at p0
  omega
 have lift77 (UZ:0<u) (em:v4 i x y.E=4) (b4:v4 i x b.B=4):
    2*h+7<=v4 i x R.det-(∑a,e a)+e idx:=by
  have yu:u=1:=(Yx.ukH i x UZ).2
  have da:δ=0:=by unfold δ AVr;rw[em,yu];decide
  have ex0:extra=0:=by rw[ex,em,yu];decide
  have LC:e idx=0:=by
   change e idx=(v4 i x y.E-3*u)/4 at sel
   rw[sel,em,yu]
   decide
  have adj0 (a:Fin 6):adj a= -e a:=by
   simp [adj,LC,ex0,da]
  have ABc:∀a (o:Fin 6),o.val<3->At4 i x (R a o) (u+1-adj a):=by
   intro a o ho
   obtain ⟨w,hw,row,ee⟩:=rows a
   have d:=vnn i x y.Δ
   have ll:=vnn i x r.l
   have hi:2*v4 i x y.Δ+6*u+v4 i x r.l+v4 i x (b.row w hw).E<=
       4*v4 i x (b.A w)+v4 i x b.B:=(b.FWs hz hw x ht).1
   change e a=(v4 i x (b.row w hw).E-3*u)/4 at ee
   rw[row]
   apply (pte x _ (a4 i x (b.A w)) (a4 i x (b.β w)) o).weaken
   rw[if_pos ho]
   rw[adj0 a]
   clear * - hi d ll b4 yu ee
   omega
  by_cases h0:h=0
  .have col:∀a k,At4 i x (R a k) ((if k.val<3 then u+1 else u)+(-adj a)):=by
    intro a k
    by_cases kk:k.val<3
    .rw[if_pos kk];exact (ABc a k kk).weaken (by omega)
    rw[if_neg kk];exact (entry a k).weaken (by omega)
   have x0:=FWB R x (u+1) u (fun a=> -adj a) col dn
   rw[Finset.sum_neg_distrib,eq] at x0
   clear * - x0 da yu ex0 h0
   omega
  have hm:h+u+m=v4 i x g.t+u:=by clear * - h0 h;unfold h at *;omega
  have ok:∀a,At4 i x (R a ⬝ᵥ CRz c) (h+u+m-adj a)/\
    At4 i x (R a ⬝ᵥ CRf c) (h+u+m-adj a):=by
   rw[hm];exact fun a=>(costs a).2
  have p0:=Otj (i:=i) (m:=m) (h:=h+u) (y:=u) adj x R dn c j nj rfl ok entry ABc
  rw[eq] at p0
  clear * - p0 da ex0 yu
  omega
 suffices main:4*v4 i x y.Δ+2*v4 i x y.J+(if h=0 then 2 else 3)*u<=
     4*h+v4 i x b.B+3*v4 i x r.l+2*v4 i x y.E by
  have on:=vnn i x (loc (off y.σ))
  have ep:0<=extra:=by rw[ex];split<;>decide
  have KX:=Cut60.O1m (D:=v4 i x R.det-(∑a,e a)+e idx)
    (b.HaK hz x ht) hi (y.LKN i x) zl h hn (le_trans (le_add_of_nonneg_right (show 0<=5*extra by omega)) B1G)
    (by intro gg;have he1:extra=1:=(by rw[ex,if_pos gg]);simpa[he1,AVr,u,y] using B1G) lift77 main
  unfold y at*
  omega
 have bv:=b.uig z hz x ht
 by_cases h0:h=0
 .rw[if_pos h0]
  have a:=y.Ilu i x (.inl hi) f0 d0
  unfold h m c u y at*
  clear * - bv a
  omega
 rw[if_neg h0]
 have a:=y.Da6 i x hi f0 d0 (show u<=h by omega)
 unfold h m c u y at*
 clear * - bv a
 omega
theorem Pjl (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {d:Bool} {R:Six} (SP:b.Shape R d) (dn:R.det≠0)
 (hi:1+v4 i x (b.row z hz).E<v4 i x (b.row z hz).J):
 let y:=b.row z hz
 let u:=v4 i x (loc (Yx.ueZ y.D))
 let v:=4*v4 i x y.Δ+2*v4 i x y.J
 let e:=v4 i x b.B+3*v4 i x r.l+2*v4 i x y.E
 (d=false->v+11*u<=2*v4 i x R.det+e)/\v+13*u<=4*v4 i x R.det+e:=by
 intro y u v e
 obtain ⟨j,nj,lo⟩:=b.Jqm hz x
 let c:=CWw g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:At4 i x (p.FF z) m:=by
  exact (lo 2).add (((jA i x (C (z^q))).mul (lo 3)).weaken (by change m<=0+m;omega))
 have d0:At4 i x (p.dd g z) m:=by
  rw[show p.dd g z=c 0+C (z^q)*c 1 by
   simp[c,CWw,Aga.dd,AXl.hz,Aga.BB,part];ring]
  exact (lo 0).add (((jA i x (C (z^q))).mul (lo 1)).weaken (by change m<=0+m;omega))
 have cost:v+2*u<=4*h+e:=by
  have bv:=b.uig z hz x ht
  have t:=y.Ilu i x (.inl (.inl hi)) f0 d0
  unfold v h e u
  unfold y at*
  clear * - bv t
  omega
 have low:=(b.Dog hz x ht SP dn).1
 change 5*u<=_ at low
 have u0:0<=u:=vnn ..
 have u1:u<=1:=by
  by_cases pos:0<u
  .exact (Yx.ukH i x pos).2.le
  omega
 by_cases small:h<u
 .have ds:d=false->6*u<=v4 i x R.det:=by
   intro d0
   obtain ⟨n,un,_,rows⟩:=b.Jix hz x ht
   change u<=n at un
   have p0:=FWB R x n u (fun _=>0) (i:=i) (by
    intro j k
    obtain ⟨w,hw,eq⟩:=SP j (.inr d0)
    rw[eq,add_zero]
    exact pte x _ (rows _ hw).1 (rows _ hw).2 k) dn
   simp at p0;omega
  constructor
  .intro hd;have:=ds hd;omega
  omega
 have L7:v+3*u<=4*h+e:=by
  have bv:=b.uig z hz x ht
  have t:=y.Da6 i x (.inl hi) f0 d0 (le_of_not_gt small)
  unfold v h e u
  unfold y at*
  clear * - bv t
  omega
 let δ:=if d then h else 0
 have hn:0<=h:=le_max_left ..
 have ok:∀a,At4 i x (R a ⬝ᵥ CRz c) (h+m-(if a=5 then δ else 0))/\
   At4 i x (R a ⬝ᵥ CRf c) (h+m-(if a=5 then δ else 0)):=by
  intro a
  have e0:=PiY (i:=i) x c lo (R a)
  by_cases ar:EsD a d
  .obtain ⟨w,hw,k⟩:=SP a ar
   rw[k] at e0 ⊢
   obtain ⟨p1,p2⟩:=b.O81 hw
   have t0:0<=if a=5 then δ else 0:=by unfold δ;split_ifs<;>omega
   constructor
   .intro ne
    have l:m<=_:=e0.1 ne
    have a:=Asa i x ne p1
    unfold h;omega
   intro ne
   have l:m<=_:=e0.2 ne
   have a:=Asa i x ne p2
   unfold h;omega
  simp[EsD] at ar
  rw[if_pos ar.1,show δ=h by simp[δ,ar.2],add_sub_cancel_left]
  exact e0
 obtain ⟨n,un,_,rows⟩:=b.Jix hz x ht
 change u<=n at un
 have entry:∀a k,At4 i x (R a k) (u-(if a=5 then δ else 0)):=by
  intro a k
  by_cases ar:EsD a d
  .obtain ⟨w,hw,k0⟩:=SP a ar
   rw[k0]
   apply (pte x _ (rows w hw).1 (rows w hw).2 k).weaken
   change u-_<=if k.val<3 then n else u
   unfold δ;split_ifs<;>omega
  simp[EsD] at ar
  rw[if_pos ar.1,show δ=h by simp[δ,ar.2]]
  exact (jA i x _).weaken (by omega)
 have q:=pivot (i:=i) (m:=m) (h:=h) (y:=u) (δ:=δ) 5 x R dn c j nj rfl ok entry
 clear * - q L7 u0 small δ hn
 unfold δ at*
 cases d<;>simp at*<;>omega
end
section
def EOY (R:Six) (d:Bool):Prop:=∀j,j≠5\/d=false->∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q))
theorem S1m (R:Six) (d:Bool) (h:b.EOY R d):
 ∃L:Six,L.det=R.det/\∀j,j≠5\/d=false->∃z∈b.W,L j=pt (b.A z) (b.β z) (C (z^q)):=by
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
private theorem LL {Q L E N A B U T:ℕ}
 (q:Q+L+E=N+2*A) (m:2*N=B+L+E) (d:4*A=2097152+4*U) (h:2*Q=T):
 2097152+4*U+B=T+L+E:=by omega
private theorem LI (y:Ars g p z) (k:DQI):
 2097152+4*y.β.natDegree+(f.b z).natDegree=
 (f.a z*(f.H*f.b z)).derivative.natDegree+r.l.natDegree+y.E.natDegree:=by
 have q:=congrArg natDegree y.qmu
 rw[natDegree_mul (mul_ne_zero y.qn (Ars.low (r:=r))) y.en,
   natDegree_mul y.qn (Ars.low (r:=r)),natDegree_mul y.c.nn (pow_ne_zero _ y.an),natDegree_pow] at q
 have m:=congrArg natDegree y.mm
 rw[natDegree_pow,natDegree_mul (mul_ne_zero y.Bsc (Ars.low (r:=r))) y.en,
  natDegree_mul y.Bsc (Ars.low (r:=r))] at m
 have h:=congrArg natDegree y.qeq
 rw[natDegree_pow] at h
 exact LL q m (y.HeF k).2.2 h
theorem HeW {z w:K} (hz:z∈b.W) (hw:w∈b.W)
 :
 (b.row w hw).E.natDegree+4*(b.β z).natDegree=
 (b.row z hz).E.natDegree+4*(b.β w).natDegree:=by
 have X7 (x:K) (hx:x∈b.W):
    2097152+4*(b.β x).natDegree+(f.b x).natDegree=
    (f.a x*(f.H*f.b x)).derivative.natDegree+r.l.natDegree+(b.row x hx).E.natDegree:=by
  rw[b.βe hx]
  exact LI (b.row x hx) b.k
 obtain ⟨bb,qq⟩:=b.LKz z hz w hw
 have fz:=X7 z hz
 have fw:=X7 w hw
 clear * - fz fw bb qq
 omega
private theorem LR (y:Ars g p z) (k:DQI):
 4*(y.u k).natDegree<=cost y.D+y.E.natDegree+3:=by
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,Ars.E,Ars.β,<-y.w.js,y.c.jj,<-pow_mul]
 have bd:=natDegree_derivative_le (f.a z*y.E)
 rw[<-bp,natDegree_pow] at bd
 have deg:=(Aiy y.D).1
 rw[<-y.a] at deg
 have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
 have dn:LY.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 have lo:y.u k^4=LY.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (LY.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[<-lo,natDegree_pow] at u
 have ma:(LY.derivative*f.a z*y.E).natDegree<=(f.a z*y.E).natDegree:=by
  rw[mul_assoc]
  exact natDegree_mul_le.trans (by rw[dn,zero_add])
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 exact u.trans (max_le (by omega) (by omega))
theorem GX7 {z w:K} (hz:z∈b.W) (hw:w∈b.W):
 4*(b.u w).natDegree+r.l.natDegree+4*(b.β z).natDegree<=
 b.κ+(b.row z hz).E.natDegree+3+4*(b.β w).natDegree:=by
 let y:=b.row w hw
 have hm:y.E.natDegree+4*(b.β z).natDegree=
    (b.row z hz).E.natDegree+4*(b.β w).natDegree:=b.HeW hz hw
 have st:cost y.D+r.l.natDegree=b.κ:=b.B9O w hw
 have uu:=LR y b.k
 rw[b.ue hw]
 change 4*(y.u b.k).natDegree+_+_<=_
 clear * - uu hm st
 omega
theorem FWz (hz:z∈b.W):4*(b.β z).natDegree+r.l.natDegree<=b.κ+(b.row z hz).E.natDegree:=by
  let y:=b.row z hz
  rw[b.βe hz]
  change 4*y.β.natDegree+_<=b.κ+y.E.natDegree
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,Ars.E,Ars.β,<-y.w.js,y.c.jj,<-pow_mul]
  have bd:=natDegree_derivative_le (f.a z*y.E)
  rw[<-bp,natDegree_pow] at bd
  have deg:=(Aiy y.D).1
  rw[<-y.a] at deg
  have st:cost y.D+r.l.natDegree=b.κ:=b.B9O z hz
  have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
  omega
def D2J (hz:z∈b.W):ℕ:=min 130270 ((b.κ+(b.row z hz).E.natDegree+3-r.l.natDegree)/4)
theorem LVz (R:Six) (SP:b.EOY R true) (hz:z∈b.W)
 (K8:∀w∈b.W,(b.β w).natDegree<=(b.β z).natDegree)
 (W:ℕ) (u:∀k,(R 5 k).natDegree<=2*W):
 R.det.natDegree<=3*b.D2J hz+2*(b.β z).natDegree+2*W:=by
 let B:=(b.β z).natDegree
 let a:Fin 6->ℕ:=fun j=>if j=5 then 2*W else B
 let c:Fin 6->ℕ:=fun k=>if k.val<3 then b.D2J hz-B else 0
 have ub:B<=b.D2J hz:=by
  have:=b.HEH hz
  have:=b.FWz hz
  unfold B D2J
  omega
 have d:=EHM R a c (by
  intro j k
  by_cases t:j=5
  .subst j;exact (u k).trans (by simp[a])
  obtain ⟨v,hv,e⟩:=SP j (.inl t)
  rw[e]
  have uv:(b.u v).natDegree<=b.D2J hz:=by
   have:=b.GX7 hz hv
   have:=K8 _ hv
   have:=b.udg hv
   unfold D2J
   omega
  refine (ptd _ _ _ _ _ uv (K8 _ hv) (natDegree_C _) k).trans ?_
  change (if k.val<3 then b.D2J hz else B)<=a j+c k
  simp[a,c,t];split<;>omega)
 simp only[Fin.sum_univ_succ] at d
 simp[a,c] at d
 unfold B at*
 omega
end
section
theorem O3A (hz:z∈b.W) {R:Six} (SP:b.Shape R true) (dn:R.det≠0) (x:F):
 let y:=b.row z hz
 2*v4 i x y.J+4*v4 i x y.Δ+38*v4 i x (loc (Yx.ueZ y.D))<=
 4*v4 i x R.det+6*v4 i x b.B+4*v4 i x r.l+3*v4 i x y.E+8*v4 i x (p.BB z)+2*v4 i x (Yx.A2k (f.a z)):=by
 intro y
 have cg:=vnn i x (Yx.A2k (f.a z))
 have e:=vnn i x y.E
 have wb:=vnn i x (p.BB z)
 have a:=vnn i x R.det
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 have B:=vnn i x b.B
 have tr:=vnn i x (loc (Yx.ueZ y.D))
 by_cases h:0<v4 i x b.T
 .have zl:0<v4 i x (loc (Yx.ueZ y.D))->v4 i x r.l=0:=by
   intro hp
   have b0:=Yx.D9F i x hp
   rwa[<-y.lh] at b0
  have KX:=Cut60.four (D:=v4 i x R.det) (b.HaK hz x h) zl
    (fun _=>(b.Dog hz x h SP dn).2.2)
    (fun g0=>by have h0:=(b.Pjl hz x h SP dn g0).2;omega)
  unfold y at*
  omega
 have t0:v4 i x b.T=0:=by omega
 have Gzs:=vnn i x (loc (off y.σ))
 obtain ⟨nm,nt,tr0,_⟩:=b.u7I hz x t0
 have j:=y.vj i x
 have h1:=b.AOM hz x t0
 unfold y at*
 omega
theorem O3B (hz:z∈b.W) {R:Six} (SP:b.Shape R false)
 (idx:Fin 6) (k:R idx=pt (b.A z) (b.β z) (C (z^q))) (dn:R.det≠0) (x:F)
 (u:Fin 6->ℤ)
 (inside:0<v4 i x b.T->
    (∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q))/\
     u a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Yx.ueZ (b.row z hz).D)))/4)/\
    u idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (Yx.ueZ (b.row z hz).D)))/4)
 (AOM:v4 i x b.T=0->(∑j,u j)<=v4 i x R.det/\
    min (v4 i x (b.A z)) (v4 i x (b.β z))<=u idx):
 let y:=b.row z hz
 16*v4 i x y.J+24*v4 i x y.Δ+140*v4 i x (loc (Yx.ueZ y.D))+16*(∑j,u j)<=
 16*v4 i x R.det+24*v4 i x b.B+44*v4 i x r.l+v4 i x y.E+48*v4 i x (p.BB z)+96*u idx+8*v4 i x (loc (off y.σ)):=by
 intro y
 have e:=vnn i x y.E
 have wb:=vnn i x (p.BB z)
 have a:=vnn i x R.det
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 have B:=vnn i x b.B
 have tr:=vnn i x (loc (Yx.ueZ y.D))
 by_cases h:0<v4 i x b.T
 .obtain ⟨rows,sel⟩:=inside h
  by_cases small:¬y.Fn8 i x
  .have KX:=b.SPa hz x h SP idx k u rows sel dn small
   unfold y at*
   omega
  have KX:=b.SLZ hz x h SP idx k u rows sel dn (not_not.mp small)
  unfold y at*
  omega
 have t0:v4 i x b.T=0:=by omega
 have Gzs:=vnn i x (loc (off y.σ))
 obtain ⟨nm,nt,tr0,_⟩:=b.u7I hz x t0
 have n:=p.fn g _ b.hy
 have m:=p.fn g _ (b.sub hz)
 obtain ⟨Ag7,row⟩:=AOM t0
 rw[b.ae hz,b.βe hz] at row
 have h1:=y.SRL i x nt nm m row
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have h2:=Asa i x (mul_ne_zero n y.bb) dv
 rw[AEW i x n y.bb] at h2
 rw[b.sp,AEW i x (mul_ne_zero ARA g.tn) n,AEW i x ARA g.tn] at t0
 have h3:=vnn i x (p.FF b.y)
 unfold y at*
 omega
theorem Jrt (hz:z∈b.W):
 4*((b.row z hz).D.n3:ℤ)<=b.B.natDegree:=by
 let T:=loc (Yx.ueZ (b.row z hz).D)
 let G:Finset F:=(T.map i).roots.toFinset
 have jJ (x:F) (_:x∈G):4*v4 i x T<=v4 i x b.B:=by
  by_cases h:0<v4 i x T
  .have sc:=(b.uuz hz x).1
   have K9:0<v4 i x b.T:=by
    have n:=p.fn g _ b.hy
    have a:=vnn i x g.t
    have c:=vnn i x (p.FF b.y)
    rw[b.sp,AEW i x (mul_ne_zero ARA g.tn) n,AEW i x ARA g.tn]
    unfold T at h
    omega
   have lo:=(b.u9A hz x K9 h).1
   have hi:=b.uig z hz x K9
   have eq:=(Yx.ukH i x h).2
   unfold T at*
   omega
  have:=vnn i x b.B
  omega
 have sum:=Finset.sum_le_sum (s:=G) jJ
 rw[<-Finset.mul_sum,BDw i T G (Finset.Subset.refl _)] at sum
 have vb:=A18 i b.B G
 unfold T at sum
 rw[Yx.urk] at sum
 exact sum.trans vb
theorem OnY (R:Six) (SP:b.EOY R true) (dn:R.det≠0) (hz:z∈b.W) {W:ℕ}
 (wu:4*W+2097156+b.B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*b.κ):
 3*b.D2J hz+2*(b.β z).natDegree+2*W<524288+R.det.natDegree:=by
 obtain ⟨L,eq,ha⟩:=b.S1m R _ SP
 have d0:L.det≠0:=eq.symm ▸ dn
 let y:=b.row z hz
 let T:=loc (Yx.ueZ y.D)
 let G:Finset F:=((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.O3A hz (R:=L) ha d0 x)
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at fr
 have jj:=BDw i y.J G (Finset.subset_union_left.trans Finset.subset_union_left)
 have dd:=BDw i y.Δ G (Finset.subset_union_right.trans Finset.subset_union_left)
 have tr:=BDw i T G Finset.subset_union_right
 unfold T at tr
 rw[Yx.urk] at tr
 have vg:=A18 i R.det G
 have vb:=A18 i b.B G
 have vl:=A18 i r.l G
 have ve:=A18 i y.E G
 have vw:=A18 i (p.BB z) G
 have vc:=A18 i (Yx.A2k (f.a z)) G
 have Gzo:1000000*((b.κ:ℤ)-r.l.natDegree)+1127000*(r.l.natDegree:ℤ)-1068800*(y.D.n3:ℤ)-95867*((Px (y.D.gj 2)).natDegree:ℤ)<287931000000:=by
  have row:=y.GZL.2.2.2.2.2.1
  have st:ub2.cost y.D+r.l.natDegree=b.κ:=b.B9O z hz
  have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,AXZ,Bjm]
  have lo:=y.D.ARc
  unfold ub2.cost at st
  norm_num[wY] at st lo
  omega
 have KX:=(b.Efu z hz).Foq (b.u6S hz).1 (by positivity) (b.u6S hz).2 Gzo (b.Jrt hz) (U:=b.D2J hz) (by have:=b.FWz hz;unfold D2J;omega) (by have:=g.H9O;have:=FWJ r;omega) (W:=W) (by omega)
 unfold y at*
 omega
theorem Slg (hz:z∈b.W) (x:F) (ng:0<v4 i x LY):
 let y:=b.row z hz
 v4 i x y.E%4=1->v4 i x r.l=0->
 v4 i x y.Δ+1<=v4 i x y.Q \/2<=v4 i x (f.a z):=by
 intro y he hl
 have nd:=BXR i x
 have bv:=vnn i x (f.b z)
 have na:=vnn i x (f.a z)
 have pa:=f.an z y.hz
 have un:=C_ne_zero.mpr y.w.mn
 have eq:=y.aeq
 rw[y.w.md] at eq
 have eqv:=DUa i x (mul_ne_zero (mul_ne_zero un pa) y.en) (pow_ne_zero _ y.an)
   (mul_ne_zero ARA (pow_ne_zero _ y.bn)) eq
 rw[AEW i x (mul_ne_zero un pa) y.en,AEW i x un pa,DFJ,
    AJp i x y.an,AEW i x ARA (pow_ne_zero _ y.bn),AJp i x y.bn] at eqv
 by_cases ha:2<=v4 i x (f.a z)
 .exact Or.inr ha
 left
 have eh:{a e n α β:ℤ}→n<=1->0<n->0<=a->¬2<=a→e%4=1->
    (4*α≠n+4*β->0+a+e=min (4*α) (n+4*β))→a=0/\ e<4*α:=by
  intro a e n α β hn ln nn an en v
  have neq:4*α≠n+4*β:=by omega
  have h:=v neq
  clear * - nn an en h hn ln
  omega
 obtain ⟨va,high⟩:=eh nd ng na ha he eqv.2
 clear eqv
 by_cases pd:0<v4 i x y.Δ
 case neg=>
  have e:=y.vqa i x
  rw[<-y.qeq,AJp i x y.qn] at e
  clear * - e pd high hl bv;omega
 have pd':0<v4 i x (delta y.σ):=by rw[<-y.dd2,AJp i x y.dn];omega
 obtain ⟨rn,rv⟩:=D1u i x y.σ pd'
 have unit:v4 i x y.σ.R=0:=by
  have a:=GXE i x y.σ pd'
  rw[<-y.a] at a
  have t:=vnn i x y.σ.R
  clear * - t a va rv;omega
 have fh:0<v4 i x f.H:=by
  rw[<-r.hl,AEW i x f.hn Ars.low] at ng
  clear * - hl ng;omega
 have by0:y.Q*y.σ.R=y.Δ*f.H*y.w.B+y.w.p*delta y.σ:=by
  have eq:=y.w.by0
  rw[show y.w.Δ=y.Δ from rfl,show y.w.q=y.Q from rfl] at eq
  rw[y.hh,mul_comm (loc (off y.σ)),<-mul_assoc,<-eq]
  rw[add_comm,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have KX:At4 i x (y.Q*y.σ.R) (v4 i x y.Δ+1):=by
  rw[by0,<-y.dd2]
  exact (((a4 i x y.Δ).mul (a4 i x f.H)).mul (jA i x y.w.B)).weaken (by omega) |>.add
   (((jA i x y.w.p).mul ((a4 i x y.Δ).pow 2)).weaken (by omega))
 have fin:=KX (mul_ne_zero y.qn rn)
 rw[AEW i x y.qn rn,unit,add_zero] at fin
 exact fin
theorem RtB (R:Matrix (Fin 4) (Fin 4) K[X]) (a c:Fin 4->ℕ) (e:∀j k,(R j k).natDegree<=a j+c k):
  R.det.natDegree<=(∑j,a j)+(∑j,c j):=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _=>e (σ j) j).trans ?_)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ]
theorem IAY (x:F) (R:Matrix (Fin 4) (Fin 4) K[X]) (a c:Fin 4->ℤ) (e:∀j k,At4 i x (R j k) (a j+c k)):
  At4 i x R.det ((∑j,a j)+(∑j,c j)):=by
 rw[Matrix.det_apply']
 apply Batch.FWM
 intro σ _
 have b:=Hgg (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>a (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ] at b
 simpa only [zero_add] using (jA i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
theorem Rpi (R:Matrix (Fin 4) (Fin 4) K[X]) (j:Fin 4) (v:Fin 4->K[X]):
 (R.updateCol j (R*ᵥ v)).det=v j*R.det:=by
 change (R.updateCol j (fun k=>∑a,R k a*v a)).det=_
 simpa only [smul_eq_mul,mul_comm] using Matrix.det_updateCol_sum R j v
theorem Jmi (w:Fin 4->K) (j k:Fin 4) (x:F) {a b':ℤ}
 (ha:At4 i x (b.A (w j)) a) (hb:At4 i x (b.β (w j)) b'):
 At4 i x (b.mat w b.A j k) (if k.val<2 then a else b'):=by
 have h:=((jA i x (C ((w j)^q))).mul ha)
 have g:=((jA i x (C ((w j)^q))).mul hb)
 rw[zero_add] at h g
 fin_cases k
 .exact ha
 .exact h
 .exact hb
 .exact g
theorem Sdo (x:F) (R:Matrix (Fin 4) (Fin 4) K[X]) (dn:R.det≠0)
 (c:Fin 4->K[X]) (j:Fin 4) (nj:c j≠0) (r:Fin 4->ℤ) (t:ℤ)
 (ent:∀a k,At4 i x (R a k) (r a))
 (vZ:∀a,At4 i x (R a ⬝ᵥ c) (t+r a)):
 max 0 (t-v4 i x (c j))+∑a,r a<=v4 i x R.det:=by
 have plain:=IAY (i:=i) x R r (fun _=>0) (by simpa using ent) dn
 simp only[Finset.sum_const_zero,add_zero] at plain
 let T:=R.updateCol j (R*ᵥ c)
 let a:=fun k:Fin 4=>if k=j then t else 0
 have det:T.det=c j*R.det:=Rpi R j c
 have dn':T.det≠0:=by rw[det];exact mul_ne_zero nj dn
 have AAO:=IAY (i:=i) x T r a (by
  intro u k
  by_cases e:k=j
  .subst k
   rw[show r u+a j=t+r u by simp[a,add_comm]]
   simpa only[T,Matrix.updateCol_self,Matrix.mulVec] using vZ u
  unfold T a
  rw[Matrix.updateCol_ne e,if_neg e,add_zero]
  exact ent u k) dn'
 rw[det,AEW i x nj dn,show (∑k,a k)=t by simp[a]] at AAO
 omega
private theorem L5 {a b c l u e f p q:ℤ}
 (p1:4*p+b=c+l+e) (p2:4*q+b=c+l+f)
 (ord:a-a%2<=f) (UZ:2<=a/\ u=0/\ e%4=1):
 1<=(f-3*u)/4:=by
 have pos:1<f:=by omega
 have r:f=e+4*(q-p):=by linarith only [p1,p2]
 clear * - r pos UZ
 omega
def u5l (x:F) (z:K):ℤ:=
 if v4 i x b.T=0 then 2*min (v4 i x (b.A z)) (v4 i x (b.β z))
 else if hz:z∈b.W then (v4 i x (b.row z hz).E-3*v4 i x (loc (Yx.ueZ (b.row z hz).D)))/4 else 0
theorem SL5 (w:Fin 4->K) (hw:∀j,w j∈b.W) (idx:Fin 4) (dn:(b.mat w b.A).det≠0)
 (x:F) (ht:0<v4 i x b.T):
 let y:=b.row _ (hw idx)
 8*v4 i x y.J+16*v4 i x y.Δ+52*v4 i x (loc (Yx.ueZ y.D))+8*(∑j,b.u5l x (w j))<=
 16*v4 i x (b.mat w b.A).det+8*v4 i x b.B+20*v4 i x r.l+32*b.u5l x (w idx):=by
 intro y
 let u:=v4 i x (loc (Yx.ueZ y.D))
 let e:=v4 i x y.E
 let n:ℤ:=(e-3*u)/4
 let t:ℤ:=(e-4*n+2)/4
 let A:=v4 i x y.A
 let extra:ℤ:=if 2<=v4 i x (f.a (w idx))/\ u=0/\ e%4=1 then 1 else 0
 have nonneg:0<=extra:=by unfold extra;split<;>omega
 let a:Fin 4->ℤ:=fun j=>(v4 i x (b.row _ (hw j)).E-3*u)/4
 have nn (j:Fin 4):(if j=idx then n else extra)<=(v4 i x (b.row _ (hw j)).E-3*u)/4:=by
  by_cases h:j=idx
  .subst j;rw[if_pos rfl]
  have u1:3*u<=v4 i x (b.row _ (hw j)).E:=(b.FWs (hw idx) (hw j) x ht).2
  rw[if_neg h]
  unfold extra;split
  .rename_i h'
   have ord:=(b.row _ (hw j)).w.HCz i x
   rw[<-(b.row _ (hw j)).a,<-b.EJg _ (hw idx) _ (hw j) x ht] at ord
   change _<=v4 i x (b.row _ (hw j)).E at ord
   have p1:=y.vqa i x
   have p2:=(b.row _ (hw j)).vqa i x
   obtain ⟨bs,qs⟩:=b.oY _ (hw idx) _ (hw j) x ht
   rw[<-bs,<-qs] at p2
   exact L5 p1 p2 ord h'
  omega
 have amt (j:Fin 4):
    A-n+a j<=v4 i x (b.A (w j))/\
    t+a j<=v4 i x (b.β (w j))/\
    t+a j<=(v4 i x (b.row _ (hw j)).E+2)/4:=by
  have e1:=y.vqa i x
  have e2:=(b.row _ (hw j)).vqa i x
  obtain ⟨bs,qs⟩:=b.oY _ (hw idx) _ (hw j) x ht
  rw[<-bs,<-qs] at e2
  have lb:a j<=(v4 i x (b.row _ (hw j)).E-3*u)/4:=le_rfl
  have Ln:=((b.row _ (hw j)).uwi i x).2 (b.row _ (hw j)).bn
  rw[b.ae (hw j),b.βe (hw j)]
  have lemma73 (Bk9 BeN w t a d f l s u:ℤ) (h:Bk9*4+f=l+s+w)
      (g:BeN*4+f=l+s+t) (px:a<=(t-3*u)/4) (q:(t+2)/4<=d):
      let m:=(w-3*u)/4
      let h:=(w-4*m+2)/4
      Bk9-m+a<=BeN/\h+a<=d/\h+a<=(t+2)/4:=by
   intro m h
   have eq:(t-3*u)/4=(w-3*u)/4+(BeN-Bk9):=by omega
   unfold h m
   omega
  rw[mul_comm 4] at e1 e2
  exact lemma73 _ _ _ _ _ _ _ _ _ _ e1 e2 lb Ln
 have sa:n+3*extra<=∑j,a j:=by
  have sm:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>nn j)
  change (∑j:Fin 4,if j=idx then n else extra)<=∑j,a j at sm
  refine le_trans (le_of_eq ?_) sm
  fin_cases idx<;>simp [Fin.sum_univ_four]<;>ring
 have A4W (j:Fin 4):b.u5l x (w j)=a j:=by
  unfold u5l a u
  rw[if_neg (ne_of_gt ht),dif_pos (hw j)]
  unfold Yx.ueZ
  rw[show (b.row _ (hw j)).D.k=y.D.k from b.orders _ (hw j) _ (hw idx)]
 have L8:2*(A-n)+2*t+(∑j,a j)<=v4 i x (b.mat w b.A).det:=by
  let c:Fin 4->ℤ:=fun k=>if k.val<2 then A-n else t
  have KX:=IAY (i:=i) x (b.mat w b.A) a c (by
   intro j k
   have v:=b.Jmi w j k x (a4 i x _) (a4 i x _)
   apply v.weaken
   have vj:=amt j
   unfold c;by_cases i:k.val<2
   .rw[if_pos i,if_pos i,add_comm];exact vj.1
   rw[if_neg i,if_neg i,add_comm];exact vj.2.1) dn
  rw[show (∑k,c k)=2*(A-n)+2*t by simp[Fin.sum_univ_four,c];ring] at KX
  clear * - KX;omega
 have bound:=b.uig _ (hw idx) x ht
 have pm:=y.vmb i x
 have de:v4 i x y.Δ+u<=v4 i x y.Q:=by
  by_cases k:0<u
  .rw[show u=1 from (Yx.ukH i x k).2]
   exact y.w.Msf i x k
  have:=Asa i x y.qn y.qd
  clear * - this k;omega
 have va:=y.vqa i x
 rw[<-y.qeq,AJp i x y.qn] at va
 let D:=2*v4 i x (b.mat w b.A).det-(∑j,a j)+4*n
 suffices v:8*v4 i x y.J+16*v4 i x y.Δ+52*u<=8*D+8*v4 i x b.B+20*v4 i x r.l by
  simp only [A4W]
  rw[show a idx=n from rfl]
  unfold D at v
  unfold u at v
  omega
 apply Cut60.O07 (N:=v4 i x LY) (b.HaK (hw idx) x ht) (BXR i x) (vnn i x (f.b (w idx))) bound
   (by clear * - pm;unfold y at pm;omega) de va n rfl
 .change 4*(A-n)+4*t+5*n<=D;unfold D;omega
 .intro ng hu he hj hl
  rcases b.Slg (hw idx) x ng he hl with hh|hh
  .exact .inl hh
  right
  have ex:extra=1:=if_pos ⟨hh,hu,he⟩
  change 4*(A-n)+4*t+5*n+1<=D
  unfold D
  clear * - L8 ex sa
  omega
 intro hi
 obtain ⟨j,nj,lo⟩:=b.Jqm (hw idx) x
 let c:=CWw g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:At4 i x (p.FF (w idx)) m:=by
  exact (lo 2).add (((jA i x (C ((w idx)^q))).mul (lo 3)).weaken (by change m<=0+m;omega))
 have d0:At4 i x (p.dd g (w idx)) m:=by
  rw[show p.dd g (w idx)=c 0+C ((w idx)^q)*c 1 by
   simp[c,CWw,Aga.dd,AXl.hz,Aga.BB,part];ring]
  exact (lo 0).add (((jA i x _).mul (lo 1)).weaken (by change m<=0+m;omega))
 refine ⟨h,le_max_left ..,by simpa only [add_assoc,add_comm,add_left_comm] using y.Ilu i x (.inr hi) f0 d0,?_⟩
 let r':Fin 4->ℤ:=fun l=>t+a l
 have en (l k:Fin 4):At4 i x (b.mat w b.A l k) (r' l):=by
  have u:=(b.row _ (hw l)).uwi i x
  rw[<-b.ae (hw l),<-b.βe (hw l)] at u
  exact (b.Jmi w l k x u.1 u.2).weaken (by split<;>exact (amt l).2.2)
 have du (l:Fin 4):At4 i x (b.mat w b.A l ⬝ᵥ c) (v4 i x g.t+r' l):=by
  have v:=(b.row _ (hw l)).Jq1 i x
  rw[<-b.ae (hw l),<-b.βe (hw l)] at v
  apply At4.weaken _ (add_le_add_right (amt l).2.2 (v4 i x g.t))
  convert v using 1
  simp[c,CWw,dotProduct,Fin.sum_univ_four,mat,Aga.FF,Aga.dd,Aga.BB,hz,part,-map_pow]
  ring
 have high:=Sdo x _ dn c j nj r' _ en du
 rw[show (∑l,r' l)=4*t+∑l,a l by simp[r',Finset.sum_add_distrib]] at high
 change 2*h+8*t+5*n<=D
 change h+(4*t+∑l,a l)<=_ at high
 unfold D
 clear * - high nonneg sa
 omega
theorem R9V (w:Fin 4->K) (hw:∀j,w j∈b.W) (idx:Fin 4) (dn:(b.mat w b.A).det≠0)
 (x:F) (ready:b.H90 (w idx)):
 let y:=b.row _ (hw idx)
 8*v4 i x y.J+16*v4 i x y.Δ+52*v4 i x (loc (Yx.ueZ y.D))+8*∑k,b.u5l x (w k)<=
 16*v4 i x (b.mat w b.A).det+8*v4 i x b.B+20*v4 i x r.l+
 16*v4 i x (p.BB (w idx))+32*b.u5l x (w idx):=by
 intro y
 have pos:=vnn i x b.T
 have pw:=vnn i x (p.BB (w idx))
 by_cases UZ:0<v4 i x b.T
 .have h:=b.SL5 w hw idx dn x UZ
  unfold y;omega
 have AOM:v4 i x b.T=0:=by omega
 let u:Fin 4->ℤ:=fun j=>min (v4 i x (b.A (w j))) (v4 i x (b.β (w j)))
 have su (j:Fin 4):b.u5l x (w j)=2*u j:=by simp[u,u5l,AOM]
 have vr (j:Fin 4):u j=min (v4 i x (b.A (w j))) (v4 i x (b.β (w j))):=by simp[u,u5l,AOM]
 have entry (j k:Fin 4):At4 i x (b.mat w b.A j k) (u j+0):=by
  rw[vr,add_zero]
  apply (b.Jmi w j k x (a4 i x _) (a4 i x _)).weaken
  split
  .exact min_le_left ..
  exact min_le_right ..
 have KX:=IAY x _ u (fun _=>0) entry dn
 rw[Finset.sum_const_zero,add_zero] at KX
 obtain ⟨nm,nt,tr,hf⟩:=b.u7I (hw idx) x AOM
 have gg:=vr idx
 rw[b.ae (hw idx),b.βe (hw idx)] at gg
 have cond:0<v4 i x (p.FF (w idx))->v4 i x y.A<=v4 i x y.β:=by
  intro ff
  have ord:=ready x AOM ff
  rw[b.ae (hw idx),b.βe (hw idx)] at ord
  exact ord
 have hh:=y.SRM i x nt nm (p.fn g _ y.hz) (le_of_eq gg.symm) cond
 have cost (j d w e a u:ℤ) (m:4*d+2*j<=2*e+4*u+4*a) (ha:a<=w)
   (hn:0<=u) (he:0<=e) (lo:e-1<=4*u) (even:j%2=0):
   8*j+16*d<=16*w+64*u:=by
  by_cases hu:u=0<;>omega
 have ep:=vnn i x y.E
 have ub:0<=u idx:=by rw[gg];exact le_min (vnn ..) (vnn ..)
 have lo:v4 i x y.E-1<=4*u idx:=by
  have aa:=(y.uwi i x).1 y.an
  have bb:=(y.uwi i x).2 y.bn
  change u idx=min (v4 i x y.A) (v4 i x y.β) at gg
  omega
 have cc:=cost _ _ _ _ _ _ hh hf ub ep lo (y.Fo9 i x)
 have l:=vnn i x r.l
 have bn:=vnn i x b.B
 simp only [su,<-Finset.mul_sum]
 clear * - tr cc l bn KX
 unfold y at*
 omega
theorem IdC {U:Finset K} (hU:U⊆b.W) (ready:∀z∈U,b.H90 z)
 (w:Fin 4->K) (hw:∀j,w j∈U):(b.mat w b.u).det=0:=by
 have ww:=fun j=>hU (hw j)
 rw[b.BBx w ww]
 by_contra dn
 let roots:=fun j:Fin 4=>
  let y:=b.row _ (ww j)
  let T:=loc (Yx.ueZ y.D)
  ((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 let G:=Finset.univ.biUnion roots
 let O1:Fin 4->ℤ:=fun j=>2*((b.β (w j)).natDegree:ℤ)-∑x∈G,b.u5l x (w j)
 obtain ⟨idx,_,Qm⟩:=Finset.exists_max_image Finset.univ O1 Finset.univ_nonempty
 let z:=w idx
 have hz:z∈b.W:=ww idx
 let y:=b.row z hz
 let T:=loc (Yx.ueZ y.D)
 have subset:((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪
     (T.map i).roots.toFinset⊆G:=by
  change roots idx⊆G
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨idx,Finset.mem_univ _,ha⟩
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.R9V w ww idx dn x (ready _ (hw idx)))
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at fr
 have jj:=BDw i y.J G (Finset.subset_union_left.trans (Finset.subset_union_left.trans subset))
 have dd:=BDw i y.Δ G (Finset.subset_union_right.trans (Finset.subset_union_left.trans subset))
 have tr:=BDw i T G (Finset.subset_union_right.trans subset)
 unfold T at tr
 rw[Yx.urk] at tr
 have vg:=A18 i (b.mat w b.A).det G
 have vb:=A18 i b.B G
 have vl:=A18 i r.l G
 have ve:=A18 i y.E G
 have vw:=A18 i (p.BB z) G
 have Kj:=b.FWz hz
 let L:ℕ:=(b.κ+y.E.natDegree+3-r.l.natDegree)/4
 have bu:4*L+r.l.natDegree<=b.κ+y.E.natDegree+3:=by unfold L y;omega
 have F8u:1000*(b.κ:ℤ)+278*(r.l.natDegree:ℤ)<=317876000+1210*(b.row z hz).D.n3:=by
  have h:=(b.row z hz).w.Kw.short
  rw[<-(b.row z hz).lh] at h
  have st:=b.B9O z hz
  omega
 have KX:=Cut60.SKG (b.Efu z hz) F8u (b.Jrt hz)
   (by omega) L (by unfold y at bu;omega)
 let a:Fin 4->ℕ:=fun j=>(b.β (w j)).natDegree
 let c:Fin 4->ℕ:=fun k=>if k.val<2 then L-(b.β z).natDegree else 0
 have dg:=RtB (b.mat w b.u) a c (by
  intro j k
  have ub:(b.u (w j)).natDegree<=a j+(L-(b.β z).natDegree):=by
   have e:=b.GX7 hz (ww j)
   clear * - e
   unfold a L y;omega
  have e0:(C ((w j)^q)).natDegree=0:=natDegree_C _
  fin_cases k<;>simp[mat,c,-map_pow]
  .exact ub
  .exact natDegree_mul_le.trans (by rw[e0,zero_add];exact ub)
  .exact le_rfl
  .exact natDegree_mul_le.trans (by rw[e0,zero_add]))
 have cost:(∑k,c k)=2*(L-(b.β z).natDegree):=by rw[Fin.sum_univ_four];norm_num[c];omega
 rw[b.BBx w ww,cost] at dg
 have gc:(∑j,O1 j)<=4*O1 idx:=by
  have tmp:=Finset.sum_le_sum (s:=Finset.univ) Qm
  simpa using tmp
 have net:(∑j,O1 j)=2*(↑(∑j,a j):ℤ)-∑x∈G,∑j,b.u5l x (w j):=by
  unfold O1 a
  rw[Finset.sum_sub_distrib,<-Finset.mul_sum,Finset.sum_comm (s:=Finset.univ) (t:=G)]
  push_cast
  rfl
 rw[net] at gc
 change _<=4*(2*((b.β z).natDegree:ℤ)-∑x∈G,b.u5l x z) at gc
 have le:(b.β z).natDegree<=L:=by unfold L y;omega
 unfold y z at*
 omega
theorem OsB (nf:¬(f.restrict b.sub).BhS) {z:K} (hz:z∈b.W):
 let y:=b.row z hz
 let δ:ℤ:=(b.κ:ℤ)-(f.b z).natDegree
 2*((g.t.natDegree:ℤ)+r.l.natDegree)+b.B.natDegree+2*δ<=4*b.κ/\
 4*((b.β z).natDegree:ℤ)+r.l.natDegree+A9D y.σ<=b.κ+y.E.natDegree+δ/\ 0<=δ:=by
 intro y δ
 obtain ⟨A,an,row⟩:=(f.restrict b.sub).FWp nf
 have full:∀i,∃w∈b.W,A i=f.row w:=by
  intro i;obtain ⟨w,h,e⟩:=row i;exact ⟨w,h,e⟩
 let W:Fin 4->ℕ:=fun j=>if j.val<2 then b.κ-r.l.natDegree else (f.b z).natDegree
 have AoU (i j:Fin 4):(A i j).natDegree<=W j:=by
  obtain ⟨w,hw,hw'⟩:=full i
  rw[hw']
  have aa:=(Aiy (b.row w hw).D).1
  rw[<-(b.row w hw).a] at aa
  have st:=b.B9O w hw
  have ad:(f.a w).natDegree<=b.κ-r.l.natDegree:=by omega
  have bd:=(b.LKz w hw z hz).1.le
  have aux (n:ℕ) {p:K[X]}:(C ((w)^q)^n*p).natDegree<=p.natDegree:=by
   apply natDegree_mul_le.trans
   rw[<-map_pow,natDegree_C,zero_add]
  fin_cases j
  .exact ad
  .exact (aux 4).trans ad
  .exact bd
  .exact (aux 2).trans bd
 have Kw:=(natDegree_le_of_dvd (b.LdE A full) an).trans (Cpt A W AoU)
 rw[natDegree_mul (pow_ne_zero _ g.tn) b.bn,natDegree_pow,Fin.sum_univ_four] at Kw
 norm_num[W] at Kw
 have st:cost y.D+r.l.natDegree=b.κ:=b.B9O z hz
 have qb:=y.Hah b.k
 have deg:=congrArg natDegree y.mm
 rw[natDegree_pow,natDegree_mul (mul_ne_zero y.Bsc (Ars.low (r:=r))) y.en,
    natDegree_mul y.Bsc (Ars.low (r:=r))] at deg
 have mc:y.m.natDegree=y.c.n.natDegree:=by
  rw[Ars.m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have nb:=congrArg natDegree y.b
 rw[natDegree_mul f.hn y.Bsc] at nb
 have hd:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn (Ars.low (r:=r)),udu] at hd
 have bd:=(Aiy y.D).2.1
 norm_num[wY] at bd
 rw[b.βe hz]
 unfold δ y at*
 omega
theorem Oo7 (nf:¬(f.restrict b.sub).BhS) (R:Six) (SP:b.EOY R false):R.det=0:=by
 by_contra dn
 choose w hw hr using (show ∀j,∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q)) from
  fun j=>SP j (.inr rfl))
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
 let u:F->Fin 6->ℤ:=fun x j=>if v4 i x b.T=0 then
    min (v4 i x (b.A (w j))) (v4 i x (b.β (w j))) else
    (v4 i x (b.row (w j) (hw j)).E-3*v4 i x (loc (Yx.ueZ (b.row (w j) (hw j)).D)))/4
 have RA (x:F) (nt:v4 i x b.T=0):(∑j,u x j)<=v4 i x L.det:=by
  have col:∀j k,At4 i x (L j k) ((if k.val<3 then (0:ℤ) else 0)+u x j):=by
   intro j k
   rw[hl]
   apply (pte x _ (a4 i x (b.A (w j))) (a4 i x (b.β (w j))) k).weaken
   simp only[u,nt,if_true,ite_self,zero_add]
   split<;>omega
  have h0:=FWB L x 0 0 (u x) col d0
  simpa using h0
 let roots:Fin 6->Finset F:=fun j=>
  let y:=b.row (w j) (hw j)
  let T:=loc (Yx.ueZ y.D)
  ((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 let G:=Finset.univ.biUnion roots
 let O1:Fin 6->ℤ:=fun j=>((b.β (w j)).natDegree:ℤ)-∑x∈G,u x j
 obtain ⟨idx,_,Qm⟩:=Finset.exists_max_image Finset.univ O1 Finset.univ_nonempty
 let z:=w idx
 have hz:z∈b.W:=hw idx
 let y:=b.row z hz
 let T:=loc (Yx.ueZ y.D)
 have subset:((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪
     (T.map i).roots.toFinset⊆G:=by
  change roots idx⊆G
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨idx,Finset.mem_univ _,ha⟩
 have inside (x:F) (ht:0<v4 i x b.T):
    (∀a,∃w,∃hw:w∈b.W,L a=pt (b.A w) (b.β w) (C (w^q))/\
     u x a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Yx.ueZ y.D)))/4)/\
    u x idx=(v4 i x y.E-3*v4 i x (loc (Yx.ueZ y.D)))/4:=by
  refine ⟨?_,if_neg (ne_of_gt ht)⟩
  intro a
  refine ⟨w a,hw a,hl a,?_⟩
  have oY:Yx.ueZ (b.row (w a) (hw a)).D=Yx.ueZ y.D:=by
   unfold Yx.ueZ
   rw[show (b.row (w a) (hw a)).D.k=y.D.k from b.orders (w a) (hw a) z hz]
  unfold u
  rw[if_neg (ne_of_gt ht),oY]
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.O3B hz ha idx (hl idx) d0 x (u x)
   (inside x)
   (fun nt=>⟨RA x nt,le_of_eq (if_pos nt).symm⟩))
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at fr
 have jj:=BDw i y.J G (Finset.subset_union_left.trans (Finset.subset_union_left.trans subset))
 have dd:=BDw i y.Δ G (Finset.subset_union_right.trans (Finset.subset_union_left.trans subset))
 have tr:=BDw i T G (Finset.subset_union_right.trans subset)
 unfold T at tr
 rw[Yx.urk] at tr
 have vg:=A18 i R.det G
 have vb:=A18 i b.B G
 have vl:=A18 i r.l G
 have ve:=A18 i y.E G
 have vw:=A18 i (p.BB z) G
 have Kj:=b.FWz hz
 let U:ℕ:=(b.κ+y.E.natDegree+3-r.l.natDegree)/4
 have bu:4*U+r.l.natDegree<=b.κ+y.E.natDegree+3:=by
  unfold U y
  omega
 have up:4*U+2097163+8*y.D.n3<=8*b.κ:=by
  have joint:=(b.Efu z hz).joint
  unfold y at*
  omega
 have Lq:=A18 i (loc (off y.σ)) G
 have offset:2*(y.Δ.natDegree:ℤ)+A9D y.σ+4*y.D.n3+5+2*(loc (off y.σ)).natDegree<=2*(b.κ:ℤ):=by
  have sy:=y.w.Kw.syz
  rw[<-y.dd2,natDegree_pow,<-y.lh] at sy
  have st:cost y.D+r.l.natDegree=b.κ:=b.B9O z hz
  clear * - sy st
  omega
 obtain ⟨g1,g2,g3⟩:=b.OsB nf hz
 have KX:=(b.Efu z hz).PeU (b.u6S hz).1 (by positivity) (b.u6S hz).2 offset (b.Jrt hz) (b.uty _ hz) (b.RoS hz).2 (by omega) _ g1 g2 g3 U (by unfold y at bu;omega) (by unfold y at up;omega)
 let a:Fin 6->ℕ:=fun j=>(b.β (w j)).natDegree
 let c:Fin 6->ℕ:=fun k=>if k.val<3 then U-(b.β z).natDegree else 0
 have dg:=EHM R a c (by
  intro j k
  rw[hr j]
  have ub:(b.u (w j)).natDegree<=a j+(U-(b.β z).natDegree):=by
   have e:=b.GX7 hz (hw j)
   unfold a U y
   omega
  apply (ptd _ _ _ _ _ ub (le_refl _) (natDegree_C _) k).trans
  unfold c a
  split<;>omega)
 have cost:(∑k,c k)=3*(U-(b.β z).natDegree):=by
  simp only[Fin.sum_univ_succ]
  norm_num[c]
  omega
 rw[cost] at dg
 have gc:(∑j,O1 j)<=6*O1 idx:=by
  have tmp:=Finset.sum_le_sum (s:=Finset.univ) Qm
  simpa using tmp
 have net:(∑j,O1 j)=(↑(∑j,a j):ℤ)-∑x∈G,∑j,u x j:=by
  unfold O1 a
  rw[Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.univ) (t:=G)]
  push_cast
  rfl
 rw[net] at gc
 change _<=6*(((b.β z).natDegree:ℤ)-∑x∈G,u x idx) at gc
 have le:(b.β z).natDegree<=U:=by unfold U y;omega
 unfold y at*
 omega
end
end Batch
end
namespace Batch
variable (b:Batch g p i) {z:K}
theorem LXy (hq:q=1\/q=2) (H:K[X]) (hn:H≠0) (hd:H.natDegree<=5000000):
 ∃U⊆b.W,2600000000<=U.card/\∀z∈U,∀x:F,v4 i x b.T=0->0<v4 i x (p.FF z)->(H.map i).eval x≠0:=by
 have ff:ueG S 2 p.FF:=by
  apply ((ueG.const (S:=S) (p.A 0)).add ((ueG.scalar q).mul (ueG.const (p.A 1)))).mono
  omega
 have ne:b.W.Nonempty:=Finset.card_pos.mp (by have:=b.card;omega)
 obtain ⟨U,sub,sz,oY⟩:=ueG.uABx i ff b.sub ne (fun z hz=>p.fn g z (b.sub hz)) H
 have card:=b.card
 refine ⟨U,sub,by omega,?_⟩
 intro z hz x nt pos e
 have hx:x∈(H.map i).roots.toFinset:=Multiset.mem_toFinset.mpr ((mem_roots (CBC i hn)).mpr e)
 have ey:((p.FF b.y).map i).eval x=0:=by
  rw[ff.interpolate (sub.trans b.sub) (by omega) b.y b.hy,Polynomial.map_sum,eval_finsetSum]
  apply Finset.sum_eq_zero
  intro w hw
  have v:0<v4 i x (p.FF w):=by
   unfold v4 mult at pos ⊢;rw[<-oY z hz w hw x hx];exact pos
  rw[Polynomial.map_mul,eval_mul,(BJ3 i x (p.fn g w (b.sub (sub hw)))).mp v,mul_zero]
 have ef:=p.fn g b.y b.hy
 have pv:=(BJ3 i x ef).mpr ey
 have g0:=vnn i x (LY*g.t)
 rw[b.sp,AEW i x (mul_ne_zero ARA g.tn) ef] at nt
 omega
theorem W60 (hz:z∈b.W):
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 W<=1000000/\4*W+2097156+b.B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
 intro W
 have bd (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases w:p.B j=0
  .have e:=p.FzN g b.B b.κ b.bn b.vd (b.row z hz)
   rw[w,natDegree_zero];omega
  exact p.G1c g b.B b.κ b.bn b.vd j w
 have d0:=bd 0
 have d1:=bd 1
 have h:=b.Kw
 have c:=(b.row z hz).D2k
 have q:=b.B9O z hz
 unfold W;omega
theorem O2I (k:DQI):k.m.natDegree=524288:=by
 have d:=congrArg natDegree k.eq
 rw[udu] at d
 have b:=natDegree_add_le k.l (k.m^4)
 have u:=k.ln
 rw[natDegree_pow] at b
 have lt:k.l.natDegree<(k.m^4).natDegree:=by rw[natDegree_pow];omega
 rw[natDegree_add_eq_right_of_natDegree_lt lt,natDegree_pow] at d
 omega
end Batch
namespace uAoD
theorem out (a u e n c:ℤ) (au:4*u<=a+e) (cn:a<=c+1) (ev:c%2=0) (a0:0<=a)
 (nn:0<=n) (ne:e<=2*n) (e0:0<=e) (cu:0<=u) (lo:a+n<=e+1):32*(2*u-n)<=16*u+8*c:=by
 by_cases t:4<=n
 .by_cases g:4<=a<;>omega
 interval_cases n<;>interval_cases e<;>omega
theorem ins (a b l y u e d r h:ℤ) (an:0<=a) (bn:0<=b) (ln:0<=l) (nn:0<=u)
 (hi:2*y+b+l<=a) (ee:(b+l+e)%2=0) (ue:4*u<=a+e) (de:d<=e) (dn:0<=d)
 (de0:(b+l+d)%2=0) (hn:0<=h) (hu:h<=1) (lh:l<=h) (rh:r<=h) (lr:0<r→l=0)
 (Lg:r=0\/(r=1/\2<=b/\3<=d/\(d=3->3<=b))):
  16*y+16*(2*u-(e+h)/2)+48*r+8*l<=8*b+16*u+24*(2*(a/2)):=by
 rcases Lg with s|⟨_,_,_,z⟩
 .by_cases k:4<=a
  .lia
  have ha:a=0\/a=1\/a=2\/a=3:=by lia
  rcases ha with rfl|rfl|rfl|rfl<;>by_cases m:b+l=0<;>by_cases p:l=0<;>lia
 have le:=lr (by omega)
 by_cases k:d=3
 .have:=z k;lia
 by_cases p:b=2<;>lia
end uAoD
section
open uzy
namespace Batch
variable (b:Batch g p i)
theorem Ri8 (hq:q=1\/q=2) (w:Fin 4->K) (hw:∀j,w j∈b.W) (nw:(b.mat w b.u).det≠0):
 ∃R:Six,b.EOY R true/\∃v:Col,(R.updateRow 5 v).det≠0:=by
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<(b.W\Finset.univ.image w).card by
  have c:=Finset.le_card_sdiff (t:=b.W) (s:=Finset.univ.image w)
  have d:(Finset.univ.image w).card<=4:=Finset.card_image_le.trans (by simp)
  have e:=b.card;omega)
 obtain ⟨hz,not⟩:=Finset.mem_sdiff.mp hz
 let a:Fin 6->K:=![w 0,w 1,w 2,w 3,z,z]
 have h4 (j:Fin 4):a (j4 j)=w j:=by fin_cases j<;>rfl
 have aw (j:Fin 6):a j∈b.W:=by fin_cases j<;>simp[a,hw,hz]
 let R:Six:=Matrix.of fun j=>if j=5 then Pi.single 5 1 else pt (b.u (a j)) (b.β (a j)) (C ((a j)^q))
 have row (j:Fin 6) (n:j≠5):R j=pt (b.u (a j)) (b.β (a j)) (C ((a j)^q)):=by
  change (if j=5 then _ else _)=_
  rw[if_neg n]
 refine ⟨R,fun j hj=>⟨a j,aw j,row j (hj.resolve_right (by decide))⟩,?_⟩
 apply uzy.rank R (by rfl) _ (fun j=>C ((a j)^q))
 .intro j
  rw[h4]
  exact (Mob47.DZk hq (show w j≠z by intro e;exact not (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩))).ne_zero
 .intro j ne k
  rw[row j ne]
  fin_cases k<;>norm_num[k4,pt,-map_pow]<;>ring
 .rw[row 4 (by decide)]
  exact b.βn hz
 rw[show R.submatrix j4 k4=b.mat w b.u by
  ext j k:1
  rw[Matrix.submatrix_apply,row _ (by fin_cases j<;>decide),h4]
  fin_cases k<;>rfl]
 exact nw
theorem JfY (R:Six) (good:b.EOY R true) (v:Col):b.EOY (R.updateRow 5 v) true:=by
 intro j hj
 rw[Matrix.updateRow_ne (hj.resolve_right (by decide))]
 exact good _ hj
theorem LWn (nf:¬(f.restrict b.sub).BhS) (R:Six) (good:b.EOY R true) (z:K) (hz:z∈b.W):
 (R.updateRow 5 (pt (b.u z) (b.β z) (C (z^q)))).det=0:=by
 apply b.Oo7 nf
 intro j _
 by_cases n:j=5
 .subst j;exact ⟨z,hz,Matrix.updateRow_self ..⟩
 rw[Matrix.updateRow_ne n]
 exact good j (.inl n)
end Batch
end
namespace uzy
def P (L:Col) (a b:K[X]):K[X]:=b^2*L 0+a*b*L 1+a^2*L 2
def Q (L:Col) (a b:K[X]):K[X]:=b^2*L 3+a*b*L 4+a^2*L 5
def pv (a b:K[X]):Col:=![b^2,a*b,a^2,0,0,0]
def qv (a b:K[X]):Col:=![0,0,0,b^2,a*b,a^2]
def cof (R:Six):Col:=R.transpose.adjugate 5
theorem update (R:Six) (v:Col):(R.updateRow 5 v).det=cof R ⬝ᵥ v:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem peq (R:Six) (a b:K[X]):(R.updateRow 5 (pv a b)).det=P (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,pv,P];ring
theorem qeq (R:Six) (a b:K[X]):(R.updateRow 5 (qv a b)).det=Q (cof R) a b:=by
 rw[update];simp[dotProduct,Fin.sum_univ_succ,qv,Q];ring
theorem LdV (L:Col) (u β t:K[X]):
 L ⬝ᵥ pt u β t=0↔u*P L t 1=β*Q L t 1:=by
 rw[show L ⬝ᵥ pt u β t=u*P L t 1+β*Q L t 1 by
  simp[dotProduct,Fin.sum_univ_succ,pt,P,Q];ring]
 exact CharTwo.add_eq_zero
def F1X (L:Col) (a b:K[X]):Fin 4->K[X]:=
 ![b*L 1+a*L 2,b*L 2,b*L 4+a*L 5,b*L 5]
theorem Oy8 (L:Col) (a b u β t:K[X])
 (n:a+t*b≠0) (e:u*P L t 1=β*Q L t 1)
 (p:P L a b=0) (q:Q L a b=0):
 (![u,t*u,β,t*β]:Fin 4->K[X]) ⬝ᵥ F1X L a b=0:=by
 apply mul_left_cancel₀ n
 rw[mul_zero]
 simp[F1X,dotProduct,Fin.sum_univ_succ,-mul_eq_zero]
 unfold P Q at*
 linear_combination b^2*e-u*p+β*q+
  (u*(a*b*L 1+a^2*L 2+t*a*b*L 2)+β*(b^2*t*L 4+b^2*t^2*L 5+a*b*t*L 5))*CharTwo.two_eq_zero (R:=K[X])
theorem div_zero (L:Col) (a b:K[X]) (n:b≠0) (p:P L a b=0) (q:Q L a b=0)
 (e:F1X L a b=0):L=0:=by
 have d2:L 2=0:=(mul_eq_zero.mp (congrFun e 1:b*L 2=0)).resolve_left n
 have d5:L 5=0:=(mul_eq_zero.mp (congrFun e 3:b*L 5=0)).resolve_left n
 have d1:L 1=0:=(mul_eq_zero.mp (show b*L 1=0 by simpa [F1X,d2] using congrFun e 0)).resolve_left n
 have d4:L 4=0:=(mul_eq_zero.mp (show b*L 4=0 by simpa [F1X,d5] using congrFun e 2)).resolve_left n
 simp[P,Q,d1,d2,d4,d5,n] at p q
 funext j;fin_cases j<;>simp[d1,d2,d4,d5,p,q]
end uzy
end AXl
end udK
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbRel60
section UnitAbPencil60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
section
set_option maxHeartbeats 585000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace AXl
open ucb
variable {r:f.ARE} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+*F}
variable {g:s.AXl} {p:Aga (s:=s) r}
open uzy
namespace Batch
variable (b:Batch g p i)
theorem M4i (a d:K[X]) (j:Fin 6):
 (pv a d j).natDegree<=2*max a.natDegree d.natDegree/\
 (qv a d j).natDegree<=2*max a.natDegree d.natDegree:=by
 have a0:(a*d).natDegree<=a.natDegree+d.natDegree:=natDegree_mul_le
 fin_cases j<;>simp[pv,qv,natDegree_pow]<;>omega
theorem M5h (R:Six) (good:b.EOY R true):
 let L:=cof R
 let P0:=P L (p.B 0) (p.B 1)
 let Q0:=Q L (p.B 0) (p.B 1)
 let H:=Q0+b.k.m*P0
 H.natDegree<=5000000/\(H=0->P0=0/\Q0=0):=by
 intro L P0 Q0 H
 obtain ⟨z,hz,β⟩:=Finset.exists_max_image b.W (fun z=>(b.β z).natDegree)
   (Finset.card_pos.mp (by have:=b.card;omega))
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 obtain ⟨wd,wu⟩:=b.W60 hz
 have da:=b.LVz _ (b.JfY R good (pv (p.B 0) (p.B 1))) hz β W
   (fun k=>by rw[Matrix.updateRow_self];exact (M4i (p.B 0) (p.B 1) k).1)
 have db:=b.LVz _ (b.JfY R good (qv (p.B 0) (p.B 1))) hz β W
   (fun k=>by rw[Matrix.updateRow_self];exact (M4i (p.B 0) (p.B 1) k).2)
 rw[peq] at da;rw[qeq] at db
 change P0.natDegree<=_ at da
 change Q0.natDegree<=_ at db
 change W<=_ at wd
 have kd:=O2I b.k
 constructor
 .have M8:=b.HEH hz
  have ud:b.D2J hz<=130270:=min_le_left _ _
  apply (natDegree_add_le Q0 (b.k.m*P0)).trans
  have ma:(b.k.m*P0).natDegree<=b.k.m.natDegree+P0.natDegree:=natDegree_mul_le
  omega
 intro v
 have eq:Q0=b.k.m*P0:=CharTwo.add_eq_zero.mp v
 by_cases az:P0=0
 .simp[eq,az]
 have kn:b.k.m≠0:=by intro e;rw[e,natDegree_zero] at kd;omega
 have nz:(R.updateRow 5 (pv (p.B 0) (p.B 1))).det≠0:=by rw[peq];exact az
 have h:=b.OnY _ (b.JfY R good (pv (p.B 0) (p.B 1))) nz hz (W:=W) wu
 rw[peq] at h
 change _<524288+P0.natDegree at h
 rw[eq,natDegree_mul kn az,kd] at db
 omega
theorem O8W (nf:¬(f.restrict b.sub).BhS) (R:Six) (good:b.EOY R true) (w:Fin 4->K) (hw:∀j,w j∈b.W) (nw:(b.mat w b.u).det≠0)
 (n:p.B 1≠0) {v:Col} (nz:(R.updateRow 5 v).det≠0):
 Q (cof R) (p.B 0) (p.B 1)+b.k.m*uzy.P (cof R) (p.B 0) (p.B 1)≠0:=by
 intro e
 obtain ⟨a,c⟩:=(b.M5h R good).2 e
 have d:=div_zero (cof R) (p.B 0) (p.B 1) n a c (MD9 (b.mat w b.u) nw (F1X (cof R) (p.B 0) (p.B 1)) (by
  funext j
  have h:=b.LWn nf R good (w j) (hw j)
  rw[update,LdV] at h
  exact Oy8 (cof R) (p.B 0) (p.B 1) (b.u (w j)) (b.β (w j)) (C ((w j)^q)) (b.row _ (hw j)).bb h a c))
 apply nz;rw[update,d,zero_dotProduct]
end Batch
end AXl
end udK
end
end Wz
end
section
set_option maxHeartbeats 1550000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace AXl
open ucb
variable {r:f.ARE} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+*F}
variable {g:s.AXl} {p:Aga (s:=s) r}
open uzy
namespace Batch
variable (b:Batch g p i)
section
theorem LYP {z:K} (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0) (ff:0<v4 i x (p.FF z)):
 ((p.BB z).map i).eval x=0:=(BJ3 i x (b.row z hz).bb).mp
  (lt_of_lt_of_le ff (b.u7I hz x ht).2.2.2)
theorem O5s {z:K} (hz:z∈b.W) (L:Col)
 (eq:b.u z*P L (C (z^q)) 1=b.β z*Q L (C (z^q)) 1)
 (ok:∀x:F,v4 i x b.T=0->0<v4 i x (p.FF z)->
   ((Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1)).map i).eval x≠0):
 b.H90 z:=by
 intro x ht ff
 let φ:K[X]→+*F:=(evalRingHom x).comp (mapRingHom i)
 let t:=C (z^q)
 let D:=Q L t 1+b.k.m*P L t 1
 have b0:φ (p.B 0+t*p.B 1)=0:=b.LYP hz x ht ff
 rw[map_add,map_mul,CharTwo.add_eq_zero] at b0
 have e:φ (Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1))=φ (p.B 1)^2*φ D:=by
  simp only[D,Q,uzy.P,map_add,map_mul,map_pow,map_one,b0]
  ring
 have u:φ D≠0:=by
  intro h;apply ok x ht ff
  exact e.trans (by rw[h,mul_zero])
 have dn:D≠0:=by intro h;rw[h,map_zero] at u;contradiction
 have uv:=EJj i x (p:=D) u
 have dv:b.A z∣b.β z*D:=by
  refine ⟨P L t 1,?_⟩
  rw[b.au hz,add_mul,show b.u z*P L t 1=b.β z*Q L t 1 from eq]
  unfold D;ring
 have h:=Asa i x (mul_ne_zero (b.βn hz) dn) dv
 rw[AEW i x (b.βn hz) dn,uv,add_zero] at h
 exact h
end
section
theorem Ro4 (nf:¬(f.restrict b.sub).BhS) (hq:q=1\/q=2):
 ∃U⊆b.W,2600000000<=U.card/\∀w:Fin 4->K,(∀j,w j∈U)->(b.mat w b.u).det=0:=by
 by_cases aa:∀w:Fin 4->K,(∀j,w j∈b.W)->(b.mat w b.u).det=0
 .exact ⟨_,Finset.Subset.refl _,by have:=b.card;omega,aa⟩
 push Not at aa
 obtain ⟨w,hw,nw⟩:=aa
 suffices ∃U⊆b.W,2600000000<=U.card/\∀z∈U,b.H90 z by
  obtain ⟨U,sub,card,red⟩:=this
  exact ⟨U,sub,card,b.IdC sub red⟩
 by_cases n:p.B 1=0
 .have hd:=(b.W60 (hw 0)).1
  have e (z:K):p.BB z=p.B 0:=by simp[Aga.BB,part,n]
  have hn:=(b.row _ (hw 0)).bb
  rw[e] at hn
  obtain ⟨U,sub,sz,a⟩:=b.LXy hq _ hn (by omega)
  refine ⟨U,sub,sz,fun z hz x ht ff=>?_⟩
  have h:=b.LYP (sub hz) x ht ff
  rw[e] at h;exact (a z hz x ht ff h).elim
 obtain ⟨R,su,v,dv⟩:=b.Ri8 hq w hw nw
 have hn:=b.O8W nf R su w hw nw n dv
 obtain ⟨U,sub,sz,a⟩:=b.LXy hq _ hn (b.M5h R su).1
 refine ⟨U,sub,sz,fun z hz=>b.O5s (sub hz) (cof R) ?_ (a z hz)⟩
 have t:=b.LWn nf R su z (sub hz)
 rw[update,LdV] at t
 exact t
theorem B5E (nf:¬(f.restrict b.sub).BhS) (hq:q=1\/q=2):Nonempty (Pen b):=by
 have gd (z:K) (hz:z∈b.W) (e:K[X]) (da:e∣b.u z) (db:e∣b.β z):e.natDegree<=62544:=by
  rw[b.ue hz] at da
  rw[b.βe hz] at db
  exact ((b.row z hz).RS9 _ _ da db).1
 obtain ⟨U,su,card,d0⟩:=b.Ro4 nf hq
 obtain ⟨V,sub,sz,a,d,c,e,L,eq,k,md⟩:=SQR hq card b.u b.β (fun _ h=>b.βn (su h))
  (fun _ h=>b.udg (su h)) (fun _ h=>b.HEH (su h)) (fun z h=>gd z (su h)) d0
 let R:K->K[X]:=fun z=>(a+b.k.m*c)+C (z^q)*(d+b.k.m*e)
 have pr:ueG V (max 0 (q+0)) R:=
   (ueG.const _).add ((ueG.scalar q).mul (ueG.const _))
 have fact (z:K) (hz:z∈V):b.A z=L z*R z:=by
  rw[b.au (su (sub hz)),(eq z hz).2.1,(eq z hz).2.2]
  unfold R;ring
 have rn (z:K) (hz:z∈V):R z≠0:=by
  intro n
  have h:=fact z hz
  rw[n,mul_zero,b.ae (su (sub hz))] at h
  exact (b.row z (su (sub hz))).an h
 obtain ⟨P,ps,pc,pe⟩:=pr.uABx i (Finset.Subset.refl V)
   (Finset.card_pos.mp (by omega)) rn LY
 rw[udu] at pc
 have Ls:2585000000<=P.card:=by rcases hq with h|h<;>rw[h] at pc<;>norm_num at pc<;>omega
 let M:=fun j=>(L j).natDegree
 obtain ⟨t,_,Qm⟩:∃t∈Finset.range 62545,40099<(P.filter fun j=>M j=t).card:=by
  by_contra! h
  have g:=Finset.sum_le_sum h
  rw[<-Finset.card_eq_sum_card_fiberwise (s:=P) (t:=Finset.range 62545) (f:=M)
    (fun {j} hj=>Finset.mem_range.mpr (by have:=(eq j (ps hj)).1;unfold M;omega)),
    Finset.sum_const,Finset.card_range,smul_eq_mul] at g
  omega
 let H:=P.filter fun j=>M j=t
 have hp:H⊆P:=Finset.filter_subset ..
 have hs:=hp.trans ps
 refine ⟨⟨H,hs.trans (sub.trans su),Qm,hq,a+b.k.m*c,d+b.k.m*e,c,e,L,fun z hz=>(eq z (hs hz)).1,
  fun z hz=>md z (hs hz),
  fun z hz w hw=>(Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm,?_,
  fun z hz=>(eq z (hs hz)).2.2,?_,?_⟩⟩
 .exact fun z hz=>fact z (hs hz)
 .rcases k with ⟨kd,ke⟩|ne
  .left;simp[kd,ke]
  .right
   intro h;apply ne
   linear_combination h-b.k.m*c*e*CharTwo.two_eq_zero (R:=K[X])
 .intro z hz w hw x pos
  have xm:x∈(LY.map i).roots.toFinset:=Multiset.mem_toFinset.mpr
    ((mem_roots (CBC i ARA)).mpr ((BJ3 i x ARA).mp pos))
  exact congrArg (fun n:ℕ=>(n:ℤ)) (pe z (hp hz) w (hp hw) x xm)
end
end Batch
end AXl
end udK
end
end Wz
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbPencil60
