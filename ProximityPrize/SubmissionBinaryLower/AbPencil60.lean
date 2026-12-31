import ProximityPrize.SubmissionBinaryLower.AbRank60
set_option Elab.async false
set_option linter.all false
section UnitAbRel60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace Square
open ucb
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
namespace Measure
variable {t B j d o β m w k l v c z:ℤ} (h:Measure t B j d o β m w k l v)
 (hc:c+z≤k-l) (hn:0≤c)
 (unpaid:1000000*(k-l)+1189100*l-1098466*v-78933*z<294170000000)
include h hc hn unpaid
theorem six60 {f:ℤ} (offset:2*d+o+4*v+5+2*f≤2*k) (tr:4*v≤B) (wr:1000*k+275*l≤318546000+1200*v) (mu:1000000*(k-l)+1175133*l-1103560*v-85519*z<291457000000)
 (bd:4*β+l≤k+m)
 (δ:ℤ) (g1:2*t+B+2*δ≤4*k) (g2:4*β+l+o≤k+m+δ) (g3:0≤δ)
 (U:ℤ) (bu:4*U+l≤k+m+3) (price:4*U+2097163+8*v≤8*k) :
  48*U+48*β+24*B+44*l+48*w+8*f<16*j+24*d+139*v:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
theorem five60 (mu75:1000000*(k-l)+1127000*l-1068800*v-95867*z<288398000000) (tr:4*v≤B) {U:ℤ} (pu:4*U+l≤k+m+3) (tt:t≤686000) {W:ℤ} (wu:4*W+2097156+B≤2*t+4*k) :
  4*(3*U+2*β+2*W)+6*B+4*l+8*w+2*m+2*c<2*j+4*d+36*v+2097152:=by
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
-- The selected row is charged in addition to the common column orders.
set_option maxHeartbeats 4200000 in
theorem low68 (small:j≤1+e) (edge3:0<yy→e=3→j=4→d≤0) (no5:0<yy→e≠5) (zl:0<yy→l=0)
 (n u t:ℤ) (an:yy≤n) (nd:2*d+9*yy≤4*n+B)
 (as0:n≤u) (ae:2*d+6*yy+l+e≤4*u+B)
 (bt:yy≤t) (bt0:e+yy-1≤4*t)
 (off:ℤ) (on:0≤off) (edge:e=1→l=0→B≤2→j=2→1≤off)
 (boost:(yy=0∧(e%4=2∨e%4=3))∨(yy=1∧(e%4=1∨e%4=2))→3*n+3*(yy+1)+(e-3*yy)/4≤D)
 (bill:3*n+3*yy+min (u-n) (t-yy)≤D):
 16*j+24*d+139*yy≤16*D+24*B+44*l+80*((e-3*yy)/4)+8*off:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hY:0<yy
 ·obtain ⟨y1,_,bo⟩:=p hY
  have:=no5 hY
  have hl0:=zl hY
  have edge30:=edge3 hY
  by_cases h1:e%4=1
  ·have:=boost (.inr ⟨y1,.inl h1⟩);have:=bo (by omega);lia
  by_cases h2:e%4=2
  ·have:=boost (.inr ⟨y1,.inr h2⟩);lia
  by_cases h3:e%4=3
  ·have:=bo (by omega);by_cases h:e=3<;>by_cases h2:j=4<;>lia
  lia
 by_cases s:e=1
 ·have m:=hx1 (by omega)
  by_cases a:l=0
  ·by_cases b:B≤2
   ·by_cases f:j=2
    ·have:=edge s a b f;lia
    lia
   lia
  lia
 by_cases h2:e%4=2
 ·have:=boost (.inl ⟨by lia,.inl h2⟩);lia
 by_cases h3:e%4=3
 ·have:=boost (.inl ⟨by lia,.inr h3⟩);have:=hx1 (by omega);lia
 by_cases he:e%2=1
 ·have:=hx1 he;lia
 lia
theorem high68 (big:1+e<j ∨ 0<yy ∧ e=3 ∧ j=4 ∧ 0<d) (no5:0<yy→e≠5) (zl:0<yy→l=0)
 (w:ℤ) (hw:0≤w) (reserve:2*w+6*yy+(e+2)/4-yy≤D)
 (boost:(yy=0∧(e%4=2∨e%4=3))∨(yy=1∧e%4=2)→2*w+6*yy+(e+2)/4-yy+5≤D)
 (extra:0<yy→e=4→B=4→2*w+7≤D)
 (able:4*d+2*j+(if w=0 then 2 else 3)*yy≤4*w+B+3*l+2*e):
 16*j+24*d+139*yy≤16*D+24*B+44*l+80*((e-3*yy)/4):=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hY:0<yy
 ·obtain ⟨y1,_,bo⟩:=p hY
  have:=no5 hY
  have:=zl hY
  by_cases h2:e%4=2
  ·have:=boost (.inr ⟨y1,h2⟩);split_ifs at able<;>lia
  by_cases he:e%2=1
  ·have:=bo he;by_cases e3:e=3<;>split_ifs at able<;>lia
  by_cases four:e=4∧B=4
  ·have:=extra hY four.1 four.2;split_ifs at able<;>lia
  by_cases hB:B≤4 <;> split_ifs at able <;> lia
 by_cases h2:e%4=2
 ·have:=boost (.inl ⟨by lia,.inl h2⟩);split_ifs at able<;>lia
 by_cases h3:e%4=3
 ·have:=boost (.inl ⟨by lia,.inr h3⟩);have:=hx1 (by omega);split_ifs at able<;>lia
 by_cases he:e%2=1
 ·have:=hx1 he;split_ifs at able<;>lia
 split_ifs at able<;>lia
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
theorem four (zl:0<yy→l=0) (low:j≤1+e→4*d+18*yy≤4*D+2*B)
 (hi:1+e<j → 4*d+2*j+13*yy≤4*D+B+3*l+2*e):
  2*j+4*d+36*yy≤4*D+6*B+4*l+2*e:=by
 obtain ⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hx:j≤1+e
 ·have:=low hx
  by_cases hY:0<yy
  ·have:=zl hY;obtain ⟨_,_,bo⟩:=p hY
   by_cases he:e%2=1
   ·have:=bo he;omega
   omega
  by_cases he:e%2=1
  ·have:=hx1 he;omega
  omega
 have:=hi (by omega)
 by_cases hY:0<yy
 ·have:=zl hY;obtain ⟨_,_,bo⟩:=p hY
  by_cases he:e=3
  ·have:=bo (by omega);omega
  omega
 omega
end Cut60
namespace Cut60
theorem four73 {j d B l e y b Q A D N:ℤ} (h:Info j d B l e y)
 (node:N≤1) (bb:0≤b) (bp:b+2*y≤B) (par:(b+l+e)%2=0)
 (dq:d+y≤Q) (ae:4*A+b=2*Q+l+e)
 (n:ℤ) (hn:n=(e-3*y)/4)
 (lo:2*(A-n)+2*((e-4*n+2)/4)+n≤D)
 (edge:0<N→y=0→e%4=1→j=e+1→l=0→d+1≤Q∨2*(A-n)+2*((e-4*n+2)/4)+n+1≤D)
 (hi:N+e<j→∃w:ℤ,0≤w∧2*j+4*d≤4*w+b+3*l+2*e∧w+(e+2)/4+3*((e-4*n+2)/4)≤D):
 8*j+16*d+68*y≤16*D+8*B+20*l+4*e:=by
 have copy:=h
 obtain ⟨⟨_,_,_,_⟩,_,pos,even,odd⟩:=h
 have yy:y≤1:=by by_cases hy:0<y;exact (pos hy).1.le;omega
 have eq:(e+2)/4=(e-4*n+2)/4+n:=by omega
 have r:3*y≤e-4*n ∧ e-4*n≤3*y+3:=by omega
 have nn:0≤n:=by omega
 have hn':3*y≤e-4*n:=r.1
 have mh:0≤(e-4*n+2)/4:=by omega
 by_cases bn:N+e<j
 ·obtain ⟨w,_,a,q⟩:=hi bn
  have bb':12*y≤4*B-2*b:=by
   by_cases u:0<y
   ·have:=pos u;omega
   omega
  have cap:68*y+4*e≤16*((e+2)/4)+48*((e-4*n+2)/4)+8*B-4*b+8*l:=by
   by_cases ht:0<y
   ·have bo:=(pos ht).2.2
    by_cases ho:e%2=1
    ·have:=bo ho;omega
    omega
   by_cases h1:e-4*n=1
   ·have:=odd (by omega)
    omega
   omega
  linarith only [cap,a,q]
 have save:8*j+36*y≤28*l+12*e-16*n+32*((e-4*n+2)/4) ∨ (y=0∧e%4=1∧j=e+1∧l=0):=by
  clear * - bn r nn yy even copy node
  have yl:=copy.nn.2.2
  by_cases a:y=1
  ·by_cases q:e-4*n=3 <;> omega
  by_cases a:e-4*n=1 <;> omega
 rcases save with s | ⟨u,v,z,t⟩
 ·linarith only [s,lo,ae,dq,bp,copy.nn.2.2.2]
 rcases edge (by omega) u v z t with ex|ex<;>omega

def keep78 (e y:ℤ):ℤ:=
 if y=0 ∧ e%4=1 then max 0 ((e-3*y)/4-1) else (e-3*y)/4
theorem fourRow78 {j d B l e y b Q A D N:ℤ} (h:Info j d B l e y)
 (node:N≤1) (bb:0≤b) (bp:b+2*y≤B) (par:(b+l+e)%2=0)
 (dq:d+y≤Q) (ae:4*A+b=2*Q+l+e)
 (n:ℤ) (hn:n=(e-3*y)/4)
 (lo:2*(A-n)+2*((e-4*n+2)/4)+n≤D)
 (edge:0<N→y=0→e%4=1→j=e+1→l=0→d+1≤Q∨2*(A-n)+2*((e-4*n+2)/4)+n+1≤D)
 (hi:N+e<j→∃w:ℤ,0≤w∧2*j+4*d≤4*w+b+3*l+2*e∧w+(e+2)/4+3*((e-4*n+2)/4)≤D):
 32*j+64*d+254*y≤64*D+32*B+95*l+13*e+192*keep78 e y:=by
 have p:=four73 h node bb bp par dq ae n hn lo edge hi
 have ylo:=h.nn.2.2.2
 have yhi:y≤1:=by by_cases a:0<y;exact (h.bonus a).1.le;omega
 have l0:=h.nn.2.2.1
 have e0:=h.high
 by_cases sp:y=0 ∧ e=2 ∧ l=0
 ·have free:0≤keep78 e y:=by unfold keep78;split<;>omega
  by_cases q:N+e<j
  ·obtain ⟨w,_,a,r⟩:=hi q
   omega
  omega
 have slack:3*e≤18*y+15*l+192*keep78 e y ∨ (y=0 ∧ l=0 ∧ (e=1∨e=3∨e=5)):=by
  clear * - ylo yhi l0 e0 sp
  have z:0≤(e-3*y)/4:=by omega
  unfold keep78;split <;> omega
 rcases slack with g|g
 ·linarith only[p,g]
 have free:0≤keep78 e y:=by unfold keep78;split<;>omega
 clear * - p g free
 rcases g with ⟨r,s,t|t|t⟩<;>omega
theorem uCMC {t B j d o β m w k l v:ℤ}
 (h:Measure t B j d o β m w k l v)
 (wr:1000*k+278*l≤318431000+1210*v)
 (tr:4*v≤B)
 (bd:4*β+l≤k+m)
 (U:ℤ) (bu:4*U+l≤k+m+3):
 128*U+128*β+32*B+95*l+13*m+64*w<32*j+64*d+254*v:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end Cut60
namespace Measure
theorem bill60 {t B j d o β m w k l v c z:ℤ} (h:Measure t B j d o β m w k l v)
 (hc:c+z≤k-l) (hn:0≤c)
 (unpaid:1000000*(k-l)+1189100*l-1098466*v-78933*z<294170000000)
 (mu74:1000000*(k-l)+1155158*l-1107443*v-95867*z<288003000000)
 (mu75:1000000*(k-l)+1127000*l-1068800*v-95867*z<288398000000)
 (ev75:k-l-z+2097166+11*v≤7*k+l)
 (wr:1000*k+275*l≤318546000+1200*v) (bd:4*β+l≤k+m) (bound:4*v+2*t+2097156+B≤10*k+4*l):
 192*k+96*β+72*B+120*l+40*m+30*c+96*w+4800<48*j+48*d+604*v+50331912:=by
 obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end Measure
namespace AbRow
variable {z:K}
theorem uwi (y:AbRow g p z) (i:K→+*F) (x:F):
 let k:=(v4 i x y.E+2)/4
 At4 i x y.A k∧At4 i x y.β k:=by
 intro k
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,←y.w.js,y.c.jj,←pow_mul]
 have vb0:=((a40 i x (f.a z)).mul (a4 i x y.E)).deriv
 rw[←bp] at vb0
 have vb:=vb0 (pow_ne_zero _ y.bn)
 rw[vpow i x y.bn] at vb
 have u:y.A^4=Ndom.derivative*f.a z*y.E+Ndom*y.β^4:=by
  rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have va0:At4 i x (y.A^4) (v4 i x y.E-1):=by
  rw[u]
  exact At4.add (((a40 i x (Ndom.derivative*f.a z)).mul (a4 i x y.E)).weaken (by omega))
   (((a40 i x Ndom).mul vb0).weaken (by omega))
 have va:=va0 (pow_ne_zero _ y.an)
 rw[vpow i x y.an] at va
 constructor<;>intro _<;>unfold k<;>omega

/-- In the fourth-power identity, differentiating the product on
the right preserves all but one order of E in the projected row. -/
theorem uAkk (y:AbRow g p z) (i:K→+*F) (x:F):
 At4 i x (y.A*p.dd g z+y.β*p.FF z) (v4 i x g.t+(v4 i x y.E+2)/4):=by
 let L:=y.A*p.dd g z+y.β*p.FF z
 let γ:=C y.w.γ
 have ae:γ^2*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
  unfold γ
  rw[←map_pow,y.w.mg,←y.w.md,y.aeq]
 have row:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at row
 obtain ⟨P,ep⟩:=row
 let M:=y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+γ*y.c.n*g.hz z*g.t
 have eq:M^2+Ndom*L^4=g.t^4*(γ^2*y.E*r.l*P):=by
  unfold M L
  rw[uAdt,←ae,←p.jet g z,y.mm]
  linear_combination γ^2*y.E*r.l*g.t^2*ep
 have df:=congrArg derivative eq
 rw[derivative_add,uc9,zero_add,derivative_mul,ufG,
  mul_zero,add_zero,derivative_mul (f:=g.t^4),ufG,zero_mul,zero_add,y.w.md] at df
 have h:=(((((a40 i x (γ^2)).mul (a4 i x y.E)).mul (a40 i x r.l)).mul (a40 i x P))).deriv
 have left:=((a4 i x g.t).pow 4).mul h
 rw[←df] at left
 intro ln
 have n:=left (mul_ne_zero (C_ne_zero.mpr y.w.mn) (pow_ne_zero 4 ln))
 rw[vmul i x (C_ne_zero.mpr y.w.mn) (pow_ne_zero 4 ln),vconst,vpow i x ln] at n
 omega

variable (y:AbRow g p z) (i:K→+*F) (x:F)
theorem noFive76 (pos:0<v4 i x (loc (Twin.ueZ y.D))):v4 i x y.E≠5:=by
 have nn:=vnn i x (loc (ueL y.σ))
 have off:=vnn i x (loc (off y.σ))
 have low:=Twin.uAiL i x pos
 have de:=vnn i x (delta y.σ)
 have na:=vnn i x (y.D.gj 2)
 have nb:=vnn i x (y.D.gj 1)
 have vs:=vsplit i x y.σ
 have vn:=(Twin.ukH i x pos).1
 obtain ⟨a,b,ov⟩:=y.w.u9E i x pos
 have p:=y.c
 have ta:=vtri i x (pow_ne_zero 4 p.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en)
  (mul_ne_zero ndomN (pow_ne_zero _ p.bn)) p.a4
 rw[vpow i x p.an,vmul i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en,
   vmul i x (C_ne_zero.mpr y.w.mn) y.D.ucc,vconst,vmul i x ndomN (pow_ne_zero _ p.bn),vpow i x p.bn] at ta
 norm_num at ta
 change v4 i x y.w.E≠5
 lia
def High76 : Prop := 1+v4 i x y.E<v4 i x y.J ∨
 0<v4 i x (loc (Twin.ueZ y.D)) ∧ v4 i x y.E=3 ∧ v4 i x y.J=4 ∧ 0<v4 i x y.Δ
theorem charge76 (hi:y.High76 i x):
  g.hz z≠0∧v4 i x g.t+v4 i x y.E+v4 i x r.l=
   2*v4 i x y.Δ+v4 i x y.J+v4 i x (g.hz z):=by
 rcases hi with hi | ⟨pos,ee,jj,dd⟩
 ·have:=vnode i x
  exact y.hcharge i x (by omega)
 have vn:=(Twin.ukH i x pos).1
 have o:=(y.w.uAkg i x y.c pos).1
 change 3+_≤v4 i x y.E at o
 have l:=Twin.uAiL i x pos
 have vs:=vsplit i x y.σ
 obtain ⟨j,hj,hx⟩:=vloc i x pos
 have rr:=(y.w.uD0e i x j hx (Finset.mem_filter.mp hj).2).1
 have dr:At4 i x (delta y.σ) 1:=by
  intro _
  rw[←y.dd2,vpow i x y.dn]
  omega
 have rr':At4 i x (y.σ.R+delta y.σ*f.msg z) 1:=by
  have v:=(rr.weaken (show 1≤v4 i x (loc (ueL y.σ)) by omega)).add
    ((dr.mul (a40 i x (C (y.D.y j)))).weaken (show (1:ℤ)≤1+0 by omega))
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at v
  exact v.add ((dr.mul (a40 i x _)).weaken (by omega))
 have a:At4 i x (y.J*(y.σ.R+delta y.σ*f.msg z)) (v4 i x (y.E*Ndom)+1):=by
  rw[vmul i x y.en ndomN]
  exact ((a4 i x y.J).mul rr').weaken (by omega)
 obtain ⟨n,b⟩:=uCNp i x _ _ _ _ _ (mul_ne_zero (mul_ne_zero y.dn' y.jn) f.hn)
  g.tn y.uCTh (mul_ne_zero y.en ndomN) a
 rw[vmul i x (mul_ne_zero y.dn' y.jn) f.hn,vmul i x y.dn' y.jn,
  ←y.dd2,vpow i x y.dn,vmul i x y.en ndomN,←r.hl,vmul i x f.hn (low (r:=r))] at b
 exact ⟨n,by omega⟩
theorem high60 (hi:y.High76 i x ∨ v4 i x Ndom+v4 i x y.E<v4 i x y.J) {m:ℤ}
 (fm:At4 i x (p.FF z) m) (dm:At4 i x (p.dd g z) m):
  4*v4 i x y.Δ+2*v4 i x y.J ≤
  4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+3*v4 i x r.l+2*v4 i x y.E:=by
 have hv:=vnode i x
 obtain ⟨hn,hc⟩:=hi.elim (y.charge76 i x) (y.hcharge i x)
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
 (reserve:v4 i x (loc (Twin.ueZ y.D))≤v4 i x M)
:
  2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (Twin.ueZ y.D))≤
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
 let u:=v4 i x (loc (Twin.ueZ y.D))
 have un:0≤u:=vnn ..
 have aa:At4 i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  ·have h:=(y.w.u9E i x pos).1
   have e:=(Twin.ukH i x pos).2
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
theorem high67 (hi:y.High76 i x) {m:ℤ}
 (fm:At4 i x (p.FF z) m) (dm:At4 i x (p.dd g z) m)
 (reserve:v4 i x (loc (Twin.ueZ y.D))≤max 0 (v4 i x g.t-m)):
  2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (Twin.ueZ y.D))≤
   4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 let u:=v4 i x (loc (Twin.ueZ y.D))
 have un:0≤u:=vnn ..
 have aa:At4 i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  ·have h:=(y.w.u9E i x pos).1
   have e:=(Twin.ukH i x pos).2
   rw[y.a];unfold u;omega
  have:=vnn i x (f.a z);omega
 change u≤_ at reserve
 have hv:=vnode i x
 obtain ⟨hn,hc⟩:=y.charge76 i x hi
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
theorem uCYi (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0)
 {D:ℤ} (row:min (v4 i x y.A) (v4 i x y.β)≤D):
 12*v4 i x y.Δ+8*v4 i x y.J≤24*v4 i x (p.FF z)+48*D:=by
 have dn:0≤D:=by have:=vnn i x y.A;have:=vnn i x y.β;omega
 have vn:=vnn i x (f.a z)
 have ee:=vnn i x y.E
 have ev:=y.j_even i x
 have an:=f.an z y.hz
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
 by_cases d:0<v4 i x y.Δ
 case neg=>
  have v:=y.vj i x
  have f0:=vnn i x (p.FF z)
  omega
 have d2:0< v4 i x (delta y.σ):=by rw[←y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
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
 have nn:=vnn i x y.σ.R
 have ar:=vparity i x y.σ d2
 rw[←y.a] at ar
 have mn2:=pow_ne_zero 2 ndomN
 have ff:=pow_ne_zero 4 fn
 have dv:=vdvd i x (mul_ne_zero (mul_ne_zero an rn) (mul_ne_zero mn2 ff)) y.move_div
 rw[←y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an rn) (mul_ne_zero mn2 ff),
   vmul i x an rn,vmul i x mn2 ff,vpow i x fn,vpow i x ndomN] at dv
 have ff0:=vnn i x (p.FF z)
 by_cases low:D=0<;>omega
private theorem uCGP {a b L e j d r D w A H M:ℤ}
 (n:0≤a) (nz:0≤w) (ll:0≤L) (mn:0≤M)
 (mm:2*M=b+L+e) (aa:a+M≤j+1) (jj:j≤e)
 (bound:j+r≤e) (move:2*d≤a+r+4*w)
 (sel:a+e-1≤4*D) (hd:d≤H) (eq:4*A+b=2*H+L+e)
 (ready:0<w→4*A≤a+e) :
 4*d+2*j≤2*e+4*D+4*w:=by
 by_cases h:0<w
 ·have ha:A≤D:=by have:=ready h;omega
  by_cases ht:2*a+4*w≤4*D <;> omega
 have p:2*a≤4*D+2:=by omega
 by_cases he:j=e <;> omega

theorem uCYj (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0)
 {D:ℤ} (row:min (v4 i x y.A) (v4 i x y.β)≤D)
 (ready:0<v4 i x (p.FF z)→v4 i x y.A≤v4 i x y.β):
  4*v4 i x y.Δ+2*v4 i x y.J≤2*v4 i x y.E+4*D+4*v4 i x (p.FF z):=by
 have dn:0≤D:=by have:=vnn i x y.A;have:=vnn i x y.β;omega
 have nz:=vnn i x (p.FF z)
 have j:=y.vj i x
 by_cases d:0<v4 i x y.Δ
 case neg=>omega
 have an:=f.an z y.hz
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
 have d2:0< v4 i x (delta y.σ):=by rw[←y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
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
 have mn2:=pow_ne_zero 2 ndomN
 have ff:=pow_ne_zero 4 fn
 have dv:=vdvd i x (mul_ne_zero (mul_ne_zero an rn) (mul_ne_zero mn2 ff)) y.move_div
 rw[←y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an rn) (mul_ne_zero mn2 ff),
   vmul i x an rn,vmul i x mn2 ff,vpow i x fn,vpow i x ndomN] at dv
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
 have dh:=vdvd i x y.qn y.qd
 have n:=y.vmb i x
 have ok:0<v4 i x (p.FF z)→4*v4 i x y.A≤v4 i x (f.a z)+v4 i x y.E:=by
  intro ff
  have:=ready ff
  omega
 exact uCGP (vnn i x (f.a z)) nz (vnn i x r.l) (vnn i x y.m) n
  (y.va i x) (by omega) bound (by omega) common dh v ok
end AbRow
namespace Batch
variable (b:Batch g p i) {z:K} (hz0:z∈b.W)
include hz0
theorem info60 (x:F) (ht:0<v4 i x b.T):
  Cut60.Info (v4 i x (b.row z hz0).J) (v4 i x (b.row z hz0).Δ) (v4 i x b.B)
  (v4 i x r.l) (v4 i x (b.row z hz0).E) (v4 i x (loc (Twin.ueZ (b.row z hz0).D))):=by
 have h:=b.bv z hz0 x ht
 refine ⟨⟨vnn ..,vnn ..,vnn ..,vnn ..⟩,(b.uuz hz0 x).2,?_,(b.row _ _).j_even i x,?_⟩
 ·intro a
  obtain ⟨m,k⟩:=b.u9A hz0 x ht a
  have bo:=b.uig z hz0 x ht
  have yo:=(Twin.ukH i x a).2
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
def uARC (z:K):Prop:=∀x:F,v4 i x b.T=0→0<v4 i x (p.FF z)→v4 i x (b.A z)≤v4 i x (b.β z)
theorem u7I (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0):
 v4 i x Ndom=0∧v4 i x g.t=0∧v4 i x (loc (Twin.ueZ (b.row z hz).D))=0 ∧
 v4 i x (p.FF z)≤v4 i x (p.BB z):=by
 have n:=p.fn g _ b.hy
 have f0:=vnn i x (p.FF b.y)
 have t:=vnn i x g.t
 have u:=vnn i x Ndom
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn] at ht
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have e:=vdvd i x (mul_ne_zero n (b.row z hz).bb) dv
 rw[vmul i x n (b.row z hz).bb] at e
 have h:=(b.uuz hz x).1
 have m:=vnn i x (loc (Twin.ueZ (b.row z hz).D))
 omega
-- The same b valuation makes the parities of E agree throughout the family.
theorem row66 {n:ℕ} (R:Matrix (Fin n) (Fin n) K[X]) (a:Fin n) {q₀:ℤ}
 (x:F) (e:∀j,At4 i x (R a j) q₀):At4 i x R.det q₀:=by
 rw[Matrix.det_apply']
 apply Batch.sumA
 intro σ _
 let c:Fin n→ℤ:=fun j=>if j=a then q₀ else 0
 have h:=uzy.prodA (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>c (σ j))
  (by
   intro j _
   unfold c
   split
   ·rename_i h;rw[h];exact e j
   exact a40 i x (R (σ j) j))
 rw[Equiv.sum_comp σ] at h
 simp only[c,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
 simpa only[zero_add] using (a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul h

theorem u6S (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 let c:ℤ:=(Twin.core47 (f.a z)).natDegree
 c+d≤(b.κ:ℤ)-r.l.natDegree ∧
 1000000*((b.κ:ℤ)-r.l.natDegree)+1189100*(r.l.natDegree:ℤ)-1098466*(y.D.n3:ℤ)-78933*d<294170000000:=by
 intro y d c
 have un:=y.unpaid
 unfold uwT at un
 have core:=Twin.unP _ y.D.ucc
 have ca:=(degABC y.D).1
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
 have lo:=y.D.hWF_lo
 unfold cost at ca same
 norm_num[wY] at lo ca same
 unfold c d
 rw[y.a]
 omega
theorem uBcp (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 (b.κ:ℤ)-r.l.natDegree-d+2097166+8*y.D.n3≤7*(b.κ:ℤ)+r.l.natDegree ∧
 1000000*((b.κ:ℤ)-r.l.natDegree)+1175133*(r.l.natDegree:ℤ)-1103560*(y.D.n3:ℤ)-85519*d<291457000000:=by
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
 unfold ujH
 iterate 9 right
 left
 iterate 6 right
 left
 have ex:=Int.natCast_nonneg (ucu.nativeExceptional y.D)
 omega
theorem cheap70 (hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 (b.κ:ℤ)-r.l.natDegree-d+2097166+11*y.D.n3≤7*(b.κ:ℤ)+r.l.natDegree ∧
 1000000*((b.κ:ℤ)-r.l.natDegree)+1177491*(r.l.natDegree:ℤ)-1093916*(y.D.n3:ℤ)-82106*d<292968000000:=by
 intro y d
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
 have lo:=y.D.hWF_lo
 unfold cost at same
 norm_num[wY] at lo same
 unfold d
 constructor
 ·have ev:=y.w.even67
  have eq63:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  omega
 by_contra h
 apply y.nop63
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
def real60 (a:Fin 6) (d:Bool):Prop:=a≠5∨d=false
def Shape (R:Six) (d:Bool):Prop:=∀j,real60 j d→∃z∈b.W,R j=pt (b.A z) (b.β z) (C (z^q))
theorem uAZe (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.ueZ y.D))
 ∃n:ℤ,u≤n∧2*v4 i x y.Δ+5*u≤4*n+v4 i x b.B ∧
  ∀z∈b.W,At4 i x (b.A z) n∧At4 i x (b.β z) u:=by
 intro y u
 let n:=max u ((2*v4 i x y.Δ+5*u-v4 i x b.B+3)/4)
 refine ⟨n,le_max_left ..,by unfold n;omega,?_⟩
 intro w hw
 have e:=b.uAhR hz hw x ht
 change 2*v4 i x y.Δ+5*u≤_ at e
 by_cases t:0<u
 ·have h:=b.uACX hz hw x t
  have:= (Twin.ukH i x t).2
  change u=1 at this
  constructor<;>intro nz<;>unfold n at *<;>omega
 have a:=vnn i x (b.A w)
 have b1:=vnn i x (b.β w)
 constructor<;>intro nz<;>unfold n at *<;>omega
theorem low60 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {d:Bool} {R:Six} (fit:b.Shape R d) (dn:R.det≠0):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.ueZ y.D))
 5*u≤v4 i x R.det ∧
 (d=false→6*v4 i x y.Δ+27*u≤4*v4 i x R.det+3*v4 i x b.B) ∧
 4*v4 i x y.Δ+18*u≤4*v4 i x R.det+2*v4 i x b.B:=by
 intro y u
 obtain ⟨n,un,c,e⟩:=b.uAZe hz x ht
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
-- The common Wronskian order costs two additional orders at
-- triple sites. The selected row also retains its own E order.
theorem uADi {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 let r₀:=v4 i x (loc (Twin.ueZ y.D))
 2*v4 i x y.Δ+6*r₀+v4 i x r.l+v4 i x (b.row w hw).E ≤
   4*v4 i x (b.A w)+v4 i x b.B ∧ 3*r₀≤v4 i x (b.row w hw).E:=by
 intro y r₀
 have same:Twin.ueZ y.D=Twin.ueZ (b.row w hw).D:=by
  unfold Twin.ueZ
  rw[show y.D.k=(b.row w hw).D.k from b.orders z hz w hw]
 have te:3*r₀≤v4 i x (b.row w hw).E:=by
  unfold r₀;rw[same];exact (b.uuz hw x).2
 refine ⟨?_,te⟩
 have cap:=b.uig w hw x ht
 rw[←same] at cap
 have eq:=(b.row w hw).vqa i x
 rw[←b.ae hw,←(b.same z hz w hw x ht).2,←y.qeq,vpow i x y.qn] at eq
 have hi:v4 i x y.Δ+2*r₀≤v4 i x y.Q:=by
  by_cases pos:0<r₀
  ·have one:r₀=1:=(Twin.ukH i x pos).2
   rw[one,show (2:ℤ)*1=2 by decide];exact y.w.qextra77 i x pos
  have d:=vdvd i x y.qn y.qd
  omega
 unfold r₀ at *
 omega

-- On the support of T, (vqa) and the two stable orders fix E modulo four.
theorem uAHu {w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F) (ht:0<v4 i x b.T):
 v4 i x (b.row z hz).E % 4 = v4 i x (b.row w hw).E % 4:=by
 obtain ⟨a,d⟩:=b.same z hz w hw x ht
 have p:=(b.row z hz).vqa i x
 have q:=(b.row w hw).vqa i x
 omega

-- If E and b are simple, the derivative in J is a unit. Its two
-- orders must both come from the square of the off-site locator.
theorem edge73 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T):
 let y:=b.row z hz
 v4 i x y.E=1 → v4 i x r.l=0 → v4 i x b.B≤2 → v4 i x y.J=2 →
 1≤v4 i x (loc (off y.σ)):=by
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
   rw[y.a,AbRow.E,AbRow.β,←y.w.js,y.c.jj,←pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[←bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[vpow i x y.bn] at vb
  have pa:=f.an z y.hz
  have un:=C_ne_zero.mpr y.w.mn
  have eq:=y.aeq
  rw[y.w.md] at eq
  have eqv:=vtri i x (mul_ne_zero (mul_ne_zero un pa) y.en) (pow_ne_zero _ y.an)
   (mul_ne_zero ndomN (pow_ne_zero _ y.bn)) eq
  rw[vmul i x (mul_ne_zero un pa) y.en,vmul i x un pa,vconst,
    vpow i x y.an,vmul i x ndomN (pow_ne_zero _ y.bn),vpow i x y.bn] at eqv
  have nn:=vnn i x Ndom
  omega
 let P:=f.a z*r.l*y.c.n
 have an:=f.an z y.hz
 have ln:=AbRow.low (r:=r)
 have pn:P≠0:=mul_ne_zero (mul_ne_zero an ln) y.c.nn
 have simple:v4 i x P=1:=by
  unfold P
  rw[vmul i x (mul_ne_zero an ln) y.c.nn,vmul i x an ln,←y.vmn i x,vm,va,hl]
  decide
 have unit:(P.derivative.map i).eval x≠0:=by
  intro bad
  have a:=(vtwo i x pn).mpr ⟨(vroot i x pn).mp (by omega),bad⟩
  omega
 have dn:P.derivative≠0:=by intro h;simp[h] at unit
 change v4 i x (loc (off y.σ)^2*P.derivative)=2 at hj
 have n:loc (off y.σ)≠0:=udS _
 rw[vmul i x (pow_ne_zero _ n) dn,vpow i x n,vunit i x unit] at hj
 omega
theorem uCWO (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {R:Six} (fit:b.Shape R false) (idx:Fin 6) (atidx:R idx=pt (b.A z) (b.β z) (C (z^q)))

 (e:Fin 6→ℤ)
 (rows:∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q)) ∧
   e a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4)
 (sel:e idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4)
 (dn:R.det≠0) (small:¬(b.row z hz).High76 i x):
 let y:=b.row z hz
 16*v4 i x y.J+24*v4 i x y.Δ+139*v4 i x (loc (Twin.ueZ y.D))+16*(∑a,e a)≤
 16*v4 i x R.det+24*v4 i x b.B+44*v4 i x r.l+96*e idx+8*v4 i x (loc (off y.σ)):=by
 intro y
 let u:=v4 i x (loc (Twin.ueZ y.D))
 let n:=max u ((2*v4 i x y.Δ+9*u-v4 i x b.B+3)/4)
 have cn:u≤n:=le_max_left ..
 have cu:0≤u:=vnn ..
 have rem (w:K) (hw:w∈b.W):
   let r₀:=(v4 i x (b.row w hw).E-3*u)/4
   n+r₀≤v4 i x (b.A w)∧u+r₀≤v4 i x (b.β w):=by
  have top (d u L E B A t:ℤ) (hu:u≤1) (ll:0≤L)
     (pa:2*d+6*u+L+E≤4*A+B) (va:(E+2)/4≤A) (vt:(E+2)/4≤t):
     max u ((2*d+9*u-B+3)/4)+(E-3*u)/4≤A∧u+(E-3*u)/4≤t:=by
    omega
  have ha:=((b.row w hw).uwi i x).1 (b.row w hw).an
  have hb:=((b.row w hw).uwi i x).2 (b.row w hw).bn
  rw[←b.ae hw] at ha
  rw[←b.βe hw] at hb
  have hu:u≤1:=by
   by_cases pos:0<u
   ·exact (Twin.ukH i x pos).2.le
   exact (not_lt.mp pos).trans (by decide)
  exact top _ _ _ _ _ _ _ hu (vnn i x r.l) (b.uADi hz hw x ht).1 ha hb
 let U:=v4 i x (b.A z)
 let V:=v4 i x (b.β z)
 let δ:=min (U-n) (V-u)
 let extra:=fun a=>if a=idx then δ else e a
 have billpt (a:K) (r₀:ℤ) (ru:n+r₀≤v4 i x (b.A a)) (rt:u+r₀≤v4 i x (b.β a)) (k:Fin 6):
     At4 i x (pt (b.A a) (b.β a) (C (a^q)) k) ((if k.val<3 then n else u)+r₀):=by
  exact (pte x (C (a^q)) (a4 i x (b.A a)) (a4 i x (b.β a)) k).weaken
    (by by_cases z:k.val<3
        ·rw[if_pos z,if_pos z];exact ru
        rw[if_neg z,if_neg z];exact rt)
 have col:∀j k,At4 i x (R j k) ((if k.val<3 then n else u)+extra j):=by
  intro j k
  unfold extra
  by_cases hj:j=idx
  ·rw[if_pos hj,hj,atidx]
   exact billpt z δ (by change n+min (U-n) (V-u)≤U;clear * - n U V u;omega)
     (by change u+min (U-n) (V-u)≤V;clear * - n U V u;omega) k
  obtain ⟨w,hw,hj',ee⟩:=rows j
  have hm:=rem w hw
  rw[if_neg hj,hj',ee]
  exact billpt w _ hm.1 hm.2 k
 have bill:=pos6 R x n u extra col dn
 have eq (d:ℤ) (E:Fin 6→ℤ) (k:Fin 6):
     (∑j,if j=k then d else E j)=(∑j,E j)+(d-E k):=by
  have tmp:(fun j=>if j=k then d else E j)=fun j=> E j+(if j=k then d-E k else 0):=by
   funext j
   by_cases ne:j=k
   ·rw[ne,if_pos rfl,if_pos rfl];omega
   rw[if_neg ne,if_neg ne,add_zero]
  rw[show (∑j,if j=k then d else E j)=(∑j,(E j+(if j=k then d-E k else 0))) from congrArg (Finset.sum Finset.univ) tmp,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
 unfold extra at bill
 rw[eq] at bill
 -- The leading coefficient vanishes at every triple site. Keep this
 -- factor in the derivative bound before dividing the order by four.
 have av:u≤v4 i x (f.a z):=by
  by_cases hit:0<u
  ·rw[y.a]
   exact (Twin.ukH i x hit).2.le.trans (y.w.u9E i x hit).1
  exact (not_lt.mp hit).trans (vnn ..)
 have beta71:v4 i x y.E+u-1≤4*V:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,AbRow.E,AbRow.β,←y.w.js,y.c.jj,←pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[←bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[vpow i x y.bn] at vb
  unfold V
  rw[b.βe hz]
  change _≤4*v4 i x y.β
  omega
 have boost (gen:(u=0∧(v4 i x y.E%4=2∨v4 i x y.E%4=3))∨(u=1∧(v4 i x y.E%4=1∨v4 i x y.E%4=2))):
    3*n+3*(u+1)+∑j,e j≤v4 i x R.det:=by
  have col' (j k:Fin 6):At4 i x (R j k) ((if k.val<3 then n else u+1)+e j):=by
   obtain ⟨w,hw,row,eq⟩:=rows j
   have ax:=rem w hw
   have bt:=((b.row w hw).uwi i x).2 (b.row w hw).bn
   rw[←b.βe hw] at bt
   have cc:=b.uAHu hz hw x ht
   change v4 i x y.E%4=_ at cc
   have bw:v4 i x (b.row w hw).E+u-1≤4*v4 i x (b.β w):=by
    let yw:=b.row w hw
    have bp:yw.β^4=(f.a w*yw.E).derivative:=by
     rw[yw.a,AbRow.E,AbRow.β,←yw.w.js,yw.c.jj,←pow_mul]
    have vb0:=((a4 i x (f.a w)).mul (a4 i x yw.E)).deriv
    rw[←bp] at vb0
    have vb:=vb0 (pow_ne_zero _ yw.bn)
    rw[vpow i x yw.bn] at vb
    have sa:=b.sameA z hz w hw x ht
    have avw:u≤v4 i x (f.a w):=sa ▸ av
    rw[b.βe hw];change v4 i x yw.E+u-1≤4*v4 i x yw.β;omega
   rw[row]
   apply (pte x _ (a4 i x (b.A w)) (a4 i x (b.β w)) k).weaken
   change e j=(v4 i x (b.row w hw).E-3*u)/4 at eq
   clear * - ax eq gen bt bw cc
   split_ifs<;>omega
  exact pos6 R x n (u+1) e col' dn
 have zl:0<u→v4 i x r.l=0:=by
  intro pos
  have t:=Twin.uAiL i x pos
  rwa[←y.lh] at t
 have off0:=vnn i x (loc (off y.σ))
 have edge:=b.edge73 hz x ht
 have finish (j d B L m r A t D S f₀ off:ℤ) (info:Cut60.Info j d B L m r)
     (sm:j≤1+m) (edge3:0<r→m=3→j=4→d≤0) (no5:0<r→m≠5) (zl:0<r→L=0) (ps:2*d+6*r+L+m≤4*A+B) (ft:m+r-1≤4*t)
     (req:f₀=(m-3*r)/4) (on:0≤off) (edge:m=1→L=0→B≤2→j=2→1≤off):
    let n:=max r ((2*d+9*r-B+3)/4)
    ((r=0∧(m%4=2∨m%4=3))∨(r=1∧(m%4=1∨m%4=2))→3*n+3*(r+1)+S≤D) →
    n+(m-3*r)/4≤A∧r+(m-3*r)/4≤t →
    3*n+3*r+(S+(min (A-n) (t-r)-f₀))≤D →
    16*j+24*d+139*r+16*S≤16*D+24*B+44*L+96*f₀+8*off:=by
   intro n boost rp pd
   have m3:=info.high
   have p:=Cut60.low68 (D:=D-S+f₀) info sm edge3 no5 zl n A t (le_max_left ..) (by unfold n;omega)
     (by omega) ps (by omega) (by omega) off on edge
     (by intro gg;have:=boost gg;omega) (by omega)
   omega
 exact finish _ _ _ _ _ _ U V _ _ _ _ (b.info60 hz x ht) (le_of_not_gt fun h=>small (.inl h))
   (fun a b c=>le_of_not_gt fun d=>small (.inr ⟨a,b,c,d⟩)) (y.noFive76 i x) zl
   (b.uADi hz hz x ht).1 beta71 sel off0 edge boost (rem z hz) bill
theorem uAkQ (hz:z∈b.W) (x:F):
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
theorem due68 {z:K} (hz:z∈b.W) (x:F):
 let y:=b.row z hz
 let R:=pt (b.A z) (b.β z) (C (z^q))
 let n:=v4 i x g.t+(v4 i x y.E+2)/4
 At4 i x (R ⬝ᵥ left6 (dual60 g p)) n∧At4 i x (R ⬝ᵥ right6 (dual60 g p)) n:=by
 intro y R n
 have t:=(b.row z hz).uAkk i x
 rw[←b.ae hz,←b.βe hz] at t
 constructor
 ·convert t using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,left6,dual60,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
 ·have h:=((a40 i x (C (z^q))).mul t)
  rw[zero_add] at h
  convert h using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,right6,dual60,Parts.dd,Parts.FF,Parts.BB,part,Square.hz,-map_pow]
  ring
theorem uCNv (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {R:Six} (fit:b.Shape R false) (idx:Fin 6) (atidx:R idx=pt (b.A z) (b.β z) (C (z^q)))

 (e:Fin 6→ℤ)
 (rows:∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q)) ∧
   e a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4)
 (sel:e idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4)
 (dn:R.det≠0) (hi:(b.row z hz).High76 i x):
 let y:=b.row z hz
 16*v4 i x y.J+24*v4 i x y.Δ+139*v4 i x (loc (Twin.ueZ y.D))+16*(∑a,e a)≤
 16*v4 i x R.det+24*v4 i x b.B+44*v4 i x r.l+96*e idx+8*v4 i x (loc (off y.σ)):=by
 intro y
 let u:=v4 i x (loc (Twin.ueZ y.D))
 let b₀:=(v4 i x y.E+2)/4
 let δ:=u-b₀
 have u0:0≤u:=vnn ..
 have u1:u≤1:=by
  by_cases pos:0<u
  ·exact (Twin.ukH i x pos).2.le
  omega
 obtain ⟨j,nj,lo⟩:=b.uAkQ hz x
 let c:=dual60 g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:At4 i x (p.FF z) m:=by
  exact (lo 2).add (((a40 i x (C (z^q))).mul (lo 3)).weaken (by change m≤0+m;omega))
 have d0:At4 i x (p.dd g z) m:=by
  rw[show p.dd g z=c 0+C (z^q)*c 1 by
   simp[c,dual60,Parts.dd,Square.hz,Parts.BB,part];ring]
  exact (lo 0).add (((a40 i x (C (z^q))).mul (lo 1)).weaken (by change m≤0+m;omega))
 have zl:0<u→v4 i x r.l=0:=by
  intro pos
  have t:=Twin.uAiL i x pos
  rwa[←y.lh] at t
 obtain ⟨extra,ex⟩:∃a:ℤ,a=if (u=0∧(v4 i x y.E%4=2∨v4 i x y.E%4=3))∨(u=1∧v4 i x y.E%4=2) then 1 else 0:=⟨_,rfl⟩
 let adj:Fin 6→ℤ:=fun a=>(if a=idx then δ+e idx+extra else 0)-(e a+extra)
 have eq:(∑a,adj a)=δ+e idx-(∑a,e a)-5*extra:=by
  simp only [adj,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
   Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring
 have costs (a:Fin 6) :
     (∀k,At4 i x (R a k) (u-adj a)) ∧
     At4 i x (R a ⬝ᵥ left6 c) (v4 i x g.t+u-adj a) ∧
     At4 i x (R a ⬝ᵥ right6 c) (v4 i x g.t+u-adj a):=by
  have row (w:K) (hw:w∈b.W) (rw₀:R a=pt (b.A w) (b.β w) (C (w^q)))
      (pay:u-adj a≤(v4 i x (b.row w hw).E+2)/4) :
      (∀k,At4 i x (R a k) (u-adj a)) ∧
      At4 i x (R a ⬝ᵥ left6 c) (v4 i x g.t+u-adj a) ∧
      At4 i x (R a ⬝ᵥ right6 c) (v4 i x g.t+u-adj a):=by
   rw[rw₀]
   have due:=b.due68 hw x
   have tt:v4 i x g.t+u-adj a≤v4 i x g.t+(v4 i x (b.row w hw).E+2)/4:=by
    rw[add_sub_assoc]
    exact add_le_add le_rfl pay
   refine ⟨?_,due.1.weaken tt,due.2.weaken tt⟩
   intro k
   rw[b.ae hw,b.βe hw]
   have t:=(b.row w hw).uwi i x
   exact (pte x (C (w^q)) t.1 t.2 k).weaken (by split<;>exact pay)
  by_cases aa:a=idx
  ·apply row z hz (aa.symm ▸ atidx)
   rw[aa]
   change u-((if idx=idx then u-b₀+e idx+extra else 0)-(e idx+extra))≤b₀
   rw[if_pos rfl]
   exact (show ∀ p q c d:ℤ,p-(p-q+c+d-(c+d))≤q from by intros;omega) _ _ _ _
  obtain ⟨w,hw,k,ee⟩:=rows a
  apply row w hw k
  change e a=(v4 i x (b.row w hw).E-3*u)/4 at ee
  unfold adj
  rw[if_neg aa,ee]
  have cc:=b.uAHu hz hw x ht
  change v4 i x y.E%4=_ at cc
  clear * - u1 cc ex
  rw[ex]
  split_ifs<;>omega
 have entry:∀a k,At4 i x (R a k) (u-adj a):=fun a=>(costs a).1
 have hn:0≤h:=le_max_left ..
 have reserve:2*h+6*u+b₀-u+5*extra≤v4 i x R.det-(∑a,e a)+e idx:=by
  by_cases h0:h=0
  ·have col:∀a k,At4 i x (R a k) ((if k.val<3 then u else u)+(-adj a)):=by
    intro a k;exact (entry a k).weaken (by split_ifs<;>omega)
   have p0:=pos6 R x u u (fun a=> -adj a) col dn
   rw[Finset.sum_neg_distrib,eq] at p0
   clear * - p0 h0
   unfold δ at p0
   omega
  have hm:h+u+m=v4 i x g.t+u:=by unfold h at *;omega
  have ok:∀a,At4 i x (R a ⬝ᵥ left6 c) (h+u+m-adj a) ∧
    At4 i x (R a ⬝ᵥ right6 c) (h+u+m-adj a):=by
   rw[hm];exact fun a=>(costs a).2
  have p0:=uBA7 (i:=i) (m:=m) (h:=h+u) (y:=u) adj x R dn c j nj rfl ok entry
  rw[eq] at p0
  clear * - p0
  unfold δ at p0
  omega
 have lift77 (hit:0<u) (em:v4 i x y.E=4) (b4:v4 i x b.B=4):
    2*h+7≤v4 i x R.det-(∑a,e a)+e idx:=by
  have yu:u=1:=(Twin.ukH i x hit).2
  have da:δ=0:=by unfold δ b₀;rw[em,yu];decide
  have ex0:extra=0:=by rw[ex,em,yu];decide
  have idx0:e idx=0:=by
   change e idx=(v4 i x y.E-3*u)/4 at sel
   rw[sel,em,yu]
   decide
  have adj0 (a:Fin 6):adj a= -e a:=by
   simp [adj,idx0,ex0,da]
  have more:∀a (o:Fin 6),o.val<3→At4 i x (R a o) (u+1-adj a):=by
   intro a o ho
   obtain ⟨w,hw,row,ee⟩:=rows a
   have d:=vnn i x y.Δ
   have ll:=vnn i x r.l
   have hi:2*v4 i x y.Δ+6*u+v4 i x r.l+v4 i x (b.row w hw).E≤
       4*v4 i x (b.A w)+v4 i x b.B:=(b.uADi hz hw x ht).1
   change e a=(v4 i x (b.row w hw).E-3*u)/4 at ee
   rw[row]
   apply (pte x _ (a4 i x (b.A w)) (a4 i x (b.β w)) o).weaken
   rw[if_pos ho]
   rw[adj0 a]
   clear * - hi d ll b4 yu ee
   omega
  by_cases h0:h=0
  ·have col:∀a k,At4 i x (R a k) ((if k.val<3 then u+1 else u)+(-adj a)):=by
    intro a k
    by_cases kk:k.val<3
    ·rw[if_pos kk];exact (more a k kk).weaken (by omega)
    rw[if_neg kk];exact (entry a k).weaken (by omega)
   have x0:=pos6 R x (u+1) u (fun a=> -adj a) col dn
   rw[Finset.sum_neg_distrib,eq] at x0
   clear * - x0 da yu ex0 h0
   omega
  have hm:h+u+m=v4 i x g.t+u:=by clear * - h0 h;unfold h at *;omega
  have ok:∀a,At4 i x (R a ⬝ᵥ left6 c) (h+u+m-adj a) ∧
    At4 i x (R a ⬝ᵥ right6 c) (h+u+m-adj a):=by
   rw[hm];exact fun a=>(costs a).2
  have p0:=pivot77 (i:=i) (m:=m) (h:=h+u) (y:=u) adj x R dn c j nj rfl ok entry more
  rw[eq] at p0
  clear * - p0 da ex0 yu
  omega
 suffices main:4*v4 i x y.Δ+2*v4 i x y.J+(if h=0 then 2 else 3)*u≤
     4*h+v4 i x b.B+3*v4 i x r.l+2*v4 i x y.E by
  have on:=vnn i x (loc (off y.σ))
  have ep:0≤extra:=by rw[ex];split<;>decide
  have pay:=Cut60.high68 (D:=v4 i x R.det-(∑a,e a)+e idx)
    (b.info60 hz x ht) hi (y.noFive76 i x) zl h hn (le_trans (le_add_of_nonneg_right (show 0≤5*extra by omega)) reserve)
    (by intro gg;have he1:extra=1:=(by rw[ex,if_pos gg]);simpa[he1,b₀,u,y] using reserve) lift77 main
  unfold y at *
  omega
 have bv:=b.uig z hz x ht
 by_cases h0:h=0
 ·rw[if_pos h0]
  have a:=y.high60 i x (.inl hi) f0 d0
  unfold h m c u y at *
  clear * - bv a
  omega
 rw[if_neg h0]
 have a:=y.high67 i x hi f0 d0 (show u≤h by omega)
 unfold h m c u y at *
 clear * - bv a
 omega
theorem hi60 (hz:z∈b.W) (x:F) (ht:0<v4 i x b.T)
 {d:Bool} {R:Six} (fit:b.Shape R d) (dn:R.det≠0)
 (hi:1+v4 i x (b.row z hz).E<v4 i x (b.row z hz).J):
 let y:=b.row z hz
 let u:=v4 i x (loc (Twin.ueZ y.D))
 let v:=4*v4 i x y.Δ+2*v4 i x y.J
 let e:=v4 i x b.B+3*v4 i x r.l+2*v4 i x y.E
 (d=false→v+11*u≤2*v4 i x R.det+e)∧v+13*u≤4*v4 i x R.det+e:=by
 intro y u v e
 obtain ⟨j,nj,lo⟩:=b.uAkQ hz x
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
  have bv:=b.uig z hz x ht
  have t:=y.high60 i x (.inl (.inl hi)) f0 d0
  unfold v h e u
  unfold y at *
  clear * - bv t
  omega
 have low:= (b.low60 hz x ht fit dn).1
 change 5*u≤_ at low
 have u0:0≤u:=vnn ..
 have u1:u≤1:=by
  by_cases pos:0<u
  ·exact (Twin.ukH i x pos).2.le
  omega
 by_cases small:h<u
 ·have ds:d=false→6*u≤v4 i x R.det:=by
   intro d0
   obtain ⟨n,un,_,rows⟩:=b.uAZe hz x ht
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
  have bv:=b.uig z hz x ht
  have t:=y.high67 i x (.inl hi) f0 d0 (le_of_not_gt small)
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
 obtain ⟨n,un,_,rows⟩:=b.uAZe hz x ht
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
 have q:=pivot (i:=i) (m:=m) (h:=h) (y:=u) (δ:=δ) 5 x R dn c j nj rfl ok entry
 clear * - q cost67 u0 small δ hn
 unfold δ at *
 cases d<;>simp at *<;>omega
end
section
def su60 (R:Six) (d:Bool):Prop:=∀j,j≠5∨d=false→∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q))
theorem uDhQ (R:Six) (d:Bool) (h:b.su60 R d):
 ∃L:Six,L.det=R.det∧b.Shape L d∧
   ∀(j:Fin 6) (w:K),w∈b.W→R j=pt (b.u w) (b.β w) (C (w^q))→L j=pt (b.A w) (b.β w) (C (w^q)):=by
 let L:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 3
 let M:=L.updateCol 1 fun j=>L j 1+b.k.m • L j 4
 have d0:L.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 6)≠3) _
 have d1:M.det=L.det:=Matrix.det_updateCol_add_smul_self L (by decide:(1:Fin 6)≠4) b.k.m
 have d2:=Matrix.det_updateCol_add_smul_self M (by decide:(2:Fin 6)≠5) b.k.m
 have row (j:Fin 6) (w:K) (hw:w∈b.W) (e:R j=pt (b.u w) (b.β w) (C (w^q))):
   (M.updateCol 2 fun j=>M j 2+b.k.m • M j 5) j=pt (b.A w) (b.β w) (C (w^q)):=by
  funext k
  fin_cases k<;>simp[M,L,e,b.au hw,pt,-map_pow]<;>ring
 refine ⟨_,d2.trans (d1.trans d0),?_,row⟩
 intro j hj
 obtain ⟨w,hw,e⟩:=h j hj
 exact ⟨w,hw,row j w hw e⟩
-- The degrees of the middle polynomial and the Wronskian agree
-- throughout the batch. Thus the order of the E degrees agrees with
-- the order of the beta degrees, including ties.
private theorem uC9U {Q L E N A B U T:ℕ}
 (q:Q+L+E=N+2*A) (m:2*N=B+L+E) (d:4*A=2097152+4*U) (h:2*Q=T):
 2097152+4*U+B=T+L+E:=by omega
private theorem uC91 (y:AbRow g p z) (k:Root4):
 2097152+4*y.β.natDegree+(f.b z).natDegree=
 (f.a z*(f.H*f.b z)).derivative.natDegree+r.l.natDegree+y.E.natDegree:=by
 have q:=congrArg natDegree y.qmu
 rw[natDegree_mul (mul_ne_zero y.qn (AbRow.low (r:=r))) y.en,
   natDegree_mul y.qn (AbRow.low (r:=r)),natDegree_mul y.c.nn (pow_ne_zero _ y.an),natDegree_pow] at q
 have m:=congrArg natDegree y.mm
 rw[natDegree_pow,natDegree_mul (mul_ne_zero y.b_ne (AbRow.low (r:=r))) y.en,
  natDegree_mul y.b_ne (AbRow.low (r:=r))] at m
 have h:=congrArg natDegree y.qeq
 rw[natDegree_pow] at h
 exact uC9U q m (y.bcaps k).2.2 h
theorem gap69 {z w:K} (hz:z∈b.W) (hw:w∈b.W)
 :
 (b.row w hw).E.natDegree+4*(b.β z).natDegree=
 (b.row z hz).E.natDegree+4*(b.β w).natDegree:=by
 have price (x:K) (hx:x∈b.W) :
    2097152+4*(b.β x).natDegree+(f.b x).natDegree=
    (f.a x*(f.H*f.b x)).derivative.natDegree+r.l.natDegree+(b.row x hx).E.natDegree:=by
  rw[b.βe hx]
  exact uC91 (b.row x hx) b.k
 obtain ⟨bb,qq⟩:=b.stable68 z hz w hw
 have fz:=price z hz
 have fw:=price w hw
 clear * - fz fw bb qq
 omega
private theorem uDzK (y:AbRow g p z) (k:Root4):
 4*(y.u k).natDegree≤cost y.D+y.E.natDegree+3:=by
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,AbRow.E,AbRow.β,←y.w.js,y.c.jj,←pow_mul]
 have bd:=natDegree_derivative_le (f.a z*y.E)
 rw[←bp,natDegree_pow] at bd
 have deg:=(degABC y.D).1
 rw[←y.a] at deg
 have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
 have dn:Ndom.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 have lo:y.u k^4=Ndom.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (Ndom.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[←lo,natDegree_pow] at u
 have ma:(Ndom.derivative*f.a z*y.E).natDegree≤(f.a z*y.E).natDegree:=by
  rw[mul_assoc]
  exact natDegree_mul_le.trans (by rw[dn,zero_add])
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 exact u.trans (max_le (by omega) (by omega))
-- All six rows have the same upper bound on the excess of u degree
-- over beta degree. Charge each row its own beta degree.
theorem flex69 {z w:K} (hz:z∈b.W) (hw:w∈b.W) :
 4*(b.u w).natDegree+r.l.natDegree+4*(b.β z).natDegree≤
 b.κ+(b.row z hz).E.natDegree+3+4*(b.β w).natDegree:=by
 let y:=b.row w hw
 have hm:y.E.natDegree+4*(b.β z).natDegree=
    (b.row z hz).E.natDegree+4*(b.β w).natDegree:=b.gap69 hz hw
 have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ w hw
 have uu:=uDzK y b.k
 rw[b.ue hw]
 change 4*(y.u b.k).natDegree+_+_≤_
 clear * - uu hm st
 omega
theorem uAGO (hz:z∈b.W):4*(b.β z).natDegree+r.l.natDegree≤b.κ+(b.row z hz).E.natDegree:=by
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
def ucap72 (hz:z∈b.W):ℕ:=min 131918 ((b.κ+(b.row z hz).E.natDegree+3-r.l.natDegree)/4)
theorem bound5 (R:Six) (fit:b.su60 R true) (hz:z∈b.W)
 (maxb:∀w∈b.W,(∃j:Fin 6,j≠5∧R j=pt (b.u w) (b.β w) (C (w^q)))→
  (b.β w).natDegree≤(b.β z).natDegree)
 (W:ℕ) (u:∀k,(R 5 k).natDegree≤2*W):
 R.det.natDegree≤3*b.ucap72 hz+2*(b.β z).natDegree+2*W:=by
 let B:=(b.β z).natDegree
 let a:Fin 6→ℕ:=fun j=>if j=5 then 2*W else B
 let c:Fin 6→ℕ:=fun k=>if k.val<3 then b.ucap72 hz-B else 0
 have ub:B≤b.ucap72 hz:=by
  have:=b.βdg hz
  have:=b.uAGO hz
  unfold B ucap72
  omega
 have d:=det_deg R a c (by
  intro j k
  by_cases t:j=5
  ·subst j;exact (u k).trans (by simp[a])
  obtain ⟨v,hv,e⟩:=fit j (.inl t)
  rw[e]
  have uv:(b.u v).natDegree≤b.ucap72 hz:=by
   have:=b.flex69 hz hv
   have:=maxb v hv ⟨j,t,e⟩
   have:=b.udg hv
   unfold ucap72
   omega
  refine (ptd _ _ _ _ _ uv (maxb v hv ⟨j,t,e⟩) (natDegree_C _) k).trans ?_
  change (if k.val<3 then b.ucap72 hz else B)≤a j+c k
  simp[a,c,t];split<;>omega)
 simp only[Fin.sum_univ_succ] at d
 simp[a,c] at d
 unfold B at *
 omega
end
section
theorem selectedFive79 (hz:z∈b.W) {R:Six} (idx:Fin 6)
 (row:R idx=pt (b.A z) (b.β z) (C (z^q))) (dn:R.det≠0) (x:F):
 v4 i x (b.row z hz).E≤4*v4 i x R.det+1:=by
 let u:ℤ:=(v4 i x (b.row z hz).E+2)/4
 let a:Fin 6→ℤ:=fun j=>if j=idx then u else 0
 have entry:∀j k,At4 i x (R j k) (a j+0):=by
  intro j k
  rw[add_zero]
  by_cases hj:j=idx
  ·subst j
   rw[row,b.ae hz,b.βe hz]
   have fee:=(b.row z hz).uwi i x
   simpa only [a,u,if_true,ite_self] using (pte x (C (z^q)) fee.1 fee.2 k)
  simpa [a,hj] using (a40 i x (R j k))
 have h:=uzy.detA (i:=i) x R a (fun _=>0) entry dn
 simp [a,u] at h
 omega
theorem point5 (hz:z∈b.W) {R:Six} (fit:b.Shape R true) (dn:R.det≠0)
 (idx:Fin 6) (row:R idx=pt (b.A z) (b.β z) (C (z^q))) (x:F):
 let y:=b.row z hz
 2*v4 i x y.J+4*v4 i x y.Δ+36*v4 i x (loc (Twin.ueZ y.D))≤
 4*v4 i x R.det+6*v4 i x b.B+4*v4 i x r.l+2*v4 i x y.E+8*v4 i x (p.BB z)+2*v4 i x (Twin.core47 (f.a z)):=by
 intro y
 have cg:=vnn i x (Twin.core47 (f.a z))
 have e:=vnn i x y.E
 have wb:=vnn i x (p.BB z)
 have a:=vnn i x R.det
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 have B:=vnn i x b.B
 have tr:=vnn i x (loc (Twin.ueZ y.D))
 by_cases h:0<v4 i x b.T
 ·have zl:0<v4 i x (loc (Twin.ueZ y.D))→v4 i x r.l=0:=by
   intro pos
   have t:=Twin.uAiL i x pos
   rwa[←y.lh] at t
  have pay:=Cut60.four (D:=v4 i x R.det) (b.info60 hz x h) zl
    (fun _=>(b.low60 hz x h fit dn).2.2)
    (fun g0=>by have h0:=(b.hi60 hz x h fit dn g0).2;omega)
  unfold y at *
  omega
 have t0:v4 i x b.T=0:=by omega
 have off0:=vnn i x (loc (off y.σ))
 obtain ⟨nm,nt,tr0,_⟩:=b.u7I hz x t0
 have j:=y.vj i x
 have h1:=b.outside hz x t0
 have e79:=b.selectedFive79 hz idx row dn x
 unfold y at *
 omega
theorem point6 (hz:z∈b.W) {R:Six} (fit:b.Shape R false)
 (idx:Fin 6) (k:R idx=pt (b.A z) (b.β z) (C (z^q))) (dn:R.det≠0) (x:F)
 (u:Fin 6→ℤ)
 (inside:0<v4 i x b.T→
    (∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q)) ∧
     u a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4) ∧
    u idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (Twin.ueZ (b.row z hz).D)))/4)
 (outside:v4 i x b.T=0→(∑j,u j)≤v4 i x R.det∧
    min (v4 i x (b.A z)) (v4 i x (b.β z))≤u idx):
 let y:=b.row z hz
 16*v4 i x y.J+24*v4 i x y.Δ+139*v4 i x (loc (Twin.ueZ y.D))+16*(∑j,u j)≤
 16*v4 i x R.det+24*v4 i x b.B+44*v4 i x r.l+48*v4 i x (p.BB z)+96*u idx+8*v4 i x (loc (off y.σ)):=by
 intro y
 have e:=vnn i x y.E
 have wb:=vnn i x (p.BB z)
 have a:=vnn i x R.det
 have t:=vnn i x b.T
 have l:=vnn i x r.l
 have B:=vnn i x b.B
 have tr:=vnn i x (loc (Twin.ueZ y.D))
 by_cases h:0<v4 i x b.T
 ·obtain ⟨rows,sel⟩:=inside h
  by_cases small:¬y.High76 i x
  ·have pay:=b.uCWO hz x h fit idx k u rows sel dn small
   unfold y at *
   omega
  have pay:=b.uCNv hz x h fit idx k u rows sel dn (not_not.mp small)
  unfold y at *
  omega
 have t0:v4 i x b.T=0:=by omega
 have off0:=vnn i x (loc (off y.σ))
 obtain ⟨nm,nt,tr0,_⟩:=b.u7I hz x t0
 have n:=p.fn g _ b.hy
 have m:=p.fn g _ (b.sub hz)
 obtain ⟨debt,row⟩:=outside t0
 rw[b.ae hz,b.βe hz] at row
 have h1:=y.uCYi i x nt nm m row
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have h2:=vdvd i x (mul_ne_zero n y.bb) dv
 rw[vmul i x n y.bb] at h2
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn] at t0
 have h3:=vnn i x (p.FF b.y)
 unfold y at *
 omega
theorem uAm5 (hz:z∈b.W):
 4*((b.row z hz).D.n3:ℤ)≤b.B.natDegree:=by
 let T:=loc (Twin.ueZ (b.row z hz).D)
 let G:Finset F:=(T.map i).roots.toFinset
 have point (x:F) (_:x∈G):4*v4 i x T≤v4 i x b.B:=by
  by_cases h:0<v4 i x T
  ·have sc:=(b.uuz hz x).1
   have atT:0<v4 i x b.T:=by
    have n:=p.fn g _ b.hy
    have a:=vnn i x g.t
    have c:=vnn i x (p.FF b.y)
    rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn]
    unfold T at h
    omega
   have lo:=(b.u9A hz x atT h).1
   have hi:=b.uig z hz x atT
   have eq:=(Twin.ukH i x h).2
   unfold T at *
   omega
  have:=vnn i x b.B
  omega
 have sum:=Finset.sum_le_sum (s:=G) point
 rw[←Finset.mul_sum,vFull i T G (Finset.Subset.refl _)] at sum
 have vb:=vSum i b.B G
 unfold T at sum
 rw[Twin.urk] at sum
 exact sum.trans vb
theorem five_deg (R:Six) (fit:b.su60 R true) (dn:R.det≠0) (hz:z∈b.W)
 (idx:Fin 6) (row:R idx=pt (b.u z) (b.β z) (C (z^q))) {W:ℕ}
 (wu:4*W+2097156+b.B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*b.κ):
 3*b.ucap72 hz+2*(b.β z).natDegree+2*W<524288+R.det.natDegree:=by
 obtain ⟨L,eq,ha,rows⟩:=b.uDhQ R _ fit
 have d0:L.det≠0:=eq.symm ▸ dn
 let y:=b.row z hz
 let T:=loc (Twin.ueZ y.D)
 let G:Finset F:=((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.point5 hz (R:=L) ha d0 idx (rows idx z hz row) x)
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans Finset.subset_union_left)
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans Finset.subset_union_left)
 have tr:=vFull i T G Finset.subset_union_right
 unfold T at tr
 rw[Twin.urk] at tr
 have vg:=vSum i R.det G
 have vb:=vSum i b.B G
 have vl:=vSum i r.l G
 have ve:=vSum i y.E G
 have vw:=vSum i (p.BB z) G
 have vc:=vSum i (Twin.core47 (f.a z)) G
 have mu75:1000000*((b.κ:ℤ)-r.l.natDegree)+1127000*(r.l.natDegree:ℤ)-1068800*(y.D.n3:ℤ)-95867*((denominator (y.D.gj 2)).natDegree:ℤ)<288398000000:=by
  have row:=y.tail63.2.2.2.2.2.1
  have st:ub2.cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
  have lo:=y.D.hWF_lo
  unfold ub2.cost at st
  norm_num[wY] at st lo
  omega
 have pay:=(b.meas z hz).five60 (b.u6S hz).1 (by positivity) (b.u6S hz).2 mu75 (b.uAm5 hz) (U:=b.ucap72 hz) (by have:=b.uAGO hz;unfold ucap72;omega) (by have:=g.tt60;have:=rl60 r;omega) (W:=W) (by omega)
 unfold y at *
 omega
theorem uDMN (hz:z∈b.W) (x:F) (ng:0<v4 i x Ndom):
 let y:=b.row z hz
 v4 i x y.E%4=1→v4 i x r.l=0→
 v4 i x y.Δ+1≤v4 i x y.Q ∨ 2≤v4 i x (f.a z):=by
 intro y he hl
 have nd:=vnode i x
 have bv:=vnn i x (f.b z)
 have na:=vnn i x (f.a z)
 have pa:=f.an z y.hz
 have un:=C_ne_zero.mpr y.w.mn
 have eq:=y.aeq
 rw[y.w.md] at eq
 have eqv:=vtri i x (mul_ne_zero (mul_ne_zero un pa) y.en) (pow_ne_zero _ y.an)
   (mul_ne_zero ndomN (pow_ne_zero _ y.bn)) eq
 rw[vmul i x (mul_ne_zero un pa) y.en,vmul i x un pa,vconst,
    vpow i x y.an,vmul i x ndomN (pow_ne_zero _ y.bn),vpow i x y.bn] at eqv
 by_cases ha:2≤v4 i x (f.a z)
 ·exact Or.inr ha
 left
 have eh:{a e n α β:ℤ}→n≤1→0<n→0≤a→¬2≤a→e%4=1→
    (4*α≠n+4*β→0+a+e=min (4*α) (n+4*β))→a=0 ∧ e<4*α:=by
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
  rw[←y.qeq,vpow i x y.qn] at e
  clear * - e pd high hl bv;omega
 have pd':0<v4 i x (delta y.σ):=by rw[←y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rv⟩:=dR_mul i x y.σ pd'
 have unit:v4 i x y.σ.R=0:=by
  have a:=vparity i x y.σ pd'
  rw[←y.a] at a
  have t:=vnn i x y.σ.R
  clear * - t a va rv;omega
 have fh:0<v4 i x f.H:=by
  rw[←r.hl,vmul i x f.hn AbRow.low] at ng
  clear * - hl ng;omega
 have by0:y.Q*y.σ.R=y.Δ*f.H*y.w.B+y.w.p*delta y.σ:=by
  have eq:=y.w.by0
  rw[show y.w.Δ=y.Δ from rfl,show y.w.q=y.Q from rfl] at eq
  rw[y.hh,mul_comm (loc (off y.σ)),←mul_assoc,←eq]
  rw[add_comm,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have pay:At4 i x (y.Q*y.σ.R) (v4 i x y.Δ+1):=by
  rw[by0,←y.dd2]
  exact (((a4 i x y.Δ).mul (a4 i x f.H)).mul (a40 i x y.w.B)).weaken (by omega) |>.add
   (((a40 i x y.w.p).mul ((a4 i x y.Δ).pow 2)).weaken (by omega))
 have fin:=pay (mul_ne_zero y.qn rn)
 rw[vmul i x y.qn rn,unit,add_zero] at fin
 exact fin
theorem uBkh (R:Matrix (Fin 4) (Fin 4) K[X]) (a c:Fin 4→ℕ) (e:∀j k,(R j k).natDegree≤a j+c k):
  R.det.natDegree≤(∑j,a j)+(∑j,c j):=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _=>e (σ j) j).trans ?_)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ]
theorem uAS5 (x:F) (R:Matrix (Fin 4) (Fin 4) K[X]) (a c:Fin 4→ℤ) (e:∀j k,At4 i x (R j k) (a j+c k)):
  At4 i x R.det ((∑j,a j)+(∑j,c j)):=by
 rw[Matrix.det_apply']
 apply Batch.sumA
 intro σ _
 have b:=prodA (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>a (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ] at b
 simpa only [zero_add] using (a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
theorem uBgI (R:Matrix (Fin 4) (Fin 4) K[X]) (j:Fin 4) (v:Fin 4→K[X]):
 (R.updateCol j (R *ᵥ v)).det=v j*R.det:=by
 change (R.updateCol j (fun k=>∑a,R k a*v a)).det=_
 simpa only [smul_eq_mul,mul_comm] using Matrix.det_updateCol_sum R j v
theorem uAdx (w:Fin 4→K) (j k:Fin 4) (x:F) {a b':ℤ}
 (ha:At4 i x (b.A (w j)) a) (hb:At4 i x (b.β (w j)) b'):
 At4 i x (b.mat w b.A j k) (if k.val<2 then a else b'):=by
 have h:=((a40 i x (C ((w j)^q))).mul ha)
 have g:=((a40 i x (C ((w j)^q))).mul hb)
 rw[zero_add] at h g
 fin_cases k
 ·exact ha
 ·exact h
 ·exact hb
 ·exact g

theorem uCoC (x:F) (R:Matrix (Fin 4) (Fin 4) K[X]) (dn:R.det≠0)
 (c:Fin 4→K[X]) (j:Fin 4) (nj:c j≠0) (r:Fin 4→ℤ) (t:ℤ)
 (ent:∀a k,At4 i x (R a k) (r a))
 (due:∀a,At4 i x (R a ⬝ᵥ c) (t+r a)):
 max 0 (t-v4 i x (c j))+∑a,r a≤v4 i x R.det:=by
 have plain:=uAS5 (i:=i) x R r (fun _=>0) (by simpa using ent) dn
 simp only[Finset.sum_const_zero,add_zero] at plain
 let T:=R.updateCol j (R *ᵥ c)
 let a:=fun k:Fin 4=>if k=j then t else 0
 have det:T.det=c j*R.det:=uBgI R j c
 have dn':T.det≠0:=by rw[det];exact mul_ne_zero nj dn
 have bill:=uAS5 (i:=i) x T r a (by
  intro u k
  by_cases e:k=j
  ·subst k
   rw[show r u+a j=t+r u by simp[a,add_comm]]
   simpa only[T,Matrix.updateCol_self,Matrix.mulVec] using due u
  unfold T a
  rw[Matrix.updateCol_ne e,if_neg e,add_zero]
  exact ent u k) dn'
 rw[det,vmul i x nj dn,show (∑k,a k)=t by simp[a]] at bill
 omega

private theorem raise77 {a b c l u e f p q:ℤ}
 (p1:4*p+b=c+l+e) (p2:4*q+b=c+l+f)
 (ord:a-a%2≤f) (hit:2≤a ∧ u=0 ∧ e%4=1):
 1≤(f-3*u)/4:=by
 have pos:1<f:=by omega
 have r:f=e+4*(q-p):=by linarith only [p1,p2]
 clear * - r pos hit
 omega
def u5l (x:F) (z:K):ℤ:=
 if v4 i x b.T=0 then min (v4 i x (b.A z)) (v4 i x (b.β z)) else
 if hz:z∈b.W then Cut60.keep78 (v4 i x (b.row z hz).E) (v4 i x (loc (Twin.ueZ (b.row z hz).D))) else 0

theorem uCOY (w:Fin 4→K) (hw:∀j,w j∈b.W) (idx:Fin 4) (dn:(b.mat w b.A).det≠0)
 (x:F) (ht:0<v4 i x b.T):
 let y:=b.row _ (hw idx)
 32*v4 i x y.J+64*v4 i x y.Δ+254*v4 i x (loc (Twin.ueZ y.D))+64*∑k,b.u5l x (w k)≤
 64*v4 i x (b.mat w b.A).det+32*v4 i x b.B+95*v4 i x r.l+13*v4 i x y.E+
 256*b.u5l x (w idx):=by
 intro y
 let u:=v4 i x (loc (Twin.ueZ y.D))
 let e:=v4 i x y.E
 let n:ℤ:=(e-3*u)/4
 let t:ℤ:=(e-4*n+2)/4
 let A:=v4 i x y.A
 let extra:ℤ:=if 2≤v4 i x (f.a (w idx)) ∧ u=0 ∧ e%4=1 then 1 else 0
 have nonneg:0≤extra:=by unfold extra;split<;>omega
 let saved:Fin 4→ℤ:=fun j=>b.u5l x (w j)
 let L:ℤ:=(∑j,saved j)-saved idx
 have sv (j:Fin 4):saved j=Cut60.keep78 (v4 i x (b.row _ (hw j)).E) u:=by
  have same:Twin.ueZ y.D=Twin.ueZ (b.row _ (hw j)).D:=by
   unfold Twin.ueZ
   rw[show y.D.k=(b.row _ (hw j)).D.k from b.orders _ (hw idx) _ (hw j)]
  unfold saved u5l u
  rw[if_neg (ne_of_gt ht),dif_pos (hw j),same]
 let a:Fin 4→ℤ:=fun j=>if j=idx then n else extra+saved j
 have nn (j:Fin 4):a j≤(v4 i x (b.row _ (hw j)).E-3*u)/4:=by
  by_cases h:j=idx
  ·subst j;rw[show a idx=n by simp[a]]
  have u1:3*u≤v4 i x (b.row _ (hw j)).E:=(b.uADi (hw idx) (hw j) x ht).2
  rw[show a j=extra+saved j by simp[a,h],sv j]
  unfold extra;split
  ·rename_i h'
   have ord:=(b.row _ (hw j)).w.uAX1 i x
   rw[←(b.row _ (hw j)).a,←b.sameA _ (hw idx) _ (hw j) x ht] at ord
   change _≤v4 i x (b.row _ (hw j)).E at ord
   have p1:=y.vqa i x
   have p2:=(b.row _ (hw j)).vqa i x
   obtain ⟨bs,qs⟩:=b.same _ (hw idx) _ (hw j) x ht
   rw[←bs,←qs] at p2
   have up:=raise77 p1 p2 ord h'
   have rem:v4 i x (b.row _ (hw j)).E%4=1:=by
    have he:v4 i x y.E%4=1:=h'.2.2
    clear * - he p1 p2
    omega
   have hu:=h'.2.1
   clear * - rem hu up
   unfold Cut60.keep78;rw[if_pos ⟨hu,rem⟩];omega
  clear * - u1
  unfold Cut60.keep78;split<;>omega
 have amt (j:Fin 4):
    A-n+a j≤v4 i x (b.A (w j)) ∧
    t+a j≤v4 i x (b.β (w j)) ∧
    t+a j≤(v4 i x (b.row _ (hw j)).E+2)/4:=by
  have e1:=y.vqa i x
  have e2:=(b.row _ (hw j)).vqa i x
  obtain ⟨bs,qs⟩:=b.same _ (hw idx) _ (hw j) x ht
  rw[←bs,←qs] at e2
  have lb:=nn j
  have β0:=((b.row _ (hw j)).uwi i x).2 (b.row _ (hw j)).bn
  rw[b.ae (hw j),b.βe (hw j)]
  have lemma73 (v₁ v₂ w t a d f l s u:ℤ) (h:v₁*4+f=l+s+w)
      (g:v₂*4+f=l+s+t) (px:a≤(t-3*u)/4) (q:(t+2)/4≤d) :
      let m:=(w-3*u)/4
      let h:=(w-4*m+2)/4
      v₁-m+a≤v₂∧h+a≤d∧h+a≤(t+2)/4:=by
   intro m h
   have eq:(t-3*u)/4=(w-3*u)/4+(v₂-v₁):=by omega
   unfold h m
   omega
  rw[mul_comm 4] at e1 e2
  exact lemma73 _ _ _ _ _ _ _ _ _ _ e1 e2 lb β0
 have sa:(∑j,a j)=n+3*extra+L:=by
  unfold a L;fin_cases idx <;> simp [Fin.sum_univ_four] <;> ring
 have detlo:2*(A-n)+2*t+n+3*extra+L≤v4 i x (b.mat w b.A).det:=by
  let c:Fin 4→ℤ:=fun k=>if k.val<2 then A-n else t
  have pay:=uAS5 (i:=i) x (b.mat w b.A) a c (by
   intro j k
   have v:=b.uAdx w j k x (a4 i x _) (a4 i x _)
   apply v.weaken
   have vj:=amt j
   unfold c;by_cases i:k.val<2
   ·rw[if_pos i,if_pos i,add_comm];exact vj.1
   rw[if_neg i,if_neg i,add_comm];exact vj.2.1) dn
  rw[sa,show (∑k,c k)=2*(A-n)+2*t by simp[Fin.sum_univ_four,c];ring] at pay
  clear * - pay;omega
 have bound:=b.uig _ (hw idx) x ht
 have pm:=y.vmb i x
 have de:v4 i x y.Δ+u≤v4 i x y.Q:=by
  by_cases k:0<u
  ·rw[show u=1 from (Twin.ukH i x k).2]
   exact y.w.uAm6 i x k
  have:=vdvd i x y.qn y.qd
  clear * - this k;omega
 have va:=y.vqa i x
 rw[←y.qeq,vpow i x y.qn] at va
 have final:32*v4 i x y.J+64*v4 i x y.Δ+254*u≤64*(v4 i x (b.mat w b.A).det-L)+32*v4 i x b.B+95*v4 i x r.l+13*e+192*Cut60.keep78 e u:=by
  apply Cut60.fourRow78 (N:=v4 i x Ndom) (b.info60 (hw idx) x ht) (vnode i x) (vnn i x (f.b (w idx))) bound
    (by clear * - pm;unfold y at pm;omega) de va n rfl
  ·change 2*(A-n)+2*t+n≤_;clear * - detlo nonneg;omega
  ·intro ng hu he hj hl
   rcases b.uDMN (hw idx) x ng he hl with hh|hh
   ·exact .inl hh
   right
   have ex:extra=1:=if_pos ⟨hh,hu,he⟩
   change 2*(A-n)+2*t+n+1≤_
   clear * - detlo ex
   omega
  intro hi
  obtain ⟨j,nj,lo⟩:=b.uAkQ (hw idx) x
  let c:=dual60 g p
  let m:=v4 i x (c j)
  let h:=max 0 (v4 i x g.t-m)
  have f0:At4 i x (p.FF (w idx)) m:=by
   exact (lo 2).add (((a40 i x (C ((w idx)^q))).mul (lo 3)).weaken (by change m≤0+m;omega))
  have d0:At4 i x (p.dd g (w idx)) m:=by
   rw[show p.dd g (w idx)=c 0+C ((w idx)^q)*c 1 by
    simp[c,dual60,Parts.dd,Square.hz,Parts.BB,part];ring]
   exact (lo 0).add (((a40 i x _).mul (lo 1)).weaken (by change m≤0+m;omega))
  refine ⟨h,le_max_left ..,by simpa only [add_assoc,add_comm,add_left_comm] using y.high60 i x (.inr hi) f0 d0,?_⟩
  let r':Fin 4→ℤ:=fun l=>t+a l
  have en (l k:Fin 4):At4 i x (b.mat w b.A l k) (r' l):=by
   have u:=(b.row _ (hw l)).uwi i x
   rw[←b.ae (hw l),←b.βe (hw l)] at u
   exact (b.uAdx w l k x u.1 u.2).weaken (by split<;>exact (amt l).2.2)
  have du (l:Fin 4):At4 i x (b.mat w b.A l ⬝ᵥ c) (v4 i x g.t+r' l):=by
   have v:=(b.row _ (hw l)).uAkk i x
   rw[←b.ae (hw l),←b.βe (hw l)] at v
   apply At4.weaken _ (add_le_add_right (amt l).2.2 (v4 i x g.t))
   convert v using 1
   simp[c,dual60,dotProduct,Fin.sum_univ_four,mat,Parts.FF,Parts.dd,Parts.BB,hz,part,-map_pow]
   ring
  have high:=uCoC x _ dn c j nj r' _ en du
  rw[show (∑l,r' l)=4*t+(n+3*extra+L) by simp[r',Finset.sum_add_distrib,sa]] at high
  change h+((e+2)/4)+3*t≤_
  change h+(4*t+(n+3*extra+L))≤_ at high
  clear * - high nonneg
  unfold t at *
  omega
 have idxsave:saved idx=Cut60.keep78 e u:=sv idx
 rw[←idxsave] at final
 clear * - final
 unfold L saved u e at *
 omega
theorem uC7U (w:Fin 4→K) (hw:∀j,w j∈b.W) (idx:Fin 4) (dn:(b.mat w b.A).det≠0)
 (x:F) (ready:b.uARC (w idx)):
 let y:=b.row _ (hw idx)
 32*v4 i x y.J+64*v4 i x y.Δ+254*v4 i x (loc (Twin.ueZ y.D))+64*∑k,b.u5l x (w k)≤
 64*v4 i x (b.mat w b.A).det+32*v4 i x b.B+95*v4 i x r.l+13*v4 i x y.E+
 64*v4 i x (p.BB (w idx))+256*b.u5l x (w idx):=by
 intro y
 have pos:=vnn i x b.T
 have pw:=vnn i x (p.BB (w idx))
 by_cases hit:0<v4 i x b.T
 ·have h:=b.uCOY w hw idx dn x hit
  unfold y;omega
 have outside:v4 i x b.T=0:=by omega
 let u:Fin 4→ℤ:=fun j=>b.u5l x (w j)
 have vr (j:Fin 4):u j=min (v4 i x (b.A (w j))) (v4 i x (b.β (w j))):=by simp[u,u5l,outside]
 have entry (j k:Fin 4):At4 i x (b.mat w b.A j k) (u j+0):=by
  rw[vr,add_zero]
  apply (b.uAdx w j k x (a4 i x _) (a4 i x _)).weaken
  split
  ·exact min_le_left ..
  exact min_le_right ..
 have pay:=uAS5 x _ u (fun _=>0) entry dn
 rw[Finset.sum_const_zero,add_zero] at pay
 obtain ⟨nm,nt,tr,hf⟩:=b.u7I (hw idx) x outside
 have gg:=vr idx
 rw[b.ae (hw idx),b.βe (hw idx)] at gg
 have cond:0<v4 i x (p.FF (w idx))→v4 i x y.A≤v4 i x y.β:=by
  intro ff
  have ord:=ready x outside ff
  rw[b.ae (hw idx),b.βe (hw idx)] at ord
  exact ord
 have hh:=y.uCYj i x nt nm (p.fn g _ y.hz) (le_of_eq gg.symm) cond
 have cost (j d w e a u:ℤ) (m:4*d+2*j≤2*e+4*u+4*a) (ha:a≤w)
   (hn:0≤u) (he:0≤e) (lo:e-1≤4*u) (even:j%2=0):
   32*j+64*d≤13*e+64*w+256*u:=by
  by_cases hu:u=0 <;> omega
 have ep:=vnn i x y.E
 have ub:0≤u idx:=by rw[gg];exact le_min (vnn ..) (vnn ..)
 have lo:v4 i x y.E-1≤4*u idx:=by
  have aa:=(y.uwi i x).1 y.an
  have bb:=(y.uwi i x).2 y.bn
  change u idx=min (v4 i x y.A) (v4 i x y.β) at gg
  omega
 have cc:=cost _ _ _ _ _ _ hh hf ub ep lo (y.j_even i x)
 have l:=vnn i x r.l
 have bn:=vnn i x b.B
 clear * - tr cc l bn pay
 unfold y u at *
 omega

theorem four_zero {U:Finset K} (hU:U⊆b.W) (ready:∀z∈U,b.uARC z)
 (w:Fin 4→K) (hw:∀j,w j∈U):(b.mat w b.u).det=0:=by
 have ww:=fun j=>hU (hw j)
 rw[b.shear w ww]
 by_contra dn
 let roots:=fun j:Fin 4=>
  let y:=b.row _ (ww j)
  let T:=loc (Twin.ueZ y.D)
  ((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 let G:=Finset.univ.biUnion roots
 let gap:Fin 4→ℤ:=fun j=>((b.β (w j)).natDegree:ℤ)-∑x∈G,b.u5l x (w j)
 obtain ⟨idx,_,big⟩:=Finset.exists_max_image Finset.univ gap Finset.univ_nonempty
 let z:=w idx
 have hz:z∈b.W:=ww idx
 let y:=b.row z hz
 let T:=loc (Twin.ueZ y.D)
 have subset:((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪
     (T.map i).roots.toFinset⊆G:=by
  change roots idx⊆G
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨idx,Finset.mem_univ _,ha⟩
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.uC7U w ww idx dn x (ready _ (hw idx)))
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans (Finset.subset_union_left.trans subset))
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans (Finset.subset_union_left.trans subset))
 have tr:=vFull i T G (Finset.subset_union_right.trans subset)
 unfold T at tr
 rw[Twin.urk] at tr
 have vg:=vSum i (b.mat w b.A).det G
 have vb:=vSum i b.B G
 have vl:=vSum i r.l G
 have ve:=vSum i y.E G
 have vw:=vSum i (p.BB z) G
 have localbd:=b.uAGO hz
 let L:ℕ:=(b.κ+y.E.natDegree+3-r.l.natDegree)/4
 have bu:4*L+r.l.natDegree≤b.κ+y.E.natDegree+3:=by unfold L y;omega
 have sh76:1000*(b.κ:ℤ)+278*(r.l.natDegree:ℤ)≤318431000+1210*(b.row z hz).D.n3:=by
  have h:=(b.row z hz).w.cap.short
  rw[←(b.row z hz).lh] at h
  have st:=b.sameκ z hz
  omega
 have pay:=Cut60.uCMC (b.meas z hz) sh76 (b.uAm5 hz)
   (by omega) L (by unfold y at bu;omega)
 let a:Fin 4→ℕ:=fun j=>(b.β (w j)).natDegree
 let c:Fin 4→ℕ:=fun k=>if k.val<2 then L-(b.β z).natDegree else 0
 have dg:=uBkh (b.mat w b.u) a c (by
  intro j k
  have ub:(b.u (w j)).natDegree≤a j+(L-(b.β z).natDegree):=by
   have e:=b.flex69 hz (ww j)
   clear * - e
   unfold a L y;omega
  have e0:(C ((w j)^q)).natDegree=0:=natDegree_C _
  fin_cases k<;>simp[mat,c,-map_pow]
  ·exact ub
  ·exact natDegree_mul_le.trans (by rw[e0,zero_add];exact ub)
  ·exact le_rfl
  ·exact natDegree_mul_le.trans (by rw[e0,zero_add]))
 have cost:(∑k,c k)=2*(L-(b.β z).natDegree):=by rw[Fin.sum_univ_four];norm_num[c];omega
 rw[b.shear w ww,cost] at dg
 have gc:(∑j,gap j)≤4*gap idx:=by
  have tmp:=Finset.sum_le_sum (s:=Finset.univ) big
  simpa using tmp
 have net:(∑j,gap j)=(↑(∑j,a j):ℤ)-∑x∈G,∑j,b.u5l x (w j):=by
  unfold gap a
  rw[Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.univ) (t:=G)]
  push_cast
  rfl
 rw[net] at gc
 change _≤4*(((b.β z).natDegree:ℤ)-∑x∈G,b.u5l x z) at gc
 have le:(b.β z).natDegree≤L:=by unfold L y;omega
 unfold y z at *
 omega
theorem delta76 (nf:¬(f.restrict b.sub).Dependent) {z:K} (hz:z∈b.W):
 let y:=b.row z hz
 let δ:ℤ:=(b.κ:ℤ)-(f.b z).natDegree
 2*((g.t.natDegree:ℤ)+r.l.natDegree)+b.B.natDegree+2*δ≤4*b.κ ∧
 4*((b.β z).natDegree:ℤ)+r.l.natDegree+over47 y.σ≤b.κ+y.E.natDegree+δ ∧ 0≤δ:=by
 intro y δ
 obtain ⟨A,an,row⟩:=(f.restrict b.sub).uABw nf
 have full:∀i,∃w∈b.W,A i=f.row w:=by
  intro i;obtain ⟨w,h,e⟩:=row i;exact ⟨w,h,e⟩
 let W:Fin 4→ℕ:=fun j=>if j.val<2 then b.κ-r.l.natDegree else (f.b z).natDegree
 have bounds (i j:Fin 4):(A i j).natDegree≤W j:=by
  obtain ⟨w,hw,hw'⟩:=full i
  rw[hw']
  have aa:=(degABC (b.row w hw).D).1
  rw[←(b.row w hw).a] at aa
  have st:=b.sameκ w hw
  have ad:(f.a w).natDegree≤b.κ-r.l.natDegree:=by omega
  have bd:=(b.stable68 w hw z hz).1.le
  have aux (n:ℕ) {p:K[X]}:(C ((w)^q)^n*p).natDegree≤ p.natDegree:=by
   apply natDegree_mul_le.trans
   rw[←map_pow,natDegree_C,zero_add]
  fin_cases j
  ·exact ad
  ·exact (aux 4).trans ad
  ·exact bd
  ·exact (aux 2).trans bd
 have cap:=(natDegree_le_of_dvd (b.det60 A full) an).trans (det_degree A W bounds)
 rw[natDegree_mul (pow_ne_zero _ g.tn) b.bn,natDegree_pow,Fin.sum_univ_four] at cap
 norm_num[W] at cap
 have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have qb:=y.qbound b.k
 have deg:=congrArg natDegree y.mm
 rw[natDegree_pow,natDegree_mul (mul_ne_zero y.b_ne (AbRow.low (r:=r))) y.en,
    natDegree_mul y.b_ne (AbRow.low (r:=r))] at deg
 have mc:y.m.natDegree=y.c.n.natDegree:=by
  rw[AbRow.m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have nb:=congrArg natDegree y.b
 rw[natDegree_mul f.hn y.b_ne] at nb
 have hd:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn (AbRow.low (r:=r)),udu] at hd
 have bd:=(degABC y.D).2.1
 norm_num[wY] at bd
 rw[b.βe hz]
 unfold δ y at *
 omega
theorem six_zero (nf:¬(f.restrict b.sub).Dependent) (R:Six) (fit:b.su60 R false):R.det=0:=by
 by_contra dn
 choose w hw hr using (show ∀j,∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q)) from
  fun j=>fit j (.inr rfl))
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
 -- At a point away from T, every row contributes its own common
 -- order. Subtract that order from the row degree before maximizing.
 let u:F→Fin 6→ℤ:=fun x j=>if v4 i x b.T=0 then
    min (v4 i x (b.A (w j))) (v4 i x (b.β (w j))) else
    (v4 i x (b.row (w j) (hw j)).E-3*v4 i x (loc (Twin.ueZ (b.row (w j) (hw j)).D)))/4
 have paid (x:F) (nt:v4 i x b.T=0):(∑j,u x j)≤v4 i x L.det:=by
  have col:∀j k,At4 i x (L j k) ((if k.val<3 then (0:ℤ) else 0)+u x j):=by
   intro j k
   rw[hl]
   apply (pte x _ (a4 i x (b.A (w j))) (a4 i x (b.β (w j))) k).weaken
   simp only[u,nt,if_true,ite_self,zero_add]
   split<;>omega
  have h0:=pos6 L x 0 0 (u x) col d0
  simpa using h0
 let roots:Fin 6→Finset F:=fun j=>
  let y:=b.row (w j) (hw j)
  let T:=loc (Twin.ueZ y.D)
  ((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪ (T.map i).roots.toFinset
 let G:=Finset.univ.biUnion roots
 let gap:Fin 6→ℤ:=fun j=>((b.β (w j)).natDegree:ℤ)-∑x∈G,u x j
 obtain ⟨idx,_,big⟩:=Finset.exists_max_image Finset.univ gap Finset.univ_nonempty
 let z:=w idx
 have hz:z∈b.W:=hw idx
 let y:=b.row z hz
 let T:=loc (Twin.ueZ y.D)
 have subset:((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪
     (T.map i).roots.toFinset⊆G:=by
  change roots idx⊆G
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨idx,Finset.mem_univ _,ha⟩
 have inside (x:F) (ht:0<v4 i x b.T):
    (∀a,∃w,∃hw:w∈b.W,L a=pt (b.A w) (b.β w) (C (w^q)) ∧
     u x a=(v4 i x (b.row w hw).E-3*v4 i x (loc (Twin.ueZ y.D)))/4) ∧
    u x idx=(v4 i x y.E-3*v4 i x (loc (Twin.ueZ y.D)))/4:=by
  refine ⟨?_,if_neg (ne_of_gt ht)⟩
  intro a
  refine ⟨w a,hw a,hl a,?_⟩
  have same:Twin.ueZ (b.row (w a) (hw a)).D=Twin.ueZ y.D:=by
   unfold Twin.ueZ
   rw[show (b.row (w a) (hw a)).D.k=y.D.k from b.orders (w a) (hw a) z hz]
  unfold u
  rw[if_neg (ne_of_gt ht),same]
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.point6 hz ha idx (hl idx) d0 x (u x)
   (inside x)
   (fun nt=>⟨paid x nt,le_of_eq (if_pos nt).symm⟩))
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at fr
 have jj:=vFull i y.J G (Finset.subset_union_left.trans (Finset.subset_union_left.trans subset))
 have dd:=vFull i y.Δ G (Finset.subset_union_right.trans (Finset.subset_union_left.trans subset))
 have tr:=vFull i T G (Finset.subset_union_right.trans subset)
 unfold T at tr
 rw[Twin.urk] at tr
 have vg:=vSum i R.det G
 have vb:=vSum i b.B G
 have vl:=vSum i r.l G
 have ve:=vSum i y.E G
 have vw:=vSum i (p.BB z) G
 have localbd:=b.uAGO hz
 let U:ℕ:=(b.κ+y.E.natDegree+3-r.l.natDegree)/4
 have bu:4*U+r.l.natDegree≤b.κ+y.E.natDegree+3:=by
  unfold U y
  omega
 have up:4*U+2097163+8*y.D.n3≤8*b.κ:=by
  have joint:=(b.meas z hz).joint
  unfold y at *
  omega
 have offsum:=vSum i (loc (off y.σ)) G
 have offset:2*(y.Δ.natDegree:ℤ)+over47 y.σ+4*y.D.n3+5+2*(loc (off y.σ)).natDegree≤2*(b.κ:ℤ):=by
  have sy:=y.w.cap.syz
  rw[←y.dd2,natDegree_pow,←y.lh] at sy
  have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  clear * - sy st
  omega
 obtain ⟨g1,g2,g3⟩:=b.delta76 nf hz
 have pay:=(b.meas z hz).six60 (b.u6S hz).1 (by positivity) (b.u6S hz).2 offset (b.uAm5 hz) (b.uty _ hz) (b.uBcp hz).2 (by omega) _ g1 g2 g3 U (by unfold y at bu;omega) (by unfold y at up;omega)
 let a:Fin 6→ℕ:=fun j=>(b.β (w j)).natDegree
 let c:Fin 6→ℕ:=fun k=>if k.val<3 then U-(b.β z).natDegree else 0
 have dg:=det_deg R a c (by
  intro j k
  rw[hr j]
  have ub:(b.u (w j)).natDegree≤a j+(U-(b.β z).natDegree):=by
   have e:=b.flex69 hz (hw j)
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
 have gc:(∑j,gap j)≤6*gap idx:=by
  have tmp:=Finset.sum_le_sum (s:=Finset.univ) big
  simpa using tmp
 have net:(∑j,gap j)=(↑(∑j,a j):ℤ)-∑x∈G,∑j,u x j:=by
  unfold gap a
  rw[Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.univ) (t:=G)]
  push_cast
  rfl
 rw[net] at gc
 change _≤6*(((b.β z).natDegree:ℤ)-∑x∈G,u x idx) at gc
 have le:(b.β z).natDegree≤U:=by unfold U y;omega
 unfold y at *
 omega
end
end Batch
end
namespace Batch
variable (b:Batch g p i) {z:K}
theorem pick60 (hq:q=1∨q=2) (H:K[X]) (hn:H≠0) (hd:H.natDegree≤5000000):
 ∃U⊆b.W,2600000000≤U.card∧∀z∈U,∀x:F,v4 i x b.T=0→0<v4 i x (p.FF z)→(H.map i).eval x≠0:=by
 have ff:ueG S 2 p.FF:=by
  apply ((ueG.const (S:=S) (p.A 0)).add ((ueG.scalar q).mul (ueG.const (p.A 1)))).mono
  omega
 have ne:b.W.Nonempty:=Finset.card_pos.mp (by have:=b.card;omega)
 obtain ⟨U,sub,sz,same⟩:=ueG.uABx i ff b.sub ne (fun z hz=>p.fn g z (b.sub hz)) H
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
  exact p.uADs g b.B b.κ b.bn b.vd j w
 have d0:=bd 0
 have d1:=bd 1
 have h:=b.cap
 have c:=(b.row z hz).acaps
 have q:=b.sameκ z hz
 unfold W;omega
theorem mdeg60 (k:Root4):k.m.natDegree=524288:=by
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
theorem out (a u e n c:ℤ) (au:4*u≤a+e) (cn:a≤c+1) (ev:c%2=0) (a0:0≤a)
 (nn:0≤n) (ne:e≤2*n) (e0:0≤e) (cu:0≤u) (lo:a+n≤e+1):32*(2*u-n)≤16*u+8*c:=by
 by_cases t:4≤n
 ·by_cases g:4≤a <;> omega
 interval_cases n<;>interval_cases e<;>omega
theorem ins (a b l y u e d r h:ℤ) (an:0≤a) (bn:0≤b) (ln:0≤l) (nn:0≤u)
 (hi:2*y+b+l≤a) (ee:(b+l+e)%2=0) (ue:4*u≤a+e) (de:d≤e) (dn:0≤d)
 (de0:(b+l+d)%2=0) (hn:0≤h) (hu:h≤1) (lh:l≤h) (rh:r≤h) (lr:0<r→l=0)
 (ter:r=0∨(r=1∧2≤b∧3≤d∧(d=3→3≤b))):
  16*y+16*(2*u-(e+h)/2)+48*r+8*l≤8*b+16*u+24*(2*(a/2)):=by
 rcases ter with s|⟨_,_,_,z⟩
 ·by_cases k:4≤a
  ·lia
  have ha:a=0∨a=1∨a=2∨a=3:=by lia
  rcases ha with rfl|rfl|rfl|rfl<;>by_cases m:b+l=0<;>by_cases p:l=0<;>lia
 have le:=lr (by omega)
 by_cases k:d=3
 ·have:=z k;lia
 by_cases p:b=2<;>lia
end uAoD
section
open uzy
namespace Batch
variable (b:Batch g p i)
theorem uBUy (hq:q=1∨q=2) (w:Fin 4→K) (hw:∀j,w j∈b.W) (nw:(b.mat w b.u).det≠0):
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
 apply uzy.rank R (by rfl) _ (fun j=>C ((a j)^q))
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
theorem fill60 (nf:¬(f.restrict b.sub).Dependent) (R:Six) (good:b.su60 R true) (z:K) (hz:z∈b.W):
 (R.updateRow 5 (pt (b.u z) (b.β z) (C (z^q)))).det=0:=by
 apply b.six_zero nf
 intro j _
 by_cases n:j=5
 ·subst j;exact ⟨z,hz,Matrix.updateRow_self ..⟩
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
end uzy
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbRel60

section UnitAbPencil60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 585000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace Square
open ucb
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
open uzy
namespace Batch
variable (b:Batch g p i)
theorem uBFI (a d:K[X]) (j:Fin 6):
 (pv a d j).natDegree≤2*max a.natDegree d.natDegree∧
 (qv a d j).natDegree≤2*max a.natDegree d.natDegree:=by
 have a0:(a*d).natDegree≤a.natDegree+d.natDegree:=natDegree_mul_le
 fin_cases j<;>simp[pv,qv,natDegree_pow]<;>omega
theorem uBOA (R:Six) (good:b.su60 R true):
 let L:=cof R
 let P0:=P L (p.B 0) (p.B 1)
 let Q0:=Q L (p.B 0) (p.B 1)
 let H:=Q0+b.k.m*P0
 H.natDegree≤5000000∧(H=0→P0=0∧Q0=0):=by
 intro L P0 Q0 H
 classical
 let T:=b.W.filter fun z=>∃j:Fin 6,j≠5∧R j=pt (b.u z) (b.β z) (C (z^q))
 have tn:T.Nonempty:=by
  obtain ⟨w,hw,ew⟩:=good 0 (.inl (by decide))
  exact ⟨w,Finset.mem_filter.mpr ⟨hw,0,by decide,ew⟩⟩
 obtain ⟨z,hzT,β⟩:=Finset.exists_max_image T (fun z=>(b.β z).natDegree) tn
 obtain ⟨hz,idx,hi,hr⟩:=Finset.mem_filter.mp hzT
 have mx (v:Col) (w:K) (hw:w∈b.W)
   (e:∃j:Fin 6,j≠5∧(R.updateRow 5 v) j=pt (b.u w) (b.β w) (C (w^q))):
   (b.β w).natDegree≤(b.β z).natDegree:=by
  obtain ⟨j,hj,ej⟩:=e
  rw[Matrix.updateRow_ne hj] at ej
  exact β w (Finset.mem_filter.mpr ⟨hw,j,hj,ej⟩)
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 obtain ⟨wd,wu⟩:=b.W60 hz
 have da:=b.bound5 _ (b.js60 R good (pv (p.B 0) (p.B 1))) hz (mx _) W
   (fun k=>by rw[Matrix.updateRow_self];exact (uBFI (p.B 0) (p.B 1) k).1)
 have db:=b.bound5 _ (b.js60 R good (qv (p.B 0) (p.B 1))) hz (mx _) W
   (fun k=>by rw[Matrix.updateRow_self];exact (uBFI (p.B 0) (p.B 1) k).2)
 rw[peq] at da;rw[qeq] at db
 change P0.natDegree≤_ at da
 change Q0.natDegree≤_ at db
 change W≤_ at wd
 have kd:=mdeg60 b.k
 constructor
 ·have βd:=b.βdg hz
  have ud:b.ucap72 hz≤131918:=min_le_left _ _
  apply (natDegree_add_le Q0 (b.k.m*P0)).trans
  have ma:(b.k.m*P0).natDegree≤b.k.m.natDegree+P0.natDegree:=natDegree_mul_le
  omega
 intro v
 have eq:Q0=b.k.m*P0:=CharTwo.add_eq_zero.mp v
 by_cases az:P0=0
 ·simp[eq,az]
 have kn:b.k.m≠0:=by intro e;rw[e,natDegree_zero] at kd;omega
 have nz:(R.updateRow 5 (pv (p.B 0) (p.B 1))).det≠0:=by rw[peq];exact az
 have h:=b.five_deg _ (b.js60 R good (pv (p.B 0) (p.B 1))) nz hz idx (by rw[Matrix.updateRow_ne hi];exact hr) (W:=W) wu
 rw[peq] at h
 change _<524288+P0.natDegree at h
 rw[eq,natDegree_mul kn az,kd] at db
 omega
theorem any60 (nf:¬(f.restrict b.sub).Dependent) (R:Six) (good:b.su60 R true) (w:Fin 4→K) (hw:∀j,w j∈b.W) (nw:(b.mat w b.u).det≠0)
 (n:p.B 1≠0) {v:Col} (nz:(R.updateRow 5 v).det≠0):
 Q (cof R) (p.B 0) (p.B 1)+b.k.m*uzy.P (cof R) (p.B 0) (p.B 1)≠0:=by
 intro e
 obtain ⟨a,c⟩:=(b.uBOA R good).2 e
 have d:=div_zero (cof R) (p.B 0) (p.B 1) n a c (inj4 (b.mat w b.u) nw (divB (cof R) (p.B 0) (p.B 1)) (by
  funext j
  have h:=b.fill60 nf R good (w j) (hw j)
  rw[update,eq_pt] at h
  exact div_pt (cof R) (p.B 0) (p.B 1) (b.u (w j)) (b.β (w j)) (C ((w j)^q)) (b.row _ (hw j)).bb h a c))
 apply nz;rw[update,d,zero_dotProduct]
end Batch
end Square
end udK
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
namespace Square
open ucb
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
open uzy
namespace Batch
variable (b:Batch g p i)
section
theorem root60 {z:K} (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0) (ff:0<v4 i x (p.FF z)):
 ((p.BB z).map i).eval x=0:=(vroot i x (b.row z hz).bb).mp
  (lt_of_lt_of_le ff (b.u7I hz x ht).2.2.2)
theorem vals60 {z:K} (hz:z∈b.W) (L:Col)
 (eq:b.u z*P L (C (z^q)) 1=b.β z*Q L (C (z^q)) 1)
 (ok:∀x:F,v4 i x b.T=0→0<v4 i x (p.FF z)→
   ((Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1)).map i).eval x≠0):
 b.uARC z:=by
 intro x ht ff
 let φ:K[X]→+*F:=(evalRingHom x).comp (mapRingHom i)
 let t:=C (z^q)
 let D:=Q L t 1+b.k.m*P L t 1
 have b0:φ (p.B 0+t*p.B 1)=0:=b.root60 hz x ht ff
 rw[map_add,map_mul,CharTwo.add_eq_zero] at b0
 have e:φ (Q L (p.B 0) (p.B 1)+b.k.m*P L (p.B 0) (p.B 1))=φ (p.B 1)^2*φ D:=by
  simp only[D,Q,uzy.P,map_add,map_mul,map_pow,map_one,b0]
  ring
 have u:φ D≠0:=by
  intro h;apply ok x ht ff
  exact e.trans (by rw[h,mul_zero])
 have dn:D≠0:=by intro h;rw[h,map_zero] at u;contradiction
 have uv:=vunit i x (p:=D) u
 have dv:b.A z∣b.β z*D:=by
  refine ⟨P L t 1,?_⟩
  rw[b.au hz,add_mul,show b.u z*P L t 1=b.β z*Q L t 1 from eq]
  unfold D;ring
 have h:=vdvd i x (mul_ne_zero (b.βn hz) dn) dv
 rw[vmul i x (b.βn hz) dn,uv,add_zero] at h
 exact h
end
section
theorem uBdc (nf:¬(f.restrict b.sub).Dependent) (hq:q=1∨q=2):
 ∃U⊆b.W,2600000000≤U.card∧∀w:Fin 4→K,(∀j,w j∈U)→(b.mat w b.u).det=0:=by
 by_cases aa:∀w:Fin 4→K,(∀j,w j∈b.W)→(b.mat w b.u).det=0
 ·exact ⟨_,Finset.Subset.refl _,by have:=b.card;omega,aa⟩
 push Not at aa
 obtain ⟨w,hw,nw⟩:=aa
 suffices ∃U⊆b.W,2600000000≤U.card∧∀z∈U,b.uARC z by
  obtain ⟨U,sub,card,red⟩:=this
  exact ⟨U,sub,card,b.four_zero sub red⟩
 by_cases n:p.B 1=0
 ·have hd:=(b.W60 (hw 0)).1
  have e (z:K):p.BB z=p.B 0:=by simp[Parts.BB,part,n]
  have hn:=(b.row _ (hw 0)).bb
  rw[e] at hn
  obtain ⟨U,sub,sz,a⟩:=b.pick60 hq _ hn (by omega)
  refine ⟨U,sub,sz,fun z hz x ht ff=>?_⟩
  have h:=b.root60 (sub hz) x ht ff
  rw[e] at h;exact (a z hz x ht ff h).elim
 obtain ⟨R,su,v,dv⟩:=b.uBUy hq w hw nw
 have hn:=b.any60 nf R su w hw nw n dv
 obtain ⟨U,sub,sz,a⟩:=b.pick60 hq _ hn (b.uBOA R su).1
 refine ⟨U,sub,sz,fun z hz=>b.vals60 (sub hz) (cof R) ?_ (a z hz)⟩
 have t:=b.fill60 nf R su z (sub hz)
 rw[update,eq_pt] at t
 exact t
theorem pencil (nf:¬(f.restrict b.sub).Dependent) (hq:q=1∨q=2):Nonempty (Pen b):=by
 have gd (z:K) (hz:z∈b.W) (e:K[X]) (da:e∣b.u z) (db:e∣b.β z):e.natDegree≤62224:=by
  rw[b.ue hz] at da
  rw[b.βe hz] at db
  exact ((b.row z hz).ldiv _ _ da db).1
 obtain ⟨U,su,card,d0⟩:=b.uBdc nf hq
 obtain ⟨V,sub,sz,a,d,c,e,L,eq,k,md⟩:=uCXj hq card b.u b.β (fun _ h=>b.βn (su h))
  (fun _ h=>b.udg (su h)) (fun _ h=>b.βdg (su h)) (fun z h=>gd z (su h)) d0
 -- Keep the order of the affine factor fixed at every domain node.
 let R:K→K[X]:=fun z=>(a+b.k.m*c)+C (z^q)*(d+b.k.m*e)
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
   (Finset.card_pos.mp (by omega)) rn Ndom
 rw[udu] at pc
 have bigP:2585000000≤P.card:=by rcases hq with h|h<;>rw[h] at pc<;>norm_num at pc<;>omega
 let M:=fun j=>(L j).natDegree
 obtain ⟨t,_,big⟩:∃t∈Finset.range 62225,40099<(P.filter fun j=>M j=t).card:=by
  by_contra! h
  have g:=Finset.sum_le_sum h
  rw[←Finset.card_eq_sum_card_fiberwise (s:=P) (t:=Finset.range 62225) (f:=M)
    (fun {j} hj=>Finset.mem_range.mpr (by have:=(eq j (ps hj)).1;unfold M;omega)),
    Finset.sum_const,Finset.card_range,smul_eq_mul] at g
  omega
 let H:=P.filter fun j=>M j=t
 have hp:H⊆P:=Finset.filter_subset ..
 have hs:=hp.trans ps
 refine ⟨⟨H,hs.trans (sub.trans su),big,hq,a+b.k.m*c,d+b.k.m*e,c,e,L,fun z hz=>(eq z (hs hz)).1,
  fun z hz=>md z (hs hz),
  fun z hz w hw=>(Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm,?_,
  fun z hz=>(eq z (hs hz)).2.2,?_,?_⟩⟩
 ·exact fun z hz=>fact z (hs hz)
 ·rcases k with ⟨kd,ke⟩|ne
  ·left;simp[kd,ke]
  ·right
   intro h;apply ne
   linear_combination h-b.k.m*c*e*CharTwo.two_eq_zero (R:=K[X])
 ·intro z hz w hw x pos
  have xm:x∈(Ndom.map i).roots.toFinset:=Multiset.mem_toFinset.mpr
    ((mem_roots (mapN i ndomN)).mpr ((vroot i x ndomN).mp pos))
  exact congrArg (fun n:ℕ=>(n:ℤ)) (pe z (hp hz) w (hp hw) x xm)
end
end Batch
end Square
end udK
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbPencil60
