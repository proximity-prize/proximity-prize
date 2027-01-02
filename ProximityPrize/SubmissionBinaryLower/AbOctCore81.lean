import ProximityPrize.SubmissionBinaryLower.AbRank60
set_option Elab.async false
set_option linter.all false
section UnitAbRel60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}{s:f.TD}
namespace adR
open ucb
variable {r:f.abH}{F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}
namespace Measure
variable {t B j d o β m w k l v c z:ℤ}(h:Measure t B j d o β m w k l v)
 (hc:c+z<=k-l)(hn:0<=c)
 (unpaid:1000000*(k-l)+1189100*l-1098466*v-78933*z<295279000000)
include h hc hn unpaid
theorem oct781{f:ℤ}(offset:2*d+o+4*v+5+2*f<=2*k)(tr:4*v<=B)(wr:1000*k+275*l<=319678000+1200*v)(mu:1000000*(k-l)+1175133*l-1103560*v-85519*z<292512000000)
 (bd:4*β+l<=k+m)
 (δ:ℤ)(g1:2*t+B+2*δ<=4*k)(g2:4*β+l+o<=k+m+δ)(g3:0<=δ)
 (U:ℤ)(bu:4*U+l<=k+m+3)(MS:4*U+2097163+8*v<=8*k) (W:ℤ)(wu:4*W+2097156+B<=2*t+4*k) :
  64*U+48*β+48*W+24*B+44*l+48*w+8*f+4*m<16*j+24*d+160*v+16*524288:=by
 obtain⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
theorem oct881{f:ℤ}(offset:2*d+o+4*v+5+2*f<=2*k)(tr:4*v<=B)(wr:1000*k+275*l<=319678000+1200*v)(mu:1000000*(k-l)+1175133*l-1103560*v-85519*z<292512000000)
 (bd:4*β+l<=k+m)
 (δ:ℤ)(g1:2*t+B+2*δ<=4*k)(g2:4*β+l+o<=k+m+δ)(g3:0<=δ)
 (U:ℤ)(bu:4*U+l<=k+m+3)(MS:4*U+2097163+8*v<=8*k) :
  64*U+64*β+32*B+64*l+64*w+16*f<24*j+32*d+160*v:=by
 obtain⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
theorem ceC(mu75:1000000*(k-l)+1127000*l-1068800*v-95867*z<289366000000)(tr:4*v<=B){U:ℤ}(pu:4*U+l<=k+m+3)(tt:t<=686392){W:ℤ}(wu:4*W+2097156+B<=2*t+4*k) :
  4*(3*U+2*β+2*W)+6*B+4*l+8*w+2*m+2*c<2*j+4*d+38*v+2097152:=by
 obtain⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end Measure
namespace a9J
structure Info (j d B l e yy:ℤ):Prop where
 nn:0<=d/\0<=B/\0<=l/\0<=yy
 high:3*yy<=e
 bonus:0<yy->yy=1/\4<=B/\(e%2=1->5<=B+l)
 even:j%2=0
 odd:e%2=1->1<=B+l
variable {j d B l e yy D:ℤ}(h:Info j d B l e yy)
include h
set_option maxHeartbeats 4200000 in
theorem low781(small:j<=1+e)(edge3:0<yy->e=3->j=4->d<=0)(no5:0<yy->e≠5)(zl:0<yy->l=0)
 (n u t:ℤ)(an:yy<=n)(nd:2*d+9*yy<=4*n+B)
 (as0:n<=u)(ae:2*d+6*yy+l+e<=4*u+B)
 (bt:yy<=t)(bt0:e+yy-1<=4*t)
 (off:ℤ)(on:0<=off)(a1I:e=1->l=0->B<=2->j=2->1<=off)
 (lI:(yy=0/\(e%4=2\/e%4=3))\/(yy=1/\(e%4=1\/e%4=2))->3*n+4*(yy+1)-1+(e-3*yy)/4<=D)
 (OZ:3*n+4*yy+min (u-n) (t-yy)<=D):
 16*j+24*d+160*yy<=16*D+24*B+44*l+96*((e-3*yy)/4)+4*e+8*off:=by
 obtain⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hY:0<yy
 ·obtain⟨y1,_,bo⟩:=p hY
  have:=no5 hY
  have hl0:=zl hY
  have edge30:=edge3 hY
  by_cases h1:e%4=1
  ·have:=lI (.inr ⟨y1,.inl h1⟩);have:=bo (by omega);lia
  by_cases h2:e%4=2
  ·have:=lI (.inr ⟨y1,.inr h2⟩);lia
  by_cases h3:e%4=3
  ·have:=bo (by omega);by_cases h:e=3<;>by_cases h2:j=4<;>lia
  lia
 by_cases s:e=1
 ·have m:=hx1 (by omega)
  by_cases a:l=0
  ·by_cases b:B<=2
   ·by_cases f:j=2
    ·have:=a1I s a b f;lia
    lia
   lia
  lia
 by_cases h2:e%4=2
 ·have:=lI (.inl ⟨by lia,.inl h2⟩);lia
 by_cases h3:e%4=3
 ·have:=lI (.inl ⟨by lia,.inr h3⟩);have:=hx1 (by omega);lia
 by_cases he:e%2=1
 ·have:=hx1 he;lia
 lia
theorem high781(EV:1+e<j\/0<yy/\e=3/\j=4/\0<d)(no5:0<yy->e≠5)(zl:0<yy->l=0)
 (w:ℤ)(hw:0<=w)(a2o:2*w+7*yy+(e+2)/4-yy<=D)
 (lI:(yy=0/\(e%4=2\/e%4=3))\/(yy=1/\e%4=2)->2*w+7*yy+(e+2)/4-yy+6<=D)
 (able:4*d+2*j+(if w=0 then 2 else 3)*yy<=4*w+B+3*l+2*e):
 16*j+24*d+160*yy<=16*D+24*B+44*l+96*((e-3*yy)/4)+4*e:=by
 obtain⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hY:0<yy
 ·obtain⟨y1,_,bo⟩:=p hY
  have:=no5 hY
  have:=zl hY
  by_cases h2:e%4=2
  ·have:=lI (.inr ⟨y1,h2⟩);split_ifs at able<;>lia
  by_cases he:e%2=1
  ·have:=bo he;by_cases e3:e=3<;>split_ifs at able<;>lia
  by_cases hB:B<=4<;>split_ifs at able<;>lia
 by_cases h2:e%4=2
 ·have:=lI (.inl ⟨by lia,.inl h2⟩);split_ifs at able<;>lia
 by_cases h3:e%4=3
 ·have:=lI (.inl ⟨by lia,.inr h3⟩);have:=hx1 (by omega);split_ifs at able<;>lia
 by_cases he:e%2=1
 ·have:=hx1 he;split_ifs at able<;>lia
 split_ifs at able<;>lia
theorem low881(small:j<=1+e)(edge3:0<yy->e=3->j=4->d<=0)(no5:0<yy->e≠5)(zl:0<yy->l=0)
 (n u t:ℤ)(an:yy<=n)(nd:2*d+9*yy<=4*n+B)
 (as0:n<=u)(ae:2*d+6*yy+l+e<=4*u+B)
 (bt:yy<=t)(bt0:e+yy-1<=4*t)
 (off:ℤ)(on:0<=off)(a1I:e=1->l=0->B<=2->j=2->1<=off)
 (lI:(yy=0/\(e%4=2\/e%4=3))\/(yy=1/\(e%4=1\/e%4=2))->4*n+4*(yy+1)+(e-3*yy)/4<=D)
 (OZ:4*n+4*yy+min (u-n) (t-yy)<=D):
 24*j+32*d+160*yy<=16*D+32*B+64*l+112*((e-3*yy)/4)+16*off:=by
 obtain⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hY:0<yy
 ·obtain⟨y1,_,bo⟩:=p hY
  have:=no5 hY
  have hl0:=zl hY
  have edge30:=edge3 hY
  by_cases h1:e%4=1
  ·have:=lI (.inr ⟨y1,.inl h1⟩);have:=bo (by omega);lia
  by_cases h2:e%4=2
  ·have:=lI (.inr ⟨y1,.inr h2⟩);lia
  by_cases h3:e%4=3
  ·have:=bo (by omega);by_cases h:e=3<;>by_cases h2:j=4<;>lia
  lia
 by_cases s:e=1
 ·have m:=hx1 (by omega)
  by_cases a:l=0
  ·by_cases b:B<=2
   ·by_cases f:j=2
    ·have:=a1I s a b f;lia
    lia
   lia
  lia
 by_cases h2:e%4=2
 ·have:=lI (.inl ⟨by lia,.inl h2⟩);lia
 by_cases h3:e%4=3
 ·have:=lI (.inl ⟨by lia,.inr h3⟩);have:=hx1 (by omega);lia
 by_cases he:e%2=1
 ·have:=hx1 he;lia
 lia
theorem high881(EV:1+e<j\/0<yy/\e=3/\j=4/\0<d)(no5:0<yy->e≠5)(zl:0<yy->l=0)
 (w:ℤ)(hw:0<=w)(a2o:3*w+8*yy+(e+2)/4-yy<=D)
 (lI:(yy=0/\(e%4=2\/e%4=3))\/(yy=1/\e%4=2)->3*w+8*yy+(e+2)/4-yy+7<=D)
 (able:4*d+2*j+(if w=0 then 2 else 3)*yy<=4*w+B+3*l+2*e):
 24*j+32*d+160*yy<=16*D+32*B+64*l+112*((e-3*yy)/4):=by
 obtain⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hY:0<yy
 ·obtain⟨y1,_,bo⟩:=p hY
  have:=no5 hY
  have:=zl hY
  by_cases h2:e%4=2
  ·have:=lI (.inr ⟨y1,h2⟩);split_ifs at able<;>lia
  by_cases he:e%2=1
  ·have:=bo he;by_cases e3:e=3<;>split_ifs at able<;>lia
  by_cases hB:B<=4<;>split_ifs at able<;>lia
 by_cases h2:e%4=2
 ·have:=lI (.inl ⟨by lia,.inl h2⟩);split_ifs at able<;>lia
 by_cases h3:e%4=3
 ·have:=lI (.inl ⟨by lia,.inr h3⟩);have:=hx1 (by omega);split_ifs at able<;>lia
 by_cases he:e%2=1
 ·have:=hx1 he;split_ifs at able<;>lia
 split_ifs at able<;>lia
theorem six(low:j<=1+e->6*d+27*yy<=4*D+3*B)
 (hi:1+e<j->4*d+2*j+11*yy<=2*D+B+3*l+2*e) :
  8*j+12*d+76*yy<=8*D+12*B+12*l+8*e:=by
 obtain⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hx:j<=1+e
 ·have a:=low hx
  by_cases hY:0<yy
  ·obtain⟨_,_,bo⟩:=p hY
   by_cases he:e%2=1
   ·have:=bo he;omega
   omega
  by_cases he:e%2=1
  ·have odd:=hx1 he
   by_cases hb:B=1
   ·have:6*d<=4*D+2:=by omega
    omega
   omega
  omega
 have:=hi (by omega)
 by_cases hY:0<yy
 ·obtain⟨_,_,_⟩:=p hY;omega
 omega
theorem four(zl:0<yy->l=0)(low:j<=1+e->4*d+26*yy<=4*D+2*B)
 (hi:1+e<j->4*d+2*j+19*yy<=4*D+B+3*l+2*e):
  2*j+4*d+38*yy<=4*D+6*B+4*l+2*e:=by
 obtain⟨⟨_,_,_,_⟩,_,p,_,hx1⟩:=h
 by_cases hx:j<=1+e
 ·have:=low hx
  by_cases hY:0<yy
  ·have:=zl hY;obtain⟨_,_,bo⟩:=p hY
   by_cases he:e%2=1
   ·have:=bo he;omega
   omega
  by_cases he:e%2=1
  ·have:=hx1 he;omega
  omega
 have:=hi (by omega)
 by_cases hY:0<yy
 ·have:=zl hY;obtain⟨_,_,bo⟩:=p hY
  by_cases he:e=3
  ·have:=bo (by omega);omega
  omega
 omega
end a9J
namespace a9J
theorem i8w{j d B l e y b Q A D N:ℤ}(h:Info j d B l e y)
 (node:N<=1)(bb:0<=b)(bp:b+2*y<=B)(par:(b+l+e)%2=0)
 (dq:d+y<=Q)(ae:4*A+b=2*Q+l+e)
 (n:ℤ)(hn:n=(e-3*y)/4)
 (lo:2*(A-n)+2*((e-4*n+2)/4)+n<=D)
 (a1I:0<N->y=0->e%4=1->j=e+1->l=0->d+1<=Q\/2*(A-n)+2*((e-4*n+2)/4)+n+1<=D)
 (hi:N+e<j->∃w:ℤ,0<=w/\2*j+4*d<=4*w+b+3*l+2*e/\w+(e+2)/4+3*((e-4*n+2)/4)<=D):
 8*j+16*d+68*y<=16*D+8*B+20*l+4*e:=by
 have copy:=h
 obtain⟨⟨_,_,_,_⟩,_,pos,even,odd⟩:=h
 have yy:y<=1:=by by_cases hy:0<y;exact(pos hy).1.le;omega
 have eq:(e+2)/4=(e-4*n+2)/4+n:=by omega
 have r:3*y<=e-4*n/\e-4*n<=3*y+3:=by omega
 have nn:0<=n:=by omega
 have hn':3*y<=e-4*n:=r.1
 have mh:0<=(e-4*n+2)/4:=by omega
 by_cases bn:N+e<j
 ·obtain⟨w,_,a,q⟩:=hi bn
  have bb':12*y<=4*B-2*b:=by
   by_cases u:0<y
   ·have:=pos u;omega
   omega
  have cap:68*y+4*e<=16*((e+2)/4)+48*((e-4*n+2)/4)+8*B-4*b+8*l:=by
   by_cases ht:0<y
   ·have bo:=(pos ht).2.2
    by_cases ho:e%2=1
    ·have:=bo ho;omega
    omega
   by_cases h1:e-4*n=1
   ·have:=odd (by omega)
    omega
   omega
  linarith only[cap,a,q]
 have save:8*j+36*y<=28*l+12*e-16*n+32*((e-4*n+2)/4)\/(y=0/\e%4=1/\j=e+1/\l=0):=by
  clear*-bn r nn yy even copy node
  have yl:=copy.nn.2.2
  by_cases a:y=1
  ·by_cases q:e-4*n=3<;>omega
  by_cases a:e-4*n=1<;>omega
 rcases save with s | ⟨u,v,z,t⟩
 ·linarith only[s,lo,ae,dq,bp,copy.nn.2.2.2]
 rcases a1I (by omega) u v z t with ex|ex<;>omega
def bnu(e y:ℤ):ℤ:=
 if y=0/\e%4=1 then max 0 ((e-3*y)/4-1) else (e-3*y)/4
theorem iF5{j d B l e y b Q A D N:ℤ}(h:Info j d B l e y)
 (no5:0<y->e≠5)(node:N<=1)(bb:0<=b)(bp:b+2*y<=B)(par:(b+l+e)%2=0)
 (dq:d+y<=Q)(ae:4*A+b=2*Q+l+e)
 (n:ℤ)(hn:n=(e-3*y)/4)
 (lo:2*(A-n)+2*((e-4*n+2)/4)+n<=D)
 (a1I:0<N->y=0->e%4=1->j=e+1->l=0->d+1<=Q\/2*(A-n)+2*((e-4*n+2)/4)+n+1<=D)
 (hi:N+e<j->∃w:ℤ,0<=w/\2*j+4*d<=4*w+b+3*l+2*e/\w+(e+2)/4+3*((e-4*n+2)/4)<=D):
 32*j+64*d+248*y<=64*D+32*B+120*l+8*e+192*bnu e y:=by
 have p:=i8w h node bb bp par dq ae n hn lo a1I hi
 have ylo:=h.nn.2.2.2
 have yhi:y<=1:=by by_cases a:0<y;exact(h.bonus a).1.le;omega
 have l0:=h.nn.2.2.1
 have e0:=h.high
 by_cases sp:y=0/\e=2/\l=0
 ·have free:0<=bnu e y:=by unfold bnu;split<;>omega
  by_cases q:N+e<j
  ·obtain⟨w,_,a,r⟩:=hi q
   omega
  omega
 have slack:8*e<=24*y+40*l+192*bnu e y\/(l=0/\((y=0/\(e=1\/e=3\/e=5))\/(y=1/\(e=4\/e=5\/e=6)))):=by
  clear*-ylo yhi l0 e0 sp
  have z:0<=(e-3*y)/4:=by omega
  unfold bnu;split<;>omega
 rcases slack with g|⟨l0',g⟩
 ·linarith only[p,g]
 have free:0<=bnu e y:=by unfold bnu;split<;>omega
 have ev:=h.even
 rcases g with ⟨r,s|s|s⟩|⟨r,s|s|s⟩
 ·omega
 ·omega
 ·have bp0:=h.odd (by omega)
  by_cases high:N+e<j
  ·obtain⟨w,_,a,r'⟩:=hi high
   omega
  by_cases high:j=6
  ·rcases a1I (by omega) r (by omega) (by omega) l0' with hq|hq<;>omega
  omega
 ·clear*-p r s ev l0' free;omega
 ·exact(no5 (by omega) s).elim
 ·by_cases hv:N+e<j
  ·obtain⟨w,_,ac,rh⟩:=hi hv;omega
  omega
theorem lVT{t B j d o β m w k l v:ℤ}
 (h:Measure t B j d o β m w k l v)
 (wr:1000*k+278*l<=319555000+1210*v)
 (tr:4*v<=B)
 (bd:4*β+l<=k+m)
 (U:ℤ)(bu:4*U+l<=k+m+3):
 128*U+128*β+32*B+120*l+8*m+64*w<32*j+64*d+248*v:=by
 obtain⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end a9J
namespace Measure
theorem bQq{t B j d o β m w k l v c z:ℤ}(h:Measure t B j d o β m w k l v)
 (hc:c+z<=k-l)(hn:0<=c)
 (unpaid:1000000*(k-l)+1189100*l-1098466*v-78933*z<295279000000)
 (mu74:1000000*(k-l)+1155158*l-1107443*v-95867*z<288991000000)
 (mu75:1000000*(k-l)+1127000*l-1068800*v-95867*z<289366000000)
 (ev75:k-l-z+2097166+11*v<=7*k+l)
 (wr:1000*k+275*l<=319678000+1200*v)(bd:4*β+l<=k+m)(bound:4*v+2*t+2097156+B<=10*k+4*l):
 192*k+96*β+72*B+120*l+36*m+38*c+96*w+4800<48*j+48*d+604*v+50331912:=by
 obtain⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,⟨_,_⟩|_,⟨_,_,_,_⟩,_,_,_⟩:=h<;>linarith
end Measure
namespace ah5
variable {z:K}
theorem uwi(y:ah5 g p z)(i:K→+*F)(x:F):
 let k:=(v4 i x y.E+2)/4
 GF i x y.A k/\GF i x y.β k:=by
 intro k
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
 have vb0:=((PY i x (f.a z)).mul (a4 i x y.E)).deriv
 rw[<-bp] at vb0
 have vb:=vb0 (pow_ne_zero _ y.bn)
 rw[Qg i x y.bn] at vb
 have u:y.A^4=jF.derivative*f.a z*y.E+jF*y.β^4:=by
  rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have va0:GF i x (y.A^4) (v4 i x y.E-1):=by
  rw[u]
  exact GF.add (((PY i x (jF.derivative*f.a z)).mul (a4 i x y.E)).weaken (by omega))
   (((PY i x jF).mul vb0).weaken (by omega))
 have va:=va0 (pow_ne_zero _ y.an)
 rw[Qg i x y.an] at va
 constructor<;>intro _<;>unfold k<;>omega
theorem fu3(y:ah5 g p z)(i:K→+*F)(x:F):
 GF i x (y.A*p.dd g z+y.β*p.FF z) (v4 i x g.t+(v4 i x y.E+2)/4):=by
 let L:=y.A*p.dd g z+y.β*p.FF z
 let γ:=C y.w.γ
 have ae:γ^2*f.a z*y.E=y.A^4+jF*y.β^4:=by
  unfold γ
  rw[<-map_pow,y.w.mg,<-y.w.md,y.aeq]
 have row:=s.aXf z y.hz
 rw[g.dn,g.boy] at row
 obtain⟨P,ep⟩:=row
 let M:=y.A^2*p.FF z^2+jF*y.β^2*(p.dd g z)^2+γ*y.c.n*g.hz z*g.t
 have eq:M^2+jF*L^4=g.t^4*(γ^2*y.E*r.l*P):=by
  unfold M L
  rw[eiC,<-ae,<-p.LS g z,y.mm]
  linear_combination γ^2*y.E*r.l*g.t^2*ep
 have df:=congrArg derivative eq
 rw[derivative_add,RA,zero_add,derivative_mul,ufG,
  mul_zero,add_zero,derivative_mul (f:=g.t^4),ufG,zero_mul,zero_add,y.w.md] at df
 have h:=(((((PY i x (γ^2)).mul (a4 i x y.E)).mul (PY i x r.l)).mul (PY i x P))).deriv
 have left:=((a4 i x g.t).pow 4).mul h
 rw[<-df] at left
 intro ln
 have n:=left (mul_ne_zero (C_ne_zero.mpr y.w.mn) (pow_ne_zero 4 ln))
 rw[Kh i x (C_ne_zero.mpr y.w.mn) (pow_ne_zero 4 ln),aUp,Qg i x ln] at n
 omega
variable (y:ah5 g p z)(i:K→+*F)(x:F)
theorem esw(pos:0<v4 i x (loc (DF.ueZ y.D))):v4 i x y.E≠5:=by
 have nn:=FM i x (loc (ueL y.σ))
 have off:=FM i x (loc (off y.σ))
 have low:=DF.bxM i x pos
 have de:=FM i x (delta y.σ)
 have na:=FM i x (y.D.gj 2)
 have nb:=FM i x (y.D.gj 1)
 have vs:=aCu i x y.σ
 have vn:=(DF.ukH i x pos).1
 obtain⟨a,b,ov⟩:=y.w.u9E i x pos
 have p:=y.c
 have ta:=a1B i x (pow_ne_zero 4 p.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.GV) y.w.en)
  (mul_ne_zero aat (pow_ne_zero _ p.bn)) p.a4
 rw[Qg i x p.an,Kh i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.GV) y.w.en,
   Kh i x (C_ne_zero.mpr y.w.mn) y.D.GV,aUp,Kh i x aat (pow_ne_zero _ p.bn),Qg i x p.bn] at ta
 norm_num at ta
 change v4 i x y.w.E≠5
 lia
def cwr:Prop:=1+v4 i x y.E<v4 i x y.J \/
 0<v4 i x (loc (DF.ueZ y.D))/\v4 i x y.E=3/\v4 i x y.J=4/\0<v4 i x y.Δ
theorem fSP(hi:y.cwr i x):
  g.hz z≠0/\v4 i x g.t+v4 i x y.E+v4 i x r.l=
   2*v4 i x y.Δ+v4 i x y.J+v4 i x (g.hz z):=by
 rcases hi with hi | ⟨pos,ee,jj,dd⟩
 ·have:=ar3 i x
  exact y.dDc i x (by omega)
 have vn:=(DF.ukH i x pos).1
 have o:=(y.w.eiY i x y.c pos).1
 change 3+_<=v4 i x y.E at o
 have l:=DF.bxM i x pos
 have vs:=aCu i x y.σ
 obtain⟨j,hj,hx⟩:=ax7 i x pos
 have rr:=(y.w.fyr i x j hx (Finset.mem_filter.mp hj).2).1
 have dr:GF i x (delta y.σ) 1:=by
  intro _
  rw[<-y.dd2,Qg i x y.dn]
  omega
 have rr':GF i x (y.σ.R+delta y.σ*f.msg z) 1:=by
  have v:=(rr.weaken (show 1<=v4 i x (loc (ueL y.σ)) by omega)).add
    ((dr.mul (PY i x (C (y.D.y j)))).weaken (show (1:ℤ)<=1+0 by omega))
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at v
  exact v.add ((dr.mul (PY i x _)).weaken (by omega))
 have a:GF i x (y.J*(y.σ.R+delta y.σ*f.msg z)) (v4 i x (y.E*jF)+1):=by
  rw[Kh i x y.en aat]
  exact((a4 i x y.J).mul rr').weaken (by omega)
 obtain⟨n,b⟩:=hVX i x _ _ _ _ _ (mul_ne_zero (mul_ne_zero y.dn' y.jn) f.hn)
  g.tn y.hV2 (mul_ne_zero y.en aat) a
 rw[Kh i x (mul_ne_zero y.dn' y.jn) f.hn,Kh i x y.dn' y.jn,
  <-y.dd2,Qg i x y.dn,Kh i x y.en aat,<-r.hl,Kh i x f.hn (low (r:=r))] at b
 exact⟨n,by omega⟩
theorem eB2(hi:y.cwr i x\/v4 i x jF+v4 i x y.E<v4 i x y.J){m:ℤ}
 (fm:GF i x (p.FF z) m)(dm:GF i x (p.dd g z) m):
  4*v4 i x y.Δ+2*v4 i x y.J <=
  4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+3*v4 i x r.l+2*v4 i x y.E:=by
 have hv:=ar3 i x
 obtain⟨hn,hc⟩:=hi.elim (y.fSP i x) (y.dDc i x)
 have e:=s.aXf z y.hz
 rw[g.dn,g.boy] at e
 have u:GF i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.LS g z]
  exact(fm.pow 4).add (((PY i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:GF i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=u (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[Kh i x (pow_ne_zero 2 g.tn) n,Qg i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*max 0 (v4 i x g.t-m)
 have ab:GF i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=agM i x n e
  rw[Qg i x g.tn] at t
  unfold L;omega
 have cost:GF i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact(((PY i x r.l).mul ab).weaken (by omega)).add
    (((PY i x _).mul v).weaken (by unfold L;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.aDh) (pow_ne_zero 2 hn))
 rw[Kh i x (mul_ne_zero n y.aDh) (pow_ne_zero 2 hn),Kh i x n y.aDh,Qg i x hn] at b
 unfold L at b
 omega
theorem f9X(hi:1+v4 i x y.E<v4 i x y.J){M:K[X]}(mn:M≠0)
 (fd:g.t∣M*p.FF z)(dd:g.t∣M*p.dd g z)
 (a2o:v4 i x (loc (DF.ueZ y.D))<=v4 i x M)
:
  2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (DF.ueZ y.D))<=
   4*v4 i x M+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 let m:=v4 i x g.t-v4 i x M
 have fm:GF i x (p.FF z) m:=by
  intro n
  have h:=agM i x (mul_ne_zero mn n) fd
  rw[Kh i x mn n] at h
  unfold m;omega
 have dm:GF i x (p.dd g z) m:=by
  intro n
  have h:=agM i x (mul_ne_zero mn n) dd
  rw[Kh i x mn n] at h
  unfold m;omega
 let u:=v4 i x (loc (DF.ueZ y.D))
 have un:0<=u:=FM ..
 have aa:GF i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  ·have h:=(y.w.u9E i x pos).1
   have e:=(DF.ukH i x pos).2
   rw[y.a];unfold u;omega
  have:=FM i x (f.a z);omega
 change u<=_ at a2o
 have hv:=ar3 i x
 obtain⟨hn,hc⟩:=y.dDc i x (by omega)
 have e:=s.aXf z y.hz
 rw[g.dn,g.boy] at e
 have pow64:GF i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.LS g z]
  exact(fm.pow 4).add (((PY i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:GF i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=pow64 (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[Kh i x (pow_ne_zero 2 g.tn) n,Qg i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*v4 i x M+u
 have ab:GF i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=agM i x n e
  rw[Qg i x g.tn] at t
  unfold L;omega
 have cost:GF i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact(((PY i x r.l).mul ab).weaken (by omega)).add
    ((aa.mul v).weaken (by unfold L m;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.aDh) (pow_ne_zero 2 hn))
 rw[Kh i x (mul_ne_zero n y.aDh) (pow_ne_zero 2 hn),Kh i x n y.aDh,Qg i x hn] at b
 unfold L at b
 unfold u at *
 omega
theorem bdT(hi:y.cwr i x){m:ℤ}
 (fm:GF i x (p.FF z) m)(dm:GF i x (p.dd g z) m)
 (a2o:v4 i x (loc (DF.ueZ y.D))<=max 0 (v4 i x g.t-m)):
  2*v4 i x y.J+4*v4 i x y.Δ+v4 i x (loc (DF.ueZ y.D))<=
   4*(max 0 (v4 i x g.t-m))+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 let u:=v4 i x (loc (DF.ueZ y.D))
 have un:0<=u:=FM ..
 have aa:GF i x (f.a z) u:=by
  intro _
  by_cases pos:0<u
  ·have h:=(y.w.u9E i x pos).1
   have e:=(DF.ukH i x pos).2
   rw[y.a];unfold u;omega
  have:=FM i x (f.a z);omega
 change u<=_ at a2o
 have hv:=ar3 i x
 obtain⟨hn,hc⟩:=y.fSP i x hi
 have e:=s.aXf z y.hz
 rw[g.dn,g.boy] at e
 have pow64:GF i x (g.t^2*(r.l*s.vz z)) (4*m):=by
  rw[p.LS g z]
  exact(fm.pow 4).add (((PY i x _).mul (dm.pow 4)).weaken (by norm_num))
 have v:GF i x (r.l*s.vz z) (4*m-2*v4 i x g.t):=by
  intro n
  have h:=pow64 (mul_ne_zero (pow_ne_zero 2 g.tn) n)
  rw[Kh i x (pow_ne_zero 2 g.tn) n,Qg i x g.tn] at h
  omega
 let L:=2*v4 i x g.t-4*(max 0 (v4 i x g.t-m))+u
 have ab:GF i x (f.a z*s.vz z+f.b z*g.hz z^2) L:=by
  intro n
  have t:=agM i x n e
  rw[Qg i x g.tn] at t
  unfold L;omega
 have cost:GF i x (r.l*f.b z*g.hz z^2) L:=by
  rw[show r.l*f.b z*g.hz z^2=r.l*(f.a z*s.vz z+f.b z*g.hz z^2)+f.a z*(r.l*s.vz z) by
   linear_combination -(r.l*f.a z*s.vz z)*CharTwo.two_eq_zero (R:=K[X])]
  exact(((PY i x r.l).mul ab).weaken (by omega)).add
    ((aa.mul v).weaken (by unfold L;omega))
 have n:=low (r:=r)
 have b:=cost (mul_ne_zero (mul_ne_zero n y.aDh) (pow_ne_zero 2 hn))
 rw[Kh i x (mul_ne_zero n y.aDh) (pow_ne_zero 2 hn),Kh i x n y.aDh,Qg i x hn] at b
 unfold L at b
 unfold u at *
 omega
theorem l4e(nt:v4 i x g.t=0)(nm:v4 i x jF=0)(fn:p.FF z≠0)
 {D:ℤ}(row:min (v4 i x y.A) (v4 i x y.β)<=D):
 12*v4 i x y.Δ+8*v4 i x y.J<=24*v4 i x (p.FF z)+48*D:=by
 have dn:0<=D:=by have:=FM i x y.A;have:=FM i x y.β;omega
 have vn:=FM i x (f.a z)
 have ee:=FM i x y.E
 have ev:=y.cxC i x
 have an:=f.an z y.hz
 have common:v4 i x (f.a z)+v4 i x y.E-1<=4*D:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[Qg i x y.bn] at vb
  have u:y.A^4=jF.derivative*f.a z*y.E+jF*y.β^4:=by
   rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have va0:GF i x (y.A^4) (v4 i x (f.a z)+v4 i x y.E-1):=by
   rw[u]
   exact GF.add ((((PY i x jF.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken (by omega))
     (((PY i x _).mul vb0).weaken (by omega))
  have va:=va0 (pow_ne_zero _ y.an)
  rw[Qg i x y.an] at va
  omega
 by_cases d:0<v4 i x y.Δ
 case neg=>
  have v:=y.vj i x
  have f0:=FM i x (p.FF z)
  omega
 have d2:0< v4 i x (delta y.σ):=by rw[<-y.dd2,Qg i x y.dn];omega
 obtain⟨rn,rp⟩:=bHI i x y.σ d2
 have bound:v4 i x y.J+v4 i x y.σ.R<=v4 i x y.E:=by
  have h:GF i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply GF.add
   ·apply GF.weaken ((a4 i x y.σ.R).mul (PY i x g.t))
    omega
   apply GF.weaken ((a4 i x (delta y.σ)).mul (PY i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) aat)
  rw[Kh i x (mul_ne_zero g.tn y.en) aat,Kh i x g.tn y.en] at b
  omega
 have nn:=FM i x y.σ.R
 have ar:=cT2 i x y.σ d2
 rw[<-y.a] at ar
 have mn2:=pow_ne_zero 2 aat
 have ff:=pow_ne_zero 4 fn
 have dv:=agM i x (mul_ne_zero (mul_ne_zero an rn) (mul_ne_zero mn2 ff)) y.esu
 rw[<-y.dd2,Qg i x y.dn,Kh i x (mul_ne_zero an rn) (mul_ne_zero mn2 ff),
   Kh i x an rn,Kh i x mn2 ff,Qg i x fn,Qg i x aat] at dv
 have ff0:=FM i x (p.FF z)
 by_cases low:D=0<;>omega
theorem octCY81(nt:v4 i x g.t=0)(nm:v4 i x jF=0)(fn:p.FF z≠0)
 {D:ℤ}(row:min (v4 i x y.A) (v4 i x y.β)<=D):
 4*v4 i x y.Δ+3*v4 i x y.J<=8*v4 i x (p.FF z)+16*D:=by
 have dn:0<=D:=by have:=FM i x y.A;have:=FM i x y.β;omega
 have vn:=FM i x (f.a z)
 have ee:=FM i x y.E
 have ev:=y.cxC i x
 have an:=f.an z y.hz
 have common:v4 i x (f.a z)+v4 i x y.E-1<=4*D:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,E,β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[Qg i x y.bn] at vb
  have u:y.A^4=jF.derivative*f.a z*y.E+jF*y.β^4:=by
   rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have va0:GF i x (y.A^4) (v4 i x (f.a z)+v4 i x y.E-1):=by
   rw[u]
   exact GF.add ((((PY i x jF.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken (by omega))
     (((PY i x _).mul vb0).weaken (by omega))
  have va:=va0 (pow_ne_zero _ y.an)
  rw[Qg i x y.an] at va
  omega
 by_cases d:0<v4 i x y.Δ
 case neg=>
  have v:=y.vj i x
  have f0:=FM i x (p.FF z)
  omega
 have d2:0< v4 i x (delta y.σ):=by rw[<-y.dd2,Qg i x y.dn];omega
 obtain⟨rn,rp⟩:=bHI i x y.σ d2
 have bound:v4 i x y.J+v4 i x y.σ.R<=v4 i x y.E:=by
  have h:GF i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply GF.add
   ·apply GF.weaken ((a4 i x y.σ.R).mul (PY i x g.t))
    omega
   apply GF.weaken ((a4 i x (delta y.σ)).mul (PY i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) aat)
  rw[Kh i x (mul_ne_zero g.tn y.en) aat,Kh i x g.tn y.en] at b
  omega
 have nn:=FM i x y.σ.R
 have ar:=cT2 i x y.σ d2
 rw[<-y.a] at ar
 have mn2:=pow_ne_zero 2 aat
 have ff:=pow_ne_zero 4 fn
 have dv:=agM i x (mul_ne_zero (mul_ne_zero an rn) (mul_ne_zero mn2 ff)) y.esu
 rw[<-y.dd2,Qg i x y.dn,Kh i x (mul_ne_zero an rn) (mul_ne_zero mn2 ff),
   Kh i x an rn,Kh i x mn2 ff,Qg i x fn,Qg i x aat] at dv
 have ff0:=FM i x (p.FF z)
 by_cases low:D=0<;>omega
private theorem lRc{a b L e j d r D w A H M:ℤ}
 (n:0<=a)(nz:0<=w)(ll:0<=L)(mn:0<=M)
 (mm:2*M=b+L+e)(aa:a+M<=j+1)(jj:j<=e)
 (bound:j+r<=e)(move:2*d<=a+r+4*w)
 (sel:a+e-1<=4*D)(hd:d<=H)(eq:4*A+b=2*H+L+e)
 (ready:0<w->4*A<=a+e) :
 4*d+2*j<=2*e+4*D+4*w:=by
 by_cases h:0<w
 ·have ha:A<=D:=by have:=ready h;omega
  by_cases ht:2*a+4*w<=4*D<;>omega
 have p:2*a<=4*D+2:=by omega
 by_cases he:j=e<;>omega
theorem l4f(nt:v4 i x g.t=0)(nm:v4 i x jF=0)(fn:p.FF z≠0)
 {D:ℤ}(row:min (v4 i x y.A) (v4 i x y.β)<=D)
 (ready:0<v4 i x (p.FF z)->v4 i x y.A<=v4 i x y.β):
  4*v4 i x y.Δ+2*v4 i x y.J<=2*v4 i x y.E+4*D+4*v4 i x (p.FF z):=by
 have dn:0<=D:=by have:=FM i x y.A;have:=FM i x y.β;omega
 have nz:=FM i x (p.FF z)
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
  rw[Qg i x y.bn] at vb
  have u:y.A^4=jF.derivative*f.a z*y.E+jF*y.β^4:=by
   rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have va0:GF i x (y.A^4) (v4 i x (f.a z)+v4 i x y.E-1):=by
   rw[u]
   exact GF.add ((((PY i x jF.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken (by omega))
     (((PY i x _).mul vb0).weaken (by omega))
  have va:=va0 (pow_ne_zero _ y.an)
  rw[Qg i x y.an] at va
  omega
 have d2:0< v4 i x (delta y.σ):=by rw[<-y.dd2,Qg i x y.dn];omega
 obtain⟨rn,rp⟩:=bHI i x y.σ d2
 have bound:v4 i x y.J+v4 i x y.σ.R<=v4 i x y.E:=by
  have h:GF i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply GF.add
   ·apply GF.weaken ((a4 i x y.σ.R).mul (PY i x g.t))
    omega
   apply GF.weaken ((a4 i x (delta y.σ)).mul (PY i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) aat)
  rw[Kh i x (mul_ne_zero g.tn y.en) aat,Kh i x g.tn y.en] at b
  omega
 have mn2:=pow_ne_zero 2 aat
 have ff:=pow_ne_zero 4 fn
 have dv:=agM i x (mul_ne_zero (mul_ne_zero an rn) (mul_ne_zero mn2 ff)) y.esu
 rw[<-y.dd2,Qg i x y.dn,Kh i x (mul_ne_zero an rn) (mul_ne_zero mn2 ff),
   Kh i x an rn,Kh i x mn2 ff,Qg i x fn,Qg i x aat] at dv
 have nn:=C_ne_zero.mpr y.w.mn
 have ag:=f.an z y.hz
 have aeq:=y.aeq
 rw[y.w.md] at aeq
 have h:=a1B i x (mul_ne_zero (mul_ne_zero nn ag) y.en)
  (pow_ne_zero 4 y.an) (mul_ne_zero aat (pow_ne_zero 4 y.bn)) aeq
 rw[Qg i x y.an,Kh i x aat (pow_ne_zero 4 y.bn),Qg i x y.bn,
  Kh i x (mul_ne_zero nn ag) y.en,Kh i x nn ag,aUp] at h
 have v:=y.vqa i x
 rw[<-y.qeq,Qg i x y.qn] at v
 have dh:=agM i x y.qn y.qd
 have n:=y.vmb i x
 have ok:0<v4 i x (p.FF z)->4*v4 i x y.A<=v4 i x (f.a z)+v4 i x y.E:=by
  intro ff
  have:=ready ff
  omega
 exact lRc (FM i x (f.a z)) nz (FM i x r.l) (FM i x y.m) n
  (y.va i x) (by omega) bound (by omega) common dh v ok
end ah5
namespace Batch
variable (b:Batch g p i){z:K}(hz0:z∈b.W)
include hz0
theorem dG8(x:F)(ht:0<v4 i x b.T):
  a9J.Info (v4 i x (b.row z hz0).J) (v4 i x (b.row z hz0).Δ) (v4 i x b.B)
  (v4 i x r.l) (v4 i x (b.row z hz0).E) (v4 i x (loc (DF.ueZ (b.row z hz0).D))):=by
 have h:=b.bv z hz0 x ht
 refine⟨⟨FM ..,FM ..,FM ..,FM ..⟩,(b.uuz hz0 x).2,?_,(b.row _ _).cxC i x,?_⟩
 ·intro a
  obtain⟨m,k⟩:=b.u9A hz0 x ht a
  have bo:=b.uig z hz0 x ht
  have yo:=(DF.ukH i x a).2
  have ev:=(b.row z hz0).vmb i x
  have ll:=FM i x r.l
  exact⟨yo,by omega,fun _=>by omega⟩
 ·intro m
  have e:=(b.row z hz0).vmb i x
  have n:=FM i x (f.b z)
  have l:=FM i x r.l
  omega
end Batch
namespace Batch
variable (b:Batch g p i){z:K}
def edh(z:K):Prop:=∀x:F,v4 i x b.T=0->0<v4 i x (p.FF z)->v4 i x (b.A z)<=v4 i x (b.β z)
theorem u7I(hz:z∈b.W)(x:F)(ht:v4 i x b.T=0):
 v4 i x jF=0/\v4 i x g.t=0/\v4 i x (loc (DF.ueZ (b.row z hz).D))=0 /\
 v4 i x (p.FF z)<=v4 i x (p.BB z):=by
 have n:=p.fn g _ b.hy
 have f0:=FM i x (p.FF b.y)
 have t:=FM i x g.t
 have u:=FM i x jF
 rw[b.sp,Kh i x (mul_ne_zero aat g.tn) n,Kh i x aat g.tn] at ht
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have e:=agM i x (mul_ne_zero n (b.row z hz).bb) dv
 rw[Kh i x n (b.row z hz).bb] at e
 have h:=(b.uuz hz x).1
 have m:=FM i x (loc (DF.ueZ (b.row z hz).D))
 omega
theorem bWP{n:ℕ}(R:Matrix (Fin n) (Fin n) K[X])(a:Fin n){q₀:ℤ}
 (x:F)(e:∀j,GF i x (R a j) q₀):GF i x R.det q₀:=by
 rw[Matrix.det_apply']
 apply Batch.cqK
 intro σ _
 let c:Fin n→ℤ:=fun j=>if j=a then q₀ else 0
 have h:=uzy.eki (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>c (σ j))
  (by
   intro j _
   unfold c
   split
   ·rename_i h;rw[h];exact e j
   exact PY i x (R (σ j) j))
 rw[Equiv.sum_comp σ] at h
 simp only[c,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
 simpa only[zero_add] using (PY i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul h
theorem u6S(hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 let c:ℤ:=(DF.akY (f.a z)).natDegree
 c+d<=(b.κ:ℤ)-r.l.natDegree /\
 1000000*((b.κ:ℤ)-r.l.natDegree)+1189100*(r.l.natDegree:ℤ)-1098466*(y.D.n3:ℤ)-78933*d<295279000000:=by
 intro y d c
 have un:=y.unpaid
 unfold uwT at un
 have core:=DF.unP _ y.D.GV
 have ca:=(afM y.D).1
 have abl:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,ada,awS]
 have lo:=y.D.hWF_lo
 unfold cost at ca abl
 norm_num[wY] at lo ca abl
 unfold c d
 rw[y.a]
 omega
theorem loV(hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 (b.κ:ℤ)-r.l.natDegree-d+2097166+8*y.D.n3<=7*(b.κ:ℤ)+r.l.natDegree /\
 1000000*((b.κ:ℤ)-r.l.natDegree)+1175133*(r.l.natDegree:ℤ)-1103560*(y.D.n3:ℤ)-85519*d<292512000000:=by
 intro y d
 have abl:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,ada,awS]
 have lo:=y.D.hWF_lo
 unfold cost at abl
 norm_num[wY] at lo abl
 unfold d
 constructor
 ·have ev:=y.w.f9o
  have eq63:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  omega
 by_contra h
 apply y.nop63
 unfold ujH
 iterate 9 right
 left
 iterate 6 right
 left
 have ex:=Int.natCast_nonneg (Ef.HV y.D)
 omega
theorem dC0(hz:z∈b.W):
 let y:=b.row z hz
 let d:ℤ:=(denominator (y.D.gj 2)).natDegree
 (b.κ:ℤ)-r.l.natDegree-d+2097166+11*y.D.n3<=7*(b.κ:ℤ)+r.l.natDegree /\
 1000000*((b.κ:ℤ)-r.l.natDegree)+1177491*(r.l.natDegree:ℤ)-1093916*(y.D.n3:ℤ)-82106*d<294074000000:=by
 intro y d
 have abl:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,ada,awS]
 have lo:=y.D.hWF_lo
 unfold cost at abl
 norm_num[wY] at lo abl
 unfold d
 constructor
 ·have ev:=y.w.cxp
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
variable (b:Batch g p i){z:K}
section
def b2n(a:Fin 6)(d:Bool):Prop:=a≠5\/d=false
def Shape(R:Six)(d:Bool):Prop:=∀j,b2n j d->∃z∈b.W,R j=pt (b.A z) (b.β z) (C (z^q))
theorem cpi{z w:K}(hz:z∈b.W)(hw:w∈b.W)(x:F)(ht:0<v4 i x b.T):
 let y:=b.row z hz
 let r₀:=v4 i x (loc (DF.ueZ y.D))
 2*v4 i x y.Δ+6*r₀+v4 i x r.l+v4 i x (b.row w hw).E <=
   4*v4 i x (b.A w)+v4 i x b.B/\3*r₀<=v4 i x (b.row w hw).E:=by
 intro y r₀
 have abl:DF.ueZ y.D=DF.ueZ (b.row w hw).D:=by
  unfold DF.ueZ
  rw[show y.D.k=(b.row w hw).D.k from b.orders z hz w hw]
 have te:3*r₀<=v4 i x (b.row w hw).E:=by
  unfold r₀;rw[abl];exact(b.uuz hw x).2
 refine⟨?_,te⟩
 have cap:=b.uig w hw x ht
 rw[<-abl] at cap
 have eq:=(b.row w hw).vqa i x
 rw[<-b.ae hw,<-(b.abl z hz w hw x ht).2,<-y.qeq,Qg i x y.qn] at eq
 have hi:v4 i x y.Δ+2*r₀<=v4 i x y.Q:=by
  by_cases pos:0<r₀
  ·have one:r₀=1:=(DF.ukH i x pos).2
   rw[one,show (2:ℤ)*1=2 by decide];exact y.w.iOo i x pos
  have d:=agM i x y.qn y.qd
  omega
 unfold r₀ at *
 omega
theorem fm4(hz:z∈b.W)(x:F)(ht:0<v4 i x b.T):
 let y:=b.row z hz
 let u:=v4 i x (loc (DF.ueZ y.D))
 ∃n:ℤ,u<=n/\2*v4 i x y.Δ+9*u<=4*n+v4 i x b.B /\
  ∀z∈b.W,GF i x (b.A z) n/\GF i x (b.β z) u:=by
 intro y u
 let n:=max u ((2*v4 i x y.Δ+9*u-v4 i x b.B+3)/4)
 refine⟨n,le_max_left ..,by unfold n;omega,?_⟩
 intro w hw
 obtain⟨he,hh⟩:=b.cpi hz hw x ht
 have hl:=FM i x r.l
 have e:2*v4 i x y.Δ+9*u<=4*v4 i x (b.A w)+v4 i x b.B:=by unfold u y;omega
 change 2*v4 i x y.Δ+9*u<=_ at e
 by_cases t:0<u
 ·have h:=b.cpg hz hw x t
  have:=(DF.ukH i x t).2
  change u=1 at this
  constructor<;>intro nz<;>unfold n at *<;>omega
 have a:=FM i x (b.A w)
 have b1:=FM i x (b.β w)
 constructor<;>intro nz<;>unfold n at *<;>omega
theorem chd(hz:z∈b.W)(x:F)(ht:0<v4 i x b.T)
 {d:Bool}{R:Six}(fit:b.Shape R d)(dn:R.det≠0):
 let y:=b.row z hz
 let u:=v4 i x (loc (DF.ueZ y.D))
 5*u<=v4 i x R.det /\
 (d=false->6*v4 i x y.Δ+27*u<=4*v4 i x R.det+3*v4 i x b.B) /\
 4*v4 i x y.Δ+26*u<=4*v4 i x R.det+2*v4 i x b.B:=by
 intro y u
 obtain⟨n,un,c,e⟩:=b.fm4 hz x ht
 change u<=n at un
 change 2*v4 i x y.Δ+9*u<=_ at c
 have u0:0<=u:=FM ..
 let a:Fin 6→ℤ:=fun j=>if j=5 then -(if d then n else 0) else 0
 have ge:∀j k,GF i x (R j k) ((if k.val<3 then n else u)+a j):=by
  intro j k
  by_cases h:b2n j d
  ·obtain⟨w,hw,rw0⟩:=fit j h
   have e0:a j=0:=by unfold a;unfold b2n at h;rcases h with h|h<;>simp[h]
   rw[rw0,e0,add_zero]
   exact VP x _ (e _ hw).1 (e _ hw).2 k
  apply(PY i x _).weaken
  simp[a,b2n] at h ⊢
  simp[h.1,h.2]
  split<;>omega
 have t:=coX R x n u a ge dn
 rw[show (∑j,a j)= -(if d then n else 0) by simp[a]] at t
 cases d<;>simp at t ⊢<;>omega
def aUV(g:s.adR)(p:age (s:=s) r):Fin 4->K[X]:=
 ![g.h 0+p.B 0,g.h 1+p.B 1,p.A 0,p.A 1]
theorem jl8{z:K}(hz:z∈b.W):
 let R:=pt (b.A z) (b.β z) (C (z^q))
 g.t∣(R ⬝ᵥ aTn (aUV g p))/\g.t∣(R ⬝ᵥ aTb (aUV g p)):=by
 intro R
 have t:=(b.row z hz).first.1
 rw[<-b.ae hz,<-b.βe hz] at t
 constructor
 ·convert t using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,aTn,aUV,age.dd,age.FF,age.BB,part,adR.hz,-map_pow]
  ring
 ·convert dvd_mul_of_dvd_left t (C (z^q)) using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,aTb,aUV,age.dd,age.FF,age.BB,part,adR.hz,-map_pow]
  ring
theorem cMW{w:K}(hz:z∈b.W)(hw:w∈b.W)(x:F)(ht:0<v4 i x b.T):
 v4 i x (b.row z hz).E % 4=v4 i x (b.row w hw).E % 4:=by
 obtain⟨a,d⟩:=b.abl z hz w hw x ht
 have p:=(b.row z hz).vqa i x
 have q:=(b.row w hw).vqa i x
 omega
theorem i7Z(hz:z∈b.W)(x:F)(ht:0<v4 i x b.T):
 let y:=b.row z hz
 v4 i x y.E=1->v4 i x r.l=0->v4 i x b.B<=2->v4 i x y.J=2 ->
 1<=v4 i x (loc (off y.σ)):=by
 intro y he hl hB hj
 have bv:=b.bv z hz x ht
 have nb:=FM i x (f.b z)
 have mm:=y.vmb i x
 have vm:v4 i x y.m=1:=by omega
 have va:v4 i x (f.a z)=0:=by
  have d:=y.va i x
  have na:=FM i x (f.a z)
  by_contra h
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,ah5.E,ah5.β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[Qg i x y.bn] at vb
  have pa:=f.an z y.hz
  have un:=C_ne_zero.mpr y.w.mn
  have eq:=y.aeq
  rw[y.w.md] at eq
  have eqv:=a1B i x (mul_ne_zero (mul_ne_zero un pa) y.en) (pow_ne_zero _ y.an)
   (mul_ne_zero aat (pow_ne_zero _ y.bn)) eq
  rw[Kh i x (mul_ne_zero un pa) y.en,Kh i x un pa,aUp,
    Qg i x y.an,Kh i x aat (pow_ne_zero _ y.bn),Qg i x y.bn] at eqv
  have nn:=FM i x jF
  omega
 let P:=f.a z*r.l*y.c.n
 have an:=f.an z y.hz
 have ln:=ah5.low (r:=r)
 have pn:P≠0:=mul_ne_zero (mul_ne_zero an ln) y.c.nn
 have simple:v4 i x P=1:=by
  unfold P
  rw[Kh i x (mul_ne_zero an ln) y.c.nn,Kh i x an ln,<-y.vmn i x,vm,va,hl]
  decide
 have unit:(P.derivative.map i).eval x≠0:=by
  intro jR
  have a:=(bWW i x pn).mpr ⟨(aol i x pn).mp (by omega),jR⟩
  omega
 have dn:P.derivative≠0:=by intro h;simp[h] at unit
 change v4 i x (loc (off y.σ)^2*P.derivative)=2 at hj
 have n:loc (off y.σ)≠0:=Ox _
 rw[Kh i x (pow_ne_zero _ n) dn,Qg i x n,bJW i x unit] at hj
 omega
theorem fuP(hz:z∈b.W)(x:F):
  ∃j:Fin 4,aUV g p j≠0/\∀k,GF i x (aUV g p k) (v4 i x (aUV g p j)):=by
 let V:=(Finset.univ.filter fun j=>aUV g p j≠0)
 have ne:V.Nonempty:=by
  by_contra n
  have e (j:Fin 4):aUV g p j=0:=by
   by_contra h
   exact n ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have a:p.A 0=0:=e 2
  have c:p.A 1=0:=e 3
  exact p.fn g z (b.sub hz) (by simp[age.FF,part,a,c])
 obtain⟨j,hj,mi⟩:=Finset.exists_min_image V (fun j=>v4 i x (aUV g p j)) ne
 exact⟨j,(Finset.mem_filter.mp hj).2,fun k h=>mi _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
theorem kkI(hz:z∈b.W)(x:F)(ht:0<v4 i x b.T)
 {d:Bool}{R:Six}(fit:b.Shape R d)(dn:R.det≠0)
 (hi:1+v4 i x (b.row z hz).E<v4 i x (b.row z hz).J):
 let y:=b.row z hz
 let u:=v4 i x (loc (DF.ueZ y.D))
 let v:=4*v4 i x y.Δ+2*v4 i x y.J
 let e:=v4 i x b.B+3*v4 i x r.l+2*v4 i x y.E
 (d=false->v+11*u<=2*v4 i x R.det+e)/\v+19*u<=4*v4 i x R.det+e:=by
 intro y u v e
 obtain⟨j,nj,lo⟩:=b.fuP hz x
 let c:=aUV g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:GF i x (p.FF z) m:=by
  exact(lo 2).add (((PY i x (C (z^q))).mul (lo 3)).weaken (by change m<=0+m;omega))
 have d0:GF i x (p.dd g z) m:=by
  rw[show p.dd g z=c 0+C (z^q)*c 1 by
   simp[c,aUV,age.dd,adR.hz,age.BB,part];ring]
  exact(lo 0).add (((PY i x (C (z^q))).mul (lo 1)).weaken (by change m<=0+m;omega))
 have cost:v+2*u<=4*h+e:=by
  have bv:=b.uig z hz x ht
  have t:=y.eB2 i x (.inl (.inl hi)) f0 d0
  unfold v h e u
  unfold y at *
  clear*-bv t
  omega
 have low:=(b.chd hz x ht fit dn).1
 change 5*u<=_ at low
 have u0:0<=u:=FM ..
 have u1:u<=1:=by
  by_cases pos:0<u
  ·exact(DF.ukH i x pos).2.le
  omega
 by_cases small:h<u
 ·have ds:d=false->6*u<=v4 i x R.det:=by
   intro d0
   obtain⟨n,un,_,rows⟩:=b.fm4 hz x ht
   change u<=n at un
   have p0:=coX R x n u (fun _=>0) (i:=i) (by
    intro j k
    obtain⟨w,hw,eq⟩:=fit j (.inr d0)
    rw[eq,add_zero]
    exact VP x _ (rows _ hw).1 (rows _ hw).2 k) dn
   simp at p0;omega
  constructor
  ·intro hd;have:=ds hd;omega
  omega
 have cost67:v+3*u<=4*h+e:=by
  have bv:=b.uig z hz x ht
  have t:=y.bdT i x (.inl hi) f0 d0 (le_of_not_gt small)
  unfold v h e u
  unfold y at *
  clear*-bv t
  omega
 let δ:=if d then h else 0
 have hn:0<=h:=le_max_left ..
 have ok:∀a,GF i x (R a ⬝ᵥ aTn c) (h+m-(if a=5 then δ else 0)) /\
   GF i x (R a ⬝ᵥ aTb c) (h+m-(if a=5 then δ else 0)):=by
  intro a
  have e0:=kgB (i:=i) x c lo (R a)
  by_cases ar:b2n a d
  ·obtain⟨w,hw,k⟩:=fit a ar
   rw[k] at e0 ⊢
   obtain⟨p1,p2⟩:=b.jl8 hw
   have t0:0<=if a=5 then δ else 0:=by unfold δ;split_ifs<;>omega
   constructor
   ·intro ne
    have l:m<=_:=e0.1 ne
    have a:=agM i x ne p1
    unfold h;omega
   intro ne
   have l:m<=_:=e0.2 ne
   have a:=agM i x ne p2
   unfold h;omega
  simp[b2n] at ar
  rw[if_pos ar.1,show δ=h by simp[δ,ar.2],add_sub_cancel_left]
  exact e0
 obtain⟨n,un,_,rows⟩:=b.fm4 hz x ht
 change u<=n at un
 have entry:∀a k,GF i x (R a k) (u-(if a=5 then δ else 0)):=by
  intro a k
  by_cases ar:b2n a d
  ·obtain⟨w,hw,k0⟩:=fit a ar
   rw[k0]
   apply(VP x _ (rows w hw).1 (rows w hw).2 k).weaken
   change u-_<=if k.val<3 then n else u
   unfold δ;split_ifs<;>omega
  simp[b2n] at ar
  rw[if_pos ar.1,show δ=h by simp[δ,ar.2]]
  exact(PY i x _).weaken (by omega)
 have q:=pivot (i:=i) (m:=m) (h:=h) (y:=u) (δ:=δ) 5 x R dn c j nj rfl ok entry
 clear*-q cost67 u0 small δ hn
 unfold δ at *
 cases d<;>simp at *<;>omega
end
section
def bM9(R:Six)(d:Bool):Prop:=∀j,j≠5\/d=false->∃z∈b.W,R j=pt (b.u z) (b.β z) (C (z^q))
theorem mKE(R:Six)(d:Bool)(h:b.bM9 R d):
 ∃L:Six,L.det=R.det/\b.Shape L d/\
   ∀(j:Fin 6)(w:K),w∈b.W->R j=pt (b.u w) (b.β w) (C (w^q))->L j=pt (b.A w) (b.β w) (C (w^q)):=by
 let L:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 3
 let M:=L.updateCol 1 fun j=>L j 1+b.k.m • L j 4
 have d0:L.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 6)≠3) _
 have d1:M.det=L.det:=Matrix.det_updateCol_add_smul_self L (by decide:(1:Fin 6)≠4) b.k.m
 have d2:=Matrix.det_updateCol_add_smul_self M (by decide:(2:Fin 6)≠5) b.k.m
 have row (j:Fin 6)(w:K)(hw:w∈b.W)(e:R j=pt (b.u w) (b.β w) (C (w^q))):
   (M.updateCol 2 fun j=>M j 2+b.k.m • M j 5) j=pt (b.A w) (b.β w) (C (w^q)):=by
  funext k
  fin_cases k<;>simp[M,L,e,b.au hw,pt,-map_pow]<;>ring
 refine⟨_,d2.trans (d1.trans d0),?_,row⟩
 intro j hj
 obtain⟨w,hw,e⟩:=h j hj
 exact⟨w,hw,row j w hw e⟩
private theorem lLn{Q L E N A B U T:ℕ}
 (q:Q+L+E=N+2*A)(m:2*N=B+L+E)(d:4*A=2097152+4*U)(h:2*Q=T):
 2097152+4*U+B=T+L+E:=by omega
private theorem lKX(y:ah5 g p z)(k:bnT):
 2097152+4*y.β.natDegree+(f.b z).natDegree=
 (f.a z*(f.H*f.b z)).derivative.natDegree+r.l.natDegree+y.E.natDegree:=by
 have q:=congrArg natDegree y.qmu
 rw[natDegree_mul (mul_ne_zero y.qn (ah5.low (r:=r))) y.en,
   natDegree_mul y.qn (ah5.low (r:=r)),natDegree_mul y.c.nn (pow_ne_zero _ y.an),natDegree_pow] at q
 have m:=congrArg natDegree y.mm
 rw[natDegree_pow,natDegree_mul (mul_ne_zero y.aDh (ah5.low (r:=r))) y.en,
  natDegree_mul y.aDh (ah5.low (r:=r))] at m
 have h:=congrArg natDegree y.qeq
 rw[natDegree_pow] at h
 exact lLn q m (y.dLG k).2.2 h
theorem jmx{z w:K}(hz:z∈b.W)(hw:w∈b.W)
 :
 (b.row w hw).E.natDegree+4*(b.β z).natDegree=
 (b.row z hz).E.natDegree+4*(b.β w).natDegree:=by
 have MS (x:K)(hx:x∈b.W) :
   2097152+4*(b.β x).natDegree+(f.b x).natDegree=
   (f.a x*(f.H*f.b x)).derivative.natDegree+r.l.natDegree+(b.row x hx).E.natDegree:=by
  rw[b.βe hx]
  exact lKX (b.row x hx) b.k
 obtain⟨bb,qq⟩:=b.stable68 z hz w hw
 have fz:=MS z hz
 have fw:=MS w hw
 clear*-fz fw bb qq
 omega
private theorem m1l(y:ah5 g p z)(k:bnT):
 4*(y.u k).natDegree<=cost y.D+y.E.natDegree+3:=by
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,ah5.E,ah5.β,<-y.w.js,y.c.jj,<-pow_mul]
 have bd:=natDegree_derivative_le (f.a z*y.E)
 rw[<-bp,natDegree_pow] at bd
 have deg:=(afM y.D).1
 rw[<-y.a] at deg
 have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
 have dn:jF.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 have lo:y.u k^4=jF.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (jF.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[<-lo,natDegree_pow] at u
 have ma:(jF.derivative*f.a z*y.E).natDegree<=(f.a z*y.E).natDegree:=by
  rw[mul_assoc]
  exact natDegree_mul_le.trans (by rw[dn,zero_add])
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 exact u.trans (max_le (by omega) (by omega))
theorem cVn{z w:K}(hz:z∈b.W)(hw:w∈b.W) :
 4*(b.u w).natDegree+r.l.natDegree+4*(b.β z).natDegree<=
 b.κ+(b.row z hz).E.natDegree+3+4*(b.β w).natDegree:=by
 let y:=b.row w hw
 have hm:y.E.natDegree+4*(b.β z).natDegree=
  (b.row z hz).E.natDegree+4*(b.β w).natDegree:=b.jmx hz hw
 have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ w hw
 have uu:=m1l y b.k
 rw[b.ue hw]
 change 4*(y.u b.k).natDegree+_+_<=_
 clear*-uu hm st
 omega
theorem cps(hz:z∈b.W):4*(b.β z).natDegree+r.l.natDegree<=b.κ+(b.row z hz).E.natDegree:=by
 let y:=b.row z hz
 rw[b.βe hz]
 change 4*y.β.natDegree+_<=b.κ+y.E.natDegree
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,ah5.E,ah5.β,<-y.w.js,y.c.jj,<-pow_mul]
 have bd:=natDegree_derivative_le (f.a z*y.E)
 rw[<-bp,natDegree_pow] at bd
 have deg:=(afM y.D).1
 rw[<-y.a] at deg
 have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have d:=natDegree_mul_le (p:=f.a z) (q:=y.E)
 omega
def bAQ(hz:z∈b.W):ℕ:=min 135264 ((b.κ+(b.row z hz).E.natDegree+3-r.l.natDegree)/4)
theorem f8y(R:Six)(fit:b.bM9 R true)(hz:z∈b.W)
 (maxb:∀w∈b.W,(∃j:Fin 6,j≠5/\R j=pt (b.u w) (b.β w) (C (w^q)))->
  (b.β w).natDegree<=(b.β z).natDegree)
 (W:ℕ)(u:∀k,(R 5 k).natDegree<=2*W):
 R.det.natDegree<=3*b.bAQ hz+2*(b.β z).natDegree+2*W:=by
 let B:=(b.β z).natDegree
 let a:Fin 6→ℕ:=fun j=>if j=5 then 2*W else B
 let c:Fin 6→ℕ:=fun k=>if k.val<3 then b.bAQ hz-B else 0
 have ub:B<=b.bAQ hz:=by
  have:=b.βdg hz
  have:=b.cps hz
  unfold B bAQ
  omega
 have d:=bG6 R a c (by
  intro j k
  by_cases t:j=5
  ·subst j;exact(u k).trans (by simp[a])
  obtain⟨v,hv,e⟩:=fit j (.inl t)
  rw[e]
  have uv:(b.u v).natDegree<=b.bAQ hz:=by
   have:=b.cVn hz hv
   have:=maxb v hv ⟨j,t,e⟩
   have:=b.udg hv
   unfold bAQ
   omega
  refine(ptd _ _ _ _ _ uv (maxb v hv ⟨j,t,e⟩) (natDegree_C _) k).trans ?_
  change (if k.val<3 then b.bAQ hz else B)<=a j+c k
  simp[a,c,t];split<;>omega)
 simp only[Fin.sum_univ_succ] at d
 simp[a,c] at d
 unfold B at *
 omega
end
section
theorem iiE(hz:z∈b.W){R:Six}(idx:Fin 6)
 (row:R idx=pt (b.A z) (b.β z) (C (z^q)))(dn:R.det≠0)(x:F):
 v4 i x (b.row z hz).E<=4*v4 i x R.det+1:=by
 let u:ℤ:=(v4 i x (b.row z hz).E+2)/4
 let a:Fin 6→ℤ:=fun j=>if j=idx then u else 0
 have entry:∀j k,GF i x (R j k) (a j+0):=by
  intro j k
  rw[add_zero]
  by_cases hj:j=idx
  ·subst j
   rw[row,b.ae hz,b.βe hz]
   have kO:=(b.row z hz).uwi i x
   simpa only [a,u,if_true,ite_self] using (VP x (C (z^q)) kO.1 kO.2 k)
  simpa [a,hj] using (PY i x (R j k))
 have h:=uzy.c5V (i:=i) x R a (fun _=>0) entry dn
 simp [a,u] at h
 omega
theorem jaH(hz:z∈b.W){R:Six}(fit:b.Shape R true)(dn:R.det≠0)
 (idx:Fin 6)(row:R idx=pt (b.A z) (b.β z) (C (z^q)))(x:F):
 let y:=b.row z hz
 2*v4 i x y.J+4*v4 i x y.Δ+38*v4 i x (loc (DF.ueZ y.D))<=
 4*v4 i x R.det+6*v4 i x b.B+4*v4 i x r.l+2*v4 i x y.E+8*v4 i x (p.BB z)+2*v4 i x (DF.akY (f.a z)):=by
 intro y
 have cg:=FM i x (DF.akY (f.a z))
 have e:=FM i x y.E
 have wb:=FM i x (p.BB z)
 have a:=FM i x R.det
 have t:=FM i x b.T
 have l:=FM i x r.l
 have B:=FM i x b.B
 have tr:=FM i x (loc (DF.ueZ y.D))
 by_cases h:0<v4 i x b.T
 ·have zl:0<v4 i x (loc (DF.ueZ y.D))->v4 i x r.l=0:=by
   intro pos
   have t:=DF.bxM i x pos
   rwa[<-y.lh] at t
  have pay:=a9J.four (D:=v4 i x R.det) (b.dG8 hz x h) zl
    (fun _=>(b.chd hz x h fit dn).2.2)
    (fun g0=>by have h0:=(b.kkI hz x h fit dn g0).2;omega)
  unfold y at *
  omega
 have t0:v4 i x b.T=0:=by omega
 have off0:=FM i x (loc (off y.σ))
 obtain⟨nm,nt,tr0,_⟩:=b.u7I hz x t0
 have j:=y.vj i x
 have h1:=b.outside hz x t0
 have e79:=b.iiE hz idx row dn x
 unfold y at *
 omega
theorem fvW(hz:z∈b.W):
 4*((b.row z hz).D.n3:ℤ)<=b.B.natDegree:=by
 let T:=loc (DF.ueZ (b.row z hz).D)
 let G:Finset F:=(T.map i).roots.toFinset
 have DJ (x:F)(_:x∈G):4*v4 i x T<=v4 i x b.B:=by
  by_cases h:0<v4 i x T
  ·have sc:=(b.uuz hz x).1
   have atT:0<v4 i x b.T:=by
    have n:=p.fn g _ b.hy
    have a:=FM i x g.t
    have c:=FM i x (p.FF b.y)
    rw[b.sp,Kh i x (mul_ne_zero aat g.tn) n,Kh i x aat g.tn]
    unfold T at h
    omega
   have lo:=(b.u9A hz x atT h).1
   have hi:=b.uig z hz x atT
   have eq:=(DF.ukH i x h).2
   unfold T at *
   omega
  have:=FM i x b.B
  omega
 have sum:=Finset.sum_le_sum (s:=G) DJ
 rw[<-Finset.mul_sum,am7 i T G (Finset.Subset.refl _)] at sum
 have vb:=ajY i b.B G
 unfold T at sum
 rw[DF.urk] at sum
 exact sum.trans vb
theorem iMP(R:Six)(fit:b.bM9 R true)(dn:R.det≠0)(hz:z∈b.W)
 (idx:Fin 6)(row:R idx=pt (b.u z) (b.β z) (C (z^q))){W:ℕ}
 (wu:4*W+2097156+b.B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*b.κ):
 3*b.bAQ hz+2*(b.β z).natDegree+2*W<524288+R.det.natDegree:=by
 obtain⟨L,eq,ha,rows⟩:=b.mKE R _ fit
 have d0:L.det≠0:=eq.symm ▸ dn
 let y:=b.row z hz
 let T:=loc (DF.ueZ y.D)
 let G:Finset F:=((y.J.map i).roots.toFinset∪(y.Δ.map i).roots.toFinset)∪(T.map i).roots.toFinset
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.jaH hz (R:=L) ha d0 idx (rows idx z hz row) x)
 rw[eq] at fr
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at fr
 have jj:=am7 i y.J G (Finset.subset_union_left.trans Finset.subset_union_left)
 have dd:=am7 i y.Δ G (Finset.subset_union_right.trans Finset.subset_union_left)
 have tr:=am7 i T G Finset.subset_union_right
 unfold T at tr
 rw[DF.urk] at tr
 have vg:=ajY i R.det G
 have vb:=ajY i b.B G
 have vl:=ajY i r.l G
 have ve:=ajY i y.E G
 have vw:=ajY i (p.BB z) G
 have vc:=ajY i (DF.akY (f.a z)) G
 have mu75:1000000*((b.κ:ℤ)-r.l.natDegree)+1127000*(r.l.natDegree:ℤ)-1068800*(y.D.n3:ℤ)-95867*((denominator (y.D.gj 2)).natDegree:ℤ)<289366000000:=by
  have row:=y.tail63.2.2.2.2.2.1
  have st:ub2.cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
  have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,ada,awS]
  have lo:=y.D.hWF_lo
  unfold ub2.cost at st
  norm_num[wY] at st lo
  omega
 have pay:=(b.bM1 z hz).ceC (b.u6S hz).1 (by positivity) (b.u6S hz).2 mu75 (b.fvW hz) (U:=b.bAQ hz) (by have:=b.cps hz;unfold bAQ;omega) (by have:=g.ekA;have:=coZ r;omega) (W:=W) (by omega)
 unfold y at *
 omega
theorem mnC(hz:z∈b.W)(x:F)(ng:0<v4 i x jF):
 let y:=b.row z hz
 v4 i x y.E%4=1->v4 i x r.l=0->
 v4 i x y.Δ+1<=v4 i x y.Q\/2<=v4 i x (f.a z):=by
 intro y he hl
 have nd:=ar3 i x
 have bv:=FM i x (f.b z)
 have na:=FM i x (f.a z)
 have pa:=f.an z y.hz
 have un:=C_ne_zero.mpr y.w.mn
 have eq:=y.aeq
 rw[y.w.md] at eq
 have eqv:=a1B i x (mul_ne_zero (mul_ne_zero un pa) y.en) (pow_ne_zero _ y.an)
   (mul_ne_zero aat (pow_ne_zero _ y.bn)) eq
 rw[Kh i x (mul_ne_zero un pa) y.en,Kh i x un pa,aUp,
    Qg i x y.an,Kh i x aat (pow_ne_zero _ y.bn),Qg i x y.bn] at eqv
 by_cases ha:2<=v4 i x (f.a z)
 ·exact Or.inr ha
 left
 have eh:{a e n α β:ℤ}->n<=1->0<n->0<=a->¬2<=a->e%4=1->
    (4*α≠n+4*β->0+a+e=min (4*α) (n+4*β))->a=0/\e<4*α:=by
  intro a e n α β hn ln nn an en v
  have neq:4*α≠n+4*β:=by omega
  have h:=v neq
  clear*-nn an en h hn ln
  omega
 obtain⟨va,high⟩:=eh nd ng na ha he eqv.2
 clear eqv
 by_cases pd:0<v4 i x y.Δ
 case neg=>
  have e:=y.vqa i x
  rw[<-y.qeq,Qg i x y.qn] at e
  clear*-e pd high hl bv;omega
 have pd':0<v4 i x (delta y.σ):=by rw[<-y.dd2,Qg i x y.dn];omega
 obtain⟨rn,rv⟩:=bHI i x y.σ pd'
 have unit:v4 i x y.σ.R=0:=by
  have a:=cT2 i x y.σ pd'
  rw[<-y.a] at a
  have t:=FM i x y.σ.R
  clear*-t a va rv;omega
 have fh:0<v4 i x f.H:=by
  rw[<-r.hl,Kh i x f.hn ah5.low] at ng
  clear*-hl ng;omega
 have by0:y.Q*y.σ.R=y.Δ*f.H*y.w.B+y.w.p*delta y.σ:=by
  have eq:=y.w.by0
  rw[show y.w.Δ=y.Δ from rfl,show y.w.q=y.Q from rfl] at eq
  rw[y.hh,mul_comm (loc (off y.σ)),<-mul_assoc,<-eq]
  rw[add_comm,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have pay:GF i x (y.Q*y.σ.R) (v4 i x y.Δ+1):=by
  rw[by0,<-y.dd2]
  exact(((a4 i x y.Δ).mul (a4 i x f.H)).mul (PY i x y.w.B)).weaken (by omega) |>.add
   (((PY i x y.w.p).mul ((a4 i x y.Δ).pow 2)).weaken (by omega))
 have fin:=pay (mul_ne_zero y.qn rn)
 rw[Kh i x y.qn rn,unit,add_zero] at fin
 exact fin
theorem luN(R:Matrix (Fin 4) (Fin 4) K[X])(a c:Fin 4→ℕ)(e:∀j k,(R j k).natDegree<=a j+c k):
  R.det.natDegree<=(∑j,a j)+(∑j,c j):=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 refine(natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _=>e (σ j) j).trans ?_)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ]
theorem edR(x:F)(R:Matrix (Fin 4) (Fin 4) K[X])(a c:Fin 4→ℤ)(e:∀j k,GF i x (R j k) (a j+c k)):
  GF i x R.det ((∑j,a j)+(∑j,c j)):=by
 rw[Matrix.det_apply']
 apply Batch.cqK
 intro σ _
 have b:=eki (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>a (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ] at b
 simpa only [zero_add] using (PY i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
theorem lqM(R:Matrix (Fin 4) (Fin 4) K[X])(j:Fin 4)(v:Fin 4->K[X]):
 (R.updateCol j (R*ᵥ v)).det=v j*R.det:=by
 change (R.updateCol j (fun k=>∑a,R k a*v a)).det=_
 simpa only [smul_eq_mul,mul_comm] using Matrix.det_updateCol_sum R j v
theorem fqJ(w:Fin 4->K)(j k:Fin 4)(x:F){a b':ℤ}
 (ha:GF i x (b.A (w j)) a)(hb:GF i x (b.β (w j)) b'):
 GF i x (b.mat w b.A j k) (if k.val<2 then a else b'):=by
 have h:=((PY i x (C ((w j)^q))).mul ha)
 have g:=((PY i x (C ((w j)^q))).mul hb)
 rw[zero_add] at h g
 fin_cases k
 ·exact ha
 ·exact h
 ·exact hb
 ·exact g
theorem mby(x:F)(R:Matrix (Fin 4) (Fin 4) K[X])(dn:R.det≠0)
 (c:Fin 4->K[X])(j:Fin 4)(nj:c j≠0)(r:Fin 4→ℤ)(t:ℤ)
 (ent:∀a k,GF i x (R a k) (r a))
 (GO:∀a,GF i x (R a ⬝ᵥ c) (t+r a)):
 max 0 (t-v4 i x (c j))+∑a,r a<=v4 i x R.det:=by
 have plain:=edR (i:=i) x R r (fun _=>0) (by simpa using ent) dn
 simp only[Finset.sum_const_zero,add_zero] at plain
 let T:=R.updateCol j (R*ᵥ c)
 let a:=fun k:Fin 4=>if k=j then t else 0
 have det:T.det=c j*R.det:=lqM R j c
 have dn':T.det≠0:=by rw[det];exact mul_ne_zero nj dn
 have OZ:=edR (i:=i) x T r a (by
  intro u k
  by_cases e:k=j
  ·subst k
   rw[show r u+a j=t+r u by simp[a,add_comm]]
   simpa only[T,Matrix.updateCol_self,Matrix.mulVec] using GO u
  unfold T a
  rw[Matrix.updateCol_ne e,if_neg e,add_zero]
  exact ent u k) dn'
 rw[det,Kh i x nj dn,show (∑k,a k)=t by simp[a]] at OZ
 omega
private theorem iYf{a b c l u e f p q:ℤ}
 (p1:4*p+b=c+l+e)(p2:4*q+b=c+l+f)
 (ord:a-a%2<=f)(hit:2<=a/\u=0/\e%4=1):
 1<=(f-3*u)/4:=by
 have pos:1<f:=by omega
 have r:f=e+4*(q-p):=by linarith only[p1,p2]
 clear*-r pos hit
 omega
def u5l(x:F)(z:K):ℤ:=
 if v4 i x b.T=0 then min (v4 i x (b.A z)) (v4 i x (b.β z)) else
 if hz:z∈b.W then a9J.bnu (v4 i x (b.row z hz).E) (v4 i x (loc (DF.ueZ (b.row z hz).D))) else 0
theorem lXW(w:Fin 4->K)(hw:∀j,w j∈b.W)(idx:Fin 4)(dn:(b.mat w b.A).det≠0)
 (x:F)(ht:0<v4 i x b.T):
 let y:=b.row _ (hw idx)
 32*v4 i x y.J+64*v4 i x y.Δ+248*v4 i x (loc (DF.ueZ y.D))+64*∑k,b.u5l x (w k)<=
 64*v4 i x (b.mat w b.A).det+32*v4 i x b.B+120*v4 i x r.l+8*v4 i x y.E+
 256*b.u5l x (w idx):=by
 intro y
 let u:=v4 i x (loc (DF.ueZ y.D))
 let e:=v4 i x y.E
 let n:ℤ:=(e-3*u)/4
 let t:ℤ:=(e-4*n+2)/4
 let A:=v4 i x y.A
 let extra:ℤ:=if 2<=v4 i x (f.a (w idx))/\u=0/\e%4=1 then 1 else 0
 have nonneg:0<=extra:=by unfold extra;split<;>omega
 let saved:Fin 4→ℤ:=fun j=>b.u5l x (w j)
 let L:ℤ:=(∑j,saved j)-saved idx
 have sv (j:Fin 4):saved j=a9J.bnu (v4 i x (b.row _ (hw j)).E) u:=by
  have abl:DF.ueZ y.D=DF.ueZ (b.row _ (hw j)).D:=by
   unfold DF.ueZ
   rw[show y.D.k=(b.row _ (hw j)).D.k from b.orders _ (hw idx) _ (hw j)]
  unfold saved u5l u
  rw[if_neg (ne_of_gt ht),dif_pos (hw j),abl]
 let a:Fin 4→ℤ:=fun j=>if j=idx then n else extra+saved j
 have nn (j:Fin 4):a j<=(v4 i x (b.row _ (hw j)).E-3*u)/4:=by
  by_cases h:j=idx
  ·subst j;rw[show a idx=n by simp[a]]
  have u1:3*u<=v4 i x (b.row _ (hw j)).E:=(b.cpi (hw idx) (hw j) x ht).2
  rw[show a j=extra+saved j by simp[a,h],sv j]
  unfold extra;split
  ·rename_i h'
   have ord:=(b.row _ (hw j)).w.dr4 i x
   rw[<-(b.row _ (hw j)).a,<-b.sameA _ (hw idx) _ (hw j) x ht] at ord
   change _<=v4 i x (b.row _ (hw j)).E at ord
   have p1:=y.vqa i x
   have p2:=(b.row _ (hw j)).vqa i x
   obtain⟨bs,qs⟩:=b.abl _ (hw idx) _ (hw j) x ht
   rw[<-bs,<-qs] at p2
   have up:=iYf p1 p2 ord h'
   have rem:v4 i x (b.row _ (hw j)).E%4=1:=by
    have he:v4 i x y.E%4=1:=h'.2.2
    clear*-he p1 p2
    omega
   have hu:=h'.2.1
   clear*-rem hu up
   unfold a9J.bnu;rw[if_pos ⟨hu,rem⟩];omega
  clear*-u1
  unfold a9J.bnu;split<;>omega
 have amt (j:Fin 4):
    A-n+a j<=v4 i x (b.A (w j)) /\
    t+a j<=v4 i x (b.β (w j)) /\
    t+a j<=(v4 i x (b.row _ (hw j)).E+2)/4:=by
  have e1:=y.vqa i x
  have e2:=(b.row _ (hw j)).vqa i x
  obtain⟨bs,qs⟩:=b.abl _ (hw idx) _ (hw j) x ht
  rw[<-bs,<-qs] at e2
  have lb:=nn j
  have β0:=((b.row _ (hw j)).uwi i x).2 (b.row _ (hw j)).bn
  rw[b.ae (hw j),b.βe (hw j)]
  have lemma73 (v₁ v₂ w t a d f l s u:ℤ)(h:v₁*4+f=l+s+w)
      (g:v₂*4+f=l+s+t)(px:a<=(t-3*u)/4)(q:(t+2)/4<=d) :
      let m:=(w-3*u)/4
      let h:=(w-4*m+2)/4
      v₁-m+a<=v₂/\h+a<=d/\h+a<=(t+2)/4:=by
   intro m h
   have eq:(t-3*u)/4=(w-3*u)/4+(v₂-v₁):=by omega
   unfold h m
   omega
  rw[mul_comm 4] at e1 e2
  exact lemma73 _ _ _ _ _ _ _ _ _ _ e1 e2 lb β0
 have sa:(∑j,a j)=n+3*extra+L:=by
  unfold a L;fin_cases idx<;>simp [Fin.sum_univ_four]<;>ring
 have detlo:2*(A-n)+2*t+n+3*extra+L<=v4 i x (b.mat w b.A).det:=by
  let c:Fin 4→ℤ:=fun k=>if k.val<2 then A-n else t
  have pay:=edR (i:=i) x (b.mat w b.A) a c (by
   intro j k
   have v:=b.fqJ w j k x (a4 i x _) (a4 i x _)
   apply v.weaken
   have vj:=amt j
   unfold c;by_cases i:k.val<2
   ·rw[if_pos i,if_pos i,add_comm];exact vj.1
   rw[if_neg i,if_neg i,add_comm];exact vj.2.1) dn
  rw[sa,show (∑k,c k)=2*(A-n)+2*t by simp[Fin.sum_univ_four,c];ring] at pay
  clear*-pay;omega
 have bound:=b.uig _ (hw idx) x ht
 have pm:=y.vmb i x
 have de:v4 i x y.Δ+u<=v4 i x y.Q:=by
  by_cases k:0<u
  ·rw[show u=1 from (DF.ukH i x k).2]
   exact y.w.hDn i x k
  have:=agM i x y.qn y.qd
  clear*-this k;omega
 have va:=y.vqa i x
 rw[<-y.qeq,Qg i x y.qn] at va
 have final:32*v4 i x y.J+64*v4 i x y.Δ+248*u<=64*(v4 i x (b.mat w b.A).det-L)+32*v4 i x b.B+120*v4 i x r.l+8*e+192*a9J.bnu e u:=by
  apply a9J.iF5 (N:=v4 i x jF) (b.dG8 (hw idx) x ht) (y.esw i x) (ar3 i x) (FM i x (f.b (w idx))) bound
    (by clear*-pm;unfold y at pm;omega) de va n rfl
  ·change 2*(A-n)+2*t+n<=_;clear*-detlo nonneg;omega
  ·intro ng hu he hj hl
   rcases b.mnC (hw idx) x ng he hl with hh|hh
   ·exact .inl hh
   right
   have ex:extra=1:=if_pos ⟨hh,hu,he⟩
   change 2*(A-n)+2*t+n+1<=_
   clear*-detlo ex
   omega
  intro hi
  obtain⟨j,nj,lo⟩:=b.fuP (hw idx) x
  let c:=aUV g p
  let m:=v4 i x (c j)
  let h:=max 0 (v4 i x g.t-m)
  have f0:GF i x (p.FF (w idx)) m:=by
   exact(lo 2).add (((PY i x (C ((w idx)^q))).mul (lo 3)).weaken (by change m<=0+m;omega))
  have d0:GF i x (p.dd g (w idx)) m:=by
   rw[show p.dd g (w idx)=c 0+C ((w idx)^q)*c 1 by
    simp[c,aUV,age.dd,adR.hz,age.BB,part];ring]
   exact(lo 0).add (((PY i x _).mul (lo 1)).weaken (by change m<=0+m;omega))
  refine⟨h,le_max_left ..,by simpa only [add_assoc,add_comm,add_left_comm] using y.eB2 i x (.inr hi) f0 d0,?_⟩
  let r':Fin 4→ℤ:=fun l=>t+a l
  have en (l k:Fin 4):GF i x (b.mat w b.A l k) (r' l):=by
   have u:=(b.row _ (hw l)).uwi i x
   rw[<-b.ae (hw l),<-b.βe (hw l)] at u
   exact(b.fqJ w l k x u.1 u.2).weaken (by split<;>exact(amt l).2.2)
  have du (l:Fin 4):GF i x (b.mat w b.A l ⬝ᵥ c) (v4 i x g.t+r' l):=by
   have v:=(b.row _ (hw l)).fu3 i x
   rw[<-b.ae (hw l),<-b.βe (hw l)] at v
   apply GF.weaken _ (add_le_add_right (amt l).2.2 (v4 i x g.t))
   convert v using 1
   simp[c,aUV,dotProduct,Fin.sum_univ_four,mat,age.FF,age.dd,age.BB,hz,part,-map_pow]
   ring
  have high:=mby x _ dn c j nj r' _ en du
  rw[show (∑l,r' l)=4*t+(n+3*extra+L) by simp[r',Finset.sum_add_distrib,sa]] at high
  change h+((e+2)/4)+3*t<=_
  change h+(4*t+(n+3*extra+L))<=_ at high
  clear*-high nonneg
  unfold t at *
  omega
 have idxsave:saved idx=a9J.bnu e u:=sv idx
 rw[<-idxsave] at final
 clear*-final
 unfold L saved u e at *
 omega
theorem lJ4(w:Fin 4->K)(hw:∀j,w j∈b.W)(idx:Fin 4)(dn:(b.mat w b.A).det≠0)
 (x:F)(ready:b.edh (w idx)):
 let y:=b.row _ (hw idx)
 32*v4 i x y.J+64*v4 i x y.Δ+248*v4 i x (loc (DF.ueZ y.D))+64*∑k,b.u5l x (w k)<=
 64*v4 i x (b.mat w b.A).det+32*v4 i x b.B+120*v4 i x r.l+8*v4 i x y.E+
 64*v4 i x (p.BB (w idx))+256*b.u5l x (w idx):=by
 intro y
 have pos:=FM i x b.T
 have pw:=FM i x (p.BB (w idx))
 by_cases hit:0<v4 i x b.T
 ·have h:=b.lXW w hw idx dn x hit
  unfold y;omega
 have outside:v4 i x b.T=0:=by omega
 let u:Fin 4→ℤ:=fun j=>b.u5l x (w j)
 have vr (j:Fin 4):u j=min (v4 i x (b.A (w j))) (v4 i x (b.β (w j))):=by simp[u,u5l,outside]
 have entry (j k:Fin 4):GF i x (b.mat w b.A j k) (u j+0):=by
  rw[vr,add_zero]
  apply(b.fqJ w j k x (a4 i x _) (a4 i x _)).weaken
  split
  ·exact min_le_left ..
  exact min_le_right ..
 have pay:=edR x _ u (fun _=>0) entry dn
 rw[Finset.sum_const_zero,add_zero] at pay
 obtain⟨nm,nt,tr,hf⟩:=b.u7I (hw idx) x outside
 have gg:=vr idx
 rw[b.ae (hw idx),b.βe (hw idx)] at gg
 have cond:0<v4 i x (p.FF (w idx))->v4 i x y.A<=v4 i x y.β:=by
  intro ff
  have ord:=ready x outside ff
  rw[b.ae (hw idx),b.βe (hw idx)] at ord
  exact ord
 have hh:=y.l4f i x nt nm (p.fn g _ y.hz) (le_of_eq gg.symm) cond
 have cost (j d w e a u:ℤ)(m:4*d+2*j<=2*e+4*u+4*a)(ha:a<=w)
   (hn:0<=u)(he:0<=e)(lo:e-1<=4*u)(even:j%2=0):
   32*j+64*d<=8*e+64*w+256*u:=by
  by_cases hu:u=0<;>omega
 have ep:=FM i x y.E
 have ub:0<=u idx:=by rw[gg];exact le_min (FM ..) (FM ..)
 have lo:v4 i x y.E-1<=4*u idx:=by
  have aa:=(y.uwi i x).1 y.an
  have bb:=(y.uwi i x).2 y.bn
  change u idx=min (v4 i x y.A) (v4 i x y.β) at gg
  omega
 have cc:=cost _ _ _ _ _ _ hh hf ub ep lo (y.cxC i x)
 have l:=FM i x r.l
 have bn:=FM i x b.B
 clear*-tr cc l bn pay
 unfold y u at *
 omega
theorem eqF{U:Finset K}(hU:U⊆b.W)(ready:∀z∈U,b.edh z)
 (w:Fin 4->K)(hw:∀j,w j∈U):(b.mat w b.u).det=0:=by
 have ww:=fun j=>hU (hw j)
 rw[b.amE w ww]
 by_contra dn
 let roots:=fun j:Fin 4=>
  let y:=b.row _ (ww j)
  let T:=loc (DF.ueZ y.D)
  ((y.J.map i).roots.toFinset∪(y.Δ.map i).roots.toFinset)∪(T.map i).roots.toFinset
 let G:=Finset.univ.biUnion roots
 let gap:Fin 4→ℤ:=fun j=>((b.β (w j)).natDegree:ℤ)-∑x∈G,b.u5l x (w j)
 obtain⟨idx,_,EV⟩:=Finset.exists_max_image Finset.univ gap Finset.univ_nonempty
 let z:=w idx
 have hz:z∈b.W:=ww idx
 let y:=b.row z hz
 let T:=loc (DF.ueZ y.D)
 have subset:((y.J.map i).roots.toFinset∪(y.Δ.map i).roots.toFinset) ∪
     (T.map i).roots.toFinset⊆G:=by
  change roots idx⊆G
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨idx,Finset.mem_univ _,ha⟩
 have fr:=Finset.sum_le_sum (s:=G) (fun x _=>b.lJ4 w ww idx dn x (ready _ (hw idx)))
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at fr
 have jj:=am7 i y.J G (Finset.subset_union_left.trans (Finset.subset_union_left.trans subset))
 have dd:=am7 i y.Δ G (Finset.subset_union_right.trans (Finset.subset_union_left.trans subset))
 have tr:=am7 i T G (Finset.subset_union_right.trans subset)
 unfold T at tr
 rw[DF.urk] at tr
 have vg:=ajY i (b.mat w b.A).det G
 have vb:=ajY i b.B G
 have vl:=ajY i r.l G
 have ve:=ajY i y.E G
 have vw:=ajY i (p.BB z) G
 have localbd:=b.cps hz
 let L:ℕ:=(b.κ+y.E.natDegree+3-r.l.natDegree)/4
 have bu:4*L+r.l.natDegree<=b.κ+y.E.natDegree+3:=by unfold L y;omega
 have sh76:1000*(b.κ:ℤ)+278*(r.l.natDegree:ℤ)<=319555000+1210*(b.row z hz).D.n3:=by
  have h:=(b.row z hz).w.cap.short
  rw[<-(b.row z hz).lh] at h
  have st:=b.sameκ z hz
  omega
 have pay:=a9J.lVT (b.bM1 z hz) sh76 (b.fvW hz)
   (by omega) L (by unfold y at bu;omega)
 let a:Fin 4→ℕ:=fun j=>(b.β (w j)).natDegree
 let c:Fin 4→ℕ:=fun k=>if k.val<2 then L-(b.β z).natDegree else 0
 have dg:=luN (b.mat w b.u) a c (by
  intro j k
  have ub:(b.u (w j)).natDegree<=a j+(L-(b.β z).natDegree):=by
   have e:=b.cVn hz (ww j)
   clear*-e
   unfold a L y;omega
  have e0:(C ((w j)^q)).natDegree=0:=natDegree_C _
  fin_cases k<;>simp[mat,c,-map_pow]
  ·exact ub
  ·exact natDegree_mul_le.trans (by rw[e0,zero_add];exact ub)
  ·exact le_rfl
  ·exact natDegree_mul_le.trans (by rw[e0,zero_add]))
 have cost:(∑k,c k)=2*(L-(b.β z).natDegree):=by rw[Fin.sum_univ_four];norm_num[c];omega
 rw[b.amE w ww,cost] at dg
 have gc:(∑j,gap j)<=4*gap idx:=by
  have tmp:=Finset.sum_le_sum (s:=Finset.univ) EV
  simpa using tmp
 have net:(∑j,gap j)=(↑(∑j,a j):ℤ)-∑x∈G,∑j,b.u5l x (w j):=by
  unfold gap a
  rw[Finset.sum_sub_distrib,Finset.sum_comm (s:=Finset.univ) (t:=G)]
  push_cast
  rfl
 rw[net] at gc
 change _<=4*(((b.β z).natDegree:ℤ)-∑x∈G,b.u5l x z) at gc
 have le:(b.β z).natDegree<=L:=by unfold L y;omega
 unfold y z at *
 omega
theorem iVO(nf:¬(f.restrict b.sub).aAR){z:K}(hz:z∈b.W):
 let y:=b.row z hz
 let δ:ℤ:=(b.κ:ℤ)-(f.b z).natDegree
 2*((g.t.natDegree:ℤ)+r.l.natDegree)+b.B.natDegree+2*δ<=4*b.κ /\
 4*((b.β z).natDegree:ℤ)+r.l.natDegree+aoO y.σ<=b.κ+y.E.natDegree+δ /\ 0<=δ:=by
 intro y δ
 obtain⟨A,an,row⟩:=(f.restrict b.sub).cpd nf
 have full:∀i,∃w∈b.W,A i=f.row w:=by
  intro i;obtain⟨w,h,e⟩:=row i;exact⟨w,h,e⟩
 let W:Fin 4→ℕ:=fun j=>if j.val<2 then b.κ-r.l.natDegree else (f.b z).natDegree
 have aoM (i j:Fin 4):(A i j).natDegree<=W j:=by
  obtain⟨w,hw,hw'⟩:=full i
  rw[hw']
  have aa:=(afM (b.row w hw).D).1
  rw[<-(b.row w hw).a] at aa
  have st:=b.sameκ w hw
  have ad:(f.a w).natDegree<=b.κ-r.l.natDegree:=by omega
  have bd:=(b.stable68 w hw z hz).1.le
  have aux (n:ℕ){p:K[X]}:(C ((w)^q)^n*p).natDegree<=p.natDegree:=by
   apply natDegree_mul_le.trans
   rw[<-map_pow,natDegree_C,zero_add]
  fin_cases j
  ·exact ad
  ·exact(aux 4).trans ad
  ·exact bd
  ·exact(aux 2).trans bd
 have cap:=(natDegree_le_of_dvd (b.det60 A full) an).trans (a2b A W aoM)
 rw[natDegree_mul (pow_ne_zero _ g.tn) b.bn,natDegree_pow,Fin.sum_univ_four] at cap
 norm_num[W] at cap
 have st:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have qb:=y.gaR b.k
 have deg:=congrArg natDegree y.mm
 rw[natDegree_pow,natDegree_mul (mul_ne_zero y.aDh (ah5.low (r:=r))) y.en,
    natDegree_mul y.aDh (ah5.low (r:=r))] at deg
 have mc:y.m.natDegree=y.c.n.natDegree:=by
  rw[ah5.m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have nb:=congrArg natDegree y.b
 rw[natDegree_mul f.hn y.aDh] at nb
 have hd:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn (ah5.low (r:=r)),UZ] at hd
 have bd:=(afM y.D).2.1
 norm_num[wY] at bd
 rw[b.βe hz]
 unfold δ y at *
 omega
end
end Batch
end
namespace Batch
variable (b:Batch g p i){z:K}
theorem gaH(hq:q=1\/q=2)(H:K[X])(hn:H≠0)(hd:H.natDegree<=5000000):
 ∃U⊆b.W,2600000000<=U.card/\∀z∈U,∀x:F,v4 i x b.T=0->0<v4 i x (p.FF z)->(H.map i).eval x≠0:=by
 have ff:ueG S 2 p.FF:=by
  apply((ueG.const (S:=S) (p.A 0)).add ((ueG.scalar q).mul (ueG.const (p.A 1)))).mono
  omega
 have ne:b.W.Nonempty:=Finset.card_pos.mp (by have:=b.card;omega)
 obtain⟨U,sub,sz,abl⟩:=ueG.cMb i ff b.sub ne (fun z hz=>p.fn g z (b.sub hz)) H
 have card:=b.card
 refine⟨U,sub,by omega,?_⟩
 intro z hz x nt pos e
 have hx:x∈(H.map i).roots.toFinset:=Multiset.mem_toFinset.mpr ((mem_roots (aMI i hn)).mpr e)
 have ey:((p.FF b.y).map i).eval x=0:=by
  rw[ff.interpolate (sub.trans b.sub) (by omega) b.y b.hy,Polynomial.map_sum,eval_finsetSum]
  apply Finset.sum_eq_zero
  intro w hw
  have v:0<v4 i x (p.FF w):=by
   unfold v4 mult at pos ⊢;rw[<-abl z hz w hw x hx];exact pos
  rw[Polynomial.map_mul,eval_mul,(aol i x (p.fn g w (b.sub (sub hw)))).mp v,mul_zero]
 have ef:=p.fn g b.y b.hy
 have pv:=(aol i x ef).mpr ey
 have g0:=FM i x (jF*g.t)
 rw[b.sp,Kh i x (mul_ne_zero aat g.tn) ef] at nt
 omega
theorem W60(hz:z∈b.W):
 let W:=max (p.B 0).natDegree (p.B 1).natDegree
 W<=1000000/\4*W+2097156+b.B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
 intro W
 have bd (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases w:p.B j=0
  ·have e:=p.cEk g b.B b.κ b.bn b.vd (b.row z hz)
   rw[w,natDegree_zero];omega
  exact p.dhz g b.B b.κ b.bn b.vd j w
 have d0:=bd 0
 have d1:=bd 1
 have h:=b.cap
 have c:=(b.row z hz).bIW
 have q:=b.sameκ z hz
 unfold W;omega
theorem i9O(k:bnT):k.m.natDegree=524288:=by
 have d:=congrArg natDegree k.eq
 rw[UZ] at d
 have b:=natDegree_add_le k.l (k.m^4)
 have u:=k.ln
 rw[natDegree_pow] at b
 have lt:k.l.natDegree<(k.m^4).natDegree:=by rw[natDegree_pow];omega
 rw[natDegree_add_eq_right_of_natDegree_lt lt,natDegree_pow] at d
 omega
end Batch
