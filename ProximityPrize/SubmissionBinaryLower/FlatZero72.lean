import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max g:max i:max u:max => (by clear * - h g i u;omega)
local notation:max "Q1" h:max => (by clear * - h;omega)
local notation:max "Q2" h:max g:max => (by clear * - h g;omega)
local notation:max "Q3" h:max g:max i:max => (by clear * - h g i;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
lemma lOI{i b v k r e w g a z u n D:ℤ}(ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%8<=1)
 (nd:u=0->0<n->0<g->n-n%2<=D/\(D+e<=0\/8∣D+2*e))
 (ds:z+a+2*g-w-r-e-1<=D+u):
 0<=157*k+159*r-2*e+69*w-298*g+88*i+157*D
 := by
 obtain⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord gd zd
 simp only[pow_zero,one_mul,cond_true] at cs
 by_contra! wI
 rcases cs with ⟨g0,wi,zero,v3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0:-1<=D:=Q0 tw lo en eu
  have V:-i<=k:=Q1 ki
  have h2:0<=a:=Q1 an
  have B:0<=e:=Q2 en eu
  have W:0<=v:=Q3 ii vn iv
  have A:157*k+159*r-2*e+69*w-298*g+88*i+157*D <=-1:=Q1 wI
  have F:4*v-3*i<=2*k-w:=Q3 bn so vn
  have t:8*((e+u)/8)-2*e-u<=D:=Q0 tw lo en eu
  have h8:8*((e+u)/8)<=e+u:=Q1 tw
  have wd:e+u<=8*((e+u)/8)+1:=Q1 tw
  have wu:e<=r:=Q0 er rn en eu
  have wJ:g=0:=Q1 g0
  have wR:i<=1:=Q3 ii vn iv
  have wK:u=z+k-r+w:=Q1 ord
  have wS:w<=r+i:=Q1 wi
  have wr:z+a+2*g-w-r-e-1<=D+u:=Q1 ds
  have we:z=32*(z/32):=Q1 zd
  have wC:((e+u)/8)-4*(z/32) <=-1\/0<=((e+u)/8)-4*(z/32):=Q1 i
  obtain o|f:=wC
  ·linarith only[o,h0,V,wd,wJ,wR,wK,wr,we,h2,B,A]
  ·have wn:e<=0\/1<=e:=Q1 i
   obtain h|c:=wn
   ·linarith only[f,h,wu,wJ,wK,wS,we,A,t]
   ·linarith only[f,c,h0,wu,wJ,wK,we,W,A,F,h8]
 rcases ht with ⟨gr,wP,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv⟩|⟨wm,wv,wp,va⟩
 ·have h0:-1<=D:=Q0 tw lo en eu
  have V:-i<=k:=Q1 ki
  have h2:0<=a:=Q1 an
  have B:0<=e:=Q2 en eu
  have W:0<=r:=Q0 er rn en eu
  have A:0<=v:=Q3 ii vn iv
  have F:0<=z:=Q1 zn
  have t:157*k+159*r-2*e+69*w-298*g+88*i+157*D <=-1:=Q1 wI
  have h8:2*g<=w+r\/2*g-i<=r:=Q1 wP
  have h9:32<=g:=Q2 ge gd
  have wd:4*v-3*i<=2*k-w:=Q3 bn so vn
  have wQ:8*((e+u)/8)-2*e-u<=D:=Q0 tw lo en eu
  have wu:8*((e+u)/8)<=e+u:=Q1 tw
  have wr:e+u<=8*((e+u)/8)+1:=Q1 tw
  have we:e<=1:=Q2 en eu
  have U:g=32*(g/32):=Q2 ge gd
  have ws:g<=r:=Q1 gr
  have L:i<=1:=Q3 ii vn iv
  have wt:r=e+2*((r-e)/2):=Q0 er rn en eu
  have E:u+2*e-8*((e+u)/8)-2<=D:=Q0 tw lo en eu
  have y:u=z+k-r+w:=Q1 ord
  have s:z+a+2*g-w-r-e-1<=D+u:=Q1 ds
  have m:z=0:=Q1 zz
  have wC:((e+u)/8)<=0\/1<=((e+u)/8):=Q1 i
  obtain o|f:=wC
  ·obtain h|c:=h8
   ·linarith only[o,h,h0,wd,wr,L,y,B,A,F,t,h9]
   ·linarith only[o,c,h0,V,wr,h2,L,y,s,F,t,h9]
  ·have wn:(g/32)<=1\/2<=(g/32):=Q1 i
   obtain h|c:=wn
   ·obtain d|j:=h8
    ·have wD:((e+u)/8)<=1\/2<=((e+u)/8):=Q1 i
     obtain K|P:=wD
     ·have wE:((r-e)/2)<=17\/18<=((r-e)/2):=Q1 i
      obtain l|x:=wE
      ·linarith only[d,K,l,wd,we,L,wt,E,y,A,F,t,h9]
      ·linarith only[f,h,x,wd,wQ,wr,U,wt,y,m,A,t]
     ·linarith only[h,P,h0,wd,wu,we,U,ws,y,m,A,t]
    ·linarith only[f,j,h0,wd,wu,we,L,y,m,W,A,t]
   ·obtain d|j:=h8
    ·linarith only[c,d,h0,wd,we,U,ws,L,A,t]
    ·linarith only[f,c,j,h0,wd,wu,we,U,L,y,m,A,t]
 ·obtain⟨dn,de⟩:=nd un np (Q1 ge)
  have h0:0<=D:=Q2 dn np
  have V:0<=a:=Q1 an
  have h2:0<=e:=Q2 en eu
  have B:0<=v:=Q3 ii vn iv
  have W:0<=z:=Q1 zn
  have A:157*k+159*r-2*e+69*w-298*g+88*i+157*D <=-1:=Q1 wI
  have F:32<=g:=Q2 ge gd
  have t:4*v-3*i<=2*k-w:=Q3 bn so vn
  have h8:D+e<=0\/D+2*e=8*((D+2*e)/8):=Q1 de
  have wr:a+2*g-w-r<=n\/2*g-r-i<=2*n:=Q1 nv
  have U:e<=1:=Q2 en eu
  have ws:g=32*(g/32):=Q2 ge gd
  have L:i<=1:=Q3 ii vn iv
  have wt:n-1<=D:=Q2 dn np
  have E:r=e+2*((r-e)/2):=Q0 er rn en eu
  have y:u=0:=Q1 un
  have s:u=z+k-r+w:=Q1 ord
  have m:z+a+2*g-w-r-e-1<=D+u:=Q1 ds
  have wH:z=0:=Q1 zz
  obtain o|f:=wr
  ·linarith only[o,h0,V,U,L,wt,y,s,B,W,A,F,t]
  ·obtain h|c:=h8
   ·linarith only[f,h,h2,L,wt,y,s,wH,B,A,F,t]
   ·have wo:e<=0\/1<=e:=Q1 i
    obtain d|j:=wo
    ·linarith only[f,d,V,L,wt,y,s,m,B,W,A,F,t]
    ·have wD:((D+2*e)/8)<=2\/3<=((D+2*e)/8):=Q1 i
     obtain K|P:=wD
     ·linarith only[f,c,j,K,L,wt,y,s,wH,B,A,F,t]
     ·have wE:(g/32)<=1\/2<=(g/32):=Q1 i
      obtain l|x:=wE
      ·have wF:((r-e)/2)<=11\/12<=((r-e)/2):=Q1 i
       obtain Q|R:=wF
       ·have wq:((D+2*e)/8)<=3\/4<=((D+2*e)/8):=Q1 i
        obtain p|C:=wq
        ·linarith only[c,Q,p,V,U,L,E,y,s,m,B,W,F,t]
        ·have wG:((r-e)/2)<=8\/9<=((r-e)/2):=Q1 i
         obtain S|T:=wG
         ·have wk:((D+2*e)/8)<=4\/5<=((D+2*e)/8):=Q1 i
          obtain G|H:=wk
          ·linarith only[G,c,S,V,U,L,E,y,s,m,B,W,F,t]
          ·have wl:((r-e)/2)<=6\/7<=((r-e)/2):=Q1 i
           obtain I|J:=wl
           ·have wB:((D+2*e)/8)<=5\/6<=((D+2*e)/8):=Q1 i
            obtain wa|wb:=wB
            ·linarith only[I,wa,c,V,U,L,E,y,s,m,B,W,F,t]
            ·linarith only[wb,c,V,U,L,y,s,m,B,W,A,F,t]
           ·linarith only[H,J,c,l,U,ws,E,y,s,wH,B,A,t]
         ·linarith only[c,l,C,T,U,ws,E,y,s,wH,B,A,t]
       ·linarith only[c,P,l,R,U,ws,E,y,s,wH,B,A,t]
      ·linarith only[x,h0,V,U,ws,L,y,s,m,B,W,A,t]
 ·have h0:-1<=D:=Q0 tw lo en eu
  have V:0<=a:=Q1 an
  have h2:0<=e:=Q2 en eu
  have B:0<=v:=Q3 ii vn iv
  have W:0<=z:=Q1 zn
  have A:157*k+159*r-2*e+69*w-298*g+88*i+157*D <=-1:=Q1 wI
  have F:32<=g:=Q2 ge gd
  have t:4*v-3*i<=2*k-w:=Q3 bn so vn
  have h8:8*((e+u)/8)-2*e-u<=D:=Q0 tw lo en eu
  have h9:8*((e+u)/8)<=e+u:=Q1 tw
  have E:e+u<=8*((e+u)/8)+1:=Q1 tw
  have s:e<=1:=Q2 en eu
  have m:g=32*(g/32):=Q2 ge gd
  have M:i<=1:=Q3 ii vn iv
  have N:r=e+2*((r-e)/2):=Q0 er rn en eu
  have wg:u+2*e-8*((e+u)/8)-2<=D:=Q0 tw lo en eu
  have q:u=z+k-r+w:=Q1 ord
  have O:w=2*g+a-r:=Q1 wm
  have wL:w<=2*r+i-4*v:=Q1 wv
  have wh:z=0:=Q1 zz
  have wC:((e+u)/8)<=5\/6<=((e+u)/8):=Q1 i
  obtain o|f:=wC
  ·have wn:((r-e)/2)<=10\/11<=((r-e)/2):=Q1 i
   obtain h|c:=wn
   ·linarith only[o,h,V,E,s,M,N,B,q,O,W,F,t]
   ·have wo:(g/32)<=1\/2<=(g/32):=Q1 i
    obtain d|j:=wo
    ·have wD:((e+u)/8)<=4\/5<=((e+u)/8):=Q1 i
     obtain K|P:=wD
     ·have wE:e<=0\/1<=e:=Q1 i
      obtain l|x:=wE
      ·have wF:((r-e)/2)<=12\/13<=((r-e)/2):=Q1 i
       obtain Q|R:=wF
       ·linarith only[K,l,Q,V,E,M,N,B,q,O,W,F,t]
       ·have wq:((e+u)/8)<=3\/4<=((e+u)/8):=Q1 i
        obtain p|C:=wq
        ·have wG:((r-e)/2)<=13\/14<=((r-e)/2):=Q1 i
         obtain S|T:=wG
         ·linarith only[l,p,S,V,E,M,N,B,q,O,W,F,t]
         ·have wk:w<=36\/37<=w:=Q1 i
          obtain G|H:=wk
          ·have wl:i<=0\/1<=i:=Q1 i
           obtain I|J:=wl
           ·linarith only[I,p,h0,V,h2,B,wg,q,O,W,A,F,t]
           ·have wB:((e+u)/8)<=2\/3<=((e+u)/8):=Q1 i
            obtain wa|wb:=wB
            ·have wM:((r-e)/2)<=15\/16<=((r-e)/2):=Q1 i
             obtain ww|wx:=wM
             ·linarith only[wa,ww,l,V,E,M,N,B,q,O,W,F,t]
             ·have wN:((e+u)/8)<=1\/2<=((e+u)/8):=Q1 i
              obtain wj|wy:=wN
              ·have wO:((r-e)/2)<=17\/18<=((r-e)/2):=Q1 i
               obtain wz|wA:=wO
               ·linarith only[wj,wz,l,V,E,M,N,B,q,O,W,F,t]
               ·linarith only[wj,wA,h0,V,h2,E,M,N,B,q,O,W,A,t]
              ·linarith only[wx,wy,d,h0,h2,m,N,B,q,wh,A,t,h9]
            ·linarith only[G,J,wb,d,T,m,N,q,wh,A,h8]
          ·linarith only[H,d,p,E,m,M,B,q,W,A,t,h8]
        ·linarith only[d,R,C,E,m,N,B,q,wh,A,t,h8]
      ·have wF:((e+u)/8)<=3\/4<=((e+u)/8):=Q1 i
       obtain Q|R:=wF
       ·have wq:((r-e)/2)<=13\/14<=((r-e)/2):=Q1 i
        obtain p|C:=wq
        ·linarith only[Q,p,V,s,M,N,B,wg,q,O,W,A,F,t]
        ·have wG:((e+u)/8)<=2\/3<=((e+u)/8):=Q1 i
         obtain S|T:=wG
         ·have wk:((r-e)/2)<=15\/16<=((r-e)/2):=Q1 i
          obtain G|H:=wk
          ·linarith only[G,S,V,s,M,N,B,wg,q,O,W,A,F,t]
          ·have wl:((e+u)/8)<=1\/2<=((e+u)/8):=Q1 i
           obtain I|J:=wl
           ·linarith only[I,x,V,M,B,wg,q,O,W,A,F,t,h9]
           ·linarith only[H,J,d,x,m,N,B,wg,q,wh,A,t,h9]
         ·linarith only[d,x,C,T,m,N,B,wg,q,wh,A,t,h9]
       ·have wq:((r-e)/2)<=12\/13<=((r-e)/2):=Q1 i
        obtain p|C:=wq
        ·linarith only[K,p,V,s,M,N,B,wg,q,O,W,A,F,t]
        ·linarith only[d,x,R,C,m,N,B,wg,q,wh,A,t,h9]
     ·linarith only[c,d,P,h0,h2,m,N,B,q,wh,A,t,h8]
    ·linarith only[o,j,V,h2,m,M,B,wg,q,O,W,A,t,h9]
  ·have wn:((e+u)/8)<=10\/11<=((e+u)/8):=Q1 i
   obtain h|c:=wn
   ·have wo:(g/32)<=1\/2<=(g/32):=Q1 i
    obtain d|j:=wo
    ·linarith only[f,d,h0,V,s,m,M,B,q,O,wL,wh,A,h9]
    ·linarith only[h,j,h0,V,h2,E,m,M,B,q,O,W,A,t]
   ·have wo:(g/32)<=2\/3<=(g/32):=Q1 i
    obtain d|j:=wo
    ·linarith only[c,d,h0,V,s,m,M,B,q,O,wL,wh,A,h9]
    ·linarith only[j,h0,V,s,m,M,B,O,wL,A,t]
