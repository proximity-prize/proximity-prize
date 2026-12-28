import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxRecDepth 9000
set_option maxHeartbeats 9393000 in
theorem uBgb {k l s a d o Z i b t R H T g e m C W:ℤ}
  (n:0 ≤ i-b)
  (p:0 ≤ -i+e)
  (x:0≤1-e)
  (r:0≤H)
  (L:0≤1-i-H)
  (d2:0 ≤ -2*d+o)
  (w:0≤1+2*d-o)
  (P:0≤g)
  (Q:0≤a)
  (b1:0 ≤ -a-2*d+3*o+i)
  (a0:0≤Z)
  (a9:0≤1-Z)
  (b5:0≤a-Z)
  (c8:0 ≤ m)
  (a7:0≤2*o+4*g-m)
  (M:0≤k+2*i-m)
  (f3:0 ≤ s)
  (h:0≤t)
  (a8:0≤k+3*i+T)
  (V:0≤1+4*R-e+C)
  (A:0≤1+4*T+C)
  (j:0 ≤ -l+2*s-o)
  (F:0≤2*a+2*i+4*R+m)
  (f1:0≤k+2*i)
  (c3:0≤1+2*d+i)
  (f2:0≤a+i+2*R+m)
  (c9:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (D:0 ≤ -k+2*a-4*H+2*W)
  (U:0≤k-2*a+4*H-2*W)
  (c0:0≤9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (f4:0≤17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (c4:0≤7*k-2*l-5*s+2*a-2*Z+24*i-8*b+R)
  (a2:0≤17*k-l-20*s+5*a+10*d-3*o-3*Z+56*i-8*b+t+2*R+4*H)
  (b0:0 ≤ -s∨0≤l-2*s+o)
  (f:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (a3:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (K:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (O:0≤2*a+2*i+4*R-m∨0≤a-o+i+2*R-2*g+m)
  (E:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (q:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (b2:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (u:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (N:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (d8:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (c:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (B:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (y:0 ≤ -b∨0≤a-m∨0≤k+Z-m)
  (a1:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (d3:0 ≤ -l-o-2*t-2*R∨0 ≤ -l-o-2*T-2*g)
  (c5:0 ≤ -g∨0 ≤ -t)
  (I:0 ≤ -R+T∨0 ≤ -8+R-T)
  (d9:0≤t-g∨0 ≤ -4-t+g)
  (z:0 ≤ -2-W∨0≤W)
  (b7:0 ≤ -4-k-2*Z∨0≤k+2*Z)
  (J:0 ≤ -2-k∨0≤k)
  (c7:0 ≤ -l+o∨0 ≤ -2+l-o)
  (v:0 ≤ -i∨0 ≤ -1+i)
  (b3:0 ≤ -b∨0 ≤ -1+b)
  (G:0 ≤ -1-d∨0≤d)
  (a6:0 ≤ -1-o∨0≤o)
  (b8:0 ≤ -1-R∨0≤R)
  (c1:0≤2*R-W∨0 ≤ -4-2*R+W)
  (S:0 ≤ -s∨0 ≤ -1+s)
  (e0:0 ≤ -8*s+R-T∨0 ≤ -8+8*s-R+T)
  (d0:0≤4+a-i+e-m∨0 ≤ -6-a+i-e+m)
  (e1:0 ≤ -8-6*t-2*R+2*T+6*g∨0≤6*t+2*R-2*T-6*g)
  (b4:0 ≤ -2-2*o-W∨0≤2*o+W)
  (e2:0 ≤ -W∨0 ≤ -2+W)
  (a5:0≤d-o∨0 ≤ -1-d+o)
  (d4:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (d5:0 ≤ -a∨0 ≤ -1+a)
  (e3:0 ≤ -4*o+t-g∨0 ≤ -4+4*o-t+g)
  (a4:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (e4:0 ≤ -d∨0 ≤ -1+d)
  (e5:0 ≤ -8-8*i+R-T∨0≤8*i-R+T)
  (d1:0≤6+a-i+e-m∨0 ≤ -8-a+i-e+m)
  (c6:0 ≤ -2*R-W∨0 ≤ -4+2*R+W)
  (b9:0 ≤ -i+b∨0 ≤ -1+i-b)
  (b6:0 ≤ -2-2*b-W∨0≤2*b+W)
  (e6:0 ≤ -d+b∨0 ≤ -1+d-b)
  (c2:0 ≤ -k-2*b∨0 ≤ -2+k+2*b)
  (e7:0 ≤ -8-R+T∨0≤R-T)
  (e8:0 ≤ -4*s+2*R-4*T-W∨0 ≤ -4+4*s-2*R+4*T+W)
  (e9:0 ≤ -4-k-2*Z-4*R∨0≤k+2*Z+4*R)
  (d6:0≤2*t-2*g∨0 ≤ -8-2*t+2*g)
  (d7:0 ≤ -9*R+T∨0 ≤ -8+9*R-T)
  (f0:0 ≤ -4*b-2*R-W∨0 ≤ -4+4*b+2*R+W) :
    0≤22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H:=by
 by_contra! hneg
 have hc:22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+t+4*R+4*H ≤ -1:=by clear * - hneg; omega
 obtain a6|a6:=a6
 ·rcases q with q|q|q
  ·linarith only[p,Q,b1,c3,q,a6]
  ·linarith only[c8,a7,q.1,a6]
  {rcases z with z|z;{linarith only[p,x,r,w,b1,c8,M,D,z,a6]};{rcases S with S|S;{linarith only[hc,n,L,Q,b1,M,h,j,F,c3,U,z,a6,S]};{obtain b2|b2|b2:=b2;{rcases c with c|c|c;{linarith only[c,S]};{linarith only[hc,L,b1,M,h,j,F,c3,U,b2,c,z,a6,S]};{rcases I with I|I;{linarith only[hc,L,w,b1,M,h,j,F,U,q.1,b2,c,I,z,a6,S]};{rcases f with f|f|f;{linarith only[hc,L,Q,h,A,j,c3,U,f,q.1,b2,c,I,z,a6,S]};{obtain d9|d9:=d9;{linarith only[hc,p,x,r,Q,a7,a8,A,j,F,c3,f,b2,c,I,d9,a6]};{obtain e1|e1:=e1;{linarith only[hc,p,x,r,w,Q,a7,M,h,a8,j,F,b2,c,e1]};{obtain c5|c5:=c5;{linarith only[h,c5,d9]};{linarith only[hc,p,r,w,Q,a7,M,a8,A,j,f,b2,c,c5,a6,e1]}}}};{linarith only[hc,L,Q,a0,a7,M,a8,A,j,c3,U,c0,a2,f,b2,c,I,z]}}}};{linarith only[r,L,w,b1,b2,a6]};{rcases c with c|c|c;{linarith only[c,S]};{linarith only[hc,n,L,w,b1,h,j,F,U,b2,c,z,a6,S]};{rcases f with f|f|f;{linarith only[hc,n,L,w,Q,a7,h,A,j,f2,U,f,q.1,c,z,S]};{rcases y with y|y|y;{linarith only[hc,p,r,L,Q,a7,h,A,j,F,c3,f,b2,c,y,a6]};{linarith only[hc,n,p,L,h,A,j,F,c3,U,f,q.1,q.2,c,y,z,a6,S]};{linarith only[hc,n,p,r,w,b1,b5,a7,h,A,j,F,c3,f,c,y,a6]}};{linarith only[hc,n,r,L,h,A,j,F,c3,U,f,q.1,q.2,b2,c,z,S]}}}}}}
 ·rcases v with v|v
  {obtain b8|b8:=b8;{rcases c with c|c|c;{linarith only[hc,n,w,a0,M,j,F,f2,c9,a2,c,v,b8]};{linarith only[hc,n,L,w,a0,M,h,j,F,c9,a2,c,v,b8]};{rcases I with I|I;{linarith only[hc,n,w,P,a0,M,a8,j,F,c9,a2,c,I,v,b8]};{rcases G with G|G;{linarith only[w,G,a6]};{rcases K with K|K;{linarith only[hc,n,w,P,Q,a0,M,a8,j,F,a2,K,c,I,v]};{rcases O with O|O;{rcases B with B|B;{linarith only[hc,n,a0,M,a8,j,c9,a2,K,O,B,I,v,G,b8]};{linarith only[hc,n,p,w,a0,M,a8,j,c9,a2,K,O,B,I,v,b8]}};{rcases B with B|B;{linarith only[hc,n,Q,a0,M,j,c9,c4,a2,K,B,v,G]};{linarith only[hc,n,p,w,Q,a0,M,j,c9,a2,O,B,v,G]}}}}}}};{rcases G with G|G;{linarith only[w,G,a6]};{obtain e3|e3:=e3;{linarith only[hc,n,w,P,Q,a0,j,f1,c9,c0,v,G,b8,e3]};{obtain d3|d3:=d3;{obtain e2|e2:=e2;{linarith only[hc,n,r,w,a0,f3,h,f1,D,a2,d3,v,b8,e2]};{linarith only[hc,n,w,Q,a0,h,f1,U,a2,d3,v,G,b8,e2]}};{obtain c1|c1:=c1;{linarith only[hc,n,r,w,P,Q,a0,a8,j,D,a2,d3,v,b8,c1,e3]};{linarith only[hc,n,L,w,Q,a0,j,U,c0,a2,v,b8,c1]}}}}}}
  ·rcases G with G|G
   ·linarith only[w,G,a6]
   ·rcases z with z|z
    ·obtain b7|b7:=b7
     ·linarith only[p,x,a0,c8,M,b7]
     ·rcases q with q|q|q
      ·linarith only[p,q,v]
      ·obtain b3|b3:=b3
       ·linarith only[hc,p,x,r,a0,M,j,F,D,c0,a2,q.2,z,b7,b3]
       ·rcases S with S|S
        ·linarith only[hc,n,p,x,r,M,h,j,F,f1,D,q.2,z,a6,S]
        ·obtain a5|a5:=a5
         ·linarith only[hc,p,x,r,d2,b1,h,j,D,c4,z,b7,b3,S,a5]
         ·rcases c with c|c|c
          ·linarith only[c,S]
          {rcases N with N|N|N|N|N;{linarith only[N,b3]};{linarith only[r,b5,D,N,z,b7]};{obtain b6|b6:=b6;{obtain c2|c2:=c2;{obtain a3|a3:=a3;{obtain a1|a1:=a1;{linarith only[p,x,L,M,V,D,a3,a1,b3,b6,c2]};{linarith only[hc,p,x,P,b1,M,h,V,j,D,c4,a3,q.2,a1,b7,b3,b6,c2]}};{linarith only[p,x,M,h,V,a3,c,b3,S,c2]}};{obtain b4|b4:=b4;{linarith only[n,p,x,r,b1,D,q.2,b4,c2]};{rcases f with f|f|f;{linarith only[hc,n,p,x,r,h,V,j,D,f,q.2,c,a5,b6,c2]};{rcases O with O|O;{linarith only[hc,n,p,x,M,h,V,j,U,f,O,q.2,c,b4,c2]};{linarith only[hc,n,p,x,L,P,M,h,j,U,O,q.2,c,b4,a5,c2]}};{linarith only[hc,n,p,L,d2,M,h,V,j,U,f,c,v,b4,b6,c2]}}}};{linarith only[hc,n,L,M,h,j,F,U,q.2,N,c,v,a5,b6]}};{rcases J with J|J;{linarith only[N,J]};{obtain b6|b6:=b6;{obtain b4|b4:=b4;{linarith only[p,x,r,b1,D,q.2,J,b4]};{rcases O with O|O;{rcases f with f|f|f;{linarith only[hc,n,p,r,h,V,j,D,f,q.2,c,J,v,b4,b6]};{linarith only[hc,n,p,M,h,V,j,U,f,O,q.2,c,J,v,b4]};{linarith only[hc,n,p,L,M,h,V,j,U,f,O,q.2,c,J,v,b4]}};{linarith only[hc,n,L,P,M,h,j,U,O,q.2,c,J,v,b4,b6]}}};{linarith only[hc,n,L,M,h,j,F,U,q.2,c,J,v,a5,b6]}}};{linarith only[h,N,c,S]}}
          ·obtain e0|e0:=e0
           ·linarith only[hc,n,p,x,r,P,h,a8,j,D,q.2,c,z,S,e0,a5]
           ·obtain a1|a1:=a1
            {obtain e7|e7:=e7;{linarith only[hc,n,p,x,r,P,b1,M,h,a8,j,F,q.2,c,e0,e7]};{obtain a3|a3:=a3;{obtain c1|c1:=c1;{rcases N with N|N|N|N|N;{linarith only[N,b3]};{linarith only[r,b5,D,N,z,b7]};{rcases J with J|J;{linarith only[r,L,a8,N,a1,J,e7]};{rcases u with u|u|u;{linarith only[u,b3]};{linarith only[hc,n,r,P,h,A,j,F,a3,q.2,u,c,J,v,a5]};{linarith only[hc,n,r,L,P,h,A,j,D,a3,q.2,u,c,J,c1,a5]}}};{rcases J with J|J;{linarith only[N,J]};{rcases u with u|u|u;{linarith only[u,b3]};{linarith only[hc,n,r,P,h,A,j,F,a3,q.2,u,c,J,v,a5]};{linarith only[hc,n,r,L,P,h,A,j,D,a3,q.2,u,c,J,c1,a5]}}};{linarith only[D,N,a1,z]}};{linarith only[hc,n,r,L,P,M,h,A,j,F,U,a3,q.2,c,c1,a5]}};{rcases u with u|u|u;{linarith only[u,b3]};{linarith only[p,x,V,D,a3,u,a1,z]};{rcases E with E|E;{rcases B with B|B;{linarith only[hc,n,p,x,r,P,h,A,j,D,a3,E,q.2,u,c,B,z,a5]};{linarith only[hc,n,p,x,r,P,h,A,j,D,a3,E,q.2,u,c,B,z,a5]}};{rcases B with B|B;{linarith only[hc,n,p,x,r,a7,h,A,j,a3,E.2,q.2,u,c,B,a5]};{linarith only[hc,n,p,x,r,P,h,A,j,D,a3,E.2,q.2,u,c,B,z,a5]}}}}}}
            {obtain b0|b0:=b0;{linarith only[b0,S]};{rcases K with K|K;{linarith only[hc,n,L,P,M,h,F,D,b0,K,q.2,a1,z,v,a5]};{rcases u with u|u|u;{linarith only[u,b3]};{linarith only[hc,n,L,P,h,F,D,b0,K,q.2,u,a1,z,v,a5]};{rcases I with I|I;{linarith only[hc,n,p,x,L,P,h,j,F,K,q.2,u,c,a1,I,a5]};{rcases y with y|y|y;{linarith only[y,b3]};{linarith only[hc,n,p,x,r,P,a7,h,a8,b0,K,q.2,u,y,I,a5]};{rcases f with f|f|f;{linarith only[hc,n,L,P,h,A,j,c4,f,K,q.2,c,y,a1,I,v,a5]};{rcases E with E|E;{linarith only[hc,n,p,x,r,P,h,A,D,c4,b0,f,K,E,q.2,u,y,I,z]};{rcases B with B|B;{linarith only[hc,n,p,x,r,d2,a9,h,a8,j,f4,K,E.2,q.1,B,y,I]};{linarith only[hc,n,p,r,P,a9,h,a8,D,b0,K,E.2,q.2,B,y,I,z,v]}}};{linarith only[hc,n,p,x,r,P,h,A,j,c4,f,q.2,c,y,a1,I,b7,a5]}}}}}}}
      ·obtain b9|b9:=b9
       ·obtain a1|a1:=a1
        ·rcases N with N|N|N|N|N
         ·linarith only[N,v,b9]
         ·linarith only[r,b5,D,N,z,b7]
         ·rcases S with S|S
          ·linarith only[hc,n,p,x,r,w,c8,M,h,j,F,N,G,S]
          ·rcases u with u|u|u
           ·linarith only[u,v,b9]
           {obtain a3|a3:=a3;{rcases J with J|J;{linarith only[p,L,V,a3,u,N,a1,J,v]};{rcases c with c|c|c;{linarith only[c,S]};{linarith only[hc,n,p,r,w,h,V,j,a3,u,c,J,v,G,S]};{linarith only[hc,n,p,r,w,h,V,A,j,a3,q.1,u,c,J,v,G,S]}}};{linarith only[p,x,V,D,a3,u,a1,z]}}
           {rcases K with K|K;{rcases J with J|J;{linarith only[p,x,c8,u,J]};{obtain c7|c7:=c7;{rcases c with c|c|c;{linarith only[c,S]};{rcases f with f|f|f;{linarith only[hc,n,p,r,w,h,V,j,F,f,u,c,J,c7,v]};{linarith only[hc,n,p,x,r,w,h,V,j,F,f,u,c,J,c7]};{linarith only[hc,n,p,r,w,h,V,j,f,u,c,a1,J,c7,v]}};{rcases f with f|f|f;{linarith only[hc,n,p,r,w,h,V,A,j,f,q.1,N,c,J,v,G]};{linarith only[hc,n,p,x,r,w,h,A,j,F,D,f,q.1,u,N,c,z,c7]};{linarith only[hc,n,p,r,w,h,V,A,j,f,K,q.1,u,c,J,c7,v]}}};{linarith only[p,x,K,q.2,c7,G]}}};{rcases c with c|c|c;{linarith only[c,S]};{linarith only[hc,n,p,x,r,w,a0,h,F,a2,K,q.1,u,N,c,G]};{rcases f with f|f|f;{linarith only[hc,n,p,x,r,w,c8,h,A,F,f,K,q.1,u,N,c,G]};{rcases y with y|y|y;{linarith only[y,v,b9]};{linarith only[hc,n,p,x,r,w,h,A,F,f,K,q.1,u,c,y,G]};{obtain a4|a4:=a4;{linarith only[hc,n,r,w,a9,a7,h,A,j,F,D,f,K,q.1,c,y,z,v,a4]};{rcases I with I|I;{linarith only[hc,n,p,x,r,w,P,a7,h,j,F,D,u,c,I,z,a4]};{rcases E with E|E;{linarith only[hc,n,p,x,r,w,h,A,F,D,f,K,E,q.1,u,c,z,a4]};{rcases B with B|B;{linarith only[hc,n,p,x,r,w,h,A,j,D,c4,f,E.2,u,c,B,y,I,z]};{linarith only[hc,n,p,x,r,w,h,A,j,D,f,E.2,q.1,u,c,B,I,z]}}}}}};{linarith only[hc,n,p,x,r,b1,h,V,A,j,f,K,q.1,q.2,u,c,G]}}}}
         {rcases J with J|J;{linarith only[N,J]};{rcases u with u|u|u;{linarith only[u,v,b9]};{rcases K with K|K;{rcases f with f|f|f;{rcases c with c|c|c;{linarith only[hc,n,p,r,w,Q,h,V,j,f,c,J,v,G]};{linarith only[hc,n,p,r,w,Q,h,V,j,f,c,J,v,G]};{linarith only[hc,n,p,r,w,Q,h,V,A,j,f,q.1,c,J,v,G]}};{linarith only[p,x,V,D,f,u,a1,z]};{linarith only[hc,n,p,L,a0,h,V,D,a2,f,K,q.2,u,a1,z,v,G]}};{linarith only[hc,n,p,x,r,w,a0,h,F,D,a2,K,q.1,u,z,J,G]}};{rcases c with c|c|c;{linarith only[hc,n,r,w,Q,h,j,F,u,c,J,v,G]};{rcases K with K|K;{rcases f with f|f|f;{linarith only[hc,n,p,r,w,h,V,j,D,f,c,z,J,v,G]};{linarith only[hc,n,p,x,r,w,h,V,j,F,f,K,u,c,J]};{linarith only[hc,n,p,r,h,V,j,D,f,K,u,c,z,J,v,G]}};{linarith only[hc,n,p,x,r,w,h,F,D,K,q.1,u,c,z,J,G]}};{rcases f with f|f|f;{linarith only[hc,n,r,w,h,A,j,F,f,q.1,u,c,J,v,G]};{rcases y with y|y|y;{linarith only[y,v,b9]};{linarith only[hc,n,p,x,r,w,h,A,j,F,f,q.1,u,c,y,G]};{obtain a4|a4:=a4;{linarith only[hc,n,p,r,w,a9,a7,h,A,j,F,D,f,q.1,c,y,z,v,a4]};{rcases I with I|I;{linarith only[hc,n,p,x,r,w,a7,h,j,F,D,q.1,u,c,I,z,a4]};{rcases E with E|E;{linarith only[hc,n,p,x,r,w,h,A,j,D,f,E,q.1,u,c,I,z,a4]};{rcases B with B|B;{linarith only[hc,n,p,x,r,w,h,A,j,D,c4,f,E.2,u,c,B,y,I,z]};{linarith only[hc,n,p,x,r,w,h,A,j,D,f,E.2,u,c,B,I,z,a4]}}}}}};{linarith only[hc,n,p,x,r,b1,h,V,A,j,f,q.1,u,c,J,G]}}}}}
         ·linarith only[D,N,a1,z]
        {obtain b0|b0:=b0;{linarith only[hc,n,L,Q,a7,h,j,F,b0,q.1,q.2,a1,v,G]};{rcases K with K|K;{linarith only[hc,n,L,M,h,F,D,b0,K,q.1,q.2,a1,z,v,G]};{rcases u with u|u|u;{linarith only[u,v,b9]};{linarith only[hc,n,L,h,F,D,b0,K,q.1,q.2,u,a1,z,v,G]};{rcases c with c|c|c;{linarith only[hc,n,L,c8,h,j,f2,D,q.1,q.2,u,c,a1,z,G]};{linarith only[hc,n,p,x,r,w,h,F,D,b0,K,q.1,u,c,z,G]};{rcases y with y|y|y;{linarith only[y,v,b9]};{linarith only[hc,n,p,x,r,w,h,F,b0,K,q.1,u,y,G]};{obtain a4|a4:=a4;{linarith only[hc,n,p,x,r,w,a7,h,F,D,b0,K,q.1,u,z,a4]};{rcases I with I|I;{linarith only[hc,n,p,x,r,w,P,a7,h,j,F,D,u,c,I,z,a4]};{rcases f with f|f|f;{linarith only[hc,n,p,x,r,w,P,h,A,j,D,f,u,c,I,z,G,a4]};{rcases E with E|E;{linarith only[hc,n,p,x,r,w,h,A,j,F,D,f,E,q.1,u,c,z,a4]};{rcases B with B|B;{linarith only[hc,n,p,x,r,w,h,A,j,D,c4,f,E.2,u,c,B,y,I,z]};{linarith only[hc,n,p,x,r,w,h,A,j,D,f,E.2,q.1,u,c,B,I,z]}}};{linarith only[hc,n,p,x,r,w,b1,a7,h,A,j,D,f,u,c,I,z,a4]}}}}}}}}}
       {rcases O with O|O;{linarith only[hc,p,x,r,w,a0,c8,j,D,c0,a2,O,z,b7,b9]};{linarith only[hc,p,x,r,a0,M,j,D,c0,a2,O,q.1,z,b7,G,b9]}}
    ·rcases c with c|c|c
     ·linarith only[hc,n,L,w,Q,M,h,j,F,U,c,z,v,G]
     ·linarith only[hc,n,L,w,Q,M,h,j,F,U,c,z,v,G]
     ·rcases f with f|f|f
      ·linarith only[hc,n,p,L,w,P,Q,h,V,A,j,U,f,c,z,v,G]
      ·obtain d8|d8:=d8
       ·linarith only[hc,n,x,L,w,P,Q,h,A,j,F,U,f,d8,c,z,v,G]
       ·rcases I with I|I
        ·linarith only[hc,n,L,w,P,Q,M,h,j,F,U,c,I,z,v,G]
        ·rcases y with y|y|y
         {obtain d1|d1:=d1;{linarith only[hc,x,r,L,w,Q,a0,a8,A,j,c0,a2,f,y,I,d1]};{obtain d7|d7:=d7;{rcases q with q|q|q;{linarith only[p,q,v]};{rcases B with B|B;{linarith only[hc,p,x,L,d2,a0,a7,M,j,c0,a2,q.1,B,y,I,d1,d7]};{linarith only[hc,p,x,L,d2,a0,M,j,c0,a2,q.1,B,y,I,d1,d7]}};{obtain c6|c6:=c6;{obtain d6|d6:=d6;{obtain c5|c5:=c5;{linarith only[q.1,c5]};{linarith only[q.1,c5,d6]}};{obtain e5|e5:=e5;{rcases E with E|E;{linarith only[hc,p,x,L,w,Q,a0,a8,A,j,F,a2,f,E,c,y,e5,d6]};{rcases B with B|B;{linarith only[hc,p,r,a0,h,a8,A,j,a2,f,E.2,q.2,c,B,y,v,G]};{obtain d5|d5:=d5;{obtain e4|e4:=e4;{obtain e9|e9:=e9;{linarith only[p,x,a0,M,E.1,q.2,B,G,d5,e9]};{linarith only[hc,p,r,w,Q,b5,M,h,A,j,f,E.2,c,y,v,e4,e9]}};{linarith only[p,x,r,M,D,E.1,q.2,B,d5,e4,c6]}};{linarith only[hc,p,r,w,h,a8,A,j,f,E.2,c,B,y,v,G,d5]}}}};{linarith only[hc,p,x,r,w,Q,M,h,a8,j,F,c,y,G,e5,d6]}}};{linarith only[hc,L,w,Q,a0,j,U,c0,a2,y,v,c6]}}};{linarith only[hc,p,x,L,w,Q,a0,M,A,j,c0,a2,f,y,d1,d7]}}}
         ·linarith only[p,d8,y]
         {rcases q with q|q|q;{linarith only[p,q,v]};{obtain a4|a4:=a4;{linarith only[hc,n,x,P,a9,b5,h,A,j,U,c4,f,q.2,c,y,I,z,a4]};{rcases E with E|E;{rcases O with O|O;{linarith only[hc,n,p,r,P,a9,b5,h,A,j,f,O,E,q.2,c,y,I,v]};{linarith only[hc,n,p,r,P,a9,b5,h,A,j,f,O,E,q.2,c,y,I,v]}};{rcases B with B|B;{linarith only[p,d2,E.2,q.1,B,v,a4]};{linarith only[hc,n,p,r,a9,b5,h,A,j,f,E.2,q.1,q.2,c,B,y,I,v]}}}};{obtain d0|d0:=d0;{linarith only[hc,n,x,r,w,a9,a7,h,A,j,f,q.1,c,y,I,v,G,d0]};{rcases O with O|O;{rcases E with E|E;{linarith only[hc,n,p,r,w,a9,b5,h,A,j,f,O,E,q.1,c,y,v,d0]};{linarith only[hc,n,p,r,w,a9,b5,h,A,j,f,O,E.2,q.1,c,y,v,d0]}};{rcases E with E|E;{linarith only[hc,n,p,r,w,a9,b5,h,A,j,f,O,E,q.1,c,y,v,d0]};{rcases B with B|B;{obtain e8|e8:=e8;{linarith only[hc,n,p,r,a9,h,A,j,D,f,E.2,q.2,c,B,y,v,G,e8]};{linarith only[hc,n,p,a9,h,A,j,F,U,f,E.2,c,B,y,v,e8]}};{obtain c6|c6:=c6;{obtain d4|d4:=d4;{obtain e6|e6:=e6;{obtain f0|f0:=f0;{linarith only[hc,p,r,a9,h,A,j,D,f,O,q.2,c,B,y,v,G,d4,f0]};{linarith only[hc,n,p,L,w,b5,h,A,j,U,f,E.2,c,B,y,v,e6,f0]}};{linarith only[hc,p,r,a9,h,A,j,D,f,O,q.2,c,B,y,v,d4,c6,e6]}};{linarith only[hc,n,p,r,w,a9,h,A,j,f,E.2,c,B,y,v,G,d4]}};{linarith only[hc,n,p,r,w,a9,b5,h,A,j,U,f,E.2,c,B,y,v,c6]}}}}}}}
      ·linarith only[hc,n,L,Q,a7,M,h,A,j,F,U,f,c,z,v,a6]
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end

section
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxRecDepth 9000
set_option maxHeartbeats 9067500 in
theorem uBgh {k l s a d o Z i b t R H T v g e m C W:ℤ}
  (a1:0 ≤ i)
  (d9:0≤b)
  (n:0 ≤ i-b)
  (f:0 ≤ -i+e)
  (J:0≤1-e)
  (b8:0≤H)
  (a4:0≤1-i-H)
  (a8:0 ≤ -2*d+o)
  (y:0≤1+2*d-o)
  (V:0≤g)
  (Q:0≤a)
  (G:0 ≤ -a-2*d+3*o+i)
  (c:0≤Z)
  (b9:0 ≤ m)
  (U:0≤2*o+4*g-m)
  (E:0≤k+2*i-m)
  (u:0≤t)
  (z:0≤k+3*i+T)
  (c0:0≤1+4*R-e+C)
  (F:0≤1+4*T+C)
  (p:0 ≤ -l+2*s-o)
  (b0:0≤2*a+2*i+4*R+m)
  (d4:0≤k+2*i)
  (e0:0≤1+2*d+i)
  (a3:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (e1:0 ≤ -k+2*a-4*H+2*W)
  (d3:0≤k-2*a+4*H-2*W)
  (L:0≤k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (a5:0≤7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (N:0≤1+t+v-g)
  (a7:0 ≤ -s∨0≤l-2*s+o)
  (a0:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (q:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (D:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (x:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (w:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (S:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (h:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (c3:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (P:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (j:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (r:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (B:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (b2:0≤l+o+2*T+2*g∨0 ≤ -2*t-2*R+2*T+2*g)
  (b4:0≤k-2*a-4*R+4*H∨0≤k+l-o+4*H-2*g)
  (b5:0 ≤ -g∨0 ≤ -t)
  (c8:0 ≤ -2-v∨0≤v)
  (K:0 ≤ -s∨0 ≤ -1+s)
  (A:0 ≤ -1+t-g∨0 ≤ -1-t+g∨0≤t+v-g)
  (O:0 ≤ -1-d∨0≤d)
  (b3:0 ≤ -o∨0 ≤ -1+o)
  (b6:0 ≤ -s+d∨0 ≤ -1+s-d)
  (a9:0 ≤ -R+T∨0 ≤ -4+R-T)
  (a2:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (c1:0 ≤ -2-k∨0≤k)
  (c7:0 ≤ -g∨0 ≤ -1+g)
  (c2:0 ≤ -k∨0 ≤ -2+k)
  (M:0 ≤ -d∨0 ≤ -1+d)
  (a6:0 ≤ -i∨0 ≤ -1+i)
  (c5:0 ≤ -m∨0 ≤ -1+m)
  (c6:0 ≤ -b∨0 ≤ -1+b)
  (d5:0 ≤ -2+k-2*i∨0 ≤ -k+2*i)
  (c9:0 ≤ -k-2*i∨0 ≤ -2+k+2*i)
  (d6:0 ≤ -2-k-2*T∨0≤k+2*T)
  (I:0 ≤ -v∨0 ≤ -2+v)
  (d7:0 ≤ -2*d∨0 ≤ -2+2*d)
  (b7:0 ≤ -a+2*o+Z∨0 ≤ -2+a-2*o-Z)
  (d0:0 ≤ -2*s+a-Z∨0 ≤ -2+2*s-a+Z)
  (c4:0 ≤ -W∨0 ≤ -1+W)
  (b1:0 ≤ -1-R∨0≤R)
  (d1:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (d8:0 ≤ -2+2*a-v∨0 ≤ -2*a+v)
  (d2:0 ≤ -4+R-T-4*g∨0 ≤ -R+T+4*g) :
    0≤41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v:=by
 by_contra! hneg
 have hc:41*k-8*l-39*s+8*a+19*d-5*o+6*Z+137*i-14*b+6*t+3*v ≤ -1:=by clear * - hneg; omega
 rcases K with K|K
 ·rcases O with O|O
  ·linarith only[hc,n,Q,G,c,b9,E,p,e0,a5,K,O]
  ·linarith only[hc,a1,n,Q,G,c,b9,E,p,a5,K,O]
 ·rcases j with j|j|j
  ·linarith only[j,K]
  ·rcases r with r|r|r
   ·linarith only[r,K]
   ·rcases q with q|q
    ·rcases O with O|O
     ·linarith only[hc,n,f,J,y,G,c,E,u,p,b0,a5,j,K,O]
     ·rcases A with A|A|A
      ·linarith only[hc,n,f,y,V,G,c,E,c0,p,d4,N,q,j,r,A,O]
      {rcases D with D|D;{obtain a7|a7:=a7;{linarith only[a7,K]};{obtain c5|c5:=c5;{rcases w with w|w|w;{obtain b6|b6:=b6;{linarith only[hc,a1,n,c,u,p,d4,N,q,D,r,K,A,b6,c5]};{linarith only[f,y,a7,D,w,b6]}};{linarith only[u,w.1,A]};{obtain a6|a6:=a6;{obtain b6|b6:=b6;{linarith only[hc,a1,n,c,u,p,d4,N,q,w.1,w.2,r,K,b6,c5]};{linarith only[y,a7,D,b6,a6]}};{obtain c6|c6:=c6;{linarith only[hc,f,y,c,b9,E,u,c0,N,a7,q,D,j,A,O,a6,c6]};{obtain c3|c3|c3|c3|c3:=c3;{linarith only[c3,c6]};{linarith only[f,J,u,b0,c3,j,K,c5]};{obtain b4|b4:=b4;{linarith only[hc,n,f,a4,c,u,c0,p,N,q,w.1,w.2,c3,r,b4,O,a6,c5]};{linarith only[hc,n,f,a4,G,c,u,c0,a5,q,D,w.1,w.2,j,b4,O,a6,c5]}};{linarith only[hc,n,f,y,c,u,c0,N,a7,q,D,c3,j,A,O,a6,c5]};{linarith only[u,c3,j,K]}}}}};{linarith only[hc,n,f,y,c,E,u,c0,N,a7,q,D,j,r,A,O,c5]}}};{linarith only[hc,n,f,J,G,c,E,u,a3,L,N,q,D,r,A,O]}}
      {obtain c2|c2:=c2;{obtain a6|a6:=a6;{obtain b6|b6:=b6;{linarith only[hc,a1,n,a8,V,c,E,u,p,d4,q,r,K,A,b6]};{linarith only[y,G,E,u,q,r,b6,c2,a6]}};{obtain a2|a2:=a2;{linarith only[hc,n,f,b9,E,u,c0,p,b0,a3,a5,q,j,O,a2,a6]};{obtain b3|b3:=b3;{linarith only[f,J,G,c,O,b3,a2]};{rcases w with w|w|w;{linarith only[f,w,a6]};{obtain b4|b4:=b4;{linarith only[hc,n,f,a4,V,G,c,E,u,c0,p,q,w.2,j,b4,A,b3,a6]};{linarith only[hc,n,f,a4,V,G,c,E,u,c0,p,q,w.2,j,b4,A,b3,a6]}};{obtain b4|b4:=b4;{rcases h with h|h|h;{linarith only[hc,f,a4,y,G,c,E,u,c0,p,q,w.1,h,r,b4,A,O,a6]};{linarith only[hc,n,f,a4,c,u,c0,p,q,w.1,w.2,h,r,b4,A,O,a2,a6]};{linarith only[hc,n,f,a4,y,G,c,u,c0,p,q,w.1,h,r,b4,A,O,a6]}};{linarith only[hc,n,a4,y,G,c,E,u,p,q,w.1,r,b4,A,O,a6]}}}}}};{linarith only[hc,a1,n,y,V,G,c,E,u,p,q,r,A,O,c2]}}
    {obtain c8|c8:=c8;{linarith only[hc,n,f,y,V,c,U,E,c0,b0,L,a5,N,q,j,r,c8]};{obtain d0|d0:=d0;{rcases O with O|O;{linarith only[hc,n,f,y,G,c,E,u,p,q,r,c8,K,O,d0]};{linarith only[hc,a1,n,f,G,c,E,u,p,q,r,c8,K,O,d0]}};{rcases O with O|O;{linarith only[hc,n,f,J,y,G,E,u,p,b0,a5,j,K,O,d0]};{linarith only[hc,n,f,y,G,c,E,u,p,b0,q,j,r,c8,O,d0]}}}}
   {obtain c6|c6:=c6;{linarith only[hc,f,J,y,G,c,E,u,z,p,b0,a5,j,r,K,c6]};{obtain b3|b3:=b3;{obtain a2|a2:=a2;{linarith only[hc,n,f,J,y,E,u,z,p,b0,a3,L,j,r,K,a2]};{rcases D with D|D;{linarith only[hc,n,f,J,G,c,z,L,D,r,K,b3,a2]};{rcases w with w|w|w;{linarith only[n,f,w,c6]};{linarith only[f,J,G,c,w.2,b3,a2]};{linarith only[hc,n,f,J,y,G,c,E,u,z,b0,N,D,w.1,j,r,a2]}}}};{linarith only[hc,n,f,J,y,G,c,U,E,u,z,p,b0,N,j,r,b3]}}}
  ·rcases I with I|I
   ·rcases r with r|r|r
    ·linarith only[r,K]
    ·rcases q with q|q
     {rcases O with O|O;{linarith only[hc,n,f,J,y,G,c,U,E,F,p,a5,q,j,K,O]};{rcases h with h|h|h;{linarith only[hc,a1,V,G,c,E,u,z,p,L,q,h,j,r,K,O]};{rcases w with w|w|w;{linarith only[hc,n,f,V,G,c,u,z,p,L,q,w,h,j,r,K,O]};{obtain a2|a2:=a2;{linarith only[hc,n,f,J,a8,b9,E,u,a5,q,r,K,O,a2,I]};{linarith only[hc,n,f,J,V,G,c,u,z,p,L,q,w.2,h,j,r,a2]}};{linarith only[hc,n,f,J,c,u,z,p,L,q,w.1,w.2,h,j,r,K,O]}};{linarith only[hc,n,f,J,V,G,c,b9,u,z,p,N,q,h,j,r,O]}}}
     ·obtain a7|a7:=a7
      ·linarith only[a7,K]
      ·rcases P with P|P
       {rcases w with w|w|w;{obtain c2|c2:=c2;{linarith only[f,E,u,q,w,r,K,c2]};{rcases A with A|A|A;{linarith only[hc,n,f,y,V,c,U,E,p,L,N,q,w,P,r,A]};{linarith only[hc,n,f,y,G,c,u,z,F,p,L,N,q,w,P,j,A]};{rcases O with O|O;{linarith only[hc,a1,d9,y,G,c,p,L,q,w,P,r,O,c2,I]};{obtain a9|a9:=a9;{obtain b7|b7:=b7;{linarith only[hc,a1,n,f,V,c,E,u,p,b0,q,j,r,A,O,a9,c2,b7]};{linarith only[f,y,G,c,w,b7]}};{rcases x with x|x;{linarith only[hc,a1,n,f,y,c,E,u,p,q,x,P,r,A,c2,I]};{rcases B with B|B;{linarith only[hc,a1,n,f,y,c,U,E,u,z,p,q,x.2,r,B,A,a9,I]};{linarith only[hc,n,f,y,c,E,u,z,p,q,x.2,w,P,r,B,A,a9,I]}}}}}}};{rcases A with A|A|A;{linarith only[hc,n,f,b8,a4,V,c,U,E,p,a5,N,q,w.2,P,r,A]};{linarith only[u,w.1,A]};{linarith only[hc,n,f,b8,a4,c,U,E,u,p,q,w.1,w.2,P,r,K,A]}};{linarith only[hc,n,J,b8,a4,y,G,c,u,z,F,p,L,N,q,w.1,P,j]}}
       {obtain a9|a9:=a9;{linarith only[hc,a1,n,f,y,V,c,U,E,p,b0,L,P,j,K,a9]};{obtain d6|d6:=d6;{rcases x with x|x;{rcases w with w|w|w;{linarith only[hc,d9,f,y,V,c,E,z,p,L,q,x,w,j,r,d6,I]};{linarith only[hc,n,f,J,Q,c,E,u,p,L,q,x,w.1,w.2,P,r]};{linarith only[hc,n,f,J,y,Q,c,z,F,p,L,q,x,w.1,P,j]}};{rcases D with D|D;{linarith only[hc,n,f,J,y,Q,c,E,u,z,p,L,q,D,x.2,j,r,a9]};{rcases B with B|B;{rcases h with h|h|h;{obtain b7|b7:=b7;{linarith only[hc,a1,G,c,u,z,p,N,D,x.2,h,j,B,a9,I,b7]};{linarith only[hc,y,G,c,u,z,p,N,D,x.2,h,j,B,a9,I,b7]}};{linarith only[f,Q,h,P]};{linarith only[hc,n,f,y,c,U,u,F,N,a7,q,D,x.2,h,j,B,a9,I]}};{rcases h with h|h|h;{obtain b5|b5:=b5;{linarith only[hc,a1,f,a8,Q,c,E,u,z,L,q,D,x.2,h,r,B,b5,a9]};{linarith only[hc,f,a8,Q,c,E,z,L,a5,a7,D,x.2,h,B,b5,a9,I]}};{linarith only[f,Q,h,P]};{linarith only[hc,n,f,J,y,Q,c,U,L,a7,q,D,x.2,h,r,B,I]}}}}};{linarith only[hc,a1,n,f,y,V,Q,c,U,p,L,q,j,r,K,d6,I]}}}
    ·rcases q with q|q
     {rcases h with h|h|h;{rcases A with A|A|A;{linarith only[hc,V,c,U,E,z,F,p,a3,N,q,h,j,r,K,A]};{linarith only[hc,f,J,y,G,c,E,u,z,F,a5,q,h,j,K,A,I]};{linarith only[hc,a8,c,U,E,z,F,p,a3,q,h,j,r,K,A,I]}};{rcases A with A|A|A;{rcases S with S|S|S;{linarith only[hc,f,J,V,c,U,z,F,p,a3,N,q,S,h,r,K,A]};{rcases w with w|w|w;{linarith only[hc,n,f,V,G,c,z,F,p,N,q,w,h,j,r,K,A]};{rcases M with M|M;{obtain a2|a2:=a2;{linarith only[hc,n,f,J,p,a3,a5,w.2,S,K,a2,M]};{linarith only[f,J,G,c,w.2,a2,M]}};{linarith only[hc,n,f,J,a8,V,c,z,F,p,N,q,S,h,j,A,M]}};{linarith only[hc,n,f,J,y,G,c,z,F,p,N,q,w.1,h,j,K,A]}};{linarith only[hc,n,f,J,y,V,G,c,b9,U,F,p,N,q,S,r,A]}};{linarith only[hc,n,f,J,y,G,c,u,z,F,p,L,q,h,j,K,A]};{rcases S with S|S|S;{linarith only[hc,a8,Q,c,U,z,F,p,a3,q,S,h,r,K,A,I]};{obtain a6|a6:=a6;{linarith only[hc,n,a8,V,G,c,z,F,p,q,h,r,K,A,a6,I]};{rcases w with w|w|w;{linarith only[f,w,a6]};{obtain a2|a2:=a2;{linarith only[hc,n,f,J,V,z,F,p,a3,q,w.2,S,h,j,A,a2,I]};{linarith only[hc,n,f,J,V,G,c,z,F,p,q,w.2,h,j,A,a2,I]}};{linarith only[hc,n,f,J,y,G,c,z,F,p,q,w.1,h,j,K,A,I]}}};{linarith only[hc,n,f,J,y,V,G,c,b9,U,F,p,q,S,r,A,I]}}};{linarith only[hc,n,f,J,y,G,c,b9,z,F,p,a5,q,h,r]}}
     ·rcases P with P|P
      ·obtain a7|a7:=a7
       ·linarith only[a7,K]
       ·rcases M with M|M
        {rcases w with w|w|w;{obtain b3|b3:=b3;{linarith only[hc,n,f,y,G,c,p,a3,L,w,K,b3]};{rcases D with D|D;{linarith only[hc,n,f,Q,c,z,a3,L,D,w,r,K,M]};{rcases A with A|A|A;{linarith only[hc,n,f,y,c,U,E,z,N,a7,D,w,P,r,A,b3]};{linarith only[hc,n,f,y,G,c,u,z,p,L,D,w,P,j,A,M]};{linarith only[hc,n,f,y,c,U,E,z,a7,D,w,P,r,A,b3,I]}}}};{obtain c9|c9:=c9;{obtain d8|d8:=d8;{obtain a2|a2:=a2;{rcases S with S|S|S;{linarith only[hc,V,c,p,a3,N,w.2,S,a2,M,c9,d8]};{linarith only[hc,n,b8,a4,V,z,p,a3,a5,w.2,S,j,a2,M]};{linarith only[b9,S,c9]}};{linarith only[b8,a4,G,c,w.2,a2,M]}};{linarith only[hc,f,J,c,u,p,a3,w.2,K,M,c9,I,d8]}};{linarith only[hc,n,f,b8,a4,c,U,F,p,L,q,w.1,w.2,P,j,M,c9]}};{linarith only[hc,n,b8,a4,y,G,c,E,u,F,p,L,N,q,w.1,P,j]}}
        {rcases x with x|x;{linarith only[hc,n,J,b8,a4,V,c,z,F,p,L,q,x,P,j,r,M]};{rcases B with B|B;{rcases D with D|D;{linarith only[hc,n,f,a8,V,c,E,u,z,F,p,N,q,D,x.2,j,B,M]};{rcases A with A|A|A;{rcases h with h|h|h;{linarith only[hc,a1,V,c,U,z,p,N,D,x.2,h,j,r,B,A,M]};{linarith only[hc,n,f,a8,V,c,E,z,F,p,N,q,x.2,h,j,B,A,M]};{linarith only[hc,n,f,V,G,c,F,N,a7,q,D,x.2,h,j,r,B,A,M]}};{linarith only[hc,n,J,b8,a4,y,G,c,E,u,F,p,N,q,P,j,A,M]};{rcases h with h|h|h;{linarith only[hc,a1,c,U,u,z,p,D,x.2,h,j,r,B,A,M,I]};{linarith only[hc,n,f,a8,V,c,E,u,z,F,p,q,x.2,h,j,B,A,M]};{linarith only[hc,n,f,G,c,u,F,a7,q,D,x.2,h,j,r,B,A,M,I]}}}};{linarith only[hc,n,f,b8,a4,a8,V,c,z,F,p,L,q,x.2,P,j,B,M]}}}
      ·obtain b2|b2:=b2
       ·obtain b1|b1:=b1
        ·obtain c4|c4:=c4
         {rcases h with h|h|h;{rcases B with B|B;{rcases x with x|x;{linarith only[hc,f,y,c,E,z,F,p,b0,L,q,x,h,P,j,B,b1]};{rcases A with A|A|A;{linarith only[hc,a1,f,y,c,U,z,F,p,a3,N,q,x.2,h,P,j,B,A]};{obtain b5|b5:=b5;{linarith only[u,b5,A]};{rcases M with M|M;{linarith only[hc,f,y,c,U,z,F,a5,q,x.2,h,j,B,b2,b5,A,M,I]};{rcases D with D|D;{linarith only[hc,f,Q,c,E,u,z,N,D,h,P,j,B,b2,M,b1]};{obtain b7|b7:=b7;{linarith only[hc,a1,c,U,u,z,a5,N,D,x.2,h,j,B,b2,A,b7]};{linarith only[hc,f,y,c,U,u,z,p,N,D,h,P,j,M,b7]}}}}};{linarith only[hc,a1,f,y,c,z,F,p,b0,a3,q,x.2,h,P,j,B,A,I]}}};{rcases x with x|x;{linarith only[hc,f,y,c,E,u,z,F,p,b0,N,q,x,h,P,j,B,b1]};{linarith only[hc,f,b8,a8,c,z,F,p,a3,e1,a5,q,x.2,h,P,j,B,c4,b1]}}};{linarith only[f,Q,h,P]};{rcases x with x|x;{linarith only[hc,n,f,J,y,Q,c,F,p,L,q,x,h,P,j,r]};{rcases B with B|B;{linarith only[hc,a1,n,f,y,c,U,u,F,p,N,q,x.2,h,P,j,B,b1]};{linarith only[hc,n,f,b8,y,c,U,F,p,e1,a5,q,x.2,h,j,B,c4,b1]}}}}
         {rcases D with D|D;{linarith only[hc,n,a4,y,Q,c,E,z,b0,d3,L,D,j,r,b2,c4,b1]};{rcases h with h|h|h;{obtain c7|c7:=c7;{rcases x with x|x;{linarith only[hc,a4,Q,c,E,u,b0,d3,N,D,x,h,j,r,b2,c7,c4,b1]};{rcases B with B|B;{linarith only[a1,f,a8,x.2,P,B,c7]};{linarith only[hc,a1,f,a8,c,E,z,L,D,x.2,h,P,j,B,c7,b1]}}};{obtain b5|b5:=b5;{linarith only[b5,c7]};{obtain d7|d7:=d7;{linarith only[hc,d9,a4,Q,c,E,d3,L,a5,D,j,b2,b5,c7,I,d7,c4]};{obtain d2|d2:=d2;{rcases x with x|x;{linarith only[hc,f,J,y,Q,c,u,z,N,D,x,h,j,b2,c7,b1,d2]};{rcases B with B|B;{linarith only[hc,a1,f,a4,a8,V,c,u,z,F,d3,N,q,D,x.2,h,j,B,c4,d2]};{linarith only[hc,f,a8,c,z,L,N,D,x.2,h,j,B,b2,b5,I,b1,d2]}}};{linarith only[hc,a1,a4,c,U,E,z,b0,d3,N,D,h,j,b5,I,d7,c4,d2]}}}}};{linarith only[f,Q,h,P]};{obtain d1|d1:=d1;{linarith only[hc,n,f,a4,y,c,U,F,b0,d3,L,q,D,h,j,r,c4,b1,d1]};{rcases M with M|M;{linarith only[hc,n,f,b8,a4,y,Q,c,U,F,L,q,D,h,j,M,d1]};{obtain d5|d5:=d5;{rcases x with x|x;{linarith only[hc,n,f,y,Q,c,F,b0,L,q,D,x,h,j,r,d5,b1]};{rcases B with B|B;{linarith only[hc,d9,n,f,y,c,U,u,F,L,N,q,D,x.2,h,j,B,d1]};{linarith only[hc,n,f,a8,Q,c,F,a3,L,q,D,x.2,h,j,B,M,b1]}}};{linarith only[f,b8,a4,Q,h,d5,d1]}}}}}}
        {rcases x with x|x;{rcases S with S|S|S;{linarith only[hc,a1,f,y,Q,c,z,F,p,L,q,x,S,P,j,r]};{linarith only[hc,n,f,J,y,c,z,F,p,L,q,x,S,P,j,r]};{linarith only[hc,n,f,J,y,Q,c,F,p,L,q,x,S,P,j,r]}};{obtain a9|a9:=a9;{linarith only[V,j,K,a9,b1]};{rcases B with B|B;{linarith only[hc,n,f,y,Q,c,z,F,p,a3,L,q,x.2,j,B,a9,b1]};{rcases D with D|D;{linarith only[hc,n,f,J,y,Q,c,z,L,D,x.2,P,j,r,b2,a9]};{rcases S with S|S|S;{linarith only[hc,a1,f,y,Q,c,E,z,L,D,x.2,S,j,B,a9,b1]};{linarith only[hc,n,f,y,c,E,z,F,L,q,D,x.2,S,j,r,B,b1]};{linarith only[hc,a1,n,f,y,Q,c,F,L,q,D,x.2,S,j,r,B,b1]}}}}}}
       ·linarith only[hc,f,J,G,c,E,u,p,b0,e0,L,P,j,b2,K,I]
   ·rcases r with r|r|r
    ·linarith only[r,K]
    {rcases M with M|M;{rcases w with w|w|w;{linarith only[hc,n,f,y,G,c,u,p,a3,a5,w,M,I]};{obtain a0|a0|a0:=a0;{linarith only[hc,n,f,J,c,b9,U,E,u,z,p,a0,w.1,w.2,j,r,I]};{linarith only[hc,n,f,J,Q,c,U,u,p,d4,a0,w.1,w.2,r,M,I]};{linarith only[hc,n,f,J,c,b9,U,E,u,z,p,a0,w.1,w.2,j,r,I]}};{obtain a0|a0|a0:=a0;{linarith only[hc,n,f,J,y,G,c,u,z,F,p,a0,w.1,j,K,I]};{rcases h with h|h|h;{linarith only[hc,f,J,y,c,U,u,z,F,p,a3,a5,a0,h,j,M,I]};{linarith only[f,J,F,a0,w.1,h,j,K]};{linarith only[hc,n,f,J,y,Q,c,U,F,p,a5,a0,w.1,h,j,M]}};{linarith only[hc,n,f,J,G,c,E,u,z,F,p,e0,a0,w.1,w.2,j,I]}}};{obtain a0|a0|a0:=a0;{linarith only[hc,n,f,J,a8,V,c,b9,E,u,z,p,a0,j,r,M,I]};{rcases x with x|x;{linarith only[hc,n,f,J,y,Q,c,E,u,z,p,a0,x,j,r,M,I]};{rcases h with h|h|h;{rcases B with B|B;{linarith only[hc,a1,f,y,c,U,u,z,F,p,N,a0,x.2,h,j,B,M,I]};{linarith only[hc,a1,f,Q,c,u,z,F,p,a3,L,a0,x.2,h,j,B,M,I]}};{linarith only[hc,n,f,J,a8,Q,c,E,u,p,a0,h,r,M,I]};{rcases B with B|B;{linarith only[hc,a1,n,f,y,Q,c,U,u,F,p,N,a0,x.2,h,j,B,I]};{linarith only[hc,a1,n,f,y,Q,c,U,u,F,p,a5,a0,x.2,h,j,B,I]}}}};{linarith only[hc,n,f,J,a8,V,G,c,E,u,z,p,a0,j,r,M,I]}}}
    {obtain c1|c1:=c1;{rcases S with S|S|S;{linarith only[hc,f,J,y,Q,c,u,z,p,a3,S,r,c1,I]};{linarith only[hc,n,f,J,G,c,u,z,p,S,r,K,c1,I]};{linarith only[f,J,b9,S,c1]}};{obtain a0|a0|a0:=a0;{linarith only[hc,n,a8,G,c,u,z,F,p,a0,r,K,c1,I]};{rcases x with x|x;{linarith only[hc,n,f,y,Q,c,u,z,F,p,a3,a0,x,j,r,c1,I]};{obtain b2|b2:=b2;{rcases D with D|D;{linarith only[hc,n,y,Q,c,u,z,a3,D,r,K,c1,I]};{rcases h with h|h|h;{rcases B with B|B;{linarith only[hc,a1,y,c,U,u,z,a5,D,x.2,h,j,B,b2,I]};{linarith only[hc,a1,f,y,Q,c,E,u,z,a3,L,D,x.2,h,j,B,I]}};{linarith only[hc,n,f,a8,V,Q,G,c,u,F,a0,D,h,r,K,c1,I]};{rcases B with B|B;{linarith only[hc,n,f,y,G,c,u,F,L,a0,D,x.2,h,j,B,b2,I]};{linarith only[hc,n,f,Q,G,c,u,F,e0,L,a0,D,x.2,h,j,B,b2,I]}}}};{linarith only[hc,n,y,G,c,u,z,p,b0,a3,x.2,j,r,b2,c1,I]}}};{linarith only[hc,n,y,G,c,E,u,z,F,p,a3,a0,r,c1,I]}}}
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
