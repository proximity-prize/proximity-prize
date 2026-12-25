import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63ea {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (c3:0≤ b)
 (M:0≤ -i+e)
 (b1:0≤ 1-e)
 (n:0≤ H)
 (g0:0≤ z)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (b5:0≤ k+2*i)
 (K:0≤ -2*d+o)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (y:0≤ yy)
 (A:0≤ -g∨0≤ -yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (d5:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (G:0≤ -2*l+4*i+3*m)
 (b3:0≤ 2*a+2*i+4*R+m)
 (r:0≤ -e∨0≤ -g∧0≤ 2*d-o∨0≤ -1+g∧0≤ -1-2*d+o)
 (t:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (B:0≤ a-o-yy+R-g+zz)
 (c0:0≤ -a+o+yy-R+g-zz)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (c4:0≤ 2-rA)
 (h6:0≤ -R-T+2*v+rA)
 (c9:0≤ 2-rB)
 (N:0≤ 2*w+rB∨0≤ 2*w+yr-zz+rA)
 (U:0≤ 2-rD)
 (h2:0≤ rE)
 (x:0≤ 2-rE)
 (u:0≤ 2*w+yr+rD∨0≤ 2*w+yr-zz+rE)
 (d1:0≤ -R+T∨0≤ -2+R-T)
 (b4:0≤ -4-yy+g+rE∨0≤ yy-g-rE)
 (e3:0≤ -yr+zz∨0≤ -2+yr-zz)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (h8:0≤ R-T-rA∨0≤ -4-R+T+rA)
 (p9:0≤ -4+4*g-xr+rD∨0≤ -4*g+xr-rD)
 (old62:0≤ 2*k-l+a-z+6*i-R+2*H+v+2*w):
 0≤2*k-l-d+o+6*i-R+2*H+v+2*w:=by
 by_contra! bad62
 rcases c2 with c2|c2
 ·linarith only[K,M,b1,bad62,c2,g0,old62,q]
 ·rcases u with u|u
  ·rcases b4 with b4|b4
   ·rcases h8 with h8|h8
    ·rcases t with t|t
     ·rcases N with N|N
      ·rcases p9 with p9|p9
       ·rcases d5 with d5|d5
        ·rcases e3 with e3|e3
         ·rcases A with A|A
          ·linarith only[A,b4,x,y]
          ·rcases r with r|r|r
           ·linarith only[A,D,E,G,K,M,N,a7,bad62,c0,c2,c9,d5,e3,g0,h6,h8,r,t]
           ·linarith only[b4,r,x,y]
           ·linarith only[A,D,E,G,M,N,a7,b1,bad62,c0,c2,c9,d5,e3,g0,h6,h8,r,t]
         ·linarith only[B,D,E,M,N,a6,b1,b3,bad62,c2,c9,e3,g0,h6,h8,n,p,q,t,y]
        ·linarith only[D,E,M,N,S,U,a6,a8,b1,b4,bad62,c2,c9,d5,g0,n,p,p9,q,u,x,y]
       ·rcases r with r|r|r
        ·linarith only[D,E,G,K,M,N,S,a3,a4,b3,b4,bad62,c2,c9,g0,n,p,p9,r,u,x,y]
        ·linarith only[b4,r,x,y]
        ·linarith only[D,E,M,N,S,a3,a4,b1,b3,b4,bad62,c2,c3,c8,c9,f,g0,n,p,p9,r,u,x,y]
      ·linarith only[B,D,E,G,K,M,N,b1,bad62,c2,c4,f,g0,h8,j,n,p,q,t,y]
     ·rcases N with N|N
      ·rcases d1 with d1|d1
       ·linarith only[E,G,K,M,N,b1,b4,bad62,c2,c9,d1,g0,h6,h8,n,q,t,x,y]
       ·rcases d5 with d5|d5
        ·linarith only[D,K,M,N,U,b1,b4,bad62,c2,c9,d1,d5,g0,h6,h8,p,q,t,u,x,y]
        ·rcases p9 with p9|p9
         ·linarith only[D,E,M,N,S,U,a6,a8,b1,b4,bad62,c2,c9,d5,g0,n,p,p9,q,u,x,y]
         ·rcases r with r|r|r
          ·linarith only[D,E,G,K,M,N,S,a3,a4,b3,b4,bad62,c2,c9,g0,n,p,p9,r,u,x,y]
          ·linarith only[b4,r,x,y]
          ·linarith only[D,E,M,N,S,a3,a4,b1,b3,b4,bad62,c2,c3,c8,c9,f,g0,n,p,p9,r,u,x,y]
      ·rcases d5 with d5|d5
       ·linarith only[B,D,M,N,U,b1,b4,bad62,c2,d5,g0,h6,h8,p,q,t,u,x,y]
       ·linarith only[B,E,M,N,a6,b1,b4,bad62,c2,c4,d5,f,g0,j,n,p,q,t,x,y]
    ·rcases t with t|t
     ·rcases N with N|N
      ·rcases d5 with d5|d5
       ·rcases e3 with e3|e3
        ·rcases A with A|A
         ·linarith only[A,b4,x,y]
         ·rcases r with r|r|r
          ·linarith only[A,E,G,K,M,N,a7,bad62,c0,c2,c9,d5,e3,f,g0,j,q,r,t]
          ·linarith only[b4,r,x,y]
          ·linarith only[A,E,G,M,N,S,a7,b1,bad62,c0,c2,c4,c9,d5,e3,f,g0,h8,j,r,t]
        ·linarith only[B,E,M,N,S,a6,b1,b3,bad62,c4,c9,e3,f,g0,h8,j,n,p,q,t,y]
       ·linarith only[E,M,N,S,a6,b1,b4,bad62,c2,c4,c9,d5,g0,h8,n,q,x,y]
      ·rcases e3 with e3|e3
       ·rcases A with A|A
        ·linarith only[A,b4,x,y]
        ·rcases d5 with d5|d5
         ·rcases r with r|r|r
          ·linarith only[A,E,G,K,M,N,a7,bad62,c0,c2,c4,d5,e3,f,g0,j,q,r,t]
          ·linarith only[b4,r,x,y]
          ·linarith only[A,E,G,M,N,S,a7,b1,bad62,c0,c2,c4,d5,e3,f,g0,h8,j,r,t]
         ·linarith only[E,M,N,S,a6,b1,b4,bad62,c2,c4,d5,e3,g0,h8,n,q,x,y]
       ·linarith only[B,E,M,N,S,a6,b1,b3,bad62,c4,e3,f,g0,h8,j,n,p,q,t,y]
     ·rcases N with N|N
      ·linarith only[E,G,K,M,N,S,b1,b4,bad62,c2,c4,c9,g0,h8,n,q,t,x,y]
      ·linarith only[B,E,G,M,N,S,a6,b1,b3,b4,bad62,c2,c4,g0,h8,n,p,q,t,x,y]
   ·rcases N with N|N
    ·rcases p9 with p9|p9
     ·rcases A with A|A
      ·linarith only[A,E,G,K,M,U,a8,b1,b5,bad62,c2,f,g0,j,n,p,p9,q,u]
      ·linarith only[A,E,G,K,M,U,a8,b1,b4,b5,bad62,c2,f,g0,h2,j,n,p,p9,q,u]
     ·rcases h8 with h8|h8
      ·rcases d1 with d1|d1
       ·linarith only[E,G,K,N,a3,a4,b3,b6,bad62,c9,d1,h6,h8,n,p,p9,u]
       ·rcases A with A|A
        ·linarith only[A,D,G,K,M,N,U,a3,b1,bad62,c2,c3,c8,c9,d1,f,g0,j,n,p,u]
        ·linarith only[A,D,G,K,M,N,U,a3,b1,b4,bad62,c2,c3,c8,c9,d1,f,g0,h2,j,n,p,u]
      ·linarith only[E,G,K,N,S,a3,a4,b3,b6,bad62,c4,c9,h8,n,p,p9,u]
    ·rcases h8 with h8|h8
     ·linarith only[B,D,E,G,K,M,N,U,b1,b4,bad62,c2,f,g0,h2,h8,j,n,p,q,u]
     ·rcases p9 with p9|p9
      ·rcases A with A|A
       ·linarith only[A,E,G,K,S,U,a8,b5,bad62,c4,h8,n,p,p9,u]
       ·linarith only[A,E,G,K,S,U,a8,b4,b5,bad62,c4,h2,h8,n,p,p9,u]
      ·linarith only[B,E,G,K,N,S,a4,b3,b6,bad62,c4,h8,n,p,p9,q,u,y]
  ·rcases b4 with b4|b4
   ·rcases e3 with e3|e3
    ·rcases t with t|t
     ·rcases d5 with d5|d5
      ·rcases A with A|A
       ·linarith only[A,b4,x,y]
       ·rcases r with r|r|r
        ·linarith only[A,E,G,K,M,a7,bad62,c0,c2,d5,e3,f,g0,j,q,r,t,u,x]
        ·linarith only[b4,r,x,y]
        ·linarith only[A,E,G,M,a7,b1,bad62,c0,c2,d5,e3,f,g0,j,q,r,t,u,x]
      ·linarith only[B,D,E,M,S,a6,b1,b4,bad62,c2,d5,e3,g0,n,p,q,u,x,y]
     ·rcases d5 with d5|d5
      ·linarith only[B,E,G,M,a6,b1,b4,bad62,c2,d5,f,g0,j,p,q,t,u,x,y]
      ·linarith only[B,E,M,a6,b1,b4,bad62,c2,d5,f,g0,j,n,p,q,t,u,x,y]
    ·linarith only[B,E,M,a6,b1,b3,b5,bad62,c2,e3,f,g0,j,n,p,q,u,x,y]
   ·linarith only[B,E,G,K,M,b1,b4,b5,b6,bad62,c2,f,g0,j,n,p,q,u]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0≤2*k-l-d+o+6*i-R+2*H+v+2*w:=by
 have old62:=row_f r pr
 simp only[grade] at old62
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine tree63ea (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - ;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r18 r27 r29 r43 r44 r7;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - nd nf;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - old62;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
