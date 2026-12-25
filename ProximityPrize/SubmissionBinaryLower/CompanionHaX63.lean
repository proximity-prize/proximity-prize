import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (a5:0≤ -a+o-2*R+T+2*g-uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (f7:0≤ -xr∨0≤ -2+xr)
 (c8:0≤ yy-g∨0≤ -2-yy+g)
 (b6:0≤ -1-d∨0≤ d)
 (m1:0≤ 3-d∨0≤ -4+d)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (k7:0≤ 1-d∨0≤ -2+d)
 (u0:0≤ 8-k+2*z∨0≤ -12+k-2*z)
 (v5:0≤ 4-k+2*a∨0≤ -8+k-2*a)
 (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
 (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA)
 (s9:0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusred:0≤ -g∨0≤ -yy)
 (plusumn:0≤ -uu-4∨0≤ uu):
 0≤k-l+a+2*d-o-z+4*i+4*yy+2*v:=by
 by_contra! bad62
 rcases W with W|W
 ·rcases d4 with d4|d4
  ·rcases n with n|n
   ·linarith only[B,E,I,J,S,b0,bad62,c0,d4,d5,e4,g0,h,j,n,p,q]
   ·rcases w8 with w8|w8
    ·rcases b6 with b6|b6
     ·rcases c8 with c8|c8
      ·linarith only[C,I,V,b6,bad62,c8,d5,e4,e5,n,p]
      ·rcases a1 with a1|a1
       ·linarith only[a1,a2,b1,b5,c8,p,t,w8,x]
       ·linarith only[B,C,I,V,a1,a2,b1,b5,bad62,c0,c8,d4,h,n,p,t,x]
     ·linarith only[B,I,V,b1,b5,b6,bad62,c0,d4,g0,h,j,n,q,t,w8,x]
    ·linarith only[C,G,J,N,V,b0,bad62,e4,g0,j,n,p,q,t,w8]
  ·rcases n with n|n
   ·linarith only[C,E,G,J,S,W,b0,bad62,d4,d5,e4,e5,h,j,n,p,q]
   ·rcases w8 with w8|w8
    ·rcases a1 with a1|a1
     ·rcases c8 with c8|c8
      ·linarith only[C,I,V,W,bad62,c8,d4,d5,e5,h,n,w8]
      ·linarith only[a1,a2,b1,b5,c8,p,t,w8,x]
     ·rcases b6 with b6|b6
      ·rcases f7 with f7|f7
       ·rcases c8 with c8|c8
        ·linarith only[C,I,V,b6,bad62,c8,d5,e4,e5,n,p]
        ·linarith only[B,C,I,V,a1,a2,b1,b5,bad62,c0,c8,d4,f7,h,n,p,t,x]
       ·rcases c8 with c8|c8
        ·linarith only[I,M,N,V,W,a2,a6,b6,bad62,c8,d5,e4,e5,f7,j,n,p,q]
        ·linarith only[B,C,I,a1,a3,b1,b5,b6,bad62,c0,c4,c8,d4,f7,h,p,plush1,t,x]
      ·rcases n0 with n0|n0
       ·rcases y with y|y
        ·rcases P with P|P
         ·rcases c1 with c1|c1
          ·linarith only[B,C,I,P,Q,V,W,a1,b5,bad62,c0,c1,c4,h,n,n0,w8,y]
          ·rcases plusred with plusred|plusred
           ·linarith only[G,P,Q,V,W,bad62,c1,c4,g5,h,j,n,n0,plusred,q,w8,y]
           ·linarith only[G,J,P,Q,S,W,bad62,c1,c4,h,j,n0,plusred,q,y]
         ·linarith only[B,C,I,J,P,Q,W,a1,a3,b0,bad62,c0,c4,h,n,n0,plush1,y]
        ·linarith only[B,C,F,G,I,V,W,a1,a2,a3,b0,b6,bad62,c0,h,j,n,plush1,q,t,y]
       ·linarith only[B,F,G,I,L,V,W,a3,b0,b6,bad62,c0,d4,h,j,n,n0,plush1,q,t,w8]
    ·linarith only[C,G,J,N,V,b0,bad62,e4,g0,j,n,p,q,t,w8]
 ·rcases d4 with d4|d4
  ·rcases n with n|n
   ·linarith only[B,E,I,J,S,b0,bad62,c0,d4,d5,e4,g0,h,j,n,p,q]
   ·rcases w8 with w8|w8
    ·rcases b6 with b6|b6
     ·rcases c8 with c8|c8
      ·linarith only[C,I,V,b6,bad62,c8,d5,e4,e5,n,p]
      ·rcases a1 with a1|a1
       ·linarith only[a1,a2,b1,b5,c8,p,t,w8,x]
       ·linarith only[B,C,I,V,a1,a2,b1,b5,bad62,c0,c8,d4,h,n,p,t,x]
     ·linarith only[B,I,V,b1,b5,b6,bad62,c0,d4,g0,h,j,n,q,t,w8,x]
    ·linarith only[C,G,J,N,V,b0,bad62,e4,g0,j,n,p,q,t,w8]
  ·rcases n with n|n
   ·linarith only[C,E,G,I,J,S,W,a6,bad62,d4,e4,h,j,n,p,q,x]
   ·rcases w8 with w8|w8
    ·rcases a1 with a1|a1
     ·rcases c8 with c8|c8
      ·linarith only[C,G,I,V,W,a6,bad62,c8,d4,d5,e4,h,j,n,p,q,w8,x]
      ·linarith only[a1,a2,b1,b5,c8,p,t,w8,x]
     ·rcases b6 with b6|b6
      ·rcases f7 with f7|f7
       ·rcases c8 with c8|c8
        ·linarith only[C,I,V,b6,bad62,c8,d5,e4,e5,n,p]
        ·linarith only[B,C,I,V,a1,a2,b1,b5,bad62,c0,c8,d4,f7,h,n,p,t,x]
       ·rcases c8 with c8|c8
        ·linarith only[C,I,V,b6,bad62,c8,d5,e4,e5,n,p]
        ·linarith only[B,C,I,a1,a3,b1,b5,b6,bad62,c0,c4,c8,d4,f7,h,p,plush1,t,x]
      ·rcases n0 with n0|n0
       ·rcases y with y|y
        ·rcases c1 with c1|c1
         ·linarith only[B,C,I,Q,V,a1,b1,bad62,c0,c1,c4,g0,h,j,n,n0,p,q,t,x,y]
         ·rcases c8 with c8|c8
          ·linarith only[I,N,Q,V,W,a1,a6,b5,bad62,c4,c8,d4,g0,h,j,n,n0,q,w8,x,y]
          ·rcases plusred with plusred|plusred
           ·linarith only[c8,plusred,t]
           ·rcases v5 with v5|v5
            ·rcases k7 with k7|k7
             ·linarith only[B,C,Q,a1,a3,b0,b1,bad62,c0,c1,c2,c4,c8,k7,n,n0,p,plush1,plusred,v5,x,y]
             ·rcases p0 with p0|p0
              ·linarith only[C,J,Q,W,a1,b0,b1,bad62,c1,c4,c8,n,p0,v5,w8,x,y]
              ·linarith only[B,C,F,J,L,V,a1,a3,b0,bad62,c0,c8,d4,g5,h,k7,p0,plush1,t,v5]
            ·rcases k7 with k7|k7
             ·rcases P with P|P
              ·rcases u0 with u0|u0
               ·linarith only[G,I,P,Q,bad62,c1,c2,c4,c8,j,k7,n,n0,p,plusred,q,u0,y]
               ·linarith only[B,C,a1,a3,b5,bad62,c0,c4,d0,d3,d4,h,k7,p,plush1,u0]
              ·rcases j5 with j5|j5
               ·rcases p0 with p0|p0
                ·linarith only[Q,S,W,a1,b1,b5,c1,c2,c4,k7,p,p0,plusred,x,y]
                ·rcases plusumn with plusumn|plusumn
                 ·linarith only[I,J,L,Q,S,W,a1,b1,b5,bad62,c4,k7,n0,p,plusred,plusumn,x]
                 ·linarith only[B,F,I,J,P,S,a3,a5,b5,bad62,c0,d4,h,j5,p,p0,plush1,plusumn,t,v5]
               ·linarith only[B,C,I,Q,V,a1,a3,b1,b5,bad62,c0,c4,g0,h,j,j5,k7,n0,p,plush1,q,t,x,y]
             ·rcases p0 with p0|p0
              ·rcases u0 with u0|u0
               ·rcases m1 with m1|m1
                ·linarith only[C,I,Q,W,a1,b1,c1,c2,c4,m1,n,p,p0,plusred,u0,x,y]
                ·linarith only[C,I,J,a1,b0,b1,bad62,c8,m1,t,u0,x]
               ·rcases j5 with j5|j5
                ·rcases m1 with m1|m1
                 ·linarith only[J,Q,S,W,a1,b5,bad62,c1,c2,c4,d0,j5,m1,p,p0,plusred,u0,x,y]
                 ·rcases P with P|P
                  ·rcases s9 with s9|s9
                   ·linarith only[I,J,P,Q,S,W,a1,a6,bad62,c1,c4,h,j,j5,p,q,s9,t,w8,x,y]
                   ·rcases plusumn with plusumn|plusumn
                    ·linarith only[I,J,L,Q,S,W,a1,b5,bad62,c4,d3,d4,h,p,p0,plusumn,t,x]
                    ·linarith only[F,G,J,P,V,a5,bad62,d4,h,j,m1,plusumn,q,s9,t]
                  ·linarith only[J,N,P,S,W,a1,b5,bad62,d4,g0,h,j,j5,q,u0,x]
                ·linarith only[B,C,I,J,V,W,a1,a3,bad62,c0,c4,d4,g0,h,j,j5,p,plush1,q,t,x]
              ·rcases plusumn with plusumn|plusumn
               ·linarith only[I,J,L,Q,S,W,a1,b5,bad62,c4,d3,d4,h,n0,p,plusumn,t,x]
               ·linarith only[B,F,G,I,J,L,V,a3,a5,bad62,c0,d4,h,j,k7,p0,plush1,plusumn,q,t,v5]
        ·linarith only[B,C,F,G,I,V,W,a1,a3,b5,b6,bad62,c0,h,j,n,plush1,q,t,w8,x,y]
       ·linarith only[B,F,G,I,L,V,W,a1,a3,b0,b6,bad62,c0,d4,h,j,n,n0,p,plush1,q,t,x]
    ·linarith only[C,G,J,N,V,b0,bad62,e4,g0,j,n,p,q,t,w8]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤k-l+a+2*d-o-(a%2)+4*i+4*yy+2*v:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree63haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - red;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
