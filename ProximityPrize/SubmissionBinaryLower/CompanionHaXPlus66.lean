import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66bhaX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (t:0≤ yy)
 (b2:0≤ -g∨0≤ -yy)
 (c5:0≤ -s∨0≤ l-2*s+o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (j0:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (j2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (a3:0≤ 2-rE)
 (b6:0≤ -1-d∨0≤ d)
 (e1:0≤ -s∨0≤ -1+s)
 (c3:0≤ -rA∨0≤ -2+rA)
 (P:0≤ -i∨0≤ -1+i)
 (e8:0≤ -H∨0≤ -1+H)
 (x1:0≤ yy-R+T-g+2*zz+rA∨0≤ -4-yy+R-T+g-2*zz-rA)
 (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
 (n8:0≤ yy-R+T-g+xr+rA-rE∨0≤ -4-yy+R-T+g-xr-rA+rE)
 (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA)
 (s3:0≤ 4+yy-R+T-g+xr+rA-rE∨0≤ -8-yy+R-T+g-xr-rA+rE)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug101:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug51:0≤ -rE∨0≤ rE-2)
 (plusaug87:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤3*k-5*s+1*a+3*d+1*o+12*i+2*yy+1*v:=by
 by_contra! bad62
 rcases j0 with j0|j0
 ·rcases y with y|y
  ·rcases x1 with x1|x1
   ·rcases c5 with c5|c5
    ·rcases b6 with b6|b6
     ·linarith only[a2,b5,b6,bad62,c5,d0,g7,j,j2,p]
     ·linarith only[a2,b5,b6,bad62,c5,d0,d3,g7,j,j2]
    ·rcases b2 with b2|b2
     ·linarith only[C,b2,bad62,c5,d0,d3,d5,e5,j,j2,p]
     ·rcases b6 with b6|b6
      ·rcases e1 with e1|e1
       ·linarith only[C,a2,b5,b6,bad62,c5,d0,e1,e5,j,j2,p]
       ·rcases n8 with n8|n8
        ·linarith only[C,Q,S,b2,b5,b6,bad62,c4,c5,d5,e1,e5,h,j0,n8,p,plusaug26,plush1,y]
        ·linarith only[B,J,L,Q,S,a3,b2,b5,b6,bad62,c0,c4,c5,e5,h,j0,n8,p,plusaug26,x1,y]
      ·linarith only[Q,S,a2,b2,b5,b6,bad62,c4,c5,d0,d3,e5,g7,h,j,j0,j2,x1,y]
   ·rcases d4 with d4|d4
    ·rcases c5 with c5|c5
     ·rcases b6 with b6|b6
      ·linarith only[a2,b5,b6,bad62,c5,d0,g7,j,j2,p]
      ·linarith only[a2,b5,b6,bad62,c5,d0,d3,g7,j,j2]
     ·rcases e1 with e1|e1
      ·linarith only[B,C,L,Q,a2,b5,bad62,c0,c5,d0,d4,e1,e5,g3,h,j,p,y]
      ·linarith only[B,L,Q,b5,bad62,c0,c5,d0,d4,e1,g3,h,j,j2,p,plusaug26,y]
    ·rcases c5 with c5|c5
     ·rcases b6 with b6|b6
      ·linarith only[a2,b5,b6,bad62,c5,d0,g7,j,j2,p]
      ·linarith only[a2,b5,b6,bad62,c5,d0,d3,g7,j,j2]
     ·linarith only[F,J,L,Q,a2,b5,bad62,c5,d3,d4,e5,h,j0,p,s2,t,x1,y]
  ·rcases c5 with c5|c5
   ·rcases b6 with b6|b6
    ·linarith only[a2,b5,b6,bad62,c5,d0,g7,j,j2,p]
    ·linarith only[a2,b5,b6,bad62,c5,d0,d3,g7,j,j2]
   ·rcases b6 with b6|b6
    ·rcases e1 with e1|e1
     ·linarith only[C,a2,b5,b6,bad62,c5,d0,e1,e5,j,j2,p]
     ·linarith only[F,a2,b6,c5,e1,e5,h,j0,p,plusaug26,t,y]
    ·linarith only[F,a2,b6,bad62,c5,d0,d3,e5,g7,h,j,j0,j2,p,t,y]
 ·rcases c5 with c5|c5
  ·rcases b6 with b6|b6
   ·linarith only[a2,b5,b6,bad62,c5,d0,g7,j,j2,p]
   ·linarith only[a2,b5,b6,bad62,c5,d0,d3,g7,j,j2]
  ·rcases pluspolar62 with pluspolar62|pluspolar62
   ·rcases y with y|y
    ·rcases e1 with e1|e1
     ·linarith only[C,L,Q,a2,b5,bad62,c5,d0,e1,e5,g3,h,j,p,pluspolar62,y]
     ·rcases d4 with d4|d4
      ·linarith only[B,L,Q,b5,bad62,c0,c5,d0,d4,e1,g3,h,j,j2,p,plusaug26,y]
      ·linarith only[L,Q,b5,bad62,c5,d0,d4,e1,g3,h,j,j0,j2,p,plusaug26,pluspolar62,y]
    ·rcases b6 with b6|b6
     ·rcases e1 with e1|e1
      ·linarith only[C,a2,b5,b6,bad62,c5,d0,e1,e5,j,j2,p]
      ·linarith only[F,a2,b6,c5,e1,e5,h,j0,p,plusaug26,pluspolar62,t,y]
     ·linarith only[F,a2,b6,bad62,c5,d0,d3,e5,g7,h,j,j0,j2,p,pluspolar62,t,y]
   ·rcases y with y|y
    ·rcases x1 with x1|x1
     ·rcases n0 with n0|n0
      ·rcases b2 with b2|b2
       ·linarith only[B,a2,a3,b2,bad62,c0,c4,c5,d0,d3,d5,e5,g7,j,j2,p,plush1,pluspolar62]
       ·rcases W with W|W
        ·linarith only[B,C,L,Q,S,W,a3,b2,b5,bad62,c0,c4,c5,d3,g5,h,j0,n0,plush1,y]
        ·rcases n8 with n8|n8
         ·rcases e8 with e8|e8
          ·rcases plusaug51 with plusaug51|plusaug51
           ·linarith only[B,L,Q,S,W,b2,b5,bad62,c0,c4,c5,d0,d3,g7,h,j,j0,n0,n8,plusaug51,plush1,x,y]
           ·linarith only[C,M,Q,S,W,b2,b5,bad62,c4,c5,d3,e8,g5,h,j0,n0,n8,plusaug51,plush1,x,y]
          ·linarith only[L,Q,S,W,a3,b2,b5,bad62,c0,c4,c5,d0,d3,e8,g7,h,j,j0,n0,n8,plush1,x,y]
         ·rcases plusaug87 with plusaug87|plusaug87
          ·rcases d4 with d4|d4
           ·linarith only[B,C,Q,S,a3,b2,b5,bad62,c0,c4,c5,d0,d4,g7,h,j,j0,j2,n0,n8,p,plusaug26,y]
           ·rcases P with P|P
            ·linarith only[B,C,P,Q,S,a3,b2,b5,bad62,c0,c4,c5,h,j0,n0,n8,p,plusaug87,plush1,y]
            ·rcases c3 with c3|c3
             ·linarith only[B,C,P,Q,W,a3,b2,b5,bad62,c0,c3,c4,c5,h,j0,n0,p,plusaug87,plush1,x,y]
             ·rcases p0 with p0|p0
              ·linarith only[B,C,Q,S,a3,b2,b5,bad62,c0,c4,c5,h,j0,n8,p,p0,plusaug26,plusaug87,plush1,y]
              ·linarith only[B,L,P,Q,a3,b5,bad62,c0,c3,c4,c5,d4,h,n8,p,p0,plush1,t,y]
          ·rcases d4 with d4|d4
           ·linarith only[B,L,Q,bad62,c0,c5,d0,d3,d4,g5,h,j,j2,plusaug87,y]
           ·rcases s3 with s3|s3
            ·rcases c3 with c3|c3
             ·linarith only[C,L,Q,W,b2,b5,bad62,c3,c4,c5,d3,g5,h,j0,n0,plush1,s3,x,y]
             ·rcases p0 with p0|p0
              ·linarith only[C,L,Q,S,W,b2,b5,bad62,c4,c5,d3,g5,h,j0,p0,plush1,s3,x,y]
              ·linarith only[B,F,L,Q,a3,bad62,c0,c3,c5,d3,d4,g5,h,p0,plusaug87,plush1,s3,t,y]
            ·rcases p0 with p0|p0
             ·linarith only[B,C,W,a3,b2,b5,bad62,c0,c4,c5,d3,d4,h,j0,p,p0,plush1,s3,x]
             ·linarith only[B,L,Q,a3,b5,bad62,c0,c4,c5,d3,d4,h,p,p0,plush1,s2,s3,t,y]
      ·rcases b2 with b2|b2
       ·linarith only[B,a2,a3,b2,bad62,c0,c4,c5,d0,d3,d5,e5,g7,j,j2,p,plush1,pluspolar62]
       ·rcases n8 with n8|n8
        ·rcases c3 with c3|c3
         ·linarith only[Q,b5,bad62,c3,c4,c5,d0,d3,d5,e5,g7,h,j,j0,n0,n8,p,plush1,y]
         ·linarith only[F,L,Q,a2,b5,bad62,c3,c5,d3,e5,h,n0,n8,p,plush1,pluspolar62,t,y]
        ·rcases d4 with d4|d4
         ·linarith only[B,J,L,Q,a3,b2,b5,bad62,c0,c4,c5,d0,d4,g3,h,j,n8,p,plusaug26,x1,y]
         ·rcases b6 with b6|b6
          ·linarith only[B,L,Q,a3,b2,b5,b6,bad62,c0,c4,c5,d4,h,n8,p,plusaug26,plush1,x1,y]
          ·rcases plusaug24 with plusaug24|plusaug24
           ·linarith only[B,L,Q,a3,b5,bad62,c0,c4,c5,d3,d4,h,n0,n8,plusaug24,plush1,s2,t,y]
           ·rcases plusaug101 with plusaug101|plusaug101
            ·rcases s3 with s3|s3
             ·rcases e8 with e8|e8
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·linarith only[B,L,a3,b1,b6,bad62,c0,c4,c5,d0,d3,d4,g7,h,j,j0,j2,n8,plusadv12,plusaug101,plusaug24,s2,x1]
               ·linarith only[b6,bad62,c5,d0,d3,e5,g7,j,j2,plusadv12,plusaug101,plusaug24]
               ·linarith only[B,I,L,Q,a3,b1,bad62,c0,c4,c5,d3,d4,h,j0,n0,n8,p,plusadv12,plush1,s2,t,y]
               ·rcases plusaug51 with plusaug51|plusaug51
                ·linarith only[B,C,L,b5,bad62,c0,c4,c5,d3,d4,h,j0,n0,n8,p,plusaug51,plush1,s2,t]
                ·linarith only[F,L,M,b6,d3,e8,n0,plusadv12,plusaug101,plusaug24,plusaug51,pluspolar62,s2,s3,t,x]
              ·linarith only[C,L,a3,b5,bad62,c0,c4,c5,d3,d4,e8,h,j0,n0,n8,p,plush1,s2,t]
             ·linarith only[B,C,L,a3,b5,bad62,c0,c4,c5,d3,d4,h,j0,n0,p,plush1,s2,s3,t]
            ·linarith only[B,L,Q,a3,bad62,c0,c4,c5,d0,d3,d4,h,n0,n8,p,plusaug101,plush1,s2,t,y]
     ·linarith only[B,F,L,Q,a2,a3,b5,bad62,c0,c5,d3,e5,h,p,plush1,pluspolar62,s2,t,x1,y]
    ·rcases b6 with b6|b6
     ·rcases e1 with e1|e1
      ·linarith only[C,a2,b5,b6,bad62,c5,d0,e1,e5,j,j2,p]
      ·linarith only[B,C,F,a2,a3,b6,bad62,c0,c5,d5,e1,h,j0,p,plusaug26,plush1,t,y]
     ·linarith only[B,C,F,a2,a3,b6,bad62,c0,c5,d0,d3,d5,g7,h,j,j0,j2,plush1,t,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66bhaX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤3*k-5*s+1*a+3*d+1*o+12*i+2*yy+1*v:=by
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
 refine tree66bhaX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r47;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r21 r8;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pb;omega
 ·clear * - pd;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
