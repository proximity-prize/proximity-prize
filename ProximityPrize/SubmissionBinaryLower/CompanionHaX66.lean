import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (e2:0≤ s)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (a3:0≤ 2-rE)
 (b6:0≤ -1-d∨0≤ d)
 (q9:0≤ -k-2*a∨0≤ -4+k+2*a)
 (g1:0≤ -a+z∨0≤ -2+a-z)
 (d7:0≤ -d∨0≤ -1+d)
 (n3:0≤ -4-k-2*a∨0≤ k+2*a)
 (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (l5:0≤ -4+2*a-2*o-2*R∨0≤ -2*a+2*o+2*R)
 (r3:0≤ -4+R-T-xr+rE∨0≤ -R+T+xr-rE)
 (q5:0≤ 2*a-2*o-2*R∨0≤ -4-2*a+2*o+2*R)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv35:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*g))-8∨0≤ 6-(m-a-e+i-(2*g)))
 (plusaug120:0≤ -(g-yy)+(2)∨0≤ (g-yy)-(4))
 (plusaug123:0≤ -(R-T)+(4)∨0≤ (R-T)-(8))
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤1*k-1*l+1*a+6*d-2*o+7*i+2*yy+1*v:=by
 by_contra! bad62
 rcases c1 with c1|c1
 ·rcases q5 with q5|q5
  ·rcases w8 with w8|w8
   ·rcases plusaug24 with plusaug24|plusaug24
    ·linarith only[B,G,a2,a3,a6,bad62,c0,c1,c4,d0,d3,j,plusaug24,plush1,q,q5]
    ·rcases r3 with r3|r3
     ·rcases n3 with n3|n3
      ·linarith only[C,b5,e4,n3,plusaug26]
      ·rcases b6 with b6|b6
       ·rcases y with y|y
        ·rcases d4 with d4|d4
         ·linarith only[B,J,L,Q,a2,b5,b6,bad62,c0,d4,h,n3,p,t,y]
         ·linarith only[B,J,L,Q,a2,b5,b6,bad62,c0,c1,d4,h,n3,p,t,y]
        ·linarith only[B,F,a2,a3,b5,b6,bad62,c0,c1,h,n3,p,plush1,t,y]
       ·rcases pluspolar62 with pluspolar62|pluspolar62
        ·linarith only[B,G,L,a3,a6,b6,bad62,c0,c1,d0,e5,j,plusaug24,pluspolar62,q,q5,r3,w8]
        ·linarith only[B,L,a3,a6,b6,bad62,c0,c1,d0,e5,g3,j,plusaug24,pluspolar62,q,q5,r3,w8]
     ·rcases W with W|W
      ·rcases q9 with q9|q9
       ·rcases g1 with g1|g1
        ·rcases b6 with b6|b6
         ·rcases y with y|y
          ·linarith only[B,C,Q,W,a2,b5,b6,bad62,c0,c1,c4,e4,e5,h,p,plush1,r3,y]
          ·rcases l5 with l5|l5
           ·linarith only[B,C,a2,b6,c0,c1,e4,l5,p,plusaug26]
           ·linarith only[F,b5,b6,d5,e4,h,l5,p,t,w8,y]
         ·linarith only[B,G,W,b6,bad62,c0,c1,g1,g3,j,plusaug24,q,q5,q9,w8]
        ·linarith only[a2,bad62,d0,d5,e5,g1,g3,j,p,plusaug26,q,q9,w8]
       ·rcases d4 with d4|d4
        ·linarith only[B,c0,d4,h,q9,w8]
        ·linarith only[B,c0,c1,d4,h,q9,w8]
      ·rcases b6 with b6|b6
       ·rcases y with y|y
        ·linarith only[B,C,Q,a2,b5,b6,bad62,c0,c1,c4,d5,e4,e5,h,p,plush1,r3,y]
        ·rcases l5 with l5|l5
         ·linarith only[B,C,a2,b6,c0,c1,e4,l5,p,plusaug26]
         ·linarith only[F,b5,b6,d5,e4,h,l5,p,t,w8,y]
       ·rcases y with y|y
        ·linarith only[B,Q,W,b6,bad62,c0,c1,c4,d0,d3,e5,g7,h,j,plusaug24,plush1,q,q5,r3,w8,x,y]
        ·linarith only[B,F,G,W,b6,bad62,c0,c1,d0,e5,g3,h,j,plusaug24,q,q5,t,w8,x,y]
   ·rcases b6 with b6|b6
    ·linarith only[C,J,a2,b5,b6,bad62,e4,e5,p,t,w8]
    ·rcases g1 with g1|g1
     ·linarith only[B,G,J,b6,bad62,c0,c1,d3,g1,g7,j,p,q,q5,t,w8]
     ·rcases d4 with d4|d4
      ·linarith only[B,G,J,a6,b6,bad62,c0,d0,d3,d4,g1,h,j,p,q,t]
      ·linarith only[B,G,J,a6,b6,bad62,c0,c1,d0,d3,d4,g1,h,j,p,q,t]
  ·rcases w8 with w8|w8
   ·rcases b6 with b6|b6
    ·rcases d4 with d4|d4
     ·rcases n3 with n3|n3
      ·linarith only[C,b5,e4,n3,plusaug26]
      ·rcases y with y|y
       ·linarith only[B,J,L,Q,a2,b5,b6,bad62,c0,d4,h,n3,p,t,y]
       ·linarith only[F,b5,b6,d5,e4,h,p,q5,t,w8,y]
     ·linarith only[b5,b6,d4,h,p,q5,w8]
    ·rcases d4 with d4|d4
     ·linarith only[B,E,a6,b5,b6,bad62,c0,d0,d4,g3,h,j,p,q,w8]
     ·linarith only[B,E,a6,b5,bad62,c0,c1,d0,d4,g3,h,j,p,q,q5,w8]
   ·rcases b6 with b6|b6
    ·linarith only[C,J,a2,b5,b6,bad62,e4,e5,p,t,w8]
    ·rcases q9 with q9|q9
     ·rcases y with y|y
      ·linarith only[J,L,Q,a6,b5,b6,bad62,d0,e2,h,j,p,q9,t,w8,y]
      ·linarith only[F,a6,b5,bad62,d0,d3,e2,g3,h,j,p,q5,q9,t,y]
     ·rcases g1 with g1|g1
      ·rcases y with y|y
       ·linarith only[G,J,L,Q,b6,bad62,d3,g1,h,j,p,q,q9,t,w8,y]
       ·linarith only[E,F,J,bad62,d3,h,p,q5,q9,t,w8,y]
      ·rcases d4 with d4|d4
       ·linarith only[B,G,J,a6,b6,bad62,c0,d0,d3,d4,g1,h,j,p,q,t]
       ·linarith only[J,bad62,d0,d3,d4,g1,g3,g7,h,j,p,q,q5,q9,t]
 ·rcases y with y|y
  ·rcases w8 with w8|w8
   ·rcases d4 with d4|d4
    ·rcases b6 with b6|b6
     ·rcases n3 with n3|n3
      ·linarith only[C,b5,e4,n3,plusaug26]
      ·linarith only[B,J,L,Q,a2,b5,b6,bad62,c0,d4,h,n3,p,t,y]
     ·linarith only[B,E,a6,b5,b6,bad62,c0,d0,d4,g3,h,j,p,q,w8]
    ·rcases r3 with r3|r3
     ·rcases plusaug24 with plusaug24|plusaug24
      ·linarith only[B,J,L,Q,a2,a3,b5,bad62,c0,d3,d4,h,plusaug24,r3,t,y]
      ·rcases l5 with l5|l5
       ·linarith only[B,L,Q,a2,a3,bad62,c0,c4,d4,h,l5,p,plush1,r3,y]
       ·rcases b6 with b6|b6
        ·linarith only[b5,b6,d4,h,l5,p,w8]
        ·rcases q5 with q5|q5
         ·rcases plusaug123 with plusaug123|plusaug123
          ·linarith only[B,J,L,Q,a3,b6,bad62,c0,d4,h,p,plusaug123,q5,r3,t,w8,y]
          ·rcases plusaug120 with plusaug120|plusaug120
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[J,L,b6,bad62,d3,e5,p,plusaug120,plusaug123,pluspolar62,q5]
            ·rcases g1 with g1|g1
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·linarith only[B,L,a3,b1,b6,bad62,c0,c4,d3,d4,e5,h,p,plusadv12,plusaug123,plush1,q5,w8]
              ·linarith only[B,L,a3,b6,bad62,c0,c4,d5,e5,p,plusadv12,plusaug123,plush1,pluspolar62,q5,w8]
              ·linarith only[B,I,L,a3,b1,b6,bad62,c0,c4,d3,d4,h,p,plusadv12,plusaug123,plush1,pluspolar62,q5,r3]
              ·rcases u8 with u8|u8
               ·linarith only[B,C,J,L,a3,b5,bad62,c0,c4,d3,d4,h,p,plusaug120,pluspolar62,r3,u8]
               ·linarith only[B,C,L,Q,a3,b6,bad62,c0,c4,d4,g1,h,plusadv12,plusaug120,plusaug24,plush1,q5,r3,u8,x,y]
             ·linarith only[B,J,L,a3,bad62,c0,d0,d3,d4,g1,h,p,plusaug120,plusaug123,r3]
           ·linarith only[B,L,Q,a3,b5,b6,bad62,c0,c4,d3,d4,h,p,plusaug120,plush1,t,y]
         ·rcases d7 with d7|d7
          ·linarith only[b5,d4,d7,h,p,q5,w8]
          ·rcases plusaug120 with plusaug120|plusaug120
           ·rcases u8 with u8|u8
            ·linarith only[B,J,L,Q,a3,b5,bad62,c0,c4,d3,d4,h,p,plush1,r3,u8,y]
            ·linarith only[B,L,a3,a6,b5,bad62,c0,c4,d0,d3,d4,d7,h,j,p,plusaug120,plush1,q,r3,u8]
           ·linarith only[B,L,Q,a3,b5,bad62,c0,c4,d3,d4,d7,h,p,plusaug120,plush1,t,y]
     ·rcases b6 with b6|b6
      ·linarith only[C,Q,a2,b5,b6,bad62,c1,c4,d5,e5,p,plush1,r3,y]
      ·rcases W with W|W
       ·linarith only[L,Q,W,b6,bad62,c4,d3,h,plush1,r3,y]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·linarith only[Q,b5,b6,bad62,c1,c4,d0,d3,d5,e5,g7,j,plusaug24,plush1,q,r3,y]
        ·rcases q5 with q5|q5
         ·rcases g1 with g1|g1
          ·rcases q9 with q9|q9
           ·linarith only[L,Q,W,b6,bad62,c1,c4,e5,g1,g3,j,plusaug24,plush1,q,q5,q9,r3,w8,x,y]
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·linarith only[Q,bad62,c1,c4,d3,e5,p,plush1,pluspolar62,q9,r3,w8,y]
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·linarith only[Q,W,b1,b6,bad62,c4,d4,h,plusadv12,plusaug24,plush1,pluspolar62,q5,q9,r3,w8,y]
             ·linarith only[Q,W,b6,bad62,c1,c4,e5,h,plusadv12,plusaug24,plush1,q5,q9,r3,w8,x,y]
             ·linarith only[I,Q,W,b1,b6,bad62,c4,d3,d4,h,p,plusadv12,plush1,pluspolar62,r3,y]
             ·rcases plusaug123 with plusaug123|plusaug123
              ·linarith only[C,Q,W,b6,bad62,c1,c4,g1,g7,j,plusadv12,plusaug123,plusaug24,plush1,pluspolar62,q,q5,r3,x,y]
              ·rcases l5 with l5|l5
               ·rcases plusadv35 with plusadv35|plusadv35|plusadv35|plusadv35
                ·linarith only[L,b1,b6,bad62,c4,d4,e5,g1,h,l5,p,plusadv12,plusadv35,plusaug123,plush1,r3,w8]
                ·linarith only[L,b6,bad62,c4,d0,e5,l5,p,plusadv12,plusadv35,plusaug123,plush1,r3,x]
                ·linarith only[B,a3,b5,bad62,c0,c4,d0,d3,g7,j,p,plusadv35,plush1,pluspolar62,q,x]
                ·linarith only[C,Q,W,b6,bad62,c1,c4,g1,g7,j,l5,plusadv12,plusadv35,plusaug24,plush1,pluspolar62,q,r3,x,y]
               ·linarith only[Q,W,b5,bad62,c1,c4,d0,d3,g7,h,j,l5,p,plusaug123,plush1,pluspolar62,q,r3,x,y]
          ·linarith only[L,Q,W,b6,bad62,c1,c4,d0,d3,e5,g1,h,p,plush1,r3,x,y]
         ·linarith only[Q,W,a6,b5,bad62,c4,d0,d3,d4,e5,h,j,p,plush1,q,q5,r3,w8,x,y]
   ·rcases b6 with b6|b6
    ·linarith only[J,L,Q,a2,a6,b5,b6,bad62,d0,e2,h,j,p,t,w8,y]
    ·rcases q9 with q9|q9
     ·linarith only[J,L,Q,a6,b5,b6,bad62,d0,e2,h,j,p,q9,t,w8,y]
     ·rcases g1 with g1|g1
      ·linarith only[G,J,L,Q,b6,bad62,d3,g1,h,j,p,q,q9,t,w8,y]
      ·rcases d4 with d4|d4
       ·linarith only[B,G,J,a6,b6,bad62,c0,d0,d3,d4,g1,h,j,p,q,t]
       ·rcases r3 with r3|r3
        ·linarith only[B,J,L,Q,a3,b6,bad62,c0,d0,d3,d4,g1,h,p,r3,t,y]
        ·linarith only[E,Q,b6,bad62,c1,c4,d0,d3,g1,g3,j,p,plush1,q,r3,w8,y]
  ·rcases plusaug24 with plusaug24|plusaug24
   ·linarith only[F,G,a2,b5,bad62,c1,d0,d3,d5,e5,h,j,plusaug24,q,t,y]
   ·rcases w8 with w8|w8
    ·rcases b6 with b6|b6
     ·rcases l5 with l5|l5
      ·linarith only[F,a2,b6,c1,d5,e4,l5,p,plusaug26,t,y]
      ·linarith only[F,b5,b6,d5,e4,h,l5,p,t,w8,y]
     ·linarith only[E,F,b6,c1,h,plusaug24,t,w8,y]
    ·rcases b6 with b6|b6
     ·linarith only[C,F,J,a2,b5,b6,bad62,c1,e4,h,p,t,w8,y]
     ·rcases g1 with g1|g1
      ·linarith only[F,G,b6,bad62,c1,d3,e2,g1,h,j,p,t,w8,y]
      ·linarith only[B,G,a3,a6,b6,bad62,c0,d0,d3,g1,h,j,p,plush1,q,t,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤1*k-1*l+1*a+6*d-2*o+7*i+2*yy+1*v:=by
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
 refine tree66haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pb;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
