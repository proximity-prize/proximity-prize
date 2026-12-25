import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (w:0≤ H)
 (b5:0≤ -H+e)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (b1:0≤ 2*a+2*i+4*R+m)
 (q:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (p:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (t:0≤ -k∨0≤ -2+k)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a3:0≤ -rA∨0≤ -1+rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusintz:0≤ -z∨0≤ z-1)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc11:0≤ o-2*d-1∨0≤ a+R-rA∨0≤ -a-R+rA-2)
 (pluspbc25:0≤ (R+a-rA+o)-4∨0≤ 2-(R+a-rA+o))
 (pluspbc78:0≤ (R)+1∨0≤ -2-(R)):
 0≤3*k+3*a-4*d+6*o-9*z+18*i-6*T+6*v:=by
 by_contra! bad62
 rcases a2 with a2|a2
 ·rcases plusintz with plusintz|plusintz
  ·rcases pluspbc11 with pluspbc11|pluspbc11|pluspbc11
   ·linarith only[L,a2,a6,b0,b1,bad62,h4,j,plusintz,pluspbc11,x]
   ·linarith only[V,a2,a6,b0,b1,bad62,j,plusintz,pluspbc11,x]
   ·linarith only[L,a2,a6,b1,bad62,h4,h6,j,plusintz,pluspbc11,x]
  ·rcases G with G|G
   ·rcases pluspbc25 with pluspbc25|pluspbc25
    ·rcases plusaug90 with plusaug90|plusaug90
     ·rcases pluspbc78 with pluspbc78|pluspbc78
      ·linarith only[V,a2,a6,a9,b0,bad62,h8,j,pluspbc25,pluspbc78,x]
      ·linarith only[V,a6,a9,b1,bad62,h8,j,plusaug90,pluspbc25,pluspbc78,x]
     ·rcases plusaug75 with plusaug75|plusaug75
      ·linarith only[L,a2,a6,b1,bad62,h8,j,plusaug75,plusaug90,x]
      ·linarith only[V,a6,b0,b1,bad62,h8,j,plusaug75,x]
    ·rcases t with t|t
     ·rcases plusintD2 with plusintD2|plusintD2
      ·linarith only[G,L,a2,b1,c7,h4,plusintD2,plusintz,t,x]
      ·rcases pluspbc11 with pluspbc11|pluspbc11|pluspbc11
       ·linarith only[G,L,b1,h4,plusintD2,plusintz,pluspbc11,pluspbc25,t,x]
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·rcases a3 with a3|a3
         ·linarith only[G,V,a2,a3,a9,b1,bad62,h4,pluspbc25,t,x]
         ·rcases q with q|q
          ·rcases p with p|p
           ·rcases a0 with a0|a0
            ·linarith only[a0,a3,plusparA2,pluspbc11,q,t]
            ·linarith only[G,L,N,a0,a2,b0,h4,p,plusintz,pluspbc25,x]
           ·linarith only[B,G,L,M,Q,V,a2,e4,h4,p,plusintz,pluspbc25,t,u]
          ·rcases p with p|p
           ·linarith only[G,L,M,N,Q,V,a2,e4,h4,p,plusintz,pluspbc25,q,t,u]
           ·linarith only[B,G,L,M,Q,V,a2,e4,h4,p,plusintz,pluspbc25,t,u]
        ·linarith only[G,L,a2,b1,plusparA2,pluspbc25,t,x]
        ·linarith only[plusintz,plusparA2]
       ·linarith only[G,L,b1,h4,plusintz,pluspbc11,t,x]
     ·rcases plusintD2 with plusintD2|plusintD2
      ·rcases plusaug87 with plusaug87|plusaug87
       ·rcases p with p|p
        ·linarith only[L,N,a2,c7,h4,p,plusintD2,plusintz,t,w]
        ·linarith only[B,G,L,M,Q,a2,c7,e4,h4,p,plusaug87,plusintD2,plusintz,u]
       ·rcases pluspbc78 with pluspbc78|pluspbc78
        ·linarith only[a6,bad62,c7,h4,h6,j,plusaug87,plusintz,pluspbc78]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[G,b1,bad62,c7,h6,h8,j,plusparA2,pluspbc78,x]
         ·linarith only[L,a2,a6,b1,bad62,h8,j,plusintD2,plusparA2,x]
         ·linarith only[plusintz,plusparA2]
      ·rcases pluspbc11 with pluspbc11|pluspbc11|pluspbc11
       ·linarith only[a6,b1,bad62,h8,j,plusintD2,pluspbc11,t,x]
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[a6,a9,bad62,h6,h8,plusintD2,plusparA2,pluspbc11,t]
        ·rcases p with p|p
         ·linarith only[L,N,a2,p,plusparA2,pluspbc25,t,w]
         ·rcases plusaug87 with plusaug87|plusaug87
          ·linarith only[B,G,L,M,Q,V,a2,e4,p,plusaug87,plusintz,plusparA2,pluspbc25,u]
          ·rcases plusaug90 with plusaug90|plusaug90
           ·linarith only[a6,a9,bad62,h6,h8,plusaug87,plusaug90,plusintD2,pluspbc11]
           ·linarith only[L,a6,b1,bad62,h,h8,j,plusaug90,plusintD2,pluspbc25,x]
        ·linarith only[plusintz,plusparA2]
       ·linarith only[L,b1,bad62,h4,h6,j,plusintD2,pluspbc11,x]
   ·rcases pluspbc11 with pluspbc11|pluspbc11|pluspbc11
    ·linarith only[G,L,a2,b0,b1,bad62,h4,h8,j,pluspbc11,x]
    ·linarith only[G,V,a2,b0,b1,bad62,h8,j,pluspbc11,x]
    ·linarith only[G,L,a2,b1,bad62,h4,h6,h8,j,pluspbc11,x]
 ·rcases plusintD with plusintD|plusintD
  ·linarith only[a2,a9,b0,bad62,c7,h,h4,plusintD,x]
  ·rcases q with q|q
   ·rcases plusintz with plusintz|plusintz
    ·linarith only[a2,a6,a9,b0,bad62,h,h6,plusintD,plusintz,x]
    ·rcases t with t|t
     ·rcases G with G|G
      ·rcases p with p|p
       ·rcases pluspbc25 with pluspbc25|pluspbc25
        ·rcases plusintD2 with plusintD2|plusintD2
         ·linarith only[a6,a9,b0,bad62,c7,h,h8,plusintD2,pluspbc25,x]
         ·rcases plusaug90 with plusaug90|plusaug90
          ·linarith only[a2,a6,a9,b0,bad62,h6,h8,plusaug90,pluspbc25,x]
          ·linarith only[a2,a6,a9,b0,bad62,h,h8,plusaug90,plusintD2,x]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[a2,a9,b0,bad62,h6,plusintD,plusintz,plusparA2,x]
         ·rcases a0 with a0|a0
          ·rcases a3 with a3|a3
           ·linarith only[G,N,a3,b1,h,p,plusintD,plusparA2,pluspbc25,w,x]
           ·linarith only[G,a0,a2,a3,c7,h,q,t]
          ·linarith only[G,L,N,a0,b0,h,p,plusintD,plusparA2,pluspbc25,x]
         ·linarith only[plusintz,plusparA2]
       ·rcases plusaug90 with plusaug90|plusaug90
        ·rcases plusintD2 with plusintD2|plusintD2
         ·rcases pluspbc25 with pluspbc25|pluspbc25
          ·linarith only[a6,a9,b0,bad62,h8,plusaug90,plusintD2,pluspbc25,x]
          ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
           ·linarith only[a2,a9,b0,bad62,h6,plusintD,plusintz,plusparA2,x]
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·linarith only[B,G,M,Q,b5,e4,h,p,plusaug2,plusintD,plusintz,plusparA2,q,t,u]
            ·linarith only[G,h,plusaug2,plusintD2,plusparA2]
            ·linarith only[B,G,L,M,e4,h,p,plusaug2,plusintD,plusintz,plusparA2,pluspbc25,t,u]
           ·linarith only[plusintz,plusparA2]
         ·linarith only[a2,a9,b0,bad62,h6,plusaug90,plusintD2,x]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[B,G,M,Q,b5,c7,e4,h,p,plusaug2,plusaug90,plusintz,q,t,u]
         ·linarith only[a2,a6,a9,b0,bad62,h,h8,plusaug2,plusaug90,x]
         ·linarith only[B,M,a6,b0,bad62,c7,e4,h,h8,j,p,plusaug2,plusaug90,u,x]
      ·linarith only[G,a2,a9,b0,bad62,h,h6,h8,plusintD,x]
     ·linarith only[a2,a6,a9,bad62,c7,h,h6,h8,t]
   ·rcases t with t|t
    ·rcases G with G|G
     ·rcases plusintz with plusintz|plusintz
      ·linarith only[a2,a6,a9,b0,bad62,h,h6,plusintD,plusintz,x]
      ·rcases pluspbc25 with pluspbc25|pluspbc25
       ·rcases plusintD2 with plusintD2|plusintD2
        ·linarith only[a6,a9,b0,bad62,c7,h,h8,plusintD2,pluspbc25,x]
        ·rcases plusaug90 with plusaug90|plusaug90
         ·linarith only[a2,a6,a9,b0,bad62,h6,h8,plusaug90,pluspbc25,x]
         ·linarith only[a2,a6,a9,b0,bad62,h,h8,plusaug90,plusintD2,x]
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[a2,a9,b0,bad62,h6,plusintD,plusintz,plusparA2,x]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[G,M,Q,b5,e4,h,plusaug2,plusintD,plusintz,plusparA2,q,t,u]
         ·linarith only[G,a2,h,plusaug2,plusparA2,pluspbc25]
         ·rcases p with p|p
          ·linarith only[G,L,M,N,e4,h,p,plusaug2,plusintD,plusintz,plusparA2,pluspbc25,q,t,u]
          ·linarith only[B,G,L,M,e4,h,p,plusaug2,plusintD,plusintz,plusparA2,pluspbc25,t,u]
        ·linarith only[plusintz,plusparA2]
     ·linarith only[G,a2,a9,b0,bad62,h,h6,h8,plusintD,x]
    ·linarith only[a2,a6,a9,bad62,c7,h,h6,h8,t]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤3*k+3*a-4*d+6*o-9*(a%2)+18*i-6*T+6*v:=by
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree66pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r34;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r32;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r15 eu na;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
