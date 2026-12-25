import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67QaRoot {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD Pay rem67:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (U:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (a3:0≤ -yr∨0≤ -1+yr)
 (rowX63:0≤ -d∨0≤ -1+d)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 2-rem67)
 (plusrr4:0≤ Pay-(0)∨0≤ (-2)-R+T)
 (plusrr6:0≤ Pay-(4)∨0≤ (2)-R+T)
 (plusrr8:0≤ Pay-(8)∨0≤ (6)-R+T)
 (plusv1:0≤ v-g+yy+rA):
 0≤4*k-2*l+1*a+2*d-1*o+1*z+17*i-5*b+4*yy+2*T+2*v+1*Pay:=by
 by_contra! bad62
 rcases P with P|P
 ·rcases plusaug30 with plusaug30|plusaug30
  ·rcases plusrr4 with plusrr4|plusrr4
   ·rcases A with A|A
    ·linarith only[A,a0,a9,bad62,c0,c2,c6,d6,f0,h,plusaug30,plusrcap,plusrhi,plusrr4,plusv1,q,r,score62]
    ·rcases U with U|U
     ·rcases y with y|y
      ·rcases plusaug42 with plusaug42|plusaug42
       ·linarith only[F,M,U,a0,a9,bad62,c6,d1,d6,plusaug30,plusaug42,plusrr4,plusv1,q,u,vb65]
       ·linarith only[A,F,P,U,a0,a9,b0,bad62,c0,d6,j,plusaug30,plusaug42,plusrcap,plusrhi,plusv1,q,score62,vb65,y]
      ·linarith only[A,D,P,a9,bad62,c0,j,plusaug30,plusrr4,plusv1,q,r,score62,vb65,y]
     ·rcases y with y|y
      ·rcases plusaug42 with plusaug42|plusaug42
       ·rcases f5 with f5|f5
        ·linarith only[a0,a9,b0,bad62,c0,c6,d1,f0,f5,j,plusaug30,plusaug42,plusrcap,plusrhi,plusv1,q,r,score62,u,vb65,y]
        ·rcases plusqrr with plusqrr|plusqrr
         ·linarith only[F,U,a9,bad62,c6,f5,plusaug30,plusaug42,plusqrr,plusrr4,plusv1,r,vb65]
         ·linarith only[F,I,U,a9,bad62,c6,d1,d3,d6,f5,plusaug30,plusaug42,plusqrr,plusrr4,plusv1,u,vb65]
       ·rcases plusrr6 with plusrr6|plusrr6
        ·rcases f5 with f5|f5
         ·rcases plusrr8 with plusrr8|plusrr8
          ·rcases plusqrr with plusqrr|plusqrr
           ·linarith only[U,a9,bad62,c2,c6,plusaug30,plusqrr,plusrcap,plusrhi,plusrr8,plusv1,q,r,score62,vb65]
           ·linarith only[F,I,a9,bad62,c0,c2,c6,d1,d6,f0,plusaug30,plusqrr,plusrcap,plusrhi,plusrr8,plusv1,q,score62,u,vb65]
          ·linarith only[A,U,b0,bad62,f5,h,j,plusaug30,plusaug42,plusrcap,plusrhi,plusrr8,plusv1,q,r,score62,vb65,y]
         ·rcases plusqrr with plusqrr|plusqrr
          ·linarith only[F,U,a9,bad62,c2,c6,f5,plusaug30,plusqrr,plusrr6,plusv1,r,vb65]
          ·linarith only[F,I,U,a9,bad62,c2,c6,d1,d3,d6,f5,plusaug30,plusqrr,plusrr6,plusv1,u,vb65]
        ·linarith only[A,P,U,b0,bad62,h,j,plusaug30,plusaug42,plusrcap,plusrhi,plusrr6,plusv1,q,r,score62,vb65,y]
      ·linarith only[A,D,P,a9,bad62,c0,j,plusaug30,plusrr4,plusv1,q,r,score62,vb65,y]
   ·rcases a6 with a6|a6
    ·linarith only[M,P,a0,a6,b0,bad62,c0,c6,d1,f1,h,h0,plusaug30,plusrcap,plusrhi,plusrr4,plusv1,r,score62,u,vb65]
    ·linarith only[P,a0,a6,b9,bad62,c0,c6,d1,d6,f1,h,plusaug30,plusrcap,plusrhi,plusrr4,plusv1,q,r,u,vb65]
  ·rcases e5 with e5|e5
   ·rcases e7 with e7|e7
    ·linarith only[a4,c0,c5,c6,e5,e7,h0,plusaug26,r]
    ·rcases y with y|y
     ·linarith only[M,P,a2,b0,b6,bad62,c6,d3,d6,e5,e7,f,f0,h0,j,plusaug26,plusrcap,plusrhi,plusv1,q,score62,y]
     ·rcases plusrr4 with plusrr4|plusrr4
      ·linarith only[D,P,a0,a2,a9,b6,bad62,e7,f,h,h0,j,plusaug29,plusaug30,plusrr4,plusv1,q,r,score62,y]
      ·rcases A with A|A
       ·linarith only[A,D,P,a0,a2,b6,bad62,c6,e7,f,h,h0,j,plusaug29,plusaug30,plusrcap,plusrhi,plusrr4,plusv1,q,r,y]
       ·rcases a6 with a6|a6
        ·linarith only[A,M,P,a2,a6,b0,bad62,c0,e5,f1,h,h0,j,plusaug29,plusaug30,plusrcap,plusrhi,plusrr4,plusv1,r,score62,y]
        ·linarith only[A,P,a2,a6,a9,b6,b9,bad62,c6,d1,e5,e7,f,f1,plusaug29,plusaug30,plusrcap,plusrhi,plusrr4,plusv1,q,r,u]
   ·rcases plusrr4 with plusrr4|plusrr4
    ·rcases y with y|y
     ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
      ·linarith only[plusaug29,plusboost63]
      ·linarith only[P,a0,a9,bad62,c0,c2,c6,d1,d6,f0,plusaug30,plusboost63,plusrcap,plusrhi,plusv1,q,r,score62,u]
      ·linarith only[P,a0,a9,b0,bad62,d1,d6,f0,h,j,plusaug29,plusaug30,plusboost63,plusrr4,plusv1,q,score62,u,y]
      ·rcases e7 with e7|e7
       ·linarith only[a4,c0,c5,e7,g8,plusboost63]
       ·rcases plusrr6 with plusrr6|plusrr6
        ·rcases U with U|U
         ·linarith only[F,P,U,a0,a9,b0,bad62,c6,d6,j,plusaug29,plusaug30,plusrr6,plusv1,q,y]
         ·rcases plusqrr with plusqrr|plusqrr
          ·linarith only[U,a9,bad62,c2,c6,plusaug29,plusaug30,plusboost63,plusqrr,plusrcap,plusrhi,plusrr6,plusv1,q,score62]
          ·rcases plusaug42 with plusaug42|plusaug42
           ·linarith only[I,U,a9,bad62,c6,d1,d3,d6,plusaug29,plusaug30,plusaug42,plusboost63,plusqrr,plusrcap,plusrhi,plusrr6,plusv1,q,score62,u]
           ·rcases rowX63 with rowX63|rowX63
            ·rcases f5 with f5|f5
             ·linarith only[I,a9,b0,bad62,c2,d6,f5,j,plusaug29,plusaug30,plusboost63,plusqrr,plusrcap,plusrhi,plusv1,q,score62,y]
             ·linarith only[I,U,rowX63,a0,a9,bad62,c2,d6,f5,plusaug29,plusaug30,plusboost63,plusqrr,plusrr6,plusv1,score62]
            ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
             ·linarith only[I,plusaug0,plusaug30]
             ·linarith only[P,plusaug0,plusaug42,q]
             ·linarith only[I,P,U,rowX63,a9,b0,bad62,c2,c6,d1,j,plusaug0,plusaug29,plusaug30,plusqrr,plusrcap,plusrhi,plusv1,q,score62,u,y]
        ·linarith only[P,a0,a9,b6,bad62,e5,e7,f,plusaug29,plusaug30,plusboost63,plusrcap,plusrhi,plusrr6,plusv1,q]
     ·linarith only[D,P,a0,bad62,c0,d1,d6,e5,g8,h,j,plusaug29,plusaug30,plusrr4,plusv1,q,r,score62,u,y]
    ·rcases y with y|y
     ·linarith only[F,M,P,a0,b0,bad62,c0,h,h0,j,plusaug29,plusaug30,plusrcap,plusrhi,plusrr4,plusv1,q,r,score62,y]
     ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
      ·linarith only[plusaug29,plusboost63]
      ·linarith only[P,a0,a9,bad62,c0,e5,g8,plusaug30,plusboost63,plusrcap,plusrhi,plusrr4,plusv1,q,r]
      ·rcases a6 with a6|a6
       ·linarith only[M,P,a0,a6,b0,bad62,c0,d1,f1,h,h0,j,plusaug29,plusaug30,plusrcap,plusrhi,plusrr4,plusv1,r,score62,u,y]
       ·linarith only[P,a0,a6,b9,bad62,c0,d1,d6,e5,f1,g8,h,plusaug29,plusaug30,plusboost63,plusrcap,plusrhi,plusrr4,plusv1,q,u]
      ·linarith only[P,a0,a9,bad62,c0,e5,g8,plusaug29,plusaug30,plusboost63,plusrcap,plusrhi,plusrr4,plusv1,q]
 ·rcases y with y|y
  ·rcases plusrr4 with plusrr4|plusrr4
   ·rcases A with A|A
    ·linarith only[A,P,a0,a9,b0,bad62,c2,d1,d6,f0,h,j,plusaug29,plusrr4,plusv1,score62,u,y]
    ·rcases plusaug30 with plusaug30|plusaug30
     ·rcases U with U|U
      ·linarith only[F,M,P,U,a0,a9,bad62,c2,c6,d1,d6,plusaug30,plusrr4,plusv1,u,vb65]
      ·rcases plusqrr with plusqrr|plusqrr
       ·linarith only[F,P,U,a9,bad62,c2,c6,plusaug30,plusqrr,plusrr4,plusv1,r,vb65]
       ·linarith only[F,I,P,U,a9,bad62,c2,c6,d1,d3,d6,plusaug30,plusqrr,plusrr4,plusv1,u,vb65]
     ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
      ·linarith only[plusaug29,plusboost63]
      ·linarith only[A,F,M,P,a0,a9,bad62,c0,c2,c6,d1,f0,plusaug30,plusboost63,plusrcap,plusrhi,plusrr4,plusv1,u]
      ·linarith only[A,M,P,a9,b0,bad62,c2,d1,d6,f0,j,plusaug29,plusaug30,plusboost63,plusrr4,plusv1,score62,u,y]
      ·rcases plusqrr with plusqrr|plusqrr
       ·linarith only[A,M,P,a9,bad62,c2,c6,plusaug29,plusaug30,plusboost63,plusqrr,plusrcap,plusrhi,plusv1,score62]
       ·linarith only[I,M,P,a9,b0,bad62,c2,d6,j,plusaug29,plusaug30,plusboost63,plusqrr,plusrcap,plusrhi,plusv1,score62,y]
   ·rcases a6 with a6|a6<;>linarith only[F,M,a0,a6,b0,bad62,c0,c2,f1,h,h0,j,plusaug29,plusrcap,plusrhi,plusrr4,plusv1,r,score62,vb65,y]
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases a3 with a3|a3
    ·linarith only[D,F,M,P,a0,a3,a9,bad62,c2,c6,h,h0,j,plusaug30,plusrcap,plusrhi,plusv1,r,vb65,y]
    ·linarith only[D,F,M,P,a0,a3,bad62,c0,c2,c6,d1,h0,j,plusaug30,plusrcap,plusrhi,plusv1,r,u,vb65,y]
   ·rcases plusrr4 with plusrr4|plusrr4
    ·linarith only[D,M,P,a0,a9,bad62,c0,c2,f0,h0,j,plusaug29,plusaug30,plusrr4,plusv1,r,score62,y]
    ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
     ·linarith only[plusaug29,plusboost63]
     ·linarith only[M,P,a0,a9,bad62,c0,c2,c6,h0,plusaug30,plusboost63,plusrcap,plusrhi,plusrr4,plusv1,r]
     ·rcases a3 with a3|a3
      ·linarith only[D,M,P,a0,a3,a9,bad62,c2,c6,h,h0,j,plusaug29,plusaug30,plusrcap,plusrhi,plusv1,r,score62,y]
      ·rcases rowX63 with rowX63|rowX63
       ·linarith only[P,rowX63,a0,a3,bad62,c0,c2,c6,h0,j,plusaug29,plusaug30,plusrcap,plusrhi,plusrr4,plusv1,r]
       ·rcases e5 with e5|e5
        ·rcases e7 with e7|e7
         ·linarith only[a4,c0,c5,c6,e5,e7,h0,plusaug26,r]
         ·linarith only[D,F,M,P,a0,a2,a3,b6,bad62,c2,c6,d1,e7,f,h0,j,plusaug29,plusaug30,plusrcap,plusrhi,plusv1,r,u,y]
        ·linarith only[F,M,P,rowX63,a9,bad62,c0,c2,d1,e5,g8,plusaug29,plusaug30,plusboost63,plusrcap,plusrhi,plusrr4,plusv1,r,u]
     ·linarith only[M,P,a0,a9,bad62,c0,c2,c6,h0,plusaug29,plusaug30,plusboost63,plusrcap,plusrhi,plusrr4,plusv1]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67QaRoot (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4≤Pay):
 0≤4*k-2*l+1*a+2*d-1*o+1*(a%2)+17*i-5*b+4*yy+2*T+2*v+1*Pay:=by
 have score62:=row62c r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine tree67QaRoot (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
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
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - tw;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - score62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - rootLoc;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
 ·clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
