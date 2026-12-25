import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64eb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a7:0≤ -i+e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (q:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (e1:0≤ a-o+2*R-T-2*g+uu)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (b8:0≤ -rA∨0≤ -2+rA)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug40:0≤ rA)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug57:0≤ -(R)+(1)∨0≤ (R)-(2))
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (pluscut12:0≤ (0)-(R-T-rA)∨0≤ (R-T-rA)-(4))
 (pluscut13:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (pluscut16:0≤ (-4)-(R-T-rA)∨0≤ (R-T-rA)-(0))
 (pluscut21:0≤ (-4)-(yy-1*g+yr)∨0≤ (yy-1*g+yr)-(0))
 (pluscut23:0≤ (2)-(2*g-1*uu)∨0≤ (2*g-1*uu)-(4))
 (pluscut25:0≤ (0)-(2*g-1*uu)∨0≤ (2*g-1*uu)-(2))
 (pluscut4:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut9:0≤ (-12)-(xr)∨0≤ (xr)-(-8))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z):
 0≤1*k+1*a+1*d+1*z+1*i+1*v:=by
 by_contra! bad62
 rcases pluscut16 with pluscut16|pluscut16
 ·rcases plusaug55 with plusaug55|plusaug55
  ·rcases c4 with c4|c4
   ·rcases a2 with a2|a2
    ·linarith only[G,J,L,a2,c4,j,plusaug26,plusaug55,w,y]
    ·rcases pluscut21 with pluscut21|pluscut21
     ·linarith only[Q,bad62,c2,d5,h,j,p,plusaug14,plusaug26,plusaug55,pluscut16,pluscut21,plusyz,w,y]
     ·rcases plusred with plusred|plusred
      ·linarith only[V,c4,d3,j,plusred]
      ·linarith only[V,a2,c4,d3,j,pluscut21,plusred]
   ·rcases plusparA with plusparA|plusparA|plusparA
    ·linarith only[G,Q,bad62,c4,h,plusaug26,plusaug55,pluscut16,plusparA,plusyz,w]
    ·linarith only[G,Q,bad62,c4,d3,h,plusaug26,pluscut16,plusparA,plusyz,w]
    ·linarith only[G,Q,bad62,c4,d3,h,plusaug26,plusaug55,pluscut16,plusparA,w]
  ·rcases pluscut13 with pluscut13|pluscut13
   ·linarith only[J,L,Q,bad62,d3,d8,h,j,plusaug14,plusaug26,pluscut13,pluscut16,plusyz,w]
   ·rcases plusparK with plusparK|plusparK
    ·linarith only[B,E,d3,d8,plusaug55,pluscut13,plusparK,w]
    ·linarith only[G,Q,bad62,d8,h,j,plusaug55,pluscut16,plusparK,plusyz,w,y]
 ·rcases pluscut12 with pluscut12|pluscut12
  ·rcases pluscut13 with pluscut13|pluscut13
   ·rcases plusparK with plusparK|plusparK
    ·rcases plusaug57 with plusaug57|plusaug57
     ·rcases plusparA with plusparA|plusparA|plusparA
      ·linarith only[J,L,d3,plusaug26,plusaug57,pluscut13,plusparA,w]
      ·linarith only[bad62,j,plusaug26,pluscut16,plusparA,plusyz,r,t,y]
      ·linarith only[J,L,bad62,d3,h,j,plusaug26,plusaug57,pluscut13,plusparA,r,w,y]
     ·rcases pluscut4 with pluscut4|pluscut4
      ·linarith only[J,L,Q,bad62,d3,d8,h,j,plusaug14,plusaug26,pluscut12,pluscut4,plusyz,w]
      ·linarith only[B,E,d3,d8,plusaug57,pluscut4,plusparK,w]
    ·linarith only[J,L,Q,bad62,d8,h,j,pluscut12,pluscut13,plusparK,plusyz,r,y]
   ·rcases plusaug55 with plusaug55|plusaug55
    ·rcases a2 with a2|a2
     ·rcases plusparA with plusparA|plusparA|plusparA
      ·linarith only[G,J,L,a2,plusaug26,plusaug55,plusparA,w]
      ·linarith only[bad62,j,plusaug26,pluscut16,plusparA,plusyz,r,t,y]
      ·linarith only[G,J,L,a2,bad62,j,plusaug26,plusaug55,pluscut16,plusparA,r,t,w,y]
     ·rcases pluscut21 with pluscut21|pluscut21
      ·linarith only[Q,bad62,c2,d5,h,j,p,plusaug14,plusaug26,plusaug55,pluscut12,pluscut21,plusyz,w,y]
      ·rcases pluscut25 with pluscut25|pluscut25
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·rcases plusred with plusred|plusred
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[G,V,a2,a7,bad62,c2,d0,j,plusaug2,plusaug55,plusparA,plusred,plusyz,score62]
          ·linarith only[G,V,a2,bad62,c2,d0,plusaug2,plusaug26,plusaug55,plusparA,plusred,plusyz,score62]
          ·linarith only[plusaug2,plusred]
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·linarith only[G,V,a2,a7,bad62,c2,d0,j,plusaug2,plusaug55,pluscut21,plusparA,plusred,plusyz,score62]
          ·linarith only[G,V,a2,bad62,c2,d0,plusaug2,plusaug26,plusaug55,pluscut21,plusparA,plusred,plusyz,score62]
          ·linarith only[a2,plusaug2,pluscut21,plusred]
        ·linarith only[G,bad62,d2,j,plusaug26,plusaug40,pluscut16,pluscut25,plusparA,plusyz,r,t,w]
        ·linarith only[G,V,a2,bad62,c2,d0,d2,j,plusaug26,plusaug55,pluscut16,pluscut25,plusparA,r,score62,t,w]
       ·rcases plusparK with plusparK|plusparK
        ·linarith only[B,E,e1,j,plusaug26,plusaug55,pluscut13,pluscut25,plusparK,r,y]
        ·rcases plusred with plusred|plusred
         ·rcases q with q|q|q
          ·linarith only[C,V,bad62,d3,e1,j,plusaug26,plusaug55,pluscut16,pluscut25,plusparK,plusred,plusyz,q,t]
          ·linarith only[C,Q,V,a7,bad62,e1,h,j,plusaug55,pluscut12,pluscut25,plusparK,plusred,plusyz,q,r]
          ·linarith only[C,V,bad62,e1,j,plusaug55,pluscut16,pluscut25,plusparK,plusred,plusyz,q,r,t,y]
         ·rcases q with q|q|q
          ·linarith only[C,bad62,e1,j,plusaug26,plusaug55,pluscut16,pluscut25,plusparK,plusyz,q,t,y]
          ·linarith only[C,Q,V,a2,a7,bad62,e1,h,j,plusaug55,pluscut12,pluscut21,pluscut25,plusparK,plusred,plusyz,q,r]
          ·linarith only[C,V,a2,bad62,e1,j,plusaug55,pluscut16,pluscut21,pluscut25,plusparK,plusred,plusyz,q,t,w,y]
    ·rcases plusparK with plusparK|plusparK
     ·linarith only[B,E,d3,d8,plusaug55,pluscut13,plusparK,w]
     ·rcases pluscut25 with pluscut25|pluscut25
      ·linarith only[bad62,d2,d8,h,j,plusaug55,pluscut16,pluscut25,plusparK,plusyz,r,t]
      ·rcases b8 with b8|b8
       ·linarith only[b8,bad62,d3,d8,e1,j,pluscut12,pluscut25,plusparK,plusyz,t,w,y]
       ·rcases pluscut23 with pluscut23|pluscut23
        ·rcases c4 with c4|c4
         ·linarith only[b8,c4,d2,d8,j,plusaug55,pluscut16,pluscut23]
         ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
          ·linarith only[a7,bad62,c4,d8,plusaug0,pluscut16,plusyz,r,t]
          ·rcases q with q|q|q
           ·linarith only[B,C,E,b8,bad62,c4,d8,pluscut13,pluscut16,plusyz,q,r,t]
           ·rcases plusaug56 with plusaug56|plusaug56
            ·linarith only[C,Q,V,a7,bad62,c4,e1,h,plusaug0,plusaug56,pluscut12,pluscut25,plusparK,plusyz,q,r]
            ·linarith only[B,E,bad62,c4,d8,h,plusaug56,pluscut13,pluscut16,plusyz,r,t]
           ·linarith only[B,C,E,V,b8,bad62,d2,d8,plusaug0,pluscut13,pluscut16,pluscut23,plusparK,plusyz,q,t,w]
          ·linarith only[B,E,Q,bad62,c4,d8,e1,h,plusaug0,pluscut12,pluscut13,pluscut25,plusyz,r]
        ·linarith only[B,E,Q,bad62,d8,e1,h,j,pluscut12,pluscut13,pluscut23,plusyz,r,y]
  ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
   ·linarith only[a7,bad62,d8,j,plusaug2,pluscut12,plusyz,r,t,y]
   ·linarith only[bad62,d8,plusaug2,plusaug26,pluscut12,plusyz,r,t,y]
   ·rcases pluscut4 with pluscut4|pluscut4
    ·rcases plusparK with plusparK|plusparK
     ·rcases b8 with b8|b8
      ·linarith only[J,L,b8,bad62,d3,d8,j,plusaug14,plusaug26,pluscut4,plusyz,r,t,w]
      ·rcases pluscut9 with pluscut9|pluscut9
       ·linarith only[J,L,bad62,d3,d8,h,j,plusaug14,plusaug26,pluscut9,plusyz,r,w]
       ·linarith only[B,E,b8,d8,plusaug26,pluscut12,pluscut9,plusparK,r]
     ·linarith only[J,L,bad62,d8,h,j,plusaug14,plusaug26,pluscut4,plusparK,plusyz,r]
    ·rcases plusparK with plusparK|plusparK
     ·linarith only[B,E,d8,plusaug26,plusaug40,pluscut12,pluscut4,plusparK,r]
     ·rcases b8 with b8|b8
      ·rcases pluscut13 with pluscut13|pluscut13
       ·linarith only[J,L,b8,bad62,d8,j,plusaug14,plusaug26,pluscut13,plusparK,plusyz,r,t]
       ·rcases plusaug86 with plusaug86|plusaug86
        ·linarith only[B,E,d8,plusaug26,plusaug40,plusaug86,pluscut12,pluscut13,r]
        ·rcases a2 with a2|a2
         ·linarith only[J,L,a2,b8,bad62,d8,j,plusaug14,plusaug26,plusaug86,plusyz,r,t]
         ·rcases pluscut21 with pluscut21|pluscut21
          ·linarith only[b8,bad62,c2,d5,d8,j,p,plusaug14,plusaug26,plusaug86,pluscut21,plusyz,r,t,w]
          ·rcases plusred with plusred|plusred
           ·linarith only[plusaug2,plusred]
           ·linarith only[a2,plusaug2,pluscut21,plusred]
      ·rcases plusaug86 with plusaug86|plusaug86
       ·linarith only[B,E,b8,d8,plusaug26,plusaug86,pluscut12,pluscut4,r]
       ·rcases pluscut13 with pluscut13|pluscut13
        ·linarith only[J,L,bad62,d8,h,j,plusaug14,plusaug26,plusaug86,pluscut13,plusyz,r]
        ·rcases plusaug56 with plusaug56|plusaug56
         ·rcases a2 with a2|a2
          ·linarith only[J,L,a2,b8,bad62,j,plusaug26,plusaug56,pluscut12,plusyz,r,t,y]
          ·rcases plusaug92 with plusaug92|plusaug92
           ·linarith only[J,L,b8,bad62,j,plusaug26,plusaug56,plusaug92,pluscut12,plusyz,r,t,y]
           ·rcases plusaug55 with plusaug55|plusaug55
            ·rcases pluscut21 with pluscut21|pluscut21
             ·linarith only[bad62,c2,d0,j,p,plusaug14,plusaug26,plusaug55,pluscut21,plusyz,score62]
             ·rcases plusred with plusred|plusred
              ·linarith only[plusaug2,plusred]
              ·linarith only[a2,plusaug2,pluscut21,plusred]
            ·linarith only[B,E,bad62,d8,h,j,plusaug55,plusaug92,pluscut12,plusyz,r,t,y]
         ·linarith only[B,E,bad62,d8,h,j,plusaug56,pluscut12,pluscut13,plusyz,r,t,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤1*k+1*a+1*d+1*(a%2)+1*i+1*v:=by
 have score62:=row62g r pr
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine tree64eb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - score62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - red;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
