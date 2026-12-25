import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (B:0≤ H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (d0:0≤ z)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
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
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (J:0≤ 2+yy+v-g)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (r5:0≤ -xr+rE∨0≤ -4+xr-rE)
 (h7:0≤ -yy∨0≤ -1+yy)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (k7:0≤ 1-d∨0≤ -2+d)
 (k1:0≤ -rE∨0≤ -2+rE)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (v0:0≤ -12-R+T+2*zz∨0≤ 8+R-T-2*zz)
 (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug78:0≤ -(g)+(1)∨0≤ (g)-(2))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut7:0≤ (-2)-(a-1*z+2*R)∨0≤ (a-1*z+2*R)-(0))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1):
 0≤2*k-1*l+1*z+8*i-1*b+4*yy+1*T+2*v:=by
 by_contra! bad62
 rcases n with n|n
 ·rcases d4 with d4|d4
  ·rcases a1 with a1|a1
   ·rcases plusaug30 with plusaug30|plusaug30
    ·linarith only[C,E,J,L,S,a1,bad62,d0,d3,e5,n,plusaug30]
    ·linarith only[C,E,J,L,S,a1,bad62,d0,e5,n,plusaug29,plusaug30]
   ·linarith only[B,C,E,J,L,S,a1,a2,a6,bad62,c0,d0,d3,d4,h,n,plusaug29,q]
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases pluscut7 with pluscut7|pluscut7
    ·rcases W with W|W
     ·rcases a1 with a1|a1
      ·linarith only[C,E,J,L,S,a1,bad62,d0,d3,e5,n,plusaug30]
      ·linarith only[B,C,E,J,L,S,W,a1,a3,bad62,c0,c4,d4,g5,h,n,plusaug30,pluscut7,plush1]
     ·linarith only[C,J,L,S,W,bad62,d3,e5,g5,n,plusaug30,pluscut7,x]
    ·rcases a1 with a1|a1
     ·linarith only[C,E,J,L,S,a1,bad62,d0,d3,e5,n,plusaug30]
     ·linarith only[C,E,J,L,S,a1,bad62,d0,d3,d4,h,n,plusaug30,pluscut7]
   ·rcases r5 with r5|r5
    ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
     ·linarith only[plusaug29,plusboost63]
     ·rcases a1 with a1|a1
      ·linarith only[C,E,J,L,S,a1,bad62,d0,e5,n,plusaug30,plusboost63]
      ·linarith only[B,C,E,J,L,S,a1,a3,bad62,c0,d0,d4,e5,h,n,plusaug30,plusboost63,r5]
     ·linarith only[C,E,J,L,S,bad62,d0,e5,n,plusaug29,plusaug30,plusboost63]
     ·rcases a1 with a1|a1
      ·linarith only[E,J,L,S,a1,bad62,d0,e5,n,plusaug29,plusaug30,plusboost63]
      ·linarith only[B,E,J,L,S,a1,a3,bad62,c0,d0,d4,e5,h,n,plusaug29,plusaug30,plusboost63,r5]
    ·rcases a1 with a1|a1
     ·linarith only[C,E,J,L,S,a1,bad62,d0,e5,n,plusaug29,plusaug30]
     ·rcases W with W|W
      ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
       ·linarith only[plusaug29,plusboost63]
       ·linarith only[B,C,E,J,L,S,W,a1,a3,bad62,c0,c4,d0,d4,g5,h,n,plusaug30,plusboost63,plush1]
       ·linarith only[C,L,W,a1,bad62,c4,d0,g5,plusaug29,plusaug30,plusboost63,plush1,r5]
       ·linarith only[B,E,J,L,S,W,a1,a3,bad62,c0,c4,d0,d4,g5,h,n,plusaug29,plusaug30,plusboost63,plush1]
      ·linarith only[C,E,J,L,S,W,a1,bad62,c4,d0,d4,d8,g0,g5,h,n,plusaug29,plusaug30,plush1,q,r5,x]
 ·rcases r5 with r5|r5
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases a1 with a1|a1
    ·linarith only[C,L,V,a1,bad62,d0,d3,e5,n,plusaug30,t]
    ·rcases d4 with d4|d4
     ·linarith only[B,C,E,L,V,a1,a2,bad62,c0,d0,d3,d4,g0,h,n,plusaug30,q,t]
     ·rcases pluscut7 with pluscut7|pluscut7
      ·linarith only[B,C,L,V,a3,bad62,c0,e5,n,plusaug30,pluscut7,r5,t]
      ·linarith only[C,L,V,a1,bad62,d0,d3,d4,h,n,plusaug30,pluscut7,t]
   ·rcases a1 with a1|a1
    ·linarith only[C,L,V,a1,bad62,d0,e5,n,plusaug29,plusaug30,t]
    ·rcases d4 with d4|d4
     ·linarith only[B,C,L,V,a1,bad62,c0,d0,d4,e5,h,n,plusaug29,plusaug30,t]
     ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
      ·linarith only[plusaug29,plusboost63]
      ·linarith only[B,C,L,V,a1,a3,bad62,c0,d0,d4,e5,h,n,plusaug30,plusboost63,r5,t]
      ·linarith only[C,L,V,bad62,d0,e5,n,plusaug29,plusaug30,plusboost63,t]
      ·linarith only[B,L,V,a1,a3,bad62,c0,d0,d4,e5,h,n,plusaug29,plusaug30,plusboost63,r5,t]
  ·rcases a1 with a1|a1
   ·rcases plusaug30 with plusaug30|plusaug30
    ·linarith only[C,L,V,a1,bad62,d0,d3,e5,n,plusaug30,t]
    ·linarith only[C,L,V,a1,bad62,d0,e5,n,plusaug29,plusaug30,t]
   ·rcases W with W|W
    ·rcases d4 with d4|d4
     ·linarith only[B,C,L,V,W,a1,bad62,c0,c4,d0,d3,d4,g5,h,n,plusaug29,plush1,r5,t]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases pluscut7 with pluscut7|pluscut7
       ·linarith only[B,C,L,V,W,a1,a3,bad62,c0,c4,d4,g5,h,n,plusaug30,pluscut7,plush1,t]
       ·linarith only[C,L,V,a1,bad62,d0,d3,d4,h,n,plusaug30,pluscut7,t]
      ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
       ·linarith only[plusaug29,plusboost63]
       ·linarith only[B,C,L,V,W,a1,a3,bad62,c0,c4,d0,d4,g5,h,n,plusaug30,plusboost63,plush1,t]
       ·linarith only[C,L,W,a1,bad62,c4,d0,g5,plusaug29,plusaug30,plusboost63,plush1,r5]
       ·linarith only[B,L,V,W,a1,a3,bad62,c0,c4,d0,d4,g5,h,n,plusaug29,plusaug30,plusboost63,plush1,t]
    ·rcases p0 with p0|p0
     ·rcases k7 with k7|k7
      ·linarith only[B,C,L,V,W,a1,a3,a6,bad62,c0,c4,d0,d3,k7,n,p0,plusaug29,plush1,q,r5,t,x]
      ·rcases l0 with l0|l0
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases d4 with d4|d4
         ·linarith only[B,C,L,V,W,a1,b5,bad62,c0,c4,d0,d3,d4,g5,h,k7,l0,p0,plusaug30,r5,t,x]
         ·linarith only[B,C,L,V,W,a1,a3,bad62,c0,c4,d0,d3,d4,g0,g5,h,l0,p0,plusaug30,q,t,x]
        ·rcases d4 with d4|d4
         ·linarith only[B,C,L,V,W,a1,a6,bad62,c0,c4,d0,d4,g5,h,k7,l0,p0,plusaug29,plusaug30,q,r5,t,x]
         ·linarith only[B,C,L,V,W,a1,a3,bad62,c0,c4,d0,d4,g0,g5,h,l0,p0,plusaug29,plusaug30,q,t,x]
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases pluscut7 with pluscut7|pluscut7
         ·rcases v0 with v0|v0
          ·rcases d4 with d4|d4
           ·linarith only[B,C,L,V,W,a1,b5,bad62,c0,c4,d0,d3,d4,g5,h,l0,n,plusaug30,plush1,t,x]
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·linarith only[B,J,L,S,W,a1,a6,bad62,c4,d0,d3,d4,d8,g5,h,l0,plusaug30,plush1,plusparA,q,t,v0]
            ·linarith only[B,C,J,L,S,W,a1,bad62,c4,d0,d3,d4,d8,g5,h,l0,plusaug30,plush1,plusparA,t,v0]
            ·linarith only[B,C,J,L,S,W,a1,a6,bad62,c4,d3,d4,d8,g5,h,l0,plusaug30,plush1,plusparA,q,t,v0]
          ·rcases h7 with h7|h7
           ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
            ·rcases k1 with k1|k1
             ·rcases d4 with d4|d4
              ·linarith only[B,F,L,W,a1,b5,bad62,c0,d0,d4,g0,g5,h,l0,n,plusaug0,plusaug30,pluscut7,plush1,q,t,v0,x]
              ·linarith only[B,C,L,V,W,a1,a6,bad62,c0,c4,d4,g5,h,k1,n,plusaug0,plusaug30,pluscut7,plush1,q,t,v0,x]
             ·linarith only[J,L,M,S,W,a1,b5,bad62,c4,d0,d3,d8,g5,h7,k1,l0,p0,plusaug0,plusaug30,pluscut7,v0]
            ·linarith only[L,V,W,a1,a6,b5,bad62,c4,d3,g5,l0,n,plusaug0,plusaug30,pluscut7,plush1,q,t,v0,x]
            ·linarith only[J,L,S,W,a1,a6,bad62,c4,d0,d3,h7,l0,p0,plusaug0,plusaug30,pluscut7,plush1,q,v0,x]
           ·rcases d4 with d4|d4
            ·linarith only[B,F,L,V,W,a1,b5,bad62,c0,d0,d4,g0,g5,h,h7,l0,n,plusaug30,pluscut7,plush1,q,v0,x]
            ·linarith only[B,C,L,V,W,a1,a3,bad62,c0,c4,d0,d3,d4,g0,g5,h,h7,n,plusaug30,plush1,q,v0,x]
         ·rcases d4 with d4|d4
          ·linarith only[B,C,L,V,W,a1,a6,bad62,c0,c4,d0,d3,d4,g5,h,l0,n,plusaug30,pluscut7,plush1,q,t,x]
          ·linarith only[C,L,V,a1,bad62,d0,d3,d4,h,n,plusaug30,pluscut7,t]
        ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
         ·linarith only[plusaug0,plusaug30,x]
         ·rcases d4 with d4|d4
          ·linarith only[B,C,L,V,W,a1,bad62,c0,c4,d0,d4,g0,g5,h,l0,n,plusaug0,plusaug29,plusaug30,plush1,q,t,x]
          ·linarith only[C,L,V,W,a1,bad62,c4,d0,d4,d8,g0,g5,h,n,p0,plusaug0,plusaug29,plusaug30,q,t,x]
         ·rcases d4 with d4|d4
          ·linarith only[B,C,L,V,W,a1,b5,bad62,c0,c4,d0,d4,h,l0,n,plusaug0,plusaug29,plusaug30,plush1,t,x]
          ·linarith only[C,J,L,S,W,a1,a6,bad62,c4,d0,d4,h,p0,plusaug0,plusaug29,plusaug30,q,t,x]
     ·rcases d4 with d4|d4
      ·linarith only[B,C,E,L,V,a1,a6,bad62,c0,c4,d0,d3,d4,g5,h,n,p0,plusaug29,plush1,q,r5,t]
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases pluscut7 with pluscut7|pluscut7
        ·rcases k7 with k7|k7
         ·linarith only[B,C,L,V,W,a1,a3,a6,bad62,c0,c4,d0,d4,h,k7,n,plusaug30,pluscut7,plush1,q,r5,t,x]
         ·rcases plusaug78 with plusaug78|plusaug78
          ·linarith only[L,V,W,a1,a6,bad62,c4,d3,g5,k7,n,p0,plusaug30,plusaug78,pluscut7,plush1,q,r5,t,x]
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·linarith only[B,F,L,V,a3,bad62,c0,d0,d3,d4,g5,h,k7,p0,plusaug30,plusaug78,pluscut7,plush1,plusparA,t]
           ·linarith only[B,C,L,V,a1,a3,bad62,c0,d0,d4,h,p0,plusaug30,plusaug78,pluscut7,plush1,plusparA,t]
           ·linarith only[B,C,J,L,V,a1,a3,a6,bad62,c0,c4,d3,d4,g5,h,p0,plusaug30,plusaug78,plush1,plusparA,q,t]
        ·linarith only[C,L,V,a1,bad62,d0,d3,d4,h,n,plusaug30,pluscut7,t]
       ·rcases plusaug78 with plusaug78|plusaug78
        ·linarith only[C,L,V,W,a1,a6,bad62,d0,d4,g5,h,n,p0,plusaug29,plusaug30,plusaug78,plush1,q,r5,t,x]
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·linarith only[plusaug29,plusboost63]
         ·linarith only[B,C,J,L,V,a1,a3,b5,bad62,c0,d0,d4,h,p0,plusaug30,plusaug78,plusboost63,plush1,t]
         ·linarith only[C,L,V,a1,a2,a6,b5,bad62,c4,d0,p0,plusaug29,plusaug30,plusaug78,plusboost63,plush1,q,r5,t]
         ·linarith only[B,J,L,V,a1,a3,b5,bad62,c0,d0,d4,h,p0,plusaug29,plusaug30,plusaug78,plusboost63,plush1,t]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤2*k-1*l+1*(a%2)+8*i-1*b+4*yy+1*T+2*v:=by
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
 refine tree64haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r11;omega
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
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
