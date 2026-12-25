import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree66fourU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA fee:ℤ}
 (w:0≤ i)
 (m2:0≤ b)
 (g9:0≤ 1-e)
 (j:0≤ H)
 (c6:0≤ 1-i-H)
 (b3:0≤ -H+e)
 (y:0≤ a-z)
 (t:0≤ 1-z)
 (p9:0≤ m)
 (f3:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (d6:0≤ -2*d+o)
 (b6:0≤ -a-2*d+3*o+i)
 (x:0≤ g)
 (f:0≤ yy)
 (g6:0≤ -g∨0≤ -yy)
 (J:0≤ -l+2*s-o)
 (a8:0≤ -d+o-z+i)
 (u:0≤ k+3*i+T)
 (h6:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (I:0≤ -k+2*a+4*R-4*H+2*xr)
 (a0:0≤ k-2*a-4*R+4*H-2*xr)
 (A:0≤ l+2*a-o+4*R-2*g+2*yr)
 (P:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c0:0≤ a-o+2*R-T-2*g+uu)
 (e4:0≤ -a+o+yy-R+g-zz)
 (c4:0≤ -uu+zz∨0≤ -yr+zz)
 (b2:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (L:0≤ 4-R-T+v)
 (a5:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (b0:0≤ 4-rA)
 (b4:0≤ -R-T+v+rA)
 (d0:0≤ -k-2*z∨0≤ -4+k+2*z)
 (d9:0≤ -i∨0≤ -1+i)
 (g0:0≤ -8-R+T+rA∨0≤ R-T-rA)
 (l1:0≤ -k-2*z+rA∨0≤ -4+k+2*z-rA)
 (old62:0≤ 14*k-l-12*s+5*a+8*d-4*o-4*z+47*i-8*b+4*yy+2*R+4*H+2*v)
 (score62:0≤ 3*k-2*s+a+d+z+8*i+v)
 (plusaug128:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(8))
 (plusaug99:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusmiY:0≤ (yr)∨0≤ -(yr)-8)
 (plusplX:0≤ -(xr)∨0≤ (xr)-8)
 (plusplY:0≤ -(yr)∨0≤ (yr)-8):
 0≤3*k-1*l+1*a-1*d-3*z+12*i+1*H+1*v:=by
 by_contra! bad62
 rcases d0 with d0|d0
 ·linarith only[C,J,bad62,d0,d6,j,p9,score62]
 ·rcases g0 with g0|g0
  ·rcases plusplY with plusplY|plusplY
   ·linarith only[A,J,L,a5,b0,b6,bad62,d0,d6,g0,j,plusplY,t,w,x]
   ·rcases b2 with b2|b2
    ·rcases plusplX with plusplX|plusplX
     ·rcases plusaug128 with plusaug128|plusaug128
      ·linarith only[I,J,L,P,a5,b2,bad62,d0,d6,j,m2,old62,plusaug128,plusplX,plusplY,t,u,w]
      ·rcases g6 with g6|g6
       ·linarith only[f,g6,plusaug128]
       ·rcases c4 with c4|c4
        ·linarith only[b0,c0,c4,e4,g0,plusaug128]
        ·linarith only[A,I,J,L,a5,b0,bad62,c4,d0,d6,e4,g0,g6,j,plusplX,t,w]
     ·linarith only[C,J,L,a0,a5,b0,b6,bad62,c1,c6,d6,g0,plusplX,t,u,w]
    ·linarith only[C,L,P,b0,b2,bad62,c1,d0,d6,g0,j,plusplY,t,u,w,x]
  ·rcases plusmiY with plusmiY|plusmiY
   ·rcases plusplX with plusplX|plusplX
    ·rcases b2 with b2|b2
     ·linarith only[I,a8,b2,b4,bad62,d0,f,g0,j,plusplX,t,u,w]
     ·rcases l1 with l1|l1
      ·rcases d9 with d9|d9
       ·rcases plusaug99 with plusaug99|plusaug99
        ·linarith only[P,b2,b4,bad62,d0,d6,d9,g0,j,l1,plusaug99,plusmiY,u,x,y]
        ·linarith only[J,b0,bad62,d6,j,l1,plusaug99,score62,w]
       ·linarith only[J,bad62,d6,d9,j,score62,t]
      ·linarith only[I,J,P,a5,b2,b4,bad62,d6,j,l1,plusmiY,plusplX,t,u,w,y]
    ·rcases plusaug128 with plusaug128|plusaug128
     ·rcases g6 with g6|g6
      ·rcases rowX63 with rowX63|rowX63
       ·linarith only[J,P,rowX63,a0,a5,b4,bad62,d6,f3,g0,g6,h6,j,plusmiY,plusplX,t,u,w]
       ·linarith only[J,L,rowX63,a0,a5,b3,bad62,c1,d6,g6,g9,h6,plusplX,t,u,w,y]
      ·rcases rowX63 with rowX63|rowX63
       ·linarith only[J,P,rowX63,a0,b4,bad62,d6,f3,g0,g6,h6,j,m2,old62,plusaug128,plusmiY,plusplX,t,u,w]
       ·linarith only[J,L,rowX63,a0,b3,bad62,c1,d6,g6,g9,h6,m2,old62,plusaug128,plusplX,t,u,w,y]
     ·rcases b2 with b2|b2
      ·linarith only[C,a0,a8,b2,b4,bad62,c1,f,g0,plusplX,t,u,w]
      ·linarith only[C,J,L,a5,a8,b2,bad62,c1,d6,f,j,plusaug128,t,u,w,y]
   ·linarith only[A,J,L,a5,a8,bad62,d0,d6,j,plusmiY,t,u,w,x,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66fourU (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .four k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .four false (k+4*H) o l a g yy R T v fee):
 0≤3*k-1*l+1*a-1*d-3*(a%2)+12*i+1*H+1*v:=by
 have old62:=row_k r pr
 simp only[grade] at old62
 have score62:=row62k r pr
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
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,⟨a₅,a₆,a₇⟩⟩:=det
 refine tree66fourU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
 ·clear * - r32 r30 na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
