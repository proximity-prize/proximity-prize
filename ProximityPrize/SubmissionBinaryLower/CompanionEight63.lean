import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63eight {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (h:0≤ i-b)
 (n:0≤ -i+e)
 (a0:0≤ 1-e)
 (w:0≤ H)
 (r:0≤ 1-i-H)
 (G:0≤ a-z)
 (B:0≤ 1-z)
 (d2:0≤ m)
 (b6:0≤ 2*o+4*g-m)
 (y:0≤ k+2*i-m)
 (A:0≤ -2*d+o)
 (a7:0≤ -a-2*d+3*o+i)
 (a2:0≤ -g∨0≤ -yy)
 (v:0≤ -l+2*s-o)
 (W:0≤ k+3*i+T)
 (L:0≤ 1+4*R-e+π₀)
 (J:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (U:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (b1:0≤ -2*l+4*i+3*m)
 (D:0≤ 2*a+2*i+4*R+m)
 (t:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (c:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a4:0≤ -k+2*a+4*R-4*H+2*xr)
 (E:0≤ k-2*a-4*R+4*H-2*xr)
 (d0:0≤ l+2*a-o+4*R-2*g+2*yr)
 (c3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d6:0≤ a-o+2*R-T-2*g+uu)
 (d1:0≤ -a+o+yy-R+g-zz)
 (b9:0≤ -uu+zz∨0≤ -yr+zz)
 (b2:0≤ 9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)
 (K:0≤ 22*k-9*l-10*s+9*a+14*d-12*o+69*i-30*b+yy+4*R+4*H)
 (Q:0≤ -2-k∨0≤ k)
 (C:0≤ -b∨0≤ -1+b)
 (b3:0≤ -yr∨0≤ -4+yr)
 (x:0≤ -4-xr∨0≤ xr)
 (c8:0≤ -2*k-4*b+2*xr∨0≤ -4+2*k+4*b-2*xr)
 (c5:0≤ -4+k+2*z-xr∨0≤ -k-2*z+xr)
 (old62:0≤ 7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R)
 (score62:0≤ 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H):
 0≤4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H:=by
 by_contra! bad62
 rcases c8 with c8|c8
 ·rcases c5 with c5|c5
  ·linarith only[B,D,E,a7,b2,bad62,c5,c8,v,y]
  ·rcases C with C|C
   ·linarith only[C,D,E,a7,bad62,c5,old62,v,y]
   ·rcases b3 with b3|b3
    ·linarith only[C,D,E,a7,b3,b6,bad62,c8,d0,old62,r,v]
    ·rcases c with c|c|c
     ·linarith only[C,c]
     ·rcases b9 with b9|b9
      ·rcases a2 with a2|a2
       ·rcases J with J|J
        ·linarith only[A,B,D,E,J,L,a0,a2,b3,bad62,c,c3,c8,n,old62,r,score62,y]
        ·linarith only[A,D,E,G,J,L,a0,a2,b3,bad62,c,c3,c8,n,old62,r,score62,y]
       ·linarith only[A,B,D,E,G,K,W,a2,b3,b9,bad62,c,c3,c8,d1,d6,r,score62,w,y]
      ·rcases a2 with a2|a2
       ·rcases J with J|J
        ·linarith only[A,B,D,E,J,L,a0,a2,b3,bad62,c,c3,c8,n,old62,r,score62,y]
        ·linarith only[A,D,E,G,J,L,a0,a2,b3,bad62,c,c3,c8,n,old62,r,score62,y]
       ·linarith only[A,C,D,E,G,K,a2,b9,bad62,c,c5,c8,d0,d1,r,score62,v]
     ·linarith only[C,D,E,c,c8,r]
 ·rcases c5 with c5|c5
  ·rcases P with P|P
   ·rcases t with t|t
    ·rcases U with U|U
     ·linarith only[B,P,U,a4,b2,bad62,c5,h,old62,score62,w]
     ·linarith only[B,P,U,a0,a4,bad62,c5,h,n,old62,score62,t,w,y]
    ·rcases U with U|U
     ·linarith only[B,P,U,a4,b2,bad62,c5,h,old62,score62,w]
     ·linarith only[B,U,a4,b2,bad62,c5,h,old62,t,v,w,y]
   ·rcases Q with Q|Q
    ·linarith only[B,P,Q,a0,a7,b6,bad62,d2,n,old62,r,v]
    ·rcases x with x|x
     ·rcases U with U|U
      ·linarith only[B,Q,U,a4,a7,bad62,h,old62,score62,w,x]
      ·rcases t with t|t
       ·rcases c with c|c|c
        ·linarith only[B,P,Q,U,a4,a7,b2,bad62,c,score62,t,w,x]
        ·linarith only[B,Q,a4,a7,b1,bad62,c,h,old62,score62,w,x]
        ·linarith only[B,Q,U,a0,a4,bad62,c,h,n,old62,score62,t,w,x]
       ·linarith only[P,U,a4,t,x]
     ·rcases U with U|U
      ·linarith only[B,U,a4,b2,bad62,c5,h,old62,score62,w,x]
      ·rcases t with t|t
       ·linarith only[B,P,U,a0,a4,bad62,c5,h,n,old62,score62,t,w,x]
       ·linarith only[B,U,a4,b2,bad62,c5,h,old62,t,v,w,y]
  ·linarith only[a0,a4,a7,bad62,c5,c8,h,n,old62,v,w]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63eight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0≤4*k-2*l-s+a+d-o-4*(a%2)+17*i-8*b+R+4*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
 have score62:=row62l r pr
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
 refine tree63eight (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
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
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tv;omega
 ·clear * - pa;omega
 ·clear * - pe;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
