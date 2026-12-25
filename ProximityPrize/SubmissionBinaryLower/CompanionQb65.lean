import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65qb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (d6:0≤ k+2*i-m)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (d7:0≤ -d+o-z+i)
 (A:0≤ k+3*i+T)
 (r:0≤ -2*l+4*i+3*m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (a1:0≤ -H∨0≤ -1+H)
 (c5:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusnnB:0≤ b):
 0≤1*k-1*l+1*o-2*z+5*i+2*yy-1*R+1*v:=by
 by_contra! bad62
 rcases c5 with c5|c5
 ·rcases d1 with d1|d1
  ·linarith only[N,a8,bad62,d1,d6,e1,h,r]
  ·rcases w with w|w
   ·rcases b3 with b3|b3
    ·rcases plusintI with plusintI|plusintI
     ·rcases c9 with c9|c9
      ·linarith only[A,D,J,V,a0,b3,b8,b9,bad62,c5,c9,d5,d6,d7,j,plusintI,plusnnB,w]
      ·rcases a1 with a1|a1
       ·linarith only[A,D,a0,a1,a3,b3,b9,c5,c9,d5,d7,e1,plusintI]
       ·linarith only[A,D,F,V,a1,a8,b0,b3,b8,bad62,d5,d6,e1,h,w]
     ·linarith only[A,D,F,V,a0,a8,b3,bad62,d1,d5,h,plusintI,w,y]
    ·rcases plusintI with plusintI|plusintI
     ·linarith only[D,F,J,a5,b3,b8,b9,bad62,d6,d7,d9,j,old62,plusintI,plusnnB,r]
     ·linarith only[D,J,V,a0,a5,a8,b3,b9,bad62,d1,d2,d9,j,plusintI,plusnnB,u,w,y]
   ·rcases b3 with b3|b3
    ·rcases plusintI with plusintI|plusintI
     ·linarith only[A,D,J,a0,b3,b8,b9,bad62,c5,d5,d6,d7,j,plusintI,plusnnB,w]
     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
      ·linarith only[A,D,J,a0,a5,b3,b9,bad62,d1,d2,d4,d5,e1,j,plusadv12,plusintI,plusnnB,r,u,w]
      ·linarith only[F,a0,a8,bad62,d1,h,old62,plusadv12,plusintI,plusnnB,r]
      ·linarith only[D,J,a5,a8,b9,bad62,d2,d4,e1,j,plusadv12,plusintI,plusnnB,r,u,w]
      ·linarith only[a8,b1,bad62,d6,old62,plusadv12,plusnnB]
    ·rcases plusintI with plusintI|plusintI
     ·linarith only[D,F,J,a5,b3,b8,b9,bad62,d6,d7,d9,j,old62,plusintI,plusnnB,r]
     ·linarith only[D,J,a0,a5,a8,b3,b9,bad62,d1,d9,e1,j,plusintI,plusnnB,u]
 ·rcases w with w|w
  ·rcases b3 with b3|b3
   ·linarith only[A,D,N,V,a8,b0,b3,bad62,c5,d5,h,w,y]
   ·linarith only[D,J,N,a5,a8,b3,b9,bad62,c5,d6,d7,d9,j,plusnnB,r,u]
  ·rcases d1 with d1|d1
   ·linarith only[N,a8,bad62,d1,d6,e1,h,r]
   ·rcases b3 with b3|b3
    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
     ·linarith only[A,D,J,N,b3,b9,bad62,c5,d1,d4,d5,d7,h,j,plusadv12,plusnnB,r,u,w]
     ·linarith only[N,a8,b0,bad62,c5,d1,h,old62,plusadv12,plusnnB,r]
     ·linarith only[A,D,J,a5,a8,b3,b9,bad62,d2,d4,d5,d7,e1,j,plusadv12,plusnnB,r,w]
     ·linarith only[a8,b1,bad62,d6,old62,plusadv12,plusnnB]
    ·linarith only[D,J,a5,a8,b3,b9,bad62,c5,d1,d7,d9,j,old62,plusnnB,u]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤1*k-1*l+1*o-2*(a%2)+5*i+2*yy-1*R+1*v:=by
 have old62:=row_d r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine tree65qb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nc;omega
 ·clear * - pa;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - ;omega
 ·clear * - r3;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
