import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63qb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (f:0≤ i-b)
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (t:0≤ 1-i-H)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (b9:0≤ 1+2*d-o)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (c2:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a+2*d-3*o+2*i+2*m-π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (B:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -a+o+yy-R+g-zz)
 (d2:0≤ 1+yy+v-g)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (rowX63:0≤ 7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*yy+2*v)
 (d3:0≤ -2-k∨0≤ k)
 (b6:0≤ -a+z∨0≤ -2+a-z)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R):
 0≤2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v:=by
 by_contra! bad62
 rcases b6 with b6|b6
 ·rcases d3 with d3|d3
  ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
   ·linarith only[b1,d4,f,plusone62]
   ·linarith only[A,J,bad62,j,plusone62]
   ·linarith only[b6,e1,plusone62]
   ·rcases B with B|B|B
    ·linarith only[A,B,J,bad62,j]
    ·linarith only[B,plusone62]
    ·linarith only[B,b1,b8,d3,d4]
   ·linarith only[d3,plusone62]
   ·rcases B with B|B|B
    ·linarith only[A,B,J,bad62,j]
    ·rcases n with n|n|n
     ·linarith only[A,J,bad62,j,n]
     ·linarith only[A,B,G,I,K,rowX63,a3,b1,b9,bad62,d4,e1,e5,f,h,j,n,plusone62,t]
     ·linarith only[b1,b8,d4,n,plusone62]
    ·linarith only[B,b1,b8,d4,plusone62]
   ·rcases c9 with c9|c9
    ·rcases B with B|B|B
     ·linarith only[A,B,J,bad62,j]
     ·linarith only[A,B,J,bad62,c9,d3,f,j,plusone62,t]
     ·linarith only[B,b1,b8,d3,d4]
    ·rcases B with B|B|B
     ·linarith only[A,B,J,bad62,j]
     ·linarith only[A,B,rowX63,a3,b1,b9,bad62,c9,d3,d4,e1,j,old62,plusone62,t]
     ·linarith only[B,b1,b8,d3,d4]
  ·rcases c2 with c2|c2|c2
   ·linarith only[A,J,b6,bad62,c2,d3,d8,e1,f,j]
   ·rcases n with n|n|n
    ·linarith only[A,J,bad62,j,n]
    ·linarith only[A,J,b1,bad62,c2,d3,d8,f,j,n]
    ·linarith only[J,b1,bad62,c2,d4,d8,f,j,n]
   ·rcases n with n|n|n
    ·linarith only[A,J,bad62,j,n]
    ·linarith only[A,J,a5,b2,b6,b9,bad62,c2,d2,d3,d8,e1,e5,f,j,n,old62]
    ·linarith only[A,J,a5,b2,b6,b9,bad62,c2,d2,d3,d8,e1,e5,f,j,n,old62]
 ·rcases n with n|n|n
  ·linarith only[A,J,bad62,j,n]
  ·rcases d3 with d3|d3
   ·linarith only[A,G,I,K,rowX63,a3,b1,b6,b9,bad62,d3,d4,e5,f,h,j,n,t]
   ·linarith only[A,J,a3,a5,b6,b9,bad62,d2,d3,f,j,n,r]
  ·rcases c2 with c2|c2|c2
   ·linarith only[J,a3,a5,b1,b8,b9,bad62,c2,d2,d4,d8,e1,f,j,n,r]
   ·linarith only[J,b1,bad62,c2,d4,d8,f,j,n]
   ·linarith only[G,I,J,K,a5,b2,b9,bad62,c2,d2,d8,e1,e5,f,h,j,n,r,t]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤2*k-l+a+2*d-o-(a%2)+9*i-3*b+4*yy+T+2*v:=by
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
 refine tree63qb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r15 r18;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nd;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r40;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
