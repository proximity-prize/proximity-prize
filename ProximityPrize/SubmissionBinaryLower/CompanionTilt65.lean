import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65tilt {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (f:0≤ i-b)
 (p:0≤ H)
 (M:0≤ a)
 (q:0≤ a-z)
 (a1:0≤ 1-z)
 (f8:0≤ m)
 (c4:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (B:0≤ -a-2*d+3*o+i)
 (b0:0≤ g)
 (L:0≤ yy)
 (h:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (I:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (r:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (n:0≤ -k+2*a+4*R-4*H+2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ 2+2*w)
 (u:0≤ 2+2*w-xr+yr)
 (d9:0≤ -1-w∨0≤ w)
 (old62:0≤ 2*k-2*l+a-z+10*i-b+2*w)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug86:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug95:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusparK:0≤ -k-2∨0≤ k):
 0≤2*k-2*l+1*a-1*z+10*i-2*b+2*w:=by
 by_contra! bad62
 rcases plusaug86 with plusaug86|plusaug86
 ·linarith only[B,M,Q,a6,bad62,c4,f,f8,h,old62,plusaug86,q]
 ·rcases plusde with plusde|plusde
  ·linarith only[plusaug86,plusde]
  ·rcases plusintO2 with plusintO2|plusintO2
   ·rcases plusparK with plusparK|plusparK
    ·rcases plusaug95 with plusaug95|plusaug95
     ·rcases d9 with d9|d9
      ·linarith only[bad62,d9,old62,plusaug26,plusaug86,plusaug95,plusde,plusintO2,plusparK]
      ·linarith only[I,bad62,c4,d9,plusaug29,plusparK,q]
     ·linarith only[I,Q,bad62,c4,plusaug29,plusaug95,plusparK]
    ·rcases a9 with a9|a9|a9
     ·linarith only[a9,bad62,old62]
     ·linarith only[I,Q,a9,bad62,f,plusaug86,plusde,plusintO2,plusparK,q]
     ·rcases r with r|r|r
      ·linarith only[plusaug86,r]
      ·linarith only[B,L,Q,a1,a6,a9,bad62,d0,f,h,old62,plusparK,r]
      ·linarith only[I,a9,bad62,f,h,j,n,p,q,r,u,y]
   ·rcases r with r|r|r
    ·linarith only[plusaug86,r]
    ·rcases plusaug95 with plusaug95|plusaug95
     ·linarith only[L,Q,a1,bad62,c4,d0,f,f8,h,old62,plusaug95,plusintO2,r]
     ·rcases a9 with a9|a9|a9
      ·linarith only[a9,bad62,old62]
      ·linarith only[I,Q,a9,bad62,c4,f,plusaug95]
      ·linarith only[I,L,Q,a1,a9,bad62,d0,f,h,old62,plusintO2,r]
    ·rcases plusparK with plusparK|plusparK
     ·linarith only[Q,b0,bad62,h,plusaug26,plusaug29,plusintO2,plusparK,q,r,y]
     ·rcases a9 with a9|a9|a9
      ·linarith only[a9,bad62,old62]
      ·linarith only[I,Q,a9,bad62,f,old62,plusparK,q]
      ·linarith only[I,a9,bad62,f,h,j,n,p,q,r,u,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65tilt (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .tilt k l s a d o i b yy P R H T v):
 0≤2*k-2*l+1*a-1*(a%2)+10*i-2*b+2*w:=by
 have old62:=row_h r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine tree65tilt (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - na nb nc nd ne nf nj;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - ;omega
 ·clear * - r47;omega
 ·clear * - ;omega
 ·clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
