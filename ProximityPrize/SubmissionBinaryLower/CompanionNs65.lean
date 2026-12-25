import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65ns {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a0:0≤ a)
 (d1:0≤ z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (f3:0≤ y)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (p:0≤ k+3*i+T)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P):
 0≤2*k-1*l-2*s+1*o+8*i+2*P+1:=by
 by_contra! bad62
 rcases c5 with c5|c5
 ·rcases c with c|c|c
  ·linarith only[F,Q,rowX63,a3,b1,b9,bad62,c,d1,d4,j4,w,x]
  ·linarith only[Q,a1,a3,a9,bad62,c,c5,d4]
  ·rcases u with u|u
   ·rcases V with V|V
    ·linarith only[V,rowX63,b0,bad62,c,p,w]
    ·rcases A with A|A
     ·linarith only[A,rowX63,a3,b0,bad62,c,p,u,x]
     ·linarith only[A,V,rowX63,b1,b9,bad62,c,d0,p,u,x]
   ·rcases b4 with b4|b4
    ·linarith only[U,a0,a3,b4,bad62,c,c5,d0,p,u,w]
    ·rcases V with V|V
     ·linarith only[V,rowX63,b0,bad62,c,p,w]
     ·linarith only[U,V,a0,a3,b4,bad62,c,c5,d0,p,u,w]
 ·rcases c with c|c|c
  ·linarith only[F,Q,rowX63,a3,b1,b9,bad62,c,d1,d4,j4,w,x]
  ·linarith only[Q,a1,a3,b1,bad62,c,c5,d4]
  ·rcases u with u|u
   ·rcases V with V|V
    ·linarith only[V,rowX63,b0,bad62,c,p,w]
    ·rcases A with A|A
     ·linarith only[A,rowX63,a3,b0,bad62,c,p,u,x]
     ·linarith only[A,V,rowX63,b1,b9,bad62,c,d0,p,u,x]
   ·rcases V with V|V
    ·linarith only[V,rowX63,b0,bad62,c,p,w]
    ·rcases A with A|A
     ·linarith only[A,rowX63,a3,a9,b0,bad62,c,c5,f3,p,u,x]
     ·linarith only[A,U,V,a0,b1,bad62,c,c5,d0,f3,p,u,w]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
private theorem parity65ns (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ns k l s a d o i b yy P R H T v):
 0≤2*k-1*l-2*s+1*o+8*i+2*P+1:=by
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
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he

 refine tree65ns (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r17;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - nonzero;omega
theorem r65ns (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ns k l s a d o i b yy P R H T v):
 0≤2*k-1*l-2*s+1*o+8*i+2*P:=by
 have hpay:=parity65ns r pr
 have parity:=r.par
 have deg:=r.data.second_factor
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
