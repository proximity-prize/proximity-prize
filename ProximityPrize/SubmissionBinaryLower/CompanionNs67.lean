import ProximityPrize.SubmissionBinaryLower.CompanionNs65
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67ns {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (e2:0≤ 1+2*d-o)
 (f3:0≤ y)
 (b9:0≤ 1-y)
 (b1:0≤ -a+2*o+i+y)
 (s2:0≤ s)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (c5:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (V:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a3:0≤ -2*l+4*i+3*m)
 (u:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (pluscut11:0≤ (-2)-(d+2*R+P)∨0≤ (d+2*R+P)-(0))
 (pluscut13:0≤ (-4)-(k-2*a)∨0≤ (k-2*a)-(0))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z):
 0≤k-l+d-z+5*i+P:=by
 by_contra! bad62
 rcases u with u|u
 ·rcases V with V|V
  ·rcases pluscut13 with pluscut13|pluscut13
   ·linarith only[F,N,Q,V,rowX63,a3,b1,b9,bad62,j4,pluscut13,s2,x]
   ·linarith only[M,Q,V,rowX63,a3,bad62,j,pluscut13]
  ·rcases pluscut13 with pluscut13|pluscut13
   ·linarith only[F,N,Q,V,rowX63,a3,b1,b9,bad62,j4,pluscut13,s2,u,x]
   ·linarith only[M,Q,V,rowX63,bad62,j,pluscut13,u]
 ·rcases c5 with c5|c5
  ·rcases pluscut11 with pluscut11|pluscut11
   ·linarith only[N,Q,a3,a9,bad62,c5,e2,j,pluscut11,u]
   ·rcases V with V|V
    ·linarith only[F,N,Q,V,rowX63,a3,bad62,c5,j,j4,s2,u]
    ·linarith only[M,Q,V,bad62,j,pluscut11,u]
  ·rcases V with V|V
   ·rcases pluscut13 with pluscut13|pluscut13
    ·linarith only[F,N,Q,V,rowX63,a3,b1,b9,bad62,j4,pluscut13,s2,x]
    ·linarith only[M,Q,V,rowX63,a3,bad62,j,pluscut13]
   ·rcases pluscut11 with pluscut11|pluscut11
    ·rcases plusintD with plusintD|plusintD
     ·linarith only[Q,V,a3,b1,b9,bad62,c5,e2,j,plusintD,u]
     ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
      ·linarith only[N,Q,V,a3,b1,bad62,c5,f3,pluscut11,plusintD,plusparA2,u]
      ·linarith only[M,N,Q,V,a3,b1,bad62,c5,e2,plusparA2,u]
      ·linarith only[Q,V,a3,b1,bad62,c5,e2,f3,pluscut11,plusintD,plusparA2,u]
    ·linarith only[M,Q,V,bad62,j,pluscut11,u]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67ns (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ns k l s a d o i b yy P R H T v):
 0≤k-l+d-(a%2)+5*i+P:=by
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
 have prev:=r65ns r pr
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨h0,h1,h2,h3,h4,h5⟩:=he

 refine tree67ns (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r6 r7;omega
 ·clear * - r31;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - nonzero;omega
 ·clear * - r32 r30 r45 ex ey eu ez h0 h1 h2 h3 h4 h5;omega
 ·clear * - r32 r30 r45 ex ey eu ez h0 h1 h2 h3 h4 h5;omega
 ·clear * - ;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
