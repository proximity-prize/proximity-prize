import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63qa {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (c6:0≤ z)
 (h0:0≤ m)
 (d3:0≤ -2*d+o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (u:0≤ -l+2*s-o)
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (p:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (e5:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1):
 0≤k-d+o+2*z+3*i-2*b+T:=by
 by_contra! bad62
 rcases e5 with e5|e5
 ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
  ·linarith only[plusaug29,plusboost62]
  ·linarith only[bad62,c6,d3,d6,h,plusaug26,plusboost62,score62]
  ·rcases plusparA with plusparA|plusparA|plusparA
   ·linarith only[plusboost62,plusparA]
   ·rcases p with p|p
    ·rcases C with C|C
     ·rcases plusaug35 with plusaug35|plusaug35
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[C,I,S,bad62,c5,c6,d3,h,p,plusaug30,plusaug32,plusaug35,plusparA,score62]
       ·linarith only[C,I,S,a2,c5,c6,e5,p,plusaug30,plusaug35,plusparA]
      ·linarith only[C,I,S,a2,bad62,c5,c6,d3,e5,h,p,plusaug26,plusaug32,plusaug35,plusparA]
     ·rcases plusaug35 with plusaug35|plusaug35
      ·linarith only[C,I,S,a2,bad62,c5,c6,d3,e5,h,p,plusaug29,plusaug35,plusparA,score62]
      ·linarith only[C,I,S,a2,bad62,c5,c6,d3,e5,h,p,plusaug26,plusaug32,plusaug35,plusparA]
    ·linarith only[M,a2,bad62,c5,c6,d1,e5,h,p,plusaug26,plusaug29,plusparA,score62,u]
   ·linarith only[bad62,d3,h,plusaug26,plusaug29,plusboost62,plusparA,score62]
  ·linarith only[a2,c6,e5,h0,plusaug26,plusboost62]
 ·rcases C with C|C
  ·rcases plusaug35 with plusaug35|plusaug35
   ·rcases plusaug30 with plusaug30|plusaug30
    ·linarith only[C,bad62,c6,d3,d6,e5,g8,h,plusaug30,plusaug32,plusaug35,score62]
    ·linarith only[C,bad62,d3,e5,g8,h,plusaug29,plusaug30,plusaug32,plusaug35]
   ·rcases plusaug30 with plusaug30|plusaug30
    ·linarith only[C,bad62,c6,d3,d6,e5,g8,h,plusaug30,plusaug32,plusaug35,score62]
    ·linarith only[C,bad62,c6,d3,e5,g8,h,plusaug29,plusaug30,plusaug32,plusaug35]
  ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
   ·rcases plusaug30 with plusaug30|plusaug30
    ·linarith only[C,bad62,c6,d3,e5,g8,g9,h,plusadv12,plusaug26,plusaug30,plusaug32,score62]
    ·rcases plusaug35 with plusaug35|plusaug35
     ·linarith only[C,bad62,d3,e5,g8,h,plusadv12,plusaug29,plusaug30,plusaug32,plusaug35]
     ·rcases plusparA with plusparA|plusparA|plusparA
      ·linarith only[C,bad62,d3,e5,g8,g9,h,plusadv12,plusaug29,plusaug30,plusaug32,plusparA]
      ·linarith only[C,I,bad62,c6,d3,h,plusaug29,plusaug32,plusaug35,plusparA]
      ·linarith only[C,I,bad62,d3,d6,h,plusaug29,plusaug32,plusaug35,plusparA]
   ·rcases plusaug30 with plusaug30|plusaug30
    ·linarith only[C,I,bad62,c6,d3,d6,e5,g8,h,plusadv12,plusaug30,plusaug32,score62]
    ·linarith only[C,I,bad62,d3,d6,e5,g8,h,plusadv12,plusaug29,plusaug30,plusaug32]
   ·rcases plusaug30 with plusaug30|plusaug30
    ·linarith only[C,bad62,c6,d3,d6,g9,h,plusadv12,plusaug30,plusaug32,score62]
    ·linarith only[C,bad62,c6,d3,d6,g9,h,plusadv12,plusaug29,plusaug30,plusaug32]
   ·rcases plusaug35 with plusaug35|plusaug35
    ·rcases plusaug30 with plusaug30|plusaug30
     ·linarith only[C,I,bad62,c6,d3,d6,e5,g8,h,plusaug30,plusaug32,plusaug35,score62]
     ·linarith only[I,bad62,d3,d6,e5,g8,h,plusadv12,plusaug29,plusaug30,plusaug35,score62]
    ·linarith only[C,I,bad62,c6,d3,d6,h,plusadv12,plusaug32,plusaug35]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63qa (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0≤k-d+o+2*(a%2)+3*i-2*b+T:=by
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
 refine tree63qa (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r45;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r24;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
