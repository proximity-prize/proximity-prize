import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (u:0≤ b)
 (P:0≤ a)
 (r:0≤ z)
 (F:0≤ k+2*i)
 (V:0≤ -2*d+o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (f0:0≤ yy)
 (q:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (e2:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h7:0≤ a-o-yy+R-g+zz)
 (p:0≤ -xr∨0≤ -yr)
 (c0:0≤ yr-uu∨0≤ yr-zz)
 (d3:0≤ 6*k+3*a-z+20*i-2*b+4*v)
 (L:0≤ 1-rA)
 (C:0≤ -d∨0≤ -1+d)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug26:0≤ 1-i)
 (pluspbc1:0≤ -k-2*i∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc3:0≤ -o+2*d∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc4:0≤ rA-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc6:0≤ 1-i-a-2*R∨0≤ k+a+3*i-2*T+2*v+2*o-4*d)
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d):
 0≤k+a+3*i-2*T+2*v+2*o-4*d:=by
 by_contra! bad62
 rcases q with q|q
 ·rcases a2 with a2|a2
  ·rcases pluspbc8 with pluspbc8|pluspbc8
   ·rcases pluspbc3 with pluspbc3|pluspbc3
    ·rcases C with C|C
     ·linarith only[C,L,P,a2,plusaug26,pluspbc3,pluspbc8]
     ·rcases c0 with c0|c0
      ·rcases a0 with a0|a0
       ·rcases pluspbc1 with pluspbc1|pluspbc1
        ·linarith only[a0,pluspbc1,pluspbc8,q]
        ·linarith only[bad62,pluspbc1]
       ·rcases p with p|p
        ·rcases pluspbc6 with pluspbc6|pluspbc6
         ·linarith only[F,N,a0,p,pluspbc6]
         ·linarith only[bad62,pluspbc6]
        ·rcases pluspbc1 with pluspbc1|pluspbc1
         ·rcases pluspbc6 with pluspbc6|pluspbc6
          ·linarith only[C,L,Q,V,a2,a8,bad62,c0,d3,p,plusaug26,pluspbc1,pluspbc6,r,u]
          ·linarith only[bad62,pluspbc6]
         ·linarith only[bad62,pluspbc1]
      ·rcases a0 with a0|a0
       ·rcases pluspbc1 with pluspbc1|pluspbc1
        ·linarith only[a0,pluspbc1,pluspbc8,q]
        ·linarith only[bad62,pluspbc1]
       ·rcases p with p|p
        ·rcases pluspbc6 with pluspbc6|pluspbc6
         ·linarith only[F,N,a0,p,pluspbc6]
         ·linarith only[bad62,pluspbc6]
        ·linarith only[L,Q,a2,c0,f0,h7,p]
    ·linarith only[bad62,pluspbc3]
   ·linarith only[bad62,pluspbc8]
  ·rcases pluspbc4 with pluspbc4|pluspbc4
   ·rcases pluspbc6 with pluspbc6|pluspbc6
    ·rcases pluspbc3 with pluspbc3|pluspbc3
     ·linarith only[a2,h,pluspbc3,pluspbc4,pluspbc6]
     ·linarith only[bad62,pluspbc3]
    ·linarith only[bad62,pluspbc6]
   ·linarith only[bad62,pluspbc4]
 ·rcases a2 with a2|a2
  ·rcases pluspbc8 with pluspbc8|pluspbc8
   ·rcases pluspbc3 with pluspbc3|pluspbc3
    ·rcases C with C|C
     ·linarith only[C,L,P,a2,plusaug26,pluspbc3,pluspbc8]
     ·rcases p with p|p
      ·rcases c0 with c0|c0
       ·rcases pluspbc1 with pluspbc1|pluspbc1
        ·rcases pluspbc6 with pluspbc6|pluspbc6
         ·linarith only[C,L,N,Q,V,a2,a8,bad62,c0,d3,e2,p,plusaug26,pluspbc1,pluspbc6,q,r,u]
         ·linarith only[bad62,pluspbc6]
        ·linarith only[bad62,pluspbc1]
       ·linarith only[L,N,Q,a2,c0,e2,f0,h7,p,q]
      ·rcases c0 with c0|c0
       ·rcases pluspbc1 with pluspbc1|pluspbc1
        ·rcases pluspbc6 with pluspbc6|pluspbc6
         ·linarith only[C,L,Q,V,a2,a8,bad62,c0,d3,p,plusaug26,pluspbc1,pluspbc6,r,u]
         ·linarith only[bad62,pluspbc6]
        ·linarith only[bad62,pluspbc1]
       ·linarith only[L,Q,a2,c0,f0,h7,p]
    ·linarith only[bad62,pluspbc3]
   ·linarith only[bad62,pluspbc8]
  ·rcases pluspbc4 with pluspbc4|pluspbc4
   ·rcases pluspbc6 with pluspbc6|pluspbc6
    ·rcases pluspbc3 with pluspbc3|pluspbc3
     ·linarith only[a2,h,pluspbc3,pluspbc4,pluspbc6]
     ·linarith only[bad62,pluspbc3]
    ·linarith only[bad62,pluspbc6]
   ·linarith only[bad62,pluspbc4]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤k+a+3*i-2*T+2*v+2*o-4*d:=by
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree64pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - pa;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·clear * - r5 r8 r9 r10 r11 r13 r18 r21 r32 r44 op;omega
 ·by_cases hi:1≤a+2*R+i
  ·exact Or.inl (by omega)
  right
  by_contra! bad
  have jm:2*((m+1)/2)+(a+2*R+i)+2*f≤1:=by
   clear * - r11 r18 op bad
   omega
  have bound:m≤2∧f=0:=by
   clear * - r9 r10 r21 r13 r44 jm
   omega
  have mz:m=0:=by
   clear * - bound r8 r9 r10 r18 r21 jm
   omega
  have lev:a+2*R+i=0:=by
   clear * - mz r10 r21 jm bound hi
   omega
  have odd:(R+T)%2=1:=by
   clear * - r11 r18 lev op bad bound mz
   omega
  clear * - r0 r5 r6 r18 r23 r39 eu na lev odd bound mz
  omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
