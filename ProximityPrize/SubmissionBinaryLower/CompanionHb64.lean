import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (h:0≤ i-b)
 (q:0≤ -i+e)
 (y:0≤ 1-e)
 (K:0≤ H)
 (p:0≤ a-z)
 (J:0≤ 1-z)
 (a7:0≤ m)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (d4:0≤ -2*d+o)
 (U:0≤ -a-2*d+3*o+i)
 (V:0≤ g)
 (x:0≤ yy)
 (t:0≤ -l+2*s-o)
 (e2:0≤ -d+o-z+i)
 (d0:0≤ k+3*i+T)
 (M:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c9:0≤ 2*a+2*i+4*R+m)
 (C:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b9:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c3:0≤ -a+o-2*R+T+2*g-uu)
 (D:0≤ 2+yy+v-g)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (l6:0≤ rB)
 (h3:0≤ 2-rB)
 (e7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (e5:0≤ -uu-rB∨0≤ -4+uu+rB)
 (h6:0≤ -4-xr+uu∨0≤ xr-uu)
 (g2:0≤ -k+xr∨0≤ -2+k-xr)
 (h0:0≤ -k+2*a∨0≤ -4+k-2*a)
 (score62:0≤ 2*k-l-s+a-2*z+8*i-2*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug81:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusaug96:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut10:0≤ (0)-(R-1*T+xr+uu)∨0≤ (R-1*T+xr+uu)-(4))
 (pluscut2:0≤ (-4)-(4*g-1*xr+rB)∨0≤ (4*g-1*xr+rB)-(0))
 (plusnnB:0≤ b)
 (plusnnI:0≤ i):
 0≤2*k-1*l-1*s+1*a-3*z+9*i-1*b+2*yy+1*H+1*v:=by
 by_contra! bad62
 rcases e7 with e7|e7
 ·linarith only[K,a7,a9,bad62,e7,plusnnB,score62]
 ·rcases g2 with g2|g2
  ·rcases b9 with b9|b9
   ·rcases M with M|M
    ·linarith only[D,F,J,M,Q,a9,b9,bad62,c9,d4,d9,e7,g2,h,p,plusnnI,x]
    ·rcases pluscut10 with pluscut10|pluscut10
     ·linarith only[F,J,M,Q,U,V,bad62,c4,c6,d9,e2,e7,g2,pluscut10,plusnnI,score62,t]
     ·rcases pluscut2 with pluscut2|pluscut2
      ·rcases plusaug96 with plusaug96|plusaug96
       ·linarith only[J,Q,b9,bad62,e2,g2,l6,plusaug96,pluscut2,plusnnB,score62]
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases plusaug81 with plusaug81|plusaug81
         ·linarith only[F,J,K,U,bad62,d9,plusaug24,plusaug81,plusaug96,score62,t]
         ·linarith only[F,J,M,Q,a9,b9,bad62,c9,d4,d9,g2,h,plusaug81,plusnnI,t]
        ·linarith only[F,J,Q,U,a9,bad62,c9,d9,g2,h,plusaug24,plusaug96,plusnnI,t]
      ·rcases e5 with e5|e5
       ·linarith only[F,J,K,M,Q,a9,b9,bad62,c4,d0,d9,e2,e5,g2,pluscut2,plusnnB,score62,t]
       ·rcases n with n|n|n
        ·linarith only[F,J,Q,a9,bad62,c9,e2,e7,g2,h,n,p,plusnnI,t]
        ·linarith only[F,J,M,Q,a9,b9,bad62,c3,c9,d4,e2,g2,h,n,pluscut10,plusnnI,t,x]
        ·linarith only[F,J,K,M,Q,a9,b9,bad62,c3,c9,d4,e2,e5,g2,h,h3,n,t]
   ·rcases n with n|n|n
    ·linarith only[F,J,Q,a9,bad62,c9,e2,e7,g2,h,n,p,plusnnI,t]
    ·rcases M with M|M
     ·linarith only[F,J,M,Q,a9,bad62,c9,d4,e7,g2,h,n,plusnnI,t,x]
     ·linarith only[F,J,M,Q,a9,b9,bad62,c9,d4,e2,e7,g2,h,n,plusnnI,q,t,x]
    ·rcases C with C|C
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases plusaug81 with plusaug81|plusaug81
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
         ·linarith only[C,F,J,Q,bad62,c9,d0,e7,g2,n,plusadv12,plusaug0,plusaug81,plusnnB,plusnnI,score62,t]
         ·linarith only[J,Q,b9,bad62,c9,e2,e7,g2,plusaug0,plusaug81,plusnnB,plusnnI,q,score62]
         ·linarith only[plusaug0,plusaug24]
        ·linarith only[J,Q,bad62,c9,e7,g2,plusadv12,plusnnB,plusnnI,score62]
        ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
         ·linarith only[J,Q,bad62,c9,g2,plusadv12,plusaug0,plusnnB,plusnnI,score62]
         ·linarith only[J,Q,b9,bad62,c9,e2,e7,g2,plusadv12,plusaug0,plusaug81,plusnnB,plusnnI,score62]
         ·linarith only[plusaug0,plusaug24]
        ·linarith only[C,F,Q,a9,bad62,c9,d0,e7,g2,h,n,p,plusadv12,plusaug81,plusnnI,q,t]
       ·linarith only[F,J,Q,b9,bad62,c9,d0,d4,g2,h,n,p,plusaug81,plusnnI,q,score62,t]
      ·linarith only[C,F,J,Q,b9,bad62,c9,d0,e7,g2,n,p,plusaug24,plusnnB,plusnnI,q,score62,t]
     ·linarith only[C,F,J,K,Q,a9,b9,bad62,d9,e2,g2,p,plusnnB,q,score62,t]
  ·rcases n with n|n|n
   ·linarith only[F,J,K,bad62,e2,e7,h,n,p,plusnnI,t]
   ·linarith only[D,F,J,K,S,U,V,bad62,d9,e7,g2,h,n,plusnnI,t,x]
   ·rcases M with M|M
    ·rcases h6 with h6|h6
     ·linarith only[F,J,K,S,V,bad62,c3,d0,d4,e7,h,h6,n,p,plusnnI,t]
     ·linarith only[F,J,K,M,Q,V,bad62,c4,d0,d4,e7,h,h6,p,plusnnI]
    ·rcases C with C|C
     ·rcases plusaug81 with plusaug81|plusaug81
      ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·linarith only[C,F,J,K,M,bad62,e7,h,plusadv12,plusaug0,plusaug81,plusnnI]
        ·linarith only[F,J,K,M,V,bad62,e2,e7,h,p,plusadv12,plusnnI]
        ·linarith only[C,F,J,K,M,V,bad62,e2,h,p,plusadv12,plusaug0,plusaug81,plusnnI]
        ·linarith only[C,F,K,M,a9,bad62,e7,h,p,plusadv12,plusaug81,plusnnI,q]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·linarith only[C,F,J,K,M,bad62,e7,h,plusadv12,plusaug2,plusaug81,plusnnI]
         ·linarith only[F,J,K,M,V,bad62,e2,e7,h,p,plusadv12,plusnnI]
         ·linarith only[C,F,J,K,M,V,bad62,e2,h,p,plusadv12,plusaug2,plusaug81,plusnnI]
         ·linarith only[C,F,K,a9,bad62,d9,e7,h,p,plusadv12,plusaug0,plusaug81,plusnnI,q,t]
        ·linarith only[C,F,J,K,M,bad62,e7,h,p,plusaug0,plusaug2,plusaug81,plusnnI]
        ·linarith only[plusaug0,plusaug2]
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·linarith only[C,F,J,K,M,V,a9,bad62,e7,h,plusadv12,plusaug0,plusaug2,plusnnI]
         ·linarith only[F,J,K,M,V,bad62,e2,e7,h,p,plusadv12,plusnnI]
         ·linarith only[C,F,J,K,M,V,bad62,e7,h,p,plusadv12,plusaug0,plusaug2,plusnnI]
         ·linarith only[C,F,K,M,a9,bad62,d9,e7,h,p,plusadv12,plusaug0,plusnnI,q,t]
        ·linarith only[plusaug0,plusaug2]
        ·linarith only[C,F,J,K,M,a9,bad62,e2,h,p,plusaug0,plusaug2,plusnnI]
      ·rcases h6 with h6|h6
       ·linarith only[D,J,K,M,S,V,a9,bad62,c3,e7,h,h6,n,p,plusnnI,x]
       ·rcases h0 with h0|h0
        ·rcases plusaug95 with plusaug95|plusaug95
         ·linarith only[J,K,Q,V,bad62,c4,d0,d4,h0,h6,plusaug81,plusaug95,plusnnB,score62]
         ·linarith only[C,F,J,K,M,V,a9,bad62,d4,h,plusaug81,plusaug95,plusnnI]
        ·linarith only[C,F,J,K,M,V,a9,bad62,d4,h,h0,p,plusnnI]
     ·rcases pluscut10 with pluscut10|pluscut10
      ·linarith only[C,F,J,K,M,S,V,a9,bad62,c4,d4,e7,h,pluscut10,plusnnI]
      ·rcases h0 with h0|h0
       ·rcases plusaug95 with plusaug95|plusaug95
        ·linarith only[C,J,K,Q,a9,bad62,c3,g2,h0,plusaug95,pluscut10,plusnnB,score62]
        ·rcases b9 with b9|b9
         ·linarith only[C,F,J,K,M,S,a9,b9,bad62,d4,g2,h,plusaug95,plusnnI]
         ·linarith only[C,F,J,K,M,S,a9,b9,bad62,d4,g2,h,plusaug95,plusnnI,q]
       ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·linarith only[F,J,K,M,V,bad62,e2,h,h0,p,plusadv12,plusaug0,plusnnI]
         ·linarith only[C,F,M,Q,V,bad62,c3,e2,g2,h,h0,p,plusadv12,pluscut10,plusnnI]
         ·rcases b9 with b9|b9
          ·linarith only[C,F,J,K,M,b9,bad62,d4,e2,h,plusadv12,plusaug0,plusnnI]
          ·linarith only[C,F,J,K,M,S,b9,bad62,d4,g2,h,p,plusadv12,plusaug0,plusnnI]
         ·linarith only[K,a9,bad62,plusadv12,plusnnB,plusnnI,q,score62]
        ·rcases b9 with b9|b9
         ·linarith only[C,F,J,K,M,b9,bad62,d4,e2,h,h0,p,plusaug0,plusnnI]
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[C,F,J,K,M,b9,bad62,d4,e2,h,h0,p,plusadv12,plusnnI,y]
          ·linarith only[C,F,M,Q,V,bad62,c3,e2,g2,h,h0,p,plusadv12,pluscut10,plusnnI]
          ·linarith only[C,F,J,K,M,a9,b9,bad62,d4,h,h0,p,plusadv12,plusaug0,plusnnI]
          ·linarith only[C,F,K,a9,b9,bad62,d4,d9,h0,p,plusadv12,plusaug0,plusnnI,q,score62,t]
        ·rcases b9 with b9|b9
         ·linarith only[C,F,J,K,M,S,a9,b9,bad62,g2,h,p,plusaug0,plusnnI]
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[C,F,J,K,M,b9,bad62,e2,h,h0,p,plusadv12,plusaug0,plusnnI,y]
          ·linarith only[C,F,M,Q,b9,bad62,c3,e2,g2,h,h0,p,plusadv12,plusaug0,pluscut10,plusnnI,q]
          ·linarith only[C,F,J,K,M,S,a9,b9,bad62,g2,h,p,plusadv12,plusaug0,plusnnI]
          ·linarith only[C,F,K,M,S,a9,bad62,d9,g2,h,p,plusadv12,plusaug0,plusnnI,q,t]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤2*k-1*l-1*s+1*a-3*(a%2)+9*i-1*b+2*yy+1*H+1*v:=by
 have score62:=row62j r pr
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine tree64hb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ex ey je na nb nc nd ne nf ng op we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
