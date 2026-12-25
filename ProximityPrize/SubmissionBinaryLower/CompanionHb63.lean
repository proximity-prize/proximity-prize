import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (q:0≤ -i+e)
 (K:0≤ H)
 (p:0≤ a-z)
 (J:0≤ 1-z)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (f6:0≤ k+2*i)
 (d4:0≤ -2*d+o)
 (A:0≤ 1+2*d-o)
 (U:0≤ -a-2*d+3*o+i)
 (V:0≤ g)
 (x:0≤ yy)
 (c0:0≤ -g∨0≤ -yy)
 (t:0≤ -l+2*s-o)
 (e2:0≤ -d+o-z+i)
 (d0:0≤ k+3*i+T)
 (M:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a8:0≤ -2*l+4*i+3*m)
 (C:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b9:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c3:0≤ -a+o-2*R+T+2*g-uu)
 (c1:0≤ a-o-yy+R-g+zz)
 (E:0≤ -a+o+yy-R+g-zz)
 (D:0≤ 2+yy+v-g)
 (f9:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (g3:0≤ 2-rA)
 (d5:0≤ yy+v-g+rA)
 (l6:0≤ rB)
 (h3:0≤ 2-rB)
 (f5:0≤ -4-k+2*z∨0≤ k-2*z)
 (e5:0≤ -uu-rB∨0≤ -4+uu+rB)
 (k5:0≤ -zz+rA∨0≤ -2+zz-rA)
 (g2:0≤ -k+xr∨0≤ -2+k-xr)
 (d3:0≤ -4-yy+g+rA∨0≤ yy-g-rA)
 (score62:0≤ 2*k-l-s+a-2*z+8*i-2*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug81:0≤ -(d)+(1)∨0≤ (d)-(2))
 (pluscut3:0≤ (-4)-(4*v-1*xr+rB)∨0≤ (4*v-1*xr+rB)-(0))
 (pluscut5:0≤ (0)-(R-1*T+xr+uu)∨0≤ (R-1*T+xr+uu)-(4))
 (plusnnB:0≤ b)
 (plusnnI:0≤ i):
 0≤2*k-l-s+a-3*z+9*i+2*yy+H+v:=by
 by_contra! bad62
 rcases f5 with f5|f5
 ·linarith only[J,K,bad62,f5,f6,plusnnB,score62]
 ·rcases d3 with d3|d3
  ·rcases M with M|M
   ·linarith only[D,J,K,M,bad62,d3,d4,d9,f5,g3,p,plusnnB,plusnnI,t,x]
   ·rcases C with C|C
    ·linarith only[C,F,J,K,M,a9,bad62,d3,d4,e2,g3,p,plusnnB,plusnnI,x]
    ·rcases pluscut3 with pluscut3|pluscut3
     ·rcases c0 with c0|c0
      ·linarith only[c0,d3,g3,x]
      ·rcases n with n|n|n
       ·linarith only[C,D,F,J,K,Q,a9,bad62,d3,e2,g3,l6,n,p,pluscut3,plusnnB,plusnnI,t]
       ·linarith only[A,C,D,F,J,K,M,a9,bad62,d3,e2,g3,n,plusnnB,t,x]
       ·rcases g2 with g2|g2
        ·rcases b9 with b9|b9
         ·rcases plusaug81 with plusaug81|plusaug81
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
            ·linarith only[A,C,F,J,M,Q,U,a9,bad62,d3,e2,g2,g3,plusadv12,plusaug0,plusnnB,x]
            ·linarith only[d3,g3,plusaug0,x]
            ·linarith only[C,F,J,Q,a9,bad62,c0,c6,d9,g2,l6,plusaug0,pluscut3,plusnnB,plusnnI,t]
           ·linarith only[C,F,M,Q,U,a9,bad62,d3,d4,e2,f5,g2,g3,l6,plusadv12,pluscut3,plusnnB,t,x]
           ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
            ·linarith only[C,F,J,M,Q,a8,b9,bad62,e2,g2,plusadv12,plusaug0,plusaug81,plusnnB,plusnnI]
            ·linarith only[d3,g3,plusaug0,x]
            ·linarith only[C,F,J,Q,a9,bad62,c0,c6,d9,g2,l6,plusaug0,pluscut3,plusnnB,plusnnI,t]
           ·linarith only[C,F,Q,a9,bad62,c0,c6,d4,d9,g2,l6,plusadv12,pluscut3,plusnnB,plusnnI,q,t]
          ·linarith only[C,F,J,Q,a9,b9,bad62,c6,d4,d9,g2,plusaug81,plusnnB,plusnnI,t]
         ·linarith only[C,F,J,K,M,Q,a9,b9,bad62,c0,e2,g2,l6,pluscut3,plusnnB,q,score62,t]
        ·rcases plusaug81 with plusaug81|plusaug81
         ·linarith only[C,F,J,K,M,S,a9,bad62,c0,e2,g2,l6,plusaug81,pluscut3,plusnnB,plusnnI,t]
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
           ·linarith only[D,J,K,M,a9,bad62,d0,d3,d4,g3,n,plusadv12,plusaug0,plusaug81,plusnnI,x]
           ·linarith only[d3,g3,plusaug0,x]
           ·linarith only[F,J,K,bad62,c0,d9,g2,l6,plusaug0,pluscut3,plusnnB,plusnnI,t]
          ·linarith only[C,D,F,M,Q,bad62,d3,d4,e2,f5,g3,l6,p,plusadv12,plusaug81,pluscut3,plusnnB,plusnnI,x]
          ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
           ·rcases b9 with b9|b9
            ·linarith only[C,F,J,K,M,b9,bad62,d4,plusadv12,plusaug0,plusaug81,plusnnB,plusnnI]
            ·linarith only[C,F,J,K,M,b9,bad62,d4,p,plusadv12,plusaug0,plusaug81,plusnnB,plusnnI]
           ·linarith only[d3,g3,plusaug0,x]
           ·linarith only[F,J,K,bad62,c0,d9,g2,l6,plusaug0,pluscut3,plusnnB,plusnnI,t]
          ·linarith only[F,K,a9,bad62,c0,d4,d9,g2,l6,plusadv12,pluscut3,plusnnB,plusnnI,q,t]
     ·rcases n with n|n|n
      ·linarith only[F,K,M,a9,bad62,d3,e2,f5,g3,n,p,plusnnB,plusnnI,t,x]
      ·linarith only[A,C,D,F,J,K,M,a9,bad62,d3,e2,g3,n,plusnnB,t,x]
      ·rcases e5 with e5|e5
       ·rcases g2 with g2|g2
        ·rcases b9 with b9|b9
         ·linarith only[A,C,J,K,M,Q,a9,b9,bad62,c4,d0,e2,e5,g2,n,pluscut3,plusnnB,score62,x]
         ·linarith only[A,C,J,K,Q,a9,b9,bad62,e2,g2,plusnnB,q,score62]
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·rcases b9 with b9|b9
          ·linarith only[C,J,K,M,S,a9,b9,bad62,c4,d0,d4,e5,g2,n,p,pluscut3,plusnnI,x]
          ·linarith only[C,F,J,K,M,S,a9,b9,bad62,c4,d0,d3,e2,e5,g3,n,p,plusadv12,pluscut3,plusnnB,plusnnI,x]
         ·linarith only[F,K,M,a9,bad62,d3,e2,f5,g3,p,plusadv12,plusnnB,plusnnI,x]
         ·rcases b9 with b9|b9
          ·linarith only[C,J,K,M,S,a9,b9,bad62,c4,d0,d4,e5,g2,n,p,pluscut3,plusnnI,x]
          ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
           ·linarith only[C,F,J,K,M,S,b9,bad62,d4,g2,p,plusadv12,plusaug0,plusnnB,plusnnI]
           ·linarith only[d3,g3,plusaug0,x]
           ·linarith only[C,F,J,K,M,S,a9,b9,bad62,g2,p,plusadv12,plusaug0,plusnnB,plusnnI]
         ·linarith only[K,a9,bad62,plusadv12,plusnnB,plusnnI,q,score62]
       ·linarith only[C,J,K,S,a9,bad62,c3,c6,d4,d9,e5,h3,n,p,pluscut3,plusnnB,plusnnI,t,x]
  ·rcases M with M|M
   ·linarith only[J,K,M,V,bad62,d3,d4,d5,d9,f5,p,plusnnB,plusnnI,t]
   ·rcases C with C|C
    ·rcases pluscut5 with pluscut5|pluscut5
     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[C,J,K,M,V,a9,bad62,d3,d4,d5,f5,f9,plusadv12,plusaug2,plusnnB,plusnnI]
       ·rcases plusaug81 with plusaug81|plusaug81
        ·linarith only[C,F,K,M,bad62,d3,d5,f5,f9,p,plusaug2,plusaug81,plusnnB,plusnnI,score62]
        ·rcases n with n|n|n
         ·linarith only[K,M,V,a9,bad62,d3,d4,d5,f5,n,p,plusaug81,plusnnI,t]
         ·linarith only[J,K,M,S,V,a9,bad62,c4,d3,d4,d5,f5,n,plusaug81,pluscut5,plusnnI,t,x]
         ·linarith only[C,J,K,M,V,a9,bad62,d0,d3,d4,d5,n,p,plusaug81,plusnnI]
       ·linarith only[C,J,K,M,a9,bad62,d3,d5,e2,f5,f9,p,plusaug2,plusnnB,plusnnI]
      ·linarith only[F,K,M,V,bad62,e2,f5,p,plusadv12,plusnnB,plusnnI,score62]
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[C,F,J,K,M,V,bad62,d4,e2,p,plusadv12,plusaug2,plusnnB,plusnnI]
       ·rcases plusaug81 with plusaug81|plusaug81
        ·linarith only[C,F,K,M,bad62,d3,d5,f5,f9,p,plusaug2,plusaug81,plusnnB,plusnnI,score62]
        ·rcases n with n|n|n
         ·linarith only[K,M,V,a9,bad62,d3,d4,d5,f5,n,p,plusaug81,plusnnI,t]
         ·linarith only[J,K,M,S,V,a9,bad62,c4,d3,d4,d5,f5,n,plusaug81,pluscut5,plusnnI,t,x]
         ·linarith only[C,J,K,M,V,a9,bad62,d0,d3,d4,d5,n,p,plusaug81,plusnnI]
       ·linarith only[C,J,K,M,a9,bad62,d3,d5,e2,f5,f9,p,plusaug2,plusnnB,plusnnI]
      ·linarith only[K,a9,bad62,plusadv12,plusnnB,plusnnI,q,score62]
     ·rcases b9 with b9|b9
      ·linarith only[C,J,M,Q,a9,b9,bad62,c3,d3,d4,d5,e2,f5,f9,p,pluscut5,plusnnB,plusnnI]
      ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
       ·linarith only[C,J,K,M,Q,a9,b9,bad62,c3,d3,d4,d5,f5,f9,p,plusadv12,pluscut5,plusnnB,plusnnI]
       ·linarith only[M,Q,a9,b9,bad62,c3,d3,d4,d5,e2,f5,f9,p,plusadv12,pluscut5,plusnnB,plusnnI,q]
       ·linarith only[C,J,K,M,Q,a9,b9,bad62,c3,d3,d4,d5,d9,f9,p,plusadv12,pluscut5,plusnnB,plusnnI]
       ·linarith only[K,a9,bad62,plusadv12,plusnnB,plusnnI,q,score62]
    ·rcases pluscut5 with pluscut5|pluscut5
     ·linarith only[C,F,K,M,S,V,bad62,c4,d3,d4,d5,d9,f5,pluscut5,plusnnB,plusnnI,score62]
     ·rcases k5 with k5|k5
      ·linarith only[C,F,J,Q,U,V,a8,a9,bad62,c1,c3,c6,d3,k5,pluscut5,plusnnB,plusnnI]
      ·rcases b9 with b9|b9
       ·linarith only[C,E,J,K,M,Q,a9,b9,bad62,c3,d3,d4,d5,e2,f9,k5,pluscut5,plusnnB,plusnnI]
       ·rcases g2 with g2|g2
        ·linarith only[C,E,J,K,M,Q,a9,b9,bad62,d3,d5,e2,f9,g2,k5,p,plusnnB,q,score62]
        ·rcases plusaug81 with plusaug81|plusaug81
         ·linarith only[C,J,K,M,S,a9,b9,bad62,c3,d3,d5,d9,g2,p,plusaug81,pluscut5,plusnnB,plusnnI,q]
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·linarith only[C,J,M,Q,a9,b9,bad62,c3,d3,d4,d5,f9,g2,p,plusadv12,plusaug81,pluscut5,plusnnB,plusnnI]
          ·linarith only[C,F,J,M,Q,V,bad62,c3,d4,e2,g2,p,plusadv12,pluscut5,plusnnB,plusnnI]
          ·linarith only[C,J,K,M,Q,a9,b9,bad62,c3,d3,d4,d5,d9,p,plusadv12,plusaug81,pluscut5,plusnnB,plusnnI]
          ·linarith only[F,K,a9,bad62,d4,d9,p,plusadv12,plusaug81,plusnnB,plusnnI,q,t]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤2*k-l-s+a-3*(a%2)+9*i+2*yy+H+v:=by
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
 refine tree63hb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
