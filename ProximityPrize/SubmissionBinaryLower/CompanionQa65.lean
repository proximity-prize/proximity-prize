import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65qa {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (u:0≤ -l+2*s-o)
 (F:0≤ k+3*i+T)
 (a9:0≤ -2*l+4*i+3*m)
 (d4:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (b6:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (a7:0≤ -xr+yr∨0≤ yr)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (Q:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (d1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (c2:0≤ 1-rA)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (g2:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (rowX63:0≤ -d∨0≤ -1+d)
 (e7:0≤ -2-k+xr-rC∨0≤ k-xr+rC)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug42:0≤ -rA∨0≤ rA-1)
 (plusaug48:0≤ -rC∨0≤ rC-1)
 (plusaug84:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (pluscut4:0≤ (2)-(d)∨0≤ (d)-(3))
 (pluscut8:0≤ (2)-(k-4*g)∨0≤ (k-4*g)-(4))
 (plusintD:0≤ -d-1∨0≤ d)
 (plusqhero29:0≤ (2)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(4))
 (plusqhero30:0≤ (4)-((R-T)-3*(g-yy-rA))∨0≤ ((R-T)-3*(g-yy-rA))-(6))
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:0≤ -g∨0≤ -yy)
 (plusv1:0≤ v-g+yy+rA):
 0≤2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v:=by
 by_contra! bad62
 rcases P with P|P
 ·rcases plusaug30 with plusaug30|plusaug30
  ·rcases plusintD with plusintD|plusintD
   ·linarith only[a0,a9,bad62,c2,d6,f0,h,h2,plusaug30,plusintD,plusv1,q,r,score62]
   ·rcases Q with Q|Q
    ·linarith only[F,P,Q,a0,bad62,c0,d1,h2,plusaug30,plusintD,plusv1,q,r,score62,u,vb65]
    ·rcases d4 with d4|d4
     ·rcases a7 with a7|a7
      ·linarith only[F,P,Q,a0,a7,b6,bad62,d1,d6,f,h2,j,plusaug30,plusv1,q,score62,u,vb65]
      ·linarith only[F,P,Q,a0,a7,a9,bad62,d1,d4,d6,h2,j,plusaug30,plusv1,q,score62,u,vb65]
     ·rcases a7 with a7|a7
      ·linarith only[F,P,Q,a0,a7,b6,bad62,d1,d6,f,h2,j,plusaug30,plusv1,q,score62,u,vb65]
      ·rcases plusaug42 with plusaug42|plusaug42
       ·rcases plusqrr with plusqrr|plusqrr
        ·linarith only[F,a7,a9,bad62,d1,f0,h2,j,plusaug30,plusaug42,plusintD,plusqrr,plusv1,q,score62,u,vb65]
        ·linarith only[F,I,a0,a7,bad62,d1,d4,d6,h2,j,plusaug30,plusaug42,plusqrr,plusv1,q,score62,u,vb65]
       ·rcases plusqhero29 with plusqhero29|plusqhero29
        ·linarith only[F,Q,bad62,d4,h,h2,plusaug30,plusaug42,plusintD,plusqhero29,plusv1,q,r,score62,vb65]
        ·rcases e1 with e1|e1
         ·rcases rowX63 with rowX63|rowX63
          ·rcases plusred with plusred|plusred
           ·linarith only[P,plusaug42,plusred,q]
           ·rcases plusqrr with plusqrr|plusqrr
            ·linarith only[rowX63,a7,c2,e1,j,plusqhero29,plusqrr,plusred]
            ·linarith only[F,I,rowX63,a0,a7,bad62,c2,d4,d6,e1,j,plusaug30,plusqhero29,plusqrr,plusred,plusv1]
          ·rcases plusqhero30 with plusqhero30|plusqhero30
           ·linarith only[F,Q,rowX63,bad62,d3,d4,plusaug30,plusaug42,plusqhero30,plusv1,q,r,vb65]
           ·rcases plusred with plusred|plusred
            ·linarith only[P,plusaug42,plusred,q]
            ·rcases plusqrr with plusqrr|plusqrr
             ·linarith only[F,a7,bad62,c2,d3,e1,j,plusaug30,plusqhero30,plusqrr,plusred,plusv1,vb65]
             ·rcases plusaug84 with plusaug84|plusaug84
              ·linarith only[F,I,a0,a7,bad62,c2,d4,d6,e1,j,plusaug30,plusaug84,plusqhero30,plusqrr,plusred,plusv1]
              ·rcases pluscut8 with pluscut8|pluscut8
               ·linarith only[F,Q,bad62,c2,d6,plusaug30,plusaug84,pluscut8,plusv1,q]
               ·rcases pluscut4 with pluscut4|pluscut4
                ·linarith only[I,a7,bad62,c2,d4,d6,e1,j,plusaug30,pluscut4,pluscut8,plusqrr,plusv1,q,vb65]
                ·linarith only[F,I,Q,a7,bad62,c2,d4,d6,j,plusaug30,pluscut4,plusqrr,plusv1,q,vb65]
         ·linarith only[P,c2,e1,plusqhero29]
  ·rcases Q with Q|Q
   ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
    ·linarith only[plusaug29,plusboost62]
    ·linarith only[P,Q,a0,a9,bad62,c0,d6,h,h2,plusaug30,plusboost62,plusv1,q,r,score62]
    ·linarith only[P,Q,a0,bad62,c0,d1,h,h2,plusaug29,plusaug30,plusboost62,plusv1,q,r,score62,u]
    ·linarith only[P,Q,a0,a9,bad62,c0,d6,h,h2,plusaug29,plusaug30,plusboost62,plusv1,q,score62]
   ·rcases plusqrr with plusqrr|plusqrr
    ·rcases a7 with a7|a7
     ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
      ·linarith only[I,plusaug2,plusaug30]
      ·linarith only[F,M,P,Q,a7,b6,bad62,d6,f,h2,j,plusaug2,plusaug29,plusaug30,plusv1,q,score62]
      ·linarith only[F,P,Q,a0,a7,b6,bad62,d6,f,h2,j,plusaug2,plusaug29,plusaug30,plusv1,q,score62]
     ·rcases plusaug42 with plusaug42|plusaug42
      ·linarith only[F,a0,a7,a9,bad62,d1,f0,h2,j,plusaug29,plusaug30,plusaug42,plusqrr,plusv1,q,score62,u]
      ·rcases d4 with d4|d4
       ·linarith only[F,P,Q,a0,a7,a9,bad62,c2,d4,h2,j,plusaug29,plusaug30,plusqrr,plusv1,q,score62]
       ·rcases e7 with e7|e7
        ·rcases plusintD with plusintD|plusintD
         ·linarith only[Q,a0,a4,bad62,c0,c2,c5,e7,f0,g8,h,h2,plusintD,plusv1,q,score62]
         ·rcases plusqhero29 with plusqhero29|plusqhero29
          ·linarith only[Q,a4,bad62,c5,d3,d4,e7,g8,h,plusaug29,plusaug30,plusaug42,plusintD,plusqhero29,plusv1,q,r]
          ·rcases plusred with plusred|plusred
           ·linarith only[P,plusaug42,plusred,q]
           ·linarith only[F,a4,a7,a9,bad62,c2,c5,d3,e7,f0,g8,j,plusaug29,plusaug30,plusqhero29,plusqrr,plusred,plusv1]
        ·rcases plusqhero29 with plusqhero29|plusqhero29
         ·linarith only[F,Q,a0,a2,a7,b6,bad62,e7,f,h2,j,plusaug29,plusaug30,plusaug42,plusqhero29,plusv1,q,score62]
         ·linarith only[F,Q,a2,a7,b6,bad62,c2,d3,e7,f,h2,j,plusaug29,plusaug30,plusqhero29,plusqrr,plusv1,score62]
    ·rcases a7 with a7|a7
     ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
      ·linarith only[I,plusaug2,plusaug30]
      ·linarith only[F,M,P,Q,a7,b6,bad62,d6,f,h2,j,plusaug2,plusaug29,plusaug30,plusv1,q,score62]
      ·linarith only[F,P,Q,a0,a7,b6,bad62,d6,f,h2,j,plusaug2,plusaug29,plusaug30,plusv1,q,score62]
     ·rcases plusaug42 with plusaug42|plusaug42
      ·linarith only[F,I,Q,a0,a7,a9,bad62,d6,h2,j,plusaug29,plusaug30,plusaug42,plusqrr,plusv1,q,score62]
      ·rcases e7 with e7|e7
       ·rcases plusintD with plusintD|plusintD
        ·linarith only[Q,a0,a4,bad62,c0,c2,c5,e7,f0,g8,h,h2,plusintD,plusv1,q,score62]
        ·rcases plusqhero29 with plusqhero29|plusqhero29
         ·linarith only[F,Q,bad62,c0,h2,plusaug29,plusaug30,plusaug42,plusintD,plusqhero29,plusv1,q,r,score62]
         ·rcases plusred with plusred|plusred
          ·linarith only[P,plusaug42,plusred,q]
          ·linarith only[F,I,a4,c0,c2,c5,d3,d6,e7,g8,plusaug30,plusqhero29,plusqrr,plusred]
       ·rcases plusintD with plusintD|plusintD
        ·linarith only[a0,a2,a7,b6,bad62,c2,d6,e7,f,h2,j,plusaug29,plusaug30,plusintD,plusv1,q,score62]
        ·rcases plusqhero29 with plusqhero29|plusqhero29
         ·linarith only[F,Q,a2,b6,bad62,e7,f,h2,plusaug29,plusaug30,plusaug42,plusintD,plusqhero29,plusv1,q,score62]
         ·rcases d4 with d4|d4
          ·rcases plusqhero30 with plusqhero30|plusqhero30
           ·linarith only[F,P,Q,a0,a7,a9,bad62,d4,h2,j,plusaug29,plusaug30,plusaug42,plusqhero30,plusv1,q,score62]
           ·linarith only[F,P,Q,a0,a7,a9,bad62,d4,d6,j,plusaug29,plusaug30,plusqhero30,plusv1,q]
          ·rcases plusqhero30 with plusqhero30|plusqhero30
           ·rcases plusred with plusred|plusred
            ·linarith only[P,plusaug42,plusred,q]
            ·rcases rowX63 with rowX63|rowX63
             ·rcases e1 with e1|e1
              ·rcases g2 with g2|g2
               ·rcases plusaug48 with plusaug48|plusaug48
                ·linarith only[rowX63,a0,a7,b6,bad62,c2,d6,e1,e7,f,j,plusaug29,plusaug30,plusaug48,plusqhero29,plusred,plusv1]
                ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
                 ·linarith only[plusaug29,plusboost62]
                 ·linarith only[F,I,Q,a7,bad62,c2,d4,d6,j,plusaug30,plusboost62,plusintD,plusqrr,plusv1,q]
                 ·linarith only[I,rowX63,a0,a7,c2,d4,e1,j,plusaug26,plusboost62,plusqhero29,plusqrr,plusred]
                 ·linarith only[I,rowX63,a4,a7,c2,c5,d4,d6,e1,g2,j,plusaug48,plusboost62,plusqhero29,plusqrr,plusred]
               ·linarith only[rowX63,a0,a2,a7,b6,bad62,c2,d6,e1,f,g2,h2,j,plusaug29,plusaug30,plusqhero29,plusv1,score62]
              ·linarith only[P,c2,e1,plusqhero29]
             ·linarith only[F,Q,rowX63,bad62,d3,d4,plusaug29,plusaug30,plusaug42,plusqhero30,plusv1,q,r]
           ·rcases plusaug84 with plusaug84|plusaug84
            ·rcases e1 with e1|e1
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·linarith only[plusaug29,plusboost62]
              ·linarith only[F,I,Q,a0,a7,bad62,c2,d4,d6,j,plusaug30,plusboost62,plusqhero30,plusqrr,plusv1,q]
              ·linarith only[F,I,Q,a0,a7,bad62,c2,d4,j,plusaug29,plusaug30,plusaug84,plusboost62,plusqhero30,plusqrr,plusv1]
              ·linarith only[I,a0,a7,bad62,c2,d4,d6,e1,j,plusaug29,plusaug30,plusaug84,plusboost62,plusqhero30,plusqrr,plusv1]
             ·linarith only[P,c2,e1,plusqhero30]
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·linarith only[plusaug29,plusboost62]
             ·linarith only[F,I,Q,a7,bad62,c2,d4,d6,j,plusaug30,plusaug84,plusboost62,plusqrr,plusv1,q]
             ·linarith only[F,I,Q,a7,bad62,c2,d4,j,plusaug29,plusaug30,plusaug84,plusboost62,plusqrr,plusv1,q]
             ·linarith only[F,I,a7,bad62,c2,d4,d6,j,plusaug29,plusaug30,plusaug84,plusboost62,plusqrr,plusv1,q]
 ·rcases Q with Q|Q
  ·rcases plusaug30 with plusaug30|plusaug30
   ·linarith only[M,P,Q,a0,a9,bad62,c0,c2,d1,d6,f0,h2,plusaug30,plusv1,score62,u,vb65]
   ·linarith only[M,P,Q,a0,a9,bad62,c0,c2,d1,d6,f0,h2,plusaug29,plusaug30,plusv1,score62,u]
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases e1 with e1|e1
    ·rcases pluscut8 with pluscut8|pluscut8
     ·linarith only[M,P,a0,a9,bad62,c2,c6,d1,d6,e1,f0,plusaug30,pluscut8,plusv1,u,vb65]
     ·rcases plusqrr with plusqrr|plusqrr
      ·rcases a7 with a7|a7
       ·linarith only[F,M,P,Q,a0,a7,b6,bad62,c2,d6,f,j,plusaug30,pluscut8,plusv1,vb65]
       ·linarith only[F,M,P,a7,a9,bad62,c2,c6,d1,f0,j,plusaug30,pluscut8,plusqrr,plusv1,u,vb65]
      ·rcases a7 with a7|a7
       ·linarith only[F,M,P,Q,a0,a7,b6,bad62,c2,d6,f,j,plusaug30,pluscut8,plusv1,vb65]
       ·linarith only[F,I,M,P,Q,a0,a7,a9,bad62,c2,d6,j,plusaug30,pluscut8,plusqrr,plusv1,vb65]
    ·linarith only[M,P,Q,a0,bad62,c0,c2,d1,e1,f0,h,h2,plusaug30,plusv1,score62,u,vb65]
   ·rcases plusintD with plusintD|plusintD
    ·linarith only[M,P,Q,a0,a9,bad62,c2,f0,h2,plusaug29,plusaug30,plusintD,plusv1,score62]
    ·rcases e1 with e1|e1
     ·rcases plusqrr with plusqrr|plusqrr
      ·rcases a7 with a7|a7
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[I,plusaug2,plusaug30]
        ·linarith only[F,M,P,Q,a7,b6,bad62,c2,d6,f,h2,j,plusaug2,plusaug29,plusaug30,plusv1,score62]
        ·linarith only[F,P,Q,a0,a7,b6,bad62,c2,d6,f,h2,j,plusaug2,plusaug29,plusaug30,plusv1,score62]
       ·linarith only[M,P,a7,a9,bad62,c2,d1,e1,f0,h2,j,plusaug29,plusaug30,plusintD,plusqrr,plusv1,score62,u]
      ·rcases a7 with a7|a7
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·linarith only[I,plusaug2,plusaug30]
        ·linarith only[F,M,P,Q,a7,b6,bad62,c2,d6,f,h2,j,plusaug2,plusaug29,plusaug30,plusv1,score62]
        ·linarith only[F,P,Q,a0,a7,b6,bad62,c2,d6,f,h2,j,plusaug2,plusaug29,plusaug30,plusv1,score62]
       ·linarith only[F,I,M,P,Q,a0,a7,a9,bad62,c2,d6,h2,j,plusaug29,plusaug30,plusqrr,plusv1,score62]
     ·linarith only[F,M,P,Q,bad62,c0,c2,e1,h2,plusaug29,plusaug30,plusintD,plusv1,r,score62]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65qa (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0≤2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v:=by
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
 refine tree65qa (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r21 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ty;omega
 ·clear * - la;omega
 ·clear * - la;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - score62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 na;omega
 ·clear * - r32 r30 na;omega
 ·clear * - ;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - red;omega
 ·clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
