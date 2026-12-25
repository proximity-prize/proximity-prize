import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67bpb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (I:0≤ -i+e)
 (w:0≤ H)
 (A:0≤ 1-i-H)
 (b5:0≤ -H+e)
 (P:0≤ a)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (c4:0≤ s)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (b1:0≤ 2*a+2*i+4*R+m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a8:0≤ a-o+2*R-T-2*g+uu)
 (h9:0≤ -a+o+yy-R+g-zz)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (f2:0≤ -uu+zz∨0≤ -yr+zz)
 (j:0≤ 1-R-T+v)
 (a4:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (b4:0≤ -2-k∨0≤ k)
 (t:0≤ -k∨0≤ -2+k)
 (D:0≤ -1-d∨0≤ d)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug44:0≤ -(xr)+(0)∨0≤ (xr)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspbc49:0≤ (a+R)-1∨0≤ 0-(a+R))
 (pluspbc50:0≤ (a+R)+0∨0≤ -1-(a+R)):
 0≤10*k+1*s+1*a-3*d+18*o-1*z+42*i-3*b+1*yy+10*H-18*T+19*v:=by
 by_contra! bad62
 rcases rowX63 with rowX63|rowX63
 ·rcases plusaug30 with plusaug30|plusaug30
  ·rcases plusaug37 with plusaug37|plusaug37
   ·rcases a2 with a2|a2
    ·rcases p with p|p
     ·linarith only[I,L,N,V,rowX63,a2,a4,a6,b7,bad62,c4,f0,h8,j,p,plusaug30,plusaug37,w,x]
     ·linarith only[B,L,M,Q,a2,a6,b1,bad62,f0,h6,j,old62,p,plusaug30,w,x]
    ·rcases f2 with f2|f2
     ·linarith only[Q,a2,a6,a8,a9,bad62,c4,c7,f0,f2,h,h8,h9,j,plusaug30,plusaug37,w,y]
     ·linarith only[B,M,a2,a6,a9,bad62,c7,f2,h,h6,h9,j,plusaug30,plusaug37,w,y]
   ·rcases D with D|D
    ·rcases pluspbc50 with pluspbc50|pluspbc50
     ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
      ·linarith only[D,I,P,c7,h,plusaug2]
      ·linarith only[D,P,h,plusaug2,plusaug26]
      ·rcases d6 with d6|d6
       ·rcases b4 with b4|b4
        ·linarith only[A,B,P,b4,b9,c7,d6,f1,h,plusaug2,plusaug37,x]
        ·linarith only[B,D,M,P,b4,bad62,c7,d6,f0,f1,h,h4,j,plusaug2,plusaug30,pluspbc50,w,y]
       ·linarith only[A,D,P,bad62,c4,c7,d6,f0,f1,h,h4,j,plusaug30,pluspbc50,y]
     ·linarith only[P,b1,plusaug26,plusaug37,pluspbc50]
    ·rcases a2 with a2|a2
     ·rcases pluspbc49 with pluspbc49|pluspbc49
      ·linarith only[L,rowX63,a2,a6,b5,b7,bad62,c4,f0,h6,j,old62,plusaug30,plusaug37,pluspbc49,w,x]
      ·linarith only[L,V,a2,a6,b1,bad62,c4,f0,h4,j,old62,plusaug30,plusaug37,pluspbc49,w,x]
     ·rcases d6 with d6|d6
      ·rcases a0 with a0|a0
       ·rcases t with t|t
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[B,D,I,M,Q,a0,a2,a9,b9,bad62,d6,f0,f1,h,h6,old62,plusaug2,plusaug30,plusaug37,t]
         ·linarith only[B,Q,a2,a6,a9,b0,b3,b9,bad62,c4,d6,f0,f1,h,h6,old62,plusaug2,plusaug30,x]
         ·linarith only[B,D,I,M,rowX63,a0,a2,a9,b7,b9,bad62,d6,f0,f1,h,h8,j,plusaug2,plusaug30,plusaug37,t,y]
        ·linarith only[D,rowX63,a2,a6,a9,b5,b7,bad62,c4,f0,h,h6,j,plusaug30,plusaug37,t,w,y]
       ·rcases plusaug44 with plusaug44|plusaug44
        ·linarith only[N,rowX63,a0,a6,b0,b5,b7,bad62,c4,c7,f0,h,h8,j,old62,plusaug30,plusaug44,x]
        ·linarith only[A,D,rowX63,a2,a6,a9,b5,b7,bad62,c4,f0,f1,h,h6,old62,plusaug30,plusaug37,plusaug44,x]
      ·rcases a0 with a0|a0
       ·rcases pluspbc49 with pluspbc49|pluspbc49
        ·rcases t with t|t
         ·linarith only[D,I,rowX63,a0,a2,a9,b7,bad62,c4,d6,f0,f1,h,h6,plusaug30,plusaug37,pluspbc49,t,y]
         ·linarith only[D,I,rowX63,a2,a6,a9,b7,bad62,c4,f0,h,h6,j,plusaug30,plusaug37,t,w,y]
        ·linarith only[D,a2,a6,a9,b1,bad62,c4,d6,f0,f1,h,h6,old62,plusaug30,pluspbc49,w,x]
       ·rcases plusaug44 with plusaug44|plusaug44
        ·linarith only[N,rowX63,a0,a6,b0,b5,b7,bad62,c4,c7,f0,h,h8,j,old62,plusaug30,plusaug44,x]
        ·linarith only[A,D,rowX63,a2,a6,a9,b5,b7,bad62,c4,f0,f1,h,h6,old62,plusaug30,plusaug37,plusaug44,x]
  ·rcases d6 with d6|d6
   ·rcases f2 with f2|f2
    ·rcases plusaug37 with plusaug37|plusaug37
     ·rcases p with p|p
      ·linarith only[B,M,N,b0,b3,bad62,c7,d6,f0,h,h8,j,p,plusaug29,plusaug30,plusaug37,w,y]
      ·rcases a2 with a2|a2
       ·linarith only[B,L,M,V,a2,b1,b3,bad62,f0,h8,j,old62,p,plusaug29,plusaug30,plusaug37,w,x]
       ·linarith only[B,M,a2,a9,b0,b3,bad62,c7,f0,h,h8,j,p,plusaug29,plusaug30,plusaug37,w,y]
     ·rcases pluspbc49 with pluspbc49|pluspbc49
      ·rcases D with D|D
       ·linarith only[B,D,M,b0,b3,b9,bad62,c7,d6,f0,f1,h,h4,j,plusaug29,plusaug30,pluspbc49,x,y]
       ·rcases b4 with b4|b4
        ·linarith only[A,B,D,M,Q,b4,b9,bad62,d6,f0,f1,h,h8,j,old62,plusaug29,plusaug37,pluspbc49,x]
        ·linarith only[B,D,I,M,Q,rowX63,b4,b7,bad62,d6,f0,f1,h,h8,j,plusaug29,plusaug30,plusaug37,pluspbc49,w,y]
      ·rcases a2 with a2|a2
       ·linarith only[B,L,M,P,Q,a2,a8,b1,b9,bad62,c7,d6,f1,f2,h4,h9,j,old62,plusaug29,plusaug30,plusaug37,x]
       ·rcases D with D|D
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[I,plusaug2,plusaug30]
         ·linarith only[D,P,h,plusaug2,plusaug26]
         ·rcases b4 with b4|b4
          ·linarith only[A,B,P,b4,b9,c7,d6,f1,h,plusaug2,plusaug37,x]
          ·linarith only[B,D,M,a2,a9,b4,bad62,c7,d6,f0,f1,h,h4,plusaug2,plusaug29,plusaug30,w,y]
        ·linarith only[B,D,M,a2,a8,a9,b1,b3,b9,bad62,d6,f1,f2,h,h6,h9,old62,plusaug29,plusaug30,pluspbc49,w,x]
    ·rcases a2 with a2|a2
     ·rcases p with p|p
      ·linarith only[B,L,M,N,P,Q,V,a2,b9,bad62,d6,f0,h4,j,old62,p,plusaug29,plusaug30,w,x]
      ·linarith only[B,L,M,Q,V,a2,b1,b3,bad62,f0,h4,h8,j,old62,p,plusaug29,plusaug30,w,x]
     ·rcases b4 with b4|b4
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·linarith only[I,plusaug2,plusaug30]
       ·linarith only[B,M,Q,a2,a9,b0,b3,b9,bad62,d6,f0,f1,h,h6,old62,plusaug2,plusaug29,plusaug30,x]
       ·linarith only[A,B,P,b4,b9,c7,d6,f1,h,plusaug2,plusaug26,x]
      ·linarith only[B,M,a2,a9,b4,bad62,c7,f2,h,h4,h8,h9,j,plusaug29,plusaug30,w,y]
   ·rcases a2 with a2|a2
    ·rcases f2 with f2|f2
     ·rcases p with p|p
      ·linarith only[L,N,Q,a2,a8,b1,bad62,c4,c7,f2,h4,h8,h9,j,old62,p,plusaug29,plusaug30,w,x]
      ·linarith only[B,L,M,V,a2,a8,b1,b3,bad62,f0,f2,h4,h8,h9,j,old62,p,plusaug29,plusaug30,w,x]
     ·rcases p with p|p
      ·linarith only[B,L,M,N,V,a2,b1,bad62,f2,h4,h8,h9,j,old62,p,plusaug29,plusaug30,w,x]
      ·linarith only[B,L,M,Q,V,a2,b1,b3,bad62,f0,h4,h8,j,old62,p,plusaug29,plusaug30,w,x]
    ·rcases b4 with b4|b4
     ·rcases pluspbc50 with pluspbc50|pluspbc50
      ·rcases D with D|D
       ·linarith only[A,D,b4,c7,d6,f1,h,plusaug30,pluspbc50]
       ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
        ·linarith only[plusaug29,plusone62]
        ·linarith only[A,D,I,rowX63,a2,a9,b4,b7,bad62,c4,d6,f0,f1,h,h8,old62,plusaug30,plusone62,x]
        ·linarith only[A,I,rowX63,b4,b7,d6,f1,plusaug26,plusone62,x]
        ·linarith only[A,b4,d6,f1,plusaug30,plusone62,pluspbc50]
        ·linarith only[b4,plusone62]
        ·linarith only[b0,plusaug26,plusone62,x]
        ·linarith only[A,b4,d6,f1,plusaug30,plusone62,pluspbc50]
      ·linarith only[P,b1,b4,plusaug26,pluspbc50,x]
     ·linarith only[I,rowX63,a2,a9,b4,b7,bad62,c4,c7,f0,h,h8,j,plusaug29,plusaug30,w,x,y]
 ·rcases a2 with a2|a2
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases p with p|p
    ·rcases f2 with f2|f2
     ·linarith only[L,N,Q,rowX63,a2,a4,a6,a8,b1,b5,b7,bad62,c4,f2,h4,h9,j,old62,p,plusaug30,w,x]
     ·linarith only[B,I,L,M,N,V,rowX63,a2,a6,b1,b7,bad62,f2,h4,h9,j,old62,p,plusaug30,w,x]
    ·linarith only[B,L,M,Q,a2,a6,b1,bad62,f0,h6,j,old62,p,plusaug30,w,x]
   ·rcases p with p|p
    ·linarith only[I,L,N,V,rowX63,a2,b1,b7,bad62,c4,f0,h4,j,old62,p,plusaug29,plusaug30,w,x]
    ·linarith only[B,L,M,Q,V,a2,b1,b3,bad62,f0,h4,h8,j,old62,p,plusaug29,plusaug30,w,x]
  ·rcases plusaug30 with plusaug30|plusaug30
   ·rcases D with D|D
    ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
     ·linarith only[D,I,P,c7,h,plusaug2]
     ·linarith only[D,P,h,plusaug2,plusaug26]
     ·rcases d6 with d6|d6
      ·rcases b4 with b4|b4
       ·linarith only[A,B,P,b4,b9,c7,d6,f1,h,plusaug2,plusaug26,x]
       ·linarith only[B,D,M,P,a2,a9,b4,bad62,c7,d6,f0,f1,h,h4,plusaug2,plusaug30,w,y]
      ·rcases pluspbc50 with pluspbc50|pluspbc50
       ·linarith only[A,D,P,a2,a9,bad62,c4,c7,d6,f0,f1,h,h4,plusaug30,pluspbc50,y]
       ·linarith only[P,a2,a9,b1,bad62,c4,c7,f0,h,h4,plusaug26,plusaug30,pluspbc50,w,x,y]
    ·rcases d6 with d6|d6
     ·rcases a0 with a0|a0
      ·rcases t with t|t
       ·rcases plusaug37 with plusaug37|plusaug37
        ·linarith only[B,D,M,Q,a2,a9,bad62,c7,d6,f0,f1,h,h8,plusaug30,plusaug37,t,w,y]
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·linarith only[B,D,I,M,Q,a0,a2,a9,b9,bad62,d6,f0,f1,h,h6,old62,plusaug2,plusaug30,plusaug37,t]
         ·linarith only[B,Q,a2,a6,a9,b0,b3,b9,bad62,c4,d6,f0,f1,h,h6,old62,plusaug2,plusaug30,x]
         ·linarith only[B,D,I,M,rowX63,a0,a2,a9,b7,b9,bad62,d6,f0,f1,h,h8,j,plusaug2,plusaug30,plusaug37,t,y]
       ·linarith only[B,M,Q,a2,a6,a9,bad62,c7,d6,f0,f1,h,h6,plusaug30,t,w,y]
      ·linarith only[D,rowX63,a0,a2,a6,a9,b5,b7,bad62,c4,c7,f0,h,h6,j,old62,plusaug30,x]
     ·rcases pluspbc49 with pluspbc49|pluspbc49
      ·rcases plusaug37 with plusaug37|plusaug37
       ·linarith only[rowX63,a2,a6,a9,b5,b7,bad62,c4,c7,f0,h,h8,j,plusaug30,plusaug37,w,x,y]
       ·linarith only[D,rowX63,a2,a6,a9,b5,b7,bad62,c4,d6,f0,f1,h,h6,old62,plusaug30,plusaug37,pluspbc49,x]
      ·linarith only[D,a2,a6,a9,b1,bad62,c4,d6,f0,f1,h,h6,old62,plusaug30,pluspbc49,w,x]
   ·rcases d6 with d6|d6
    ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
     ·linarith only[I,plusaug2,plusaug30]
     ·linarith only[B,M,Q,a2,a9,b0,b3,b9,bad62,d6,f0,f1,h,h6,old62,plusaug2,plusaug29,plusaug30,x]
     ·rcases b4 with b4|b4
      ·linarith only[A,B,P,b4,b9,c7,d6,f1,h,plusaug2,plusaug26,x]
      ·linarith only[B,M,a2,a9,b4,bad62,c7,d6,f0,f1,h,h4,h8,plusaug2,plusaug29,plusaug30,w,y]
    ·rcases b4 with b4|b4
     ·rcases pluspbc50 with pluspbc50|pluspbc50
      ·linarith only[A,I,rowX63,b4,b7,d6,f1,plusaug26,pluspbc50,x]
      ·linarith only[P,b1,b4,plusaug26,pluspbc50,x]
     ·linarith only[I,rowX63,a2,a9,b4,b7,bad62,c4,c7,f0,h,h8,j,plusaug29,plusaug30,w,x,y]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67bpb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤10*k+1*s+1*a-3*d+18*o-1*(a%2)+42*i-3*b+1*yy+10*H-18*T+19*v:=by
 have old62:=row_b r pr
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
 refine tree67bpb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - tv;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
