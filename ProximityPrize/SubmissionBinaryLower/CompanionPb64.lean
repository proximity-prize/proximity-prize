import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 2)) (.v 2)) (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 0)))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 2 (.v 4))) (.v 5)) (.k 1))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.sub (.neg (.v 4)) (.mul 2 (.v 2)))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 2 (.v 1))) (.v 2)) (.k 1))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 4) (.mul 2 (.v 0))) (.mul 4 (.v 1))) (.mul 4 (.v 3)))
private noncomputable def fr11:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.add (.v 4) (.v 1)) (.mul 3 (.v 3))) (.mul 2 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 2))) (.mul 4 (.v 0))) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.add (.v 4) (.v 1)) (.mul 3 (.v 3))) (.mul 2 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 2))) (.mul 4 (.v 0)))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.add (.v 4) (.mul 2 (.v 2)))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 4)) (.mul 2 (.v 0))) (.mul 4 (.v 1))) (.mul 4 (.v 3))) (.mul 2 (.v 5)))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 3))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.neg (.v 5))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 2)) (.v 0)) (.mul 2 (.v 1)))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 0))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 0)) (.v 3))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))) (.v 7)) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr22:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.add (.v 6) (.v 2)) (.mul 3 (.v 5))) (.mul 2 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 3))) (.mul 4 (.v 0))) (.k 0)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 10))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 6 (.v 6)) (.mul 3 (.v 2))) (.v 12)) (.mul 20 (.v 5))) (.mul 2 (.v 13))) (.mul 4 (.v 8)))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.sub (.neg (.v 6)) (.mul 2 (.v 5)))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 5)) (.v 2)) (.mul 2 (.v 4)))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr29:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr30:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr32:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 2)) (.v 1)) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 6))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr35:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 7)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 0))) (.mul 3 (.v 3))) (.v 5))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 7)) (.mul 2 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 6))) (.mul 2 (.v 10)))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr41:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))) (.v 8)) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr42:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.add (.v 7) (.v 2)) (.mul 3 (.v 5))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 3))) (.mul 4 (.v 0))) (.k 0)
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 12))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 6 (.v 7)) (.mul 3 (.v 2))) (.v 14)) (.mul 20 (.v 5))) (.mul 2 (.v 15))) (.mul 4 (.v 9)))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 16)) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 4))) (.mul 2 (.v 11))) (.mul 2 (.v 13)))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.sub (.neg (.v 7)) (.mul 2 (.v 5)))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.v 7) (.v 16)) (.v 3)) (.mul 4 (.v 6))) (.mul 2 (.v 11)))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr50:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr51:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 5)) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 6)))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 11)) (.mul 2 (.v 1))) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr55:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 10)) (.v 3)) (.v 7)) (.v 9))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.v 5) (.v 11)) (.v 2)) (.mul 4 (.v 4))) (.mul 2 (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6],[4,2,1,2,1,2,1]⟩,⟨[fr13,fr14,fr15,fr16,fr17],[1,1,4,2,2]⟩,⟨[fr13,fr14,fr15,fr16,fr17],[1,1,4,2,2]⟩,⟨[fr36,fr37,fr5,fr38,fr27],[2,1,1,2,1]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6],[4,2,1,2,1,2,1]⟩,⟨[fr36,fr37,fr5,fr38,fr27],[2,1,1,2,1]⟩]
private theorem frk0:FQ.allOk 6 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr7,fr8,fr9,fr10],[4,1,2,1]⟩,⟨[fr7,fr8,fr9,fr10],[4,1,2,1]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩,⟨[fr11,fr12],[1,1]⟩]
private theorem frk2:FQ.allOk 7 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr18,fr1,fr19,fr20,fr3,fr21,fr22,fr23,fr24,fr25,fr4,fr26,fr27,fr28,fr29],[4,2,8,6,2,4,2,4,1,4,3,4,3,1,2]⟩,⟨[fr18,fr1,fr19,fr20,fr3,fr21,fr22,fr23,fr24,fr25,fr4,fr26,fr27,fr28,fr29],[4,2,8,6,2,4,2,4,1,4,3,4,3,1,2]⟩]
private theorem frk3:FQ.allOk 14 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr30,fr31,fr32,fr33,fr34,fr35,fr16],[1,1,1,1,1,1,1]⟩,⟨[fr30,fr31,fr32,fr33,fr34,fr35,fr16],[1,1,1,1,1,1,1]⟩]
private theorem frk4:FQ.allOk 8 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr18,fr1,fr39,fr40,fr20,fr3,fr41,fr42,fr43,fr44,fr45,fr46,fr4,fr47,fr27,fr48,fr49,fr50],[4,2,2,8,6,2,4,2,4,1,2,4,3,4,3,2,1,2]⟩]
private theorem frk5:FQ.allOk 17 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr30,fr51,fr34,fr32,fr52,fr53,fr54,fr55,fr56,fr57],[2,1,2,2,2,1,2,2,2,1]⟩]
private theorem frk6:FQ.allOk 12 frc6=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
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
     ·exact FQ.f6 frk0 0 ⟨C,L,P,a2,plusaug26,pluspbc3,pluspbc8,trivial⟩
     ·rcases c0 with c0|c0
      ·rcases a0 with a0|a0
       ·rcases pluspbc1 with pluspbc1|pluspbc1
        ·exact FQ.f5 frk1 0 ⟨a0,pluspbc1,pluspbc8,q,trivial⟩
        ·exact FQ.f7 frk2 0 ⟨bad62,pluspbc1,trivial⟩
       ·rcases p with p|p
        ·rcases pluspbc6 with pluspbc6|pluspbc6
         ·exact FQ.f6 frk0 1 ⟨F,N,a0,p,pluspbc6,trivial⟩
         ·exact FQ.f7 frk2 1 ⟨bad62,pluspbc6,trivial⟩
        ·rcases pluspbc1 with pluspbc1|pluspbc1
         ·rcases pluspbc6 with pluspbc6|pluspbc6
          ·exact FQ.f14 frk3 0 ⟨C,L,Q,V,a2,a8,bad62,c0,d3,p,plusaug26,pluspbc1,pluspbc6,r,u,trivial⟩
          ·exact FQ.f7 frk2 2 ⟨bad62,pluspbc6,trivial⟩
         ·exact FQ.f7 frk2 3 ⟨bad62,pluspbc1,trivial⟩
      ·rcases a0 with a0|a0
       ·rcases pluspbc1 with pluspbc1|pluspbc1
        ·exact FQ.f5 frk1 1 ⟨a0,pluspbc1,pluspbc8,q,trivial⟩
        ·exact FQ.f7 frk2 4 ⟨bad62,pluspbc1,trivial⟩
       ·rcases p with p|p
        ·rcases pluspbc6 with pluspbc6|pluspbc6
         ·exact FQ.f6 frk0 2 ⟨F,N,a0,p,pluspbc6,trivial⟩
         ·exact FQ.f7 frk2 5 ⟨bad62,pluspbc6,trivial⟩
        ·exact FQ.f8 frk4 0 ⟨L,Q,a2,c0,f0,h7,p,trivial⟩
    ·exact FQ.f7 frk2 6 ⟨bad62,pluspbc3,trivial⟩
   ·exact FQ.f7 frk2 7 ⟨bad62,pluspbc8,trivial⟩
  ·rcases pluspbc4 with pluspbc4|pluspbc4
   ·rcases pluspbc6 with pluspbc6|pluspbc6
    ·rcases pluspbc3 with pluspbc3|pluspbc3
     ·exact FQ.f6 frk0 3 ⟨a2,h,pluspbc3,pluspbc4,pluspbc6,trivial⟩
     ·exact FQ.f7 frk2 8 ⟨bad62,pluspbc3,trivial⟩
    ·exact FQ.f7 frk2 9 ⟨bad62,pluspbc6,trivial⟩
   ·exact FQ.f7 frk2 10 ⟨bad62,pluspbc4,trivial⟩
 ·rcases a2 with a2|a2
  ·rcases pluspbc8 with pluspbc8|pluspbc8
   ·rcases pluspbc3 with pluspbc3|pluspbc3
    ·rcases C with C|C
     ·exact FQ.f6 frk0 4 ⟨C,L,P,a2,plusaug26,pluspbc3,pluspbc8,trivial⟩
     ·rcases p with p|p
      ·rcases c0 with c0|c0
       ·rcases pluspbc1 with pluspbc1|pluspbc1
        ·rcases pluspbc6 with pluspbc6|pluspbc6
         ·exact FQ.f17 frk5 0 ⟨C,L,N,Q,V,a2,a8,bad62,c0,d3,e2,p,plusaug26,pluspbc1,pluspbc6,q,r,u,trivial⟩
         ·exact FQ.f7 frk2 11 ⟨bad62,pluspbc6,trivial⟩
        ·exact FQ.f7 frk2 12 ⟨bad62,pluspbc1,trivial⟩
       ·exact FQ.f12 frk6 0 ⟨L,N,Q,a2,c0,e2,f0,h7,p,q,trivial⟩
      ·rcases c0 with c0|c0
       ·rcases pluspbc1 with pluspbc1|pluspbc1
        ·rcases pluspbc6 with pluspbc6|pluspbc6
         ·exact FQ.f14 frk3 1 ⟨C,L,Q,V,a2,a8,bad62,c0,d3,p,plusaug26,pluspbc1,pluspbc6,r,u,trivial⟩
         ·exact FQ.f7 frk2 13 ⟨bad62,pluspbc6,trivial⟩
        ·exact FQ.f7 frk2 14 ⟨bad62,pluspbc1,trivial⟩
       ·exact FQ.f8 frk4 1 ⟨L,Q,a2,c0,f0,h7,p,trivial⟩
    ·exact FQ.f7 frk2 15 ⟨bad62,pluspbc3,trivial⟩
   ·exact FQ.f7 frk2 16 ⟨bad62,pluspbc8,trivial⟩
  ·rcases pluspbc4 with pluspbc4|pluspbc4
   ·rcases pluspbc6 with pluspbc6|pluspbc6
    ·rcases pluspbc3 with pluspbc3|pluspbc3
     ·exact FQ.f6 frk0 5 ⟨a2,h,pluspbc3,pluspbc4,pluspbc6,trivial⟩
     ·exact FQ.f7 frk2 17 ⟨bad62,pluspbc3,trivial⟩
    ·exact FQ.f7 frk2 18 ⟨bad62,pluspbc6,trivial⟩
   ·exact FQ.f7 frk2 19 ⟨bad62,pluspbc4,trivial⟩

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
