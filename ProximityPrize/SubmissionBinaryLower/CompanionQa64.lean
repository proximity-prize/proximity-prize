import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 2))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 2))) (.v 3))
private noncomputable def fr3:FQ.R:=.lt (.add (.sub (.add (.add (.add (.mul 2 (.v 1)) (.mul 1 (.v 4))) (.mul 3 (.v 5))) (.mul 6 (.v 2))) (.mul 4 (.v 0))) (.mul 2 (.v 3))) (.k 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 2))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 3 (.v 2))) (.mul 2 (.v 6))) (.v 7))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 8))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 9))) (.v 8)) (.v 7))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 10))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 2)) (.v 11))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 5))) (.mul 2 (.v 10)))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 1) (.mul 2 (.v 4))) (.mul 4 (.v 9))) (.mul 4 (.v 11)))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 0))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 10)) (.mul 4 (.v 2))) (.mul 3 (.v 6)))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 2)) (.v 8))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 5))) (.mul 2 (.v 7)))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 11))) (.mul 3 (.v 12))) (.v 2))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.v 1) (.v 10)) (.v 12)) (.mul 4 (.v 8))) (.mul 2 (.v 9)))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.mul 2 (.v 1)) (.v 11)) (.v 5)) (.mul 7 (.v 2))) (.mul 2 (.v 0))) (.mul 2 (.v 3)))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 5))) (.mul 2 (.v 8)))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 3))) (.v 7))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr31:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 2))) (.mul 2 (.v 4)))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr33:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 3)) (.k 1))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 6)) (.k 1))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 5))) (.mul 2 (.v 9)))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.v 8)) (.v 2)) (.v 6))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 5))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 6)) (.v 5)) (.v 8)) (.v 2)) (.k 2))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 4))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 3)) (.v 2)) (.v 4)) (.v 1)))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 8)) (.mul 4 (.v 6))) (.v 7))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.neg (.v 4))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1],[1,1]⟩,⟨[fr7,fr6],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr7,fr6],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr2,fr3,fr4,fr5,fr6],[2,1,3,1,4]⟩,⟨[fr2,fr3,fr4,fr6,fr8],[2,1,3,4,1]⟩,⟨[fr2,fr3,fr0,fr36,fr37],[2,1,4,1,3]⟩,⟨[fr2,fr3,fr4,fr5,fr6],[2,1,3,1,4]⟩,⟨[fr2,fr3,fr4,fr6,fr8],[2,1,3,4,1]⟩,⟨[fr2,fr3,fr0,fr36,fr37],[2,1,4,1,3]⟩]
private theorem frk1:FQ.allOk 6 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr9,fr2,fr10,fr11,fr12,fr3,fr13,fr4,fr14,fr15,fr16,fr17,fr8],[2,2,2,2,4,1,8,7,2,2,4,4,3]⟩,⟨[fr45,fr2,fr10,fr11,fr12,fr3,fr13,fr4,fr14,fr15,fr16,fr17,fr8],[2,2,4,2,4,1,8,7,2,2,8,4,5]⟩]
private theorem frk2:FQ.allOk 12 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr18,fr19,fr20,fr3,fr21,fr4,fr22,fr23,fr24,fr0,fr16,fr17,fr8,fr25],[12,12,3,4,24,20,6,2,6,2,9,6,6,4]⟩,⟨[fr18,fr19,fr20,fr3,fr21,fr4,fr22,fr23,fr24,fr0,fr16,fr17,fr8,fr25],[12,12,3,4,24,20,6,2,6,2,9,6,6,4]⟩]
private theorem frk3:FQ.allOk 13 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr9,fr2,fr3,fr26,fr27,fr0,fr28,fr16,fr17,fr8],[3,4,8,12,24,5,3,6,27,5]⟩,⟨[fr9,fr3,fr4,fr26,fr27,fr0,fr28,fr35,fr17,fr8],[1,2,2,2,4,3,1,2,5,1]⟩,⟨[fr9,fr3,fr26,fr27,fr41,fr16,fr28,fr35,fr17],[2,4,7,14,2,3,2,1,16]⟩,⟨[fr45,fr10,fr3,fr4,fr0,fr28,fr35,fr17,fr8],[1,1,2,6,7,1,4,1,2]⟩,⟨[fr45,fr10,fr3,fr4,fr0,fr28,fr35,fr17,fr8],[1,1,2,6,7,1,4,1,2]⟩,⟨[fr45,fr10,fr3,fr41,fr0,fr28,fr35,fr17,fr37],[1,1,2,2,7,1,4,1,8]⟩,⟨[fr45,fr3,fr4,fr5,fr39,fr42,fr0,fr28,fr17],[1,2,2,2,3,4,4,1,4]⟩]
private theorem frk4:FQ.allOk 9 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr29,fr30,fr31,fr32,fr33,fr34],[2,2,1,1,2,1]⟩,⟨[fr29,fr30,fr31,fr32,fr33,fr34],[2,2,1,1,2,1]⟩,⟨[fr43,fr30,fr44,fr34],[1,1,1,1]⟩,⟨[fr29,fr30,fr31,fr32,fr33,fr34],[2,2,1,1,2,1]⟩,⟨[fr43,fr30,fr44,fr34],[1,1,1,1]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr9,fr3,fr38,fr18,fr39,fr40,fr28,fr35,fr17],[1,2,3,6,1,1,1,1,8]⟩,⟨[fr9,fr3,fr5,fr38,fr18,fr39,fr42,fr0,fr28,fr17],[1,2,1,2,4,2,2,1,1,7]⟩,⟨[fr45,fr2,fr10,fr3,fr38,fr18,fr0,fr28,fr16,fr17,fr8],[3,4,3,8,12,24,5,3,12,27,8]⟩,⟨[fr45,fr3,fr4,fr38,fr18,fr39,fr40,fr28,fr35,fr17,fr46],[3,6,2,8,16,5,8,3,4,24,2]⟩,⟨[fr45,fr10,fr3,fr5,fr38,fr18,fr41,fr16,fr28,fr35,fr17],[2,2,4,2,7,14,2,7,2,1,16]⟩]
private theorem frk6:FQ.allOk 10 frc6=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64qa {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (c5:0≤ 1-i-H)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (F:0≤ k+3*i+T)
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a9:0≤ -2*l+4*i+3*m)
 (p:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (e5:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (score62:0≤ 2*k+d+z+7*i-2*b+2*T)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (plusbs:0≤ i-b)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1):
 0≤2*k+1*a+3*z+6*i-4*b+2*T:=by
 by_contra! bad62
 rcases C with C|C
 ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
  ·exact FQ.f1 frk0 0 ⟨plusaug29,plusboost62,trivial⟩
  ·exact FQ.f6 frk1 0 ⟨F,bad62,c6,d6,plusboost62,trivial⟩
  ·rcases plusparA with plusparA|plusparA|plusparA
   ·exact FQ.f1 frk0 1 ⟨plusboost62,plusparA,trivial⟩
   ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
    ·exact FQ.f1 frk0 2 ⟨plusaug29,plusboost63,trivial⟩
    ·exact FQ.f6 frk1 1 ⟨F,bad62,c6,plusboost63,plusparA,trivial⟩
    ·rcases e5 with e5|e5
     ·rcases p with p|p
      ·exact FQ.f12 frk2 0 ⟨C,F,I,S,a2,bad62,c5,c6,e5,p,plusboost63,plusbs,plusparA,trivial⟩
      ·exact FQ.f13 frk3 0 ⟨M,a2,a9,bad62,c5,c6,e5,h,p,plusaug29,plusboost63,plusbs,plusparA,score62,trivial⟩
     ·exact FQ.f9 frk4 0 ⟨C,F,bad62,e5,g8,plusaug29,plusaug32,plusboost63,plusbs,plusparA,trivial⟩
    ·rcases e5 with e5|e5
     ·exact FQ.f5 frk5 0 ⟨a2,c6,e5,h0,plusaug26,plusboost63,trivial⟩
     ·exact FQ.f9 frk4 1 ⟨C,bad62,c6,e5,g8,plusaug29,plusaug32,plusboost63,plusbs,plusparA,trivial⟩
   ·exact FQ.f6 frk1 2 ⟨F,bad62,plusaug29,plusboost62,plusparA,trivial⟩
  ·rcases e5 with e5|e5
   ·exact FQ.f5 frk5 1 ⟨a2,c6,e5,h0,plusaug26,plusboost62,trivial⟩
   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
    ·exact FQ.f10 frk6 0 ⟨C,bad62,e5,g8,g9,plusadv12,plusaug32,plusboost62,plusbs,trivial⟩
    ·exact FQ.f9 frk4 2 ⟨C,bad62,e5,g8,h2,plusadv12,plusaug32,plusboost62,plusbs,trivial⟩
    ·exact FQ.f10 frk6 1 ⟨C,bad62,d6,e5,g8,g9,plusadv12,plusaug29,plusaug32,plusbs,trivial⟩
    ·exact FQ.f5 frk5 2 ⟨I,c6,plusadv12,plusboost62,trivial⟩
 ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
  ·exact FQ.f1 frk0 3 ⟨plusaug29,plusboost62,trivial⟩
  ·exact FQ.f6 frk1 3 ⟨F,bad62,c6,d6,plusboost62,trivial⟩
  ·rcases plusparA with plusparA|plusparA|plusparA
   ·exact FQ.f1 frk0 4 ⟨plusboost62,plusparA,trivial⟩
   ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
    ·exact FQ.f1 frk0 5 ⟨plusaug29,plusboost63,trivial⟩
    ·exact FQ.f6 frk1 4 ⟨F,bad62,c6,plusboost63,plusparA,trivial⟩
    ·rcases e5 with e5|e5
     ·rcases p with p|p
      ·exact FQ.f12 frk2 1 ⟨C,F,I,S,a2,bad62,c5,c6,e5,p,plusboost63,plusbs,plusparA,trivial⟩
      ·exact FQ.f13 frk3 1 ⟨M,a2,a9,bad62,c5,c6,e5,h,p,plusaug29,plusboost63,plusbs,plusparA,score62,trivial⟩
     ·exact FQ.f10 frk6 2 ⟨C,F,I,bad62,e5,g8,plusaug29,plusaug32,plusboost63,plusbs,plusparA,trivial⟩
    ·exact FQ.f9 frk4 3 ⟨C,I,bad62,c6,plusaug29,plusaug32,plusboost63,plusbs,plusparA,trivial⟩
   ·exact FQ.f6 frk1 5 ⟨F,bad62,plusaug29,plusboost62,plusparA,trivial⟩
  ·rcases e5 with e5|e5
   ·exact FQ.f5 frk5 3 ⟨a2,c6,e5,h0,plusaug26,plusboost62,trivial⟩
   ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
    ·rcases plusparA with plusparA|plusparA|plusparA
     ·exact FQ.f10 frk6 3 ⟨C,bad62,c6,e5,g8,g9,plusadv12,plusaug32,plusboost62,plusbs,plusparA,trivial⟩
     ·exact FQ.f9 frk4 4 ⟨C,I,bad62,c6,plusaug29,plusaug32,plusboost62,plusbs,plusparA,trivial⟩
     ·exact FQ.f9 frk4 5 ⟨C,I,bad62,h2,plusaug29,plusaug32,plusboost62,plusbs,plusparA,trivial⟩
    ·exact FQ.f10 frk6 4 ⟨C,I,bad62,d6,e5,g8,h2,plusadv12,plusaug32,plusboost62,plusbs,trivial⟩
    ·exact FQ.f9 frk4 6 ⟨C,bad62,c6,d6,g9,plusadv12,plusaug29,plusaug32,plusbs,trivial⟩
    ·exact FQ.f5 frk5 4 ⟨I,c6,plusadv12,plusboost62,trivial⟩

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64qa (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v):
 0≤2*k+1*a+3*(a%2)+6*i-4*b+2*T:=by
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
 refine tree64qa (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r24;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r3;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
