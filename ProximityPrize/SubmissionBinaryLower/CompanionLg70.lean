import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
section ProofsCompanionLg70
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
namespace _IS160_0
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 19 (b 9 (b 4 (b 2 (b 1 (l (L z0 v7)) (l (L z0 (a (g v7) v15)))) (b 3 (l (L z0 v11)) (l (L z0 (d v3 v6))))) (b 6 (b 5 (l (L z0 (d z1 v6))) (l (L z0 v16))) (b 7 (l (L z0 (d (a v0 (m 2 v7)) v16))) (b 8 (l (L z0 (a (m (-2) v4) v5))) (l (L z0 v14)))))) (b 14 (b 11 (b 10 (l (L z0 v9)) (l (L z0 (d (a (g v1) (m 2 v2)) v5)))) (b 12 (l (L z0 (a (d (a (g v4) v5) v6) v7))) (b 13 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (L z0 (a (a z1 (m 4 v12)) v17)))))) (b 16 (b 15 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16)))) (b 17 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v9) v10)) (L z0 (d (d (g v2) v12) v14))))) (b 18 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19))))))))) (b 28 (b 23 (b 21 (b 20 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (l (L z0 (d z1 v22)))) (b 22 (l (A (L z0 (a (a (d (g (n 4)) v0) (m 2 v6)) (m 2 v22))) (L z0 (d (d v0 (m 2 v6)) (m 2 v22))))) (l (A (L z0 (d (d (g v0) (m 2 v3)) (m 2 v22))) (L z0 (a (a (a (g (n 4)) v0) (m 2 v3)) (m 2 v22))))))) (b 25 (b 24 (l (L z0 (a (a (d v13 v18) v22) v19))) (l (L z0 (a v13 z1)))) (b 26 (l (L z0 (a (a (a (d v0 v1) (m 5 v7)) v9) v13))) (b 27 (l (A (L z0 (g v15)) (A (L z0 (g v14)) (L z0 (d (d v5 (m 2 v4)) z1))))) (l (A (L z0 (a (a (g v17) (m 3 v7)) v3)) (A (L z0 (d (a (a (g v17) (m 4 v16)) (m 4 v7)) v15)) (L z0 (a (a (a (a (g v17) (m 2 v16)) v3) (m 2 v7)) v7))))))))) (b 33 (b 30 (b 29 (l (A (L z0 (a (g v10) (g z1))) (L z0 (d v10 z0)))) (l (A (L z0 (a (g v4) z1)) (L z0 (d v4 (n 2)))))) (b 31 (l (A (L z0 (a (g v0) (n 2))) (L z0 (d v0 (n 4))))) (b 32 (l (A (L z0 (d (g (n 2)) v10)) (L z0 (d v10 (g z1))))) (l (A (L z0 (d (n 2) (d v18 v22))) (L z0 (d (d v18 v22) (n 4)))))))) (b 35 (b 34 (l (A (L z0 (g v14)) (L z0 (d v14 z1)))) (l (A (L z0 (g v7)) (L z0 (d v7 z1))))) (b 36 (l (L z0 v8)) (b 37 (l (A (L z0 (d (a (m 2 v5) (m 4 v14)) (m 3 v16))) (B (L z0 (d (d (d (d (a v5 (m 2 v14)) v16) v7) v3) (m 2 v10))) (L z0 (a (a (a (a (d (g v5) (m 2 v14)) v16) v7) v3) (m 2 v10)))))) (l (T (a (a (a (a (d (a (d (a (a (d (m 3 v0) (m 4 v1)) (m 2 v2)) (m 6 v3)) (m 6 v4)) (m 2 v5)) (m 9 v6)) (m 15 v7)) (m 3 v9)) (m 2 v11)) (m 2 v13)) z0))))))))
def c:=u 16 17 0x1424240e142224103412182c2406a400144a282a2416141a341410364020242e6404
def e:=u 15 14 0x1a0c342868207049a030c4a3054d058e0424149088c080a181404
def _p:IntSum67.Proof:=(s 16 (u 15 13 0x1c0e38259018e001c0a28947031a0b2c143864c0806182404) (s 16 (s 28 (s 26 (u 15 13 0x4c1238043128e0634163810707920a18346070c080a181404) (s 22 (s 33 (u 18 18 0x15091240e15088f412140b20406050987c0a15128a40c310202c1e3d050a038281082446290b9e404) (s 26 (u 12 2 0x834842) (u 18 14 0x5104b5c0603098a44a0b030f416550202c1e510514432600d01446280814404))) (u 17 13 0x34289209060b048944c0c620b19020983c8414301c3008088604404))) (u 15 14 0xe074c12c80c7000e05144a3818d05960a1c326070c0806182404)) (s 22 (u 17 17 0x6418121215038484424103209080b2080c2c0a122511030482c5414301003070885cc404) (s 36 (s 34 (s 21 e (s 27 c (s 27 (u 17 19 0x290608848c40e22113104820596406ce00070088894502a0e0d1102188281836102440081085d8404) (u 17 18 0x4848640e12111904850585406b200091289054140c120d11020c8282036082420080885cc404)))) (u 16 17 0x64182424640e242284286412202c8406244aa4085414a044084860200c1c442ec404)) (s 31 (u 16 17 0x2c246c0e2c2254287c12b4060c262c4a2c0c541664087c14503e14462849542ef404) (s 34 (s 21 e (s 27 c (s 27 (s 28 (s 32 (s 33 (s 30 (u 18 19 0x2c24030382c22310407c12030982c4a0a0a8b40c450582c1e1f051b0382c0f28044051188849150b8f404) (s 29 (u 21 22 0x2884814422142140f10496780d12c00046010030982889408c1a1520a0220d8f60744883c3d01f2001080288c3d048110100250705085c78404) (u 16 18 0x2c24bc0e2c2254287c12b40654000c262c4a2c0cb4087c145038503a14462849542ef404))) (u 15 18 0x120c0c243844d0a0e090c4a2818d058e041c14c0708101821484420928080a177404)) (u 17 17 0x6418121219038c825240666000300848940c1a320a020d9807c4040102420080885c4404)) (u 16 18 0x64182424640e24226412e406cc000c02244a202a0c1a64140836403820488020442ec404)) (u 15 18 0xa12240e28449041a09082c880d9000a25182a48189058a0d3414206d00812176404)))) (u 16 18 0x84182c247c0e2c2294287c12202ccc062c4aa4086c14303ed044184880200c1c542ef404)))))))
end _IS160_0
set_option maxHeartbeats 140000000 in
private theorem tree70lg {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
 (b1:0≤ -i+e)
 (y:0≤ H)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (d7:0≤ -d+o-z+i)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (q:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (a0:0≤ 1-rB)
 (c5:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (a7:0≤ -k-2*a-2*rB∨0≤ -4+k+2*a+2*rB)
 (xv:0≤ v-xr+rB+yr)
 (vv:0≤ v+1)
 (old62:0≤ k-l+5*i+yy+v)
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug78:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug90:0≤ -(k)+(2)∨0≤ (k)-(4))
 (pluscut2:0≤ (-2)-(R)∨0≤ (R)-(-1))
 (pluscut3:0≤ (2)-(xr-rB)∨0≤ (xr-rB)-(4))
 (plusea:0≤ -g∨0≤ g-1)
 (plusintI:0≤ -i∨0≤ i-1)
 (plusnnB:0≤ b)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤3*k-4*l+2*s+6*a-6*d+2*o-9*z+15*i+3*yy+2*H+2*v:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 22 (.leaf zz) (.branch 23 (.leaf rB) (.leaf rC))))))
  _IS160_0._t
  _IS160_0._p
  ⟨⟨⟨⟨⟨b0,b1⟩,⟨y,a8⟩⟩,⟨⟨e1,b8⟩,⟨d6,⟨Q,a3⟩⟩⟩⟩,⟨⟨⟨a5,j⟩,⟨d7,⟨A,d8⟩⟩⟩,⟨⟨r,e5⟩,⟨q,⟨V,D⟩⟩⟩⟩⟩,⟨⟨⟨⟨b4,a0⟩,⟨c5,a7⟩⟩,⟨⟨xv,vv⟩,⟨old62,⟨plusaug0,plusaug33⟩⟩⟩⟩,⟨⟨⟨plusaug58,plusaug78⟩,⟨plusaug90,⟨pluscut2,pluscut3⟩⟩⟩,⟨⟨plusea,plusintI⟩,⟨plusnnB,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r70lg (r:Cell .lg o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .lg k l s a d o i b yy P R H T v):
 0≤3*k-4*l+2*s+6*a-6*d+2*o-9*(a%2)+15*i+3*yy+2*H+2*v:=by
 have old62:=row_e r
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
 obtain ⟨na,nb,nc⟩:=op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 subst zd
 refine tree70lg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - nb we je ex ey;omega
 ·clear * - nc;omega
 ·clear * - old62;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r32 r30 na nb nc ex ey we je;omega
 ·clear * - r32 r30 na nb nc ex ey we je;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 na nb nc ex ey we je;omega
 ·clear * - r32 r30 na nb nc ex ey we je;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r3;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionLg70
section ProofsCompanionQb70
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
namespace _IS160_1
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 14 (b 7 (b 3 (b 1 (l (L z0 (a (g v7) v15))) (b 2 (l (L z0 (d (d z1 v7) v11))) (l (L z0 v3)))) (b 5 (b 4 (l (L z0 (d v3 v6))) (l (L z0 v16))) (b 6 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (l (L z0 (d (a v0 (m 2 v7)) v16)))))) (b 10 (b 8 (l (L z0 (a (m (-2) v4) v5))) (b 9 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))))) (b 12 (b 11 (l (L z0 v9)) (l (L z0 (d (a (g v1) (m 2 v2)) v5)))) (b 13 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))))))) (b 21 (b 17 (b 15 (l (A (L z0 (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11))) (L z0 (d (a (d (a v0 v1) v5) (m 4 v11)) (m 2 v14))))) (b 16 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17)))) (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18)))))) (b 19 (b 18 (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v19))) (l (L z0 (a (d (a (d (a (a z1 v9) v13) v14) v17) v18) v19)))) (b 20 (l (L z0 (d z1 v20))) (l (A (L z0 (d (g z1) v4)) (L z0 v4)))))) (b 25 (b 23 (b 22 (l (L z0 (a (a (d (g (n 4)) v0) (m 2 v6)) (m 2 v20)))) (l (A (L z0 (g v15)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v14 z1)))))) (b 24 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8))))) (b 27 (b 26 (l (L z0 (d v7 z1))) (l (A (L z0 (a (g v10) (g z1))) (L z0 (d v10 z0))))) (b 28 (l (L z0 (g v2))) (l (T (a (a (a (d (a (d (a (d (a (a (d (d (m 7 v0) (m 3 v1)) (m 5 v2)) (m 6 v4)) (m 3 v5)) (m 2 v6)) (m 34 v7)) (m 17 v8)) (m 15 v9)) (m 3 v10)) (m 10 v11)) (m 1 v12)) (m 7 v13)) z0)))))))
def _p:IntSum67.Proof:=(s 20 (s 22 (u 12 3 0xc0082cc32) (s 22 (u 14 5 0xc0480a182c30b8c12) (s 26 (u 16 10 0x1426140664100c2a80280c0c0c1a442e20342412) (s 14 (u 14 7 0x14265018c2a207243280d2402) (u 14 12 0x50994069040c2a80a081c305902c50c94369009412))))) (u 18 20 0x9060742039090741e19010540e0905044060f0286c08090e1602815030241a39088d416890c38432910d88402))
end _IS160_1
set_option maxHeartbeats 14000000 in
private theorem tree70qb_part0 {k l s a d o z i b yy R H T v g e m xr yr zz rB:ℤ}
 (b1:0≤ -i+e)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (e5:0≤ 2*a+2*i+4*R+m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -a+o+yy-R+g-zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (a0:0≤ 1-rB)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusde:0≤ -s)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf xr))) (.branch 19 (.leaf yr) (.branch 20 (.leaf zz) (.leaf rB))))))
  _IS160_1._t
  _IS160_1._p
  ⟨⟨⟨⟨b1,⟨t,P⟩⟩,⟨⟨a8,b8⟩,⟨b2,d6⟩⟩⟩,⟨⟨Q,⟨b9,u⟩⟩,⟨⟨a5,j⟩,⟨A,e5⟩⟩⟩⟩,⟨⟨⟨c9,⟨K,G⟩⟩,⟨⟨h,I⟩,⟨a0,c6⟩⟩⟩,⟨⟨⟨c5,plusaug2⟩,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug58⟩,⟨plusde,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS160_2
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 27 (b 13 (b 6 (b 3 (b 1 (l (L z0 (a (g v7) v15))) (b 2 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11))))) (b 4 (l (L z0 (d v3 v6))) (b 5 (l (L z0 (d z1 v6))) (l (L z0 v16))))) (b 9 (b 7 (l (L z0 (d (a v0 (m 2 v7)) v16))) (b 8 (l (L z0 (a (m (-2) v4) v5))) (l (L z0 (d (a z1 (m 2 v4)) v5))))) (b 11 (b 10 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v14))) (b 12 (l (L z0 v9)) (l (L z0 (d (a (g v1) (m 2 v2)) v5))))))) (b 20 (b 16 (b 14 (l (L z0 (a (a v0 (m 3 v7)) v12))) (b 15 (l (L z0 (a (a z1 (m 4 v12)) v17))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))))) (b 18 (b 17 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))) (l (A (L z0 (g v8)) (A (L z0 (g v16)) (L z0 (d (a (a (g z1) v0) (m 2 v7)) v16)))))) (b 19 (l (L z0 (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)))) (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18))))))) (b 23 (b 21 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (b 22 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))))) (b 25 (b 24 (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20))) (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v20)))) (b 26 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21))) (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v21)))))))) (b 41 (b 34 (b 30 (b 28 (l (A (L z0 (a (g v18) v19)) (L z0 v19))) (b 29 (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21)))) (l (L z0 (d (a (a z1 v9) v13) v14))))) (b 32 (b 31 (l (L z0 (a (d (a (a z1 v9) v13) v14) v21))) (l (L z0 (a (d (a (d (a (a z1 v9) v13) v14) v18) v19) v21)))) (b 33 (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))) (l (L z0 (a (a (d (a (d (a (a (d v0 (m 2 v2)) v3) (m 2 v4)) v6) (m 6 v7)) (m 2 v8)) (m 4 v9)) (m 2 v13))))))) (b 37 (b 35 (l (L z0 (d z1 v22))) (b 36 (l (L z0 (a (a (d (a v9 v13) v14) v21) v22))) (l (A (L z0 (a (g v10) v12)) (L z0 (d (a (g (n 2)) v10) v12)))))) (b 39 (b 38 (l (A (L z0 (d (g z1) v4)) (L z0 v4))) (l (L z0 (a (a (d (g (n 4)) v0) (m 2 v6)) (m 2 v22))))) (b 40 (l (A (L z0 (d (a (d (g (n 4)) v0) (m 2 v6)) (m 2 v22))) (L z0 (a (d v0 (m 2 v6)) (m 2 v22))))) (l (L z0 (a (d (a (d (a (a (d (d (m 2 v0) (m 2 v1)) v3) (m 2 v5)) (m 10 v7)) (m 3 v8)) (m 4 v9)) (m 2 v10)) (m 2 v13)))))))) (b 48 (b 44 (b 42 (l (A (L z0 (g v15)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v14 z1))))) (b 43 (l (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d (d v5 (m 2 v4)) z1)))) (l (L z0 (d z1 v7))))) (b 46 (b 45 (l (L z0 (d z1 v8))) (l (L z0 (d v7 z1)))) (b 47 (l (A (L z0 (a (a (g v17) (m 3 v7)) v3)) (A (L z0 (d (a (a (g v17) (m 4 v16)) (m 4 v7)) v15)) (L z0 (a (a (a (a (g v17) (m 2 v16)) v3) (m 2 v7)) v7))))) (l (A (L z0 (a (g v10) (g z1))) (L z0 (d v10 z0))))))) (b 51 (b 49 (l (A (L z0 (a (g v2) z1)) (L z0 (d v2 (n 2))))) (b 50 (l (A (L z0 (d (g (n 2)) (a (d v0 (m 1 v18)) v22))) (L z0 (d (a (d v0 (m 1 v18)) v22) z0)))) (l (A (L z0 (d (g (n 2)) (d (d v0 (m 1 v18)) (m 1 v20)))) (L z0 (d (d (d v0 (m 1 v18)) (m 1 v20)) z0)))))) (b 53 (b 52 (l (B (L z0 (a (d (g v1) v5) (m 2 v2))) (L z0 (d (a v1 v5) (m 2 v2))))) (l (A (L z0 (g v4)) (L z0 (d v4 z1))))) (b 54 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (l (T (a (a (a (d (a (d (a (d (a (a (d (d (m 7 v0) (m 3 v1)) (m 5 v2)) (m 6 v4)) (m 3 v5)) (m 2 v6)) (m 34 v7)) (m 17 v8)) (m 15 v9)) (m 3 v10)) (m 10 v11)) (m 1 v12)) (m 7 v13)) z0))))))))
def c:=u 16 10 0x1444140664100c4c804a0c0c0c204456205e2412
def e:=u 12 3 0xc00852c5a
def f:=u 12 2 0x852854
def _p:IntSum67.Proof:=(s 47 (s 36 (s 50 (s 37 c (s 39 (s 53 (u 12 2 0xc5886a) (s 53 (u 21 18 0x2883415442382230081202c82c25406052200591b03c09403c241c02703f030b08100fc203821a109062700d4ce402) (s 53 (s 48 (s 42 (s 52 (u 14 5 0x1854315a06821a8c12) (u 17 20 0xa0d0b0a8a87c1442161419038a82814161205051b0581814080610150d0b830f4589a2d3818200d0306a)) (s 41 e (s 41 f (u 17 20 0xa0d0f0a8e87c3c280a0b0702828d9204a16060902028407434360c1c148c0a91458e22d48180a0d44404)))) (u 21 21 0x641a09a150990f82685004446062070990500c82c0a440032361131308d09c0640c8c2040190805486825418a122b149160c00c010404)) (s 53 (u 15 8 0x480c3130427140c2841115a02f406a) (s 53 (u 14 4 0x313084e902106a) (s 53 (u 14 5 0xc243030c2041aa404) (u 12 2 0x85e86a))))))) (s 49 (u 15 7 0x50a0626084e281850810314404) (s 42 (s 28 (u 19 18 0x5a160ac260c090ad110820b16038048d80709010270e43a0885c18151122c4445a4e0c4481902a33b8402) (s 52 (u 19 20 0xc858151084e13164442482c300e0123600c4c04860110e8621938054308b041168e02f15062040c9081a0b2093a402) (s 17 (u 18 22 0x90b03c0e030983444290514416100e00c40091b02430390e8640c110c83c08840896c5a0c1882064441a0241e030496402) (s 17 (u 17 22 0x38585c3e0a0703099388854145a0b220e028d814300827070e8686460228a2c69168f0c410641633a01a0483cc402) (u 17 22 0x3858140e06130d110a828b416181c051b02860084e3a1d0d0c8281060228a2c3916840c410641633a01a0483cc402))))) (s 41 e (s 41 f (s 48 (u 17 18 0x384c084822221105818d8904a0e120213878741c181c290c15118b1145a082f1618060c45402) (s 28 (u 19 20 0x1e834770b04a13300483488881059d81c1e410088d810138e21d3b42eae0a5111624a2d0f060240c44719c92094c402) (s 17 (u 18 20 0x90b02048051114416100e00c40091b1104a02138e43a1903044320b022102238148285457168241e070494402) (s 17 (u 17 20 0xa0d070b0a87c74445a0b200e06820146c0827090e86864d822382945161a8b4a06028311f19c983ca402) (u 18 19 0x242c081201444510584038091b1204a02138e43a110c8340836088e0520c15224585d1685467130794402))))))))))) (s 27 (u 18 19 0x5c2c1d0f0b42630120b414050584410051b074242d0b824081d0d1145885168b0640b19c14122c0d9a402) (u 18 19 0x5c2c1d0f05c2630120b414050584410051b01c242d0b824081d0d1145885168b0640b19c14122c0d9a402))) (s 37 c (s 46 (u 15 10 0x2024144418983090a0e140828ac417102f2404) (s 46 (s 17 (u 22 17 0x5a41a0c90f06b442080120534440e9058074400e91b029c4c17012803c24155020324340810622102211d14236402) (s 17 (u 14 7 0x20483000c1c8089c56217205e) (u 15 10 0x102444441800913060e44084045715842e205e))) (u 15 11 0x10122a222c4c18489030a0e5408a8ac417102f2404))))) (u 14 7 0x14445018c4c309245a817a404))
end _IS160_2
set_option maxHeartbeats 14000000 in
private theorem tree70qb_part1 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rB))))))
  _IS160_2._t
  _IS160_2._p
  ⟨⟨⟨⟨⟨b1,⟨y,t⟩⟩,⟨a8,⟨e1,b8⟩⟩⟩,⟨⟨d6,⟨Q,b9⟩⟩,⟨⟨u,a3⟩,⟨a5,j⟩⟩⟩⟩,⟨⟨⟨A,⟨d8,r⟩⟩,⟨⟨e5,n⟩,⟨c9,V⟩⟩⟩,⟨⟨K,⟨G,D⟩⟩,⟨⟨d5,d0⟩,⟨d9,h⟩⟩⟩⟩⟩,⟨⟨⟨⟨w,⟨b3,d2⟩⟩,⟨⟨F,I⟩,⟨b4,J⟩⟩⟩,⟨⟨a0,⟨N,W⟩⟩,⟨⟨c6,c5⟩,⟨d1,old62⟩⟩⟩⟩,⟨⟨⟨plusaug2,⟨plusaug24,plusaug26⟩⟩,⟨⟨plusaug29,plusaug30⟩,⟨plusaug33,plusaug58⟩⟩⟩,⟨⟨plusaug84,⟨pluscut6,pluscut7⟩⟩,⟨⟨plusde,plusintD2⟩,⟨plusone62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS160_3
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 29 (b 14 (b 7 (b 3 (b 1 (l (L z0 (a (g v7) v15))) (b 2 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11))))) (b 5 (b 4 (l (L z0 v3)) (l (L z0 (d v3 v6)))) (b 6 (l (L z0 (d z1 v6))) (l (L z0 v16))))) (b 10 (b 8 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (b 9 (l (L z0 (d (a v0 (m 2 v7)) v16))) (l (L z0 (a (m (-2) v4) v5))))) (b 12 (b 11 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7)))) (b 13 (l (L z0 v14)) (l (L z0 v9)))))) (b 21 (b 17 (b 15 (l (L z0 (d (a (g v1) (m 2 v2)) v5))) (b 16 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (L z0 (a (a z1 (m 4 v12)) v17))))) (b 19 (b 18 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16)))) (b 20 (l (A (L z0 (g v8)) (A (L z0 (g v16)) (L z0 (d (a (a (g z1) v0) (m 2 v7)) v16))))) (l (L z0 (d (a (d (a v0 v1) v5) (m 4 v11)) (m 2 v14))))))) (b 25 (b 23 (b 22 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18))))) (b 24 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20))))) (b 27 (b 26 (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v20))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21)))) (b 28 (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v21))) (l (A (L z0 (a (g v18) v19)) (L z0 v19)))))))) (b 43 (b 36 (b 32 (b 30 (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21)))) (b 31 (l (L z0 (d (a (a z1 v9) v13) v14))) (l (L z0 (a (d (a (a z1 v9) v13) v14) v21))))) (b 34 (b 33 (l (L z0 (a (d (a (d (a (a z1 v9) v13) v14) v18) v19) v21))) (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8))))) (b 35 (l (L z0 (a (a (d (a (d (a (a (d v0 (m 2 v2)) v3) (m 2 v4)) v6) (m 6 v7)) (m 2 v8)) (m 4 v9)) (m 2 v13)))) (l (L z0 (d z1 v22)))))) (b 39 (b 37 (l (L z0 (a (a (d (a v9 v13) v14) v21) v22))) (b 38 (l (A (L z0 (a (g v10) v12)) (L z0 (d (a (g (n 2)) v10) v12)))) (l (A (L z0 (d (g z1) v4)) (L z0 v4))))) (b 41 (b 40 (l (L z0 (a (a (d (g (n 4)) v0) (m 2 v6)) (m 2 v22)))) (l (A (L z0 (d (a (d (g (n 4)) v0) (m 2 v6)) (m 2 v22))) (L z0 (a (d v0 (m 2 v6)) (m 2 v22)))))) (b 42 (l (L z0 (a (d (a (d (a (a (d (d (m 2 v0) (m 2 v1)) v3) (m 2 v5)) (m 10 v7)) (m 3 v8)) (m 4 v9)) (m 2 v10)) (m 2 v13)))) (l (A (L z0 (g v15)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v14 z1))))))))) (b 50 (b 46 (b 44 (l (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d (d v5 (m 2 v4)) z1)))) (b 45 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8))))) (b 48 (b 47 (l (L z0 (d v7 z1))) (l (A (L z0 (a (a (g v17) (m 3 v7)) v3)) (A (L z0 (d (a (a (g v17) (m 4 v16)) (m 4 v7)) v15)) (L z0 (a (a (a (a (g v17) (m 2 v16)) v3) (m 2 v7)) v7)))))) (b 49 (l (A (L z0 (a (g v10) (g z1))) (L z0 (d v10 z0)))) (l (A (L z0 (a (g v2) z1)) (L z0 (d v2 (n 2)))))))) (b 54 (b 52 (b 51 (l (L z0 (a (g (d v10 v12)) (n 2)))) (l (A (L z0 (d (g (n 2)) (a (d v0 (m 1 v18)) v22))) (L z0 (d (a (d v0 (m 1 v18)) v22) z0))))) (b 53 (l (A (L z0 (d (g (n 2)) (d (d v0 (m 1 v18)) (m 1 v20)))) (L z0 (d (d (d v0 (m 1 v18)) (m 1 v20)) z0)))) (l (B (L z0 (a (d (g v1) v5) (m 2 v2))) (L z0 (d (a v1 v5) (m 2 v2))))))) (b 56 (b 55 (l (A (L z0 (g v3)) (L z0 (d v3 z1)))) (l (A (L z0 (g v4)) (L z0 (d v4 z1))))) (b 57 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (l (T (a (a (a (d (a (d (a (d (a (a (d (d (m 7 v0) (m 3 v1)) (m 5 v2)) (m 6 v4)) (m 3 v5)) (m 2 v6)) (m 34 v7)) (m 17 v8)) (m 15 v9)) (m 3 v10)) (m 10 v11)) (m 1 v12)) (m 7 v13)) z0))))))))
def c:=u 12 3 0xc00854c5c
def e:=u 18 17 0x1441e19121004a110691408111c85c4e22141340a190d8b4526815a24588d168a46b701ba8402
def f:=u 12 2 0x854856
def _p:IntSum67.Proof:=(s 37 (s 52 (s 38 (s 42 c (s 42 (u 14 5 0xc0681318543160c16) (u 17 12 0x2a2315021c8282c4e9026050a038202054322c0308888085416))) (s 54 (u 22 20 0x2b1100142c2110480104ab2d1180341aadf0204740e03d1084740c00d1c965c4e2ac130904280090c89941c28516002068bac1b226404) (s 40 (s 56 (u 12 2 0xc5a870) (s 56 (u 21 19 0x6107838888a8448040250810686b81003c0e07e210811c856098074282a0280430410e814144245421b19d073920e124402) (s 56 (u 17 12 0x620c1f138809864283c2825043c814845810380d08b08082416) (s 56 (u 12 2 0x86c870) (s 56 (u 14 4 0x31388509029070) (s 56 (u 15 6 0x6071428282081c06114404) (u 20 20 0x4c2c3f4480d4180941a3dc0806c42094720744e0f04c0fc2809432268502940a3f4362ac1c134588c45a09068480700a402))))))) (s 51 (u 15 7 0x50b06270850282050910334404) (s 43 (s 29 (u 19 18 0x66170ac2a0c094b9118820d1903a048e4070a010280e43c0886018159122d4445c540cc541a02a35b8402) (s 48 (s 55 (u 19 20 0xc85c151104e151644624834300e8123900c4e04864110f0621a38056308b441170e03015066040d1081b8b20b3a402) (s 19 (u 18 22 0x90b83c12030a8344629061441a100e80c42091c82432390f06410110d03c0a840996c5c0c1982068441b82422030596402) (s 19 (u 18 22 0xd0b8d412050a8844681061641a180e824722d0a0243208140e43c190d1c8268916b245c101982068151ae606e270894404) (u 17 22 0x385c141206150d118a830b41a181d051c8286408503a1e0d0d0281460268a2d3917040cc10681635a01b84844c402)))) (u 21 22 0x6685c2a4400c2160311192c83410c0e4801d0430300c8e43a04c092140190c80c0a0664343322d4b5171800c00606807a359041b0d88080b416))) (s 42 c (s 42 f (s 29 (u 19 19 0x690b85e153704a2e88c61069a01d20414068e4270a0aa1e344300c815701519a2d4f45c2e0cc1f1acba0b26402) (s 19 (u 18 20 0x90b8204a05119441a100e80c42091c9104c02140e43c1904044340b02a1026381502856571702422070594402) (s 19 (u 18 19 0x242e08128444651068403a091caa04c310a02050390f044347e09a60543c15a245ad9170546b2b089c404) (u 18 19 0x242e08128144651068403a091c9204c02140e43c110d0340a36098e0540c15a245a5d170546b130894402))))))))))) (s 29 (s 42 c (s 42 (u 18 19 0x5c2e030f86c40030a9a04a9d060141a460e81472650c0240a1d0d8b05445169a45c1e1a02c6b21058c402) (u 19 20 0x2185c551000a155004a0488c0d069b01d22414068e40513a6a180840a2a86de41519a2d4d45c2e0d01f1acca0b22402))) (s 42 c (s 42 (u 17 19 0x170b8187c6c4006152212ab8312c1a8c1d051c8f860ac3412052c15228b5a45c3c340b1ad082cc402) (u 17 19 0x170b8187c6c4006152212a5835183a5a0a051c8f860ac3412055615228b5a45c3c340b1ad082cc402))))) (s 54 (s 42 c (s 42 (u 21 18 0x6483c2804af022302906bda8102ac0e03a210ab030148e4f044e2aa140b5070468a4090548722c0cd16bbe0d8f0404) (u 15 12 0xa88d502060a2c4e2850704102a1c5890d8308a2020c16))) (s 38 (u 14 5 0x1c148130c5821b0c16) (s 43 (s 28 (s 48 (s 29 (u 17 17 0xbc1e2e17130a91094841a101d051c8e878243012050c15818b1145a5c300b1ad2071c402) (u 17 19 0x2b078b85c3c2a4c25310682810403a0a391d0f08868140a202b4516838b88860163585058e0718402)) (s 55 (s 47 (s 40 e (u 18 19 0x543e40128844609060441a111c81428101405420150d8bc526415a1c5a19170505e291acb86c681ba4402)) (s 47 (s 29 (s 19 (u 19 19 0x690783a170543e0e85448128b20d10408108e4390f02a1b50826258a4b41584a2e1446b0f0d8a81b8701c6c402) (s 19 (u 17 20 0x1a1f40128c830441a42041500088e434282a100d0da804ccc52b82b11163d8b4505e52359e1b2c0ddc402) (u 21 23 0x1350b8b887c2842a190250510683881022c002501d0391c80c8784a430116101710d91404c580567722d183170450bc2346b200361701b8a00712c402))) (u 20 22 0x2441e2c42e1043e284401442c2604a8841a1040802c000a40e8003a084723804c02c20484348845a98c5c0285e7a0601446b2c06c04416)) (s 29 (s 49 (s 19 (u 15 15 0xb07961f204a183450206392c361839c098629185698b8e1890365402) (s 19 (s 40 e (u 18 20 0x150f9004a211182418110684472050a0405015080543628098bc526415a1c5a19170505e291acb86c681ba4402)) (u 19 22 0xb2171c43e1685440128220d084082c0744903022391643015840710d938131a056888b46b170542f0a46b130d8701b8b01c54402))) (u 15 15 0x90b8a15203a48605040610385688b0217a031246bc0dc305901c4402)) (u 19 21 0x1642e1087c5110052162a04a88834210202a074003a088e47013092080bc204886911169fe2e0b85e4c0c0291ac543602416)))) (s 29 (u 18 17 0xcc2e5104ae41821069903a051c874281d0f1943009029145ad11717060691902c6bb81b92404) (u 18 20 0x1d078dc2e1d10074440f0b1a4121012814463d062541a880e834720313844286d0d2545a9d171c060031af806e)))) (s 47 (u 21 18 0xc385d6d04a3220d071020048840f4721ba141550f0be8400a4521382b375168be8b85f05e08e359301b08c808c3038) (s 47 (s 19 (u 23 19 0x3190782f2170d9c440da0941dd1188aa0d04f4080018841651c81de270bc43c2078210d40984f02b07f45c0ad8441b90585e01c37a402) (s 19 (u 18 19 0xac2e9c128841a09020a400051c874281d0f0a420ac098305645169245c281782c6b4c1b01422490115038) (u 17 20 0x1e172c12a088c841a3a040d00028e4844e3a1e0d0816814f026182b2516228b4305e163585088e070a402))) (u 14 13 0xc2e812b4463021c4e30a14103082c0a716085e9011038)))) (s 42 c (s 42 f (s 29 (s 47 (u 18 21 0x942e1d1003c2c10128141a640e81472781303c28650c07c200902874369c150b85645169d45c1e1782c6b490100c16) (s 47 (s 19 (u 17 18 0x1283c5c2e22232106960741472122748130e878b43032054409a40a860563a2e0d19058d6a402) (s 19 (u 18 23 0x942e1d1003c2c10128141a090207c00640e81472801303c28650c07c201d0d9e0269c150d05645169dc5c1e1782c6b141b12404) (u 21 21 0x4f42e4da23161068448009e03a05a3913713a2009812c2826a1e2790c044840b140a44013440150ce0acbb45a1102f085190378d624402))) (u 19 23 0x450b872200742c0a09475118520d3003a068e43b139c02600c280e878c10c0e2080e42046814390da302a13056668b411170702f07c6b))) (u 19 18 0x1120f1442e3e0948511a020d2803a068e44313a202603c282a878a10d13a051c054320accd1683e3590402))))))))
end _IS160_3
set_option maxHeartbeats 14000000 in
private theorem tree70qb_part2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ -(R-T)+(2))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rB))))))
  _IS160_3._t
  _IS160_3._p
  ⟨⟨⟨⟨⟨b1,⟨y,t⟩⟩,⟨⟨P,a8⟩,⟨e1,b8⟩⟩⟩,⟨⟨b2,⟨d6,Q⟩⟩,⟨⟨b9,u⟩,⟨a3,a5⟩⟩⟩⟩,⟨⟨⟨j,⟨A,d8⟩⟩,⟨⟨r,e5⟩,⟨n,c9⟩⟩⟩,⟨⟨⟨V,K⟩,⟨D,d5⟩⟩,⟨⟨d0,d9⟩,⟨h,w⟩⟩⟩⟩⟩,⟨⟨⟨⟨b3,⟨d2,F⟩⟩,⟨⟨I,b4⟩,⟨J,a0⟩⟩⟩,⟨⟨N,⟨W,c6⟩⟩,⟨⟨c5,d1⟩,⟨old62,plusaug2⟩⟩⟩⟩,⟨⟨⟨plusaug24,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug33⟩,⟨plusaug58,plusaug84⟩⟩⟩,⟨⟨⟨plusaug96,pluscut6⟩,⟨pluscut7,plusde⟩⟩,⟨⟨plusintA,plusintD2⟩,⟨plusone62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree70qb_part3 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ -(R-T)+(2))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 rcases c9 with c9|c9
 ·exact tree70qb_part1 b1 y t a8 e1 b8 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K G D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 pluscut6 pluscut7 plusde plusintD2 plusone62 bad62
 ·exact tree70qb_part2 b1 y t P a8 e1 b8 b2 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug96 pluscut6 pluscut7 plusde plusintA plusintD2 plusone62 bad62
namespace _IS160_4
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 22 (b 11 (b 5 (b 2 (b 1 (l (L z0 (a (g v7) v15))) (l (L z0 (d z1 v15)))) (b 3 (l (L z0 v11)) (b 4 (l (L z0 (d (d z1 v7) v11))) (l (L z0 (d v3 v6)))))) (b 8 (b 6 (l (L z0 (d z1 v6))) (b 7 (l (L z0 (d (a v0 (m 2 v7)) v16))) (l (L z0 (a (m (-2) v4) v5))))) (b 9 (l (L z0 (d (a z1 (m 2 v4)) v5))) (b 10 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v14)))))) (b 16 (b 13 (b 12 (l (L z0 v9)) (l (L z0 (d (a (g v1) (m 2 v2)) v5)))) (b 14 (l (L z0 (a (a v0 (m 3 v7)) v12))) (b 15 (l (L z0 (a (a z1 (m 4 v12)) v17))) (l (A (L z0 (g v8)) (A (L z0 (g v16)) (L z0 (d (a (a (g z1) v0) (m 2 v7)) v16)))))))) (b 19 (b 17 (l (A (L z0 (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11))) (L z0 (d (a (d (a v0 v1) v5) (m 4 v11)) (m 2 v14))))) (b 18 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))))) (b 20 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (b 21 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20)))))))) (b 33 (b 27 (b 24 (b 23 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21))) (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v21)))) (b 25 (l (A (L z0 (a (g v18) v19)) (L z0 v19))) (b 26 (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21)))) (l (L z0 (d (a (a z1 v9) v13) v14)))))) (b 30 (b 28 (l (L z0 (a (d (a (a z1 v9) v13) v14) v21))) (b 29 (l (L z0 (a (d (a (d (a (a z1 v9) v13) v14) v18) v19) v21))) (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8)))))) (b 31 (l (L z0 (a (a (d (a (d (a (a (d v0 (m 2 v2)) v3) (m 2 v4)) v6) (m 6 v7)) (m 2 v8)) (m 4 v9)) (m 2 v13)))) (b 32 (l (L z0 (d z1 v22))) (l (L z0 (a (a (d (g (n 4)) v0) (m 2 v6)) (m 2 v22)))))))) (b 39 (b 36 (b 34 (l (L z0 (a (d (a (d (a (a (d (d (m 2 v0) (m 2 v1)) v3) (m 2 v5)) (m 10 v7)) (m 3 v8)) (m 4 v9)) (m 2 v10)) (m 2 v13)))) (b 35 (l (A (L z0 (d (d (a v3 v15) v7) v16)) (A (L z0 (g v16)) (A (L z0 (d (d (a (a (d (a v0 (m 2 v7)) v16) v6) v15) v7) (n 2))) (L z0 (d z0 (d (a (a (d (a v0 (m 2 v7)) v16) v6) v15) v7))))))) (l (L z0 (d z1 v7))))) (b 37 (l (L z0 (d z1 v8))) (b 38 (l (L z0 (d v7 z1))) (l (A (L z0 (a (a (g v17) (m 3 v7)) v3)) (A (L z0 (d (a (a (g v17) (m 4 v16)) (m 4 v7)) v15)) (L z0 (a (a (a (a (g v17) (m 2 v16)) v3) (m 2 v7)) v7)))))))) (b 42 (b 40 (l (A (L z0 (a (g v2) z1)) (L z0 (d v2 (n 2))))) (b 41 (l (L z0 (d (d v10 v12) (n 4)))) (l (B (L z0 (a (d (g v1) v5) (m 2 v2))) (L z0 (d (a v1 v5) (m 2 v2))))))) (b 43 (l (A (L z0 (g v3)) (L z0 (d v3 z1)))) (b 44 (l (A (L z0 (g v4)) (L z0 (d v4 z1)))) (l (T (a (a (a (d (a (d (a (d (a (a (d (d (m 7 v0) (m 3 v1)) (m 5 v2)) (m 6 v4)) (m 3 v5)) (m 2 v6)) (m 34 v7)) (m 17 v8)) (m 15 v9)) (m 3 v10)) (m 10 v11)) (m 1 v12)) (m 7 v13)) z0))))))))
def c:=u 15 9 0x241aa87c50216200820881511192282406
def _p:IntSum67.Proof:=(s 42 (u 21 20 0x3ea0d0ab098aa8702ac24d9a1f1550503282ddc40804a1d0c1040328b0d9c402aa1706f0605a885a944688224191142ea0a850404) (s 39 (u 15 15 0xb06961b0c162810704062c2c2e1830310ba244c4a709c914102a5404) (s 25 (s 24 (s 43 (s 38 (u 16 18 0x4c2894141416903284101458942a3c1c240a3c42bc466c48384cc04e44508c53a056a404) (s 38 (s 34 (u 19 23 0x8106922140e4362484409059201926410048b02b009221503c1c08814390b870221c446448900e1319027084503c8a70015920185c404) (s 34 (u 14 11 0x14289050c0080ca42a3072044711884c8139453) (s 16 c (s 34 (u 15 18 0x12141422487c80c92081440380490a860e440a40891118426404e48a701590184404) (u 20 19 0xf41a9643e0f4140341698c0003c3a10410034584b4400782098c0c0ac4298844df4460cc484004e0c45004c5323056))))) (u 19 22 0xe214054361c84409058e01927410048b0710a89a0609c1c08814150b826212bc462989026131a027084503e8a708158e0184c404))) (s 15 (u 22 20 0x18d0681d42810d0d86bc3c03b088394160740c80643a0e51601d42a0030284342e0650623681e0eb1086f44a0351405b0560740c274404) (s 16 c (s 38 (u 21 21 0x5942815a1c0570901281d3341407a0b3740c81e8b0158206ea151290703c8142b42e0fa21289120940985e04e1e22815314cd80ac16406) (s 38 (s 15 (u 20 23 0x56428154380ac242740eeb414034160640834400c1032034580a820c142a3441c1542ed001e334483404c7604e0c45042c530f0546005636406) (u 18 24 0x2d0a0c436090e01424a90f9a41409058e408230018032091615440610a88c1c81028e42e880799c4689120884c211405453301590404)) (s 15 (u 21 22 0xb28502b4380ae1202503a668280f4166e81903d1602b040dd42a2520e0790285685c9401e0fa21289120940985e04e1e22815314cd80ac16406) (u 18 23 0xb428310d8243805090843e690502416170218032091604440610a88c1c1b028e42e4407a244823128884c211405453301590404))))))) (u 19 18 0x1e20d11c28a087ca105916040143a1d820151614220234346d814fb11a9a2437450058a60b049181832404)) (u 14 12 0x5068c2890f941640c944050b240ad11904e5140c53))))
end _IS160_4
set_option maxHeartbeats 14000000 in
private theorem tree70qb_part4 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (c5:0≤ -4-k+2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ (R-T)-(4))
 (plusde:0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rB))))))
  _IS160_4._t
  _IS160_4._p
  ⟨⟨⟨⟨⟨b1,d4⟩,⟨y,⟨t,a8⟩⟩⟩,⟨⟨e1,⟨d6,Q⟩⟩,⟨b9,⟨u,a3⟩⟩⟩⟩,⟨⟨⟨a5,j⟩,⟨A,⟨d8,n⟩⟩⟩,⟨⟨c9,⟨V,K⟩⟩,⟨G,⟨D,d5⟩⟩⟩⟩⟩,⟨⟨⟨⟨d9,h⟩,⟨w,⟨b3,d2⟩⟩⟩,⟨⟨F,⟨I,b4⟩⟩,⟨J,⟨a0,c5⟩⟩⟩⟩,⟨⟨⟨old62,⟨plusadv12,plusaug26⟩⟩,⟨plusaug29,⟨plusaug30,plusaug33⟩⟩⟩,⟨⟨plusaug84,⟨plusaug96,plusde⟩⟩,⟨plusintA,⟨plusintD2,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree70qb_part5 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 rcases plusaug96 with plusaug96|plusaug96
 ·exact tree70qb_part3 b1 y t P a8 e1 b8 b2 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K G D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug96 pluscut6 pluscut7 plusde plusintA plusintD2 plusone62 bad62
 ·exact tree70qb_part4 b1 d4 y t a8 e1 d6 Q b9 u a3 a5 j A d8 n c9 V K G D d5 d9 h w b3 d2 F I b4 J a0 c5 old62 plusadv12 plusaug26 plusaug29 plusaug30 plusaug33 plusaug84 plusaug96 plusde plusintA plusintD2 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70qb_part6 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 rcases plusde with plusde|plusde
 ·exact tree70qb_part0 b1 t P a8 b8 b2 d6 Q b9 u a5 j A e5 c9 K G h I a0 c6 c5 plusaug2 plusaug26 plusaug29 plusaug30 plusaug58 plusde bad62
 ·exact tree70qb_part5 b1 d4 y t P a8 e1 b8 b2 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K G D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusadv12 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug96 pluscut6 pluscut7 plusde plusintA plusintD2 plusone62 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70qb_part7 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug96:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·rcases c6 with c6|c6
  ·linarith only[A,J,a0,a5,a8,b4,b8,b9,bad62,c5,c6,d6,old62,plusaug30,u,y]
  ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
   ·linarith only[A,G,I,J,K,a0,a3,a5,b1,b4,bad62,c5,c6,e1,h,j,old62,plusaug2,plusaug30,u,y]
   ·linarith only[A,G,I,J,K,a0,a3,a5,b4,bad62,c5,d6,e1,h,j,old62,plusaug2,plusaug30,r,u,y]
   ·linarith only[A,G,I,J,K,a0,a5,b4,bad62,c5,c6,d2,e1,h,j,old62,plusaug2,plusaug30,u,y]
 ·exact tree70qb_part6 b1 d4 y t P a8 e1 b8 b2 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K G D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusadv12 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug96 pluscut6 pluscut7 plusde plusintA plusintD2 plusone62 bad62
namespace _IS160_5
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 29 (b 14 (b 7 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v15))) (l (L z0 (d z1 v15))))) (b 5 (b 4 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11)))) (b 6 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 10 (b 8 (l (L z0 v6)) (b 9 (l (L z0 (d z1 v6))) (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))))) (b 12 (b 11 (l (L z0 (d (a v0 (m 2 v7)) v16))) (l (L z0 (d (a z1 (m 2 v4)) v5)))) (b 13 (l (L z0 (a (a (d (g v3) (m 2 v4)) (m 3 v5)) v7))) (l (L z0 v14)))))) (b 21 (b 17 (b 15 (l (L z0 v9)) (b 16 (l (L z0 (d (a (g v1) (m 2 v2)) v5))) (l (L z0 (a (a v0 (m 3 v7)) v12))))) (b 19 (b 18 (l (L z0 (a (a z1 (m 4 v12)) v17))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16))))) (b 20 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))) (l (A (L z0 (g v8)) (A (L z0 (g v16)) (L z0 (d (a (a (g z1) v0) (m 2 v7)) v16)))))))) (b 25 (b 23 (b 22 (l (L z0 (a (d (a (a (g v0) (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18))))) (b 24 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20))))) (b 27 (b 26 (l (L z0 (d (a (a (d (a (g v3) v5) (m 2 v10)) v12) (m 2 v14)) v20))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21)))) (b 28 (l (L z0 (d (a (d (a (a (g v3) v5) v9) v10) v14) v21))) (l (A (L z0 (a (g v18) v19)) (L z0 v19)))))))) (b 43 (b 36 (b 32 (b 30 (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21)))) (b 31 (l (L z0 (d (a (a z1 v9) v13) v14))) (l (L z0 (a (d (a (a z1 v9) v13) v14) v21))))) (b 34 (b 33 (l (L z0 (a (d (a (d (a (a z1 v9) v13) v14) v18) v19) v21))) (l (L z0 (d (a (d (a (a (a (d (m 15 v0) (m 20 v2)) (m 3 v3)) (m 6 v4)) (m 2 v5)) v6) (m 50 v7)) (m 2 v8))))) (b 35 (l (L z0 (a (a (d (a (d (a (a (d v0 (m 2 v2)) v3) (m 2 v4)) v6) (m 6 v7)) (m 2 v8)) (m 4 v9)) (m 2 v13)))) (l (L z0 v22))))) (b 39 (b 37 (l (L z0 (d z1 v22))) (b 38 (l (L z0 (a (a (d (a v9 v13) v14) v21) v22))) (l (A (L z0 (d (g z1) v4)) (L z0 v4))))) (b 41 (b 40 (l (L z0 (d (d v0 (m 2 v6)) (m 2 v22)))) (l (L z0 (a (d (a (d (a (a (d (d (m 2 v0) (m 2 v1)) v3) (m 2 v5)) (m 10 v7)) (m 3 v8)) (m 4 v9)) (m 2 v10)) (m 2 v13))))) (b 42 (l (A (L z0 (d (d (a v3 v15) v7) v16)) (A (L z0 (g v16)) (A (L z0 (d (d (a (a (d (a v0 (m 2 v7)) v16) v6) v15) v7) (n 2))) (L z0 (d z0 (d (a (a (d (a v0 (m 2 v7)) v16) v6) v15) v7))))))) (l (L z0 (a z1 v5))))))) (b 50 (b 46 (b 44 (l (A (L z0 (g v15)) (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d v14 z1))))) (b 45 (l (A (L z0 (a (g v5) (m 2 v4))) (L z0 (d (d v5 (m 2 v4)) z1)))) (l (L z0 (d z1 v7))))) (b 48 (b 47 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))) (b 49 (l (A (L z0 (a (a (g v17) (m 3 v7)) v3)) (A (L z0 (d (a (a (g v17) (m 4 v16)) (m 4 v7)) v15)) (L z0 (a (a (a (a (g v17) (m 2 v16)) v3) (m 2 v7)) v7))))) (l (A (L z0 (a (g v10) (g z1))) (L z0 (d v10 z0))))))) (b 54 (b 52 (b 51 (l (A (L z0 (a (g v2) z1)) (L z0 (d v2 (n 2))))) (l (A (L z0 (a (g (d v3 v6)) (n 2))) (L z0 (d (d v3 v6) (n 4)))))) (b 53 (l (A (L z0 (a (g (d v10 v12)) (n 2))) (L z0 (d (d v10 v12) (n 4))))) (l (A (L z0 (d (g (n 2)) (a (d v0 (m 1 v18)) v22))) (L z0 (d (a (d v0 (m 1 v18)) v22) z0)))))) (b 56 (b 55 (l (A (L z0 (d (g (n 2)) (d (d v0 (m 1 v18)) (m 1 v20)))) (L z0 (d (d (d v0 (m 1 v18)) (m 1 v20)) z0)))) (l (A (L z0 (g v2)) (B (L z0 (a (d (g v1) v5) (m 2 v2))) (L z0 (d (a v1 v5) (m 2 v2))))))) (b 57 (l (A (L z0 (g v4)) (L z0 (d v4 z1)))) (l (T (a (a (a (d (a (d (a (d (a (a (d (d (m 7 v0) (m 3 v1)) (m 5 v2)) (m 6 v4)) (m 3 v5)) (m 2 v6)) (m 34 v7)) (m 17 v8)) (m 15 v9)) (m 3 v10)) (m 10 v11)) (m 1 v12)) (m 7 v13)) z0))))))))
def c:=u 18 21 0x2420290b8940e190f8244a170a9c41c07049403a2505824721b138643c310d2245ce4178b06a141bc0c240d062a406
def e:=u 19 19 0x2d0b83a0708c2a208381d058123905c4e1c878190c0202b2245c860bc201a058350606c0a0de05060b01c36406
def f:=u 18 18 0x170b8340e130a8d44821070b03a0d05814720b138743c090c1145c881783068481a8906c0a1bdc406
def h:=u 18 18 0x170b8340e130a824482107014720b138743c090c0305645172205e0c1a0706a081b0286f2c0e1c406
def i:=u 18 17 0x5c2e550384c2a21070203a0d05814722f138743c090c1744645172205e0c1a0286f240e1c406
def _p:IntSum67.Proof:=(s 47 (s 38 (u 19 15 0x290802e0714444118142907006212e416148e40b1396826054461e8a1501787a0c64406) (s 49 (s 44 (u 19 18 0x3a100cc44028940d068520e09400018841d1c806270343c03828050d852280a0587e0bc030901a0c46406) (s 50 (u 18 17 0x3420250386c4421128341c750000c420d1c8444e50130843625078905894178106228191e406) (s 55 (u 12 2 0x86486e) (s 28 (u 22 20 0x850804b42e04d0380bc440e91284b42a2dd070b340003f108294160851c81d44e2590f03a436061079fb05e0a4188780642580e276406) (s 54 (u 18 19 0x6444070b0941c0f0003c160d1c8204c0d0c8643c370501c2607142285e04190306c081bc4424070618406) (s 56 (s 51 (s 29 (u 20 18 0x25c2016c2e34c440f41c174001683a014420f4724804c16c3016c1e250589405e050641786609c181683896406) (u 20 18 0xf42015c2e33c440244a3a41c2b03a02c420a4160f4720144e0e04c2943417c1e9305e1f0641a0661f41896406)) (u 24 22 0xec4200dd42e34040e00c44a05e42a17441c040c12a6841603047200644e14443c0bc43000c43633005e3940660bc06c07806fd24070015c243464181ba038358406)) (u 18 17 0x44200d0b8844411069041c510000c12111c8c43c41053405e081bcc070170902418180e28406))))))) (u 21 17 0x1b420016070190f85f8880744a0da0e0bd00004884114160da3900f1382a0980d436146283ba1781a0c50e406))) (s 55 (u 16 18 0xc20440e3c4a2c0a0c1c1c160c722c4e0c141c460c263c361c1e14548c5cd85e586e5406) (s 43 (u 12 3 0xc0285685e) (s 20 (s 53 (u 19 18 0x4210104440585811128420e0a416108e43b0500a2302c260886d280a052280506a080de11090120c46406) (s 29 (s 52 (s 28 i (s 54 f (s 43 h e))) (s 28 (u 23 21 0x1544201e085c355038386220e644a0e88141e10a820a0e0f003a00188414505820a3907344e1e08603990d9b78141ea05e0460d00b41bc7801c46a406) (u 17 17 0x4420061719110883844161a39050f06829b02822280c17820d0186f0a12050602071e406))) c)) (s 53 (s 20 (u 14 9 0x140e30b0c4e9118c2620a105e41aa408) (u 14 6 0x30b1446309882841aa408)) (s 29 (s 52 (s 28 i (s 54 f (s 43 h e))) (s 50 (u 20 19 0x184201840e2444a2440a0c41c01c1212416064721244e0643c244361141e0e4546645c8205e400641206800c243c406) (s 48 (u 19 21 0x2ec2e2a81c7912aea0d0541cba07405108620b054721e89d750c0ee111e436058a12f170342f1d860880c8501a12437b2406) (s 48 (s 20 (u 14 11 0x142e9068c0280ea430308a0287168860819106f) (s 28 (u 21 24 0x29a171210384c8884e44a142050a50a8048341641c0ee011500e83882c1647213a271510c03b8444e4363b0144a9171870bc1d860060340441bca407180406) (s 41 (u 17 19 0xb0b908380c121a0b051c8e8783404121109040e05050528a2e2c17840c07068143787090a070a406) (s 41 (u 21 22 0x4685c4644011a16271028b48382140c26e0101d1084e82c144722321e1370888c86c1441e9ec29519170af0bc4d8609103400b091180703c406) (s 41 (s 38 (s 54 (u 19 23 0x430b8da241841c36818840ea5a0b03472b0098550f0960206430058442d098a8293345c360bc0a18008341b06a360d81e1bcb20c1e406) (u 18 22 0x430b8742a61071440c1104b64160d1cbc04c550f09c04390c04c223814b345cdc1784860041a0e06c1e1bcf418840e3a406)) (s 54 (u 18 21 0x842e0d1104c2a51120a41c07009003a091c80c4e18130843c110c01c22180a1c45c861781860541a8c06c081be6406) (u 20 22 0x3042e124441342a3c41c0240c0dc02074120c4722404c3043c264300dc22044102f028a845ca585e0d860040682606c0c06f60038c4406))) (u 12 4 0xc0ec02828852)))))) (s 28 (u 20 23 0x3842e3240e0a4444044a18c0a1142a2c41a0c41c4e03a1a4160c4722044e4e4303b4141dc2240436b845c8d85e1d8601c0681406f22038bc406) (u 19 19 0x1f0b866221941c0c81803108820b0a4721e878510505211014101e8a18d170a02f0a0603c0d01e1bc781c64406)))))) c))))))
end _IS160_5
set_option maxHeartbeats 14000000 in
private theorem tree70qb_part8 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB:ℤ}
 (b0:0≤ i)
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (E:0≤ z)
 (e1:0≤ 1-z)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (e3:0≤ rB)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ k-2*z-2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug93:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusaug96:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintD2:0≤ -d∨0≤ d-1)
 (bad62:7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rB))))))
  _IS160_5._t
  _IS160_5._p
  ⟨⟨⟨⟨⟨b0,⟨b1,d4⟩⟩,⟨⟨y,t⟩,⟨P,a8⟩⟩⟩,⟨⟨E,⟨e1,b2⟩⟩,⟨⟨d6,b9⟩,⟨u,a3⟩⟩⟩⟩,⟨⟨⟨a5,⟨j,A⟩⟩,⟨⟨d8,r⟩,⟨e5,n⟩⟩⟩,⟨⟨⟨V,K⟩,⟨D,d5⟩⟩,⟨⟨d0,d9⟩,⟨h,w⟩⟩⟩⟩⟩,⟨⟨⟨⟨b3,⟨d2,F⟩⟩,⟨⟨I,b4⟩,⟨J,e3⟩⟩⟩,⟨⟨a0,⟨N,c6⟩⟩,⟨⟨c5,old62⟩,⟨plusadv12,plusaug14⟩⟩⟩⟩,⟨⟨⟨plusaug2,⟨plusaug24,plusaug26⟩⟩,⟨⟨plusaug29,plusaug30⟩,⟨plusaug33,plusaug58⟩⟩⟩,⟨⟨⟨plusaug84,plusaug93⟩,⟨plusaug96,pluscut6⟩⟩,⟨⟨pluscut7,plusde⟩,⟨plusintD2,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 140000000 in
private theorem tree70qb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0≤ i)
 (b1:0≤ -i+e)
 (d4:0≤ 1-e)
 (y:0≤ H)
 (t:0≤ 1-i-H)
 (P:0≤ a)
 (a8:0≤ a-z)
 (E:0≤ z)
 (e1:0≤ 1-z)
 (b8:0≤ m)
 (b2:0≤ 2*o+4*g-m)
 (d6:0≤ k+2*i-m)
 (Q:0≤ -2*d+o)
 (b9:0≤ 1+2*d-o)
 (u:0≤ -a-2*d+3*o+i)
 (a3:0≤ g)
 (a5:0≤ yy)
 (j:0≤ -l+2*s-o)
 (A:0≤ k+3*i+T)
 (d8:0≤ 1+4*T+π₀)
 (r:0≤ -2*l+4*i+3*m)
 (e5:0≤ 2*a+2*i+4*R+m)
 (n:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c9:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (V:0≤ -k+2*a+4*R-4*H+2*xr)
 (K:0≤ k-2*a-4*R+4*H-2*xr)
 (G:0≤ l+2*a-o+4*R-2*g+2*yr)
 (D:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (d5:0≤ a-o+2*R-T-2*g+uu)
 (d0:0≤ -a+o-2*R+T+2*g-uu)
 (d9:0≤ a-o-yy+R-g+zz)
 (h:0≤ -a+o+yy-R+g-zz)
 (w:0≤ -xr+yr∨0≤ yr)
 (b3:0≤ yr-uu∨0≤ yr-zz)
 (d2:0≤ 1+yy+v-g)
 (F:0≤ 1+yy+v-g+zz)
 (I:0≤ 1+yy+v-g+xr-yr+zz)
 (b4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (J:0≤ k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (e3:0≤ rB)
 (a0:0≤ 1-rB)
 (N:0≤ yy+v-g+zz+rB)
 (W:0≤ -R+T∨0≤ -2+R-T)
 (c6:0≤ -1-d∨0≤ d)
 (c5:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (d1:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (old62:0≤ 2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug58:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug84:0≤ -(s)+(1)∨0≤ (s)-(2))
 (plusaug93:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusaug96:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (pluscut6:0≤ (-2)-(k-1*xr+rB)∨0≤ (k-1*xr+rB)-(0))
 (pluscut7:0≤ (-2)-(k-1*xr-1*uu)∨0≤ (k-1*xr-1*uu)-(0))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintA:0≤ -a∨0≤ a-1)
 (plusintD2:0≤ -d∨0≤ d-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R):
 0≤7*k-3*l-5*s+6*d+3*o-2*z+34*i-17*b+15*yy-3*R+10*H+1*T+7*v:=by
 by_contra! bad62
 rcases c5 with c5|c5
 ·exact tree70qb_part7 b1 d4 y t P a8 e1 b8 b2 d6 Q b9 u a3 a5 j A d8 r e5 n c9 V K G D d5 d0 d9 h w b3 d2 F I b4 J a0 N W c6 c5 d1 old62 plusadv12 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug96 pluscut6 pluscut7 plusde plusintA plusintD2 plusone62 bad62
 ·exact tree70qb_part8 b0 b1 d4 y t P a8 E e1 b2 d6 b9 u a3 a5 j A d8 r e5 n V K D d5 d0 d9 h w b3 d2 F I b4 J e3 a0 N c6 c5 old62 plusadv12 plusaug14 plusaug2 plusaug24 plusaug26 plusaug29 plusaug30 plusaug33 plusaug58 plusaug84 plusaug93 plusaug96 pluscut6 pluscut7 plusde plusintD2 bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r70qb (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qb k l s a d o i b yy P R H T v):
 0≤7*k-3*l-5*s+6*d+3*o-2*(a%2)+34*i-17*b+15*yy-3*R+10*H+1*T+7*v:=by
 have old62:=row_d r pr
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
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine tree70qb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - ;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r32 r30 r18 na nb;omega
 ·clear * - r47;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r40;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionQb70
