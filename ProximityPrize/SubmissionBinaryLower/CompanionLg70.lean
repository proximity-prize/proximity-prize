import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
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
  (.branch 19 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))) (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.var 14))))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5))))) (.branch 12 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17))))))) (.branch 16 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 14)))))) (.branch 18 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))))))) (.branch 28 (.branch 23 (.branch 21 (.branch 20 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6))) (.mulL 2 (.var 22)))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 6))) (.mulL 2 (.var 22)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 2 (.var 22)))) (.le (.num 0) (.add (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 2 (.var 22)))))))) (.branch 25 (.branch 24 (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 18)) (.var 22)) (.var 19)))) (.leaf (.le (.num 0) (.add (.var 13) (.num 1))))) (.branch 26 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.var 0) (.var 1)) (.mulL 5 (.var 7))) (.var 9)) (.var 13)))) (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))))))) (.branch 33 (.branch 30 (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.num 1))) (.le (.num 0) (.sub (.var 4) (.num 2)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.num 2))) (.le (.num 0) (.sub (.var 0) (.num 4))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 10))) (.le (.num 0) (.sub (.var 10) (.neg (.num 1)))))) (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.var 18) (.var 22)))) (.le (.num 0) (.sub (.sub (.var 18) (.var 22)) (.num 4)))))))) (.branch 35 (.branch 34 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.sub (.var 14) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.sub (.var 7) (.num 1)))))) (.branch 36 (.leaf (.le (.num 0) (.var 8))) (.branch 37 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10))))))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 3 (.var 0)) (.mulL 4 (.var 1))) (.mulL 2 (.var 2))) (.mulL 6 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 9 (.var 6))) (.mulL 15 (.var 7))) (.mulL 3 (.var 9))) (.mulL 2 (.var 11))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 16 (.sum 15 13 0x1c0e38259018e001c0a28947031a0b2c143864c0806182404) (.step 16 (.step 28 (.step 26 (.sum 15 13 0x4c1238043128e0634163810707920a18346070c080a181404) (.step 22 (.step 33 (.sum 18 18 0x15091240e15088f412140b20406050987c0a15128a40c310202c1e3d050a038281082446290b9e404) (.step 26 (.sum 12 2 0x834842) (.sum 18 14 0x5104b5c0603098a44a0b030f416550202c1e510514432600d01446280814404))) (.sum 17 13 0x34289209060b048944c0c620b19020983c8414301c3008088604404))) (.sum 15 14 0xe074c12c80c7000e05144a3818d05960a1c326070c0806182404)) (.step 22 (.sum 17 17 0x6418121215038484424103209080b2080c2c0a122511030482c5414301003070885cc404) (.step 36 (.step 34 (.step 21 (.sum 15 14 0x1a0c342868207049a030c4a3054d058e0424149088c080a181404) (.step 27 (.sum 16 17 0x1424240e142224103412182c2406a400144a282a2416141a341410364020242e6404) (.step 27 (.sum 17 19 0x290608848c40e22113104820596406ce00070088894502a0e0d1102188281836102440081085d8404) (.sum 17 18 0x4848640e12111904850585406b200091289054140c120d11020c8282036082420080885cc404)))) (.sum 16 17 0x64182424640e242284286412202c8406244aa4085414a044084860200c1c442ec404)) (.step 31 (.sum 16 17 0x2c246c0e2c2254287c12b4060c262c4a2c0c541664087c14503e14462849542ef404) (.step 34 (.step 21 (.sum 15 14 0x1a0c342868207049a030c4a3054d058e0424149088c080a181404) (.step 27 (.sum 16 17 0x1424240e142224103412182c2406a400144a282a2416141a341410364020242e6404) (.step 27 (.step 28 (.step 32 (.step 33 (.step 30 (.sum 18 19 0x2c24030382c22310407c12030982c4a0a0a8b40c450582c1e1f051b0382c0f28044051188849150b8f404) (.step 29 (.sum 21 22 0x2884814422142140f10496780d12c00046010030982889408c1a1520a0220d8f60744883c3d01f2001080288c3d048110100250705085c78404) (.sum 16 18 0x2c24bc0e2c2254287c12b40654000c262c4a2c0cb4087c145038503a14462849542ef404))) (.sum 15 18 0x120c0c243844d0a0e090c4a2818d058e041c14c0708101821484420928080a177404)) (.sum 17 17 0x6418121219038c825240666000300848940c1a320a020d9807c4040102420080885c4404)) (.sum 16 18 0x64182424640e24226412e406cc000c02244a202a0c1a64140836403820488020442ec404)) (.sum 15 18 0xa12240e28449041a09082c880d9000a25182a48189058a0d3414206d00812176404)))) (.sum 16 18 0x84182c247c0e2c2294287c12202ccc062c4aa4086c14303ed044184880200c1c542ef404)))))))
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
