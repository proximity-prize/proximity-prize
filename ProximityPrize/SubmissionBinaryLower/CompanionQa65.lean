import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

set_option linter.all false

section UnitCompanionTilt65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree65tilt {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (f:0≤ i-b)
 (p:0≤ H)
 (M:0≤ a)
 (q:0≤ a-z)
 (a1:0≤ 1-z)
 (f8:0≤ m)
 (c4:0≤ k+2*i-m)
 (a6:0≤ 1+2*d-o)
 (B:0≤ -a-2*d+3*o+i)
 (b0:0≤ g)
 (L:0≤ yy)
 (h:0≤ -l+2*s-o)
 (y:0≤ k+3*i+T)
 (I:0≤ -2*l+4*i+3*m)
 (d0:0≤ 2*a+2*i+4*R+m)
 (a9:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (r:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (n:0≤ -k+2*a+4*R-4*H+2*xr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ 2+2*w)
 (u:0≤ 2+2*w-xr+yr)
 (d9:0≤ -1-w∨0≤ w)
 (old62:0≤ 2*k-2*l+a-z+10*i-b+2*w)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug86:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusaug95:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusde:0≤ -s∨0≤ -l-o+2*s∧0≤ l+o-2*s)
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusparK:0≤ -k-2∨0≤ k):
 0≤2*k-2*l+1*a-1*z+10*i-2*b+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf w) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 row68_69 (.branch 2 row68_7 row68_8)) (.branch 5 (.branch 4 row68_4 row68_5) (.branch 6 row68_17 row68_10))) (.branch 11 (.branch 9 (.branch 8 row68_3 row68_33) (.branch 10 row68_26 row68_0)) (.branch 13 (.branch 12 row68_35 row68_1) (.branch 14 row68_15 row68_19)))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 row68_47 row68_95) (.branch 18 row68_29 row68_23)) (.branch 21 (.branch 20 row68_453 row68_533) (.branch 22 row68_626 row68_651))) (.branch 27 (.branch 25 (.branch 24 row68_12 row68_16) (.branch 26 row68_78 row68_252)) (.branch 29 (.branch 28 row68_588 row68_567) (.branch 30 row68_107 (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.mulL 2 (.var 1))) (.mulL 1 (.var 3))) (.mulL 1 (.var 6))) (.mulL 10 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 13))) (.num 0))))))))
  (.step 15 (.sum 12 3 0x81ec3cc2c) (.step 25 (.sum 14 12 0x3040c043098c0e90f140cb00140a5059c2c80c8c06) (.step 16 (.sum 12 2 0x832820) (.step 27 (.sum 12 2 0x832836) (.step 29 (.step 26 (.step 21 (.step 28 (.sum 15 9 0xc3c205450b2a172032106840dc81c103a) (.step 16 (.sum 14 13 0x2414309940870f140c3072400302941650b083440e2020) (.sum 14 11 0xc269048c3c505942e50c103840e8c068082418))) (.sum 13 7 0x3069879c0c81550c1074c06)) (.sum 13 7 0x306984cc3ce0650c106883a)) (.step 15 (.sum 14 8 0x3068c26607ac3cd00242c40e8c06) (.step 16 (.sum 14 13 0xc109050c263020c0e207a43c3072c005059c2c20ea020) (.sum 14 12 0x306981e50f24003058c24308a402501902050a1418))))))))
  ⟨⟨⟨⟨f,⟨p,M⟩⟩,⟨⟨q,a1⟩,⟨f8,c4⟩⟩⟩,⟨⟨⟨a6,B⟩,⟨b0,L⟩⟩,⟨⟨h,y⟩,⟨I,d0⟩⟩⟩⟩,⟨⟨⟨⟨a9,r⟩,⟨n,j⟩⟩,⟨⟨Q,u⟩,⟨d9,old62⟩⟩⟩,⟨⟨⟨plusaug26,plusaug29⟩,⟨plusaug86,plusaug95⟩⟩,⟨⟨plusde,plusintO2⟩,⟨plusparK,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r65tilt (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .tilt k l s a d o i b yy P R H T v):
 0≤2*k-2*l+1*a-1*(a%2)+10*i-2*b+2*w:=by
 have old62:=row_h r pr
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine tree65tilt (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - na nb nc nd ne nf nj;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng nh;omega
 ·clear * - ;omega
 ·clear * - r47;omega
 ·clear * - ;omega
 ·clear * - r32;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end UnitCompanionTilt65

section UnitCompanionQa65
open ProximityPrize.SubmissionBinaryLower.IntSum67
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
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 20 (.branch 16 (.branch 14 (.leaf v) (.branch 15 (.leaf w) (.leaf g))) (.branch 18 (.branch 17 (.leaf e) (.leaf m)) (.branch 19 (.leaf π₀) (.leaf xr)))) (.branch 23 (.branch 21 (.leaf yr) (.branch 22 (.leaf uu) (.leaf zz))) (.branch 25 (.branch 24 (.leaf rA) (.leaf rB)) (.branch 26 (.leaf rC) (.leaf rD))))))
  (.branch 25 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_104 row68_7)) (.branch 4 row68_9 (.branch 5 row68_8 row68_4))) (.branch 9 (.branch 7 row68_18 (.branch 8 row68_109 row68_105)) (.branch 10 row68_2 (.branch 11 row68_3 row68_33)))) (.branch 18 (.branch 15 (.branch 13 row68_65 (.branch 14 row68_0 row68_35)) (.branch 16 row68_1 (.branch 17 row68_116 row68_709))) (.branch 21 (.branch 19 row68_190 (.branch 20 row68_129 row68_130)) (.branch 23 (.branch 22 row68_135 row68_237) (.branch 24 row68_446 row68_523))))) (.branch 38 (.branch 31 (.branch 28 (.branch 26 row68_60 (.branch 27 row68_223 row68_119)) (.branch 29 row68_73 (.branch 30 row68_496 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 19)) (.var 25))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 19)) (.var 25)))))))) (.branch 34 (.branch 32 row68_55 (.branch 33 row68_576 row68_497)) (.branch 36 (.branch 35 row68_267 row68_12) (.branch 37 row68_16 row68_31)))) (.branch 44 (.branch 41 (.branch 39 row68_716 (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 25))) (.le (.num 0) (.sub (.var 25) (.num 1))))) row68_112)) (.branch 42 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 1))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 3))))) (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.var 0) (.mulL 4 (.var 15))))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 4 (.var 15))) (.num 4)))))))) (.branch 47 (.branch 45 row68_293 (.branch 46 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.sub (.var 10) (.var 12)) (.mulL 3 (.sub (.sub (.var 15) (.var 9)) (.var 23)))))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 12)) (.mulL 3 (.sub (.sub (.var 15) (.var 9)) (.var 23)))) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.sub (.sub (.var 10) (.var 12)) (.mulL 3 (.sub (.sub (.var 15) (.var 9)) (.var 23)))))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 12)) (.mulL 3 (.sub (.sub (.var 15) (.var 9)) (.var 23)))) (.num 6))))))) (.branch 49 (.branch 48 row68_575 row68_134) (.branch 50 row68_332 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 9 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 9))) (.mulL 1 (.var 12))) (.mulL 2 (.var 13))) (.num 0)))))))))
  (.step 41 (.sum 12 2 0xc48852) (.step 37 (.step 44 (.sum 16 14 0x6c140c201464243424080c0e1c160c0a204a88582462241a14100c42) (.step 29 (.step 24 (.sum 18 16 0x9079403a140c01414291902c24030c83c0a54128b0585118b241a0b0404442150715400) (.step 22 (.sum 18 18 0x15079403a0a0c06414140b02c26291900c3211020a404130282c2a4c1294462a1068544215070f400) (.step 17 (.sum 19 18 0xca0f3c03a0f06059050781602c203c8c8050c83c1112408128141f0aa20253c462f083429108520e32400) (.step 38 (.step 47 (.sum 18 17 0x5c1e2c0b014205b1901c320d038740a170aaf84ab413058585817ad462b50688c423d072fc00) (.sum 18 18 0xb078a4020d050f02c5b1901c32140889c08230287c2ab212ad04c1417ad462b5068a4423d072d400)) (.step 45 (.sum 16 15 0xc1e18301c6418220c160c0a384a604c3858305a3462c41a1c100c423c00) (.step 23 (.step 48 (.sum 12 4 0x83a84c860c1a) (.step 47 (.sum 16 13 0x146424624060405e205a304a8434082e302c1c2a241e14123400) (.step 31 (.sum 18 16 0x90786402680f88414440b01464c90d0302225020782e230a8304a40168305eb81802462) (.step 46 (.sum 15 13 0xc1e106080f86320c1210446129026105c28c510686081c00) (.step 40 (.sum 16 13 0x9060085e305c50500c469434182e302c1c2a08221c141c081402) (.step 43 (.sum 13 10 0x383c83063250d181184a828215a8c541a) (.step 42 (.sum 16 15 0x2402302c1464243410221408082e1c2a304a20542056105e2462241a8400) (.sum 16 15 0x641e24021830302c34646434102234081c2a904a2054105e6462641a8400)))))))) (.sum 14 4 0x80e943420b905a))))))) (.step 24 (.sum 22 17 0x2b24187580e83703018d05002c202d11901bc24cf90d00c43202d0202340e1390295004a5a11885a4421e107145400) (.step 23 (.step 43 (.sum 18 16 0x71061c03a210500c2039193843409030243221020702e0703a604a08159c462510718400) (.step 22 (.sum 15 16 0x483d906101d0830282840b06131464886850212020c2a609421592313400) (.step 47 (.sum 18 17 0xec1e75061d03a340b01c203b193a434030300c32130386c2aaa128705668179d462150738400) (.sum 17 17 0x741e1a0121061007418300a0a0c0b018404464821a110203854c04a082b0617908c4d400)))) (.sum 22 17 0x23a4185d80e83a0301410508a4640630928a4340210c83102e06303805416119028f204a4511884e442141070f2400))))) (.step 34 (.sum 12 3 0xc0284484a) (.step 29 (.step 24 (.step 41 (.sum 17 15 0x200e840603c140a101119028480c08060b09028f094805242315106888202442) (.step 41 (.sum 18 16 0x500e8503023050a4640b0900c320b0584c0a4d121184a061494462c90682c1015108541c) (.sum 17 15 0x200e840603c140a101119028480c08060b090290890784a20292118a88342442))) (.step 22 (.step 34 (.sum 15 17 0x1c1e2830c0e8818102c184c71906042404281430a88222c484094d18b20d1442) (.sum 15 17 0x1c1e607440c0a0a102c184c71906042404281430a88222c484094d18b20d1442)) (.step 38 (.step 47 (.sum 21 17 0x1641e0b20a1080b01184096464052190670386c8142142a972244b812a580988405e962314b1068808846441c) (.sum 16 17 0x641e340228301414302c0c2054643408240a1c2ab448b04aa04c185ea462a41a2442)) (.step 48 (.sum 12 4 0x83a84c860c1a) (.step 44 (.step 32 (.sum 15 16 0x2060f050a141464284890d22032040281c90d860b1c0ab0b0918920d1c42) (.sum 15 17 0x2414487080b0a131464486830210204404181450a9224584a50b0918920d0c42)) (.step 45 (.sum 16 14 0x1c1e18301c640c240c0a3c48384a304c2858205a3462941a0c100c42) (.step 23 (.step 47 (.sum 16 13 0x146424624060405e205a304a34488434082e302c1c2a241e1412) (.step 32 (.sum 17 14 0x883c3402221407091886904061a09090210080843608251016830bcc060) (.step 17 (.step 46 (.sum 19 17 0x641e600743a0c06a0a0902c048405d19030111440a0985475120e8251404c0c0b8b918b820d14442) (.sum 18 15 0x1241e600e8383025050702c0508094640c088a4080f0a9b44844128205c4918a441a)) (.step 41 (.sum 16 15 0x641e24021830302c34646434102234081c2a804a90522058105e6462641a) (.step 31 (.step 41 (.sum 16 13 0x1402503e1c14302c94340822182e1c2a0c461852305a085e9060) (.step 39 (.sum 16 17 0x803e5414502c2426146484342408182e404084042c2a3448904a404e205a40602462) (.step 30 (.sum 15 16 0x280480f8614202cc86890188111408205c40f0a15104e10a4816842f6060) (.sum 17 18 0x1a07c9414421c240b0884c3464621a0d020305d0404401e0502898547448a02508168c8c41442)))) (.step 46 (.sum 15 13 0xc1e106080f86320c1210447120c25204c20b8518a20d0c10) (.step 40 (.sum 16 13 0x9060085e305c50500c469434182e302c1c2a08221c141c081402) (.step 41 (.sum 16 15 0x641e24021830302c3464643410221c2a9448804a20503052105e6462641a) (.sum 15 15 0x7078a01302c38c8d0d10111c0838553122025105030a42179a31341a))))))))) (.sum 14 4 0x80e943420b905a)))))))) (.step 24 (.sum 22 17 0x2b24187580e83703018d05002c202d11901bc24cf90d00c43202d0202340e13902950448514129684621691087841c) (.step 44 (.sum 16 14 0x4418403a103044140c20246484341c0e240a2448204a605844622442) (.step 23 (.step 22 (.step 34 (.sum 15 17 0x1c1ee830c0e8818102c184c719321a0c0848085028615104458908129a311442) (.sum 15 17 0x1c1e607440c0a0a102c184c719321a0c0848085028615704458908129a311442)) (.step 47 (.sum 21 18 0x188830c403a1601600f080c48c9884340421902c0b81581c1e40a0b21532912194094160582c02f3111884c8845041c) (.sum 17 18 0xc83c3402520c280e850601414181603080a8c944341a04090283854b44858250617948c42442))) (.sum 16 15 0x1c1e9418503a18301c640c248434102e0c0a3c48384a285834620c100c42))))))))
  ⟨⟨⟨⟨⟨vb65,⟨I,f⟩⟩,⟨c5,⟨d6,h2⟩⟩⟩,⟨⟨c6,⟨f0,r⟩⟩,⟨d3,⟨a0,h⟩⟩⟩⟩,⟨⟨⟨M,⟨q,u⟩⟩,⟨F,⟨a9,d4⟩⟩⟩,⟨⟨c0,⟨b6,a4⟩⟩,⟨⟨j,a7⟩,⟨e1,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,⟨c2,g8⟩⟩,⟨a2,⟨P,g2⟩⟩⟩,⟨⟨rowX63,⟨e7,score62⟩⟩,⟨⟨plusaug2,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩⟩,⟨⟨⟨plusaug42,⟨plusaug48,plusaug84⟩⟩,⟨plusboost62,⟨pluscut4,pluscut8⟩⟩⟩,⟨⟨plusintD,⟨plusqhero29,plusqhero30⟩⟩,⟨⟨plusqrr,plusred⟩,⟨plusv1,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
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
end UnitCompanionQa65
