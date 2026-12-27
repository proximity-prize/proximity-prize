import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

set_option linter.all false

section UnitCompanionQa64
open ProximityPrize.SubmissionBinaryLower.IntSum67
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
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf w) (.branch 15 (.leaf g) (.leaf e))) (.branch 17 (.leaf m) (.branch 18 (.leaf π₀) (.leaf xr)))) (.branch 22 (.branch 20 (.leaf yr) (.branch 21 (.leaf uu) (.leaf zz))) (.branch 24 (.branch 23 (.leaf rA) (.leaf rB)) (.branch 25 (.leaf rC) (.leaf rD))))))
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 row68_11 (.branch 2 row68_25 row68_9)) (.branch 4 row68_8 (.branch 5 row68_4 row68_18))) (.branch 9 (.branch 7 row68_17 (.branch 8 row68_33 row68_26)) (.branch 11 (.branch 10 row68_1 row68_36) (.branch 12 row68_39 row68_15)))) (.branch 20 (.branch 16 (.branch 14 row68_114 (.branch 15 row68_38 row68_160)) (.branch 18 (.branch 17 row68_816 row68_497) (.branch 19 row68_54 row68_12))) (.branch 23 (.branch 21 row68_16 (.branch 22 row68_20 row68_331)) (.branch 25 (.branch 24 row68_102 row68_69) (.branch 26 row68_89 (.leaf (.lt (.add (.sub (.add (.add (.add (.mulL 2 (.var 0)) (.mulL 1 (.var 3))) (.mulL 3 (.var 6))) (.mulL 6 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 12))) (.num 0))))))))
  (.step 23 (.sum 12 2 0x82ec28) (.step 22 (.sum 12 2 0x82cc28) (.step 23 (.sum 14 5 0xc3480b94127028c06) (.step 22 (.sum 14 5 0xc3480b14127028c06) (.step 23 (.step 16 (.step 22 (.step 25 (.sum 12 2 0x83282c) (.step 25 (.step 13 (.step 11 (.sum 15 13 0xc34306490c10171020483c406880b14142824f02a2021400) (.sum 15 13 0xc34506490c20171020483c406880b14142824f02a2022400)) (.sum 16 14 0x243430323430482e142824223020641e301a1c186410140ea40ac404)) (.sum 14 5 0xc3460c882c90a1412))) (.sum 13 6 0x1059426410507981940a)) (.step 11 (.sum 17 9 0x4c349218100b848548020820e0805828242c08) (.sum 17 11 0x130d24860802e121520082083820160a090b020480c2400))) (.step 16 (.sum 13 6 0x105d426410507981940a) (.step 18 (.step 11 (.sum 15 9 0x1434886020b861508243040d07040b0c02) (.step 25 (.sum 16 11 0x34341032c430202e1c2a40244020841c1816140a2c02) (.step 25 (.sum 14 9 0x143440c8c3080b8c2af0a0816d028c00) (.sum 15 9 0x1434806430c10170c2a78502058a040c00)))) (.step 18 (.step 11 (.sum 16 9 0x24348430082e142a18243820741c10161408) (.sum 16 11 0x24348430082e142a38243820741c1016140814061400)) (.step 18 (.step 11 (.sum 14 10 0x50d3c3030a8c28409102090708163019402) (.sum 14 9 0x143490c0c2a90a2024205940a5019c02)) (.sum 12 4 0x82e824c0ac00))))))))))
  ⟨⟨⟨⟨I,⟨g9,c5⟩⟩,⟨d6,⟨h2,c6⟩⟩⟩,⟨⟨h0,⟨h,M⟩⟩,⟨⟨F,S⟩,⟨C,a9⟩⟩⟩⟩,⟨⟨⟨p,⟨g8,a2⟩⟩,⟨⟨e5,score62⟩,⟨plusadv12,plusaug26⟩⟩⟩,⟨⟨plusaug29,⟨plusaug32,plusboost62⟩⟩,⟨⟨plusboost63,plusbs⟩,⟨plusparA,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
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
end UnitCompanionQa64

section UnitCompanionHb64
open ProximityPrize.SubmissionBinaryLower.IntSum67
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
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_69 (.branch 2 row68_11 row68_25)) (.branch 4 row68_7 (.branch 5 row68_4 row68_5))) (.branch 9 (.branch 7 row68_17 (.branch 8 row68_13 row68_10)) (.branch 10 row68_2 (.branch 11 row68_33 row68_26)))) (.branch 18 (.branch 15 (.branch 13 row68_0 (.branch 14 row68_35 row68_80)) (.branch 16 row68_1 (.branch 17 row68_108 row68_19))) (.branch 21 (.branch 19 row68_123 (.branch 20 row68_95 row68_81)) (.branch 22 row68_29 (.branch 23 row68_14 row68_22))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 row68_40 (.branch 26 row68_454 row68_181)) (.branch 28 row68_209 (.branch 29 row68_21 row68_124))) (.branch 33 (.branch 31 row68_117 (.branch 32 row68_455 row68_634)) (.branch 34 row68_398 (.branch 35 row68_347 row68_817)))) (.branch 42 (.branch 39 (.branch 37 row68_54 (.branch 38 row68_163 row68_164)) (.branch 40 row68_99 (.branch 41 row68_112 row68_252))) (.branch 45 (.branch 43 row68_187 (.branch 44 row68_604 row68_810)) (.branch 46 row68_27 (.branch 47 row68_6 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.mulL 2 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 3 (.var 6))) (.mulL 9 (.var 7))) (.mulL 1 (.var 8))) (.mulL 2 (.var 9))) (.mulL 1 (.var 11))) (.mulL 1 (.var 13))) (.num 0)))))))))
  (.step 30 (.sum 13 7 0x5019818c10a2f20f28b5446) (.step 33 (.step 20 (.step 16 (.sum 19 17 0x84320686d4d028701004c2c05820200a09a2f02c2214824050d0a81e090421c80019021722e08418) (.step 43 (.sum 21 17 0xbc368d6050140801f858184142f20b10b1787c85c0a40e0261a009070aa0785d0421f02b1311702e88c1241a) (.step 44 (.step 42 (.sum 14 11 0x140a30b2028917a41c2108c384150858916a446) (.step 39 (.step 40 (.sum 17 11 0x50d848145c06420a191781869504ef82822150488c241a) (.sum 17 15 0xd0dae81420201616170408050b45e0e11310482868504232002014048b8441a)) (.sum 17 14 0x886df40a1e16050507821045e1e11090d0e084840048270c15028b8841a))) (.step 31 (.sum 17 18 0x786d2c0a6203140805858a41030145b178485c241e061a41070407c7042102c11169688c241a) (.step 19 (.sum 15 11 0x30da6051c0638bc5070c1e1400404c3022a2e141a) (.step 19 (.sum 17 18 0xc86de40a2810130b258202028922f110c118444412320e141098800e026202b09170e834e418) (.sum 16 18 0x2436840a440630200c2c6c104028645e24300c222412441c203e10424400243a2026141a))))))) (.step 19 (.sum 15 11 0x30da6051c0638bc5070c1e1400404c3022a2e141a) (.step 19 (.step 16 (.sum 16 14 0x345e845c283c143620260c221020141a241814120c10b40a34062400) (.sum 16 18 0x2436c40a20201c2c5c100828645e24221412441c203c304244004026145c1402241a4418)) (.step 18 (.step 39 (.step 40 (.step 36 (.step 37 (.sum 16 17 0x8240c36cc0a242c845e2422241e183c404220260848084a10505c5a445c6c46141a) (.step 37 (.sum 15 14 0x2a05142c10511178611141c2078810a025105088b49170a014446) (.sum 12 2 0x84a84e))) (.step 36 (.sum 14 10 0xd028c2c9178c2220f1042212245a5172446) (.step 36 (.step 37 (.sum 14 10 0xb028c2c9178c224108848212a45a3172446) (.step 37 (.sum 15 14 0x2a05142c10511178611141c2078810a025105088b49170a014446) (.sum 12 2 0x84a84e))) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.sum 15 17 0x1436c81450b0414445e18451079a09204228010098a04205028b85008a23241a)) (.sum 17 18 0x20482436c205110b01051045e1e112107840788042401309020609c645a3a2e05009488c441a)) (.sum 17 16 0x2012050d988144c061a160d0402051145e061a25070c0840c085a2d09009a88c241a))))) (.step 19 (.sum 15 11 0x30da6051c0638bc5070c1e1400404c3022a2e141a) (.step 19 (.sum 19 16 0xc8640b0d9c605264060c85411050320b0ec5e018682a0f060210b4003004d091705a0d1e418) (.step 16 (.step 32 (.sum 15 16 0x286d902aa030c2a482cd178a18341e282420f12001040804c5021a2e241a) (.sum 16 15 0x1436840a140620200c2c2416345e142e141e1412183c240010401408545c)) (.step 18 (.step 40 (.step 37 (.step 36 (.sum 15 12 0x104830db2051c0620407178c1e1400109021288284c5c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 14 0x8241c36a40a4c06302044164c5e241c34001c084848484a10505c5c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 37 (.step 38 (.step 36 (.sum 15 12 0x104830db2051c0620407178c1e1400109021308284c5c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 14 0x8241c36a40a4c06302044164c5e241c34001c084848484c10505c5c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 38 (.sum 17 13 0x20240e1b43028980c3020262f120f068001c08102504130a0a0c45c) (.sum 12 2 0x84a84c))) (.step 38 (.step 36 (.sum 15 12 0x104830db2051c0620407178c1e1400109021308284c5c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 14 0x8241c36a40a4c06302044164c5e241c34001c084848484c10505c5c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 38 (.sum 12 2 0x84a84c) (.sum 15 13 0x824386db02a603302098213178a0e34003810412a026245c))))) (.step 32 (.sum 15 16 0x286d902aa030c2a482cd178a18341e282420f12001040804c5021a2e241a) (.step 34 (.step 41 (.sum 15 14 0x3205140618589059a2f142e283c5048c22104040a0c149a2d3446) (.sum 15 13 0x824386df02a6033020882d304262f241268004140c29345c)) (.sum 15 13 0x824286d1029a032020482cb041a2f141248002111204345c)))) (.step 43 (.sum 15 15 0x609461b640a780c4080615141618207178a170c123078500082b4c5c) (.step 34 (.step 41 (.sum 16 13 0x2024c40a44060c2c2410645e24301042384460522056645a6446) (.step 20 (.sum 15 14 0xc129436b81550190100c2a582040a1a2f1c12208490004294c5c) (.sum 16 15 0x20252436a40a840640200c2a5c100828645e3412104244002052745c1402))) (.step 37 (.step 36 (.sum 15 13 0xc3618147018810241638bc5070a00184438108121025545c) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.step 20 (.sum 14 13 0x82530dbc0a701902040a1c5e304941c5001848612a45c) (.sum 16 15 0x20252436fc0a840640200c2a0828645e34121042440024085848484abc5c)) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))) (.step 37 (.step 20 (.sum 15 14 0x10128c3618147018810402838bc9048a0e140030887023025545c) (.step 36 (.sum 16 15 0x10251c36240a4c06302008284c5e2412141c3400484464084848fc5c3c04) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 15 15 0x4094a1b540a680c8080e08082868bc9049200084448104121025445c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46))))) (.step 20 (.sum 15 14 0xc129436b81550190100c2a582040a1a2f104248003020c254c5c) (.step 36 (.sum 16 15 0x10251c36240a4c06302008284c5e2412141c3400484464084848fc5c3c04) (.step 36 (.sum 15 12 0x186d3028e031020482c7178a0e183c28003021024345c) (.step 36 (.sum 16 15 0x20252436b40a840640200c2a4c100828645e1042440024081048304a745c) (.sum 12 8 0xc06c10c5e848c5ac5cc02c46)))))))))))))))
  ⟨⟨⟨⟨⟨h,⟨q,y⟩⟩,⟨K,⟨p,J⟩⟩⟩,⟨⟨a7,⟨c6,a9⟩⟩,⟨d4,⟨U,V⟩⟩⟩⟩,⟨⟨⟨x,⟨t,e2⟩⟩,⟨d0,⟨M,c9⟩⟩⟩,⟨⟨C,⟨n,b9⟩⟩,⟨S,⟨Q,c4⟩⟩⟩⟩⟩,⟨⟨⟨⟨c3,⟨D,d9⟩⟩,⟨F,⟨l6,h3⟩⟩⟩,⟨⟨e7,⟨e5,h6⟩⟩,⟨g2,⟨h0,score62⟩⟩⟩⟩,⟨⟨⟨plusadv12,⟨plusaug0,plusaug2⟩⟩,⟨plusaug24,⟨plusaug81,plusaug95⟩⟩⟩,⟨⟨plusaug96,⟨pluscut10,pluscut2⟩⟩,⟨plusnnB,⟨plusnnI,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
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
end UnitCompanionHb64
