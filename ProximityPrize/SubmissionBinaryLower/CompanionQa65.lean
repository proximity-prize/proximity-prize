import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
section ProofsCompanionQa65
section UnitCompanionTilt65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
namespace _IS219_0
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 15 (b 7 (b 3 (b 1 row68_69 (b 2 row68_7 row68_8)) (b 5 (b 4 row68_4 row68_5) (b 6 row68_17 row68_10))) (b 11 (b 9 (b 8 row68_3 row68_33) (b 10 row68_26 row68_0)) (b 13 (b 12 row68_35 row68_1) (b 14 row68_15 row68_19)))) (b 23 (b 19 (b 17 (b 16 row68_47 row68_95) (b 18 row68_29 row68_23)) (b 21 (b 20 row68_453 row68_533) (b 22 row68_626 row68_651))) (b 27 (b 25 (b 24 row68_12 row68_16) (b 26 row68_78 row68_252)) (b 29 (b 28 row68_588 row68_567) (b 30 row68_107 (l (T (a (d (a (d (a (d (m 2 v0) (m 2 v1)) (m 1 v3)) (m 1 v6)) (m 10 v7)) (m 2 v8)) (m 2 v13)) z0)))))))
def _p:IntSum67.Proof:=(s 15 (u 12 3 0x81ec3cc2c) (s 25 (u 14 12 0x3040c043098c0e90f140cb00140a5059c2c80c8c06) (s 16 (u 12 2 0x832820) (s 27 (u 12 2 0x832836) (s 29 (s 26 (s 21 (s 28 (u 15 9 0xc3c205450b2a172032106840dc81c103a) (s 16 (u 14 13 0x2414309940870f140c3072400302941650b083440e2020) (u 14 11 0xc269048c3c505942e50c103840e8c068082418))) (u 13 7 0x3069879c0c81550c1074c06)) (u 13 7 0x306984cc3ce0650c106883a)) (s 15 (u 14 8 0x3068c26607ac3cd00242c40e8c06) (s 16 (u 14 13 0xc109050c263020c0e207a43c3072c005059c2c20ea020) (u 14 12 0x306981e50f24003058c24308a402501902050a1418))))))))
end _IS219_0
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
  _IS219_0._t
  _IS219_0._p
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
namespace _IS219_1
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def c:=d (d v10 v12) (m 3 (d (d v15 v9) v23))
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 25 (b 12 (b 6 (b 3 (b 1 row68_6 (b 2 row68_104 row68_7)) (b 4 row68_9 (b 5 row68_8 row68_4))) (b 9 (b 7 row68_18 (b 8 row68_109 row68_105)) (b 10 row68_2 (b 11 row68_3 row68_33)))) (b 18 (b 15 (b 13 row68_65 (b 14 row68_0 row68_35)) (b 16 row68_1 (b 17 row68_116 row68_709))) (b 21 (b 19 row68_190 (b 20 row68_129 row68_130)) (b 23 (b 22 row68_135 row68_237) (b 24 row68_446 row68_523))))) (b 38 (b 31 (b 28 (b 26 row68_60 (b 27 row68_223 row68_119)) (b 29 row68_73 (b 30 row68_496 (l (A (L z0 (d (a (g v0) v19) v25)) (L z0 (a (d (a (g (n 2)) v0) v19) v25))))))) (b 34 (b 32 row68_55 (b 33 row68_576 row68_497)) (b 36 (b 35 row68_267 row68_12) (b 37 row68_16 row68_31)))) (b 44 (b 41 (b 39 row68_716 (b 40 (l (A (L z0 (g v25)) (L z0 (d v25 z1)))) row68_112)) (b 42 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 z1)) (L z0 (d (d (a v0 (m 2 v7)) v17) z1)))))) (b 43 (l (A (L z0 (d (n 2) v4)) (L z0 (d v4 (n 3))))) (l (A (L z0 (d (n 2) (d v0 (m 4 v15)))) (L z0 (d (d v0 (m 4 v15)) (n 4)))))))) (b 47 (b 45 row68_293 (b 46 (l (A (L z0 (d (n 2) c)) (L z0 (d c (n 4))))) (l (A (L z0 (d (n 4) c)) (L z0 (d c (n 6))))))) (b 49 (b 48 row68_575 row68_134) (b 50 row68_332 (l (T (a (a (a (d (a (d (a (a (d (m 2 v0) (m 1 v1)) (m 1 v3)) (m 2 v4)) (m 1 v5)) (m 9 v7)) (m 3 v8)) (m 4 v9)) (m 1 v12)) (m 2 v13)) z0))))))))
def e:=u 16 13 0x9060085e305c50500c469434182e302c1c2a08221c141c081402
def f:=u 14 4 0x80e943420b905a
def h:=u 12 4 0x83a84c860c1a
def _p:IntSum67.Proof:=(s 41 (u 12 2 0xc48852) (s 37 (s 44 (u 16 14 0x6c140c201464243424080c0e1c160c0a204a88582462241a14100c42) (s 29 (s 24 (u 18 16 0x9079403a140c01414291902c24030c83c0a54128b0585118b241a0b0404442150715400) (s 22 (u 18 18 0x15079403a0a0c06414140b02c26291900c3211020a404130282c2a4c1294462a1068544215070f400) (s 17 (u 19 18 0xca0f3c03a0f06059050781602c203c8c8050c83c1112408128141f0aa20253c462f083429108520e32400) (s 38 (s 47 (u 18 17 0x5c1e2c0b014205b1901c320d038740a170aaf84ab413058585817ad462b50688c423d072fc00) (u 18 18 0xb078a4020d050f02c5b1901c32140889c08230287c2ab212ad04c1417ad462b5068a4423d072d400)) (s 45 (u 16 15 0xc1e18301c6418220c160c0a384a604c3858305a3462c41a1c100c423c00) (s 23 (s 48 h (s 47 (u 16 13 0x146424624060405e205a304a8434082e302c1c2a241e14123400) (s 31 (u 18 16 0x90786402680f88414440b01464c90d0302225020782e230a8304a40168305eb81802462) (s 46 (u 15 13 0xc1e106080f86320c1210446129026105c28c510686081c00) (s 40 e (s 43 (u 13 10 0x383c83063250d181184a828215a8c541a) (s 42 (u 16 15 0x2402302c1464243410221408082e1c2a304a20542056105e2462241a8400) (u 16 15 0x641e24021830302c34646434102234081c2a904a2054105e6462641a8400)))))))) f)))))) (s 24 (u 22 17 0x2b24187580e83703018d05002c202d11901bc24cf90d00c43202d0202340e1390295004a5a11885a4421e107145400) (s 23 (s 43 (u 18 16 0x71061c03a210500c2039193843409030243221020702e0703a604a08159c462510718400) (s 22 (u 15 16 0x483d906101d0830282840b06131464886850212020c2a609421592313400) (s 47 (u 18 17 0xec1e75061d03a340b01c203b193a434030300c32130386c2aaa128705668179d462150738400) (u 17 17 0x741e1a0121061007418300a0a0c0b018404464821a110203854c04a082b0617908c4d400)))) (u 22 17 0x23a4185d80e83a0301410508a4640630928a4340210c83102e06303805416119028f204a4511884e442141070f2400))))) (s 34 (u 12 3 0xc0284484a) (s 29 (s 24 (s 41 (u 17 15 0x200e840603c140a101119028480c08060b09028f094805242315106888202442) (s 41 (u 18 16 0x500e8503023050a4640b0900c320b0584c0a4d121184a061494462c90682c1015108541c) (u 17 15 0x200e840603c140a101119028480c08060b090290890784a20292118a88342442))) (s 22 (s 34 (u 15 17 0x1c1e2830c0e8818102c184c71906042404281430a88222c484094d18b20d1442) (u 15 17 0x1c1e607440c0a0a102c184c71906042404281430a88222c484094d18b20d1442)) (s 38 (s 47 (u 21 17 0x1641e0b20a1080b01184096464052190670386c8142142a972244b812a580988405e962314b1068808846441c) (u 16 17 0x641e340228301414302c0c2054643408240a1c2ab448b04aa04c185ea462a41a2442)) (s 48 h (s 44 (s 32 (u 15 16 0x2060f050a141464284890d22032040281c90d860b1c0ab0b0918920d1c42) (u 15 17 0x2414487080b0a131464486830210204404181450a9224584a50b0918920d0c42)) (s 45 (u 16 14 0x1c1e18301c640c240c0a3c48384a304c2858205a3462941a0c100c42) (s 23 (s 47 (u 16 13 0x146424624060405e205a304a34488434082e302c1c2a241e1412) (s 32 (u 17 14 0x883c3402221407091886904061a09090210080843608251016830bcc060) (s 17 (s 46 (u 19 17 0x641e600743a0c06a0a0902c048405d19030111440a0985475120e8251404c0c0b8b918b820d14442) (u 18 15 0x1241e600e8383025050702c0508094640c088a4080f0a9b44844128205c4918a441a)) (s 41 (u 16 15 0x641e24021830302c34646434102234081c2a804a90522058105e6462641a) (s 31 (s 41 (u 16 13 0x1402503e1c14302c94340822182e1c2a0c461852305a085e9060) (s 39 (u 16 17 0x803e5414502c2426146484342408182e404084042c2a3448904a404e205a40602462) (s 30 (u 15 16 0x280480f8614202cc86890188111408205c40f0a15104e10a4816842f6060) (u 17 18 0x1a07c9414421c240b0884c3464621a0d020305d0404401e0502898547448a02508168c8c41442)))) (s 46 (u 15 13 0xc1e106080f86320c1210447120c25204c20b8518a20d0c10) (s 40 e (s 41 (u 16 15 0x641e24021830302c3464643410221c2a9448804a20503052105e6462641a) (u 15 15 0x7078a01302c38c8d0d10111c0838553122025105030a42179a31341a))))))))) f))))))) (s 24 (u 22 17 0x2b24187580e83703018d05002c202d11901bc24cf90d00c43202d0202340e13902950448514129684621691087841c) (s 44 (u 16 14 0x4418403a103044140c20246484341c0e240a2448204a605844622442) (s 23 (s 22 (s 34 (u 15 17 0x1c1ee830c0e8818102c184c719321a0c0848085028615104458908129a311442) (u 15 17 0x1c1e607440c0a0a102c184c719321a0c0848085028615704458908129a311442)) (s 47 (u 21 18 0x188830c403a1601600f080c48c9884340421902c0b81581c1e40a0b21532912194094160582c02f3111884c8845041c) (u 17 18 0xc83c3402520c280e850601414181603080a8c944341a04090283854b44858250617948c42442))) (u 16 15 0x1c1e9418503a18301c640c248434102e0c0a3c48384a285834620c100c42))))))))
end _IS219_1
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
  _IS219_1._t
  _IS219_1._p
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
end ProofsCompanionQa65
section ProofsCompanionHb68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
namespace _IS219_2
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 31 (b 15 (b 7 (b 3 (b 1 row68_11 (b 2 row68_25 row68_7)) (b 5 (b 4 row68_9 row68_8) (b 6 row68_4 row68_18))) (b 11 (b 9 (b 8 row68_5 row68_17) (b 10 row68_13 row68_10)) (b 13 (b 12 row68_2 row68_3) (b 14 row68_33 row68_26)))) (b 23 (b 19 (b 17 (b 16 row68_0 row68_35) (b 18 row68_1 row68_20)) (b 21 (b 20 row68_15 row68_19) (b 22 row68_47 row68_95))) (b 27 (b 25 (b 24 row68_29 row68_14) (b 26 row68_24 row68_23)) (b 29 (b 28 row68_22 row68_28) (b 30 row68_37 row68_72))))) (b 46 (b 38 (b 34 (b 32 row68_43 (b 33 row68_454 row68_629)) (b 36 (b 35 row68_630 row68_181) (b 37 row68_209 row68_287))) (b 42 (b 40 (b 39 row68_228 row68_180) (b 41 row68_537 row68_124)) (b 44 (b 43 row68_631 row68_117) (b 45 row68_55 row68_398)))) (b 54 (b 50 (b 48 (b 47 row68_538 row68_534) (b 49 row68_45 row68_724)) (b 52 (b 51 row68_54 (l (A (L z0 (a (g (d v14 v9)) (g (n 2)))) (L z0 (d (d v14 v9) z0))))) (b 53 row68_725 row68_489))) (b 58 (b 56 (b 55 row68_61 row68_164) (b 57 row68_12 row68_16)) (b 60 (b 59 row68_31 row68_367) (b 61 row68_6 (l (T (a (a (d (a (d (a (a (a (d (d (d (m 2 v0) (m 1 v1)) (m 2 v2)) (m 1 v3)) (m 2 v4)) (m 2 v5)) (m 12 v7)) (m 5 v8)) (m 7 v9)) (m 2 v10)) (m 5 v11)) (m 3 v13)) z0))))))))
def c:=u 17 18 0x12830243abe02050c11835541c0a1909110b8f4985c4e28150312058546266395a1d03840ec1e
def e:=u 18 23 0x747a1a1d96874451c810683c19864622c178b4523d112543a1f0c82430640b1a02a1b0908c200d070141819030d4086d0106c00
def f:=u 21 21 0x7243a852020550b8240b02140805e1a05c0f0988842647a08a110581702c8a00844609a2904c17810818ae02a0881605c1b90a0e80ac20
def h:=u 17 20 0x120c11010a860841ad20e07098982900602a3d290e060b834500a232915130aca05ea2065c1d068f1941e
def i:=u 16 19 0xc180c40243a1404143014320c082444147a285c2c4e0c0c482c0c623c6c3c7288741c20441e
def j:=u 16 18 0x1c18243a2c0e54040c1a0c102442147a0c12105c14502056402c1c0a5472b8741420141e
def k:=u 16 18 0x1418543a140414301c3234083444147a14221452105e702c10661068246c547290742c20
def o:=u 16 15 0x3418140e7c042c1a741c1c7a385c3c501056302c14624c7288740c204c1e
def _p:IntSum67.Proof:=(s 46 (s 52 (s 58 (s 31 (u 19 22 0xaa0c0f4400e874910101e181141a02810290d01e0a07444148f405130da1b03c28620b86c0f98a270440c360d0a81d12a3c4a41e) (s 48 (u 21 19 0x3970603b8804ec0401e1817d068878100bc3403a22420180258f41743800e260921703c07c24c4e06a0601d188770e872c1e) (u 19 19 0x370612e204640405860550685e1a054443a0c0431e8ba1c2a85c3807c0b119562700c4a078192e1d2423c7cc1e))) (s 22 i (s 22 (u 18 18 0x250609c40090e97c04050c08c1a050c82444171e8b85c2f138540c240b05462331c96874070823c1e) (u 17 19 0x190606880343a2202070c088341c32160a0d11048f42c28882e451396058b0685239281d07841641e)))) (s 58 (s 22 (u 17 19 0x2f0602880b43a2a181f068a864ec0852220510888f43422582e2d13b40583068a03a7f1e12841041e) (s 22 (u 15 15 0x7060e202c042834302063d142230b87139016106850e891e06105c1e) (s 43 (u 14 17 0xc18310143ab010c085108c7a908a85c415ac4e903202c51b28743083c1e) (s 59 (u 18 21 0xd4183d0e894240d0105c30210685c322d1104442151eaa05c1215aa44e7c0b0940a141a19074241d994782b082f41e) (s 59 (s 48 (s 30 (u 21 19 0x459060148801c43a3f2020390b8b0834424080721a0700f038885660600723d003130248441185609016085028840e81841e) (u 21 17 0xde4180d220029120c88085441a1ea040290d028079060600a23d0031300c0b80385603227065030ac0e83441e)) (s 53 (u 15 14 0xe202c041834818063d142270b8f139016106a50e8b1e06105c1e) (s 30 (s 44 (u 15 16 0x283070ea6020c2e20b0502061a103c388431e8e11102c10d4a1d0e3c0c1e) (u 16 19 0xc181c40343abc04142e20581c081434203c34421c7a4422385c3c4e402c787464780c206c1e)) (s 45 (s 50 (u 19 19 0x51060c22001c24148603106822130847a0485069089402e1405a5089c400b0a0321006a500e8061da420f12c02) (s 50 (u 17 12 0x2212130c088102422142b24168a81500649035101d888012406) (s 50 (u 22 20 0x291060f24400891200d4242790109bc3021d068244262711e80fc4c0f304840c284dc168a40640d01aa6e0740341d83242063907897402) (u 19 19 0x61061522048404278607d06810301e47a0c8982b04812140a4224e0b48303044320a06acc0e823000f2104841e)))) (u 22 21 0x3041842110001c24c810103242e0d1068784343c00f0680601e11e80c44c019048224221901683040c0a01a9f80740061da91c780070018041e))))) (u 14 18 0x5060c4050e8c24b010c1a30214145108c7aa172c4e80b287421da4783083c1e)))))) (s 22 i (s 22 (u 15 15 0x5060e202c04183431e8a11185c389c80b0834146c58e4a1d06105c1e) (s 59 (u 18 20 0x11060c43a1f0906430190c80c0831110447a0908a805ca1139c02c101a1046c511c978741e1d8440629082c41e) (s 59 (s 21 (s 30 (u 17 19 0xb0603880643aa602090b878102434201e1910858f474221c2e0f1399054602c0834241d018407c1e) (u 20 18 0x1a41832c4084c0418c1a0dc341b03c1ac7a0244c014221785c17c4e1540c4d82a0d462010680546c5f87464c1e)) (s 21 (u 18 22 0x11060c43a1f0906430190c8840831110447a0908a805ca1139e02a700b04068411b144725e1d078761f000440629082c41e) (s 43 (u 16 23 0x1418343a24241c301c3224083444147aa05c7856a44ef40c802a702c1068446c947054722076240014062c20b41e) (s 30 (u 16 22 0x14181440243a0c24140e9404142e1434203c2442147a105c1056144e202a202c140a5472687408760c00341e) (s 53 (u 16 16 0x44185c40cc043c1a0c34103c2c7a785c10567c4e302c2462306a6c72c874fc1e) (s 50 (u 14 19 0x14187100c24b010c1a30d103c31e985c713902a40b106441aac72a1d0876f078c02) (s 50 (u 20 22 0x104180c4403e43a3dc241a4041f4307c408164343e4446a03c1e47a0144c0c40c2002c08462f6064d606a76472438743d8763dc002a41e) (s 50 (u 23 20 0x2ba830ce910035e127084041b28343490d0d201e16847a01a8982cd0489b0160964620628143ec1903c0354de472d400e81ae1da5120f08fc02) (u 12 4 0xc0c82a864c00))))))))) (u 14 17 0xc18310143a3092c04505144231ea85cb13a02c51b2c72a1d08763083c1e))))))) (s 52 (s 43 (s 31 (s 58 (s 48 (u 19 19 0x11d060a2021741a22810110d04e0802c14b80c0111e8421b07412140b829140401f00c4a02818201a0903a0441e) (s 47 (u 18 22 0x291ea6478a81d1406814179605c15149645005131403e290e94436290d02c2ec9070b41a3d0609c1405048ac1011033c404) h)) (s 22 (u 18 22 0x19060843a4d01044301106814321f04084441d1e864361f048805c21140603e15030f02c151886068511cad0740d080741e) (s 22 c (u 17 20 0x4a0c090eaf8081430460d7907048885c7a121b2617138a0203e2a061c0b0a8c4906866395a1d018405c1e)))) (s 47 (s 58 (u 19 20 0xa830290ea820207c2e0283429070521a0fc101d828291e80a26014122c0b859140a01f0f4521e0bc11031503a26478) (u 21 21 0xd4184721d7c90102785c1441a0d20e0690d00b8203a4442a23d0171300b8245c05c2e2281b80f8c28a46105e282060e9189948e528074)) (s 48 (u 22 21 0x2544182450100a4303590689740806d0d02ac10b981802547a1290e02ac12104170414500d80f8144540111281405e0490300a46222d1c88341e) (s 58 h (s 22 (u 16 19 0x247ae07474721462405e105c4454145044382430502c1420a41e341a44182c122c10140c2404) (s 22 c (u 17 19 0x1d061b8081430360d5107078f424382c2e1714048a8205e1a06140b068c4506846393a1d018407c1e))))))) (s 58 (s 31 (u 17 19 0x29060a81d9404420d79070a8680c102a3d03131486c0c12582e2d141407c38565034541d348f0541e) (u 17 18 0x14830540eca022106a883854340608151e948700c4c06092c17168a0a03e1c2b541d348f0f41e)) (s 22 j (s 22 o (u 16 16 0x3418140e7c042c1aa41c1c7a385c3c501056302c146230684c7288740c201c1e))))) (s 47 (s 30 (s 43 (s 31 (s 58 (s 48 (u 21 22 0x22a8304c43a5920203b0b8ad8346e40807a1a0420f066885690600ca3d0370d81d8440e05c072280360f80a88c0cc520642f015030020d073074) (s 51 (u 18 21 0x1a43ab90100c3039070a408050d02c261f0501444651088060291e8343625088303e09119105691030a066181a2e074) (s 22 (u 17 18 0x68f5a478783a0c1a060cc8060182f0d1492888f43a26190d0c2a05834223e100506948103404) (s 22 (u 15 21 0x1418a875d010617141c18649020a22147a88448171228185648a48179a06502c80d141d0e10241e) (s 44 (s 55 (u 16 21 0x147a5074c06e10683066205e685624523444743a1c320c30702c84222c20341c1418d40c44083404c400) (s 55 (u 18 20 0x490ea24040f0b8c0582d0202434100f0c442111e904221215834520c178940c300b02066101a0a06e501d02420) (u 16 18 0x643ac4040c2e340844424060247a8422205c245038561452105e740c802ca06ea0742420))) (u 17 20 0x4a1d350104860841c12194416088885442263d0508830b88c160e280711920ad3c0c08164e1d078404c1e)))))) (s 51 (u 20 18 0x5043af7c040c42e00c1a0c434044101803c504422847a0441200c460344a21c0c1b4622806606c6c6a47299874) (s 53 (s 22 k (s 22 c (s 55 (u 12 3 0x86e874c00) (s 55 (s 44 (s 59 (u 20 21 0x2247a1e8766a874504720a06e040684e0661e4623805e0c0583845248444b843a24432084307602c1ec24284201e40c21c088a404) (s 59 (s 21 f (s 21 e (u 20 23 0x4c43a0fc24bc4041642e3c0582e408114342203c384421447a0405c044500a4520a05e3e02a2e02c100683206e64472458740f8760fc0003420))) (s 21 f (s 21 (u 20 22 0x2247a1e8766a874504720a06e040684e0661e4623805e0c0583845248444b843a24432084307602c3d02a1ec24284201e40c21c088a404) (u 18 21 0x447a0e1d8d874511c8a06e101a0205e30160245231108603c410e83434110b8a02c300a83c240508054101b0224404))))) (s 59 (u 21 21 0x2447a1c83b2a41d1268e41906805a3101c179dc0b00745230a221bd0e8618642d430680160e50900a84449c200b20f48d070bc82c0b40c) (s 59 (s 21 (u 16 19 0x1c3a9c040c2ea41c70580c34103c1c421c7a3c22305c24163450782a502c186a787414201c1e) (s 21 e (u 18 22 0x190e83c2499010242ea1071c058090d0403c19108647a30170841631140e02a500b0606a791ca18740e1d83c0011080641e))) (s 21 (u 14 17 0x143a3092c04d072058505144231e885c3058c50a0aa02ca1d08763080c1e) (s 21 (u 21 22 0x488f4390765483a24d1c8320d00b4620382f3b81600e8a46144437a1d0c30c85a860d002c390150e50900a84449c200b20f48d070bc82c0b40c) (u 14 17 0x143a3092c04d0720585108c7a2170c16314102a80b2c72a1d08763080c1e)))))) (s 59 (u 19 19 0x211e8743b16874508e5201b840340405e088a461111021d0c43214860e00b07612064222884031068a20c11c08) (s 59 (s 21 (u 18 21 0x7418170e9d404050b8241a03110547a030d8b4223a170ec50020f82c520a179902a500b0986a2d1b2d06e641d05420) (s 21 e (u 18 23 0x547a0e1d95874651c8e06e08178505c09148545029108603c390e83434110b8e02c380a83c2409080141e150607408a50103c00))) (u 18 23 0x9c182d0e85c246901014300f068b41415110647a150d8d05c35140503e0d148305e600b0706a2d1b3606e791c9e074161d86420))))))) (s 22 k (s 22 c (s 59 (u 17 21 0x4418e21d1b09188082430620e270218888447a621b19089807c8452402f400b180cc406aa2392a1d0d0ec4420) (s 59 (s 21 (u 19 20 0xf8308f0eb560208c2e1a810230d0881e23c421e8f437088242e04c500588c0b03230150802c0b0d4da1d00e100f41e) (s 21 (u 17 23 0x1106388746c246202090c1883904086222111e9886c6422601f2114900bda02a80163019880d54472543a1a1d8d8004420) (u 15 22 0xa0c343a2849d010617241c481030d081e344228f46159a06402a605841aaa39107420ec5000610141e))) (u 17 21 0x34185a1d0f0926808142e420e0f02018687414081e2510868f41452082f2c0b060d4f4725c3a0e1d85840141e)))))))) (u 19 21 0x641828875590102217124081c86841110723d0144c408444017082282c03e250ac03128c2291805e54818801a1e2390a41e)) (s 58 (s 22 (u 17 19 0x9060c874840e8202070b82868203c2221091e840b824502c2b0514820bc602c1a05281d308f01420) (s 22 (u 18 21 0x6418650eb4404170b8b41c030c81444191e8e4224417114500e158c45230179902c1d028e068781d1e4781b080741e) (s 53 (u 21 21 0x144181721d22903a0880820c2e1b20e0690d068078144420d23d005130640b83245023c2b0351481a0bc2002c00a050801a8f40e904478) (s 59 (u 17 19 0x906108742c24360731010185c641c3221091e890ac1452082f200b05814206a503a0a1da18f02420) (s 59 (s 55 (s 50 (u 15 22 0xa0c343a1848503ba020c2e483830d081e344228f4908842b302c40c841a8c37507410ed91e0610141e) (s 50 (u 16 22 0x2418843a1c2444041c30641c2432242644442442247a28561452105e402c540ac064206aa0741876bc781c00) (s 50 (u 18 23 0x5418310e83c241d03a9404110b8a41c110d0803c31108547a0c1703450300b0740a38190206a2a1b990740e1da047805080541e) (u 19 22 0x420c2043afc808310b8621a124143007881108823d04422140b82914012230e85601894100b0420512064940e9711e092001041e)))) (s 55 (u 18 20 0x350eb4404170b8c41c170d0b03c35108647a39088505c151403856340b0740a041a8606e781d1e47803080641e) (u 18 20 0x19060d43ad10105c2e170d0b03c35108647a39088505c151403856340b0740a041a8c06e781d1e47803080641e))) (u 15 20 0x2830d0e8a127404185c907061a24142078d108a3d085660585028835507420ed51e0610141e)))))) (s 22 j (s 22 o (u 18 20 0xd060e43a1503b7404150b85434280f0e4421d1e844220c1703450161580c4a100b024620d029b472981d0741e))))) (u 24 22 0x9a4181a443a9d840406942e0d841c08240812f434030c2625e03c1a447a02944c091c1217442239005c3904500d24520d205e0b840c0144621740686b04725b2478)) (s 43 (s 30 (s 58 (u 18 21 0x14418310c1041a2107014340d0402c26080f0a47a690e0ac121908824466915120566817a640c181a2e074211e3e41e) (u 17 21 0x74189202030c0a834241c221a0904100781442223d210e0482424224a2a0312920bc140c1034491ca20e9641e)) (u 21 21 0x2d41803a1d6d1010078600941a1da041690d065820074445d81e1691e81289832c1264a112fc1717e8a08d8569fa063241a2f48e45a41e)) (s 30 (s 58 (u 17 21 0x4c180e0769010385c2c1a221a0304100785442223d0304848445454102b03128a0bc1c0a1034481d278f0e41e) (u 18 20 0x13060243a2b03a54040d0b82c1a150d0a03c19108547a03130105c0514044541a158405e0302954727e1d0d41e)) (s 59 (u 18 21 0x4c18310e8dc2455010643003068f408250d0c444780f0947a03130905c251400c4a0d03360689d1c8d876551e0941e) (s 59 (u 19 20 0x108300f092d2020241a1c868700f0923d0e4120c844a817152280244a1081811188a03446472070ed371e01e001241e) (u 22 22 0xfb0600443a107092694040090c00cc1a1f50d03a414011110fe03c1f51e80cc4c1250490f05c43d1401b856015029060688351c8418768351e07d41e))))))))
end _IS219_2
set_option maxHeartbeats 140000000 in
private theorem tree68hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (q:0≤ -i+e)
 (y:0≤ 1-e)
 (K:0≤ H)
 (r:0≤ 1-i-H)
 (a0:0≤ a)
 (p:0≤ a-z)
 (h8:0≤ z)
 (J:0≤ 1-z)
 (a7:0≤ m)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (d4:0≤ -2*d+o)
 (A:0≤ 1+2*d-o)
 (U:0≤ -a-2*d+3*o+i)
 (V:0≤ g)
 (x:0≤ yy)
 (t:0≤ -l+2*s-o)
 (d0:0≤ k+3*i+T)
 (G:0≤ 1+4*T+π₀)
 (a8:0≤ -2*l+4*i+3*m)
 (c9:0≤ 2*a+2*i+4*R+m)
 (j:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (W:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a3:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c1:0≤ a-o-yy+R-g+zz)
 (E:0≤ -a+o+yy-R+g-zz)
 (b2:0≤ -xr+yr∨0≤ yr)
 (d8:0≤ yr-uu∨0≤ yr-zz)
 (D:0≤ 2+yy+v-g)
 (b3:0≤ 2+yy+v-g+zz)
 (b1:0≤ 2+yy+v-g+xr-yr+zz)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (h2:0≤ 11*k-16*s+4*a+8*d-2*z+40*i-4*b+8*yy+4*v)
 (c2:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (g3:0≤ 2-rA)
 (d5:0≤ yy+v-g+rA)
 (h3:0≤ 2-rB)
 (e6:0≤ yy+v-g+zz+rB)
 (e7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (rowX63:0≤ -d∨0≤ -1+d)
 (g2:0≤ -k+xr∨0≤ -2+k-xr)
 (d3:0≤ -4-yy+g+rA∨0≤ yy-g-rA)
 (h7:0≤ -4-xr+2*zz+rB∨0≤ xr-2*zz-rB)
 (b5:0≤ -1-d∨0≤ d)
 (old62:0≤ 2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug112:0≤ -(g-yy)+(-2)∨0≤ (g-yy)-(0))
 (plusaug116:0≤ -(R-T)+(0)∨0≤ (R-T)-(4))
 (plusaug117:0≤ -(R-T)+(4)∨0≤ (R-T)-(8))
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusnnI:0≤ i):
 0≤2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 10 (.leaf yy) (.branch 11 (.leaf R) (.leaf H))))) (.branch 18 (.branch 15 (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g))) (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀)))) (.branch 21 (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf uu))) (.branch 23 (.branch 22 (.leaf zz) (.leaf rA)) (.branch 24 (.leaf rB) (.leaf rC))))))
  _IS219_2._t
  _IS219_2._p
  ⟨⟨⟨⟨⟨q,⟨y,K⟩⟩,⟨⟨r,a0⟩,⟨p,h8⟩⟩⟩,⟨⟨⟨J,a7⟩,⟨c6,a9⟩⟩,⟨⟨d4,A⟩,⟨U,V⟩⟩⟩⟩,⟨⟨⟨⟨x,t⟩,⟨d0,G⟩⟩,⟨⟨a8,c9⟩,⟨j,n⟩⟩⟩,⟨⟨⟨S,Q⟩,⟨W,a3⟩⟩,⟨⟨c4,c1⟩,⟨E,b2⟩⟩⟩⟩⟩,⟨⟨⟨⟨d8,⟨D,b3⟩⟩,⟨⟨b1,d9⟩,⟨F,h2⟩⟩⟩,⟨⟨⟨c2,g3⟩,⟨d5,h3⟩⟩,⟨⟨e6,e7⟩,⟨rowX63,g2⟩⟩⟩⟩,⟨⟨⟨⟨d3,h7⟩,⟨b5,old62⟩⟩,⟨⟨plusadv12,plusaug112⟩,⟨plusaug116,plusaug117⟩⟩⟩,⟨⟨⟨plusaug14,plusaug2⟩,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug33⟩,⟨plusnnI,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v:=by
 have old62:=row_j r pr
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
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine tree68hb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - na nb nc nd ne nf ni;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - ex nc;omega
 ·clear * - ;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionHb68
section ProofsCompanionEa66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
namespace _IS219_3
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def c:=d (d (a (a v0 v12) v5) (m 2 v4)) v6
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 30 (b 15 (b 7 (b 3 (b 1 row68_6 (b 2 row68_27 row68_104)) (b 5 (b 4 row68_167 row68_7) (b 6 row68_9 row68_306))) (b 11 (b 9 (b 8 row68_8 row68_4) (b 10 row68_18 row68_5)) (b 13 (b 12 row68_115 row68_109) (b 14 row68_105 row68_2)))) (b 22 (b 18 (b 16 row68_3 (b 17 row68_33 row68_65)) (b 20 (b 19 row68_0 row68_35) (b 21 row68_1 row68_281))) (b 26 (b 24 (b 23 row68_342 row68_520) (b 25 row68_116 row68_190)) (b 28 (b 27 row68_224 row68_191) (b 29 row68_521 row68_129))))) (b 45 (b 37 (b 33 (b 31 row68_130 (b 32 row68_151 row68_307)) (b 35 (b 34 row68_226 row68_60) (b 36 row68_447 row68_448))) (b 41 (b 39 (b 38 row68_283 row68_124) (b 40 row68_524 row68_192)) (b 43 (b 42 row68_308 row68_610) (b 44 row68_142 row68_117)))) (b 53 (b 49 (b 47 (b 46 row68_615 row68_452) (b 48 row68_301 (l (A (L z0 (a (g v0) (g (n 2)))) (L z0 (d v0 z0)))))) (b 51 (b 50 row68_807 row68_267) (b 52 row68_12 row68_68))) (b 57 (b 55 (b 54 row68_78 row68_495) (b 56 (l (A (L z0 (d (g (n 4)) c)) (L z0 (d c (g (n 2)))))) (l (A (L z0 (d (g (n 2)) c)) (L z0 (d c z0)))))) (b 59 (b 58 (l (A (L z0 (d z0 c)) (L z0 (d c (n 2))))) (l (A (L z0 (d z0 (d (d (a (a v0 v10) v5) (m 2 v4)) v6))) (L z0 (d (d (d (a (a v0 v10) v5) (m 2 v4)) v6) (n 2)))))) (b 60 (l (A (L z0 (g v2)) (A (L z0 (d (n 4) (d (a v10 v2) v15))) (L z0 (d (d (a v10 v2) v15) (n 6)))))) (l (T (a (a (a (d (a (a (d (m 3 v0) (m 2 v2)) (m 1 v3)) (m 2 v4)) (m 1 v5)) (m 9 v7)) (m 1 v11)) (m 2 v13)) z0))))))))
def e:=u 17 15 0x91e040e4a05e402c08150489c403414170b0b08845041412080b03098108400
def f:=u 21 18 0x3648f0454669b83207d1281488832038f101a0130c8138607402e3a215789090c88450941a52a093a9020e880814402
def h:=u 19 19 0xb51e0603624064200bc04160162500c441488414100161f410340805c110b1da144642216824b5020620301402
def i:=u 21 17 0xdc4780d0361a0190060c41585803225035111108840c0400321f0070f0ec06c900348c214099089ac8101a402
def j:=u 13 7 0x21bb8cc85e6143071834c04
def k:=u 19 18 0x1da3c1c072b00c87c178382c01c4a0788899108182001c3e4006c9c0d34a140a4223e834ed023ba0207402
def o:=u 18 18 0x491e0e064781798058051281446111082040050f9a0341e0b87c2c7108a24141504124081f0129c00
def q:=u 17 14 0x58f08072042a0313848841040061d140d0a844ac1e42090703898116c00
def r:=u 16 14 0x1c78407418541c4c1c4230340c3234245c1e0c1a44120c0e1c08bc00
def t:=u 15 15 0x91e1035206410b081512262442107180d1817342ac8499068a093404
def w:=u 12 2 0x87686a
def x:=u 15 13 0x147840e44150a27203418649091a0f141a182c9048a046400
def y:=u 16 12 0x206a8064285808382034102e142a2424241a5412240c7404
def z:=u 14 13 0xc7841d08543130c4240d1c1e3068c165048c0e3023c00
def D:=u 14 12 0x31e10722150c4e40d1c1e3068c165048c0e3023c00
def E:=u 13 12 0x63c41d90e505e42c215189dc28a0d3041811404
def G:=u 15 8 0x40dd119902f082e1858907220a1c06
def H:=u 13 7 0x61b10d485841a30a1845412
def I:=u 12 2 0x86a834
def _p:IntSum67.Proof:=(s 42 (s 26 (s 23 (s 58 (s 44 (u 17 15 0x1d1e080e82058382a1d130e884e0341619080b84854341eda0d53058e8102404) (u 15 12 0x28f0a16082a144c288480d0619141e18355050a047400)) z) (s 58 (u 17 15 0x151e080e850542a261510940680c3218170d0a8283d341a360b11040a8106404) z)) (s 26 (s 23 (s 58 (s 44 (s 53 (u 17 15 0x1d1e080e8e06a102c1c150e89874421619080b84854341eda0d53058e8102404) (s 32 (s 50 (s 28 y (u 19 16 0x468f0101d2603214058058940f11010200143a140701f098a2110d41e68824050325a0207402)) (s 50 (s 28 t f) (s 54 (s 28 (u 15 16 0x18f021d3036186a30b021506260c421070a0d0c171c2a5848d0696091c0c) (u 20 16 0x704780b074e606c3f0643e0580844a0b4440704003c3a1f8380303417c26034242c41ea441216402)) (s 28 (s 43 (s 56 (u 16 15 0x447840708054844c4442283880341c32602e642a8424dc1a4414640a6404) (u 15 13 0x247840e181b10352056488420e301a2c32c8491079e0d1416)) (u 15 16 0x38f081b042b18543898710841c3034405c90a9a121c1e883430486052404)) (u 17 21 0xbc7810362819170a8bc4c0a222f1088080243a281c0c0d05860482e26150d091183d0c1a0a090302898082402))))) (s 28 (s 50 y (s 50 t (u 18 21 0x16c785019008585a1516c4c091116c4250100a43e180e05034150c0882e230a854244307a041a0d0481c0c1d0104402))) (s 50 (u 19 16 0x468f0101d2603214058058940f11010200143e120701f098a2110d41e68824050325a0207402) (s 50 f (u 18 21 0x16c785019008585a1516c4c091116c4220100443e180e05034150c0882e230a854244307a041a0d0481c0c1d0104402)))))) (u 13 15 0x31e10b0854626310a06882e615509183d41aa0a3032811400)) r) (s 58 (s 53 (u 17 15 0x151e080e8a06a282a15130a8840c3218170d0a8283d341a360b11040a8106404) (s 44 (u 17 16 0x2a3c041d060d40858282a15130a884d03416190e0b87854d424220f43068a8107404) (u 14 16 0x51e0858415144c510a03430c882e30aa424507ac1a505140c9021400))) r)) (s 23 (u 13 13 0xc78c2a713188503441730aa844c1ee0d3059819408) (u 14 14 0x51e3054d13144280d0c3220b8c2a908941ed068c165032408)))) (s 50 (s 57 (s 26 (u 13 12 0x63c21ca0c885462740d3850c1a60b3041811404) (s 26 (s 44 (u 15 14 0xa3c107280c8216082a144e406830c9a14242438345058a044404) (u 15 13 0x347820e4616182a344ec06870cba146424483c706a20a3408)) (s 44 (u 14 13 0xc7821cb06421608543139034b0a14223048c0e3023404) (s 23 (u 15 14 0xe3c107230b06150e273034305c70b0a143422183cd06a20a1c08) (s 32 (s 41 (s 43 (s 47 (u 17 15 0x91e040e47864502f2016100ac20541227100d0505c2c2c22116905048112400) (s 47 e (s 47 (u 18 17 0xa478281c9f864a8178205409138844210100243a500d0a82e2b0b14422b90506410490206400) (s 59 E (s 59 (u 16 15 0x247840762072e05e585810564052244230401c3a4428e41a640ce4088404) (u 16 15 0x2c78087628729064105e2c4210400c3a5834ac286422141a1c104c08a404)))))) (u 16 15 0x2c7818726064185608540c4e244210400c3a50349c285422141e4c086404)) (u 15 11 0x91e042c40524884410061d4034c8509078a084408)) (s 47 (u 20 19 0x7e4782c072d18642a05e0744a02446014441c4420e0400743eb60340a82e0ac2cd4428c44223841e7e408b240402402) (s 47 e (s 47 (u 17 18 0x1c8f09072f43278178488c144472211c100787c70343c171f0b0784ce422f20a3902108082402) (s 41 (s 27 k (s 49 (s 59 E (s 59 (u 15 13 0x147820ec41c8831405e30b0510861d103468511069a044404) (u 16 15 0x2c780876287290641062105e2c420c3a5834ac286422141a1c104c08a404))) (u 15 10 0x832106210bd014861e0836283830492060c04))) (s 27 k (u 18 18 0x3d1e0a072a0190405e281482448291081040030f82036640d2d42803098241a19040f408c10108402))))))))))) (s 26 D (s 26 x (s 32 q (s 27 (u 18 14 0x2b1e150720e1503c4e051180c441d10870361c0d19c1e67048ac080500b9c00) (u 19 18 0x5a3c1e072020a8051380a230a44204080050f80c1b1203401860210892a0f224120881c0d030720452400)))))) (s 50 (s 53 (u 13 11 0x31e20d486442a313a850c1a60b3039810c00) (s 26 I (s 26 (u 14 11 0x14784191054513a03430ca428909141a3059408) (s 32 (s 44 (s 54 H (s 55 (u 15 12 0x18f061bb233085810a8313881a3c28284450706080c08) (u 17 14 0x58f0806eb4362a19010a80c4e122104100187450342a1121048381c4c08))) (s 59 w (s 59 (s 58 (u 15 11 0x51e083a18582884410061d20346850908a20a3408) (s 56 (s 54 (u 13 5 0x870c3630a1838c14) (u 17 13 0x8478403b181d300d8e064242c21108a0802c3a401a410a068212408)) (u 19 13 0x84780c0ec481c0d03209858108841c1001e1d0a0340884405040b20448400))) (s 54 (u 16 12 0x2c780876186c28642c4210400c3a5834842864221c0e4c08) (s 55 (u 16 13 0x2c780876186e646610642c4210400c3a58349c2864221c104c08) (u 17 13 0x24783037481b100c8085812210410018744034221115048281c4408)))))) (s 23 (s 28 (u 20 18 0x8c4783ec66620640a44a044441e0400f43e0f038960342582e25c2c05426b44224b41a3641200c0e5040808402) (u 20 16 0x8c4783ec66620640a44a044440f038960342582e25c2c05426b44224b41a3641200c0e5040808402)) (s 54 (s 44 H (s 49 (s 47 h (s 47 o (s 47 (u 20 18 0x984786e064180629a05e0244a244467c442260401343e0c43ab60342682e26c2c9842811426dc422c840873c06) (s 59 w (s 59 (u 14 14 0x51e10764191062c1798585108c3a40d2428d06b408d013400) (u 16 12 0x2c780876186c286410622c420c3a5834842864221c0e4c08)))))) (s 47 h (s 47 o (s 47 (s 43 (u 15 15 0x111e1032605e40ac911a2212040287c80d0c171c2c284d108a2044c06) (s 27 i (u 19 19 0xa91e0983207062390bc441580a250144638884081000a1f03c3c1306d280d04c1709c2c808500b050e20402c00))) (s 27 i (s 41 (u 15 10 0x836106220bd014861e083628383068a09240c) (u 18 18 0x3d1e0a06c28190205e281482448291081040030f82036640d2342803098241219038f408190108402)))))))) (s 41 (s 49 (s 48 (s 28 (u 19 15 0x8d1e2323311064320c00b1281e22140401487c280e03e131442220824090382a0507402) (u 19 13 0x234788c8cc44190c83002c4a07888280e03e131442220824090382a0507402)) (s 55 (s 44 (u 14 6 0x41bb466218085850a141c) (s 59 w (s 59 (u 15 11 0x51e083b106e20c46160a210c3a2068d0a220a3408) (u 16 13 0x2c780876186e6466106410622c420c3a58349c2864221c104c08)))) (u 17 13 0x24783037481b100c8106204300910818744034221119048281c4408))) (s 55 (s 47 (u 20 20 0x834782706e9f46641064020622e05e07c4a01c441a4420f04007c3e0143cbb0340b82e0bc2cce428ca4227f40822c0603402) (s 47 (u 25 20 0x53223c19701ba24c0c53be85e05f225003711812b8885f204017ca1f224d0f08e006859a43208ee180acc0b8566858a624220ed6085fa102856680812b402) (s 47 G j))) (s 59 w (s 59 (u 17 16 0x1a3c041d920dda06c60320d10820800c3e301a030c8184c4422060c25048281c3408) (s 27 (u 19 15 0x471e0343b1d06ea50d88a190103101c4423884050f0781b0b834068447b0486e0403402) (u 19 16 0x148f0081d890377586c300c56014852210c43c1c06c580d01c1703c2c248241903932051fc04)))))) (s 44 (u 18 15 0x124786b198f8641c162005205128444208100143e780d224280308134121f0392408) (s 58 (u 21 16 0x81a3c1c01d39e8cc450640082c5301482589407c441c0200710fa280691442804e13039042068100f402) (s 55 (s 47 (u 15 13 0x247840e881b9032205e80a4910a01a082e185990a12041c06) (s 47 (u 17 15 0x91e040e8406e54362817900b040521221100d0505c2c2c820a0904048102c04) (s 47 G j))) (u 18 15 0xa4783c1ba806c58190a05205110a442141002c3e140d02c2641048240e290202402))))))))))) (s 57 (s 48 (s 26 (u 14 11 0x14782181054513a03490a141e7069c165039408) (s 26 (s 43 (s 55 (u 14 13 0x147841bb466415144e80d0c32d0a24245068c165051408) (s 53 (u 14 11 0x147881a8860415144e90a141e7069c165039408) (u 15 14 0xa3c206e80d4818102b1054289d80d0e196424683cd068e0b1408))) (s 23 (u 14 14 0x51e0856415144e80d082e30aa428909141e5068c125020c04) (u 14 16 0x51e24664181056415144e80d082e30aa428909141e90694125021404))) (u 14 11 0xc7871990642180854313903490a0c1e3038c08))) (s 53 (u 13 9 0xc7843941a90c085462770a1820c08) (s 32 (s 26 I (s 26 (s 44 (u 14 12 0x51e10728180858415144e4100c3a80d34289093408) (u 15 12 0x28f041c8c2c1054289c410061d20346850909220a3408)) (s 58 (u 15 12 0x38f021d183210603884410061d3034985050786083c08) (u 15 12 0x58f021d28322c42208030ea81a7c28683c3048e074c08)))) (s 26 I (s 26 (u 19 19 0x1c31e1983214860470a88f1382e2504c4466080670fb301a0a4308e851990900e105441e3c8348104b860409402) (s 23 (u 15 13 0x1c7820d501904301854389d00d0c171c2c28507079a0d1c08) (s 44 (s 58 (u 20 16 0x4647820074894666e064038580544a0a0400543e6e034034326e4281741e00c1a02c180940e46408) (u 13 11 0x31e10e906442c310a069c28a0f704981cc08)) (s 47 (u 20 17 0x68478e00643605e0a0580444a30442180400c43ec80340d82e0dc2cc2428084260a4206641e6840828c06) (s 47 e (s 47 (s 27 (u 16 19 0xf4788064805e0c4a14460c44844210400c3e6036d034202e242cd428841e1414f40864061402) (u 20 17 0x984787c0649a05e0244a244467c442260401343e0c036b60342982e29c2c8c428114265641e9840858c06)) (s 45 (s 46 (u 17 19 0x391e328cc505e2c2e1e168f0b0d4500a2508100287c143cb01a590a1683c4c1a060c1504148105404) (s 54 (u 20 20 0x3147817072b906c380640705e0705c1505a070580e45003c4a0244604c441c0400e43e0e43c174280ac260741a0740c09402) (s 55 j (s 58 (u 18 17 0xe478481d1106e98190405e10160144a241004c3e740d0c4280f098442039078441a390204404) (u 20 18 0x180742c06c460641e05e1b85c4085a1d0582545004444500402843e2e43c284260c41e1e418b840a1e40408402))))) (s 54 (s 27 (u 18 18 0x3d1e08072801b08064041780c4a051180c44211081040030f86036340d1d42805068f408050101402) (u 18 18 0x3d1e0a072a01b0a064101782448291081040030f82036640d2d42803098241a19040f408210108402)) (s 27 (u 17 15 0x411e140d8346810320c16810b014448221070e9406cc034e2142107ac8102402) (s 46 (s 59 w (s 59 (u 15 12 0x38f021d8c36085c10b4710861d2834885070786073c08) (u 16 13 0x2c7808761c662064105c14502c420c3a583484282c1e1c0e4c08))) (s 55 j (u 18 15 0x2478181ba606c1d1a0405e1c1700858091083c3c100d8403425048140e31028c404)))))))))))))))) (s 26 D (s 26 x (s 32 q (u 18 15 0xe478541c8e0640911814443910870400f0f870340f099e41e79048e4080900b4400))))))))
end _IS219_3
set_option maxHeartbeats 140000000 in
private theorem tree66ea {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0≤ i)
 (c3:0≤ b)
 (M:0≤ -i+e)
 (b1:0≤ 1-e)
 (n:0≤ H)
 (Q:0≤ 1-i-H)
 (j0:0≤ -H+e)
 (P:0≤ a)
 (h:0≤ a-z)
 (g0:0≤ z)
 (k2:0≤ 1-z)
 (e8:0≤ m)
 (a3:0≤ 2*o+4*g-m)
 (E:0≤ k+2*i-m)
 (K:0≤ -2*d+o)
 (a6:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (b6:0≤ g)
 (y:0≤ yy)
 (f:0≤ -l+2*s-o)
 (D:0≤ k+3*i+T)
 (v9:0≤ 1+4*R-e+π₀)
 (b9:0≤ 1+4*T+π₀)
 (d8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (G:0≤ -2*l+4*i+3*m)
 (b3:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (e6:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (t:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (a8:0≤ -k+2*a+4*R-4*H+2*xr)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (a7:0≤ l+2*a-o+4*R-2*g+2*yr)
 (C:0≤ -xr∨0≤ -yr)
 (S:0≤ 2-R-T+2*v)
 (c8:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (W:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (w0:0≤ 6*k-3*s+2*a+d+22*i-4*b+5*v)
 (j:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (c4:0≤ 2-rA)
 (h6:0≤ -R-T+2*v+rA)
 (U:0≤ 2-rD)
 (q1:0≤ -g∨0≤ -1+g)
 (t3:0≤ -4-R+T+rA∨0≤ R-T-rA)
 (c2:0≤ -a+z∨0≤ -2+a-z)
 (b8:0≤ -k-2*z∨0≤ -4+k+2*z)
 (u3:0≤ -2*k+xr+rD∨0≤ -4+2*k-xr-rD)
 (p9:0≤ -4+4*g-xr+rD∨0≤ -4*g+xr-rD)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug103:0≤ -(k)+(-2)∨0≤ (k)-(0))
 (plusaug110:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug49:0≤ rD)
 (plusaug98:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusintI:0≤ -i∨0≤ i-1)
 (pluspar13:0≤ (-4)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(-2))
 (pluspar14:0≤ (-2)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(0))
 (pluspar15:0≤ (0)-(k+T+o-2*d-z)∨0≤ (k+T+o-2*d-z)-(2))
 (pluspar20:0≤ (0)-(k+R+o-2*d-z)∨0≤ (k+R+o-2*d-z)-(2))
 (pluspar52:0≤ -s∨0≤ (4)-(R+s-g)∨0≤ (R+s-g)-(6)):
 0≤3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 11 (.branch 9 (.branch 8 (.leaf i) (.leaf b)) (.branch 10 (.leaf yy) (.leaf R))) (.branch 13 (.branch 12 (.leaf H) (.leaf T)) (.branch 14 (.leaf v) (.leaf w))))) (.branch 22 (.branch 18 (.branch 16 (.leaf g) (.branch 17 (.leaf e) (.leaf m))) (.branch 20 (.branch 19 (.leaf π₀) (.leaf xr)) (.branch 21 (.leaf yr) (.leaf uu)))) (.branch 26 (.branch 24 (.branch 23 (.leaf zz) (.leaf rA)) (.branch 25 (.leaf rB) (.leaf rC))) (.branch 28 (.branch 27 (.leaf rD) (.leaf rE)) (.branch 29 (.leaf rF) (.leaf rG))))))
  _IS219_3._t
  _IS219_3._p
  ⟨⟨⟨⟨⟨e5,⟨c3,M⟩⟩,⟨⟨b1,n⟩,⟨Q,j0⟩⟩⟩,⟨⟨⟨P,h⟩,⟨g0,k2⟩⟩,⟨⟨e8,a3⟩,⟨E,K⟩⟩⟩⟩,⟨⟨⟨a6,⟨q,b6⟩⟩,⟨⟨y,f⟩,⟨D,v9⟩⟩⟩,⟨⟨⟨b9,d8⟩,⟨G,b3⟩⟩,⟨⟨rowX63,e6⟩,⟨t,a8⟩⟩⟩⟩⟩,⟨⟨⟨⟨a4,⟨a7,C⟩⟩,⟨⟨S,c8⟩,⟨W,w0⟩⟩⟩,⟨⟨⟨j,c4⟩,⟨h6,U⟩⟩,⟨⟨q1,t3⟩,⟨c2,b8⟩⟩⟩⟩,⟨⟨⟨⟨u3,p9⟩,⟨plusadv12,plusaug103⟩⟩,⟨⟨plusaug110,plusaug2⟩,⟨plusaug26,plusaug49⟩⟩⟩,⟨⟨⟨plusaug98,plusintI⟩,⟨pluspar13,pluspar14⟩⟩,⟨⟨pluspar15,pluspar20⟩,⟨pluspar52,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66ea (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ea k l s a d o i b yy P R H T v):
 0≤3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine tree66ea (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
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
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf r32;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
 ·clear * - r32 na nb nc nd ne nf ey eu r47;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionEa66
