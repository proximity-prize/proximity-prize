import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CompanionHaX64
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree69pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (I:0≤ -i+e)
 (w:0≤ H)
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
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (D:0≤ -1-d∨0≤ d)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusbs:0≤ i-b)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparK2:0≤ -k∨0≤ k-2)
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d):
 0≤4*k+1*s+1*a-5*d+9*o-1*z+17*i-1*b+9*H-9*T+9*v:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 13 (.leaf (.le (.num 0) (.var 14))) (.branch 14 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5))))))) (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 22)))) (.branch 29 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 22))))))))) (.branch 35 (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.var 14) (.num 1))))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 34 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16)))))))) (.branch 38 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.branch 37 (.leaf (.le (.num 0) (.sub (.var 7) (.var 8)))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.add (.var 0) (.num 1))) (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 3))) (.le (.num 0) (.var 10))))))))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.sub (.var 0) (.num 2))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4)))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.add (.mulL 4 (.var 0)) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 5 (.var 4))) (.mulL 9 (.var 5))) (.mulL 1 (.var 6))) (.mulL 17 (.var 7))) (.mulL 1 (.var 8))) (.mulL 9 (.var 11))) (.mulL 9 (.var 12))) (.mulL 9 (.var 13))) (.num 0)))))))))
  (.step 22 (.step 30 (.step 31 (.step 28 (.sum 14 6 0x80e0c023019c14305883e) (.step 23 (.step 38 (.step 29 (.sum 23 17 0x15bc2a88e86856f0703ae1306840656e8304c104a2381d05545056e05807b0c81b6042fd43074405c1411000c2214d3404) (.sum 17 18 0xd854b838ba0117071a831103c481d250d8184814506816030c8d8509c16060f5c0f970981c10)) (.sum 18 15 0x142a050703c26090617400091403414080b07416090792430240b824482e1320404)) (.step 29 (.sum 23 16 0x52c8554490d0eda0e0ca4183748254480e88c60705dc2412c8a00a10c80220406a41ea8c8614b00b823224546404) (.step 38 (.sum 17 18 0xd854b838ba0117071a831103c481d250d8184814506816030c8d8509c16060f5c0f970981c10) (.sum 16 15 0xc2a0c1c1418703a84007436145054147416141e2430102e1448404c9404))))) (.step 31 (.step 29 (.step 23 (.sum 23 17 0x15bc2a88e86856f0703ae1306840656e8304c104a2381d05545056e05807b0c81b6042fd43074405c1411000c2214d3404) (.sum 23 16 0x52c8554490d0eda0e0ca4183748254480e88c60705dc2412c8a00a10c80220406a41ea8c8614b00b823224546404)) (.sum 21 16 0x262150e50704c8313203a9921b07303813848224504c0160110c8988511c4160f20f3280f83489002404)) (.step 29 (.step 23 (.sum 23 17 0x15bc2a88e86856f0703ae1306840656e8304c104a2381d05545056e05807b0c81b6042fd43074405c1411000c2214d3404) (.sum 23 16 0x52c8554490d0eda0e0ca4183748254480e88c60705dc2412c8a00a10c80220406a41ea8c8614b00b823224546404)) (.step 34 (.sum 16 14 0xc2a0c1c903a943614506414102c0c288416141e103e384414487404) (.sum 17 16 0x421505070480ce03c901d490d8784824507a0a400b1085144161204400f84884a844))))) (.step 35 (.step 23 (.sum 18 17 0xc2a03070442605062203c05000c40c09140141a09050102c1d058240a490c0902e09120c410) (.step 28 (.sum 23 16 0x23a8556000e05f20e21c03c11d81c0bf0901e2284544140208649690581620421c43047405c8f11000e221258046) (.sum 20 15 0x2d42a388382d41c50418b403c1e40c02c0e1445003c3250c1610c1eb44305a02e0d4481bc10))) (.sum 19 12 0x2780c1104a1c1e00c000f8a0bf0681219124160b83d0f0c21c2303c48))) (.step 29 (.step 23 (.step 39 (.step 17 (.sum 17 17 0xc026a1a150481044d03a06000b03018402450120d240b09850240a921809122f09c3c10) (.sum 19 17 0x24024c8683904808112603a0d8180508032280641a36058370a0120f0440a6c8601912238270ac10)) (.step 35 (.step 17 (.step 37 (.sum 12 2 0xc4284a) (.step 37 (.sum 18 17 0x4c024f0d0542612089383a1308034500d0688c140d028b430280b878460c128804ebd0109410) (.step 37 (.sum 20 17 0x18c024e43410426188224e03a18c200c4500c41a0c40a4e4302002e060460c4481284a0f04eac40431410) (.step 37 (.sum 14 8 0x3098c0c40b9440811904a9010c10) (.step 37 (.sum 21 17 0x314024e21a0cb098620449c03a18a10061140308341840a4e2181940b8ac08c184480942507813b4480862410) (.step 37 (.sum 13 4 0x6065101094c10) (.sum 12 2 0x84684a))))))) (.sum 21 17 0x2b4023421a0a90982b0446803a0ae100411402083410408342181500b806880104421702305013a7080856410)) (.sum 16 14 0x6c340c261406683a2c001450141a6c141408102e48461448484eb404))) (.sum 23 16 0x52c8554490d0eda0e0ca4183748254480e88c60705dc2412c8a00a10c80220406a41ea8c8614b00b823224546404)) (.step 37 (.sum 12 2 0xc4284a) (.step 37 (.step 38 (.step 17 (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 16 12 0xa0380c02142608220c207c142c16202e5c40604644041410) (.sum 21 16 0x17e155440e05f8388703a43a1b03d142ca828044327720b02d020be05c5f03e5ba2001d1097c08c87404)) (.sum 18 15 0x2e03849019203a490d83c0c09140241ab5050902c130a1b416090212046081283c10)))) (.step 35 (.step 34 (.sum 18 16 0x50081022800ea043605080445011069341475058440a110c1084410128284c910102410) (.step 30 (.sum 17 17 0x16038720138089e079b03ada1b3908068a0341aa8162b0a2282c341ed4223811860941c10) (.sum 16 16 0x50382c022822d83c483a4c36140c2c201c501c1a5c161c1e943010461c486410))) (.sum 18 14 0x740e2d03ab50d8545065068f02c050c87c2871058441e7811834480a130f404))) (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 17 12 0x801c05008484c0822061031050882c402e4a202811908082410) (.sum 21 16 0x17e155440e05f8388703a43a1b03d142ca828044327720b02d020be05c5f03e5ba2001d1097c08c87404)) (.sum 18 15 0x2e03849019203a490d83c0c09140241ab5050902c130a1b416090212046081283c10)))) (.step 35 (.step 34 (.sum 18 16 0x50080822880ea243603080445011069441479058440a090c1084410128284c910102410) (.sum 14 6 0x500882230814408112046)) (.sum 18 14 0x740e2d03ab50d8545065068f02c050c87c2871058441e7811834480a130f404)))) (.step 17 (.sum 17 16 0x6010208a0074ec00821b0308048a0241a4e0a3b0584814243012241c13248081410) (.sum 18 16 0x50080822880e9d400890d80c2011140441a51051e41611028243011120e04c910102410))) (.step 37 (.step 17 (.step 28 (.sum 14 5 0x20387050c16310084a) (.step 35 (.step 34 (.sum 17 16 0x6010208a00740c00821b0308048a0241a4e0a3b0584814243038220912248081410) (.step 30 (.sum 16 17 0xb03874027022a83cd83adc3674201c501c1ac02c64288c161c1ee04440461c48184a) (.sum 16 16 0x50382c022822d83c483a4c36140c2c201c501c1a5c161c1e943010461c486410))) (.sum 19 14 0x401c354001581819140320d1b02c1b85041058320f36430d808c1912188250ac10))) (.step 34 (.sum 18 16 0x50080822880e81400890d80c2011140441a51051e416110282430381104448910102410) (.sum 19 16 0x6c8046c088da10064500c83415050d8160dc282682c09078220536430c308819121a0250ac10))) (.step 37 (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 30 (.step 35 (.step 23 (.sum 14 8 0x3098c0c40b9440811904a9010c10) (.sum 21 16 0x2fa1517d0721c0750e4360f2283430501086533c160b2042f80b97c07cc5c40072215f0119510950e404)) (.sum 17 14 0x210707c061c1e120e8986c0c50060d3d05080582428420b03021008c0c48)) (.sum 21 13 0x11703c8b81d45d0d8e98181f45014a0d28105001864ef4160f6040791205209474c10)))) (.sum 19 13 0x54038e1075c30d91a060cc5041834050ca360b0bc1e158908212b860223410)) (.step 37 (.step 17 (.step 38 (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 15 9 0x4038184cd050a0b102e288081184252404) (.sum 21 16 0x17e155440e05f8388703a43a1b03d142ca828044327720b02d020be05c5f03e5ba2001d1097c08c87404)) (.sum 19 14 0x2101c1740624074490d812280241a78828240b0261420416048104811812240384a)))) (.step 34 (.sum 17 16 0x6010208a00740c00821b0308048a0241a4e0a3b0584814243038220912248081410) (.step 35 (.step 30 (.sum 17 17 0x16038720138089e079b03ada1b3908068a0341aa8162b0a2282c341ee022381186890184a) (.sum 16 16 0x50382c022822d83c483a4c36140c2c201c501c1a5c161c1e943010461c486410)) (.sum 18 14 0x740e2d03ab50d8545065068f02c050c87c2871058441e7811834480a130f404)))) (.sum 17 16 0x6010208a0074ec00821b0308048a0241a4e0a3b0584814243012241c13248081410)) (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 15 9 0x4038184cd050a0b102e288081184252404) (.sum 21 16 0x17e155440e05f8388703a43a1b03d142ca828044327720b02d020be05c5f03e5ba2001d1097c08c87404)) (.sum 19 14 0x2101c1740624074490d812280241a78828240b0261420416048104811812240384a)))) (.step 35 (.step 34 (.sum 18 16 0x50080822880e81400890d80c2011140441a51051e416110282430381104448910102410) (.sum 14 6 0x500882230814408112046)) (.sum 21 14 0x25b071c203a232007090d8648a0dc41a488160230c89185118c1614e0f48811842890a0404)))) (.step 37 (.sum 13 4 0x6065101094c10) (.step 28 (.sum 18 15 0x2603841019203a490d83c0c09140241a9d050902c130a19416090202448481283c10) (.sum 21 14 0x25b071c203a232007090d8648a0dc41a488160230c89185118c1614e0f08512244094a0404))))))))))
  ⟨⟨⟨⟨⟨a6,I⟩,⟨w,⟨P,h4⟩⟩⟩,⟨⟨h8,b0⟩,⟨b3,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,h⟩,⟨Q,⟨c4,M⟩⟩⟩,⟨⟨h6,b7⟩,⟨rowX63,⟨b9,N⟩⟩⟩⟩⟩,⟨⟨⟨⟨f1,B⟩,⟨d6,⟨p,j⟩⟩⟩,⟨⟨e4,L⟩,⟨a9,⟨D,a2⟩⟩⟩⟩,⟨⟨⟨a0,plusaug2⟩,⟨plusaug26,⟨plusaug29,plusaug37⟩⟩⟩,⟨⟨plusaug55,⟨plusbs,plusone62⟩⟩,⟨plusparK2,⟨pluspbc8,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤4*k+1*s+1*a-5*d+9*o-1*(a%2)+17*i-1*b+9*H-9*T+9*v:=by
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
 refine tree69pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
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
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r3;omega
 ·clear * - r40;omega
 ·clear * - r32;omega
 ·exact Or.inr (r64pb r pr)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
