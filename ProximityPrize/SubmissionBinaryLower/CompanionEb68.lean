import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false

set_option linter.all false

open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
private theorem tree68eb_part0 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (c7:0≤ -8-4*yy+4*g-xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
  (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 row68_6 row68_11) (.branch 3 row68_25 (.branch 4 row68_7 row68_9))) (.branch 8 (.branch 6 row68_32 (.branch 7 row68_8 row68_17)) (.branch 9 row68_10 (.branch 10 row68_2 row68_3)))) (.branch 17 (.branch 14 (.branch 12 row68_33 (.branch 13 row68_0 row68_35)) (.branch 15 row68_1 (.branch 16 row68_20 row68_395))) (.branch 20 (.branch 18 row68_29 (.branch 19 row68_14 row68_24)) (.branch 21 row68_70 (.branch 22 row68_226 (.leaf (.le (.num 0) (.sub (.num 2) (.var 20))))))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 row68_45 (.branch 25 (.leaf (.le (.num 0) (.sub (.add (.sub (.neg (.num 8)) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18)))) row68_581)) (.branch 27 row68_54 (.branch 28 row68_570 row68_163))) (.branch 32 (.branch 30 row68_582 (.branch 31 row68_492 row68_61)) (.branch 33 row68_12 (.branch 34 row68_16 row68_31)))) (.branch 41 (.branch 38 (.branch 36 row68_367 (.branch 37 row68_503 row68_583)) (.branch 39 row68_331 (.branch 40 row68_102 row68_727))) (.branch 44 (.branch 42 row68_494 (.branch 43 row68_368 row68_89)) (.branch 45 row68_107 (.branch 46 row68_18 row68_728))))))
  (.step 41 (.step 38 (.sum 12 2 0x84cc42) (.step 38 (.sum 17 13 0x445c822d0c14a00981440321507088c83844121e080f038a8186406) (.step 38 (.sum 17 13 0x445c822d0c148a09904420a20190a83844641c22090f040781c6406) (.sum 17 13 0x445c822d0c148709904420a20190a83844641c22090f038a8186406)))) (.step 34 (.step 35 (.step 42 (.sum 17 13 0x445c822d0c15200881440321507088c83844121e080f038a8186406) (.sum 17 15 0x917108b480549a28161190089342c1a1511090b83c241236062f0289810bc04)) (.step 35 (.step 42 (.sum 17 13 0x445c822d0c15200881440321507088c83844121e080f038a8186406) (.step 37 (.step 28 (.step 36 (.sum 16 10 0x1054245028488038242c0c24241c140c240a6402) (.step 29 (.sum 16 12 0x245c845a304a58488044303a342a1c222412140c6406c400) (.sum 17 13 0x545ca22d0812a8088383a181c1f0a82844b41c2a0921030880c3402))) (.step 28 (.sum 14 4 0x215203830c2418) (.step 27 (.sum 16 13 0x245c845a34500846804420382036342c342a0c1e441c240c1c04) (.step 27 (.sum 17 16 0x122e2116900a934502c2320110407160369a160d0a888485c1e62061702958100c00) (.step 27 (.sum 17 14 0x88b9045a182540110288040381c1b190a83844641c1e0823030c80c3c02) (.sum 16 13 0x245c845a34500846804420382036342c342a0c1e441c240c1c04)))))) (.step 20 (.sum 12 2 0x84a828) (.sum 17 16 0x222e41168109500440620090c81860442a1014050988838141a120c0305858244c0c)))) (.step 42 (.sum 17 13 0x445c822d0c15200881440321507088c83844121e080f038a8186406) (.sum 17 16 0x322e6116840a8d4502c2360111a858942a0a1217078c824b41046060702858101c04)))) (.step 44 (.step 42 (.step 38 (.sum 12 2 0x84cc42) (.step 38 (.sum 17 13 0x445c822d0c15200981440321507088c83844121e080f038a8186406) (.step 38 (.step 43 (.sum 12 2 0x85684c) (.step 43 (.sum 15 9 0x285820ac414922844404858309120e2408) (.sum 17 13 0x545ca02b0815078a0804ca2210d10078587c2a0a112d070a8244406))) (.sum 13 4 0x42c2132880c0e)))) (.sum 15 9 0x285820a89142220242c18489070a062408)) (.step 42 (.step 35 (.sum 17 13 0x445c822d2616060a818469c2241108c8541c220e0f1104878186406) (.step 35 (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.sum 17 12 0x222e4116870b03054802718110c8541c22320e11048a8186406) (.step 39 (.sum 17 15 0x1117208b49858182a18138308d38448221190a838441c1e220915030c80c1c02) (.step 26 (.sum 17 15 0x1117208b48858182a04138308d50448221140d0c8541c220e0f11048c80c3c04) (.step 26 (.sum 17 15 0x1117208b49858182a0611a70890442301a190a838441c1e220915030c80c1c02) (.step 26 (.sum 17 15 0x11170d8b430540c232211208849834321507088383c44121e0715030c80c8404) (.sum 12 4 0xc5a84e834c02))))))) (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.sum 17 12 0x222e4116870b03054802718110c8541c22320e11048a8186406) (.step 39 (.sum 17 14 0x88b9045a4c2c0c150609c18469c2241108c8541c220e0f1104878186406) (.sum 17 14 0x88b9045a342c0c150609c18466c2241108c8541c220e0f1104878186406)))))) (.step 35 (.sum 17 14 0x48b8845a402a4d140b08cb84442214d0b0685444242e0f09048d8190408) (.step 35 (.step 36 (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.step 28 (.sum 12 3 0x844838c02) (.step 28 (.sum 14 4 0x215203830c2418) (.step 20 (.sum 17 12 0x222e4116870b1004e3022100e0c85430280e1119070a8186406) (.sum 20 18 0x3445cd045a0385803054d004e2203818432064303642a180280c42601c223641c0c41a18418064163b40c06406)))) (.step 39 (.sum 14 12 0x41524508138848211884490b0c24307940c9020c02) (.step 26 (.sum 14 12 0x41524504139848211944040d242c3090c1e9020c04) (.step 26 (.sum 14 12 0x41524502120846211203490b0c24307940c9020c02) (.step 26 (.sum 16 16 0x245c1054545048482046844224408034542c342a0c24241e2412540c24086404) (.sum 12 4 0xc5a84e834c02))))))) (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.step 20 (.sum 17 12 0x222e4116a009c38483022190a860501c22320e11048a8186406) (.sum 19 18 0xe22e7045ae009c0e12018220c43206860790a86014064260384479070320d0c4180682c4d049020606406)) (.step 39 (.sum 16 14 0x245c845a3450604e4048184678448442342c342a1c1e2412440c1c02) (.step 28 (.sum 12 3 0x844838c02) (.step 28 (.sum 14 4 0x215203830c2418) (.step 26 (.sum 16 14 0x245c845a3450204e204818466044844220384034342c342a1c1e2c04) (.step 26 (.sum 16 14 0x245c845a3450404818467844844220386034342c342a1c1e440c1c02) (.step 26 (.step 16 (.sum 17 13 0x445c5e2d0e120308ca8448221100e09068642a0c1007078a8183404) (.sum 17 18 0x88b8845a042406118e0890442181c200d02860642a061108080383c44180a0b19030480c6c04)) (.sum 12 4 0xc5a84e834c02)))))))))) (.step 16 (.step 28 (.sum 12 3 0x844838c02) (.step 28 (.sum 14 4 0x215203830c2418) (.step 36 (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.sum 17 12 0x222e41168d0b1004e0c23361108070642a0c100707838203c0c) (.step 39 (.sum 14 11 0x1054914104e2120846211242c3090c1e3032408) (.sum 14 11 0x1054914104e6120846710242c3090c1e3032408)))) (.sum 17 12 0x222e41168d09018466c22411088070642a0c100707838203c0c)))) (.step 39 (.sum 12 2 0x84ec42) (.step 39 (.sum 18 17 0xc45cc1168a854c013848460c1106c30490a82424340804c1e690606c16170496410450308408) (.step 39 (.sum 17 18 0x48b8845a502a2d141609c38465c22211084860b42c1a151109080403c1e420c09058d8190408) (.step 36 (.sum 14 10 0x615104e612144050f8c3030910209062408) (.sum 17 17 0x445c822d14138709018463422411082860642a061108080383c44180a0b0d04898182406))))))))))))
  ⟨⟨⟨⟨⟨N,a7⟩,⟨d7,⟨J,E⟩⟩⟩,⟨⟨a8,⟨d8,d3⟩⟩,⟨w,⟨e0,j⟩⟩⟩⟩,⟨⟨⟨y,⟨p,d0⟩⟩,⟨r,⟨C,F⟩⟩⟩,⟨⟨L,⟨B,c2⟩⟩,⟨a2,⟨h,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨c4,⟨c7,score62⟩⟩,⟨plusadv12,⟨plusadv14,plusaug0⟩⟩⟩,⟨⟨plusaug105,⟨plusaug107,plusaug14⟩⟩,⟨plusaug26,⟨plusaug29,plusaug30⟩⟩⟩⟩,⟨⟨⟨plusaug33,⟨plusaug86,plusaug92⟩⟩,⟨plusboost62,⟨plusboost63,pluscut3⟩⟩⟩,⟨⟨pluscut4,⟨pluscut8,plusparA⟩⟩,⟨plusparK,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree68eb_part1 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -yy)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
  (.branch 25 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_11 (.branch 2 row68_25 row68_7)) (.branch 4 row68_9 (.branch 5 row68_32 row68_8))) (.branch 9 (.branch 7 row68_17 (.branch 8 row68_13 row68_10)) (.branch 10 row68_2 (.branch 11 row68_3 row68_33)))) (.branch 18 (.branch 15 (.branch 13 row68_0 (.branch 14 row68_35 row68_1)) (.branch 16 row68_20 (.branch 17 row68_395 row68_19))) (.branch 21 (.branch 19 row68_81 (.branch 20 row68_29 row68_14)) (.branch 23 (.branch 22 row68_24 row68_70) (.branch 24 row68_226 (.leaf (.le (.num 0) (.sub (.num 2) (.var 20))))))))) (.branch 38 (.branch 31 (.branch 28 (.branch 26 row68_45 (.branch 27 row68_620 row68_621)) (.branch 29 (.leaf (.le (.num 0) (.add (.sub (.add (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18)))) (.branch 30 row68_581 row68_54))) (.branch 34 (.branch 32 row68_163 (.branch 33 row68_582 row68_492)) (.branch 36 (.branch 35 row68_61 row68_12) (.branch 37 row68_16 row68_235)))) (.branch 44 (.branch 41 (.branch 39 row68_367 (.branch 40 row68_503 row68_583)) (.branch 42 row68_331 (.branch 43 row68_102 row68_727))) (.branch 47 (.branch 45 (.leaf (.le (.num 0) (.sub (.var 18) (.neg (.num 4))))) (.branch 46 row68_368 row68_89)) (.branch 49 (.branch 48 row68_107 row68_214) (.branch 50 row68_18 row68_728))))))
  (.step 41 (.sum 12 2 0xc48852) (.step 42 (.sum 12 2 0xc48854) (.step 31 (.sum 12 3 0xc0083ec4a) (.step 45 (.step 41 (.sum 17 13 0x446482310c16a00a41446321707098c83844121e080f030a8146404) (.step 46 (.step 41 (.sum 12 2 0x85285c) (.step 30 (.step 47 (.sum 13 4 0x60651190a485e) (.step 38 (.sum 17 13 0x1c1e32020709888c83c0a2209190ba08913c4a0c260c16930bd0462) (.step 38 (.sum 17 15 0x7078c8081c2622320f0088824642e281e41122a894184c08290c16910bd0462) (.sum 17 14 0x88c90462342f0c16860a4184c6e2541120c85c1c260e0f1104878146404)))) (.step 30 (.step 47 (.sum 13 4 0x60651190a485e) (.step 38 (.sum 17 13 0x1c1e32020709888c83c0a2209190ba08913c4a0c260c16930bd0462) (.step 38 (.sum 17 15 0x7078c8081c260e0011190a81444123217180f208913c4a0c260c16930bd0462) (.sum 17 14 0x88c904624c2f0c16830993c4a82240c0f0c85c1c260e0f1104878146404)))) (.step 30 (.step 38 (.step 47 (.sum 13 4 0x60651190a485e) (.sum 17 13 0x1c1e32020709888c83c0a2209190ba08913c4a0c260c16930bd0462)) (.step 38 (.sum 17 15 0x7078c8081c2622320f0310804540a2209190b93079044846250613060b46c62) (.sum 17 15 0x11190d8c4305a0c262912a0890983c321707098383c441236060f028c8089c02))) (.sum 12 4 0xc0083c852c62))))) (.step 46 (.step 47 (.sum 15 9 0xc28480c90c2223245628b0417142f241c) (.sum 17 12 0x22324118870bc505c182d1912a0890642e0e131907088246404)) (.sum 17 13 0x4464802e0c16a08901446321707098c83844121e080f030a8146404)))) (.step 38 (.sum 17 14 0x48c88462402d4d158b098bc4a42244d0c0685c44282e0f09048d8150406) (.step 47 (.sum 15 9 0xc28480c90c0a05444648ac416942f241c) (.step 27 (.sum 14 3 0x203670e085a) (.step 38 (.step 30 (.step 46 (.sum 17 16 0x12322118940b8805a9a2b1613388948448b01e4d0c0685c44282e0f0904a080d0c02) (.step 42 (.sum 15 14 0xa32446220bc715a02a084c689480f0e181c2e183c5070a091c02) (.step 46 (.step 42 (.sum 16 14 0x1c1e34301c0024642412342e84487c4a184c60543456405c405e8462) (.step 39 (.sum 14 12 0x417105a915a054a13884cf11a43030a0c1e9018c00) (.sum 16 14 0x2464846234562054204e184c644a8448403c3430342e1c1e24122c02))) (.sum 15 14 0x60f1c3028c87008a091c2e40791121a25084c38ad017082f141c)))) (.step 30 (.sum 17 16 0x12322118900b534562c262f1290891603c9a180d0b888505c1e12093102a080c5c00) (.step 33 (.step 25 (.sum 14 6 0x303a0323031414810a460) (.step 30 (.step 39 (.sum 16 16 0xc28241e2406543024646402540a2412342e803c24468448204c484e5456105a) (.step 40 (.sum 17 15 0x1119148c430501c270613188950448301e190b8384c1c1e220915028c8084c02) (.step 18 (.step 46 (.sum 18 18 0x130a01c1e240d9240619039802407000446441048642e54109044897128184c0e138705cc11810462) (.step 31 (.sum 19 18 0x52321a4620e8ac301402c263044a50891000f8701e074301e85c190a1001205c1e3482421038c20308c02) (.sum 17 16 0x22322f18988c0384e0c263712a0890c042381f120f0c85c60240e0f0703848143402))) (.sum 20 18 0x1442805c1e50406074301602431c000a4641040a364120f42eb0042284487bc4a0584c2805007456b046028462)))) (.step 46 (.step 41 (.step 42 (.step 32 (.step 18 (.sum 17 16 0x60f0903900480c00223221048c85c204080214312810990052302f4118208c4241c) (.sum 18 15 0x1c1e18090dc0029190840a59048f42e241030042df128184ca0149405ec11828462)) (.step 39 (.sum 15 8 0x20b4a13a223204018509070a052406) (.step 18 (.sum 19 16 0x208c9011898230400521c09c061312e25300423085c600900e0f1241c3882419038420501c00) (.sum 19 15 0x41192023130460800a4381380c2625c4a60084610b8301201c1e2483871048a2050dc00)))) (.step 42 (.step 32 (.step 18 (.sum 17 16 0x60f0903900480c00223221048c85c204080214312810990052302f4118208c4241c) (.sum 18 15 0x1c1e18090dc0029190840a59048f42e241030042df128184ca0149405ec11828462)) (.step 39 (.sum 15 8 0x20b4a13a223204018509070a052406) (.sum 15 12 0x2850507860044084814e0f2020104c509de15102d3c62))) (.sum 12 4 0xc0083c854c62))) (.step 41 (.sum 12 2 0x85285c) (.sum 12 4 0xc0083c852c62))) (.step 42 (.step 46 (.step 22 (.sum 17 13 0x5464a2312017078ad40541a230f0c0f85c202c0a132d070a8244404) (.sum 19 18 0x923248462280b80d15a402a0084c0388c210e81a181342e10058110a8060f1441c0883439048120700c00)) (.sum 12 4 0xc0083c85cc10)) (.step 46 (.step 42 (.sum 14 13 0xc624171458915a8542131c4a20f243030a0c1e9019400) (.sum 12 4 0xc0083c854c62)) (.sum 12 4 0xc0083c85cc10)))))) (.step 39 (.sum 15 7 0x30a12030c22287101088270c10) (.step 22 (.sum 13 3 0x20d9059842) (.step 31 (.sum 12 3 0xc1883e842) (.step 41 (.sum 17 15 0x1119208c50052062308108507c243a2217080b02854441c0a0d09060182c4c0a) (.step 16 (.sum 19 17 0x144280b83ca00da5603160200e8601702052321040a1e85c280fbc0212844889894161303a2b28462) (.step 30 (.step 26 (.sum 18 16 0x211910c620c130fc4a81120803e3e0f040360c0d0c42e030a03c220d078a40a09018cc02) (.step 25 (.sum 18 18 0x210a01c1e810189c22400d0fc0e070004464f80c8540a190b9b41408109044883128184cf91810462) (.step 18 (.sum 17 18 0x28501c1e101b11018204080242232280c8b804140a32171c0f1a07d0448722506130c8c09462) (.sum 18 16 0x13078702004090c464380c91c023d029242e19061803c540f86042c1121544a121318462)))) (.step 42 (.step 26 (.sum 17 16 0x101b080d0405844640a150506898142c12221709060188d005482311107048740c16) (.sum 21 20 0x321400f0783080c0c034072070e00b007800604640e215071068b8814444122c2170c01083f8940384cc002a601188948383843a)) (.step 42 (.sum 14 10 0x30a1036308a40880f3042512984ea152462) (.sum 12 4 0xc0083c854c62)))))))))))) (.step 30 (.step 41 (.sum 16 13 0x1c1e343024642c0a2412342e1c4a184c80523456105e84623410) (.step 41 (.step 46 (.sum 12 2 0x85285c) (.step 46 (.step 42 (.sum 15 13 0x146488c46170e2b405410983118e181c2e183c5070a091410) (.step 42 (.sum 16 13 0x24648462405e285c34563054184c7c4a84483430342e1c1e2412) (.sum 16 13 0x24648462285c34564054184c84480c463430342e1c1e2412140c))) (.sum 15 13 0x146480b87158c29084c88903118e181c2e183c5070a091410))) (.sum 17 16 0x223241188e0b5445624291a13248950448441e510c0c85c3c28360f11049c80c8c02))) (.step 30 (.sum 17 15 0x919108c4805a9a2b1613178948448581e4d0c0685c44282e0f09048d8150406) (.step 41 (.sum 16 13 0x1c1e343024642c0a2412342e1c4a184c80523456105e84623410) (.step 30 (.sum 17 16 0x32323518840b4d4562c263312b0890b03c6a18250b828505c1e320923028880cb402) (.step 46 (.step 41 (.sum 12 2 0x85285c) (.sum 12 4 0xc0083c852c62)) (.step 46 (.step 42 (.sum 15 13 0x146488c46170e2b405410983118e181c2e183c5070a091410) (.step 42 (.sum 16 13 0x24648462405e285c34563054184c7c4a84483430342e1c1e2412) (.sum 12 4 0xc0083c854c62))) (.sum 12 4 0xc0083c85cc10)))))))))))))))
  ⟨⟨⟨⟨⟨a7,⟨d7,J⟩⟩,⟨E,⟨a8,d8⟩⟩⟩,⟨⟨d3,⟨V,w⟩⟩,⟨e0,⟨j,y⟩⟩⟩⟩,⟨⟨⟨p,⟨d0,r⟩⟩,⟨C,⟨F,G⟩⟩⟩,⟨⟨rowX63,⟨L,B⟩⟩,⟨⟨c2,a2⟩,⟨h,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨c4,⟨M,D⟩⟩,⟨c7,⟨score62,plusadv12⟩⟩⟩,⟨⟨plusaug0,⟨plusaug105,plusaug107⟩⟩,⟨⟨plusaug14,plusaug26⟩,⟨plusaug29,plusaug30⟩⟩⟩⟩,⟨⟨⟨plusaug33,⟨plusaug86,plusaug92⟩⟩,⟨plusboost62,⟨plusboost63,pluscut3⟩⟩⟩,⟨⟨pluscut4,⟨pluscut8,plusparA⟩⟩,⟨⟨plusparK,plusred⟩,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree68eb_part2 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 rcases plusred with plusred|plusred
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
    (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.var 3)))) (.branch 7 (.leaf (.le (.num 0) (.var 16))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))))) (.branch 14 (.branch 13 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 14))) (.mulL 2 (.var 15))) (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))) (.branch 15 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 16 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13))))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 20))))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4)))))) (.branch 20 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.sub (.var 7) (.num 1)))) (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7))))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.num 0))) (.le (.num 0) (.sub (.var 0) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 1))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1)))))))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 20)) (.num 4))))) (.branch 28 (.leaf (.le (.num 0) (.sub (.var 18) (.neg (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 18))) (.le (.num 0) (.sub (.var 18) (.num 0))))))) (.branch 31 (.branch 30 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 2))) (.le (.num 0) (.var 0))))) (.branch 32 (.leaf (.le (.num 0) (.neg (.var 14)))) (.branch 33 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.sub (.add (.add (.add (.sub (.add (.mulL 2 (.var 0)) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 4 (.var 6))) (.mulL 6 (.var 7))) (.mulL 4 (.var 8))) (.mulL 3 (.var 13))) (.num 0)))))))))
    (.step 30 (.step 28 (.step 24 (.sum 12 2 0x830c28) (.step 24 (.sum 17 13 0x444282200c0e200601426320f07068c82844121e080f030a8146404) (.step 24 (.step 29 (.sum 12 2 0x83a830) (.step 29 (.sum 15 9 0x283c207450d921a44264840307120a2406) (.sum 17 13 0x5442a01d080e078688030a2140d09878407c1e0a0d2d050a8244404))) (.sum 13 4 0x41e20c284cc0c)))) (.sum 15 9 0x283c207090d2213242018389050a052406)) (.step 28 (.step 22 (.sum 17 13 0x44428220260f06070182c9e15410a0c83c1c1a0e0b1104878146404) (.step 22 (.step 24 (.sum 12 2 0x830c28) (.step 24 (.sum 17 12 0x222141100707830388018190a8c83c1c1a320a11048a8146404) (.step 24 (.step 29 (.sum 12 2 0x83a830) (.step 29 (.sum 17 12 0x2221411007078503a181c190aa0850641e0e0d1905088246404) (.sum 17 12 0x22210e0f2007430382818190aa0850641e0e0d1905088246404))) (.step 17 (.sum 17 15 0x1110a0880883c181c040c03059542a821414088c83c1c1a0e0b11048c8083c02) (.step 17 (.sum 17 15 0x1110a0880983c181c060b27855042830111907838341c16220915028c8081c00) (.step 17 (.sum 17 15 0x11108d88030380c16230aa08509822320f07068382c44121e0615028c8088402) (.sum 12 4 0xc40830822c00))))))) (.step 24 (.sum 12 2 0x830c28) (.step 24 (.sum 17 12 0x222141100707830388018190a8c83c1c1a320a11048a8146404) (.step 24 (.sum 17 14 0x88850440341e0c0e07060182c6e15410a0c83c1c1a0e0b1104868206404) (.sum 17 14 0x88850440341e0c0e06060182c6e15410a0c83c1c1a0e0b1104878146404)))))) (.step 22 (.sum 17 14 0x48848440401c4d0d0b058bc2a42144d080683c441c2e0b09048d8150406) (.step 22 (.step 24 (.sum 12 2 0x830c28) (.step 24 (.step 12 (.sum 19 17 0x1044280881410f8701e08038800600a0b1f6151841e08838a0060160b0e4144882429038820302c00) (.step 18 (.sum 18 14 0x2910a8440c10f9403ca00c0182cdf0a890243d078601807059641221028dc00) (.sum 18 14 0x2910a8440410fa8030020b01c261c090f41e080600c1651050e412410284c00))) (.step 24 (.step 29 (.sum 12 2 0x83a830) (.step 29 (.step 25 (.sum 12 2 0x832c28) (.step 25 (.step 12 (.sum 18 16 0x2910a8440410f8c03a1d0d28032020b01c261d080f41e200600c1651050e412090380c00) (.sum 19 15 0x4d10a62202043e02078780e8661a4c0320205833080e60f040180282c95050da0909400)) (.step 25 (.sum 17 16 0x122121101807480389a1a580c8b058bc2a42144d080683c441c2e0b0904a080c5c00) (.step 23 (.sum 14 12 0x40e903890d2032a0b882cf09a4203070c169018c00) (.step 17 (.sum 16 14 0x2442844034342032202e182c642a842840223420341e1c1624122c02) (.step 17 (.sum 16 14 0x24428440403a3434402e182c7c2a842860223420341e1c1624121c00) (.step 17 (.step 12 (.sum 18 16 0x291094440410f8c03a1d0d0582c490aa84285008874203d078801817058e41209038ec02) (.sum 18 15 0xa44251101043e400e87434160b0e42aa10a140221d080f41e080605c1639048ac02)) (.sum 12 4 0xc40832822c00)))))))) (.step 17 (.sum 15 14 0xa21103c807470d0416342a88508088e101c1e182c5050a091c02) (.step 17 (.sum 17 16 0x1221200e9007134346018160b178548428b0114d080683c441c2e0b0904a080c5c00) (.step 17 (.step 12 (.sum 18 16 0x29109043e500e87434300c0582c490aa84285008874203d078801817058e41209038ec02) (.sum 18 15 0xa442410f9403a1d0d10030160b0e42aa10a140221d080f41e080605c1639048ac02)) (.sum 12 4 0x83a822c10c00)))))) (.step 23 (.step 17 (.sum 14 12 0x40e243440c182e20b1426408a4203070c169018c02) (.step 17 (.sum 14 12 0x40e243420b882c30aa0229080c1c305940a9018c00) (.step 17 (.sum 16 16 0x244210385434482e202c8428242680225420341e0c1c24162412540a24066402) (.sum 12 4 0xc40830822c00)))) (.step 12 (.step 18 (.sum 16 15 0x24428440843e1030302e082c8c2a84281024341e40180c164412140e0c00) (.step 29 (.sum 20 17 0xa44228440b043e1c03a280380582c7bc2a28428070240f41e1441c5801805c16364121640e5040605c00) (.step 29 (.sum 18 15 0xa442a1101043e300e94030160b03c2aa10a070243d078801817058e412090385c00) (.sum 17 15 0x11109887d003a24180e0b83058ac2a821419078c0301c163a090703848141c00)))) (.step 18 (.sum 18 14 0x2910a8440c10f9402e060b37c2aa10a090243d078601807059641221028dc00) (.step 17 (.sum 17 15 0x1910b0880403850181a0b1c8558428881240089283c241c360b19049080c9c02) (.step 17 (.sum 17 15 0x9109088080382c16030a908513024b0110d07888385c16120931028b810ac06) (.step 17 (.sum 18 14 0x291094440410f8582c390aa84281c09140223d078201817058e41241028ac02) (.sum 12 4 0xc40830822c00)))))))))) (.step 12 (.step 23 (.sum 15 13 0x443e607110d1817102c8840707100c1416282470406076406) (.sum 18 16 0x2110a0440710f81038340b8302c910aa0428310780c1c3806034163d0482c100f0382406)) (.step 23 (.step 24 (.sum 12 2 0x830c28) (.step 24 (.sum 16 13 0x24428440103c34348030182c1c2a3420341e1c16241234102c0a) (.step 24 (.sum 14 11 0x103890d083060b882c709a4203070c165042406) (.sum 14 11 0x103890d103060b882c709a4203070c16302a406)))) (.sum 17 14 0x88850440621f1a0b830590c2a82141907830301c163a090704078143400)))))))
    ⟨⟨⟨⟨⟨a7,d7⟩,⟨J,E⟩⟩,⟨⟨a8,d8⟩,⟨d3,V⟩⟩⟩,⟨⟨⟨w,e0⟩,⟨r,C⟩⟩,⟨⟨rowX63,L⟩,⟨B,⟨h,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨plusadv12,plusaug105⟩,⟨plusaug26,plusaug29⟩⟩,⟨⟨plusaug30,plusaug33⟩,⟨plusaug86,plusboost62⟩⟩⟩,⟨⟨⟨plusboost63,pluscut3⟩,⟨pluscut4,pluscut8⟩⟩,⟨⟨plusparA,plusparK⟩,⟨plusred,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact tree68eb_part1 a7 d7 J E a8 d8 d3 V w e0 j y p d0 r C F G rowX63 L B c2 a2 h Q c4 M D c7 score62 plusadv12 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree68eb_part3 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 rcases pluscut4 with pluscut4|pluscut4
 ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
  ·linarith only[plusaug29,plusboost62]
  ·linarith only[J,L,bad62,d3,d8,e0,h,plusaug26,plusboost62,pluscut4,plusyz,r,w]
  ·linarith only[J,L,bad62,d3,e0,h,plusaug26,plusaug29,plusboost62,pluscut4,plusyz,r,w]
  ·linarith only[J,L,bad62,d3,d8,e0,h,plusaug26,plusaug29,plusboost62,pluscut4,plusyz,r]
 ·exact tree68eb_part2 a7 d7 J E a8 d8 d3 V w e0 j y p d0 r C F G rowX63 L B c2 a2 h Q c4 M D c7 score62 plusadv12 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree68eb_part4 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 rcases plusaug30 with plusaug30|plusaug30
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 7 (.branch 6 (.leaf o) (.leaf z)) (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))))) (.branch 15 (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.branch 14 (.leaf v) (.leaf g)))) (.branch 18 (.branch 16 (.leaf e) (.branch 17 (.leaf m) (.leaf π₀))) (.branch 19 (.leaf xr) (.branch 20 (.leaf yr) (.leaf rA))))))
    (.branch 21 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.leaf (.le (.num 0) (.var 3)))) (.branch 8 (.leaf (.le (.num 0) (.var 16))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 13 (.leaf (.le (.num 0) (.var 9))) (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))))) (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 14))) (.mulL 2 (.var 15))) (.var 16))))))) (.branch 19 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 20 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))))))) (.branch 31 (.branch 26 (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 13)))))) (.branch 24 (.leaf (.le (.num 0) (.sub (.num 2) (.var 20)))) (.branch 25 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18))) (.le (.num 0) (.add (.sub (.mulL 4 (.var 9)) (.mulL 4 (.var 14))) (.var 18))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.mulL 3 (.var 9))) (.mulL 3 (.var 14))) (.var 18))) (.le (.num 0) (.add (.sub (.mulL 3 (.var 9)) (.mulL 3 (.var 14))) (.var 18)))))))) (.branch 28 (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.add (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 14))) (.var 18)))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.mulL 2 (.var 0)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.mulL 6 (.var 7))) (.mulL 2 (.var 13)))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.sub (.sub (.var 16) (.var 3)) (.var 15)) (.var 7)) (.num 0)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.sub (.sub (.var 16) (.var 3)) (.var 15)) (.var 7)) (.num 0)))))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 10) (.var 12))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 4))))))))) (.branch 36 (.branch 33 (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 14) (.var 9))) (.num 0))) (.le (.num 0) (.sub (.sub (.var 14) (.var 9)) (.num 2))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7))))) (.branch 34 (.leaf (.le (.num 0) (.neg (.var 8)))) (.branch 35 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 0)) (.num 0))) (.le (.num 0) (.sub (.var 0) (.num 2)))))))) (.branch 39 (.branch 37 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 18)) (.num 0))) (.le (.num 0) (.sub (.var 18) (.num 2))))) (.branch 38 (.leaf (.le (.num 0) (.sub (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 20)) (.num 4)))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 18))) (.le (.num 0) (.sub (.var 18) (.num 0))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))) (.branch 41 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.sub (.add (.add (.add (.sub (.add (.mulL 2 (.var 0)) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 4 (.var 6))) (.mulL 6 (.var 7))) (.mulL 4 (.var 8))) (.mulL 3 (.var 13))) (.num 0)))))))))
    (.step 38 (.sum 17 13 0x445282280c13208841440321607090c83844141e090f038a8186406) (.step 34 (.sum 17 14 0x48a4845040264d128b08884429a170d0b0884c5c1e120a1b0320810bc00) (.step 34 (.step 28 (.step 35 (.sum 16 16 0x24528450604cf44a704628448442a038f42e342c34262c1e841c2414c4087c04) (.sum 15 14 0xa294450389441184224442407070b8e160c1e28385050e023400)) (.step 29 (.step 28 (.sum 17 16 0x1229211410099344a2c222110ac071342e1a1611098b83c241462061702958100c00) (.step 35 (.sum 16 16 0x24528450604cf44a704628448442a03af42e342c34262c1e841c2414c4087c04) (.sum 15 14 0xa294450389441184224442407470b8e160c1e28385050e023400))) (.step 28 (.sum 17 16 0x1229211410099344a2c222110ac071342e1a1611098b83c241462061702958100c00) (.step 29 (.sum 17 16 0x1229211410099344a2c222110ac075342e1a1611098b83c241462061902948100c04) (.step 21 (.step 35 (.step 29 (.step 30 (.sum 16 14 0x2452845008468442303c603a342c302a1c2424146412740c64066402) (.sum 15 8 0x2098a11a220203c184c9070a062408)) (.sum 16 16 0x24528450604cf44a704628448442a03af42e342c34262c1e841c2414c4087c04)) (.step 30 (.sum 16 12 0x2452845058468442303c342c302a1c242414140c6406c400) (.sum 16 12 0x2452845008468442103c342c102a0c24441c2414340c2406))) (.step 28 (.sum 19 18 0x92293445006894161124221140381086c0d0b89a160802a0885017078220d0e4140482051030760212400) (.step 29 (.step 36 (.step 30 (.sum 16 14 0x2452845030488442303c583a342c1c2424145c126c0c140a74064c02) (.sum 17 12 0x2a2951140409144421a200e0f0f85814245a0e1505108184406)) (.step 35 (.sum 22 20 0x20114a004500d9128db0483ce1180c044801108c04360d90b8c002a1810a06dc260310780641c181068204140c10405b40c6d90200c402) (.step 25 (.sum 14 3 0x84870d2032) (.step 24 (.sum 17 16 0x22294114208840c40121b080c84060442c1015050a08838141a120c0305858284c0c) (.step 31 (.step 17 (.step 39 (.sum 18 17 0x9452d1143404e0f12880480e11a4442400e03c2e370b0442668089141c590509c121b041040a) (.sum 18 18 0x2514b4450d01383c4a2012038469110b403e400e03c2e370b0442668089141c590509c121b041040a)) (.step 39 (.sum 15 9 0xc50809c412041c0c2610445050e050c08) (.sum 15 10 0x628404e209100f841c0c2610445050e050c08))) (.sum 19 18 0xc22963c50c0884300f81c1c0e43606060590b07015074280384c590703a0d11414078205d0301e0502c08)))))) (.sum 17 14 0x68a5445010262312988841440401d200e1185c4c2c0a133507068284408)))))))) (.sum 17 16 0x3229611404098d44a2c2261109a85c942c0a1317078c828b41246060702858101c04))))
    ⟨⟨⟨⟨⟨N,a7⟩,⟨d7,⟨J,E⟩⟩⟩,⟨⟨a8,d8⟩,⟨d3,⟨V,w⟩⟩⟩⟩,⟨⟨⟨e0,y⟩,⟨p,⟨d0,r⟩⟩⟩,⟨⟨C,⟨G,rowX63⟩⟩,⟨L,⟨B,c2⟩⟩⟩⟩⟩,⟨⟨⟨⟨a2,h⟩,⟨Q,⟨M,D⟩⟩⟩,⟨⟨c7,score62⟩,⟨plusadv12,⟨plusadv14,plusaug105⟩⟩⟩⟩,⟨⟨⟨plusaug107,plusaug26⟩,⟨plusaug30,⟨plusaug33,plusaug86⟩⟩⟩,⟨⟨plusaug92,⟨pluscut3,pluscut8⟩⟩,⟨plusred,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact tree68eb_part3 a7 d7 J E a8 d8 d3 V w e0 j y p d0 r C F G rowX63 L B c2 a2 h Q c4 M D c7 score62 plusadv12 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusred plusyz bad62

set_option maxHeartbeats 14000000 in
private theorem tree68eb_part5 {k l s a d o z i b yy R H T v g e m π₀ xr yr rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z)
 (bad62:2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v<0) : False:=by
 rcases c7 with c7|c7
 ·exact tree68eb_part0 N a7 d7 J E a8 d8 d3 w e0 j y p d0 r C F L B c2 a2 h Q c4 c7 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusyz bad62
 ·exact tree68eb_part4 N a7 d7 J E a8 d8 d3 V w e0 j y p d0 r C F G rowX63 L B c2 a2 h Q c4 M D c7 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusred plusyz bad62

set_option maxHeartbeats 140000000 in
private theorem tree68eb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (N:0≤ i)
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (a8:0≤ -H+e)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (p:0≤ yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (C:0≤ 1+4*T+π₀)
 (F:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (G:0≤ 2*a+2*i+4*R+m)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (M:0≤ -4-4*yy+4*g-xr∨0≤ 4*yy-4*g+xr)
 (D:0≤ -4-3*yy+3*g-xr∨0≤ 3*yy-3*g+xr)
 (c7:0≤ -8-4*yy+4*g-xr∨0≤ 4+4*yy-4*g+xr)
 (score62:0≤ 2*k-s+a-d+o+6*i+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug105:0≤ -(R-T)+(2)∨0≤ (R-T)-(4))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug86:0≤ -(k)+(0)∨0≤ (k)-(2))
 (plusaug92:0≤ -(xr)+(0)∨0≤ (xr)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut3:0≤ (0)-(R-1*T+rA)∨0≤ (R-1*T+rA)-(4))
 (pluscut4:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut8:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusred:0≤ -g∨0≤ -yy)
 (plusyz:0≤ z):
 0≤2*k+2*a-2*d+1*o+4*z+6*i-4*b+3*v:=by
 by_contra! bad62
 rcases pluscut3 with pluscut3|pluscut3
 ·exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
    (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
    (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))) (.leaf (.le (.num 0) (.var 11))))) (.branch 4 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.var 16)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17)))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.branch 11 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.mulL 2 (.var 13))) (.var 22)))) (.branch 14 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.sub (.var 7) (.num 1))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 17)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 17)) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 17)) (.mulL 2 (.var 16))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 1))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1)))))))))) (.branch 21 (.branch 19 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 16))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.num 1))))))) (.branch 20 (.leaf (.le (.num 0) (.sub (.num 0) (.add (.sub (.var 10) (.mulL 1 (.var 12))) (.var 22))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 18))) (.le (.num 0) (.sub (.var 18) (.num 0))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 2))) (.le (.num 0) (.var 0))))) (.branch 24 (.leaf (.le (.num 0) (.var 6))) (.leaf (.lt (.add (.sub (.add (.add (.add (.sub (.add (.mulL 2 (.var 0)) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 4 (.var 6))) (.mulL 6 (.var 7))) (.mulL 4 (.var 8))) (.mulL 3 (.var 13))) (.num 0))))))))
    (.step 15 (.sum 16 11 0x1c12140024302c0a1408240e801e3426842e3418440c) (.step 18 (.sum 12 2 0xc1c824) (.step 17 (.sum 12 2 0xc1c822) (.step 18 (.sum 16 11 0x2430842e34268024101e34181c12240e440c2c0a1408) (.step 17 (.sum 16 11 0x1c1224302c0a1408240e101e80223426842e3418440c) (.step 20 (.sum 16 13 0x2430842e30283426841c34181c14240e5c0c5c0a140864041400) (.step 22 (.step 17 (.step 21 (.sum 12 2 0x82282a) (.step 21 (.step 16 (.sum 14 9 0x82c20a9028208101e3058c109018c02) (.step 18 (.step 16 (.sum 14 10 0x40b102860910222080c163040c0c9019402) (.sum 14 10 0x40b082a40a08242080c163040c0c9018c02)) (.sum 13 4 0x4162092834c0a))) (.sum 16 11 0x1c1224302c0a240e841c101e10223426802a3418440c))) (.sum 13 4 0x605506904482c)) (.step 18 (.sum 16 11 0x2430842e402c34261824901e841c34181c12240e1408) (.sum 16 11 0x2430842e282c34261824601e841c34181c12240e1408)))))))))
    ⟨⟨⟨⟨N,⟨a7,J⟩⟩,⟨E,⟨d8,d3⟩⟩⟩,⟨⟨w,⟨e0,d4⟩⟩,⟨G,⟨L,B⟩⟩⟩⟩,⟨⟨⟨t,⟨plusaug26,plusaug29⟩⟩,⟨plusaug30,⟨plusaug33,plusboost62⟩⟩⟩,⟨⟨plusboost63,⟨pluscut3,pluscut8⟩⟩,⟨⟨plusparA,plusparK⟩,⟨plusyz,bad62⟩⟩⟩⟩⟩
    (by decide +kernel)
 ·exact tree68eb_part5 N a7 d7 J E a8 d8 d3 V w e0 j y p d0 r C F G rowX63 L B c2 a2 h Q c4 M D c7 score62 plusadv12 plusadv14 plusaug0 plusaug105 plusaug107 plusaug14 plusaug26 plusaug29 plusaug30 plusaug33 plusaug86 plusaug92 plusboost62 plusboost63 pluscut3 pluscut4 pluscut8 plusparA plusparK plusred plusyz bad62

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r68eb (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤2*k+2*a-2*d+1*o+4*(a%2)+6*i-4*b+3*v:=by
 have score62:=row62g r pr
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine tree68eb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r21 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r32;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - red;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
