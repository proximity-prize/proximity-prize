import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false


section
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
end

section
set_option linter.all false

open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67EbFlat {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (a5:0≤ -g∨0≤ -yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (e1:0≤ a-o+2*R-T-2*g+uu)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (u:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (old62:0≤ 2*k-s+a+d-z+7*i+yy+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug104:0≤ -(R-T)+(0)∨0≤ (R-T)-(2))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug18:0≤ -2*a-4*R-2*yr-l+o+2*g)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug57:0≤ -(R)+(1)∨0≤ (R)-(2))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(R-T-rA)∨0≤ (R-T-rA)-(0))
 (pluscut1:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (pluscut10:0≤ (0)-(2*g-1*uu)∨0≤ (2*g-1*uu)-(2))
 (pluscut12:0≤ (0)-(v)∨0≤ (v)-(1))
 (pluscut15:0≤ (0)-(R-T-rA)∨0≤ (R-T-rA)-(4))
 (pluscut16:0≤ (-1)-(v)∨0≤ (v)-(0))
 (pluscut19:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut20:0≤ (0)-(yr)∨0≤ (yr)-(4))
 (pluscut25:0≤ (-4)-(yy-1*g+yr)∨0≤ (yy-1*g+yr)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusyz:0≤ z):
 0≤14*k-9*l+12*s+10*a+8*d-11*o+24*z+24*i-12*b+12*H+12*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 row68_11 row68_25) (.branch 3 row68_7 row68_9)) (.branch 6 (.branch 5 row68_8 row68_17) (.branch 7 row68_13 row68_10))) (.branch 12 (.branch 10 (.branch 9 row68_2 row68_3) (.branch 11 row68_33 row68_26)) (.branch 14 (.branch 13 row68_59 row68_0) (.branch 15 row68_79 (.branch 16 row68_35 row68_1))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 row68_36 row68_20) (.branch 20 row68_15 row68_19)) (.branch 23 (.branch 22 row68_123 row68_95) (.branch 24 row68_81 row68_29))) (.branch 29 (.branch 27 (.branch 26 row68_14 row68_24) (.branch 28 row68_22 row68_40)) (.branch 31 (.branch 30 row68_70 row68_226) (.branch 32 row68_60 (.branch 33 row68_447 row68_283)))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 row68_180 row68_396) (.branch 37 row68_45 row68_618)) (.branch 40 (.branch 39 row68_652 row68_54) (.branch 41 row68_570 row68_712))) (.branch 46 (.branch 44 (.branch 43 row68_492 row68_61) (.branch 45 (.leaf (.le (.num 0) (.add (.add (.sub (.sub (.sub (.mulL (-2) (.var 3)) (.mulL 4 (.var 10))) (.mulL 2 (.var 19))) (.var 1)) (.var 5)) (.mulL 2 (.var 14))))) row68_164)) (.branch 48 (.branch 47 row68_12 row68_16) (.branch 49 row68_367 (.branch 50 row68_430 row68_198))))) (.branch 60 (.branch 55 (.branch 53 (.branch 52 row68_493 row68_571) (.branch 54 row68_112 row68_331)) (.branch 57 (.branch 56 row68_572 row68_368) (.branch 58 row68_713 (.branch 59 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 13))) (.le (.num 0) (.sub (.var 13) (.num 1))))) row68_714)))) (.branch 64 (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 13))) (.le (.num 0) (.sub (.var 13) (.num 0))))) row68_494) (.branch 63 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 19))) (.le (.num 0) (.sub (.var 19) (.num 4))))) row68_573)) (.branch 66 (.branch 65 row68_495 row68_89) (.branch 67 row68_107 (.branch 68 row68_18 (.leaf (.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mulL 14 (.var 0)) (.mulL 9 (.var 1))) (.mulL 12 (.var 2))) (.mulL 10 (.var 3))) (.mulL 8 (.var 4))) (.mulL 11 (.var 5))) (.mulL 24 (.var 6))) (.mulL 24 (.var 7))) (.mulL 12 (.var 8))) (.mulL 12 (.var 11))) (.mulL 12 (.var 13))) (.num 0))))))))))
  (.step 55 (.step 62 (.step 66 (.step 56 (.step 57 (.step 52 (.step 22 (.sum 17 18 0x248083430122203220983c143852050c0b068782412422e19178a0d0206e3038041c9890ca40e) (.step 22 (.sum 17 19 0x49010686024440644130782870a40a120c140b0687824122a0d21170c8bc206e3038041c9890ca40e) (.sum 17 19 0x49010686074442a0b03220983c1438520509060a058343c120921170c8bc706e3038041c9890ca40e))) (.sum 19 17 0x3c40437888070f82a442d41e05870bf02982041e43c1f824c9171ca2f3e868370dc0a1cbce432fc0e)) (.sum 19 17 0x3c404b4888070f82a442d41e5f814f10d8f21e1e412438ad03171ca2f5a06e780e5e72197e070ec14)) (.step 45 (.sum 13 5 0x14006054169108c0e) (.step 45 (.step 36 (.sum 14 5 0x2048302185a3170c14) (.step 50 (.step 65 (.sum 14 6 0x30a245c81910822210c0e) (.step 65 (.sum 15 13 0x1432880c9058a1a0c2610b47171038207c1104a210e070c14) (.sum 21 16 0x20a143910104a88803c3e09a440781214b83c05c4212a1e08816b888b8dd45e5d0320941bbce1044140e))) (.sum 14 8 0x30ca40650294088191070621140e))) (.sum 15 11 0x50ca2031434184c515902d145c40e081f14421c0e)))) (.step 23 (.step 64 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 22 18 0x470a0fc4041f911011c0c0380b81143e0552202a43439d078b64181f90f00d4123681b07e06e1501f2190808f52180d440) (.step 54 (.step 65 (.sum 12 2 0x86c882) (.step 65 (.step 36 (.sum 14 5 0x204870488802208c14) (.step 50 (.sum 23 17 0x1f840402a88811905804e1f02a4880468682d0120c660f010c4202a8787951783103201506e08c0f8dd82005684144c486) (.sum 19 16 0x78808791100e1f054880a090b5078b6051e43c1a824e5179e0321e06e5b10464213ce4316c0e))) (.sum 21 12 0x3f20202b220b483c04c4203a0c061048fc8bc3386c788404d22081188004414))) (.sum 16 18 0x64043444202e0c8814341c1e140a242614083418343c1412645e706c306e207ca080c486)))) (.step 63 (.sum 18 17 0x1e4043d1101c3e0b2207c34790785c083d0f05c123d068cc563d171b45e3c1b8f07e32213dc86) (.step 22 (.sum 17 18 0x1880864440e06052206868c41e0e05110218058643c22091515988bc606e303e60201c1098486) (.step 22 (.step 45 (.sum 12 3 0xc0085a880) (.step 45 (.sum 16 19 0x142864043444140c14160c882c34741e802c343c841a405a645e306e507c80807084c4862414) (.sum 17 18 0xc80834440644170d1483c241880160d0f10825b05a322f0c1bb60f9007e30401c211890c6414))) (.sum 17 18 0xc808f4440a064505819104c344a0f050298058343c320919179e0dc907c40401c211890c4414))))) (.step 36 (.step 45 (.sum 14 6 0x30020483021c122168c14) (.step 45 (.sum 14 5 0x2048302185a3170c14) (.step 22 (.sum 18 17 0x64040d1100c88070d2804819078e408180b0343c89048305a19178306e0c1f0708431218c414) (.step 22 (.sum 17 18 0xc80834440644130d38090941e4204300b06879c412620d24168c8bc306e483e1c211890cc414) (.sum 18 17 0x64047d1100c88230d0c048350788418700b0343c5104ad05a19179f06e441f0708431218c414))))) (.step 64 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 19 17 0x2a4040e8881d0580a1f03c880786840121120f01442208101d0f140360706e0e0f8d020038425a486) (.step 54 (.step 65 (.sum 12 2 0x86c882) (.step 65 (.step 50 (.sum 23 17 0x1f840402a88811905804e1f02a4880468682d0120c660f010c4202a8787951783103201506e08c0f8dd82005684144c486) (.sum 19 16 0x78808791100e1f054880a090b5078b6051e43c1a824e5179e0321e06e5b10464213ce4316c0e)) (.sum 21 12 0x3f20202b220b483c04c4203a0c061048fc8bc3386c788404d22081188004414))) (.sum 16 18 0x6404344434160c881c342048341e2c0a1c262408343c1412645e706c306e307c8080c486)))) (.step 22 (.sum 17 18 0x1880864440e06052206868c41e0e05110218058643c22091515988bc606e303e60201c1098486) (.step 22 (.sum 20 20 0xc2848404244440802e1040006488204343a0485141e02c265a02c2443c5a41a4845e2406e4007c70080540849048615414) (.sum 17 18 0xc808f4440a064505819104c344a0f050298058343c320919179e0dc907c40401c211890c4414))))))) (.step 56 (.step 65 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 19 17 0x784041e860791100a1f054885083cfb0281613114083c8784504a822e3a06c3c0dc781c3ca434640e) (.step 54 (.sum 12 2 0x86c882) (.sum 19 17 0x784041e860791100a1f054885083cfb0281613114083c8784504a822e3a45e8c0d8781b8f03879486)))) (.step 65 (.sum 19 17 0x784041e860791100a1f054885083cfb02816131e43c2282541171d22f1e06e3c0e04420bca434640e) (.sum 17 17 0x184041a18191102910941e660505020c8782c12062b4d17188bc606e3038782083880cc0e))) (.step 23 (.step 42 (.step 14 (.sum 16 17 0x1c323c283444402e701c0c88341e240a343c1c58645c645e306e3070307cc4865c0e) (.sum 16 18 0x1c323c283444402e701c0c88341e240a343c70541c58645c645e306e3070307cc4865c0e)) (.step 66 (.step 48 (.step 50 (.step 65 (.sum 14 6 0x30a245c81910822210c0e) (.step 65 (.sum 14 10 0x30ca4063000c0a308886041c08824210c0e) (.step 36 (.sum 15 8 0x18510121a09345c40c822106071414) (.step 60 (.sum 20 14 0x6c2830404044880a0482141e0344202412bc45c3045e1a064240786f0821f88406c0e) (.sum 17 13 0xc4040a4404121283c9c0a3a0409049a8b8c45e603c7820838809c0e))))) (.sum 14 8 0x30ca40650294088191070621140e)) (.step 48 (.step 50 (.sum 15 7 0x5000611545c10c08191042240e) (.sum 14 8 0x30ca40650294088191070621140e)) (.step 50 (.step 65 (.sum 14 6 0x30a245c81910822210c0e) (.step 65 (.sum 14 10 0x30ca4063000c22517086041c0882621140e) (.step 36 (.sum 15 8 0x18510121a09345c40c822106071414) (.step 60 (.sum 20 14 0x6c2830404044880a0482141e0344202412bc45c3045e1a064240786f0821f88406c0e) (.sum 17 13 0xc4040a4404121283c9c0a3a0409049a8b8c45e603c7820838809c0e))))) (.sum 14 8 0x30ca40650294088191070621140e)))) (.step 64 (.step 58 (.step 65 (.step 29 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 18 16 0x99010843041111003a03220441e031083418410f0606c401ba8074942010882432180c40) (.step 54 (.sum 12 2 0x86c882) (.sum 14 11 0x240430c144440e8c0a50f086c41ba0744201082)))) (.sum 12 2 0x83a87c)) (.step 65 (.step 36 (.sum 14 5 0x204870488802208c14) (.step 60 (.step 49 (.sum 22 13 0x14440406d2201e0483310780e44203309833412511178258621101e25e08024020ace486) (.sum 19 16 0x1e850f1010f2220143e0a910a1079060502c263c878450481a2f370623c0dd40200884179486)) (.sum 20 15 0x16c3216c281e4040343e0a4880a0485a41e1a4127245e2d070780785b08232084f348616c0e))) (.sum 21 16 0x42141990102088808c882520f00b108238101b4180821e031048cc8bc1006e6c84044a2081d8800840e))) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 17 11 0x1901019104c1e1a04050602824606c303a10212090c1440) (.step 54 (.sum 18 13 0x1e404050f82c885b078540a15060741271179606c781d0f084f5218540e) (.sum 19 13 0x3c4040287c15221420f2fc0a0584cbd0208a093a45e6e0d8f01d1904079486))))) (.step 29 (.step 22 (.sum 16 16 0xc4041c303444303a0c884c1e2c08302c343c2c12645e306eb8808884c4860c14) (.step 22 (.sum 17 17 0x1e404261819111207414884a0f09020c058643c2a091906988bc606eb8404a213090c1414) (.sum 18 18 0x890105c3041110b03a05220941e11060a02c190f0541229068a05431179006e5c2013884612181414))) (.sum 12 2 0x83a87c))))) (.step 53 (.step 66 (.step 50 (.step 48 (.step 65 (.sum 14 6 0x30a245c81910822210c0e) (.step 65 (.sum 14 10 0x30ca4063000c0a308886041c08824210c0e) (.step 36 (.sum 15 8 0x18510121a09345c40c822106071414) (.step 60 (.sum 20 14 0x6c2830404044880a0482141e0344202412bc45c3045e1a064240786f0821f88406c0e) (.sum 17 13 0xc4040a4404121283c9c0a3a0409049a8b8c45e603c7820838809c0e))))) (.step 48 (.sum 15 7 0x5000611545c10c08191042240e) (.step 65 (.sum 14 6 0x30a245c81910822210c0e) (.step 65 (.sum 14 10 0x30ca4063000c22517086041c0882621140e) (.step 36 (.sum 15 8 0x18510121a09345c40c822106071414) (.step 60 (.sum 20 14 0x6c2830404044880a0482141e0344202412bc45c3045e1a064240786f0821f88406c0e) (.sum 17 13 0xc4040a4404121283c9c0a3a0409049a8b8c45e603c7820838809c0e))))))) (.sum 14 8 0x30ca40650294088191070621140e)) (.step 29 (.step 37 (.step 42 (.sum 18 18 0xb0a32404150c0f444280e8143e0b220f04a5b078740815060f43c1d04ad054711796884f52182c0e) (.step 64 (.step 65 (.step 51 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.step 58 (.sum 18 14 0x990108430400e80c88110780c420d0620066181b08074942010882432180c40) (.sum 17 11 0x1901019104c1e1a04050602824606c303a10212090c1440)) (.step 54 (.sum 12 2 0x86c882) (.sum 14 8 0x9010c3040e8c0a819886c4201082)))) (.sum 18 17 0x7c323d110143e0b2216c1e1502a540815060f43c1d049c45ef0198f06e3c1c07884f5218540e)) (.step 65 (.step 60 (.sum 26 16 0xabd10104f643027b11109ec03a008b0f81ed48840e707811bc4227b10f05034125b5d1789ec06e6ef81e38cb080cf91218109414) (.sum 22 15 0x57c3215f0a0824040310f8284885a107886412721178af0707801e176082334213cc48615f0380a414)) (.sum 21 16 0x42141990102088808c882520f00b108238101b4180821e031048cc8bc1006e6c84044a2081d8800840e))) (.step 22 (.sum 16 16 0xc4041c303444303a0c884c1e2c08302c343c2c12645e306eb8808884c4860c14) (.step 22 (.sum 17 17 0x1e404261819111207414884a0f09020c058643c2a091906988bc606eb8404a213090c1414) (.sum 18 18 0x890105c3041110b03a05220941e11060a02c190f0541229068a05431179006e5c2013884612181414))))) (.step 14 (.sum 17 19 0x110a0c808344410176407088000c8812041906068786412262c1917a00d4306e483e14211890c240e) (.sum 17 20 0x1a144901068603444301d240701910304a1204190606878a412262c1917a00d4606e483e1c211890c340e))) (.sum 12 2 0x83a87c))) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.step 64 (.sum 21 15 0xf0c8078509a404072441e10780c88444408082090681a9500d807070970406492181288003c0e) (.step 50 (.step 66 (.step 48 (.step 65 (.sum 14 6 0x30a245c81910822210c0e) (.step 65 (.sum 14 9 0xc329018c00308886041c10802208884) (.sum 20 14 0x1142854404074883c41e0344208412d445c440640d06a5406cc90820d88404c401140e))) (.step 48 (.sum 15 7 0x5000611545c10c08191042240e) (.step 65 (.sum 14 6 0x30a245c81910822210c0e) (.step 65 (.sum 14 10 0x30ca4063000c22517086041c0882621140e) (.sum 20 14 0x1142854404074883c41e0344208412d445c440640d06a5406cc90820d88404c401140e))))) (.step 22 (.sum 16 16 0x2c28640434440c884c1e302c343c14124064206a606c306e20804884c4862c0e) (.step 22 (.sum 16 17 0x2c28640434440c884c1e302c343c1412341a1064206a606c306e20804884c4862c0e) (.sum 16 17 0x242864047444082e14000c884c1e1418402c343c206a606c706e50805884c4861c0e)))) (.sum 20 16 0x2fc32824061e44401c3e054882d41e8cc081e43c0d412fa0640506a3906c1e06e5f070af08079c86))) (.step 54 (.step 65 (.sum 12 2 0x86c882) (.step 65 (.step 64 (.sum 23 15 0x470c808e1430240401287c1192212c20f01e4420c4824cd917841035023070b1810064c20b97a43011c0e) (.step 66 (.step 48 (.sum 14 9 0xc329018c00308886041c10802208884) (.step 48 (.sum 14 10 0x30ca4065000c22d17086041c1082a21240e) (.sum 14 10 0x30ca4063000c22517086041c0882621140e))) (.step 22 (.sum 16 16 0x1c28640434440c884c1e302c343c1412645e206a306e608020825884c4861c0e) (.step 22 (.sum 17 17 0x4c286202191102910941e3016190f04824641a622f101a8c0dc6080084126213090c4c0e) (.sum 16 17 0x242864047444082e14000c884c1e1418402c343c645e206a706e50805884c4861c0e))))) (.sum 21 15 0xf0c8078509a404072441e10780c884104129722e2a1178340d44406c038386482081288003c0e))) (.step 66 (.sum 13 4 0x60551710d8884) (.step 22 (.sum 16 16 0x1c28640434440c884c1e340a2408302c343c1412645e206a486c306e2884c486) (.step 22 (.sum 17 17 0x4c286202191102910941e1a0505020c058643c12091906988bc406a3c36181b8d1098486) (.sum 16 17 0x242864047444082e14000c884c1e2c0a1418402c343c645e206a406c706e3084c486))))))))))) (.step 21 (.step 62 (.step 41 (.step 66 (.step 56 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 19 17 0x784041e860050f82a442841e7d8140b0988a0411412780a541171d0361e06e3c0e1e5218f2234640e) (.step 54 (.step 65 (.sum 12 2 0x86c882) (.step 65 (.sum 19 17 0x784041e860050f82a442841e7d8140b0988a093c052a08b8e9178f0371e07022105e5218f2234640e) (.sum 20 17 0xf04041e4300343e0a4885a41e7d40a21c1278052a2c5c7245e2186c3c06e3c070f30823c4467d40e02c14))) (.sum 13 4 0x60551710d8884)))) (.step 45 (.sum 13 5 0x14006054169108c0e) (.step 45 (.step 65 (.step 50 (.sum 14 6 0x30a245c81910822210c0e) (.sum 14 8 0x30ca40650294088191070621140e)) (.step 65 (.sum 15 13 0x1432880c9058a1a0c2610b47171038207c1104a210e070c14) (.sum 23 19 0x1690c823a1401ec0c01b0540792202c21a16341e0068844501481d82d2c345c2d08bc2281b85a0380b007c85610422911829a2001f414))) (.sum 15 11 0x50ca2031434184c515902d145c40e081f14421c0e)))) (.step 57 (.step 63 (.sum 18 18 0x79010243e0b220cc348d079443839020441265068a052a1171a45e3c1b94072641f85084f9218f446) (.step 14 (.step 36 (.sum 14 5 0xc0c80720483029412) (.step 64 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 19 17 0x2a4040e82c050f81e4403c3420090890780a21104081c0a4a01b038370707c681001c212d24307446) (.step 54 (.step 65 (.sum 12 2 0x86c882) (.step 65 (.sum 22 18 0x5a10100c82a0500700843e0792200f4344110780cc261810483c052561178b406e0781f2760803d820ad84864b1080b4446) (.sum 21 12 0x3f20202b220b483c04c4203a0c061048fc8bc3386c788404d22081188004414))) (.sum 16 18 0x640434160c881c342048341e2c0a1c26240814126052645e706c306e307c8080c4863446)))) (.step 22 (.sum 16 18 0x6404140c101c0c881c344048641e140a2408602c6052645e306e307cc0807084c4863446) (.step 22 (.sum 16 18 0x6404102a14160c882c344048541e1426402c441a6052645e306e507c80807084c4863446) (.sum 16 17 0x6404102a54160c882c344048541e1426402ca052645e306e507c80807084c4863446))))) (.step 64 (.step 58 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 17 16 0x320208070282c0c88061a150784830244c1029181b020dc107c704049218288c1440) (.step 54 (.step 65 (.sum 12 2 0x86c882) (.step 65 (.sum 22 19 0x1684040320a81401c0210f81e48803d0d10441e033098604120f01495845e2d01b83207c0501fa760803d820ad84864b1080b4446) (.sum 21 12 0x3f20202b220b483c04c4203a0c061048fc8bc3386c788404d22081188004414))) (.step 36 (.sum 14 5 0x8808120c147048c08) (.sum 16 17 0x640454160c882c344048341e140a2426a052645e706c506e4074507ca080c4865446))))) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 17 11 0x1901019104c1e1a04050602824606c303a10212090c1440) (.step 54 (.sum 18 13 0x1e404050f82c885b078540a15060741271179606c781d0f084f5218540e) (.sum 19 13 0x3c4040287c15221420f2fc0a0584cbd0208a093a45e6e0d8f01d1904079486))))) (.step 22 (.sum 18 19 0x124040f0301c881d0d14c1e290e03c0a2d021702c19048805249178906e281c8e07c902015084912189446) (.step 22 (.sum 16 19 0x242864040c0c082a0c880c34541e402c2412141a6052645e306e407c307e80807084c4863446) (.sum 16 18 0x242864040c0c082a14160c880c34541e402c2412a052645e306e107c80807084c4863446)))))) (.sum 23 16 0x4748080450f817e441abc1e1208100dd0611d21b1ad4128e80a48611788e83723a0723341092152188ea23122414))) (.step 36 (.step 45 (.sum 14 6 0x30020483021c122168c14) (.step 45 (.sum 14 5 0x2048302185a3170c14) (.step 42 (.step 14 (.sum 12 2 0x81c85a) (.sum 12 3 0x81c85485a)) (.step 63 (.step 37 (.step 56 (.step 52 (.sum 15 10 0x12020c3080903029a09245c40d041c06071414) (.step 61 (.step 22 (.step 59 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 16 17 0xc4041c3034440c884c1e8c0a2408302c343c24121456545c606c3076307ac4868c0e) (.step 54 (.sum 14 5 0x20487048c5c21b0c14) (.sum 16 17 0xc4041c3034440c884c1e8c0a2408302c343c24121456545c645e886c3076307ac486)))) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 16 15 0x64040c884c1e140a5408302c24121456845c606c3076c48664203446140e) (.step 54 (.sum 14 5 0x20487048c5c21b0c14) (.step 48 (.sum 16 16 0x1c2464040c884c1e740a3c08302c241214566c5c645e1860706c3076c4863446) (.step 48 (.sum 16 17 0x1c2464041c000c884c1e140a5408302c241214566c5c645e1860706c3076c4863446) (.sum 16 16 0x1c2464040c884c1e440a3c08302c241214566c5c645e1860706c3076c4863446))))))) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 19 18 0x292020a430268880f22098251fc1e1e81091061c8161543c1c824e50683a2b5d45c548bc501eaa2433b420))) (.step 59 (.step 22 (.sum 20 16 0x7432164060344400c888604804c1e354080302c0343c674120645e22068030760e07a0c48622414) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 13 7 0x7111095c18c16706b0d1076))) (.step 48 (.sum 22 17 0x2fc3203d090824060070f80548880c1202d41e3ff021934120e51780f0602f81a01e07617c1e879c8607911882414) (.step 48 (.step 49 (.sum 20 19 0xe432034242c4060340001488d60480641e01c265b408a44120c45e030601086238068060761c07a184860644635414) (.step 22 (.sum 17 17 0x2c2462020b0002910941e120529020c0584412122b3717050c0c062303b6121848406446) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 18 19 0x642449010202a190001c8808120dc1e3d020902c1d048141a04151b45c181812062241da44860d0809446)))) (.step 22 (.sum 18 18 0x110c81c24290180c88b01204c1e5d020302c8f048645e0618100680c1d8807a3121834460d038bc14) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 18 18 0x2b091240407220804a370784c083d061802c19049841a0d15a5c5c49178a860441da448625119540e)))))))) (.step 22 (.sum 18 17 0x8432510181488270d3e0484b07a1408640b0643cf5049341a3117900704c1f9848619081a414) (.step 22 (.sum 14 10 0x30d2048307941880b2412d06945c41f9414) (.step 51 (.sum 16 18 0x640454440c883434504a7c1e902c343c3412f41a5456a45c645e4066607cc48674201414) (.sum 16 18 0x2432240614440c88104a4c1e9408302c343c2412341a1456145c645ec0664070c4865420))))) (.step 59 (.sum 13 3 0x212b0a8876) (.step 56 (.step 48 (.step 52 (.sum 15 10 0x12020c3080903029a09245c40d041c06071414) (.step 66 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.step 22 (.sum 16 15 0x64040c884c1e140a5408302c24121456845c606c3076c48664203446140e) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 16 15 0xc88c48620843076606cf45c305a14563446302c94204c1e241254086404))) (.step 54 (.sum 14 5 0x20487048c5c21b0c14) (.sum 13 4 0x60551710d8884)))) (.sum 19 14 0x7a123c4040387c152216a0f1ec081f8240b159ca2f0f0603c0ecbe213ce431e446))) (.step 48 (.step 49 (.step 52 (.sum 15 10 0x12020c3080903029a09245c40d041c06071414) (.step 22 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 16 15 0x64040c884c1e140a5408302c24121456845c606c3076c48664203446140e) (.step 54 (.sum 14 5 0x20487048c5c21b0c14) (.sum 16 17 0x1c2464041c000c884c1e140a5408302c241214566c5c645e1860706c3076c4863446)))) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 14 9 0xc24300241880b241a8151c5c2182062)))) (.step 22 (.sum 17 17 0x2c2462020b0002910941e120529020c0584412122b3717050c0c062303b6121848406446) (.step 22 (.sum 14 10 0x30d2048307941880b2412d06945c41f9414) (.sum 18 19 0x642449010202a190001c8808120dc1e3d020902c1d048141a04151b45c181812062241da44860d0809446)))) (.step 52 (.sum 15 10 0x12020c3080903029a09245c40d041c06071414) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.step 22 (.sum 16 15 0x64040c884c1e140a5408302c24121456845c606c3076c48664203446140e) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 16 18 0x3c2464040c884c1e1c085418802c2412841a80541456cc5c3860606c3076c4863446740e))) (.step 54 (.sum 14 5 0x20487048c5c21b0c14) (.sum 17 16 0x1a123101029102048320f0f028384c74082a094d17188bc30607036181db090c6446))))))) (.step 60 (.step 49 (.sum 18 18 0x410ca840609221343431078cc2641020c43c2904a641a35159845e9618a0070981fb0486310802414) (.step 22 (.sum 18 17 0x8432510181488270d3e0484b07a1408640b0643cf5049341a3117900704c1f9848619081a414) (.step 22 (.sum 14 10 0x30d2048307941880b2412d06945c41f9414) (.step 48 (.sum 14 9 0xc248121c12917086041da0785118c14) (.step 48 (.sum 18 19 0x642449010202a190001c8808120dc1e3d020902c1d048141a04151b45c181812062241da44860d0809446) (.sum 20 16 0x2fc24784040343e0a4885a41e2bc081f41205456f2c5c7245e2f8605f07646078f34865f4465f40e)))))) (.sum 21 16 0x17e190a10181187c0cc8817e1a281078c781018c122fa0d137158aa8b88545e2f8382581e0be0fd34c86))))) (.sum 12 3 0x85487c87e))))) (.step 56 (.step 63 (.step 66 (.step 59 (.step 61 (.step 22 (.sum 16 17 0xc4041c3034440c8820484c1e8c0a2408302c343c1412545c645e3076307ac4868c0e) (.step 22 (.sum 18 16 0x522184862c1e8c45e8f170d852190f05c30760b13c2025079dc1a5f06014141504a2404) (.sum 17 18 0x208082c303a221105819102048260f270282830402c1a1e05048e8b8645e383b141e9890c9c0e))) (.step 52 (.step 65 (.sum 14 8 0x9010c30302945c81a10704208c0e) (.step 65 (.sum 15 8 0x18649019029445c20f442094422420) (.sum 23 16 0x42c80805b0c012a440294341160905b10780522101c4100a4898f31170de22f0fe06805a0e01481fa45041023c40))) (.sum 14 8 0x30ca406502940881a107a621140e))) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 20 14 0x3c40401c3e05488050482d41e2dc080d4128745c3906c1e0760c88479c863c4201e446) (.step 54 (.step 65 (.sum 12 2 0x86c882) (.step 65 (.sum 20 14 0x3c40401c3e05488050482d41e0d4128745c3945e1e0762d8820c88479c863c4201e446) (.sum 20 14 0x3c40401c3e05488050482d41e0d4128745c3945e2d86c1e076798820c8843c4201e446))) (.sum 13 4 0x60551710d8884))))) (.step 64 (.step 60 (.sum 21 15 0x5c90105f86004c3e07a4403c1210e83c29c085f21e09d049568bc5f0706403c6cc202d990cbe420) (.step 59 (.step 65 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 19 17 0x2a4040e888050f81e4403c3420090890780a21104080e8781d0694036070760e0fcd020038425a486) (.step 54 (.sum 12 2 0x86c882) (.sum 16 18 0x640434440c881c342048341e2c0a1c262408343c1412341a645e706c3076307e8080c486)))) (.step 65 (.sum 19 14 0x1e20201c3e0a910141216a0f0d412728bc1e1b9683c2d88241109e72187a1007c46) (.sum 17 11 0x1901019104c1e1a04050602824645e303c4020881081440))) (.sum 20 14 0x784040343e0a4880a0485a41e5b4081a4127245e2f87619078c3080f34865f4202fc46))) (.step 57 (.sum 18 18 0x79010243e0b220cc348d079443839020a43c11049941aa1171a45e141b94072641f85084f92185446) (.step 45 (.sum 12 3 0xc0085a880) (.step 45 (.step 49 (.step 59 (.sum 19 17 0x784041e860791100a1f054885083c0b0988a041e43c220b4e91783c311e0703c0ecf0202304279486) (.step 48 (.sum 19 14 0x7a123c4040387c152216a0f1ec081f8240b159ca2f0f0603c0ecbe213ce431e446) (.step 48 (.sum 19 17 0xf424788083d0000a1f054885083c0b0997a041105a748bc3c1821c311e0761e100dc213ca431e446) (.sum 19 16 0x1e848f10100a1f054885083c0b09902041105a748bc3c1812c311e0761e100dc213ca431e446)))) (.step 59 (.sum 18 18 0xb90105c303911024883107834261d0202436310f0805a3d17890622c1c02072381d92080622130486) (.step 22 (.sum 16 14 0x64040c8820484c1e5408302c105a645c645e30761084c48664203446) (.step 22 (.sum 18 17 0x6404032205c34290788418580b2141a20168c45c1917830762c1f810843121864200d1186414) (.step 48 (.sum 19 14 0x7a123c4040387c152216a0f1ec081f8240b159ca2f0f0603c0ecbe213ce431e446) (.step 48 (.sum 20 20 0x25c2480404024300a02a25c00144160a4885a41e604083c02c0843c2805ab2c5c25860780620407034076f04861642034446) (.sum 19 16 0x1e848f10100a1f054885083c0b09902041105a788b8531787830258623c0ec46213ca431e446))))))) (.step 42 (.step 14 (.sum 12 2 0x81c85a) (.sum 12 3 0x81c85485a)) (.step 37 (.step 59 (.step 22 (.sum 16 16 0xc4041c3034440c8820484c1e2408302c343c1412645e30703076c0808884c486) (.step 22 (.sum 17 17 0x64041a2203220986840484a0f300b068784412aa0d1917860ec907e40401c211890c4414) (.sum 17 18 0xc808f4440644130d08090404a4a0f300b068784412aa0d1917960ec907e40401c211890c4414))) (.step 22 (.step 61 (.sum 17 15 0x4901038601488202425078e810602c321e0904988bc307a304026213090c6420) (.sum 16 18 0xc3244040c880c344048541e5408402c141a645c645e3076107a107e0884c48664203446)) (.step 22 (.sum 17 17 0x640406440f0d10090841e220c380b2a834845c322f0c1d8e0fc1084624319080688c2414) (.sum 16 19 0xa404143034440c880c344048304a541e24084418802c343c941ac45c645e2070107cc4868420)))) (.step 59 (.sum 13 3 0x212b0a8876) (.step 48 (.sum 19 14 0x7a123c4040387c152216a0f1ec081f8240b159ca2f0f0603c0ecbe213ce431e446) (.step 48 (.step 49 (.sum 19 17 0xf424788083d0000a1f054885083c0b0997a0411412748bc3c1821c311e0761e100dc213ca431e446) (.step 22 (.sum 16 16 0x1c2464041c000c8820484c1e5408302c14124c5c1860606230761084c4863446) (.step 22 (.sum 17 17 0x640406440f0d10090841e220c380b2a834845c322f0c1d8e0fc1084624319080688c2414) (.sum 18 21 0x7c249901024301f0002c88281216c1e55020f02c210f054123d068f054af17078607818840701c1dbc4861d0807446)))) (.step 22 (.sum 16 16 0x1c2464040c8820484c1e3c08302c1412645e1860307618804084c4863446340e) (.step 22 (.sum 17 17 0x640406440f0d10090841e220c380b2a834845c322f0c1d8e0fc1084624319080688c2414) (.sum 17 18 0x9848c4040a4410121283c5c08301609048c83460543e2e3117890c06076284261218c88c940e))))))))))))) (.step 14 (.step 66 (.step 52 (.step 45 (.sum 13 5 0x14006054169108c0e) (.step 45 (.step 65 (.sum 14 8 0x9010c30302945c81a10704208c0e) (.step 65 (.step 61 (.sum 20 16 0x9a40417c300143e054882841e2940a02c261e43c1105a7f45c3a45e400682f07a794861e42030c0e) (.sum 15 8 0x18649019029445c20f442094422420)) (.sum 20 15 0x9840411430074880d0483c41e0344214c0a0805ab945c5445e4406822070c908204c4014c0e))) (.sum 12 2 0x81c85a))) (.step 45 (.sum 13 5 0x14006054169108c0e) (.step 45 (.step 61 (.step 59 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 19 17 0x784041e860791100e1f054880a090b5079f6050fc083c8783416a822e3906c3c0ec781ebce433ec0e) (.step 54 (.sum 19 17 0x784041e860791100a1f054885083cfb02816131e43c220b541171d22f1106c3c0ec781ebca434640e) (.sum 13 4 0x60551710d8884)))) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 20 14 0x3c40401c3e05488050482d41e2dc080d4128745c3906c1e0760c88479c863c4201e446) (.step 54 (.sum 20 15 0x3c4040143e054882841e02c261105a8745c3a45e2f06c1e0760c884794863c4201e44607c0e) (.sum 13 4 0x60551710d8884))))) (.sum 14 8 0x30ca406502940881a107a621140e)) (.sum 12 2 0x81c85a)))) (.step 64 (.step 52 (.sum 21 16 0x972020b70c00687c0a4880502416907834824148523922f32a1a0780dc5b070a5c403cd219198403c446) (.step 65 (.step 59 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.step 58 (.sum 18 16 0x810106c30351100c8804120441e031081418350f0606c341c22074341d9f08032208ec86) (.sum 17 11 0x1901019104c1e1a04050602824606c303a10212090c1440)) (.step 54 (.sum 12 2 0x86c882) (.step 22 (.sum 16 17 0xc4041c3034440c8820484c1e8c0a2408302c343c1412645e886c307030765080c486) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 14 12 0x9010c309112416302a41880b086c41c20764201082)))))) (.sum 21 18 0x19880806430014150280700887c0f4884120f00b098fc8101843c182092b1178180e0420769f0405b12193884042446)) (.step 65 (.sum 19 14 0x1e20201c3e0a910141216a0f1e43c1a824e5178f0342d0805b10446213ce431e420) (.sum 21 12 0x3f20202b220200905a41e026210bf0200e8300c4123f22f3b42026910408c40)))) (.step 45 (.sum 12 3 0xc0085a880) (.step 45 (.step 49 (.step 59 (.sum 19 17 0x784041e860791100a1f054885083c0b0988a041e43c220b4e91783c311e0703c0ecf0202304279486) (.step 48 (.sum 19 14 0x7a123c4040387c152216a0f1ec081f8240b159ca2f0f0603c0ecbe213ce431e446) (.step 48 (.sum 19 17 0xf424788083d0000a1f054885083c0b0997a041105a748bc3c1821c311e0761e100dc213ca431e446) (.sum 19 16 0x1e848f10100a1f054885083c0b09902041105a748bc3c1812c311e0761e100dc213ca431e446)))) (.step 59 (.step 22 (.sum 16 16 0xc4041c3034440c8820484c1e2408302c343c1412645e30703076c0808884c486) (.step 22 (.sum 17 17 0x1040416180d11019102048260f050608058343c0a0911068c8bc5070183b302013108c486) (.sum 17 18 0x3c8084c30622205030482c14884a0f050282810602c321e1016988bc9070603b6020251098486))) (.step 48 (.sum 19 14 0x7a123c4040387c152216a0f1ec081f8240b159ca2f0f0603c0ecbe213ce431e446) (.step 48 (.step 22 (.sum 16 14 0x64040c8820484c1e5408302c105a645c645e30761084c48664203446) (.step 22 (.sum 17 17 0x1040416180322040904c1e3a0c280b02824a41a322e19178a0e030761c4231218c8403446) (.sum 20 20 0x25c2480404024300a02a25c00144160a4885a41e604083c02c0843c2805ab2c5c25860780620407034076f04861642034446))) (.sum 19 16 0x1e848f10100a1f054885083c0b09902041105a788b8531787830258623c0ec46213ca431e446))))) (.sum 12 2 0x81c85a))))) (.step 66 (.step 45 (.sum 13 5 0x14006054169108c0e) (.step 45 (.step 57 (.step 61 (.step 59 (.sum 20 19 0xbe404194302d4440501c0243e07c884141e6440a184082d43c02c581805a7845c5645e2d0763207a0507eb64866440e) (.step 22 (.sum 16 20 0x84040c3054160c882c34741e64387c0a5408802c205a345c645e60723076107a507cc48634467c0e) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.sum 16 19 0x84040c30101c24160c88441e5408202c0c58205ac45c645e3076107a107e0884c48684203446)))) (.step 52 (.step 65 (.sum 14 8 0x9010c30302945c81a10704208c0e) (.step 65 (.sum 15 8 0x18649019029445c20f442094422420) (.sum 20 15 0x9840411430074880d0483c41e0344214c0a0805ab945c5445e4406822070c908204c4014c0e))) (.sum 14 8 0x30ca406502940881a107a621140e))) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 18 18 0x590102c304807014881d020c418410d8643c25160405aa9170c06c141c10072481f85884612196420) (.step 54 (.sum 18 18 0x590102c30480701488310610436190f094581016aa45c31178706c141c10072481f85884612196420) (.sum 13 4 0x60551710d8884))))) (.sum 12 4 0x81c85a87c87e))) (.step 53 (.sum 23 17 0x46e4041b38606180700b2440034421288104690602d21e1ac4121868b04211795d0351b307030c0fc58a2110fa4305a420) (.step 58 (.step 59 (.step 65 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 23 18 0x1db20206b43016288809407015e4416f41e00c8841d102058a1e0704120258b08281b06b0380b107604a0fc6982127124302c440) (.step 54 (.sum 12 2 0x86c882) (.step 22 (.sum 16 19 0xa4041430344414160c880c34541e640a2408402c343c645e406a606c20703076107c2084c486) (.step 22 (.sum 14 8 0x9010c30906202c90690704208884) (.sum 16 18 0xe4042430744454160c880c34541e640a402c343c645e406a606c40707076107c3084c486)))))) (.step 65 (.step 22 (.sum 20 15 0x6488904862c884350820d0704845e0a0522443c06c302402c2e4203641e064141e41262404) (.step 22 (.sum 16 19 0xe404243014160c880c34541e4418802c243c841a645e406a106e4070107c5084c48644201446) (.sum 16 19 0xc4041c301444101c24160c88441e202c343c24120c58645e30701076107e30824884c4864420))) (.sum 22 16 0xa51010484302411101f488451078034420e90209043c0e10497445e0941a8900702401db990824be21028c40))) (.step 64 (.sum 20 18 0x6e404054300501c0243e07c884141e404080a43c1841202c585645e0a070230760507ea0080b64865042023446) (.step 45 (.sum 12 3 0xc0085a880) (.step 45 (.step 57 (.step 22 (.sum 13 10 0x282cc3460f50e205907283a21da0f8c46) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.step 48 (.sum 19 14 0x7a123c4040387c152216a0f1ec081f8240b159ca2f0f0603c0ecbe213ce431e446) (.step 48 (.step 49 (.sum 14 8 0x3090c007170860818a07441d9446) (.sum 20 20 0x25c2480404024300a02a25c00144160a4885a41e604083c02c0843c2805ab2c5c25860780620407034076f04861642034446)) (.sum 16 21 0x242484040c30101c24160c88441e3408202c0c58205a245c645e206010703076107e3884c4863446440e))))) (.sum 18 19 0x2a4040d0c0f01c0b220f41e61020a436090f07c582816b645c791786070281c8d0763c1fbc48699080d446)) (.sum 12 4 0x81c85a87c87e))))) (.sum 19 13 0x3c4040387c152216a0f16c0a5b81035049ca2f0506a780e864213ce4316c0e)))))) (.step 48 (.sum 20 17 0x2fc323ec248240601c3e05488050482d41e4e4080d412be0520cc5c3945e3e8601e06e5f07079c861e446) (.step 48 (.step 42 (.step 14 (.step 23 (.step 57 (.step 49 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412b8b0148cf645e3a70183c3986218881b97160706c75218622446) (.sum 18 21 0x54320f0904404e00bb801c0f000248831079a4380d0994410401494c5c0517838605c188c06e281c1a072c1218c446)) (.step 49 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412b8b0148cf645e3a70183c3986218881b97160706c75218622446) (.step 45 (.sum 19 21 0xf43229848420aa100e664000a910790783e132a4084c86c410f0a2095185a0a8bc52181b8310e06e3c0e0981cbc2430e446) (.step 45 (.step 39 (.sum 22 21 0x1144324290927c4063aa0abaa01c09d220ea41e0eb098a84087f10d90a04e1601489c05a3191790a060438188ea06e8a01c1fc072ea1218ea446) (.step 39 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412f0e613ae2c05233d9178e9c06018881b97160706c75218622446) (.step 39 (.sum 21 21 0x5c4322aa122f1018c10558201c07a441690782d84c214023f2043410d8608787604e1e02d2d1178aa0c02a06e5c0383401c9e490c2a446) (.sum 26 19 0x484c322e0901849082a490807141dc0000490f808c48812c107803c4420e4102089f43650761380d4052051816866c06224241c089f07289ef218973420)))) (.sum 12 2 0x81c85a))))) (.step 57 (.step 45 (.step 49 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412b8b0148cf645e3a70183c3986218881b97160706c75218622446) (.step 39 (.sum 21 20 0x162191ab09080809024000321f0512216883c0a4381f209460139880a5af85a2922f1aa181240c47806e2c0380281cbcc90c78446) (.step 39 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412f0e613ae2c05233d9178e9c06018881b97160706c75218622446) (.step 39 (.sum 16 19 0x14246404340014160c880c34341e14264408243c2412704e905a645e1060106e107c54861446) (.sum 26 20 0x430c8ae640400520ba048c0003b9220052434212907806644205610e04de408066d048b3c84e05601494e305a2ca018802107005601c80a407c9a4b2180c2440))))) (.step 45 (.step 39 (.step 53 (.sum 15 9 0xc2448707009027405240b421820352072) (.step 22 (.sum 23 17 0xd743223880c78d058182440f1c3452983c0351089b20419d4105360581a90f12022f46c06a35c0e078c1f260a4306a420) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.step 49 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412b8b0148cf645e3a70183c3986218881b97160706c75218622446) (.sum 18 19 0x4432270908404a105824881d0d1941e13008a410680b0c43c38139845c261818062901a88070381f30486))))) (.step 39 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412f0e613ae2c05233d9178e9c06018881b97160706c75218622446) (.step 39 (.step 51 (.step 22 (.sum 13 9 0x141661a307a87102c829419a0e507c) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.step 40 (.sum 16 19 0x14323c24240434160c884c1e1438ac02302c343c604e80509052205a645e3860207010726486) (.step 40 (.sum 14 7 0xc2430020508149c5c2182066) (.step 40 (.step 59 (.sum 13 11 0x5111055c0061a307981102cc28419a0ed07c) (.sum 16 19 0x4c24c404102a102e601c1488941e7c028408602ce04e205aa45cc45e486040666076a4866446)) (.sum 16 19 0x14323c24240434160c884c1e1438ac02302c343c604e80509052205a645e3860207010726486)))))) (.sum 24 18 0x19a4320b6c240c840601843e0784883c041e03c4262d7c0279c4082d043c38e04e00a05219805a57045e0b686092e0663340707ca486)) (.step 49 (.sum 25 18 0x8d486446a42465e203227f00001b87c0694880618240e1107805a884b30c08049a0910d613a3500a44d145e23503057761891a80e0efc486) (.step 66 (.sum 15 8 0x18649018a04205288b841c14422420) (.step 64 (.sum 23 17 0x3c3232c80869100011a4404104825883c03d10858a0402841234809c038148d20310070705f410164521807210016c40) (.step 53 (.sum 14 9 0x82a8071c00613905a81ab0806211c86) (.step 51 (.step 59 (.step 22 (.sum 13 9 0x141661a307a87102c829419a0e507c) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.sum 17 21 0x1c320e121d110105c34006a0b032207868841e3a08280b06878084e1e2e06180c0c5006a18381c1d8e0f8cc86))) (.sum 22 20 0x13f0913e4041840badf01c57b0000a43e06b22014c3440d078a241013413a20c5c13e1812a0627581985806a27c1d82907cb4d2189f446)) (.sum 22 19 0x5043206f090504062470000643e051220b441e0290e1604081e10f07604e0f81682ac5c06e180e4062730198a00700281ca5c486))))))))) (.sum 12 2 0x81c85a))) (.step 49 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412b8b0148cf645e3a70183c3986218881b97160706c75218622446) (.step 64 (.sum 19 21 0xf43229848420aa100e14c000a910790783e132a4084c86c410f0a2090545e290c0dc18870371e0704c0e546203c2430e446) (.sum 21 20 0x2a2190df0921080c5302aa600e0df0000c9101c0481220f02509854810ba4361221e029048908bc37860540382e81c99b10090486))))) (.step 23 (.step 63 (.sum 24 21 0x2c643209642466840620a82a0dc02e2bc01c09640002e43e06448832543442441e142c261c440825843c09841290605445445e09606058c07064a07e98e486) (.step 57 (.sum 17 20 0xa1909012005d301c06440d078c870641030294015038b0645c322f0c1b840e06072183f31218c8403446) (.sum 20 22 0xf4320f424244061402a1002e8101c0f4000248801c1e06408154183d4360c43c6005410c581845e0f0601e0703d0722107e304860d420))) (.step 57 (.step 45 (.step 49 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412b8b0148cf645e3a70183c3986218881b97160706c75218622446) (.step 39 (.sum 21 20 0x162191ab09080809024000321f0512216883c0a4381f209460139880a5af85a2922f1aa181240c47806e2c0380281cbcc90c78446) (.step 39 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412f0e613ae2c05233d9178e9c06018881b97160706c75218622446) (.step 39 (.sum 16 19 0x14246404340014160c880c34341e14264408243c2412704e905a645e1060106e107c54861446) (.sum 26 20 0x430c8ae640400520ba048c0003b9220052434212907806644205610e04de408066d048b3c84e05601494e305a2ca018802107005601c80a407c9a4b2180c2440))))) (.step 45 (.step 39 (.step 53 (.sum 15 9 0xc2448707009027405240b421820352072) (.step 22 (.sum 23 17 0xd743223880c78d058182440f1c3452983c0351089b20419d4105360581a90f12022f46c06a35c0e078c1f260a4306a420) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.step 49 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412b8b0148cf645e3a70183c3986218881b97160706c75218622446) (.sum 18 19 0x4432270908404a105824881d0d1941e13008a410680b0c43c38139845c261818062901a88070381f30486))))) (.step 39 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412f0e613ae2c05233d9178e9c06018881b97160706c75218622446) (.step 39 (.step 51 (.step 40 (.step 22 (.sum 13 9 0x141661a307a87102c829419a0e507c) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.sum 16 19 0x14323c24240434160c884c1e1438ac02302c343c604e80509052205a645e3860207010726486))) (.step 40 (.sum 14 7 0xc2430020508149c5c2182066) (.step 40 (.step 22 (.sum 13 9 0x141661a307a87102c829419a0e507c) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.step 59 (.sum 13 11 0x5111055c0061a307981102cc28419a0ed07c) (.sum 18 20 0x4f09304041c0a8102e1122034349d07a2c0281021e02ce0138e05aa1173045e4e1810066601d8607ca12198446)))) (.step 22 (.sum 13 9 0x141661a307a87102c829419a0e507c) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.sum 16 19 0x14323c24240434160c884c1e1438ac02302c343c604e80509052205a645e3860207010726486)))))) (.sum 24 18 0x19a4320b6c240c840601843e0784883c041e03c4262d7c0279c4082d043c38e04e00a05219805a57045e0b686092e0663340707ca486)) (.step 49 (.sum 25 18 0x8d486446a42465e203227f00001b87c0694880618240e1107805a884b30c08049a0910d613a3500a44d145e23503057761891a80e0efc486) (.step 66 (.sum 15 8 0x18649018a04205288b841c14422420) (.step 64 (.sum 23 17 0x3c3232c80869100011a4404104825883c03d10858a0402841234809c038148d20310070705f410164521807210016c40) (.step 53 (.sum 14 10 0x20aa01c700184e815105a81ab0806211c86) (.step 51 (.step 59 (.step 22 (.sum 13 9 0x141661a307a87102c829419a0e507c) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.sum 17 21 0x1c320e121d110105c34006a0b032207868841e3a08280b06878084e1e2e06180c0c5006a18381c1d8e0f8cc86))) (.sum 22 21 0x4fc244f90106102eb7c0715ec000290f81ac880530d10341e2890404d04eb7c15220c5c13e1812a0627581985806a27c1d82907cb4d2189f446)) (.sum 22 19 0x5043206f090504062470000643e051220b441e0290e1604081e10f07604e0f81682ac5c06e180e4062730198a00700281ca5c486))))))))) (.sum 12 3 0x81c85485a))) (.step 63 (.sum 22 21 0xb44320b5091684062260a86401c0b50001043e079220e14345510784dc26289020b443c12104a260542951714845e0b4181680707081fae0486) (.sum 19 22 0x7a190f4244880c500ab480e0f400049101707872040d4187a86c310f0420950054198b06117878301e0707a0e4641f982430d420))))) (.step 63 (.step 22 (.sum 22 17 0x6f4322e901815c882010d0fd048507078bf4085100b04443c0f5130c341a409178de0704001fa4148611108047414) (.step 22 (.sum 18 17 0x4432290180c88370d1241e15062302c0d0f10412f9068145c1917880706c1f8c4860d080e414) (.sum 21 21 0x2e43212e120a10186405425c00062441010d0d0090ac41e2a204011041900584843c4020d25b171208bc258602e0382001fa4090c7a420))) (.sum 12 3 0x85487c87e))) (.step 63 (.step 22 (.sum 22 17 0x6f4322e901815c882010d0fd048507078bf4085100b04443c0f5130c341a409178de0704001fa4148611108047414) (.step 22 (.sum 18 17 0x4432290180c88370d1241e15062302c0d0f10412f9068145c1917880706c1f8c4860d080e414) (.sum 26 20 0x33dd0c87f84247b890186c902a06ff220e264343704121aefc1e05e50984274086c900b04bc43c170513168b41a53e91787f806067b81c1c4c07ebed52182c3414))) (.step 14 (.step 57 (.step 49 (.sum 23 18 0xe8a19258424a5080c02d0f816a440140482f883c03309975a04089412e880a48191792c0304d586221c0dce881c221a4310e446) (.step 23 (.sum 17 20 0x1e190d090480da02ed00e05220c83cc4380e132504180a4a45c0e2f0c18150c4606e3838301cb090c6446) (.step 22 (.sum 19 19 0x1d0c88e1208404069106d078321c20c082405831049402932c5c028bc4618118311206e1c0e0181ca424312446) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.step 40 (.sum 17 21 0x6432561231018105c24160a44250784870bc0230160d04990a1a052222f2a18100c4606e6038081cb090c6446) (.step 40 (.sum 19 20 0x1f8645d09162030941603910370781a1c1a4081205819049442844052198bc5c1802c310906e3e0e00c1c9224309446) (.step 40 (.sum 20 20 0x36c323d4246e4064d02ab4c001241609488444349541eb6c08be02c3643c24412b485024c5e3d060478626d0708807cd8486) (.sum 17 21 0x6432561231018105c24160a44250784870bc0230160d04990a1a052222f2a18100c4606e6038081cb090c6446)))))))) (.sum 30 20 0x362b90c8d83642486971018902402a902400700762c3e06d75220f435c1e0083f108b18b408442290d8511e41250690149399745e360d8180875506e6c5701c1108a072a89a12188755446)) (.step 23 (.sum 20 21 0x27c322f424564061082a7202ed801c064882441e0e4082141074052124584845e2f0602406e4f070b407cd807e90486244462cc0e) (.step 57 (.step 49 (.sum 23 18 0xe8a19258424a5080c02d0f816a440140482f883c03309975a04089412e880a48191792c0304d586221c0dce881c221a4310e446) (.step 51 (.step 22 (.sum 13 9 0x141661a307a87102c829419a0e507c) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.step 39 (.sum 17 21 0x6432561231018105c201c0a44210797804402c1a093213b40a41458222f2a18100c4606e6038081fb090c6446) (.step 39 (.sum 19 21 0x74322884859018080e0241601910110781016024125009d20148062c1a45c0c8bc5018150330306e1c0e0041f8624303446) (.step 39 (.sum 17 20 0x421231010405c1488161a2f078e870a40258163813a00a5245c622f2018280cc606e3839141f1490c6446) (.sum 22 21 0x12d4326e90934c4063f20a80782e4010001e48837b0d1ecc1e9c40b0694123c413b0f0526e8181680627cc198b406e9681c1bd07cf05218b4446)))))) (.sum 22 20 0x1b50c83a4242990180f01c0190f816c8830d0797e4080990f04841201f1608e45e0e8180740627e01986106e3681c00f07e88921861446))) (.sum 20 22 0x28c32394246c4061e82acb01c04c88220483641896436014121805228c583645e390601b06e51070960727a07ccb07e6c4861b44616c0e)))))))))) (.step 41 (.step 66 (.step 57 (.step 36 (.step 50 (.sum 15 8 0x18510121a09345c40c822106071414) (.step 56 (.sum 20 18 0xb44041e43001c3e05488730482d41e3c4384dc0a2dc08494126e45c3945e1e06e3c0703c07279c861e4464dc0e) (.sum 14 8 0x30ca40650294088191070621140e))) (.step 65 (.step 50 (.sum 14 6 0x30a245c81910822210c0e) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.step 56 (.sum 19 17 0x784041e860050f82a442841e7d8140b0988a0411412780a541171d0361e06e3c0e1e5218f2234640e) (.sum 14 8 0x30ca40650294088191070621140e)) (.step 54 (.sum 12 2 0x86c882) (.sum 13 4 0x60551710d8884))))) (.step 65 (.step 56 (.sum 19 17 0x784041e860050f82a442841e7d8140b0988a093c052a08b8e9178f0371e07022105e5218f2234640e) (.step 48 (.sum 14 10 0x30ca4063000c0a308886041c08824210c0e) (.step 48 (.sum 14 10 0x30ca4065000c22d17086041c1082a21240e) (.sum 14 10 0x30ca4063000c22517086041c0882621140e)))) (.step 60 (.sum 20 16 0x6c2830404044880a0482141e03442024121a052bc45c3045e0d06e3e0786f0821f8840d44606c0e) (.sum 17 13 0xc4040a4404121283c9c0a3a0409049a8b8c45e603c7820838809c0e))))) (.step 56 (.step 36 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 19 17 0x784041e860050f82a442841e7d8140b0988a0411412780a541171d0361e06e3c0e1e5218f2234640e) (.step 54 (.sum 14 5 0x20487048c5c21b0c14) (.sum 13 4 0x60551710d8884)))) (.sum 17 18 0x2080814300a4438120c83cac0a0e130d041086d4052622e31178c0dc2070403961218c88cf40e)) (.sum 21 9 0x100884558392ac1c1568b8ab45655a1b1570c95684156406))) (.step 57 (.step 29 (.step 36 (.sum 21 17 0xb44040f2180f00e80387c05488938240b5078788705ac08682090e51783c0dc3c07226c421e72183c88c2d414) (.step 64 (.step 50 (.sum 22 17 0x14c2882901046c302340e80643e051220140482d1078344123911796c0641e01ba6e080799218f04201e111814c0e) (.step 65 (.step 58 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 18 16 0x810106c30340e80c8804120441e03108141868148606c341ba20747c200c8823b218d446) (.step 54 (.sum 12 2 0x86c882) (.sum 14 11 0x240430c103a302a05221b106e81d10804209446)))) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 17 11 0x1901019104c1e1a04050602824606c303a10212090c1440) (.step 54 (.sum 12 2 0x86c882) (.sum 19 13 0x3c4040287c15221420f2fc0a0584cbd0208a093a45e6e0d8f01d1904079486))))) (.step 65 (.sum 19 16 0x78808070f82a442d41e058703f04954293945e5f0c8781b814393008241109e72187a101e446) (.sum 21 12 0x3f20202b220200905a41e026210bf0200e8300c4123f22f3b42026910408c40)))) (.step 22 (.sum 16 16 0xc4041c30303a0c8820484c1e2408302c14126052645e306ec0808884c4863446) (.step 22 (.sum 17 17 0x1e4042618240e8291040484a0f05020c0582412320d3014988bc606ec0404a213090c6446) (.sum 17 18 0x208082c30281d050581910441e0a04080b048248052062c1917860dc107c604026211890c3446))))) (.sum 12 2 0x83a87c)) (.sum 23 16 0x4748080450f817e441abc1e1208100dd0611d21b1ad4128e80a48611788e83723a0723341092152188ea23122414))) (.step 36 (.step 29 (.step 63 (.step 52 (.step 22 (.sum 14 10 0x30d2048307902c904941a517206841f9414) (.step 22 (.sum 14 10 0x30d2048307941880b2412d06945c41f9414) (.sum 19 18 0x1420201430040740d2201e1a1ec1e2a810640b0921e0c4124083435159ca2e2445e320f8801fa42432b420))) (.step 59 (.step 61 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 17 17 0x184041a181911029102048320f33028384c4408321e1504a08b8c06c303b181eb090d140e) (.step 54 (.sum 14 5 0x20487048c5c21b0c14) (.sum 17 17 0x184041a181911029102048320f33028384c4408321e1504a08b8c45e8836181d8c0f58486)))) (.step 22 (.sum 20 16 0x7432164060344400c888604804c1e354080302c0343c674120645e22068030760e07a0c48622414) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 12 8 0xc44c1882cc1a86887687c87e)))) (.step 60 (.step 48 (.sum 14 9 0xc248121c12917086041da0785118c14) (.step 48 (.step 49 (.sum 14 8 0x3090c007170860818907681e1446) (.step 22 (.sum 17 17 0x2c2462020b0002910941e120529020c0584412122b3717050c0c062303b6121848406446) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 19 18 0x1420201430040740d2201e1a1ec1e2a810640b0921e0c4124083435159ca2e2445e320f8801fa42432b420)))) (.sum 20 16 0x2fc24784040343e0a4885a41e2bc081f41205456f2c5c7245e2f8605f07646078f34865f4465f40e))) (.step 66 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.step 22 (.sum 16 15 0x64040c884c1e140a5408302c24121456845c606c3076c48664203446140e) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 13 8 0x60c20b1835c5c43e21f9108c20))) (.step 54 (.sum 14 5 0x20487048c5c21b0c14) (.sum 13 4 0x60551710d8884)))) (.step 22 (.sum 18 12 0x190100c88b81204c1e45020302c95048645e181e0708431218c414) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 19 18 0x1420201430040740d2201e1a1ec1e2a810640b0921e0c4124083435159ca2e2445e320f8801fa42432b420))))))) (.step 14 (.sum 14 5 0xc0c80720483029412) (.step 50 (.sum 15 10 0x12020c3020750121a09085258b8a1906101414) (.step 66 (.sum 18 17 0x6404240700c8840120e40819060a412481484c58f1170645e0c1b8907e44210c486610803446) (.step 59 (.sum 19 17 0x6404068882407006444004834810190601a1e2e412098b019178c03203076120fc1c21062430c414) (.sum 17 17 0x6404480e032220090e408320c2904898b0645c322f4819060ec907e084231218c8403446)))))) (.sum 12 2 0x83a87c)) (.step 56 (.step 66 (.step 52 (.step 45 (.sum 13 5 0x14006054169108c0e) (.step 45 (.step 65 (.sum 14 8 0x9010c30302945c81a10704208c0e) (.step 65 (.step 61 (.sum 20 16 0x9a40417c300143e054882841e2940a02c261e43c1105a7f45c3a45e400682f07a794861e42030c0e) (.sum 15 8 0x18649019029445c20f442094422420)) (.sum 20 15 0x9840411430074880d0483c41e0344214c0a0805ab945c5445e4406822070c908204c4014c0e))) (.step 14 (.sum 12 2 0x81c85a) (.step 63 (.step 61 (.sum 20 16 0x9a40417c300143e054882841e2940a02c261e43c114127f45c3a45e400682f07a794861e42030c0e) (.step 22 (.sum 15 14 0xa19440638688120e0f302c68344149834207a60fc8210a101414) (.step 22 (.sum 15 13 0x1432880c70d10241c1e60599068829207a60fc8210a101414) (.sum 13 8 0x60c20b1835c5c43e21f9108c20)))) (.step 57 (.step 53 (.sum 14 12 0x9010c3050e0c0a5049052517106881a907041c8c0e) (.step 65 (.sum 14 8 0x9010c30302945c81a10704208c0e) (.step 65 (.step 61 (.sum 20 16 0x9a40417c300143e054882841e2940a02c261e43c114127f45c3a45e400682f07a794861e42030c0e) (.sum 15 8 0x18649019029445c20f442094422420)) (.sum 20 15 0x9840411430074883c41e0344214c0a08412b945c5445e440680d06a22070c908204c4014c0e)))) (.sum 17 18 0x248083430480e03220c83084361a1e0904898b1545c322f1c1a0c0e08072483f04211890cb420)))))) (.step 61 (.step 22 (.step 59 (.sum 16 17 0xc4041c3034440c8820484c1e8c0a2408302c343c1412545c645e3076307ac4868c0e) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 20 14 0x3c40401c3e05488050482d41e2dc080d4128745c3906c1e0760c88479c863c4201e446) (.step 54 (.sum 16 15 0x64040c8820484c1e140a302c1412845c645e506c3076c48664203446140e) (.sum 13 4 0x60551710d8884))))) (.step 22 (.sum 12 4 0xc1882cc1a868) (.sum 17 18 0x2c8082c30120b05221083c6c0a3a04100b0c87844120a2c4d17188bc507a103e6121948406c0e))) (.sum 14 8 0x30ca406502940881a107a621140e))) (.step 64 (.step 60 (.sum 21 15 0x5c90105f86004c3e07a4403c1210e83c29c085f21e09d049568bc5f0706403c6cc202d990cbe420) (.step 65 (.step 59 (.step 58 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 18 16 0x810106c30351100c8804120441e031081418350f0606c341c22074341d9f08032208ec86) (.step 54 (.sum 12 2 0x86c882) (.sum 14 11 0x240430c1444302943c21b107081d10764201082)))) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 17 11 0x1901019104c1e1a04050602824606c303a10212090c1440) (.step 54 (.sum 12 2 0x86c882) (.sum 19 13 0x3c4040287c15221420f2fc0a0584cbd0208a093a45e6e0d8f01d1904079486))))) (.sum 20 14 0x784040343e0a4880a0485a41e5b4081a4127245e2f87619078c3080f34865f4202fc46)) (.step 65 (.sum 19 14 0x1e20201c3e0a910141216a0f0d412728bc1e1b9683c2d88241109e72187a1007c46) (.sum 17 11 0x1901019104c1e1a04050602824645e303c4020881081440)))) (.step 59 (.step 22 (.sum 16 16 0xc4041c3034440c8820484c1e2408302c343c1412645e30703076c0808884c486) (.step 22 (.sum 17 17 0x1040416180d11019102048260f050608058343c0a0911068c8bc5070183b302013108c486) (.sum 17 18 0x208082c302a22050581910441e0a04080b068782412062c19178a0e05076083e302013108c486))) (.step 22 (.step 48 (.sum 19 14 0x7a123c4040387c152216a0f1ec081f8240b159ca2f0f0603c0ecbe213ce431e446) (.step 48 (.step 49 (.sum 19 17 0xf424788083d0000a1f054885083c0b0997a0411412748bc3c1821c311e0761e100dc213ca431e446) (.sum 16 16 0x1c2464041c000c8820484c1e5408302c14124c5c1860606230761084c4863446)) (.sum 16 16 0x1c2464040c8820484c1e3c08302c1412645e1860307618804084c4863446340e))) (.step 22 (.sum 17 17 0x1040416180322040904c1e3a0c280b02824a41a322e19178a0e030761c4231218c8403446) (.sum 18 18 0xa90103430150582c88510798408280b0243c290482c58d9171e45e181c0d076141f3c48699080d446)))))) (.step 48 (.sum 20 17 0x2fc323ec248240601c3e05488050482d41e4e4080d412be0520cc5c3945e3e8601e06e5f07079c861e446) (.step 48 (.step 39 (.step 49 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412b8b0148cf645e3a70183c3986218881b97160706c75218622446) (.step 22 (.sum 16 19 0x24323c2424060c8820484c1e5c02302c1412904e8052145c145e38605062306e4070c4863446) (.step 22 (.sum 17 19 0x90c8d84844040a4410121283c7c02301609048c834e04e702931170d0c0c0623037101c3090c6446) (.sum 16 20 0x14323c24240414160c88441e4c02202c2412804e60520c58645c38606062306e2070107cc4863446)))) (.step 39 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412f0e613ae2c05233d9178e9c06018881b97160706c75218622446) (.step 39 (.step 63 (.step 22 (.sum 22 17 0x6f4322e901815c882010d0fd048507078bf4085100b04443c0f5130c341a409178de0704001fa4148611108047414) (.step 22 (.sum 18 17 0x4432290180c88370d1241e15062302c0d0f10412f9068145c1917880706c1f8c4860d080e414) (.sum 20 20 0x43c24d84040602a124881b43494048bd41eb8c0280408a202c6c43cc041afc04e5c45cd845e438608a07cc007eb448602414))) (.step 14 (.step 23 (.sum 20 20 0xd4242a4040102a5002e8101c03c880941e24402184181a4103104e0a05216c581145c2a45e0d0601506e2d07c2348615446) (.step 22 (.sum 18 18 0xb221a486081c0886079178845c4c14a204e28120f43c050c8f02c230916c1e15049b408690119c02) (.step 22 (.sum 18 21 0x9c2479010302e740702c88510793c0261020a02c11048a41a8c13880520b161345c7917898603c1b8507c65218f446) (.sum 18 20 0x27091e4040c0b9301c0b221441e4f0098408280b0243c1104a304e0b161345c791789860341b8507c65218d446)))) (.step 51 (.step 29 (.step 22 (.sum 18 18 0xb221a486081c0886079178845c4c14a204e28120f43c050c8f02c230916c1e15049b408690119c02) (.step 22 (.sum 19 20 0x491029218603709860308bc7117070292604e1009031118a01d0a4306c05827090920f3641a548301104a02021cc02) (.sum 17 21 0x2c2492020d0c0c0741416064411078f804202c12092813840a40c58422e1917850c0c0661837041f0490c3446))) (.sum 12 2 0x83a87c)) (.sum 22 21 0xa0432123090644060780700c43e0b52218641e36700afc4083e90f0904124881380f45881117848860ed81981406e5001c01e07ec8921814446)))) (.step 66 (.sum 15 8 0x18649018a04205288b841c14422420) (.step 49 (.sum 25 18 0x8d486446a42465e203227f00001b87c0694880618240e1107805a884b30c08049a0910d613a3500a44d145e23503057761891a80e0efc486) (.step 64 (.sum 23 17 0x3c3232c80869100011a4404104825883c03d10858a0402841234809c038148d20310070705f410164521807210016c40) (.step 57 (.step 29 (.step 23 (.step 37 (.step 51 (.step 59 (.step 22 (.sum 18 19 0x1a4040f0c044441c0e8c40005220941e090e05408180b0643c11048c04e301882072101d98080462124486) (.step 22 (.sum 17 20 0x82020b0c04888503a320003220983c14380a040c0b0687824121a0d18138c0c41072103b3020131092486) (.sum 18 21 0x36404250c15444480e9240007220504a37078343819060f02c250f064123d069204e481883072401da4080782136486))) (.step 22 (.sum 16 16 0x1c2464041c000c8820484c1e5408302c14124c5c1860606230761084c4863446) (.step 22 (.sum 17 19 0xd09248081c30181d0d000291040484a0f1d020c0582412320d2517060c0c062303b0e213090c6446) (.sum 16 22 0x1c24a4041430203a1c000c88104a4c1e14384408302c2412341aac5c18606062206610724076c48624203446)))) (.sum 22 19 0x5043206f090504062470000643e051220b441e0290e1604081e10f03e4121d81382ac5c06e180e4062730198a00700281ca5c486)) (.step 14 (.sum 19 20 0x18848a901010154c02efa038310001e440b41e2883061040302914c58488b83018150311506e520f81c212a24315446) (.step 59 (.sum 18 19 0x2a404190c09444300b8c03a54071240007220704a25078943c481384c58481890076241f240806c2136486) (.step 22 (.sum 16 16 0x1c2464041c000c8820484c1e5408302c14124c5c1860606230761084c4863446) (.step 22 (.sum 17 19 0xd09248081c30181d0d000291040484a0f1d020c0582412320d2517060c0c062303b0e213090c6446) (.sum 16 22 0x1c2484040c30102e103a1c000c88441e0c384c08202c1c120c58945c1860606208723076107cc4861c203446)))))) (.step 59 (.step 42 (.step 14 (.step 22 (.sum 18 19 0x1a4040f0c044441c0e8c40005220941e090e05408180b0643c11048c04e301882072101d98080462124486) (.step 22 (.sum 17 20 0x82020b0c04888503a320003220983c14380a040c0b0687824121a0d18138c0c41072103b3020131092486) (.sum 17 20 0x6202070c0a888102e181d1c07128000c88220f050204058343c382703160c0c45076083e3820131093486))) (.step 22 (.sum 18 19 0x1a4040f0c044441c0e8c40005220941e090e05408180b0643c11048c04e301882072101d98080462124486) (.step 22 (.sum 17 20 0x82020b0c04888503a320003220983c14380a040c0b0687824121a0d18138c0c41072103b3020131092486) (.sum 17 21 0xc4040e1815110205c303a380e250001910441e0a04080b06878704e382a03160c0c45076083e3820131093486)))) (.step 22 (.sum 18 19 0x1a4040f0c044441c0e8c40005220941e090e05408180b0643c11048c04e301882072101d98080462124486) (.step 22 (.sum 17 20 0x82020b0c04888503a320003220983c14380a040c0b0687824121a0d18138c0c41072103b3020131092486) (.sum 17 21 0x10404161815110a07464000644110782810202c1a1e090482834604e082a03160c0c45076083e3020131092486)))) (.step 22 (.sum 16 16 0x1c2464041c000c8820484c1e5408302c14124c5c1860606230761084c4863446) (.step 22 (.sum 17 19 0xd09248081c30181d0d000291040484a0f1d020c0582412320d2517060c0c062303b0e213090c6446) (.sum 22 21 0x7ac249e1010264300280b84c03a23b00028488501079804082800b02043c23104828458b471707a860780188d00761401f3c04861d9080d0446))))) (.sum 12 2 0x83a87c)) (.step 29 (.step 37 (.step 59 (.step 22 (.sum 18 19 0x164040b0c08444140e8c400052208048250783408090d8602c190f0c04e301882072201d98080422124486) (.step 22 (.sum 17 19 0x3901048604444201d1900019104048260f050d86058343c1a0d18138c0c41072203b3020121092486) (.sum 21 22 0x308493440416218269110b00743c40005a441601207583c6041833a1b1440b0848782404e1462c060181080c4670724d03b1441f0cc1092c486))) (.step 22 (.sum 16 16 0x1c2464041c000c8820484c1e5408302c14124c5c1860606230761084c4863446) (.step 22 (.sum 17 19 0xd09248081c30181d0d000291040484a0f1d020c0582412320d2517060c0c062303b0e213090c6446) (.sum 20 22 0x16c247e404094301203a16c0007c880504a3c41e484081e02c0643c1e4120f41a07c588bc5c168605a0622c0760f07cb44861842027446)))) (.step 14 (.sum 21 20 0x2a2190df0921080c5302aa600e0df0000c9101c0481220f02509854810ba4361221e029048908bc37860540382e81c99b10090486) (.sum 20 23 0x19c24a24040f4301e03a4b01c19c0008c881904a2741e48408184183a4361a43c2241225c58acc5c19860660623a0724b07ccc4862042019446))) (.sum 12 2 0x83a87c))))))))) (.step 49 (.sum 23 18 0xe8a19258424a5080c02d0f816a440140482f883c03309975a04089412e880a48191792c0304d586221c0dce881c221a4310e446) (.step 63 (.step 22 (.sum 22 17 0x6f4322e901815c882010d0fd048507078bf4085100b04443c0f5130c341a409178de0704001fa4148611108047414) (.step 22 (.sum 18 17 0x4432290180c88370d1241e15062302c0d0f10412f9068145c1917880706c1f8c4860d080e414) (.sum 26 20 0x33dd0c87f84247b890186c902a06ff220e264343704121aefc1e05e50984274086c900b04bc43c170513168b41a53e91787f806067b81c1c4c07ebed52182c3414))) (.step 14 (.step 23 (.sum 17 19 0x50c86848240450174007019101c1e1a0c0d040c0a434584a2e0c180c0c4306e1038181f1890c3446) (.step 22 (.sum 16 21 0x243234242406102e901c24000c88441e5408202c60520c58545c145e30605062306e4070107cc4863446) (.step 22 (.sum 17 22 0x68646c2410174807088001488420f1f0204830602c320d3814828b11c5c0a2f1a18160c4606e3038081f3090c6446) (.step 39 (.sum 17 21 0x6432561231018105c201c0a44210797804402c1a093213b40a41458222f2a18100c4606e6038081f3090c6446) (.step 39 (.sum 19 20 0x1f8645d0916203034160391031078d2040602c0c824a213a202901c58198bc5c1802c310906e3e0e00c1f1224309446) (.step 39 (.sum 19 21 0x9c324c848890100c17064886083d1f00992041802c2a8252a139c029064585f8b92117930302406e260e0301f22e4324446) (.sum 18 21 0x54322709024060c0b9501c210001c8831078cc08180b0204e381481c585b170986048188906e281c0307c992189446))))))) (.step 57 (.step 22 (.sum 19 19 0x1d0c88e1208404069106d078321c20c082405831049402932c5c028bc4618118311206e1c0e0181ca424312446) (.step 22 (.sum 18 20 0x90c89c24290101c8837078343833020902c19048941a5c149ec5c261812062241b840700c1ca448625118140e) (.step 37 (.sum 18 20 0x2b091240407220704a3707834381f020c418540b0641255068605297170a86048189006e0c1ca448625118340e) (.step 23 (.sum 18 19 0x3432250906404300b9501c07220704a250789408481484c586d170906048188206e181c0907c912189446) (.step 45 (.sum 20 21 0x9c3226424224040182e7a400064883041e324081802c1541238052064587705a26060480622406e130700c07c904862444602c0e) (.step 45 (.sum 20 21 0x9c3226424224040182e03400064883041e324081802c38052064581505a7745c26060480622406e130700c07c904862444602c0e) (.step 42 (.sum 12 3 0x81c85485a) (.sum 18 21 0x243227090a40407220904a31078cc08180b064120d068e052781501c587b17098604818840700c1f2448625118140e)))))))) (.sum 16 20 0x143234242404301c0c884048341e3408443620521c58945c30606062306e20704072307ec4863446))))))))))) (.step 56 (.step 63 (.step 61 (.step 22 (.step 59 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 16 17 0xc4041c3034440c884c1e8c0a2408302c343c24121456545c606c3076307ac4868c0e) (.step 54 (.sum 16 17 0xc4041c3034440c884c1e8c0a302c343c2c125c5c645e286c3076307ac4868c0e0c14) (.sum 16 17 0xc4041c3034440c884c1e8c0a2408302c343c24121456545c645e886c3076307ac486)))) (.step 65 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 16 15 0x64040c884c1e140a5408302c24121456845c606c3076c48664203446140e) (.step 54 (.sum 12 2 0x86c882) (.step 48 (.sum 16 16 0x1c2464040c884c1e740a3c08302c241214566c5c645e1860706c3076c4863446) (.step 48 (.sum 16 17 0x1c2464041c000c884c1e140a5408302c241214566c5c645e1860706c3076c4863446) (.sum 16 16 0x1c2464040c884c1e440a3c08302c241214566c5c645e1860706c3076c4863446)))))) (.step 65 (.sum 16 15 0x64040c884c1e140a302c2c128c5c645e30765882c48664203446140e0c14) (.sum 18 14 0x490101c8837078d408140b0541209159e45c491789076a02092420251181440)))) (.step 22 (.sum 18 18 0x890105c3005220941e1f0290418580b0541259069c45c31178606e2c1e984863108064461f0381414) (.sum 19 19 0x16101052181502b089101b0d1560f1540a388101506150161843c208243506a8a2e3045e280f4341fb024342420))) (.step 37 (.step 66 (.sum 15 11 0x70cb203302a40959069a2b345c40dcc1ea442340e) (.step 36 (.step 59 (.step 22 (.sum 18 16 0x310101c300d1100c88b81204c1e39020302c0d0f254121917830700c1d8888431218c414) (.step 22 (.sum 14 10 0x30d2048307941880b2412d06945c41f9414) (.sum 16 13 0x64441c346048204a1c1e3418602c6412941a345c4076307e3414))) (.step 49 (.sum 22 19 0x884326110182044451c0a80d4883681284e41e04f098e84081390f0d1412a390689c45e606188ba0764401e9384860b90809d414) (.step 48 (.sum 19 14 0x7a123c4040387c152216a0f1ec081f8240b159ca2f0f0603c0ecbe213ce431e446) (.step 48 (.step 22 (.sum 16 16 0x1c2464041c000c884c1e5408302c241214564c5c1860606230761084c4863446) (.step 22 (.sum 14 10 0x30d2048307941880b2412d06945c41f9414) (.sum 19 19 0x3f0938202164304c0563f0001244440482483c39022020c4c02c18878a904ab62e0f860300c4b01c182431a420))) (.sum 18 20 0x70c8642449010302a09220204a31078342639020841219068145685170606060188e0760c1e82884c1218c446))))) (.step 49 (.sum 23 19 0x24d0c89322224c02a00b87c0c52213482418804a2ba83c0b90989a60412643c9308349051796b03106206e24c0f47222124ee43081414) (.step 22 (.sum 17 19 0x70c8c8086444481505222c090604a4a0f11020e820602c321e4906868b8345e48310c1e871098486) (.step 22 (.sum 17 20 0xe190511030540c882a1a2c12020949c1e68160d0f34834245c262f0618860f4a07e10423121848403c14) (.sum 16 19 0xc3244044444482a0c88b048404a4c1e1c083c10302c343cc41a7c5c1c5e4862107ac4862420)))))) (.step 14 (.sum 22 19 0x2ac323710110682b8340700ec3e083220dec3455107857c262e1020c343c15b049bd41a9a71716945e1541e9bd07ec6b218c3420) (.step 42 (.sum 22 19 0x2ac323710110682b1400700ec3e083220dec3455107857c262e1020c343c15b04a0d0549a71716945e1541e9bd07ec6b218c3420) (.step 59 (.sum 13 3 0x212b0a8876) (.step 36 (.step 52 (.sum 15 10 0x12020c3080903029a09245c40d041c06071414) (.step 48 (.sum 22 17 0x2fc3203d090824060070f80548880c1202d41e3ff021934120e51780f0602f81a01e07617c1e879c8607911882414) (.step 48 (.sum 21 21 0x1a432026120e1018480564801c02600011222840901804a0c20f01909979810edc121822f012181600d03407a302430790803088c3cc14) (.sum 23 20 0x7d86403d0905f20302d02b0b40380030f802a4448304803c09408d07802a131d4c086ba8240ed178078301540680fa0f41e32180f223109414)))) (.step 48 (.step 22 (.sum 21 19 0xe50c8108484e406066440e50d22c090a9c1e3aa041650417a0587241a4b22f020180960ec7207a3903f4b1218ec8404b446) (.step 22 (.sum 23 19 0x20d0c80b21210a40602b91052b0d12402420c41e010830c780b2d9a0d10245e02c0c02041d88303d29507e40890c2a908040a230ce414) (.sum 22 21 0x714323710910a40663c0ac0fc884e30d0fe0487110798f40a1410631e02c9c5068ba45e3701805d0763881ea7107e5d12186842017511841414))) (.step 48 (.step 22 (.sum 23 22 0x5ba190184241a480c1800ac0c20002bc881ce868e281202002526ec1e36681045d0416981610e41a4148bc0601806283b16e07a39c0fd051218d5210105446) (.step 22 (.sum 20 22 0xa43201c24104060602b01c000248820434340480404a3241e4c02c8041a06c5c1845e01860080761407a4007e30486124200c44612414) (.sum 19 22 0xc612544040c861880acc60005488588686812aca0f30408ec058110f0a2090a41aa78b8f1178c4300c070b00fde121a62101a446))) (.step 22 (.sum 20 20 0x1d432084242640606c881d4348e04857c1e394082d4106102c3a41a4e45e08060270763a07a3a07e9c4862e420274461040e) (.step 22 (.sum 21 21 0x27432032121090181805607c883861a30012010094b441e8701675d068308b85a45e030300941d89c0f4e107e5a2431090805a88c42414) (.sum 23 21 0xae4322c484861901962015819c88420868648120148252f5c1e0a88314340b1d2a0d13245e2c40c01c01d8ae03d42007e4c890c2dd0804ca23063414))))))))))) (.step 14 (.step 53 (.sum 14 9 0x240430c102b8071c0a504a06a41c0c0e) (.step 62 (.step 57 (.step 41 (.step 22 (.sum 16 18 0x6404202b14160c882c34741e940a24082410802c6052645e806a306e507cc4863446740e) (.step 22 (.sum 17 18 0x1910c486083f181c0c8bc845c062c0c148687834302016110786834241812092903948152404) (.sum 16 18 0xe404243054160c880c34541e940a402ca052645c645e406a306e4070107cc4863446940e))) (.step 49 (.step 22 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 17 18 0x18808682b0a441b0d1f83c3c3892051d0202821302c321e281a980d83872683e612185840bc0e) (.step 54 (.sum 16 18 0x6404382b0c883c34841e2c38940aa02c343c1052645e406a406c2872707cc4861c205c0e) (.sum 17 19 0x390101860502b1a0b05220d868fc1e321c4f028e811302c321e3117900d4e86c0838181c9a0f98486)))) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.step 65 (.step 52 (.sum 14 8 0x9010c30302945c81a10704208c0e) (.step 59 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 16 18 0x64049444202b54160c881c34641e940a4408602c343ca068406a606c9076307cc486740e) (.step 54 (.sum 12 2 0x86c882) (.sum 16 18 0x64049444202b54160c881c34641e940a4408602c343c645ea068406a706c9076307cc486)))) (.step 45 (.sum 16 19 0x6404202ab40074160c884c1e24385408302c1412b05a645e2062206a20723076c48674203446) (.step 45 (.sum 16 18 0x6404102a54160c884c1e24386408302c205aa45c645e1062206820723076c48674203446) (.sum 12 2 0x81c85a))))) (.step 65 (.step 61 (.sum 17 17 0x164041618080ac482c14884a0f1b028c058643c22094d17188bc507a38416121988404c0e) (.sum 19 19 0x1d0c8b2032402a9682c03220260f234380605868148122e0645e480c4101a81837230721c0f448208624303446)) (.sum 17 17 0xe4040618080a9482c14884a0f03028e810602c321e4d17188bc806a08386020988402c0e))))) (.step 51 (.sum 20 19 0x9c404184303902a7241601c3e054882d41e3bc380fc120e052a9c5c39062690661e06e300703b87279c860ec201e446) (.step 22 (.sum 19 19 0x9901006181382b069104f0d1760f0bc386f8145502012083902c2487890188e03501070170e49c1f2424306c20) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.step 65 (.step 59 (.sum 17 18 0xc80934441015e505819106c345a0f250294821002c1a1e1818b00d53076683e18209890c140e) (.sum 19 19 0xa90101a181e02a9682c0b220b60f23438308103c0b0121e0a4126c8b8781883038230721a0ecf121842100d446)) (.step 65 (.sum 16 17 0x6404402ab4160c884c1e5438240a302c343c2412745c6062506650726082c4861420) (.sum 17 17 0xe4040618080a9482c14884a0f03028e810602c321e4d17188bc806a08386020988402c0e)))))))) (.step 48 (.sum 19 18 0x3a120c40442057080700a440641e3981407099221b0643c0482431170622f07060080d4901c8c2430e420) (.step 48 (.sum 23 19 0x2ad0902d2022ac02bab00382ad00003e4404241e00388407b02002a0c2b84360308781691785583002006a5700e438721812210009c40) (.sum 19 18 0x3a120c40442057080700a440641e1d81407099221b0643c0482431170622f07060080d4901c8c2430e420)))) (.sum 18 18 0xb10105430540a91416092205c1e39020d418310f0841233163345c61178a070641f3048631081540e))) (.step 62 (.step 53 (.sum 14 11 0x240430c102b8071c0a504a06a41c207c81f8c0e) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.step 64 (.sum 20 19 0x4840401c302702a1d01c4e41605c8822c1e00c4225c081a43c0ec582906a4206c030701d07e6a08086c861a4202740e) (.step 59 (.step 22 (.sum 14 9 0x102b4070c34307940a40b207c41f9080) (.step 22 (.sum 18 18 0x522184862c1c0606e301b1c45c191185c30580b0c42025079641a410601414150487c0e1f02a2404) (.step 65 (.sum 13 13 0x1444415d059868c1e605304205906a83b41f1100882) (.step 65 (.sum 18 18 0x890101430140a994160b2216c1e3c0b0e43cc1171406a781b0106e081c12082f1219f42005118540e) (.sum 17 17 0xe4040618080a9482c14884a0f03028e810602c321e4d17188bc806a08386020988402c0e))))) (.sum 18 20 0xa90103430280a8f01c510582c883d0798408090f0a4121f163645c781b06070341d8f07ef1219c42035118a40e))) (.step 54 (.step 64 (.sum 18 20 0x890101430500a8f01ca10582c883d078e43c1f161e45e501a9206c041b820703c1fb0080f1219042005119440e) (.step 59 (.step 65 (.sum 12 2 0x86c882) (.step 65 (.step 45 (.sum 12 3 0xc0085a880) (.step 45 (.step 51 (.sum 18 20 0xb90107430280a8901c510581c88250784c580816b045c49179e066201a8906e381c0907e91219242025118a40e) (.step 61 (.sum 19 17 0x784041e860791100a1f054885083cfb02816131e43c220b541171d22f1106c3c0ec781ebca434640e) (.sum 17 20 0x2a19390186888202a180e110581910341e1a1e0716040b4645ee0330c1d940f4307ea04040209890c240e))) (.sum 12 4 0x81c85a87c87e))) (.sum 18 19 0x1240409110702a14070e41607220ac1e031080c0a090f02c5875171245e241a8886c081d8507e9a2087c0e))) (.sum 18 20 0xa90103430280a8f01c510582c883d078243c290487c58d9171e45e601b06070341d8f07ef1219c42035118a40e))) (.step 66 (.sum 13 4 0x60551710d8884) (.step 60 (.step 59 (.sum 16 19 0xe40424305444402a301c84160c88341e543c1c58645e406a406c407050764078307e5084c486) (.step 48 (.sum 19 14 0x7a123c4040387c152216a0f1ec081f8240b159ca2f0f0603c0ecbe213ce431e446) (.step 48 (.sum 18 22 0x1d092a4040d0c0a02a3c0707400510582c883d0798408090f0a4121f162f45c791787060981b06070341d8f07ef1218d446) (.sum 20 16 0x2fc24784040343e0a4885a41e2bc081f41205456f2c5c7245e2f8605f07646078f34865f4465f40e)))) (.sum 16 17 0x6404302a301c64160c88341e1c0a540814121c58645e206a486c6078307e2884c486))))))) (.sum 18 18 0xb10105430540a91416092205c1e39020d418310f0841233163345c61178a070641f3048631081540e)))) (.step 62 (.step 42 (.step 14 (.step 57 (.step 41 (.step 36 (.sum 14 5 0xc0c80720483029412) (.step 23 (.step 64 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 25 16 0x216191ca901002a0540e002e05b00e005b0f815e91024f0482ee20f012d1086ff81080706c04283835b82023eb90c01540e) (.step 54 (.step 65 (.sum 12 2 0x86c882) (.step 65 (.sum 21 17 0xb4404064150640b80987c0f4882082421d078038243205255a2f1681ba4910063082b6643209080b488c0cc0e) (.sum 21 12 0x3f20202b220b483c04c4203a0c061048fc8bc3386c788404d22081188004414))) (.sum 17 17 0xc286202140a9482c148840241907888141c2622043014988bce06c303740203090c6446)))) (.step 50 (.step 65 (.sum 15 8 0x18503031017401c282051720323082) (.step 65 (.step 45 (.sum 12 3 0xc0085a880) (.step 45 (.step 66 (.sum 14 11 0xc32901902a905885a717107022098845038c14) (.step 22 (.sum 13 8 0x815c071868c1ea0540b20f9080) (.step 22 (.sum 16 18 0x640494160c884c34941ec02cc41a6052705a645e306e907c708010827084c48634465414) (.sum 17 17 0x6404aa0b032209868941e601648148e0b4645e1837241f0e1001082384231218688c5414)))) (.sum 12 2 0x81c85a))) (.sum 24 15 0xbbc28690404075c0c1af02e38501c01243e08c4880dd0484b041e03c442c8f45c66c45e49d064e5e08204640e))) (.sum 20 18 0xe4322c4062402b4a02e9201c014880641e1fc0a01c26214100c0520c45e420640606e1c070620801848606446))) (.step 66 (.step 50 (.step 65 (.sum 14 6 0x30a245c81910822210c0e) (.step 65 (.sum 15 10 0xe196406405420b8a0030702104c210e071414) (.sum 23 18 0x276141ec40403205c320070192000294880920905850780822102c0527e48b87b1178b903201606e93c1040591180ee20035c0e))) (.sum 14 8 0x30ca40650294088191070621140e)) (.step 64 (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 19 17 0x2a4040e82c050f81e4403c3420090890780a21104081c0a4a01b038370707c681001c212d24307446) (.step 54 (.step 65 (.sum 12 2 0x86c882) (.step 65 (.sum 19 19 0xf101018150302e24038190000e1f054885a83c170e04e0907052728bc781b82c396488054105e72197e101e446) (.sum 21 12 0x3f20202b220b483c04c4203a0c061048fc8bc3386c788404d22081188004414))) (.sum 17 17 0xc286202140a9482c148840241907888141c2622043014988bce06c303740203090c6446)))) (.step 22 (.sum 13 8 0x815c071868c1ea0540b20f9080) (.step 22 (.sum 18 20 0x110a1240409030202e240704400072201c3410120f41e300b1205230151245e241b8307c702015084912189446) (.sum 18 19 0x442849010240c080b8901c110001c88070d040483d078c02c78149245e241b8307c702015084912189446))))))) (.step 53 (.step 39 (.step 45 (.sum 13 9 0x82aa0b50e182484e829216a0d5072) (.step 45 (.sum 13 9 0x82aa0b50e180484e829216a0d5072) (.sum 12 2 0x81c85a))) (.step 39 (.sum 20 19 0xe4322c4064302a86416014880641e4243801c2625408044124784e360520545c0c45e0606e1c070420721848606446) (.step 39 (.step 45 (.sum 17 18 0x1850c404481519002482c1488320f210e0384c8408321e11049c09c2052a02d3117900e4a486) (.step 45 (.step 22 (.sum 14 11 0x141630d0c1e90e140840b2052416a06a81c907c) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.step 40 (.sum 13 9 0x82aa0b50e1804850829216a0d5072) (.step 40 (.sum 19 18 0x3a19164064c0553d058064404c1e4e8705102018160343c4c0a084148102d0445c0c8bc381c138390c486) (.step 40 (.step 23 (.sum 12 6 0x82e81cc3885286a872) (.sum 19 18 0x62020402b1305d380710600014881283c310e11604014100c058190f070271b850188bc701a860390a486)) (.sum 13 9 0x82aa0b50e1804850829216a0d5072)))))) (.sum 12 2 0x81c85a))) (.step 23 (.sum 12 6 0x82e81cc3885286a872) (.step 49 (.sum 25 18 0x915864ee2406b6960000250f808c91025841e00f22101050e15d28100a3412b694274ab014866c8bd6d286248a83801041cbc0390d26b420) (.step 40 (.sum 15 15 0x30c9203182a105c407261c2412409cc143029606a20e121c92431c20) (.step 40 (.sum 26 18 0x122b0c8ee2406682300000943e011922025841e00791080414382ba50200a341268221396d28504ab014833606224541c004107284df21926b420) (.step 40 (.sum 22 17 0x44321110108f02b12e0bb7a01c717000074880f1078034423f10205484e368140540624441a80807047721804c40) (.sum 15 15 0x30c9203182a105c407261c2412409cc143029606a20e121c92431c20))))))))) (.step 49 (.sum 27 18 0x6a2e1920b24064dee05537b905803a61f01b34881e5083c008d10842421c0a41c08354c82021210f09bda2f26f70627eae0d46a2c1c042403929ebc86) (.step 22 (.sum 23 17 0xd743223880c78d058182440f1c3452983c0351089b20419d4105360581a90f12022f46c06a35c0e078c1f260a4306a420) (.step 22 (.sum 13 9 0x141661a307a87102ca0d414a0e507c) (.step 59 (.sum 17 18 0x286424043a22180aa282c0c88061a15078c820402c1a1e19170c0c5006a10381c1d820f8c486) (.step 51 (.step 23 (.sum 20 19 0x12c32164044702aa002e084883941e7243807c26564101202c6045c02c5e5d8624c06a250707207230076c048630446) (.sum 18 20 0x30c90404660a8782e3d0001c88370798c3835040902c85171206278198806a041c18872241da44860b0809446)) (.sum 16 18 0x24322406502ad4160c884c1e6438a408302c343c2412145c145e5062d06640706072c486)))))))) (.step 48 (.sum 19 20 0xc8643f09062032e02bb803805220320f29c0a0384ce90d84e090c45e1f0c0181b860383a0723090c21080322305c14) (.step 48 (.sum 23 19 0x3c50903f20200340c788057e5007078a0000ac880b083c01310800a1302fc08016830f110d80a20907e45e1e20c0f101c89a643008c40) (.sum 19 20 0xc8643f09062032e02bb803805220320f0ac0a0384ce90d84e090c45e1f0c0181b860383a0723090c21080322305c14)))) (.step 66 (.step 50 (.step 65 (.sum 14 6 0x30a245c81910822210c0e) (.step 65 (.step 45 (.sum 13 5 0x14006054169108c0e) (.step 45 (.sum 14 11 0xc32901902a905885a717107022098845038c14) (.sum 12 3 0x81c85485a))) (.sum 17 15 0x190102056301c0644050d0b83c140a1a2639170c8bc2064103e4420811080c40))) (.sum 14 8 0x30ca40650294088191070621140e)) (.step 63 (.sum 22 19 0x2ac323710110682b1400700ec3e083220dec3455107857c262e1020c343c15b04a0d0549a71716945e1541c1bd07ec6b218c3420) (.step 48 (.step 41 (.step 50 (.step 23 (.sum 16 20 0x14322404402e701c64000c88341e6422605240541c58645e6060c064306e2070307e6084c4863446) (.sum 16 20 0x6404202a102e701c64000c88341e4422605240541c58645e4060c064306e307e6084c4863446140e)) (.step 36 (.sum 14 6 0x303201c8120c0a504a054) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 23 17 0x31240416e82c0710f820e4405bc342b0090a9d078012211724085b40a45b01916d03616d06e16e0f86ec2132524316d446) (.step 54 (.sum 16 20 0x1c32202a301c44160c88341e241240521c58645ec064906c306e3070307e1884c48624203446240e) (.step 22 (.sum 16 19 0x6404202b101c0c881c344048641e940a4408602c60521054645e4064706c306e307cc4863446) (.step 22 (.sum 16 19 0x6404202b0c881c344048641e940a4408602c541a60521054645ea064706c306e307cc4863446) (.sum 16 18 0x6404202b54160c881c344048641e940a4408602cc052645ea064706c306e307cc4863446)))))))) (.sum 21 19 0x12d0c8c8848d24060280e0090f80f9104141e3e20406104a6c0a402c580522e159178c80c02d06e4b0380141f96c90c2d446)) (.step 48 (.step 41 (.step 50 (.step 36 (.sum 14 6 0x303201c8120c0a504a054) (.step 45 (.sum 22 18 0x4c9012634003dd0581443e0672207bc342f01216141e3e414a6305a429178f50642641b8f707c9e12183942026511834414) (.step 45 (.step 49 (.sum 14 6 0x5000c225170860818a064) (.step 22 (.sum 19 21 0x343206848880ac92000148844868ad0783e114a02c2c0b411178543008062ac0c8181b830384407c0610861218322312414) (.step 22 (.sum 18 21 0x6404480acc40003220ec344d0786422800b1941a1814870542016860601818880640c1b9d07c04210c4860d1186414) (.sum 18 20 0x19011202b31001941603220ec344d0786422800b260522016860601818880640c1b9d07c04210c4860d1186414)))) (.sum 12 3 0x81c85485a)))) (.step 36 (.sum 14 6 0x303201c8120c0a504a054) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 23 17 0x31240416e82c0710f820e4405bc342b0090a9d078012211724085b40a45b01916d03616d06e16e0f86ec2132524316d446) (.step 54 (.sum 16 20 0x1c32202a301c44160c88341e241240521c58645ec064906c306e3070307e1884c48624203446240e) (.step 22 (.sum 16 19 0x6404202b101c0c881c344048641e940a4408602c60521054645e4064706c306e307cc4863446) (.step 22 (.sum 16 19 0x6404202b0c881c344048641e940a4408602c541a60521054645ea064706c306e307cc4863446) (.sum 16 18 0x6404202b54160c881c344048641e940a4408602cc052645ea064706c306e307cc4863446)))))))) (.step 23 (.sum 17 22 0x28641c241202180ae005df01c0e0003220683c641030297015038b04c5c322f0618060dc2070183f31218c8403446) (.step 49 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412b8b0148cf645e3a70183c3986218881b97160706c75218622446) (.step 50 (.step 53 (.sum 17 11 0x70908056202ec00e17000c0a58054062e06180c0c8806a) (.sum 18 19 0x1c2449011002a100b8901c270001c8825078c410250f04c58771701860481895064501a8907e912183420)) (.step 45 (.step 39 (.sum 18 22 0x190c8cc24200a8c01c49001041609220c41e2104a404e681486458a6168245e32181606218190c06e301c0c07ec1218c446) (.step 39 (.sum 26 19 0xb8b4323a710920d04063a7100003343e04752208ca41e0029108098c2685150203bd412f0e613ae2c05233d9178e9c06018881b97160706c75218622446) (.step 39 (.sum 16 19 0x14246404340014160c880c34341e14264408243c2412704e905a645e1060106e107c54861446) (.sum 23 18 0xd220202082b00605c1640726aa0002348825883c03d10862604042c1238f09c0d41482c82a30785a3480c56d32181aa10016c40)))) (.step 45 (.step 40 (.sum 19 22 0x7a19174242480c380a8a80e1c41607910550798a0148050640a42b160702d0845e2e0c088188c0321506e3c0e0541faa24315446) (.step 40 (.sum 19 22 0x8219164245c80c180a8480e164001882c072204a0f32408b20a118148262c0605a1a8bc5818028310906e400e0241f9224309446) (.step 40 (.step 22 (.sum 22 21 0x5d424511011c302b7dc071f040006d220c7c346e307802442b0d0222102c64c140680527dc1506605a174181440622181b98f07ca4921886446) (.step 22 (.sum 20 20 0x20424124047c82b2040001c883e4344b41e00c4209c087f02c0244c800527d0540405a0ec5e20060038627c07c28c8600c14) (.step 59 (.step 39 (.sum 12 2 0x84e850) (.step 39 (.sum 12 4 0xc00c0884e850) (.step 39 (.sum 18 19 0x1840471110802b020b89c000922024345107bbc08400b0c43c7013a48501c169845eb8191c076101f14486) (.sum 20 20 0x54404834447c02b0401cd04000748838c3474c1e03442c34088302c4304e8d050040541305a5406299064830767107cfa486)))) (.step 51 (.sum 17 20 0x1612310108054202e700e1b0002910641e42042015068b11c5c14303018880cc6076303f6121848406446) (.sum 21 22 0x6a864224241920306c070448003641606e441b107a188103602c2821e0371606c0b41a45e1103022018ab40cc6a0700083b06c1fa8890c01446))))) (.sum 19 22 0x7a19174242480c380a8a80e1c41607910550798a0148050640a42b160702d0845e2e0c088188c0321506e3c0e0541faa24315446)))) (.sum 12 3 0x81c85485a))))))) (.step 41 (.step 50 (.step 23 (.step 65 (.sum 15 9 0xc28181880ba00e141080a851720323082) (.step 65 (.step 49 (.sum 16 22 0x1c32202a301c540044160c88341e5422241260521c58645e5060c0626064306e3070307e40825884c4863446) (.sum 16 19 0x6404402e701c24000c88341e2422605240541c58245e20604062306e307e20823084c4863446)) (.sum 24 18 0x5b4283b4404065c0c18002e37a01c00843e04f4882c041e003c2606444c2ec0523160543a445e17606e89c08227c084176446032440))) (.step 64 (.sum 16 20 0x6404602a202e701c44000c88341e305240541c58645eb064306e307ed080c48634203446440e2414) (.sum 17 20 0x3202040a8505d301c2a0003220683c0c261a081814a40a80c58322f1019060dc107e48401c211890c3446))) (.step 36 (.sum 14 6 0x303201c8120c0a504a054) (.step 54 (.sum 12 2 0xc5e86c) (.step 54 (.sum 23 17 0x31240416e82c0710f820e4405bc342b0090a9d078012211724085b40a45b01916d03616d06e16e0f86ec2132524316d446) (.step 54 (.sum 16 20 0x1c32202a301c44160c88341e241240521c58645ec064906c306e3070307e1884c48624203446240e) (.step 22 (.sum 16 19 0x6404202b101c0c881c344048641e940a4408602c60521054645e4064706c306e307cc4863446) (.step 22 (.sum 16 19 0x6404202b0c881c344048641e940a4408602c541a60521054645ea064706c306e307cc4863446) (.sum 16 18 0x6404202b54160c881c344048641e940a4408602cc052645ea064706c306e307cc4863446)))))))) (.step 22 (.sum 24 21 0x37343247a4246524068f402ba0101c09fc883f3c3495d41e0324427f2408a1402c1e8412fe6052a0105477a45e47a06010106e6e60707e707cfee486101446) (.step 22 (.sum 21 21 0x15432242120d90192005602c8822e1a17107830830b202c0520907506a200a4950540f22f1201801e0dc2a0704583e0f12181c8400f446) (.sum 23 20 0x252864cb90915f20365c02b02a82c0a32218561a46d41e0148842990235c016084412a640a47991799703006706e4a40e18541f1ff243067446))))))))) (.step 63 (.step 22 (.sum 22 17 0x924324410181a4882a70d193c1e52d021b102c1790f0fd4120f91311541a4e11792407054c1faae486179080b4414) (.step 22 (.sum 18 17 0x4432290180c88370d1241e15062302c0d0f10412f9068145c1917880706c1f8c4860d080e414) (.step 59 (.sum 23 20 0x1768646b901a09a2221602b035910bcb0d13ea0f0b24260e08310b00b04fa1e1ba412bca8344f9178bb038413076bca0fc9f12185c210150414) (.step 48 (.sum 22 21 0xfb4324b3093024067bc0ac13c887cb0d15841e29509a18418f780b0b7c12f95068ea45e4b2181f60701d41dbe507e751218164201d511869c14) (.step 48 (.step 51 (.step 37 (.sum 16 18 0x640454440c883434504a7c1e902c343c3412f41a5456a45c645e4066607cc48674201414) (.step 49 (.sum 14 9 0xc24300241880b241a8151c5c2182062) (.step 39 (.sum 18 22 0xf0c8e42409019f02b05221343418129c41e0300ac02c23049441a3a138a45c07178e0602a1887070981f98486191184c14) (.step 39 (.sum 14 9 0x8607172054813a02c309241a9060c00) (.step 39 (.sum 15 20 0x484990114158c88486970786135402781140b1a1e24128835c138e2b2c5cc8bc818203f5486) (.sum 20 21 0xec24304041e02b22c0004488104340604a3441e184082a02c0443c094120e44c1404e0345647c5c0e860300622007e8248606446)))))) (.sum 16 21 0x24320c242406202b0c000c880c34541ea408402c343c2412141a0c5c645e0860d0664070107ec4865420)) (.sum 20 21 0x1543230c24364065302b02c883ec345541e18418a402c21c127b41a1e45e308602a0700f0760207c7b07e3c4860f4460e40e17c14)))))) (.sum 12 3 0x85487c87e))) (.step 49 (.sum 17 18 0x1850640440151d05819105408320c0904898b1145c322f1e18860dc907c624319080688c140e) (.step 29 (.sum 18 18 0xb10105430540a8a03a45058248817078e40835060c43c21048cc58cd170345e54189907cc1218c420) (.sum 12 2 0x83a87c)))))))
  ⟨⟨⟨⟨⟨⟨a7,d7⟩,⟨J,E⟩⟩,⟨⟨d8,d3⟩,⟨V,w⟩⟩⟩,⟨⟨⟨e0,j⟩,⟨y,a9⟩⟩,⟨⟨d9,p⟩,⟨a5,⟨d0,r⟩⟩⟩⟩⟩,⟨⟨⟨⟨d4,C⟩,⟨d5,G⟩⟩,⟨⟨W,f⟩,⟨rowX63,L⟩⟩⟩,⟨⟨⟨B,c2⟩,⟨e1,d2⟩⟩,⟨⟨a2,h⟩,⟨b1,⟨u,d1⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Q,t⟩,⟨c4,c5⟩⟩,⟨⟨old62,plusadv12⟩,⟨plusadv14,plusaug104⟩⟩⟩,⟨⟨⟨plusaug107,plusaug14⟩,⟨plusaug18,plusaug2⟩⟩,⟨⟨plusaug26,plusaug29⟩,⟨plusaug33,⟨plusaug35,plusaug55⟩⟩⟩⟩⟩,⟨⟨⟨⟨plusaug56,plusaug57⟩,⟨plusaug75,plusboost62⟩⟩,⟨⟨pluscut0,pluscut1⟩,⟨pluscut10,⟨pluscut12,pluscut15⟩⟩⟩⟩,⟨⟨⟨pluscut16,pluscut19⟩,⟨pluscut20,pluscut25⟩⟩,⟨⟨plusintI,plusparA⟩,⟨plusparK,⟨plusyz,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67EbFlat (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤14*k-9*l+12*s+10*a+8*d-11*o+24*(a%2)+24*i-12*b+12*H+12*v:=by
 have old62:=row_g r pr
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine tree67EbFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ey;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end
