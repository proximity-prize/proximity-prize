import ProximityPrize.SubmissionLower.PackedJet
import ProximityPrize.SubmissionLower.JetDispatch
import ProximityPrize.SubmissionLower.PeakLinearBand7114
import ProximityPrize.SubmissionLower.JetCover3
import ProximityPrize.SubmissionLower.JetCover8
import ProximityPrize.SubmissionLower.JetCover13
import ProximityPrize.SubmissionLower.JetCover18
import ProximityPrize.SubmissionLower.JetCover23
import ProximityPrize.SubmissionLower.JetCover29
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
namespace Aster71.Step14
open Bevel PackedJet
set_option maxHeartbeats 36000000
set_option maxRecDepth 40000
private theorem K0a0:JetCovered ⟨4,6,2,1,0,0⟩ 2 524284 1175366:=
 Jnext 887239 [(s1486,72423,[0x77f56c5a89840e,0x79406c240a0087,0x7b986c090ae797,0x7e4bec168bed55,0x2017084c08ccb738,0x81206bbb4d0179,0x81d6eb9ecd4839]),(s1487,72925,[0x1238084246bb1cd89c6])] Kq (
 Jnext 985222 [(s1488,73227,[0x6038085e5ebbc4dd2bd]),(s1489,73529,[0x8a38087b16bc7ce1d85]),(s1571,73773,[0x130380893f6bce0e61aa]),(s1572,74192,[0x2da3808b3aebd44e94d3]),(s1571,73773,[0x83808a986bd78ede60]),(s1573,74333,[0x256a3808ca7eb054eeaa9]),(s1572,74192,[0x2bd03808c50ead7cef888,0x2f103808c7c6ac40f0885])] Kq (
 Jnext 1066185 [(s1574,74496,[0x30523808dbceaca4f1aee,0x30563808df76acacf3007,0x30483808e39eacbcf47fe,0x30663808e856acbcf6308]),(s1575,74979,[0x35f2380908ceac08f8109]),(s1576,75181,[0x36e238091a36ac50fa24d,0x36e6380920beac60fc6d2]),(s1577,75403,[0x37923809348eacd4fee58]),(s1578,75641,[0x380a380949fead5d0186b,0x37f638095216ad75044c8])] Kq (
 Jcheck [(s1579,75892,[0x2f2438096966afb50731b,0x1800380972aeb3f90a49f]),(s1580,76152,[0x1efe38098b8eb35d0d7e9]),(s1581,76715,[0x21243809b73eb44d10cad]),(s1582,77060,[0x13a23809d7eeb7b1149cf,0x1f563809e296b595180fb]),(s1583,77428,[0x18f6380a04d6b7991bc8c,0x22a4380a0ef6b6051ef45])] Kq)))
private theorem K0a1:JetCovered ⟨4,6,2,1,0,0⟩ 2 1175366 1514301:=
 Jnext 1291977 [(s1584,78106,[0x1f4e380a43aeb82d222c5]),(s1585,78308,[0x1b38380a5b16b96925737,0x1388380a67bebb4929459,0x16ee380a7496ba612d45f,0x1810380a8046ba4d30d33,0x164e380a8b36bab53428a,0x194a380a93e6ba4936bf8,0x166c380a9c26bad93947b,0x16a6380aa34ebae13b6c8])] Kq (
 Jnext 1340147 [(s1586,79915,[0x1766400b1556b6b93d649,0x17b4400b1cbeb6b53f948]),(s1587,80135,[0x1864400b33a6b71941ec7]),(s1588,80372,[0x186c400b4c9eb7a944781,0x1882400b55feb7bd472f2])] Kq (
 Jnext 1432453 [(s1589,80623,[0x18c6400b7156b8514a07a]),(s1590,80882,[0x1936400b8dceb8dd4cf7c,0x1950400b9846b8f54fedb]),(s1591,81145,[0x1a1e400bb556b97952d76,0x19a8400bbfdeb9a955c7b]),(s1592,81406,[0x19c4400bdcc6ba51589a5]),(s1593,81659,[0x1ab6400bf8e6bac15b498,0x1b60400c01e6bac15db84])] Kq (
 Jcheck [(s1594,81899,[0x250480c19aebab95f644,0x150480c208ebb19614e4]),(s1595,82400,[0x100480c4f76bc396404e,0xb32480c568eb95165dcc,0x1c0480c5fe6bc3168747]),(s1596,82966,[0xc91c6bdd56a744,0x480c9a86bded6cc1f,0x8480ca38ebe056f242,0xcad4ebe2571b3c])] Kq)))
private theorem K0a2:JetCovered ⟨4,6,2,1,0,0⟩ 2 1514301 1650000:=
 Jcheck [(s1290,84351,[0x4480d22bec0d174726,0x480d2e96c0f577691,0xa74480d3b2ebe317a925,0x171e480d46aebacd7d7e1,0xd5306b91980a45,0xd6136b945844c9,0xd71ceb979888f5,0xd7b9eb9998b13f,0xd86eeb9b98df7b,0xd9a56b95992d4f])] Kq
theorem n2wJ:JetCovered ⟨4,6,2,1,0,0⟩ 2 524284 1650000:=(K0a0.join (K0a1.join K0a2))
theorem n2yH:JetCovered ⟨9,6,2,1,2,2⟩ 0 1179639 1950000:=
 Jnext 1416196 [(s1468,77727,[0x3d0e380a6796b24d3664b]),(s1597,145006,[0x42e6648c57eef5f853816b,0x42eae48c5ff0f5fa93a479,0x42e3848c6c5875fe93dab0,0x48c8848c7608f5c99405b1,0x48e9048c835675ccd43fab]),(s1598,78622,[0x3f1c480adf96a6b947d04]),(s1469,78942,[0x3ffa480b051ea7614cb47,0x4012480b1886a78d52b0d]),(s1599,79302,[0x4126480b48dea85159c03])] Kq (
 Jnext 1688609 [(s1470,79796,[0x42d8480b866ea94561a64]),(s1471,152752,[0x585d448e8176f6be96aeb6,0x25e4648ead9a779a974b46,0x23d5848edc0d77afd7f503]),(s1472,82919,[0x2022480cfbaeb58987ad9]),(s1475,84317,[0x252c480d8bc6b7a58fd0b]),(s1476,84986,[0x2526480ddf4eb91d96d0b,0x16fe780df566b4559c420])] Kq (
 Jcheck [(s1477,85418,[0x1df2780e3266b395a2694]),(s1478,86792,[0x1ec8780ec4f6b605a9473,0x204e780ee0beb60dafbcc,0x20a2780f00c6b655b719a]),(s76,88866,[0xfe316bb15bfdef,0xffc86b641c556a,0x10174eb42dcb3ac,0x103b46b475d354d,0x106396ba9ddc12f])] Kq))
private theorem K0a3:JetCovered ⟨4,6,3,1,0,0⟩ 2 524284 1326646:=
 Jnext 769199 [(s1600,70477,[0x7d726c8509e1da,0x7fa3ec428aad5a,0x380828b6c2d4bbcae])] Kq (
 Jnext 1007170 [(s1600,70477,[0x849cec278c7a8e,0x859f6c120cd6d4,0x174380860aebb90cfd82,0x8784ebd48d87d3,0x3b4380883febae8dcc2a,0x2280eb4bd54e6f5a,0x32c3808ae36bb68ec14b,0x2aaa3808b5deac10eee2b,0x2eb23808be46aa94f1fef,0x13cc3808c946b524f5e41])] Kq (
 Jnext 1128112 [(s1601,70751,[0x2e823808e3d6abacf9dc3]),(s1602,71058,[0x305438090246ac00fe42e]),(s1603,71675,[0x2d423809349ead4502efc]),(s1604,72028,[0x187e38095d46b1d9080bb]),(s1605,72390,[0x223838097ec6b1390d4ff,0x1316380990c6b425136af])] Kq (
 Jcheck [(s1606,74827,[0x1a3c380a4546b85919b41,0x2b9c380a54eeb5951e727,0x17c4380a6796b91924437,0x2060380a77ceb7d12926c,0x2b7e380a8426b6152ccc5,0x1a8a380a964eb91932734,0x1966380aa73eb9753791f,0x1212400ab30eb41d3b20e,0x113c400ac07eb4893f4bf]),(s1607,75730,[0x11ec400b13b6b65543e35])] Kq)))
private theorem K0a4:JetCovered ⟨4,6,3,1,0,0⟩ 2 1326646 1650000:=
 Jnext 1488606 [(s1608,76088,[0x17a0400b3ddeb58148d28]),(s674,76240,[0x1836400b5a26b5e54de33,0x191a400b6b5eb5f152e1e,0x19dc400b7646b5f156056,0x180e400b872eb6695af32,0x9a2480b9146b3895dab9,0x536480b9d1eb509613b5]),(s675,76240,[0x10d6480ba2feb1b9642e2,0x10be480bae2eb1e1677d9,0xc46480bbb76b3696b6dd])] Kq (
 Jcheck [(s675,76240,[0x107c480bc90eb2456f68c,0xfc2480bd786b2a973a3e,0x1568480be206b10d76b70,0x6ce480bf1ceb5b57b43d,0x552480c010eb6557fa78,0xc1096b269844eb,0xc2186b269894a2,0xc2c9eb05d8c8c4,0xc389eb041900fd,0xc41ceb0e192d4f])] Kq)
theorem n2wQ:JetCovered ⟨4,6,3,1,0,0⟩ 2 524284 1650000:=(K0a3.join K0a4)
private theorem K0a5:JetCovered ⟨7,6,3,1,0,0⟩ 5 917497 1584860:=
 Jnext 1154843 [(s1609,84339,[0x3dbe200905e6bb65004d2,0xc808fa38092f9b31ab27d0f920,0x121838094c5eb0c519f1a])] Kq (
 Jnext 1339943 [(s1610,73502,[0x141a380a0e06b5ed23234,0x1490380a286eb60d2b992,0x1430380a3eeeb64d32c2a,0x1446380a5056b66d3844e,0x143e380a5cfeb6893c437,0xe98400a672eb1b13f949,0xefe400a724eb1a943317]),(s1611,73869,[0x14b2400a980eb0b547226])] Kq (
 Jnext 1476313 [(s1238,74433,[0x151e400acd2eb1e94b4b6,0x152e400adaaeb2054f811,0x1570400ae7aeb2195388a]),(s1612,74909,[0x15a2400b16beb32d575ee]),(s784,75194,[0x160c400b3baeb3a15ae1d]),(s1613,75669,[0x16fa400b6916b48d5ddd4,0x256480b7176b3f5604fa]),(s786,75954,[0x1a8480b90a6b4cd633ac,0xba23eb5b5686d8])] Kq (
 Jcheck [(s681,76240,[0x6f0480bc036b3f96acdd,0xc74480bc7eeb25d6d0a6,0xfe2480bcfa6b1656f49d,0xeae480bd836b1d971cdf,0x105c480be12eb16d746aa,0x91a480beb5eb3bd7760b,0x1160480bf50eb1517a350,0xf56480bfeeeb2097d123,0x119a480c084eb1717fcb7,0xc12f6b17d82edb])] Kq)))
private theorem K0a6:JetCovered ⟨7,6,3,1,0,0⟩ 5 1584860 1810000:=
 Jnext 1640092 [(s682,76240,[0xc1b76b01586db1,0xc2aeeb0418b6e0,0xc3bdeb0619069b])] Kq (
 Jcheck [(s682,76240,[0xc4d76b059958bc,0xc5826afb5989b3,0xc63ceafb19c02a,0xc706eaf919faef,0xc79eeac11a2578,0xc8726ae95a6484,0xc94f6ac35aa5a3,0xca426ac35aed80,0xcb60eaabdb42c1,0xcc98eaabdb9e4f])] Kq)
theorem n2xL:JetCovered ⟨7,6,3,1,0,0⟩ 5 917497 1810000:=(K0a5.join K0a6)
theorem n2tX:JetCovered ⟨12,6,2,1,1,2⟩ 5 1572852 2120000:=
 Jnext 1800129 [(s1614,97033,[0x18ae480d11beb4ad978f5,0x186c780d210eadf99ba78]),(s1615,97668,[0x1916780d5cbeaed99fd8c,0x1916780d7076af05a513d]),(s1616,98349,[0x19d2780db34eaff9a9ef9]),(s1617,99052,[0x1aa0780dfda6b0fdaffff]),(s1618,99374,[0x13f4d80e22e6ac49b37a6,0x135cd80e32b6ac95b77c0])] Kq (
 Jcheck [(s1619,96673,[0xebbe6b3adbe933]),(s1620,91904,[0x1a580f1b8eb4edc6044,0x1192580f30b6b0cdcb24b]),(s1621,87054,[0x1e46580f8676af05cf865,0x1e1e580fa436af55d66dd]),(s1622,90729,[0x1a82b8112056ae41dc7f1,0x340b811494eb3b9e5016,0x43c60117f3eb405f0532,0xf046011bdceb245fd68c,0x1d586011e496af8a0593f])] Kq)
theorem n2yF:JetCovered ⟨9,6,2,1,2,1⟩ 5 1179639 1950000:=
 Jnext 1532921 [(s1162,184553,[0x4d01430cc06bf8a8d398d4,0x4cd8440d094076e454d4e0,0x3f4ee40d4b67f73255d8da,0x4252a40d788e772fd68b0f]),(s1623,178929,[0x4e03e40dc04e7727570e5e]),(s1164,168650,[0x515ea40e225f775c5763f8])] Kq (
 Jnext 1618268 [(s1624,161206,[0x2352888e5971f73117ba8d]),(s1625,155067,[0x5364888e8b51f5b95808fb]),(s1626,149712,[0x5593688ec19af5c918556c]),(s1166,147921,[0x5662e88ee1c375d8588375]),(s1627,81901,[0x224a880cbbb6abc18b15b])] Kq (
 Jnext 1720225 [(s1628,82513,[0x2f92500cf7e6ab058e456]),(s1167,83027,[0x2c1e500d2ebeac7d91f88]),(s1168,83274,[0x19ac500d5586afbd96f41]),(s1169,83552,[0x18de500d8286b0ad9cca2]),(s1170,84045,[0x1c24500dc736b105a3fa0])] Kq (
 Jcheck [(s1171,84641,[0x183e500e1676b355ab2a8]),(s1173,85440,[0x1b80500e767eb429b1e94]),(s1174,86929,[0x1f9c500f1a06b619b98d1]),(s1175,88866,[0x1dec500fe676ba25bfb8a,0xff89eb7b5c3a6d,0x100afeb679c7a1c,0x101edeb509cbfd3,0x1037aeb3f1d1857,0x1057aeb3f9d8b19,0x1067a6b809dc12f])] Kq)))
theorem n2to:JetCovered ⟨11,6,3,1,1,1⟩ 5 1441781 2050000:=
 Jnext 1627572 [(s711,89333,[0x4ef8003ef400b9106b0e9745db,0x3cc6400b9e56adad7a3f1]),(s522,90575,[0x4044880c0ef6a27582715,0x1702880c24eea8b5886b7,0x15e2500c35bea9058d5b3])] Kq (
 Jnext 1840311 [(s1629,75384,[0x1558500bff96a7fd93012,0x15f2500c16e6a81d9a1b5,0x1554500c3236a875a25e0,0x16fc500c4d1ea875aa72b,0x1546500c677ea8f5b2552,0x160a500c7d6ea909b8d37,0x15f2500c8ef6a935be008,0xd90580c9a06a56dc14b6])] Kq (
 Jcheck [(s523,76240,[0x866580cf5dea885c6788]),(s524,76240,[0x1038580d0366a699cc05d,0x1274b80d124ea0d1d0686,0x1660580d263ea535d63fd,0x103ab80d3836a0dddb8cd,0x1e0b80d4c36a515e151c,0x101cb80d5e9ea149e6c90,0xe50600d7296a1fdeca2a,0x1c6600d8d9ea5c1f47cf])] Kq))
theorem n2ym:JetCovered ⟨9,6,2,1,1,1⟩ 0 1179639 1950000:=
 Jnext 1402220 [(s1630,77727,[0x3cbe400a608eab75340ea,0x3c58400a9aceac15465c0,0x3cfc400ace5eac6d5656b])] Kq (
 Jnext 1620222 [(s1631,79796,[0x426c400b8c46b05d63855]),(s1632,152752,[0x49a4840e90f877f856e174,0x4bd0040eb1d0f7f7975514,0x57d3a40ec749f7ca97a0f6,0x4e39a88ed1fdf63757d215]),(s1633,82798,[0x207e880cd2deb40d7ef5a]),(s1634,83201,[0x212c880d005eb4c9828c0]),(s1635,83723,[0x43fe880d3b86aa9d87a27,0x3dec880d4b46ab998b8fd])] Kq (
 Jcheck [(s1636,84317,[0x23f8500d8f3eb04990a84]),(s1637,84986,[0x1e1c500ddf0eb26597007]),(s1638,85418,[0x199c500e2376b4819eefd]),(s1639,86792,[0x20b2500ebf86b5ada8480,0x1f36500eea3eb64db23be,0x21b6500f12feb665bb9a6]),(s466,88866,[0xffa7eba21c5306,0x458101cfeba79ccbf4,0x1ae858104c06b4a5d7446,0x1d9ab8106106ac6ddc12f])] Kq))
theorem n2t0:JetCovered ⟨12,6,2,1,2,1⟩ 1 1572852 2120000:=
 Jnext 1733539 [(s1640,176007,[0x544d088f1c91f5bf986b6a,0x462e688f2f2cf5fc58aca8]),(s1641,84588,[0x1932500d043eae5d90330]),(s1642,86690,[0x1b92500dbe7eb169955ae,0x1b80500ddd6eb1b59d30c,0x1b78500e055eb211a73a2])] Kq (
 Jcheck [(s90,90729,[0x2366501039e6ba7dad4eb,0x234850105c2ebacdb4653,0x236650107f16bb15bb8fc,0x10a106bb65c27e7,0x10c8a6bb0dcab69,0x10f0c6bb41d3094,0x111c56b611dc419,0x11609eb6a5ea94d,0x11b2ceb6a1fbb78,0x11e20eb5f20593f])] Kq)
theorem n2yU:JetCovered ⟨9,6,3,1,1,1⟩ 5 1179639 1950000:=
 Jnext 1449306 [(s823,86820,[0x3886300a3eceb5653c37d,0x367c400a7906a96550a2a]),(s537,88429,[0x1d68400b12eeb0d561d59])] Kq (
 Jnext 1680911 [(s825,87405,[0x221c400b6df6b1bd6acd1]),(s1643,84404,[0x30bc400b9a86b01973a1c]),(s826,82784,[0x40fc400bc37eae5579190]),(s539,76240,[0x3f6a880c010ea3157e7fb,0x3f7c880c1436a34183ed9,0x3fa8880c248ea2fd8890b,0x1860500c384ea8f58e234,0x1d02500c4bfea87993f82]),(s540,76240,[0x1cc6500c5d16a8dd9a60e])] Kq (
 Jcheck [(s540,76240,[0x198c500c78aea99da279f,0x16c2500c9636aa51ab1b9,0x1682500cb2beaaa9b35ad,0x16d0500cccb6aad9bad39,0x16f8500ce2e6ab05c1279,0x42a580cf7b6aa19c73b5,0x10ba580d0c5ea6b5cd5b8,0x1654580d221ea555d3c1a,0x1350b80d35f6a0e1d9954,0x17c4580d3ee6a565dc12f])] Kq))
theorem n2ut:JetCovered ⟨12,6,3,1,2,1⟩ 2 1572852 2120000:=
 Jnext 1836933 [(s1009,79050,[0x3d4e880bc636a149856f0,0x1928500be1d6a6fd8d7c4,0x14f2500bfc0ea7dd958af]),(s531,77317,[0x1524500c2a66a899a0466]),(s420,76240,[0x1600500c9786aa71acf60,0x1600500cbe2eaac5b81fa,0x161a500cdb4eab01c0784])] Kq (
 Jcheck [(s420,76240,[0xd0796ab89cd4b4,0xd13fea8d5d0de9,0xd21fea709d4fca,0xd338ea709da2b3,0xd48a6a70de062b,0xd636ea5c1e859d,0x362508ca5d1f368d,0xd9a9ea3d5f85f3,0xdabb6a21dfd5d8,0xdc80ea6920593f])] Kq)
theorem n2tG:JetCovered ⟨11,6,3,1,2,2⟩ 2 1441781 2050000:=
 Jnext 1792462 [(s304,79550,[0x4404480b930ea7016caee,0x15c2480bce6eaea97e242]),(s202,76240,[0x16c8480c3136aff98da22,0x1434480c51eeb0ed96e19,0x16bc480c69d6b0719dc6b,0x15f4800c7f0eaa3da4361,0x1636800c952eaa5daaaa6,0x1638800ca87eaa89b0421]),(s203,76240,[0x1728800cb5f6aab5b59cd])] Kq (
 Jcheck [(s203,76240,[0xccb8eaad1bbe72,0xce3feab05c311c,0xcfac6aab1c9b02,0xd0c8eaad1cedda,0xd1d0ea8a1d3a65,0xd30c6a749d9795,0xd4756a749e01c1,0xd6056a5b5e7886,0xd6f36a509ebd12,0xd8c8ea611f47cf])] Kq)
theorem n2u8:JetCovered ⟨13,6,3,1,1,1⟩ 1 1703923 2160000:=
 Jnext 1882063 [(s422,74433,[0x13e6500c0336a7a1adad9,0x1402500c1d4ea7d1b5b97]),(s423,74909,[0x147c500c67a6a8d9c01bf]),(s713,75954,[0xa46580ced1ea7b9cb7ce])] Kq (
 Jcheck [(s943,76240,[0xfc6580d15bea711d2b74,0x112a580d2a46a6d9d8b05,0xfccb80d3ea6a149deccd,0x700b80d5636a3f9e5a66,0xbe8600d6d7ea2d1ec7ec,0x828600d89f6a421f4d45,0x1258e00d9e4e9c5dfadc9,0x11f4600db6e6a1d20205c,0x12a6600dd09ea1de097b9,0xfdae00de4069ce60f57f])] Kq)
theorem n2vG:JetCovered ⟨14,6,2,1,2,0⟩ 3 1834994 2230000:=
 Jcheck [(s1644,100624,[0xfa136b615d1d3c,0xfd046b199dcca0]),(s1645,90729,[0x115b8eb5ade88ed,0x11c336b4d1fe4a9,0x12249eb02a12ca0,0x12652eae92206ef])] Kq
theorem n2wh:JetCovered ⟨16,6,3,1,0,0⟩ 2 2097136 2340000:=
 Jcheck [(s213,92928,[0x12e986affe3b49f])] Kq
end Aster71.Step14
namespace Peak7114Low
set_option autoImplicit false
open Aster71.Step14 Aster71.Swell
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
def n0aw(b u r t:ℕ):=
 ∀g,g≤u→ ¬excludedSlope b u g→JetReady14 b u r t g (altStart b u) (altEnd b u)
def n0ax(b u:ℕ):=
 ∀g,g≤u→ ¬excludedSlope b u g→ PlainJetReady14 b u g (altStart b u) (altEnd b u)

theorem n2zl:n0aw 2 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2wm
 · exact .fixed n2wn
 · exact .fixed n2wo
 · exact .fixed n2wp
 · exact .fixed n2wq
 · exact .fixed n2wr
 · exact .fixed n2ws

theorem n2zm:n0aw 3 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2wt
 · exact .fixed n2wu
 · exact .fixed n2wv
 · exact .fixed n2ww
 · exact .fixed n2wx
 · exact .fixed n2wy
 · exact .fixed n2wz

theorem n2zn:n0aw 3 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2wA
 · exact .fixed n2wB
 · exact .fixed n2wC
 · exact .fixed n2wD
 · exact .fixed n2wE
 · exact .fixed n2wF
 · exact .fixed n2wG

theorem n2zo:n0aw 4 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2wH
 · exact .fixed n2wI
 · exact .fixed n2wJ
 · exact .fixed n2wK
 · exact .fixed n2wL
 · exact .fixed n2wM
 · exact .fixed n2wN

theorem n2zp:n0aw 4 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2wO
 · exact .fixed n2wP
 · exact .fixed n2wQ
 · exact .fixed n2wR
 · exact .fixed n2wS
 · exact .fixed n2wT
 · exact .fixed n2wU

theorem n2zq:n0aw 5 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2wV
 · exact .fixed n2wW
 · exact .fixed n2wX
 · exact .fixed n2wY
 · exact .fixed n2wZ
 · exact .fixed n2w0
 · exact .fixed n2w1

theorem n2zr:n0aw 5 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2w2
 · exact .fixed n2w3
 · exact .fixed n2w4
 · exact .fixed n2w5
 · exact .fixed n2w6
 · exact .fixed n2w7
 · exact .fixed n2w8

theorem n2zs:n0aw 6 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2w9
 · exact .fixed n2xa
 · exact .fixed n2xb
 · exact .fixed n2xc
 · exact .both rfl Dp n2xf n2xg n2xh n2xi
 · exact .fixed n2xd
 · exact .fixed n2xe

theorem n2zt:n0aw 6 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2xj
 · exact .fixed n2xk
 · exact .fixed n2xl
 · exact .fixed n2xm
 · exact .fixed n2xn
 · exact .fixed n2xo
 · exact .fixed n2xp

theorem n2zu:n0aw 7 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2xq
 · exact .fixed n2xr
 · exact .fixed n2xs
 · exact .both rfl Dp n2xu n2xx n2xA n2xD
 · exact .fixed n2xt
 · exact .both rfl Dp n2xv n2xy n2xB n2xE
 · exact .both rfl Dp n2xw n2xz n2xC n2xF

theorem n2zv:n0aw 7 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2xG
 · exact .fixed n2xH
 · exact .fixed n2xI
 · exact .fixed n2xJ
 · exact .fixed n2xK
 · exact .fixed n2xL
 · exact .fixed n2xM

theorem n2zw:n0aw 8 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp n2xN n2xU n2x1 n2x8
 · exact .both rfl Dp n2xO n2xV n2x2 n2x9
 · exact .both rfl Dp n2xP n2xW n2x3 n2ya
 · exact .both rfl Dp n2xQ n2xX n2x4 n2yb
 · exact .both rfl Dp n2xR n2xY n2x5 n2yc
 · exact .both rfl Dp n2xS n2xZ n2x6 n2yd
 · exact .both rfl Dp n2xT n2x0 n2x7 n2ye

theorem n2zx:n0aw 8 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2yf
 · exact .fixed n2yg
 · exact .fixed n2yh
 · exact .fixed n2yi
 · exact .fixed n2yj
 · exact .fixed n2yk
 · exact .fixed n2yl

theorem n2zy:n0aw 9 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp n2ym n2yt n2yA n2yH
 · exact .both rfl Dp n2yn n2yu n2yB n2yI
 · exact .both rfl Dp n2yo n2yv n2yC n2yJ
 · exact .both rfl Dp n2yp n2yw n2yD n2yK
 · exact .both rfl Dp n2yq n2yx n2yE n2yL
 · exact .both rfl Dp n2yr n2yy n2yF n2yM
 · exact .both rfl Dp n2ys n2yz n2yG n2yN

theorem n2zz:n0aw 9 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2yO
 · exact .fixed n2yP
 · exact .fixed n2yQ
 · exact .fixed n2yR
 · exact .fixed n2yS
 · exact .both rfl Dp n2yU n2yV n2yW n2yX
 · exact .fixed n2yT

theorem n2y7:n0aw 10 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp n2rX n2r4 n2sb n2si
 · exact .both rfl Dp n2rY n2r5 n2sc n2sj
 · exact .both rfl Dp n2rZ n2r6 n2sd n2sk
 · exact .both rfl Dp n2r0 n2r7 n2se n2sl
 · exact .both rfl Dp n2r1 n2r8 n2sf n2sm
 · exact .both rfl Dp n2r2 n2r9 n2sg n2sn
 · exact .both rfl Dp n2r3 n2sa n2sh n2so

theorem n2y8:n0aw 10 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp n2sp n2sw n2sD n2sK
 · exact .both rfl Dp n2sq n2sx n2sE n2sL
 · exact .both rfl Dp n2sr n2sy n2sF n2sM
 · exact .both rfl Dp n2ss n2sz n2sG n2sN
 · exact .both rfl Dp n2st n2sA n2sH n2sO
 · exact .both rfl Dp n2su n2sB n2sI n2sP
 · exact .both rfl Dp n2sv n2sC n2sJ n2sQ

theorem n2y9:n0aw 11 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp n2sR n2sY n2s5 n2tc
 · exact .both rfl Dp n2sS n2sZ n2s6 n2td
 · exact .both rfl Dp n2sT n2s0 n2s7 n2te
 · exact .both rfl Dp n2sU n2s1 n2s8 n2tf
 · exact .both rfl Dp n2sV n2s2 n2s9 n2tg
 · exact .both rfl Dp n2sW n2s3 n2ta n2th
 · exact .both rfl Dp n2sX n2s4 n2tb n2ti

theorem n2za:n0aw 11 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp n2tj n2tq n2tx n2tE
 · exact .both rfl Dp n2tk n2tr n2ty n2tF
 · exact .both rfl Dp n2tl n2ts n2tz n2tG
 · exact .both rfl Dp n2tm n2tt n2tA n2tH
 · exact .both rfl Dp n2tn n2tu n2tB n2tI
 · exact .both rfl Dp n2to n2tv n2tC n2tJ
 · exact .both rfl Dp n2tp n2tw n2tD n2tK

theorem n2zb:n0aw 12 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp n2tL n2tS n2tZ n2t6
 · exact .both rfl Dp n2tM n2tT n2t0 n2t7
 · exact .both rfl Dp n2tN n2tU n2t1 n2t8
 · exact .both rfl Dp n2tO n2tV n2t2 n2t9
 · exact .both rfl Dp n2tP n2tW n2t3 n2ua
 · exact .both rfl Dp n2tQ n2tX n2t4 n2ub
 · exact .both rfl Dp n2tR n2tY n2t5 n2uc

theorem n2zc:n0aw 12 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp n2ud n2uk n2ur n2uy
 · exact .both rfl Dp n2ue n2ul n2us n2uz
 · exact .both rfl Dp n2uf n2um n2ut n2uA
 · exact .both rfl Dp n2ug n2un n2uu n2uB
 · exact .both rfl Dp n2uh n2uo n2uv n2uC
 · exact .both rfl Dp n2ui n2up n2uw n2uD
 · exact .both rfl Dp n2uj n2uq n2ux n2uE

theorem n2zd:n0aw 13 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp n2uF n2uM n2uT n2u0
 · exact .both rfl Dp n2uG n2uN n2uU n2u1
 · exact .both rfl Dp n2uH n2uO n2uV n2u2
 · exact .both rfl Dp n2uI n2uP n2uW n2u3
 · exact .both rfl Dp n2uJ n2uQ n2uX n2u4
 · exact .both rfl Dp n2uK n2uR n2uY n2u5
 · exact .both rfl Dp n2uL n2uS n2uZ n2u6

theorem n2ze:n0aw 13 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp n2u7 n2ve n2vl n2vs
 · exact .both rfl Dp n2u8 n2vf n2vm n2vt
 · exact .both rfl Dp n2u9 n2vg n2vn n2vu
 · exact .both rfl Dp n2va n2vh n2vo n2vv
 · exact .both rfl Dp n2vb n2vi n2vp n2vw
 · exact .both rfl Dp n2vc n2vj n2vq n2vx
 · exact .both rfl Dp n2vd n2vk n2vr n2vy

theorem n2zf:n0aw 14 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2vz
 · exact .fixed n2vA
 · exact .fixed n2vB
 · exact .pair n2vD n2vG
 · exact .pair n2vE n2vH
 · exact .pair n2vF n2vI
 · exact .fixed n2vC

theorem n2zg:n0aw 14 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2vJ
 · exact .fixed n2vK
 · exact .pair n2vM n2vQ
 · exact .pair n2vN n2vR
 · exact .pair n2vO n2vS
 · exact .pair n2vP n2vT
 · exact .fixed n2vL

theorem n2zh:n0aw 15 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2vU
 · exact .fixed n2vV
 · exact .fixed n2vW
 · exact .fixed n2vX
 · exact .fixed n2vY
 · exact .fixed n2vZ
 · exact .fixed n2v0

theorem n2zi:n0aw 15 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2v1
 · exact .fixed n2v2
 · exact .fixed n2v3
 · exact .fixed n2v4
 · exact .fixed n2v5
 · exact .fixed n2v6
 · exact .fixed n2v7

theorem n2zj:n0aw 16 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2v8
 · exact .fixed n2v9
 · exact .fixed n2wa
 · exact .fixed n2wb
 · exact .fixed n2wc
 · exact .fixed n2wd
 · exact .fixed n2we

theorem n2zk:n0aw 16 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2wf
 · exact .fixed n2wg
 · exact .fixed n2wh
 · exact .fixed n2wi
 · exact .fixed n2wj
 · exact .fixed n2wk
 · exact .fixed n2wl

theorem n2y6:n0ax 15 5:=by
 intro g hg hn
 interval_cases g
 · exact .fixed n2rP
 · exact .fixed n2rQ
 · exact .fixed n2rR
 · exact .pair n2rV n2rW
 · refine .crest ?_
   intro d hd hb
   have hmin:14≤d:=by omega
   interval_cases d
   · exact n2rS
   · exact n2rT
 · refine .crest ?_
   intro d hd hb
   have hmin:15≤d:=by omega
   interval_cases d
   · exact n2rU

theorem jetPlan_lin6{b r:ℕ}(hl:2≤b)(hr:b≤16)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  n0aw b 6 r 1:=by
 interval_cases r
 · interval_cases b
   · exact n2zl
   · exact n2zm
   · exact n2zo
   · exact n2zq
   · exact n2zs
   · exact n2zu
   · exact n2zw
   · exact n2zy
   · exact n2y7
   · exact n2y9
   · exact n2zb
   · exact n2zd
   · exact n2zf
   · exact n2zh
   · exact n2zj
 · interval_cases b
   · exact n2zn
   · exact n2zp
   · exact n2zr
   · exact n2zt
   · exact n2zv
   · exact n2zx
   · exact n2zz
   · exact n2y8
   · exact n2za
   · exact n2zc
   · exact n2ze
   · exact n2zg
   · exact n2zi
   · exact n2zk

end Peak7114Low
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 36000000

namespace Peak7114Low
open Aster71.Step14 Aster71.Swell Aster71.Bevel
-- Both pair degrees use the same sheet. The seven slope values have
-- separate witnesses for the whole half-open altitude interval.
private def n2Gj:Sheet:=⟨650000,293150,293150,293150,0,7156500,6825,4214128506114739982417604,1073747,0,⟨52462820,[⟨627,53640615⟩,⟨2767,53741660⟩,⟨7114,55139171⟩,⟨13037,59387313⟩,⟨20292,67549060⟩,⟨28729,79859954⟩,⟨38248,95956877⟩,⟨48772,115304371⟩,⟨60239,137434589⟩,⟨72601,162045419⟩,⟨85817,189981562⟩,⟨99851,219664024⟩,⟨114673,251024919⟩,⟨130255,284002204⟩,⟨146574,318545364⟩,⟨293150,628914519⟩]⟩,⟨0,[]⟩⟩

private def n2Gk:ℕ→ Window
 | 0=>⟨2228207,2389999,95127,631717,11264,5649365444790424218290,0,0,0,0⟩
 | 1=>⟨2228207,2389999,92928,631581,11254,5651161711751612644207,0,0,0,0⟩
 | 2=>⟨2228207,2389999,92928,631458,11245,5652396509575051163047,0,0,0,0⟩
 | 3=>⟨2228207,2389999,95127,631335,11236,5653318230801070034065,0,0,0,0⟩
 | 4=>⟨2228207,2389999,92928,631225,11228,5654871562559916497621,0,0,0,0⟩
 | 5=>⟨2228207,2389999,95127,630870,11202,5655708979370771617146,0,0,0,0⟩
 | _=>⟨2228207,2389999,106853,630105,11146,5655833723953227257783,0,0,0,0⟩

private theorem n2Gi{r g:ℕ}(hl:2≤r)(hr:r≤3)(hg:g≤6):
  jetScan ⟨17,6,r,1,0,0⟩ g 2228207 2390000 [(n2Gj,n2Gk g)]=true:=by
 interval_cases r<;>interval_cases g<;>decide+kernel

theorem n2y4{b r:ℕ}(hl:2≤b)(hr:b≤17)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  n0aw b 6 r 1:=by
 by_cases hb:b=17
 · subst b
   intro g hg _
   exact .fixed (jetScanned (n2Gi hlo hhi hg))
 exact jetPlan_lin6 hl (by omega) hlo hhi hd

end Peak7114Low
