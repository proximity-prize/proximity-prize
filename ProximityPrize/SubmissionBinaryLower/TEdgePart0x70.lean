import ProximityPrize.SubmissionBinaryLower.Beta9bOne69
import ProximityPrize.SubmissionBinaryLower.ExtraEdge74
import ProximityPrize.SubmissionBinaryLower.Edge73row15_93
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row5_72345
import ProximityPrize.SubmissionBinaryLower.TEdgeCost3x70
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row15_72275
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row13_72043
import ProximityPrize.SubmissionBinaryLower.Edge73row6_94
import ProximityPrize.SubmissionBinaryLower.EdgeRefund6x72
import ProximityPrize.SubmissionBinaryLower.Edge73row11_94
import ProximityPrize.SubmissionBinaryLower.Edge73row10_51
import ProximityPrize.SubmissionBinaryLower.EdgeRefund8x72
import ProximityPrize.SubmissionBinaryLower.TEdgeCost9x70
set_option Elab.async false
set_option linter.all false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 6200000
set_option maxRecDepth 7200
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x6502849f71d47e75249a7311c8c3821d22b84ada43b080e5008491120675935b95848518040c3a90364d6e56121060100002643c
private def _h1:=0x302420d040e30166c84ca0005da1862c409861205039430c2021075a02cd940109b430c580388130c240a072861840420eb400159b01718028710261848140e50c30868620b0841d68002300426d0a1430014058849a14628a1966840185d23103542cc1c20c71a000acd140800800121361948c40d50030701668518a0831c5000ab32422d06310502005000484986122d031400c18055a106242086d4000acd90994000bb430c588130c240a072861840420eb4059b28021368618b00710261848140e50c3080841d68002b3602e30050e204c3090281ca18610d0c4161083ad000460084da1428600280b1093428c51432cd08030ba46206a859838418e3400161948c40d59a50b3072122820161101800941c60002426c3291881aa0060e02cd0a31410638a001586122d031665428c18844a0405443c60024c6d800090930c245a0628018300ab420c48410da80011919
private def _h2:=0x1664845a0c624054a14405859201031428c1824c6da02cc908b418c494000a849b0b245a062851832e51c36c1005664a0400400090930c245a062801833418c480a8498da800561748a40b5985093052102811800140921a58002422c2e914816a0060ad0431002812434a0005664845a0c624054a14405859201031428c1824c6da0108b418c480a942acc88030b245a062851830498db40015992810010002b3202a21e422d06312502c2c916818a0060c12636d001585d22902d661424c14840a04050438600248698000908b0ba45205a80182b410c400a0490d280011d
private def _h3:=0x180f924cc9471a455d79383c0718ac042bac262f94464f9924e47b95d710b6860fee07e53066a65b29824938240475510461949455d79383c0714a02e400046400030115a408944642b8c6e58f95d708f8fc1fa05a13c1839405c800052800060101260a34f9f575e4e0f01c42822900009500024
private def _h4:=0x49e60482f228cb5fdf80ec256395844528ad20bc52baae1b8476eb1f83832848050081fb4a1f25fc9b7276c8a38d94ee1a30c02010bba82785cd8e56111060000402f4348208b9b1cac2220c000080168689181228cda3df80ec25639584442b25223c917183eab86e11dbac7e0e10a1203405d400058cc14
private def _h5:=0x59a28100100b345040020005238a0060d03d404c25a1c830214060754010a3430c594008104b80b089c00148e18001811240f50130968720c0851d50002300428d0c163001405669204a00609039430c21a1882c21005c71602cda40b429098c5140003888a072861840420e3000159a48118001728710240e50c30868620b0841c60002300426d0a1430015230849a14628058a1966440103542cc1c20c6d8000acc940800800159908301628f21268518a48c40d5003077c0866d620280acc04a108b418c41408098878020005
private def _h6:=0x59928100100b325040020005234a0060d039404c20215a1882c05c714024684b00aa072809400881840c110982714000a468c000b888a07280984042b431058e2800118028308501748d40e5013082132480e244050159948128018240d50b30708468520a0161b580b3290202c50030c20481aa1660e10842436b0005665204600058a1840903542cc1c211a148286d8000acca408c000b143081206a859838421090dac00548b21168418901528559810040c50a3060831a60002b30502002000522d660845a10624054a14405031400c1820c69800280a452cba05a8480a1829408870c00411080cac005
private def _h7:=0xc0908341038c059b28100100b365040020005235868a09039400c21a1882c05c210754000acd24004180a1093428c5143080b0ba06a859838e34048c08301421268518a28659a10061740d50b3071c68002b34502002000523020c050849a14628a1966840585d035400c1c71a00280acc908b418c4140801400559b28100100b3612c426d0a31450602a2220080005235868a09039400c21a1882c05c210754000acd24004180a1093428c5143080b0ba06a859838e34048c08301421268518a28659a10061740d50b3071c68002b3412a424d08312504028220008000523020c050849a14628a1966840585d035400c1c71a00280acc84a108b418c414080988780200051919
namespace ProximityPrize.SubmissionBinaryLower
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
private abbrev _k:=FQ.E.k
private abbrev _a:=FQ.E.add
private abbrev _s:=FQ.E.sub
private abbrev _m:=FQ.E.mul
private abbrev _g:=FQ.E.neg
private abbrev _l:=FQ.R.le
private abbrev _t:=FQ.R.lt
private abbrev _e:=FQ.R.eq
private abbrev _v0:FQ.E:=.v 0
private abbrev _v1:FQ.E:=.v 1
private abbrev _v2:FQ.E:=.v 2
private abbrev _v3:FQ.E:=.v 3
private abbrev _v4:FQ.E:=.v 4
private abbrev _v5:FQ.E:=.v 5
private abbrev _v6:FQ.E:=.v 6
private abbrev _v7:FQ.E:=.v 7
private abbrev _v8:FQ.E:=.v 8
private abbrev _v9:FQ.E:=.v 9
private abbrev _v10:FQ.E:=.v 10
private abbrev _v11:FQ.E:=.v 11
private abbrev _v12:FQ.E:=.v 12
private abbrev _v13:FQ.E:=.v 13
private abbrev _ra:FQ.R:=(_l (_k 0) _v6)
private abbrev _rb:FQ.R:=(_l (_k 0) _v5)
private abbrev _rc:FQ.R:=(_l (_k 0) _v7)
private abbrev _rd:FQ.R:=(_l (_k 0) (_a (_s (_s (_m 2 _v3) _v9) (_m 4 _v4)) (_m 3 _v5)))
private abbrev _re:FQ.R:=(_l (_k 0) (_s (_s (_k 1) _v5) _v4))
private abbrev _rf:FQ.R:=(_l (_k 0) (_s (_k 1) _v1))
private abbrev _rg:FQ.R:=(_l (_k 0) (_a _v8 _v10))
private abbrev _rh:FQ.R:=(_l (_k 0) (_g _v2))
private abbrev _ri:FQ.R:=(_l (_k 0) _v11)
private abbrev _rj:FQ.R:=(_l (_s (_s (_s (_m 8 _v3) (_m 4 _v9)) (_k 34)) (_m 31 _v5)) _v11)
private abbrev _rk:FQ.R:=(_l (_k 0) (_g _v4))
private abbrev _rl:FQ.R:=(_l (_k 0) (_s (_s _v0 _v1) (_m 2 _v12)))
private abbrev _rm:FQ.R:=(_l (_k 0) (_a (_s _v7 _v2) (_m 4 _v10)))
private abbrev _rn:FQ.R:=(_l (_k 0) (_s _v1 _v4))
private abbrev _ro:FQ.R:=(_l (_k 0) (_a (_s _v3 _v0) _v9))
private abbrev _rp:FQ.R:=(_l (_k 0) _v8)
private abbrev _rq:FQ.R:=(_l (_k 0) _v13)
private abbrev _rr:FQ.R:=(_l (_k 0) (_a (_s (_s _v9 (_m 2 _v2)) _v13) _v0))
private abbrev _rs:FQ.R:=(_l (_k 0) (_s (_a _v0 _v5) _v9))
private abbrev _rt:FQ.R:=(_e _v10 (_k 16))
private abbrev _ru:FQ.R:=(_l (_k 0) (_s _v0 (_k 2)))
private abbrev _rv:FQ.R:=(_e _v10 (_k 32))
private abbrev _rx:FQ.R:=(_l (_k 0) (_a (_a (_s _v8 _v2) _v0) _v5))
private abbrev _ry:FQ.R:=(_e _v10 (_k 8))
private abbrev _rz:FQ.R:=(_l (_k 0) (_s (_a (_s _v3 _v0) _v9) _v10))
private abbrev _rA:FQ.R:=(_l (_k 0) (_s _v2 (_m 4 _v10)))
private abbrev _rB:FQ.R:=(_l (_k 0) (_s _v2 (_m 8 _v10)))
private abbrev _rC:FQ.R:=(_l (_k 0) _v0)
private abbrev _rD:FQ.R:=(_l (_k 0) (_g _v9))
private abbrev _rE:FQ.R:=(_l (_k 0) (_s (_a (_s (_m 5 _v10) _v3) _v0) _v9))
private abbrev _rF:FQ.R:=(_l (_k 0) (_s _v6 (_m 4 _v10)))
private abbrev _rG:FQ.R:=(_l (_k 0) (_s (_a (_s _v3 _v0) _v9) (_m 3 _v10)))
private abbrev _rH:FQ.R:=(_e _v10 (_k 64))
private abbrev _rI:FQ.R:=(_e _v10 (_k 128))
private abbrev _rJ:FQ.R:=(_l (_k 0) (_s _v2 (_m 12 _v10)))
private abbrev _rK:FQ.R:=(_l (_k 0) (_s (_m 4 _v10) _v2))
private abbrev _rL:FQ.R:=(_l (_k 0) (_s (_s (_s _v0 _v9) _v3) _v10))
private abbrev _rM:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 2 _v0) _v5) (_m 4 _v4)) _v9))
private abbrev _rN:FQ.R:=(_e _v10 (_k 256))
private abbrev _rP:FQ.R:=(_l (_k 0) _v9)
private abbrev _rQ:FQ.R:=(_l (_k 0) (_a _v3 _v5))
private abbrev _rR:FQ.R:=(_l (_k 0) _v1)
private abbrev _rS:FQ.R:=(_l (_k 0) (_s (_a (_a (_s (_a (_m 4 _v2) (_m 4 _v0)) (_m 2 _v1)) (_m 5 _v5)) (_k 2)) (_m 5 _v9)))
private abbrev _rT:FQ.R:=(_l (_k 0) (_s _v7 _v2))
private abbrev _rU:FQ.R:=(_l (_k 0) (_s (_a (_m 2 _v12) _v1) _v0))
private abbrev _rV:FQ.R:=(_l (_k 0) (_a _v3 _v9))
private abbrev _rW:FQ.R:=(_l (_k 0) (_s _v8 (_m 6 _v10)))
private abbrev _rX:FQ.R:=(_l (_k 0) (_g _v0))
private abbrev _rY:FQ.R:=(_l (_k 0) (_s _v9 (_k 2)))
private abbrev _rZ:FQ.R:=(_l (_k 0) (_s (_s _v0 _v9) _v3))
private abbrev _r1:FQ.R:=(_l (_k 0) _v4)
private abbrev _r2:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 700 _v3)) (_m 4482 _v0)) (_m (-5174) _v1)) (_m (-3011) _v2)) (_m 701 _v5)) (_m (-9999) _v4)) (_m 2008 _v8)) (_m 1 _v1)) (_m 1507 _v7)) (_m 350 _v6)) (_k 0))
private abbrev _r3:FQ.R:=(_l (_k 0) (_s _v8 _v2))
private abbrev _r4:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 82344 _v0)) (_m (-82344) _v1)) (_m (-48957) _v2)) (_m 97943 _v5)) (_m (-100000) _v4)) (_m 32638 _v8)) (_m 24479 _v7)) (_m 5692 _v6)) (_m 1423 _v11)) (_k 0))
private abbrev _r5:FQ.R:=(_l (_k 256) _v10)
private abbrev _r6:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 821296 _v0)) (_m (-821293) _v1)) (_m (-492088) _v2)) (_m 749795 _v5)) (_m (-999999) _v4)) (_m 328144 _v8)) (_m 1 _v1)) (_m 246109 _v7)) (_m 54996 _v6)) (_m 13749 _v11)) (_k 0))
private abbrev _r9:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 657 _v3)) (_m 4349 _v0)) (_m (-4999) _v1)) (_m (-2919) _v2)) (_m 658 _v5)) (_m (-9999) _v4)) (_m 1947 _v8)) (_m 1 _v1)) (_m 1461 _v7)) (_m 329 _v6)) (_k 0))
private abbrev _rba:FQ.R:=(_l (_k 0) (_s (_a (_s _v10 _v3) _v0) _v9))
private abbrev _rbb:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1320 _v3)) (_m 8686 _v0)) (_m (-9999) _v1)) (_m (-5906) _v2)) (_m 1321 _v5)) (_m (-9999) _v4)) (_m 3938 _v8)) (_m 1 _v1)) (_m 2954 _v7)) (_m 661 _v6)) (_k 0))
private abbrev _rbc:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 712 _v3)) (_m 4531 _v0)) (_m (-5237) _v1)) (_m (-3066) _v2)) (_m 713 _v5)) (_m (-9999) _v4)) (_m 2045 _v8)) (_m 712 _v1)) (_m 1535 _v7)) (_m 357 _v6)) (_k 0))
private abbrev _rbd:FQ.R:=(_l (_k 0) (_a (_a (_s (_m 6 _v10) (_m 2 _v2)) _v0) _v5))
private abbrev _rbe:FQ.R:=(_l (_k 0) (_s (_a (_s _v3 _v0) _v9) (_m 5 _v10)))
private abbrev _rbf:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 712 _v3)) (_m 4531 _v0)) (_m (-5237) _v1)) (_m (-3066) _v2)) (_m 713 _v5)) (_m (-9999) _v4)) (_m 2045 _v8)) (_m 712 (_k 0))) (_m 1535 _v7)) (_m 357 _v6)) (_k 0))
private abbrev _rbg:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 700 _v3)) (_m 4482 _v0)) (_m (-5174) _v1)) (_m (-3011) _v2)) (_m 701 _v5)) (_m (-9999) _v4)) (_m 2008 _v8)) (_m 1 (_k 0))) (_m 1507 _v7)) (_m 350 _v6)) (_k 0))
private abbrev _rbh:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 81565 _v0)) (_m (-81559) _v1)) (_m (-49048) _v2)) (_m 100002 _v5)) (_m (-99013) _v4)) (_m 32699 _v8)) (_m 100001 _v1)) (_m 24526 _v7)) (_m 5512 _v6)) (_m 1378 _v11)) (_k 0))
private abbrev _rbi:FQ.R:=(_l (_k 0) (_s _v0 _v2))
private abbrev _rbj:FQ.R:=(_l (_k 0) (_a (_a (_s (_s (_m 3 _v10) _v13) (_m 2 _v2)) _v9) _v0))
private abbrev _rbk:FQ.R:=(_l (_k 0) (_s (_a (_s _v3 _v0) _v9) (_m 9 _v10)))
private abbrev _rbl:FQ.R:=(_l (_k 0) (_s (_a _v0 _v5) _v10))
private abbrev _rbm:FQ.R:=(_l (_k 0) (_s _v13 (_k 1)))
private abbrev _rbp:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4509 _v5)) (_m (-6095) _v4)) (_m 2054 _v8)) (_m 10001 _v1)) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)) (_k 0))
private abbrev _rbq:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2088 _v3)) (_m 498961 _v0)) (_m (-501043) _v1)) (_m (-308566) _v2)) (_m 455142 _v5)) (_m (-610751) _v4)) (_m 205711 _v8)) (_m 1000001 _v1)) (_m 154284 _v7)) (_m 37515 _v6)) (_m 9118 _v11)) (_k 0))
private abbrev _rbr:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8158 _v0)) (_m (-8155) _v1)) (_m (-4904) _v2)) (_m 10002 _v5)) (_m (-9900) _v4)) (_m 3270 _v8)) (_m 10001 _v1)) (_m 2453 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0))
private abbrev _rbs:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 500005 _v0)) (_m (-499999) _v1)) (_m (-300501) _v2)) (_m 456491 _v5)) (_m (-608794) _v4)) (_m 200335 _v8)) (_m 1000001 _v1)) (_m 150252 _v7)) (_m 33576 _v6)) (_m 8394 _v11)) (_k 0))
private abbrev _rbt:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 292 _v3)) (_m 49860 _v0)) (_m (-50144) _v1)) (_m (-30877) _v2)) (_m 45770 _v5)) (_m (-61055) _v4)) (_m 20585 _v8)) (_m 100001 _v1)) (_m 15440 _v7)) (_m 3751 _v6)) (_m 901 _v11)) (_k 0))
private abbrev _rbv:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8215 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 _v1)) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)) (_k 0))
private abbrev _rby:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 2088 _v3)) (_m 498961 _v0)) (_m (-501043) _v1)) (_m (-308566) _v2)) (_m 455142 _v5)) (_m (-610751) _v4)) (_m 205711 _v8)) (_m 1000001 (_k 0))) (_m 154284 _v7)) (_m 37515 _v6)) (_m 9118 _v11)) (_k 0))
private abbrev _rbz:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 18 _v3)) (_m 8000 _v0)) (_m (-8010) _v1)) (_m (-4853) _v2)) (_m 7283 _v5)) (_m (-9765) _v4)) (_m 3236 _v8)) (_m 10001 (_k 0))) (_m 2428 _v7)) (_m 592 _v6)) (_m 146 _v11)) (_k 0))
private abbrev _rbA:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 18 _v3)) (_m 8000 _v0)) (_m (-8010) _v1)) (_m (-4853) _v2)) (_m 7283 _v5)) (_m (-9765) _v4)) (_m 3236 _v8)) (_m 10001 _v1)) (_m 2428 _v7)) (_m 592 _v6)) (_m 146 _v11)) (_k 0))
private abbrev _rbB:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 661 _v3)) (_m 4342 _v0)) (_m (-4999) _v1)) (_m (-2971) _v2)) (_m 6551 _v5)) (_m (-9999) _v4)) (_m 1981 _v8)) (_m 10001 (_k 0))) (_m 1487 _v7)) (_m 331 _v6)) (_k 0))
private abbrev _rbC:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 657 _v3)) (_m 4349 _v0)) (_m (-4999) _v1)) (_m (-2919) _v2)) (_m 658 _v5)) (_m (-9999) _v4)) (_m 1947 _v8)) (_m 1 (_k 0))) (_m 1461 _v7)) (_m 329 _v6)) (_k 0))
private abbrev _rbD:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 292 _v3)) (_m 49860 _v0)) (_m (-50144) _v1)) (_m (-30877) _v2)) (_m 45770 _v5)) (_m (-61055) _v4)) (_m 20585 _v8)) (_m 100001 (_k 0))) (_m 15440 _v7)) (_m 3751 _v6)) (_m 901 _v11)) (_k 0))
private abbrev _rbG:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 5002 _v0)) (_m (-4999) _v1)) (_m (-3079) _v2)) (_m 4509 _v5)) (_m (-6095) _v4)) (_m 2054 _v8)) (_m 10001 (_k 0))) (_m 1541 _v7)) (_m 377 _v6)) (_m 94 _v11)) (_k 0))
private abbrev _rbH:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1320 _v3)) (_m 8686 _v0)) (_m (-9999) _v1)) (_m (-5906) _v2)) (_m 1321 _v5)) (_m (-9999) _v4)) (_m 3938 _v8)) (_m 1 (_k 0))) (_m 2954 _v7)) (_m 661 _v6)) (_k 0))
private abbrev _rbI:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 82135 _v0)) (_m (-82129) _v1)) (_m (-49497) _v2)) (_m 75032 _v5)) (_m (-99999) _v4)) (_m 32999 _v8)) (_m 100001 _v1)) (_m 24750 _v7)) (_m 5756 _v6)) (_m 1439 _v11)) (_k 0))
private abbrev _rbL:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8229 _v0)) (_m (-8226) _v1)) (_m (-4957) _v2)) (_m 8959 _v5)) (_m (-9999) _v4)) (_m 3305 _v8)) (_m 10001 (_k 0))) (_m 2480 _v7)) (_m 577 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rbM:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8229 _v0)) (_m (-8226) _v1)) (_m (-4957) _v2)) (_m 8959 _v5)) (_m (-9999) _v4)) (_m 3305 _v8)) (_m 10001 _v1)) (_m 2480 _v7)) (_m 577 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rbN:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 821298 _v0)) (_m (-821295) _v1)) (_m (-492226) _v2)) (_m 749856 _v5)) (_m (-999999) _v4)) (_m 328152 _v8)) (_m 1 (_k 0))) (_m 246115 _v7)) (_m 55305 _v6)) (_m 13826 _v11)) (_k 0))
private abbrev _rbO:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 821298 _v0)) (_m (-821295) _v1)) (_m (-492226) _v2)) (_m 749856 _v5)) (_m (-999999) _v4)) (_m 328152 _v8)) (_m 1 _v1)) (_m 246115 _v7)) (_m 55305 _v6)) (_m 13826 _v11)) (_k 0))
private abbrev _rbP:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 821296 _v0)) (_m (-821293) _v1)) (_m (-492088) _v2)) (_m 749795 _v5)) (_m (-999999) _v4)) (_m 328144 _v8)) (_m 1 (_k 0))) (_m 246109 _v7)) (_m 54996 _v6)) (_m 13749 _v11)) (_k 0))
private abbrev _rbQ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 81565 _v0)) (_m (-81559) _v1)) (_m (-49048) _v2)) (_m 100002 _v5)) (_m (-99013) _v4)) (_m 32699 _v8)) (_m 100001 (_k 0))) (_m 24526 _v7)) (_m 5512 _v6)) (_m 1378 _v11)) (_k 0))
private abbrev _rbR:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 500005 _v0)) (_m (-499999) _v1)) (_m (-300501) _v2)) (_m 456491 _v5)) (_m (-608794) _v4)) (_m 200335 _v8)) (_m 1000001 (_k 0))) (_m 150252 _v7)) (_m 33576 _v6)) (_m 8394 _v11)) (_k 0))
private abbrev _rbS:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7505 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 (_k 0))) (_m 2476 _v7)) (_m 576 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rbT:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 82135 _v0)) (_m (-82129) _v1)) (_m (-49497) _v2)) (_m 75032 _v5)) (_m (-99999) _v4)) (_m 32999 _v8)) (_m 100001 (_k 0))) (_m 24750 _v7)) (_m 5756 _v6)) (_m 1439 _v11)) (_k 0))
private abbrev _rbV:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8203 _v0)) (_m (-8197) _v1)) (_m (-4940) _v2)) (_m 6397 _v5)) (_m (-9999) _v4)) (_m 3294 _v8)) (_m 10001 _v1)) (_m 2471 _v7)) (_m 578 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rbW:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8218 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7505 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 _v1)) (_m 2476 _v7)) (_m 576 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rbX:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8215 _v0)) (_m (-8212) _v1)) (_m (-4949) _v2)) (_m 7502 _v5)) (_m (-9999) _v4)) (_m 3300 _v8)) (_m 10001 (_k 0))) (_m 2476 _v7)) (_m 563 _v6)) (_m 141 _v11)) (_k 0))
private abbrev _rbZ:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8203 _v0)) (_m (-8197) _v1)) (_m (-4940) _v2)) (_m 6397 _v5)) (_m (-9999) _v4)) (_m 3294 _v8)) (_m 10001 (_k 0))) (_m 2471 _v7)) (_m 578 _v6)) (_m 144 _v11)) (_k 0))
private abbrev _rb1:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8223 _v0)) (_m (-8220) _v1)) (_m (-4932) _v2)) (_m 8339 _v5)) (_m (-9999) _v4)) (_m 3288 _v8)) (_m 10001 _v1)) (_m 2468 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0))
private abbrev _rb2:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8158 _v0)) (_m (-8155) _v1)) (_m (-4904) _v2)) (_m 10002 _v5)) (_m (-9900) _v4)) (_m 3270 _v8)) (_m 10001 (_k 0))) (_m 2453 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0))
private abbrev _rb3:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 1 _v3)) (_m 8223 _v0)) (_m (-8220) _v1)) (_m (-4932) _v2)) (_m 8339 _v5)) (_m (-9999) _v4)) (_m 3288 _v8)) (_m 10001 (_k 0))) (_m 2468 _v7)) (_m 552 _v6)) (_m 138 _v11)) (_k 0))
private abbrev _rb6:FQ.R:=(_l (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_k 1) (_m 661 _v3)) (_m 4342 _v0)) (_m (-4999) _v1)) (_m (-2971) _v2)) (_m 6551 _v5)) (_m (-9999) _v4)) (_m 1981 _v8)) (_m 10001 _v1)) (_m 1487 _v7)) (_m 331 _v6)) (_k 0))
private abbrev _rck:FQ.R:=(_l (_k 0) (_s (_s (_a (_m 2 _v2) _v13) _v0) _v9))
private abbrev _rcl:FQ.R:=(_l (_k 0) (_s (_k 1) _v13))
-- AG_BIN2_FQ_TREE_PEEL48_V2
namespace _FQP48_TEdgePart0x70
section
noncomputable section

private def fc {α : Type} (x : Nat) (f : Nat → α) : α :=
  @Nat.rec (fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) x
private def fc3 {α : Type} (x y z : Nat) (f : Nat → Nat → Nat → α) : α :=
  fc x fun x' => fc y fun y' => fc z fun z' => f x' y' z'
private theorem fc_eq {α : Type} (x : Nat) (f : Nat → α) : fc x f = f x := by cases x <;> rfl
private theorem fc3_eq {α : Type} (x y z : Nat) (f : Nat → Nat → Nat → α) : fc3 x y z f = f x y z := by
  simp only [fc3, fc_eq]
private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem shift1_eq (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k; rw [Nat.shiftLeft_eq, one_mul]

private def B48 : Nat := 281474976710656
private def H48 : Nat := 140737488355328
private def M48 : Nat := 281474976710655

inductive FT (α : Type) where
  | l (x : α)
  | b (m : Nat) (a c : FT α)

abbrev b2 {α : Type} (i : Nat) (x0 x1 : α) : FT α :=
  .b (Nat.add i 1) (.l x0) (.l x1)
abbrev b3 {α : Type} (i : Nat) (x0 x1 x2 : α) : FT α :=
  .b (Nat.add i 1) (.l x0) (b2 (Nat.add i 1) x1 x2)
abbrev b4 {α : Type} (i : Nat) (x0 x1 x2 x3 : α) : FT α :=
  .b (Nat.add i 2) (b2 i x0 x1) (b2 (Nat.add i 2) x2 x3)
abbrev b8 {α : Type} (i : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 : α) : FT α :=
  .b (Nat.add i 4) (b4 i x0 x1 x2 x3) (b4 (Nat.add i 4) x4 x5 x6 x7)
abbrev b16 {α : Type} (i : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : α) : FT α :=
  .b (Nat.add i 8) (b8 i x0 x1 x2 x3 x4 x5 x6 x7) (b8 (Nat.add i 8) x8 x9 x10 x11 x12 x13 x14 x15)

inductive FF where
  | r (x : FQ.R)
  | o (a c : FF)
  | a (x y : FF)
  | skip

structure N3 where
  p : Nat
  n : Nat
  r : Nat

structure NCode where
  neg : Bool
  mag : Nat
  rad : Nat

inductive EncF where
  | atom (v : NCode)
  | alt (a c : EncF)
  | both (a c : EncF)

private def ftGet {α : Type} (t : FT α) (i : Nat) : α :=
  @FT.rec α (fun _ => α) (fun x => x)
    (fun m _ _ l r => @Bool.casesOn (fun _ => α) (Nat.blt i m) r l) t

private def ftSet {α : Type} (t : FT α) (i : Nat) (v : α) : FT α :=
  @FT.rec α (fun _ => FT α) (fun _ => .l v)
    (fun m a b l r => @Bool.casesOn (fun _ => FT α) (Nat.blt i m) (.b m a r) (.b m l b)) t

private def encE48 (e : FQ.E) : N3 :=
  @FQ.E.rec (fun _ => N3)
    (fun i => ⟨Nat.shiftLeft 1 (Nat.mul 48 (Nat.succ i)), 0, 1⟩)
    (fun k => @Int.casesOn (fun _ => N3) k
      (fun m => ⟨m, 0, m⟩)
      (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩))
    (fun _ _ a b => @N3.casesOn (fun _ => N3) a fun ap an ar =>
      @N3.casesOn (fun _ => N3) b fun bp bn br => ⟨Nat.add ap bp, Nat.add an bn, Nat.add ar br⟩)
    (fun _ _ a b => @N3.casesOn (fun _ => N3) a fun ap an ar =>
      @N3.casesOn (fun _ => N3) b fun bp bn br => ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br⟩)
    (fun k _ a => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩))
    (fun _ k a => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩))
    (fun _ a => @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨an, ap, ar⟩)
    e

private def normN3 (p n r : Nat) : NCode :=
  @Bool.casesOn (fun _ => NCode) (Nat.ble n p) ⟨true, Nat.sub n p, r⟩ ⟨false, Nat.sub p n, r⟩

private def encR48 (r : FQ.R) : EncF :=
  @FQ.R.casesOn (fun _ => EncF) r
    (fun a b => @N3.casesOn (fun _ => EncF) (encE48 a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encE48 b) fun bp bn br =>
        .atom (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
    (fun a b => @N3.casesOn (fun _ => EncF) (encE48 a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encE48 b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    (fun a b => @N3.casesOn (fun _ => EncF) (encE48 a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encE48 b) fun bp bn br =>
        .atom (normN3 (Nat.add bp an) (Nat.add bn ap) (Nat.add ar br)))
    (fun a b => @N3.casesOn (fun _ => EncF) (encE48 a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encE48 b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add bp an)) (Nat.add bn ap) (Nat.succ (Nat.add ar br))))
    (fun a b => @N3.casesOn (fun _ => EncF) (encE48 a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encE48 b) fun bp bn br =>
        .both (.atom (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
              (.atom (normN3 (Nat.add bp an) (Nat.add bn ap) (Nat.add ar br))))

private def encF48 (f : FF) : EncF :=
  @FF.rec (fun _ => EncF)
    (fun x => encR48 x)
    (fun _ _ l r => .alt l r)
    (fun _ _ l r => .both l r)
    (.atom ⟨false, 0, 0⟩) f

private def encT48 (t : FT FF) : FT EncF :=
  @FT.rec FF (fun _ => FT EncF) (fun f => .l (encF48 f)) (fun m _ _ l r => .b m l r) t

private def pad2 (lo : Nat) : FT EncF := .b (Nat.add lo 1) (.l (.atom ⟨false, 0, 0⟩)) (.l (.atom ⟨false, 0, 0⟩))
private def pad4 (lo : Nat) : FT EncF := .b (Nat.add lo 2) (pad2 lo) (pad2 (Nat.add lo 2))
private def pad8 (lo : Nat) : FT EncF := .b (Nat.add lo 4) (pad4 lo) (pad4 (Nat.add lo 4))
private def pad16 (lo : Nat) : FT EncF := .b (Nat.add lo 8) (pad8 lo) (pad8 (Nat.add lo 8))
private def withPad (n : Nat) (t : FT EncF) : FT EncF := .b n t (pad16 n)

private def pickEnc (s : Bool) (ef : EncF) : EncF :=
  @EncF.casesOn (fun _ => EncF) ef (fun v => .atom v)
    (fun l r => @Bool.casesOn (fun _ => EncF) s l r) (fun l r => .both l r)

private def stepEnc (s : Bool) (i : Nat) (t : FT EncF) : FT EncF :=
  ftSet t i (pickEnc s (ftGet t i))

private def projSide (s : Bool) (ef : EncF) : NCode :=
  @EncF.casesOn (fun _ => NCode) ef (fun v => v) (fun _ _ => ⟨false, 0, 0⟩)
    (fun l r => @EncF.casesOn (fun _ => NCode) (@Bool.casesOn (fun _ => EncF) s l r)
      (fun v => v) (fun _ _ => ⟨false, 0, 0⟩) (fun _ _ => ⟨false, 0, 0⟩))

private def overNat48 (p neg r : Nat) : Bool :=
  Nat.ble (Nat.add neg 1) p && Nat.ble (Nat.add r p) (Nat.add neg M48)

private def extractTag48 (neg : Bool) (u v : Nat) : Nat :=
  let sh := Nat.mul 48 (Nat.add v 1)
  let borrow := Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1
  let d := Nat.add (Nat.land (Nat.shiftRight u sh) M48) borrow
  @Bool.casesOn (fun _ => Nat) (Nat.beq d B48)
    (@Bool.casesOn (fun _ => Nat) (Nat.blt d H48)
      (Nat.add (Nat.shiftLeft (Nat.sub B48 d) 1) (@Bool.casesOn (fun _ => Nat) neg 1 0))
      (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _ => Nat) neg 0 1)))
    0

private def peelFast48 (p neg v rSign rmg : Nat) (rn : Bool) (rm : Nat) : Nat :=
  let accNeg := Nat.blt p neg
  let accU := @Bool.casesOn (fun _ => Nat) accNeg (Nat.sub p neg) (Nat.sub neg p)
  let ta := extractTag48 accNeg accU v
  @Bool.casesOn (fun _ => Nat) (Nat.beq rmg 1)
    (@Bool.casesOn (fun _ => Nat) (Nat.beq rmg 0)
      (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land ta 1) rSign)
        (Nat.div (Nat.shiftRight ta 1) rmg) 0)
      (let tr := extractTag48 rn rm v
       let rm2 := Nat.shiftRight tr 1
       @Bool.casesOn (fun _ => Nat) (Nat.beq rm2 0)
         (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land ta 1) (Nat.land tr 1))
           (Nat.div (Nat.shiftRight ta 1) rm2) 0) 0))
    (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land ta 1) rSign)
      (Nat.shiftRight ta 1) 0)

private def execSym (cur : FT EncF) (gRule gTerm nRules : Nat) :
    Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool)
    (fun _ _ _ _ _ => false)
    (fun _ ih sid p neg r cont =>
      @Bool.casesOn (fun _ => Bool) (Nat.blt sid nRules)
        (let tv := Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
         let idx := Nat.land tv 255
         let sd := Nat.beq (Nat.land (Nat.shiftRight tv 8) 1) 1
         let v := Nat.land (Nat.shiftRight tv 9) 63
         let rSign := Nat.land (Nat.shiftRight tv 15) 1
         let rmg := Nat.shiftRight tv 16
         @NCode.casesOn (fun _ => Bool) (projSide sd (ftGet cur idx)) fun vn vm vr =>
           let a := peelFast48 p neg v rSign rmg vn vm
           @Bool.casesOn (fun _ => Bool) vn
             (fc3 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) cont)
             (fc3 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) cont))
        (let pr := Nat.land (Nat.shiftRight gRule (Nat.mul sid 24)) 16777215
         ih (Nat.land pr 4095) p neg r fun p1 n1 r1 =>
         ih (Nat.shiftRight pr 12) p1 n1 r1 cont))

private def readSym (u : Nat) (k : Nat → Nat → Bool) : Bool :=
  @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 1) 0)
    (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 2) 0)
      (k (Nat.land (Nat.shiftRight u 2) 4095) (Nat.shiftRight u 14))
      (k (Nat.add 64 (Nat.land (Nat.shiftRight u 2) 255)) (Nat.shiftRight u 10)))
    (k (Nat.land (Nat.shiftRight u 1) 63) (Nat.shiftRight u 7))

private def runSyms (cur : FT EncF) (gRule gTerm nRules : Nat) :
    Nat → Nat → Nat → Nat → Nat → (Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → (Nat → Bool) → Bool)
    (fun p neg r u cont => overNat48 p neg r && cont u)
    (fun _ ih p neg r u cont =>
      readSym u fun sid u' =>
      execSym cur gRule gTerm nRules 32 sid p neg r fun p' n' r' =>
      ih p' n' r' u' cont)

private def readW (u : Nat) (k : Nat → Nat → Bool) : Bool :=
  @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 1) 0)
    (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 2) 0)
      (let wb := Nat.land (Nat.shiftRight u 2) 63
       let u1 := Nat.shiftRight u 8
       k (Nat.add 1 (Nat.land u1 (Nat.sub (Nat.shiftLeft 1 wb) 1))) (Nat.shiftRight u1 wb))
      (k (Nat.add 2 (Nat.land (Nat.shiftRight u 2) 15)) (Nat.shiftRight u 6)))
    (k 1 (Nat.shiftRight u 1))

private def runSeeds (cur : FT EncF) (gRule gTerm nRules np : Nat) :
    Nat → Nat → Nat → Nat → Nat → (Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → (Nat → Bool) → Bool)
    (fun p neg r u cont => runSyms cur gRule gTerm nRules np p neg r u cont)
    (fun _ ih p neg r u cont =>
      let idx := Nat.land u 255
      let sd := Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1
      readW (Nat.shiftRight u 9) fun w u' =>
      @NCode.casesOn (fun _ => Bool) (projSide sd (ftGet cur idx)) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (fc3 (Nat.add p (Nat.mul w vm)) neg (Nat.add r (Nat.mul w vr)) fun p' n' r' => ih p' n' r' u' cont)
          (fc3 p (Nat.add neg (Nat.mul w vm)) (Nat.add r (Nat.mul w vr)) fun p' n' r' => ih p' n' r' u' cont))

private def evalLeaf (cur : FT EncF) (gRule gTerm nRules u : Nat) (cont : Nat → Bool) : Bool :=
  runSeeds cur gRule gTerm nRules (Nat.land (Nat.shiftRight u 4) 63) (Nat.land u 15) 0 0 0 (Nat.shiftRight u 10) cont

private def decZZ (zz : Nat) : Int :=
  @Bool.casesOn (fun _ => Int) (Nat.beq (Nat.land zz 1) 0)
    (Int.negSucc (Nat.shiftRight zz 1)) (Int.ofNat (Nat.shiftRight zz 1))

private def evalTree (gRule gTerm nRules : Nat) (zLD : FT Nat) :
    Nat → FT EncF → Nat → (Nat → Bool) → Bool :=
  @Nat.rec (fun _ => FT EncF → Nat → (Nat → Bool) → Bool)
    (fun _ _ _ => false)
    (fun _ ih cur u cont =>
      let tag := Nat.land u 3
      let u1 := Nat.shiftRight u 2
      @Bool.casesOn (fun _ => Bool) (Nat.beq tag 0)
        (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 1)
          (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 2)
            (let v := Nat.land u1 63
             let sl := Nat.land (Nat.shiftRight u1 6) 255
             let k := decZZ (Nat.land (Nat.shiftRight u1 14) 4095)
             ih (ftSet cur sl (encR48 (.lt (.v v) (.k k)))) (Nat.shiftRight u1 26)
               (fun uR => ih (ftSet cur sl (encR48 (.le (.k k) (.v v)))) uR cont))
            (evalLeaf cur gRule gTerm nRules u1 cont))
          (ih cur (ftGet zLD (Nat.land u1 4095)) (fun _ => cont (Nat.shiftRight u1 12))))
        (let idx := Nat.land u1 255
         ih (stepEnc false idx cur) (Nat.shiftRight u1 8) (fun uR => ih (stepEnc true idx cur) uR cont)))

inductive UTree where
  | d (i : Nat) (l r : UTree)
  | k (v sl : Nat) (c : Int) (l r : UTree)
  | c (u : Nat)

private def validUTree (gRule gTerm nRules : Nat) (zLD : FT Nat) : UTree → FT EncF → Bool :=
  @UTree.rec (fun _ => FT EncF → Bool)
    (fun i _ _ ihl ihr cur => ihl (stepEnc false i cur) && ihr (stepEnc true i cur))
    (fun v sl c _ _ ihl ihr cur =>
      ihl (ftSet cur sl (encR48 (.lt (.v v) (.k c)))) && ihr (ftSet cur sl (encR48 (.le (.k c) (.v v)))))
    (fun u cur => evalTree gRule gTerm nRules zLD 256 cur u (fun _ => true))

private def encListAux (lo : Nat) : List FQ.R → FT EncF
  | [] => .l (.atom ⟨false, 0, 0⟩)
  | [r] => .l (encR48 r)
  | r :: rs => .b (Nat.add lo 1) (.l (encR48 r)) (encListAux (Nat.add lo 1) rs)

private def addL : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

private def scaleL (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => c * x :: scaleL c xs

private def unitL : Nat → List Int
  | 0 => [1]
  | n + 1 => 0 :: unitL n

private def dotV (env : List Int) (i : Nat) : List Int → Int
  | [] => 0
  | c :: cs => c * FQ.get env i + dotV env (i + 1) cs

private def dotI (env : List Int) : List Int → Int
  | [] => 0
  | c :: cs => c + dotV env 0 cs

private def evalB (B : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + B * evalB B cs

private def sumAbs : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + sumAbs cs

private theorem dotV_addL (env : List Int) : ∀ (i : Nat) (f g : List Int),
    dotV env i (addL f g) = dotV env i f + dotV env i g
  | _, [], g => by simp [addL, dotV]
  | _, x :: f, [] => by simp [addL, dotV]
  | i, x :: f, y :: g => by simp only [addL, dotV, dotV_addL env (i + 1) f g]; ring

private theorem dotI_addL (env : List Int) : ∀ (f g : List Int),
    dotI env (addL f g) = dotI env f + dotI env g
  | [], g => by simp [addL, dotI]
  | x :: f, [] => by simp [addL, dotI]
  | x :: f, y :: g => by simp only [addL, dotI, dotV_addL]; ring

private theorem dotV_scaleL (env : List Int) (c : Int) : ∀ (i : Nat) (f : List Int),
    dotV env i (scaleL c f) = c * dotV env i f
  | _, [] => by simp [scaleL, dotV]
  | i, x :: f => by simp only [scaleL, dotV, dotV_scaleL env c (i + 1) f]; ring

private theorem dotI_scaleL (env : List Int) (c : Int) : ∀ (f : List Int),
    dotI env (scaleL c f) = c * dotI env f
  | [] => by simp [scaleL, dotI]
  | x :: f => by simp only [scaleL, dotI, dotV_scaleL]; ring

private theorem evalB_addL (B : Int) : ∀ (f g : List Int),
    evalB B (addL f g) = evalB B f + evalB B g
  | [], g => by simp [addL, evalB]
  | x :: f, [] => by simp [addL, evalB]
  | x :: f, y :: g => by simp only [evalB, addL, evalB_addL B f g]; ring

private theorem evalB_scaleL (B c : Int) : ∀ (f : List Int),
    evalB B (scaleL c f) = c * evalB B f
  | [] => by simp [scaleL, evalB]
  | x :: f => by simp only [scaleL, evalB, evalB_scaleL B c f]; ring

private theorem sumAbs_addL : ∀ (f g : List Int), sumAbs (addL f g) ≤ sumAbs f + sumAbs g
  | [], g => by simp [addL, sumAbs]
  | x :: f, [] => by simp [addL, sumAbs]
  | x :: f, y :: g => by
    have ih := sumAbs_addL f g
    have hxy : (x + y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_add_le x y
    simp only [addL, sumAbs]; omega

private theorem sumAbs_scaleL (c : Int) : ∀ (f : List Int), sumAbs (scaleL c f) ≤ c.natAbs * sumAbs f
  | [] => by simp [scaleL, sumAbs]
  | x :: f => by
    have ih := sumAbs_scaleL c f
    simp only [scaleL, sumAbs, Int.natAbs_mul, Nat.mul_add]; omega

private theorem dotV_unitL (env : List Int) : ∀ (i j : Nat), dotV env i (unitL j) = FQ.get env (i + j)
  | i, 0 => by simp [unitL, dotV]
  | i, j + 1 => by simp only [unitL, dotV, zero_mul, zero_add, dotV_unitL env (i + 1) j]; congr 1; omega

private theorem evalB_unitL (B : Int) : ∀ (j : Nat), evalB B (unitL j) = B ^ j
  | 0 => by simp [unitL, evalB]
  | j + 1 => by simp only [unitL, evalB, zero_add, evalB_unitL B j, pow_succ']

private theorem sumAbs_unitL : ∀ (j : Nat), sumAbs (unitL j) = 1
  | 0 => by decide
  | j + 1 => by simp [unitL, sumAbs, sumAbs_unitL j]

private theorem evalB_zero_of_lt (B : Int) (hB : 0 < B) : ∀ (cs : List Int),
    (sumAbs cs : Int) < B → evalB B cs = 0 → ∀ (env : List Int) (i : Nat), dotV env i cs = 0
  | [], _, _, _, _ => rfl
  | c :: cs, hrad, hev, env, i => by
    simp only [sumAbs, Nat.cast_add] at hrad; simp only [evalB] at hev
    have htail : evalB B cs = 0 := by
      by_contra hne
      have habs : 1 ≤ |evalB B cs| := Int.one_le_abs hne
      have hc : |c| = (c.natAbs : Int) := Int.abs_eq_natAbs c
      have hmul : B ≤ |B * evalB B cs| := by rw [abs_mul, abs_of_pos hB]; exact le_mul_of_one_le_right (le_of_lt hB) habs
      have hbc : B * evalB B cs = -c := by omega
      rw [hbc, abs_neg, hc] at hmul; omega
    have hc0 : c = 0 := by rw [htail, mul_zero, add_zero] at hev; exact hev
    have ih := evalB_zero_of_lt B hB cs (by omega) htail env (i + 1)
    simp only [dotV, hc0, zero_mul, zero_add, ih]

private def exprL : FQ.E → List Int
  | .v i => 0 :: unitL i
  | .k c => [c]
  | .add a b => addL (exprL a) (exprL b)
  | .sub a b => addL (exprL a) (scaleL (-1) (exprL b))
  | .mul c a => scaleL c (exprL a)
  | .mulr a c => scaleL c (exprL a)
  | .neg a => scaleL (-1) (exprL a)

private theorem dotI_exprL (env : List Int) : ∀ (e : FQ.E), dotI env (exprL e) = FQ.den env e
  | .v i => by simp [exprL, dotI, FQ.den, dotV_unitL]
  | .k c => by simp [exprL, dotI, dotV, FQ.den]
  | .add a b => by simp [exprL, dotI_addL, dotI_exprL env a, dotI_exprL env b, FQ.den]
  | .sub a b => by simp [exprL, dotI_addL, dotI_scaleL, dotI_exprL env a, dotI_exprL env b, FQ.den]; ring
  | .mul c a => by simp [exprL, dotI_scaleL, dotI_exprL env a, FQ.den]
  | .mulr a c => by simp [exprL, dotI_scaleL, dotI_exprL env a, FQ.den]; ring
  | .neg a => by simp [exprL, dotI_scaleL, dotI_exprL env a, FQ.den]

private theorem encE48_spec : ∀ (e : FQ.E),
    evalB (B48 : Int) (exprL e) = ((encE48 e).p : Int) - (encE48 e).n ∧ sumAbs (exprL e) ≤ (encE48 e).r
  | .v i => by
    simp only [exprL, encE48, evalB, evalB_unitL, sumAbs, sumAbs_unitL, nat_mul_eq, shift1_eq, Nat.succ_eq_add_one]
    constructor
    · simp only [Nat.cast_zero, sub_zero, zero_add, B48]
      have h48 : ((281474976710656 : Nat) : Int) = (2 : Int) ^ 48 := by norm_num
      rw [h48, ← pow_succ', ← pow_mul, mul_comm 48 (i + 1)]; norm_cast
    · omega
  | .k c => by
    cases c with
    | ofNat m => simp [exprL, encE48, evalB, sumAbs]
    | negSucc m =>
      simp only [exprL, encE48, evalB, sumAbs, Int.negSucc_eq, Nat.succ_eq_add_one]
      constructor
      · push_cast; ring
      · have : (-(↑m + 1 : Int)).natAbs = m + 1 := by omega
        omega
  | .add a b => by
    obtain ⟨ha1, ha2⟩ := encE48_spec a; obtain ⟨hb1, hb2⟩ := encE48_spec b
    refine ⟨?_, le_trans (sumAbs_addL _ _) (Nat.add_le_add ha2 hb2)⟩
    change evalB _ (addL (exprL a) (exprL b)) = ↑((encE48 a).p + (encE48 b).p) - ↑((encE48 a).n + (encE48 b).n)
    rw [evalB_addL, ha1, hb1]; push_cast; ring
  | .sub a b => by
    obtain ⟨ha1, ha2⟩ := encE48_spec a; obtain ⟨hb1, hb2⟩ := encE48_spec b
    refine ⟨?_, ?_⟩
    · change evalB _ (addL (exprL a) (scaleL (-1) (exprL b))) = ↑((encE48 a).p + (encE48 b).n) - ↑((encE48 a).n + (encE48 b).p)
      rw [evalB_addL, evalB_scaleL, ha1, hb1]; push_cast; ring
    · change sumAbs (addL (exprL a) (scaleL (-1) (exprL b))) ≤ (encE48 a).r + (encE48 b).r
      have h1 := sumAbs_scaleL (-1) (exprL b); have h2 := sumAbs_addL (exprL a) (scaleL (-1) (exprL b))
      simp only [Int.natAbs_neg, Int.natAbs_one, one_mul] at h1; omega
  | .neg a => by
    obtain ⟨ha1, ha2⟩ := encE48_spec a
    refine ⟨?_, ?_⟩
    · change evalB _ (scaleL (-1) (exprL a)) = ↑(encE48 a).n - ↑(encE48 a).p
      rw [evalB_scaleL, ha1]; ring
    · have h1 := sumAbs_scaleL (-1) (exprL a); simp only [Int.natAbs_neg, Int.natAbs_one, one_mul] at h1; exact le_trans h1 ha2
  | .mul c a | .mulr a c => by
    obtain ⟨ha1, ha2⟩ := encE48_spec a
    cases c with
    | ofNat m =>
      refine ⟨?_, ?_⟩
      · change evalB _ (scaleL (Int.ofNat m) (exprL a)) = ↑(m * (encE48 a).p) - ↑(m * (encE48 a).n)
        rw [evalB_scaleL, ha1]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
      · have h1 := sumAbs_scaleL (Int.ofNat m) (exprL a)
        change sumAbs _ ≤ m * (encE48 a).r; simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at h1
        exact le_trans h1 (Nat.mul_le_mul_left m ha2)
    | negSucc m =>
      refine ⟨?_, ?_⟩
      · change evalB _ (scaleL (Int.negSucc m) (exprL a)) = ↑((m + 1) * (encE48 a).n) - ↑((m + 1) * (encE48 a).p)
        rw [evalB_scaleL, ha1, Int.negSucc_eq]; push_cast; ring
      · have h1 := sumAbs_scaleL (Int.negSucc m) (exprL a)
        change sumAbs _ ≤ (m + 1) * (encE48 a).r
        have hna : (Int.negSucc m).natAbs = m + 1 := rfl
        rw [hna] at h1; exact le_trans h1 (Nat.mul_le_mul_left (m + 1) ha2)

private def Good (env : List Int) (p n r : Nat) : Prop :=
  ∃ cs : List Int, dotI env cs ≤ 0 ∧ evalB (B48 : Int) cs = (p : Int) - n ∧ sumAbs cs ≤ r

private def GoodNC (env : List Int) (nc : NCode) : Prop :=
  if nc.neg then Good env 0 nc.mag nc.rad else Good env nc.mag 0 nc.rad

private def seenEnc (env : List Int) : EncF → Prop
  | .atom nc => GoodNC env nc
  | .alt l r => seenEnc env l ∨ seenEnc env r
  | .both l r => seenEnc env l ∧ seenEnc env r

private def tdenEnc (env : List Int) : FT EncF → Prop
  | .l ef => seenEnc env ef
  | .b _ l r => tdenEnc env l ∧ tdenEnc env r

def fden (env : List Int) : FF → Prop
  | .r x => FQ.rden env x
  | .o l r => fden env l ∨ fden env r
  | .a l r => fden env l ∧ fden env r
  | .skip => True

def tden (env : List Int) : FT FF → Prop
  | .l f => fden env f
  | .b _ l r => tden env l ∧ tden env r

private theorem good_zero (env : List Int) : Good env 0 0 0 :=
  ⟨[], by simp [dotI, dotV], by simp [evalB], by simp [sumAbs]⟩

private theorem good_normN3 {env : List Int} {p n r : Nat} (h : Good env p n r) : GoodNC env (normN3 p n r) := by
  obtain ⟨cs, hd, he, hr⟩ := h; unfold normN3 GoodNC
  cases hb : Nat.ble n p with
  | false =>
    dsimp only; rw [if_pos rfl]
    have : ¬ (n ≤ p) := fun hle => by rw [Nat.ble_eq.mpr hle] at hb; cases hb
    exact ⟨cs, hd, by rw [he, nat_sub_eq]; omega, hr⟩
  | true =>
    dsimp only; rw [if_neg Bool.false_ne_true]
    have hle : n ≤ p := Nat.ble_eq.mp hb
    exact ⟨cs, hd, by rw [he, nat_sub_eq]; omega, hr⟩

private theorem good_add_nc {env : List Int} {p n r : Nat} {nc : NCode}
    (w : Nat) (h1 : Good env p n r) (h2 : GoodNC env nc) :
    (nc.neg = false → Good env (Nat.add p (Nat.mul w nc.mag)) n (Nat.add r (Nat.mul w nc.rad))) ∧
    (nc.neg = true → Good env p (Nat.add n (Nat.mul w nc.mag)) (Nat.add r (Nat.mul w nc.rad))) := by
  obtain ⟨c1, hd1, he1, hr1⟩ := h1
  have step : ∀ {p2 n2 r2 : Nat}, Good env p2 n2 r2 →
      Good env (Nat.add p (Nat.mul w p2)) (Nat.add n (Nat.mul w n2)) (Nat.add r (Nat.mul w r2)) := by
    rintro p2 n2 r2 ⟨c2, hd2, he2, hr2⟩
    refine ⟨addL c1 (scaleL w c2), ?_, ?_, ?_⟩
    · rw [dotI_addL, dotI_scaleL]; have hw : (0 : Int) ≤ w := Int.natCast_nonneg w; nlinarith
    · simp only [nat_add_eq, nat_mul_eq]; rw [evalB_addL, evalB_scaleL, he1, he2]; push_cast; ring
    · have ha := sumAbs_addL c1 (scaleL w c2); have hs := sumAbs_scaleL (w : Int) c2
      simp only [Int.natAbs_natCast] at hs; have hm := Nat.mul_le_mul_left w hr2
      simp only [nat_add_eq, nat_mul_eq]; omega
  constructor
  · intro hf; unfold GoodNC at h2; rw [hf, if_neg Bool.false_ne_true] at h2; exact step h2
  · intro ht; unfold GoodNC at h2; rw [ht, if_pos rfl] at h2; exact step h2

private theorem le_good {env : List Int} {a b : FQ.E} (h : FQ.den env a ≤ FQ.den env b) :
    GoodNC env (normN3 (Nat.add (encE48 a).p (encE48 b).n) (Nat.add (encE48 a).n (encE48 b).p)
      (Nat.add (encE48 a).r (encE48 b).r)) := by
  obtain ⟨ha1, ha2⟩ := encE48_spec a; obtain ⟨hb1, hb2⟩ := encE48_spec b
  apply good_normN3
  refine ⟨addL (exprL a) (scaleL (-1) (exprL b)), ?_, ?_, ?_⟩
  · rw [dotI_addL, dotI_scaleL, dotI_exprL, dotI_exprL]; omega
  · rw [evalB_addL, evalB_scaleL, ha1, hb1]; simp only [nat_add_eq]; push_cast; ring
  · have s1 := sumAbs_scaleL (-1) (exprL b); have s2 := sumAbs_addL (exprL a) (scaleL (-1) (exprL b))
    simp only [Int.natAbs_neg, Int.natAbs_one, one_mul] at s1; simp only [nat_add_eq]; omega

private theorem lt_good {env : List Int} {a b : FQ.E} (h : FQ.den env a < FQ.den env b) :
    GoodNC env (normN3 (Nat.succ (Nat.add (encE48 a).p (encE48 b).n)) (Nat.add (encE48 a).n (encE48 b).p)
      (Nat.succ (Nat.add (encE48 a).r (encE48 b).r))) := by
  obtain ⟨ha1, ha2⟩ := encE48_spec a; obtain ⟨hb1, hb2⟩ := encE48_spec b
  apply good_normN3
  refine ⟨addL (addL (exprL a) [1]) (scaleL (-1) (exprL b)), ?_, ?_, ?_⟩
  · rw [dotI_addL, dotI_addL, dotI_scaleL, dotI_exprL, dotI_exprL]; simp only [dotI, dotV, add_zero]; omega
  · rw [evalB_addL, evalB_addL, evalB_scaleL, ha1, hb1]
    simp only [evalB, mul_zero, add_zero, nat_add_eq, Nat.succ_eq_add_one]; push_cast; ring
  · have s1 := sumAbs_scaleL (-1) (exprL b); have s2 := sumAbs_addL (exprL a) [1]
    have s3 := sumAbs_addL (addL (exprL a) [1]) (scaleL (-1) (exprL b))
    simp only [Int.natAbs_neg, Int.natAbs_one, one_mul, sumAbs] at s1 s2
    simp only [nat_add_eq, Nat.succ_eq_add_one]; omega

private theorem encR48_sound {env : List Int} : ∀ {r : FQ.R}, FQ.rden env r → seenEnc env (encR48 r)
  | .le a b, h => by
    change GoodNC env (@N3.casesOn (fun _ => NCode) (encE48 a) fun ap an ar =>
      @N3.casesOn (fun _ => NCode) (encE48 b) fun bp bn br => normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br))
    have g := le_good h
    cases h1 : encE48 a with | mk ap an ar => cases h2 : encE48 b with | mk bp bn br =>
    rw [h1, h2] at g; exact g
  | .lt a b, h => by
    change GoodNC env (@N3.casesOn (fun _ => NCode) (encE48 a) fun ap an ar =>
      @N3.casesOn (fun _ => NCode) (encE48 b) fun bp bn br => normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br)))
    have g := lt_good h
    cases h1 : encE48 a with | mk ap an ar => cases h2 : encE48 b with | mk bp bn br =>
    rw [h1, h2] at g; exact g
  | .ge a b, h => by
    change GoodNC env (@N3.casesOn (fun _ => NCode) (encE48 a) fun ap an ar =>
      @N3.casesOn (fun _ => NCode) (encE48 b) fun bp bn br => normN3 (Nat.add bp an) (Nat.add bn ap) (Nat.add ar br))
    have g := le_good (show FQ.den env b ≤ FQ.den env a from h)
    cases h1 : encE48 a with | mk ap an ar => cases h2 : encE48 b with | mk bp bn br =>
    rw [h1, h2] at g; dsimp only at g ⊢; simpa [nat_add_eq, Nat.add_comm] using g
  | .gt a b, h => by
    change GoodNC env (@N3.casesOn (fun _ => NCode) (encE48 a) fun ap an ar =>
      @N3.casesOn (fun _ => NCode) (encE48 b) fun bp bn br => normN3 (Nat.succ (Nat.add bp an)) (Nat.add bn ap) (Nat.succ (Nat.add ar br)))
    have g := lt_good (show FQ.den env b < FQ.den env a from h)
    cases h1 : encE48 a with | mk ap an ar => cases h2 : encE48 b with | mk bp bn br =>
    rw [h1, h2] at g; dsimp only at g ⊢; simpa [nat_add_eq, Nat.add_comm] using g
  | .eq a b, h => by
    change GoodNC env (@N3.casesOn (fun _ => NCode) (encE48 a) fun ap an ar =>
      @N3.casesOn (fun _ => NCode) (encE48 b) fun bp bn br => normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)) ∧
      GoodNC env (@N3.casesOn (fun _ => NCode) (encE48 a) fun ap an ar =>
      @N3.casesOn (fun _ => NCode) (encE48 b) fun bp bn br => normN3 (Nat.add bp an) (Nat.add bn ap) (Nat.add ar br))
    have g1 := le_good (le_of_eq h); have g2 := le_good (le_of_eq h.symm)
    cases h1 : encE48 a with | mk ap an ar => cases h2 : encE48 b with | mk bp bn br =>
    rw [h1, h2] at g1 g2; dsimp only at g1 g2 ⊢
    exact ⟨g1, by simpa [nat_add_eq, Nat.add_comm] using g2⟩

private theorem encF48_sound {env : List Int} : ∀ {f : FF}, fden env f → seenEnc env (encF48 f)
  | .r _, h => encR48_sound h
  | .o _ _, h => h.imp encF48_sound encF48_sound
  | .a _ _, h => ⟨encF48_sound h.1, encF48_sound h.2⟩
  | .skip, _ => by unfold encF48 seenEnc GoodNC; exact good_zero env

private theorem encT48_sound {env : List Int} : ∀ {t : FT FF}, tden env t → tdenEnc env (encT48 t)
  | .l _, h => encF48_sound h
  | .b _ _ _, h => ⟨encT48_sound h.1, encT48_sound h.2⟩

private theorem withPad_sound {env : List Int} {n : Nat} {t : FT EncF} (h : tdenEnc env t) :
    tdenEnc env (withPad n t) := by
  have hz : seenEnc env (.atom ⟨false, 0, 0⟩) := by unfold seenEnc GoodNC; exact good_zero env
  exact ⟨h, ⟨⟨⟨⟨hz, hz⟩, ⟨hz, hz⟩⟩, ⟨⟨hz, hz⟩, ⟨hz, hz⟩⟩⟩, ⟨⟨⟨hz, hz⟩, ⟨hz, hz⟩⟩, ⟨⟨hz, hz⟩, ⟨hz, hz⟩⟩⟩⟩⟩

private theorem ftGet_sound {env : List Int} : ∀ {t : FT EncF}, tdenEnc env t → ∀ i, seenEnc env (ftGet t i)
  | .l _, h, _ => h
  | .b m _ _, h, i => by
    change seenEnc env (@Bool.casesOn (fun _ => EncF) (Nat.blt i m) (ftGet _ i) (ftGet _ i))
    cases Nat.blt i m
    · exact ftGet_sound h.2 i
    · exact ftGet_sound h.1 i

private theorem ftSet_sound {env : List Int} : ∀ {t : FT EncF}, tdenEnc env t → ∀ i {v},
    seenEnc env v → tdenEnc env (ftSet t i v)
  | .l _, _, _, _, hv => hv
  | .b m _ _, h, i, v, hv => by
    change tdenEnc env (@Bool.casesOn (fun _ => FT EncF) (Nat.blt i m)
      (.b m _ (ftSet _ i v)) (.b m (ftSet _ i v) _))
    cases Nat.blt i m
    · exact ⟨h.1, ftSet_sound h.2 i hv⟩
    · exact ⟨ftSet_sound h.1 i hv, h.2⟩

private theorem pickEnc_sound {env : List Int} : ∀ {ef : EncF}, seenEnc env ef →
    seenEnc env (pickEnc false ef) ∨ seenEnc env (pickEnc true ef)
  | .atom _, h => Or.inl h
  | .alt _ _, h => h
  | .both _ _, h => Or.inl h

private theorem stepEnc_sound {env : List Int} {t : FT EncF} (h : tdenEnc env t) (i : Nat) :
    tdenEnc env (stepEnc false i t) ∨ tdenEnc env (stepEnc true i t) :=
  (pickEnc_sound (ftGet_sound h i)).imp (ftSet_sound h i) (ftSet_sound h i)

private theorem projSide_sound {env : List Int} (s : Bool) : ∀ {ef : EncF}, seenEnc env ef → GoodNC env (projSide s ef)
  | .atom _, h => h
  | .alt _ _, _ => by unfold projSide GoodNC; exact good_zero env
  | .both l r, h => by
    cases s <;> dsimp only [projSide]
    · cases l with
      | atom _ => exact h.1
      | alt _ _ => unfold GoodNC; exact good_zero env
      | both _ _ => unfold GoodNC; exact good_zero env
    · cases r with
      | atom _ => exact h.2
      | alt _ _ => unfold GoodNC; exact good_zero env
      | both _ _ => unfold GoodNC; exact good_zero env

private theorem overNat48_false {env : List Int} {p n r : Nat} (hg : Good env p n r) (ho : overNat48 p n r = true) : False := by
  obtain ⟨cs, hd, hev, hr⟩ := hg
  simp only [overNat48, Bool.and_eq_true, Nat.ble_eq, nat_add_eq, M48] at ho
  cases cs with
  | nil => simp only [evalB] at hev; omega
  | cons c0 tail =>
    simp only [dotI] at hd; simp only [evalB] at hev; simp only [sumAbs] at hr
    have hB : (B48 : Int) = 281474976710656 := rfl
    have hBpos : (0 : Int) < (B48 : Int) := by rw [hB]; omega
    have htail : evalB (B48 : Int) tail = 0 := by
      by_contra hne
      have habs : 1 ≤ |evalB (B48 : Int) tail| := Int.one_le_abs hne
      have hmul : (B48 : Int) ≤ |(B48 : Int) * evalB (B48 : Int) tail| := by
        rw [abs_mul, abs_of_pos hBpos]; exact le_mul_of_one_le_right (le_of_lt hBpos) habs
      have hc0 : |c0| = (c0.natAbs : Int) := Int.abs_eq_natAbs c0
      have hdiff : (B48 : Int) * evalB (B48 : Int) tail = (p : Int) - n - c0 := by omega
      rw [hdiff] at hmul
      have htri : |(p : Int) - n - c0| ≤ |(p : Int) - n| + |c0| := abs_sub ((p : Int) - n) c0
      have hpn : |(p : Int) - n| = (p : Int) - n := abs_of_nonneg (by omega)
      rw [hpn, hc0] at htri; omega
    have hdv := evalB_zero_of_lt (B48 : Int) hBpos tail (by omega) htail env 0
    rw [htail, mul_zero, add_zero] at hev; rw [hdv, add_zero] at hd; omega

private theorem execSym_succ (cur : FT EncF) (gRule gTerm nRules fuel sid p neg r : Nat) (cont : Nat → Nat → Nat → Bool) :
    execSym cur gRule gTerm nRules (fuel + 1) sid p neg r cont =
    @Bool.casesOn (fun _ => Bool) (Nat.blt sid nRules)
      (let tv := Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
       let idx := Nat.land tv 255
       let sd := Nat.beq (Nat.land (Nat.shiftRight tv 8) 1) 1
       let v := Nat.land (Nat.shiftRight tv 9) 63
       let rSign := Nat.land (Nat.shiftRight tv 15) 1
       let rmg := Nat.shiftRight tv 16
       @NCode.casesOn (fun _ => Bool) (projSide sd (ftGet cur idx)) fun vn vm vr =>
         let a := peelFast48 p neg v rSign rmg vn vm
         @Bool.casesOn (fun _ => Bool) vn
           (fc3 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) cont)
           (fc3 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) cont))
      (let pr := Nat.land (Nat.shiftRight gRule (Nat.mul sid 24)) 16777215
       execSym cur gRule gTerm nRules fuel (Nat.land pr 4095) p neg r fun p1 n1 r1 =>
       execSym cur gRule gTerm nRules fuel (Nat.shiftRight pr 12) p1 n1 r1 cont) := rfl

private theorem execSym_false {env : List Int} {cur : FT EncF} (hcur : tdenEnc env cur)
    (gRule gTerm nRules : Nat) (fuel : Nat) :
    ∀ (sid p neg r : Nat) (cont : Nat → Nat → Nat → Bool), Good env p neg r →
    (∀ (p' n' r' : Nat), Good env p' n' r' → cont p' n' r' = false) →
    execSym cur gRule gTerm nRules fuel sid p neg r cont = false := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro sid p neg r cont hg hcont; rw [execSym_succ]
    cases Nat.blt sid nRules <;> dsimp only
    · set tv := Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
      have hnc := projSide_sound (Nat.beq (Nat.land (Nat.shiftRight tv 8) 1) 1) (ftGet_sound hcur (Nat.land tv 255))
      cases hpr : projSide (Nat.beq (Nat.land (Nat.shiftRight tv 8) 1) 1) (ftGet cur (Nat.land tv 255)) with
      | mk vn vm vr =>
        rw [hpr] at hnc; dsimp only
        have hcomb := good_add_nc (peelFast48 p neg (Nat.land (Nat.shiftRight tv 9) 63) (Nat.land (Nat.shiftRight tv 15) 1) (Nat.shiftRight tv 16) vn vm) hg hnc
        cases vn <;> dsimp only <;> rw [fc3_eq]
        · exact hcont _ _ _ (hcomb.1 rfl)
        · exact hcont _ _ _ (hcomb.2 rfl)
    · exact ih _ p neg r _ hg fun p1 n1 r1 hg1 => ih _ p1 n1 r1 cont hg1 hcont

private theorem execSym_cont_false (cur : FT EncF) (gRule gTerm nRules : Nat) (fuel : Nat) :
    ∀ (sid p neg r : Nat) (cont : Nat → Nat → Nat → Bool),
    (∀ (p' n' r' : Nat), cont p' n' r' = false) → execSym cur gRule gTerm nRules fuel sid p neg r cont = false := by
  induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro sid p neg r cont hc; rw [execSym_succ]
    cases Nat.blt sid nRules <;> dsimp only
    · cases projSide _ (ftGet cur _) with
      | mk vn _ _ => dsimp only; cases vn <;> dsimp only <;> rw [fc3_eq] <;> exact hc _ _ _
    · exact ih _ p neg r _ fun p1 n1 r1 => ih _ p1 n1 r1 cont hc

private theorem readSym_false (u : Nat) (k : Nat → Nat → Bool) (h : ∀ s u', k s u' = false) : readSym u k = false := by
  unfold readSym; cases Nat.beq (Nat.land u 1) 0 <;> dsimp only
  · cases Nat.beq (Nat.land u 2) 0 <;> exact h _ _
  · exact h _ _

private theorem readW_false (u : Nat) (k : Nat → Nat → Bool) (h : ∀ w u', k w u' = false) : readW u k = false := by
  unfold readW; cases Nat.beq (Nat.land u 1) 0 <;> dsimp only
  · cases Nat.beq (Nat.land u 2) 0 <;> exact h _ _
  · exact h _ _

private theorem runSyms_false {env : List Int} {cur : FT EncF} (hcur : tdenEnc env cur)
    (gRule gTerm nRules : Nat) (np : Nat) :
    ∀ (p neg r u : Nat) (cont : Nat → Bool), Good env p neg r →
    runSyms cur gRule gTerm nRules np p neg r u cont = false := by
  induction np with
  | zero =>
    intro p neg r u cont hg; change (overNat48 p neg r && cont u) = false
    cases ho : overNat48 p neg r
    · rfl
    · exact False.elim (overNat48_false hg ho)
  | succ np ih =>
    intro p neg r u cont hg
    change readSym u (fun sid u' => execSym cur gRule gTerm nRules 32 sid p neg r fun p' n' r' => runSyms cur gRule gTerm nRules np p' n' r' u' cont) = false
    apply readSym_false; intro sid u'
    exact execSym_false hcur gRule gTerm nRules 32 sid p neg r _ hg fun p' n' r' hg' => ih p' n' r' u' cont hg'

private theorem runSyms_cont_false (cur : FT EncF) (gRule gTerm nRules : Nat) (np : Nat) :
    ∀ (p neg r u : Nat) (cont : Nat → Bool), (∀ (u' : Nat), cont u' = false) →
    runSyms cur gRule gTerm nRules np p neg r u cont = false := by
  induction np with
  | zero => intro p neg r u cont hc; change (overNat48 p neg r && cont u) = false; rw [hc]; cases overNat48 p neg r <;> rfl
  | succ np ih =>
    intro p neg r u cont hc
    change readSym u (fun sid u' => execSym cur gRule gTerm nRules 32 sid p neg r fun p' n' r' => runSyms cur gRule gTerm nRules np p' n' r' u' cont) = false
    apply readSym_false; intro sid u'
    exact execSym_cont_false cur gRule gTerm nRules 32 sid p neg r _ fun p' n' r' => ih p' n' r' u' cont hc

private theorem runSeeds_succ (cur : FT EncF) (gRule gTerm nRules np ns p neg r u : Nat)
    (cont : Nat → Bool) :
    runSeeds cur gRule gTerm nRules np (ns + 1) p neg r u cont =
    readW (Nat.shiftRight u 9) (fun w u' =>
      @NCode.casesOn (fun _ => Bool) (projSide (Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1) (ftGet cur (Nat.land u 255))) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (fc3 (Nat.add p (Nat.mul w vm)) neg (Nat.add r (Nat.mul w vr)) fun p' n' r' =>
            runSeeds cur gRule gTerm nRules np ns p' n' r' u' cont)
          (fc3 p (Nat.add neg (Nat.mul w vm)) (Nat.add r (Nat.mul w vr)) fun p' n' r' =>
            runSeeds cur gRule gTerm nRules np ns p' n' r' u' cont)) := rfl

private theorem runSeeds_false {env : List Int} {cur : FT EncF} (hcur : tdenEnc env cur)
    (gRule gTerm nRules np : Nat) (ns : Nat) :
    ∀ (p neg r u : Nat) (cont : Nat → Bool), Good env p neg r →
    runSeeds cur gRule gTerm nRules np ns p neg r u cont = false := by
  induction ns with
  | zero => intro p neg r u cont hg; exact runSyms_false hcur gRule gTerm nRules np p neg r u cont hg
  | succ ns ih =>
    intro p neg r u cont hg
    rw [runSeeds_succ]
    apply readW_false; intro w u'
    have hnc := projSide_sound (Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1) (ftGet_sound hcur (Nat.land u 255))
    cases hpr : projSide (Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1) (ftGet cur (Nat.land u 255)) with
    | mk vn vm vr =>
      rw [hpr] at hnc; dsimp only
      have hcomb := good_add_nc w hg hnc
      cases vn <;> dsimp only <;> rw [fc3_eq]
      · exact ih _ _ _ _ _ (hcomb.1 rfl)
      · exact ih _ _ _ _ _ (hcomb.2 rfl)

private theorem runSeeds_cont_false (cur : FT EncF) (gRule gTerm nRules np : Nat) (ns : Nat) :
    ∀ (p neg r u : Nat) (cont : Nat → Bool), (∀ (u' : Nat), cont u' = false) →
    runSeeds cur gRule gTerm nRules np ns p neg r u cont = false := by
  induction ns with
  | zero => intro p neg r u cont hc; exact runSyms_cont_false cur gRule gTerm nRules np p neg r u cont hc
  | succ ns ih =>
    intro p neg r u cont hc; rw [runSeeds_succ]
    apply readW_false; intro w u'
    cases projSide _ (ftGet cur _) with
    | mk vn _ _ => dsimp only; cases vn <;> dsimp only <;> rw [fc3_eq] <;> exact ih _ _ _ _ _ hc

private theorem evalTree_succ (gRule gTerm nRules : Nat) (zLD : FT Nat) (depth : Nat)
    (cur : FT EncF) (u : Nat) (cont : Nat → Bool) :
    evalTree gRule gTerm nRules zLD (depth + 1) cur u cont =
    (let tag := Nat.land u 3
     let u1 := Nat.shiftRight u 2
     @Bool.casesOn (fun _ => Bool) (Nat.beq tag 0)
       (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 1)
         (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 2)
           (let v := Nat.land u1 63
            let sl := Nat.land (Nat.shiftRight u1 6) 255
            let k := decZZ (Nat.land (Nat.shiftRight u1 14) 4095)
            evalTree gRule gTerm nRules zLD depth (ftSet cur sl (encR48 (.lt (.v v) (.k k)))) (Nat.shiftRight u1 26)
              (fun uR => evalTree gRule gTerm nRules zLD depth (ftSet cur sl (encR48 (.le (.k k) (.v v)))) uR cont))
           (evalLeaf cur gRule gTerm nRules u1 cont))
         (evalTree gRule gTerm nRules zLD depth cur (ftGet zLD (Nat.land u1 4095)) (fun _ => cont (Nat.shiftRight u1 12))))
       (let idx := Nat.land u1 255
        evalTree gRule gTerm nRules zLD depth (stepEnc false idx cur) (Nat.shiftRight u1 8)
          (fun uR => evalTree gRule gTerm nRules zLD depth (stepEnc true idx cur) uR cont))) := rfl

private theorem evalTree_cont_false (gRule gTerm nRules : Nat) (zLD : FT Nat) (depth : Nat) :
    ∀ (cur : FT EncF) (u : Nat) (cont : Nat → Bool), (∀ (u' : Nat), cont u' = false) →
    evalTree gRule gTerm nRules zLD depth cur u cont = false := by
  induction depth with
  | zero => intro _ _ _ _; rfl
  | succ depth ih =>
    intro cur u cont hc; rw [evalTree_succ]; dsimp only
    cases Nat.beq (Nat.land u 3) 0 <;> dsimp only
    · cases Nat.beq (Nat.land u 3) 1 <;> dsimp only
      · cases Nat.beq (Nat.land u 3) 2 <;> dsimp only
        · exact ih _ _ _ fun _ => ih _ _ _ hc
        · unfold evalLeaf; exact runSeeds_cont_false cur gRule gTerm nRules _ _ 0 0 0 _ cont hc
      · exact ih cur _ _ fun _ => hc _
    · exact ih _ _ _ fun _ => ih _ _ _ hc

private theorem evalTree_false {env : List Int} (gRule gTerm nRules : Nat) (zLD : FT Nat) (depth : Nat) :
    ∀ (cur : FT EncF) (u : Nat) (cont : Nat → Bool), tdenEnc env cur →
    evalTree gRule gTerm nRules zLD depth cur u cont = false := by
  induction depth with
  | zero => intro _ _ _ _; rfl
  | succ depth ih =>
    intro cur u cont hcur; rw [evalTree_succ]; dsimp only
    cases Nat.beq (Nat.land u 3) 0 <;> dsimp only
    · cases Nat.beq (Nat.land u 3) 1 <;> dsimp only
      · cases Nat.beq (Nat.land u 3) 2 <;> dsimp only
        · set u1 := Nat.shiftRight u 2
          set v := Nat.land u1 63
          set k := decZZ (Nat.land (Nat.shiftRight u1 14) 4095)
          cases lt_or_ge (FQ.get env v) k with
          | inl hlt => exact ih _ _ _ (ftSet_sound hcur _ (encR48_sound (r := .lt (.v v) (.k k)) hlt))
          | inr hge =>
            exact evalTree_cont_false gRule gTerm nRules zLD depth _ _ _ (fun _ =>
              ih _ _ _ (ftSet_sound hcur _ (encR48_sound (r := .le (.k k) (.v v)) hge)))
        · unfold evalLeaf; exact runSeeds_false hcur gRule gTerm nRules _ _ 0 0 0 _ cont (good_zero env)
      · exact ih cur _ _ hcur
    · cases stepEnc_sound hcur (Nat.land (Nat.shiftRight u 2) 255) with
      | inl hL => exact ih _ _ _ hL
      | inr hR => exact evalTree_cont_false gRule gTerm nRules zLD depth _ _ _ fun _ => ih _ _ _ hR

private theorem validUTree_false {env : List Int} (gRule gTerm nRules : Nat) (zLD : FT Nat) :
    ∀ (tr : UTree) (cur : FT EncF), tdenEnc env cur → validUTree gRule gTerm nRules zLD tr cur = false
  | .d i l r, cur, hcur => by
    change (validUTree gRule gTerm nRules zLD l (stepEnc false i cur) &&
      validUTree gRule gTerm nRules zLD r (stepEnc true i cur)) = false
    cases stepEnc_sound hcur i with
    | inl hL => rw [validUTree_false gRule gTerm nRules zLD l _ hL]; rfl
    | inr hR => rw [validUTree_false gRule gTerm nRules zLD r _ hR]; cases validUTree gRule gTerm nRules zLD l _ <;> rfl
  | .k v sl c l r, cur, hcur => by
    change (validUTree gRule gTerm nRules zLD l (ftSet cur sl (encR48 (.lt (.v v) (.k c)))) &&
      validUTree gRule gTerm nRules zLD r (ftSet cur sl (encR48 (.le (.k c) (.v v))))) = false
    cases lt_or_ge (FQ.get env v) c with
    | inl hlt => rw [validUTree_false gRule gTerm nRules zLD l _ (ftSet_sound hcur sl (encR48_sound (r := .lt (.v v) (.k c)) hlt))]; rfl
    | inr hge =>
      rw [validUTree_false gRule gTerm nRules zLD r _ (ftSet_sound hcur sl (encR48_sound (r := .le (.k c) (.v v)) hge))]
      cases validUTree gRule gTerm nRules zLD l _ <;> rfl
  | .c u, cur, hcur => evalTree_false gRule gTerm nRules zLD 256 cur u (fun _ => true) hcur

theorem treeFalse (gRule gTerm nRules : Nat) (zLD : FT Nat)
    (env : List Int) (n : Nat) (t : FT FF) (tr : UTree)
    (h : tden env t)
    (ok : validUTree gRule gTerm nRules zLD tr (withPad n (encT48 t)) = true) : False := by
  have hf := validUTree_false gRule gTerm nRules zLD tr (withPad n (encT48 t)) (withPad_sound (encT48_sound h))
  rw [hf] at ok; exact Bool.false_ne_true ok

private theorem encListAux_sound {env : List Int} : ∀ (lo : Nat) (rs : List FQ.R),
    FQ.All env rs → tdenEnc env (encListAux lo rs)
  | _, [], _ => by unfold encListAux tdenEnc seenEnc GoodNC; exact good_zero env
  | _, [_], h => encR48_sound h.1
  | lo, _ :: _ :: _, h => ⟨encR48_sound h.1, encListAux_sound (Nat.add lo 1) _ h.2⟩

theorem leafFalse (gRule gTerm nRules : Nat) (env : List Int) (rs : List FQ.R) (u : Nat)
    (ok : evalLeaf (encListAux 0 rs) gRule gTerm nRules u (fun _ => true) = true) :
    FQ.ApplyRows env rs :=
  FQ.curryRows env rs fun hall => by
    have hcur := encListAux_sound 0 rs hall
    have hf := runSeeds_false hcur gRule gTerm nRules
      (Nat.land (Nat.shiftRight u 4) 63) (Nat.land u 15) 0 0 0 (Nat.shiftRight u 10) (fun _ => true) (good_zero env)
    change runSeeds (encListAux 0 rs) gRule gTerm nRules
      (Nat.land (Nat.shiftRight u 4) 63) (Nat.land u 15) 0 0 0 (Nat.shiftRight u 10) (fun _ => true) = true at ok
    rw [hf] at ok; exact Bool.false_ne_true ok

end
end
end _FQP48_TEdgePart0x70

private abbrev _FL {α : Type} := @_FQP48_TEdgePart0x70.FT.l α
private abbrev _FB {α : Type} := @_FQP48_TEdgePart0x70.FT.b α
private abbrev _FP {α : Type} := @_FQP48_TEdgePart0x70.b2 α
private abbrev _FY {α : Type} := @_FQP48_TEdgePart0x70.b3 α
private abbrev _FQ {α : Type} := @_FQP48_TEdgePart0x70.b4 α
private abbrev _FH {α : Type} := @_FQP48_TEdgePart0x70.b8 α
private abbrev _FW {α : Type} := @_FQP48_TEdgePart0x70.b16 α
private abbrev _FR := _FQP48_TEdgePart0x70.FF.r
private abbrev _FO := _FQP48_TEdgePart0x70.FF.o
private abbrev _FA := _FQP48_TEdgePart0x70.FF.a
private abbrev _FS := _FQP48_TEdgePart0x70.FF.skip
private abbrev _FD := _FQP48_TEdgePart0x70.UTree.d
private abbrev _FK := _FQP48_TEdgePart0x70.UTree.k
private abbrev _FC := _FQP48_TEdgePart0x70.UTree.c
private noncomputable def _fgR : Nat := 0x2461ee1e71e61ed1e41e51de1d51a41df1931dd18d1d915e1591563f53f43f33f23f73ea1e33553f62511aa2891612873e62be23d2141fb33c18f2041893100c81f92db2692041f433827e18e20e33b3cb2c52442e02441d23fb2553103033cf3091c73eb21734c3481b42e81c63e023d2be1732991813d015722615e2803161f62701f12eb3191ae1ac1ae31525c28026c27f16227e2d827c1bc2512772d82e03812463083f93f833b2542563d21533e82fd26f29924e1b13db3cf25a23a3ca1591ac1fd23a2001543cd2d931526e15329f16b1d31f51831f81ba0c717a24615c0001ab2e82390c62152922c235429a2921f61f62b51ca1cc1d01cb00123723920b19429917b1bd0052043551b908538f3fa1b31f92e53e21ce0ca1c92f41c504f0cc16a17616801b1fa38c3591fc21c2990362313de3d222522f2c827e1821f120c2373bf2343e92e42191be2b61b21b017304e1ad1ad2d82171972561962461952803e52552442461ad3cb29f3db22f00429f21a37f15621c30d30c08417423a17216620b1981c02271af2f82fd22739c02915f15917320323a2443a41fb2173de1b72272ce3052e420737d2560c436936a23a3d93d926d00223a2da22f25538f17222615430824633725423a26f1f92d92963de3dd33b3d21f01ef1e21ec2521eb15d1e92001e81ea1e025c1da3471d42231a90c51a71fb1a31e11a11f419201319122918c20418b0c818a1781883021871fe1703a616f2310d21640d127d0d00530cf2070ce2920cd20808e22708c0c70552470520c517a1a21631a01631ae0392c402b1dc1b50d31b529f1b53031b220b01e1bf00b16415b1860061bf0062af01000e00f1710361581572271571a81ad1a61ad2bf01a0090040001542dd36520526503a3a63943a61ae35b3ed22c2191f72332373d92751f92a22002181d62352df23522e2ca3ae2341902702522c81fb2880122871c23471c32c61c229b1c32c520422831b3df1f12c21f323f23c1fc2db21b24c23d35a2852a62852eb2141f32141fd21421426b2af3d619f2ba1ff1fa1db2313992de3d32de2d92dd15337f2f02301d737e2d32b80542693e73d020f33a1f325a22730c2d92262201f430b1f41d830925022f2272d92392021c11fd08d2011a52062092061f41f51c122402a20e24420e21f2451f130427b2b134529201d21216529f31b26e15b23e00421a1f22592122d822e2b22e903721a39826725b1b81771531741fa1f12021f123c3d90c32b02933cb08619e16e19d16119c20e1852021842941ba00508b16d17600200d20301022701000300f23329003832e23d27922e2793f03ef31b3ec08a2ab23823720427421c2081f334f2e82532432162ee2161d131905124d32523e01c1fb34225e3f12df3ae2df16c28500123c1f621422e24a2311fa2112b938125a26f2262581f424c27f2633372372d80c42d52271fd0023062dc22e2062b10282930c424428f2d01f921c1792853da22f2412452122883993472833d71541ac39b23a1533101fb1cf1561cd31419b08619a1b60cb2020892080882310870011b41b01940021af17f0c61f101129200a02815b15d15a0081ab0091ab1533a41b639835d2743992a22b33e31c827000f2870502e81803162c42151692e530521c20422922d1ff2072bc2123802c42040362dc2dc3d130523008421a0c51f430a2801f127f2462b417e2021782022112062493e125b30e20e30b20721926f22d29921e2272d51f81582e01c415316722700d32c3ee33c2390362d126f2a80043e80c923515c1fb20c23c20c1ff2273d620e2bb26733921722522730620d2240c33ca00225635b26e21f23d29c2262dd1f919917d17c3262493e52412c21fc24c2271fb3dc2853d83d72273ce3ea2d920402700515a22729822725622e3d42d91602941583d61553d332b1f12520022981f625a2272b431b36920e22d2272bf30d2261552262270073cc38b20221524121b1bb21432124424615717521a3e43d73d601a1ab21a20027d25536c3e438b3cc2d722e3df2003362003072541fb3d52d722723a1533ca2001f822733726f287224266
private noncomputable def _fgT : Nat := 0x61014314061120b0cb0086580c3080e492012040586082001c0018a190c40584281032a06188130810886401c3140818a140c5037e2840714060160908304a0183ff141c0160a00b0204082c2080218e020820306101830814182059030484480c3340a0060a0810600181431c0619215204018648143080419604083050638103200a1940200b00201804b142258a120c086020814430121000a0890b86083c3303a1181d0850e0a18241040c10a18089048640504081e1881b0830e040000236201821404403844854314265940008a018e28144302219a170c40d002818210081810f0ca8484105c3341a1120c083088608582002058a0e0c50106680c20424006040ca8502081d00c22181062c50a0604243341400e050800a06581820c20204080c303844810b142e182130070306683e40c0df8a150cb0c04104c20c3a192031430906542020816102130c08886184443016408110850a04285c20c02184010810a0860303143011b0c080088618702043410a1b08102842864334161020a0890684205c3021a1120e0c30d84186c810102180620a04862053f14241960c0810786501431c12196100cb088428583181c1860a0c90500581c30430190120000290204020810112132040306205c3241000a040010204481c200061810e0820906206081028102159030286187422404100040c803041008214241021b0c10a861000200020000608a0006287033418286070840d80401030c3419a1008100844818214041081a0080304480031c0e19410403098608488101a198151020106284831c2658a150cd0c06605821022106031430306685430c2019505082070418200040c1070f0c80206685033038196070cd040608388102a19a160c8018448043200418a16089078400383341c10a072040386482c3143618c070c90486105450c10118150cd030648083082df8a130820506684c8102410a1a0c50a84004830c0210816102020648102002a196050c30486005450c2619210044020e28082042c10a0c080058420143241e18a090cb098660683080618c060c10384481430c2418c0204403041818208121080b0890400401433404184100840afe28442041c102180c5078e28103240e180070c3018618383001c184080c10c8668100201210a110c20786083402014186040c9000460702001a28605082000058182041a196090ca838654002140a1860c0c207061864408020020508908040024334121960f0830380381c3241a00a0508002865418b142c182110cd0384001c32c24190110840106083032c101040f0840084100c32c2a286140c7090018181040810a0a0810b86105081026108060c103063024224281900a0820800181c30c0c10814143018638502100e192010850806180820c34102090c70b84202050c22180060c50686182031c2a1040c0c7058628202040c10a0e0c20988100c30c1e1800c102028460682260010a0b1430806500432026118160c50d06205450c041000c0840986086c20c04184110c5070630202040418c030810186582831c1a180090c20484283c224241080c0c20910200830016286040810c84103432a041800d0810406182c02c0a198180830206180032010180080840704003c3180818e0a0c50884203430c1a18a0708405062840810081900e044028638003302e18c0b085068418142303218a0c00002065404320121840d0c00006484820c32118180c2060660643002419614084078600282040e1800f0c80086383032c1c1960d0830006005021020112110c20586205831414118170c60606403c0040e180100c80806383830c0a108120cb0584500431416180130840006403432000180020c7088630143002218c0a0c00086402c30006180050c70786001031c201900c
private noncomputable def _fzL : _FQP48_TEdgePart0x70.FT Nat := (_FB 128 (_FB 64 (_FB 32 (_FB 16 (_FW 0 0x442573d8a409918e42580a38c42c1b15752b9eb00a30c72212d9c8c727cc7eb2b9c813014818042560d8a463ae35805186010344362918eb89026028c300800011a0002e660221282f610264639096028e310b0462b1faca0bac028c31cb449f31faca0b204c051860109582315908e505d6014618040c285908e5059026028a300800011a0002e660c1bfe67b80c10c0c00153ccf3174cae7d840990960290310062a799e62e9ec213d71204c0520600018 0x1b898ae58993760850f01061b210420f7a0208363a50f927e2090a020a30398c9dbde80818c0e62a7690a020630380000b20002e66011926fcba31f9c50f01061b21156ca9ac0208363a3f3927e549026020a30398ca1358040c6073154248130103181c00005900017330901dd091195a67d24ec8501051824 0x5341d500216333349bf20cc82f9d5e00830c00016bc890664db905f3a80828c00008042992419f520e9036020a300002029a0e88010b19bba419905e0e9036020a30000202ea0002c660a483aa0042c66668220bc8272adde00830c00016a70ad26dc82f209cab701061800010085324a1fea41d2adc041460000405241d100216330c56905e0e956e020a30000202ea0002c661814fe54181810c184f2435821f1c8f30105188032b47c7201c1d206c0418600030 0x155206e652b1c7c7212c061c620aa90763e390cea2c6a030e31c5549131f1c9f3219d450187180424aa90772ea8b1a80c30c02065566597545018518040001690001733010893df32958e45b8f8e42580c40c4211743e390cf2cc6a030e31c4f48b71f1c9f3219e59018718042508ba976598d406186010327aea5d964061460100005a40005ccc082b0c7f7014218080060dc2240dcca563916e42580c40c40198369eba201cc13514061c600008 0x3903040005ccc03503040005ccc24077424465694d4b9f24eca101061824 0x68237c963221cb832abcc9f2aacb3fbe3add6c13e0adea60824a 0x7101e438 0x5872eec9bf237cd5b2a5c98b014818803161c9bf356c98b31bc92b286cbbb2a5c052860000d500016330100961e54b9316028a310062c382262cc6f24aca1b2c3ca9701491800035400058cc382b0ccdb038218388048c7209ca1b2eeca9701461838 _h0 (_x0 _h0 50 0x1ccd72aba3e52efb43b52656c5d471cf2206d2940c641c0a7a6658a34fd0001) (_xR _h0 13 0 0x295c809e706ae3dbd47092060090d5764531eeea82ac63d29cfa7f42560a0f0930082642f) 0x32a405d70441391b6f0041860000b53992936e41391b6020a300002010a485d7287de03a46d80830c000080ca86c941d236c0410600004 0x44990c7068ce6535e1a4cd915e0310303f20042c67a2c1a0882729af0d22bcd530448180004b418218e01355c9d7242f3c178473a4e0f14a0600d50001633 0x11926fcba31f9c85718bc041c6c8455b2a485728020a363a3f3927e5490ae020a30398ca1242b940104181cc5509215c040c607000 0x371315cb1326ec110ae31780838d9082104a128020a363a50f927e20942020a30398c9da50940104181cc54ed284040c607000 0x41fdcd04a4f597fe5c9ea383f06d39676071ca846825e05fd9b7e020c303b2000381f0895709487b36ecbfb486bb2b058e30010d03c2255c2521fc9eb36dc52f0107180086c5c08) (_FW 16 0x72b72389a8e8807146015408 0x893169c877284cd9206070c301a20042e6629d90ee5cf94240cb9704c61800012438 0x180d7924ecb0f215c04146 0x86383411aa646f93b672b94d78680a48c0fc8010b19e8b06821a1c84fc348af0447180004b418 0x2b5ed274c7c7f375e4e1001c4280890000a900018 0x842bfb723e9c3a8807186 0x20dc9bb2b6c130c6 0x68237d6111664f955647d950f129542d83388692ae0920a 0x29f90f66ed7d23f087436070ca010448 0x223b09ab212cb739c028e37821ac0d0860021733 0x8675492c2c04106f043581e10c0042e6640188115492c2c041460001b10001733 0x4e948f2ace010418171002173301f400 0x4498b4e525ce266c903038618171002173301f400 0x16aef3723e98fd68807186 0x180c80724ecb0f204c04146 0xa764039497389032e5c14186)) (_FB 48 (_FW 32 0xc1f10c093b656dbc0106181d500216332020113b656dbc01061800 0x224c01046 0xf806046 0x20dc86b2b6c140c6 0x341afe49fac222ce872aacd8323ec05246 0x83fb8a462c5944ec007186029408 0xe3484b22ec9a7211c9ab204c051c6 0x1cd81f7d59207c652856081869560b631247df194a1582061804 0x1044761c0647796e738051c6 0x10b295c40fc3ac007186 0x72b723e38e28807146 0x5b7bcdc8fa668396fe88071c6 0x1c4e7a3f190be3ff90b6030c30ac643191d79e90be42dac01871804 0x266c01046 0xf803046 0x20111b6479bc0106181d10021633) (_FW 48 0x20dc9bb25dc150c6 0x1f1274c527d793840070ca033400 0x19403046 0xf80a046 0x7826ec0c086 0x261c95b25dc100c6 0x1a16111664f955647d9187324660fa032cabe0c83cf66be091ce 0x1c34210c7f31f5c853ab482b80d8a530647542960a20a 0x1d8ac3244e5122ec917304cdef2b1c06246 0x2d5cc232e9ca73270cb2329dc8d321fc84f34dce37240c06346 0x80f2d5cba7226c9c7cb4a77234c87f213c903381c06306 0xa68fde4ef914e4338c6643f95966006246 0x165cc43ec487322ec947211cab7216c05246 0x827601784f5e4e0d04a 0xb762bd90de6ed7d23f0874360710a 0x80498b355c7e3242f3c178473a4e0f14a))) (_FB 96 (_FB 80 (_FW 64 0x20e229c7f720bc7f3205f35102a184c0620a 0x250c2248f8e5808146 0x4a184491f1c656e5608146 0x4215fc951f4c8271ffee22071c6 0xa765cb90f643b94240c13186 0x148a4fca489b5c40f8fd6c007206 0x83fb8a4640fa4ac007186 0x544a4f1fbc89b5c2c5944ec007206 0x1e26fdad22dc9371ffc041c6 0x4f243582253c9371ffc04186 0x8630567d211cba3216c05186 0x863804827286ca0b2a5c05186 0x60921e0491e6a004186 0x6090364891e6a004186 0x12b295c40fc3ac007186 0x2b3f2173c80724ecb0f204c041c6) (_FW 80 0x31483b243c617fd404186 0x629036e88dffd404186 0x34b822adc8f3ea404146 0x27926fc0dea404106 0x5348eb277c7cb1fac963288ed8e5605206 0xa691d63e5e6a647af28ed8e56051c6 0x10857f5c3e9c3a8807186 0x942fd914e248fbe5808186 0x14ec84f3649032e5c13146 0x250c2248f8e32464e08146 0x20dc913303c130c6 0x20dc95325dc130c6 0x7826ec0d086 0x261c86b2e0c130c6 0x20dc95b3c1c150c6 0x20dc9bb25dc140c6)) (_FB 112 (_FW 96 0xe248d71f8c85f1ffcc6b2d6c766e101c6 0xe82cded258bfbbb44609146 0x1e273c211f1c04146 0x27921ac95f2ddcb471f1c04186 0x7124e1eb24a394cf1b6e4e07186 0x48088db23cc04146 0x2bb93ce3e5902e51b8fee78d8e56051c6 0x211a0948e375404146 0x3d247392e645993ae7ad76560b186 0x15092cf54fe181c03146 0x2a1259ea9248cadf181c03186 0x1940d046 0x20dc86b23bc140c6 0x2f9c86b2a7c130c6 0x2f9c7e321ac090c6 0x2f9c89321ac090c6) (_FW 112 0x261c91329bc130c6 0x261c7e32d8c080c6 0x261c8932d8c080c6 0x261c86b2efc130c6 0x261c7e321ac0b0c6 0x261c89321ac0b0c6 0x25fc8b321fced314bc1a146 0xc57346c09086 0xf80f046 0xf80e046 0x78244c0e086 0x221c9532e0c130c6 0x221c9531f5c0b0c6 0x78254c0c086 0x261c893256c0c0c6 0x22ac953303c140c6)))) (_FB 144 (_FW 128 0x22ac95323dc0e0c6 0x22ac95339ec140c6 0x221c95b303c130c6 0x221c95b1f3c0e0c6 0x221c95323bc120c6 0x20dc9e725dc110c6 0x8377440c086 0x22acdb32a7c120c6 0x22ac7f736cc090c6 0x78256c0a086 0xf809046 0x19409046 0x19408046 0x1940c046 0x98f2b4c06086 0x1940a046) (_FL 0xf80d046)))
private abbrev _fT := _FQP48_TEdgePart0x70.treeFalse _fgR _fgT 497 _fzL
private abbrev _f1 := _FQP48_TEdgePart0x70.leafFalse _fgR _fgT 497
private abbrev _ff0:=(_FR _rc)
private abbrev _ff1:=(_FR _ra)
private abbrev _ff2:=(_FR _re)
private abbrev _ff3:=(_FR _rd)
private abbrev _ff4:=(_FR _rb)
private abbrev _ff5:=(_FR _rf)
private abbrev _ff6:=(_FR _rj)
private abbrev _ff7:=(_FR _ri)
private abbrev _ff8:=(_FR _rl)
private abbrev _ff9:=(_FR _rU)
private abbrev _ff10:=(_FR _rg)
private abbrev _ff11:=(_FR _rC)
private abbrev _ff12:=(_FR _rm)
private abbrev _ff13:=(_FR _rA)
private abbrev _ff14:=(_FR _rq)
private abbrev _ff15:=(_FR _rn)
private abbrev _ff16:=(_FO (_FR _rB) (_FR _rK))
private abbrev _ff17:=(_FR _r1)
private abbrev _ff18:=(_FO (_FR _rk) (_FA (_FR _ru) (_FR _rD)))
private abbrev _ff19:=(_FO (_FR _rp) (_FO (_FR _rL) (_FO (_FR _rG) (_FR _rF))))
private abbrev _ff20:=(_FR _rh)
private abbrev _ff21:=(_FO (_FR _rp) (_FO (_FR _rL) (_FR _rz)))
private abbrev _ff22:=(_FR _rs)
private abbrev _ff23:=(_FO (_FR _rP) (_FR _rV))
private abbrev _ff24:=(_FR _rQ)
private abbrev _ff25:=(_FO (_FR _rJ) (_FO (_FR _rK) (_FR _rT)))
private abbrev _ff26:=(_FO (_FR _rk) (_FR _ru))
private abbrev _ff27:=(_FO (_FR _rB) (_FO (_FR _rW) (_FO (_FR _rbj) (_FR _rbd))))
private abbrev _ff28:=(_FR _rZ)
private abbrev _ff29:=(_FR _rx)
private abbrev _ff30:=(_FO (_FR _rB) (_FO (_FR _rp) (_FO (_FR _rE) (_FR _rbk))))
private abbrev _ff31:=(_FR _rr)
private abbrev _ff32:=(_FR _rM)
private abbrev _ff33:=(_FO (_FR _rL) (_FO (_FR _rz) (_FA (_FR _ro) (_FR _rZ))))
private abbrev _ff34:=(_FR _ro)
private abbrev _ff35:=(_FO (_FR _ru) (_FO (_FR _rX) (_FO (_FR _rY) (_FR _rD))))
private abbrev _ff36:=(_FR _rS)
private abbrev _ff37:=(_FR _rv)
private abbrev _ff38:=(_FR _rR)
private abbrev _ff39:=(_FO (_FR _r3) (_FR _rbl))
private abbrev _ff40:=(_FR _rt)
private abbrev _ff41:=(_FO (_FR _rB) (_FO (_FR _rp) (_FO (_FR _rba) (_FR _rbe))))
private abbrev _ff42:=(_FO (_FR _rk) (_FA (_FR _rbm) _FS))
private abbrev _ff43:=(_FR _rI)
private abbrev _ff44:=(_FR _rN)
private abbrev _ff48:=(_FO (_FR _rB) (_FO (_FR _rp) (_FO (_FR _rba) _FS)))
private abbrev _ff64:=(_FO (_FR _rk) (_FA (_FR _rbm) (_FR _rcl)))
private abbrev _ft0:=(_FP 0 _ff18 _ff35)
private abbrev _ft1:=(_FY 20 _ff3 _ff7 _ff24)
private abbrev _ft2:=(_FP 0 _ff25 _ff26)
private abbrev _ft3:=(_FB 2 _ft2 (_FY 2 _ff40 _ff27 _ff7))
private abbrev _ft4:=(_FY 5 _ff3 _ff1 _ff15)
private abbrev _ft5:=(_FB 17 (_FB 14 (_FY 11 _ff4 _ff29 _ff16) (_FY 14 _ff12 _ff11 _ff2)) (_FB 20 (_FY 17 _ff13 _ff6 _ff5) (_FY 20 _ff0 _ff38 _ff14)))
private abbrev _ft6:=(_FB 3 (_FY 0 _ff41 _ff40 _ff30) (_FY 3 _ff3 _ff1 _ff31))
private abbrev _ft7:=(_FB 19 (_FB 16 (_FY 13 _ff9 _ff38 _ff12) (_FY 16 _ff0 _ff13 _ff2)) (_FB 22 (_FY 19 _ff15 _ff42 _ff32) (_FQ 22 _ff17 _ff36 _ff6 _ff5)))
private abbrev _ft8:=(_FB 2 _ft0 (_FY 2 _ff20 _ff0 _ff21))
private abbrev _ft9:=(_FY 8 _ff40 _ff4 _ff1)
private abbrev _ft10:=(_FB 17 (_FB 14 (_FY 11 _ff6 _ff8 _ff9) (_FY 14 _ff10 _ff33 _ff2)) (_FB 20 (_FY 17 _ff22 _ff3 _ff7) (_FY 20 _ff11 _ff23 _ff24)))
private abbrev _ft11:=(_FY 2 _ff26 _ff3 _ff1)
private abbrev _ft12:=(_FY 5 _ff15 _ff16 _ff34)
private abbrev _ft13:=(_FP 0 _ff18 _ff20)
private abbrev _ft14:=(_FP 6 _ff5 _ff35)
private abbrev _ft15:=(_FY 8 _ff4 _ff19 _ff1)
private abbrev _ft16:=(_FB 8 (_FB 6 (_FL _ff37) _ft14) _ft15)
private abbrev _ft17:=(_FB 14 (_FY 11 _ff8 _ff9 _ff6) (_FY 14 _ff33 _ff2 _ff23))
private abbrev _ft18:=(_FB 17 _ft17 (_FB 20 (_FY 17 _ff10 _ff22 _ff3) (_FY 20 _ff7 _ff11 _ff24)))
private abbrev _ft19:=(_FY 5 _ff1 _ff15 _ff34)
private abbrev _ft20:=(_FB 16 (_FB 13 (_FP 11 _ff4 _ff29) (_FY 13 _ff7 _ff12 _ff6)) (_FB 19 (_FY 16 _ff2 _ff11 _ff13) (_FY 19 _ff5 _ff0 _ff14)))
private abbrev _ft21:=(_FB 9 (_FY 6 _ff3 _ff14 _ff31) (_FY 9 _ff10 _ff15 _ff0))
private abbrev _ft22:=(_FB 18 (_FB 15 (_FY 12 _ff16 _ff12 _ff6) (_FY 15 _ff4 _ff2 _ff38)) (_FB 21 (_FY 18 _ff13 _ff32 _ff8) (_FQ 21 _ff9 _ff36 _ff17 _ff5)))
private abbrev _ft23:=(_FB 17 (_FB 14 (_FY 11 _ff7 _ff29 _ff4) (_FY 14 _ff2 _ff12 _ff6)) (_FB 20 (_FY 17 _ff11 _ff39 _ff13) (_FY 20 _ff0 _ff5 _ff14)))
private abbrev _ft24:=(_FB 2 (_FP 0 _ff18 _ff21) (_FY 2 _ff5 _ff20 _ff0))
private abbrev _ft25:=(_FB 16 (_FB 13 (_FP 11 _ff8 _ff9) (_FY 13 _ff2 _ff19 _ff6)) (_FB 19 (_FY 16 _ff11 _ff3 _ff7) (_FY 19 _ff10 _ff22 _ff24)))
private abbrev _ft26:=(_FB 8 (_FB 6 (_FL _ff43) _ft14) _ft15)
private abbrev _ft27:=(_FB 17 (_FB 14 (_FY 11 _ff6 _ff8 _ff9) (_FY 14 _ff33 _ff2 _ff23)) (_FB 20 (_FY 17 _ff10 _ff22 _ff11) _ft1))
private abbrev _ft28:=(_FY 19 _ff11 _ff24 _ff17)
private abbrev _ft29:=(_FB 8 (_FY 5 _ff21 (_FR _ry) _ff5) (_FY 8 _ff4 _ff1 _ff8))
private abbrev _ft30:=(_FB 16 (_FB 13 (_FP 11 _ff9 _ff19) (_FY 13 _ff33 _ff2 _ff10)) (_FB 19 (_FY 16 _ff22 _ff3 _ff23) _ft28))
private abbrev _ft31:=(_FB 2 (_FP 0 _ff25 _ff37) _ft11)
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h fund:ℤ}
section
open ucl
section
def edgeRate78s1435 : EdgeRate70 :=⟨4,242,-235,-152,289,-300,102,279,76,20⟩
namespace _LTe
abbrev R:=Int×List (Nat×Int)
inductive F where | le (r:R) | and (a b:F) | or (a b:F)
abbrev L:=F.le
abbrev A:=F.and
abbrev O:=F.or
def eL (e:Nat→Int):List (Nat×Int)→Int | []=>0 | (v,c)::xs=>c*e v+eL e xs
def eR (e:Nat→Int) (r:R):Prop:=r.1+eL e r.2≤0
def eF (e:Nat→Int):F→Prop | .le r=>eR e r | .and a b=>eF e a∧eF e b | .or a b=>eF e a∨eF e b
def B40:Nat:=1099511627776
def H40:Nat:=549755813888
def M40:Nat:=1099511627775
structure N3 where
 p:Nat
 n:Nat
 r:Nat
structure NC where
 neg:Bool
 mag:Nat
 rad:Nat
inductive EF where | le (v:NC) | an (a b:EF) | or (a b:EF)
def eTm (c:Int) (v:Nat):N3:=match c with
 | .ofNat m=>⟨Nat.mul m (Nat.shiftLeft 1 (Nat.mul 40 (Nat.add v 1))),0,m⟩
 | .negSucc m=>let m':=Nat.succ m;⟨0,Nat.mul m' (Nat.shiftLeft 1 (Nat.mul 40 (Nat.add v 1))),m'⟩
def eTs:List (Nat×Int)→N3
 | []=>⟨0,0,0⟩
 | (v,c)::xs=>let a:=eTm c v;let b:=eTs xs;⟨Nat.add a.p b.p,Nat.add a.n b.n,Nat.add a.r b.r⟩
def nN3 (p n r:Nat):NC:=@Bool.casesOn (fun _=>NC) (Nat.ble n p) ⟨true,Nat.sub n p,r⟩ ⟨false,Nat.sub p n,r⟩
def eRn (r:R):NC:=let b:=eTs r.2;match r.1 with
 | .ofNat m=>nN3 (Nat.add m b.p) b.n (Nat.add m b.r)
 | .negSucc m=>let m':=Nat.succ m;nN3 b.p (Nat.add m' b.n) (Nat.add m' b.r)
def eFn:F→EF | .le r=>.le (eRn r) | .and a b=>.an (eFn a) (eFn b) | .or a b=>.or (eFn a) (eFn b)
def ov40 (p n r:Nat):Bool:=Nat.ble (Nat.add n 1) p&&Nat.ble (Nat.add r p) (Nat.add n M40)
def ex40 (neg:Bool) (u v:Nat):Nat:=
 let sh:=Nat.mul 40 (Nat.add v 1)
 let br:=Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1
 let d:=Nat.add (Nat.land (Nat.shiftRight u sh) M40) br
 @Bool.casesOn (fun _=>Nat) (Nat.beq d B40)
  (@Bool.casesOn (fun _=>Nat) (Nat.blt d H40)
   (Nat.add (Nat.shiftLeft (Nat.sub B40 d) 1) (@Bool.casesOn (fun _=>Nat) neg 1 0))
   (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _=>Nat) neg 0 1))) 0
def pl40 (p neg v:Nat) (rn:Bool) (rm:Nat):Nat:=
 let an:=Nat.blt p neg
 let au:=@Bool.casesOn (fun _=>Nat) an (Nat.sub p neg) (Nat.sub neg p)
 let ta:=ex40 an au v
 let tr:=ex40 rn rm v
 let rm2:=Nat.shiftRight tr 1
 @Bool.casesOn (fun _=>Nat) (Nat.beq rm2 0)
  (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ta 1) (Nat.land tr 1))
   (Nat.div (Nat.shiftRight ta 1) rm2) 0) 0
def gAt {α:Type}:List α→Nat→Option α | [],_=>none | x::_,0=>some x | _::xs,n+1=>gAt xs n
def tAt {α:Type}:List α→Nat→Option (α×List α)
 | [],_=>none | x::xs,0=>some (x,xs)
 | x::xs,n+1=>match tAt xs n with | some (y,ys)=>some (y,x::ys) | none=>none
def adE:EF→List NC→List EF→List NC×List EF
 | .le c,rs,fs=>(c::rs,fs) | .an a b,rs,fs=>let p:=adE a rs fs;adE b p.1 p.2 | f@(.or _ _),rs,fs=>(rs,f::fs)
def adEL:List F→List NC→List EF→List NC×List EF | [],rs,fs=>(rs,fs) | f::xs,rs,fs=>let p:=adE (eFn f) rs fs;adEL xs p.1 p.2
def rV:Nat→Nat→Nat×Nat | 0,b=>(0,b) | k+1,b=>let d:=Nat.land b 31;let b':=Nat.shiftRight b 5;if d<16 then (d,b') else let p:=rV k b';((d-16)+16*p.1,p.2)
def rW (b:Nat):Nat×Nat:=if Nat.beq (Nat.land b 1) 0 then (1,Nat.shiftRight b 1) else let p:=rV 8 (Nat.shiftRight b 1);(Nat.add p.1 2,p.2)
def rZ (b:Nat):Int×Nat:=let p:=rV 8 b;(if Nat.beq (Nat.land p.1 1) 0 then Int.ofNat (Nat.shiftRight p.1 1) else Int.negSucc (Nat.shiftRight p.1 1),p.2)
def rS (rs:List NC):Nat→Nat→Nat→Nat→Nat→Option (Nat×Nat×Nat×Nat)
 | 0,p,n,r,b=>some (p,n,r,b)
 | k+1,p,n,r,b=>match gAt rs (Nat.land b 127) with
  | none=>none
  | some c=>let pw:=rW (Nat.shiftRight b 7);let w:=pw.1
   @Bool.casesOn (fun _=>Option (Nat×Nat×Nat×Nat)) c.neg
    (rS rs k (Nat.add p (Nat.mul w c.mag)) n (Nat.add r (Nat.mul w c.rad)) pw.2)
    (rS rs k p (Nat.add n (Nat.mul w c.mag)) (Nat.add r (Nat.mul w c.rad)) pw.2)
def rP (rs:List NC):Nat→Nat→Nat→Nat→Nat→Option (Nat×Nat×Nat×Nat)
 | 0,p,n,r,b=>some (p,n,r,b)
 | k+1,p,n,r,b=>match gAt rs (Nat.land b 127) with
  | none=>none
  | some c=>let v:=Nat.land (Nat.shiftRight b 7) 31;let q:=pl40 p n v c.neg c.mag;let b':=Nat.shiftRight b 12
   @Bool.casesOn (fun _=>Option (Nat×Nat×Nat×Nat)) c.neg
    (rP rs k (Nat.add p (Nat.mul q c.mag)) n (Nat.add r (Nat.mul q c.rad)) b')
    (rP rs k p (Nat.add n (Nat.mul q c.mag)) (Nat.add r (Nat.mul q c.rad)) b')
def cL (rs:List NC) (b:Nat):Option Nat:=
 let nS:=Nat.add (Nat.land b 15) 1;let nP:=Nat.land (Nat.shiftRight b 4) 31
 match rS rs nS 0 0 0 (Nat.shiftRight b 9) with
 | none=>none
 | some (p1,n1,r1,b1)=>match rP rs nP p1 n1 r1 b1 with
  | none=>none | some (p2,n2,r2,b2)=>if ov40 p2 n2 r2 then some b2 else none
def rT (rs:List NC) (fs:List EF):Nat→Nat→Option Nat
 | 0,_=>none
 | f+1,b=>let b1:=Nat.shiftRight b 2;match Nat.land b 3 with
  | 0=>cL rs b1
  | 1=>match tAt fs (Nat.land b1 63) with
   | some (.or x y,fs')=>let pA:=adE x rs fs';match rT pA.1 pA.2 f (Nat.shiftRight b1 6) with | some b3=>let pB:=adE y rs fs';rT pB.1 pB.2 f b3 | none=>none
   | _=>none
  | 2=>let v:=Nat.land b1 31;let pK:=rZ (Nat.shiftRight b1 5);let k:=pK.1
   match rT (eRn (1-k,[(v,1)])::rs) fs f pK.2 with | some b4=>rT (eRn (k,[(v,-1)])::rs) fs f b4 | none=>none
  | _=>none
inductive CT where | o (i:Nat) (l r:CT) | k (v:Nat) (z:Int) (l r:CT) | s (b:Nat)
def rC:CT→List NC→List EF→Bool
 | .s b,rs,fs=>(rT rs fs 48 b).isSome
 | .o i l r,rs,fs=>match tAt fs i with
  | some (.or x y,fs')=>let pA:=adE x rs fs';let pB:=adE y rs fs';rC l pA.1 pA.2&&rC r pB.1 pB.2
  | _=>false
 | .k v z l r,rs,fs=>rC l (eRn (1-z,[(v,1)])::rs) fs&&rC r (eRn (z,[(v,-1)])::rs) fs
def AllF (e:Nat→Int):List F→Prop | []=>True | f::xs=>eF e f∧AllF e xs
theorem cF1 {e:Nat→Int} {f:F} {xs:List F} (h1:eF e f) (h2:AllF e xs):AllF e (f::xs):=⟨h1,h2⟩
theorem cF0 {e:Nat→Int}:AllF e []:=trivial
theorem AllF_app {e:Nat→Int} {a b:List F} (ha:AllF e a) (hb:AllF e b):AllF e (a++b):=by
 induction a with | nil=>exact hb | cons _ _ ih=>exact ⟨ha.1,ih ha.2⟩
def okC (xs:List F) (t:CT):Bool:=let p:=adEL xs [] [];rC t p.1 p.2
section S
private theorem nae (a b:Nat):Nat.add a b=a+b:=rfl
private theorem nme (a b:Nat):Nat.mul a b=a*b:=rfl
private def addL:List Int→List Int→List Int | [],ys=>ys | x::xs,[]=>x::xs | x::xs,y::ys=>(x+y)::addL xs ys
private def scL (c:Int):List Int→List Int | []=>[] | x::xs=>c*x::scL c xs
private def uL:Nat→List Int | 0=>[1] | n+1=>0::uL n
private def dV (e:Nat→Int) (i:Nat):List Int→Int | []=>0 | c::cs=>c*e i+dV e (i+1) cs
private def dI (e:Nat→Int):List Int→Int | []=>0 | c::cs=>c+dV e 0 cs
private def evB (B:Int):List Int→Int | []=>0 | c::cs=>c+B*evB B cs
private def sA:List Int→Nat | []=>0 | c::cs=>c.natAbs+sA cs
private theorem dV_add (e:Nat→Int):∀ i f g,dV e i (addL f g)=dV e i f+dV e i g
 | _,[],_=>by simp[addL,dV] | _,_::_,[]=>by simp[addL,dV] | i,x::f,y::g=>by simp only[addL,dV,dV_add e (i+1) f g];ring
private theorem dI_add (e:Nat→Int):∀ f g,dI e (addL f g)=dI e f+dI e g
 | [],_=>by simp[addL,dI] | _::_,[]=>by simp[addL,dI] | x::f,y::g=>by simp only[addL,dI,dV_add];ring
private theorem dV_sc (e:Nat→Int) (c:Int):∀ i f,dV e i (scL c f)=c*dV e i f
 | _,[]=>by simp[scL,dV] | i,x::f=>by simp only[scL,dV,dV_sc e c (i+1) f];ring
private theorem dI_sc (e:Nat→Int) (c:Int):∀ f,dI e (scL c f)=c*dI e f
 | []=>by simp[scL,dI] | x::f=>by simp only[scL,dI,dV_sc];ring
private theorem evB_add (B:Int):∀ f g,evB B (addL f g)=evB B f+evB B g
 | [],_=>by simp[addL,evB] | _::_,[]=>by simp[addL,evB] | x::f,y::g=>by simp only[evB,addL,evB_add B f g];ring
private theorem evB_sc (B c:Int):∀ f,evB B (scL c f)=c*evB B f
 | []=>by simp[scL,evB] | x::f=>by simp only[scL,evB,evB_sc B c f];ring
private theorem sA_add:∀ f g,sA (addL f g)≤sA f+sA g
 | [],_=>by simp[addL,sA] | _::_,[]=>by simp[addL,sA] | x::f,y::g=>by have:=sA_add f g;have:=Int.natAbs_add_le x y;simp only[addL,sA];omega
private theorem sA_sc (c:Int):∀ f,sA (scL c f)≤c.natAbs*sA f
 | []=>by simp[scL,sA] | x::f=>by have:=sA_sc c f;simp only[scL,sA,Int.natAbs_mul,Nat.mul_add];omega
private theorem dV_u (e:Nat→Int):∀ i j,dV e i (uL j)=e (i+j)
 | i,0=>by simp[uL,dV] | i,j+1=>by simp only[uL,dV,zero_mul,zero_add,dV_u e (i+1) j];congr 1;omega
private theorem evB_u (B:Int):∀ j,evB B (uL j)=B^j
 | 0=>by simp[uL,evB] | j+1=>by simp only[uL,evB,zero_add,evB_u B j,pow_succ']
private theorem sA_u:∀ j,sA (uL j)=1 | 0=>by decide | j+1=>by simp[uL,sA,sA_u j]
private theorem evB0 (B:Int) (hB:0<B):∀ cs:List Int,(sA cs:Int)<B→evB B cs=0→∀ e i,dV e i cs=0
 | [],_,_,_,_=>rfl
 | c::cs,hr,he,e,i=>by
  simp only[sA,Nat.cast_add] at hr;simp only[evB] at he
  have ht:evB B cs=0:=by
   by_contra hn;have h1:1≤|evB B cs|:=Int.one_le_abs hn;have hc:|c|=(c.natAbs:Int):=Int.abs_eq_natAbs c
   have hm:B≤|B*evB B cs|:=by rw[abs_mul,abs_of_pos hB];exact le_mul_of_one_le_right (le_of_lt hB) h1
   have hb:B*evB B cs=-c:=by omega
   rw[hb,abs_neg,hc] at hm;omega
  have hc0:c=0:=by rw[ht,mul_zero,add_zero] at he;exact he
  simp only[dV,hc0,zero_mul,zero_add,evB0 B hB cs (by omega) ht e (i+1)]
private def lL:List (Nat×Int)→List Int | []=>[] | (v,c)::xs=>addL (0::scL c (uL v)) (lL xs)
private theorem dI_lL (e:Nat→Int):∀ xs,dI e (lL xs)=eL e xs
 | []=>rfl | (v,c)::xs=>by simp only[lL,dI_add,dI_lL e xs,eL];simp only[dI,dV_sc,dV_u,zero_add]
private theorem eTs_ok:∀ xs,evB (B40:Int) (lL xs)=((eTs xs).p:Int)-(eTs xs).n∧sA (lL xs)≤(eTs xs).r
 | []=>⟨by simp[lL,evB,eTs],by simp[lL,sA,eTs]⟩
 | (v,c)::xs=>by
  obtain ⟨h1,h2⟩:=eTs_ok xs
  have hsh:(Nat.shiftLeft 1 (40*Nat.add v 1):Int)=(B40:Int)^(v+1):=by
   change ((1<<<(40*(v+1)):Nat):Int)=((1099511627776:Nat):Int)^(v+1)
   rw[Nat.shiftLeft_eq,one_mul];push_cast;have:((1099511627776:Int))=2^40:=by norm_num
   rw[this,←pow_mul]
  have htm:evB (B40:Int) (0::scL c (uL v))=((eTm c v).p:Int)-(eTm c v).n∧sA (0::scL c (uL v))≤(eTm c v).r:=by
   simp only[evB,zero_add,evB_sc,evB_u,sA,Int.natAbs_zero,zero_add]
   cases c with
   | ofNat m=>
    refine ⟨?_,?_⟩
    ·simp only[eTm,Int.ofNat_eq_natCast,Nat.cast_zero,sub_zero,nme,Nat.cast_mul];rw[hsh,pow_succ'];ring
    ·have:=sA_sc (Int.ofNat m) (uL v);rw[sA_u] at this;simp only[eTm,Int.ofNat_eq_natCast,Int.natAbs_natCast,mul_one] at this ⊢;exact this
   | negSucc m=>
    refine ⟨?_,?_⟩
    ·simp only[eTm,Int.negSucc_eq,Nat.succ_eq_add_one,Nat.cast_zero,zero_sub,nme,Nat.cast_mul];rw[hsh,pow_succ'];push_cast;ring
    ·have:=sA_sc (Int.negSucc m) (uL v);rw[sA_u] at this;simp only[eTm,Nat.succ_eq_add_one,mul_one] at this ⊢;exact this
  refine ⟨?_,?_⟩
  ·simp only[lL,evB_add,eTs,nae,Nat.cast_add,htm.1,h1];ring
  ·have:=sA_add (0::scL c (uL v)) (lL xs);simp only[lL,eTs,nae];omega
private def Gd (e:Nat→Int) (p n r:Nat):Prop:=∃ cs:List Int,dI e cs≤0∧evB (B40:Int) cs=(p:Int)-n∧sA cs≤r
private def GdC (e:Nat→Int) (c:NC):Prop:=if c.neg then Gd e 0 c.mag c.rad else Gd e c.mag 0 c.rad
private def eEF (e:Nat→Int):EF→Prop | .le c=>GdC e c | .an a b=>eEF e a∧eEF e b | .or a b=>eEF e a∨eEF e b
private theorem gd0 (e:Nat→Int):Gd e 0 0 0:=⟨[],by simp[dI,dV],by simp[evB],by simp[sA]⟩
private theorem gdN3 {e:Nat→Int} {p n r:Nat} (h:Gd e p n r):GdC e (nN3 p n r):=by
 obtain ⟨cs,hd,he,hr⟩:=h;unfold nN3 GdC;cases hb:Nat.ble n p with
 | false=>
  dsimp only;rw[if_pos rfl]
  have:¬(n≤p):=fun hle=>by rw[Nat.ble_eq.mpr hle] at hb;cases hb
  exact ⟨cs,hd,by rw[he];change _=0-((n-p:Nat):Int);omega,hr⟩
 | true=>
  dsimp only;rw[if_neg Bool.false_ne_true]
  have:=Nat.ble_eq.mp hb
  exact ⟨cs,hd,by rw[he];change _=((p-n:Nat):Int)-0;omega,hr⟩
private theorem gdAdd {e:Nat→Int} {p n r:Nat} {c:NC} (w:Nat) (h1:Gd e p n r) (h2:GdC e c):
  (c.neg=false→Gd e (Nat.add p (Nat.mul w c.mag)) n (Nat.add r (Nat.mul w c.rad)))∧
  (c.neg=true→Gd e p (Nat.add n (Nat.mul w c.mag)) (Nat.add r (Nat.mul w c.rad))):=by
 obtain ⟨c1,hd1,he1,hr1⟩:=h1
 have st:∀ {p2 n2 r2:Nat},Gd e p2 n2 r2→Gd e (Nat.add p (Nat.mul w p2)) (Nat.add n (Nat.mul w n2)) (Nat.add r (Nat.mul w r2)):=by
  rintro p2 n2 r2 ⟨c2,hd2,he2,hr2⟩;refine ⟨addL c1 (scL w c2),?_,?_,?_⟩
  ·rw[dI_add,dI_sc];have hw:(0:Int)≤w:=Int.natCast_nonneg w;nlinarith
  ·simp only[nae,nme];rw[evB_add,evB_sc,he1,he2];push_cast;ring
  ·have:=sA_add c1 (scL w c2);have hs:=sA_sc (w:Int) c2;simp only[Int.natAbs_natCast] at hs
   have:=Nat.mul_le_mul_left w hr2;simp only[nae,nme];omega
 constructor
 ·intro hf;unfold GdC at h2;rw[hf,if_neg Bool.false_ne_true] at h2;simpa[nae,nme] using st h2
 ·intro ht;unfold GdC at h2;rw[ht,if_pos rfl] at h2;simpa[nae,nme] using st h2
private theorem eRn_ok {e:Nat→Int} {r:R} (hr:eR e r):GdC e (eRn r):=by
 rcases r with ⟨c,xs⟩;obtain ⟨h1,h2⟩:=eTs_ok xs;unfold eRn;dsimp only
 cases c with
 | ofNat m=>
  apply gdN3;refine ⟨addL [Int.ofNat m] (lL xs),?_,?_,?_⟩
  ·rw[dI_add,dI_lL];simpa[dI,dV,eR] using hr
  ·rw[evB_add,h1];simp only[evB,mul_zero,add_zero,nae,Int.ofNat_eq_natCast];push_cast;ring
  ·have:=sA_add [Int.ofNat m] (lL xs);simp only[sA,Int.ofNat_eq_natCast,Int.natAbs_natCast,add_zero,nae] at this ⊢;omega
 | negSucc m=>
  apply gdN3;refine ⟨addL [Int.negSucc m] (lL xs),?_,?_,?_⟩
  ·rw[dI_add,dI_lL];simpa[dI,dV,eR] using hr
  ·rw[evB_add,h1];simp only[evB,mul_zero,add_zero,nae,Nat.succ_eq_add_one,Int.negSucc_eq];push_cast;ring
  ·have:=sA_add [Int.negSucc m] (lL xs);simp only[sA,add_zero,nae,Nat.succ_eq_add_one] at this ⊢
   have hna:(Int.negSucc m).natAbs=m+1:=rfl;rw[hna] at this;omega
private theorem eFn_ok {e:Nat→Int}:∀ {f:F},eF e f→eEF e (eFn f)
 | .le _,h=>eRn_ok h | .and _ _,h=>⟨eFn_ok h.1,eFn_ok h.2⟩ | .or _ _,h=>h.imp eFn_ok eFn_ok
private theorem ov40_f {e:Nat→Int} {p n r:Nat} (hg:Gd e p n r) (ho:ov40 p n r=true):False:=by
 obtain ⟨cs,hd,hev,hr⟩:=hg;simp only[ov40,Bool.and_eq_true,Nat.ble_eq,nae,M40] at ho
 cases cs with
 | nil=>simp only[evB] at hev;omega
 | cons c0 tl=>
  simp only[dI] at hd;simp only[evB] at hev;simp only[sA] at hr
  have hBp:(0:Int)<(B40:Int):=by decide
  have ht:evB (B40:Int) tl=0:=by
   by_contra hn;have h1:1≤|evB (B40:Int) tl|:=Int.one_le_abs hn
   have hm:(B40:Int)≤|(B40:Int)*evB (B40:Int) tl|:=by rw[abs_mul,abs_of_pos hBp];exact le_mul_of_one_le_right (le_of_lt hBp) h1
   have hc0:|c0|=(c0.natAbs:Int):=Int.abs_eq_natAbs c0
   have hd2:(B40:Int)*evB (B40:Int) tl=(p:Int)-n-c0:=by omega
   rw[hd2] at hm;have htr:|(p:Int)-n-c0|≤|(p:Int)-n|+|c0|:=abs_sub _ _
   have hpn:|(p:Int)-n|=(p:Int)-n:=abs_of_nonneg (by omega)
   rw[hpn,hc0] at htr;have hB:(B40:Int)=1099511627776:=rfl;omega
  have hd0:=evB0 (B40:Int) hBp tl (by have hB:(B40:Int)=1099511627776:=rfl;omega) ht e 0
  rw[ht,mul_zero,add_zero] at hev;rw[hd0,add_zero] at hd;omega
private theorem gAtm {α:Type} {xs:List α} {n:Nat} {x:α} (h:gAt xs n=some x):x∈xs:=by
 induction xs generalizing n with
 | nil=>simp[gAt] at h
 | cons y ys ih=>cases n with | zero=>simp[gAt] at h;subst h;exact List.mem_cons_self | succ k=>exact List.mem_cons_of_mem _ (ih h)
private theorem tAtm {α:Type} {xs:List α} {n:Nat} {y:α} {ys:List α} (h:tAt xs n=some (y,ys)):y∈xs∧∀ z∈ys,z∈xs:=by
 induction xs generalizing n ys with
 | nil=>simp[tAt] at h
 | cons x xs ih=>
  cases n with
  | zero=>simp[tAt] at h;rcases h with ⟨rfl,rfl⟩;exact ⟨List.mem_cons_self,fun _ hz=>List.mem_cons_of_mem _ hz⟩
  | succ k=>
   simp only[tAt] at h;cases ht:tAt xs k with
   | none=>rw[ht] at h;cases h
   | some p=>
    rw[ht] at h;rcases p with ⟨y',ys'⟩;simp only[Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩
    obtain ⟨hy,hys⟩:=ih ht
    exact ⟨List.mem_cons_of_mem _ hy,fun z hz=>by rcases List.mem_cons.mp hz with rfl|hz';exact List.mem_cons_self;exact List.mem_cons_of_mem _ (hys z hz')⟩
private theorem adEs {e:Nat→Int} {f:EF} {rs:List NC} {fs:List EF}
  (hf:eEF e f) (hR:∀ c∈rs,GdC e c) (hF:∀ g∈fs,eEF e g):
  (∀ c∈(adE f rs fs).1,GdC e c)∧(∀ g∈(adE f rs fs).2,eEF e g):=by
 induction f generalizing rs fs with
 | le c=>exact ⟨fun _ hx=>by rcases List.mem_cons.mp hx with rfl|hx';exact hf;exact hR _ hx',hF⟩
 | an a b iha ihb=>obtain ⟨hR1,hF1⟩:=iha hf.1 hR hF;exact ihb hf.2 hR1 hF1
 | or a b _ _=>exact ⟨hR,fun _ hg=>by rcases List.mem_cons.mp hg with rfl|hg';exact hf;exact hF _ hg'⟩
private theorem adELs {e:Nat→Int} {xs:List F} {rs:List NC} {fs:List EF}
  (hX:AllF e xs) (hR:∀ c∈rs,GdC e c) (hF:∀ g∈fs,eEF e g):
  (∀ c∈(adEL xs rs fs).1,GdC e c)∧(∀ g∈(adEL xs rs fs).2,eEF e g):=by
 induction xs generalizing rs fs with
 | nil=>exact ⟨hR,hF⟩
 | cons f xs ih=>obtain ⟨hR1,hF1⟩:=adEs (eFn_ok hX.1) hR hF;exact ih hX.2 hR1 hF1
private theorem rSs {e:Nat→Int} {rs:List NC} {k p n r b p' n' r' b':Nat}
  (hR:∀ c∈rs,GdC e c) (hg:Gd e p n r) (h:rS rs k p n r b=some (p',n',r',b')):Gd e p' n' r':=by
 induction k generalizing p n r b with
 | zero=>simp[rS] at h;rcases h with ⟨rfl,rfl,rfl,_⟩;exact hg
 | succ k ih=>
  simp only[rS] at h;cases hm:gAt rs (Nat.land b 127) with
  | none=>rw[hm] at h;cases h
  | some c=>
   rw[hm] at h;dsimp only at h;have hc:=gdAdd (rW (Nat.shiftRight b 7)).1 hg (hR c (gAtm hm))
   cases hn:c.neg <;> rw[hn] at h <;> dsimp only at h
   ·exact ih (hc.1 hn) h
   ·exact ih (hc.2 hn) h
private theorem rPs {e:Nat→Int} {rs:List NC} {k p n r b p' n' r' b':Nat}
  (hR:∀ c∈rs,GdC e c) (hg:Gd e p n r) (h:rP rs k p n r b=some (p',n',r',b')):Gd e p' n' r':=by
 induction k generalizing p n r b with
 | zero=>simp[rP] at h;rcases h with ⟨rfl,rfl,rfl,_⟩;exact hg
 | succ k ih=>
  simp only[rP] at h;cases hm:gAt rs (Nat.land b 127) with
  | none=>rw[hm] at h;cases h
  | some c=>
   rw[hm] at h;dsimp only at h;have hc:=gdAdd (pl40 p n (Nat.land (Nat.shiftRight b 7) 31) c.neg c.mag) hg (hR c (gAtm hm))
   cases hn:c.neg <;> rw[hn] at h <;> dsimp only at h
   ·have hc':=hc.1 hn;rw[hn] at hc';exact ih hc' h
   ·have hc':=hc.2 hn;rw[hn] at hc';exact ih hc' h
private theorem cLs {e:Nat→Int} {rs:List NC} {b b':Nat} (hR:∀ c∈rs,GdC e c) (h:cL rs b=some b'):False:=by
 dsimp only[cL] at h
 cases h1:rS rs (Nat.add (Nat.land b 15) 1) 0 0 0 (Nat.shiftRight b 9) with
 | none=>rw[h1] at h;cases h
 | some p1=>
  rw[h1] at h;rcases p1 with ⟨p1,n1,r1,b1⟩;dsimp only at h
  have hg1:=rSs hR (gd0 e) h1
  cases h2:rP rs (Nat.land (Nat.shiftRight b 4) 31) p1 n1 r1 b1 with
  | none=>rw[h2] at h;cases h
  | some p2=>
   rw[h2] at h;rcases p2 with ⟨p2,n2,r2,b2⟩;dsimp only at h
   have hg2:=rPs hR hg1 h2
   split at h
   ·rename_i ho;exact ov40_f hg2 ho
   ·cases h
private theorem rTs {e:Nat→Int} {f b b':Nat} {rs:List NC} {fs:List EF}
  (hR:∀ c∈rs,GdC e c) (hF:∀ g∈fs,eEF e g) (h:rT rs fs f b=some b'):False:=by
 induction f generalizing rs fs b b' with
 | zero=>simp[rT] at h
 | succ f ih=>
  simp only[rT] at h;split at h
  ·exact cLs hR h
  ·cases ht:tAt fs (Nat.land (Nat.shiftRight b 2) 63) with
   | none=>rw[ht] at h;cases h
   | some pf=>
    rw[ht] at h;rcases pf with ⟨g,fs'⟩;obtain ⟨hm,hsm⟩:=tAtm ht
    have hfs':∀ z∈fs',eEF e z:=fun z hz=>hF z (hsm z hz)
    cases g with
    | le _=>cases h | an _ _=>cases h
    | or x y=>
     dsimp only at h
     cases hA:rT (adE x rs fs').1 (adE x rs fs').2 f (Nat.shiftRight (Nat.shiftRight b 2) 6) with
     | none=>rw[hA] at h;cases h
     | some b3=>
      rw[hA] at h;rcases hF (.or x y) hm with hx|hy
      ·obtain ⟨rA,fA⟩:=adEs hx hR hfs';exact ih rA fA hA
      ·obtain ⟨rB,fB⟩:=adEs hy hR hfs';exact ih rB fB h
  ·cases hA:rT (eRn (1-(rZ (Nat.shiftRight (Nat.shiftRight b 2) 5)).1,[(Nat.land (Nat.shiftRight b 2) 31,1)])::rs) fs f (rZ (Nat.shiftRight (Nat.shiftRight b 2) 5)).2 with
   | none=>rw[hA] at h;cases h
   | some b4=>
    rw[hA] at h;set v:=Nat.land (Nat.shiftRight b 2) 31;set k:=(rZ (Nat.shiftRight (Nat.shiftRight b 2) 5)).1
    rcases lt_or_ge (e v) k with hlt|hge
    ·have hr:GdC e (eRn (1-k,[(v,1)])):=eRn_ok (by simp[eR,eL];omega)
     exact ih (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF hA
    ·have hr:GdC e (eRn (k,[(v,-1)])):=eRn_ok (by simp[eR,eL];omega)
     exact ih (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF h
  ·cases h
private theorem rCs {e:Nat→Int} {t:CT} {rs:List NC} {fs:List EF}
  (hR:∀ c∈rs,GdC e c) (hF:∀ g∈fs,eEF e g) (h:rC t rs fs=true):False:=by
 induction t generalizing rs fs with
 | s b=>
  dsimp only[rC] at h;cases hr:rT rs fs 48 b with
  | none=>rw[hr] at h;cases h
  | some _=>exact rTs hR hF hr
 | o i l r ihl ihr=>
  dsimp only[rC] at h;cases ht:tAt fs i with
  | none=>rw[ht] at h;cases h
  | some pf=>
   rw[ht] at h;rcases pf with ⟨g,fs'⟩;obtain ⟨hm,hsm⟩:=tAtm ht
   have hfs':∀ z∈fs',eEF e z:=fun z hz=>hF z (hsm z hz)
   cases g with
   | le _=>cases h | an _ _=>cases h
   | or x y=>
    simp only[Bool.and_eq_true] at h
    rcases hF (.or x y) hm with hx|hy
    ·obtain ⟨rA,fA⟩:=adEs hx hR hfs';exact ihl rA fA h.1
    ·obtain ⟨rB,fB⟩:=adEs hy hR hfs';exact ihr rB fB h.2
 | k v z l r ihl ihr=>
  simp only[rC,Bool.and_eq_true] at h
  rcases lt_or_ge (e v) z with hlt|hge
  ·have hr:GdC e (eRn (1-z,[(v,1)])):=eRn_ok (by simp[eR,eL];omega)
   exact ihl (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF h.1
  ·have hr:GdC e (eRn (z,[(v,-1)])):=eRn_ok (by simp[eR,eL];omega)
   exact ihr (fun _ h'=>by rcases List.mem_cons.mp h' with rfl|h';exact hr;exact hR _ h') hF h.2
end S
theorem goC {e:Nat→Int} {xs:List F} {t:CT} (hX:AllF e xs) (h:okC xs t=true:=by decide +kernel):False:=by
 dsimp only[okC] at h
 obtain ⟨hR,hF⟩:=adELs hX (fun _ hx=>False.elim (List.not_mem_nil hx)) (fun _ hx=>False.elim (List.not_mem_nil hx))
 exact rCs hR hF h
end _LTe
namespace _LTe
open ProximityPrize.SubmissionBinaryLower.T60
def E (i v k r e w g a c x D h f δ:Int):Nat→Int|0=>i|1=>v|2=>k|3=>r|4=>e|5=>w|6=>g|7=>a|8=>c|9=>x|10=>D|11=>h|12=>f|13=>(r-e)/2|_=>δ
def cF:List F:=[L (0,[(0,-1)]),L (0,[(1,-1)]),L (-1,[(0,1),(1,1)]),L (0,[(4,-1)]),L (-1,[(4,1)]),L (0,[(3,-1)]),L (0,[(0,-1),(2,-1)]),L (0,[(0,-3),(1,4),(2,-2),(5,1)]),L (0,[(7,-1)]),L (0,[(8,-1)]),L (0,[(9,-1)]),L (0,[(10,-1),(11,-1)]),A (L (0,[(3,-1),(4,1),(13,2)])) (L (0,[(3,1),(4,-1),(13,-2)]))]
def f0:List F:=[A (L (0,[(6,-1)])) (L (0,[(6,1)])),L (0,[(0,-1),(3,-1),(5,1)]),O (L (0,[(5,-1)])) (L (0,[(2,-1),(5,-1)])),O (L (0,[(1,1)])) (A (L (2,[(3,-1)])) (L (0,[(5,1)]))),O (L (0,[(1,1)])) (O (L (0,[(5,-1)])) (L (1,[(2,-1),(5,-1)]))),O (L (-1,[(0,1),(1,1)])) (L (0,[(4,1)])),O (L (2,[(3,-1)])) (O (L (0,[(3,1)])) (O (L (2,[(5,-1)])) (L (0,[(5,1)])))),O (L (0,[(10,-1)])) (O (L (0,[(2,1),(3,-1),(5,1),(11,1)])) (O (L (0,[(2,-1),(3,1),(5,-1),(11,3)])) (L (0,[(9,-1),(11,4)])))),O (L (0,[(2,1),(3,-1),(5,1),(11,1)])) (O (L (0,[(2,-1),(3,1),(5,-1),(11,1)])) (A (L (0,[(2,-1),(3,1),(5,-1)])) (L (0,[(2,1),(3,-1),(5,1)])))),O (L (0,[(10,-1)])) (O (L (0,[(2,1),(3,-1),(5,1),(11,1)])) (L (0,[(2,-1),(3,1),(5,-1),(11,1)])))]
def fP:List F:=[L (0,[(6,-1),(11,4)]),L (0,[(1,1),(4,-1)]),O (L (0,[(6,-1),(11,8)])) (L (0,[(6,1),(11,-4)])),L (0,[(6,1),(8,-1),(11,-4)]),O (L (0,[(6,-1),(11,12)])) (O (L (0,[(6,1),(11,-4)])) (L (0,[(6,1),(8,-1)]))),O (L (0,[(6,-1),(11,8)])) (O (L (0,[(10,-1)])) (O (L (0,[(2,1),(3,-1),(5,1),(11,-5)])) (L (0,[(2,-1),(3,1),(5,-1),(11,9)])))),O (L (0,[(2,-1),(3,1),(5,-1),(11,1)])) (O (L (0,[(2,1),(3,-1),(5,1),(11,1)])) (A (L (0,[(2,-1),(3,1),(5,-1)])) (L (0,[(2,1),(3,-1),(5,1)])))),O (L (0,[(10,-1)])) (O (L (0,[(2,-1),(3,1),(5,-1),(11,1)])) (L (0,[(2,1),(3,-1),(5,1),(11,1)]))),O (L (0,[(10,-1)])) (O (L (0,[(2,-1),(3,1),(5,-1),(11,3)])) (O (L (0,[(2,1),(3,-1),(5,1),(11,3)])) (O (A (L (0,[(2,-1),(3,1),(5,-1),(11,1)])) (L (0,[(2,1),(3,-1),(5,1),(11,-1)]))) (A (L (0,[(2,1),(3,-1),(5,1),(11,1)])) (L (0,[(2,-1),(3,1),(5,-1),(11,-1)])))))),O (L (0,[(6,-1),(11,8)])) (O (L (0,[(2,1),(3,-1),(5,1)])) (O (L (0,[(2,1),(3,-1),(5,1),(11,-1)])) (L (0,[(2,-1),(3,1),(5,-1),(11,4)])))),O (L (0,[(6,-1),(11,8)])) (O (L (0,[(10,-1)])) (O (L (0,[(2,1),(3,-1),(5,1),(11,-1)])) (L (0,[(2,-1),(3,1),(5,-1),(11,5)]))))]
def f2:List F:=[A (L (0,[(2,-1),(3,1),(5,-1)])) (L (0,[(2,1),(3,-1),(5,1)])),L (0,[(0,-1),(3,-1),(6,1),(10,-1)]),O (L (0,[(6,1),(10,-1)])) (L (0,[(0,-1),(3,-1),(11,1)])),O (L (0,[(1,1)])) (L (2,[(3,-1)])),L (0,[(10,-1)]),O (L (0,[(6,-1),(11,8)])) (L (0,[(10,-1),(11,2)])),O (L (0,[(6,-1),(11,8)])) (O (L (0,[(10,-1),(11,6)])) (O (L (0,[(3,-1),(5,-1),(6,2),(7,1),(11,-3)])) (L (0,[(0,-1),(3,-1),(6,2),(11,-6)]))))]
def f3:List F:=[A (L (0,[(3,-1),(5,-1),(6,2),(7,1)])) (L (0,[(3,1),(5,1),(6,-2),(7,-1)])),L (0,[(0,-1),(1,4),(3,-2),(5,1)]),L (-2,[(0,-5),(3,-4),(4,2),(5,5),(6,-4)]),O (L (0,[(1,1)])) (A (L (1,[(7,-1)])) (L (-1,[(7,1)])))]
def hEq (H:Int):F:=A (L (-H,[(11,1)])) (L (H,[(11,-1)]))
def h256:F:=O (A (L (-256,[(11,1)])) (L (256,[(11,-1)]))) (L (512,[(11,-1)]))
def pF:F:=L (0,[(12,-1)])
def flF:F:=L (-34,[(0,-31),(2,8),(5,-4),(12,-1)])
def z9F:F:=L (-60,[(0,-46),(2,20),(3,-30),(5,10),(12,-1)])
def giF:F:=L (0,[(0,1),(4,-1)])
section
variable {i v k r e w g a c x D h f δ:Int}
theorem cH (s:EdgeCore70 i v k r e w g a c x D h):AllF (E i v k r e w g a c x D h f δ) cF:=by obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=s;simp only[AllF,cF,eF,eR,eL,E];exact ⟨(by clear * - t0; omega),⟨(by clear * - t1; omega),⟨(by clear * - t2; omega),⟨(by clear * - t3; omega),⟨(by clear * - t4; omega),⟨(by clear * - t5; omega),⟨(by clear * - t6; omega),⟨(by clear * - t7; omega),⟨(by clear * - t8; omega),⟨(by clear * - t9; omega),⟨(by clear * - t10; omega),⟨(by clear * - t11; omega),⟨⟨(by clear * - t12; omega),(by clear * - t12; omega)⟩,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem h0 (s:EdgeCase070 i v k r e w g a c x D h):AllF (E i v k r e w g a c x D h f δ) f0:=by obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=s;simp only[AllF,f0,eF,eR,eL,E];exact ⟨⟨(by clear * - t13; omega),(by clear * - t13; omega)⟩,⟨(by clear * - t14; omega),⟨(t15.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))),⟨(t16.imp (fun z=>(by clear * - z; omega)) (fun z=>⟨(by clear * - z; omega),(by clear * - z; omega)⟩)),⟨(t17.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))),⟨(t18.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))),⟨(t19.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))))),⟨(t20.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))))),⟨(t21.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>⟨(by clear * - z; omega),(by clear * - z; omega)⟩)))),⟨(t22.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))),trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem h2 (s:EdgeCase270 i v k r e w g a c x D h):AllF (E i v k r e w g a c x D h f δ) (fP++f2):=by obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=s;simp only[AllF,fP,f2,List.cons_append,List.nil_append,eF,eR,eL,E];exact ⟨(by clear * - t13; omega),⟨(by clear * - t14; omega),⟨(t15.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))),⟨(by clear * - t16; omega),⟨(t17.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))),⟨(t18.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))))),⟨(t19.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>⟨(by clear * - z; omega),(by clear * - z; omega)⟩)))),⟨(t20.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))),⟨(t21.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>⟨(by clear * - z; omega),(by clear * - z; omega)⟩) (fun z=>⟨(by clear * - z; omega),(by clear * - z; omega)⟩)))))))),⟨(t22.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))))),⟨(t23.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))))),⟨⟨(by clear * - t24; omega),(by clear * - t24; omega)⟩,⟨(by clear * - t25; omega),⟨(t26.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))),⟨(t27.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))),⟨(by clear * - t28; omega),⟨(t29.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))),⟨(t30.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))))),trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem h3 (s:EdgeCase370 i v k r e w g a c x D h):AllF (E i v k r e w g a c x D h f δ) (fP++f3):=by obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=s;simp only[AllF,fP,f3,List.cons_append,List.nil_append,eF,eR,eL,E];exact ⟨(by clear * - t13; omega),⟨(by clear * - t14; omega),⟨(t15.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))),⟨(by clear * - t16; omega),⟨(t17.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))),⟨(t18.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))))),⟨(t19.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>⟨(by clear * - z; omega),(by clear * - z; omega)⟩)))),⟨(t20.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))),⟨(t21.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>⟨(by clear * - z; omega),(by clear * - z; omega)⟩) (fun z=>⟨(by clear * - z; omega),(by clear * - z; omega)⟩)))))))),⟨(t22.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))))),⟨(t23.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(z.imp (fun z=>(by clear * - z; omega)) (fun z=>(by clear * - z; omega))))))),⟨⟨(by clear * - t24; omega),(by clear * - t24; omega)⟩,⟨(by clear * - t25; omega),⟨(by clear * - t26; omega),⟨(t27.imp (fun z=>(by clear * - z; omega)) (fun z=>⟨(by clear * - z; omega),(by clear * - z; omega)⟩)),trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem hEqH {H:Int} (hh:h=H):eF (E i v k r e w g a c x D h f δ) (hEq H):=by simp only[hEq,eF,eR,eL,E];omega
theorem h256H (hh:h=256∨512≤h):eF (E i v k r e w g a c x D h f δ) h256:=by
 simp only[h256,eF,eR,eL,E];rcases hh with z|z
 ·exact .inl ⟨by omega,by omega⟩
 ·exact .inr (by omega)
private theorem goB {cf ex:List F} {br:R} {hf:F} (b:EdgeCore70 i v k r e w g a c x D h) (hc:AllF (E i v k r e w g a c x D h f δ) cf) (hh:eF (E i v k r e w g a c x D h f δ) hf) (hp:0≤f) (hfl:8*k-4*w-34-31*i≤f) (hex:AllF (E i v k r e w g a c x D h f δ) ex) (hb:eR (E i v k r e w g a c x D h f δ) br) (t:CT) (ok:okC ([L br,hf,pF,flF]++ex++cF++cf) t=true:=by decide +kernel):False:=goC (AllF_app (AllF_app (AllF_app (cF1 (f:=L br) hb (cF1 hh (cF1 (by simp only[pF,eF,eR,eL,E];omega) (cF1 (by simp only[flF,eF,eR,eL,E];omega) cF0)))) hex) (cH b)) hc) ok
theorem g0 {hf:F} (b:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase070 i v k r e w g a c x D h) (hh:eF (E i v k r e w g a c x D h f 0) hf) (hp:0≤f) (hfl:8*k-4*w-34-31*i≤f) (br:R) (hb:eR (E i v k r e w g a c x D h f 0) br) (t:CT) (ok:okC ([L br,hf,pF,flF]++[]++cF++f0) t=true:=by decide +kernel):False:=goB b (h0 s) hh hp hfl cF0 hb t ok
theorem g0z {hf:F} (b:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase070 i v k r e w g a c x D h) (hh:eF (E i v k r e w g a c x D h f 0) hf) (hp:0≤f) (hfl:8*k-4*w-34-31*i≤f) (hz:20*k+10*w-30*r-60-46*i≤f) (br:R) (hb:eR (E i v k r e w g a c x D h f 0) br) (t:CT) (ok:okC ([L br,hf,pF,flF]++[z9F]++cF++f0) t=true:=by decide +kernel):False:=goB b (h0 s) hh hp hfl (cF1 (by simp only[z9F,eF,eR,eL,E];omega) cF0) hb t ok
theorem g2 {hf:F} (b:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase270 i v k r e w g a c x D h) (hh:eF (E i v k r e w g a c x D h f 0) hf) (hp:0≤f) (hfl:8*k-4*w-34-31*i≤f) (br:R) (hb:eR (E i v k r e w g a c x D h f 0) br) (t:CT) (ok:okC ([L br,hf,pF,flF]++[]++cF++(fP++f2)) t=true:=by decide +kernel):False:=goB b (h2 s) hh hp hfl cF0 hb t ok
theorem g2g {hf:F} (b:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase270 i v k r e w g a c x D h) (hh:eF (E i v k r e w g a c x D h f 0) hf) (hp:0≤f) (hfl:8*k-4*w-34-31*i≤f) (hgi:i≤e) (br:R) (hb:eR (E i v k r e w g a c x D h f 0) br) (t:CT) (ok:okC ([L br,hf,pF,flF]++[giF]++cF++(fP++f2)) t=true:=by decide +kernel):False:=goB b (h2 s) hh hp hfl (cF1 (by simp only[giF,eF,eR,eL,E];omega) cF0) hb t ok
theorem g3 {hf:F} (b:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h) (hh:eF (E i v k r e w g a c x D h f 0) hf) (hp:0≤f) (hfl:8*k-4*w-34-31*i≤f) (br:R) (hb:eR (E i v k r e w g a c x D h f 0) br) (t:CT) (ok:okC ([L br,hf,pF,flF]++[]++cF++(fP++f3)) t=true:=by decide +kernel):False:=goB b (h3 s) hh hp hfl cF0 hb t ok
theorem g3g {hf:F} (b:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h) (hh:eF (E i v k r e w g a c x D h f 0) hf) (hp:0≤f) (hfl:8*k-4*w-34-31*i≤f) (hgi:i≤e) (br:R) (hb:eR (E i v k r e w g a c x D h f 0) br) (t:CT) (ok:okC ([L br,hf,pF,flF]++[giF]++cF++(fP++f3)) t=true:=by decide +kernel):False:=goB b (h3 s) hh hp hfl (cF1 (by simp only[giF,eF,eR,eL,E];omega) cF0) hb t ok
end
end _LTe
section
def edge79uCeJ : EdgeRate70 :=⟨4,39,-40,-30,48,-46,20,13,15,0⟩
private theorem edge79uCeJc0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeJ.value i v k r e g c x D+1*fund+edge79uCeJ.k*w:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height;omega
 have zero9:=price (by clear * - t13;omega)
 suffices answer:0≤(48)*i+(-46)*v+(4)*k+(39)*r+(-40)*e+(4)*w+(-30)*g+(15)*c+(20)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeJ,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,48),(1,-46),(2,4),(3,39),(4,-40),(5,4),(6,-30),(8,15),(10,20),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x685302a2f4a0b9242b48362c32890f21436820fe051000b06452e2869115a3c358e6c5065101e42220c36811520016088c8632e2a28c9879222b478a31b141944079082ac08b3000b07325ecb8e58389165a3cdf8d1c630998a34a2134846460430c4002c1501171ca544854911723c568d0d631b101943079048810da0016008c0632c2828c9079202b470a2db121943879062ac08b3000b07305ecb0e54389065a38df8c1c62c998934a1d34836460430c4002c19051e1b2f2605c9615a51b1e1e448650e28416604120e8d0bd2ed8e15a2c3c880ca18308064f408b9000a0344844241000300d868369815152505c9215a40358f6c58790a8840ca0c368005802342acc0b0a3281e490ad2028d6c58790a19418b3022ac002c0104f026c399827a5035910f23c7a8915a1c93851520c568105009d04d16b2e1900f2389e8b1ea2056863c2020d3e8127a00160689088482000601b0d06d302a2a4a0b9242b4806b1ed8b0f215108194186d000b004734c8cc0e5c389265a40df8e1c634998b4d214d2830c3102c8c002c01151825a584c549217240568e0d635b121e41a20832810da0016008c8ab2e2a28c9879222b478a31b141e42065042ac08b3000b0732c8cb8e58389165a3cdf8d1c630998a4d210d2826460430c4002c1501051d1a2f25c5c9515a4db1c1e440650c28416604120e0c8bd2cd8d15a283c870ca14308064f408b9000a0444440201000300d8643697141524c5c9115a3c358e6c5079088830ca08368005802322acb8a8a3261e488ad1e28c6c50790819410b3022ac002c0504e8268399727a4c35900f2387a8815a1893851520c568105009c04c96b2c18f0f2349e8a1ea1c56853c2020d3e8127a00160888880402000601b0c86d2e282a498b9222b4786b1cd8a0f211106194106d000b004732c8cb8e58389165a3cdf8d1c630998a4d210d2820c3102c8c002c051909)
private theorem edge79uCeJc1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeJ.value i v k r e g c x D+1*fund+edge79uCeJ.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(48)*i+(-46)*v+(4)*k+(39)*r+(-27)*e+(4)*w+(-30)*g+(15)*c+(20)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeJ,if_pos hg]
  linarith only[answer]
 have t24:=cur.t24
 have t0:=base.t0
 have t2:=base.t2
 have t4:=base.t4
 have t6:=base.t6
 have t9:=base.t9
 have t11:=base.t11
 by_contra! hn
 have bad:0≤-1-((48)*i+(-46)*v+(4)*k+(39)*r+(-27)*e+(4)*w+(-30)*g+(15)*c+(20)*D+(1)*fund):=by clear * - hn;omega
 linarith only[t24,t0,t2,t4,t6,t9,t11,t13,height,floor,bad]
private theorem edge79uCeJc2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeJ.value i v k r e g c x D+1*fund+edge79uCeJ.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(48)*i+(-46)*v+(4)*k+(39)*r+(-27)*e+(4)*w+(-30)*g+(15)*c+(20)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeJ,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,48),(1,-46),(2,4),(3,39),(4,-27),(5,4),(6,-30),(8,15),(10,20),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x1e6683684c1a5c71963db12669de459a8e1de7188a6a1dda842675045a6e001606559a146d9982d25d9f960cb7c930fe3b91463f1cff563431a5e3034a5a1cbfe4186f0d413fd580060023a342f4c12f282e44b62050e1941b60459800483a342f4c3a4c398c6c40a1c32831d209b022e40028051d15a6c65b2c2c4a06b262916c48a1c32851c0b600160a6c040004008f33c5a6e70d3638cd1ed89734ef2acd490ef38976a2099d430655812d37000b07c70bc9a1726039966c50a2470419408b3000907c703e9a0e639b142897438e9083821408b9000a0142494a44844241000300d8046c5699176ca0b1241ac88a3db0e2850ca0c702d800582990100010023cce169b9a34c8e3307b6254d3bc9b35203bce1dda86267508195604b4dc002c1e1b17a64979517229b122881c1865042cc00241e1b0fa64398d6c48a21d0c3831410e9022e400280514130b04000c036092501)
private theorem edge79uCeJc3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeJ.value i v k r e g c x D+1*fund+edge79uCeJ.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(48)*i+(-46)*v+(4)*k+(39)*r+(-27)*e+(4)*w+(-30)*g+(15)*c+(20)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeJ,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,48),(1,-46),(2,4),(3,39),(4,-27),(5,4),(6,-30),(8,15),(10,20),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0xe6996981cb0f9265dc896b1ad8c34a287a852d61058820ce047a8006059f2ce3b934584c2f52c3d499af228d478726918b9449750a0835ca041a0279589d04d93f323926c88ad1c3dc687912d88042160cf88225a001a0086559d1f69c9b3f269579917392c1fc7728cc6e443dde64031a5e3c3786a3438f4a283dde61df3a40030010c613a4c4d32d321a6fd285a4a4431e5a40308723cd6d46063cb439e19856ee119db4086b6b40030010cab3aaccb1367e4d2af322e72583f8ee5198dc887bbcc806f0d468634bc407bbcc3be748316a5b800600a386b4d0c8612c3f49ba405e8f6c70651829c5121122f43075044c400342e9b0e6c13239837658598f3fe38998d34a2cda881e21cff85242057f800602240218c268318fa60bc975ca5839fca449f94706b29468610e461296870d652843d73041bde0435b5a00180086309a2761e982f25d72960e7f29127e51c1aca51a1adad14184390a1aca5087ae60837bc08695a4003019)
theorem edge79uCeJgood (height:h=32) : edge79uCeJ.GoodWide6 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edge79uCeJc0 base cur height pos floor price
 ·exact edge79uCeJc1 base cur height pos floor price
 ·exact edge79uCeJc2 base cur height pos floor price
 ·exact edge79uCeJc3 base cur height pos floor price
end
theorem edge79uCeJpay {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (hb:h=32) (hm:(m:ℚ)≤((899376+246*(x 15-2*x 19)-276*(x 18-x 19)/2)/1000)) :
 47*db+43*dp≤4*(x 10/2)+39*(uDegree x)+(-40)*(yDegree x)+(-30)*(qDegree x)+48*(x 4+x 5)+(-46)*(x 6)+20*(-32)+13*(((899376+246*(x 15-2*x 19)-276*(x 18-x 19)/2)/1000))+15*((x 18-x 19)/2+yDegree x/4)+1*(fund)+4*(qDegree x-x 14+db):=by
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueWide6 edge79uCeJ 1 (edge79uCeJgood hb)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edge79uCeJ] at pay
 have cap:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
 push_cast at cap dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,cap,dh,bcap,refund,hm]
section
def edge79uCeG : EdgeRate70 :=⟨4,34,-38,-27,48,-48,18,24,14,0⟩
private theorem edge79uCeGc0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeG.value i v k r e g c x D+1*fund+edge79uCeG.k*w:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height;omega
 have zero9:=price (by clear * - t13;omega)
 suffices answer:0≤(48)*i+(-48)*v+(4)*k+(34)*r+(-38)*e+(4)*w+(-27)*g+(14)*c+(18)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeG,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,48),(1,-48),(2,4),(3,34),(4,-38),(5,4),(6,-27),(8,14),(10,18),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x1c24d0b8e12c2f4a0a924c8d0c22c39870da0c3a8144002c1b24c8b1a4c32916460611418448730c8850da08528115a00180888078382000601b0cba5c5453930fa44548f146322830880e61054821420016008f8e17d322f4bb240548d0e6283086142935000905430081000304d874685e976470a9161cc40610828326a045e800481a24221208001806c341b4c0a8ad282f490a9201847b22c3985442061021b4002c011a142605853940fa485490146b22c39851520c3081142001600808c0e92c262b490bd202a470611ac890c21c398344106d000b00461d2c2829c907d202a470a2d9121843873062a408a1000b004786cbe9817a5991e2a460731218430a149a8004828160408001826c38322f4b3234548a0e61c3084141935022f400241111100804000c036190da5c50569317a44548f0c2399141cc2220c30810da0016008c8a12e2a29c987d222a478a319141cc20a90418408a1000b01424709342e384b0bd282a493234308b0e61c36830ea051000b06c9322c6930ca459181845061121cc32214368214a04568006022201e0e08001806c39927a5c72c6915f23c988d1e230948a2e22115847da095880058023e385f4c8bd2ec9015234398a0c21850a4d40024150c0204000c1361d1a17a5d91c2a458731018420a0c9a8117a00120689088482000601b0d06d302a1a4a0bd242a48322c39850ea1030830c20436800580239a5626072e6925f240988e1e234948b45615f6832e20558800580202303a4b098ad242f480a91c1846b22430870e60d1041b4002c011cc13d2c3953482f91c4c460f1164a449710e8ac1bed02ac4002c011e1b2fa605e966478a9181cc48610c28526a00120a058102000609b0e0c8bd2cc8d1522839870c2105064d408bd00090444440201000300d8643697140d24c5e911523d9141cc2075061841061021b4002c011ccab12e396348af91e4c468f1184a4522b08fb4117102ac4002c05091d)
private theorem edge79uCeGc1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeG.value i v k r e g c x D+1*fund+edge79uCeG.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(48)*i+(-48)*v+(4)*k+(34)*r+(-14)*e+(4)*w+(-27)*g+(14)*c+(18)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeG,if_pos hg]
  linarith only[answer]
 have t24:=cur.t24
 have t0:=base.t0
 have t2:=base.t2
 have t4:=base.t4
 have t6:=base.t6
 have t9:=base.t9
 have t11:=base.t11
 by_contra! hn
 have bad:0≤-1-((48)*i+(-48)*v+(4)*k+(34)*r+(-14)*e+(4)*w+(-27)*g+(14)*c+(18)*D+(1)*fund):=by clear * - hn;omega
 linarith only[t24,t0,t2,t4,t6,t9,t11,t13,height,floor,bad]
private theorem edge79uCeGc2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeG.value i v k r e g c x D+1*fund+edge79uCeG.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(48)*i+(-48)*v+(4)*k+(34)*r+(-14)*e+(4)*w+(-27)*g+(14)*c+(18)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeG,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,48),(1,-48),(2,4),(3,34),(4,-14),(5,4),(6,-27),(8,14),(10,18),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x342981744a8f922c8c0f61c5e861420610419400281e668b8b4c1e5c709624fd2639e2443b9470b928d1cf1183bce1dda8324a9042e4a0018008e8d17d302f4b32519102870c20d7022a400241d1a17a603693646322050e184187504b8117a0014028e8ad363218cc07d2cc940ca4c5222870c214702c8005829b0100010023a29b1a25a6058960ca30912c881438610a2b410e0016129489088482000601b008d8ad322eb940fe4832911478630e2850c20c702c8005829901000100236299180f2587c920ca445e876430a1430831c00282501)
private theorem edge79uCeGc3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeG.value i v k r e g c x D+1*fund+edge79uCeG.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(48)*i+(-48)*v+(4)*k+(34)*r+(-14)*e+(4)*w+(-27)*g+(14)*c+(18)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeG,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,48),(1,-48),(2,4),(3,34),(4,-14),(5,4),(6,-27),(8,14),(10,18),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x24d3e5304961ca4c5c912c2351186d451310a58420f30418c092d000c093e1e52789381cd2693b985c99b51ea8c713b1659450ab120851560834a400341f1f27471534294b2a4d92218478691a2dc60a51219428a5042d40034179b0e8bf38342f4c325031906478611a98a0c61db0618c08bd000c00470759a1974b324dd201cc7b238308c0e62439862c1067000c0b41439b04c8e60fc961523cf08e25234b88b2ee20b6873c21476814f200180890087399a0df1a9837e5c32c4b0691a489fbc8e0ee108d0daf88c2fa30e1dc2108bb520833840879ea40030010e73346e471306fcb8658960d234913f791c1dc211a1e7a9141b5f10a1dc2108bb5208338408795dc003019)
theorem edge79uCeGgood (height:h=16) : edge79uCeG.GoodWide6 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edge79uCeGc0 base cur height pos floor price
 ·exact edge79uCeGc1 base cur height pos floor price
 ·exact edge79uCeGc2 base cur height pos floor price
 ·exact edge79uCeGc3 base cur height pos floor price
end
theorem edge79uCeGpay {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (hb:h=16) (hm:(m:ℚ)≤((4550+(x 15-2*x 19))/3)) :
 42*db+38*dp≤4*(x 10/2)+34*(uDegree x)+(-38)*(yDegree x)+(-27)*(qDegree x)+48*(x 4+x 5)+(-48)*(x 6)+18*(-16)+24*(((4550+(x 15-2*x 19))/3))+14*((x 18-x 19)/2+yDegree x/4)+1*(fund)+4*(qDegree x-x 14+db):=by
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueWide6 edge79uCeG 1 (edge79uCeGgood hb)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edge79uCeG] at pay
 have cap:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 push_cast at cap dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,cap,dh,bcap,refund,hm]
section
def edge79uCd8 : EdgeRate70 :=⟨12,130,-54,-98,108,-192,66,20,48,0⟩
private theorem edge79uCd8c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd8.value i v k r e g c x D+3*fund+edge79uCd8.k*w:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height;omega
 have zero9:=price (by clear * - t13;omega)
 suffices answer:0≤(108)*i+(-192)*v+(12)*k+(130)*r+(-54)*e+(12)*w+(-98)*g+(48)*c+(66)*D+(3)*fund by
  simp only[EdgeRate70.value,edge79uCd8,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,108),(1,-192),(2,12),(3,130),(4,-54),(5,12),(6,-98),(8,48),(10,66),(12,3)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0xc125832689492fd203a471611a2f449210e6841879044b4002c191fa5c32a7cc9a3d223a47aa305e8a24220d084442051c800583990cfd2ed960d2d2218723c38c46a7918ef450698880fb1082c62047694002c1501174d2543248948afd1e3a46961182f441210c6841079024b4002c01181fa583287cc923d203a472a2c5e892421cd083442051c800583980cfd2cd950d2d2018723838c4627916ef448698870fb1062c62047694002c19051e0cd865a985fa58749417a3cd0892421d5088e408241d0cd1b52e4d490bd1c3a459a11048432a10da815fa00140689088482000601b0d12d3019544a517e921d240b08f17a2cd0850f210908325a0016008d221301963e6511e921d24151a2f459a10a4841a3902884002c012cf067368f4b06f8940cb5221a7a3c5ae44879c871e250a284a0c38c408281d0cd3a48529017a38748b34220908636a107a8236a045e800581a24221208001806c344b4c065512945fa4874902c23c5e8b342143c842420c96800580239a163130d970d2d2418724038c472791aef4587d8850d31063b4a0458c4002c0115186da5832689492fd203a471611a2f449a1061e41121024b4002c01194425c32a7cc9a3d223a47aa305e8a342109082442051c8005839916312ed960d2d2218723c38c46a7918ef4507d8840d31042c62047694002c1501051d0cd065a975fa54749317a38d088242195088e408241c0cc9b52c4d488bd1a3a451a10e4842aa10da815fa00140888880402000601b0c92d2e19444a4d7e911d23cb08e17a28d0840f20c908225a0016008ca212e1953e64d1e911d23d5182f451a108484123902884002c052ce867348f4a86f8930cb5201a7a385ae44079c861e250a284a0c38c408281c0ccba44528f17a34748a3421c908536a107a8236a045e800582222201008001806c324b4b865112935fa44748f2c2385e8a342103c832420896800580239916312ed960d2d2218723c38c46a7918ef4507d8840d31043b4a0458c4002c051909)
private theorem edge79uCd8c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd8.value i v k r e g c x D+3*fund+edge79uCd8.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(108)*i+(-192)*v+(12)*k+(130)*r+(-34)*e+(12)*w+(-98)*g+(48)*c+(66)*D+(3)*fund by
  simp only[EdgeRate70.value,edge79uCd8,if_pos hg]
  linarith only[answer]
 have t24:=cur.t24
 have t0:=base.t0
 have t2:=base.t2
 have t4:=base.t4
 have t6:=base.t6
 have t9:=base.t9
 have t11:=base.t11
 by_contra! hn
 have bad:0≤-1-((108)*i+(-192)*v+(12)*k+(130)*r+(-34)*e+(12)*w+(-98)*g+(48)*c+(66)*D+(3)*fund):=by clear * - hn;omega
 linarith only[t24,t0,t2,t4,t6,t9,t11,t13,height,floor,bad]
private theorem edge79uCd8c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd8.value i v k r e g c x D+3*fund+edge79uCd8.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(108)*i+(-192)*v+(12)*k+(130)*r+(-34)*e+(12)*w+(-98)*g+(48)*c+(66)*D+(3)*fund by
  simp only[EdgeRate70.value,edge79uCd8,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,108),(1,-192),(2,12),(3,130),(4,-34),(5,12),(6,-98),(8,48),(10,66),(12,3)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x1e668b8b4c0632e9e4b0a55f499fb49115ed1cb87a303bd5a1c5c9423e74820c71280058195668f39ea61f59715f92c6fd3d262bcb9221ddf51c3a6351a3bd3d184a4ed0e1ace5064e439043a635000c0046c5321970ce513b924724551e7cc38bd0ca85242047080058387f4d0660779747a54509326a49520a8624211d022f4002c14d0080008011e67431c4a6c319a4f26452afa58fda4a0af6915c3d102e4a1df3a428f5e810c712800583e19c0cb534bf4c0a12c2f452a25d064841239000907c3382c4d0b12a28470bd14a892421dd064940afd000a0145450301000300d82494a4046cfe990cb96b285cc913522a8f1de1d50a4841ba045e800582990100010023cce063894d063329e4c0a55f4a9fb49315ed20b87a1c5c9433e74841ebd0218e25000b0783366d4cba12abf450bd12a88741921048e400241e0cd8b1322c4a0a11a2f44aa20908674192502bf400280514130b04000c036092501)
private theorem edge79uCd8c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd8.value i v k r e g c x D+3*fund+edge79uCd8.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(108)*i+(-192)*v+(12)*k+(130)*r+(-34)*e+(12)*w+(-98)*g+(48)*c+(66)*D+(3)*fund by
  simp only[EdgeRate70.value,edge79uCd8,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,108),(1,-192),(2,12),(3,130),(4,-34),(5,12),(6,-98),(8,48),(10,66),(12,3)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x3c9a6eb5305c4b265a937c244dba4686fa8c3ef514494a14dba420eb3820e270249da0018067474d4e1e6850e4c0633960de45948d0cb718cac4a3d104cc3b20c99821571000d19381971ca890e30916188042060d10258005039e04eb66cf099562551c9277a4034c4706d88b0eb110df420758830e2d000c041836c360ce0e9a9b3ccbef2e1bc81331eca46065b8b656211e872661990418ce0455c400341d0027db3a784dab12e8e4a3bd241a624036c4687588a6fa1838b4287588006042bbd00678da9c14260959417a4c909116a38958b1e61d7e8625600180684122160850404181008a00103280b3819b1cc8b065472048f0c602211000a036b3616782847832acf8a5ac427437cce07f89b1eb769815e5c96163509334a5c922721c8f1de9e8a34a5c891cf3e8546b7c800602a1956799e8627037ccd87f89a1eb769715e5c95163509234a5c911de9e902721c8e2cedc8b34a5c881cf3e80060021ce678b1ada705dccd87f49a1dab8950c6f8922e630912761e900d2b48b2e630881ef34860f214d9fd200180086559e14b5884e06f99b0ff1343d6ed2e2bcb92a2c6a124694b9224e4391c3bd3d12694b91039e7d088d6f9000c00473e09e6ce239261d624834c4786d88c0eb112df4287168456208f08177a001810aef4019e256505e93242445a8e2562c79875fa18508436a0c9580060b9f64d926812a2808e0b011c002016702832ad033d0c4f06f99d0ff1383d6ed322c6a128694b9263bd3d244e4392059db91a694b9142bcb90639e7d000c00439cd01635b4f0bb99d0fe93818df1285cc61264ec3d241a5691a5cc61143de69101e438ed5c419b3fa400300114f05808000c0112264e0a604832238c24586201088821c086001408108906d86c02021ce668b1ada605dccb87f4961dab8910c6f88e2e6308d2761e8c0d2b4872e630841ef34820f204d9fd200180087399a0db9fc4c0bb9970fe92c3b5712218df11c5cc611a6cfe9144ec3d0a5cc61083de69041e409a36a4003019)
theorem edge79uCd8good (height:h=128) : edge79uCd8.GoodWide6 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edge79uCd8c0 base cur height pos floor price
 ·exact edge79uCd8c1 base cur height pos floor price
 ·exact edge79uCd8c2 base cur height pos floor price
 ·exact edge79uCd8c3 base cur height pos floor price
end
theorem edge79uCd8pay {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (hb:h=128) (hm:(m:ℚ)≤(((x 15-2*x 19)-1016)/8)) :
 154*db+142*dp≤12*(x 10/2)+130*(uDegree x)+(-54)*(yDegree x)+(-98)*(qDegree x)+108*(x 4+x 5)+(-192)*(x 6)+66*(-128)+20*((((x 15-2*x 19)-1016)/8))+48*((x 18-x 19)/2+yDegree x/4)+3*(fund)+12*(qDegree x-x 14+db):=by
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueWide6 edge79uCd8 3 (edge79uCd8good hb)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edge79uCd8] at pay
 have cap:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 push_cast at cap dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,cap,dh,bcap,refund,hm]
section
def edge79uCd5 : EdgeRate70 :=⟨0,34,-29,-21,0,-48,14,31,11,3⟩
private theorem edge79uCd5c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd5.value i v k r e g c x D+1*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height;omega
 have zero9:=price (by clear * - t13;omega)
 suffices answer:0≤(-48)*v+(34)*r+(-29)*e+(-21)*g+(11)*c+(3)*x+(14)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCd5,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(1,-48),(3,34),(4,-29),(6,-21),(8,11),(9,3),(10,14),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x34184c0a9a4c76926c8262d912c880ce151081820ca043a80068201e0e08001806c3ccc9ebe974cb0bd2a887a44daec7afd182c5e2873c4413b5843f6904afc09fb48006002302e4b099a4476900ee3991a9890c4321c3383441065000c004799826752c99517a5110f481b5d8e5fa2c58bc4abf1039e21c9dac19fb4813f69000c0146552e2c2f498bd221dc78a11c98a0ce11902180050323d4b8a1a4876910ee3d91c98a0c486708883640865000c00479993f692e99617a5510f489b5d8f5fa3058bc52bf124ed610fda410e78813f69000c00414786c5e9817a5931e18e0ee3033896430e10788005028160808001826c38194d0b82585e940ee4931a18c0ce1d9081b4122043280060023cce1fb49a4cc8bd30887a50daec92fd1e2c5e355f8c276b0e7ed21473c421fb4800600a342e38f4c586283b880ce159043c408bd00090543c38181000300d824683098153498ed24d904c5b22591019c2a2103041940875000d0403c1c1000300d87329f4b8e59769147e3d1c8d6460eb144a441af08bb413605588006002302e4b099a4476900ee3991a9890c4321c3383441065000c004730694b0e55769047e391c8c6458eb12d882521cd7835da0558800600a32a97166498bd221dc7a62833841420c50826408600160c8f52e286921da443b8f647262831219c2220d9021940030011ccab12e3965da451f8f472359183ac53624d7845da0894815620018008282781363dcc1352c3910d23c91c3c460b112d870ea191027940030140b0404000c1361c0ca685c12c2f4a0772498d0c60670ec840da091021940030011ce2b1343995da511f924724191e3ac6b630d7875da1494845620018028d0b8e3d31618a0ee2033856410f1022f40024150f0e0604000c036091d)
private theorem edge79uCd5c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd5.value i v k r e g c x D+1*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 have gi:=act hg
 suffices answer:0≤(-48)*v+(34)*r+(2)*e+(-21)*g+(11)*c+(3)*x+(14)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCd5,if_pos hg]
  linarith only[answer]
 have t24:=cur.t24
 have t2:=base.t2
 have t7:=base.t7
 have t9:=base.t9
 have t10:=base.t10
 have t11:=base.t11
 have t14:=cur.t14
 by_contra! hn
 have bad:0≤-1-((-48)*v+(34)*r+(2)*e+(-21)*g+(11)*c+(3)*x+(14)*D+(1)*fund):=by clear * - hn;omega
 linarith only[t24,t2,t7,t9,t10,t11,t13,t14,height,pos,floor,bad]
private theorem edge79uCd5c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd5.value i v k r e g c x D+1*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 have gi:=act hg
 suffices answer:0≤(-48)*v+(34)*r+(2)*e+(-21)*g+(11)*c+(3)*x+(14)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCd5,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2g base cur (_LTe.hEqH height) pos floor gi (1,[(1,-48),(3,34),(4,2),(6,-21),(8,11),(9,3),(10,14),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x3ccd8b92991766152e9ee24c5e8e162f18afc59f39873d21873c41133a800583ccd9ebe991d66052e6d624dfa8e17251a2c5e315f8b1fb30e7a4307b6831cf1042e4a001a008e8d0b92e2e4a86341109876410a1028800483ccf1ebe9c0e66c3e9a46712c7f48abf1c7a448e7885267504ed408b178005829c0100010023c29c1b0fa605c960c70225310c850ca085000a08494746850920c6822130ec8217205100080783e9c1b64b0652618e044b2143e82140a600140a70040004008f0a706c132a960ca4c31c9886428a504280050424a0a023cce1ebe9a0e6643e984671284cea44fe8f57e30f4871cf106ed408b178005829a0100010023a29b1a0fa5c5c950c6822130ec84140865000a0745363409854a8652418d4c3b2105022940028052501)
private theorem edge79uCd5c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd5.value i v k r e g c x D+1*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 have gi:=act hg
 suffices answer:0≤(-48)*v+(34)*r+(2)*e+(-21)*g+(11)*c+(3)*x+(14)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCd5,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3g base cur (_LTe.hEqH height) pos floor gi (1,[(1,-48),(3,34),(4,2),(6,-21),(8,11),(9,3),(10,14),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0xa9b0c2d32a975525853949b691a1b460a516ab451b50ada42060895812fa001a0671be9b0cc8712c2bca0e3db1c78c1622c9b8a2c61c3f866c2a20538800701a004c023c11c160e2860201040422ed00f3e4d3241916482e35f14f860423e045e8006002462ed1100bd369940c9b24971ef8c7c40219f042f40be001a16903be5196851e9c17a5c33943424c31e491371c196a1c5e86252151e8114f5000d194459d0ce0e685c7224900c682243068800501b3616851107b403ea954c986499221bc706b16987042ae08358114a001a0810684120140850404181008a00103280b3619a1cc0a865071e48e0c5821d1000a0366c23c2e0a1cf8ab89d1ce0a68d09714248d4916c79291c48a1d624d48824a1138800683239e0c213839b14c9a12c28489a9203ac7b638948d346289126a43925000d004791383609974b0e4430904c78639b1418438615106c800680239e15713839b14c9a12c28489a920d8e252349123ac41a90e4941a71000d01593619814b08063c7144890c302091026800502241c36013cd8f5327980ea58b29337a34d18c0e62db0e6f4216b043813f20018009e6c38a4c9e603a962ca4cde8d0e62cfc8a34614de842d608702784003019)
theorem edge79uCd5good (height:h=8) : edge79uCd5.GoodG9 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edge79uCd5c0 base cur act height pos floor price
 ·exact edge79uCd5c1 base cur act height pos floor price
 ·exact edge79uCd5c2 base cur act height pos floor price
 ·exact edge79uCd5c3 base cur act height pos floor price
end
theorem edge79uCd5pay {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (hb:h=8) (hm:(m:ℚ)≤((17408+(x 15-2*x 19))/3)) :
 34*db+34*dp≤34*(uDegree x)+(-29)*(yDegree x)+(-21)*(qDegree x)+(-48)*(x 6)+14*(-8)+31*(((17408+(x 15-2*x 19))/3))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*(fund):=by
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueG9 edge79uCd5 1 (edge79uCd5good hb)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edge79uCd5] at pay
 have cap:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 push_cast at cap dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,cap,dh,bcap,refund,hm]
section
def edge79uCd6 : EdgeRate70 :=⟨8,86,-89,-65,73,-116,44,108,32,0⟩
private theorem edge79uCd6c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd6.value i v k r e g c x D+2*fund+edge79uCd6.k*w:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height;omega
 have zero9:=price (by clear * - t13;omega)
 suffices answer:0≤(73)*i+(-116)*v+(8)*k+(86)*r+(-89)*e+(8)*w+(-65)*g+(32)*c+(44)*D+(2)*fund by
  simp only[EdgeRate70.value,edge79uCd6,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,73),(1,-116),(2,8),(3,86),(4,-89),(5,8),(6,-65),(8,32),(10,44),(12,2)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0xd0a6012a5fca1e5245bc807d162d448ff0a2f4113102194002c1914b825055912de3c748e0fa285a881fe10328317a049b8005822322c4b825495932ca44b78f34607d142d440ff085a40979000b064589704b0ad225bc78ed1a18c607d142d440ff085a409bf000b054045cd29504913722794796f1a3a4607d102d430ff0419408bd000b00460589604a12b24594816f1c68b0fa245a871fe0cb4812f200160c0b12c09515a40b78e1da30318b0fa245a871fe0cb48137e00160c828f82717b993ca5c3e902de347f8a16a20d0a3825c200140a860102000609b0e826897970fa38b78b1fe205a861c2060d70813ca00140689088482000601b0d0bd3009526e50f2922de40748f0fa2c7f850ca105a8317a0016008d1693009625650b2922de40d1a1f458ff0a2d41979025a4002c0104f8a7035accb652e3921fa41708d44228b6886c312143694002c150c0204000c13604e8a6911971c80fd1cb845a21105b4336109061b4a05b2800581a24221208001806c342f4c025435943ca48b7900fa2c7f85262105a831d2045e8005802345a4c025c56922de40768e0c6343e8b1fe145a8337e04b480058022a308f4b024c9b923ca40b78e1d2343e891fe0c328216a045e8005802325a4b825495932ca44b78f34607d143fc20b5045a40979000b064b49704b0ad225bc78ed1a18c607d143fc20b5045a409bf000b054041478136bdcc1e52c1f4796f183fc48b50e6851c12e1000a0502c081000304d8701324bcb07d1a5bc50ff0e2d428e10306b8409e5000a0444440201000300d8645e9704a13726794896f1e3a4707d143fc2065062d410bd000b00464b49704a92b26594896f1e68c0fa287f8416a08bc812d200160282785361ad661b2961c88fd1eb846221125b43b61890a1b4a00160a058102000609b027053288cb0e3c7e8d5c22910872da15b084830da502d94002c1111100804000c0361917a5c1281ac99e5225bc787d143fc2131062d410e9022f4002c01192d25c12c2b4896f1e3b46863181f450ff082d411bf025a4002c051909)
private theorem edge79uCd6c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd6.value i v k r e g c x D+2*fund+edge79uCd6.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(73)*i+(-116)*v+(8)*k+(86)*r+(19)*e+(8)*w+(-65)*g+(32)*c+(44)*D+(2)*fund by
  simp only[EdgeRate70.value,edge79uCd6,if_pos hg]
  linarith only[answer]
 have t24:=cur.t24
 have t0:=base.t0
 have t2:=base.t2
 have t6:=base.t6
 have t9:=base.t9
 have t11:=base.t11
 have t14:=cur.t14
 by_contra! hn
 have bad:0≤-1-((73)*i+(-116)*v+(8)*k+(86)*r+(19)*e+(8)*w+(-65)*g+(32)*c+(44)*D+(2)*fund):=by clear * - hn;omega
 linarith only[t24,t0,t2,t6,t9,t11,t13,t14,height,floor,bad]
private theorem edge79uCd6c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd6.value i v k r e g c x D+2*fund+edge79uCd6.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(73)*i+(-116)*v+(8)*k+(86)*r+(19)*e+(8)*w+(-65)*g+(32)*c+(44)*D+(2)*fund by
  simp only[EdgeRate70.value,edge79uCd6,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,73),(1,-116),(2,8),(3,86),(4,19),(5,8),(6,-65),(8,32),(10,44),(12,2)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0xf3343d7a60589726a5831ce64c32f471ebe8c0ca7387257f0c1eda11529412f14800583ccd3e74981f25c76964ea326397238dec469ebe8c47f70e4afe185c941aa528237b1000c0046c5320975ca0e5245e489a3c95870fa18d0a2d4087f000b070b69a04c0ef2a6931c248d201cc41a185a844c087d000b0534020002004705340981de54d2638491a4039880fa1cd0c2d422600161294808d96d320971de50d2438489a3c39873428b5069810fa00160a64040004008d8a6412e3bca1a4870913478730e1f431a145a834c002c2501)
private theorem edge79uCd6c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCd6.value i v k r e g c x D+2*fund+edge79uCd6.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 suffices answer:0≤(73)*i+(-116)*v+(8)*k+(86)*r+(19)*e+(8)*w+(-65)*g+(32)*c+(44)*D+(2)*fund by
  simp only[EdgeRate70.value,edge79uCd6,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,73),(1,-116),(2,8),(3,86),(4,19),(5,8),(6,-65),(8,32),(10,44),(12,2)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0xf26930f4c0f52c69ca4c97d49135c8d7e230b2b450b948526b9081ede0831fc08b9e800603a7cce026958982fe583e8f16a343b8a0c6245d871560c5d8217600180f86fe9d04e27f304e4987d222d479b3185a44969089941063021b4e00180e7c53c89c2c668bc934fa45ba8f7763031c44a650a18e210bd8166a00180830e7853a89b2c664bc924fa41ba8e7762d9a8a0c7110994206388336e001808906b214387ccd826497971763c3e8e16a303b890c6205d8615608bf811760018027837a4e8a6cdf994c907f225b472271aacc50fd121fc41211f061862001a109f34009e176503e9316a443b8e1762c55873ca18318225e045d80060b9f64d926812a2808e0b041c00200d382993c29a1cb8a064c71c48d0c50219104180050204c9d2cc86604c32438d246062410a8811c00281125d1b06559d45f129b0e3934bf4cb63d960e35891243fc90153be8f1cb728d1de338a0d7d389243fc8714a3a80060021ce67475c4a6c3edcd06979914731955e3d223efbd2039d7d1edafe287df7a1c52ff61438bc212da940030010cab3a1b7bd69b0e3934bf4cb63d960e35891243fc901cb728d0d7d389153be88243fc8714a3a832eff380060021ac05008087399a1d712980fb72e1a5e5851cc64978f470fbef468e75f4636bf871f7de8414bfd820e2f024b6a5000c00439ccd3e3e94c07db970d2f2c28e6324bc7a387df7a3496d4a2873afa147df7a1052ff60838bc0921bfc003019)
theorem edge79uCd6good (height:h=64) : edge79uCd6.GoodWide6 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edge79uCd6c0 base cur height pos floor price
 ·exact edge79uCd6c1 base cur height pos floor price
 ·exact edge79uCd6c2 base cur height pos floor price
 ·exact edge79uCd6c3 base cur height pos floor price
end
theorem edge79uCd6pay {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (hb:h=64) (hm:(m:ℚ)≤((x 15-2*x 19)/3)) :
 102*db+94*dp≤8*(x 10/2)+86*(uDegree x)+(-89)*(yDegree x)+(-65)*(qDegree x)+73*(x 4+x 5)+(-116)*(x 6)+44*(-64)+108*(((x 15-2*x 19)/3))+32*((x 18-x 19)/2+yDegree x/4)+2*(fund)+8*(qDegree x-x 14+db):=by
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueWide6 edge79uCd6 2 (edge79uCd6good hb)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edge79uCd6] at pay
 have cap:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
 push_cast at cap dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,cap,dh,bcap,refund,hm]
section
def edge79uCeC : EdgeRate70 :=⟨0,70,-70,-44,2,-85,31,135,20,7⟩
private theorem edge79uCeCc0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeC.value i v k r e g c x D+1*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height;omega
 have zero9:=price (by clear * - t13;omega)
 suffices answer:0≤(2)*i+(-85)*v+(70)*r+(-70)*e+(-44)*g+(20)*c+(7)*x+(31)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeC,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,2),(1,-85),(3,70),(4,-70),(6,-44),(8,20),(9,7),(10,31),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x3af9b1815e5cb3952524c328e0f6305a882c2865083d40a200180e3e685c5a944490651a1ec58f5142d43961032833da091022bc00340d1b7cc8b1672638c8865181ec5063122d430af0a5830ca0854810f6001a0081008041c7cd0b8e928194687b164a450b50e8862c2065068d41065021ec00340d011b7cc8b07b2a59c992922194607b142d432214b0619410e1000c014403c1c1000300d8649197150ea4c93912523c518194507b102d42129045812520018008c0772c261ec9167204a470e11a194496203d8716a0d1041940030011815658503a9224e40948e145865125880f61c5a832520494800600a321d4b8b16b2659c89291e4a47065142d4207b02580050323d4b8a07b2659c89291e38470651458916a111061ec0865000c004649497150ea4c93912523c518194516245a84252083d81252001800828f0d96b3059cb0651e58e252305a890f6191a8004828160408001826c38320960ca34b184a450b50e1ec22350659c0024111b0ca645857952ce4d1221946162c7a8916a183d833da0832814400341b0ca6458b3931c644328c2c5863122d430af0a1ec18a904194087b000d0046c3299160f654b3930ca30b164a448b50c8850f60d1a820ca0432800680236194c8b07b2a59c9929221946162c5a8644287b0619408e1000c01404689498160ea5093922524051a194596285a852520c3d8225200180287870302000601b048ebe6c6057972ce5494930ca383d8c16a20b0a19420f50288006038f9a1716a51124194687b163d450b50e5840ca0cf6824408af000d0346df322c59c98e322194607b1418c48b50c2bc2960c3282152043d8006802040201071f342e3a4a0651a1ec5929142d43a218b081941a3504194087b000d034046df322c1eca967264a48865181ec50b50c8852c186504384003005100f0704000c0361cc869d971cb06d3910d791e19ea35f18694527310dd4206dd821460435e4003001180ee584c3d922ce40948e1c23432892c407b0e2d41a2083280060023986465872a1b4e4035e47067a8c7c59a51228c42730edd4186dd810d79000c0145326f4b8b0651ba910c6d1ebe47079184f452bd083d411f5021d40030191ea5c503d932ce44948f1c238328a2c48b5088830f6043280060023990d792e3960da7221af23c33d46be30d28a14625ba840dbb049cc086bc80060020a3c365acc1672c19479638948c16a243d8646a00120a058102000609b0e0c8258328d2c6129142d4387b088d4196700090446c32991615e54b3934488651858b1ea245a860f60cf6820ca051000d06c3299162ce4c71910ca30b1618c48b50c2bc287b062a41065021ec0034011b0ca64583d952ce4c328c2c5929122d4322143d8346a0832810ca001a008d865322c1eca967264a488651858b16a1910a1ec186502384003005011cd06bc981cb86d3920d792019ea39f1a69458a314dd4286dd834e60835e40030050f0e0604000c036091d)
private theorem edge79uCeCc1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeC.value i v k r e g c x D+1*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 have gi:=act hg
 suffices answer:0≤(2)*i+(-85)*v+(70)*r+(65)*e+(-44)*g+(20)*c+(7)*x+(31)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeC,if_pos hg]
  linarith only[answer]
 have t24:=cur.t24
 have t2:=base.t2
 have t7:=base.t7
 have t9:=base.t9
 have t10:=base.t10
 have t11:=base.t11
 have t14:=cur.t14
 by_contra! hn
 have bad:0≤-1-((2)*i+(-85)*v+(70)*r+(65)*e+(-44)*g+(20)*c+(7)*x+(31)*D+(1)*fund):=by clear * - hn;omega
 linarith only[t24,t2,t7,t9,t10,t11,t13,t14,height,pos,floor,bad]
private theorem edge79uCeCc2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeC.value i v k r e g c x D+1*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 have gi:=act hg
 suffices answer:0≤(2)*i+(-85)*v+(70)*r+(65)*e+(-44)*g+(20)*c+(7)*x+(31)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeC,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2g base cur (_LTe.hEqH height) pos floor gi (1,[(0,2),(1,-85),(3,70),(4,65),(6,-44),(8,20),(9,7),(10,31),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x6c3899180da585a930ca30b163fc38af0c1ec10ab000a07361a4e647309ecb1ab262ac71e71a69460a316abc3aa90c4e41a730479c0034011c44d0c8258329225244b1859c38650c1ec086d000a013a6f4d8268f302fca93924c8d3de207c846408ad000a053602000200413a69b04d1e605f952724991a7bc40ad0e3e423200141294808270de9a04c9e5c5f94272459187bc38f906c8115a00140a68040004008270d340993cb8bf284e48b230f78715a187c836400282501)
private theorem edge79uCeCc3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeC.value i v k r e g c x D+1*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 have gi:=act hg
 suffices answer:0≤(2)*i+(-85)*v+(70)*r+(65)*e+(-44)*g+(20)*c+(7)*x+(31)*D+(1)*fund by
  simp only[EdgeRate70.value,edge79uCeC,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3g base cur (_LTe.hEqH height) pos floor gi (1,[(0,2),(1,-85),(3,70),(4,65),(6,-44),(8,20),(9,7),(10,31),(12,1)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x6cf322e3ccb0a3284920c23551858b0f628d0a1842079046800683acece0d025c70942c687b184a45967101943a35021b4002c1d74e6c68549804ab240588f2c687b181cc40650e2c43075043d400341d236768880b39b2c987b244a488651a8ac306d085ac0a35000b194259c0cd8e645872048f0c602203068800501b3615106d8a014f9672a4f49875247d48a3f1e1a7239fd8b5621c328431e30afec13eb000e0408859da01e04d96443d902523c328b4561036822ce051a80058c9f2cd066472e281931c712343140864400280d9b008fba73a382a4d025d9242c48963c3d8e0e6283289162203a841ea001a0c8f1a738362a4c82599222c480651e58e0f634568a0e62458870ea001a009a78d49c34db35321bc8b75209f478ed1c5b453750e8fc28e10619ea05f680068023ce9ce0d8a9320966488b12058e0f63439890ca2058870ea0c7a800680ac9b0cc0a584031e38a24486181048813400281120e1b008a5361bfa6452981ce12c694a4877c468b9e8c7ea2cbe871df1082fee0837812575000c004529b4fa532294c0e709634a5243be235fa8b2575142e7a1477c420bfb820de0472f4003019)
theorem edge79uCeCgood (height:h=8) : edge79uCeC.GoodG9 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edge79uCeCc0 base cur act height pos floor price
 ·exact edge79uCeCc1 base cur act height pos floor price
 ·exact edge79uCeCc2 base cur act height pos floor price
 ·exact edge79uCeCc3 base cur act height pos floor price
end
theorem edge79uCeCpay {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (hb:h=8) {limit79:ℚ} (hm:(m:ℚ)≤limit79) :
 70*db+70*dp≤70*(uDegree x)+(-70)*(yDegree x)+(-44)*(qDegree x)+2*(x 4+x 5)+(-85)*(x 6)+31*(-8)+135*(limit79)+20*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8)+1*(fund):=by
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueG9 edge79uCeC 1 (edge79uCeCgood hb)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edge79uCeC] at pay
 have cap:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 push_cast at cap dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,cap,dh,bcap,refund,hm]
section
def edge79uCeE : EdgeRate70 :=⟨0,216,-216,-133,2,-268,89,434,66,14⟩
private theorem edge79uCeEc0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeE.value i v k r e g c x D+3*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height;omega
 have zero9:=price (by clear * - t13;omega)
 suffices answer:0≤(2)*i+(-268)*v+(216)*r+(-216)*e+(-133)*g+(66)*c+(14)*x+(89)*D+(3)*fund by
  simp only[EdgeRate70.value,edge79uCeE,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,2),(1,-268),(3,216),(4,-216),(6,-133),(8,66),(9,14),(10,89),(12,3)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x1c0e66832e894b061a946da48908d2de2d13876420f506bc40879000c06c39990cb2a9263d48921185bc52751289c30790ac831ea0833b409a9000d044403c1c1000300d86575970ca97726dd48b6d1ea8c24228b78844e11b682640b6d000c00460b9960c99a924186a41b68e4ea34908964416f0e89c1879043d4003001183f6583285dc937520db472a2c908964416f0e89c1b6d02db4003005191da5c32a5dc9b7522db47b6d1ca8c2422913842de059000b06572970ca1a926186a45b68f4ea38908a644a27081e4196f023d4003001196da5c32a5dc9b7522db47aa30908a644a2708db4116f02db4003001051e0cd861c980c352c4847b239b68c44e24b7860ebd00090502c081000304d87033209624235918db452270e5bc2075e830c350009044687a980ca9a928186a487a902422d9149d442270a1e4216f0419da047a800680234db4c0658bb946ea49b69054692116c8a44e15b6832de09b6800600a1e1c0c08001806c12381ccd065d12960c3528db491211a5bc5a270ec841ea0d78810f200180d873321965524c7a9124230b78a4ea2513860f2159063d41067681352001a0888078382000601b0e64798cbb6589694892768f1f351a3a4606988a0ef7102cde1096e411290249da0018008c1732c1933524830d4836d1c9d4692112c882de1d13830f2087a800600239815f32cd9525a52049da387cd460e9161a622494880ef70e2cde0c96e409276800600a3c4cb35e9715659159415f3e911c3de8f1463c8e2d2918efca283e9421158d410692c408e5a8006032b94b8650d4930c3522db47a751c4845322513840f20cb7811ea0018008e6493b4bb6589694892768f1f351a3a4606988a2522459bc212dc820ef70249da001800828f066c30e4c061a962423d91cdb46227125bc3075e8004828160408001826c3819904b1211ac8c6da2913872de103af41861a8004822343d4c0654d4940c35243d4812116c8a4ea2113850f210b7820ced023d40034011cd1276986cb92d29224ed203e6a38748d0d31164a450b378525b9061dee0893b40030050f0e0604000c036091d)
private theorem edge79uCeEc1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeE.value i v k r e g c x D+3*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 have gi:=act hg
 suffices answer:0≤(2)*i+(-268)*v+(216)*r+(218)*e+(-133)*g+(66)*c+(14)*x+(89)*D+(3)*fund by
  simp only[EdgeRate70.value,edge79uCeE,if_pos hg]
  linarith only[answer]
 have t24:=cur.t24
 have t2:=base.t2
 have t7:=base.t7
 have t9:=base.t9
 have t10:=base.t10
 have t11:=base.t11
 have t14:=cur.t14
 by_contra! hn
 have bad:0≤-1-((2)*i+(-268)*v+(216)*r+(218)*e+(-133)*g+(66)*c+(14)*x+(89)*D+(3)*fund):=by clear * - hn;omega
 linarith only[t24,t2,t7,t9,t10,t11,t13,t14,height,pos,floor,bad]
private theorem edge79uCeEc2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeE.value i v k r e g c x D+3*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 have gi:=act hg
 suffices answer:0≤(2)*i+(-268)*v+(216)*r+(218)*e+(-133)*g+(66)*c+(14)*x+(89)*D+(3)*fund by
  simp only[EdgeRate70.value,edge79uCeE,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2g base cur (_LTe.hEqH height) pos floor gi (1,[(0,2),(1,-268),(3,216),(4,218),(6,-133),(8,66),(9,14),(10,89),(12,3)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0xd939321982c259129324231916d843a2d0c5bc11fb000a07363ffe65b3028de5831ac99fb1c1bee3434c461291628f21c52bc33f9061dee0837dc0034011e674f49b3ee68729945292acf480e788d1ca7c887ce90e1a62304fb7e0471e5a00160e826c3340976da4991adc441210e5bc11230238400280504e86be9b24d0a7308bcabf9241d46871d885c2105a8144a00140a6c04000400827893629cca2f2c1d47071d8944a21708516a05fc800483c19b2d664fd9364722312484416f0a1a40a2f000901494a4041381afa6893229cba2f28fe48875181c761d708316a05128005029a01000100209d24d0a7308bca8751a1c762112875c2105a817f200120e8668b5983f64991a88c41210e5bc2069028bc0024052501)
private theorem edge79uCeEc3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edge79uCeE.value i v k r e g c x D+3*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height;omega
 have gi:=act hg
 suffices answer:0≤(2)*i+(-268)*v+(216)*r+(218)*e+(-133)*g+(66)*c+(14)*x+(89)*D+(3)*fund by
  simp only[EdgeRate70.value,edge79uCeE,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3g base cur (_LTe.hEqH height) pos floor gi (1,[(0,2),(1,-268),(3,216),(4,218),(6,-133),(8,66),(9,14),(10,89),(12,3)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x66cff993cb8ab59635e49b88d45630588b0c33143ec2b7108cbc106f024b400341e15b73a19b04c2a92ac8e2de35b68c0c35124844075e8224600160e79db8ce366c5784caa59b691162d204a47077b8d0f3d121a622058b43875e831eff000d06473a6b766db342bc26152adb480b168f0d311c4a46877b8c15eb121e7a2058b43075e80068023a19a37a61d282a481e11e48473234388b2f624f2883c2189a821ca04b7800700239d76e336d9a15e130a956da4058b479291a1dee303cf44069887162d0c1d7a087bfc0034050cf825c11c08d0a061428100820200caf3e19d04d1b5244848b240b78f2c630da8936a15b88336a0430d4003401220caf4219f0c35344849b248b7912c638da8b36a1db8850c39046d409b5000d03460920c0438302810a04100080b48aa768833a14727072971c392c684a0add932fe91e1e723870e468bb88915e1064a56001a0c86841322a0900478604010a00100b8d847973ec9a24c82504c11a1406380040590a5cf1a641262408c09021c09200100811682873c6b7671b362bc26552cdb488b16900d311e4a47077b8d15eb141e7a2458b43875e800680209e342709369f4cb645529044a3c3a8e1f22952873d6143c830c6502b840034011cf3b719c6cd8af09954b36d222c5a40948e0ef71a1e7a2434c440b16870ebd063dfe001a02b26c330296100c78e289121860412204d000a04485e6c0219b44a64f30dd4b077a9274235948c1622c3f877421197821c08619800600219b1c67327986ea583bd493a11a2c4586198a65215d08465e08702eac003019)
theorem edge79uCeEgood (height:h=16) : edge79uCeE.GoodG9 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edge79uCeEc0 base cur act height pos floor price
 ·exact edge79uCeEc1 base cur act height pos floor price
 ·exact edge79uCeEc2 base cur act height pos floor price
 ·exact edge79uCeEc3 base cur act height pos floor price
end
theorem edge79uCeEpay {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (hb:h=16) {limit79:ℚ} (hm:(m:ℚ)≤limit79) :
 216*db+216*dp≤216*(uDegree x)+(-216)*(yDegree x)+(-133)*(qDegree x)+2*(x 4+x 5)+(-268)*(x 6)+89*(-16)+434*(limit79)+66*((x 18-x 19)/2+yDegree x/4)+14*((6*(x 18-x 19)+yDegree x)/8)+3*(fund):=by
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueG9 edge79uCeE 3 (edge79uCeEgood hb)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edge79uCeE] at pay
 have cap:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 push_cast at cap dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,cap,dh,bcap,refund,hm]
section
def tallRate79 : EdgeRate70 :=⟨12,77,-89,-66,2,-2,44,0,33,0⟩
private theorem tallHeight79 (lo:256≤h) :
 _LTe.eF (_LTe.E i v k r e w g a c x D h fund 0) (_LTe.L (256,[(11,-1)])):=by
 simp only[_LTe.L,_LTe.eF,_LTe.eR,_LTe.eL,_LTe.E]
 omega
private theorem tallCase790 (base:EdgeCore70 i v k r e w g a c x D h)
 (cur:EdgeCase070 i v k r e w g a c x D h)
 (lo:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
 0≤tallRate79.value i v k r e g c x D+3*fund+tallRate79.k*w:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 lo;omega
 suffices answer:0≤(2)*i+(-2)*v+(12)*k+(77)*r+(-89)*e+(12)*w+(-66)*g+(33)*c+(44)*D+(3)*fund by
  simp only[EdgeRate70.value,tallRate79,if_neg hg]
  linarith only[answer]
 have zero9:=price (by clear * - t13;omega)
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (tallHeight79 lo) pos floor zero9 (1,[(0,2),(1,-2),(2,12),(3,77),(4,-89),(5,12),(6,-66),(8,33),(10,44),(12,3)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x170ea58326a948aa9205bc70771a1fc48b50e4841879044b4002c1e660f9ccbab72c2951d24434c463dd187ce629529443e74840c77d810d31180058301fcb8658b3922d644b78f2de343f8a16a20908426e04b7800582a023cceab73629a1d25834c4651d227ce63df3a44aa52861725081a623020a0703340970fe38b78b242205a85541ae1020800481a24221208001806c324b4c0655529355248b7900ee3c3f8b242143c8416a089680058023ccc863becc2b72e2961d24834c4641d1a7ce62df3a42aa52820d311810c77d800580209d24d8c2e128224847a25125b430614348457a04140e066812e1fc716f1648440b50aa835c204100090344844241000300d86496980caaa526aa4916f201dc787f164842879082d4112d000b004649b980cb967265ac916f205bc707f1648428b5045bc0937000b0045404595a950c92a520aa4796f1a1dc607f102d43121041e4092d000b00479973e732cadca8a5074900d3118e7459f398954a50ef9d20c31df60434c4600160b87f2c1952ce44b5902de38b78c0fe245a872420c9b812de00160c808f338adcd0a6474950d311937481f398e7ce910a94a185c94206988c08281b0cc82583f8d2de28908716a15506b8408200120888880402000601b0c12d2e19454a4954912de3c3b8e0fe2890840f20c5a8225a0016008f33018efb2eadcb0a5474910d3118f7461f398a7ce908a94a0834c460431df600160282709342eb849881211c894416d0c1850d2115e810503619904b07f1a5bc51210e2d42aa0d70810400241111100804000c0361825a5c328a9492a9225bc78771c1fc5121081e418b5044b4002c011826e5c32c59c916b225bc796f1a1fc5121082d4116f024dc002c051909)
private theorem tallCase791 (base:EdgeCore70 i v k r e w g a c x D h)
 (cur:EdgeCase170 i v k r e w g a c x D h)
 (lo:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
 0≤tallRate79.value i v k r e g c x D+3*fund+tallRate79.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 lo;omega
 suffices answer:0≤(2)*i+(-2)*v+(12)*k+(77)*r+(-89)*e+(12)*w+(-66)*g+(33)*c+(44)*D+(3)*fund by
  simp only[EdgeRate70.value,tallRate79,if_pos hg]
  linarith only[answer]
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 have t24:=cur.t24
 have t25:=cur.t25
 clear * - t0 t1 t2 t3 t4 t6 t9 t11 t13 t24 t25 lo pos floor
 omega
private theorem tallCase792 (base:EdgeCore70 i v k r e w g a c x D h)
 (cur:EdgeCase270 i v k r e w g a c x D h)
 (lo:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
 0≤tallRate79.value i v k r e g c x D+3*fund+tallRate79.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 lo;omega
 suffices answer:0≤(2)*i+(-2)*v+(12)*k+(77)*r+(-89)*e+(12)*w+(-66)*g+(33)*c+(44)*D+(3)*fund by
  simp only[EdgeRate70.value,tallRate79,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (tallHeight79 lo) pos floor (1,[(0,2),(1,-2),(2,12),(3,77),(4,-89),(5,12),(6,-66),(8,33),(10,44),(12,3)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0xc826032e59ca16b265bc887f184943aa105a8216e00140c8bb301973565093932de44f1c1cc687f181f43920c5a820e60018008f338adcd0a6474960d311947489f398817250ea94a0cf9cc086988c00281c0cd0260b78c0fe2150e2d41ae1041fc0820012028e16d3619a15a5c58962de505b935438b50a9810fe00140a6c040004008e8b73819b2ce60b5972de543f895440b50c98116e00140f33cadce0a6c74980d311967499f398a1725122c5e095294086988c00281e0ce0268b78e0fe29512b84226085a810400240509252912110904000c036011a2da643302b4a8b1285bc90b722a8516a0d3021fc002814c8080008011b16e6833259cb16b2a5bc987f0ea8616a113022dc00281e6795b9c14d8e9301a6232ce933e73142e4a2458bc22a52830d311800503c19c04d16f1c1fc52a253082d41ae1020800480a2a281808001806c2ace9bf3629a1725dbaec687d145856243f944075b8336e5042f408775e4002c15140c04000c036196092501)
private theorem tallCase793 (base:EdgeCore70 i v k r e w g a c x D h)
 (cur:EdgeCase370 i v k r e w g a c x D h)
 (lo:256≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
 0≤tallRate79.value i v k r e g c x D+3*fund+tallRate79.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 lo;omega
 suffices answer:0≤(2)*i+(-2)*v+(12)*k+(77)*r+(-89)*e+(12)*w+(-66)*g+(33)*c+(44)*D+(3)*fund by
  simp only[EdgeRate70.value,tallRate79,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (tallHeight79 lo) pos floor (1,[(0,2),(1,-2),(2,12),(3,77),(4,-89),(5,12),(6,-66),(8,33),(10,44),(12,3)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x7d32ddda61f2e4ecb065adca065edc99e96912fad1a5bfa2891f4297d6840fb5023fda00180e64930d97157328ffc9877b912de3830cc6aa718dd453350e186610f480060027990d3d301ccb8afb940eeb262d6644748e0f2f1a195e30b2870f2f083cc0871a80060027992eed301ccb8afb940eeb262d6644748e0f2f1a1c6a2832bc28797841e60437dc003019)
theorem tallGood79 (lo:256≤h) : tallRate79.GoodWide6 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact tallCase790 base cur lo pos floor price
 ·exact tallCase791 base cur lo pos floor price
 ·exact tallCase792 base cur lo pos floor price
 ·exact tallCase793 base cur lo pos floor price
end
private theorem edgeRate78s1435c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate78s1435.value i v k r e g c x D+5*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 suffices answer:0≤4*k+242*r-235*e-152*g+289*i-300*v+102*D+76*c+20*x+5*fund by
  simp only[EdgeRate70.value,edgeRate78s1435,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0 base cur (_LTe.hEqH height) pos floor (1,[(0,289),(1,-300),(2,4),(3,242),(4,-235),(6,-152),(8,76),(9,20),(10,102),(12,5)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.s 0x4c43585484165d201029420c11a0461c2446180107acb3408c380994188030a244a052841820488c3400128001409261648a40b59750930521018114686656230b245205acba8498290814000a0870c08490cb00190101310d61521048940a5003046811870911858012302420d040e300a0166805c61c409861205039430c21a1882c21071a02cd140109b430c5881003b0c240a072861840420e3400118059a01728710261848140e50c30868620b0841c68002300426d0a1430014849664059a14628a1840185d23103542cc1c20c6da000acc9093420c4941001400101611061821348c40d50030768518a0831b5800ab30422d06310502005000405443d85c84922d031400c19a106242086960009402cd00b8c388130c240a072861843431058420e34059b68521318a28010261948140e50c3080070841c68002300b3402e50e204c3090281ca18610d0c41610838d000460084da142860029092cc80b3428c514308030ba46206a859838418db400161848c40d59950b3072122820161101800941b6000202c220c3042691881aa0060ed0a31410636b001585d22d031661428c18844a0405443c60024c69800080a887b0b909245a062801833420c48410d2c0011919136))
private theorem edgeRate78s1435c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate78s1435.value i v k r e g c x D+5*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤4*k+242*r-235*e-152*g+289*i-300*v+102*D+279*e+76*c+20*x+5*fund by
  simp only[EdgeRate70.value,edgeRate78s1435,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(4*k+242*r-235*e-152*g+289*i-300*v+102*D+279*e+76*c+20*x+5*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t6,t9]
private theorem edgeRate78s1435c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate78s1435.value i v k r e g c x D+5*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤4*k+242*r-235*e-152*g+289*i-300*v+102*D+279*e+76*c+20*x+5*fund by
  simp only[EdgeRate70.value,edgeRate78s1435,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,289),(1,-300),(2,4),(3,242),(4,44),(6,-152),(8,76),(9,20),(10,102),(12,5)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x5c254a41668c2460186523482101d41050c19c58802e12ab3461271e50020ac3291a41081ca0638480e3040101709529059a18261948d20840e5003011430671620080b84a9482cd0c130ca46980104203a820a18338b1004058250a3d664605861230c0081d01940c50a19b5885202e12a520b34612300c3291a41081ca042860ce2c401709559a30938f28010561948d20840e5031c24071820080c04b1488c02cdb0d247104a07a809810a1c33ab1064ca1c20006166d86923882503d404c0852219d5880a02b34600022000405c254a40649865235668c0482100140850c19c588b346000220004060258a4460186966d238c0482502140c50e19d58832650e030100c34b3691c602412810a0a2910ceac40925290d)
private theorem edgeRate78s1435c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate78s1435.value i v k r e g c x D+5*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤4*k+242*r-235*e-152*g+289*i-300*v+102*D+279*e+76*c+20*x+5*fund by
  simp only[EdgeRate70.value,edgeRate78s1435,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,289),(1,-300),(2,4),(3,242),(4,44),(6,-152),(8,76),(9,20),(10,102),(12,5)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x71c02c128b3460040ed0231450a21ec3091880ca1636e00e39664c00a1425400c43d85d23081d01942c599b54c3042141259e30b39328a09a00810061c4912185101ca6c340c1187524406c85da18638e09678c34a2840025102d44081c0009c12cf981902b420c794500d84c88a30ea48a05a80103800159e300031002a722b3a602406d0431a510032100224c3691e812a1c3ce0004e4166cc00a1c25c014445865238855021434599d54d3042140f59b30839028709700510061948e21550d1ca6033ac1186923903c25c851a0462ce4166cc28a1c40004543433ae000425c64c060a14445869238808e40c1d03d4007580009c82cd98014384b802888b0ca4710aa042868b33aa9a608321b3639159d30021668118d28800209711261b48f40950e1e70013000450c722610b00224c3691e42c820a1c49d1e6084212e02c404d0031650a720b366140e900366c81eb3661072050e12e00a200c3291c42aa1a394c0675821c81013418c5acd98514388000084b88a800100159b09728539030711161948e21540f5005450eb040100120268318b09728539059b30007480322042241c36)
theorem edgeRate78s1435good (height:h=8) : edgeRate78s1435.Good72 5 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRate78s1435c0 base cur height pos floor
 ·exact edgeRate78s1435c1 base cur height pos floor
 ·exact edgeRate78s1435c2 base cur height pos floor
 ·exact edgeRate78s1435c3 base cur height pos floor
end
theorem edgeFee78s1435 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y)):250*db+246*dp≤4*(x 10/2)+242*uDegree x-235*yDegree x-152*qDegree x+289*(x 4+x 5)-300*x 6+102*(-8)+279*((17408+(yDegree x))/3)+76*((x 18-x 19)/2+yDegree x/4)+20*((6*(x 18-x 19)+yDegree x)/8)+5*fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (row.2.2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 edgeRate78s1435 5 (edgeRate78s1435good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate78s1435] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 push_cast at cap75 dh75 fee
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
end

section
open ucl
section
def edgeRate78s1476 : EdgeRate70 :=⟨0,4086,-4085,-2407,3548,-5000,1606,0,1204,251⟩
private theorem edgeRate78s1476c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeRate78s1476.value i v k r e g c x D+54*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=price (by clear * - t13; omega)
 suffices answer:0≤4086*r-4085*e-2407*g+3548*i-5000*v+1606*D+1204*c+251*x+54*fund by
  simp only[EdgeRate70.value,edgeRate78s1476,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,3548),(1,-5000),(3,4086),(4,-4085),(6,-2407),(8,1204),(9,251),(10,1606),(12,54)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.k 13 1 (.s _h1) (.s _h2)))
private theorem edgeRate78s1476c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeRate78s1476.value i v k r e g c x D+54*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤4086*r-4085*e-2407*g+3548*i-5000*v+1606*D+1204*c+251*x+54*fund by
  simp only[EdgeRate70.value,edgeRate78s1476,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(4086*r-4085*e-2407*g+3548*i-5000*v+1606*D+1204*c+251*x+54*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t4,t9]
private theorem edgeRate78s1476c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeRate78s1476.value i v k r e g c x D+54*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤4086*r-4085*e-2407*g+3548*i-5000*v+1606*D+1204*c+251*x+54*fund by
  simp only[EdgeRate70.value,edgeRate78s1476,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2g base cur (_LTe.hEqH height) pos floor gi (1,[(0,3548),(1,-5000),(3,4086),(4,-4085),(6,-2407),(8,1204),(9,251),(10,1606),(12,54)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x186d239670c2900064c061414850258794030e247ace985a0480c8c028310a84b8fa8039159d30b28010701909761c48f4095052157fe92439f6080242cb3ac3891e820a00602d0631a03212e3eb0005674c0004400080b0da472ce18020400c0c0a8290a04b0f2802561b48e59c30a40021468218c0185050961e580c3891eb3a616812032300a0c42a12e3ea00e45674c2ca0041c06425d87123d025408855ffa490e7d820080c84b9052ceb0e247980a04a803418c68fac00159d30001100020242ab38c3691c600810a02d0431803012c3cb00943566c25805460084da0428c00c010a341058c021661c48f59d30b40050201968418d0811f580c3a920b3c618814034300a0e42c13040a00e49678c30a0042020804d87524102941c8583ca4d103040119559e61d49041150030101a68520e0822058002b3c60002200040485967587123cc01025408065a106342047d6010848689b1088c8340040c0036)
private theorem edgeRate78s1476c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=8) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeRate78s1476.value i v k r e g c x D+54*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤4086*r-4085*e-2407*g+3548*i-5000*v+1606*D+1204*c+251*x+54*fund by
  simp only[EdgeRate70.value,edgeRate78s1476,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3g base cur (_LTe.hEqH height) pos floor gi (1,[(0,3548),(1,-5000),(3,4086),(4,-4085),(6,-2407),(8,1204),(9,251),(10,1606),(12,54)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x84d86523166cc0101942da0462805825071601c72cd18014280b041b0ca46203285909077e951c58842002432c3691cb3a600810a1ad0431812c3cb0025c058851a0c62ca14e41670c001d2010acf9819c994504d00408030ea48a0928810ba6d3642c1187801124567cc3502da1885c638e08a2840025144085c0009c118510b80dacfb0f248a0928004c8794870cf71a42a200426806485da18638a20e4d67cc0029200a90b30e247acf180a04a8700cb418c68400fac00109701621468318b28539059c300074804220402ed0242631412c508b36200c3291a71e60c81ca1809d70071e426d02314b3661250c20012c02a20a000566cc24e3ca1825801044186523503940084d16951d6080212c02a426d0231450871eb366000c90064366c1c36)
theorem edgeRate78s1476good (height:h=8) : edgeRate78s1476.GoodG9 54 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRate78s1476c0 base cur act height pos floor price
 ·exact edgeRate78s1476c1 base cur act height pos floor price
 ·exact edgeRate78s1476c2 base cur act height pos floor price
 ·exact edgeRate78s1476c3 base cur act height pos floor price
end
theorem edgeFee78s1476 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ 18624≤y)):4086*db+4086*dp≤4086*uDegree x-4085*yDegree x-2407*qDegree x+3548*(x 4+x 5)-5000*x 6+1606*(-8)+1204*((x 18-x 19)/2+yDegree x/4)+251*((6*(x 18-x 19)+yDegree x)/8)+54*fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate78s1476 54 (edgeRate78s1476good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate78s1476] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 push_cast at cap75 dh75 fee
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
end


def Q75E572 : EdgeRate70 :=⟨1,5002,-4999,-3079,4509,-6095,2054,10001,1541,377⟩
private theorem Q75E572x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (K:h=16) (l:0≤fund) (M:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨N,p,U,q,L,b,m,f,s,F,O,P,Q⟩:=n
 obtain ⟨E,S,W,A,t,u,B,C,V,G⟩:=o
 have hg:¬0<g:=by clear * - E K;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*0+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 _ft0 (_FY 2 _ff19 _ff20 _ff0)) (_FB 8 (_FY 5 _ff21 (_FR _rbG) _ff40) (_FY 8 _ff5 _ff6 _ff4))) (_FB 17 (_FB 14 (_FY 11 _ff1 _ff10 _ff8) (_FY 14 _ff9 _ff22 _ff2)) (_FB 20 (_FY 17 _ff33 _ff23 _ff11) _ft1))) (_FC 0x6a7ae87c7212cb5b1f5cacf8d05e148c9382472814224fb4a3f093365a782230c0f48010b999007d9d100ff0969e44782838c0001c222762b0c913944b5b2b1ccd78d05e14ea74ec223942202d20002e660a001a9e916e3e3911e5258fae60b96a75e0370a7e18dc204140a7694488f291cdf3f840618607a40085ccc803ece888f219fe12d3c141c60000e1113b1586489916e4479496425948e66bebe87616c3627e1124a110169000173305048) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E.2,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q.1⟩⟩,⟨Q.2,⟨S,U⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨f,⟨l,m⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E572x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbp,_rj,_rt,_ri,_rb,_ra,_rg,_rA,_rn,_rbi,_rQ,_rd,_rc] 0x152f0279f83011 (by decide +kernel) S G A F H N O B P Q K L M
private theorem Q75E572x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (F:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - U C;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have M:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 _ft3 (_FB 8 _ft4 (_FY 8 _ff34 _ff28 (_FR _rbp)))) _ft5) (_FC 0x2ec724b38fb634960206185d259c9ffa4467f1f1c0a9345e0918a03381202c91fe94081067d461f44b01020c020a0e30d96a630ec25d0d8203281ad000e1f94b01018c08280800068066fa30d96a630ec25d0d8203280c9000e1e94080860414040000c) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L.1,⟨L.2,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨b,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E572x3 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (K:0≤fund) (q:8*k-4*w-34-31*i≤fund):0≤Q75E572.value i v k r e g c x D+94*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨N,m,b,Q,s,t,u,E,L,U,F,M,P⟩:=o
 obtain ⟨V,d,O,S,y,C,z,Ua,Ub,Uc,A,G,j,n,f⟩:=p
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0≤(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund by
  simp only[EdgeRate70.value,Q75E572,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have H:1+(1)*k+(5002)*r+(-4999)*e+(-3079)*g+(4509)*i+(-6095)*v+(2054)*D+(10001)*e+(1541)*c+(377)*x+(94)*fund≤0:=by clear * - hn;omega
 exact _fT _E 26 (_FB 13 (_FB 6 _ft6 (_FB 9 (_FY 6 (_FR _rbp) _ff7 _ff14) (_FQ 9 _ff10 _ff4 _ff16 _ff8))) _ft7) (_FC 0xa30cc89b30bc7cb295ea91f5c9ef2b3e324e18d719b854a2ab9a54533ad4031069a4843a5681340dd4f1d8144282ca9f4cda681ba9e3b028650003fd8b462e589a3e58a664b59346081a011780c828003444d1f4e81340dd4f1d8144280014da3d30fc64bf823092a0614aae47d3281eb1ad403146a84218a37f04612540c194160a134c7a4b7cda681ba9e3b02885001fe90763e5d624d18db4170b920618a000d1146fe08c24a8182280006a40b070cc1a50021b0702e1a33023d0b87f48fae36ebe2f0bc6360614a022d11d62b589b388dbaf8bc2f18d81862808) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G.1⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨O,P.1⟩⟩⟩⟩,⟨⟨⟨P.2,⟨Q,S⟩⟩,⟨U,⟨V,b⟩⟩⟩,⟨⟨d,⟨(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) f,j⟩⟩,⟨⟨m,n⟩,⟨q,s⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75E572good (height:h=16):Q75E572.Good72 94 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E572x0 base cur height pos floor
 ·exact Q75E572x1 base cur height pos floor
 ·exact Q75E572x2 base cur height pos floor
 ·exact Q75E572x3 base cur height pos floor

def Q75E614 : EdgeRate70 :=⟨2088,498961,-501043,-308566,455142,-610751,205711,1000001,154284,37515⟩
private theorem Q75E614x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (L:h=16) (d:0≤fund) (O:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=by clear * - C L;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*0+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*0+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 _ft8 (_FB 8 (_FY 5 (_FR _rby) _ff19 _ff5) _ft9)) _ft10) (_FC 0x450b2247cf204fcfe4278540510a040021e3489204c867f3f909e150144283c02340005ccc100006d11f47cf1e6279ad4c2583e14a61010a040021171c7e71f48671e6279ad4c2583e14a61014a0f008d000173304054) ⟨⟨⟨⟨A,B⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P.1,P.2⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨W,d⟩⟩,⟨f,⟨j,m⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E614x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbq,_rj,_rt,_ri,_rb,_ra,_rg,_rA,_rn,_rbi,_rQ,_rd,_rc] 0xa972d55fad83011 (by decide +kernel) S G A F H N O B P Q K L M
private theorem Q75E614x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (F:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - U C;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have M:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 _ft3 (_FB 8 _ft4 (_FY 8 _ff34 _ff28 (_FR _rbq)))) _ft5) (_FC 0x17639259c7db1a4656e560818617496727fe91b67ec7294c191d5b6a60914a03381202c91fe66b72b040833ea30fa232b72b04083008283f3b5bffd3c2540ce860808a06b400387e5195b95820318109010000d00cdf79dadffe9e12a06743040450192001c3ccd6e56080860424040000c) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L.1,⟨L.2,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨b,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E614x3 (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (L:0≤fund) (s:8*k-4*w-34-31*i≤fund):0≤Q75E614.value i v k r e g c x D+9118*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨N,n,V,P,t,u,y,F,G,Q,H,M,O⟩:=p
 obtain ⟨S,W,d,T,z,C,Ua,Ub,Uc,Ud,A,E,l,o,f⟩:=q
 have hg:0<g:=by clear * - S B;omega
 suffices ans:0≤(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund by
  simp only[EdgeRate70.value,Q75E614,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have K:1+(2088)*k+(498961)*r+(-501043)*e+(-308566)*g+(455142)*i+(-610751)*v+(205711)*D+(1000001)*e+(154284)*c+(37515)*x+(9118)*fund≤0:=by clear * - hn;omega
 exact _fT _E 26 (_FB 13 (_FB 6 (_FB 3 (_FY 0 _ff41 _ff40 _ff30) (_FY 3 _ff31 _ff3 _ff14)) (_FB 9 (_FY 6 _ff1 (_FR _rbq) _ff7) (_FQ 9 _ff10 _ff4 _ff8 _ff9))) (_FB 19 (_FB 16 (_FY 13 _ff38 _ff0 _ff13) (_FY 16 _ff12 _ff2 _ff15)) (_FB 22 (_FY 19 _ff16 _ff42 _ff32) (_FQ 22 _ff17 _ff36 _ff6 _ff5)))) (_FC 0x5a74aef207ca1320fcaf71f6c9ef384f7c924b0a80e514407b4004817383c7cb2dbc92b283cae3adcac0850cf080240b93663e5c0340feb5813c08314263c20091a40bafa681fd6b027810528001fec80f9000903e40b96de49592d64d78a0798b492c08514000440008f9640bc0340feb5813c0831400113ed08d30fc99f33fc7f7297c8cbb690ec22a81fd6d3e5b019273ca41d903e5038a249599fe67d935e039230a0f28a24959c16571935e3e591976d21d84550390502a0e87bc241d91a4b7902ebe9a07f5ac09e0418a0007fb9041d903e2892564d79856493c271985c9039250001100f971492eeb691976d21d8455038e50000295e641f95ee49195be4bbada021030160e1980a579907e57bfe25dd6d0107180086c1c0b868cc08f520012347db30ac927a7e992c2f18d81c72808b480011f2c7db30ac927a7e992c2f18d81c72808) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E.1,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨O.1,O.2⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S⟩⟩,⟨T,⟨V,W⟩⟩⟩,⟨⟨d,⟨(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) f,l⟩⟩,⟨⟨n,o⟩,⟨s,t⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75E614good (height:h=16):Q75E614.Good72 9118 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E614x0 base cur height pos floor
 ·exact Q75E614x1 base cur height pos floor
 ·exact Q75E614x2 base cur height pos floor
 ·exact Q75E614x3 base cur height pos floor

def Q75E651 : EdgeRate70 :=⟨18,8000,-8010,-4853,7283,-9765,3236,10001,2428,592⟩
private theorem Q75E651x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (L:h=16) (d:0≤fund) (O:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=by clear * - C L;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*0+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*0+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 _ft8 (_FB 8 (_FY 5 (_FR _rbz) _ff19 _ff5) _ft9)) _ft10) (_FC 0x450b2247cf204fe8a6e150144281000978d224813219fe8a6e150144283c02340005ccc100006d11f47cf305c84be1a5e120145281000945c71f9c7d219cc17212f86978480518a0f008d000173304054) ⟨⟨⟨⟨A,B⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P.1,P.2⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨W,d⟩⟩,⟨f,⟨j,m⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E651x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbA,_rj,_rt,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc] 0x667197c85f00031 (by decide +kernel) S F A G N O B P H Q K L M
private theorem Q75E651x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=16) (N:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨O,m,Q,n,j,T,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,P,U,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have L:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 (_FP 0 _ff25 _ff40) _ft11) (_FB 8 _ft12 (_FY 8 _ff28 (_FR _rbA) _ff27))) (_FB 17 (_FB 14 (_FY 11 _ff7 _ff4 _ff29) (_FY 14 _ff2 _ff12 _ff11)) (_FB 20 (_FY 17 _ff39 _ff6 _ff13) (_FY 20 _ff0 _ff5 _ff14)))) (_FC 0xcc6453c2a4d990de3ff93ff7110390340b3ec37095d396960da4e652c1409c140b6f78951f4cd072dfee22071c67b48a71ffe15280ca6b0251038c50112001ca4a8ffe38dc440e28c000302d5de2547d3209ee220718618fc95209c7ffb8881c51808900010d00018020287c48a78548271ffca0329ac09440e39406680029f8fd63ffdcdb01b84ac24e0710a394951c4a67b8881c51810d0204400028) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K.1⟩⟩,⟨K.2,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨b,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E651x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (K:0≤fund) (l:8*k-4*w-34-31*i≤fund):0≤Q75E651.value i v k r e g c x D+146*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨U,o,O,p,m,t,u,C,F,V,G,M,N⟩:=q
 obtain ⟨P,b,W,Q,y,A,z,Ua,Ub,Uc,L,E,d,n,S⟩:=s
 have hg:0<g:=by clear * - P B;omega
 suffices ans:0≤(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund by
  simp only[EdgeRate70.value,Q75E651,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have H:1+(18)*k+(8000)*r+(-8010)*e+(-4853)*g+(7283)*i+(-9765)*v+(3236)*D+(10001)*e+(2428)*c+(592)*x+(146)*fund≤0:=by clear * - hn;omega
 exact _fT _E 26 (_FB 13 (_FB 6 (_FB 3 (_FY 0 _ff30 _ff40 _ff3) (_FY 3 _ff31 _ff14 _ff1)) (_FB 9 (_FY 6 (_FR _rbA) _ff7 _ff41) (_FQ 9 _ff10 _ff8 _ff9 _ff2))) (_FB 19 (_FB 16 (_FY 13 _ff13 _ff12 _ff42) (_FY 16 _ff4 _ff0 _ff16)) (_FB 22 (_FY 19 _ff15 _ff32 _ff6) (_FQ 22 _ff5 _ff36 _ff17 _ff38)))) (_FC 0x32a44d8fe662996063ed91fe715926e567db2561596d0ec2851440795fe3f7b6233c937389efdb84e23e39cec1d338660228ac0d8897387c7f32e2c99f54497d111831503125101e3f7b621cc8cf344c81f14486f386ccfb441058ccab621cc933207c99f5f4b8f312f17a6e15d10409e0b24a1203c655b112e3f98fb66279c2e49798971eca0a613b448a3830928202bfc7ef30dc8fb233c7f325bc97330ec86f286c97b26bc1031a3040ca986e583913640f97164cfaa24be888c18a818928207044b9716687970e56faa0087180b070cdc112e687970ff9500430c004360e05c3466000ff6ca986e44b919e3f996063edb235b066178c6c0c49400042bfc7ef6c40f919e3edb22625ed45617f151b84c92800) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E.1,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N.1⟩,⟨N.2,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) S⟩⟩,⟨U,⟨V,W⟩⟩⟩,⟨⟨b,⟨d,l⟩⟩,⟨⟨m,n⟩,⟨o,p⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75E651good (height:h=16):Q75E651.Good72 146 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E651x0 base cur height pos floor
 ·exact Q75E651x1 base cur height pos floor
 ·exact Q75E651x2 base cur height pos floor
 ·exact Q75E651x3 base cur height pos floor

def Q75E210 : EdgeRate70 :=⟨1,8229,-8226,-4957,8959,-9999,3305,10001,2480,577⟩
private theorem Q75E210x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=32) (f:0≤fund) (Q:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,o,T,p,H,j,l,b,q,C,O,V,P⟩:=m
 obtain ⟨B,W,U,A,s,t,L,N,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*0+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*0+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 _ft13 (_FY 2 _ff0 _ff21 (_FR _rbL))) _ft16) _ft18) (_FC 0x881ea8090ee3ed8b1f4f39d84f7546e0f10a1000c0114a5215c8a3d805e13c0dc7e0e0ca0e00c10001733274b9b345c87728020a301a20042e660888000248707490ee5858b1f4f39d84f7546e0f10a0e00c100017331000c) ⟨⟨⟨⟨A,B.2⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P.1,⟨P.2,Q⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨f,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E210x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbM,_rj,_rv,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc] 0x6a00011 (by decide +kernel) S F A G N O B P H Q K L M
private theorem Q75E210x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (P:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,C,Ub,Uc,L⟩:=f
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have M:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _fT _E 22 (_FB 11 (_FB 5 (_FB 2 (_FP 0 _ff25 _ff37) (_FY 2 _ff26 _ff16 _ff3)) (_FB 8 _ft19 (_FY 8 _ff28 _ff27 (_FR _rbM)))) _ft20) (_FC _h3) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K.1⟩⟩,⟨K.2,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,O⟩,⟨P,⟨Q,S⟩⟩⟩,⟨⟨T,⟨U,V⟩⟩,⟨W,⟨b,j⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E210x3 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (G:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E210.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨T,n,U,V,o,p,q,H,K,O,C,M,f⟩:=l
 obtain ⟨W,N,P,Q,s,A,t,u,y,z,E,L,b,j,Ua⟩:=m
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75E210,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(1)*k+(8229)*r+(-8226)*e+(-4957)*g+(8959)*i+(-9999)*v+(3305)*D+(10001)*e+(2480)*c+(577)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _fT _E 25 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff30 _ff37 _ff1) (_FY 3 _ff41 (_FR _rbM) _ff7)) _ft21) _ft22) (_FC 0x7bb89c3247ca7723dc8ff29ec85b2e4e49148e13ca93840a280e9190c883150fc259f843feb42782832830cc6f9319c64ff0967e10ffad09e0a10a0300e50303d2dae31150fc259f843feb4278284280ccc493334bcb2722acbab34ac853349e2fe3b0312302d0c998003fd87a5d394e64e1964653bdf251592076d4661688b818a2800085abc639691ee51598c6691c06e76168838a382882800) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L.1⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S⟩⟩,⟨T,⟨U,V⟩⟩⟩,⟨⟨W,⟨b,f.1⟩⟩,⟨⟨f.2,j⟩,⟨n,o⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75E210good (height:h=32):Q75E210.Good72 144 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E210x0 base cur height pos floor
 ·exact Q75E210x1 base cur height pos floor
 ·exact Q75E210x2 base cur height pos floor
 ·exact Q75E210x3 base cur height pos floor

def Q75E249 : EdgeRate70 :=⟨0,82344,-82344,-48957,97943,-100000,32638,0,24479,5692⟩
private theorem Q75E249x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (H:h=32) (f:0≤fund) (N:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,p,P,q,K,j,m,l,s,E,O,Q,S⟩:=n
 obtain ⟨C,U,V,A,t,u,B,M,T,G⟩:=o
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 _ft0 (_FY 2 _ff20 _ff0 (_FR _r4))) (_FB 8 (_FY 5 _ff21 _ff37 _ff5) (_FY 8 _ff4 _ff19 _ff6))) (_FB 17 (_FB 14 (_FY 11 _ff1 _ff2 _ff10) (_FY 14 _ff8 _ff9 (_FO (_FR _rL) (_FO (_FR _rz) _FS)))) (_FB 20 (_FY 17 _ff22 _ff23 _ff7) (_FY 20 _ff11 _ff3 _ff24)))) (_FC 0x24a6682b5481b253f390106180002d4e15a5c3daa40d929e020c300002010a64821ffc59253f390106180001012577410ffe2c929e020a30000203620002e6609099a22daad6e72020a300005af2245b970f6ab5a020a300002010a6488a3ff908ed6e72020c3000020242ee88a3ff908ed680828c000080d88000b9984853f950604843048796922dc937213c59253c041c6090f33a3ff96b63eb929f63b370a8083147891223cb731f5c58fe1c7238564b8d0c1831424028034a467484f211cc5b253c04186101233a5ad929e413d8ecdc2a020a5080034a467488f1facc5b253c041861012116e44796e649b914671dd82529616e1c7238547284012014) ⟨⟨⟨⟨A,B⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨S.1,⟨S.2,(Or.imp id (Or.imp id (fun _=>trivial))) T⟩⟩⟩,⟨⟨U,⟨V,f⟩⟩,⟨j,⟨l,m⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E249x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (S:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 obtain ⟨G,T,H,U,K,V,W,L,b,M,N,O,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,P,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have Q:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_r4,_rj,_rv,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rd,_rc] 0x17bc9fb7449c33c8cf1fb1d9b82861 (by decide +kernel) Q F A G N O B H P K L M
private theorem Q75E249x2 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (C:h=32) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨K,s,U,t,E,W,u,T,p,m,F,y,N⟩:=n
 obtain ⟨f,V,L,O,A,z,Ua,Ub,Uc,Ud,Ue,q,P,B,G,Uf,Ug,M⟩:=o
 have hg:0<g:=by clear * - f C;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have H:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 exact _fT _E 24 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff25 _ff39 _ff37) (_FY 3 _ff5 _ff1 _ff26)) (_FB 9 (_FY 6 (_FR _r4) _ff4 _ff16) (_FY 9 _ff27 _ff8 _ff9))) (_FB 18 (_FB 15 (_FY 12 _ff12 _ff29 _ff7) (_FY 15 _ff6 _ff3 _ff2)) (_FB 21 (_FY 18 _ff15 _ff11 _ff13) (_FY 21 _ff0 _ff14 _ff28)))) (_FC 0x13102e57b945e4a38ffe4e596b63b370810326205caf728bc9cb309c9471ffcb5c229a385e62aa8e1024a09055f235c85b205d61a7644d90be03103261f5c8d72c1c8bf1ffcc6b2d6c766e1020608c4000604563218c55f235c85f216c8175803103008000400f88010c1991d79e90b64839a7644d90be43780c40c9b3d2c1c8bf201c7ff2d6c766e101c608c40002c4000801407b400060cc244c46bd1a40b900e3ff96b63b37080e3045a0003022b190c647591ae42f90b6635ac0188181f100218330100b10501ed000183300024) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨M,⟨N.1,N.2⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,f⟩⟩,⟨m,⟨p,q.2⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E249x3 (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (H:0≤fund) (W:8*k-4*w-34-31*i≤fund):0≤Q75E249.value i v k r e g c x D+1423*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨O,l,m,n,C,o,p,S,K,P,E,M,d⟩:=f
 obtain ⟨Q,q,s,T,t,A,u,y,z,Ua,L,F,U,V,N⟩:=j
 have hg:0<g:=by clear * - Q B;omega
 suffices ans:0≤(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund by
  simp only[EdgeRate70.value,Q75E249,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(82344)*r+(-82344)*e+(-48957)*g+(97943)*i+(-100000)*v+(32638)*D+(24479)*c+(5692)*x+(1423)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 (_FP 0 _ff30 _ff37) (_FY 2 _ff5 _ff1 _ff31)) (_FB 8 (_FY 5 (_FR _r4) _ff7 _ff14) (_FY 8 _ff48 _ff10 _ff42))) (_FB 17 (_FB 14 (_FY 11 _ff4 _ff0 _ff13) (_FY 14 _ff3 _ff12 _ff32)) (_FB 20 (_FY 17 _ff36 _ff6 _ff8) (_FY 20 _ff9 _ff17 _ff2)))) (_FC 0x2812afb880b217ca57c14d3f242f2063b0945eda1844928d5226ce4b202fe176e6a1ddb41a74707103101e4ad8adfb88d3202c8bb201c8532ecce478f6e2383efce3b071651abbbe12fe41b9c8776950f7e96470710302d0b999abb88d3f83e7950e627f67f4961289ae46be0e1ca080d529cc8fb202fe36397958440518a080d529ccb07226c8d31f4ee92a1fb3fa4b0944d7235f07105040140003fd9aa5399017f1b1cbcac22028c5001d056fdc4058fa6d8e5e561101462800) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F.1⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨(Or.imp id (Or.imp id (Or.imp id (fun _=>trivial)))) L,⟨M,(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,d.1⟩⟩,⟨d.2,⟨l,m⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75E249good (height:h=32):Q75E249.Good72 1423 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E249x0 base cur height pos floor
 ·exact Q75E249x1 base cur height pos floor
 ·exact Q75E249x2 base cur height pos floor
 ·exact Q75E249x3 base cur height pos floor

def Q75E290 : EdgeRate70 :=⟨1,8215,-8212,-4949,7502,-9999,3300,10001,2476,563⟩
private theorem Q75E290x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (H:h=64) (j:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,o,T,p,E,b,l,d,q,F,O,U,P⟩:=m
 obtain ⟨C,V,Q,A,s,t,W,M,N,B⟩:=n
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 (_FP 0 _ff18 _ff21) (_FY 2 _ff20 _ff5 _ff0)) (_FB 8 (_FY 5 (_FR _rbX) (_FR _rH) _ff4) (_FY 8 _ff19 _ff33 _ff1))) (_FB 17 (_FB 14 (_FY 11 _ff8 _ff9 _ff23) (_FY 14 _ff6 _ff2 _ff10)) (_FB 20 (_FY 17 _ff22 _ff35 _ff11) _ft1))) (_FC 0x44a5dd91ae4af90b6da80a38c40199de2ef91ae4af904649d8fd6d294014a1880389495f24fc823223c7eb6940520612080333bc5df235c95f208cbbf211da5280294309040182a4af904643d908ed280a38c240000b68000b99800549cf1f9c85b6d405186200c151f9c8235e4847273c85b0148180005b40005ccc2029fccdb020218200548fb9f484769405146080154d4823236c7e3242f4e178534c4e0e18a89749208ca4b1f8c99e805e1401462834010893218f414d4d9266c8af0247181f50021733d17411f9c8073648af2a2c141c600012909086305535236c947242f4e178534c4e0e18a09016d0001733218f41d24873291ce4f364051c607d40085ccf45d07491facd922bc1418600012909086389749292c947267a0178500518a09016d00017330d004) ⟨⟨⟨⟨A,B⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P.1,⟨P.2,Q⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨d,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E290x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbv,_rj,_rH,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc] 0x6a00011 (by decide +kernel) S F A G N O B P H Q K L M
private theorem Q75E290x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=64) (N:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have L:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 (_FP 0 _ff25 (_FR _rH)) _ft11) (_FB 8 _ft12 (_FY 8 _ff28 (_FR _rbv) _ff27))) _ft23) (_FC 0x7cc0bafe0fc21db576a60cd467d5305027050056bda4e98f8fe6e989c200388501120001520003003a8a6f89d1d8433f71a783012808900005500018020287c49d3149f4c4e1001c3280cd00006100028) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K.1⟩⟩,⟨K.2,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨b,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E290x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (B:h=64) (L:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75E290.value i v k r e g c x D+141*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨f,m,N,p,n,t,u,E,F,U,H,M,Q⟩:=q
 obtain ⟨O,P,W,S,y,C,z,Ua,Ub,Uc,A,G,b,d,Ud⟩:=s
 have hg:0<g:=by clear * - O B;omega
 suffices ans:0≤(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund by
  simp only[EdgeRate70.value,Q75E290,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have K:1+(1)*k+(8215)*r+(-8212)*e+(-4949)*g+(7502)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(563)*x+(141)*fund≤0:=by clear * - hn;omega
 exact _fT _E 25 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff41 (_FR _rH) _ff30) (_FY 3 _ff3 _ff14 _ff31)) (_FB 9 (_FY 6 _ff1 (_FR _rbv) _ff7) (_FY 9 _ff10 _ff2 _ff13))) (_FB 18 (_FB 15 (_FY 12 _ff15 _ff8 _ff9) (_FY 15 _ff12 _ff6 _ff0)) (_FB 21 (_FY 18 _ff16 _ff32 _ff36) (_FQ 21 _ff4 _ff17 _ff5 _ff38)))) (_FC 0x38a747f3295cd4b1f5c9ef394c8d3353e0cc6e138c93840a2880f686898fa65e19a9649bcc254995c6019433868499ce24b5d5a415c06c5298323aa14b050e509006e8003fd95fe2ab8fe65e190fe52f922e69b94064d1cd80dc293170396500013799c496bab482b80d8a530647542960a18a00080fde487f260c8d325bc91725ac9a32a3e6ae6e0fce0ac06514e084320fca3728cc8abeb4031c60b219330374001fedc0aae4218fe64c192de3eb9456501d991985231b0394500013791f4ca3322afadab7d8f81c7180070421907e51b9156673f5a018e30010d83b8210c83f28cc8abeb4bc700c718008685c2d064cc08f457f8aae4218fe65e18fae5159406415c052761488fca3830a2808b5bc8fa65e18fae5159406415c052761488fca383082808) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G.1⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q.1,Q.2⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨W,⟨b,d⟩⟩,⟨⟨f,m⟩,⟨n,p⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75E290good (height:h=64):Q75E290.Good72 141 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E290x0 base cur height pos floor
 ·exact Q75E290x1 base cur height pos floor
 ·exact Q75E290x2 base cur height pos floor
 ·exact Q75E290x3 base cur height pos floor

def Q75E850 : EdgeRate70 :=⟨1,8158,-8155,-4904,10002,-9900,3270,10001,2453,552⟩
private theorem Q75E850x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (L:h=128) (b:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,n,Q,o,C,U,j,V,p,F,N,d,P⟩:=l
 obtain ⟨E,f,O,A,q,s,t,S,K,B⟩:=m
 have hg:¬0<g:=by clear * - E L;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*0+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*0+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 exact _fT _E 22 (_FB 11 (_FB 5 _ft24 (_FB 8 (_FY 5 (_FR _rb2) _ff33 _ff43) (_FY 8 _ff4 _ff1 _ff23))) _ft25) (_FC 0x740fd147c98b1f8ebdb778ec233be660d10a0a00400c404d218c51f275ebdb778ec233be660d10a0600d500016330a004) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E.2,F⟩⟩⟩,⟨⟨G,⟨K,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P.1,P.2⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,b⟩⟩,⟨d,⟨f,j⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E850x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbr,_rj,_rI,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc] 0x6a00011 (by decide +kernel) S F A G N O B P H Q K L M
private theorem Q75E850x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=128) (P:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,C,Ub,Uc,L⟩:=f
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have M:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 exact _fT _E 22 (_FB 11 (_FB 5 (_FB 2 (_FP 0 _ff25 _ff43) (_FY 2 _ff26 _ff16 _ff3)) (_FB 8 _ft19 (_FY 8 _ff28 _ff27 (_FR _rbr)))) _ft20) (_FC (_x0 (_xR _h3 71 785 0x19) 0 0x1c10bece41a8ae6799cb793d14daa544c7dbba66957bd7d653ca4c7f1a896e1c8046cc80307178f40856eccdada10ec18ab4c85f4303f459c278506292d9a34f3a573a8e2f25056ebdaeaeb5cc1e27)) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K.1⟩⟩,⟨K.2,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,O⟩,⟨P,⟨Q,S⟩⟩⟩,⟨⟨T,⟨U,V⟩⟩,⟨W,⟨b,j⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E850x3 (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (B:h=128) (L:0≤fund) (b:8*k-4*w-34-31*i≤fund):0≤Q75E850.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨S,l,m,s,n,t,u,F,G,T,H,M,N⟩:=p
 obtain ⟨P,Q,y,U,z,A,Ua,Ub,Uc,Ud,C,E,d,j,f⟩:=q
 have hg:0<g:=by clear * - P B;omega
 suffices ans:0≤(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E850,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have K:1+(1)*k+(8158)*r+(-8155)*e+(-4904)*g+(10002)*i+(-9900)*v+(3270)*D+(10001)*e+(2453)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 exact _fT _E 24 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff30 _ff43 _ff48) (_FY 3 _ff31 _ff3 _ff14)) (_FB 9 (_FY 6 _ff1 (_FR _rbr) _ff7) (_FY 9 _ff10 _ff8 _ff9))) (_FB 18 (_FB 15 (_FY 12 _ff13 _ff15 _ff4) (_FY 15 _ff0 _ff12 _ff6)) (_FB 21 (_FY 18 _ff32 _ff42 _ff36) (_FY 21 _ff17 _ff2 _ff5)))) (_FC 0xb4eaca5098fb647f9ac65e590579686614f5dcec1a494f292c65db95deb2e12a3f97d3b084ca1981072889f68441aca5e79466443aa232c0724679496325ccb03bf6e12a3f97d3b084ca198107284c78488359601196415df45611e6bcec1a31404183721652c0c8dfbf493b26bca9301091808b4807cb28cc887545979197e17039030100291064bf9abe519933ea8041c61661a33794907248c86f237c983b84a8fe5f4ec21328660420a01488325fcd5f221c92354020e30b30c19bc34c9307008cb20aefa2b08f35e760d18a023d48a649831f6cbcb249c82b8464ec291a8747069050116900f964439246a8b2f232fc2e0720602005220c97f221c923545e380838c004342e004320e2d03066000ff644fc8220d651f6cbcb249c82b8464ec291a87470692500011012c63e58fb65e5924e415c23276148d43a383482800) ⟨⟨⟨⟨A,⟨B,(Or.imp id (Or.imp id (Or.imp id (fun _=>trivial)))) C⟩⟩,⟨E.1,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨M,⟨N.1,N.2⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S⟩⟩,⟨T,⟨U,b⟩⟩⟩,⟨⟨d,⟨(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) f,j⟩⟩,⟨l,⟨m,n⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75E850good (height:h=128):Q75E850.Good72 138 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E850x0 base cur height pos floor
 ·exact Q75E850x1 base cur height pos floor
 ·exact Q75E850x2 base cur height pos floor
 ·exact Q75E850x3 base cur height pos floor

def Q75E887 : EdgeRate70 :=⟨1,821298,-821295,-492226,749856,-999999,328152,1,246115,55305⟩
private theorem Q75E887x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=128) (j:0≤fund) (P:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*0+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*0+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 _ft13 (_FY 2 _ff0 _ff21 (_FR _rbN))) _ft26) _ft27) (_FC 0x1609a20612c29440a860b04a407c5e2b2b530a4e7a295c1e1142001800c94b88d103096149662556c1c1141c00b20002e6603680f21c1d3e4f1595a985273d14ae0f08a0e005900017331000c) ⟨⟨⟨⟨A,B.2⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q.1,Q.2⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨d,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E887x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 obtain ⟨G,U,H,V,K,W,L,M,b,N,O,P,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbO,_rj,_rI,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rd,_rc] 0x17bc9fb7445f700041 (by decide +kernel) S F A G O P B H Q K L M N
private theorem Q75E887x2 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (B:h=128) (S:0≤fund) (W:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨O,q,U,s,E,b,t,F,p,m,G,u,P⟩:=n
 obtain ⟨j,d,M,T,A,y,z,Ua,Ub,Uc,Ud,H,Q,C,K,Ue,Uf,N⟩:=o
 have hg:0<g:=by clear * - j B;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have L:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 exact _fT _E 25 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff25 _ff43 _ff39) (_FY 3 _ff5 _ff3 _ff1)) (_FB 9 (_FY 6 _ff34 _ff28 _ff26) (_FY 9 (_FR _rbO) _ff16 _ff27))) (_FB 18 (_FB 15 (_FY 12 _ff4 _ff8 _ff9) (_FY 15 _ff29 _ff7 _ff12)) (_FB 21 (_FY 18 _ff2 _ff6 _ff11) (_FQ 21 _ff15 _ff13 _ff0 _ff14)))) (_FC 0x322cccceb2f6c92b20bc9e3cd440a861301882991ace5ed93c6639925654997ae46595f7ca31f61bc257147f9dbc1e51416322f4c7df144cb33984c00c38cc88f74b48a720bc817cd440a86130187280cd00010153470a26599cc26006186020000a02010021933c04ef97a63ef8a2642790fe56598018919913be969ace427941658f95f734dd45709d0bdbaed60f20a03340008389df18ccceb1fdc82f300310301da04000140400fe8000c99858c884322fc8a7205c84f20bf35102a184c0620a7c05823000080a9a3f78a2640b99c73098018718201002193303b42007f400064cc080002c) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H.1,⟨H.2,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P.1,P.2⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨W,b⟩⟩,⟨⟨d,j⟩,⟨m,p⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E887x3 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (B:h=128) (L:0≤fund) (U:8*k-4*w-34-31*i≤fund):0≤Q75E887.value i v k r e g c x D+13826*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨V,n,Q,o,E,p,q,F,M,W,G,N,S⟩:=l
 obtain ⟨T,s,O,P,t,A,u,y,z,Ua,Ub,C,b,d,H⟩:=m
 have hg:0<g:=by clear * - T B;omega
 suffices ans:0≤(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund by
  simp only[EdgeRate70.value,Q75E887,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have K:1+(1)*k+(821298)*r+(-821295)*e+(-492226)*g+(749856)*i+(-999999)*v+(328152)*D+(1)*e+(246115)*c+(55305)*x+(13826)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 (_FP 0 _ff30 _ff43) (_FY 2 _ff31 _ff5 _ff3)) (_FB 8 (_FY 5 _ff1 _ff42 (_FR _rbO)) (_FY 8 _ff7 _ff14 _ff10))) (_FB 17 (_FB 14 (_FY 11 _ff16 _ff12 _ff2) (_FY 14 _ff8 _ff9 _ff13)) (_FB 20 (_FY 17 _ff6 _ff4 _ff0) (_FY 20 _ff32 _ff36 _ff17)))) (_FC 0xcaf131ec9c71fdc8ff31dc8df353e0901e5b0a43826961124a203c717c652d942e63f91be45d96164299906547da21455c19e0b025810c29917c652d942e59b98f641b91de5ef90a6465c78560d540e5942d02e664078fde51394b7789bf642f98fe45ddca72ffd51cab60e4408594c8a27296ef1210c85fb94b1ffb0cd2c2350d81c8282c06089f254ca9b2cdc83f22cc83723bcbdf214c0428616617330007fb6452d953659b98fe63d8fee685924f168393c2b18d81ca28000838a5bbc485f1fdcc77396c8cba4608433b853359781c92800) ⟨⟨⟨⟨A,B⟩,⟨C.1,⟨E,F⟩⟩⟩,⟨⟨G,⟨(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨S.1,⟨S.2,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨b,⟨d,n⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75E887good (height:h=128):Q75E887.Good72 13826 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E887x0 base cur height pos floor
 ·exact Q75E887x1 base cur height pos floor
 ·exact Q75E887x2 base cur height pos floor
 ·exact Q75E887x3 base cur height pos floor

def Q75E773 : EdgeRate70 :=⟨661,4342,-4999,-2971,6551,-9999,1981,10001,1487,331⟩
private theorem Q75E773x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (N:h=256) (n:0≤fund) (o:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨K,p,S,q,L,d,j,V,s,E,P,Q,M⟩:=l
 obtain ⟨C,U,W,A,t,u,B,O,T,G⟩:=m
 have hg:¬0<g:=by clear * - C N;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*0+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*0+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 exact _fT _E 21 (_FB 10 (_FB 5 (_FB 2 _ft0 (_FY 2 _ff20 _ff0 (_FR _rbB))) (_FB 7 (_FP 5 _ff21 _ff4) (_FY 7 _ff5 _ff8 _ff9))) (_FB 15 (_FB 12 (_FP 10 _ff44 _ff19) (_FY 12 _ff1 _ff10 _ff2)) (_FB 18 (_FY 15 _ff33 _ff22 _ff3) (_FY 18 _ff23 _ff11 _ff24)))) (_FC 0x4d41bd002153320609233aa80105180002d4e1fa48cea0208300002010a48c1244aa3206d400830c0000809a83720042a6618fd244aa3206c041460000406d400054cc13106f400854cc818204904e487a80106180002d4e1fa04904e48780828c0000804292304092a8c90f50020c30000202620dc8010a99863f4092a8c90f010518000101b500015330b0e632a0c0b0860b0fd1f7c0d201caa3206c041860b0fd0248f3228cb5fd5d8ec254a1584452854f8b40914aed1a3b08f6f1983842848050c1f0640d276c8ef50020c3037a0042a66401920cc9db23bd400830c007da06904e733da3476119a987f0f10a010085240c9066a2cda50ac2228c0000800190349ab50020a303720042a66181921ac833b36942b088a3000020331681a40395464d580830c1e0331681a4519827abb1d84a942b088a5088b4833223c8f3276c8a3f005e14a99a7e0f1ca1203c06d400054cc14) ⟨⟨⟨⟨A,B⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,K⟩,⟨L,⟨M.1,M.2⟩⟩⟩⟩,⟨⟨⟨N,O⟩,⟨P,⟨Q,S⟩⟩⟩,⟨⟨T,⟨U,V⟩⟩,⟨W,⟨d,j⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E773x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,V,W,H,b,d,K,L,M,f⟩:=C
 obtain ⟨B,N,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have P:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,0,h] [_rb6,_rN,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rc] 0x6ab27eca2323dc69300051 (by decide +kernel) P A F L M B N G O H K
private theorem Q75E773x2 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase270 i v k r e w g a c x D h)
 (C:h=256) (f:0≤fund) (j:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨F,l,P,m,b,S,n,G,d,U,H,o,p⟩:=V
 obtain ⟨T,K,O,Q,A,q,s,t,u,y,z,L,N,Ua,B,Ub,Uc,E⟩:=W
 have hg:0<g:=by clear * - T C;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have M:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 exact _fT _E 20 (_FB 10 (_FB 5 (_FB 2 _ft2 (_FY 2 _ff44 _ff27 _ff4)) (_FB 7 (_FP 5 _ff3 _ff1) (_FY 7 _ff15 _ff34 _ff28))) (_FB 15 (_FB 12 (_FP 10 (_FR _rb6) _ff29) (_FY 12 _ff16 _ff2 _ff12)) (_FB 17 (_FP 15 _ff11 _ff13) (_FY 17 _ff0 _ff5 _ff14)))) (_FC 0x246ec166e3ed8fbe3f99cd64fd8ca50ac1048c48dd8564b371fccbcfb666b03b05fee198247280c1a8ec138eac903e32942b040c33eb60b63271c49194a1582061804246ec110645fab3aa8ca50ac1038c11a80004e8001801834dd856755194a158205180c900009d0000c) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,H⟩,⟨K,⟨L.1,L.2⟩⟩⟩⟩,⟨⟨⟨M,N⟩,⟨O,⟨P,Q⟩⟩⟩,⟨⟨S,T⟩,⟨U,⟨b,d⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E773x3 (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase370 i v k r e w g a c x D h)
 (B:h=256) (W:0≤fund) (b:8*k-4*w-34-31*i≤fund):0≤Q75E773.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨C,d,V,f,j,l,m,L,E,M,F,N,n⟩:=T
 obtain ⟨O,G,o,S,p,A,q,s,t,u,y,H,P,Q,z⟩:=U
 have hg:0<g:=by clear * - O B;omega
 suffices ans:0≤(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x by
  simp only[EdgeRate70.value,Q75E773,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have K:1+(661)*k+(4342)*r+(-4999)*e+(-2971)*g+(6551)*i+(-9999)*v+(1981)*D+(10001)*e+(1487)*c+(331)*x≤0:=by clear * - hn;omega
 exact _fT _E 16 (_FW 0 _ff30 _ff44 _ff4 _ff14 _ff1 _ff15 _ff31 (_FR _rb6) _ff3 _ff0 _ff10 _ff13 _ff32 _ff36 _ff12 _ff2) (_FC 0x5af456f5314f4d23fffc4e0d8c23306020718e16bd15bd484321cf4d214ec3e6e08340e394000ff62d7a2a6b59087a6941f39c3706e1db3f064d7476081ce00021ce68a942e40fe9a507ce70dc1b876cfc1935d1d82073800) ⟨⟨⟨⟨A,B⟩,⟨C,E⟩⟩,⟨⟨F,G⟩,⟨H.1,K⟩⟩⟩,⟨⟨⟨L,M⟩,⟨N,O⟩⟩,⟨⟨P,Q⟩,⟨S,V⟩⟩⟩⟩ (by decide +kernel)
theorem Q75E773good (height:h=256):Q75E773.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E773x0 base cur height pos floor
 ·exact Q75E773x1 base cur height pos floor
 ·exact Q75E773x2 base cur height pos floor
 ·exact Q75E773x3 base cur height pos floor

def Q75E924 : EdgeRate70 :=⟨1,8223,-8220,-4932,8339,-9999,3288,10001,2468,552⟩
private theorem Q75E924x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (L:h=256) (b:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,n,Q,o,C,U,j,V,p,F,N,d,P⟩:=l
 obtain ⟨E,f,O,A,q,s,t,S,K,B⟩:=m
 have hg:¬0<g:=by clear * - E L;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*0+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*0+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 exact _fT _E 22 (_FB 11 (_FB 5 _ft24 (_FB 8 (_FY 5 (_FR _rb3) _ff33 _ff44) (_FY 8 _ff4 _ff1 _ff23))) _ft25) (_FC 0x740fd147c98b1f8ebd9e04ec232a11d834428280100310134863147c9d7af67813b08ca84760d10a0600d500016330a004) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E.2,F⟩⟩⟩,⟨⟨G,⟨K,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P.1,P.2⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,b⟩⟩,⟨d,⟨f,j⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E924x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rb1,_rj,_rN,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc] 0x6a00011 (by decide +kernel) S F A G N O B P H Q K L M
private theorem Q75E924x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=256) (P:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,l,T,m,W,U,n,F,j,b,G,o,p⟩:=d
 obtain ⟨V,H,E,Q,A,q,s,t,u,y,z,K,O,Ua,B,Ub,Uc,L⟩:=f
 have hg:0<g:=by clear * - V C;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have M:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 exact _fT _E 22 (_FB 11 (_FB 5 (_FB 2 _ft2 (_FY 2 _ff44 _ff16 _ff3)) (_FB 8 _ft19 (_FY 8 _ff28 _ff27 (_FR _rb1)))) _ft20) (_FC 0x48d8fde7c92664a38d22ae749c1e038e512363f790aeb098be51193e649391ee575fc293f07f6673a9833551454c1251c120fc63f7ae37dca27293c89b207d800e48c3f1923608c32928ab9d270780e3140648001c8a4640fa4ac0071460000c294f295c3f5949e44d903ec007206294c91b044a23215c6372c7caebecb4ec1f9e35d3c1841406480009c800060081212363f7d1a7cfab9d270780e2941168001c8a462c5944ec00714604e40400024) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K.1⟩⟩,⟨K.2,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,O⟩,⟨P,⟨Q,S⟩⟩⟩,⟨⟨T,⟨U,V⟩⟩,⟨W,⟨b,j⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E924x3 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (B:h=256) (H:0≤fund) (b:8*k-4*w-34-31*i≤fund):0≤Q75E924.value i v k r e g c x D+138*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨K,f,T,d,j,l,m,L,C,M,E,N,n⟩:=V
 obtain ⟨O,P,o,U,p,A,q,s,t,u,y,F,Q,S,z⟩:=W
 have hg:0<g:=by clear * - O B;omega
 suffices ans:0≤(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund by
  simp only[EdgeRate70.value,Q75E924,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(1)*k+(8223)*r+(-8220)*e+(-4932)*g+(8339)*i+(-9999)*v+(3288)*D+(10001)*e+(2468)*c+(552)*x+(138)*fund≤0:=by clear * - hn;omega
 exact _fT _E 19 (_FB 9 (_FB 4 (_FQ 0 _ff30 _ff44 _ff14 _ff1) (_FB 6 (_FP 4 _ff31 (_FR _rb1)) (_FY 6 _ff7 _ff4 _ff3))) (_FB 14 (_FB 11 (_FP 9 _ff0 _ff10) (_FY 11 _ff13 _ff15 _ff32)) (_FB 16 (_FP 14 _ff36 _ff2) (_FY 16 _ff12 _ff6 _ff38)))) (_FC 0x2c992af7a9426647e0a73b9916485e765611a8d330792574246bdea42190e652fdd39b0bc10028e50003fdf4246b9ad64218f9e64597d6553c062760e888ca3830928000859d8ade46b942e3e58f9e64597d6553c062760e888ca3830a2800) ⟨⟨⟨⟨A,B⟩,⟨C,E⟩⟩,⟨⟨F.1,G⟩,⟨H,⟨K,L⟩⟩⟩⟩,⟨⟨⟨M,N⟩,⟨O,⟨P,Q⟩⟩⟩,⟨⟨S,T⟩,⟨U,⟨b,d⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75E924good (height:h=256):Q75E924.Good72 138 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E924x0 base cur height pos floor
 ·exact Q75E924x1 base cur height pos floor
 ·exact Q75E924x2 base cur height pos floor
 ·exact Q75E924x3 base cur height pos floor

def Q75E961 : EdgeRate70 :=⟨1,821296,-821293,-492088,749795,-999999,328144,1,246109,54996⟩
private theorem Q75E961x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:256≤h) (j:0≤fund) (P:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*0+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*0+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 _ft13 (_FY 2 _ff0 _ff21 (_FR _rbP))) (_FB 8 (_FB 6 (_FL (_FR _r5)) _ft14) _ft15)) _ft27) (_FC 0xdc4d6f2c4c9bb0428780830dae9a3e0841ef404146f04b1b287c93f104850106181cd74a6f3b7bd0104181cf04b173b4850104181c0000590001733dc79137e5d18fce28780830dae9a3e2ad9535804146f04b1b1f9c93f2a48130106181cd74a6f426b00820c0e78258ba1240980820c0e00002c8000b998486b79a36048430482a9f25a67d24ec8501061824154f90cf7423e2585284790c161942a9f219afc5e2af0530a4e7dd95c1e21420018038827a1c0acfc85cf316f11a11f12c292cc47ad8385283801640005ccc06d04f438159f90ca7e4f15782985273eecae0f10a0e005900017331000c) ⟨⟨⟨⟨A,B.2⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q.1,Q.2⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨d,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E961x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:256≤h) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 obtain ⟨G,U,H,V,K,W,L,M,b,N,O,P,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_r6,_rj,_r5,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rd,_rc] 0xf27195c9fb7445f700051 (by decide +kernel) S F A G O P B H Q K L M N
private theorem Q75E961x2 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (B:256≤h) (O:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨P,p,Q,q,E,b,s,F,o,l,G,t,S⟩:=m
 obtain ⟨f,j,H,U,A,u,y,z,Ua,Ub,Uc,K,N,W,C,Ud,Ue,M⟩:=n
 have hg:0<g:=by clear * - f B;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have L:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 exact _fT _E 25 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff25 (_FR _r5) _ff26) (_FY 3 _ff5 _ff3 _ff1)) (_FB 9 (_FY 6 _ff16 _ff34 _ff28) (_FY 9 (_FR _r6) _ff27 _ff29))) (_FB 18 (_FB 15 (_FY 12 _ff7 _ff4 _ff2) (_FY 15 _ff8 _ff9 _ff12)) (_FB 21 (_FY 18 _ff6 _ff39 _ff11) (_FQ 21 _ff13 _ff15 _ff0 _ff14)))) (_FC 0x98f1c5f7976e4db90de3ef93c79a84790c2403925131e38d772fbc9e331cc86f313cd7b232cafbe51ab00de0eb8a2d5ede0b2ca0a098f1fbef17b809cfe43f90ce6007246263c7f71c2ed976e4db8fbf9a84790c24039050472002ba38bdc0487fd54c00e38c000304558fee4a982018c00432664c794c63f7de2f47f3213c87f35ccc00e50c4c794c6385db35dc84f38ccb1f2bee69a6aae12a17a73dac1649411c800ae94c638bd1fcc87fd54c00e40c0003004040a000326614131e392d274c8f3213c7dfcd423c861201c82898f2b4c0a0860015d1c4e9e024038fbf9a84790c24038e52ba3fb8e2f701262cc00e38cae94c63f797a3f9931649590fe6b99801ca1808081400064cc4c00028) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K.1,K.2⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨S.1,⟨S.2,U⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨⟨f,j⟩,⟨l,o⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75E961x3 (Ui:EdgeCore70 i v k r e w g a c x D h) (Uj:EdgeCase370 i v k r e w g a c x D h)
 (T:256≤h) (H:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75E961.value i v k r e g c x D+13749*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨Q,W,S,Ul,C,Um,Un,O,E,K,F,L,N⟩:=Ui
 obtain ⟨M,Uk,Uo,j,Up,A,Uq,Ur,Us,Ut,U,B,b,d,P⟩:=Uj
 have hg:0<g:=by clear * - M T;omega
 suffices ans:0≤(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund by
  simp only[EdgeRate70.value,Q75E961,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(1)*k+(821296)*r+(-821293)*e+(-492088)*g+(749795)*i+(-999999)*v+(328144)*D+(1)*e+(246109)*c+(54996)*x+(13749)*fund≤0:=by clear * - hn;omega
 exact _fT _E 24 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff30 _ff31 _ff5) (_FY 3 _ff14 _ff1 (_FR _r6))) (_FB 9 (_FY 6 _ff7 _ff0 _ff10) (_FY 9 _ff13 _ff8 _ff9))) (_FB 18 (_FB 15 (_FY 12 _ff3 _ff42 _ff4) (_FY 15 _ff2 (_FR _r5) _ff48)) (_FB 21 (_FY 18 _ff15 _ff6 _ff17) (_FY 21 _ff32 _ff36 _ff12)))) (_FC 0x12b68a9936cc9d1e3f191fe53d90e6485e8aae4f0aeb693f0994512b64759c7e64d9d164b190e6cc92863f190a791062a60c340a595a08df258d615566c190a659fc61564b60c8c32bebe0820a0054b7860cc0d9552190f0054b7060cc09154e190f0054b6860cc09154a190f0054b6060cc05d548190f0054b5860cc05d544190f0054b5060cc05d540190f0054b4860cc05d53c190f0054b4060cc0d9538190f0054b3860cc091534190f0d343324a18fc674197ae461e56c780d60fe69f2d5ac183942268299d6155653d9926461eb78f0c6f0adcb92a59c18394220be6cc92ce4f18fc642997ae461e56c780d60fe69f2d5ac18414220cb664d92c6cc9286491902e3f190a791062a60c340a494004320e4ad9cde64b92866bf927e44397064fb90a6061431660c198003fde8325c9431f8ca7b324c8c3a46191b3b857f328ed6b061050002f9992e66f91f64f18fc653d9926461d230c8d9dc2bf99476b583092800) ⟨⟨⟨⟨A,⟨B.1,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨M,⟨N.1,N.2⟩⟩⟩⟩,⟨⟨⟨O,⟨(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) P,Q⟩⟩,⟨S,⟨T,(Or.imp id (Or.imp id (Or.imp id (fun _=>trivial)))) U⟩⟩⟩,⟨⟨Uk,⟨V,W⟩⟩,⟨b,⟨d,j⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75E961good (height:256≤h):Q75E961.Good72 13749 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75E961x0 base cur height pos floor
 ·exact Q75E961x1 base cur height pos floor
 ·exact Q75E961x2 base cur height pos floor
 ·exact Q75E961x3 base cur height pos floor
def Q75F105 : EdgeRate70 :=⟨657,4349,-4999,-2919,658,-9999,1947,1,1461,329⟩
private theorem Q75F105x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (M:h=32) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund):0≤Q75F105.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨N,n,Q,q,L,f,j,U,s,E,P,S,K⟩:=l
 obtain ⟨C,V,W,A,t,u,B,O,T,G⟩:=m
 have hg:¬0<g:=by clear * - C M;omega
 suffices ans:0≤(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*0+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*0+(1461)*c+(329)*x≤0:=by clear * - hn;omega
 exact _fT _E 22 (_FB 11 (_FB 5 (_FB 2 _ft0 (_FY 2 _ff20 _ff0 (_FR _rbC))) (_FB 8 (_FY 5 _ff21 _ff8 _ff9) (_FY 8 _ff5 _ff37 _ff4))) (_FB 16 (_FB 13 (_FP 11 _ff19 _ff1) (_FY 13 _ff2 _ff10 _ff33)) (_FB 19 (_FY 16 _ff3 _ff22 _ff23) _ft28))) (_FC 0x28a0e48010b1990315d2ea40dc92020c300005a9c0c48b722cd75206c04186000040214918a45bfea41d8b2020c300002028a0e28010b19860c48b7231c83b1640418600004070400058cc141072400858cc818a41d9066ba921f2480838c00016a703120cc8b35d490f0106180001008524629067fa9076423921e020e30000202820e28010b19860c4833231c83b211c90f010718000101c100016330b0e932a0c0b0860b03120ec7df185c807164041860b0317f48c7264c7d78eb9b8480414a0c4833231c52bb091b84357f1f83442848050c1f10fe932647794766c3ce1b3f0b0e303920042c664041076419932647794766c3ce1b3f0b1030004fb88244c83325fc8b3264ce970108180402177520ce4920eecdda23080a3000020010fe93572480828c0e28010b198610489906641dd9bb4461018600004102cfbfa63793ae4239356020e30782059f7f4993219e3ae6e1201052840b3e419911e46f9326451eb3e7614a9e07e0f1ca1203c070400058cc14) ⟨⟨⟨⟨A,B⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨K.1,K.2⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,P⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨f,⟨j,n⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F105x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F105.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have P:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,0,h] [_r9,_rv,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rc] 0x54700011 (by decide +kernel) P A F M N B G O H K L
private theorem Q75F105x2 (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (u:0≤fund) (y:8*k-4*w-34-31*i≤fund):0≤Q75F105.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨V,s,N,z,C,j,Ua,L,t,o,G,Ub,P⟩:=p
 obtain ⟨l,d,E,O,A,Uc,Ud,Ue,Uf,Ug,Uh,M,T,K,F,Ui,Uj,Q⟩:=q
 have hg:0<g:=by clear * - l B;omega
 suffices ans:0≤(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have H:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x≤0:=by clear * - hn;omega
 exact _fT _E 24 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff25 _ff37 _ff5) (_FY 3 _ff16 _ff26 _ff1)) (_FB 9 (_FY 6 (_FR _r9) _ff39 _ff3) (_FY 9 _ff34 _ff28 _ff2))) (_FB 18 (_FB 15 (_FY 12 _ff12 _ff8 _ff9) (_FY 15 _ff27 _ff29 _ff4)) (_FB 21 (_FY 18 _ff15 _ff11 _ff13) (_FY 21 _ff0 _ff17 _ff14)))) (_FC 0x280fdfb4945e43390464e5a73b44609206a03f7ed2517939675397d643799473031d843d6c6e0f24a0f14116fc8e32d1dc101851a80ae63e78fdfb4fbbb4460918602e4000617a21a471902ee080c28c0e00006120e4459d464cb968654f9596090e30030c87a822dfa5265391c69ced1182461a80ae63e78fde557994e4cb90460310301720074166dc1329c997208c061860000c0021a13083400860cd41fe48e370406106a02b99d363f7932e403904655780c40c05c801b28fde4cb962e42ffbbb44609186d950d238dc10184181c0000c041411f3c5bf222cbf32d4f5721f82e9a03b040c5283fca524c19b26030a3107e4cb920e6c7968654f95960c8e30000d87913e527ff240392464c1a73b446091c60021907227ca4ffe4907222cbc72d0ca9f2b2c062460021a17042802240391165f99b16651ea787610895043058e501720074166c88b2c5cbf3362cca3f3533086af2760b1cae83e7a1a44597e65a9eae43f05d340760818ad950d4a488b3a7cb43a44ac1230c0803800018004321e1048000c19879407ef2bcc8bf238cb47201fddda230490303c200030bd10d238cb474a539da23048c3041a0043067b2a1a9491c69ced1182451810082400060cc1c0003c) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨M.1,⟨M.2,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P.1,P.2⟩⟩,⟨Q,⟨T,V⟩⟩⟩,⟨⟨d,⟨j,l⟩⟩,⟨o,⟨s,t⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F105x3 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (b:0≤fund) (d:8*k-4*w-34-31*i≤fund):0≤Q75F105.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨S,f,C,j,E,l,m,L,M,N,F,O,n⟩:=V
 obtain ⟨P,T,o,U,p,A,q,s,t,u,y,G,Q,z,H⟩:=W
 have hg:0<g:=by clear * - P B;omega
 suffices ans:0≤(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x by
  simp only[EdgeRate70.value,Q75F105,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have K:1+(657)*k+(4349)*r+(-4999)*e+(-2919)*g+(658)*i+(-9999)*v+(1947)*D+(1)*e+(1461)*c+(329)*x≤0:=by clear * - hn;omega
 exact _fT _E 17 (_FB 8 (_FH 0 _ff30 _ff37 _ff2 _ff5 _ff1 _ff31 _ff42 (_FR _r9)) (_FB 12 (_FQ 8 _ff3 _ff14 _ff0 _ff10) (_FB 14 (_FP 12 _ff13 _ff32) (_FY 14 _ff4 _ff15 _ff12)))) (_FC 0x3852a6c8e71f7c963298ca131f5c8ffb0f1b83450392570a5f191ce3ef91064b194c63eb90a761e37041a0724ae14a2732aca9b239c7df220c7d7214ec3c6e08340e4940c0003fdf0a54d91ce44190e66558fae507fda0dc1bec8bc104940004157ca9b1f7c87332ac7cb1f5ca0ffb41b837d91782092800) ⟨⟨⟨⟨A,B⟩,⟨C,E⟩⟩,⟨⟨F,G.1⟩,⟨(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) H,K⟩⟩⟩,⟨⟨⟨L,M⟩,⟨N,O⟩⟩,⟨⟨P,Q⟩,⟨S,⟨T,U⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75F105good (height:h=32):Q75F105.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F105x0 base cur height pos floor
 ·exact Q75F105x1 base cur height pos floor
 ·exact Q75F105x2 base cur height pos floor
 ·exact Q75F105x3 base cur height pos floor

def Q75F183 : EdgeRate70 :=⟨1320,8686,-9999,-5906,1321,-9999,3938,1,2954,661⟩
private theorem Q75F183x0 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (H:h=64) (n:0≤fund) (o:8*k-4*w-34-31*i≤fund):0≤Q75F183.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,m,O,p,K,b,f,U,q,E,N,P,V⟩:=j
 obtain ⟨C,S,T,A,s,t,B,L,Q,G⟩:=l
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0≤(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*0+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*0+(2954)*c+(661)*x≤0:=by clear * - hn;omega
 exact _fT _E 22 (_FB 11 (_FB 5 (_FB 2 _ft0 (_FY 2 _ff20 _ff0 (_FR _rbH))) (_FB 8 (_FY 5 _ff21 (_FR _rH) _ff5) (_FY 8 _ff19 _ff4 _ff1))) (_FB 16 (_FB 13 (_FP 11 _ff2 _ff10) (_FY 13 _ff33 _ff22 _ff23)) (_FB 19 (_FY 16 _ff3 _ff8 _ff9) _ft28))) (_FC 0xc699a4af96ef849036e280830c00016bc892be4cbe1240d80828c000080429924af8f8ee2eda40d80830c000080c6bba4af8f8fb69036020a300002039a0002c660c499bb309273dc50105180002d7911f9c997c249cf010518000100853247e71f1dc5db49cf010618000101897747e71f1f6d273c0414600004073400058cc2029fca83020218203c47d8424039b2e40d80830c101e0847c726ac7d7db938400414a3c3f38f8e5bd8d4f484bc215d84860b14a0f014012084246d80820c4046c264cadb28eceab9c3b430b0e3001f68fce4bf932e4c99b36020c3008042eea3f3b8a5bb973b727080a3000020fc7208425cedc9c2020c0224084807365c8db010518344810935648bedc9c2002085241f9cb7b2d1c993228ee4a50c29534a860d18a0f034073400058cc14) ⟨⟨⟨⟨A,B⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,P⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V.1,V.2⟩⟩,⟨b,⟨f,m⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F183x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F183.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have P:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,0,h] [_rbb,_rH,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rc] 0x54700011 (by decide +kernel) P A F M N B G O H K L
private theorem Q75F183x2 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase270 i v k r e w g a c x D h)
 (C:h=64) (t:0≤fund) (u:8*k-4*w-34-31*i≤fund):0≤Q75F183.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨T,b,P,y,E,W,z,H,q,n,F,Ua,Q⟩:=o
 obtain ⟨f,s,M,N,A,Ub,Uc,Ud,Ue,Uf,Ug,K,U,L,B,Uh,Ui,O⟩:=p
 have hg:0<g:=by clear * - f C;omega
 suffices ans:0≤(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x≤0:=by clear * - hn;omega
 exact _fT _E 24 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff25 _ff26 (_FR _rH)) (_FY 3 _ff5 _ff1 (_FR _rbb))) (_FB 9 (_FY 6 _ff3 _ff34 _ff28) (_FY 9 _ff39 _ff16 _ff12))) (_FB 18 (_FB 15 (_FY 12 _ff27 _ff2 _ff8) (_FY 15 _ff9 _ff4 _ff29)) (_FB 21 (_FY 18 _ff11 _ff17 _ff13) (_FY 21 _ff0 _ff14 _ff15)))) (_FC 0x26d64a2f269ca67272e36dc9c0e38c9b5928bc9cb309cc6323dcb3f99d27e11f32cec18414180fc628bea31b6e4e07106294c517233f2155e028a3008992dd4487b299e36dc9c0e30c11e801c4938655794de5bb9a6659ffb0e761187a743068e5072589b3e467c6db9381c51a5162467e42abc0514601024000281f8c517222cb1b230f0441f836c373b030a514a628be4260cd9301451b59241cd8f32bca6f2cac191860001b0f294c91b23ac64721ec923260e36dc9c0e40c004320e52992364758c8e48391165e3995e5379656029430010d0b808992d21ec88b2c6cd332cff5d69f84678410c1a39411e8000c887258911658d91878220fc1b61b9d81852a51639088b2a1ccafa505e071860102400028002190f084400060cc304c441917fa890f6533c6db9381c7182350001910e4b1d4636dc9c0e20d28b1c8467c6db9381c51804084400060cc2400030) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K.1,K.2⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q.1⟩⟩,⟨Q.2,⟨T,U⟩⟩⟩,⟨⟨W,⟨b,f⟩⟩,⟨n,⟨q,s⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F183x3 (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (E:h=64) (l:0≤fund) (m:8*k-4*w-34-31*i≤fund):0≤Q75F183.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨n,O,F,o,B,p,q,G,H,P,K,N,W⟩:=f
 obtain ⟨Q,s,S,T,t,A,u,y,z,Ua,L,C,b,d,U⟩:=j
 have hg:0<g:=by clear * - Q E;omega
 suffices ans:0≤(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x by
  simp only[EdgeRate70.value,Q75F183,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have M:1+(1320)*k+(8686)*r+(-9999)*e+(-5906)*g+(1321)*i+(-9999)*v+(3938)*D+(1)*e+(2954)*c+(661)*x≤0:=by clear * - hn;omega
 exact _fT _E 21 (_FB 10 (_FB 5 (_FB 2 (_FP 0 _ff30 _ff5) (_FY 2 _ff31 (_FR _rH) _ff2)) (_FB 7 (_FP 5 _ff3 _ff14) (_FY 7 _ff1 _ff41 (_FR _rbb)))) (_FB 15 (_FB 12 (_FP 10 _ff10 _ff17) (_FY 12 _ff0 _ff13 _ff16)) (_FB 18 (_FY 15 _ff12 _ff42 _ff8) (_FY 18 _ff9 _ff32 _ff36)))) (_FC 0x2961485f295c7f723ff618d61b84c5048e519665fbb9242f996e6438fd664195ae75b95f70f6e860dd75a7e0a2ca32cceb3614c531f4c84b321c7eb2f7c9cf3abc504963052c2b925598fa7729a09b0f4ec0a3141c08014b0ae4fc1fdcad73413f599d8206282032cc5b323ec85f321c7eb320f612b5f5f1784c104925040148b66583942ee48fa7729a09b0f4ec0a394100525f1b9244b97ce5df97be42980a40c1642a66000ff6148b67f07f7d84ad7fc05e1314123940005266fb0a3e98fefb095aff80bc26282472800) ⟨⟨⟨⟨A,B⟩,⟨C.1,⟨E,F⟩⟩⟩,⟨⟨G,H⟩,⟨K,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,O⟩,⟨P,⟨Q,S⟩⟩⟩,⟨⟨T,⟨(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) U,W.1⟩⟩,⟨W.2,⟨b,d⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75F183good (height:h=64):Q75F183.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F183x0 base cur height pos floor
 ·exact Q75F183x1 base cur height pos floor
 ·exact Q75F183x2 base cur height pos floor
 ·exact Q75F183x3 base cur height pos floor

def Q75F1057 : EdgeRate70 :=⟨712,4531,-5237,-3066,713,-9999,2045,712,1535,357⟩
private theorem Q75F1057x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (H:h=8) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund):0≤Q75F1057.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,n,S,q,K,f,j,V,s,E,M,T,N⟩:=l
 obtain ⟨C,U,W,A,t,u,B,P,Q,G⟩:=m
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0≤(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*0+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*0+(1535)*c+(357)*x≤0:=by clear * - hn;omega
 exact _fT _E 22 (_FB 11 (_FB 5 (_FB 2 _ft0 (_FY 2 _ff20 _ff0 (_FR _rbf))) _ft29) _ft30) (_FC _h4) ⟨⟨⟨⟨A,B⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N.1⟩⟩⟩⟩,⟨⟨⟨N.2,P⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨f,⟨j,n⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F1057x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=8) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F1057.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have P:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,0,h] [_rbc,_ry,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rc] 0x54700011 (by decide +kernel) P A F M N B G O H K L
private theorem Q75F1057x2 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (B:h=8) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund):0≤Q75F1057.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨b,q,M,s,L,V,t,E,n,d,F,u,N⟩:=l
 obtain ⟨f,W,O,S,A,y,z,Ua,Ub,Uc,Ud,G,P,C,K,Ue,Uf,Q⟩:=m
 have hg:0<g:=by clear * - f B;omega
 suffices ans:0≤(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have H:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 (_FP 0 _ff25 (_FR _ry)) (_FY 2 _ff39 _ff3 _ff1)) (_FB 8 (_FY 5 _ff34 _ff28 (_FR _rbc)) (_FY 8 _ff26 _ff5 _ff2))) (_FB 17 (_FB 14 (_FY 11 _ff8 _ff9 _ff16) (_FY 14 _ff29 _ff27 _ff12)) (_FB 20 (_FY 17 _ff11 _ff15 _ff4) (_FY 20 _ff0 _ff13 _ff14)))) (_FC 0x5a3279f3527fca135e4f1b1cac0a38c289e727fcbef20dc9772c8c8d33c6c72b029230080b998a279c81728dc9ff2fbcc27280c9d7231f309783c0728a0f05123e4178f979a991ebca3b639581481853a2311902e51b9e363958146182410001990554080003408640085ccc513be48f905e3e58fd675d94476c72b029230a277c9e728dc6231facf1b1cac0a38c1208002bb93be4f3946e3fb918e3e5a3b6395814818151020000d02008540005ccc3c144f395e645f8fd79a9e363958147181e10001990554219002173305442008540005ccc080003c) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G.1,⟨G.2,H⟩⟩,⟨K,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N.1,⟨N.2,O⟩⟩,⟨P,⟨Q,S⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨d,⟨f,n⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F1057x3 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (B:h=8) (q:0≤fund) (s:8*k-4*w-34-31*i≤fund):0≤Q75F1057.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨b,m,F,p,M,t,u,K,N,U,G,O,Q⟩:=n
 obtain ⟨W,d,L,P,y,C,z,Ua,Ub,Uc,A,E,f,Ud,S⟩:=o
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x by
  simp only[EdgeRate70.value,Q75F1057,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have H:1+(712)*k+(4531)*r+(-5237)*e+(-3066)*g+(713)*i+(-9999)*v+(2045)*D+(712)*e+(1535)*c+(357)*x≤0:=by clear * - hn;omega
 exact _fT _E 24 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff41 (_FR _ry) _ff30) (_FY 3 _ff31 (_FR _rck) _ff2)) (_FB 9 (_FY 6 _ff1 (_FR _rbc) _ff3) (_FY 9 _ff16 _ff5 _ff14))) (_FB 18 (_FB 15 (_FY 12 _ff10 _ff12 _ff8) (_FY 15 _ff9 _ff64 _ff0)) (_FB 21 (_FY 18 _ff13 _ff4 _ff15) (_FY 21 _ff32 _ff17 _ff38)))) (_FC 0x227e60f8e3f9923ec48fb64f7fc02f0a80e41440796ce5a59b5710907634cbb1fdcb2b01c5019455124a18b07118d81298bc10038c504844f907e55d920e4f5968676796560b9030140d07913f307c7c4c6afb298bc10038c50003fd901f307f3c8c692d64d7c62198205039050001264463604a62f0400e29400101e5b3969710ecb624ec7c871791fe039435124a19b4f10cb762604a62f0400e394125126d38f8e65be2221c8ef5b4daf3b0e70e3b0414300c0c19901e5b396966d5c4212c90736bc7db23fcb2b8e93820072caa24943160e2109655dc094c5e0801c7282410089f983e3e26257d94c5e0801c628001fee60fe6503957790ebf26bcbeb01c91800093223130253178200714a000008645c89f160c93320fcabb221c8ef5b4082060161833023d4cc450395763ed941f04e370ac2b2f040e50116a644281cabb1f6ca0f8271b856159782072808) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E.1,⟨E.2,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q.1⟩⟩,⟨Q.2,⟨S,U⟩⟩⟩,⟨⟨W,⟨b,d⟩⟩,⟨f,⟨m,p⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75F1057good (height:h=8):Q75F1057.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F1057x0 base cur height pos floor
 ·exact Q75F1057x1 base cur height pos floor
 ·exact Q75F1057x2 base cur height pos floor
 ·exact Q75F1057x3 base cur height pos floor

def Q75F1095 : EdgeRate70 :=⟨700,4482,-5174,-3011,701,-9999,2008,1,1507,350⟩
private theorem Q75F1095x0 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (H:h=8) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund):0≤Q75F1095.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,n,S,q,K,f,j,V,s,E,M,T,N⟩:=l
 obtain ⟨C,U,W,A,t,u,B,P,Q,G⟩:=m
 have hg:¬0<g:=by clear * - C H;omega
 suffices ans:0≤(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*0+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*0+(1507)*c+(350)*x≤0:=by clear * - hn;omega
 exact _fT _E 22 (_FB 11 (_FB 5 (_FB 2 _ft0 (_FY 2 _ff20 _ff0 (_FR _rbg))) _ft29) _ft30) (_FC (_x0 (_x0 (_xR _h4 21 840 0x14200001f) 728 0x3440000031) 1 0x14e2324bd878cb5d54512c46253c3eb1684443817a0a4ad48edf4787d62d0888700b4144d6133006994db4f96cad7a57ac438381b2dc3033b04b38a20caa7869b9a8a858866ad0159660b)) ⟨⟨⟨⟨A,B⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N.1⟩⟩⟩⟩,⟨⟨⟨N.2,P⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨f,⟨j,n⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F1095x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=8) (Q:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F1095.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,T,G,U,H,V,K,W,b,L,M,N,d⟩:=C
 obtain ⟨B,f,j,l,m,n,o,p,q,s,t,O,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have P:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,0,h] [_r2,_ry,_rb,_ra,_rg,_rA,_re,_rbi,_rf,_rQ,_rc] 0x54700011 (by decide +kernel) P A F M N B G O H K L
private theorem Q75F1095x2 (u:EdgeCore70 i v k r e w g a c x D h) (y:EdgeCase270 i v k r e w g a c x D h)
 (B:h=8) (Ua:0≤fund) (Ub:8*k-4*w-34-31*i≤fund):0≤Q75F1095.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨d,p,O,Uc,G,j,Ud,K,z,t,E,Ue,L⟩:=u
 obtain ⟨q,m,P,M,A,Uf,Ug,Uh,Ui,Uj,Uk,N,U,H,C,Ul,o,Q⟩:=y
 have hg:0<g:=by clear * - q B;omega
 suffices ans:0≤(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x≤0:=by clear * - hn;omega
 exact _fT _E 25 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff25 (_FR _ry) _ff26) (_FY 3 _ff1 (_FR _r2) _ff5)) (_FB 9 (_FY 6 _ff39 _ff3 _ff8) (_FY 9 _ff9 _ff12 _ff34))) (_FB 18 (_FB 15 (_FY 12 _ff28 _ff2 _ff16) (_FY 15 _ff27 _ff29 _ff4)) (_FB 21 (_FY 18 _ff11 _ff15 (_FO (_FR _rB) (_FR (_l (_k 0) (_s _v8 (_m 2 _v10)))))) (_FQ 21 _ff17 _ff13 _ff0 _ff14)))) (_FC 0x80f34de9dbfc0edb239d21aecac1640c16b7a51791ce4339eb5d9582c618500b4bdb278c8ab2a7cb23237cf5aecac1640c02032661692e645997b64f198e6663934e65fce6e7610fdc9b83c9283c0b5056f5d50104182d2acc8bf25cc8b3e07ad76560b1c60794000685e90948e325cdd5010518180003821fc9eb3b5c8b314bc131460061a0f544d105e65d9986459942645f80840cf8d0cde471f0330d21aecac1638c003d2473baa661916641180830c000010d898442004326748d20a471baa020a35234459956645f90f641199760210303ca00423447391664eb9eb5d9582c61819d060000e008544d20a4f597fe5c9ea383f06d396760718aa46905e05fd9b7e020c303b2000381f4895741487b36ecbfb486bb2b058e30010d03d2255d0521fc9eb36dc52f0107180086c5c080b4ab322ff813d65ff980665fedce76108998430690503ca003d247393d64eb97fe601997ff5f37086ba73f068e5007a0c0001c0010d07843a00032661e05a579917ede90f67ad76560b1860784000685e9095bde090d76560b146088400864cc19d02003d0021a0f087400064cc180003c) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L.1⟩⟩,⟨L.2,⟨M,N.1⟩⟩⟩⟩,⟨⟨⟨N.2,⟨O,P⟩⟩,⟨Q,⟨U,d⟩⟩⟩,⟨⟨j,⟨m,o⟩⟩,⟨⟨p,q⟩,⟨t,z⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F1095x3 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (B:h=8) (o:0≤fund) (p:8*k-4*w-34-31*i≤fund):0≤Q75F1095.value i v k r e g c x D+0*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨S,n,H,q,K,s,t,L,Q,U,E,M,T⟩:=l
 obtain ⟨V,f,A,P,u,C,y,z,Ua,Ub,N,F,b,Uc,O⟩:=m
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0≤(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x by
  simp only[EdgeRate70.value,Q75F1095,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(700)*k+(4482)*r+(-5174)*e+(-3011)*g+(701)*i+(-9999)*v+(2008)*D+(1)*e+(1507)*c+(350)*x≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 (_FP 0 _ff16 (_FR _ry)) (_FY 2 _ff30 _ff1 _ff31)) (_FB 8 (_FY 5 (_FR _rck) (_FR _r2) _ff2) (_FY 8 _ff5 _ff3 _ff10))) (_FB 17 (_FB 14 (_FY 11 _ff41 _ff64 _ff12) (_FY 14 _ff14 _ff4 _ff8)) (_FB 20 (_FY 17 _ff9 _ff0 _ff13) (_FY 20 _ff32 _ff15 _ff17)))) (_FC 0x1ec8a06521923e3e793df6f9370a0a0618a203cad3255ca17371c94b22ecdcb27eca833bbceebca107e108213305985044c4ccb252cdcb27eea5b7c9b824d030e500040795a64ab942e6e3929630f99c645d904e5af921e03183044c4ccb252c61fa96df26e09340c314007b266594864d9906e6e1975e4b59dce5a9ce1c760928601817330021817203cad34c4937cb48bb209ca3f3b8ebb2b05923044c4937301c94b302ea5b7c9b824d030e5000187b228194864d98f9e51fc08e760bb7c9b8246282c179c7df140ca4322ec827286cbb328febb2b04923059ec90864a58a0752dbe4dc1268185282c227c913302c9b320fcc0720dcdc32ebc96b024a180585ccc08f42f398165219366599980e3e7947f023370a4192f049250116931252cc0b2cccc071f3ca3f8119b8520c9782482808) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F.1⟩⟩⟩,⟨⟨F.2,⟨G,H⟩⟩,⟨K,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T.1⟩⟩⟩,⟨⟨T.2,⟨U,V⟩⟩,⟨b,⟨f,n⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75F1095good (height:h=8):Q75F1095.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F1095x0 base cur height pos floor
 ·exact Q75F1095x1 base cur height pos floor
 ·exact Q75F1095x2 base cur height pos floor
 ·exact Q75F1095x3 base cur height pos floor

def Q75F878 : EdgeRate70 :=⟨1,81565,-81559,-49048,100002,-99013,32699,100001,24526,5512⟩
private theorem Q75F878x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=128) (j:0≤fund) (P:8*k-4*w-34-31*i≤fund):0≤Q75F878.value i v k r e g c x D+1378*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*0+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*0+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 _ft13 (_FY 2 _ff0 _ff21 (_FR _rbQ))) _ft26) _ft27) (_FC 0xb04c0983f0a4094dc1609480f8bcac8470a62b43f0784508006003252e230260fc29ddeb258382283801640005ccc9d291e5528ecdcf9f4b69e1714605c40085ccc07d0000790e0e9f2795908e14c5687e0f08a0e005900017331000c) ⟨⟨⟨⟨A,B.2⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q.1,Q.2⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨d,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F878x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75F878.value i v k r e g c x D+1378*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbh,_rj,_rI,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc] 0x6a00011 (by decide +kernel) S F A G N O B P H Q K L M
private theorem Q75F878x2 (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (B:h=128) (P:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75F878.value i v k r e g c x D+1378*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,m,Q,n,b,U,o,E,l,d,F,p,q⟩:=f
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=j
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have L:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 (_FP 0 _ff25 _ff43) _ft11) (_FB 8 _ft12 (_FY 8 _ff28 (_FR _rbh) _ff27))) (_FB 17 (_FB 14 (_FY 11 _ff4 _ff29 _ff7) (_FY 14 _ff2 _ff12 _ff6)) (_FB 20 (_FY 17 _ff11 _ff39 _ff13) (_FY 20 _ff5 _ff0 _ff14)))) (_FC 0xa202e1526cc86f1f1c9cb17ae04a6e1001c828510ae4d9939633be0fed4f0849983e318320fe9f18c1429c140b6f7970fa66e996fe88071c67b619f3604a6e1001c328089000e51a3c7144038830000c0b577970fa63f5a201c61863f202c69f8129b840070ca022400056400060080a1f1202c5278129b840070ca03340015dc7d3374cb7f26dc87b1f1c5eb8129b8400720a39570e26a3a201c5181590204800028) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K.1⟩⟩,⟨K.2,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨b,⟨d,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F878x3 (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (A:h=128) (L:0≤fund) (W:8*k-4*w-34-31*i≤fund):0≤Q75F878.value i v k r e g c x D+1378*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨U,m,n,t,o,u,y,C,G,b,H,M,N⟩:=q
 obtain ⟨Q,S,O,T,z,E,Ua,Ub,Uc,Ud,B,F,j,l,f⟩:=s
 have hg:0<g:=by clear * - Q A;omega
 suffices ans:0≤(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund by
  simp only[EdgeRate70.value,Q75F878,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have K:1+(1)*k+(81565)*r+(-81559)*e+(-49048)*g+(100002)*i+(-99013)*v+(32699)*D+(100001)*e+(24526)*c+(5512)*x+(1378)*fund≤0:=by clear * - hn;omega
 exact _fT _E 26 (_FB 13 (_FB 6 (_FB 3 (_FY 0 _ff43 _ff41 _ff3) (_FY 3 _ff30 _ff31 _ff14)) (_FB 9 (_FY 6 _ff1 (_FR _rbh) _ff7) (_FQ 9 _ff10 _ff8 _ff9 _ff16))) (_FB 19 (_FB 16 (_FY 13 _ff13 _ff15 _ff12) (_FY 16 _ff4 _ff6 _ff0)) (_FB 22 (_FY 19 _ff42 _ff32 _ff36) (_FQ 22 _ff17 _ff2 _ff5 _ff38)))) (_FC 0x5bb4ebb252b8f9e5899ac66859057305c8615b82652c1c494669a0233cd9f30befd25ecbb32a3e3ed28e0fbf907e0324a2afda112eec979e593933e1a925e481c918cd3684e38fa646792e62890de54993ee0114372b4c92e64cf8f9e633971e415e1a5c9611f201956c1641418099ca912eec8f9e6ed925e415caca91c236831f57070e5008431c876496f23ccc3b21bca1b2ecca93008a18042afcdd7403e9964e4cf86a597925fec7c0e48c025ba44b907e6ef964e56f86a010e30b30e1999a6d09c71f4cb0323ccccf3bec86f2a4c9f7008b1b95a67f06a597925fec7c0e30c185ba44b907e6ef99ce77b86a010e30b30e99f2a44b94866678f9e6ed925e415caca91c236831f570710500855f90c720897290cccf1f3d9120ae948c8e15b05b9530712500855f9bae807d3fc1a965e497fb1f039030096e912e41ffe0d4ef3008618008705c0086c1c5a068cc0c2afcc239044bbb23e7b22415d29191c2b60b72a60e20a030abf2dad00fa64678f9ec890574a46470ad82dca98388280c) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F.1,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N.1⟩,⟨N.2,O⟩⟩⟩⟩,⟨⟨⟨Q,⟨S,T⟩⟩,⟨U,⟨W,b⟩⟩⟩,⟨⟨(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) f,⟨j,l⟩⟩,⟨⟨m,n⟩,⟨o,t⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75F878good (height:h=128):Q75F878.Good72 1378 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F878x0 base cur height pos floor
 ·exact Q75F878x1 base cur height pos floor
 ·exact Q75F878x2 base cur height pos floor
 ·exact Q75F878x3 base cur height pos floor

def Q75F954 : EdgeRate70 :=⟨1,500005,-499999,-300501,456491,-608794,200335,1000001,150252,33576⟩
private theorem Q75F954x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=256) (j:0≤fund) (P:8*k-4*w-34-31*i≤fund):0≤Q75F954.value i v k r e g c x D+8394*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨L,o,T,p,H,b,l,d,q,C,O,V,Q⟩:=m
 obtain ⟨B,W,U,A,s,t,K,M,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*0+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*0+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 _ft13 (_FY 2 _ff0 _ff21 (_FR _rbR))) (_FB 8 (_FB 6 (_FL _ff44) _ft14) _ft15)) _ft27) (_FC 0x582712f08e14c4ba7e0b04a407c58a01e530a5f902a983c2284003001929711c4bc23852dc6dcae0e08a0e00590001733274a47954a3b373fd08f6ae1714605c40085ccc07d0000790e0e9f26280794c297e40aa60f08a0e005900017331000c) ⟨⟨⟨⟨A,B.2⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q.1,Q.2⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨d,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F954x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund):0≤Q75F954.value i v k r e g c x D+8394*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbs,_rj,_rN,_ri,_rb,_ra,_rg,_rA,_rn,_rbi,_rQ,_rd,_rc] 0x152e4aeba783011 (by decide +kernel) S G A F H N O B P Q K L M
private theorem Q75F954x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=256) (F:0≤fund) (U:8*k-4*w-34-31*i≤fund):0≤Q75F954.value i v k r e g c x D+8394*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨O,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨V,K,P,Q,A,q,s,t,u,y,z,L,N,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - V C;omega
 suffices ans:0≤(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have M:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 _ft2 (_FY 2 _ff44 _ff27 _ff7)) (_FB 8 _ft4 (_FY 8 _ff34 _ff28 (_FR _rbs)))) (_FB 17 (_FB 14 (_FY 11 _ff29 _ff4 _ff16) (_FY 14 _ff12 _ff11 _ff2)) (_FB 20 (_FY 17 _ff6 _ff13 _ff5) (_FY 20 _ff0 _ff38 _ff14)))) (_FC 0xbc6b08fb63efc725afcf14b08f4360818a178c8a758691b67d23294c1724a54a60914a03381229c91fe94081067d45fb229fd12c040a30082838c163ef9685a5a2b847a1b04085035a000bfe4538fbff29602051815d010000d00cdf460b1f7cb42d2d15c23d0d8204280c90005ff229c7dfe94081060574040000c) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L.1,⟨L.2,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨b,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F954x3 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (B:h=256) (K:0≤fund) (q:8*k-4*w-34-31*i≤fund):0≤Q75F954.value i v k r e g c x D+8394*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨O,m,f,S,s,t,u,C,L,V,F,M,Q⟩:=o
 obtain ⟨W,N,P,T,y,E,z,Ua,Ub,Uc,A,G,n,j,d⟩:=p
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund by
  simp only[EdgeRate70.value,Q75F954,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have H:1+(1)*k+(500005)*r+(-499999)*e+(-300501)*g+(456491)*i+(-608794)*v+(200335)*D+(1000001)*e+(150252)*c+(33576)*x+(8394)*fund≤0:=by clear * - hn;omega
 exact _fT _E 26 (_FB 13 (_FB 6 (_FB 3 (_FY 0 _ff41 _ff44 _ff3) (_FY 3 _ff30 _ff1 _ff31)) (_FB 9 (_FY 6 (_FR _rbs) _ff7 _ff14) (_FQ 9 _ff10 _ff15 _ff4 _ff16))) (_FB 19 (_FB 16 (_FY 13 _ff8 _ff9 _ff38) (_FY 16 _ff12 _ff0 _ff13)) (_FB 22 (_FY 19 _ff42 _ff2 _ff36) (_FQ 22 _ff17 _ff32 _ff6 _ff5)))) (_FC 0x14619913677f8fe65098fae58998ee503959f47e286189ef19530b9650c76405938e3098f965b7922f5a80440d5080b220c6131f2c97b1f6cd035b8dbd5c0a39418547e7112f64499a06b71b7ab81452800ff5f91fccb6f245c97b268e4ae9a78551030e500068bf23e592f63ed9a06b71b7ab8145280014db1179f14b42497e849c28a81872863b202c9c71f2c973144917ad402206a84418f971491a6d0971e281871830132a10178896f234c97b224cd035b8dbd5c0a394007fa4058fe64b791a661d922e78193465a780450c001a23e5c52469b425c78a06186002a124cc83f378c9232b7da1008718b3070cea124cc83f378ff342010c30010d839670d1981844f98462e1bf38897b1f5fd09214c2b117030e501844f96d64758ad6fc8f964bd8fafe8490a61588b8188280c) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G.1⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨O,P⟩⟩⟩⟩,⟨⟨⟨Q.1,⟨Q.2,S⟩⟩,⟨T,⟨V,W⟩⟩⟩,⟨⟨(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) d,⟨f,j⟩⟩,⟨⟨m,n⟩,⟨q,s⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75F954good (height:h=256):Q75F954.Good72 8394 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F954x0 base cur height pos floor
 ·exact Q75F954x1 base cur height pos floor
 ·exact Q75F954x2 base cur height pos floor
 ·exact Q75F954x3 base cur height pos floor

def Q75F2291 : EdgeRate70 :=⟨1,8203,-8197,-4940,6397,-9999,3294,10001,2471,578⟩
private theorem Q75F2291x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (K:h=32) (f:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F2291.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,o,T,p,C,j,l,b,q,E,L,U,N⟩:=m
 obtain ⟨B,V,Q,A,s,t,W,O,P,F⟩:=n
 have hg:¬0<g:=by clear * - B K;omega
 suffices ans:0≤(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*0+(2471)*c+(578)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2291,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*0+(2471)*c+(578)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 _ft13 (_FY 2 _ff5 _ff0 _ff21)) (_FB 8 (_FY 5 (_FR _rbZ) _ff37 _ff1) (_FY 8 _ff4 _ff8 _ff9))) (_FB 17 (_FB 14 (_FY 11 _ff19 _ff33 _ff23) (_FY 14 _ff6 _ff2 _ff10)) (_FB 20 (_FY 17 _ff22 _ff35 _ff3) (_FY 20 _ff7 _ff11 _ff24)))) (_FC 0x934ae711485b6d405186200e4d11482322ec9475c485b0148180005e40005ccc076ad4b6a028831006313f6241192763f5b52e680a40c401c9a5fb927e411911e3f5b52029030904018c4fd890465df908ed4b9a02903090401f6a41190f6423b52028c30900002f20002e661614fe67b81610c1676a3ef90e65cfae242d80a30c1676ada91b63e79217b00bc27af27070a549a5fb951641190ee3e78f3fff3709c34a3f078e5068081127dc90e643bb9a4cd915e060e3044a0042e66401f7243b973ee6915e54582638c0001e2180b2e621f6243991b64d39217b00bc27af27070e50600bc8000b99f7254590e65cd9e2643b9e1e785c009a185c8182250021733200fb92a2c7eb21ddcd22bc131c60000f10c0597310ca7f2fdca8b21dc9a71e7ffe6e1386947e0f20a0c017900017330d010) ⟨⟨⟨⟨A,B.2⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨K,L⟩⟩,⟨M,⟨N.1,N.2⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨f,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F2291x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75F2291.value i v k r e g c x D+144*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2291,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbV,_rj,_rv,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc] 0x6a00011 (by decide +kernel) S F A G N O B P H Q K L M
private theorem Q75F2291x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (N:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75F2291.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2291,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have L:1+(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 _ft31 (_FB 8 _ft12 (_FY 8 _ff28 (_FR _rbV) _ff27))) _ft23) (_FC 0xb762bd90de6ecad63f0874360710a816b301f843b4f454c19a84aea60a04e0a005101d45379164ec219ef753c1809404480002a8000c01014018a29f90f66ecad63f087436070ca01044800028) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K.1⟩⟩,⟨K.2,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨b,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F2291x3 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (H:0≤fund) (d:8*k-4*w-34-31*i≤fund):0≤Q75F2291.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨O,n,P,Q,m,o,p,K,C,S,E,L,f⟩:=j
 obtain ⟨T,U,M,N,q,A,s,t,u,y,z,F,V,W,Ua⟩:=l
 have hg:0<g:=by clear * - T B;omega
 suffices ans:0≤(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2291,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(1)*k+(8203)*r+(-8197)*e+(-4940)*g+(6397)*i+(-9999)*v+(3294)*D+(10001)*e+(2471)*c+(578)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 (_FP 0 _ff30 _ff37) (_FY 2 _ff14 _ff1 _ff31)) (_FB 8 (_FY 5 (_FR _rbV) _ff7 _ff3) (_FY 8 _ff10 _ff16 _ff12))) (_FB 17 (_FB 14 (_FY 11 _ff4 _ff2 _ff38) (_FY 14 _ff0 _ff13 _ff15)) (_FB 20 (_FY 17 _ff32 _ff36 _ff6) (_FY 20 _ff8 _ff9 _ff5)))) (_FC 0x593255c8fb2bbc81f2f4f053c5c937242ecf9784e1d41f844a2880f914b4ba14aef212c8bb213c8af2cecbaf01cb1bf1250c8e7ba4bd7300caa7cfe1a3842d7510c18394127e246971641b97577691871383706400b3f038e502d0b998003fdf4240595de468f9e6f3915f604661288b81c828000859dc8b428f9e6f3998e553c04c761289daa384082800) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F.1⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P,Q⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,d⟩⟩,⟨f.1,⟨f.2,m⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75F2291good (height:h=32):Q75F2291.Good72 144 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F2291x0 base cur height pos floor
 ·exact Q75F2291x1 base cur height pos floor
 ·exact Q75F2291x2 base cur height pos floor
 ·exact Q75F2291x3 base cur height pos floor

def Q75F2292 : EdgeRate70 :=⟨1,8218,-8212,-4949,7505,-9999,3300,10001,2476,576⟩
private theorem Q75F2292x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=32) (f:0≤fund) (Q:8*k-4*w-34-31*i≤fund):0≤Q75F2292.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,o,T,p,H,j,l,b,q,C,O,V,P⟩:=m
 obtain ⟨B,W,U,A,s,t,L,N,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(576)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2292,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*0+(2476)*c+(576)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 _ft13 (_FY 2 _ff0 _ff21 (_FR _rbS))) _ft16) _ft18) (_FC 0x2207aa0243b8fb64cf402f098082142001802294a42b9147b00bc278134fc1c1941c01820002e664e973668b90ee51d9bd7009e861718603440085ccc1110000490e0e921dcb0b267a01784c0410a0e00c100017331000c) ⟨⟨⟨⟨A,B.2⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P.1,⟨P.2,Q⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨f,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F2292x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75F2292.value i v k r e g c x D+144*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2292,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbW,_rj,_rv,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc] 0x6a00011 (by decide +kernel) S F A G N O B P H Q K L M
private theorem Q75F2292x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (N:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75F2292.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2292,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have L:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 _ft31 (_FB 8 _ft12 (_FY 8 _ff28 (_FR _rbW) _ff27))) _ft23) (_FC 0x7cc0b59637085f116960caa0712c1409c1400a203a8a6f8a19d8433f71a78301280890000550001802028031406100028) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K.1⟩⟩,⟨K.2,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨b,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F2292x3 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (H:0≤fund) (b:8*k-4*w-34-31*i≤fund):0≤Q75F2292.value i v k r e g c x D+144*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨O,m,d,P,n,o,p,K,C,Q,E,L,f⟩:=j
 obtain ⟨S,T,M,N,q,A,s,t,u,y,z,F,U,V,Ua⟩:=l
 have hg:0<g:=by clear * - S B;omega
 suffices ans:0≤(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund by
  simp only[EdgeRate70.value,Q75F2292,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(1)*k+(8218)*r+(-8212)*e+(-4949)*g+(7505)*i+(-9999)*v+(3300)*D+(10001)*e+(2476)*c+(576)*x+(144)*fund≤0:=by clear * - hn;omega
 exact _fT _E 24 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff30 _ff37 _ff14) (_FY 3 _ff1 _ff31 (_FR _rbW))) (_FB 9 (_FY 6 _ff7 _ff3 _ff10) (_FY 9 _ff16 _ff12 _ff4))) (_FB 18 (_FB 15 (_FY 12 _ff38 _ff0 _ff13) (_FY 15 _ff15 _ff32 _ff36)) (_FB 21 (_FY 18 _ff6 _ff2 _ff8) (_FY 21 _ff9 _ff17 _ff5)))) (_FC 0x2c992ae47d94be4a597a7829e3669f94d7b58bc2602945101f2296974294be439920e427915e59d975e039637e24a191cf749af6601954fc694fc279c4e47078e5049f89296559907e519910e5d5dda543f540dc0e48c0b43066000ff7d0901652f9296559b62457d9f1984622e0720a0002167722d0ad8998e553c06a76118908a383c72800) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F.1,G⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S⟩⟩,⟨T,⟨U,V⟩⟩⟩,⟨⟨b,⟨d,f.1⟩⟩,⟨f.2,⟨m,n⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75F2292good (height:h=32):Q75F2292.Good72 144 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F2292x0 base cur height pos floor
 ·exact Q75F2292x1 base cur height pos floor
 ·exact Q75F2292x2 base cur height pos floor
 ·exact Q75F2292x3 base cur height pos floor

def Q75F2293 : EdgeRate70 :=⟨1,82135,-82129,-49497,75032,-99999,32999,100001,24750,5756⟩
private theorem Q75F2293x0 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (G:h=32) (j:0≤fund) (Q:8*k-4*w-34-31*i≤fund):0≤Q75F2293.value i v k r e g c x D+1439*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,o,T,p,H,d,l,b,q,C,O,V,P⟩:=m
 obtain ⟨B,W,U,A,s,t,L,N,S,E⟩:=n
 have hg:¬0<g:=by clear * - B G;omega
 suffices ans:0≤(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*0+(24750)*c+(5756)*x+(1439)*fund by
  simp only[EdgeRate70.value,Q75F2293,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*0+(24750)*c+(5756)*x+(1439)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 (_FB 2 _ft13 (_FY 2 _ff0 _ff21 (_FR _rbT))) _ft16) (_FB 17 _ft17 (_FB 20 (_FY 17 _ff10 _ff22 _ff3) (_FY 20 _ff11 _ff7 _ff24)))) (_FC 0x1c82fa0002e6601a82fa0002e661203ba12232b4a6a42792765080830c124130dd0fc270dc37068252023419332248fc26020650800611262d39b24cd9206070a301a20042e660b08000248705290ae451c3743f09f8508960e0ca0e017d0001733274b9b954a3b37ae81a1a785c5180d100217330584000124383a468b2664491f84c040ca0e017d00017331000c) ⟨⟨⟨⟨A,B.2⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,L⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P.1,⟨P.2,Q⟩⟩,⟨S,⟨T,U⟩⟩⟩,⟨⟨V,⟨W,b⟩⟩,⟨d,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F2293x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0≤fund) (F:8*k-4*w-34-31*i≤fund):0≤Q75F2293.value i v k r e g c x D+1439*fund:=by
 obtain ⟨G,U,H,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund by
  simp only[EdgeRate70.value,Q75F2293,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbI,_rj,_rv,_rb,_ra,_rg,_rA,_rn,_re,_rbi,_rQ,_rd,_rc] 0x6a00011 (by decide +kernel) S F A G N O B P H Q K L M
private theorem Q75F2293x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (B:h=32) (N:0≤fund) (T:8*k-4*w-34-31*i≤fund):0≤Q75F2293.value i v k r e g c x D+1439*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨P,m,Q,n,j,U,o,E,l,b,F,p,q⟩:=d
 obtain ⟨W,G,H,S,A,s,t,u,y,z,Ua,K,O,V,C,Ub,Uc,M⟩:=f
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund by
  simp only[EdgeRate70.value,Q75F2293,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have L:1+(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 _ft31 (_FB 8 _ft12 (_FY 8 _ff28 (_FR _rbI) _ff27))) _ft23) (_FC 0x5bb15ec86f3776f274b0874360710a8161cb0a78425228c18c19096a54c60a04e0a00ad7b49d31f1fcd86e1b8400710a02240002a40006007514dfd91e8e1081e8ccbe0c04a022400015400060080a1f1274c52786e1b840070ca03340014fc87b3776f274b087436070ca01044800028) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K.1⟩⟩,⟨K.2,⟨L,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨b,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F2293x3 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (B:h=32) (G:0≤fund) (S:8*k-4*w-34-31*i≤fund):0≤Q75F2293.value i v k r e g c x D+1439*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨T,n,U,V,o,p,q,H,K,O,C,M,f⟩:=l
 obtain ⟨W,N,P,Q,s,A,t,u,y,z,E,L,b,j,Ua⟩:=m
 have hg:0<g:=by clear * - W B;omega
 suffices ans:0≤(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund by
  simp only[EdgeRate70.value,Q75F2293,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have F:1+(1)*k+(82135)*r+(-82129)*e+(-49497)*g+(75032)*i+(-99999)*v+(32999)*D+(100001)*e+(24750)*c+(5756)*x+(1439)*fund≤0:=by clear * - hn;omega
 exact _fT _E 25 (_FB 12 (_FB 6 (_FB 3 (_FY 0 _ff30 _ff37 _ff1) (_FY 3 _ff41 (_FR _rbI) _ff7)) _ft21) _ft22) (_FC 0x3ddc4e1923e53b91ee47f94f642d97272e598a613ff6da9e1028a03a4643220c543b369e2b84283957af82832830cc6f9319c64fb369e2b84283957af8284280c03940c0f4b6b8c4543b369e2b84283957af8284280ccc493334bcb2722acbab34ac853349e4a2e8e0624605a19330007fb0f4ba729cc9c32c8ca77be4a2b240f7c11f85a22e0628a000216af18e5a47b94566319a4740f2470b55822a982882800) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G⟩⟩⟩,⟨⟨H,⟨K,L.1⟩⟩,⟨M,⟨N,O⟩⟩⟩⟩,⟨⟨⟨P,⟨Q,S⟩⟩,⟨T,⟨U,V⟩⟩⟩,⟨⟨W,⟨b,f.1⟩⟩,⟨⟨f.2,j⟩,⟨n,o⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75F2293good (height:h=32):Q75F2293.Good72 1439 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F2293x0 base cur height pos floor
 ·exact Q75F2293x1 base cur height pos floor
 ·exact Q75F2293x2 base cur height pos floor
 ·exact Q75F2293x3 base cur height pos floor

def Q75F5951 : EdgeRate70 :=⟨292,49860,-50144,-30877,45770,-61055,20585,100001,15440,3751⟩
private theorem Q75F5951x0 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (L:h=16) (d:0≤fund) (O:8*k-4*w-34-31*i≤fund):0≤Q75F5951.value i v k r e g c x D+901*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2]
 obtain ⟨M,p,T,q,K,f,m,W,s,E,N,Q,P⟩:=n
 obtain ⟨C,U,j,A,t,u,B,H,S,F⟩:=o
 have hg:¬0<g:=by clear * - C L;omega
 suffices ans:0≤(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*0+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_neg hg]
  clear * - ans;omega
 by_contra! hn
 have G:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*0+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 _ft8 (_FB 8 (_FY 5 (_FR _rbD) _ff19 _ff5) _ft9)) _ft10) (_FC 0x450b2247cf242e496f4b0ad471982c4281000a78d224813350e496f4b0ac9096960f10a0f008d0001733040001b447d1f3c79dd6043094cbd91c202140800522e38fce3e90ce3ceeb02184a65ec8e1014a0f008d000173304054) ⟨⟨⟨⟨A,B⟩,⟨C.2,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L,⟨M,N⟩⟩⟩⟩,⟨⟨⟨O,⟨P.1,P.2⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨W,d⟩⟩,⟨f,⟨j,m⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F5951x1 (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (F:0≤fund) (G:8*k-4*w-34-31*i≤fund):0≤Q75F5951.value i v k r e g c x D+901*fund:=by
 obtain ⟨H,T,U,V,W,b,K,L,d,M,N,O,f⟩:=C
 obtain ⟨B,P,j,l,m,n,o,p,q,s,t,Q,u,y,z,Ua⟩:=E
 have hg:0<g:=by clear * - B A;omega
 suffices ans:0≤(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have S:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 exact _f1 [r,e,g,k,v,i,x,c,D,w,h,fund] [_rbt,_rj,_rt,_ri,_rb,_ra,_rg,_rA,_rn,_rbi,_rQ,_rd,_rc] 0x54bf13fa383011 (by decide +kernel) S G A F H N O B P Q K L M
private theorem Q75F5951x2 (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (C:h=16) (F:0≤fund) (V:8*k-4*w-34-31*i≤fund):0≤Q75F5951.value i v k r e g c x D+901*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,0,a]
 obtain ⟨N,m,T,j,W,S,n,G,l,b,H,o,p⟩:=d
 obtain ⟨U,K,P,Q,A,q,s,t,u,y,z,L,O,Ua,B,Ub,Uc,E⟩:=f
 have hg:0<g:=by clear * - U C;omega
 suffices ans:0≤(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have M:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 exact _fT _E 23 (_FB 11 (_FB 5 _ft3 (_FB 8 _ft4 (_FY 8 _ff34 _ff28 (_FR _rbt)))) _ft5) (_FC 0x5d8e49671f6c69192327040c30ba4b393ff48db3920c470671c8a18245280ce0480b247f999193820419f5187d119232704083008283f3ba2604709434b3f04045035a001c3f28c9193820318165010000d00cdf79dd1302384a1a59f8202280c9000e1e66464e080860594040000c) ⟨⟨⟨⟨A,B⟩,⟨C,⟨E,F⟩⟩⟩,⟨⟨G,⟨H,K⟩⟩,⟨L.1,⟨L.2,M⟩⟩⟩⟩,⟨⟨⟨N,⟨O,P⟩⟩,⟨Q,⟨S,T⟩⟩⟩,⟨⟨U,⟨V,W⟩⟩,⟨b,⟨j,l⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Q75F5951x3 (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (B:h=16) (K:0≤fund) (q:8*k-4*w-34-31*i≤fund):0≤Q75F5951.value i v k r e g c x D+901*fund:=by
 let _E:List Int:=[r,e,g,k,v,i,x,c,D,w,h,fund,(r - e) / 2,a]
 obtain ⟨N,m,b,Q,s,t,u,E,L,U,F,M,P⟩:=o
 obtain ⟨V,d,O,S,y,C,z,Ua,Ub,Uc,A,G,j,n,f⟩:=p
 have hg:0<g:=by clear * - V B;omega
 suffices ans:0≤(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund by
  simp only[EdgeRate70.value,Q75F5951,if_pos hg]
  clear * - ans;omega
 by_contra! hn
 have H:1+(292)*k+(49860)*r+(-50144)*e+(-30877)*g+(45770)*i+(-61055)*v+(20585)*D+(100001)*e+(15440)*c+(3751)*x+(901)*fund≤0:=by clear * - hn;omega
 exact _fT _E 26 (_FB 13 (_FB 6 _ft6 (_FB 9 (_FY 6 (_FR _rbt) _ff7 _ff14) (_FQ 9 _ff10 _ff4 _ff16 _ff8))) _ft7) (_FC 0x28c33226cc2f1f2ca57aa47d727bcacfa8e330c42dbd1c2a5155cd2a299947e571c8c9c0628d3490874ad02681a496f4b0288505953e99b4d03492de96050ca0007fb168c5cb1347cb14cc96b268c10351ec760320a000d11347d3a04d03492de960510a0005368f4c3f192ea0f8495030a55723e9940f58947e571c8c9c0630d50843146ea0f849503065058284d31e92df369a06925bd2c0a214007fa41d8f9758934636f41185c9030c5000688a37507c24a8182280006a40b070cc1a50021b0702e1a33023d0b87f48fae36c4223f0bc6360614a022d11d62b589b388db1088fc2f18d81862808) ⟨⟨⟨⟨A,⟨B,C⟩⟩,⟨E,⟨F,G.1⟩⟩⟩,⟨⟨H,⟨K,L⟩⟩,⟨⟨M,N⟩,⟨O,P.1⟩⟩⟩⟩,⟨⟨⟨P.2,⟨Q,S⟩⟩,⟨U,⟨V,b⟩⟩⟩,⟨⟨d,⟨(Or.imp id (fun p=>⟨p.1,(fun _=>trivial) p.2⟩)) f,j⟩⟩,⟨⟨m,n⟩,⟨q,s⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Q75F5951good (height:h=16):Q75F5951.Good72 901 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact Q75F5951x0 base cur height pos floor
 ·exact Q75F5951x1 base cur height pos floor
 ·exact Q75F5951x2 base cur height pos floor
 ·exact Q75F5951x3 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
section ProofsTEdgePart0x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl


set_option maxHeartbeats 5200000
section
def edgeRate9x1228 : EdgeRate70 :=⟨17,62,-79,-48,100,-94,32,42,24,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x1228c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1228.value i v k r e g c x D+0*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 suffices answer:0≤17*k+62*r-79*e-48*g+100*i-94*v+32*D+24*c+4*x by
  simp only[EdgeRate70.value,edgeRate9x1228,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0 base cur (_LTe.hEqH height) pos floor (1,[(0,100),(1,-94),(2,17),(3,62),(4,-79),(6,-48),(8,24),(9,4),(10,32)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.k 13 1 (.o 6 (.o 6 (.s _h5) (.s (_x0 (_x0 (_x0 (_x0 _h5 1167 0x2cd1408008059a9273871882956888802d1c5a4412812ba21bad960ac29a63412ac06f9a39244c18f2024c25134f611b4016898180c14504fb6a9a2a6e9e2265490001) 912 0x8b08d) 791 0x10551f10260438c083) 14 0x126d0a312062425c05dc58a45a4cc15a78a21229e2cf3759b995fa232859a8e2063673280433671c00d))) (.s 0xc0908341038c0)) (.s 0x48c59a28118040d50b30768420a0160941b58050002e12a91a81cb34a18610302426f900ce28411128009048d40e59a50c30818121304a8e2840148d01711140e59a50c3082841812130801c580220291842402c22081aa0060ed0831412836a0004204054a38845665a0c62522d031428c19f0019a58891602a21e818b30a1460c50430042210234b000522c84405443d031400c19a0c62424c6940008ca462cd1400c1206a85983b4210500b04a0dac008001528e21159968318948b40c50a3067c08669620aa45049809205acba849408869828c010802656000a4510800a087205a80182b410c40490ca80011d)))
private theorem edgeRate9x1228c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1228.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x by
  simp only[EdgeRate70.value,edgeRate9x1228,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x):=by clear * - hn;omega
 obtain t25|t25:=t25
 ·linarith only[bad,height,t0,t10,t11,t13,t2,t24,t25,t4,t7,t9]
 ·linarith only[bad,height,t0,t10,t11,t13,t2,t25,t4,t6,t9]
private theorem edgeRate9x1228c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1228.value i v k r e g c x D+0*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x by
  simp only[EdgeRate70.value,edgeRate9x1228,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,100),(1,-94),(2,17),(3,62),(4,-37),(6,-48),(8,24),(9,4),(10,32)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 4 (.s 0x3012c52232691cb36614800a0a428f870cea8421568418c28859c30b00009748f4105067c906796210ab420c61c8ace185940083849247a08283225cb3cc100406425ca4967060923d041400854c05f1019e50802b38600022000404060258a4566c605238c01021414851f0e19d5084a03212e52430291eb38616800a0c42af880cf28401a09829359d30c1804904115032167c4867d421c92ce98614008400d049a48208a8190b1693039f58802034130526304920822b0042c602f890cfa440159d30001100020203212e52430291eb00812a0442af880cf2442119428801908148f59c30b4005062157c906794234290b0c6944ace986000041248208a83be4c33eb10e49674c30a0042006824d24104540c858b4821cfac40121768418e28908201a4904115803017c9867d4200ace98000880010121668318d28808101948f5804095027c90679421084869090c8b40048c0036) (.s 0x91e10602eb3a602812a0042a50422430e09e580b386000220014208059239670c00a0444502061941485013ab00b523ca0806425c829a10634421674c0502540079802ce180008800548e59c30001809620928168318c1074085051d6005aa2c02c10051e30ad0241491881ab3460ca062920cdac4106))
private theorem edgeRate9x1228c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1228.value i v k r e g c x D+0*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤17*k+62*r-79*e-48*g+100*i-94*v+32*D+42*e+24*c+4*x by
  simp only[EdgeRate70.value,edgeRate9x1228,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,100),(1,-94),(2,17),(3,62),(4,-37),(6,-48),(8,24),(9,4),(10,32)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x2479c100c84bace9809053420c6943880204a870f34038359c30b28810001909248f40950e2152d25c73cb1004260064a19670e44c2123c4490414008543a8b24f2c40159c3000110002704b3660050e03010a91c222810a1a428494b9275620e909b408c504000b141a460879c7182acd203285826da000a47ace9801c8900b410c694400184b889204a870279a01c8ace18014400c843247889204a8710a9253049e5884212e02c400d0631650a720b366140e90044825805484da00628a10e3d668c24192029b2468c91c784b00b9421832cd080203a861098e30038f21368218a59a309286100001096105000212c02e508b3471e60c91a22081ca004261d4492716200800909b410c504b1421c7acd1800324019102636)
theorem edgeRate9x1228good (height:h=4) : edgeRate9x1228.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRate9x1228c0 base cur height pos floor
 ·exact edgeRate9x1228c1 base cur height pos floor
 ·exact edgeRate9x1228c2 base cur height pos floor
 ·exact edgeRate9x1228c3 base cur height pos floor
end
theorem extra9x1228 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=16)):EdgeHyp9x1228 x db dp fund:=by
 have heq:=row
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 edgeRate9x1228 0 (edgeRate9x1228good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x1228] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x1228
 unfold yDegree at ie ic bcap yd ⊢
 constructor
 ·linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
 rcases ac.cap16x79 heq with big|cap
 ·left
  have hi:=Int.cast_le (R:=ℚ).mpr big
  push_cast at hi
  linarith only[hi,yd]
 right
 have tip:=Int.cast_le (R:=ℚ).mpr cap
 push_cast at tip
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,tip,yd,refund]
section
def edgeRate9x1352 : EdgeRate70 :=⟨18,51,-69,-43,100,-55,29,37,22,3⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x1352c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1352.value i v k r e g c x D+0*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 suffices answer:0≤18*k+51*r-69*e-43*g+100*i-55*v+29*D+22*c+3*x by
  simp only[EdgeRate70.value,edgeRate9x1352,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0 base cur (_LTe.hEqH height) pos floor (1,[(0,100),(1,-55),(2,18),(3,51),(4,-69),(6,-43),(8,22),(9,3),(10,29)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.o 6 (.o 6 (.s _h6) (.s (_xL _h6 1 0 0x89a8d9022051cc3489862c5000000000161cba620781ecf59d48c7c2a11981b0384e9400c331815f400f))) (.s 0x1665200a0c61040503542cc1c0582508486d60246141acc8c2080206a8598380b04a1090dac0015992810010002918b3250630820281aa0060e02c12842436b001523005844166503542cc1ca006042508486d6024600b088140047acca06a859838c09090a6d6000a4600b0882cca06a859839410c08401090dac0110128101509348b40c5003061832112470d2440159948028318410140d50b3070160942121b580918506b3230820081aa1660e02c12842436b0005230058440a0823d66503542cc1c600848536b0005231664a0c610405035400c1c0582508486d6002a4580a8879408472cc2062851830c01088a696000a4594080a8498872062801830c19088d2800119)))
private theorem edgeRate9x1352c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1352.value i v k r e g c x D+0*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x by
  simp only[EdgeRate70.value,edgeRate9x1352,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x):=by clear * - hn;omega
 obtain t25|t25:=t25
 ·linarith only[bad,height,t0,t1,t10,t11,t13,t2,t24,t25,t4,t7,t9]
 ·linarith only[bad,height,t0,t10,t11,t13,t2,t25,t4,t6,t9]
private theorem edgeRate9x1352c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1352.value i v k r e g c x D+0*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x by
  simp only[EdgeRate70.value,edgeRate9x1352,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,100),(1,-55),(2,18),(3,51),(4,-32),(6,-43),(8,22),(9,3),(10,29)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 4 (.s 0x1093408c494008204a80a079c048f59c30b2831811084000195062150971e58092050842cd0a31a212822b3a618000a0e1303ec01240e48a11674c306004250454188580682607d8000acea4800d08a208a8010b1808c104c0fa800159d30001100020203212e52430291eb38600812a0c42a4881e5084a91eb38616506328210800032a0c42a1023cb01240a11a14858634425674c3102800141c2087d8004100d1499c92ce9860c024820528390b0711039f58802b3a92003422842e602814a00d0631c1043eb0005674c00044000808ca14404080ca47ace180204a8310a9248794212849098c9340050c0036616) (.s 0x920034b3aa0210850622631060e80042c3eb01240210061045679404858a0c44cc0062013eb0004068260a4c609241674c0102941c8589123ea108523d674c0006420ca0844902461d418854796002841000400949059d50101a09820b28368518e1093074001f600920034130506416d0a31c212822b3ca026003ec0004068260a4c609241674c0102941c8589123ea108523c06425c829674c00a09a10634421025418798002841000400951608101729018668220b48d59b50030440714a0e2c408101729018668220b48d59b3004075041498e2c405106))
private theorem edgeRate9x1352c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=4) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1352.value i v k r e g c x D+0*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤18*k+51*r-69*e-43*g+100*i-55*v+29*D+37*e+22*c+3*x by
  simp only[EdgeRate70.value,edgeRate9x1352,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,100),(1,-55),(2,18),(3,51),(4,-32),(6,-43),(8,22),(9,3),(10,29)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x123ce01674c0ca1c409025439a10834228064798004000c148904b418c62ce24718120428692047562009c7acd18494308000b848246a03a8610992f2c39c58802b3412c02e50871e60c91a22081ca004261891c5880271eb3460050c12c02e91a22080ea18426c841c5880a71cb3260050a12a02c91821e80ca16424c831b58842d0442a31a91e72213000650c610b38200812a1c09e68042ad08318502b3a20013002e2480005670260064a18e44c2123c4490414008543163cb100523c855a0863426000ca18448e44c21601025439d3cd006523d670c2ce44a04620401041439a0883400c25c79a01c890ab420c62ce18594408004c00b892800159c09801928639130848f1124105002150c58f2c40121568418c39128159c300083800a2e1609601521368018a28438f59a30906480a6c71e12c02e50860cb3491a20080ea184261238b10e3c84da08629668c24a18400004258414000acd04b00b9421c79832468882072801098624716200800909b410c504b1421c7acd1800324019102636)
theorem edgeRate9x1352good (height:h=4) : edgeRate9x1352.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRate9x1352c0 base cur height pos floor
 ·exact edgeRate9x1352c1 base cur height pos floor
 ·exact edgeRate9x1352c2 base cur height pos floor
 ·exact edgeRate9x1352c3 base cur height pos floor
end
theorem extra9x1352 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=16)):EdgeHyp9x1352 x db dp fund:=by
 have heq:=row
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 edgeRate9x1352 0 (edgeRate9x1352good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x1352] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x1352
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
section
def edgeRate9x873 : EdgeRate70 :=⟨0,1716,-1716,-1011,1495,-2100,674,0,506,123⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x873c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x873.value i v k r e g c x D+31*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 suffices answer:0≤1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x873,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0 base cur (_LTe.hEqH height) pos floor (1,[(0,1495),(1,-2100),(3,1716),(4,-1716),(6,-1011),(8,506),(9,123),(10,674),(12,31)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.k 13 1 (.o 6 (.s 0x59a21428068618b10201761848140e50c3080841c680b34500426d0c31620400ec3090281ca1861010838d000566860005ca1c409861205039430c21a1882c21071a0008c0109b42850c00559a28001718710161848d40e50c30868620b0841c680b34500426d0c31620200ec3091a81ca1861010838d000566860005ca1c405861235039430c21a1882c21071a0008c0109b42850c005015992126841892820028002c3091881aa0060e02cd0a4141063690015660845a0c620a0400a000b0ba45a0628018300ab421048410d2400159a21428068618b10201761848140e50c3080841c680b34500426d0c31620400ec3090281ca1861010838d000566860005ca1c409861205039430c21a1882c21071a0008c0109b42850c00559a28001718710161848d40e50c30868620b0841c680b34500426d0c31620200ec3091a81ca1861010838d000566860005ca1c405861235039430c21a1882c21071a0008c0109b42850c005015990952126841892820141100040002c3091881aa0060e02cd0a4141063690015660250845a0c620a0404c43c010000b0ba45a0628018300ab421048410d2400119) (.s 0xc0908341038c0)) (.s (_x0 (_x0 (_xL _h2 66 1840 0x1) 1593 0x800001000000000295290193) 0 0xab2440b04573932c10410082ea05a4e2633cfa0024d1e0261ba5ab1ea0574e15869b74131d1493c958a2560145905131602cbc1a43b2f203a2d1c6a412452492d90d7e6091c32d74c34c31512dd4936067946804887c093337a90c96c8a792abe782b0292498cf3ed00910f8126637b174dd2465d854a30ce4a0bd97610b609cda5ad0b2658a70e504f2809b358a567785a24a7acf0925d7820112c24da3cc1d81e65041c42caa93007320068a700a04698b8066a5a846c2b411040ca80011d))))
private theorem edgeRate9x873c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x873.value i v k r e g c x D+31*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x873,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t4,t9]
private theorem edgeRate9x873c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x873.value i v k r e g c x D+31*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x873,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,1495),(1,-2100),(3,1716),(4,-1716),(6,-1011),(8,506),(9,123),(10,674),(12,31)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x61b48f41059c30b0191805062150971e500722b3861650020e03212ec3691e812a0a42a6dca4873cc100586d23d041600c05a0c83406425c792000b0da47ace18020480c8c128310a84b8f2800161a48e59b3004080181815052140961d50052c3491cb36614800326030a0a42812c3aa0186d23d670c2d02406460141885425c79401c8ace18594008380c84bb0da47a04a8290a9b72921cf3040161b48f58140950068320d0190971e48002b3860002200040566d869238c01021405a0883006025875401286acd04b00a8c0109b40851801802146820b180c3691e820600a04032d0841a1023c900264061674c30600859a1034e01c910b3420c6ace98614008404c80c09a800161c49058140a50001a68520e0821f48002b3a60002200040567186d23cc01025408065a10834204794010848689b1088c8340040c0036)
private theorem edgeRate9x873c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x873.value i v k r e g c x D+31*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤1716*r-1716*e-1011*g+1495*i-2100*v+674*D+506*c+123*x+31*fund by
  simp only[EdgeRate70.value,edgeRate9x873,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,1495),(1,-2100),(3,1716),(4,-1716),(6,-1011),(8,506),(9,123),(10,674),(12,31)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x61948d59b30040750c68120b0170951c50071eb3460050c02e108c3291a80ea18426bd4b0e2c42109901839228730959d10061b49041150f216153f0619f608d0842c31a704b3a618512200126c38920814a1e19fa60b3ed1004264061674a1ce48c2444d86d241045400859138c1f60802b3a6000620055869239670c05021434061a0c83020075400084b00a909b408c51421c7acd1800324021179b04a80a2069c7141982acc88030ba462859090a9f860cdb0438e2126811895993082851000950140f5000212a028b3250671c60a21ec2e91881aa0042489c40db040109501421268118928338e59930005480322e36)
theorem edgeRate9x873good (height:h=16) : edgeRate9x873.Good72 31 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRate9x873c0 base cur height pos floor
 ·exact edgeRate9x873c1 base cur height pos floor
 ·exact edgeRate9x873c2 base cur height pos floor
 ·exact edgeRate9x873c3 base cur height pos floor
end
theorem extra9x873 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 14336≤y)):EdgeHyp9x873 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr ((ac.extra75 heq).2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 edgeRate9x873 31 (edgeRate9x873good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x873] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x873
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
section Wide6Rates
set_option maxHeartbeats 14000000
section
def edgeWide6x16 : EdgeRate70 :=⟨48,506,-554,-377,576,-682,252,0,189,8⟩
variable {i v k r e w g a c x D h fund b:ℤ}
private theorem edgeWide6x16c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x16.value i v k r e g c x D+12*fund+edgeWide6x16.k*w:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=price (by clear * - t13; omega)
 suffices answer:0≤48*k+506*r-554*e-377*g+576*i-682*v+252*D+189*c+8*x+12*fund+48*w by
  simp only[EdgeRate70.value,edgeWide6x16,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,576),(1,-682),(2,48),(3,506),(4,-554),(5,48),(6,-377),(8,189),(9,8),(10,252),(12,12)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.k 13 1 (.s _h7) (.s 0x1665200845a0c624054a14405859031428c1824c6da0245908b418c480a942acc88030b2062851830498db40015992810010002916422d0631202a50ab32202c2c818a0060c12636d001522985d02d661424c14a04600840050248696000a4530b940908205a80182b410c400a0490d2c00159948021168318901528510161640c50a3060931b680916422d0631202a50ab32200c2c818a1460c12636d0005664a04004000908accb418c494080a849a45b0b2062801830ad1c36c1014438a0423522985d02d661424c14600840558490e696200a4530b94090800a087205a80182b410c40490d300011d)))
private theorem edgeWide6x16c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x16.value i v k r e g c x D+12*fund+edgeWide6x16.k*w:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤48*k+506*r-554*e-377*g+576*i-682*v+252*D+189*c+8*x+12*fund+48*w by
  simp only[EdgeRate70.value,edgeWide6x16,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(48*k+506*r-554*e-377*g+576*i-682*v+252*D+189*c+8*x+12*fund+48*w):=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t2,t24,t4,t6,t9]
private theorem edgeWide6x16c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x16.value i v k r e g c x D+12*fund+edgeWide6x16.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤48*k+506*r-554*e-377*g+576*i-682*v+252*D+189*c+8*x+12*fund+48*w by
  simp only[EdgeRate70.value,edgeWide6x16,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,576),(1,-682),(2,48),(3,506),(4,-554),(5,48),(6,-377),(8,189),(9,8),(10,252),(12,12)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x246b0cacd00b8c0943184a0028210984a8e2c048e61a59b30a0181802874085052140961d580b3661472050020c03012c91cc3481ea0842829624473ac100566d239868a1d03d400c05a0c830060258756000acd98000880010148d61959a0171812863004075042130951c5804a91ac3250cb34612800a02d0441602e12a38b0123986966cc28060600a1d02141485025875602cd9851c814008300c04b24730d207a8210a0a58911ceb040159b48e61a28740f50030168320c0180961d58002b36600022000405235669864a18c0101d405a0882c05c25471601286acd04b00a8c0109b41051801802146830b18091ec3642ad0631a510b38616800032a0c1023cc01241871674c30068600a2502941c8582607d601c910b3428c6ace98614008404c80c09a800159d49061c28941150030168420e01a0821f58002b3a60002200040523d67186ca20c01025409a0c83406420479601084869090c8b40048c0036136)
private theorem edgeWide6x16c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x16.value i v k r e g c x D+12*fund+edgeWide6x16.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤48*k+506*r-554*e-377*g+576*i-682*v+252*D+189*c+8*x+12*fund+48*w by
  simp only[EdgeRate70.value,edgeWide6x16,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,576),(1,-682),(2,48),(3,506),(4,-554),(5,48),(6,-377),(8,189),(9,8),(10,252),(12,12)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x91ec36b38606d0842a31a70451020003210c820a1c09e700b1670451020003212e91ec36820a1c42a2962493a9c1cf2c80138259c30b28801908648f61b1124095002150d25c33cc100560d23d86ce08855a10634a2006425c44902543832b400f3441548d61938f21359b30168218b28601708011040e50c1c7000271cb3260050a02c106918c3022080ca16424da4a066d821084aacc80b14188024630c1c7182a06a8590906b2009b60871c424d02312b3261050a20012a0281ea0005664c20e38a1405820d23186043d03540084834940cdb040109501421268118928338e59930005480322e36)
theorem edgeWide6x16good (height:h=16) : edgeWide6x16.GoodWide6 12 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeWide6x16c0 base cur height pos floor price
 ·exact edgeWide6x16c1 base cur height pos floor price
 ·exact edgeWide6x16c2 base cur height pos floor price
 ·exact edgeWide6x16c3 base cur height pos floor price
end
theorem widePay6x16 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (hb:h=16):WideBill6x16 x db dp fund:=by
 refine ⟨ac.tri6,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueWide6 edgeWide6x16 12 (edgeWide6x16good hb)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeWide6x16] at pay
 have cap:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 push_cast at cap dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,cap,dh,bcap,refund]
section
def edgeWide6x32 : EdgeRate70 :=⟨20,212,-232,-161,241,-285,108,286,81,1⟩
variable {i v k r e w g a c x D h fund b:ℤ}
private theorem edgeWide6x32c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x32.value i v k r e g c x D+5*fund+edgeWide6x32.k*w:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=price (by clear * - t13; omega)
 suffices answer:0≤20*k+212*r-232*e-161*g+241*i-285*v+108*D+81*c+1*x+5*fund+20*w by
  simp only[EdgeRate70.value,edgeWide6x32,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,241),(1,-285),(2,20),(3,212),(4,-232),(5,20),(6,-161),(8,81),(9,1),(10,108),(12,5)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.k 13 1 (.s (_x0 _h7 1234 0x302420e064c3d1262905668a28d9012cd141148561b60f21478270638610369128f1c20843664902a32928522d22730806116922a18638e1499b61c08f0d260a45a44e6100d040e18e35434c71c29336c1cdd71402cd940948408249840b31f30b68b09a206092607516384003)) (.s 0x2462cd1401093420c508100b30ba06a8598384a0e34048b59908001321168318928510161640c50a3061b6802a914c2e816b30a1260a50230042002812434b000522985ca0484102d400c15a08620050248696000a462cd1401093420c508100b30ba06a8598384a0e34048b59908001321168318928510161640c50a3061b6802a21c50211a914c2e816b30a1260a300420fbc90e696200a4530b94090800a087205a80182b410c40490d300011d)))
private theorem edgeWide6x32c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x32.value i v k r e g c x D+5*fund+edgeWide6x32.k*w:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤20*k+212*r-232*e-161*g+241*i-285*v+108*D+286*e+81*c+1*x+5*fund+20*w by
  simp only[EdgeRate70.value,edgeWide6x32,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(20*k+212*r-232*e-161*g+241*i-285*v+108*D+286*e+81*c+1*x+5*fund+20*w):=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t14,t2,t24,t6,t9]
private theorem edgeWide6x32c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x32.value i v k r e g c x D+5*fund+edgeWide6x32.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤20*k+212*r-232*e-161*g+241*i-285*v+108*D+286*e+81*c+1*x+5*fund+20*w by
  simp only[EdgeRate70.value,edgeWide6x32,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,241),(1,-285),(2,20),(3,212),(4,54),(5,20),(6,-161),(8,81),(9,1),(10,108),(12,5)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x245b0b8c81422cc18380a8499032002810d2c048d61959a0173091802860952084075041c580b3461271e50020a02e12091ac3241081ca06e8ca8e718200a472cdb0d0c014380c04b104a07a809810eac048e59b61a1932870802093024085010181d5800a02b346000220005664c0400401480a45b0bacc0c814218000a849903202a810d2c029)
private theorem edgeWide6x32c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x32.value i v k r e g c x D+5*fund+edgeWide6x32.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤20*k+212*r-232*e-161*g+241*i-285*v+108*D+286*e+81*c+1*x+5*fund+20*w by
  simp only[EdgeRate70.value,edgeWide6x32,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,241),(1,-285),(2,20),(3,212),(4,54),(5,20),(6,-161),(8,81),(9,1),(10,108),(12,5)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x259235864821a0862d66ca00c0501d43005c71801c7acd18494308000b848246b0c904203a863a32a39c6080291ac3202e12ab3660271e410d0431650c22080ea0038e0004e3d668c00a1805c21123586444082101d43139960ce3040538e59930028501608348c61810f20740650b4e654336c1085665034254058a0ce38c1523186040081d42c31860cdb0448c61809521268118938e59930828510000f40d50b0cdb800109501628359938e30548c61810f20740d5001ee20336c1004e39664c00a1405820d23186044081d01942c37951b608325d36)
theorem edgeWide6x32good (height:h=32) : edgeWide6x32.GoodWide6 5 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeWide6x32c0 base cur height pos floor price
 ·exact edgeWide6x32c1 base cur height pos floor price
 ·exact edgeWide6x32c2 base cur height pos floor price
 ·exact edgeWide6x32c3 base cur height pos floor price
end
theorem widePay6x32 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (hb:h=32) (hm:5*m≤400+2*y):WideBill6x32 x db dp fund:=by
 refine ⟨ac.tri6,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueWide6 edgeWide6x32 5 (edgeWide6x32good hb)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeWide6x32] at pay
 have cap:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
 have mc:=Int.cast_le (R:=ℚ).mpr hm
 push_cast at cap dh mc
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,cap,dh,bcap,refund,mc,ac.yd]
section
def edgeWide6x33 : EdgeRate70 :=⟨8,84,-92,-63,97,-114,43,0,32,6⟩
variable {i v k r e w g a c x D h fund b:ℤ}
private theorem edgeWide6x33c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x33.value i v k r e g c x D+2*fund+edgeWide6x33.k*w:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=price (by clear * - t13; omega)
 suffices answer:0≤8*k+84*r-92*e-63*g+97*i-114*v+43*D+32*c+6*x+2*fund+8*w by
  simp only[EdgeRate70.value,edgeWide6x33,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,97),(1,-114),(2,8),(3,84),(4,-92),(5,8),(6,-63),(8,32),(9,6),(10,43),(12,2)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.k 13 1 (.s 0xc0908341038c008301421268518a28659a10161748040d50b3071c680106028424d0a31450cb34200c2e91881aa1660e38d0005668a0400400084180a0882cd1093428c5140b0ba46206a801838e340055992116831882810028002c3491a50281ca04610d0c41602e1083aa01865231668a01035404c1da1482805820c716000acd1093420c494100140010108301421268518a28659a10161748040d50b3071c680106028424d0a31450cb34200c2e91881aa1660e38d0005668254849a10624a0805044001000084180a1093428c51432cd080b0ba46206a801838e3400559909421168318828101310f0040002c3491a50281ca04610d0c41602e1083aa01865231668a01035404c1da1482805820c716000acd04a9093420c494100a0880020001011919) (.s 0x59a28221268418a10001661748c40d50b3070941c680c3291881ab34a1660e50230042402c12838b0005865230a04849035400c1da10628058250716000acd1411093420c508000b30ba46206a8598384a0e34009411028161848c40d59a50b30718021215e3c738b1005864a0405825043d230849035400c1da106287180008cacc0408091083410c414208030aa45205a849828d34001510f28061748b40c59950a3061812110821b60012621e500c2e916818b32a1460c3024222bc70e6d620a8080a08730b245108205a80182b410c40408d2c00119)))
private theorem edgeWide6x33c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x33.value i v k r e g c x D+2*fund+edgeWide6x33.k*w:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤8*k+84*r-92*e-63*g+97*i-114*v+43*D+32*c+6*x+2*fund+8*w by
  simp only[EdgeRate70.value,edgeWide6x33,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(8*k+84*r-92*e-63*g+97*i-114*v+43*D+32*c+6*x+2*fund+8*w):=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t10,t11,t13,t2,t24,t4,t6,t9]
private theorem edgeWide6x33c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x33.value i v k r e g c x D+2*fund+edgeWide6x33.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤8*k+84*r-92*e-63*g+97*i-114*v+43*D+32*c+6*x+2*fund+8*w by
  simp only[EdgeRate70.value,edgeWide6x33,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,97),(1,-114),(2,8),(3,84),(4,-92),(5,8),(6,-63),(8,32),(9,6),(10,43),(12,2)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x61748b1902845983074000155022110931a580c30918b3261002c30050a80ca0642412836b01664c20e38a00410058251861231035408848ba8f1cdb040161959a48d1802863024075012130170951c580c32b3491a32450c60480ea0242602e10038b001405664c0004400080b0ba458c81422cc18020280aa811088498d2c029)
private theorem edgeWide6x33c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=32) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x33.value i v k r e g c x D+2*fund+edgeWide6x33.k*w:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤8*k+84*r-92*e-63*g+97*i-114*v+43*D+32*c+6*x+2*fund+8*w by
  simp only[EdgeRate70.value,edgeWide6x33,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,97),(1,-114),(2,8),(3,84),(4,-92),(5,8),(6,-63),(8,32),(9,6),(10,43),(12,2)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0xc34b3691c81e610d0642831870450e20003010aa1a09d70003012c522428d06318b38c3491c70460e810a1ac8024eb440161a68321418c01809628511148e38230758a40850004eb800138259b30028701808561a48e11240850d2141525833ac1055860849a04628058200a0c43d230e38c1566901942c136e0004058441664a0020d861230e38c1503542c84852a09b608c3091812a81ad0242431271cb3261050a20001ea1619b70002b3261071c50a02c106c3021e91881aa004240941b60802d02424312c30b3260071c50a02c10621e91881aa1609b700325d36)
theorem edgeWide6x33good (height:h=32) : edgeWide6x33.GoodWide6 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeWide6x33c0 base cur height pos floor price
 ·exact edgeWide6x33c1 base cur height pos floor price
 ·exact edgeWide6x33c2 base cur height pos floor price
 ·exact edgeWide6x33c3 base cur height pos floor price
end
theorem widePay6x33 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (hb:h=32):WideBill6x33 x db dp fund:=by
 refine ⟨ac.tri6,?_⟩
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueWide6 edgeWide6x33 2 (edgeWide6x33good hb)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeWide6x33] at pay
 have cap:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
 push_cast at cap dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,cap,dh,bcap,refund]
section
def edgeWide6x64 : EdgeRate70 :=⟨160,1668,-1828,-1265,1899,-2252,844,0,633,0⟩
variable {i v k r e w g a c x D h fund b:ℤ}
private theorem edgeWide6x64c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=64*b ∧ 1≤b) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x64.value i v k r e g c x D+40*fund+edgeWide6x64.k*w:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22⟩:=cur
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=price (by clear * - t13; omega)
 suffices answer:0≤160*k+1668*r-1828*e-1265*g+1899*i-2252*v+844*D+633*c+40*fund+160*w by
  simp only[EdgeRate70.value,edgeWide6x64,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(160*k+1668*r-1828*e-1265*g+1899*i-2252*v+844*D+633*c+40*fund+160*w):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (0:ℤ)
 ·linarith only[t12,t4,t5,zz0]
 ·obtain zz1|zz1:=lt_or_ge ((r-e)/2) (1:ℤ)
  ·obtain t16|t16:=t16
   ·obtain t15|t15:=t15
    ·obtain t21|t21|t21:=t21
     ·linarith only[height,t1,t12,t15,t2,t21,t4,t6,zz1]
     ·linarith only[bad,zero9,height,t11,t12,t13,t14,t16,t2,t21,t4,t9,zz0]
     ·obtain t22|t22|t22:=t22
      ·linarith only[bad,pos,t0,t12,t13,t16,t21,t22,t9,zz0]
      ·linarith only[height,t21,t22]
      ·linarith only[bad,zero9,height,t11,t12,t13,t14,t16,t2,t22,t4,t9,zz0]
    ·obtain t21|t21|t21:=t21
     ·linarith only[height,t12,t15,t21,t4,zz1]
     ·linarith only[bad,zero9,height,t11,t12,t13,t14,t16,t2,t21,t4,t9,zz0]
     ·obtain t22|t22|t22:=t22
      ·linarith only[bad,pos,t0,t12,t13,t16,t21,t22,t9,zz0]
      ·linarith only[height,t21,t22]
      ·linarith only[bad,zero9,height,t11,t12,t13,t14,t16,t2,t22,t4,t9,zz0]
   ·linarith only[t12,t16,t4,zz1]
  ·obtain t15|t15:=t15
   ·obtain t22|t22|t22:=t22
    ·linarith only[bad,pos,t0,t12,t13,t15,t2,t22,t4,t6,t9,zz1]
    ·linarith only[bad,height,pos,t11,t13,t15,t2,t22,t4,t6,t7,t9]
    ·linarith only[bad,zero9,height,t0,t11,t12,t13,t14,t2,t22,t4,t9,zz1]
   ·obtain t22|t22|t22:=t22
    ·linarith only[bad,pos,t0,t12,t13,t15,t2,t22,t4,t9,zz1]
    ·linarith only[bad,height,pos,t0,t11,t13,t15,t2,t22,t4,t9]
    ·linarith only[bad,zero9,height,t0,t11,t12,t13,t14,t2,t22,t4,t9,zz1]
private theorem edgeWide6x64c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=64*b ∧ 1≤b) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x64.value i v k r e g c x D+40*fund+edgeWide6x64.k*w:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤160*k+1668*r-1828*e-1265*g+1899*i-2252*v+844*D+633*c+40*fund+160*w by
  simp only[EdgeRate70.value,edgeWide6x64,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(160*k+1668*r-1828*e-1265*g+1899*i-2252*v+844*D+633*c+40*fund+160*w):=by clear * - hn;omega
 linarith only[bad,floor,height,t0,t11,t13,t2,t24,t4,t6,t9]
private theorem edgeWide6x64c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=64*b ∧ 1≤b) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x64.value i v k r e g c x D+40*fund+edgeWide6x64.k*w:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤160*k+1668*r-1828*e-1265*g+1899*i-2252*v+844*D+633*c+40*fund+160*w by
  simp only[EdgeRate70.value,edgeWide6x64,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(160*k+1668*r-1828*e-1265*g+1899*i-2252*v+844*D+633*c+40*fund+160*w):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (1:ℤ)
 ·obtain zz1|zz1:=lt_or_ge ((r-e)/2) (0:ℤ)
  ·linarith only[t12,t4,t5,zz1]
  ·obtain t26|t26:=t26
   ·obtain t27|t27:=t27
    ·obtain t17|t17|t17:=t17
     ·linarith only[bad,height,pos,t0,t12,t16,t17,t24,t26,t27,zz1]
     ·obtain t30|t30|t30|t30:=t30
      ·linarith only[bad,height,pos,t0,t12,t16,t17,t2,t24,t25,t27,t30,t4,t9,zz1]
      ·linarith only[bad,height,pos,t0,t12,t17,t24,t27,t30,t9,zz1]
      ·linarith only[height,t1,t12,t13,t2,t24,t30,t4,t7,t8,zz0]
      ·linarith only[bad,height,pos,t0,t13,t16,t2,t24,t25,t30,t4]
     ·linarith only[bad,height,pos,t0,t12,t13,t17,t24,t26,t27,zz1]
    ·linarith only[t12,t27,t4,zz0]
   ·linarith only[height,t1,t12,t2,t26,t4,zz0]
 ·obtain t26|t26:=t26
  ·obtain t17|t17|t17:=t17
   ·linarith only[bad,height,pos,t0,t12,t16,t17,t2,t24,t26,zz0]
   ·obtain t30|t30|t30|t30:=t30
    ·linarith only[height,t17,t30]
    ·linarith only[bad,height,pos,t0,t12,t17,t2,t24,t30,t9,zz0]
    ·linarith only[bad,height,pos,t0,t13,t2,t24,t28,t30,t4,t7,t8,t9]
    ·linarith only[bad,height,pos,t0,t13,t16,t2,t24,t25,t30,t4]
   ·linarith only[bad,height,pos,t0,t13,t17,t2,t24,t25,t4,t5]
  ·obtain t15|t15:=t15
   ·linarith only[bad,height,pos,t0,t15,t16,t2,t24,t25,t26,t4]
   ·obtain t30|t30|t30|t30:=t30
    ·linarith only[height,t15,t30]
    ·linarith only[bad,height,pos,t0,t12,t15,t16,t2,t24,t30,zz0]
    ·linarith only[bad,height,pos,t0,t13,t16,t2,t24,t28,t30,t4,t7,t8]
    ·linarith only[bad,height,pos,t0,t13,t16,t2,t24,t25,t30,t4]
private theorem edgeWide6x64c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=64*b ∧ 1≤b) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeWide6x64.value i v k r e g c x D+40*fund+edgeWide6x64.k*w:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤160*k+1668*r-1828*e-1265*g+1899*i-2252*v+844*D+633*c+40*fund+160*w by
  simp only[EdgeRate70.value,edgeWide6x64,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(160*k+1668*r-1828*e-1265*g+1899*i-2252*v+844*D+633*c+40*fund+160*w):=by clear * - hn;omega
 obtain zz0|zz0:=lt_or_ge ((r-e)/2) (90:ℤ)
 ·obtain zz1|zz1:=lt_or_ge i (1:ℤ)
  ·obtain t18|t18|t18|t18:=t18
   ·linarith only[bad,height,pos,t0,t11,t12,t18,t24,t25,t4,t7,t8,t9,zz0,zz1]
   ·linarith only[bad,height,pos,t0,t13,t18,t2,t24,t25,t4,t7,t8,t9]
   ·linarith only[height,t1,t12,t13,t18,t24,t4,t7,t8,zz0,zz1]
   ·linarith only[bad,height,pos,t0,t1,t11,t16,t18,t24,t25,t4,t8,t9]
  ·obtain zz2|zz2:=lt_or_ge ((r-e)/2) (89:ℤ)
   ·obtain t18|t18|t18|t18:=t18
    ·linarith only[bad,height,pos,t0,t11,t18,t2,t24,t25,t4,t7,t8,t9,zz1]
    ·linarith only[bad,height,pos,t0,t13,t18,t2,t24,t25,t4,t7,t8,t9,zz1]
    ·linarith only[height,t1,t12,t13,t18,t2,t24,t4,t7,t8,zz2]
    ·linarith only[bad,height,pos,t1,t11,t16,t18,t24,t25,t4,t8,t9,zz1]
   ·obtain zz3|zz3:=lt_or_ge b (2:ℤ)
    ·obtain t15|t15:=t15
     ·linarith only[bad,height,pos,t0,t11,t15,t2,t24,t25,t4,t7,t8,t9,zz1]
     ·linarith only[bad,height,pos,t11,t12,t15,t2,t24,t4,t7,t8,t9,zz1,zz2,zz3]
    ·linarith only[height,t1,t12,t13,t2,t24,t25,t4,t8,zz0,zz3]
 ·obtain zz1|zz1:=lt_or_ge b (2:ℤ)
  ·obtain t15|t15:=t15
   ·linarith only[bad,height,pos,t0,t11,t15,t16,t2,t24,t25,t4,t6,t8]
   ·obtain t23|t23|t23|t23:=t23
    ·linarith only[height,t15,t23]
    ·linarith only[bad,height,pos,t0,t12,t15,t2,t23,t24,t4,t7,t8,t9,zz0,zz1]
    ·linarith only[bad,height,pos,t0,t11,t13,t2,t23,t24,t4,t7,t8,t9]
    ·linarith only[bad,height,pos,t0,t11,t12,t15,t16,t2,t23,zz0,zz1]
  ·obtain t15|t15:=t15
   ·linarith only[bad,height,pos,t0,t11,t15,t2,t24,t25,t4,t7,t8,t9,zz1]
   ·obtain t18|t18|t18|t18:=t18
    ·linarith only[height,t15,t18,zz1]
    ·linarith only[bad,floor,height,t1,t13,t18,t2,t24,t25,t4,t7,t8,t9,zz1]
    ·obtain t27|t27:=t27
     ·linarith only[bad,height,pos,t0,t11,t13,t18,t24,t27,t4,t7,t8,t9,zz1]
     ·linarith only[bad,height,pos,t0,t11,t13,t18,t2,t24,t27,t4,t7,t9,zz1]
    ·linarith only[bad,floor,height,t1,t11,t15,t18,t2,t24,t25,t4,t8,t9,zz1]
theorem edgeWide6x64good (height:h=64*b ∧ 1≤b) : edgeWide6x64.GoodWide6 40 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeWide6x64c0 base cur height pos floor price
 ·exact edgeWide6x64c1 base cur height pos floor price
 ·exact edgeWide6x64c2 base cur height pos floor price
 ·exact edgeWide6x64c3 base cur height pos floor price
end
theorem widePay6x64 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (hb:h=64 ∨ h=128 ∨ h=256):WideBill6x64 x db dp fund:=by
 refine ⟨ac.tri6,?_⟩
 have gap:∃ b:ℤ,h=64*b ∧ 1≤b:=by
  rcases hb with hb|hb|hb
  ·exact ⟨1,by omega⟩
  ·exact ⟨2,by omega⟩
  ·exact ⟨4,by omega⟩
 obtain ⟨b6,h6⟩:=gap
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueWide6 edgeWide6x64 40 (edgeWide6x64good h6)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeWide6x64] at pay
 have cap:=Int.cast_le (R:=ℚ).mpr pay
 have dh:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
 push_cast at cap dh
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,cap,dh,bcap,refund]
end Wide6Rates

theorem uB8j {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=16)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyC (uB9K (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyC] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 32≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 left;refine ⟨extra9x1228 ac row,extra9x1352 ac row,?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux7 0 (uB74 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux7] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -4 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8q {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y)):up6 x db dp fund:=by
 have edge78:=edgeFee78s1435 ac row
 have ext74:=uCCV ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyD (uB9R (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyD] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 have rate79:=edge79uCd5pay ac (by clear * - hh₀ hh; omega) (by
  have ceil79:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at ceil79
  unfold yDegree at yd
  linarith only[ceil79,yd])
 right;left;refine ⟨rate79,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F1057 0 (Q75F1057good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F1057] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·exact edge78
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxp (uBUT (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxp] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (uApZ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxo (uBUS (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxo] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (uApa (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 64≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤18560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8r {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=32 ∧ 18624≤y)):up6 x db dp fund:=by
 have edge78:=edgeFee78s1476 ac row
 have ext74:=uCCb ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyK (uB9S (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyK] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 have rate79:=edge79uCeCpay ac (by clear * - hh₀ hh; omega) (limit79:=((33826+129*(x 15-2*x 19))/256)) (by
  have ceil79:=Int.cast_le (R:=ℚ).mpr (ac.cap32y79 hh yl)
  push_cast at ceil79
  unfold yDegree at yd
  linarith only[ceil79,yd])
 right;right;left;refine ⟨rate79,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F1095 0 (Q75F1095good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F1095] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·exact edge78
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvF (uApZ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvF] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvG (uApa (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvG] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -8 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 18624≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8s {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ y≤2560)):up6 x db dp fund:=by
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yh⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyL (uB9T (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyL] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee high
 right;right;right;left
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 128≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2560 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have sharper:=ac.extra75 (by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr (show 20*m≤40+11*y by omega)
  push_cast at cash ds fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart0x70

section ProofsTEdgePart3x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl


set_option maxHeartbeats 5300000
section
def edgeRate9x1079 : EdgeRate70 :=⟨8,932,-927,-566,542,-1813,378,1959,289,90⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x1079c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1079.value i v k r e g c x D+17*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 suffices answer:0≤8*k+932*r-927*e-566*g+542*i-1813*v+378*D+289*c+90*x+17*fund by
  simp only[EdgeRate70.value,edgeRate9x1079,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0 base cur (_LTe.hEqH height) pos floor (1,[(0,542),(1,-1813),(2,8),(3,932),(4,-927),(6,-566),(8,289),(9,90),(10,378),(12,17)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.k 13 1 (.s 0x302420d040e30084966420c051a14628a1840585d20103542cc1c6da02cc90904180a3428c514308030ba46206a859838db40015992126841892820028002b3202c10651e322c3091881aa0060ed0a4146810cdb0405598211683188281002800242402a21ec2e916818a0060cd0831210434b000484966420c051a14628a1840585d20103542cc1c6da02cc90904180a3428c514308030ba46206a859838db4001599095212684189282014110004000250402c10621e322c3091881aa0060ed0a41436c0015660250845a0c620a0404c43c01000094080a8410870c830ba45a062801833421048d300011919) (.s 0x845661a0c624054a14405859201031428c1824c69a02cc108b418c480a94288030b245a062851830498d3400128201509361748b40c59850a30621118034706696200acc10900a8499473418c4b0b245a062801831a04334c1014a0405024985922902d65d424c14840600d1a1995880242202821cc2c914816a0060ad0431012432b0004845661a0c624054a14405859201031428c1824c69a02cc108b418c480a94288030b245a062851830498d340015982810010002424b30d0631202a50a202c2e916818a0060c12634d001585922902d65d424c14840a0405043860024865800090880a08730b245205a80182b410c40490cac0011d)))
private theorem edgeRate9x1079c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1079.value i v k r e g c x D+17*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*fund by
  simp only[EdgeRate70.value,edgeRate9x1079,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t6,t9]
private theorem edgeRate9x1079c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1079.value i v k r e g c x D+17*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*fund by
  simp only[EdgeRate70.value,edgeRate9x1079,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2g base cur (_LTe.hEqH height) pos floor gi (1,[(0,542),(1,-1813),(2,8),(3,932),(4,1032),(6,-566),(8,289),(9,90),(10,378),(12,17)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x1509328e19061848b599307400502206342066d6200b84a9482cd9848c030d246a072821041a1833ab1005ce3d66cc24a00414255869235039410820f0901d6080203012c522300b38c3691c81ea026044126870cf2c419328701808059c61b48e40f5013022093488679620280acd980008800159a30100100520202a12651c320c30b3291660080aa0440c6840cdac429)
private theorem edgeRate9x1079c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=128) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1079.value i v k r e g c x D+17*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤8*k+932*r-927*e-566*g+542*i-1813*v+378*D+1959*e+289*c+90*x+17*fund by
  simp only[EdgeRate70.value,edgeRate9x1079,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3g base cur (_LTe.hEqH height) pos floor gi (1,[(0,542),(1,-1813),(2,8),(3,932),(4,1032),(6,-566),(8,289),(9,90),(10,378),(12,17)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x38e09559b30068120718a28501610f61948c40650b1c70071cb3460050a12a00621ec3291880ca1640e2cd258338c1084e45678c01a0880c634a2000425c44987123d0254387dc004c00b90ab420c61431c8ace980042402168520619038209a28930b58e10061e49240c5110ca73ebb5134461f4922185a030e40c51100468718f38228b100095151380013825a130368520619028b01c09a11561f49240c5002270002704134512616b4022cc3c924818a2240c2fde00729c0d12c81539259f30168320418e28901a08011361d49040a50f207000200242ad0831813050c722b3a600109008440825c058a44615601869238e40c1d03d434808fc9c14f30439021468118b59c30a2871000970161150002b3812c50a72060e222c3491c81ea004042cfe1142cea6d5f9e5900212e02c428d0231650a720b386000e9006436b3609601529018458061948d38f30640e50c2143f26c53ac10e3c805a0862966cc24a1840006025841400084b2cd80a9421c798308830ca46a0728010a2e91219d60802402030d0431412c50871eb366000c9006444836c36)
theorem edgeRate9x1079good (height:h=128) : edgeRate9x1079.GoodG9 17 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor _cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRate9x1079c0 base cur act height pos floor
 ·exact edgeRate9x1079c1 base cur act height pos floor
 ·exact edgeRate9x1079c2 base cur act height pos floor
 ·exact edgeRate9x1079c3 base cur act height pos floor
end
theorem extra9x1079 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤y-1016)):EdgeHyp9x1079 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (row.2.2.2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x1079 17 (edgeRate9x1079good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x1079] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x1079
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
theorem uB8m {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤y-1016)):up6 x db dp fund:=by
 have wide6:=widePay6x64 ac (by have eq6:=ac.hh; clear * - eq6 row; omega)
 have x9e1079:=extra9x1079 ac row
 have ext74:=uCCY ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyG (uB9N (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyG] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 have rate79:=edge79uCd8pay ac (by clear * - hh₀ hh; omega) (by
  have ceil79:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at ceil79
  unfold yDegree at yd
  linarith only[ceil79,yd])
 right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨rate79,wide6,x9e1079,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F878 1378 (Q75F878good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F878] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E850 138 (Q75E850good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E850] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux9 1 (uB8I (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux9] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (uApX (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxj (uBUN (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxj] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (uApY (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 1024≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3072 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyT 1 (uB9j (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyT] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8n {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=512 ∧ 4096≤y)):up6 x db dp fund:=by
 have wide6:=widePay6x64 ac (by have eq6:=ac.hh; clear * - eq6 row; omega)
 have ext74:=uCCZ ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyH (uB9O (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyH] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨wide6,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E887 13826 (Q75E887good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E887] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨⟨by linarith only[low,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvD (uApX (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvD] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvE (uApY (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvE] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyU 2 (uB9o (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyU] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -128 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]



set_option maxHeartbeats 7200000
section
def edgeRate9x1160 : EdgeRate70 :=⟨0,599,-599,-360,532,-1198,240,1196,180,21⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x1160c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g → i≤e) (cash9:g=0 → 20*k+10*w-30*r-60-46*i≤fund) (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1160.value i v k r e g c x D+8*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:0≤599*r-599*e-360*g+532*i-1198*v+240*D+180*c+21*x+8*fund by
  simp only[EdgeRate70.value,edgeRate9x1160,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,532),(1,-1198),(3,599),(4,-599),(6,-360),(8,180),(9,21),(10,240),(12,8)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.k 13 1 (.s 0xc0908341038c059a01621268518a28610161748040d50b3070831c68002c424d0a31450cb34200c2e91881aa1660e10638d0005668a04004000b0ca46206a8018380b3429050418e240055992116831882810028002c30916818a0060c02ad084121043690005668058849a14628a1840585d20103542cc1c20c71a000b1093428c51432cd08030ba46206a859838418e3400159a2810010002c3291881aa0060e02cd0a4141063890015664250845a0c620a0404c43c010000b0c245a0628018300ab421048410da40011919) (.s (_x0 (_xR _h2 78 1449 0x78849270a19c00558c193) 4 0xab2460b04573d32c104100b2800990f3e80093479c9869969a7b6633a1405604a0113560016c65431033432105905209602cbe1a43b2f203a2d1c6a412452494d90d7e6491c32d74c34c31512dd4936067946804887c0d330be345ae986986286982b0292498cf3ed00910f81a66378992d764b04028309ba49808819c5b259e4be19684d5a13add3aa064eba024975d4ca10f61e501707696b0101f1b45d20c89a782b653282e31011b84061b))))
private theorem edgeRate9x1160c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g → i≤e) (cash9:g=0 → 20*k+10*w-30*r-60-46*i≤fund) (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1160.value i v k r e g c x D+8*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*fund by
  simp only[EdgeRate70.value,edgeRate9x1160,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t9]
private theorem edgeRate9x1160c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g → i≤e) (cash9:g=0 → 20*k+10*w-30*r-60-46*i≤fund) (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1160.value i v k r e g c x D+8*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*fund by
  simp only[EdgeRate70.value,edgeRate9x1160,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2g base cur (_LTe.hEqH height) pos floor gi (1,[(0,532),(1,-1198),(3,599),(4,597),(6,-360),(8,180),(9,21),(10,240),(12,8)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x61948c59a3084001810165030942071c500c3491a81cb3602e612300a0812a4103aa0005c25566ce3cc24a0041586923501d40c82055ac80e758200b0d246ac0a03a8000b84a9040c10ea400159b300011000202c32918b0080c30202ca0612840e3890095865231668c2100005864540c20481c714030d246a072cd80b9848c028210c0410ea8001709559b38f30928010561a48d407503208156b2039d60802c3491a81cb0060202e1044103243a9000566cc0004400080b0ca462c02030c880b28190b8408e2402509)
private theorem edgeRate9x1160c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g → i≤e) (cash9:g=0 → 20*k+10*w-30*r-60-46*i≤fund) (height:h=256) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1160.value i v k r e g c x D+8*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤599*r-599*e-360*g+532*i-1198*v+240*D+1196*e+180*c+21*x+8*fund by
  simp only[EdgeRate70.value,edgeRate9x1160,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3g base cur (_LTe.hEqH height) pos floor gi (1,[(0,532),(1,-1198),(3,599),(4,597),(6,-360),(8,180),(9,21),(10,240),(12,8)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x2c128c32918b3660080ca1640ed0231438b00e39668c00a1405820d86523101942c81c54fca86716210acf9869c994504d00408030ea48a05a8810607b3642c10e0967cc34a28400251a1883987924502d440bbc4c8634972d0b080161e4915a030340b50020568418f01b0992158002726b3e600514036110c3c922816a204182a7e68342b105587123d678c0502543806480da086342007d60009c82ce18014380c042b0da472042869048a9f970cf2c42159c30a39028709700510061a48e40850d2090f66079821c810a3408c5ace18514388004b80b08a800101809628539030758a61b48e4085002020f6d3819e58802720b3860050e03010ac3691c810a1a4122a7e5c33cb10645ce3659b30938f28609600410061948d40750c2080f65c75821c7900b410c52cd98494308004b00a882800101709528438f30658961a48d4075002140f6d3619d5880271eb3660050c02e108c3491a80ea184102a7e5833ab10644485cf36)
theorem edgeRate9x1160good (height:h=256) : edgeRate9x1160.GoodG9 8 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRate9x1160c0 base cur act cash9 height pos floor
 ·exact edgeRate9x1160c1 base cur act cash9 height pos floor
 ·exact edgeRate9x1160c2 base cur act cash9 height pos floor
 ·exact edgeRate9x1160c3 base cur act cash9 height pos floor
end
theorem extra9x1160 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y)):EdgeHyp9x1160 x db dp fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (row.2.2.2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x1160 8 (edgeRate9x1160good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x1160] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x1160
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
theorem uB8o {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y)):up6 x db dp fund:=by
 have wide6:=widePay6x64 ac (by have eq6:=ac.hh; clear * - eq6 row; omega)
 have x9e1160:=extra9x1160 ac row
 have ext74:=uCCa ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyI (uB9P (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyI] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2048≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤2048 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨wide6,x9e1160,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F954 8394 (Q75F954good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F954] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E773 0 (Q75E773good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E773] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E924 138 (Q75E924good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E924] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxk (uBUO (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxk] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2048≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤2048 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyV 1 (uB9t (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyV] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]



set_option maxHeartbeats 7200000
section
def edgeRate9x1200 : EdgeRate70 :=⟨0,4425,-4425,-2652,3861,-8000,1768,0,1326,255⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate9x1200c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g → i≤e) (cash9:g=0 → 20*k+10*w-30*r-60-46*i≤fund) (height:h=256 ∨ 512≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1200.value i v k r e g c x D+38*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=cash9 (by clear * - t13;omega)
 suffices answer:0≤4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund by
  simp only[EdgeRate70.value,edgeRate9x1200,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.h256H height) pos floor zero9 (1,[(0,3861),(1,-8000),(3,4425),(4,-4425),(6,-2652),(8,1326),(9,255),(10,1768),(12,38)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.k 13 1 (.o 6 (.s 0x58221301768618b28710161848040e50c3080841b68042602ed0c31650eb04200c3091a81ca1861010836d0005608a04004000b0d246a0728018400bb431058420da40055812126841892820028002c3291881aa0060e02cd0a4141063490005608850061a1c630a2040586520103d434c2421471a010a00c3438c61442c108030ca47207a869848428e340015822810010002c3691c81ea00612030d0e41810a389001560484da14628a0c00a000b0d246a0728018400bb431058420da40011958221301768618b28710161848040e50c3080841b68042602ed0c31650eb04200c3091a81ca1861010836d000560825884da14628a0c054444010000b0d246a0728018400bb431058420da40055810952126841892820141100040002c3291881aa0060e02cd0a4141063490005608850061a1c630a2040586520103d434c2421471a010a00c3438c61442c108030ca47207a869848428e3400158209721468618b2840161120040002c3691c81ea00612030d0e41810a389001560425884da14628a0c054444010000b0d246a0728018400bb431058420da40011919) (.s 0xc0908341038c0)) (.o 7 (.s 0x1608a0c851a1863040406186520103d434c2425871a0141ac10c208000c30ca47207a8698490a04b0e3000158228501811218061948e40f50d3092140961c60002c3691c81ea00612d0c41803012c3890015604a1005c444601861235039430c2084c2546d8000b0d246a0728018434290580b84a8da400158228421568718d10101961a48041050e30a0971d680508b0430a200032c3491e820a1c61442a12e3ac0005608a1806444c60186923d041438c2885425c758000b0e247a0828018534390680c84b8ea400558128501811218061948e40f50d3092140961c60002c3691c81ea00612d0c41803012c389000465231600848059a10628a1840585d03542cc1c20869a010900b3420c51432c030ba46206a859838413fd0234c1004849a1062960405985d23103542cc1c2083fb4006fa861a5900242402cd0831450ca00b16202c2e91881a60e10434d001586122d030a0884405443da0c625601428c1820465a00094100a887908b418c4b0b245a062801830408cb000119) (.s 0x2c114190a3430c608080c30ca40207a8698484b0e34021468618c01828858210061948e40f50d3090961c68002b04502002000586d23903d400c25a18830060258712002b0d246a072c0a861841420c010980b84a8dac00161a48d40e50030868520b0170951b48002b0450842ad0e31a202032c34900820a1c61412e3ad00855a1c634064a2560840186923d041438c2825c75a000ac1140800800161c48f41050030a68720d0190971d4800ac3691c81eb02a1a61250a30042803012c38b000586d23903d400c25a188300602587120008ca462c010900b3420c5143080b0ba06a859838410d34021201668418a28658061748c40d50b3070827fa046982009093420c52c080b04130ba46206a859839ed2800df51e19a59002c3291881aa0060ed0841402c128349001586122d030a08845a0c625601428c18054204658000b0c245a0628018334190480a8498ca400119))))
private theorem edgeRate9x1200c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g → i≤e) (cash9:g=0 → 20*k+10*w-30*r-60-46*i≤fund) (height:h=256 ∨ 512≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1200.value i v k r e g c x D+38*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund by
  simp only[EdgeRate70.value,edgeRate9x1200,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund):=by clear * - hn;omega
 obtain height|height:=height
 ·linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t4,t9]
 ·linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t4,t9]
private theorem edgeRate9x1200c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g → i≤e) (cash9:g=0 → 20*k+10*w-30*r-60-46*i≤fund) (height:h=256 ∨ 512≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1200.value i v k r e g c x D+38*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund by
  simp only[EdgeRate70.value,edgeRate9x1200,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2g base cur (_LTe.h256H height) pos floor gi (1,[(0,3861),(1,-8000),(3,4425),(4,-4425),(6,-2652),(8,1326),(9,255),(10,1768),(12,38)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1088c8340040c0) (.k 13 1 (.s 0x300426d021430160426005c600855a0c30c030ea482c118620010b00d3428c72838418f2c009a01958330d1802176850e38013403222a42ed0a31c512726b0661a00a0005879245049600c0406da1883c2107d2000ac198000880010161d49058040a50101a68520e0831e4804212b0213203030042cd081a601879245608c3500085c06da1863d4202107d6004d80d2c19870c010c343079c009b01a11621868618f28a39458330e0050002c3e924826b00602038d0e42010a409000560cc0004400080b0f248ac0205a8080db431078420fa4021092d09) (.s 0x61c48f41058230b0191805062150971d500722b0461650020e03212ec3891e820a0c42aaafe4873ac100587123d609400064604c1902485425c754000b0e247ac118020480c8c0a8310a84b8ea800161c48f58230b40021568318d0195060971d580c3a920822b06618034300a0e42c1303ca00e4960cc30a0042006826187524104541c85955fc98e798200b0ea48208ac0180b4210700d04c0f24001583300011000202c3891eb00812a02d0641a03212e3a9009435875241045608c3006860141c85826079401c92c118614008400d04c30ea48208a8390b2abf931cf3040161d49058250001a18130740a2160981e50002c3a920b04600814034302a0e42c1303ca0005875241608c31000859a1063806941c260796030f248a092c198680d8c028410b84c8fa8039358330d28010901b09961e491412508217557f2839f60802c3c922824b00602d0a41e0361323e9000560cc0004400080b0ea482c0205280b4210700d04c0f240250d31)))
private theorem edgeRate9x1200c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g → i≤e) (cash9:g=0 → 20*k+10*w-30*r-60-46*i≤fund) (height:h=256 ∨ 512≤h) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate9x1200.value i v k r e g c x D+38*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤4425*r-4425*e-2652*g+3861*i-8000*v+1768*D+1326*c+255*x+38*fund by
  simp only[EdgeRate70.value,edgeRate9x1200,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3g base cur (_LTe.h256H height) pos floor gi (1,[(0,3861),(1,-8000),(3,4425),(4,-4425),(6,-2652),(8,1326),(9,255),(10,1768),(12,38)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x60258e40a14c1d628401869239021434850d4f408671821c0984ac608100d04c30ea4820528790b0ef3936418f2c801939130858b10108061c48f40950e2151de724c821d590020203012c50a72060eb14222c3491c810a004284d5a04718200ac0980010801961b48e58130240850d68320c0180961c50042c32918d0242431402c12850671c60ab0080ca1634d008425c058851a0c62ca14e41600c281d201c090cac2182b430c814508000e30f249209a8884d1038068721818f38258330e28b10009561f492413511146da9a2d03440138121958430568619028a01c11661e49241350009a2070002b066000a2005587524104560943cc0c069a10838200794000909c798310980bb40b0d2c0246a0728604aae778316e71649b5904212c02a426d0231450871eb006120c90160406425ca1840186d23ce44c210414388553f9214eb0439121568318c58130b2881000980171250002b0203212e50c722610c3891e820a0042a19622c75620084c00b90ab418c61431c8ac09800424019251738d85cf36)
theorem edgeRate9x1200good (height:h=256 ∨ 512≤h) : edgeRate9x1200.GoodG9 38 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor cash9
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRate9x1200c0 base cur act cash9 height pos floor
 ·exact edgeRate9x1200c1 base cur act cash9 height pos floor
 ·exact edgeRate9x1200c2 base cur act cash9 height pos floor
 ·exact edgeRate9x1200c3 base cur act cash9 height pos floor
end
section
def edgeRate78s5126 : EdgeRate70 :=⟨0,2357,-2356,-1414,2052,-2883,943,2884,30000,158⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem edgeRate78s5126c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (height:h=512) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate78s5126.value i v k r e g c x D+40*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 suffices answer:0≤2357*r-2356*e-1414*g+2052*i-2883*v+943*D+30000*c+158*x+40*fund by
  simp only[EdgeRate70.value,edgeRate78s5126,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0 base cur (_LTe.hEqH height) pos floor (1,[(0,2052),(1,-2883),(3,2357),(4,-2356),(6,-1414),(8,30000),(9,158),(10,943),(12,40)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.k 13 1 (.s 0xc0908341038c059921201668518a28610161748050b30708340d1b680b3242402cd0a31450c200c2e918a1660e10681a36d0005664849a10624a0800a0009092cc80b3428c5143080b0ba46280183841a068db40055982116831882810028002424c2e916a0060c02ad0831210481834a0005664848059a14628a1840585d20142cc1c20d0346da02cc90900b3428c514308030ba46285983841a068db400161848c59950b30721228201611018009440d1b6000250402c30cc30918a0060ed0a41410681a36b001585d22d661428c18844a0405443c60024d03069800090930ba45a8018300ab420c48412060d280011919) (.s 0x1660845a0c624054a14405859201428c1824d03069a02cc108b418c480a94288030b245a85183049a060d3400161748b59850a30621128218001509340c1a5800242402a12651cc2c916a0060cd0631281834b001585922965d424c14840a0460005024902c65600090880a049146b0aa45280182b410c42058cac00159821168318901528510161648050a30609340c1a680b30422d0631202a50a200c2c916a1460c12681834d000585d22d66142825004ca08438c18844601030134c000484805424ca3985922d400c19a0c625030696002b0b2452cba848498091408869829080c02058265800090880a049146b0aa45280182b410c42058cac0011d)))
private theorem edgeRate78s5126c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (height:h=512) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate78s5126.value i v k r e g c x D+40*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤2357*r-2356*e-1414*g+2052*i-2883*v+943*D+2884*e+30000*c+158*x+40*fund by
  simp only[EdgeRate70.value,edgeRate78s5126,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(2357*r-2356*e-1414*g+2052*i-2883*v+943*D+2884*e+30000*c+158*x+40*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t9]
private theorem edgeRate78s5126c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (height:h=512) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate78s5126.value i v k r e g c x D+40*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤2357*r-2356*e-1414*g+2052*i-2883*v+943*D+2884*e+30000*c+158*x+40*fund by
  simp only[EdgeRate70.value,edgeRate78s5126,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2 base cur (_LTe.hEqH height) pos floor (1,[(0,2052),(1,-2883),(3,2357),(4,528),(6,-1414),(8,30000),(9,158),(10,943),(12,40)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x30ba4580a8499032cc1838c02812028d28038d59830728010301508e61748b2065014054cb32639a60802b32c3091802c12840ea0230061080c36a0166586123084d405034c180586442006d400280b0ba4580a8499032808c82cc1802028d28001)
private theorem edgeRate78s5126c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (height:h=512) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) :
  0≤edgeRate78s5126.value i v k r e g c x D+40*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 suffices answer:0≤2357*r-2356*e-1414*g+2052*i-2883*v+943*D+2884*e+30000*c+158*x+40*fund by
  simp only[EdgeRate70.value,edgeRate78s5126,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3 base cur (_LTe.hEqH height) pos floor (1,[(0,2052),(1,-2883),(3,2357),(4,528),(6,-1414),(8,30000),(9,158),(10,943),(12,40)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0x71ab3060e508128004200c2c916424a1480a2e7e4c334c10e04c1962440805c24186523482143103932cca8e70334b20058e38c1562040423d86123081d42d03532cc00e6c332b200405660e34c1ca1025000843985922c849401014b4fc986698200b0ba4580a8499032cc2850c81802028d28019)
theorem edgeRate78s5126good (height:h=512) : edgeRate78s5126.Good72 40 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRate78s5126c0 base cur height pos floor
 ·exact edgeRate78s5126c1 base cur height pos floor
 ·exact edgeRate78s5126c2 base cur height pos floor
 ·exact edgeRate78s5126c3 base cur height pos floor
end

private theorem extraTall6 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(1024≤H ∧ 4096≤y)):EdgeTall6 x db dp fund:=by
 have hh:=ac.hh
 unfold EdgeTall6
 rcases ac.tall6 row.1 row.2 with high|⟨band,pay⟩
 ·left
  obtain ⟨lo79,hi79⟩:=high
  rw[←ac.yd]
  refine ⟨by exact_mod_cast lo79,?_⟩
  rcases hi79 with y79|z79
  ·left;exact_mod_cast y79
  ·exact .inr z79
 right
 refine ⟨ac.tri6,?_⟩
 have lo79:256≤h:=by clear * - hh row;omega
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,cz,dn,bcap,refund,bill⟩:=
    pay tallRate79 3 (tallGood79 lo79)
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,tallRate79] at bill
 have total79:=Int.cast_le (R:=ℚ).mpr bill
 have low79:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 have free79:=Int.cast_le (R:=ℚ).mpr cz
 push_cast at total79 low79 free79
 linarith only[ii,iv,ik,ir,ie,iw,ig,total79,low79,free79,refund]
theorem extra9x1200 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(1024≤H ∧ 4096≤y)):EdgeHyp9x1200 x db dp fund:=by
 have heq:=row.1
 have gap:=ac.gap9
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (ac.mass)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate9x1200 38 (edgeRate9x1200good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate9x1200] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 push_cast at cap75 dh75 fee
 unfold EdgeHyp9x1200
 refine ⟨extraTall6 ac row,?_⟩
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
theorem uB8p {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(1024≤H ∧ 4096≤y)):up6 x db dp fund:=by
 have x9e1200:=extra9x1200 ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyJ (uB9Q (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyJ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;right;right;right;right;refine ⟨x9e1200,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E961 13749 (Q75E961good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E961] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyA 3 (uB8N (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyA] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxl (uBUP (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxl] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxm (uBUQ (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxm] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxn (uBUR (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxn] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -256 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart3x70

section ProofsTEdgePart1x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

section
set_option maxHeartbeats 48000000
set_option maxRecDepth 11000
section
variable {i v k r e w g a c x D h fund:ℤ}
def edgeRate78s746 : EdgeRate70 :=⟨0,15000,-15000,-9241,13021,-18358,6161,30000,4621,742⟩
private theorem edgeRate78s746c0 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase070 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeRate78s746.value i v k r e g c x D+207*fund:=by
 have t13:=cur.t13
 have hg:¬0<g:=by clear * - t13 height; omega
 have zero9:=price (by clear * - t13; omega)
 suffices answer:0≤15000*r-15000*e-9241*g+13021*i-18358*v+6161*D+4621*c+742*x+207*fund by
  simp only[EdgeRate70.value,edgeRate78s746,if_neg hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g0z base cur (_LTe.hEqH height) pos floor zero9 (1,[(0,13021),(1,-18358),(3,15000),(4,-15000),(6,-9241),(8,4621),(9,742),(10,6161),(12,207)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.k 13 0 (.s 0x1068c6340020c0) (.k 13 1 (.s (_x0 (_xR _h1 216 2406 0x93093) 1 0x20514a840886b03988b49a478848a3ce2d59c78849270b309283802ac32d32428316e14a2ab04438c0c07b10460cca05e20811018671e11e4d60c858635c19620b7a23cace03c42031cc340844b0fac190b0c6b832c416f4421b2f01641b29008249f58321618d70638a1036023dd8843e68424e0a565d0b546885da4ce6100d040e18e3563086861dc29620b0620cdd714030c246367385ec54d39396406635a8ac83564630ab2001e5b65c23c55010563788598a0db7d72d09d709d701de93a9622cc4f7020a6ad)) (.s (_x0 (_xR _h2 69 1458 0x78849270a19c00558c193) 0 0x15648c1608ae7a65820820165001321e7d001268f3930d32d34f6cc6782eba43b2e10fbea2219a190c340a412494f90d745d30814c348655158810538050e934098d6c08b6abe0a279219a09ae2e222a04c18b1c399d4c3375ee18144f2437d944a7402cf4140981d638733a982675ff020aec945061a2d168d0190952d94c34cb647b364a309cd7170d0295e485a6006d8ca9ab2021d9f6848b6b6082ac8a44046e401863049592230644d2815b15))))
private theorem edgeRate78s746c1 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase170 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeRate78s746.value i v k r e g c x D+207*fund:=by
 obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12⟩:=base
 obtain ⟨t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28⟩:=cur
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤15000*r-15000*e-9241*g+13021*i-18358*v+6161*D+30000*e+4621*c+742*x+207*fund by
  simp only[EdgeRate70.value,edgeRate78s746,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have bad:0≤-1-(15000*r-15000*e-9241*g+13021*i-18358*v+6161*D+30000*e+4621*c+742*x+207*fund):=by clear * - hn;omega
 linarith only[bad,height,pos,t0,t10,t11,t13,t2,t24,t3,t9]
private theorem edgeRate78s746c2 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase270 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeRate78s746.value i v k r e g c x D+207*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤15000*r-15000*e-9241*g+13021*i-18358*v+6161*D+30000*e+4621*c+742*x+207*fund by
  simp only[EdgeRate70.value,edgeRate78s746,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g2g base cur (_LTe.hEqH height) pos floor gi (1,[(0,13021),(1,-18358),(3,15000),(4,15000),(6,-9241),(8,4621),(9,742),(10,6161),(12,207)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0xc3291802c12881ab34610300a0640e38a00e39668c20a0041005885c21d86523101940c52c563c738c1005865231668059400250604c0d01881c714000b0ca4600b2cd18004a2030c0a819038e2800161a48d59b3090170954005022081811d500c3691c03012c81eb38614300a0a4123ca00e41670c28a0041806086422586d23902140d7bb488f3040159c61b48e01809640f5003012091821e50002b3860002200040566d869234c0005c25501d408820604754010b0d246acd984840a0000b8c92821040ea8061b48e01809640f59c30a1805052091e500720b3861450020c104030c3691c810a0a4322962b2239e60802b38c3691c10481ea006020304123263ca0005670c0004400080acdb0d2469802038c900ba8210c0408ea8021090d)
private theorem edgeRate78s746c3 (base:EdgeCore70 i v k r e w g a c x D h) (cur:EdgeCase370 i v k r e w g a c x D h)
 (act:0<g → i≤e) (height:h=16) (pos:0≤fund) (floor:8*k-4*w-34-31*i≤fund) (price:g=0 → 20*k+10*w-30*r-60-46*i≤fund) :
  0≤edgeRate78s746.value i v k r e g c x D+207*fund:=by
 have t13:=cur.t13
 have hg:0<g:=by clear * - t13 height; omega
 have gi:=act hg
 suffices answer:0≤15000*r-15000*e-9241*g+13021*i-18358*v+6161*D+30000*e+4621*c+742*x+207*fund by
  simp only[EdgeRate70.value,edgeRate78s746,if_pos hg]
  linarith only[answer]
 exact Int.not_lt.mp fun hn=>_LTe.g3g base cur (_LTe.hEqH height) pos floor gi (1,[(0,13021),(1,-18358),(3,15000),(4,15000),(6,-9241),(8,4621),(9,742),(10,6161),(12,207)]) (by clear * - hn;simp only[_LTe.eR,_LTe.eL,_LTe.E];omega) (.s 0xc32918b3660080ca1612a02c40ed0231438b00058254a0ce39668c0186523101942c81c33c5a14716210acf9819c994504d00408030ea48a0928810c37d3642c10268e0967cc34a28400051879245049441a1883833bc66485a20084d2cf80d9441c998530f248a0928010c0bf58d215880213403242ed0c31c510726b3e600149005587123d678c0502543806480da086342007d600084b80b10a3418c59429c82ce18003a402159c40f30839028709700510061a48e50d2026fa6079821c810a3408c5ace18514388004b80b08a800109759c01828539030761b48e40f50021517eb143cb100425c058851a0c62ca14e41670c001d200c8b8d966d038c1ce3ca18258010401865235430851be971d60871e402d04314b3661250c20012c02a20a000425966c05ca10e3cc198692350394008505fac48eac40109601521368218a28438f59b30006480322242f36)
theorem edgeRate78s746good (height:h=16) : edgeRate78s746.GoodG9 207 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts act fund pos floor price
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact edgeRate78s746c0 base cur act height pos floor price
 ·exact edgeRate78s746c1 base cur act height pos floor price
 ·exact edgeRate78s746c2 base cur act height pos floor price
 ·exact edgeRate78s746c3 base cur act height pos floor price
end
theorem edgeFee78s746 {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 2560≤y ∧ y≤9344 ∧ 20*m≤0+11*y)):15000*db+15000*dp≤15000*uDegree x-15000*yDegree x-9241*qDegree x+13021*(x 4+x 5)-18358*x 6+6161*(-16)+30000*(11*(yDegree x)/20)+4621*((x 18-x 19)/2+yDegree x/4)+742*((6*(x 18-x 19)+yDegree x)/8)+207*fund:=by
 have heq:=row.1
 have hh:=ac.hh
 have yd:=ac.yd
 have fee:=Int.cast_le (R:=ℚ).mpr (row.2.2.2)
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.dueG9 edgeRate78s746 207 (edgeRate78s746good (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,edgeRate78s746] at pay
 have cap75:=Int.cast_le (R:=ℚ).mpr pay
 have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 push_cast at cap75 dh75 fee
 unfold yDegree at ie ic bcap yd ⊢
 linarith only[ii,iv,ik,ir,ie,ig,ic,cap75,dh75,bcap,fee,yd,refund]
end

theorem uB8t {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 2560≤y ∧ y≤9344 ∧ 20*m≤0+11*y)):up6 x db dp fund:=by
 have edge78:=edgeFee78s746 ac row
 have ext74:=uCCc ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyM (uB9U (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyM] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 have rate79:=edge79uCeEpay ac (by clear * - hh₀ hh; omega) (limit79:=((18237+257*(x 15-2*x 19))/512)) (by
  have ceil79:=Int.cast_le (R:=ℚ).mpr (ac.cap64a79 hh yl)
  push_cast at ceil79
  unfold yDegree at yd
  linarith only[ceil79,yd])
 right;right;right;right;left;refine ⟨rate79,?_,?_⟩
 ·exact edge78
 refine ⟨ext74,?_⟩;refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 2560≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤9344 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8u {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 9472≤y ∧ y≤11904 ∧ 25*m≤0+13*y)):up6 x db dp fund:=by
 have ext74:=uCCd ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyN (uB9V (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyN] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 have rate79:=edge79uCeEpay ac (by clear * - hh₀ hh; omega) (limit79:=((262144+33*(x 15-2*x 19))/128)) (by
  have ceil79:=Int.cast_le (R:=ℚ).mpr (ac.cap64b79 hh yl yh)
  push_cast at ceil79
  unfold yDegree at yd
  linarith only[ceil79,yd])
 right;right;right;right;right;left;refine ⟨rate79,?_,?_⟩
 ·have limit:=(ac.extra75 hh).2
  have cap:=(Int.cast_le (R:=ℚ).mpr limit)
  push_cast at cap
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F5951 901 (Q75F5951good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F5951] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E572 94 (Q75E572good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E572] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (uAuE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 9472≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤11904 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]

theorem uB8v {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 12032≤y ∧ y≤14208 ∧ 255*m≤13056+128*y)):up6 x db dp fund:=by
 have wide6:=widePay6x16 ac (by have eq6:=ac.hh; clear * - eq6 row; omega)
 have ext74:=uCCe ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyO (uB9W (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyO] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 have rate79:=edge79uCeGpay ac (by clear * - hh₀ hh; omega) (by
  have ceil79:=Int.cast_le (R:=ℚ).mpr (ac.extra75 hh).2
  push_cast at ceil79
  unfold yDegree at yd
  linarith only[ceil79,yd])
 right;right;right;right;right;right;left;refine ⟨rate79,wide6,?_,?_⟩
 ·have sharper:=ac.extra75 (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 3*m≤4550+y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E614 9118 (Q75E614good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E614] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund,tip]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvn 1 (uAuE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvn] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur7] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur1 (uAR5 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur1] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (uApb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur2 (uAR6 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ur2] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 12032≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤14208 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyW 1 (uB9y (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyW] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8w {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=64 ∧ 14336≤y)):up6 x db dp fund:=by
 have wide6:=widePay6x16 ac (by have eq6:=ac.hh; clear * - eq6 row; omega)
 have x9e873:=extra9x873 ac row
 have ext74:=uCCf ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due ur7 (uATE (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,ur7] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 14336≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;left;refine ⟨wide6,x9e873,?_,?_⟩
 ·unfold EdgeWide64Price76
  by_cases wide:17280≤y
  ·left
   have wide:=Int.cast_le (R:=ℚ).mpr wide
   push_cast at wide
   linarith only[yd,wide]
  ·right
   have limit:=ac.extra76wide hh yl (by omega)
   have cap:=(Int.cast_le (R:=ℚ).mpr limit)
   push_cast at cap
   obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F5951 901 (Q75F5951good (by omega))
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
   simp only[EdgeRate70.due,Q75F5951] at pay
   have cv76:=Int.cast_le (R:=ℚ).mpr pay
   have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
   push_cast at cv76 dh76
   linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨?_,?_⟩
 ·have sharper:=ac.extra75 (by omega)
  have tip:=Int.cast_le (R:=ℚ).mpr (show 3*m≤4550+y by omega)
  push_cast at tip
  obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E651 146 (Q75E651good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E651] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund,tip]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 utb 0 (uAdw (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,utb] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap73 dh73
  have tip:=Int.cast_le (R:=ℚ).mpr (ac.extra75 hh).2
  push_cast at tip
  unfold yDegree at ie ic bcap yd ⊢
  constructor
  ·linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
  ·linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,tip,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvH (uApb (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvH] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 14336≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyX 2 (uB93 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyX] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -16 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart1x70

section ProofsTEdgePart2x70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

theorem uB8x {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 ∧ 256≤y ∧ y≤8192 ∧ 5*m≤400+2*y)):up6 x db dp fund:=by
 have wide6:=widePay6x32 ac (by have eq6:=ac.hh; clear * - eq6 row; omega) row.2.2.2
 have ext74:=uCCg ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyP (uB9X (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyP] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 right;right;right;right;right;right;right;right;left;refine ⟨wide6,?_,?_⟩
 ·unfold EdgeLow128Price76
  rcases ac.extra76low hh yh with lo|⟨nl,nu,cap⟩|⟨nl,nu,cap⟩|⟨nl,nu,cap⟩|⟨nl,cap⟩
  ·left
   have lo := Int.cast_le (R:=ℚ).mpr lo
   push_cast at lo
   linarith only[yd,lo]
  ·right;left;refine ⟨?_,?_,?_⟩
   ·have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   ·have nu := Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   ·have cap:=(Int.cast_le (R:=ℚ).mpr cap)
    push_cast at cap
    obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F2291 144 (Q75F2291good (by omega))
    obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
    simp only[EdgeRate70.due,Q75F2291] at pay
    have cv76:=Int.cast_le (R:=ℚ).mpr pay
    have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
    push_cast at cv76 dh76
    linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
  ·right;right;left;refine ⟨?_,?_,?_⟩
   ·have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   ·have nu := Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   ·have cap:=(Int.cast_le (R:=ℚ).mpr cap)
    push_cast at cap
    obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F2292 144 (Q75F2292good (by omega))
    obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
    simp only[EdgeRate70.due,Q75F2292] at pay
    have cv76:=Int.cast_le (R:=ℚ).mpr pay
    have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
    push_cast at cv76 dh76
    linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
  ·right;right;right;left;refine ⟨?_,?_,?_⟩
   ·have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   ·have nu := Int.cast_le (R:=ℚ).mpr nu
    push_cast at nu
    linarith only[yd,nu]
   ·have cap:=(Int.cast_le (R:=ℚ).mpr cap)
    push_cast at cap
    obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F2293 1439 (Q75F2293good (by omega))
    obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
    simp only[EdgeRate70.due,Q75F2293] at pay
    have cv76:=Int.cast_le (R:=ℚ).mpr pay
    have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
    push_cast at cv76 dh76
    linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
  ·right;right;right;right;refine ⟨?_,?_⟩
   ·have nl := Int.cast_le (R:=ℚ).mpr nl
    push_cast at nl
    linarith only[yd,nl]
   ·have cap:=(Int.cast_le (R:=ℚ).mpr cap)
    push_cast at cap
    obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F2293 1439 (Q75F2293good (by omega))
    obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
    simp only[EdgeRate70.due,Q75F2293] at pay
    have cv76:=Int.cast_le (R:=ℚ).mpr pay
    have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
    push_cast at cv76 dh76
    linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E210 144 (Q75E210good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E210] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyB 1 (uB8a (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyB] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (uAuF (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxq (uBUU (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxq] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (uApc (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (uApd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (uApe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 256≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤8192 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyY 1 (uB98 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyY] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8y {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=128 ∧ 8448≤y)):up6 x db dp fund:=by
 have wide6:=widePay6x33 ac (by have eq6:=ac.hh; clear * - eq6 row; omega)
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyQ (uB9Y (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyQ] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;left;refine ⟨wide6,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F105 0 (Q75F105good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F105] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·unfold EdgeMid128Price76
  by_cases wide:9472≤y
  ·left
   have wide:=Int.cast_le (R:=ℚ).mpr wide
   push_cast at wide
   linarith only[yd,wide]
  ·right
   have cap:=ac.extra76mid hh yl (by omega)
   have rate79:=edge79uCeJpay ac (by clear * - hh₀ hh; omega) (by
    unfold yDegree at yd
    linarith only[cap,yd])
   refine ⟨?_,rate79⟩
   obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F2293 1439 (Q75F2293good (by omega))
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
   simp only[EdgeRate70.due,Q75F2293] at pay
   have cv76:=Int.cast_le (R:=ℚ).mpr pay
   have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
   push_cast at cv76 dh76
   linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E249 1423 (Q75E249good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E249] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvo 9 (uAuF (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvo] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_,?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvI (uApc (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvI] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxr (uBUV (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxr] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvJ (uApd (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvJ] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uvK (uApe (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvK] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 8448≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyZ 3 (uCAD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyZ] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -32 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]


theorem uB8k {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 512≤y ∧ y≤3584 ∧ 3*m≤0+1*y)):up6 x db dp fund:=by
 have wide6:=widePay6x64 ac (by have eq6:=ac.hh; clear * - eq6 row; omega)
 have ext74:=uCCW ac row
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl,yh,uhy⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyE (uB9L (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyE] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
 have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr uhy
 push_cast at cash ds low fee high
 have rate79:=edge79uCd6pay ac (by clear * - hh₀ hh; omega) (by
  have ceil79:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at ceil79
  unfold yDegree at yd
  linarith only[ceil79,yd])
 right;right;right;right;right;right;right;right;right;right;left;refine ⟨rate79,wide6,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E290 141 (Q75E290good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75E290] at pay
  have cv75:=Int.cast_le (R:=ℚ).mpr pay
  have dh75:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cv75 dh75
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv75,dh75,bcap,fee,yd,refund]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 ux8 0 (uB79 (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,ux8] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (uAuD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],by linarith only[high,yd],?_,?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxg (uBUK (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxg] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxh (uBUL (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxh] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 512≤y by omega)
  have high:=Int.cast_le (R:=ℚ).mpr (show y≤3584 by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr uhy
  push_cast at cash ds low fee high
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·exact uCCX ac hh

theorem uB8l {x:ℕ→ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (row:(H=256 ∧ 4096≤y)):up6 x db dp fund:=by
 have wide6:=widePay6x64 ac (by have eq6:=ac.hh; clear * - eq6 row; omega)
 have ext74:=uCCX ac row.1
 have hh₀:=ac.hh
 have ht:=ac.ht
 have mass:=ac.mass
 have yd:=ac.yd
 obtain ⟨hh,yl⟩:=row
 obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uyF (uB9M (by omega))
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
 simp only[EdgeRate70.due,uyF] at pay
 have cash:=Int.cast_le (R:=ℚ).mpr pay
 have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
 have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
 have fee:=Int.cast_le (R:=ℚ).mpr mass
 push_cast at cash ds low fee
 right;right;right;right;right;right;right;right;right;right;right;left;refine ⟨wide6,?_,?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75F183 0 (Q75F183good (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,Q75F183] at pay
  have cv76:=Int.cast_le (R:=ℚ).mpr pay
  have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cv76 dh76
  linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,fee]
 refine ⟨?_,?_⟩
 ·unfold EdgeHigh256Price76
  by_cases wide:4609≤y
  ·left
   have wide:=Int.cast_le (R:=ℚ).mpr wide
   push_cast at wide
   linarith only[yd,wide]
  ·right
   have limit:=ac.extra76high hh yl (by omega)
   have cap:=(Int.cast_le (R:=ℚ).mpr limit)
   push_cast at cap
   obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=ac.due72 Q75E290 141 (Q75E290good (by omega))
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
   simp only[EdgeRate70.due,Q75E290] at pay
   have cv76:=Int.cast_le (R:=ℚ).mpr pay
   have dh76:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
   push_cast at cv76 dh76
   linarith only[ii,iv,ik,ir,ie,ig,ic,cv76,dh76,bcap,yd,refund,cap]
 refine ⟨ext74,?_⟩;refine ⟨?_, ?_⟩
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uvm 34 (uAuD (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uvm] at pay
  have cap73:=Int.cast_le (R:=ℚ).mpr pay
  have dh73:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap73 dh73
  unfold yDegree at ie ic bcap yd ⊢
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap73,dh73,bcap,fee,yd,refund]
 refine ⟨⟨by linarith only[low,yd],?_,?_⟩,?_⟩
 linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,z,account,dn,bcap,pay⟩:=ac.due uxi (uBUM (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uxi] at pay
  have cash:=Int.cast_le (R:=ℚ).mpr pay
  have ds:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  have low:=Int.cast_le (R:=ℚ).mpr (show 4096≤y by omega)
  have fee:=Int.cast_le (R:=ℚ).mpr mass
  push_cast at cash ds low fee
  linarith only[ii,iv,ik,ir,ie,ig,ic,cash,ds,bcap,fee,yd]
 ·obtain ⟨i,b,v,k,r,e,w,g,a,z0,c,d,bn,amt,z,account,dn,bcap,refund,pay⟩:=
    ac.due72 uyS 2 (uB9e (by omega))
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=account
  simp only[EdgeRate70.due,uyS] at pay
  have cap72:=Int.cast_le (R:=ℚ).mpr pay
  have dh72:=Int.cast_le (R:=ℚ).mpr (show d≤ -64 by omega)
  push_cast at cap72 dh72
  linarith only[ii,iv,ik,ir,ie,ig,ic,cap72,dh72,bcap,fee,yd,refund]

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePart2x70
