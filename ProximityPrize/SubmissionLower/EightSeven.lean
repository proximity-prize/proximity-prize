import ProximityPrize.SubmissionLower.CoverPack
import ProximityPrize.SubmissionLower.Structural107
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
def Sheet.goodEight(s:Sheet)(k:Info):=
 decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
  k.b*s.a<2130706433∧s.a≤s.l∧s.l<18000000∧0<s.d∧s.w≤s.a ∧
  s.w-k.u≤s.a-k.b∧k.b≤s.a∧k.u≤s.w∧s.z=s.w∧s.p=s.w ∧
  simplePermit k.b k.u s.a s.w s.alt) &&
 Affine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
 s.fast.test (ordinaryPlan s.a s.w k.b k.u 7) s.w (simpleIndex k.lane k.b k.u) 7 s.c
def Sheet.winEight(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c
def Sheet.checkEight(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.goodEight k && s.winEight k g x
def CoveredEight(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.checkEight k g x=true
def scanEight(s:Sheet)(k:Info)(g i j:ℕ):List Window→Bool
 | []=>decide (j≤ i)
 | x::rest=>
  decide (x.lower≤ i) && s.winEight k g x && scanEight s k g (x.upper+1) j rest
theorem scannedEight{xs:List Window}(hs:s.goodEight k=true)(hx:scanEight s k g i j xs=true):
  CoveredEight k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[scanEight,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  rw[scanEight,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,by rw[Sheet.checkEight,Bool.and_eq_true];exact⟨hs,hx.1.2⟩⟩
  exact ih hx.2 (by omega)
theorem CoveredEight.join(ha:CoveredEight k g i j)(hb:CoveredEight k g j l):CoveredEight k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr
end Aster71.Step14
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nm4i:Sheet:=⟨650000,243123,243123,243123,0,11771420,10243,0x1c90a29ccd72d69053994,358912,0,⟨35862861,[⟨940,36306115⟩,⟨5484,36566096⟩,⟨14715,38631631⟩,⟨27294,44225698⟩,⟨42699,54035084⟩,⟨60617,67734931⟩,⟨80831,84693921⟩,⟨103178,104382451⟩,⟨127529,126429742⟩,⟨153782,150584947⟩,⟨181846,176666238⟩,⟨211648,204543539⟩,⟨243123,234115401⟩,⟨283643,272601195⟩]⟩,⟨0,[]⟩⟩
private theorem ndm0:nm4i.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4j:CoveredEight ⟨8,7,3,0,0,0⟩ 3 1350000 1422258:=
 scannedEight (xs:=[⟨1350000,1383270,63471,559987,10243,0xb26d19cb73f71f6db0,0,0,0,0⟩,
  ⟨1383271,1403686,63471,561160,10243,0xb3591e150f8f820553,0,0,0,0⟩,
  ⟨1403687,1415556,63471,561842,10243,0xb3e29fbaf334c44082,0,0,0,0⟩,
  ⟨1415557,1422257,63471,562227,10243,0xb430571c4357586ea8,0,0,0,0⟩]) ndm0 Kq
private theorem nm4k:CoveredEight ⟨8,7,3,0,0,0⟩ 3 1422258 1425982:=
 scannedEight (xs:=[⟨1422258,1425981,63471,562441,10243,0xb45b91255db171339d,0,0,0,0⟩]) ndm0 Kq
private def nm4l:Sheet:=⟨650000,243123,243123,243123,0,11771420,10238,0x1c8f12185fba09ffbd170,358912,0,⟨35862861,[⟨940,36306115⟩,⟨4491,36464921⟩,⟨11704,37743341⟩,⟨21534,41322772⟩,⟨33571,47916837⟩,⟨47573,57579833⟩,⟨63368,69971954⟩,⟨80831,84693921⟩,⟨99860,101418093⟩,⟨120374,119906708⟩,⟨142304,139987595⟩,⟨165592,161535060⟩,⟨190187,184453266⟩,⟨216044,208666972⟩,⟨243123,234115401⟩,⟨283643,272602457⟩]⟩,⟨0,[]⟩⟩
private theorem nm4n:nm4l.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4m:CoveredEight ⟨8,7,3,0,0,0⟩ 3 1425982 1428547:=
 scannedEight (xs:=[⟨1425982,1428546,63471,562547,10238,0xb47911de80f20e347f,0,0,0,0⟩]) nm4n Kq
private def nm4o:Sheet:=⟨1007500,382073,382073,382073,0,17999999,15592,0xab4ff172b28d084ed66cc,559720,0,⟨55375040,[⟨1451,56059529⟩,⟨11012,56803309⟩,⟨30434,62562469⟩,⟨56899,77243303⟩,⟨89311,101149220⟩,⟨127009,132677874⟩,⟨169539,170360708⟩,⟨216556,213232201⟩,⟨267792,260680404⟩,⟨323026,312292714⟩,⟨382073,367773706⟩,⟨445751,428385443⟩]⟩,⟨0,[]⟩⟩
private theorem ndm1:nm4o.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4p:CoveredEight ⟨8,7,3,0,0,0⟩ 3 1428547 1537125:=
 scannedEight (xs:=[⟨1428547,1458133,99886,872277,15596,0x434b1df6a2f940e716f,0,0,0,0⟩,
  ⟨1458134,1486666,99886,874773,15596,0x43c4ca2bad1d1ae3d4f,0,0,0,0⟩,
  ⟨1486667,1513632,99886,877132,15596,0x44382d73dae2a8ff34a,0,0,0,0⟩,
  ⟨1513633,1537124,99886,879187,15596,0x449d019613c417b3938,0,0,0,0⟩]) ndm1 Kq
private theorem nm4q:CoveredEight ⟨8,7,3,0,0,0⟩ 3 1537125 1590001:=
 scannedEight (xs:=[⟨1537125,1557312,99886,880953,15596,0x44f3e2adcb756004a05,0,0,0,0⟩,
  ⟨1557313,1573773,99886,882393,15596,0x453ae25d67c99023795,0,0,0,0⟩,
  ⟨1573774,1587075,99886,883520,15592,0x4574541843367d56762,0,0,0,0⟩,
  ⟨1587076,1590000,99886,883777,15592,0x458108f0e04e97d8677,0,0,0,0⟩]) ndm1 Kq
theorem nlW5:CoveredEight ⟨8,7,3,0,0,0⟩ 3 1350000 1590001:=((nm4j.join nm4k).join (nm4m.join (nm4p.join nm4q)))
end Aster71.Step14
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nm4s:Sheet:=⟨650000,243017,243017,243017,0,9579866,10236,0x1c18217ebc82636c35cae,358843,0,⟨32316769,[⟨847,32716604⟩,⟨5391,33005249⟩,⟨14622,35281546⟩,⟨27200,41334968⟩,⟨42604,51697236⟩,⟨60521,65879640⟩,⟨80733,83205703⟩,⟨103079,103164646⟩,⟨127430,125412304⟩,⟨153680,149715321⟩,⟨181744,175912147⟩,⟨211544,203878033⟩,⟨243017,233520161⟩,⟨283519,272002076⟩]⟩,⟨0,[]⟩⟩
private theorem ndm2:nm4s.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4t:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1350000 1421451:=
 scannedEight (xs:=[⟨1350000,1383673,67734,559954,10236,0xb24b60e752aa08b79b,0,0,0,0⟩,
  ⟨1383674,1403650,67734,561101,10236,0xb3320396c9a8c43286,0,0,0,0⟩,
  ⟨1403651,1415023,67734,561754,10236,0xb3b594706906d84944,0,0,0,0⟩,
  ⟨1415024,1421450,67734,562123,10236,0xb400027b3ea92975dd,0,0,0,0⟩]) ndm2 Kq
private theorem nm4u:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1421451 1424969:=
 scannedEight (xs:=[⟨1421451,1424968,67734,562325,10236,0xb428c7ba4e02b8a495,0,0,0,0⟩]) ndm2 Kq
private def nm4v:Sheet:=⟨650000,243017,243017,243017,0,9579866,10231,0x1c16a6a92ade6dccc9013,358843,0,⟨32316769,[⟨847,32716604⟩,⟨4398,32893011⟩,⟨11611,34305895⟩,⟨21440,38211003⟩,⟨33477,45264123⟩,⟨47477,55390414⟩,⟨63272,68176268⟩,⟨80733,83205703⟩,⟨99761,100166453⟩,⟨120274,118836982⟩,⟨142203,139059384⟩,⟨165490,160718568⟩,⟨190084,183726300⟩,⟨215939,208011827⟩,⟨243017,233520161⟩,⟨283519,272003102⟩]⟩,⟨0,[]⟩⟩
private theorem nm4x:nm4v.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4w:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1424969 1427396:=
 scannedEight (xs:=[⟨1424969,1427395,67734,562423,10231,0xb444a4cc660ca4635c,0,0,0,0⟩]) nm4x Kq
private def nm4y:Sheet:=⟨1007500,376241,376241,376241,0,14286227,15390,0xa1416632ef31cf33bf869,555923,0,⟨49111739,[⟨1287,49719476⟩,⟨10705,50532957⟩,⟨29838,56755969⟩,⟨55910,72209422⟩,⟨87838,96704769⟩,⟨124976,128460507⟩,⟨166872,166061240⟩,⟨213189,208628179⟩,⟨263662,255608616⟩,⟨318073,306628062⟩,⟨376241,361416760⟩,⟨438947,421091697⟩]⟩,⟨0,[]⟩⟩
private theorem nb24:nm4y.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4z:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1427396 1525130:=
 scannedEight (xs:=[⟨1427396,1454923,106589,870295,15394,0x414db972da27d8eee99,0,0,0,0⟩,
  ⟨1454924,1480935,106589,872541,15394,0x41b810adb7ba473622a,0,0,0,0⟩,
  ⟨1480936,1504549,106589,874580,15394,0x4218e75ab14a04bcc77,0,0,0,0⟩,
  ⟨1504550,1525129,106589,876357,15394,0x426d87db42517a5ceab,0,0,0,0⟩]) nb24 Kq
private theorem nm4A:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1525130 1577110:=
 scannedEight (xs:=[⟨1525130,1542677,106589,877890,15396,0x42b5d945043e857e094,0,0,0,0⟩,
  ⟨1542678,1556990,106589,879126,15396,0x42f0f6422671838bf00,0,0,0,0⟩,
  ⟨1556991,1568248,106589,880062,15392,0x431f8536754bdf6d2b4,0,0,0,0⟩,
  ⟨1568249,1577109,106589,880827,15392,0x43443529baac50ae738,0,0,0,0⟩]) nb24 Kq
private theorem nm4B:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1577110 1590001:=
 scannedEight (xs:=[⟨1577110,1584039,106589,881407,15390,0x4360e9c14aa5b7f7f81,0,0,0,0⟩,
  ⟨1584040,1589379,106589,881868,15390,0x43770ef078d2ae51554,0,0,0,0⟩,
  ⟨1589380,1590000,106589,881923,15390,0x4379b38d8d170078e1f,0,0,0,0⟩]) nb24 Kq
theorem nlW6:CoveredEight ⟨8,7,3,0,0,0⟩ 4 1350000 1590001:=((nm4t.join (nm4u.join nm4w)).join (nm4z.join (nm4A.join nm4B)))
end Aster71.Step14
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nm4O:Sheet:=⟨650000,245541,245541,245541,0,11772784,10319,0x1d603feaf078e83098c5a,360486,0,⟨35942702,[⟨942,36386953⟩,⟨5531,36651507⟩,⟨14855,38752919⟩,⟨27559,44436356⟩,⟨43118,54385896⟩,⟨61214,68259701⟩,⟨81630,85417621⟩,⟨104199,105323664⟩,⟨128794,127608178⟩,⟨155308,152015838⟩,⟨183653,178367749⟩,⟨213752,206530301⟩,⟨245541,236403113⟩,⟨286464,275279096⟩]⟩,⟨0,[]⟩⟩
private theorem nm4Q:nm4O.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4P:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1350000 1417729:=
 scannedEight (xs:=[⟨1350000,1383814,85687,560628,10319,0xb5c44698f126423aed,0,0,0,0⟩,
  ⟨1383815,1402645,85687,561718,10319,0xb6a38c785549fdae4f,0,0,0,0⟩,
  ⟨1402646,1412580,85687,562293,10319,0xb7198da4013282d83f,0,0,0,0⟩,
  ⟨1412581,1417728,85687,562591,10319,0xb756c56077a6642a26,0,0,0,0⟩]) nm4Q Kq
private def nm4R:Sheet:=⟨650000,245541,245541,245541,0,11772784,10314,0x1d5ea5948353196d66037,360486,0,⟨35942702,[⟨942,36386953⟩,⟨4528,36548542⟩,⟨11814,37849471⟩,⟨21741,41487864⟩,⟨33899,48182458⟩,⟨48040,57977138⟩,⟨63993,70524224⟩,⟨81630,85417621⟩,⟨100849,102327973⟩,⟨121567,121015313⟩,⟨143716,141308363⟩,⟨167237,163080641⟩,⟨192077,186234569⟩,⟨218192,210695936⟩,⟨245541,236403113⟩,⟨286464,275280346⟩]⟩,⟨0,[]⟩⟩
private theorem nm4T:nm4R.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4S:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1417729 1420824:=
 scannedEight (xs:=[⟨1417729,1420823,85687,562729,10314,0xb77b5b653e60faadd9,0,0,0,0⟩]) nm4T Kq
private def nm4U:Sheet:=⟨1007500,379185,379185,379185,0,17999999,15476,0xa7ac667c45be54bf900b0,557840,0,⟨55282921,[⟨1449,55966259⟩,⟨10937,56700046⟩,⟨30212,62385574⟩,⟨56477,76899073⟩,⟨88643,100567158⟩,⟨126055,131813880⟩,⟨168262,169180550⟩,⟨214923,211706389⟩,⟨265770,258779218⟩,⟨320585,309988804⟩,⟨379185,365041284⟩,⟨442382,425195052⟩]⟩,⟨0,[]⟩⟩
private theorem nb26:nm4U.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4V:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1420824 1517863:=
 scannedEight (xs:=[⟨1420824,1447071,119300,870304,15476,0x42264f3812313dc3cfe,0,0,0,0⟩,
  ⟨1447072,1472381,119300,872501,15476,0x428fc3349a222db3c4c,0,0,0,0⟩,
  ⟨1472382,1496458,119300,874591,15476,0x42f46455c4d74aae0ea,0,0,0,0⟩,
  ⟨1496459,1517862,119300,876449,15476,0x434e1b3b079019be148,0,0,0,0⟩]) nb26 Kq
private theorem nm4W:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1517863 1572835:=
 scannedEight (xs:=[⟨1517863,1536112,119300,878051,15478,0x439ac7be6e88e87f778,0,0,0,0⟩,
  ⟨1536113,1551308,119300,879424,15484,0x43dac28849949fc461d,0,0,0,0⟩,
  ⟨1551309,1563409,119300,880475,15484,0x440dd38db345e9f9e67,0,0,0,0⟩,
  ⟨1563410,1572834,119300,881230,15477,0x44359ff7e79d693a116,0,0,0,0⟩]) nb26 Kq
private theorem nm4X:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1572835 1590001:=
 scannedEight (xs:=[⟨1572835,1580087,119300,881887,15480,0x44544ee66213134764b,0,0,0,0⟩,
  ⟨1580088,1585619,119300,882349,15478,0x446bb4581d3bfbe3dab,0,0,0,0⟩,
  ⟨1585620,1589858,119300,882717,15478,0x447da706203acc1e73b,0,0,0,0⟩,
  ⟨1589859,1590000,119300,882731,15478,0x447e55de791a2afaf0c,0,0,0,0⟩]) nb26 Kq
theorem nlW8:CoveredEight ⟨8,7,3,0,0,0⟩ 6 1350000 1590001:=((nm4P.join nm4S).join (nm4V.join (nm4W.join nm4X)))
end Aster71.Step14
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nm4Z:Sheet:=⟨650000,243889,243889,243889,0,11621917,10254,0x1cca7854b1e04f6c0b6dd,359411,0,⟨35656546,[⟨935,36097283⟩,⟨5494,36360555⟩,⟨14754,38450210⟩,⟨27373,44101254⟩,⟨42827,53990565⟩,⟨60802,67777740⟩,⟨81080,84824402⟩,⟨103498,104600742⟩,⟨127927,126737424⟩,⟨154263,150983155⟩,⟨182417,177158975⟩,⟨212314,205133681⟩,⟨243889,234806314⟩,⟨284537,273420093⟩]⟩,⟨0,[]⟩⟩
private theorem nm41:nm4Z.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm40:CoveredEight ⟨8,7,3,0,0,0⟩ 7 1350000 1421621:=
 scannedEight (xs:=[⟨1350000,1391959,97673,560575,10254,0xb3cee4fdc720acc649,0,0,0,0⟩,
  ⟨1391960,1410614,97673,561648,10254,0xb4a81276ceedec3afd,0,0,0,0⟩,
  ⟨1410615,1418456,97673,562099,10254,0xb503837f5b85e4f6be,0,0,0,0⟩,
  ⟨1418457,1421620,97673,562281,10254,0xb52870e9411825b928,0,0,0,0⟩]) nm41 Kq
private def nm42:Sheet:=⟨1007500,381157,381157,381157,0,17999999,15538,0xaa270f7a1e32e43e1d8dc,559124,0,⟨55345853,[⟨1451,56029977⟩,⟨10989,56770703⟩,⟨30364,62506528⟩,⟨56766,77134629⟩,⟨89099,100964439⟩,⟨126707,132404284⟩,⟨169134,169986370⟩,⟨216038,212748161⟩,⟨267151,260077665⟩,⟨322252,311562152⟩,⟨381157,366907290⟩,⟨444683,427378532⟩]⟩,⟨0,[]⟩⟩
private theorem nb27:nm42.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm43:CoveredEight ⟨8,7,3,0,0,0⟩ 7 1421621 1525102:=
 scannedEight (xs:=[⟨1421621,1450933,136420,871160,15538,0x42dbba1b7294abada93,0,0,0,0⟩,
  ⟨1450934,1478827,136420,873591,15538,0x435190ce6ab83450f36,0,0,0,0⟩,
  ⟨1478828,1503806,136420,875768,15538,0x43bb71d35ac2e973093,0,0,0,0⟩,
  ⟨1503807,1525101,136420,877624,15538,0x4415f97acef3bc6dc53,0,0,0,0⟩]) nb27 Kq
private theorem nm44:CoveredEight ⟨8,7,3,0,0,0⟩ 7 1525102 1574888:=
 scannedEight (xs:=[⟨1525102,1542450,136420,879136,15538,0x445fe764163d4012093,0,0,0,0⟩,
  ⟨1542451,1556323,136420,880399,15544,0x449b2224b3eeb0b935e,0,0,0,0⟩,
  ⟨1556324,1566936,136420,881270,15538,0x44c884cdeb0003500d9,0,0,0,0⟩,
  ⟨1566937,1574887,136420,881963,15538,0x44ea8f7005954ee83af,0,0,0,0⟩]) nb27 Kq
private theorem nm45:CoveredEight ⟨8,7,3,0,0,0⟩ 7 1574888 1590001:=
 scannedEight (xs:=[⟨1574888,1580854,136420,882483,15538,0x45042036770afdb0eb7,0,0,0,0⟩,
  ⟨1580855,1585317,136420,882872,15538,0x45174360daeffeff1d3,0,0,0,0⟩,
  ⟨1585318,1588599,136420,883158,15538,0x45255710ee4eb5326f9,0,0,0,0⟩,
  ⟨1588600,1590000,136420,883282,15538,0x452b71f5bc46da645a1,0,0,0,0⟩]) nb27 Kq
theorem nlW9:CoveredEight ⟨8,7,3,0,0,0⟩ 7 1350000 1590001:=((nm40.join nm43).join (nm44.join nm45))
end Aster71.Step14
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nm3R:Sheet:=⟨650000,242703,242703,242703,0,11637361,10236,0x1c664e4c9486848b378d8,358639,0,⟨35642529,[⟨934,36083084⟩,⟨5470,36343736⟩,⟨14686,38414566⟩,⟨27243,44018256⟩,⟨42622,53835232⟩,⟨60509,67533075⟩,⟨80688,84479540⟩,⟨102997,104147109⟩,⟨127307,126166588⟩,⟨153514,150286487⟩,⟨181531,176329494⟩,⟨211282,204163322⟩,⟨242703,233687829⟩,⟨283153,272105021⟩]⟩,⟨0,[]⟩⟩
private theorem ndl6:nm3R.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm3S:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1350000 1430856:=
 scannedEight (xs:=[⟨1350000,1387208,59805,560157,10236,0xb2016c82a2a41c72b3,0,0,0,0⟩,
  ⟨1387209,1410059,59805,561469,10236,0xb3089023e01fad54cf,0,0,0,0⟩,
  ⟨1410060,1423331,59805,562231,10236,0xb3a1be85824eaca043,0,0,0,0⟩,
  ⟨1423332,1430855,59805,562663,10236,0xb3f8b3a5e3fca04b85,0,0,0,0⟩]) ndl6 Kq
private theorem nm3T:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1430856 1435053:=
 scannedEight (xs:=[⟨1430856,1435052,59805,562904,10236,0xb4293fb0ff837f4d2d,0,0,0,0⟩]) ndl6 Kq
private def nm3U:Sheet:=⟨650000,266501,266501,266501,0,6883500,6825,0x2410c4409abc14fa8537a,374133,0,⟨27926941,[⟨1,28282041⟩,⟨6533,28815800⟩,⟨34482,42976034⟩,⟨91245,91124719⟩,⟨181995,175617798⟩,⟨310917,298341660⟩]⟩,⟨0,[]⟩⟩
private theorem nbh6:nm3U.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm3V:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1435053 1467196:=
 scannedEight (xs:=[⟨1435053,1440344,82482,567603,10763,0xd71e054947bb896d60,0,0,0,0⟩,
  ⟨1440345,1447417,82482,568030,10763,0xd783ebd7fb227f21b5,0,0,0,0⟩,
  ⟨1447418,1456527,82482,568580,10763,0xd807699877d7c5308c,0,0,0,0⟩,
  ⟨1456528,1467195,82482,569241,10765,0xd8a22ca6c1e9f58333,0,0,0,0⟩]) nbh6 Kq
private theorem nm3X:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1467196 1520326:=
 scannedEight (xs:=[⟨1467196,1478953,82482,569951,10765,0xd94d4fe318c451ac47,0,0,0,0⟩,
  ⟨1478954,1492117,82482,570789,10770,0xda0cc3e4fe972f7d4d,0,0,0,0⟩,
  ⟨1492118,1505839,82482,571618,10770,0xdad542333c31af3492,0,0,0,0⟩,
  ⟨1505840,1520325,82482,572581,10780,0xdba8c6fce5a1ae6c6a,0,0,0,0⟩]) nbh6 Kq
private theorem nm3Y:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1520326 1562167:=
 scannedEight (xs:=[⟨1520326,1534300,82482,573426,10780,0xdc75e309d9355b8dea,0,0,0,0⟩,
  ⟨1534301,1542922,82482,572726,10643,0xdcf773de5024b7dd03,0,0,0,0⟩,
  ⟨1542923,1552490,82482,573351,10649,0xdd826b0b64bb6aea9e,0,0,0,0⟩,
  ⟨1552491,1562166,82482,572774,10521,0xde0e86ac37ed8189ff,0,0,0,0⟩]) nbh6 Kq
private theorem nm3W:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1562167 1590001:=
 scannedEight (xs:=[⟨1562167,1574660,82482,572702,10432,0xdec067147228698eb4,0,0,0,0⟩,
  ⟨1574661,1590000,82482,573603,10432,0xdf9df8a8aa034d22a5,0,0,0,0⟩]) nbh6 Kq
theorem nlW2:CoveredEight ⟨8,7,3,0,0,0⟩ 0 1350000 1590001:=((nm3S.join (nm3T.join nm3V)).join (nm3X.join (nm3Y.join nm3W)))
end Aster71.Step14
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nm3Z:Sheet:=⟨650000,241971,241971,241971,0,11569583,10203,0x1c251ad15a1d61122e9f9,358162,0,⟨35514116,[⟨931,35953094⟩,⟨5454,36213239⟩,⟨14641,38278823⟩,⟨27161,43868665⟩,⟨42493,53658929⟩,⟨60326,67318293⟩,⟨80445,84216605⟩,⟨102686,103825878⟩,⟨126923,125780451⟩,⟨153051,149828557⟩,⟨180983,175793253⟩,⟨210645,203544364⟩,⟨241971,232980042⟩,⟨282299,271281973⟩]⟩,⟨0,[]⟩⟩
private theorem ndl7:nm3Z.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm30:CoveredEight ⟨8,7,3,0,0,0⟩ 1 1350000 1426635:=
 scannedEight (xs:=[⟨1350000,1385643,54702,559802,10203,0xb0f40edb373f5e2ffd,0,0,0,0⟩,
  ⟨1385644,1407012,54702,561025,10203,0xb1e8184c2771537ea8,0,0,0,0⟩,
  ⟨1407013,1419593,54702,561745,10203,0xb27812cc68e6976066,0,0,0,0⟩,
  ⟨1419594,1426634,54702,562148,10203,0xb2c8c2f7a87f6c9ee9,0,0,0,0⟩]) ndl7 Kq
private theorem nm31:CoveredEight ⟨8,7,3,0,0,0⟩ 1 1426635 1430549:=
 scannedEight (xs:=[⟨1426635,1430548,54702,562372,10203,0xb2f5a440e471fd56dd,0,0,0,0⟩]) ndl7 Kq
private def nm32:Sheet:=⟨650000,241971,241971,241971,0,11569583,10198,0x1c2390b8e65c151fdbfee,358162,0,⟨35514116,[⟨931,35953094⟩,⟨4465,36111954⟩,⟨11645,37390836⟩,⟨21427,40968213⟩,⟨33408,47553816⟩,⟨47344,57194463⟩,⟨63065,69548619⟩,⟨80445,84216605⟩,⟨99384,100874047⟩,⟨119801,119284806⟩,⟨141628,139278856⟩,⟨164806,160730470⟩,⟨189285,183545350⟩,⟨215020,207648696⟩,⟨241971,232980042⟩,⟨282299,271283221⟩]⟩,⟨0,[]⟩⟩
private theorem nm34:nm32.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm33:CoveredEight ⟨8,7,3,0,0,0⟩ 1 1430549 1433231:=
 scannedEight (xs:=[⟨1430549,1433230,54702,562484,10198,0xb3141bc995bb2d57e4,0,0,0,0⟩]) nm34 Kq
private def nm35:Sheet:=⟨1007500,382257,382257,382257,0,12168571,15612,0xa706f2fc037c4694b0fb4,559840,0,⟨45451757,[⟨1191,46014622⟩,⟨10763,46921777⟩,⟨30208,53773871⟩,⟨56704,70359743⟩,⟨89153,96034410⟩,⟨126896,128853975⟩,⟨169475,167435694⟩,⟨216547,210949495⟩,⟨267843,258875874⟩,⟨323141,310859245⟩,⟨382257,366640929⟩,⟨445966,427274599⟩]⟩,⟨0,[]⟩⟩
private theorem ndl8:nm35.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm36:CoveredEight ⟨8,7,3,0,0,0⟩ 1 1433231 1552153:=
 scannedEight (xs:=[⟨1433231,1466367,99417,873150,15614,0x437bc0ae9c260970234,0,0,0,0⟩,
  ⟨1466368,1498292,99417,875946,15614,0x44043dbd362bb94b90a,0,0,0,0⟩,
  ⟨1498293,1527271,99417,878484,15614,0x4480999f53b5315fd96,0,0,0,0⟩,
  ⟨1527272,1552152,99417,880663,15614,0x44ebb85a7623011738e,0,0,0,0⟩]) ndl8 Kq
private theorem nm37:CoveredEight ⟨8,7,3,0,0,0⟩ 1 1552153 1590001:=
 scannedEight (xs:=[⟨1552153,1572430,99417,882439,15614,0x454344a9519f58568de,0,0,0,0⟩,
  ⟨1572431,1588747,99417,883868,15614,0x4589dde00a38e9465ba,0,0,0,0⟩,
  ⟨1588748,1590000,99417,883979,15614,0x458f5b3a9e6e6d6b1a6,0,0,0,0⟩]) ndl8 Kq
theorem nlW3:CoveredEight ⟨8,7,3,0,0,0⟩ 1 1350000 1590001:=((nm30.join nm31).join (nm33.join (nm36.join nm37)))
end Aster71.Step14
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nm38:Sheet:=⟨650000,243251,243251,243251,0,11804797,10249,0x1c9d306993f4b0643dda2,358995,0,⟨35918305,[⟨941,36362239⟩,⟨5488,36622107⟩,⟨14724,38686824⟩,⟨27309,44279115⟩,⟨42722,54087990⟩,⟨60649,67789667⟩,⟨80873,84753102⟩,⟨103232,104449274⟩,⟨127597,126507082⟩,⟨153863,150672625⟩,⟨181942,176766606⟩,⟨211760,204657896⟩,⟨243251,234244010⟩,⟨283792,272749466⟩]⟩,⟨0,[]⟩⟩
private theorem ndl9:nm38.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm39:CoveredEight ⟨8,7,3,0,0,0⟩ 2 1350000 1425451:=
 scannedEight (xs:=[⟨1350000,1384712,58557,560118,10249,0xb2acdf47a3b58dfe19,0,0,0,0⟩,
  ⟨1384713,1406020,58557,561343,10249,0xb3a3a8322061fd04c3,0,0,0,0⟩,
  ⟨1406021,1418422,58557,562056,10249,0xb4339ad4097ad60b83,0,0,0,0⟩,
  ⟨1418423,1425450,58557,562460,10249,0xb48544eb6a64f36615,0,0,0,0⟩]) ndl9 Kq
private theorem nm4a:CoveredEight ⟨8,7,3,0,0,0⟩ 2 1425451 1429365:=
 scannedEight (xs:=[⟨1425451,1429364,58557,562685,10249,0xb4b2c83e81e215c74a,0,0,0,0⟩]) ndl9 Kq
private def nm4b:Sheet:=⟨650000,243251,243251,243251,0,11804797,10244,0x1c9b9f1eee9b8d0232aa4,358995,0,⟨35918305,[⟨941,36362239⟩,⟨4494,36520935⟩,⟨11711,37798764⟩,⟨21545,41376404⟩,⟨33589,47969623⟩,⟨47598,57632643⟩,⟨63402,70027687⟩,⟨80873,84753102⟩,⟨99913,101484387⟩,⟨120437,119980043⟩,⟨142379,140070377⟩,⟨165679,161627725⟩,⟨190287,184557065⟩,⟨216158,208783083⟩,⟨243251,234244010⟩,⟨283792,272750731⟩]⟩,⟨0,[]⟩⟩
private theorem nm4d:nm4b.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4c:CoveredEight ⟨8,7,3,0,0,0⟩ 2 1429365 1432051:=
 scannedEight (xs:=[⟨1429365,1432050,58557,562798,10244,0xb4d1be71fedbcbf785,0,0,0,0⟩]) nm4d Kq
private def nm4e:Sheet:=⟨1007500,377227,377227,377227,0,17999999,15435,0xa53c52b4fb4b94c1ddcb5,556565,0,⟨55220357,[⟨1447,55902914⟩,⟨10886,56629934⟩,⟨30061,62265539⟩,⟨56190,76665416⟩,⟨88189,100172020⟩,⟨125408,131228267⟩,⟨167396,168380514⟩,⟨213816,210672286⟩,⟨264400,257491265⟩,⟨318931,308427856⟩,⟨377227,363188905⟩,⟨440098,423022336⟩]⟩,⟨0,[]⟩⟩
private theorem nb23:nm4e.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4f:CoveredEight ⟨8,7,3,0,0,0⟩ 2 1432051 1535801:=
 scannedEight (xs:=[⟨1432051,1461250,99702,871205,15437,0x41ba5d8673b3a86f2f4,0,0,0,0⟩,
  ⟨1461251,1488876,99702,873597,15437,0x422c3acda2b11b3b622,0,0,0,0⟩,
  ⟨1488877,1513961,99702,875769,15437,0x4293f47ec6d62ebd605,0,0,0,0⟩,
  ⟨1513962,1535800,99702,877660,15437,0x42ee84cceec4e31b326,0,0,0,0⟩]) nb23 Kq
private theorem nm4g:CoveredEight ⟨8,7,3,0,0,0⟩ 2 1535801 1589162:=
 scannedEight (xs:=[⟨1535801,1553609,99702,879202,15437,0x43388b963b4c28239d7,0,0,0,0⟩,
  ⟨1553610,1568368,99702,880480,15437,0x437604ad5d3101d68ed,0,0,0,0⟩,
  ⟨1568369,1580047,99702,881473,15435,0x43a6b9b716eb972dea0,0,0,0,0⟩,
  ⟨1580048,1589161,99702,882262,15435,0x43ccc8d510fc59b5bd3,0,0,0,0⟩]) nb23 Kq
private theorem nm4h:CoveredEight ⟨8,7,3,0,0,0⟩ 2 1589162 1590001:=
 scannedEight (xs:=[⟨1589162,1590000,99702,882336,15435,0x43d05b2de346e238ce3,0,0,0,0⟩]) nb23 Kq
theorem nlW4:CoveredEight ⟨8,7,3,0,0,0⟩ 2 1350000 1590001:=((nm39.join (nm4a.join nm4c)).join (nm4f.join (nm4g.join nm4h)))
end Aster71.Step14
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
private def nm4D:Sheet:=⟨650000,243111,243111,243111,0,10358542,10235,0x1c48412bb55572a8718e5,358904,0,⟨33619871,[⟨881,34035672⟩,⟨5426,34313192⟩,⟨14659,36508333⟩,⟨27240,42388017⟩,⟨42648,52546859⟩,⟨60569,66555946⟩,⟨80787,83754192⟩,⟨103138,103620510⟩,⟨127495,125802242⟩,⟨153752,150058214⟩,⟨181822,176219635⟩,⟨211630,204160955⟩,⟨243111,233785055⟩,⟨283629,272278620⟩]⟩,⟨0,[]⟩⟩
private theorem ndm3:nm4D.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4E:CoveredEight ⟨8,7,3,0,0,0⟩ 5 1350000 1419138:=
 scannedEight (xs:=[⟨1350000,1382994,73764,559907,10235,0xb2629c4ddf4a01e4a8,0,0,0,0⟩,
  ⟨1382995,1402381,73764,561020,10235,0xb3428e8f8606460116,0,0,0,0⟩,
  ⟨1402382,1413215,73764,561642,10235,0xb3bff4c7c765287058,0,0,0,0⟩,
  ⟨1413216,1419137,73764,561982,10235,0xb40493c587182e1405,0,0,0,0⟩]) ndm3 Kq
private theorem nm4F:CoveredEight ⟨8,7,3,0,0,0⟩ 5 1419138 1422308:=
 scannedEight (xs:=[⟨1419138,1422307,73764,562164,10235,0xb42954d7406aab000a,0,0,0,0⟩]) ndm3 Kq
private def nm4G:Sheet:=⟨650000,243111,243111,243111,0,10358542,10230,0x1c46bdef8260dd1daed55,358904,0,⟨33619871,[⟨881,34035672⟩,⟨4433,34205262⟩,⟨11647,35566108⟩,⟨21479,39347227⟩,⟨33519,46229214⟩,⟨47523,56186784⟩,⟨63321,68831827⟩,⟨80787,83754192⟩,⟨99820,100634394⟩,⟨120338,119244286⟩,⟨142272,139420634⟩,⟨165565,161045392⟩,⟨190165,184026646⟩,⟨216027,208292625⟩,⟨243111,233785055⟩,⟨283629,272279731⟩]⟩,⟨0,[]⟩⟩
private theorem nm4I:nm4G.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4H:CoveredEight ⟨8,7,3,0,0,0⟩ 5 1422308 1424490:=
 scannedEight (xs:=[⟨1422308,1424489,73764,562248,10230,0xb44261a2fcaaea9ad8,0,0,0,0⟩]) nm4I Kq
private def nm4J:Sheet:=⟨1007500,380107,380107,380107,0,16398263,15513,0xa7a2945afaea0d33c615d,558440,0,⟨52769304,[⟨1383,53421884⟩,⟨10896,54194554⟩,⟨30221,60148838⟩,⟨56555,75169931⟩,⟨88805,99360409⟩,⟨126315,131033190⟩,⟨168633,168737659⟩,⟨215415,211541195⟩,⟨266396,258858189⟩,⟨321354,310290100⟩,⟨380107,365553675⟩,⟨443458,425851749⟩]⟩,⟨0,[]⟩⟩
private theorem nb25:nm4J.goodEight ⟨8,7,3,0,0,0⟩=true :=Kq
private theorem nm4K:CoveredEight ⟨8,7,3,0,0,0⟩ 5 1424490 1524199:=
 scannedEight (xs:=[⟨1424490,1451393,111703,870990,15513,0x4286da7abca23c8b26e,0,0,0,0⟩,
  ⟨1451394,1477803,111703,873288,15513,0x42f5b91d5203cabcefa,0,0,0,0⟩,
  ⟨1477804,1502282,111703,875418,15513,0x435cd12562dc72cede8,0,0,0,0⟩,
  ⟨1502283,1524198,111703,877325,15513,0x43b962def4222464155,0,0,0,0⟩]) nb25 Kq
private theorem nm4L:CoveredEight ⟨8,7,3,0,0,0⟩ 5 1524199 1580777:=
 scannedEight (xs:=[⟨1524199,1543023,111703,878963,15513,0x440919a63d4b13560aa,0,0,0,0⟩,
  ⟨1543024,1558365,111703,880298,15513,0x444a3454e69b87c24b7,0,0,0,0⟩,
  ⟨1558366,1570915,111703,881390,15513,0x447f8c3770f23f469d9,0,0,0,0⟩,
  ⟨1570916,1580776,111703,882248,15513,0x44a9844844c35f27d6d,0,0,0,0⟩]) nb25 Kq
private theorem nm4M:CoveredEight ⟨8,7,3,0,0,0⟩ 5 1580777 1590001:=
 scannedEight (xs:=[⟨1580777,1588510,111703,882921,15513,0x44ca789e99e5e6d06f8,0,0,0,0⟩,
  ⟨1588511,1590000,111703,883052,15513,0x44d0e3aaac24d6dc193,0,0,0,0⟩]) nb25 Kq
theorem nlW7:CoveredEight ⟨8,7,3,0,0,0⟩ 5 1350000 1590001:=((nm4E.join (nm4F.join nm4H)).join (nm4K.join (nm4L.join nm4M)))
end Aster71.Step14
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
section
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
section
open Aster71.Step14
theorem regularSevenEight (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hR : ShortEq k₀ H)
    (hu : u₁=7) (hb₀ : 8≤b) (hb₁ : b≤17) (htop : Clipped.endWeight H ≤ 1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ ((b-1)) 5 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117673/6) := by
  subst u₁
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩ := tile (by decide : 0 < 5) (show 5 < (b-1) by omega)
  have hb : b ≤ 28 := by unfold core narrow at hp; omega
  have hN : (b-1) ≤ 54 := by omega
  have hv : 5 ≤ (b-1) := by omega
  have hj := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have high : 90000000000000000 ≤ (clearSet H J I₀).card := by
    have hc := (clear_price h g hn hx).1
    have hi : 1000000*(cash b 7+18) < (clearSet H J I₀).card := by exact_mod_cast hc
    change 90000000000 ≤ cash b 7 at hx
    omega
  have hz := hj.steadySeven g.properties g.rates high hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb le_rfl hv hN
  have hrate : freshRate b ((b-1)) ≤ steadyRate b 7 := by
    interval_cases b <;> decide
  have hcost : ((freshRate b ((b-1)):ℚ)^2/(6:ℚ)^2) ≤ (steadyRate b 7:ℚ)^2/(6:ℚ)^2 := by
    gcongr
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((steadyRate b 7:ℚ)^2/(6:ℚ)^2)
      (117673/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearSevenSurface (hh.model hB.toRoom) htop g hB le_rfl hh.inside hh.vanishes he).1,
      by have : 0<steadyRate b 7 := by interval_cases b <;> decide
         positivity,by positivity⟩
  obtain ⟨v,hv⟩ := has_setting (A₀:=((steadyRate b 7:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩
theorem steadyRegularEight(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hR:ShortEq k₀ H)
  (hu:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))(htop:Clipped.endWeight H≤1)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (b-1) (u₁-2) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((steadyRate b u₁:ℚ)^2) (117673/6):=by
 rcases hu with ⟨rfl,hb⟩|⟨rfl,hb,hb'⟩
 · exact regularFive h g hn hx hp hR rfl hb htop hφ hf
 exact regularSevenEight h g hn hx hp hR rfl hb hb' htop hφ hf
end
section
variable{χ:ℕ}
open Aster71.Step14
theorem selectSExtraEight(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<shared l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=steadyRegularEight hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 unfold shared
 gcongr
theorem selectSFExtraEight(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hx:floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius (simpleIndex χ b u₁)*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ z₀ 0)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=steadyRegularEight hh g hn hgate hp hr hi htop hφ hf
 have hv:Plane.Multiplicity φ δ (radius (simpleIndex χ b u₁)):=by
  unfold radius
  split
  · rename_i heq
    exact Plane.linear_multiplicity hφ hf hsep hd htop (hm heq)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 have hA:=steadyPrice hp (by omega) hB permit.1
 have hC:=steadyPrice hp (by omega) hB permit.2
 refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
 have hτ₀:=lt_of_le_of_lt (Nat.cast_nonneg k) hk
 have hτ₁:=sub_pos.mpr hk
 have hW:=shiftWidth_pos μ hτ₀ (by exact_mod_cast hk₀:(0:ℚ)<k)
 unfold sharpened
 gcongr
theorem rejectSExtraEight(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:Affine.budget (Affine.lane χ) b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧8≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:Affine.SimpleOffer χ b u₁ z₀ l e (Banner.width H) n r)
  (hd:d≤952)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47224*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (selectSExtraEight hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (selectSFExtraEight hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end
end
section
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
theorem Trace.plainEight{gap p:ℕ}(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:600<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:Raw.index H=7∧H.totalDegree=8)
  (ht:Clipped.endWeight H≤1)(hgap:gap=0)
  (hw:Banner.width (toE H)=7)
  (hs:topSlope H=H.totalDegree+j)
  (hm:Means ρ fam E H (data14 H r 0 gap p))
  (hp₀:p=0∨3≤p)
  (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
  (hc:sheet.checkEight (data14 H r 0 gap p) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 rw[Aster71.Step14.Sheet.checkEight,Bool.and_eq_true] at hc
 obtain⟨htest,hwin⟩:=hc
 let f:=data14 H r 0 gap p
 change sheet.goodEight f=true at htest
 rw[Aster71.Step14.Sheet.goodEight,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,h7⟩:=htest
 have page:Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have charge: ∑t∈range (sheet.w+1),Banner.increment sheet.a sheet.w H.totalDegree
   (Raw.index H) (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
  have ha':∃c d:ℕ,2*c+3*d=Banner.width (toE H)∧c+d≤H.totalDegree:=
   ⟨2,1,hw.symm,by rw[hcase.2];decide⟩
  have hplan:=ordinaryPlan_sound hw₁ hw₂ hb₁ hu hq ha'
  have hpos:0<Banner.width (toE H):=by rw[hw];decide
  refine Nodes.bound hplan hpos ?_
  rw[hw]
  exact h7
 have hwin':x.basic (f.fund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 rw[Aster71.Step14.Sheet.tip,Aster71.Step14.Sheet.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.basic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  (fun _=>hcre) (by intro h;change p=1 at h;clear * - hp₀ h;omega) (by intro h;change p=2 at h;clear * - hp₀ h;omega) hμ
 have hpay:=Bevel.Window.licensed hguard hr hdue
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.full_vault hh.toAtom τ.positive
  (Bevel.index_caps H).1 (by rw[hz]) (Bevel.index_caps H).2 (by rw[hp]) hs.le (Or.inl hs)
  (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H))) (π:=S.swap sheet.l)
  (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
 simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
 obtain⟨table⟩:=g.table
 have ht':Clipped.endWeight (toE H)≤1:=by rw[Clipped.base_top];exact ht
 have hmix:simpleIndex f.lane H.totalDegree (Raw.index H)=5 →
   pderiv 2 (pderiv 3 (toE H))≠0:=by
  have hlane:f.lane=31:=by simp[f,data14,Info.lane,hgap]
  simp[hlane,simpleIndex,hcase.1]
 exact rejectSExtraEight (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
  hpermit ht' hmix (Or.inr ⟨hcase.1,hcase.2.ge,by rw[hcase.2];decide⟩) hφ hff ρ h₀ hroof page (Affine.simpleOffer he hq hn hchain)
  τ.tight hstep (fun z hz i j h₁ h₂=>τ.further hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
theorem Trace.routeEightLinear(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:600<D.natDegree)
  (hb:H.totalDegree=8)(hu:Raw.index H=7)(ht:Clipped.endWeight H≤1)
  (hw:Banner.width (toE H)=7)(hs:topSlope H=H.totalDegree+v)
  (hv₁:v≤7)
  (hl:1350000≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H<1590001):False:=by
 have hc:CoveredEight ⟨8,7,3,0,0,0⟩ v 1350000 1590001:=by
  clear * - hv₁
  interval_cases v
  · exact nlW2
  · exact nlW3
  · exact nlW4
  · exact nlW5
  · exact nlW6
  · exact nlW7
  · exact nlW8
  · exact nlW9
 have hc':CoveredEight (data14 H 3 0 0 0) v 1350000 1590001:=by
  unfold data14
  rw[hb,hu]
  exact hc
 have hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H):=by
  rw[hu,hb]
  decide+kernel
 obtain⟨s,x,h₁,h₂,hc⟩:=hc' _ hl hr
 exact τ.plainEight g hh hd hgate ⟨hu,hb⟩ ht rfl hw hs (Means.standard hh rfl)
  (Or.inl rfl) (by intro h;exact False.elim ((by decide:¬3≤(0:ℕ)) h)) hc h₁ h₂
end
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel
private def sc0 : Sheet := ⟨910000,341209,80321,160386,160642,5838641,13707,0x66e4ee6f834557899fcab,0,0,⟨66075470,[⟨1732,66897558⟩,⟨8727,67234168⟩,⟨22937,69934274⟩,⟨42300,77422793⟩,⟨66013,91023936⟩,⟨93594,110669394⟩,⟨124710,135593714⟩,⟨159110,164991830⟩,⟨196595,198239054⟩,⟨237006,234891215⟩,⟨280207,274628356⟩,⟨326082,317215317⟩,⟨398077,385601550⟩]⟩,⟨0,[]⟩⟩
private def sc1 : Sheet := ⟨650000,256257,59227,118452,118454,4049500,6825,0x1e4709765eccc2b01be23,0,0,⟨47094020,[⟨1234,47680008⟩,⟨6397,47937280⟩,⟨16885,49997399⟩,⟨31176,55685173⟩,⟨48678,65945633⟩,⟨69036,80666594⟩,⟨92002,99246999⟩,⟨117391,121088077⟩,⟨145059,145738191⟩,⟨174885,173348270⟩,⟨206771,203677415⟩,⟨240630,235891177⟩,⟨298966,291403573⟩]⟩,⟨0,[]⟩⟩
private def sc2 : Sheet := ⟨910000,340197,80236,159367,160472,5853426,13682,0x662b279ed145c316b16cc,0,0,⟨66110732,[⟨1733,66933252⟩,⟨8702,67267191⟩,⟨22859,69946350⟩,⟨42150,77380802⟩,⟨65775,90894913⟩,⟨93253,110430262⟩,⟨124253,135230626⟩,⟨158525,164495002⟩,⟨195871,197600235⟩,⟨236131,234101025⟩,⟨279171,273678826⟩,⟨324876,316099068⟩,⟨396896,384496767⟩]⟩,⟨0,[]⟩⟩
private def sc3 : Sheet := ⟨650000,255281,59001,118000,118002,4049500,6825,0x1df5cb635932cf621735d,0,0,⟨47048406,[⟨1233,47633824⟩,⟨6376,47889373⟩,⟨16824,49936074⟩,⟨31060,55588720⟩,⟨48496,65792452⟩,⟨68775,80438534⟩,⟨91653,98932942⟩,⟨116945,120679089⟩,⟨144507,145225996⟩,⟨174219,172701279⟩,⟨205982,202913316⟩,⟨239712,235004262⟩,⟨297827,290306255⟩]⟩,⟨0,[]⟩⟩
private def sc4 : Sheet := ⟨910000,339875,79810,158764,159620,5708149,13640,0x6546e7e1f418618bc6933,0,0,⟨65266761,[⟨1711,66078818⟩,⟨8648,66414003⟩,⟨22742,69102522⟩,⟨41945,76554260⟩,⟨65464,90078985⟩,⟨92819,109598421⟩,⟨123679,134347071⟩,⟨157796,163526303⟩,⟨194973,196517955⟩,⟨235052,232882546⟩,⟨277898,272303708⟩,⟨323396,314549042⟩,⟨396520,383989115⟩]⟩,⟨0,[]⟩⟩
private def sc5 : Sheet := ⟨650000,253331,58551,117100,117102,4049500,6825,0x1d554df75d5285fea4d36,0,0,⟨46957137,[⟨1231,47541415⟩,⟨6335,47793630⟩,⟨16703,49813774⟩,⟨30830,55397035⟩,⟨48132,65486460⟩,⟨68256,79985149⟩,⟨90959,98308586⟩,⟨116058,119865862⟩,⟨143408,144206431⟩,⟨172893,171413036⟩,⟨204413,201393713⟩,⟨237885,233239025⟩,⟨295552,288114505⟩]⟩,⟨0,[]⟩⟩
private def sc6 : Sheet := ⟨910000,339371,80391,159053,160782,5669153,13672,0x6558c4565dfa6cab1d471,0,0,⟨65018729,[⟨1704,65827710⟩,⟨8673,66167240⟩,⟨22831,68889448⟩,⟨42123,76427446⟩,⟨65750,90086165⟩,⟨93230,109766571⟩,⟨124232,134689410⟩,⟨158506,164050112⟩,⟨195854,197229722⟩,⟨236117,233789137⟩,⟨279160,273413281⟩,⟨324867,315869869⟩,⟨395932,383364530⟩]⟩,⟨0,[]⟩⟩
private def sc7 : Sheet := ⟨650000,243459,56269,112536,112538,4225000,6825,0x1a6f6bd673fddead08ae7,0,0,⟨47492920,[⟨1245,48083794⟩,⟨6149,48313974⟩,⟨16110,50162242⟩,⟨29684,55304278⟩,⟨46307,64687718⟩,⟨65643,78307690⟩,⟨87455,95649863⟩,⟨111570,116156482⟩,⟨137848,139385163⟩,⟨166177,165185638⟩,⟨196462,193988113⟩,⟨228622,224582523⟩,⟨284035,277309999⟩]⟩,⟨0,[]⟩⟩
private def sc8 : Sheet := ⟨910000,338943,80450,158079,160900,5702157,13667,0x6520df673c0711087c991,0,0,⟨65188090,[⟨1708,65999168⟩,⟨8659,66336022⟩,⟨22778,69037073⟩,⟨42018,76521924⟩,⟨65581,90098197⟩,⟨92987,109680289⟩,⟨123906,134498400⟩,⟨158087,163749737⟩,⟨195335,196817739⟩,⟨235489,233260663⟩,⟨278415,272763443⟩,⟨324000,315095902⟩,⟨395433,382925738⟩]⟩,⟨0,[]⟩⟩
private def sc9 : Sheet := ⟨650000,252681,58400,116798,116800,4225000,6825,0x1d480974d4c175597da79,0,0,⟨47936584,[⟨1256,48533000⟩,⟨6346,48778625⟩,⟨16686,50748892⟩,⟨30776,56211536⟩,⟨48031,66127302⟩,⟨68101,80441644⟩,⟨90743,98594070⟩,⟨115775,119998784⟩,⟨143052,144201624⟩,⟨172458,171292762⟩,⟨203893,201190187⟩,⟨237276,232948997⟩,⟨294794,287680544⟩]⟩,⟨0,[]⟩⟩
private def sc10 : Sheet := ⟨910000,338699,79661,159201,159322,5770419,13590,0x64a0b20c9a6e9123af80d,0,0,⟨65566931,[⟨1718,66382704⟩,⟨8658,66716552⟩,⟨22757,69395119⟩,⟨41969,76824418⟩,⟨65497,90318421⟩,⟨92864,109810509⟩,⟨123737,134539416⟩,⟨157868,163707011⟩,⟨195061,196694749⟩,⟨235157,233060828⟩,⟨278021,272487691⟩,⟨323538,314742073⟩,⟨395148,382767864⟩]⟩,⟨0,[]⟩⟩
private def sc11 : Sheet := ⟨910000,340311,80335,154509,160670,6183620,13684,0x6696457025c1d28908e29,0,0,⟨67962673,[⟨1781,68808144⟩,⟨8647,69123364⟩,⟨22595,71657952⟩,⟨41601,78727625⟩,⟨64877,91681781⟩,⟨91950,110562272⟩,⟨122492,134683277⟩,⟨156257,163267503⟩,⟨193052,195693474⟩,⟨232717,231507358⟩,⟨275122,270386013⟩,⟨320151,312087505⟩,⟨397029,385002986⟩]⟩,⟨0,[]⟩⟩
private def sc12 : Sheet := ⟨650000,248187,57362,114722,114724,4225000,6825,0x1bdee993e9279de0b67b2,0,0,⟨47720898,[⟨1251,48314620⟩,⟨6250,48552669⟩,⟨16406,50463324⟩,⟨30244,55768916⟩,⟨47192,65425304⟩,⟨66904,79400889⟩,⟨89142,97158914⟩,⟨113727,118126035⟩,⟨140518,141855078⟩,⟨169399,168318385⟩,⟨200274,197682621⟩,⟨233060,228873040⟩,⟨289551,282626832⟩]⟩,⟨0,[]⟩⟩
private def sc13 : Sheet := ⟨910000,340735,79755,158385,159510,5845004,13623,0x6606f14a8c9f95eff40bc,0,0,⟨66088830,[⟨1732,66911081⟩,⟨8658,67240982⟩,⟨22729,69889135⟩,⟨41902,77242734⟩,⟨65383,90625007⟩,⟨92694,109991832⟩,⟨123504,134598050⟩,⟨157567,163650825⟩,⟨194685,196528453⟩,⟨234699,232786547⟩,⟨277477,272108077⟩,⟨322902,314256286⟩,⟨397524,385119144⟩]⟩,⟨0,[]⟩⟩
private def sc14 : Sheet := ⟨650000,251707,58175,116348,116350,4225000,6825,0x1cf8c5b8e7405fd9bd4ce,0,0,⟨47889920,[⟨1255,48485754⟩,⟨6325,48729710⟩,⟨16625,50686932⟩,⟨30661,56115661⟩,⟨47849,65974863⟩,⟨67842,80216175⟩,⟨90396,98282785⟩,⟨115331,119592572⟩,⟨142503,143693045⟩,⟨171795,170648100⟩,⟨203109,200430318⟩,⟨236362,232065359⟩,⟨293658,286585551⟩]⟩,⟨0,[]⟩⟩
private theorem nlM7:Covered ⟨8,7,3,2,0,0⟩ 0 1350000 1474811:=
 scanned (xs:=[⟨sc0,⟨1350000,1397188,84553,779973,13707,0x28474055ef3f18f92d5,0,0,0,0⟩⟩,
  ⟨sc0,⟨1397189,1426141,84553,782199,13707,0x288fcf44abf29634fc8,0,0,0,0⟩⟩,
  ⟨sc0,⟨1426142,1442959,84553,783492,13707,0x28ba12f2b690acde6e6,0,0,0,0⟩⟩,
  ⟨sc1,⟨1442960,1474810,72392,561910,9852,0xba266bba6fdab473dd,0,0,0,0⟩⟩]) Kq
private theorem nlM8:Covered ⟨8,7,3,2,0,0⟩ 0 1474811 1583846:=
 scanned (xs:=[⟨sc1,⟨1474811,1508070,72392,563748,9852,0xbba774958b6c164a84,0,0,0,0⟩⟩,
  ⟨sc1,⟨1508071,1531347,72392,563990,9734,0xbcb98f14316cb78f9e,0,0,0,0⟩⟩,
  ⟨sc1,⟨1531348,1556063,72392,564953,9691,0xbdd62546cbf0f9f5ca,0,0,0,0⟩⟩,
  ⟨sc1,⟨1556064,1583845,72392,565631,9600,0xbf12af70882ab722d0,0,0,0,0⟩⟩]) Kq
private theorem nlM9:Covered ⟨8,7,3,2,0,0⟩ 0 1583846 1590001:=
 scanned (xs:=[⟨sc1,⟨1583846,1590000,72392,565964,9600,0xbf593c539d05377fc3,0,0,0,0⟩⟩]) Kq
theorem nlM6:Covered ⟨8,7,3,2,0,0⟩ 0 1350000 1590001:=(nlM7.join (nlM8.join nlM9))
private theorem nlN1:Covered ⟨8,7,3,2,0,0⟩ 1 1350000 1469966:=
 scanned (xs:=[⟨sc2,⟨1350000,1395539,85686,779644,13682,0x2810bca893eece0af8f,0,0,0,0⟩⟩,
  ⟨sc2,⟨1395540,1422838,85686,781739,13682,0x2854af520f97b144802,0,0,0,0⟩⟩,
  ⟨sc2,⟨1422839,1438865,85686,782969,13682,0x287caef80c6e4bd85b0,0,0,0,0⟩⟩,
  ⟨sc3,⟨1438866,1469965,72116,561336,9816,0xb89f237a7fce669599,0,0,0,0⟩⟩]) Kq
private theorem nlN2:Covered ⟨8,7,3,2,0,0⟩ 1 1469966 1566530:=
 scanned (xs:=[⟨sc3,⟨1469966,1502456,72116,563125,9816,0xba13461ffdac6d8d63,0,0,0,0⟩⟩,
  ⟨sc3,⟨1502457,1519807,72116,562701,9659,0xbae19f44f03f736042,0,0,0,0⟩⟩,
  ⟨sc3,⟨1519808,1541348,72116,563877,9660,0xbbd5ad8783294b1907,0,0,0,0⟩⟩,
  ⟨sc3,⟨1541349,1566529,72116,565160,9651,0xbcf3b5f240c8f294e3,0,0,0,0⟩⟩]) Kq
private theorem nlN3:Covered ⟨8,7,3,2,0,0⟩ 1 1566530 1590001:=
 scanned (xs:=[⟨sc3,⟨1566530,1590000,72116,566432,9651,0xbdff3462aa4fa57983,0,0,0,0⟩⟩]) Kq
theorem nlN0:Covered ⟨8,7,3,2,0,0⟩ 1 1350000 1590001:=(nlN1.join (nlN2.join nlN3))
private theorem nlN5:Covered ⟨8,7,3,2,0,0⟩ 2 1350000 1467733:=
 scanned (xs:=[⟨sc4,⟨1350000,1394059,86964,779191,13640,0x27e89237acf591e7e53,0,0,0,0⟩⟩,
  ⟨sc4,⟨1394060,1420448,86964,781210,13640,0x2829d693fb69b0dc24b,0,0,0,0⟩⟩,
  ⟨sc4,⟨1420449,1435923,86964,782394,13640,0x285035d777244b87a5f,0,0,0,0⟩⟩,
  ⟨sc5,⟨1435924,1467732,71566,560644,9749,0xb5e68c3bc658264e2e,0,0,0,0⟩⟩]) Kq
private theorem nlN6:Covered ⟨8,7,3,2,0,0⟩ 2 1467733 1567863:=
 scanned (xs:=[⟨sc5,⟨1467733,1500941,71566,562460,9749,0xb75b2af1fe3c1f8448,0,0,0,0⟩⟩,
  ⟨sc5,⟨1500942,1521717,71566,562567,9632,0xb849f5704da52aef86,0,0,0,0⟩⟩,
  ⟨sc5,⟨1521718,1542999,71566,563378,9594,0xb937e798416e062efb,0,0,0,0⟩⟩,
  ⟨sc5,⟨1543000,1567862,71566,564716,9594,0xba4cc5807e1dd3f1fd,0,0,0,0⟩⟩]) Kq
private theorem nlN7:Covered ⟨8,7,3,2,0,0⟩ 2 1567863 1590001:=
 scanned (xs:=[⟨sc5,⟨1567863,1590000,71566,565909,9594,0xbb444dee43ad6e9da1,0,0,0,0⟩⟩]) Kq
theorem nlN4:Covered ⟨8,7,3,2,0,0⟩ 2 1350000 1590001:=(nlN5.join (nlN6.join nlN7))
private theorem nlN9:Covered ⟨8,7,3,2,0,0⟩ 3 1350000 1464976:=
 scanned (xs:=[⟨sc6,⟨1350000,1391860,89850,779281,13672,0x27eb2dee3119559de10,0,0,0,0⟩⟩,
  ⟨sc6,⟨1391861,1417706,89850,781263,13672,0x282b448dc08491bcdb0,0,0,0,0⟩⟩,
  ⟨sc6,⟨1417707,1432284,89850,782381,13672,0x284f820086913330baf,0,0,0,0⟩⟩,
  ⟨sc7,⟨1432285,1464975,68777,557687,9418,0xa8b5009b78770556c5,0,0,0,0⟩⟩]) Kq
private theorem nlO0:Covered ⟨8,7,3,2,0,0⟩ 3 1464976 1553165:=
 scanned (xs:=[⟨sc7,⟨1464976,1496493,68777,559352,9418,0xa9f2a74055634f2206,0,0,0,0⟩⟩,
  ⟨sc7,⟨1496494,1513659,68777,559340,9313,0xaaa52beef9180a564b,0,0,0,0⟩⟩,
  ⟨sc7,⟨1513660,1533204,68777,560361,9313,0xab68f2e2fc066632ca,0,0,0,0⟩⟩,
  ⟨sc7,⟨1533205,1553164,68777,561305,9302,0xac316532b20df54807,0,0,0,0⟩⟩]) Kq
private theorem nlO1:Covered ⟨8,7,3,2,0,0⟩ 3 1553165 1590001:=
 scanned (xs:=[⟨sc7,⟨1553165,1573321,68777,561639,9223,0xacfaae9c0b23169ebc,0,0,0,0⟩⟩,
  ⟨sc7,⟨1573322,1590000,68777,562503,9223,0xada172d7986f3899f4,0,0,0,0⟩⟩]) Kq
theorem nlN8:Covered ⟨8,7,3,2,0,0⟩ 3 1350000 1590001:=(nlN9.join (nlO0.join nlO1))
private theorem nlO3:Covered ⟨8,7,3,2,0,0⟩ 4 1350000 1456533:=
 scanned (xs:=[⟨sc8,⟨1350000,1391461,94172,779210,13667,0x27d7d85a5b03e2c6a7d,0,0,0,0⟩⟩,
  ⟨sc8,⟨1391462,1415554,94172,781057,13667,0x281375a60e4cb9a85e5,0,0,0,0⟩⟩,
  ⟨sc8,⟨1415555,1429486,94172,782125,13667,0x283602c27cd965584ba,0,0,0,0⟩⟩,
  ⟨sc9,⟨1429487,1456532,71382,559728,9713,0xb49358cf63a93ee669,0,0,0,0⟩⟩]) Kq
private theorem nlO4:Covered ⟨8,7,3,2,0,0⟩ 4 1456533 1550245:=
 scanned (xs:=[⟨sc9,⟨1456533,1485770,71382,561321,9713,0xb5d881aa36a08fdc72,0,0,0,0⟩⟩,
  ⟨sc9,⟨1485771,1515399,71382,562944,9714,0xb7231c120386006512,0,0,0,0⟩⟩,
  ⟨sc9,⟨1515400,1531061,71382,562302,9545,0xb7d7a5c3fa6549bcd3,0,0,0,0⟩⟩,
  ⟨sc9,⟨1531062,1550244,71382,563338,9546,0xb8ab04aebc8abb4282,0,0,0,0⟩⟩]) Kq
private theorem nlO5:Covered ⟨8,7,3,2,0,0⟩ 4 1550245 1590001:=
 scanned (xs:=[⟨sc9,⟨1550245,1572706,71382,564350,9525,0xb9a2cb201a54b5daa0,0,0,0,0⟩⟩,
  ⟨sc9,⟨1572707,1590000,71382,565275,9525,0xba621009d52d6c9622,0,0,0,0⟩⟩]) Kq
theorem nlO2:Covered ⟨8,7,3,2,0,0⟩ 4 1350000 1590001:=(nlO3.join (nlO4.join nlO5))
private theorem nlO7:Covered ⟨8,7,3,2,0,0⟩ 5 1350000 1452639:=
 scanned (xs:=[⟨sc10,⟨1350000,1391304,101212,778577,13590,0x27a89b2cf0d645e47e2,0,0,0,0⟩⟩,
  ⟨sc10,⟨1391305,1415035,101212,780386,13590,0x27e2c4e25091c3d88c0,0,0,0,0⟩⟩,
  ⟨sc10,⟨1415036,1428075,101212,781380,13590,0x2802cd28c57b39f81ca,0,0,0,0⟩⟩,
  ⟨sc9,⟨1428076,1452638,71382,559457,9706,0xb46d15b854be9c3bbe,0,0,0,0⟩⟩]) Kq
private theorem nlO8:Covered ⟨8,7,3,2,0,0⟩ 5 1452639 1540563:=
 scanned (xs:=[⟨sc9,⟨1452639,1479657,71382,560928,9706,0xb59951c16857b08199,0,0,0,0⟩⟩,
  ⟨sc9,⟨1479658,1507521,71382,562445,9706,0xb6cff4ebd33b43e788,0,0,0,0⟩⟩,
  ⟨sc9,⟨1507522,1523901,71382,562315,9590,0xb78b9ce4165323d3ea,0,0,0,0⟩⟩,
  ⟨sc9,⟨1523902,1540562,71382,562873,9552,0xb844c1fc8b4ec6ea14,0,0,0,0⟩⟩]) Kq
private theorem nlO9:Covered ⟨8,7,3,2,0,0⟩ 5 1540563 1590001:=
 scanned (xs:=[⟨sc9,⟨1540563,1560142,71382,563886,9548,0xb91d02155a77ac1ef9,0,0,0,0⟩⟩,
  ⟨sc9,⟨1560143,1582137,71382,564251,9459,0xba0df3195c893d4fad,0,0,0,0⟩⟩,
  ⟨sc9,⟨1582138,1590000,71382,564670,9459,0xba64e8708f5b388fe4,0,0,0,0⟩⟩]) Kq
theorem nlO6:Covered ⟨8,7,3,2,0,0⟩ 5 1350000 1590001:=(nlO7.join (nlO8.join nlO9))
private theorem nlP1:Covered ⟨8,7,3,2,0,0⟩ 6 1350000 1460286:=
 scanned (xs:=[⟨sc11,⟨1350000,1393921,113379,779536,13684,0x2805b91ddf8e25c4f65,0,0,0,0⟩⟩,
  ⟨sc11,⟨1393922,1417516,113379,781347,13684,0x28406bbaa4dca1ccfd1,0,0,0,0⟩⟩,
  ⟨sc11,⟨1417517,1429776,113379,782288,13684,0x285efd2b0cc7b8ba245,0,0,0,0⟩⟩,
  ⟨sc12,⟨1429777,1460285,80040,558614,9557,0xaebc60c1bd8c0bb48c,0,0,0,0⟩⟩]) Kq
private theorem nlP2:Covered ⟨8,7,3,2,0,0⟩ 6 1460286 1557862:=
 scanned (xs:=[⟨sc12,⟨1460286,1491250,80040,560274,9557,0xb0047a9a0c4a8c2d04,0,0,0,0⟩⟩,
  ⟨sc12,⟨1491251,1520518,80040,561843,9557,0xb13bba7e7537c98adc,0,0,0,0⟩⟩,
  ⟨sc12,⟨1520519,1539138,80040,561845,9445,0xb204ab6573c7f03073,0,0,0,0⟩⟩,
  ⟨sc12,⟨1539139,1557861,80040,562603,9419,0xb2ca7934935387cebf,0,0,0,0⟩⟩]) Kq
private theorem nlP3:Covered ⟨8,7,3,2,0,0⟩ 6 1557862 1590001:=
 scanned (xs:=[⟨sc12,⟨1557862,1577874,80040,562731,9317,0xb39bd216c35c7bf37f,0,0,0,0⟩⟩,
  ⟨sc12,⟨1577875,1590000,80040,563366,9317,0xb41b8ec89c7e7f5538,0,0,0,0⟩⟩]) Kq
theorem nlP0:Covered ⟨8,7,3,2,0,0⟩ 6 1350000 1590001:=(nlP1.join (nlP2.join nlP3))
private theorem nlP5:Covered ⟨8,7,3,2,0,0⟩ 7 1350000 1483837:=
 scanned (xs:=[⟨sc13,⟨1350000,1403879,135420,779804,13623,0x281e25aadaae3366d7e,0,0,0,0⟩⟩,
  ⟨sc13,⟨1403880,1425838,135420,781482,13623,0x2854971ccfacd8ae287,0,0,0,0⟩⟩,
  ⟨sc14,⟨1425839,1454043,84951,559180,9664,0xb329bc112cc6807444,0,0,0,0⟩⟩,
  ⟨sc14,⟨1454044,1483836,84951,560795,9664,0xb4712609a3e94c1589,0,0,0,0⟩⟩]) Kq
private theorem nlP6:Covered ⟨8,7,3,2,0,0⟩ 7 1483837 1566922:=
 scanned (xs:=[⟨sc14,⟨1483837,1512559,84951,562352,9664,0xb5adf1bb17a0b7d0f9,0,0,0,0⟩⟩,
  ⟨sc14,⟨1512560,1529299,84951,562243,9549,0xb66ae23721369c6a71,0,0,0,0⟩⟩,
  ⟨sc14,⟨1529300,1548043,84951,563247,9549,0xb7382f4951e238b7fa,0,0,0,0⟩⟩,
  ⟨sc14,⟨1548044,1566921,84951,563688,9486,0xb806c55c5dfc89c542,0,0,0,0⟩⟩]) Kq
private theorem nlP7:Covered ⟨8,7,3,2,0,0⟩ 7 1566922 1590001:=
 scanned (xs:=[⟨sc14,⟨1566922,1586336,84951,564025,9410,0xb8da9a82c8e62cf9f1,0,0,0,0⟩⟩,
  ⟨sc14,⟨1586337,1590000,84951,564220,9410,0xb902e6dc7e416df5cd,0,0,0,0⟩⟩]) Kq
theorem nlP4:Covered ⟨8,7,3,2,0,0⟩ 7 1350000 1590001:=(nlP5.join (nlP6.join nlP7))
end Aster71.Step14
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
theorem Trace.routeEightSeven(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hd:600<D.natDegree)
  (hb:H.totalDegree=8)(hu:Raw.index H=7)(ht:Clipped.endWeight H=2)
  (hp:Bevel.topPair H=3)(hs:topSlope H=H.totalDegree+v)
  (hv₁:v≤7)
  (hl:1350000≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H<1590001):False:=by
 have hc:Ready14 8 7 3 2 v 1350000 1590001:=by
  clear * - hv₁
  interval_cases v
  · exact .fixed nlM6
  · exact .fixed nlN0
  · exact .fixed nlN4
  · exact .fixed nlN8
  · exact .fixed nlO2
  · exact .fixed nlO6
  · exact .fixed nlP0
  · exact .fixed nlP4
 have hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H):=by
  rw[hu,hb]
  decide+kernel
 refine τ.nfg1 g hh hd hgate hu.le ht hs hl hr ?_
 rw[hb,hu,hp]
 exact hc
end Aster71.Swell
end
end
