import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.JetRatesHigh72
import ProximityPrize.SubmissionBinaryLower.BranchG128Cert0x66
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.ScoreGRange70
import ProximityPrize.SubmissionBinaryLower.ScoreGUpper70
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.StrongExtraG72
import ProximityPrize.SubmissionBinaryLower.TriBands72
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG12863x116
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG12863x189hh0u0r1
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG12863x201
import ProximityPrize.SubmissionBinaryLower.PriceH70Other128
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofG12863N1
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofG12863N2
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.LocalG128At128x65
import ProximityPrize.SubmissionBinaryLower.PointG12863
import ProximityPrize.SubmissionBinaryLower.PointG128Aux63
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG128y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 45000000
set_option maxRecDepth 7200

/-- Height 128 charge regions after projecting onto the coordinates used by the bids. -/
private theorem bandCharge128x72 {z y j c x:ℚ} (band:Band53 128 z y j c x):
  256*j≤125*y ∧
  ((y≤8448∧5*j≤2*y+400) ∨
    (8448≤y)) ∧
  ((y≤2048∧40*j≤11*y) ∨
    (2304≤y∧y≤8448∧2*j+1370≤y) ∨
    (8448≤y)) ∧
  ((y=256∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (512≤y∧y≤2048∧40*j≤11*y) ∨
    (2304≤y∧y≤8448∧2*j+1370≤y) ∨
    (8448≤y)) ∧
  ((y=256∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (y=512∧j≤128∧z=0∧c≤0) ∨
    (768≤y∧y≤2048∧40*j≤11*y) ∨
    (2304≤y∧y≤3840∧2*j+1370≤y) ∨
    (4096≤y∧y≤6144∧2*j+1460≤y∧5*j≤2*y+400∧2*j+z≤y+120∧z≤1408) ∨
    (6400≤y∧y≤8448∧5*j≤2*y+400) ∨
    (8448≤y)):=by
 have four: (y=256∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (y=512∧j≤128∧z=0∧c≤0) ∨
    (768≤y∧y≤2048∧40*j≤11*y) ∨
    (2304≤y∧y≤3840∧2*j+1370≤y) ∨
    (4096≤y∧y≤6144∧2*j+1460≤y∧5*j≤2*y+400∧2*j+z≤y+120∧z≤1408) ∨
    (6400≤y∧y≤8448∧5*j≤2*y+400) ∨
    (8448≤y):=by
  rcases band.ranges128 with a|a|a|a|a|a|a|a|a|a|a|a|a
  ·exact .inl a
  ·exact .inr (.inl a)
  ·right;right;left;exact ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩
  ·right;right;left;exact ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩
  ·right;right;left;exact ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩
  ·right;right;left;exact ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩
  ·right;right;left;exact ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩
  ·right;right;left;exact ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩
  ·right;right;right;exact .inl a
  ·right;right;right;right;exact .inl a
  ·right;right;right;right;right;exact .inl ⟨a.1,by linarith only[a],a.2.2.2⟩
  ·right;right;right;right;right;exact .inl ⟨by linarith only[a],a.2⟩
  ·right;right;right;right;right;exact .inr a
 have two: (y=256∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (512≤y∧y≤2048∧40*j≤11*y) ∨
    (2304≤y∧y≤8448∧2*j+1370≤y) ∨
    (8448≤y):=by
  rcases four with a|a|a|a|a|a|a
  ·exact .inl a
  ·exact .inr (.inl ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩)
  ·exact .inr (.inl ⟨by linarith only[a],a.2⟩)
  ·exact .inr (.inr (.inl ⟨a.1,by linarith only[a],a.2.2⟩))
  ·exact .inr (.inr (.inl ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩))
  ·refine .inr (.inr (.inl ⟨by linarith only[a],a.2.1,?_⟩))
   rcases band.middle128 rfl with b|b|b <;> linarith only[a,b]
  ·exact .inr (.inr (.inr a))
 have one: (y≤2048∧40*j≤11*y) ∨
    (2304≤y∧y≤8448∧2*j+1370≤y) ∨
    (8448≤y):=by
  rcases two with a|a|a
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl a.2
  exact .inr a
 have small: (y≤8448∧5*j≤2*y+400) ∨
    (8448≤y):=by
  rcases four with a|a|a|a|a|a|a
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl ⟨by linarith only[a],a.2.2.2.1⟩
  ·exact .inl a.2
  exact .inr a
 refine ⟨?_,small,one,two,four⟩
 have zn:=band.zn
 have mn:=band.mn
 norm_num at mn
 have fine:=band.fine (by decide)
 rcases one with a|a|a
 ·linarith only[a,mn,zn]
 ·linarith only[a]
 ·linarith only[a,mn,fine]

set_option maxHeartbeats 45000000 in
theorem activeG128y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (guard0:Guard53 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6))
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:TriWitness72 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨mode,sel,joint,cr,xr,sr,w2,v2,band,fee,prices,mfee,duo,jet,large,triple⟩:=w
  obtain ⟨slim,coarse0,coarse1,coarse2,coarse4⟩:=bandCharge128x72 band
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine:=band.fine (by decide)
  have oldG0:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG0
  have oldG1:=prices ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x1x60 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG1
  have oldG3:=prices ⟨31351801,15676026,-24569925,5401753,6883809,-12284962,-3330223,0,223327,15692015,0,5000000000,-3648014,20,348395,0,250498⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1280x66 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG3
  have oldG4:=prices ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1281x66 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG4
  have oldG11:=prices ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128range0x64 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG11
  have oldG13:=prices ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableG128_0_63 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG13
  have oldG14:=prices ⟨27444720445,8722361722,-13484026484,2981182562,3760848180,-6742014742,-1831803643,0,164975483,13484034484,0,100000006000,-2025762747,100,199347461,0,136486545⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact quota70g158h128mid⟩
  norm_num[Line53.total,Line53.offset] at oldG14
  have oldG15:=prices ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact quota70g158h128strong⟩
  norm_num[Line53.total,Line53.offset] at oldG15
  have oldG16:=prices ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact quota70g158h128top⟩
  norm_num[Line53.total,Line53.offset] at oldG16
  have oldG17:=prices ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p1⟩
  norm_num[Line53.total,Line53.offset] at oldG17
  have oldG18:=prices ⟨11330132400,7226699137,-23114238005,4720146739,6836977623,-10560988862,-2934514811,160831897,185315252,6096469778,47919821,960,-3640871207,2120,333102028,34905702,244860902⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p2⟩
  norm_num[Line53.total,Line53.offset] at oldG18
  have oldG22:=prices ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact quota70g147h128small⟩
  norm_num[Line53.total,Line53.offset] at oldG22
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.p8,b.p15,b.p16,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,gate.short41b,band.cc,band.cap,band.xx,oldG0,oldG13,oldG16,oldG17,oldG22,fee,cut]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.p8,b.p11,b.p15,b.p16,b.un,b.sn,b.ha,b.hb,b.hm,b.r6,gate.short41b,band.cc,mn,band.cap,band.xx,oldG0,oldG13,oldG16,oldG17,oldG22,fee]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.p8,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r6,gate.short41b,band.cc,band.cap,band.xx,fine,oldG0,oldG17,fee,cut]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.p8,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,gate.short41b,band.cc,mn,band.cap,band.xx,fine,oldG0,oldG17,fee]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_left cut] at mfee
     have ratepsi3:=duo ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_6⟩
     norm_num[Line53.total,Line53.offset] at ratepsi3
     have ratepsi6:=duo ⟨1834375331,1834375331,-1723441011,374817038,1048958641,-1423759679,-269648316,0,28788253,5000,25902847,94901139,-565719207,100,54622078,0,27456196⟩ 16688521 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_9⟩
     norm_num[Line53.total,Line53.offset] at ratepsi6
     have ratepsi13:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
     norm_num[Line53.total,Line53.offset] at ratepsi13
     have ratepsi26:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
     norm_num[Line53.total,Line53.offset] at ratepsi26
     linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,mv.core.plain53.r0,band.cc,mn,band.xx,ratepsi3,ratepsi6,ratepsi13,ratepsi26,oldG15,slim,fee,mfee]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux11:=duo ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130 ⟨by decide,by decide,by decide,by exact mixG128_aux_0_63⟩
     norm_num[Line53.total,Line53.offset] at rateaux11
     have rateaux12:=duo ⟨17811183,17760771,-16682566,5538097,8245902,-13783400,-762262,0,3049343,16682716,250772,2338209,-7434229,1629202,466001,308541,63522⟩ 271530 ⟨by decide,by decide,by decide,by exact mixG128_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at rateaux12
     have rateaux17:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,by exact cashG128x68p4d70966041⟩
     norm_num[Line53.total,Line53.offset] at rateaux17
     linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.un,band.cc,mn,band.xx,oldG0,oldG4,rateaux11,rateaux12,rateaux17,oldG15,slim,fee,mfee]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0 ⟨by decide,by decide,by decide,by exact mixG128_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip13:=duo ⟨1000003000,979067899,-939808584,200856165,566780212,-380110302,-232840578,0,67033600,5000,13957234,934592194,-222071168,100,1733688,26931873,14927422⟩ 0 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x125⟩
     norm_num[Line53.total,Line53.offset] at rateskip13
     have rateskip20:=duo ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0 ⟨by decide,by decide,by decide,by exact exPayG128Skip⟩
     norm_num[Line53.total,Line53.offset] at rateskip20
     linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r6,fit65.gap,band.cc,mn,band.cap,band.xx,oldG1,rateskip7,rateskip13,rateskip20,oldG18,fee]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_right cut] at mfee
     have ratepsi3:=duo ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_6⟩
     norm_num[Line53.total,Line53.offset] at ratepsi3
     have ratepsi4:=duo ⟨1785591692,1850645180,-1738832886,396746604,1039694916,-1436425521,-286540127,0,39194404,1770546081,26133136,38759511,-563877528,100,55899316,0,9947103⟩ 41793723 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_7⟩
     norm_num[Line53.total,Line53.offset] at ratepsi4
     have ratepsi5:=duo ⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩ 44174863 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_8⟩
     norm_num[Line53.total,Line53.offset] at ratepsi5
     have ratepsi6:=duo ⟨1834375331,1834375331,-1723441011,374817038,1048958641,-1423759679,-269648316,0,28788253,5000,25902847,94901139,-565719207,100,54622078,0,27456196⟩ 16688521 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_9⟩
     norm_num[Line53.total,Line53.offset] at ratepsi6
     have ratepsi7:=duo ⟨1809478829,1842678572,-1731296182,395033048,1035206584,-1430223632,-285302699,0,39025186,1731304182,26020374,38592290,-561443253,100,55658002,0,9904089⟩ 41613407 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_10⟩
     norm_num[Line53.total,Line53.offset] at ratepsi7
     cases mode with
     | e =>
      simp only[jetFee72] at jet
      have payG128e472H:=triple _ _ _ (payG128e472)
      norm_num[Line53.total,Line53.offset] at payG128e472H
      have payG128e572H:=triple _ _ _ (payG128e572)
      norm_num[Line53.total,Line53.offset] at payG128e572H
      have payG128e72H:=triple _ _ _ (payG128e72)
      norm_num[Line53.total,Line53.offset] at payG128e72H
      rcases coarse1 with coarse1|coarse1|coarse1
      ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cc,mn,band.xx,ratepsi3,ratepsi4,oldG17,oldG22,fee,mfee,jet,payG128e72H,coarse1]
      ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,mn,band.xx,oldG0,ratepsi3,ratepsi7,oldG3,oldG13,oldG15,fee,mfee,jet,payG128e472H,payG128e572H,coarse1]
      ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,mn,band.xx,oldG0,ratepsi5,ratepsi6,oldG4,oldG13,slim,fee,mfee,jet,payG128e572H,coarse1]
     | d =>
      simp only[jetFee72] at jet
      have payG128d472H:=triple _ _ _ (payG128d472)
      norm_num[Line53.total,Line53.offset] at payG128d472H
      have payG128d572H:=triple _ _ _ (payG128d572)
      norm_num[Line53.total,Line53.offset] at payG128d572H
      have payG128dLow72H:=triple _ _ _ (payG128dLow72)
      norm_num[Line53.total,Line53.offset] at payG128dLow72H
      rcases coarse2 with coarse2|coarse2|coarse2|coarse2
      ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,mn,ratepsi3,oldG17,oldG22,fee,mfee,payG128d472H,payG128dLow72H,coarse2]
      ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,mn,band.xx,ratepsi3,oldG17,oldG22,fee,mfee,eqdt,payG128d472H,coarse2]
      ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,mn,band.xx,ratepsi3,oldG14,oldG17,oldG22,fee,mfee,eqdt,payG128d472H,coarse2]
      ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cc,mn,band.xx,oldG0,ratepsi5,ratepsi6,oldG13,slim,fee,mfee,payG128d572H,coarse2]
     | z =>
      simp only[jetFee72] at jet
      have payG128z72H:=triple _ _ _ (payG128z72)
      norm_num[Line53.total,Line53.offset] at payG128z72H
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.ixn,b.r4,ri,band.cc,mn,band.cap,band.xx,fine,oldG13,fee,payG128z72H]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux11:=duo ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130 ⟨by decide,by decide,by decide,by exact mixG128_aux_0_63⟩
     norm_num[Line53.total,Line53.offset] at rateaux11
     have rateaux12:=duo ⟨17811183,17760771,-16682566,5538097,8245902,-13783400,-762262,0,3049343,16682716,250772,2338209,-7434229,1629202,466001,308541,63522⟩ 271530 ⟨by decide,by decide,by decide,by exact mixG128_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at rateaux12
     have rateaux17:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,by exact cashG128x68p4d70966041⟩
     norm_num[Line53.total,Line53.offset] at rateaux17
     linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.un,band.cc,mn,band.xx,oldG0,oldG4,rateaux11,rateaux12,rateaux17,oldG15,slim,fee,mfee]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0 ⟨by decide,by decide,by decide,by exact mixG128_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip13:=duo ⟨1000003000,979067899,-939808584,200856165,566780212,-380110302,-232840578,0,67033600,5000,13957234,934592194,-222071168,100,1733688,26931873,14927422⟩ 0 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x125⟩
     norm_num[Line53.total,Line53.offset] at rateskip13
     have rateskip20:=duo ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0 ⟨by decide,by decide,by decide,by exact exPayG128Skip⟩
     norm_num[Line53.total,Line53.offset] at rateskip20
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.un,b.ixn,b.r6,fit65.gap,band.cc,mn,band.cap,band.xx,oldG1,rateskip7,rateskip13,rateskip20,oldG18,fee]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_left cut] at mfee
     have ratepsi3:=duo ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_6⟩
     norm_num[Line53.total,Line53.offset] at ratepsi3
     have ratepsi6:=duo ⟨1834375331,1834375331,-1723441011,374817038,1048958641,-1423759679,-269648316,0,28788253,5000,25902847,94901139,-565719207,100,54622078,0,27456196⟩ 16688521 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_9⟩
     norm_num[Line53.total,Line53.offset] at ratepsi6
     have ratepsi13:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
     norm_num[Line53.total,Line53.offset] at ratepsi13
     have ratepsi15:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,by exact cashG128x68pba7eeb91ab⟩
     norm_num[Line53.total,Line53.offset] at ratepsi15
     have ratepsi26:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
     norm_num[Line53.total,Line53.offset] at ratepsi26
     rcases coarse0 with coarse0|coarse0
     ·linarith only[b.n0,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,fit65.gap,band.cc,mn,band.xx,ratepsi3,ratepsi13,ratepsi15,ratepsi26,oldG18,fee,mfee,jn,l1,gd,hbad,bad4,coarse0]
     ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,band.cc,mn,ratepsi6,ratepsi15,ratepsi26,slim,fee,mfee,jn,l1,gd,hbad,bad4,coarse0]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux17:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,by exact cashG128x68p4d70966041⟩
     norm_num[Line53.total,Line53.offset] at rateaux17
     have rateaux21:=duo ⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩ 15990174 ⟨by decide,by decide,by decide,by exact exPayG128at219⟩
     norm_num[Line53.total,Line53.offset] at rateaux21
     have payG128aux72H:=triple _ _ _ (payG128aux72 (mode:=mode))
     norm_num[Line53.total,Line53.offset] at payG128aux72H
     rcases coarse1 with coarse1|coarse1|coarse1
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,band.cc,mn,band.xx,rateaux17,fee,mfee,jn,l1,gn,hbad,bad3,payG128aux72H,coarse1]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,gate.crossFour68,u0,band.cc,band.xx,band.zn,rateaux17,rateaux21,oldG18,fee,mfee,jn,l1,gd,hbad,bad1,bad3,coarse1]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,gate.crossFour68,u0,band.cc,band.xx,band.zn,rateaux21,oldG18,slim,fee,mfee,jn,l1,gd,hbad,bad1,bad3,coarse1]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_2⟩
     norm_num[Line53.total,Line53.offset] at rateskip2
     have rateskip20:=duo ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0 ⟨by decide,by decide,by decide,by exact exPayG128Skip⟩
     norm_num[Line53.total,Line53.offset] at rateskip20
     linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,u0,band.cc,mn,band.xx,rateskip2,rateskip20,slim,fee,jn,l1,gd,hbad,bad3,bad4]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_right cut] at mfee
     have ratepsi7:=duo ⟨1809478829,1842678572,-1731296182,395033048,1035206584,-1430223632,-285302699,0,39025186,1731304182,26020374,38592290,-561443253,100,55658002,0,9904089⟩ 41613407 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_10⟩
     norm_num[Line53.total,Line53.offset] at ratepsi7
     have ratepsi9:=duo ⟨12816883297,3000,-16299609573,2191376432,8768351966,-10959727998,-1936788871,0,379479865,30000000120,310790159,460887872,-4654288401,10,437276320,0,0⟩ 484197220 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x194hh0u0r2⟩
     norm_num[Line53.total,Line53.offset] at ratepsi9
     have ratepsi13:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
     norm_num[Line53.total,Line53.offset] at ratepsi13
     have ratepsi14:=duo ⟨354804608,252005935,-350660378,75426437,212369103,-287779541,-54487467,0,7253747,350668378,5852440,8534891,-116346527,100,11793789,0,1394870⟩ 9437257 ⟨by decide,by decide,by decide,by exact cashG128x68pa3edb7a9d0⟩
     norm_num[Line53.total,Line53.offset] at ratepsi14
     have ratepsi15:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,by exact cashG128x68pba7eeb91ab⟩
     norm_num[Line53.total,Line53.offset] at ratepsi15
     have ratepsi19:=duo ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ 46951184 ⟨by decide,by decide,by decide,by exact cashG128x68p30fd66c929⟩
     norm_num[Line53.total,Line53.offset] at ratepsi19
     have ratepsi20:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,by exact cashG128x68p242da2a7b7⟩
     norm_num[Line53.total,Line53.offset] at ratepsi20
     cases mode with
     | e =>
      simp only[jetFee72] at jet
      have payG128e472H:=triple _ _ _ (payG128e472)
      norm_num[Line53.total,Line53.offset] at payG128e472H
      have payG128e572H:=triple _ _ _ (payG128e572)
      norm_num[Line53.total,Line53.offset] at payG128e572H
      have payG128e72H:=triple _ _ _ (payG128e72)
      norm_num[Line53.total,Line53.offset] at payG128e72H
      rcases coarse4 with coarse4|coarse4|coarse4|coarse4|coarse4|coarse4|coarse4
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,ri,u0,mn,ratepsi9,oldG22,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG128e72H,coarse4]
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,ri,u0,band.xx,ratepsi9,oldG17,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG128e72H,coarse4]
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,u0,band.cc,mn,ratepsi9,ratepsi13,ratepsi14,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG128e472H,payG128e72H,coarse4]
      ·linarith only[b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,u0,band.cc,mn,ratepsi7,ratepsi13,ratepsi14,oldG14,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG128e472H,payG128e72H,coarse4]
      ·linarith only[b.p8,b.p9,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,u0,band.cc,band.xx,ratepsi13,ratepsi14,ratepsi20,oldG13,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG128e472H,coarse4]
      ·linarith only[b.p8,b.p9,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,u0,band.cc,mn,band.xx,ratepsi13,ratepsi14,ratepsi20,oldG13,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG128e472H,coarse4]
      ·linarith only[b.n0,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,u0,band.cc,mn,band.xx,ratepsi15,ratepsi19,oldG13,slim,fee,mfee,jn,l1,gd,hbad,bad3,bad4,jet,payG128e572H,coarse4]
     | d =>
      simp only[jetFee72] at jet
      have payG128d372H:=triple _ _ _ (payG128d372)
      norm_num[Line53.total,Line53.offset] at payG128d372H
      have payG128d472H:=triple _ _ _ (payG128d472)
      norm_num[Line53.total,Line53.offset] at payG128d472H
      have payG128d572H:=triple _ _ _ (payG128d572)
      norm_num[Line53.total,Line53.offset] at payG128d572H
      have payG128dLow72H:=triple _ _ _ (payG128dLow72)
      norm_num[Line53.total,Line53.offset] at payG128dLow72H
      rcases coarse1 with coarse1|coarse1|coarse1
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,ri,u0,band.cc,mn,band.xx,ratepsi9,fee,mfee,jn,l1,gn,hbad,bad4,payG128d472H,payG128dLow72H,coarse1]
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,ri,u0,band.cc,band.xx,fee,mfee,jn,l1,gn,hbad,bad3,bad4,payG128d372H,payG128d472H,coarse1]
      ·linarith only[b.p8,b.p9,b.p10,b.p14,b.p15,b.dn,b.r0,b.r3,u0,band.cc,band.xx,fan72,oldG1,ratepsi15,ratepsi19,oldG13,oldG18,slim,fee,mfee,jn,l1,gd,hbad,bad3,payG128d572H,coarse1]
     | z =>
      simp only[jetFee72] at jet
      have payG128z72H:=triple _ _ _ (payG128z72)
      norm_num[Line53.total,Line53.offset] at payG128z72H
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.sn,b.ha,b.r4,ri,le,u0,band.cc,band.cap,band.xx,fine,fee,jn,l1,gd,hbad,bad3,bad4,payG128z72H]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux17:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,by exact cashG128x68p4d70966041⟩
     norm_num[Line53.total,Line53.offset] at rateaux17
     have rateaux21:=duo ⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩ 15990174 ⟨by decide,by decide,by decide,by exact exPayG128at219⟩
     norm_num[Line53.total,Line53.offset] at rateaux21
     have payG128aux72H:=triple _ _ _ (payG128aux72 (mode:=mode))
     norm_num[Line53.total,Line53.offset] at payG128aux72H
     rcases coarse1 with coarse1|coarse1|coarse1
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,u0,band.cc,mn,band.xx,band.zn,rateaux17,fee,cut,mfee,jn,l1,gn,hbad,bad3,payG128aux72H,coarse1]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,gate.crossFour68,ri,u0,band.cc,mn,band.xx,rateaux17,rateaux21,oldG18,fee,mfee,jn,l1,gd,hbad,bad1,bad3,coarse1]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,gate.crossFour68,ri,u0,band.cc,mn,band.xx,rateaux21,oldG18,slim,fee,mfee,jn,l1,gd,hbad,bad1,bad3,coarse1]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_2⟩
     norm_num[Line53.total,Line53.offset] at rateskip2
     have rateskip20:=duo ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0 ⟨by decide,by decide,by decide,by exact exPayG128Skip⟩
     norm_num[Line53.total,Line53.offset] at rateskip20
     linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r4,u0,band.cc,mn,band.xx,rateskip2,rateskip20,slim,fee,cut,jn,l1,gd,hbad,bad3,bad4]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.p8,b.p15,b.p16,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,gate.crossFour68,fit65.low,fit65.range,band.cc,band.cap,band.xx,fine,oldG11,oldG18,fee,cut,jn]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.p15,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r4,gate.crossFour68,fit65.low,fit65.range,band.cc,mn,band.cap,band.xx,fine,oldG0,oldG11,oldG18,fee,jn]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
