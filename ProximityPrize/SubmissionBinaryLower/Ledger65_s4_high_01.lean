import ProximityPrize.SubmissionBinaryLower.OrderBills69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.OuterBand72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.GPayG128Jet73psidx165a0n0P1
open GCell73
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
def w0:Int:=115838297344
def w1:Int:=79346872462
def w2:Int:=13727947002
def w3:Int:=95897486586
def w4:Int:=12346219193
def w5:Int:=93962508288
def w6:Int:=41183841006
def w7:Int:=287692459758
def w8:Int:=37038657579
def w9:Int:=347514892032
def wa:Int:=238040617386
def wb:Int:=53450586112
def wc:Int:=79264789632
def wd:Int:=281887524864
def we:Int:=237794368896
def wf:Int:=26725293056
def wg:Int:=160351758336
def wh:Int:=-501091039768
def wi:Int:=721467366400
def wj:Int:=642202576768
def wk:Int:=1284405153536
def wl:Int:=230652026880
def wm:Int:=267252930560
def wn:Int:=1926607730304
def wo:Int:=2725286615040
def wp:Int:=2164402099200
def wq:Int:=1483677747200
def wr:Int:=1442934732800
def ws:Int:=6240317726720
def wt:Int:=3853215460608
def wu:Int:=691956080640
def wv:Int:=-1503273119304
def ww:Int:=373923010560
def wx:Int:=2033330534400
def wy:Int:=23743364000
def wz:Int:=1086339246080
def wA:Int:=1162496389120
def wB:Int:=801758791680
def wC:Int:=400879395840
def wD:Int:=3604389324800
def wE:Int:=1201790222336
def wF:Int:=414666024960
def wG:Int:=33634388704
def wH:Int:=1055933724416
def wI:Int:=908428871680
def wJ:Int:=677776844800
def wK:Int:=882058045440
def wL:Int:=788095537152
def wM:Int:=294209315840
def wN:Int:=13362646528
def wO:Int:=19816197408
def wP:Int:=1025241524992
def wQ:Int:=1959266484992
def wR:Int:=1008089009408
def wS:Int:=2203084013824
def wT:Int:=1138010707944
def wU:Int:=359519508480
def wV:Int:=16797425356800
def wW:Int:=11956485400222
def wX:Int:=11172687482880
def wY:Int:=2926612480000
def wZ:Int:=2792986014720
def w00:Int:=2018183608320
def w01:Int:=2285436538880
def w02:Int:=80175879168
def w03:Int:=8064017680312
def w04:Int:=207190913512
def w05:Int:=-1162496389120
def w06:Int:=123551523018
def w07:Int:=6856309616640
def w08:Int:=5362594744320
def w09:Int:=424703150080
def w0a:Int:=7658068408320
def w0b:Int:=1121769031680
def w0c:Int:=4451033241600
def w0d:Int:=1447076843520
def w0e:Int:=1496847503360
def w0f:Int:=3087195330560
def w0g:Int:=2035495475200
def w0h:Int:=6054550824960
def w0i:Int:=534505861120
def w0j:Int:=6681323264
def w0k:Int:=507549475840
def w0l:Int:=966483752960
def w0m:Int:=1190203086930
def w0n:Int:=1188971844480
def w0o:Int:=205919205030
def w0p:Int:=1438462298790
def w0q:Int:=185193287895
def w0r:Int:=2378319989760
def w0s:Int:=4479742530560
def w0t:Int:=4649969899520
def w0u:Int:=396737285120
def w0v:Int:=47096649088
def w0w:Int:=126361438720
def w0x:Int:=2267507799040
def w0y:Int:=59448592224
def w0z:Int:=282365151872
def w0A:Int:=441273186080
def w0B:Int:=423313315744
def w0C:Int:=2793897104256
def w0D:Int:=2116120259456
def w0E:Int:=132715375744
def w0F:Int:=2646174136320
def w0G:Int:=2364286611456
def w0H:Int:=3259017738240
def w0I:Int:=2305031910984
def w0J:Int:=-238040617386
def w0K:Int:=5812481945600
def w0L:Int:=-3150537290824
def w0M:Int:=52757309440
def w0N:Int:=1295933675520
def w0O:Int:=2672529305600
def w0P:Int:=481748551680
def w0Q:Int:=1716383045376
def w0R:Int:=1401448294400
def w0S:Int:=6107308134400
def w0T:Int:=1179823912960
def w0U:Int:=949171886080
def w0V:Int:=765157888000
def w0W:Int:=1737574460160
def w0X:Int:=501091039768
def w0Y:Int:=-499268860696
def w0Z:Int:=2044554434560
def w10:Int:=161298183904
def w11:Int:=1244772758720
def w12:Int:=1177503981312
def w13:Int:=7680438511262
def w14:Int:=2486290962144
def w15:Int:=-935352436832
def w16:Int:=2154873126912
def w17:Int:=805900902400
def w18:Int:=8779837440000
def w19:Int:=4328804198400
def w1a:Int:=10915652622336
def w1b:Int:=3573983803136
def w1c:Int:=279231657472
def w1d:Int:=877049438464
def w1e:Int:=1369893509358
def w1f:Int:=199272593664
def w1g:Int:=360733683200
def w1h:Int:=535532496768
def w1i:Int:=266226294912
def w1j:Int:=11983983616
def w1k:Int:=26812973721600
def w1l:Int:=33742268820480
def w1m:Int:=1409437624320
def w1n:Int:=13626433075200
def w1o:Int:=1485343383040
def w1p:Int:=5608845158400
def w1q:Int:=382903420416
def w1r:Int:=30452513879040
def w1s:Int:=2775057274880
def w1t:Int:=1469891118080
def w1u:Int:=1870770513920
def w1v:Int:=593471098880
def w1w:Int:=3414032123832
def w1x:Int:=340739281432
def w1y:Int:=2906240972800
def w1z:Int:=4410290227200
def w1A:Int:=100903166112
def w1B:Int:=134537554816
def w1C:Int:=1377007667200
def w1D:Int:=1503273119304
def w1E:Int:=871872291840
def w1F:Int:=191794973172
def w1G:Int:=3638550874112
def w1H:Int:=-7456445678440
def w1I:Int:=1107635197834
def w1J:Int:=2997121139771
def w1K:Int:=4978703844411
def w1L:Int:=2678902379461
def w1M:Int:=2144396518341
def w1N:Int:=27784757975040
def w1O:Int:=5779823190912
def w1P:Int:=6493206297600
def w1Q:Int:=1042544676096
def w1R:Int:=8185820341888
def w1S:Int:=5396529509696
def w1T:Int:=5962303009440
def w1U:Int:=7651283646110
def w1V:Int:=3010815657792
def w1W:Int:=1042966426496
def w1X:Int:=1497806582088
def w1Y:Int:=4932781793280
def w1Z:Int:=3410338201600
def w20:Int:=1666284321702
def w21:Int:=16007404393200
def w22:Int:=1745790427260
def w23:Int:=14233313740800
def w24:Int:=1551674478090
def w25:Int:=17824902783336
def w26:Int:=15851690109288
def w27:Int:=1664560582272
def w28:Int:=5707978442144
def w29:Int:=21416491825872
def w2a:Int:=12216932529208
def w2b:Int:=1122462308352
def w2c:Int:=2013847218306
def w2d:Int:=10100543129600
def w2e:Int:=28357773872142
abbrev C0:List FQ.C:=[⟨[r24,r1o],[1,1]⟩,⟨[r1o,r24],[1,1]⟩]
theorem Q6:WidePrice73.allOkay73 1 C0=true:=by decide +kernel
abbrev C1:List FQ.C:=[⟨[r24,r5y,r8n],[1,2,1]⟩,⟨[reR,reS,rb8],[1,1,4]⟩,⟨[r5X,re9,r8e],[1,1,4]⟩,⟨[r5X,rea,r8e],[1,1,4]⟩,⟨[rq1,rq2,ra],[1,1,2]⟩,⟨[r1o,rq3,rq4],[2,1,1]⟩,⟨[ruN,ruO,rnu],[1,2,1]⟩]
theorem Q9:WidePrice73.allOkay73 2 C1=true:=by decide +kernel
abbrev C2:List FQ.C:=[⟨[r5L,r5M],[1,1]⟩,⟨[r5U,r5V],[1,1]⟩,⟨[rb9,rdB],[-1,1]⟩,⟨[rb9,rzW],[-1,1]⟩,⟨[rb9,rpH],[-1,1]⟩,⟨[rat,rdB],[1,1]⟩,⟨[r0s,r4V],[1,-1]⟩,⟨[r0s,r5Z],[1,1]⟩,⟨[r6S,r0s],[-1,1]⟩,⟨[r6S,r4V],[1,-1]⟩,⟨[r6S,r5Z],[1,1]⟩,⟨[r5S,r8J],[1,1]⟩,⟨[r0s,r8J],[1,1]⟩,⟨[r4V,r5Z],[1,1]⟩,⟨[r5S,r5Z],[1,1]⟩,⟨[r0s,r6T],[1,1]⟩,⟨[r5S,r6T],[1,1]⟩,⟨[r4V,r6T],[1,1]⟩,⟨[r0s,r6U],[1,1]⟩,⟨[r5S,r6U],[1,1]⟩,⟨[r4V,r6U],[1,1]⟩]
theorem Q0:WidePrice73.allOkay73 3 C2=true:=by decide +kernel
abbrev C3:List FQ.C:=[⟨[r6j,rpI,rg,rb5,rpJ],[4,4,4,4,1]⟩,⟨[r2,rj2,rpK,rap,rkS,ruP,ruQ],[3,3,1,3,4,2,8]⟩,⟨[r8e,rq5,rU,r54,rc1,r7,rq6],[8,2,3,19,3,6,12]⟩,⟨[r2,r6u,r6v,r43,r3B,r47],[1,1,1,2,-3,1]⟩,⟨[rba,rbb,r7,r54,r5q,r3B],[1,1,1,2,-3,1]⟩]
theorem Qb:WidePrice73.allOkay73 6 C3=true:=by decide +kernel
abbrev C4:List FQ.C:=[⟨[r1o,ra,rzX,r7S,r1r,rzY,rzZ,rA0],[12,4,12,4,28,12,4,-1]⟩]
theorem Qf:WidePrice73.allOkay73 7 C4=true:=by decide +kernel
abbrev C5:List FQ.C:=[⟨[r93,r1r,rby,rbz,r3,r2O,rbA,rbB,reT],[4,1,1,1,2,51,43,2,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[r2m,r5e,r3,r5x,r5w,r7,r2,r27,rdD],[2,4,1,1,1,2,51,43,1]⟩,⟨[r5D,r5t,r8,r48,r3,r5E,r1r,rdE,r7f],[5,-1,2,6,14,2,1,1,2]⟩,⟨[r2,ra,r6g,rdF,r3,r6o,r6w,r6x,rbE],[14,1,6,1,2,5,2,-1,2]⟩,⟨[rkX,r4D,r48,r3,r1r,rkY,r2O,r7f,rkZ],[20,-4,24,56,4,8,8,8,-1]⟩]
theorem Qa:WidePrice73.allOkay73 8 C5=true:=by decide +kernel
abbrev C6:List FQ.C:=[⟨[r1o,r4D,rnD,r1,r1r,r3,r0d,r7f,rnE,rnF],[8,-6,2,8,4,4,8,12,10,1]⟩,⟨[r5m,rck,reg,r7q,rfX,r3,rfY,r9z,ra,rfZ],[2,-2,2,4,2,2,2,4,8,1]⟩,⟨[r9N,r2O,rf7,ra3,riI,rf8,rl0,r43,riJ,rl1],[1,42,42,15,2,25,50,20,5,-10]⟩]
theorem Qd:WidePrice73.allOkay73 9 C6=true:=by decide +kernel
abbrev C7:List FQ.C:=[⟨[r2C,r0F,rx,r6,rc,r1,rl,r2,r5,r0,r7,rP,ro,rh,rF],[1,w15,wi,wq,wi,w1,w5,w16,wb,wc,w17,w0,w2,w3,w4]⟩,⟨[r2C,r0F,rx,r6,rc,r1,rl,r2,r5,r0,r7,rP,ro,rh,r19],[1,w15,wi,wq,wi,w1,w5,w16,wb,wc,w17,w0,w2,w3,w4]⟩,⟨[r2C,r0F,rx,r6,rc,r1,rl,r2,r5,r0,r7,rP,ro,r6V,rF],[1,w15,wi,wq,wi,w1,w5,w16,wb,wc,w17,w0,w2,w3,w4]⟩,⟨[r2C,r0F,rx,r6,rc,r1,rl,r2,r5,r0,r7,rP,ro,r6V,r19],[1,w15,wi,wq,wi,w1,w5,w16,wb,wc,w17,w0,w2,w3,w4]⟩,⟨[r2C,rk,r0n,r1,rl,r2,r0b,r5,ri,rM,r1J,r9n,rq7,r0J,r0p,r5I],[3,w18,w19,wa,wd,w1a,w1b,wg,w1c,we,w9,w6,w7,w1d,w8,w1e]⟩,⟨[r2C,rk,r0n,r1,rl,r2,r0b,r5,ri,rM,r1J,r9n,rq7,r0J,r19,r5I],[3,w18,w19,wa,wd,w1a,w1b,wg,w1c,we,w9,w6,w7,w1d,w8,w1e]⟩,⟨[r2C,rk,r0n,r1,rl,r2,r0b,r5,ri,rM,r1J,r9n,r6V,r0J,r0p,r5I],[3,w18,w19,wa,wd,w1a,w1b,wg,w1c,we,w9,w6,w7,w1d,w8,w1e]⟩,⟨[r2C,rk,r0n,r1,rl,r2,r0b,r5,ri,rM,r1J,r9n,r6V,r0J,r19,r5I],[3,w18,w19,wa,wd,w1a,w1b,wg,w1c,we,w9,w6,w7,w1d,w8,w1e]⟩,⟨[r2C,r2z,rj,r0n,rM,r1,rl,r0b,r5,rr,r2,r1J,r9n,rbR,rd5,rn6],[1,w1f,wY,wr,wc,w1,w5,wk,wb,wD,711938394112,w0,w2,w3,w4,w1g]⟩,⟨[r2C,rhB,rU,rac,rr,r1,ra,rd,r2,r5,r1J,r9n,rbR,rj,rd5,rhn],[3,we,wt,w0K,4878456985600,wa,wE,wq,6746506905600,wg,w9,w6,w7,2967355494400,w8,370919436800]⟩,⟨[r2C,rd,r6a,r1,ra,rac,rk,r5,rU,rM,r7,r1J,r9n,rbR,rd5,rhn],[1,1304047782400,2428465600000,w1,1210085274112,2746982515200,179629964800,wb,wk,wc,1791431769600,w0,w2,w3,w4,326011945600]⟩,⟨[r2C,rr,rk,rac,r1,rl,r7X,r5,rU,rM,r2,r1J,r9n,rbR,rd5],[1,2120711577600,wq,wr,w1,w5,wq,wb,wk,wc,5122228621312,w0,w2,w3,w4]⟩,⟨[r2C,r2z,rj,r0n,rM,r1,rl,r2,r0b,r5,rr,r1J,r9n,rbR,rd5,rpO],[1,w1f,wY,wr,wc,w1,w5,711938394112,wk,wb,wD,w0,w2,w3,w4,w1g]⟩,⟨[r2C,r2z,rj,r0n,rM,r1,rl,r2,r0b,r5,rr,r1J,r9n,rbR,r8g,rcY],[1,w1f,wY,wr,wc,w1,w5,711938394112,wk,wb,wD,w0,w2,w3,w1g,w4]⟩,⟨[r2C,rM,rk,r0n,r2,r1,rl,r0J,r5,ri,r1J,r9n,rbR,r0w,rd5,r8g],[1,wc,wY,wr,w1G,w1,w5,wq,wb,wk,w0,w2,w3,-3573983803136,w4,w1g]⟩]
theorem Q7:WidePrice73.allOkay73 15 C7=true:=by decide +kernel
abbrev C8:List FQ.C:=[⟨[r2C,r5c,r0A,rk,rc,rj,r1,rl,r8L,r0,rg,r1J,r3g,r3k,r2,r0p,rz],[3,wb,w07,w08,wo,w09,wa,wd,w0a,we,w0b,w9,w6,w7,w0c,w8,w0L]⟩,⟨[r2C,r0A,rk,rc,rj,r1,rl,r8L,r0,rg,r5c,r1J,r3g,r3k,r2,r19,rz],[3,w07,w08,wo,w09,wa,wd,w0a,we,w0b,wb,w9,w6,w7,w0c,w8,w0L]⟩,⟨[r2C,r0A,rk,rc,rj,r1,rl,r8L,r0,rg,r5c,r1J,r3g,r6V,r2,r0p,rz],[3,w07,w08,wo,w09,wa,wd,w0a,we,w0b,wb,w9,w6,w7,w0c,w8,w0L]⟩,⟨[r2C,r0A,rk,rc,rj,r1,rl,r8L,r0,rg,r5c,r1J,r3g,r6V,r2,r19,rz],[3,w07,w08,wo,w09,wa,wd,w0a,we,w0b,wb,w9,w6,w7,w0c,w8,w0L]⟩,⟨[r2C,rag,r6,r7,r8,r1,rl,ru,r2,r0T,rM,r1J,r3g,r3k,r0A,r0p,rz],[1,wf,wZ,w0d,ww,w1,w5,wM,wl,wj,wi,w0,w2,w3,wm,w4,wh]⟩,⟨[r2C,r6,r7,r8,r1,rl,ru,r2,r0T,rM,rag,r1J,r3g,r3k,r0A,r19,rz],[1,wZ,w0d,ww,w1,w5,wM,wl,wj,wi,wf,w0,w2,w3,wm,w4,wh]⟩,⟨[r2C,r6,r7,r8,r1,rl,ru,r2,r0T,rM,rag,r1J,r3g,r6V,r0A,r0p,rz],[1,wZ,w0d,ww,w1,w5,wM,wl,wj,wi,wf,w0,w2,w3,wm,w4,wh]⟩,⟨[r2C,r6,r7,r8,r1,rl,ru,r2,r0T,rM,rag,r1J,r3g,r6V,r0A,r19,rz],[1,wZ,w0d,ww,w1,w5,wM,wl,wj,wi,wf,w0,w2,w3,wm,w4,wh]⟩,⟨[r2C,r8,r0A,r0T,r3,r1,rl,r2,r6y,r6,r7,rM,r1J,r3g,r3k,r0p,rz],[1,ww,wm,wj,w0e,w1,w5,wl,wf,w0f,w0g,wi,w0,w2,w3,w4,wh]⟩,⟨[r2C,r0A,r6W,r8,r6,r1,rl,r0T,rx,r2,r7,rM,r1J,r3g,r3k,r0p,rz],[1,wm,wf,wB,w00,w1,w5,wj,106670080000,wl,431977891840,wi,w0,w2,w3,w4,wh]⟩,⟨[r2C,r3K,r6N,r1b,r2,r1,rl,r0T,r6,r7,rM,r1J,r3g,r3k,r8,r0p,rz],[25,299369500672,368762825728,2081799751680,9671890933760,1983671811550,2349062707200,16055064419200,53230323210240,16350913300480,18036684160000,2895957433600,343198675050,2397437164650,24534512302080,308655479825,-12527275994200]⟩,⟨[r2C,r6q,r6,r0T,rx,r2,r1,rl,r0A,r7,rM,r1J,r3g,r3k,r8,r0p,rz],[3,wN,w0h,wn,w0M,wu,wa,wd,w0i,w0N,wp,w9,w6,w7,w0O,w8,wv]⟩,⟨[r2C,r6r,r6,r2,r0A,r3,r1,rl,r0T,r7,rM,r1J,r3g,r3k,r8,r0p,rz],[3,w0j,6589056686080,wu,wm,w0P,wa,wd,wn,2364945397760,wp,w9,w6,w7,wo,w8,wv]⟩,⟨[r2C,r8,r6,r7,r2,r1,rl,r7I,r6y,r0T,rM,r1J,r3g,r3k,r3,r0p,rz],[1,ww,w0f,w0g,497904957440,w1,w5,wm,wf,wj,wi,w0,w2,w3,w0e,w4,wh]⟩,⟨[r2C,r2,r6W,r7I,r0T,r7,r1,rl,rx,r8,rM,r1J,r3g,r3k,r6,r0p,rz],[1,497904957440,wf,wm,wj,431977891840,w1,w5,106670080000,wB,wi,w0,w2,w3,w00,w4,wh]⟩,⟨[r2C,r3K,r6N,r8,r2,r1,rl,r3,r7,rc,rM,r1J,r3g,r3k,r6,r0p,rz],[1,wN,wN,533479225472,497904957440,w1,w5,468719264128,w0Q,wj,wc,w0,w2,w3,w00,w4,wh]⟩,⟨[r2C,r6q,r2,rc,r7,r1,rl,r7I,r3,r8,rM,r1J,r3g,r3k,r6,r0p,rz],[3,wN,1226461941760,wn,5149149136128,wa,wd,w0i,1873850420864,798678884736,we,w9,w6,w7,w0h,w8,wv]⟩,⟨[r2C,r6r,r7I,r2,r7,r8,r1,rl,r0T,r68,rM,r1J,r3g,r3k,r6,r0p,rz],[3,w0j,749001482240,1440957562880,w0R,2484412339200,wa,wd,wn,240874275840,wp,w9,w6,w7,w0S,w8,wv]⟩,⟨[r2C,rc,r7,r6,r1,rl,r2,rj,r0,rg,r3K,r1J,r3g,r3k,r0A,r19,rz],[1,wr,w0T,w0U,w1,w5,w0V,wC,wc,wr,wf,w0,w2,w3,wB,w4,wh]⟩,⟨[r2C,rc,r7,r6,r1,rl,r2,rj,r0,rg,r3K,r1J,r3g,r6V,r0A,r0p,rz],[1,wr,w0T,w0U,w1,w5,w0V,wC,wc,wr,wf,w0,w2,w3,wB,w4,wh]⟩,⟨[r2C,rc,r7,r6,r1,rl,r2,rj,r0,rg,r3K,r1J,r3g,r6V,r0A,r19,rz],[1,wr,w0T,w0U,w1,w5,w0V,wC,wc,wr,wf,w0,w2,w3,wB,w4,wh]⟩,⟨[r2C,rah,r0T,r2,rx,r6,r1,rl,r68,r7,rM,r1J,r3g,r3k,r0p,rz],[1,wf,wj,wl,w0k,w01,w1,w5,wC,w0l,wi,w0,w2,w3,w4,wh]⟩,⟨[r2C,r0T,r2,rx,r6,r1,rl,r68,r7,rM,rah,r1J,r3g,r3k,r19,rz],[1,wj,wl,w0k,w01,w1,w5,wC,w0l,wi,wf,w0,w2,w3,w4,wh]⟩,⟨[r2C,r0T,r2,rx,r6,r1,rl,r68,r7,rM,rah,r1J,r3g,r6V,r0p,rz],[1,wj,wl,w0k,w01,w1,w5,wC,w0l,wi,wf,w0,w2,w3,w4,wh]⟩,⟨[r2C,r0T,r2,rx,r6,r1,rl,r68,r7,rM,rah,r1J,r3g,r6V,r19,rz],[1,wj,wl,w0k,w01,w1,w5,wC,w0l,wi,wf,w0,w2,w3,w4,wh]⟩,⟨[r2C,r0A,r2,r8,r7,r1,rl,r6y,r6,r0T,rM,r1J,r3g,r3k,r3,r0p,rz],[1,wm,wl,ww,w0g,w1,w5,wf,w0f,wj,wi,w0,w2,w3,w0e,w4,wh]⟩,⟨[r2C,r2,r8,r7,r1,rl,r6y,r6,r0T,rM,r0A,r1J,r3g,r3k,r3,r19,rz],[1,wl,ww,w0g,w1,w5,wf,w0f,wj,wi,wm,w0,w2,w3,w0e,w4,wh]⟩,⟨[r2C,r0A,r6W,r6,r2,r3,r1,rl,rM,rc,r8,r7,r1J,r3g,r3k,r0p,rz],[1,wm,wf,w00,wl,w1h,w1,w5,wc,wj,w1i,w0Q,w0,w2,w3,w4,wh]⟩,⟨[r2C,r6W,r6,r2,r3,r1,rl,rM,rc,r8,r7,r0A,r1J,r3g,r3k,r19,rz],[1,wf,w00,wl,w1h,w1,w5,wc,wj,w1i,w0Q,wm,w0,w2,w3,w4,wh]⟩,⟨[r2C,r5d,r6N,r7,ru,r8,r1,rl,r6,r2,r0T,rM,r1J,r3g,r3k,r0p,rz],[1,7288716288,19436576768,232290795520,wM,wI,w1,w5,1918340060160,303539189760,wj,wi,w0,w2,w3,w4,wh]⟩,⟨[r2C,r6N,r7,ru,r8,r1,rl,r6,r2,r0T,rM,r5d,r1J,r3g,r3k,r19,rz],[1,19436576768,232290795520,wM,wI,w1,w5,1918340060160,303539189760,wj,wi,7288716288,w0,w2,w3,w4,wh]⟩,⟨[r2C,r6q,rx,r2,r8,r1,rl,r6,r0A,r0T,rM,r1J,r3g,r3k,r7,r0p,rz],[3,wN,w0M,wu,w0O,wa,wd,w0h,w0i,wn,wp,w9,w6,w7,w0N,w8,wv]⟩]
theorem Q1:WidePrice73.allOkay73 16 C8=true:=by decide +kernel
abbrev C9:List FQ.C:=[⟨[r2C,rx,r2,r8,r1,rl,r6,r0A,r0T,rM,r6q,r1J,r3g,r3k,r7,r19,rz],[3,w0M,wu,w0O,wa,wd,w0h,w0i,wn,wp,wN,w9,w6,w7,w0N,w8,wv]⟩,⟨[r2C,r6r,ru,r2,r8,r1,rl,r6,r0A,r0T,rM,r1J,r3g,r3k,r7,r0p,rz],[3,w0j,w0P,wu,wo,wa,wd,w0S,wm,wn,wp,w9,w6,w7,w0R,w8,wv]⟩,⟨[r2C,ru,r2,r8,r1,rl,r6,r0A,r0T,rM,r6r,r1J,r3g,r3k,r7,r19,rz],[3,w0P,wu,wo,wa,wd,w0S,wm,wn,wp,w0j,w9,w6,w7,w0R,w8,wv]⟩,⟨[r2C,r5c,rk,r2,r1,rl,rc,rj,r0,rg,r5d,r1J,r3g,r6V,r0A,r0p,rz],[15,w1j,w1k,w1l,w0m,w1m,w1n,w1o,w0n,w1p,w1q,w0W,w0o,w0p,w1r,w0q,w1H]⟩,⟨[r2C,r5c,rk,r2,r1,rl,rc,rj,r0,rg,r5d,r1J,r3g,r6V,r0A,r19,rz],[15,w1j,w1k,w1l,w0m,w1m,w1n,w1o,w0n,w1p,w1q,w0W,w0o,w0p,w1r,w0q,w1H]⟩,⟨[r2C,r0A,r7,r8,r2,r1,rl,r6y,r3,r0T,rM,r1J,r3g,r3k,r6,r0p,rz],[1,wm,w0g,ww,wl,w1,w5,wf,w0e,wj,wi,w0,w2,w3,w0f,w4,wh]⟩,⟨[r2C,r7,r8,r2,r1,rl,r6y,r3,r0T,rM,r0A,r1J,r3g,r3k,r6,r19,rz],[1,w0g,ww,wl,w1,w5,wf,w0e,wj,wi,wm,w0,w2,w3,w0f,w4,wh]⟩,⟨[r2C,r0A,r6W,rM,r3,r1,rl,rc,r6,r2,r8,r7,r1J,r3g,r3k,r0p,rz],[1,wm,wf,wc,w1h,w1,w5,wj,w00,wl,w1i,w0Q,w0,w2,w3,w4,wh]⟩,⟨[r2C,r6W,rM,r3,r1,rl,rc,r6,r2,r8,r7,r0A,r1J,r3g,r3k,r19,rz],[1,wf,wc,w1h,w1,w5,wj,w00,wl,w1i,w0Q,wm,w0,w2,w3,w4,wh]⟩,⟨[r2C,r4A,r6N,r7,ru,r8,r1,rl,r6,r2,r0T,rM,r1J,r3g,r3k,r0p,rz],[5,40087939584,93538525696,1489446210560,1671486277120,4542144358400,396734362310,469812541440,9755696417280,1153260134400,3211012883840,3607336832000,579191486720,68639735010,479487432930,61731095965,-2505455198840]⟩,⟨[r2C,r6N,r7,ru,r8,r1,rl,r6,r2,r0T,rM,r4A,r1J,r3g,r3k,r19,rz],[5,93538525696,1489446210560,1671486277120,4542144358400,396734362310,469812541440,9755696417280,1153260134400,3211012883840,3607336832000,40087939584,579191486720,68639735010,479487432930,61731095965,-2505455198840]⟩,⟨[r2C,r6q,r2,r7,rx,r8,r1,rl,r6,r0A,r0T,rM,r1J,r3g,r3k,r0p,rz],[3,wN,wu,w0N,w0M,w0O,wa,wd,w0h,w0i,wn,wp,w9,w6,w7,w8,wv]⟩,⟨[r2C,r2,r7,rx,r8,r1,rl,r6,r0A,r0T,rM,r6q,r1J,r3g,r3k,r19,rz],[3,wu,w0N,w0M,w0O,wa,wd,w0h,w0i,wn,wp,wN,w9,w6,w7,w8,wv]⟩,⟨[r2C,r6r,r2,ru,r8,r1,rl,r6,r0A,r0T,rM,r1J,r3g,r3k,r7,r0p,rz],[3,w0j,wu,w0P,wo,wa,wd,w0S,wm,wn,wp,w9,w6,w7,w0R,w8,wv]⟩,⟨[r2C,r2,ru,r8,r1,rl,r6,r0A,r0T,rM,r6r,r1J,r3g,r3k,r7,r19,rz],[3,wu,w0P,wo,wa,wd,w0S,wm,wn,wp,w0j,w9,w6,w7,w0R,w8,wv]⟩,⟨[r2C,r6,r2,rr,r1,rl,rx,rj,r0T,rM,r4A,r1J,r3g,r6V,r0A,r0p,rz],[1,wF,wl,w1s,w1,w5,wI,w1t,wj,wi,wf,w0,w2,w3,w1u,w4,wh]⟩,⟨[r2C,r6,r2,rr,r1,rl,rx,rj,r0T,rM,r4A,r1J,r3g,r6V,r0A,r19,rz],[1,wF,wl,w1s,w1,w5,wI,w1t,wj,wi,wf,w0,w2,w3,w1u,w4,wh]⟩,⟨[r2C,r4A,r6,rk,r2,r1,rl,r0j,r4I,r0T,rM,r1J,r3g,r3k,r9T,r0p,rz],[1,wf,wF,w0r,w0s,w1,w5,w0t,w0u,w0v,w0w,w0,w2,w3,w0x,w4,wh]⟩,⟨[r2C,r6,rk,r2,r1,rl,r0j,r4I,r0T,rM,r4A,r1J,r3g,r3k,r9T,r19,rz],[1,wF,w0r,w0s,w1,w5,w0t,w0u,w0v,w0w,wf,w0,w2,w3,w0x,w4,wh]⟩,⟨[r2C,r6,rk,r2,r1,rl,r0j,r4I,r0T,rM,r4A,r1J,r3g,r6V,r9T,r0p,rz],[1,wF,w0r,w0s,w1,w5,w0t,w0u,w0v,w0w,wf,w0,w2,w3,w0x,w4,wh]⟩,⟨[r2C,r6,rk,r2,r1,rl,r0j,r4I,r0T,rM,r4A,r1J,r3g,r6V,r9T,r19,rz],[1,wF,w0r,w0s,w1,w5,w0t,w0u,w0v,w0w,wf,w0,w2,w3,w0x,w4,wh]⟩,⟨[r2C,r5c,ru,r1n,r4I,r1,rl,rd6,r6,rc,r8,r1J,rai,r5z,r7,r0p,r1L],[3,wG,1780935710144,605174802336,wB,wa,wd,w0y,8255076387136,59346148224,457248081120,w9,w6,w7,6617435888000,w8,-1632344136904]⟩,⟨[r2C,r5c,r0A,rk,rc,rj,r1,rl,r8L,r0,rg,r1J,rai,r5z,r2,r0p,r1L],[3,wb,w07,w08,wo,w09,wa,wd,w0a,we,w0b,w9,w6,w7,w0c,w8,w0L]⟩,⟨[r2C,rag,r6,r7,r8,r1,rl,ru,r2,r0T,rM,r1J,rai,r5z,r0A,r0p,r1L],[1,wf,wZ,w0d,ww,w1,w5,wM,wl,wj,wi,w0,w2,w3,wm,w4,wh]⟩,⟨[r2C,r3K,rc,r7,r6,r1,rl,r2,rj,r0,rg,r1J,rai,r5z,r0A,r0p,r1L],[1,wf,wr,w0T,w0U,w1,w5,w0V,wC,wc,wr,w0,w2,w3,wB,w4,wh]⟩,⟨[r2C,rah,r0T,r2,rx,r6,r1,rl,r68,r7,rM,r1J,rai,r5z,r0p,r1L],[1,wf,wj,wl,w0k,w01,w1,w5,wC,w0l,wi,w0,w2,w3,w4,wh]⟩,⟨[r2C,r5d,r5c,rk,r2,r1,rl,rc,rj,r0,rg,r1J,rai,r5z,r0A,r0p,r1L],[15,w1q,w1j,w1k,w1l,w0m,w1m,w1n,w1o,w0n,w1p,w0W,w0o,w0p,w1r,w0q,w1H]⟩,⟨[r2C,r4A,r6,r2,rr,r1,rl,rx,rj,r0T,rM,r1J,rai,r5z,r0A,r0p,r1L],[1,wf,wF,wl,w1s,w1,w5,wI,w1t,wj,wi,w0,w2,w3,w1u,w4,wh]⟩,⟨[r2C,r4A,r6,rk,r2,r1,rl,r0j,r4I,r0T,rM,r1J,rai,r5z,r9T,r0p,r1L],[1,wf,wF,w0r,w0s,w1,w5,w0t,w0u,w0v,w0w,w0,w2,w3,w0x,w4,wh]⟩,⟨[r2C,r5c,ru,rc,r1n,r7,r1,rl,rd6,r6,r8,r4I,r1J,raj,r5z,r0p,r1Z],[3,wG,1780935710144,59346148224,605174802336,6617435888000,wa,wd,w0y,8255076387136,457248081120,wB,w9,w6,w7,w8,1632344136904]⟩,⟨[r2C,r5c,r0A,rk,rc,rj,r1,rl,r8L,r0,rg,r1J,raj,r5z,r2,r0p,r1Z],[3,wb,w07,w08,wo,w09,wa,wd,w0a,we,w0b,w9,w6,w7,w0c,w8,3150537290824]⟩,⟨[r2C,rag,r6,r7,r8,r1,rl,ru,r2,r0T,rM,r1J,raj,r5z,r0A,r0p,r1Z],[1,wf,wZ,w0d,ww,w1,w5,wM,wl,wj,wi,w0,w2,w3,wm,w4,w0X]⟩]
theorem Q2:WidePrice73.allOkay73 16 C9=true:=by decide +kernel
abbrev C10:List FQ.C:=[⟨[r2C,r3K,rc,r7,r6,r1,rl,r2,rj,r0,rg,r1J,raj,r5z,r0A,r0p,r1Z],[1,wf,wr,w0T,w0U,w1,w5,w0V,wC,wc,wr,w0,w2,w3,wB,w4,w0X]⟩,⟨[r2C,rah,r0T,r2,rx,r6,r1,rl,r68,r7,rM,r1J,raj,r5z,r0p,r1Z],[1,wf,wj,wl,w0k,w01,w1,w5,wC,w0l,wi,w0,w2,w3,w4,w0X]⟩,⟨[r2C,r5d,r5c,rk,r2,r1,rl,rc,rj,r0,rg,r1J,raj,r5z,r0A,r0p,r1Z],[15,w1q,w1j,w1k,w1l,w0m,w1m,w1n,w1o,w0n,w1p,w0W,w0o,w0p,w1r,w0q,7456445678440]⟩,⟨[r2C,r4A,r6,r2,rr,r1,rl,rx,rj,r0T,rM,r1J,raj,r5z,r0A,r0p,r1Z],[1,wf,wF,wl,w1s,w1,w5,wI,w1t,wj,wi,w0,w2,w3,w1u,w4,w0X]⟩,⟨[r2C,r4A,r6,rk,r2,r1,rl,r0j,r4I,r0T,rM,r1J,raj,r5z,r9T,r0p,r1Z],[1,wf,wF,w0r,w0s,w1,w5,w0t,w0u,w0v,w0w,w0,w2,w3,w0x,w4,w0X]⟩,⟨[r2C,rk,r2,rd,rnG,r1,ra,r68,r8M,rU,rM,rj,r1J,r9n,rbR,rd5,r8g],[3,2526631196672,2538364252160,2071634194432,11999117993984,wa,1789746669568,6079734876160,wg,wt,we,6092854484992,w9,w6,w7,w8,2602134768640]⟩,⟨[r2C,r3K,rk,rd,rnG,r1,ra,r68,rU,rM,r2,r1J,r9n,rbR,rj,rd5,r8g],[3,w02,3809445263360,1750930677760,14564746127360,wa,1469043152896,6079734876160,wt,we,6386806452224,w9,w6,w7,4569512780800,w8,2602134768640]⟩,⟨[r2C,r2,rr,rd,rnG,r1,ra,r5d,r68,rU,rM,r1J,r9n,rbR,rj,rd5,r8g],[1,591867465728,913477847040,672727869440,5300336926720,w1,578765361152,wf,1581156741120,wk,wc,w0,w2,w3,wZ,w4,1023275799040]⟩,⟨[r2C,rj,rk,rd,rnG,r1,ra,r4A,r68,rU,rM,r1J,r9n,rbR,r2,rd5,r8g],[3,6707536225280,1671421818880,w01,15633757849600,wa,2003549014016,w02,5010723153920,wt,we,w9,w6,w7,2645265424384,w8,3136640629760]⟩,⟨[r2C,rj,rd6,rac,r2,r1,rl,r8k,r5,r4I,rr,r0d,r1J,r9n,rbR,rd5,r8g],[1,1780920708320,wO,1046610784640,1917078758016,w1,w5,2672649591680,wG,99080987040,3505308337760,947529797600,w0,w2,w3,w4,99080987040]⟩,⟨[r3a,r2,r8C,rf,rj,r1,rl,r0b,r5,rM,rv,rd7,rci,r2z,rA,r1A],[1,4316327718912,wr,wD,wY,w1,w5,wk,wb,wc,w0,w2,w3,w1f,w4,1698887395304]⟩,⟨[r3a,rd,r6Y,rf,r2,r1,ra,r8C,r5,ri,rM,rv,rd7,r0l,r3,rA,r1A],[3,wq,83226977042,wP,wQ,wa,wE,w0K,wg,wt,we,w9,w6,w7,wR,w8,w03]⟩,⟨[r3a,rd,rz,r2,r1,ra,rf,r8C,r5,ri,rM,rv,r2V,r0l,r3,rA,r1A],[3,wq,40324545976,wQ,wa,wE,wP,w0K,wg,wt,we,w9,w6,w7,wR,w8,w03]⟩,⟨[r3a,r5,rd,r8C,rf,r2,r1,ra,r1A,ri,rM,ro,rg9,r0l,r3,rA,reb],[3,wg,wq,w0K,wP,wQ,wa,wE,w03,wt,we,w9,w6,w7,wR,w8,83226977042]⟩,⟨[r3a,r5,rd,r8C,rf,r2,r1,ra,r1A,ri,rM,rv,rg9,r0l,r3,rA,r1Z],[3,wg,wq,w0K,wP,wQ,wa,wE,w03,wt,we,w9,w6,w7,wR,w8,83226977042]⟩,⟨[r3a,rd,rq,r2,r2G,ra,r3,r5F,r5,r1n,rM,rff,rnH,rbG,r0Z,r0X,rcu],[15,4525097291008,806490919520,24099495876480,16614527967510,3115659666688,10166652672000,1446645722496,wB,9633038651520,w0n,w0q,w0p,w0W,17982725353984,w0m,w0o]⟩,⟨[r3a,rU,rhB,riG,r8A,r2G,r0X,rd,r7,r5,ra,rv,r5z,r2Q,rf,r4l,rj3],[1,wk,wc,7296159692800,4369547212800,w1I,w1,wY,13149384652800,wb,2832649971712,w0,w2,w3,5047324057600,-594571792408,w4]⟩,⟨[r3a,riH,r8A,rd,ra,r2,rU,r2G,rhB,r5,r0X,rv,r5z,r2Q,rf,r4l,rj3],[1,w1v,1739670282240,296735549440,202773041152,5259753861120,wk,w1I,wc,wb,w1,w0,w2,w3,2417447127040,62897440232,w4]⟩,⟨[r3a,r8p,r5,r7,rcl,r2G,ra,r0X,r7S,rd,rU,rM,rv,r6V,r19,r0B,r42],[3,wx,wg,4116885555200,6746506905600,3322905593502,3450625857536,wa,8061317580800,3732513382400,wt,we,w9,w6,w7,w8,-521884362824]⟩,⟨[r3a,r3,r2,r7S,rU,r2G,rl,rr,r0X,r5,rcm,rM,rv,r6V,r19,r0B,r42],[1,wJ,w1G,wr,wk,w1I,w5,wD,w1,wb,wq,wc,w0,w2,w3,w4,137081327592]⟩]
theorem Q5:WidePrice73.allOkay73 16 C10=true:=by decide +kernel
abbrev C11:List FQ.C:=[⟨[r2C,r8M,ru,r8,r1n,rj4,r1,rl,r6,rd6,r7,r4I,r1J,r3g,r3k,rj5,r0p,rz],[1,wG,w0z,w0A,w0B,wy,w1,w5,w0C,wO,w0D,w0E,w0,w2,w3,wy,w4,w0Y]⟩,⟨[r2C,ru,r8,r1n,rj4,r1,rl,r6,rd6,r7,r4I,r8M,r1J,r3g,r3k,rj5,r19,rz],[1,w0z,w0A,w0B,wy,w1,w5,w0C,wO,w0D,w0E,wG,w0,w2,w3,wy,w4,w0Y]⟩,⟨[r2C,ru,r8,r1n,rj4,r1,rl,r6,rd6,r7,r4I,r8M,r1J,r3g,r6V,rj5,r0p,rz],[1,w0z,w0A,w0B,wy,w1,w5,w0C,wO,w0D,w0E,wG,w0,w2,w3,wy,w4,w0Y]⟩,⟨[r2C,ru,r8,r1n,rj4,r1,rl,r6,rd6,r7,r4I,r8M,r1J,r3g,r6V,rj5,r19,rz],[1,w0z,w0A,w0B,wy,w1,w5,w0C,wO,w0D,w0E,wG,w0,w2,w3,wy,w4,w0Y]⟩,⟨[r2C,r8M,ru,r8,r1n,rj4,r1,rl,r6,rd6,r7,r4I,r1J,rai,r5z,rj5,r0p,r1L],[1,wG,w0z,w0A,w0B,wy,w1,w5,w0C,wO,w0D,w0E,w0,w2,w3,wy,w4,w0Y]⟩,⟨[r2C,r8M,ru,r8,r1n,rj4,r1,rl,r6,rd6,r7,r4I,r1J,raj,r5z,rj5,r0p,r1Z],[1,wG,w0z,w0A,w0B,wy,w1,w5,w0C,wO,w0D,w0E,w0,w2,w3,wy,w4,499268860696]⟩,⟨[r2C,rU,rA1,rac,rr,r1,ra,rd,r2,r5,r8L,rM,r1J,r9n,rbR,rA2,rd5,rhn],[1,wk,w1v,wY,2417447127040,w1,202773041152,296735549440,2842306734080,wb,w1v,wc,w0,w2,w3,w1v,w4,370919436800]⟩,⟨[r3a,r2i,rhC,r3,rd,r2P,r1,ra,r2,r01,r5,r7,rM,rv,rd7,rci,rA,r1A],[3,210328757760,3487489167360,wx,w0F,wS,wa,w0G,w0H,wk,wg,wH,we,w9,w6,w7,w8,w1w]⟩,⟨[r3a,rd,r2i,r7,r3,r2,r1,ra,r01,rhC,r5,r0,rg,rv,rd7,r0l,rA,r1A],[1,wK,166007072506,wz,wJ,wz,w1,wL,wA,wA,wb,wc,w0Z,w0,w2,w3,w4,wT]⟩,⟨[r3a,rd,rz,r7,r3,r2,r1,ra,r01,rhC,r5,r0,rg,rv,r2V,r0l,rA,r1A],[1,wK,w04,wz,wJ,wz,w1,wL,wA,wA,wb,wc,w0Z,w0,w2,w3,w4,wT]⟩,⟨[r3a,r5,rd,rhC,r01,r7,r2,r1,ra,r3,r1A,r0,rg,ro,rg9,r0l,rA,r1L],[1,wb,wK,wA,wA,wz,wz,w1,wL,wJ,wT,wc,w0Z,w0,w2,w3,w4,166007072506]⟩,⟨[r3a,r20,rhC,r01,rf,r2,r1q,rl,r67,r0X,rj,r0,rg,rv,rg9,r0l,rA,r1Z],[1,wb,553817598917,607268185029,w1J,w1K,w1L,w5,121497190518,w1,w1M,wc,378869822287,w0,w2,w3,w4,381923122438]⟩,⟨[r3a,r1q,r20,rf,r01,r2,r1,rl,r8C,r1A,re,ri,rM,rv,rL,r0l,rA,rbc],[1,2125084780544,wb,731227430912,wb,3179335659776,w1,w5,1229132388352,1271282706408,1695657912576,1124053395200,wc,w0,w2,w3,w4,w1x]⟩,⟨[r3a,r20,rhC,r01,rf,r67,rj,rl,r1q,r0X,r2,r0,rg,rv,rL,r0l,rA,rbc],[1,wb,553817598917,607268185029,w1J,121497190518,w1M,w5,w1L,w1,w1K,wc,378869822287,w0,w2,w3,w4,w1x]⟩,⟨[r3a,r1q,r20,rf,r01,r2,r1,rl,r8C,r1A,re,ri,rM,rv,r2V,r0l,rA,r3W],[1,2125084780544,wb,731227430912,wb,3179335659776,w1,w5,1229132388352,1271282706408,1695657912576,1124053395200,wc,w0,w2,w3,w4,w1x]⟩,⟨[r3a,r3W,r20,rf,r0,r1q,r67,rj,rl,r01,r0X,rhC,r2,rg,rv,r2V,r0l,rA],[1,w1x,wb,w1J,wc,w1L,121497190518,w1M,w5,607268185029,w1,553817598917,w1K,378869822287,w0,w2,w3,w4]⟩,⟨[r3a,rd,rq,r2,raL,r1,ra,rf,r5,ri,rM,ruR,rlh,r2Q,rd8,r3,r1A,rff],[3,wq,w10,wQ,w1y,wa,wE,wP,wg,wt,we,2558726080768,w6,w7,w9,wR,w03,w8]⟩,⟨[r3a,rd,rq,r2,r1,ra,rf,r5,ri,rM,r9A,ruS,rff,r19,raL,r3,r1A,r2I],[3,wq,w10,wQ,wa,wE,wP,wg,wt,we,w6,w1y,w8,w7,w1y,wR,w03,w9]⟩,⟨[r3a,rd,rq,r2,rq8,r1,ra,rf,r5,ri,rM,rff,raL,r19,rd8,r3,r1A,rcu],[3,wq,w10,wQ,2558726080768,wa,wE,wP,wg,wt,we,w8,w1y,w7,w9,wR,w03,w6]⟩,⟨[r3a,r5W,r7,rM,r01,rf,rd,r1,ra,r2P,r1A,r5A,r5,ro,ruT,r0l,rA,r1L],[3,w1z,10145728622336,we,wk,wx,w1z,wa,4128402702336,3085142059264,5178148214712,-4369547212800,wg,w9,w6,w7,w8,1503630785976]⟩,⟨[r3a,rf,r5A,r83,r2P,r6h,r1,rcj,re,r1A,r5,r01,rM,rv,r5z,r2Q,r4l,rj3],[3,2174274296832,-2234873980416,140943762432,809525064448,19598752868608,wa,6263075934720,6790713474304,908801749944,wg,wk,we,w9,w6,w7,934726537272,w8]⟩,⟨[r3a,r8A,r5A,r2,rK,r2G,rl,r4l,r5,rf,r3,rM,rv,r5z,r2Q,rU,r0X,rj3],[1,w1z,wq,7242940198912,wq,4074990692234,w5,-233838109208,wb,wD,wq,wc,w0,w2,w3,wk,w1,w4]⟩,⟨[r3a,r4l,ruU,rd,rf,r1,ra,r5A,r1A,r5,r2,rM,rv,r5z,r2Q,r3,rU,rj3],[1,w04,wA,wK,76157143040,w1,wL,w05,wT,wb,wA,wc,w0,w2,w3,601619701760,wk,w4]⟩,⟨[r3a,r1A,rd,r5A,r9c,ri,r1,ra,r4l,r3,r2,rel,r7,rv,r5z,r2Q,r5,rj3],[1,wT,wK,w05,wA,wr,w1,wL,w04,wJ,wz,wc,1366777589760,w0,w2,w3,wb,w4]⟩,⟨[r3a,ra,r5A,rd,r3,r2,r1,r7,r5,rff,r01,r0,rg,ro,r3k,r0p,r1A,r5s],[1,wL,w05,wK,wJ,wz,w1,wz,wb,w4,wA,wc,w0Z,w0,w2,w3,wT,w04]⟩,⟨[r3a,r7,rd,rcn,r2P,r5A,r1,ra,r5,r1A,rf,r01,rM,rv,r6V,r19,r0B,r42],[3,10145728622336,w1z,8820580454400,7495432286464,-8779837440000,wa,4128402702336,wg,13998728669112,wx,wk,we,w9,w6,w7,w8,1503630785976]⟩,⟨[r3a,rf,r5A,r2,rd,r0r,r5,r1,r0w,ra,r1A,rU,rM,rv,r6V,r19,r0B,r42],[1,wJ,w05,1764116090880,wK,w05,wb,w1,-601619701760,wL,wT,wk,wc,w0,w2,w3,w4,w04]⟩,⟨[r3a,r2,r5A,rd,r9c,ri,r1,r3,r1A,ra,rel,r7,rv,r6V,r19,r5,r0B,r42],[1,wz,w05,wK,wA,wr,w1,wJ,wT,wL,wc,1366777589760,w0,w2,w3,wb,w4,w04]⟩,⟨[r3a,r7,r2P,rj,rH,r8t,r1,rl,r20,r7T,re,rcX,r01,ro,rL,rD,rA,r2a],[3,28605061384790,1824083026678,8512273180890,9228786768384,890236552722,wa,wd,w1A,w0y,1258309526934,11833986395244,w11,w9,w6,w7,w8,-1497806582088]⟩,⟨[r3a,r7,r0X,r5A,rhg,rf,r6M,r2G,rl,r8t,r7T,rj6,rU,ro,rL,rD,rA,r2a],[1,2277888149504,w1,12353709412352,7662996498432,5882277474304,wI,9699778713482,w5,4028818827264,wb,w1B,w12,w0,w2,w3,w4,-2684093094936]⟩,⟨[r3a,rj6,r2,r3,r2a,r0X,r5A,r2G,rl,rr,r7T,ref,rU,ro,rL,rD,r6M,rA],[1,w1B,6204179007488,1853458647040,337521025512,w1,wm,1642141058954,w5,wD,wb,4423459983360,w12,w0,w2,w3,wI,w4]⟩,⟨[r3a,r7,r6M,rhg,r0X,r8t,r2G,rl,rf,r7T,rU,r20,ro,rL,rD,r5A,rA,r2a],[1,1151136127920,w12,5359040872208,w1,2767529250864,6908124451050,w5,4755525452720,wO,w11,wG,w0,w2,w3,8435303128336,w4,-1839029078748]⟩]
theorem Q3:WidePrice73.allOkay73 17 C11=true:=by decide +kernel
abbrev C12:List FQ.C:=[⟨[r3a,ref,rq9,r0X,r3,r6M,rr,r2G,rl,r5A,r7T,rU,ro,rL,rD,r2,rA,r2a],[1,4423459983360,w1B,w1,1853458647040,wI,wD,1642141058954,w5,wm,wb,w12,w0,w2,w3,6204179007488,w4,337521025512]⟩,⟨[r3a,ref,rU,r0X,r6M,r3,r2,r2G,rl,rr,r20,rqa,ro,rL,rD,r5A,rA,r2a],[1,2071634194432,wk,w1,1336033560576,2067260991488,1981582704640,1214536370058,w5,wD,wb,wc,w0,w2,w3,wb,w4,177169267176]⟩,⟨[r3a,r5A,r0X,r9c,rf,rli,r2G,rl,ruV,r7T,r8t,r0d,ro,rL,rD,rr,rA,r2a],[1,4690712913920,w1,1915749124608,135030100480,2923069377536,2036782215050,w5,w1B,wb,2113069702656,w12,w0,w2,w3,3469359224320,w4,-768343970328]⟩,⟨[r3a,ruW,r5A,r0X,rli,ruX,r8t,r2G,rl,r7T,rr,r20,ro,rL,rD,ri,rA,r2a],[105,292451248584704,236101316487168,8331421608510,154328960479232,7242185033856,76469462355968,282626479323034,9866063370240,270154469376,229654276853760,5342157072384,12163021221120,1441434435210,10069236091530,148806602250240,1296353015265,-37938860305368]⟩,⟨[r3a,r20,r0X,r5A,rfg,r2,r2G,rl,rf,r7T,r3,r0d,ro,rL,rD,rqb,rA,r2a],[5,168171943520,396734362310,663576878720,2943546880384,21039523721440,18639517268146,469812541440,18021946624000,99080987040,748675026432,6223863793600,579191486720,68639735010,479487432930,8831066786944,61731095965,-2496344303480]⟩,⟨[r3a,r01,rj7,rcX,r2P,r5A,r1,rl,r1A,ree,re,r0,r7,ro,rL,rD,rA,r2a],[3,wr,15264201216000,32561732966400,24634434457600,-10813167974400,wa,wd,18065389737912,wg,19612749809664,we,25506717784064,w9,w6,w7,w8,-701514327624]⟩,⟨[r3a,r8h,r5A,rr,rhl,rf,r2G,rl,rak,r0X,r0T,rM,ro,rL,rD,r6M,rA,r2a],[31,2879631225856,94987785728000,103586634680320,4102294282240,8149434388480,224312262588854,2912837756928,66191473469440,2459753046322,19908279879808,22365488358400,3590987217664,425566357062,2972822084166,53329825669120,382732794983,-36045293644008]⟩,⟨[r3a,r5A,r3,rr,r6M,r2G,rl,r0X,rhm,r2,r0T,rM,ro,rL,rD,rak,rA,r2a],[1,741838873600,2120711577600,wD,2184773606400,2591312945034,w5,w1,wb,w1G,wj,wi,w0,w2,w3,741838873600,w4,-233838109208]⟩,⟨[r3a,r8h,r5A,rH,r0w,r2,r2G,rl,rf,r0X,ri,rM,ro,rL,rD,r0r,rA,r2a],[3,w02,2178766458880,5479301949440,-16990585818368,4102294282240,w13,wd,wx,wa,wt,we,w9,w6,w7,w1C,w8,wv]⟩,⟨[r3a,ral,r5A,r6M,r2,r2G,rl,r0X,r40,rr,r0T,rM,ro,rL,rD,r8t,rA,r2a],[9,240527637504,w1N,3365307095040,8680893562880,25284853597146,845662574592,714121852158,3302512660480,40552569333760,w1O,w1P,w1Q,w06,863077379274,10063344783360,111115972737,-4509819357912]⟩,⟨[r3a,r70,r7,r0X,r5A,r8t,r71,r2G,rl,r3,r0T,rM,ro,rL,rD,rf,rA,r2a],[3,wg,wU,wa,wV,ws,wo,wW,wd,ws,wn,wp,w9,w6,w7,wX,w8,-2305031910984]⟩,⟨[r3a,r70,r3,r7,r71,r5A,r2G,rl,r0X,r8t,r0T,rM,ro,rL,rD,rf,rA,r2a],[3,wg,ws,wU,wo,wV,wW,wd,wa,ws,wn,wp,w9,w6,w7,wX,w8,-2305031910984]⟩,⟨[r3a,r20,r0X,r5A,rf,r2,r2G,rl,r8t,r7T,rH,r3,r01,rv,r38,r0l,rA,r3W],[3,w1A,wa,w1R,w1S,w1T,w1U,wd,w1V,w0y,w1W,45762809728,w11,w9,w6,w7,w8,w1X]⟩,⟨[r3a,r8h,r5A,r2,r7,r8t,r3,r2G,rl,r0X,r0T,rM,rv,r38,r0l,rH,rA,r3W],[3,w02,w1Y,wu,87978485760,w1C,w1Z,w13,wd,wa,wn,wp,w9,w6,w7,wo,w8,w1D]⟩,⟨[r3a,ral,r0X,r2P,r8t,r2G,rl,r2,r40,rr,r0T,rM,rv,r38,r0l,r5A,rA,r3W],[9,240527637504,714121852158,1682653547520,10624229299200,23041315533786,845662574592,5128624962560,2367705134080,39617761807360,w1O,w1P,w1Q,w06,863077379274,w1N,111115972737,4509819357912]⟩,⟨[r3a,r70,r7,r3,r5A,r8t,r2G,rl,r71,r0X,r0T,rM,rv,r38,r0l,rf,rA,r3W],[3,wg,wU,ws,wV,ws,wW,wd,wo,wa,wn,wp,w9,w6,w7,wX,w8,w0I]⟩,⟨[r3a,r70,r7,r0X,r71,r3,r2G,rl,r5A,r8t,r0T,rM,rv,r38,r0l,rf,rA,r3W],[3,wg,wU,wa,wo,ws,wW,wd,wV,ws,wn,wp,w9,w6,w7,wX,w8,w0I]⟩,⟨[r3a,r20,r0X,r3,rf,r5A,r2G,rl,r2,r7T,rH,r8t,r01,rv,r2V,r0l,rA,r4T],[3,w1A,wa,45762809728,w1S,w1R,w1U,wd,w1T,w0y,w1W,w1V,w11,w9,w6,w7,w8,w1X]⟩,⟨[r3a,r8h,r5A,r7,r8t,r3,r2G,rl,r0X,r2,rH,r0T,rM,rv,r2V,r0l,rA,r4T],[3,w02,w1Y,87978485760,w1C,w1Z,w13,wd,wa,wu,wo,wn,wp,w9,w6,w7,w8,w1D]⟩,⟨[r3a,ral,r2,r0X,r2P,r2G,rl,r8t,r40,rr,r0T,rM,rv,r2V,r0l,r5A,rA,r4T],[9,240527637504,5128624962560,714121852158,1682653547520,23041315533786,845662574592,10624229299200,2367705134080,39617761807360,w1O,w1P,w1Q,w06,863077379274,w1N,111115972737,4509819357912]⟩,⟨[r3a,r70,r8t,r3,r5A,r71,r2G,rl,r7,r0X,r0T,rM,rv,r2V,r0l,rf,rA,r4T],[3,wg,ws,ws,wV,wo,wW,wd,wU,wa,wn,wp,w9,w6,w7,wX,w8,w0I]⟩,⟨[r3a,r70,r7,r0X,r71,r3,r2G,rl,r5A,r8t,r0T,rM,rv,r2V,r0l,rf,rA,r4T],[3,wg,wU,wa,wo,ws,wW,wd,wV,ws,wn,wp,w9,w6,w7,wX,w8,w0I]⟩,⟨[r3a,r01,r5A,r83,raM,r2,rfT,ra,r3,rd,r5,r7,rM,rv,r3k,r0p,rA,raN],[3,wk,-3487489167360,wS,w0J,wH,621572740536,4567370625280,4236414548224,443090122496,wg,wH,we,w9,w6,w7,w8,-3652072741218]⟩,⟨[r3a,rd,r2,r01,raM,r5A,r3,ra,r5,raN,r7,r0,rg,ro,r3k,r0p,rA,rfU],[1,wK,wz,wA,-79346872462,w05,wJ,wL,wb,-1217357580406,wz,wc,w0Z,w0,w2,w3,w4,w04]⟩,⟨[r3a,r20,raM,rH,rf,r5A,raN,rl,r8t,r7T,r2,r3,r01,rv,r3k,r0p,rA,r5J],[3,w1A,w0J,w1W,w1S,w1R,w1U,wd,w1V,w0y,w1T,45762809728,w11,w9,w6,w7,w8,w1X]⟩,⟨[r3a,r8h,r3,r2,raM,r8t,r5A,r7,rl,raN,r0T,rM,rv,r3k,r0p,rH,rA,r5J],[3,w02,w1Z,wu,w0J,w1C,w1Y,87978485760,wd,w13,wn,wp,w9,w6,w7,wo,w8,w1D]⟩,⟨[r3a,ral,raM,raN,rfg,rH,r2,rl,rf,r0T,ri,rM,rv,r3k,r0p,r5A,rA,r5J],[3,w02,w0J,w13,1490262625280,2612031656960,2498776698880,wd,1806820618240,1845738574464,161738311680,2083532943360,w9,w6,w7,-801758791680,w8,w1D]⟩,⟨[r3a,r70,r8t,r7,r5A,r71,raN,rl,raM,rf,r3,r0T,rM,rv,r3k,r0p,rA,r5J],[3,wg,ws,wU,wV,wo,wW,wd,w0J,wX,ws,wn,wp,w9,w6,w7,w8,w0I]⟩,⟨[r3a,r70,raM,r3,r71,rf,r5A,raN,rl,r7,r8t,r0T,rM,rv,r3k,r0p,rA,r5J],[3,wg,w0J,ws,wo,wX,wV,wW,wd,wU,ws,wn,wp,w9,w6,w7,w8,w0I]⟩,⟨[r3a,r01,rj8,r83,rfV,r2,r5A,ra,r3,rd,r5,r7,rM,rv,r3k,r0p,rA,rga],[3,wk,w1,wS,621572740536,wH,-3487489167360,4567370625280,4236414548224,443090122496,wg,wH,we,w9,w6,w7,w8,-3572725868756]⟩,⟨[r3a,r5,rj8,r2,r01,r3,r5A,rH,ra,r7,r2P,r0,rd,ro,r3k,r0p,rA,rga],[3,wg,w1,4916545046336,wr,wx,-1829961859264,2071909135120,1121141130384,4529517919872,387027126464,we,1403028655248,w9,w6,w7,w8,-257671252564]⟩,⟨[r3a,rfW,rga,r2,r8t,r5A,rf,r20,rl,r3,r0X,rH,r01,rM,rv,r3k,r0p,rA],[3,1022217844296,5114810377886,2217041699328,2020005787392,4935963966976,3771601322240,wg,wd,442086757888,wa,1439290374656,wk,we,w9,w6,w7,w8]⟩]
theorem Q4:WidePrice73.allOkay73 17 C12=true:=by decide +kernel
abbrev C13:List FQ.C:=[⟨[r3a,r01,r5A,r3,r2,raa,r8t,ra,rf,rd,r5,r0,rg,rv,r3k,r0p,rA,rnI],[3,2865916426824,241947275856,734148175376,6215727405360,wa,1035954567560,1121141130384,2335136926584,1403028655248,wg,we,4268945082072,w9,w6,w7,w8,98977507640]⟩]
theorem Qg:WidePrice73.allOkay73 17 C13=true:=by decide +kernel
abbrev C14:List FQ.C:=[⟨[r3a,rq,r3,rd,r2P,rbS,r1,ra,r7,r2,r5,r01,rM,rf2,rlh,r2Q,rd9,r1A,rff],[3,w14,wx,w0F,wS,w1E,wa,w0G,wH,w0H,wg,wk,we,524357399808,w6,w7,w9,w1w,w8]⟩,⟨[r3a,rq,r3,rd,r2P,r1,ra,r7,r2,r5,r01,rM,r9A,rf3,rff,r19,rbS,r1A,r2I],[3,w14,wx,w0F,wS,wa,w0G,wH,w0H,wg,wk,we,w6,w1E,w8,w7,w1E,w1w,w9]⟩,⟨[r3a,rq,r3,rd,r2P,red,r1,ra,r7,r2,r5,r01,rM,rff,rbS,r19,rd9,r1A,rcu],[3,w14,wx,w0F,wS,524357399808,wa,w0G,wH,w0H,wg,wk,we,w8,w1E,w7,w9,w1w,w6]⟩,⟨[r3a,rq,r3,rd,rf,rbS,r2G,ra,r0,r2,r5,r01,rM,r8,rff,rnH,rd9,r0X,rcu],[1,362668187552,132781958144,649010312192,544994886656,w0,180928819082,555047803904,52827207296,2330477332480,wb,463353189376,26437582336,1165238666240,w4,w3,w0,w1,w2]⟩]
theorem Qc:WidePrice73.allOkay73 18 C14=true:=by decide +kernel
abbrev C15:List FQ.C:=[⟨[r3a,rd,rq,r2,raL,rf,ra,r0X,r5,ri,rM,rlj,ruY,rfh,rd8,rgb,r3,rnJ,r7v,r5n],[3,wq,w10,wQ,2207304530266,wP,wE,wa,wg,wt,we,w7,1859789638234,w6,w9,w06,wR,w8,575384919516,862899744762]⟩,⟨[r3a,rd,rfi,r2,r7,ra,r3,r0X,r5,rM,rq,rj9,r0Z,rlk,r7v,r1n,rnK,raL,r5n],[3,wq,w9,3422026290228,97545674856,wE,wx,wa,wg,we,w10,w7,2488001330228,w6,w06,wn,w8,575384919516,862899744762]⟩]
theorem Qe:WidePrice73.allOkay73 19 C15=true:=by decide +kernel
abbrev C16:List FQ.C:=[⟨[r3a,rq,r3,rd,r2P,rbS,r2,ra,r7,r0X,r5,r01,rM,rja,rll,ro,rd9,rA3,rA4,rnL,r5n],[3,w14,wx,w0F,wS,172935849306,w0H,w0G,wH,wa,wg,wk,we,w7,w6,174579042726,172935849306,w06,w8,575384919516,3652072741218]⟩,⟨[r3a,r0X,rq,raL,r3,r9D,rd,ra,r0,r7,r2,rX,rqc,r5,rgc,rd8,ruZ,rp,rnK,rlm,r5n],[21,w20,w21,w22,w23,w24,w25,w26,w27,w28,w29,w2a,288286887042,w2b,w24,880929766134,w2c,w2d,259270603053,4027694436612,w2e]⟩,⟨[r3a,r0X,rq,raL,r3,r9D,rd,ra,r0,rg,r2,rf,rj9,r5,rgc,r8,rll,rp,rnK,rlm,r5n],[1,w1,472491763568,w1F,517164474200,w0,703922100200,609959591912,wc,441330927400,1397769506056,160612370600,w3,wb,w0,507089779856,w2,628088553400,w4,w6,915721801654]⟩,⟨[r3a,r0X,rq,raL,r3,r9D,rd,ra,r0,rM,r2,rf,rj9,r5,r8,rll,rln,rp,rnK,rgc,r5n],[1,w1,362668187552,w1F,132781958144,w0,649010312192,555047803904,52827207296,26437582336,1864519704124,544994886656,w3,wb,699281037884,w2,w6,463353189376,w4,w0,750986437630]⟩,⟨[r3a,r0X,rq,raL,r3,r9D,rd,ra,r2,r7,r0,rX,r5,rgc,rll,rja,rlm,rp,rnJ,rd8,r5n],[21,w20,w21,w22,w23,4714508253576,w25,w26,w29,w28,w27,w2a,w2b,686813816964,288286887042,w2c,864860661126,w2d,259270603053,w22,w2e]⟩,⟨[r3a,r0X,rq,raL,r3,r9D,rd,ra,r0,r7,r2,rX,rll,r5,rgc,rd8,rja,rp,rnJ,rln,r5n],[21,w20,w21,880929766134,w23,5579368914702,w25,w26,w27,w28,w29,w2a,288286887042,w2b,w24,880929766134,w2c,w2d,259270603053,864860661126,w2e]⟩,⟨[r3a,r0X,rq,raL,r3,r9D,rd,ra,r0,rg,r2,rf,ruZ,r5,rgc,ruY,rfh,rp,rnJ,rln,r5n],[1,w1,472491763568,253544889928,517164474200,157022138350,703922100200,609959591912,wc,441330927400,890679726200,160612370600,w3,wb,w0,253544889928,w2,628088553400,w4,w1F,915721801654]⟩,⟨[r3a,rfi,r3,rd8,rX,rA5,r2,ra,r7,r0X,r5,rp,rM,rd,rfh,rj9,r9D,rqd,rq,r5n],[3,174579042726,wx,172935849306,wS,748320768822,w0H,w0G,wH,wa,wg,wk,we,w0F,w6,w7,w06,w8,w14,4350388912122]⟩,⟨[r3a,r0X,rfi,raL,r3,r9D,rd,ra,r0,rgc,r2,rX,r7,r5,rqc,rja,rp,rqd,rq,r5n],[15,w0m,440464883067,617757615090,10166652672000,4174034174673,12983767635564,11574330011244,w0n,1297109577093,15800882599128,9481463034692,5083904334256,wB,w0o,w0p,7214673664000,w0q,11937248718648,21010635422502]⟩,⟨[r3a,r0X,r8,raL,r3,r9D,rd,ra,r0,rgc,r2,rf,rg,r5,rfh,rj9,rp,rqd,rq,r5n],[1,w1,507089779856,w1F,517164474200,157022138350,703922100200,609959591912,wc,w0,1397769506056,160612370600,441330927400,wb,w2,w3,628088553400,w4,472491763568,915721801654]⟩]
theorem Q8:WidePrice73.allOkay73 20 C16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.GPayG128Jet73psidx165a0n0P1
end
open ProximityPrize.SubmissionBinaryLower.GPayG128Jet73psidx165a0n0P1
open ProximityPrize.SubmissionBinaryLower.WidePrice73
open ProximityPrize.SubmissionBinaryLower.GPrice73
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G128Jet73psidx165a0n0P1:JRules72 .d .psi 128 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have x:=h.q.hi
  have d:=h.q.hv.1
  have u6:=h.limit
  have u7:=h.q.hr
  have v4:=h.q.he.2
  have v6:=hz.hw
  have y4:=h.pay.pole.1
  have y6:=h.pay.pos
  have y7:=h.q.he.1
  have w4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨j,m,d5,e3⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩|⟨j,m⟩
  ·have mixZ:=pickZero73_0 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨l,b4,c2,c4⟩|⟨l,b4,c2,c4,d6⟩
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨y,a4,b3,c1⟩|⟨y,a4,b3,c1,d3⟩;exact p15 Q7 0 j re erz ezr n h.bi x y6 y4 d m e3 c4 c1;exact p15 Q7 1 j re erz ezr n h.bi x y6 y4 d m e3 c4 d3
   ·have jetCostZ:=pickZero73_0 (by decide) j jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨y,a4,b3,c1⟩|⟨y,a4,b3,c1,d3⟩;exact p15 Q7 2 j re erz ezr n h.bi x y6 y4 d m e3 d6 c1;exact p15 Q7 3 j re erz ezr n h.bi x y6 y4 d m e3 d6 d3
  ·rcases h.fix with l|⟨l,b4,c2⟩
   ·rcases h.noGPay with y|⟨y,a4⟩|y
    ·exact vd8 Qa 0 v6 y7 az y h.b0 d h.q.hv.2 h.so j
    ·exact vd1 Q6 0 y l
    ·rcases h.zeros60 with ⟨a3,a8⟩|⟨a3,a8⟩|⟨a3,a8,b9,c5⟩|⟨a3,a8,b9,c5⟩|⟨a3,a8,b9,c5⟩|⟨a3,a8,b9,c5⟩|⟨a3,a8,b9,c5⟩
     ·exact vd1 Q6 0 a3 l
     ·have mixZ:=pickZero73_1 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,t⟩|⟨a6,t,c0⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩|⟨a9,o,b6⟩;exact p16 Q1 0 y u6 ez ezr v4 n h.bi a8 y4 un s m t x o j;exact p16 Q1 1 u6 ez ezr v4 n h.bi a8 y4 un y s m t x b6 j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩|⟨a9,o,b6⟩;exact p16 Q1 2 u6 ez ezr v4 n h.bi a8 y4 un y s m c0 x o j;exact p16 Q1 3 u6 ez ezr v4 n h.bi a8 y4 un y s m c0 x b6 j
     ·have mixZ:=pickZero73_1 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,t⟩|⟨a6,t,c0⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩|⟨a9,o,b6⟩;exact p16 Q1 4 c5 erz d u7 n h.bi v6 x l ut s m t u6 o j;exact p16 Q1 5 erz d u7 n h.bi v6 x l ut c5 s m t u6 b6 j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩|⟨a9,o,b6⟩;exact p16 Q1 6 erz d u7 n h.bi v6 x l ut c5 s m c0 u6 o j;exact p16 Q1 7 erz d u7 n h.bi v6 x l ut c5 s m c0 u6 b6 j
     ·have mixZ:=pickZero73_1 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,t⟩|⟨a6,t,c0⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩|⟨a9,o,b6⟩;rcases h.zero66 with b2|b2|b2|b2;exact vd1 Q6 0 b2 l;exact vd3 Q0 0 a8 b2;rcases h.zero67 with b5|b5|b5|⟨b5,c3⟩|b5|b5|b5;exact vd1 Q6 0 b5 l;exact vd3 Q0 0 a8 b5;exact p16 Q1 8 u7 u6 l y7 n h.bi x b5 erz d ut s m t o j;exact p16 Q1 9 u6 c3 u7 erz n h.bi l re x d ut s m t o j;exact p16 Q1 10 c5 b5 h.q.ha x n h.bi l erz d ut s m t u7 o j;exact p16 Q1 11 b5 erz l re x n h.bi u6 d ut s m t u7 o j;exact p16 Q1 12 b5 erz x u6 y7 n h.bi l d ut s m t u7 o j;rcases h.zero67 with b5|b5|b5|⟨b5,c3⟩|b5|b5|b5;exact vd1 Q6 0 b5 l;exact vd3 Q0 0 a8 b5;exact p16 Q1 13 u7 erz d x n h.bi b2 b5 l ut s m t y7 o j;exact p16 Q1 14 x c3 b2 l d n h.bi re u7 ut s m t erz o j;exact p16 Q1 15 c5 b5 u7 x n h.bi y7 d ezr ut s m t erz o j;exact p16 Q1 16 b5 x ezr d n h.bi b2 y7 u7 ut s m t erz o j;exact p16 Q1 17 b5 b2 x d u7 n h.bi l b9 ut s m t erz o j;exact p16 Q1 18 ezr d erz n h.bi x v4 y4 un c5 s m t u6 b6 j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩|⟨a9,o,b6⟩;exact p16 Q1 19 ezr d erz n h.bi x v4 y4 un c5 s m c0 u6 o j;exact p16 Q1 20 ezr d erz n h.bi x v4 y4 un c5 s m c0 u6 b6 j
     ·have mixZ:=pickZero73_1 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,t⟩|⟨a6,t,c0⟩
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩|⟨a9,o,b6⟩;exact p16 Q1 21 c5 l x re erz n h.bi b9 d ut s m t o j;exact p16 Q1 22 l x re erz n h.bi b9 d ut c5 s m t b6 j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩|⟨a9,o,b6⟩;exact p16 Q1 23 l x re erz n h.bi b9 d ut c5 s m c0 o j;exact p16 Q1 24 l x re erz n h.bi b9 d ut c5 s m c0 b6 j
     ·have mixZ:=pickZero73_1 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,t⟩|⟨a6,t,c0⟩
      ·rcases h.zero67 with a9|a9|a9|⟨a9,o⟩|a9|a9|a9
       ·exact vd1 Q6 0 a9 l
       ·exact vd3 Q0 1 a9 a8
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨b2,b7⟩|⟨b2,b7,c7⟩;exact p16 Q1 25 u6 x u7 d n h.bi a9 erz l ut s m t y7 b7 j;exact p16 Q1 26 x u7 d n h.bi a9 erz l ut u6 s m t y7 c7 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨b2,b7⟩|⟨b2,b7,c7⟩;exact p16 Q1 27 u6 o erz x y7 n h.bi ut ezr u7 d s m t b7 j;exact p16 Q1 28 o erz x y7 n h.bi ut ezr u7 d u6 s m t c7 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨b2,b7⟩|⟨b2,b7,c7⟩;exact p16 Q1 29 c5 a9 d v6 u7 n h.bi erz x l ut s m t b7 j;exact p16 Q1 30 a9 d v6 u7 n h.bi erz x l ut c5 s m t c7 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨b2,b7⟩|⟨b2,b7,c7⟩;exact p16 Q1 31 a9 re x u7 n h.bi erz u6 l ut s m t d b7 j;exact p16 Q2 0 re x u7 n h.bi erz u6 l ut a9 s m t d c7 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨b2,b7⟩|⟨b2,b7,c7⟩;exact p16 Q2 1 a9 v6 x u7 n h.bi erz u6 l ut s m t d b7 j;exact p16 Q2 2 v6 x u7 n h.bi erz u6 l ut a9 s m t d c7 j
      ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩|⟨a9,o,b6⟩;exact p16 Q2 3 y ez x n h.bi ezr v4 y4 un c5 s m c0 u6 o j;exact p16 Q2 4 y ez x n h.bi ezr v4 y4 un c5 s m c0 u6 b6 j
     ·rcases h.vCases with a6|⟨a6,t,c0,d8,e4,e8⟩
      ·have mixZ:=pickZero73_1 (by decide) j mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨a9,o⟩|⟨a9,o,b6⟩
       ·rcases h.zero67 with b2|b2|b2|⟨b2,b7⟩|b2|b2|b2
        ·exact vd1 Q6 0 b2 l
        ·exact vd3 Q0 1 b2 a8
        ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨b5,c3⟩|⟨b5,c3,c8⟩;exact p16 Q2 5 u6 d u7 x n h.bi b2 y7 l ut s m o erz c3 j;exact p16 Q2 6 d u7 x n h.bi b2 y7 l ut u6 s m o erz c8 j
        ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨b5,c3⟩|⟨b5,c3,c8⟩;exact p16 Q2 7 u6 b7 ut y7 n h.bi ezr erz x u7 d s m o c3 j;exact p16 Q2 8 b7 ut y7 n h.bi ezr erz x u7 d u6 s m o c8 j
        ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨b5,c3⟩|⟨b5,c3,c8⟩;exact p16 Q2 9 c5 b2 d v6 u7 n h.bi erz x l ut s m o c3 j;exact p16 Q2 10 b2 d v6 u7 n h.bi erz x l ut c5 s m o c8 j
        ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨b5,c3⟩|⟨b5,c3,c8⟩;exact p16 Q2 11 b2 x d re u7 n h.bi erz u6 l ut s m o c3 j;exact p16 Q2 12 x d re u7 n h.bi erz u6 l ut b2 s m o c8 j
        ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
         try simp only[JSpec72,dSpec] at jetCostZ
         rcases jetCostZ with ⟨b5,c3⟩|⟨b5,c3,c8⟩;exact p16 Q2 13 b2 x v6 u7 n h.bi erz u6 l ut s m o d c3 j;exact p16 Q2 14 x v6 u7 n h.bi erz u6 l ut b2 s m o d c8 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨b2,b7⟩|⟨b2,b7,c7⟩;exact p16 Q2 15 erz x a6 n h.bi re v4 l ut c5 s m b6 u6 b7 j;exact p16 Q2 16 erz x a6 n h.bi re v4 l ut c5 s m b6 u6 c7 j
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a6
       have mixZ:=pickZero73_1 (by decide) j mix
       try simp only[TSpec62,psiSpec] at mixZ
       rcases mixZ with ⟨a9,o⟩|⟨a9,o,b6⟩
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨b2,b7⟩|⟨b2,b7,c7⟩;exact p16 Q2 17 c5 erz ez x n h.bi vr av l ut s m o t b7 j;exact p16 Q2 18 erz ez x n h.bi vr av l ut c5 s m o t c7 j
       ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨b2,b7⟩|⟨b2,b7,c7⟩;exact p16 Q2 19 erz ez x n h.bi vr av l ut c5 s m b6 t b7 j;exact p16 Q2 20 erz ez x n h.bi vr av l ut c5 s m b6 t c7 j
   ·rcases h.cash67 with y|⟨y,a4⟩
    ·exact vd1 Q6 0 l y
    ·have mixZ:=pickZero73_1 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩|⟨a3,a8,b9⟩
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩|⟨a6,t,c0⟩;exact p17 Q3 0 w4 v6 u7 ur h.oddLimit n h.bi erz a4 d av s m a8 yn t j;exact p17 Q3 1 v6 u7 ur h.oddLimit n h.bi erz a4 d av w4 s m a8 yn c0 j
     ·have jetCostZ:=pickZero73_1 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩|⟨a6,t,c0⟩;exact p17 Q3 2 v6 u7 ur h.oddLimit n h.bi erz a4 d av w4 s m b9 yn t j;exact p17 Q3 3 v6 u7 ur h.oddLimit n h.bi erz a4 d av w4 s m b9 yn c0 j
  ·rcases h.noGPay with l|⟨l,b4⟩|l
   ·exact vd8 Qa 1 h.so v6 y7 az l h.b0 d h.q.hv.2 j
   ·rcases h.cash67 with y|⟨y,a4⟩
    ·exact vd1 Q6 0 l y
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p17 Q3 4 w4 v6 u7 ur h.oddLimit n h.bi erz a4 d av s m a8 yn t j
   ·rcases h.zeros60 with ⟨y,a4⟩|⟨y,a4⟩|⟨y,a4,b3,c1⟩|⟨y,a4,b3,c1⟩|⟨y,a4,b3,c1⟩|⟨y,a4,b3,c1⟩|⟨y,a4,b3,c1⟩
    ·rcases h.cash67 with a3|⟨a3,a8⟩
     ·exact vd1 Q6 0 y a3
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,t⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩
       ·exact p16 Q2 21 l v6 ur av n h.bi a8 erz ezr u7 s m t d o j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p16 Q2 22 l u6 ez ezr v4 n h.bi a4 y4 un s m a8 x t j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p16 Q2 23 c1 erz d u7 n h.bi v6 x y ut s m a8 u6 t j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p16 Q2 24 c1 ezr d erz n h.bi x v4 y4 un s m a8 u6 t j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p16 Q2 25 c1 y x re erz n h.bi b3 d ut s m a8 t j
    ·have mixZ:=pickZero73_2 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p16 Q2 26 c1 l ez x n h.bi ezr v4 y4 un s m a8 u6 t j
    ·rcases h.vCases with a3|⟨a3,a8,b9,c5,e9,g0⟩
     ·have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,t⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩
       ·exact p16 Q2 27 c1 erz x a3 n h.bi re v4 y ut s m t u6 o j
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a3
      have mixZ:=pickZero73_2 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,t⟩
      ·have jetCostZ:=pickZero73_2 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩
       ·exact p16 Q2 28 c1 erz ez x n h.bi vr av y ut s m t a8 o j
  ·rcases h.noGPay with l|⟨l,b4⟩|l
   ·exact vd8 Qa 2 h.so v6 y7 az l h.b0 d h.q.hv.2 j
   ·rcases h.cash67 with y|⟨y,a4⟩
    ·exact vd1 Q6 0 l y
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p17 Q3 5 w4 v6 u7 ur h.oddLimit n h.bi erz a4 d av s m a8 yn t j
   ·rcases h.zeros60 with ⟨y,a4⟩|⟨y,a4⟩|⟨y,a4,b3,c1⟩|⟨y,a4,b3,c1⟩|⟨y,a4,b3,c1⟩|⟨y,a4,b3,c1⟩|⟨y,a4,b3,c1⟩
    ·rcases h.cash67 with a3|⟨a3,a8⟩
     ·exact vd1 Q6 0 y a3
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,t⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩
       ·exact p16 Q2 29 l v6 ezr ur d n h.bi a8 erz u7 av s m t o j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p16 Q2 30 l u6 ez ezr v4 n h.bi a4 y4 un s m a8 x t j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p16 Q2 31 c1 erz d u7 n h.bi v6 x y ut s m a8 u6 t j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p16 Q5 0 c1 ezr d erz n h.bi x v4 y4 un s m a8 u6 t j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p16 Q5 1 c1 y x re erz n h.bi b3 d ut s m a8 t j
    ·have mixZ:=pickZero73_3 (by decide) j mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨a3,a8⟩
     ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t⟩
      ·exact p16 Q5 2 c1 l ez x n h.bi ezr v4 y4 un s m a8 u6 t j
    ·rcases h.vCases with a3|⟨a3,a8,b9,c5,e9,g0⟩
     ·have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,t⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩
       ·exact p16 Q5 3 c1 erz x a3 n h.bi re v4 y ut s m t u6 o j
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv a3
      have mixZ:=pickZero73_3 (by decide) j mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨a6,t⟩
      ·have jetCostZ:=pickZero73_3 (by decide) j jetCost
       try simp only[JSpec72,dSpec] at jetCostZ
       rcases jetCostZ with ⟨a9,o⟩
       ·exact p16 Q5 4 c1 erz ez x n h.bi vr av y ut s m t a8 o j
  ·have mixZ:=pickZero73_4 (by decide) j mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨l,b4,c2⟩|⟨l,b4,c2⟩|⟨l,b4⟩
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨y,a4,b3⟩|⟨y,a4,b3⟩|⟨y,a4⟩;exact p15 Q7 4 ez kwz n h.bi x uk y6 uv ut s m c2 kz b3 j;exact p15 Q7 5 ez kwz n h.bi x uk y6 uv ut s m c2 kz b3 j;exact vd3 Q0 2 l y
   ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨y,a4,b3⟩|⟨y,a4,b3⟩|⟨y,a4⟩;exact p15 Q7 6 ez kwz n h.bi x uk y6 uv ut s m c2 kz b3 j;exact p15 Q7 7 ez kwz n h.bi x uk y6 uv ut s m c2 kz b3 j;exact vd3 Q0 2 l y
   ·rcases h.vCases with y|⟨y,a4,b3,c1,d3,e5⟩
    ·rcases cashZ with a3|a3|⟨a3,a8⟩|⟨a3,a8⟩|a3
     ·rcases splitGap53 h.q.hp (by decide) (31) with a6|a6
      ·exact vd6 Qb 0 kwz a6 d ez l
      ·rcases splitMultiple53 hb0 (by decide) (-3) with a9|a9
       ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
        try simp only[JSpec72,dSpec] at jetCostZ
        rcases jetCostZ with ⟨b2,b7,c7⟩|⟨b2,b7,c7⟩|⟨b2,b7⟩;exact vd3 Q0 3 b2 a9;exact vd3 Q0 3 b2 a9;exact p15 Q7 8 h.q.hK v4 kwz ut n h.bi uk y6 y x s m b4 b7 a9
       ·rcases h.uCases with b2|⟨b2,b7,c7,d9,e6⟩
        ·rcases h.zeros60 with ⟨b5,c3⟩|⟨b5,c3⟩|⟨b5,c3,c8,d7⟩|⟨b5,c3,c8,d7⟩|⟨b5,c3,c8,d7⟩|⟨b5,c3,c8,d7⟩|⟨b5,c3,c8,d7⟩
         ·rcases splitGap53 h.modT (by decide) (0) with b8|b8
          ·exact vd2 Q9 0 b5 b2 b8
          ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨c6,d2,e2⟩|⟨c6,d2,e2⟩|⟨c6,d2⟩;exact vd3 Q0 2 c6 l;exact vd3 Q0 2 c6 l;exact p15 Q7 9 b8 b2 a6 y n h.b0 h.so x y6 s m b4 v4 d2 a9
         ·rcases splitGap53 (remAeps73 a) (by decide) (0) with b8|b8
          ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨c6,d2,e2⟩|⟨c6,d2,e2⟩|⟨c6,d2⟩;exact vd3 Q0 2 c6 l;exact vd3 Q0 2 c6 l;exact p17 Q3 6 b2 ay a6 y n h.b0 h.so x y6 c3 ut s m b4 b8 d2 a9
          ·rcases step53 k (0) with c6|c6
           ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
            try simp only[JSpec72,dSpec] at jetCostZ
            rcases jetCostZ with ⟨c9,e0,e7⟩|⟨c9,e0,e7⟩|⟨c9,e0⟩;exact vd3 Q0 2 c9 l;exact vd3 Q0 2 c9 l;exact p15 Q7 10 h.so c6 n h.b0 a6 ez y6 b2 ut d s m b4 e0 a9
           ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
            try simp only[JSpec72,dSpec] at jetCostZ
            rcases jetCostZ with ⟨c9,e0,e7⟩|⟨c9,e0,e7⟩|⟨c9,e0⟩;exact vd3 Q0 2 c9 l;exact vd3 Q0 2 c9 l;exact p15 Q7 11 y ez a6 n h.bi c6 y6 b2 ut x s m b4 e0
         ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨b8,d0,d4⟩|⟨b8,d0,d4⟩|⟨b8,d0⟩;exact vd3 Q0 2 b8 l;exact vd3 Q0 2 b8 l;exact p16 Q5 5 ez x h.so c3 n h.b0 c8 w4 b2 ut v4 s m b4 d0 l
         ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨b8,d0,d4⟩|⟨b8,d0,d4⟩|⟨b8,d0⟩;exact vd3 Q0 2 b8 l;exact vd3 Q0 2 b8 l;exact p16 Q5 6 d7 ez h.so c3 n h.b0 c8 b2 ut x s m b4 v4 d0 l
         ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨b8,d0,d4⟩|⟨b8,d0,d4⟩|⟨b8,d0⟩;exact vd3 Q0 2 b8 l;exact vd3 Q0 2 b8 l;exact p16 Q5 5 ez x h.so c3 n h.b0 c8 w4 b2 ut v4 s m b4 d0 l
         ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨b8,d0,d4⟩|⟨b8,d0,d4⟩|⟨b8,d0⟩;exact vd3 Q0 2 b8 l;exact vd3 Q0 2 b8 l;exact p16 Q5 7 x y h.so c3 n h.b0 d7 c8 b2 ut s m b4 v4 d0 l
         ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
          try simp only[JSpec72,dSpec] at jetCostZ
          rcases jetCostZ with ⟨b8,d0,d4⟩|⟨b8,d0,d4⟩|⟨b8,d0⟩;exact vd3 Q0 2 b8 l;exact vd3 Q0 2 b8 l;exact p16 Q5 8 v4 ez h.so c3 n h.b0 d7 c8 b2 ut s m b4 x d0 l
        ·rcases h.fix with b5|⟨b5,c3,c8⟩
         ·exact vd1 Q6 0 b7 b5
         ·rcases h.cash67 with b8|⟨b8,d0⟩
          ·exact vd1 Q6 0 b7 b8
          ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
           try simp only[JSpec72,dSpec] at jetCostZ
           rcases jetCostZ with ⟨c6,d2,e2⟩|⟨c6,d2,e2⟩|⟨c6,d2⟩;exact vd3 Q0 2 c6 l;exact vd3 Q0 2 c6 l;exact p16 Q5 9 v4 d0 a6 x n h.bi e6 y6 av y um s m b4 d2 l
     ·have jetCostZ:=pickZero73_4 (by decide) j jetCost
      try simp only[JSpec72,dSpec] at jetCostZ
      rcases jetCostZ with ⟨a6,t,c0⟩|⟨a6,t,c0⟩|⟨a6,t⟩;exact vd3 Q0 4 a6 a3;exact vd3 Q0 4 a6 a3;exact p15 Q7 12 h.q.hK v4 kwz ut n h.bi x uk y6 y s m b4 t a3
     ·exact p15 Q7 13 h.q.hK v4 kwz ut n h.bi x uk y6 y s m b4 l a8
     ·exact vd3 Q0 2 a3 l
     ·exact vd3 Q0 5 a3 l
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
     have jetCostZ:=pickZero73_4 (by decide) j jetCost
     try simp only[JSpec72,dSpec] at jetCostZ
     rcases jetCostZ with ⟨a3,a8,b9⟩|⟨a3,a8,b9⟩|⟨a3,a8⟩;exact vd3 Q0 2 a3 l;exact vd3 Q0 2 a3 l;exact p15 Q7 14 ut ez kwz x n h.bi kz y6 uv s m b4 y a8 l
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o:=h.q.hi
  have d:=h.q.hL
  have u0:=h.q.hc
  have u3:=h.pay.pos
  have u4:=h.q.he.1
  have u5:=h.pay.pole.1
  have u6:=h.pay.floor
  have u7:=h.q.he.2
  have u8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m,y⟩|⟨m,y⟩|⟨m,y,d5⟩|⟨m,y,d5⟩|⟨m,y⟩;rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact p16 Q5 10 o n ie u7 u0 h.bi uk u3 ut d y l h.q.hK jetCost hg;exact p16 Q5 11 h.so j ie o u0 h.b0 n u3 uv ut d y x u4 jetCost hg;exact vd3 Q0 6 m j;exact vd3 Q0 7 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact p17 Q3 7 m n u4 h.so h.q.ha u0 h.b0 o av u3 u8 ut d y l jetCost hg;exact p17 Q3 8 h.so m u8 u4 o u0 h.b0 av n u3 u5 un d y x jetCost hg;exact vd3 Q0 6 m j;exact vd3 Q0 7 m j;rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 8 m j;exact p16 Q5 12 h.so m o u0 h.b0 ie n u3 uv ut d y x u4 jetCost hg;exact vd3 Q0 9 m j;exact vd3 Q0 10 m j;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 8 m j;exact p17 Q3 9 h.so m u8 u4 o u0 h.b0 av n u3 u5 un d y x jetCost hg;exact vd3 Q0 9 m j;exact vd3 Q0 10 m j;rcases hf with n|n;rcases id hp with j|⟨j,l⟩|j;exact vd3 Q0 11 j m;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b9⟩|⟨s,t,b9⟩|⟨s,t⟩;exact vd3 Q0 12 s m;exact vd3 Q0 11 t m;exact p16 Q5 13 u3 h.so n ie o u0 h.b0 hg uv ut l d5 b9 u4 jetCost m;exact vd3 Q0 13 j s;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b9⟩|⟨s,t,b9⟩|⟨s,t⟩;exact vd3 Q0 7 s j;exact vd3 Q0 14 t j;exact vd3 Q0 13 s j;exact p16 Q5 14 u3 h.so n ie o u0 h.b0 hg uv ut d d5 t u4 jetCost j;rcases id hp with j|⟨j,l⟩|j;exact vd3 Q0 11 j m;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b9⟩|⟨s,t,b9⟩|⟨s,t⟩;exact vd3 Q0 12 s m;exact vd3 Q0 11 t m;exact p17 Q3 10 u3 h.so n av u8 o u0 h.b0 u4 hg u5 un l d5 b9 jetCost j;exact vd3 Q0 13 j s;rcases costs53 mix hp with ⟨s,t⟩|⟨s,t,b9⟩|⟨s,t,b9⟩|⟨s,t⟩;exact vd3 Q0 7 s j;exact vd3 Q0 14 t j;exact vd3 Q0 13 s j;exact p17 Q3 11 u6 n av ie o hw h.bi her cm u7 u5 un d d5 t jetCost j;rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 15 j m;exact vd3 Q0 16 l m;exact vd3 Q0 17 j m;exact p17 Q3 12 hw u6 ie av o u0 h.bi n hg h.q.hv.2 uv ut d d5 l jetCost m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 15 j m;exact vd3 Q0 16 l m;exact vd3 Q0 17 j m;exact p17 Q3 13 u6 n av ie her u7 h.bi hw cm o u5 un d d5 l jetCost m;rcases hf with n|n;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 18 j m;exact vd3 Q0 19 l m;exact vd3 Q0 20 j m;exact p17 Q3 14 hw u6 ie av o u0 h.bi n hg h.q.hv.2 uv ut d y l jetCost m;rcases costs53 mix hp with ⟨j,l⟩|⟨j,l,x⟩|⟨j,l,x⟩|⟨j,l⟩;exact vd3 Q0 18 j m;exact vd3 Q0 19 l m;exact vd3 Q0 20 j m;exact p17 Q3 15 m u6 ie u5 hw her u7 h.bi av cm n o un d y l jetCost
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.he.1
  have x:=h.q.hi
  have o:=h.pay.pos
  have u3:=h.q.hv.1
  have u5:=h.q.ha
  have u6:=h.pay.pole.1
  have v2:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a7⟩:=mixCell
     obtain ⟨a9,d⟩:=jetCell
     exact p18 Qc 0 hk s h.so u5 j v2 h.b0 u3 x o av ut wax0 wax1 a7 lmu hg d
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a9,d⟩:=mixCell
      obtain ⟨b2,b7⟩:=jetCell
      exact p17 Q3 16 h.so hk x j v2 h.b0 ie o uv ut wax0 wax1 d lmu s hg b7
     ·have l:=j
      have m:=j
      obtain ⟨a9,d⟩:=mixCell
      obtain ⟨b2,b7⟩:=jetCell
      exact vd2 Q9 1 b2 a4 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a7,c0,d8⟩:=mixCell
     obtain ⟨a9,d,b6,d1⟩:=jetCell
     exact p18 Qc 1 hk s h.so u5 v2 h.b0 u3 x o av ut wax3 wax0 d1 d8 l hg wax1
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a9,d,b6,d1⟩:=mixCell
      obtain ⟨b2,b7,c7,d9⟩:=jetCell
      exact p17 Q3 17 h.so hk x v2 h.b0 ie o uv ut wax3 wax0 d9 d1 m s hg wax1
     ·have l:=j
      have m:=j
      obtain ⟨a9,d,b6,d1⟩:=mixCell
      obtain ⟨b2,b7,c7,d9⟩:=jetCell
      exact vd2 Q9 2 a4 b2 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a7,c0,d8⟩:=mixCell
     obtain ⟨a9,d,b6,d1⟩:=jetCell
     exact p18 Qc 2 hk s h.so u5 wax0 v2 h.b0 u3 x o av ut d1 j d8 lmu hg wax3
    ·rcases nearDiv53 nuq with n|⟨n,a4⟩
     ·have l:=j
      have m:=j
      obtain ⟨a9,d,b6,d1⟩:=mixCell
      obtain ⟨b2,b7,c7,d9⟩:=jetCell
      exact p17 Q3 18 h.so hk x wax0 v2 h.b0 ie o uv ut d9 j d1 lmu s hg wax3
     ·have l:=j
      have m:=j
      obtain ⟨a9,d,b6,d1⟩:=mixCell
      obtain ⟨b2,b7,c7,d9⟩:=jetCell
      exact vd2 Q9 3 a4 b2 hg
   ·rcases nu with j|j
    ·have n:=j
     have l:=j
     obtain ⟨m,a7,c0⟩:=mixCell
     obtain ⟨a9,d,b6⟩:=jetCell
     exact p18 Qc 3 hk s h.so ie j g0x0 h.b0 u6 x o av ut h.q.hr b6 c0 lmu cm wax2
    ·have n:=j
     have l:=j
     obtain ⟨m,a7,c0⟩:=mixCell
     obtain ⟨a9,d,b6⟩:=jetCell
     exact p16 Q5 15 h.so hk x g0x0 h.b0 s h.q.hs o ur ut b6 c0 wax0 rv cm wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with j|j;rcases nu2 with n|n;rcases nu with l|l;exact p20 Q8 0 hk s h.so u5 j x h.b0 u3 cm o av ut y2 y hL lmu3 l y3 n g0x0;exact p20 Q8 1 cm hk l s j h.so h.b0 u6 u3 x u5 y o lmu3 lmu y2 av y3 n g0x0;rcases nu with l|l;exact p20 Q8 2 cm hk n s j h.so h.b0 u6 un x ie y2 o lmu3 h.q.hr y av y3 l g0x0;exact p20 Q8 3 cm hk n s j h.so h.b0 u6 ut x ie y2 o h.q.hr y l av y3 lmu3 g0x0;rcases nearDiv53 nuq3 with n|⟨n,a4⟩;rcases nu2 with l|l;rcases nu with m|m;exact p20 Q8 4 cm hk j s l h.so h.b0 x u3 u6 u5 o lmu2 y y2 m av y3 lmu3 g0x0;exact p20 Q8 5 cm hk j s l h.so h.b0 u6 u3 x u5 y o lmu2 lmu3 y2 av y3 m g0x0;rcases nu with m|m;exact p20 Q8 6 cm hk j s m h.so h.b0 u6 un x ie y2 o lmu n y av y3 l g0x0;exact p19 Qe 0 h.so hk x j ie h.b0 cm o uv ut y2 n y lmu3 m s y3 l g0x0;rcases nu2 with l|l;rcases nu with m|m;exact p20 Q8 7 n s lmu2 u5 l x h.b0 u3 cm o av ut h.so y y2 m y3 hk g0x0;exact p20 Q8 8 cm n m s l h.so h.b0 u6 lmu2 x u5 u3 o y y2 av y3 hk g0x0;rcases nu with m|m;exact p20 Q8 9 cm h.q.hr l s m h.so h.b0 u6 lmu x ie un o y y2 av y3 hk g0x0;exact p19 Qe 1 h.so n x u3 h.b0 s cm o ut hk y2 rv y m ur y3 l g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have o:=h.q.hv.1
  have d:=h.q.hi
  have u1:=h.q.he.1
  have u2:=h.q.hL
  have u8:=h.pay.pos
  have v4:=high.w2
  have v6:=h.q.ha
  have v9:=h.q.hc
  have y4:=h.pay.floor
  have y6:=h.q.hv.2
  have y8:=h.q.he.2
  have w3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact vd8 Qa 3 hw m h.b0 y6 o h.so v6 wax0 hg
   ·exact vd8 Qa 4 o v6 y6 wax0 h.b0 hw h.so m hg
   ·obtain ⟨j,s,c2⟩:=mixCell
    obtain ⟨n,l,b3⟩:=jetCell
    exact p17 Q3 19 hw o ut av ie h.so v9 h.b0 v6 hg m u8 wax1 wax2 c2 b3 wax0
   ·obtain ⟨j,s⟩:=jetCell
    obtain ⟨n,l⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with t|t;rcases step53 k (69) with x|x;exact vd8 Qa 5 x m y6 o v6 h.so h.b0 hg wax0;rcases step53 i (0) with a9|a9;exact vd9 Qd 0 a9 m la o v6 h.b0 y8 hg t wax0;exact p17 Q3 20 ie m la v6 a9 v9 x y6 hg u8 av ut u2 wax1 l wax0 s;rcases h.uCases with x|⟨x,a7,c0,d8,e4⟩;rcases h.highCash64 high with ⟨a9,b1⟩|a9|⟨a9,b1,b6,d1⟩|⟨a9,b1,b6,d1⟩;rcases splitGap53 h.modT (by decide) (0) with b2|b2;exact vd2 Q9 0 a9 x b2;rcases step53 k (70) with b5|b5;exact p16 Q5 16 x b2 b5 t g0x0 cm h.so o u8 h.b0 u2 wax1 l ie wax0 s;exact p16 Q5 17 b5 t h.so h.b0 d x g0x0 b2 u8 cm u2 wax1 l ie wax0 s;exact p17 Q3 21 t m d a9 g0x0 h.bi wax0 u8 ie u1 ut u2 wax1 l x cm s;exact p17 Q3 22 wax0 b1 h.so ie v9 h.b0 m hg u8 d ut u2 wax1 l u1 x s;exact vd9 Qd 1 y6 m h.so y8 hw h.b0 b6 hg o wax0;exact p17 Q3 23 hg h.so m c0 uv v9 h.b0 wax0 u1 d a7 o u2 wax1 l u8 s
   ·obtain ⟨j,s,c2,c4⟩:=jetCell
    obtain ⟨n,l,b3,c1⟩:=mixCell
    exact p17 Q3 24 h.b0 m h.so u1 d v9 o u8 c4 av w3 un wax1 wax3 c1 hg wax0
   ·obtain ⟨j,s,c2⟩:=mixCell
    obtain ⟨n,l,b3⟩:=jetCell
    rcases step53 r (89) with t|t;exact p17 Q3 25 o h.so t v6 m v9 h.b0 u8 hg ie av ut u2 wax2 c2 b3 wax0;rcases h.uCases with x|⟨x,a7,c0,d8,e4⟩;rcases h.vCases with a9|⟨a9,b1,b6,d1,g1,g2⟩;rcases step53 k (83) with b2|b2;rcases step53 e (0) with b5|b5;exact vd7 Qf 0 b5 h.b0 ie t o b2 h.so wax0;exact p16 Q5 18 b5 u8 o b2 g0x0 h.b0 cm t h.so x ut u2 wax2 c2 b3 wax0;exact p16 Q5 19 u1 d t x g0x0 h.bi a9 cm u8 b2 ut u2 wax2 c2 b3 wax0;exact p17 Q3 26 ie m d h.so b1 u8 v9 a9 h.b0 hg x ut u2 wax2 c2 b3 wax0;exact p17 Q3 27 d m h.so c0 uv v9 u1 hg h.b0 a7 o u2 wax2 c2 u8 b3 wax0
   ·rcases h.mains60 high with ⟨j,s⟩|⟨j,s,c2,c4⟩|⟨j,s,c2,c4⟩|⟨j,s,c2,c4,d6⟩|⟨j,s,c2,c4,d6⟩
    ·rcases h.cash67 with n|⟨n,l⟩
     ·exact vd1 Q6 0 j n
     ·obtain ⟨t,a8,b9,_⟩:=mixCell
      obtain ⟨x,a7,c0,_⟩:=jetCell
      rcases splitGap53 h.q.hp (by decide) (42) with a9|a9;exact p17 Q3 28 o v6 y8 v4 lm v9 h.bi y4 l y6 a9 av wax1 wax2 b9 c0 wax0;rcases h.vCases with b2|⟨b2,b7,c7,d9,e6,g3⟩;rcases h.uCases with b5|⟨b5,c3,c8,d7,g4⟩;rcases splitGap53 h.modT (by decide) (42) with b8|b8;rcases step53 k (106) with c6|c6;exact p17 Q3 29 o cm m c6 ie a9 g0x0 h.bi lm l b8 b5 wax1 wax2 b9 c0 wax0;exact p17 Q3 30 b8 d u1 wax0 cm m g0x0 h.bi b2 l c6 b5 wax1 wax2 b9 a9 c0;rcases step53 k (106) with c6|c6;exact p17 Q3 31 o a9 c6 cm lm g0x0 h.bi ie l b5 y4 wax1 wax2 b9 m c0 wax0;rcases step53 T (174) with c9|c9;rcases splitGap53 h.modT (by decide) (43) with e1|e1;exact p17 Q4 0 c6 e1 cm u1 a9 b2 g0x0 h.bi m l b5 wax1 wax2 b9 d c0 wax0;exact vd2 Q9 4 c9 e1 un;rcases splitGap53 h.modT (by decide) (43) with e1|e1;exact vd2 Q9 5 b5 e1 c9;exact p17 Q4 1 c6 b5 cm a9 u1 d g0x0 h.bi b2 y4 e1 wax1 wax2 b9 m c0 wax0;rcases splitGap53 h.q.hp (by decide) (43) with b8|b8;rcases step53 T (180) with c6|c6;rcases splitGap53 h.modT (by decide) (44) with c9|c9;exact p17 Q4 2 m cm c8 ie b8 g0x0 h.bi c9 l lm um wax1 wax2 b9 b2 c0 wax0;exact vd2 Q9 6 c9 b5 c6;rcases step53 r (86) with c9|c9;exact vd6 Qb 1 o ie lm c8 hg a9 c9;exact p17 Q4 3 c9 m cm b8 c6 lm g0x0 h.bi l b2 y4 wax1 wax2 b9 uv c0 wax0;exact p17 Q4 4 y4 cm m high.w5 d g0x0 h.bi ie l u1 um wax1 wax2 b9 b8 c0 wax0;exact vd1 Q6 1 e6 j
    ·obtain ⟨n,l,b3,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (42) with t|t
     ·rcases step53 p (373) with x|x
      ·exact vd9 Qd 2 c4 o y6 s x m g0x0 y8 t wax0
      ·obtain ⟨a9,b1,b6,_⟩:=jetCell
       exact p17 Q4 5 av c2 t v6 m v9 h.bi hg x y6 w3 o wax1 wax2 b3 b6 wax0
     ·rcases h.vCases with x|⟨x,a7,c0,d8,e4,e8⟩
      ·rcases step53 p (399) with a9|a9
       ·obtain ⟨b2,b7,c7,_⟩:=jetCell
        exact p17 Q4 6 c4 m x a9 ie g0x0 h.bi s cm j ut wax1 wax2 b3 t c7 wax0
       ·obtain ⟨b2,b7,c7,_⟩:=jetCell
        exact p17 Q4 7 m u1 x t g0x0 h.bi cm a9 d j ut wax1 wax2 b3 s c7 wax0
      ·obtain ⟨a9,b1,b6,_⟩:=jetCell
       exact p17 Q4 8 c4 m v4 x d g0x0 h.bi ie cm uv ut wax1 wax2 b3 a7 b6 wax0
    ·rcases h.vCases with n|⟨n,l,b3,c1,d3,e5⟩
     ·obtain ⟨t,a8,b9,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (42) with x|x
      ·exact vd6 Qb 2 hg lm n y8 s v6 x
      ·obtain ⟨a9,b1,b6,_⟩:=jetCell
       exact p17 Q4 9 c4 m x d g0x0 h.bi cm s n j ut wax1 wax2 b9 lm b6 wax0
     ·exact vd6 Qb 3 d c2 v4 y8 n l
    ·obtain ⟨n,l,b3,_⟩:=mixCell
     obtain ⟨t,a8,b9,_⟩:=jetCell
     exact p17 Q4 10 c4 o cm m lm s g0x0 h.bi u1 j ut wax1 wax2 b3 ie b9 wax0
    ·obtain ⟨n,l,b3,_⟩:=mixCell
     obtain ⟨t,a8,b9,_⟩:=jetCell
     exact p17 Q4 11 c4 u1 o s m g0x0 h.bi cm lm j ut wax1 wax2 b3 ie b9 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,s⟩|⟨j,s,c2,c4⟩|⟨j,s,c2,c4⟩|⟨j,s,c2,c4,d6⟩|⟨j,s,c2,c4,d6⟩
     ·rcases h.cash67 with n|⟨n,l⟩
      ·exact vd1 Q6 0 j n
      ·obtain ⟨t,a8⟩:=mixCell
       obtain ⟨x,a7⟩:=jetCell
       exact p17 Q4 12 y4 cm m ie d g0x0 h.bi lm l v4 u1 av u2 y7 a8 a7 wax0
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨t,a8⟩:=jetCell
      exact p17 Q4 13 c4 m d o lm u1 g0x0 h.bi cm j ut u2 y7 l v4 a8 wax0
     ·rcases h.vCases with n|⟨n,l,b3,c1,d3,e5⟩
      ·obtain ⟨t,a8⟩:=mixCell
       obtain ⟨x,a7⟩:=jetCell
       exact p17 Q4 14 c4 cm v6 lm g0x0 h.bi d s n j ut u2 y7 a8 m a7 wax0
      ·exact vd6 Qb 3 d c2 v4 y8 n l
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨t,a8⟩:=jetCell
      exact p17 Q4 15 c4 o u1 m lm g0x0 h.bi s cm j ut u2 y7 l ie a8 wax0
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨t,a8⟩:=jetCell
      exact p17 Q4 16 c4 o cm s u1 g0x0 h.bi m lm j ut u2 y7 l ie a8 wax0
    ·rcases h.mains60 high with ⟨j,s⟩|⟨j,s,c2,c4⟩|⟨j,s,c2,c4⟩|⟨j,s,c2,c4,d6⟩|⟨j,s,c2,c4,d6⟩
     ·rcases h.cash67 with n|⟨n,l⟩
      ·exact vd1 Q6 0 j n
      ·obtain ⟨t,a8⟩:=mixCell
       obtain ⟨x,a7⟩:=jetCell
       exact p17 Q4 17 y4 cm u1 ie m g0x0 h.bi d l v4 lm av u2 wax1 a8 a7 ge8
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨t,a8⟩:=jetCell
      exact p17 Q4 18 c4 m o lm u1 g0x0 h.bi cm d v4 j ut u2 wax1 l a8 ge8
     ·rcases h.vCases with n|⟨n,l,b3,c1,d3,e5⟩
      ·obtain ⟨t,a8⟩:=mixCell
       obtain ⟨x,a7⟩:=jetCell
       exact p17 Q4 19 c4 d cm v6 g0x0 h.bi lm s n j ut u2 wax1 a8 m a7 ge8
      ·exact vd6 Qb 4 v4 c2 d y8 n l
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨t,a8⟩:=jetCell
      exact p17 Q4 20 c4 lm u1 m s g0x0 h.bi o cm j ut u2 wax1 l ie a8 ge8
     ·obtain ⟨n,l⟩:=mixCell
      obtain ⟨t,a8⟩:=jetCell
      exact p17 Q4 21 c4 o cm s u1 g0x0 h.bi m lm j ut u2 wax1 l ie a8 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,s⟩|j;exact p17 Q4 22 av m la g0x1 d j h.b0 u1 h.so u8 o ut u2 y y2 y3 g0x0;exact p17 Q4 23 h.so d av g0x1 m u1 h.b0 u8 g0x0 o w3 un s y y2 y3 j;rcases h.mains60 high with ⟨n,l⟩|⟨n,l,b3,c1⟩|⟨n,l,b3,c1⟩|⟨n,l,b3,c1,d3⟩|⟨n,l,b3,c1,d3⟩;rcases h.cash67 with t|⟨t,a8⟩;exact vd1 Q6 0 n t;exact p17 Q4 24 y4 g0x1 v4 ie m g0x0 h.bi lm a8 d u1 av u2 y y2 y3 j;exact p17 Q4 25 c1 u1 d g0x1 lm m o h.bi g0x0 n ut u2 y y2 v4 y3 j;exact p17 Q4 26 c1 g0x1 g0x0 high.w5 v4 d h.bi ie n uv ut u2 y y2 m y3 j;exact p17 Q4 27 c1 lm o m l g0x0 h.bi g0x1 ie u1 n ut u2 y y2 y3 j;exact p17 Q4 28 c1 g0x1 u1 l ie m g0x0 h.bi o lm n ut u2 y y2 y3 j
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,s,c2⟩|j;exact p17 Q4 29 av g0x1 la j d m h.b0 u1 h.so u8 o ut u2 y y2 y3 g0x0;exact p17 Q4 30 u8 g0x1 d av u1 m v4 h.b0 o v6 w3 h.so s y y2 y3 g0x0;exact p17 Q4 31 j g0x0 d lm m ie y4 h.bi u1 cm v4 av ut u2 y y2 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact p17 Qg 0 av m u1 d g0x1 lm h.b0 ie h.so u8 w3 un u2 y y2 y3 g0x0
