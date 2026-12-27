import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.LevelBidsP72
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.LocalPay71ScoreCaseP32x60x828p2r0
import ProximityPrize.SubmissionBinaryLower.PXFirstPart0N71
import ProximityPrize.SubmissionBinaryLower.PXFirstPart1N71
import ProximityPrize.SubmissionBinaryLower.PXFirstPart2N71
import ProximityPrize.SubmissionBinaryLower.PXLastPart0N71
import ProximityPrize.SubmissionBinaryLower.PriceLive2x89q3N70
import ProximityPrize.SubmissionBinaryLower.PriceLive2x151q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofP6463N0
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.PointP6463
import ProximityPrize.SubmissionBinaryLower.LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.LocalP64At128x65
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalP64At64x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteP64y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 27000000
set_option maxRecDepth 7200
open B6407NativePlace
set_option maxHeartbeats 24000000
private theorem activeP64y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have pr0:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr1:=prices ⟨12859256939,9245665531,-23103251726,5220367568,6331263655,-5125566770,-3579860993,809851801,479509526,1880347632,40492591,960,-2962475517,128888015,110939794,194790788,322391017⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p2 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr6:=prices ⟨17575578,17575478,-27278303,4233488,9406263,-13639151,-4438593,0,1366065,18606572,248150,1570668,-3687090,0,25803,187104,503770⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At64x65_1⟩
  norm_num[Line53.total,Line53.offset] at pr6
  have pr7:=prices ⟨851484255,423538807,-73340623,143868408,402054236,-545906645,-133956028,0,34835557,382083002,13405010,24134119,-191439248,50160562,9367859,6821578,22251513⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cost702x95q5⟩
  norm_num[Line53.total,Line53.offset] at pr7
  have pr12:=prices ⟨3256821182,3188639364,-3060792455,793216240,1706799760,-2500000000,-686120407,0,172488307,1741660288,45455045,1500000006000,-791234161,17704855,27729164,54288195,86243154⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PX85mediumx0q0⟩
  norm_num[Line53.total,Line53.offset] at pr12
  have pr13:=prices ⟨18197858,17631811,-16560565,4208066,9475540,5264852,-4210387,0,1308050,50,248947,1570304,-3971663,212862,73859,279253,473086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At64x65_0⟩
  norm_num[Line53.total,Line53.offset] at pr13
  have pr14:=prices ⟨1836658619,1757543800,-1650708149,441769508,922158448,-1363920936,-420823663,0,96446820,10,24814520,159354409,-371224258,27307286,0,20249477,51747305⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At64x65_2⟩
  norm_num[Line53.total,Line53.offset] at pr14
  have pr15:=prices ⟨637784122,333557248,-567979107,87059059,365540575,-125641365,-92254858,0,22370262,5000,13664386,19355254,-179480427,72252109,13049757,0,21214566⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cost702x89q3⟩
  norm_num[Line53.total,Line53.offset] at pr15
  have pr17:=prices ⟨1046053521,344636632,-428701581,204871876,499203123,-704058999,-184621741,0,46488901,531315192,15729169,28317604,-232726524,54667214,9874632,8961198,27725067⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashP64x68paa323b16d4⟩
  norm_num[Line53.total,Line53.offset] at pr17
  have pr33:=prices ⟨802483345,455048475,-115135576,119442856,427444500,-546871355,-119851577,0,30497403,390648797,15379746,27688643,-207864084,470732,13176759,3171287,24274865⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PX213plainx0q3⟩
  norm_num[Line53.total,Line53.offset] at pr33
  have pr35:=prices ⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x337r1⟩
  norm_num[Line53.total,Line53.offset] at pr35
  have payP64cx72Rate:=prices ⟨100600128,100600128,-199699936,23371421,76662627,-99949968,-24196108,0,8760556,153456519,2627840,4775995,-36537324,0,2041006,940556,4271947⟩ payP64cx72
  norm_num[Line53.total,Line53.offset] at payP64cx72Rate
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.short41b,gate.short63,fit65.variation,band.cc,mn,band.cap,band.xx,pr0,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p15,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r4,gate.short41b,gate.short63,fit65.variation,band.cc,mn,band.cap,band.xx,pr0,cut,fee]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.p8,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r6,gate.short41b,fit65.area,fit65.volume,band.cc,mn,band.cap,band.xx,pr0,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.p9,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,gate.short41b,fit65.area,fit65.volume,band.cc,mn,band.cap,band.xx,pr0,cut,fee]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer64 rfl with layer64|layer64|layer64
    ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r6,band.cc,band.cap,band.xx,pr0,pr13,payP64cx72Rate,fee,layer64]
    ·linarith only[b.p8,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,gate.short41b,gate.cross15,fit65.low,band.cc,band.cap,band.xx,pr0,pr1,pr14,pr35,fee,layer64]
    ·linarith only[b.n0,b.n3,b.p8,b.p11,b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r6,band.cc,band.xx,pr0,pr6,pr12,payP64cx72Rate,fee,eqdt,layer64]
   ·rw[max_eq_right cut] at fee
    rcases band.layer64 rfl with layer64|layer64|layer64
    ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p11,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,band.cc,mn,band.cap,band.xx,pr0,pr13,payP64cx72Rate,cut,fee,layer64]
    ·linarith only[b.p9,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,gate.short41b,gate.cross15,fit65.volume,band.cc,mn,band.cap,band.xx,pr0,pr1,pr14,cut,fee,layer64]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p15,b.dn,b.un,b.sn,b.hb,b.ixn,band.cc,mn,band.xx,pr0,pr6,pr12,payP64cx72Rate,cut,fee,eqdt,layer64]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer64 rfl with layer64|layer64|layer64
    ·linarith only[b.n0,b.n3,b.p8,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.cap,band.xx,pr13,pr17,payP64cx72Rate,fee,jn,l1,gd,hbad,bad4,layer64]
    ·linarith only[b.n0,b.n3,b.p8,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,gate.cross15,band.cc,band.cap,band.xx,pr14,pr35,cut,fee,jn,gd,hbad,bad0,bad5,layer64]
    ·rcases band.sharp64 rfl with sharp64|sharp64|sharp64
     ·linarith only[b.n0,b.n3,b.p8,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,pr6,pr7,payP64cx72Rate,fee,jn,l1,gd,hbad,bad4,layer64,sharp64]
     ·linarith only[b.n0,b.p8,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,gate.cross15,fit65.variation,band.cc,band.xx,pr14,pr17,pr35,cut,fee,jn,gd,hbad,bad0,bad5,layer64,sharp64]
     ·linarith only[b.n0,b.n1,b.p8,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,band.cc,band.xx,pr7,pr14,payP64cx72Rate,fee,jn,l1,gd,hbad,bad3,bad4,sharp64]
   ·rw[max_eq_right cut] at fee
    rcases band.layer64 rfl with layer64|layer64|layer64
    ·linarith only[b.n0,b.n3,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,u0,band.cc,mn,band.cap,band.xx,pr0,pr17,payP64cx72Rate,fee,jn,l1,gd,hbad,bad4,layer64]
    ·linarith only[b.n0,b.n3,b.p8,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,gate.cross15,band.cc,mn,band.cap,band.xx,pr14,pr35,fee,jn,gd,hbad,bad0,bad5,layer64]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.dn,b.sn,b.hb,b.hm,u0,band.cc,mn,band.xx,pr7,pr14,pr33,payP64cx72Rate,cut,fee,jn,l1,gd,hbad,bad4,layer64]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,gate.cross15,fit65.range,band.cc,mn,band.cap,band.xx,pr14,pr15,pr17,pr35,fee,hn,ln,l1,gn,hbad]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,gate.cross15,fit65.range,band.cc,mn,band.cap,band.xx,pr14,pr15,pr17,pr35,cut,fee,hn,ln,l1,gn,hbad]

private theorem activeP128y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine:=band.fine (by decide)
  have pr0:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr20:=prices ⟨372644713,246056075,-345031592,82135787,201027874,-283147661,-82362464,0,25787149,566300322,5768224,8617532,-87062418,772414827,1356221,8990647,9111932⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashP128x68pe5fa665aea⟩
  norm_num[Line53.total,Line53.offset] at pr20
  have pr21:=prices ⟨378722316,244029131,-343114028,82596599,198989116,-281569715,-76108316,0,22222850,343122028,5739534,8511145,-92213512,17010103,3184881,7532401,9480464⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashP128x68p071c0ee606⟩
  norm_num[Line53.total,Line53.offset] at pr21
  have pr22:=prices ⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PX143plainx0q3⟩
  norm_num[Line53.total,Line53.offset] at pr22
  have pr36:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr36
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.hb,b.hm,b.ixn,b.r6,gate.short41b,gate.short63,band.cc,mn,band.cap,band.xx,pr0,fine,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.tn,b.un,b.sn,b.ha,b.hb,b.hm,gate.short41b,gate.short63,band.cc,mn,band.cap,band.xx,pr0,fine,cut,fee]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.p8,b.p9,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r6,gate.short41b,fit65.area,band.cc,mn,band.cap,band.xx,pr0,fine,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.p8,b.p9,b.p11,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,gate.short41b,fit65.area,band.cc,mn,band.cap,band.xx,pr0,fine,cut,fee]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.p128 rfl with p128|p128|p128|p128|p128|p128
    ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,gate.cross15,mn,pr0,pr20,pr36,fee,p128]
    ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,gate.cross15,band.xx,pr0,pr20,pr36,fee,p128]
    ·linarith only[b.n1,b.n3,b.p9,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r6,gate.cross15,band.cc,mn,band.xx,pr0,pr20,pr36,fee,p128]
    ·linarith only[b.n1,b.n3,b.p9,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r6,gate.cross15,band.cc,band.xx,pr0,pr20,pr21,pr36,fee,p128]
    ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r6,gate.cross15,band.cc,band.xx,pr0,pr21,pr36,fee,p128]
    ·linarith only[b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r6,gate.short41b,gate.cross15,band.cc,band.xx,pr0,pr22,pr36,fine,fee,p128]
   ·rw[max_eq_right cut] at fee
    rcases band.p128 rfl with p128|p128|p128|p128|p128|p128
    ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,gate.cross15,mn,pr0,pr20,pr36,cut,fee,p128]
    ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,gate.cross15,band.xx,pr0,pr20,pr36,cut,fee,p128]
    ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p11,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,gate.cross15,band.cc,mn,band.xx,pr0,pr20,pr36,cut,fee,p128]
    ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,gate.cross15,band.cc,mn,band.xx,pr0,pr21,pr36,cut,fee,p128]
    ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,gate.cross15,band.cc,band.xx,pr0,pr21,pr36,cut,fee,p128]
    ·linarith only[b.n1,b.p8,b.p9,b.p11,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,gate.short41b,gate.cross15,band.cc,mn,band.xx,pr0,pr22,pr36,fine,cut,fee,p128]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.p128 rfl with p128|p128|p128|p128|p128|p128
    ·linarith only[b.n0,b.n1,b.p8,b.p10,b.p15,b.p16,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.crossFour68,u0,mn,pr20,pr21,pr36,fee,jn,l1,gd,hbad,bad1,bad5,p128]
    ·linarith only[b.n1,b.p8,b.p10,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.crossFour68,u0,band.xx,pr20,pr21,pr36,fee,jn,l1,gd,hbad,bad1,bad5,p128]
    ·linarith only[b.n1,b.p8,b.p10,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.ixn,b.r0,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,pr21,pr36,fee,jn,l1,gd,hbad,bad1,bad5,p128]
    ·linarith only[b.n1,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,pr21,pr36,fee,jn,l1,gd,hbad,bad1,bad5,p128]
    ·linarith only[b.n1,b.p8,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.ixn,b.r6,gate.crossFour68,u0,band.cc,band.xx,pr21,pr22,pr36,fee,jn,l1,gd,hbad,bad1,bad3,p128]
    ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.ixn,b.r6,u0,band.cc,band.xx,pr22,fine,fee,jn,l1,gd,hbad,bad1,bad3,p128]
   ·rw[max_eq_right cut] at fee
    rcases band.p128 rfl with p128|p128|p128|p128|p128|p128
    ·linarith only[b.n0,b.n1,b.p8,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,gate.crossFour68,u0,mn,pr20,pr21,pr36,fee,jn,l1,gd,hbad,bad1,bad5,p128]
    ·linarith only[b.n1,b.p8,b.p15,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r0,gate.crossFour68,u0,band.xx,pr21,pr36,cut,fee,jn,l1,gd,hbad,bad1,bad5,p128]
    ·linarith only[b.n1,b.p8,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,pr21,pr36,fee,jn,l1,gd,hbad,bad1,bad5,p128]
    ·linarith only[b.n1,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,pr21,pr36,fee,jn,l1,gd,hbad,bad1,bad5,p128]
    ·linarith only[b.n1,b.p14,b.p15,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r4,gate.crossFour68,u0,band.cc,band.xx,pr21,pr36,cut,fee,jn,l1,gd,hbad,bad1,bad5,p128]
    ·linarith only[b.n1,b.n3,b.p11,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,u0,band.cc,mn,band.xx,pr22,fine,fee,jn,l1,gd,hbad,bad1,bad3,p128]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,gate.cross15,fit65.high,fit65.area,fit65.range,fit65.variation,band.cc,band.xx,pr36,fine,fee,hn,l1,gn,hbad]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p11,b.p14,b.p15,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,gate.cross15,fit65.high,fit65.area,fit65.range,band.cc,mn,band.cap,band.xx,pr36,cut,fee,hn,l1,gn,gd,hbad]

private theorem activeP256y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine256:=band.fine256 (by decide)
  have pr0:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr1:=prices ⟨12859256939,9245665531,-23103251726,5220367568,6331263655,-5125566770,-3579860993,809851801,479509526,1880347632,40492591,960,-2962475517,128888015,110939794,194790788,322391017⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p2 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr23:=prices ⟨18324967,17589418,-16520460,4260859,9389746,-13650004,-3550398,0,862866,50,248347,1969607,-4526584,1175326,198474,290045,477100⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At256x65_0⟩
  norm_num[Line53.total,Line53.offset] at pr23
  have pr25:=prices ⟨367298678,247839033,-346718336,81532786,203018882,-284535668,-74945220,0,21528051,412606331,5793461,8602435,-95050227,19172518,3380648,7761808,9708035⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashP256x68p0044185d83⟩
  norm_num[Line53.total,Line53.offset] at pr25
  have pr26:=prices ⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PX248plainx0q3⟩
  norm_num[Line53.total,Line53.offset] at pr26
  have pr36:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr36
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p10,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r4,b.r6,gate.short41b,gate.short63,band.cc,mn,band.cap,band.xx,pr0,fine256,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p9,b.p15,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,gate.short41b,gate.short63,band.cc,mn,band.cap,band.xx,pr0,fine256,cut,fee]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,fit65.area,band.cc,mn,band.cap,band.xx,pr0,fine256,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.p8,b.p9,b.p11,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,gate.short41b,fit65.area,band.cc,mn,band.cap,band.xx,pr0,fine256,cut,fee]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.gap,band.cc,band.cap,band.xx,pr0,pr23,pr26,pr36,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,fit65.gap,band.cc,mn,band.cap,band.xx,pr0,pr25,pr26,pr36,cut,fee]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n3,b.p8,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,pr23,pr25,pr26,fine256,fee,jn,l1,gd,hbad,bad3,bad5]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,pr23,pr26,pr36,fine256,fee,jn,l1,gd,hbad,bad1,bad3]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,gate.cross15,fit65.high,fit65.area,fit65.range,band.cc,band.xx,pr1,pr36,fine256,fee,hn,l1,gn,hbad]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p14,b.p15,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,gate.cross15,fit65.high,fit65.area,fit65.range,band.cc,mn,band.cap,band.xx,pr36,cut,fee,hn,l1,gn,hbad]

private theorem activeP512y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine512:=band.fine512 (by decide)
  have pr0:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr1:=prices ⟨12859256939,9245665531,-23103251726,5220367568,6331263655,-5125566770,-3579860993,809851801,479509526,1880347632,40492591,960,-2962475517,128888015,110939794,194790788,322391017⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p2 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr27:=prices ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At512x65_0⟩
  norm_num[Line53.total,Line53.offset] at pr27
  have pr29:=prices ⟨1615291687,1417633487,-1586429013,346573513,947435034,-1293992548,-314124744,0,87405177,5000,28971902,43328664,-459508171,3130431077,19063073,36191002,45781479⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PX176plainx0q3⟩
  norm_num[Line53.total,Line53.offset] at pr29
  have pr36:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr36
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p10,b.p14,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r4,b.r6,gate.short41b,gate.short63,band.cc,mn,band.xx,pr0,fine512,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,gate.short41b,gate.short63,band.cc,mn,band.xx,pr0,fine512,cut,fee]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,fit65.area,band.cc,mn,band.xx,pr0,fine512,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.p9,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,gate.short41b,fit65.area,band.cc,mn,band.xx,pr0,fine512,cut,fee]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.gap,band.cc,mn,band.cap,band.xx,pr0,pr29,pr36,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,fit65.gap,band.cc,mn,band.cap,band.xx,pr0,pr29,pr36,cut,fee]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,pr27,pr29,pr36,fine512,fee,jn,l1,gd,hbad,bad1,bad3]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p9,b.p15,b.dn,b.sn,b.hb,b.hm,b.ixn,gate.crossFour68,u0,band.cc,mn,band.xx,pr27,pr29,pr36,fine512,cut,fee,jn,l1,gd,hbad,bad1,bad3]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,gate.cross15,fit65.high,fit65.area,fit65.range,band.cc,band.xx,pr1,pr36,fine512,fee,hn,l1,gn,hbad]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p14,b.p15,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,gate.cross15,fit65.high,fit65.area,fit65.range,band.cc,mn,band.cap,band.xx,pr36,cut,fee,hn,l1,gn,hbad]

private theorem activeP1024y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine512:=band.fine512 (by decide)
  have pr0:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr1:=prices ⟨12859256939,9245665531,-23103251726,5220367568,6331263655,-5125566770,-3579860993,809851801,479509526,1880347632,40492591,960,-2962475517,128888015,110939794,194790788,322391017⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p2 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr30:=prices ⟨17952226,17713731,-16638065,4236130,9511250,-13746780,-3593074,0,912448,50,250106,1679983,-4554459,1075819,176268,368158,457494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At1024x65_0⟩
  norm_num[Line53.total,Line53.offset] at pr30
  have pr31:=prices ⟨1615002398,1131579059,-1586520287,344122791,949960865,-1294067657,-316103236,0,89797542,5000,28973267,43346964,-458369276,3122079569,18450097,37043138,45574246⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cost702x151q3⟩
  norm_num[Line53.total,Line53.offset] at pr31
  have pr36:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr36
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p14,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,gate.short41b,gate.short63,band.cc,mn,band.xx,pr0,fine512,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,gate.short41b,gate.short63,band.cc,mn,band.xx,pr0,fine512,cut,fee]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,fit65.area,band.cc,mn,band.xx,pr0,fine512,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.p9,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,gate.short41b,fit65.area,band.cc,mn,band.xx,pr0,fine512,cut,fee]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,fit65.gap,band.cc,mn,band.xx,pr30,pr31,pr36,fine512,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,fit65.gap,band.cc,mn,band.xx,pr30,pr31,pr36,fine512,cut,fee]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,pr30,pr31,pr36,fine512,fee,jn,l1,gd,hbad,bad1,bad3]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,b.r6,gate.crossFour68,u0,band.cc,mn,band.xx,pr30,pr31,pr36,fine512,fee,jn,l1,gd,hbad,bad1,bad3]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p8,b.p11,b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.r6,gate.cross15,fit65.high,fit65.area,fit65.range,band.cc,band.xx,pr1,pr36,fine512,fee,hn,l1,gn,hbad]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p14,b.p15,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,gate.cross15,fit65.high,fit65.area,fit65.range,band.cc,mn,band.xx,pr36,fine512,cut,fee,hn,l1,gn,hbad]

private theorem activeP2048y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine2048:=band.fine2048 (by decide)
  have pr0:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr0
  have pr1:=prices ⟨12859256939,9245665531,-23103251726,5220367568,6331263655,-5125566770,-3579860993,809851801,479509526,1880347632,40492591,960,-2962475517,128888015,110939794,194790788,322391017⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p2 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr1
  have pr32:=prices ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At2048x65_0 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr32
  have pr36:=prices ⟨7123476584,3000,-13146019058,2847962015,3891389789,-2049548759,-2042700728,104939785,342562175,120,52469897,200,-1820930699,10,66662932,120275414,199527900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceProofP6463x341r1gen71 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at pr36
  have payP2048wx72Rate:=prices ⟨120000128,20000128,-136999936,3000016,151000032,-148999968,-16226458,7119978,160368828,50000032,7582785,40000032,-78999936,0,5130342,4724798,7552506⟩ payP2048wx72
  norm_num[Line53.total,Line53.offset] at payP2048wx72Rate
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p14,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.hm,b.r6,gate.short41b,gate.short63,band.cc,mn,band.xx,pr0,fine2048,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,gate.short41b,gate.short63,band.cc,mn,band.xx,pr0,fine2048,cut,fee]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,fit65.area,band.cc,mn,band.xx,pr0,fine2048,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.p9,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,gate.short41b,fit65.area,band.cc,mn,band.xx,pr0,fine2048,cut,fee]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,gate.cross3,fit65.width,band.cc,mn,band.xx,pr32,pr36,payP2048wx72Rate,fine2048,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n3,b.p9,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r4,gate.cross3,band.cc,mn,band.xx,pr32,pr36,payP2048wx72Rate,fine2048,cut,fee]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.r6,gate.cross3,u0,band.cc,mn,band.xx,pr0,pr32,pr36,payP2048wx72Rate,fine2048,fee,jn,l1,gd,hbad,bad5]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p15,b.dn,b.sn,b.hb,b.hm,gate.cross3,u0,band.cc,mn,band.xx,pr0,pr32,pr36,payP2048wx72Rate,fine2048,cut,fee,jn,l1,gd,hbad,bad5]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p8,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,gate.cross15,fit65.area,fit65.range,band.cc,mn,band.xx,pr1,pr36,fine2048,fee,hn,l1,gn,hbad]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p14,b.p15,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,gate.cross15,fit65.area,fit65.range,band.cc,mn,band.xx,pr1,pr36,fine2048,cut,fee,hn,l1,gn,hbad]

theorem activeP64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have split:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl
  ·exact activeP64y72 gate fit65 src low crs3 mv u0 ri le w
  ·exact activeP128y72 gate fit65 src low crs3 mv u0 ri le w
  ·exact activeP256y72 gate fit65 src low crs3 mv u0 ri le w
  ·exact activeP512y72 gate fit65 src low crs3 mv u0 ri le w
  ·exact activeP1024y72 gate fit65 src low crs3 mv u0 ri le w
  ·exact activeP2048y72 gate fit65 src low crs3 mv u0 ri le w
