import ProximityPrize.SubmissionBinaryLower.PriceLift85x2
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x20
import ProximityPrize.SubmissionBinaryLower.Rates85ZBundle00
import ProximityPrize.SubmissionBinaryLower.Rates85BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85CompanionHaX65
import ProximityPrize.SubmissionBinaryLower.Rates85EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.Rates85LLBill69
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s4_big_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Rates85LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Rates85LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row15_75231
import ProximityPrize.SubmissionBinaryLower.Rates85PEMoveD48
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreEarly60Part0N71
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.Rates85StableE12863
set_option Elab.async false
set_option linter.all false
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _ha:=0x803600880810054071000801
private def _he:=0x9a87809dc518218f2070087f39a2420318218f20718f5fc6dc1c216470a197094fc45241c1f093b3107007a2eae52600fcce7a0070cd40803fddf4e070c8008d601c1
private def _hj:=0x11eabd0c289190009ede32035e86532d88085f4c88fdc22b662b70880485f9b53720010464e5038908500a8d720242404212d93c11adc1
private def _hw:=0x11a90569dc518218f2070087f39a2420318218f20718f5fc6dc1c216470a197094fc45241c1f093b310700722e20f2600fcce7a0070cd40803fddf4e070c8008d601c0
private def _hE:=0x32aa91e5828e11b2062a38451018611c2175085675e101c34500d8607023b1c6981c011c21700705d418751dc12010c44b3bda1c1
private def _hF:=0x11d8e4280206ff0ae30070c7f853b402026744df760ab3af0801c547638e90080840082206c3070080757eca301c0
private def _hG:=0x2e9441e614476390a1c7b327d096251bbc819815039e1d608601f0c51c016dc82457077c0295583c000eb06c4988
open ProximityPrize.SubmissionBinaryLower.Fj ProximityPrize.SubmissionBinaryLower.Fj.O9
private def aAN:=L 0x1004400
private def aDF:=L 0x4332305071889a0b9e1c311de0251c808ac516d58253c231f870842d8d19d201f308b844700540cd7e52011f68ceec8805f0445628c5c37092ac7a940
private def cqQ:=L _he
private def cNC:=L 0xc495f806144885bb01c42977240606442bad42655d14060c4a570140af758e060086ad2201c127cd06c070100404d1f58060897d6c8d80d6ae1a860b02298140
private def fzZ:=L 0x1a5c341e1c6564f45a608402b7cfe20115ea97f6c800ccda825d2014567294c4801593d168020160412fcc88045f08354f459c8709623d1d15c0
private def nqE:=L _hj
private def nqI:=L 0xd04a2910238446d48159d78460d7e9035d808ec714360a06c30718120105675e1181
private def nqJ:=L 0x1f443461011c21714c2fd1fd76011d8e34d8240d860e604405acebc2500aceba9581
private def na8:=L (iY _ha 29 0x7)
private def na9:=L (iY _ha 28 0xc00000000f)
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open jZ.jY
private abbrev T0(g:ℤ)(z:iW)(d:jA):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem jmz(z:iW)(pay:∀ (d:jA)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->adu .f 16 d E->0<=T0 16 z d+E*z.x23):jXX z:=by change (0:ℚ)<=0;exact le_rfl
theorem cY1(z:iW)(pay:∀ (d:jA),oU .f 16 d->0<=T0 16 z d):bCh z:=by
 have h:=pay ⟨100000000,58804561,-100000000,39280416,43458667,-82707379,-19524145,15852,5219631,-31704,0,100000000,-24231088,0,1837643,2134208,380967⟩ ⟨by decide,by decide,by decide,miE⟩
 dsimp only[bCh,iV,coords,aVz,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem jmA(z:iW)(pay:∀ (d:jA)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->adu .p 16 d E->0<=T0 16 z d+E*z.x23):jXY z:=by change (0:ℚ)<=0;exact le_rfl
theorem dLS(z:iW)(pay:∀ (d:jA),oU .a 32 d->0<=T0 32 z d):c1T z:=by
 have h:=pay ⟨320,0,-896,244,204,-448,-76,160,100,1216,0,-256,-196,48,19,0,8⟩ ⟨by decide,by decide,by decide,lgD⟩
 dsimp only[c1T,iV,coords,bCs,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1/2:ℚ)*h
theorem eKO(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=T0 32 z d):c1U z:=by
 have h:=pay ⟨136,136,-248,65,59,-124,-71,12,18,112,0,-18,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,le0⟩⟩
 dsimp only[c1U,iV,coords,bCt,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem dLT(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 16 d C->0<=T0 16 z d+C*z.mix):c1V z:=by
 have h:=pay ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ (0) ⟨by decide,by decide,by decide,lcq⟩
 dsimp only[c1V,iV,coords,aAl,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem eKP(z:iW)(pay:∀ (d:jA),oU .p 128 d->0<=T0 128 z d):dOy z:=by
 have h:=pay ⟨8192,8192,-19584,4808,4984,-9792,-3384,0,656,19584,0,0,-2226,0,45,268,207⟩ ⟨by decide,by decide,by decide,leT⟩
 dsimp only[dOy,iV,coords,aTv,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem cY2(z:iW)(pay:∀ (d:jA),oU .f 32 d->0<=T0 32 z d):bu7 z:=by
 have h:=pay ⟨7936,7936,-22912,5516,5940,-11456,-2420,0,818,0,0,1760,-3838,0,358,272,53⟩ ⟨by decide,by decide,by decide,lgE⟩
 dsimp only[bu7,iV,coords,aEc,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem cY3(z:iW)(pay:∀ (d:jA),oU .a 128 d->0<=T0 128 z d):dOz z:=by
 have h:=pay ⟨50432,0,-165760,42228,40652,-82880,-8204,0,25250,50432,0,16224,-38632,12120,2083,0,2020⟩ ⟨by decide,by decide,by decide,le2⟩
 dsimp only[dOz,iV,coords,aXO,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1/2:ℚ)*h
theorem eKQ(z:iW)(pay:∀ (d:jA),oU .p 128 d->0<=T0 128 z d):ePE z:=by
 have h:=pay ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩ ⟨by decide,by decide,by decide,leV⟩
 dsimp only[ePE,iV,coords,aNZ,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem eBI(z:iW)(pay:∀ (d:jA),oU .a 128 d->0<=T0 128 z d):c1W z:=by change (0:ℚ)<=0;exact le_rfl
theorem cxr(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 64 d C->0<=T0 64 z d+C*z.mix):bJ0 z:=by
 have h:=pay ⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩ (929) ⟨by decide,by decide,by decide,lfY⟩
 dsimp only[bJ0,iV,coords,aPL,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem bQw(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 128 d C->0<=T0 128 z d+C*z.mix):bJ1 z:=by
 have h:=pay ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ (0) ⟨by decide,by decide,by decide,lf6⟩
 dsimp only[bJ1,iV,coords,aC9,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem bdS(z:iW)(pay:∀ (d:jA),oU .g 128 d->0<=T0 128 z d):aXL z:=by
 have h:=pay ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩ ⟨by decide,by decide,by decide,lf5⟩
 dsimp only[aXL,iV,coords,azy,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1/2:ℚ)*h
theorem dGZ(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 16 d C->0<=T0 16 z d+C*z.mix):beQ z:=by
 have h:=pay ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ (0) ⟨by decide,by decide,by decide,loa⟩
 dsimp only[beQ,iV,coords,aAm,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem bnt(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 16 d C->0<=T0 16 z d+C*z.mix):b5q z:=by
 have h:=pay ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ (259) ⟨by decide,by decide,by decide,lnc⟩
 dsimp only[b5q,iV,coords,av3,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem eBJ(z:iW)(pay:∀ (d:jA),oU .a 128 d->0<=T0 128 z d):cil z:=by
 have h:=pay ⟨102912,102912,-343808,85952,85952,-171904,-16960,0,52475,343808,0,34496,-81754,25188,4696,0,4198⟩ ⟨by decide,by decide,by decide,lgC⟩
 dsimp only[cil,iV,coords,bCv,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem f9x(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 16 d C->0<=T0 16 z d+C*z.mix):ePF z:=by
 have h:=pay ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ (0) ⟨by decide,by decide,by decide,lnf⟩
 dsimp only[ePF,iV,coords,cCG,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem dG0(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 128 d C->0<=T0 128 z d+C*z.mix):cCa z:=by
 have h:=pay ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ (0) ⟨by decide,by decide,by decide,lfi⟩
 dsimp only[cCa,iV,coords,aKh,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem eBK(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 16 d C->0<=T0 16 z d+C*z.mix):cim z:=by
 have h:=pay ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ (2694) ⟨by decide,by decide,by decide,lnd⟩
 dsimp only[cim,iV,coords,aPM,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem dG1(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 16 d C->0<=T0 16 z d+C*z.mix):bSY z:=by
 have h:=pay ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ (2999) ⟨by decide,by decide,by decide,lne⟩
 dsimp only[bSY,iV,coords,ayw,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem f9y(z:iW)(pay:∀ (d:jA),oU .even 1024 d->0<=T0 1024 z d):jX3 z:=by change (0:ℚ)<=0;exact le_rfl
theorem eBL(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 128 d C->0<=T0 128 z d+C*z.mix):cCb z:=by
 have h:=pay ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ (16302) ⟨by decide,by decide,by decide,lfj⟩
 dsimp only[cCb,iV,coords,aI4,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem eBM(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 128 d C->0<=T0 128 z d+C*z.mix):cio z:=by
 have h:=pay ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ (14654) ⟨by decide,by decide,by decide,lfk⟩
 dsimp only[cio,iV,coords,aN0,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem eBN(z:iW)(pay:∀ (d:jA),oU .a 64 d->0<=T0 64 z d):cCc z:=by
 have h:=pay ⟨603776,0,-1910496,496492,458756,-955248,-107284,0,287475,1251776,0,6022437082,-435758,137988,22697,0,22998⟩ ⟨by decide,by decide,by decide,le1⟩
 dsimp only[cCc,iV,coords,beU,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem aUX(z:iW)(pay:∀ (d:jA),oU .g 256 d->0<=T0 256 z d):aFp z:=by
 have h:=pay ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩ ⟨by decide,by decide,by decide,lfm⟩
 dsimp only[aFp,iV,coords,akJ,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem dG2(z:iW)(pay:∀ (d:jA),oU .p 256 d->0<=T0 256 z d):gAW z:=by
 have h:=pay ⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩ ⟨by decide,by decide,by decide,leW⟩
 dsimp only[gAW,iV,coords,aAn,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem a2w(z:iW)(pay:∀ (d:jA),oU .g 256 d->0<=T0 256 z d):aL4 z:=by
 have h:=pay ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩ ⟨by decide,by decide,by decide,lfn⟩
 dsimp only[aL4,iV,coords,amF,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem cxt(z:iW)(pay:∀ (d:jA),oU .p 128 d->0<=T0 128 z d):b5r z:=by
 have h:=pay ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩ ⟨by decide,by decide,by decide,leU⟩
 dsimp only[b5r,iV,coords,aGL,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem ceD(z:iW)(pay:∀ (d:jA),oU .even 1024 d->0<=T0 1024 z d):bau z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(ed8 (P:=1024) (by decide))⟩⟩
 dsimp only[bau,iV,coords,avr,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem i8E(z:iW)(pay:∀ (d:jA),oU .even 2048 d->0<=T0 2048 z d):bau z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(ed8 (P:=2048) (by decide))⟩⟩
 dsimp only[bau,iV,coords,avr,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem eBO(z:iW)(pay:∀ (d:jA),oU .even 256 d->0<=T0 256 z d):bau z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(ed8 (P:=256) (by decide))⟩⟩
 dsimp only[bau,iV,coords,avr,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem eBP(z:iW)(pay:∀ (d:jA),oU .even 512 d->0<=T0 512 z d):bau z:=by
 have h:=pay ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,(ed8 (P:=512) (by decide))⟩⟩
 dsimp only[bau,iV,coords,avr,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem f9z(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 128 d C->0<=T0 128 z d+C*z.mix):jX4 z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9A(z:iW)(pay:∀ (d:jA),oU .p 512 d->0<=T0 512 z d):gAX z:=by
 have h:=pay ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩ ⟨by decide,by decide,by decide,lkd⟩
 dsimp only[gAX,iV,coords,cCH,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem eBQ(z:iW)(pay:∀ (d:jA),oU .f 32 d->0<=T0 32 z d):bSZ z:=by
 have h:=pay ⟨34911842,2456046,-30632811,7186716,8130290,-15316406,-3117082,0,2145535,10779273,0,5000000000,-5490316,20,478639,0,119194⟩ ⟨by decide,by decide,by decide,llE⟩
 dsimp only[bSZ,iV,coords,aTw,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem i8F(z:iW)(pay:∀ (d:jA),oU .a 32 d->0<=T0 32 z d):ePG z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8G(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=T0 64 z d):c1X z:=by change (0:ℚ)<=0;exact le_rfl
theorem aXb(z:iW)(pay:∀ (d:jA),oU .g 64 d->0<=T0 64 z d):a3d z:=by
 have h:=pay ⟨11400971,2506679,-30632811,6922424,8394582,-15316406,-4478297,0,391555,17865810,0,5000000000,-4189957,20,347967,0,310904⟩ ⟨by decide,by decide,by decide,llA⟩
 dsimp only[a3d,iV,coords,aAo,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem eBR(z:iW)(pay:∀ (d:jA),oU .p 64 d->0<=T0 64 z d):dOA z:=by
 have h:=pay ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,lLd⟩
 dsimp only[dOA,iV,coords,bvk,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem eBS(z:iW)(pay:∀ (d:jA),oU .g 128 d->0<=T0 128 z d):gAY z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9B(z:iW)(pay:∀ (d:jA),oU .g 256 d->0<=T0 256 z d):jX5 z:=by change (0:ℚ)<=0;exact le_rfl
theorem dG3(z:iW)(pay:∀ (d:jA),oU .g 512 d->0<=T0 512 z d):gAZ z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(hCx (P:=512) (by decide))⟩
 dsimp only[gAZ,iV,coords,cCJ,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem dG4(z:iW)(pay:∀ (d:jA),oU .g 1024 d->0<=T0 1024 z d):gA0 z:=by
 have h:=pay ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,(hCx (P:=1024) (by decide))⟩
 dsimp only[gA0,iV,coords,cCK,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem cVp(z:iW)(pay:∀ (d:jA),oU .f 32 d->0<=T0 32 z d):cip z:=by
 have h:=pay ⟨10000450,350,-9438278,3809261,3991601,-7800262,-1722341,0,1071348,10200682,0,5000000000,-2760486,20,243760,0,59517⟩ ⟨by decide,by decide,by decide,llD⟩
 dsimp only[cip,iV,coords,aTx,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem bQx(z:iW)(pay:∀ (d:jA),oU .g 32 d->0<=T0 32 z d):beR z:=by
 have h:=pay ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,lK6⟩
 dsimp only[beR,iV,coords,aqW,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem f9C(z:iW)(pay:∀ (d:jA),oU .even 2048 d->0<=T0 2048 z d):jX6 z:=by change (0:ℚ)<=0;exact le_rfl
theorem dG5(z:iW)(pay:∀ (d:jA),oU .g 128 d->0<=T0 128 z d):b5s z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,(meN (P:=128) (by decide))⟩
 dsimp only[b5s,iV,coords,a3k,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem dG6(z:iW)(pay:∀ (d:jA),oU .f 128 d->0<=T0 128 z d):ciq z:=by
 have h:=pay ⟨31253521,15626886,-24569925,5493721,6791841,-12284962,-2111486,0,2125247,50,0,5000000000,-4785072,20,310782,0,118067⟩ ⟨by decide,by decide,by decide,(llx (P:=128) (by decide))⟩
 dsimp only[ciq,iV,coords,baz,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem dG7(z:iW)(pay:∀ (d:jA),oU .a 128 d->0<=T0 128 z d):c1Y z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩ ⟨by decide,by decide,by decide,(meK (P:=128) (by decide))⟩
 dsimp only[c1Y,iV,coords,beV,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem i8H(z:iW)(pay:∀ (d:jA),oU .f 128 d->0<=T0 128 z d):jX7 z:=by change (0:ℚ)<=0;exact le_rfl
theorem bAG(z:iW)(pay:∀ (d:jA),oU .g 32 d->0<=T0 32 z d):bCj z:=by change (0:ℚ)<=0;exact le_rfl
theorem a9v(z:iW)(pay:∀ (d:jA),oU .g 512 d->0<=T0 512 z d):beS z:=by change (0:ℚ)<=0;exact le_rfl
theorem ceE(z:iW)(pay:∀ (d:jA),oU .g 1024 d->0<=T0 1024 z d):bCk z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(hCT (P:=1024) (by decide))⟩
 dsimp only[bCk,iV,coords,aL7,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem cxu(z:iW)(pay:∀ (d:jA),oU .g 2048 d->0<=T0 2048 z d):dOB z:=by
 have h:=pay ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,(hCT (P:=2048) (by decide))⟩
 dsimp only[dOB,iV,coords,beW,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ijE:aeg .psi 32 ⟨15655073,15655073,-14856286,2775433,9416031,-12191323,-1956924,0,155803,10,372689,524758,-5091597,0,547914,0,0⟩ 483343:=mC [(Q 0x8d141408 0x13f41a213e659882486841),(Q 0x8d141408 0x13f41a213e659882486841),B3 2 0 (B7 0 (B2 36 0 (P 0xe040) (Q 0x1f118d0f24944 0x869d72a6340235098a8fa1c0a0c)) (Q 0x5a486664bfe56019f564409c1 0xea8a0a0f149e6b0c41457487044) (B8 0 (P 0xe040) (P 0x1080) (Q 0x2b11dd617bd44 0x50081b0e3b0346854557a0e9506847) (Q 0x4d50422dc12b12dd617bd40 0xe05f29d812142a2ab1b41a58088847) (Q 0xdfc537d8b7512dcc174541 0x2c2101691c8a17159e8a0e) (Q 0x62b4b62dc15b12fac2f7940 0xe05f289063676088d0a8aa834a1847) (Q 0x264edab45c120e22fac2f7940 0xec50a8aaf41d2b1b41a58088847) (Q 0x5cc3e26ae0143a22fac2f7940 0xec50a8aaf41d2b1b41a58088847)) (B2 42 0 (B7 1 (P 0xe080) (P 0x10c0) (B8 0 (P 0xe0c0) (P 0x1100) (Q 0x3a708660726f9616c090d9d81 0xa03223b434c24d0c8aef49a320f) (Q 0x49f2102a0365da6d00 0x768b11101a6126864577a4e9da320f) (Q 0xdfc537d8b75135cc174541 0x2c61016a1caa1b161e9a10) (Q 0x9783d14b501e8048506 0x5f39258869d0c8aef49a020f) (Q 0x10310c75c6e078a717ad4698580 0x1daa1915de931141e58889849) (Q 0x227b0c7cbc2a84e717ad4698580 0x1daa1915de931141e58889849)) (B8 0 (P 0xe100) (P 0x1140) (Q 0x28a08c98745a26038680c2d81 0x501919db2143216a50d8b0f4da3a10) (Q 0x3558419622e3741009d8b5c2605904d196e0c5017a883940 0x646b50e5347420f4e2c50d) (Q 0xdfc537d8b75139cc174541 0x2c81016a9cba1d165ea211) (Q 0x3004506d84158bd225882ca730c726ff5f4c718597b19a9c0 0x5a858ce5341420f4e2c50d) (Q 0x20724c8d28225c97321823ea831c99a12d81c54ab72a4e702a50259d80 0xc8d6a1ca420f4e2c50d) (Q 0x29810cde1e43276703128865d80 0xed84a5c458c6a50d8b0f4da3a10)) (Q 0x1bf53639dcbe38232f20bc4980 0x5e3905846950b8acf45a2a0e) (Q 0xd09b8cd81a01ed1085 0xb70ec96122412285c567a2e99a020e) (Q 0x23590c7e0b86d5a713ad4698580 0x1d9a17159e8b1041c58489048)) (P 0x10a112788a685161eb941)) (Q 0x143c3fcd812b11dd617bd43 0xe01f208f61c75c885098a8830a1046) (B7 1 (P 0xe040) (P 0x1080) (B8 0 (P 0xe080) (P 0x10c0) (Q 0x17c0866323b5f611eb9abf981 0xa03213b24482450b8acf45a2a0e) (Q 0x17772b15811411e5f0f505 0x704f9848b1c3b258489048a17159a020e) (Q 0xdfc537d8b75131cc174541 0x2c4101699c9a1915de920f) (Q 0x254667c98e20b230eb0bde180 0x187ad23b212285c567a2e9907145) (Q 0x264edab45c120e233ac2f7940 0xecd0b8acf45d331c41c58489048) (Q 0x5cc3e26ae0143a233ac2f7940 0xecd0b8acf45d331c41c58489048)) (B8 0 (P 0xe0c0) (P 0x1100) (Q 0x820869a8cab514f7ad62981 0xa03223b444c24d0c8aef49a120f) (Q 0x49f210ea0365da6d00 0xc41699da2c4126864577a4e9da0a0f) (Q 0xdfc537d8b75135cc174541 0x2c61016a1caa1b161e9a10) (Q 0x89e540f1cb42e2348f2b5c580 0x5f5a6724b150c8aef49a0a0f) (Q 0xcfa85055cb644232d3fc8ad81 0x2dd2c444c201c9a1915de920f) (Q 0x2ff5fc399221343349d4e7ad80 0x1da2c444c24d0c8aef49a0a0f)) (Q 0x595bcc89ce1f722ceb0bde180 0x1872d13b011e854557a0e9506944) (Q 0xaffea331c4f812dd617bd40 0xec50a8aaf41d2b1b41a58087047) (Q 0x613163166013fe22fac2f7940 0xec50a8aaf41d2b1b41a58088847)) (B2 42 0 (B7 1 (P 0xe080) (P 0x10c0) (B8 0 (P 0xe0c0) (P 0x1100) (Q 0x4470c63cb48756144878229dc1 0xa03223b434c24d0c8aef49a320f) (Q 0x11c8cd8181f01e5f0f506 0x706f9c4931d3b458889849a1915da020f) (Q 0xdfc537d8b75135cc174541 0x2c61016a1caa1b161e9a10) (Q 0x9d47f6b1ce3bb2359b54c4980 0x1882d33b4126864577a4e9d07946) (Q 0x264edab45c120e237ac2f7940 0xed50c8aef49d3b1d41e58889849) (Q 0x5cc3e26ae0143a237ac2f7940 0xed50c8aef49d3b1d41e58889849)) (B8 0 (P 0xe100) (P 0x1140) (Q 0x820869a8cab518f7ad62981 0xa03233b64502550d8b0f4da1210) (Q 0xeca0c983aedd51080f 0xed963222129a0ac0a1b161e9a10) (Q 0xdfc537d8b75139cc174541 0x2c81016a9cba1d165ea211) (Q 0x89e540f1cb42e2388f2b5c580 0x605a8728b1d0d8b0f4da0a10) (Q 0xcfa85055cb644236d3fc8ad81 0x2de2c6450201caa1b161e9a10) (Q 0x2ff5fc399221343389d4e7ad80 0x1db2c64502550d8b0f4da0a10)) (Q 0x7c36b381ce1cc230cdaa62580 0x187ad23b212285c567a2e9907145) (Q 0xaffea331c4f8131d617bd40 0xecd0b8acf45d331c41c58487848) (Q 0x613163166013fe233ac2f7940 0xecd0b8acf45d331c41c58489048)) (P 0x10a112788a685161eb941))) (B2 36 0 (P 0xe040) (Q 0x8b4c345540a 0x861d62a433c22d088a6f9dc0a0b)) (B7 0 (B2 36 0 (P 0xe040) (Q 0x2411a2d30d04 0x869d72a6340235098a8fa1c0a0c)) (Q 0x37af46b19c2bd421bf98defd82 0x1d50885058e8cea0f149e6a0a) (B8 0 (P 0xe040) (P 0x1080) (Q 0x2b11dd617bd44 0x50081b0e3b0346854557a0e9506847) (Q 0x4d50422dc12b12dd617bd40 0xe05f29d812142a2ab1b41a58088847) (Q 0xdfc537d8b7512dcc174541 0x2c2101691c8a17159e8a0e) (Q 0x62b4b62dc15b12fac2f7940 0xe05f289063676088d0a8aa834a1847) (Q 0x264edab45c120e22fac2f7940 0xec50a8aaf41d2b1b41a58088847) (Q 0x5cc3e26ae0143a22fac2f7940 0xec50a8aaf41d2b1b41a58088847)) (B8 0 (P 0xe040) (P 0x1080) (B7 1 (P 0xe080) (P 0x10c0) (Q 0x4e949251040d 0x282c84ec90f090d156050b8acf45d320e) (Q 0x5047a18dc41449fc4540 0x284c88ed1101a6126864577a4e9da0a0f) (Q 0x1bf53639dcbe38232f20bc4980 0x5e3905846950b8acf45a2a0e) (Q 0xc8212001cb5ff21e0d9df2985 0xa0b210bc7206950b8acf45a020e) (Q 0xaf0d675908b621f3f250e585 0xa0b213b23482450b8acf45a020e)) (Q 0x49f2102a02e5da6d00 0x760b010e1a211e854557a0e95a220d) (Q 0xdfc537d8b7512dcc174541 0x2c2101691c8a17159e8a0e) (Q 0x9783d14b501e8048504 0x5d38e58068d0a8aaf41a020d) (Q 0x10310c75c6e078a70fad4698580 0x1d8a15155e830f41a58088847) (Q 0x227b0c7cbc2a84e70fad4698580 0x1d8a15155e830f41a58088847)) (Q 0x143c3fcd812b11dd617bd43 0xe01f208f61c75c885098a8830a1046) (B7 1 (P 0xe040) (P 0x1080) (B8 0 (P 0xe080) (P 0x10c0) (Q 0x2812d54919d41 0x280c8487ad23b212285c567a2e99a2a0e) (Q 0x17772b15811411e5f0f505 0x704f9848b1c3b258489048a17159a020e) (Q 0xdfc537d8b75131cc174541 0x2c4101699c9a1915de920f) (Q 0x254667c98e20b230eb0bde180 0x187ad23b212285c567a2e9907145) (Q 0x264edab45c120e233ac2f7940 0xecd0b8acf45d331c41c58489048) (Q 0x5cc3e26ae0143a233ac2f7940 0xecd0b8acf45d331c41c58489048)) (B8 0 (P 0xe0c0) (P 0x1100) (Q 0x14130725fb541 0x280c88882d33b4126864577a4e9da120f) (Q 0x49f210ea0365da6d00 0xc41699da2c4126864577a4e9da0a0f) (Q 0xdfc537d8b75135cc174541 0x2c61016a1caa1b161e9a10) (Q 0x89e540f1cb42e2348f2b5c580 0x5f5a6724b150c8aef49a0a0f) (Q 0xcfa85055cb644232d3fc8ad81 0x2dd2c444c201c9a1915de920f) (Q 0x2ff5fc399221343349d4e7ad80 0x1da2c444c24d0c8aef49a0a0f)) (Q 0x595bcc89ce1f722ceb0bde180 0x1872d13b011e854557a0e9506944) (Q 0xaffea331c4f812dd617bd40 0xec50a8aaf41d2b1b41a58087047) (Q 0x613163166013fe22fac2f7940 0xec50a8aaf41d2b1b41a58088847)) (B7 1 (P 0xe040) (P 0x1080) (B8 0 (P 0xe080) (P 0x10c0) (Q 0x4e949251040d 0x280c84ec90f090d1560d0b8acf45d320e) (Q 0x11c8cd8181f01e5f0f505 0x704f9848b1c3b258489048a17159a020e) (Q 0xdfc537d8b75131cc174541 0x2c4101699c9a1915de920f) (Q 0x9d47f6b1ce3bb2319b54c4980 0x187ad23b212285c567a2e9907145) (Q 0x264edab45c120e233ac2f7940 0xecd0b8acf45d331c41c58489048) (Q 0x5cc3e26ae0143a233ac2f7940 0xecd0b8acf45d331c41c58489048)) (B8 0 (P 0xe0c0) (P 0x1100) (Q 0x14130725fb541 0x280c88882d33b4126864577a4e9da120f) (Q 0x49f210ea0365da6d00 0xc41699da2c4126864577a4e9da0a0f) (Q 0xdfc537d8b75135cc174541 0x2c61016a1caa1b161e9a10) (Q 0x89e540f1cb42e2348f2b5c580 0x5f5a6724b150c8aef49a0a0f) (Q 0xcfa85055cb644232d3fc8ad81 0x2dd2c444c201c9a1915de920f) (Q 0x2ff5fc399221343349d4e7ad80 0x1da2c444c24d0c8aef49a0a0f)) (Q 0x7c36b381ce1cc22ccdaa62580 0x1872d13b011e854557a0e9506944) (Q 0xaffea331c4f812dd617bd40 0xec50a8aaf41d2b1b41a58087047) (Q 0x613163166013fe22fac2f7940 0xec50a8aaf41d2b1b41a58088847))),B3 2 0 (B7 0 (B2 36 0 (P 0xe040) (Q 0x1f118d0f24944 0x869d72a6340235098a8fa1c0a0c)) (Q 0x5a486664bfe56019f564409c1 0xea8a0a0f149e6b0c41457487044) (B8 0 (P 0xe040) (P 0x1080) (Q 0x2b11dd617bd44 0x50081b0e3b0346854557a0e9506847) (Q 0x4d50422dc12b12dd617bd40 0xe05f29d812142a2ab1b41a58088847) (Q 0xdfc537d8b7512dcc174541 0x2c2101691c8a17159e8a0e) (Q 0x62b4b62dc15b12fac2f7940 0xe05f289063676088d0a8aa834a1847) (Q 0x264edab45c120e22fac2f7940 0xec50a8aaf41d2b1b41a58088847) (Q 0x5cc3e26ae0143a22fac2f7940 0xec50a8aaf41d2b1b41a58088847)) (B2 42 0 (B7 1 (P 0xe080) (P 0x10c0) (B8 0 (P 0xe0c0) (P 0x1100) (Q 0x3a708660726f9616c090d9d81 0xa03223b434c24d0c8aef49a320f) (Q 0x49f2102a0365da6d00 0x768b11101a6126864577a4e9da320f) (Q 0xdfc537d8b75135cc174541 0x2c61016a1caa1b161e9a10) (Q 0x9783d14b501e8048506 0x5f39258869d0c8aef49a020f) (Q 0x10310c75c6e078a717ad4698580 0x1daa1915de931141e58889849) (Q 0x227b0c7cbc2a84e717ad4698580 0x1daa1915de931141e58889849)) (B8 0 (P 0xe100) (P 0x1140) (Q 0x28a08c98745a26038680c2d81 0x501919db2143216a50d8b0f4da3a10) (Q 0x3558419622e3741006b7fe2a605904d196e0c5017a883940 0x3142c6f4ce5347421161d450d) (Q 0xdfc537d8b75139cc174541 0x2c81016a9cba1d165ea211) (Q 0x3004506d84158bd225882ca730c726ff5f4c718597b19a9c0 0x5a858ce5341420f4e2c50d) (Q 0x20724c8d28225c97321823ea831c99a12d81c54ab72a4e702a50259d80 0xc8d6a1ca420f4e2c50d) (Q 0x29810cde1e43276703128865d80 0xed84a5c458c6a50d8b0f4da3a10)) (Q 0x1bf53639dcbe38232f20bc4980 0x5e3905846950b8acf45a2a0e) (Q 0xd09b8cd81a01ed1085 0xb70ec96122412285c567a2e99a020e) (Q 0x23590c7e0b86d5a713ad4698580 0x1d9a17159e8b1041c58489048)) (P 0x10a112788a685161eb941)) (Q 0x143c3fcd812b11dd617bd43 0xe01f208f61c75c885098a8830a1046) (B7 1 (P 0xe040) (P 0x1080) (B8 0 (P 0xe080) (P 0x10c0) (Q 0x17c0866323b5f611eb9abf981 0xa03213b24482450b8acf45a2a0e) (Q 0x17772b15811411e5f0f505 0x704f9848b1c3b258489048a17159a020e) (Q 0xdfc537d8b75131cc174541 0x2c4101699c9a1915de920f) (Q 0x254667c98e20b230eb0bde180 0x187ad23b212285c567a2e9907145) (Q 0x264edab45c120e233ac2f7940 0xecd0b8acf45d331c41c58489048) (Q 0x5cc3e26ae0143a233ac2f7940 0xecd0b8acf45d331c41c58489048)) (B8 0 (P 0xe0c0) (P 0x1100) (Q 0x820869a8cab514f7ad62981 0xa03223b444c24d0c8aef49a120f) (Q 0x49f210ea0365da6d00 0xc41699da2c4126864577a4e9da0a0f) (Q 0xdfc537d8b75135cc174541 0x2c61016a1caa1b161e9a10) (Q 0x89e540f1cb42e2348f2b5c580 0x5f5a6724b150c8aef49a0a0f) (Q 0xcfa85055cb644232d3fc8ad81 0x2dd2c444c201c9a1915de920f) (Q 0x2ff5fc399221343349d4e7ad80 0x1da2c444c24d0c8aef49a0a0f)) (Q 0x595bcc89ce1f722ceb0bde180 0x1872d13b011e854557a0e9506944) (Q 0xaffea331c4f812dd617bd40 0xec50a8aaf41d2b1b41a58087047) (Q 0x613163166013fe22fac2f7940 0xec50a8aaf41d2b1b41a58088847)) (B2 42 0 (B7 1 (P 0xe080) (P 0x10c0) (B8 0 (P 0xe0c0) (P 0x1100) (Q 0x4470c63cb48756144878229dc1 0xa03223b434c24d0c8aef49a320f) (Q 0x11c8cd8181f01e5f0f506 0x706f9c4931d3b458889849a1915da020f) (Q 0xdfc537d8b75135cc174541 0x2c61016a1caa1b161e9a10) (Q 0x9d47f6b1ce3bb2359b54c4980 0x1882d33b4126864577a4e9d07946) (Q 0x264edab45c120e237ac2f7940 0xed50c8aef49d3b1d41e58889849) (Q 0x5cc3e26ae0143a237ac2f7940 0xed50c8aef49d3b1d41e58889849)) (B8 0 (P 0xe100) (P 0x1140) (Q 0x820869a8cab518f7ad62981 0xa03233b64502550d8b0f4da1210) (Q 0x49f210ea03a5da6d00 0xc456a1db2c612a86c587a6ea1a0a10) (Q 0xdfc537d8b75139cc174541 0x2c81016a9cba1d165ea211) (Q 0x89e540f1cb42e2388f2b5c580 0x605a8728b1d0d8b0f4da0a10) (Q 0xcfa85055cb644236d3fc8ad81 0x2de2c6450201caa1b161e9a10) (Q 0x2ff5fc399221343389d4e7ad80 0x1db2c64502550d8b0f4da0a10)) (Q 0x7c36b381ce1cc230cdaa62580 0x187ad23b212285c567a2e9907145) (Q 0xaffea331c4f8131d617bd40 0xecd0b8acf45d331c41c58487848) (Q 0x613163166013fe233ac2f7940 0xecd0b8acf45d331c41c58489048)) (P 0x10a112788a685161eb941))) (B2 36 0 (P 0xe040) (Q 0x8b4c345540a 0x861d62a433c22d088a6f9dc0a0b)) (B7 0 (B2 36 0 (P 0xe040) (Q 0x2411a2d30d04 0x869d72a6340235098a8fa1c0a0c)) (Q 0x37af46b19c2bd421bf98defd82 0x1d50885058e8cea0f149e6a0a) (B8 0 (P 0xe040) (P 0x1080) (Q 0x2b11dd617bd44 0x50081b0e3b0346854557a0e9506847) (Q 0x4d50422dc12b12dd617bd40 0xe05f29d812142a2ab1b41a58088847) (Q 0xdfc537d8b7512dcc174541 0x2c2101691c8a17159e8a0e) (Q 0x62b4b62dc15b12fac2f7940 0xe05f289063676088d0a8aa834a1847) (Q 0x264edab45c120e22fac2f7940 0xec50a8aaf41d2b1b41a58088847) (Q 0x5cc3e26ae0143a22fac2f7940 0xec50a8aaf41d2b1b41a58088847)) (B8 0 (P 0xe040) (P 0x1080) (B7 1 (P 0xe080) (P 0x10c0) (Q 0x4e949251040d 0x282c84ec90f090d156050b8acf45d320e) (Q 0x5047a18dc41449fc4540 0x284c88ed1101a6126864577a4e9da0a0f) (Q 0x1bf53639dcbe38232f20bc4980 0x5e3905846950b8acf45a2a0e) (Q 0xc8212001cb5ff21e0d9df2985 0xa0b210bc7206950b8acf45a020e) (Q 0xaf0d675908b621f3f250e585 0xa0b213b23482450b8acf45a020e)) (Q 0x49f2102a02e5da6d00 0x760b010e1a211e854557a0e95a220d) (Q 0xdfc537d8b7512dcc174541 0x2c2101691c8a17159e8a0e) (Q 0x9783d14b501e8048504 0x5d38e58068d0a8aaf41a020d) (Q 0x10310c75c6e078a70fad4698580 0x1d8a15155e830f41a58088847) (Q 0x227b0c7cbc2a84e70fad4698580 0x1d8a15155e830f41a58088847)) (Q 0x143c3fcd812b11dd617bd43 0xe01f208f61c75c885098a8830a1046) (B7 1 (P 0xe040) (P 0x1080) (B8 0 (P 0xe080) (P 0x10c0) (Q 0x2812d54919d41 0x280c8487ad23b212285c567a2e99a2a0e) (Q 0x17772b15811411e5f0f505 0x704f9848b1c3b258489048a17159a020e) (Q 0xdfc537d8b75131cc174541 0x2c4101699c9a1915de920f) (Q 0x254667c98e20b230eb0bde180 0x187ad23b212285c567a2e9907145) (Q 0x264edab45c120e233ac2f7940 0xecd0b8acf45d331c41c58489048) (Q 0x5cc3e26ae0143a233ac2f7940 0xecd0b8acf45d331c41c58489048)) (B8 0 (P 0xe0c0) (P 0x1100) (Q 0x14130725fb541 0x280c88882d33b4126864577a4e9da120f) (Q 0x49f210ea0365da6d00 0xc41699da2c4126864577a4e9da0a0f) (Q 0xdfc537d8b75135cc174541 0x2c61016a1caa1b161e9a10) (Q 0x89e540f1cb42e2348f2b5c580 0x5f5a6724b150c8aef49a0a0f) (Q 0xcfa85055cb644232d3fc8ad81 0x2dd2c444c201c9a1915de920f) (Q 0x2ff5fc399221343349d4e7ad80 0x1da2c444c24d0c8aef49a0a0f)) (Q 0x595bcc89ce1f722ceb0bde180 0x1872d13b011e854557a0e9506944) (Q 0xaffea331c4f812dd617bd40 0xec50a8aaf41d2b1b41a58087047) (Q 0x613163166013fe22fac2f7940 0xec50a8aaf41d2b1b41a58088847)) (B7 1 (P 0xe040) (P 0x1080) (B8 0 (P 0xe080) (P 0x10c0) (Q 0x4e949251040d 0x280c84ec90f090d1560d0b8acf45d320e) (Q 0x11c8cd8181f01e5f0f505 0x704f9848b1c3b258489048a17159a020e) (Q 0xdfc537d8b75131cc174541 0x2c4101699c9a1915de920f) (Q 0x9d47f6b1ce3bb2319b54c4980 0x187ad23b212285c567a2e9907145) (Q 0x264edab45c120e233ac2f7940 0xecd0b8acf45d331c41c58489048) (Q 0x5cc3e26ae0143a233ac2f7940 0xecd0b8acf45d331c41c58489048)) (B8 0 (P 0xe0c0) (P 0x1100) (Q 0x14130725fb541 0x280c88882d33b4126864577a4e9da120f) (Q 0x49f210ea0365da6d00 0xc41699da2c4126864577a4e9da0a0f) (Q 0xdfc537d8b75135cc174541 0x2c61016a1caa1b161e9a10) (Q 0x89e540f1cb42e2348f2b5c580 0x5f5a6724b150c8aef49a0a0f) (Q 0xcfa85055cb644232d3fc8ad81 0x2dd2c444c201c9a1915de920f) (Q 0x2ff5fc399221343349d4e7ad80 0x1da2c444c24d0c8aef49a0a0f)) (Q 0x7c36b381ce1cc22ccdaa62580 0x1872d13b011e854557a0e9506944) (Q 0xaffea331c4f812dd617bd40 0xec50a8aaf41d2b1b41a58087047) (Q 0x613163166013fe22fac2f7940 0xec50a8aaf41d2b1b41a58088847))),B3 2 0 (Q 0xd01747511540 0xc54e910819341227bca73e81ca7042) (B2 36 0 (P 0xe040) (Q 0x7016e6f4c3 0x1f30cd21c754a8845a0f149c0a0a)) (B7 0 (Q 0x541fdb486044da08b6b080b5dc88 0xea10a19a110a15068a2f31c0a09) (Q 0x477b42d9c21b04314830761ddc2 0x1d40885058e0cda0d145e6209) (Q 0x162c70b3382791cf3de020147d63149b7dc931c05bc807ee70ab8a7ec4dc0 0x61ef38e33a32bc82e29d08) (Q 0xa14290525747a59a800986eab56e03 0x1d6a1114de730d41657887846) (Q 0x6f233c99540a219ba8d99583 0x11210475867d088a6f3905846) (Q 0xad909052e79839ac800986eab56e03 0x1d6a1114de730d41657887846) (Q 0x995490523458b286800986eab56e03 0x1d6a1114de730d41657887846)),Q 0xfa4266185a4a105d6079844 0x3073a04242050289af210295a,(Q 0x2af30d9201d0c1fd00 0xea0cb106f30325068a2e850491b),(Q 0x2af30d9201d0c1fd00 0xea0cb106f30325068a2e850491b),Q 0x1206b8144176d5552c4048 0x20919620e834517989a48685b,(B2 30 7 (P 0xea10f1962040) (Q 0x9e92903e01527b56542 0x1f22e23a646c65880a0d145d0a09)),(B2 30 7 (P 0xea10f1962040) (Q 0x9e92903e01527b56542 0x1f22e23a646c65880a0d145d0a09)),Q 0x816fefd8b75111fe1b14980 0x263e15b0320449c2a07139cf206] [B2 44 0 (Q 0x5da943d9702a1ef2e1861d63f7b070876b0b6edca35020c8b77c7b9c2 0x7be34ce630a40113a82160) (Q 0x60a69458d13a88d8f780e06886 0xe88d31181098dad4a09139f0200),Q 0xe1df99d0202d0e19ce17286e00c5 0x6909b3961018d2c9a07135efa02,Q 0x1ec87c2bdc7a87bcb862476b0b6edca35021075e2b359c0 0x3de1a472d899094051368195f,B2 44 0 (Q 0x68190417702a1ef2e1861d63f7b070876b0b6edca3502129bf00f982 0x7c0350e6b0b40113e82961) (Q 0xa2ecb8e5cd8b43605770d1a887 0xe90d411a1058e2d5a0b13df0a00),Q 0xa17585207093cefa0c1c61bfda42fd828a6a0c2184699c348061f6eddedc1 0xd37be82ce630a89d410b0266,B3 3 0 (P 0x3a21040) (Q 0x21a4d547700cf545201c614728e8070a2d034565cad40218ba684721c1 0x3e11aa834e730c885418b1268) (Q 0x5144ae41d44042147ec5c69dc0 0x3a234c4620ba09139efb144cc5808484a),Q 0x3eac361f71ccf545201c6531ec49f70a2d034565cad40210ba684721c0 0xd27bc828e5b0989b40cafa65,Q 0x9be059af71ccf545201c6b052e82f70a2d034565cad4020cba684721c0 0xd17ba824e5308899408af264] [B2 45 0 (Q 0x85c92341d720c1311a665a420602 0x6bbe75c875486603a0b1410005c) (Q 0xe416046d603f00887b65f44c87 0x3ab80d010d7101416283e759a5908605c),B2 45 0 (Q 0x8cb71141d7157531bd76d8bf5c2 0x36447be665275c87603a0f1110005e) (Q 0x897c32ab603a5d858365e26c89 0x3af80d010d910141e223e959e5988705e),B2 45 0 (Q 0x56433898217d5dc322cd554399600 0x75c6c88fc0741e293e66528088705e) (B2 30 7 (Q 0x7f6e946840a 0x3b080c6d080c08c056dd088a6f988785f) (Q 0xd1ca4636716808a 0xda100fa9731d721e17f025088a6e9500962)),B2 45 0 (Q 0x123a8b181c9f5271b6d734ae80c8 0x360473e565080486e00a0d1453585d) (B2 46 0 (Q 0x8de05e597161221e207c1180 0x1d71b223df2b2940580683c444d85988705e) (B2 36 0 (B2 33 0 (B2 2 0 (Q 0xea026c40d 0x3b6b05030c012742e21bed7509c089062) (B2 0 0 (Q 0x102896c10143 0x1bc29c201dc224c8d03d0c888fb9d4a71) (Q 0xf3721080e 0xee2071bc2b82050c888b0938911))) (B2 30 0 (P 0xe4100b682) (Q 0x2c426b765f4854 0x1e241a39040512894fbd9a2f04ee5c48c869))) (B2 35 0 (P 0xe040) (B2 34 0 (B2 32 0 (P 0x782e080) (B2 0 0 (Q 0xe028a5ac507 0x710ab080b10f011664e82e884487e4e053a96f) (Q 0x7053cd53c812 0x80b10f012712e82c75d10890fc9c0a75))) (Q 0xce60d410414 0x1e2088b19069422523928944a780e253b8b4))))),B2 45 0 (Q 0x22dc21301d7574030ce4f9831f601 0x6a88b7c4c94e990ac0140e2605a) (Q 0x1b4a55d4a185325e65c47885 0x3a635445be164a8070050389c5888505a)] [(Q 0x1000801 0x8c634838eb85e),(Q 0x1000801 0x8b632834eb05d),Q 0x74062058eb75adee1720f4088 0x7586c2012a0434212dda0d111f2ba3,B2 30 14 (Q 0x6a00d41015700abd42 0xeb0d810010ca8d068a6f95d1a0d) (Q 0x262f8e9d708655c1d29ce3f632eaa70118468558790e2111914c67dc3 0x1b0200eab1d41af9629d06),Q 0x6ed806e9c21a7f1e7471a27a0e531c5b893ccd470523ef9769c51a10318421d06ff602 0x1b2804a73127cd111d2507,B2 33 0 (B2 36 0 (B2 30 11 (B2 2 0 (P 0x1da180205872052221846) (B2 30 10 (P 0x1db1ba2018f2062241887) (Q 0x401477d3e547 0x1da7068146e880a17161f42c44e05a889056))) (Q 0xa00c51521e29151480b 0x7606d88008ab80aa5098acfa1d3210)) (B2 30 11 (B2 30 10 (P 0x1db1ba2018f2062241887) (B2 34 0 (Q 0x3408b764355051f7c3143 0x76c6f08140e44c2450c8b2f01c22d7) (P 0xf00e210cc8d0594222e19cc))) (Q 0xc0df9be5c758a22535576ed82 0x7646e08008cb84aad0a8aefa5d3a11))) (B2 30 11 (P 0x1df1c22010514422c12c6) (Q 0xa00c51521e291514811 0x77870880096b98ad50f8b8fb9d6216)),B2 33 0 (B2 36 0 (B5 0 (P 0xe080) (B2 12 53 (Q 0xc0c86e32d50441a32540 0x7759020712612a86c4b7d8d11390c3) (B2 30 10 (Q 0x10286f1cc5 0x3bc380402c74124568744c7dad058204b) (Q 0x7e88b962e11b470971d2bdd81 0x380402d642872025d0e898fb5a2a73))) (Q 0x8259154020e98151500e 0x1629dc1bce0180a062ac44824d0c894fa5a1a71) (Q 0x10f35875960522d232d2c4a4221c3 0x7757020718425e86c4b7d89c88b04a) (Q 0x10f35875960522d232d2c4a4221c3 0x7757020718425e86c4b7d89c88b04a)) (Q 0x2223f96d891986fb1271884adb44dc06c6eca2d714bd08b 0x80ca78db626b08233e888f42537381)) (B5 0 (P 0xe200) (Q 0x67b561ddcd4aa24277f052583 0x58ac94a389a430732894507e29dc6104f) (P 0x1629461c82682) (P 0x1631471ae26c1) (P 0x1631471ae26c1)),B2 33 0 (B5 0 (B2 36 0 (P 0xe040) (Q 0x3de46a865d1348d 0x3b68146e895228b4c2450b8b0fa9c0a70)) (Q 0xa8db94a0e1095f228c81b81f1a02 0x76d02891090c0d69d0b8b0fa9380d4) (Q 0x4635d0ea6056d922446fa1715c3 0x1db7d2c790296a1ba25685c587509c08a048) (Q 0x36288268f6056dd232b8140b0a1c3 0x7716fa0618425a864597d69c48a849) (Q 0x36288268f6056dd232b8140b0a1c3 0x7716fa0618425a864597d69c48a849)) (B5 0 (P 0xe200) (Q 0xa8db94a0e1095f244c81b81f1a02 0x7890609809ec0d6d5128befc53b8db) (P 0x1629461c82682) (P 0x1631471ae26c1) (P 0x1631471ae26c1)),B5 0 (Q 0x3721c9529d1e33e8c5338154394c8 0x3ac8086c3105b243c225068a6f95c0a6b) (Q 0x6aeea185c83af21fe11be7cdc2 0x7610208e08cc0d685088aaf9d368da) (Q 0x23474de728a43159bb106b3925626a71a222455e26a5f9559027342daf29646930184194a06eeae203 0xda408c41f38468aae968426d) (Q 0x682af054d645b8d231e43a12d21c3 0x7656e20518424e84c567d09b889047) (Q 0x682af054d645b8d231e43a12d21c3 0x7656e20518424e84c567d09b889047),B3 4 0 (Q 0x14668e69821592f57c71853cf0d5dc5265a6d1470461592189c539021c5fdd5505c0 0x1b0808a6b117cb14e83244) (Q 0x6a36db99c4ee124937645d80 0x761020da125422213e55ce91888053) (B2 33 0 (B5 0 (B2 36 0 (P 0xe040) (Q 0x68e231440d 0x3b68186e89558844422d0b8b0fa9c0a49)) (B2 30 20 (P 0x7718fa081bc2580) (B2 11 0 (Q 0x9c84422f7015f2bf642601c3247836080cddc0c999c97e7e70c4d636ebea01 0x410c01620477d916a86a4b) (Q 0x180aa28bc05006b8de543 0x1dc704c016320812b4362d3ea49654c60847))) (B2 30 20 (P 0x3b88206f08062cb7c2) (B2 11 0 (B4 1 (P 0xe100) (B2 30 21 (B2 0 45 (Q 0x4010401 0x80780453035b082cab0da) (Q 0x13a0d470812 0xef8e2102e1564a0b2b4458205108bafb5a424e)) (P 0x2c83bc3144020a2824546)) (Q 0x22b88e3ab614351d54c3 0xb28a08e3104170e5a0c8bcfc127d13) (B2 30 21 (P 0x3c4c15071421c82700) (Q 0x92993351b814 0x3c2e05068e410144a2fbef5969408d04c))) (P 0xdf600b0c6))) (Q 0xc44ecc58d841284cbad6583 0xc7c6f09442a71cab50c8b2fad25046) (Q 0xc44ecc58d841284cbad6583 0xc7c6f09442a71cab50c8b2fad25046)) (B5 0 (P 0xe200) (Q 0x6ec9031af3696017259bdd1c2 0x3c4fbd62a0d2e22628945f6349407204c) (P 0x1629461c82682) (P 0x1631471ae26c1) (P 0x1631471ae26c1))),B3 5 0 (Q 0xb1a75bd9c415e2192eae51d80 0x755010d711f416293e25c890c86850) (Q 0x784017f0c2433b40469768448be50b758a402e795fc708107a1c103acc58b40710a54ed8b1e01 0x369f3b1342476221508) (Q 0x3e9058542e1a71b51ac5438818d21021a2945ec180 0x6bacd7c883c281c18a4e8a82a43),Q 0x1dc631960203e131fb40745ef4b79c0200390df7c80811ec00c37542a547700c843a840200 0x355f130e41a74e28503] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem bQb(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 32 d C->0<=T0 32 z d+C*z.mix):bAX z:=by
 have h:=pay ⟨15655073,15655073,-14856286,2775433,9416031,-12191323,-1956924,0,155803,10,372689,524758,-5091597,0,547914,0,0⟩ (483343) ⟨by decide,by decide,by decide,ijE⟩
 dsimp only[bAX,iV,coords,bBe,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem f5r(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 256 d C->0<=T0 256 z d+C*z.mix):eEr z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem dEq(z:iW)(pay:∀ (d:jA),oU .p 64 d->0<=T0 64 z d):cWp z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem dEm(z:iW)(pay:∀ (d:jA),oU .p 256 d->0<=T0 256 z d):cWm z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ipe:a4N .skip 64 ⟨33589915,28837088,-32459562,8717008,17751675,-26468544,-5560504,0,11821248,16229801,596194,3220862,-10433563,2527152,1660741,0,0⟩ 0 1263574:=aC [L 0x3f388f1463b953050e2c40910aeb5306ced5bd803b94a55084f9a0d98020009a3eb14432ae8a500428122981,L 0x4e1e1b18a18b2024427ad4580186cec9bd803b94a55008008113e6836600800268fac505347d814232ae8a5004280a2981,B7 0 (L 0xaf438d860c4103e324a059e903f66096b7bc5b9c03be8915a708d27e7c8de0011c93fc1f80041745c3420021a54f4fd8008eb93634a00396201148e6591c3ef0f282c706729e06981) (L 0x3285ea431c18d97f24b0805f1754eb4205b423dbd7708add29d4c203172efc82549027dffc2ca200958535d788044440969342401b703008440bfe820378d74504780668e5b36f201) (L 0x182a1feb5c443f1fb10706222f2859c5a3cfc36608bed93fa9c3241126d8280139dbb399c046ead190703c3232bb9c012bc01ad680078880244d40ec70e0a3737e1c16cb65e860907fa1c580) (L 0x2b448ba57007141b698147e5abe8704d508d551c5596347e6084a705ab1c3841d12ec70111387669c026dd2c30705d3a90f51c0bc1038a304a1833483cd7a7049d27e3d83) (L 0x2f3a071471916c206c9c54853eea60861677139c3129d8220f800a89af675c01f1e9a107035af2ce58098fc11f2703d840128707a470d07b4aa01c1365b2f4600cbd5f131c2) (B3 2 0 (L 0x17811f4303a411b1785055691521ba69112029776bd4aa80c84f0deac324022beed81339012b9f5a414a413b7914fe169017e88c0733dbdf6c80c719834df1a4113337ae0980c7f3a55b0a00) aAN (L 0x2c2c7426a39b2d51c12913beeb715c1a232582e5a6e1560e89f43918035d39098702624b3f49c15a2c834b7024440aebb03660cace15d29c1229b6cb60d1a389140)) (L 0x7da03da5cb7244e0357059c53f5d9ae411e12b4533890c43c9c9a9c241433292b5c80aa0860d322032be5d68ad89009d38a8baca403b7c5b93a19050811cd48e2406a28301ffb0755c2031eb2c50b049045ea78d1c203),L 0x1f9c6a5461dc9825112216ed4819574550f676e21401dca0d50a7cd06d4010004d1f59411ea63d5048502d141,L 0x1ada4348729bc50c940c07e7f260f784201413784240916bff718324247eca70163739b9821b5cf4a4700b04035058c86095fe535d81,L 0xf3cf60e1c63aa9df2070c47b65a59c02598cc9670c8f6b0b01c18f6b0b5084d9b4351c37103505e700a2f12229c279e3e4ac7031040ec2ffd860841fafa15c0,L 0x3b07791411d1b854600624afc1851f63f7460137b99142215d005087a15b942caba2850756b6e1435ae462c6053e6836180800268fac1431bc2ff560986340540,cNC,cNC,L 0xd7b07771c1322f3eec70278c2b641c5d7c4d54c70046a67271c58a3831960946439861c1113d7e48709648ba781c01f6b18754804801bedba200338200f83ce341c2b109be337084a92393dc0,L 0x93707a01c53676e200711f195b01811b3b56f6084c05cf01c420e60aa0701949c1401c1776714407030040e75e0806053172f1d8028454a6870892ba80180,L 0x9eb871c608a8f0e121c53b19b5ec700ce4db2183459b700604801e7b98215c6ff4c71082f1f7d1c07bc4c48070623431cd1c0dc1004246efa1c12e8e8ae3704dd0883580] [L (iY (iY (iY _he 498 0x203e4a801) 165 0x7c00caf) 42 0x1),L 0x13fb9e728090cb4d5e4dc60020e5d05808184c65669b024216406d18780a0aa7ef20201f5526149f8047888c0efc24352803018da99dc020119a72559c0905a9b359da200,L 0x3da6faab580a40e01701c0c9f784f0b80e40e01701c312cb1fc0709c9658e0d6029bb1fd2b7089e616f402013d4d96b4b805c09108d020319003007880f9802017c60b5180804c11986b8200,cqQ,cqQ,L _hw,L (kS _hw 509 0x1c01d47 165 0x14012c1),L (kS _hw 158 0x47260d5576468f9052382231a49a82f7c668e5f49da5ea8eac7778dc8deae39e76ce05d9777a5dc8be4403c7e41ab9 42 0x1)] [B2 45 0 (L 0x226c0d249a9084e9c646092446d5217ac7088c5f0856024014fef537680cae4e0915a241e861a5a97132e203442a031626bdef4c9120208c09adb57aac80865d3e331e0022939cf8d290793f41774600) (L 0x6964959326428ba596d470076f7363b3a438ba596d47085b478248e244159667328a90445e032c9a047dd1dd07580b11648ce92001e5ae13708113dc4c05fbadbf7680b3d3d1922a0021e0ee7f11904534848d3fe40),B2 45 0 (L 0xdf34bee700908d1980c7a0244509a528c080a7098d33c02445b3c7178c0905068460e260412261661d790889968a33024042c3063bc091082e0100276d661d0090c86af7cdea640168bcb44f9908a2c7869b4240) (L 0x9332d15c602b33c49460074594787a03b33c4946086c6d72de204139967f7a804487dbb95c710eeeda248008f00c3c1c45d9201c2fc4999c3942f527d70051970f79e001767945b980451970f79e00),B2 45 0 (L 0x8041705bd59088ee4e5d3da44315e0bcda809820a0c3cc2444261a3520c904ab497c672041c00fbfa9590b188d5733a002d1368b6cc91050ff5001866b1007e90d044ad4e7201168bcb44f99047003efea5640) (L 0x13310664a808436c3191c0a1095565c80c436c3191c245c7160008006df00e89c385c609a1c8054aa0d95dc418fb68a5e80adf12d679c0606f12a0713f18801301f19848115cad1e47e00123a7c2c12905c09ac0df600),L 0x1fb761617087c7e5dd5c01d5dd404b880c12f5ac25608b880c2d4080386004c8902585188131c5195323dc0137cc50610cc403d74fa260d4318afd82,B2 45 0 (L 0x78facd0ae79089aa96aa24a4431448c41e8098427ecb042444af714a2c4904b3a8beaee041e80e6da5790471d325412005265d369a800c1d6afd012441461f400623f40dbaa4229379521739007a039b695e40) (L 0x67938e40708f2a51ccdc218dfe4045c46bb99c218dfe40898da1ac1c036e43b160c742c6411c174ffd3513a34727d823ac0d390700e0ad9418493102c48ff8982465d153b703a34727d80)] [na8,na9,L 0x1d90ca6e10913b9303ea9c2bf8e661b48106baa66a3b241ea42cef67108fb129fe7a40ab8bc6f3c804f0338c34a002064939050911e840c093170796080b054b159420163b167e158007f0d42f78241,L 0x6c2d484c7069000ba45ca6fd79bc07046fd79bd8258e4200a7046d0b695ba00205804088815374ea043822010e87f2b1c36571db4f700848f426fa01,L 0x2a93fdbb880444f196b9c2110de927708426d44536042415cd9d280448535d11c43b351e6138032e9defa1c23e88d64ec812cb080d7668ac870c46c6bdb7201c8e8ce727010347a6f5201,L 0xfaa02cc6045ef1c945ca1031354070503135542cde510a604fc8b9db9c01e5004093b1cece9c482102729eab184eae984f60132f652f9c1,L 0,L 0xf3cac38008153ab4ce2aa017b217771709bebb0a99c36204bebe08091e504639a0050e8c4936805e92e4851c2223ff34208085f985f2b20031af0a46c802072a51ab20515a0300683c5cf02033ae74b9cc8092a15cbb8200,L 0x20a449a48c24525697ca4989046f3d7a0e72423e1da53e480e8cf0191120336de58a914904dd15f8e620216ddbf43009046e79d6b17a40146207ff06900447142314a404ac25fe3fc9179c00c01165d21a009085fd770f66642,L 0x13f7e4088090075e4625e02431277a3e4081c4dd7f8d60241160b54c4680b0b3b89c0201249215f100900478356a10241a8ff232808006fffb0a02047b0030250e0f48020211850a5ea39044029562e8e41,L 0x3be7ac198090161ad271a02433766ebac081ce987ea8202414221fe4d2808921b29d402416db641d300900d68a03e302411fafd697809014fff11e0204171004006f2a2dd80242124264c8239008052ac5d1a41,L 0x2f569a6008149fbf204402403af2312f0090c93bd1f2020726ebfc6b00904b05aa6232021859dc4e009052490af88024023c1ab5080904547f9194024037ffd8500813d800c0128707a400908431ebfd48e41] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem dA1(z:iW)(J:ℚ)(b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:jA)(C E:ℤ),u9u .skip 64 d C E->0<=T0 64 z d+C*z.mix+E*J):eD6 z:=by
 have h:=pay ⟨33589915,28837088,-32459562,8717008,17751675,-26468544,-5560504,0,11821248,16229801,596194,3220862,-10433563,2527152,1660741,0,0⟩ (0) (1263574) ⟨by decide,by decide,by decide,ipe⟩
 dsimp only[eD6,iV,coords,dJR,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (4:ℚ)/2*h+(1263574:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ijY:adu .f 512 ⟨4000000500,2663311756,-3999999980,999775638,1000224477,-1999999975,-382989940,0,369487235,-729947563,0,1697280426,-984475692,0,247451936,0,0⟩ 3798034471:=spC [Q 0x46148405 0x272212c952e81885041,Q 0x13031154898188a0070840882 0x132b194a1070aa70225a03,Q 0x10093e19f2180 0x1ee2dd39e1262629540845863082] [Q 0x9b90cfb860b6002090986a7800240 0xd1134b494a9ca2bc15a26202,Q 0xc03d80d3e04a72b8d84f81980083 0xd15a4a544d116380f750144c,Q 0x68886a66713fc42 0x738680895a282225bdc52898c81855] [B2 45 0 (Q 0x37f2087b5c457d7242 0xb884644d3a858c85e0f5348006b05b) (Q 0x5364e6514a4447d21161fb9819ca40 0x1d4c0713d7129a4043584605b),B2 45 0 (Q 0x6007525773840087 0xb644744f38859486e115388006c05d) (Q 0x128201a71a04ff11230251311c2 0x16c9d611d80e223e45388006c05d),B2 45 0 (Q 0x6007525773840087 0xb644744f38859486e115388006c05d) (Q 0x1ba723994a0417d20c592fe1a74a43 0xeb2d940423b004517c8a706c05d),Q 0xb98e11bdef70ae610c05 0xea200884f857129a4d23584605b,B2 45 0 (Q 0x6510467e1e9ad201 0xb804544b3a458484e0d5308006a059) (Q 0xdef70ae0204c0106c97f0d3a601 0x1d25c089c4560089aa606a059)] [Q 0x1000801 0x8b632834eb05d,Q 0x1000801 0x8a630830ea85c,Q 0x9284a672e0e808211aa77a7081241 0x452cd53635c2e150888f8d061c2,Q 0x17872a9f9e0edf820a5235b9554e42 0x5c458c4320b3831446b04f,Q 0x1135d21ddceaa1145126bc93a241 0x2d91b0175f2151111111069c2,B2 30 179 (B2 33 0 (Q 0x1e940106432ea918755408 0xebbe458080cb308e0897262a0d2) (P 0x1de1c02210514322a12c5)) (Q 0x6ea1a5da0b8671532708407 0x16c9d523a20c603e42a372229a0d),B2 33 0 (Q 0x64be507201ad9f802b1c0 0x7586c2012a043222be359ca7135844) (Q 0x2292d689864bbd941c784e 0xb04a1095426722263ea5469c86f84b),Q 0x4fab50d963228aac81c4f086 0x1d540114971a9b4d435c46843,Q 0x17d1f9a75e0911c2069377b1a3202 0x74d000d5118b2e283e15329a0a685a,Q 0xabedae8e608b7e590790091600085 0x44acc53480ce08d60b7145f114f,Q 0x117f04b7da0ae16ad40efd884 0xb594c8d50b453845a0a383141f0a42,Q 0x8c6d2e54e08931b4f160091580083 0x16aa983823502cc4f7c089ca688a] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem f5t(z:iW)(pay:∀ (d:jA)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->adu .f 512 d E->0<=T0 512 z d+E*z.x23):dID z:=by
 have h:=pay ⟨4000000500,2663311756,-3999999980,999775638,1000224477,-1999999975,-382989940,0,369487235,-729947563,0,1697280426,-984475692,0,247451936,0,0⟩ (3798034471) (by decide) (by decide) (by decide) ijY
 dsimp only[dID,iV,coords,dJ0,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem igQ:Rules53 .g 32 ⟨175722921,99266268,-195633546,36931440,61149251,-28547727,-30491086,-527584,5479933,101063577,0,15856637,-26220259,0,3574685,429573,1183267⟩:=rC [B2 42 0 (P 0x5802294c20733642c2ccc59091183) (Q 0x54150410 0x50844ccf91d1356a2a24226bc8a863),Q 0x6096942e003 0xb7443a95210158e0cc291b13102198,Q 0x6096942e003 0xb7443a95210158e0cc291b13102198,Q 0x6096942e002 0xb444329420e154e04c191912d01997,Q 0x8d58b752d803 0x5bac484384952a7088b4c191b13102198] [Q 0x152c787d8a60106360180181 0x162a943921566148c896f7104197,Q 0x5002600d27582 0x162a94388454404c191912dee9a1,Q 0x152c787d8a6010872a87d21c0 0x162a9439215660c8c896f7101197,Q 0x152c787d8a6010eddf858180 0x1631ca98520e263dd52a824cc056,Q 0x152c787d8a6010eddf858180 0x824e18ca58d30a46c4c7baa54cc056,Q 0x152c787d8a6010a360180180 0x162a943921566148c896f7104197,Q 0x152c787d8a60106ddf858181 0x1629c998523225bdc528820cb855,Q 0x70ed2d58616efc2c070c8042 0x1621c898322e253db52681ccb054] [B2 45 0 (Q 0x700514e0a543 0x58e22ce110ac0131247c4e7c4a64d305a) (Q 0x60110ff849e55c0 0x2c73a622f01cc491f139f0a994046708505a),B2 45 0 (Q 0xdc77f41c4047 0x592234e210cc2131a48be4536800d405c) (Q 0x1011227acb9582 0x2c93aa23701cc6923111f1a9b4006788605c),B2 45 0 (P 0x16488d8a4a6cd410c0b9842634917c881c0) (Q 0x80112052af582 0x2c93aa23701cc6923141f1a9b4006788605c),Q 0x81b6046c405 0x1d358e80045cc4907109f02994d06708505a,B2 45 0 (P 0x1629c111322e253e052e690840589878080) (Q 0x2010657b365581 0x1d158a89844e00985236263df52e66884058)] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0x4c384b59cd21020f0330f5b5c2 0x112b314d05b29e82ce0cc5925111f11a7,Q 0x774f561dc57010f2b7dd6e1c1 0x58ea642d1d329c20a624918a0f85051a6,Q 0x70ed2d58d20114b7ba64d1c1 0x592a6c4685c38454263485888f8d061a8,B2 30 11 (B2 2 0 (P 0x1d61802058520321a1744) (Q 0x800d848a05d84 0x180b28eb16510331e434534066a486851)) (B2 31 1 (Q 0x600ede8c9d44 0x755652023005a440cc790d14df2ba35389ac8685d) (Q 0xe3538545c01fcc19a9180 0x594a70ea91d10880ca6cc790d14df29a9)),B2 33 0 (B5 0 (Q 0x999cc2a49c09b60cc09 0xeb2c24062466449588ef99c029d4d86a887846) (B2 30 10 (Q 0x1ec73753ce0c9 0xed08040c44d69154997262253e95409bcd684c) (Q 0x1024693624d82 0x58a338401d9224e0503150997262253e75409bcd6849)) (Q 0xa95a154c3024f17cbb581 0xb1066891424714a9cca92f125f3ba653e9b8d6048) (Q 0x6754c5102870e6b8181 0x765c02c540c3384a4cb931129f3aa04de6b488049) (Q 0x6754c5102870e6b8181 0x765c02c540c3384a4cb931129f3aa04de6b488049)) (Q 0x40bc30b23500a1a980d81 0x1681db128e190415299b26a263e95449c4d784b),Q 0xa500c4dce48bf604c06 0xea20029c429664c5925145f1ba15349a4d3843,Q 0x369ad989866be34246357444 0x2c611482ce014c98724227be053099cd2842,Q 0xcc00cd198234405 0x2c7532168a708b414706624918a0f89219a6,B3 5 0 (Q 0x70ed2d58d201112681b5580 0x2c7532168a708b41470a624918a0f85219a6) (Q 0xa0facc54213587b656f88230c0811184d0500810d4ecc0bdc1 0x14e2ce7c88342e9d688531cd4c83) (Q 0x601f26d8d68112ae41e0d80 0x3e05c258845a0a38331248c5053290cd305a),Q 0x16b4290185a4bfae0638a4127958422dd24607210043 0x14bac97be8202c1c189d308d248f] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem aPb(z:iW)(pay:∀ (d:jA),oU .g 32 d->0<=T0 32 z d):a57 z:=by
 have h:=pay ⟨175722921,99266268,-195633546,36931440,61149251,-28547727,-30491086,-527584,5479933,101063577,0,15856637,-26220259,0,3574685,429573,1183267⟩ ⟨by decide,by decide,by decide,igQ⟩
 dsimp only[a57,iV,coords,aJ4,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ijN:aeO 512 ⟨658651886,544304920,-652786896,305223066,226664818,-203860605,-303761763,-24833300,75563010,603120322,0,49666606,48623,0,0,0,0⟩:=evC (B3 0 0 (B2 30 9 (B2 30 0 (B2 31 0 (P 0x3002606d10a0a8a585) (Q 0x7e4f67538405 0x22c210cc0ca)) (B2 31 1 (Q 0x8010f8701ed80 0x688812141514b198) (Q 0x7e4f67538405 0xd110266085056))) (Q 0x281095ee957580 0x33c4c31f2101494a196)) (Q 0x4052015ee957580 0x19a2598e9060a0a48e5994) (Q 0x3fb2015ee957580 0x19a2598e9060a0a48e5994)) (B2 40 0 (B2 2 0 (Q 0x1000c0328c981 0x13167190) (Q 0x1000c0328c981 0x13167190)) (P 0x16198f2081341)) (B2 40 2 (B2 40 1 (Q 0x4e36c453d645451e30656e60edcd640 0x73901b0a21214d6a9a1) (B2 30 206 (Q 0x2002407f69d82 0x182a0b38868884056) (Q 0x26d2021683c497202 0x7384020429668884056))) (B4 0 (B2 30 170 (Q 0x1aab73165d0150773688490501484 0xe808040253085aca52c994d1843) (Q 0xdcfcca30ee31c5c44 0x1d040222ca4ac652c994d1843)) (Q 0x78013c80208a0020e18368bd81 0x80d8690c596744d2058) (Q 0x97487769c7e260c404 0x2290594c484704d1857) (Q 0x860da2f62d40083 0x7051208b214b24d1056))) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem b1s(z:iW)(pay:∀ (d:jA),oU .even 512 d->0<=T0 512 z d):bIe z:=by
 have h:=pay ⟨658651886,544304920,-652786896,305223066,226664818,-203860605,-303761763,-24833300,75563010,603120322,0,49666606,48623,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,ijN⟩⟩
 dsimp only[bIe,iV,coords,bIp,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem bHq(z:iW)(pay:∀ (d:jA),oU .even 1024 d->0<=T0 1024 z d):bAY z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ij7:Rules53 .f 64 ⟨40384940,38904258,-23195570,8532702,10424555,-18957117,-3440572,0,4527075,25941067,0,3491961,-7487830,0,566104,0,174117⟩:=rC [Q 0x46148405 0x139312213e352e81885041,Q 0x1d10c402 0x528154e00c798312df0203,B2 30 7 (P 0xe810b18e2040) (B2 43 (-2) (Q 0x78c2514da0105383d540 0x4c5b074464084987139f0a06) (Q 0xaa0836012efccf540 0xd359074442058987139ef206))] [Q 0xb48646501403 0x14d6a9c998312deea02,Q 0x4fece35898489e006030043 0xb14e485598312dee202,Q 0x4fece358ac010464cd98180 0xb10e44c1894f6d03854] [B2 45 0 (Q 0xe356ad548e045 0xc06808802ca989139f105a) (Q 0x64cd99433012334b2140 0x7c029301cc489cb2d0105a),B2 45 0 (Q 0xa6c8c7512407 0xc068088005a5b931a223e4) (Q 0x64cd9943301a65c1a140 0x7c429b01cc6888b350105c),B2 45 0 (Q 0xb9fab44a007 0xc06808802cc98d141f205c) (Q 0x7c46cd417e00fe50fc07 0x1d5c0731a283e25c68084005c),Q 0x480867e00fe50fc05 0x702624427c8b2d3405a,B2 45 0 (Q 0x2dfa9c7610b443 0x895831009000acb62613e0) (B2 46 0 (Q 0x193366143c0072c250d42 0x1e7c0020661c4d7c6e7d65059) (Q 0x64cd99433005fe174143 0x7a3014c4880f916585a))] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0x9a9bc145f7f337513006 0x5b653c464c5888f8d071c3,B2 30 28 (Q 0x1008412d8143 0x3a820262c517c68088585b) (Q 0x11109f8020943 0x3a620262c517c68388585b),Q 0x3629a105f7f337513007 0x11a170e195098d111f220f,B2 30 21 (P 0x1d51ae2018c2022181703) (B2 31 0 (B2 30 22 (Q 0x100c9ef81145 0x3ae202644547cc81087052) (Q 0x3009901b106 0x75901880991151f22cb4d85988705e)) (Q 0x1f11cdc500d24ee7144 0x1d598f14df1a033005a44685d)),B5 0 (Q 0x1bd32d007185fa514c08 0x3aab290109098f119f2b805389ac86045) (B2 30 21 (Q 0x6c161d5863012886ef9d7dc0 0xeca2e11eb46654497d0a7c69848) (Q 0x10164b951545 0x8059a444a138141e762654497cca7d37048)) (B2 30 21 (Q 0x39e87694750285307aad80 0x7650288f5a332a24be853e9b861048) (Q 0x1c70850f62ace46631984b 0x100b0888a1238b32a24be653e9b8a9848)) (Q 0x65edd047f4e3951c40b 0x59a244a0b8041e716654497cca7d37048) (Q 0x65edd047f4e3951c40b 0x59a244a0b8041e716654497cca7d37048),Q 0xc5020ac9b811a5c3 0x1d445223886acc98b145f185b,Q 0x5588c0fb20713d03044a7f215a602 0xe9200116b282c94d98713df0a67,Q 0x409693d6206045 0x20329a429659c1989141f105a,P 0x10610959470627be10b33103,Q 0x1454117613003 0x212160e094c985139f020b] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem dEC(z:iW)(pay:∀ (d:jA),oU .f 64 d->0<=T0 64 z d):cyq z:=by
 have h:=pay ⟨40384940,38904258,-23195570,8532702,10424555,-18957117,-3440572,0,4527075,25941067,0,3491961,-7487830,0,566104,0,174117⟩ ⟨by decide,by decide,by decide,ij7⟩
 dsimp only[cyq,iV,coords,cy8,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem cec(z:iW)(pay:∀ (d:jA),oU .even 256 d->0<=T0 256 z d):b2Y z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ilq:adp .z .skip 256 ⟨164030766,159375500,-249999980,45330225,79669890,-124999975,-4813176,0,56662735,199856656,0,37428326,-67995150,0,11332546,0,0⟩ 0 0:=jC [nqJ,nqJ,nqI,nqI,L _hE,L (iY (iY (iY _hE 342 0x117d379812c000000009) 73 0x2dbe613) 0 0x1),aDF,aDF,aDF,fzZ,fzZ,L 0x2c1e5c9e1c6818a2ff6086b666d7e20115c40a96c80156dc331d2017b9dc71448020628bfc0201a11990ac88049f082ac048328705623d1d15c0] [L (iY (iY (iY _hj 266 0x36abbd4000000ceaaeb) 182 0xda66eb) 42 0xba9f9b0000000007),L 0x7063355ba0716f08e1c880c5985c740202166171d60a4d030cd1c53ccac766a80b68421c18cd56e806529b6945c0,L _hF,nqE,nqE,L (iY (iY (iY (iY _hj 266 0xdd66ebc00000f5b9995) 182 0x375abbd) 82 0x74faaad) 0 0x1),L (kS _hF 371 0x5f3f6b92e3 19 0xef57bd626e002bb0c308dc64c0142fc4eb9),L (kS _hF 371 0x114d8d692e3 19 0xefea42976e002bb0c308dc64c01417c4eb9)] [B2 45 0 (L 0xbe5ed7061eb3af3118b3609b0960842953181c0290f7bc6085218ecc1c2800081b0c1d83aceb05509036183980) (L 0x81b0a2802001a2cfd80715fe15c601c6206c28a61052687b6dc21b74073008056b32d601c480101076f0895c36d16a2e570a06c30701c0),B2 45 0 (L 0x5f2f6b861d59d79898b159d80260a14a98c1801487bde60a90c76618240145675c1980aceb0550881b0c1d80) (L (sD _hF 88 9 0xab105bcec294db5b200f0632e55200025eb606423c462046c7768083b842829ba6130e0b161bc0a4022b824c30b)),B2 45 0 (L 0x2c9e3a6471ca21d0f7dcb1036173c708deaac0d9c0af9770b609544988c1c21e11503626018181b043c60440d85cf1c0) (L 0x1356dc401c6bf482a4619356dc54481b0d1860b06d29018833104604d62aabb1c2c0186279f345c05243defc70482e627a5c0),L 0x3609acf60df44323b1c08617fc2b8d4e5754370606d665ad441002b3ae0d453f106b3acfd40,B2 45 0 (L 0x8ec721461e06c364d8b33e04d86073e06d140b2221ee6008c7937d821103aed070980319f026c600cf8136180) (L 0x3609acf618404010023a9c05617fc2b8d46101212b3af094241b6c69606d665ad412b2ad0e608403206c3c9602b3af0940)] [L (iY _ha 30 0x3),L (iY _ha 29 0x6000000007),L _hG,L 0x14d25f8471dc45d45589974e49c607647d3a982e51dfaf600899151b9c22ff63bac70b804dccfd450302d506181,L (iY _hG 0 0x1),B2 30 89 (L 0x476390a1c711d8ee5471895114efdc281b0d1860447b4ccf1c34774dcc4708477bcaa1c2c0167200cd5805e4770e0704d663ae01c0) (B4 1 (L 0x5f2f6b861cbfcff9187339fc01604acebc2181474dcd860e99f4e418217d760087090051065f2d6012663ba18147d59c46063b1c66180) (L 0xd826b3c61861371008ebafa6614621010011a9a48618752c0ecdc12b3af0861afbfa791813b9323d47090042b2eb116086a4e0311c029ba4030702fbfa79180) (B2 30 90 (L 0xbd50120600c07c61185bf1722461071b68141c7caeeb608acebc218517dfd3c871500534509e16007e263d61c417dfd3c870447d54511c0) (L 0x105c267a1c73199c71071d01b27eddc11db885587045ee3ad31c2b30b2c50164a614d1c21261f1a88808b0456f0d21361d6a79aa01c0)) (L 0x91c09c9c20731d90f94681cacb757581108c90110804d7b8d2c1c227bc7da068014bf3810820518821683da18e5c042ae6c2d080cacb75740202)),L 0,L 0x324bf688714cf6bdf19c0dfb902a6187686ea2dc919aafecc7117de109edc033daf7c67044bbe8501c326112b688c3183,L 0xd99390061446121f51c0fd14fc51ab2426818981b0d18610752a99c1c0118487d470610ece4183c00cada230d82,L 0x2f97b5c00207776fe060081e52ac639815675e1000804d5efaf8020210052cb800903cf6b0b8020194ab18e0080e0008349fe1c339804abc26bce601,L 0x476390a1c710361b2672606c3461841807c3147005b720915c1df00a5560f0032ce7993600acebc2181,L 0x1f0d814616f97b5c187776fe0662559d784181357bebe6084014b2e1c0f3dac2e60652ac63983800c758362581] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem bdJ(z:iW)(J:ℚ)(b:J<=0)(pay:∀ (d:jA)(C E:ℤ),ule .z .skip 256 d C E->0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):eFa z:=by
 have h:=pay ⟨164030766,159375500,-249999980,45330225,79669890,-124999975,-4813176,0,56662735,199856656,0,37428326,-67995150,0,11332546,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,ilq⟩
 dsimp only[eFa,iV,coords,a6j,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (4:ℚ)/2*h+(0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem igZ:Rules53 .p 64 ⟨116673614,97654515,-193491968,47368873,49377237,-92779407,-33245095,-991639,6988095,140251965,0,9057681,-22157848,15496,752491,2860989,1763422⟩:=rC [B2 42 0 (Q 0x1e43c1548806 0x16008a98b21221a9840e66c85842) (B2 31 0 (Q 0x7e141411 0xc99a123e272d54246008b064) (P 0x2866c00)),B2 42 0 (Q 0x2d65c1548807 0x2c03a632845cc690910e02a9941067086042) (Q 0x77150411 0xc85a8774a10959a123a26c0f4246c08b064),Q 0xf257348803 0xb74e78879852362629540866084041,Q 0x1d21b3c1914a56d552c4444 0x31c4429621215ce0cc391d13502999,Q 0x72b3254872b324060ac02 0x2656329420e154e04c191912d01997,Q 0x5c4085f32dc60ca3173a980 0xe88c811212e61c8289c818cd118,Q 0x4005990fc50c54865940 0x7446408998723e2740240c66885058,Q 0x39309c1451e10bb6d77d580 0x94b58e78c610530646c4c7bae7102198] [Q 0x1713e7d6290442 0xb406205139045260c8b894f6d03996,Q 0xa8508157c00448f129581 0x73911888192b166148c896f70cb855,B2 44 0 (Q 0x367cc5998a30c20d2853b795c1 0x2de18e72e6248e886800cc857) (Q 0xc00c9d77af581 0xd189958e72e6248e886f7c80057),Q 0x4005d6802d40 0x5a07346208898322e253db40e65882846] [B2 45 0 (Q 0x70059db4d543 0xb1c459c22158026248f89cf88d305a) (Q 0x30107b30b8580 0x58e74c45e0398923e273e14046708505a),B2 45 0 (Q 0x300f498ed03 0xb24469c221980263491888f90d405c) (Q 0x101a4734f140 0x59275446e0398d246223e34046788605c),B2 45 0 (P 0x2c911b24cd410c0b9846634527c881c0) (Q 0x1019c5a39540 0x59275446e0398d246283e34046788605c),Q 0xf3fc046c405 0x3a6b1d0008b98920e213e04d06708505a,B2 45 0 (P 0x2c538222645c4a7c0690840589878080) (Q 0x276fbb51dc03 0x3a2b1500889c0130a46c4c7be66884058)] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0x5012084156181 0xb204605b38453e62c92888f8d059a7,Q 0x700f1249ea181 0xb1c4585a38453a624918a0f89051a6,B2 30 25 (Q 0x898bdf18b4b2b7a520408 0x7586508098f21a22be54046a486843) (Q 0x4011adc50d43 0x1d57c6b290096510131e434454d66a48685d),B2 30 22 (B2 11 0 (Q 0x7f2afd18bddd42e520408 0x75a63c868a6f958020335243460844) (Q 0x8fc15d188501231a4cf183 0xc01651d523a21263c868a6f95069a9)) (Q 0xc00c508e46583 0x1d47c4b250096410131a42c524d46a08605c),B2 33 0 (Q 0xe5e397181583498460cc07 0xeaac040223e6349388af91d129b4d46a087044) (Q 0x2d4ff906a4b2a951900e 0x160942128e19091c899b26a263e95449c4d784b),Q 0xa9a0ad45dbe031d006 0x16b8c8118834e014b98924a28be25349a4d3843,Q 0x10ffd8c586384cbda071af444 0x2c65302282c9c240053261c9089ef81339a5,Q 0x131c89131c040bf445 0x58e168a708b414706624918a0f89219a6,B3 5 0 (Q 0x101079442d40 0x58e168a708b41470a624918a0f89219a6) (Q 0xe5cfe7d5cdb69105537ec48 0x116b382e9c140853663c83884f95231a9) (Q 0xa99fc88a20da681f5163646085 0x110b2c2d1c040252a624918a0f89219a6),Q 0x44cad9b649f4f38b98544cad9b6035358b79811e10584db50181 0x2c90b0821f026691f308d244e] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem aW3(z:iW)(pay:∀ (d:jA),oU .p 64 d->0<=T0 64 z d):aTe z:=by
 have h:=pay ⟨116673614,97654515,-193491968,47368873,49377237,-92779407,-33245095,-991639,6988095,140251965,0,9057681,-22157848,15496,752491,2860989,1763422⟩ ⟨by decide,by decide,by decide,igZ⟩
 dsimp only[aTe,iV,coords,aGq,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem dEG(z:iW)(pay:∀ (d:jA),oU .f 256 d->0<=T0 256 z d):cWE z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
open Fj Fj.O9
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows
open jZ.jY
theorem fDg(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):es2 z:=by change (0:ℚ)<=0;exact le_rfl
theorem ifM(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):fUN z:=by change (0:ℚ)<=0;exact le_rfl
theorem ifN(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):fUO z:=by change (0:ℚ)<=0;exact le_rfl
theorem ifO(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):fUP z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
end
