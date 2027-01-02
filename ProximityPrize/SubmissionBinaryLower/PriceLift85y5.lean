import ProximityPrize.SubmissionBinaryLower.PriceLift85x6
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x0
import ProximityPrize.SubmissionBinaryLower.PriceRate74x18
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.PriceRate74x14
import ProximityPrize.SubmissionBinaryLower.PriceRate74x10
import ProximityPrize.SubmissionBinaryLower.PriceRate74x8
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x23
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x17
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.Rates85Join70E64
import ProximityPrize.SubmissionBinaryLower.Rates85ZBundle00
set_option Elab.async false
set_option linter.all false
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h1:=0x803600880810054071000801
private def TP:=0x13f9b65002025118d4e0009191f0a59edc281f6a7fa009107b9bf9f880280753fcc4400904c2f1fb3a0028160020c68cd0a19ee408ae3c19c809048b62664a0241
private def _hp:=0x206ae382711f3da514115b981fc70ceaf3c479c22d93ea56099a773d98111a8771370098ee2bc1c07ecc067604c34f86d9c1161010cab6f184
private def _hq:=0xb1bfd6fc7105db8ef181460a78be70051adb8c0202333a8284709c9f4b3181280ed8c6006d6b52f9c14a038c1270c42a680cba0242108b7fadd18011829d9b7058aee6a25c0
private def _hr:=0x8852d050c562e77c1c71fee9cd0701c15ecc61c9e9109050102278e9821f551f2470160512f18230214060708604310b9b706057a776b980408197160a3e720ed80
private def _hs:=0x1f0e39e60c66bacd425bda04004f0b171835ae1e40443eb1fd804f34180614b7b4c73a7718a606277af9412d9ec35084006a1a7f50ec99e9009b606408434272d80
private def _ht:=0x1c6696018336ca2860700ae5c8d1820743023d3c08144b03b589c1c23878060212847b01c11a9c2d580808519e61d02001e7a6a36080585522081c314020b7c06201805ad82ed1705b2f2c945c1
private def _hu:=0xb4eaac3d5466c55c82c7d59000b00af09d3e4880030038a49d408400b0a2862152b0028153e13f80e400b02cc140139c002c617569a18de7a0a244894a6b002c040067099800a04c24c8c3356b9f05654004109301c7e20c02c0
private def _hv:=0x2255fe534002847669713a009090e255f98002863ee80426d808414e4f1464e8226f55107200a04bc8e8ae9002805489af4cc00a14a000c425d3323866da02124f79280243
open ProximityPrize.SubmissionBinaryLower.Fj ProximityPrize.SubmissionBinaryLower.Fj.O9
private def aCz:=L 0xd63b0221c48852d0504e46be21808cb4a060714faa9c25829f27be860906cdd481c158a0ca46011f188261c147ce41d87046042e91090507eaa7cb58010b9b7060391aeb141
private def azX:=L TP
private def aAN:=L 0x442968506d372609803cd55e727146978929817488485013e4f7d1811a5e2ab270112b95598111410bb8700d2f12501c123e720ec70700485cdb8504f10619d80
private def aDz:=L 0x7cf6941817c19b13c719e896f558219a773d870fcc42a3180839f5570703d12dea81c198ee2bc0701604010cab6f07088655bd01c01e897a75708b014f6180
private def aBD:=L 0xc281550c710bb71de181c1bf0f2070c5257f505202105f094970899ecb711c171271c4470395950681c2fc9f19ac706104019301268711fb3019d80
private def aWu:=L 0x8032b10840310150071004400
private def aJE:=L 0x103206d70f101b5cd1402fe9fcb58c63bf4876015b90d29825fbdad2604803164cf45004db03140d434fe5014eed75981
private def aCq:=L 0x2d70f101b5f0303014983987136c0c50350d3f94365be92a60158e71a5825fbdad2604803164cf4500551039981
private def azU:=L (iY _h1 29 0x6000000007)
private def aSu:=L (iY _h1 30 0x3)
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open jZ.jY
private abbrev T0(g:ℤ)(z:iW)(d:jA):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem lUC(z:iW)(pay:∀ (d:jA),oU .a 128 d->0<=T0 128 z d):kay z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUD(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):eP6 z:=by change (0:ℚ)<=0;exact le_rfl
theorem fsa(z:iW)(pay:∀ (d:jA),oU .even 2048 d->0<=T0 2048 z d):eP7 z:=by
 have h:=pay ⟨100000000,743197,-100000000,25758401,43523760,-68538964,-41722583,1533115,14425452,-100000000,2094201,-342983,743197,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,miM⟩⟩
 dsimp only[eP7,iV,coords,c3O,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem ds5(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 16 d C->0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):c2l z:=by change (0:ℚ)<=0;exact le_rfl
theorem hKW(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 16 d C->0<=T0 16 z d+C*z.mix):kaz z:=by change (0:ℚ)<=0;exact le_rfl
theorem hKX(z:iW)(pay:∀ (d:jA),oU .a 64 d->0<=T0 64 z d):gBw z:=by change (0:ℚ)<=0;exact le_rfl
theorem hKY(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 16 d C->0<=T0 16 z d+C*z.mix):kaA z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUE(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .d .skip 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):eP8 z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUF(z:iW)(pay:∀ (d:jA),oU .a 2048 d->0<=T0 2048 z d):kaB z:=by change (0:ℚ)<=0;exact le_rfl
theorem dsh(z:iW)(pay:∀ (d:jA),oU .p 32 d->0<=T0 32 z d):eP9 z:=by
 have h:=pay ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩ ⟨by decide,by decide,by decide,mGT⟩
 dsimp only[eP9,iV,coords,aN1,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hKZ(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 16 d C->0<=T0 16 z d+C*z.mix):kaC z:=by change (0:ℚ)<=0;exact le_rfl
theorem fsb(z:iW)(pay:∀ (d:jA),oU .a 32 d->0<=T0 32 z d):b5u z:=by
 have h:=pay ⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩ ⟨by decide,by decide,by decide,mHu⟩
 dsimp only[b5u,iV,coords,baH,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hK0(z:iW)(pay:∀ (d:jA),oU .a 32 d->0<=T0 32 z d):kaD z:=by change (0:ℚ)<=0;exact le_rfl
theorem fsc(z:iW)(pay:∀ (d:jA),oU .p 64 d->0<=T0 64 z d):kaE z:=by change (0:ℚ)<=0;exact le_rfl
theorem hK1(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 256 d C->0<=T0 256 z d+C*z.mix):gBx z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUG(z:iW)(pay:∀ (d:jA)(C E:ℤ),uiA .psi 16 d C E->0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.x23)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):kaF z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLU(z:iW)(pay:∀ (d:jA),oU .p 16 d->0<=T0 16 z d):kaG z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLV(z:iW)(pay:∀ (d:jA),oU .p 128 d->0<=T0 128 z d):kaH z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLW(z:iW)(pay:∀ (d:jA),oU .even 256 d->0<=T0 256 z d):gBy z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLX(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 16 d C->0<=T0 16 z d+C*z.mix):kaI z:=by change (0:ℚ)<=0;exact le_rfl
theorem eeZ(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 32 d C->0<=T0 32 z d+C*z.mix):c2m z:=by change (0:ℚ)<=0;exact le_rfl
theorem fsd(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 64 d C->0<=T0 64 z d+C*z.mix):gBz z:=by
 have h:=pay ⟨93987912,78175786,-94690744,16082723,60680476,-76712616,-23465828,0,8435891,100000000,1849385,2661879,-22980224,0,138843,2180100,1790242⟩ (0) ⟨by decide,by decide,by decide,mja⟩
 dsimp only[gBz,iV,coords,b5X,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem lUH(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):dOT z:=by
 have h:=pay ⟨90550324,86052022,-100000000,22684834,58584155,-81265156,-14479619,0,1244466,0,1885231,-22048435,-32114002,0,3333730,0,948110⟩ (1195931) (771938) ⟨by decide,by decide,by decide,mi8⟩
 dsimp only[dOT,iV,coords,dQF,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hLY(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 16 d C->0<=T0 16 z d+C*z.mix):gBA z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUI(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):dOU z:=by
 have h:=pay ⟨89402542,82503627,-96244615,18321558,59875131,-78192737,-14691559,0,3599065,100000000,1820479,-18226627,-32433274,0,2972448,0,1853250⟩ (0) (974948) ⟨by decide,by decide,by decide,miD⟩
 dsimp only[dOU,iV,coords,dQG,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem lUJ(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .d .skip 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):eQa z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUK(z:iW)(pay:∀ (d:jA),oU .p 64 d->0<=T0 64 z d):kaJ z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUL(z:iW)(pay:∀ (d:jA),oU .a 64 d->0<=T0 64 z d):kaK z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUM(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):gBB z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLZ(z:iW)(pay:∀ (d:jA),oU .p 16 d->0<=T0 16 z d):kaL z:=by change (0:ℚ)<=0;exact le_rfl
theorem fse(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 512 d C->0<=T0 512 z d+C*z.mix):kaM z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUN(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):dOV z:=by
 have h:=pay ⟨97085010,85971782,-100000000,20074279,61200040,-81271575,-14462094,0,2076701,0,1887288,-18174797,-33085541,0,3090529,0,798099⟩ (1610211) (975989) ⟨by decide,by decide,by decide,miC⟩
 dsimp only[dOV,iV,coords,dQI,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem lUO(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 128 d C->0<=T0 128 z d+C*z.mix):gBC z:=by change (0:ℚ)<=0;exact le_rfl
theorem hL3(z:iW)(pay:∀ (d:jA),oU .a 1024 d->0<=T0 1024 z d):kaN z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUP(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .d .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):dOW z:=by
 have h:=pay ⟨96237471,85213773,-100000000,21492168,59726171,-81216258,-12306544,0,1510279,0,1901389,-14938683,-35927066,8226371,3428152,13267,757757⟩ (2562020) (726) ⟨by decide,by decide,by decide,miH⟩
 dsimp only[dOW,iV,coords,dQJ,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hL6(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 2048 d C->0<=T0 2048 z d+C*z.mix):kaO z:=by change (0:ℚ)<=0;exact le_rfl
theorem fsf(z:iW)(pay:∀ (d:jA),oU .p 512 d->0<=T0 512 z d):gBD z:=by
 have h:=pay ⟨92823160,67259726,-100000000,17036912,62904547,-79907763,-17983629,0,46291751,-390,2238274,3355646,-30356472,100000000,1260321,2428531,3020803⟩ ⟨by decide,by decide,by decide,miS⟩
 dsimp only[gBD,iV,coords,b5Y,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hL7(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 512 d C->0<=T0 512 z d+C*z.mix):kaP z:=by change (0:ℚ)<=0;exact le_rfl
theorem fsg(z:iW)(pay:∀ (d:jA),oU .p 256 d->0<=T0 256 z d):kaQ z:=by change (0:ℚ)<=0;exact le_rfl
theorem cad(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=T0 64 z d):bJ5 z:=by
 have h:=pay ⟨100000000,33153205,-100000000,49894753,34376927,-42702829,-48483785,-791955,12705279,93821304,0,100000000,18776,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBCy⟩⟩
 dsimp only[bJ5,iV,coords,bvq,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem lUQ(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):eQb z:=by change (0:ℚ)<=0;exact le_rfl
theorem hL8(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 1024 d C->0<=T0 1024 z d+C*z.mix):kaR z:=by change (0:ℚ)<=0;exact le_rfl
theorem frv(z:iW)(pay:∀ (d:jA),oU .a 1024 d->0<=T0 1024 z d):kaS z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUR(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .d .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):gBE z:=by change (0:ℚ)<=0;exact le_rfl
theorem hL9(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 256 d C->0<=T0 256 z d+C*z.mix):gBF z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUS(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):eQc z:=by change (0:ℚ)<=0;exact le_rfl
theorem hMa(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 256 d C->0<=T0 256 z d+C*z.mix):kaT z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUT(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .z .psi 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):eQd z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUU(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .z .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):kaU z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUV(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .z .skip 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):kaV z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUW(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .d .psi 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):eQe z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUX(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):gBG z:=by change (0:ℚ)<=0;exact le_rfl
theorem cNw(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=T0 32 z d):ciw z:=by change (0:ℚ)<=0;exact le_rfl
theorem lUY(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):eQf z:=by change (0:ℚ)<=0;exact le_rfl
theorem hMb(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 128 d C->0<=T0 128 z d+C*z.mix):gBH z:=by
 have h:=pay ⟨100000000,91444028,-100000000,13366494,68498256,-81813063,-23003476,0,7626990,-9899733,2272375,3384029,-26084948,47799,125312,3186157,1806424⟩ (0) ⟨by decide,by decide,by decide,mh8⟩
 dsimp only[gBH,iV,coords,cCX,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ik2:adp .e .psi 256 ⟨85117823,85117823,-59301857,12294964,47013985,-59308808,-9652372,0,3918039,103986151,1409826,18680775,-26045660,383068,2475771,0,1322147⟩ 160231 820493:=jC [Q 0x8d145408 0x50547a0d312213e759a82887041,Q 0xea817401c340108ea817545 0x53d47a0d312212cd4147548705a,B3 2 0 (Q 0x1004400 0x3173a84404505b) (P 0x10b7cc5446704138714905547a0d3204) (B7 0 (Q 0x170928bd8c3fa21b8b4158182 0x43067bce2a4104e2548a0f31629a0b) (Q 0x3a20fc58dd171ec318c6ee5244a02 0x7582214163c33ea450798b14de720b) (Q 0x7c118a8484 0x3e5152760b010e1a211aa550998f155a1a0d) (B7 1 (P 0xe040) (P 0x1080) (Q 0x201ca8484 0x3e615443d691d92c211ea5d0a991159a020e) (Q 0x1f7e95d422030a8480 0x7a4caced162226122a650b99315da0a0f) (Q 0x602c56020540 0x7d4344ec96122411ea5d0a991159a220e) (Q 0x701eb25d104 0x7d4344ec96122411ea5d0a991159a020e) (Q 0x2212c56020540 0x7d4344ec96122411ea5d0a991159a220e)) (Q 0x6ba9f54d20039ad622fc4b 0x7ca240889d828411aa550998f155a1a0d) (B7 1 (P 0xe040) (P 0x1080) (Q 0x401ca8484 0x3e615443d691d92c211ea5d0a991159a020e) (Q 0x1f7e95d422030a8480 0x7a4caced162226122a650b99315da0a0f) (Q 0x802cac0e8d40 0x7d4344ec96122411ea5d0a991159a220e) (Q 0x640ded421a12cac0e8d40 0x7a2ca8ec96122411ea5d0a991159a220e) (Q 0x3a12cac0e8d40 0x7d4344ec96122411ea5d0a991159a220e)) (B2 41 0 (B7 1 (P 0xe080) (P 0x10c0) (Q 0x201ca8485 0x3e7156441699da2c4122a650b99315da020f) (Q 0x1f7e95d422034a8480 0x7a6cb0ed963228126a6d0c995161a0a10) (Q 0x684d5098e8f6e53d240b900 0x7a4cac8985f41e722a650b99315da6945) (Q 0x11fa6d0ec49db4e608804d 0x7a4caced162226122a650b99315da020f) (Q 0xbf29ef01c15460a3b970a004d 0x3b41218f9621a753285cc98aefada020f)) (B7 1 (P 0xe0c0) (P 0x1100) (Q 0x1e1367d799d40 0x3b658c808d4093536864ca8b0f4da3210) (Q 0x781387e6ea1580 0x3b8590810d509553a86ccb8b2f51a0a11) (Q 0x35d855b620aacb4d40 0x42076c808d40c1536864ca8b0f4da7146) (Q 0x4dc7acf6308308e 0x202180e49631a9536864ca8b0f4da0210) (Q 0x3e180ed6308308e 0x202180e49631a9536864ca8b0f4da0210)))),B3 2 0 (Q 0x1004400 0x3173a84404505b) (P 0x1f30cd21c544209c38a501505547a0d3204) (B7 0 (Q 0x19690e1d8c3fa21be8c718182 0x7c633987952082712a450798b14e0320b) (Q 0x7d591e58e1171ec318c6ee5244a02 0x3ac110a0b1e19f52283cc58a7019e720b) (Q 0xdcceddd1c426c218bb0ec9584 0x1f2b293b0580870d108d52a84cc78ab021a1a0d) (Q 0xed63f5c9a0390121a300002184 0x51bea5a0760b011108d52a84cc78ab021a1a0d) (Q 0x64405f58d1dc3eead722fc4b 0x3e5120444ec14208d52a84cc78ab021a1a0d) (B7 1 (P 0xe040) (P 0x1080) (Q 0x22920c691fdf4ca7109b34588f600 0x3e6122764b091208f52e854c88ad025a220e) (Q 0x13fb26a85cc13c4331b3606589c0 0xbe720b10d3a9942e64c57814f49a0a0f) (Q 0x814bc43dcc91022cc85c2dd9c0 0xbc71cb08d2a9742a64456812f45a220e) (Q 0x137a4c50e60c141f442c70b3d9c9a00 0xbc71cb08d2a9742a64456812f45a220e) (Q 0xd84b49d960ce3bc32e59148989c0 0xbc71cb08d2a9742a64456812f45a220e)) (B2 41 0 (Q 0x88921958e0ae185 0x6dad0122764b090008f52e854c88ad025a220e) (B7 1 (P 0xe0c0) (P 0x1100) (Q 0x79d6107a45145fe4815c0072771e00 0x1db2c64046a049a9b43265458816f4da3a10) (Q 0x13fb26a85cc13c4339b3606589c0 0xc2728b20d5a9d43665c59818f51a0a11) (Q 0x20cd89b66b35f25dd80 0x1010c0840e48d4a9b43265458816f4da7146) (Q 0x5229f1f6308308e 0x1010c0724b18d4a9b43265458816f4da0210) (Q 0x427a53d6308308e 0x1010c0724b18d4a9b43265458816f4da0210)))),B3 2 0 (Q 0x1004400 0x3163a643c4485a) (P 0x3e5198434a804138714504d46a0b31c4) (B7 0 (Q 0x1eb593b98c3ed2144b979301c2 0x42c673cd2a2104e2547a0d3162920a) (Q 0xb31ef9a1d4105a315c8d9d2bdc2 0x7542231a19d51e834c58a4f3505141) (Q 0x1a9219d9da0f183 0x3e419eca0881d72a611aa4d0898f151a220c) (Q 0x33e21ba64228d83 0xe279eca4eb95f22011aa4d0898f151a220c) (Q 0x6a8b74bdcc9a92190a725805c3 0x44c410d008871aa4d0898f151e7a0c) (Q 0x2511ab56aa543 0x6c8a279eca4eb95f22011aa4d0898f151a220c) (Q 0x3b5217d2f356184 0x6c8a279eca4eb95f22011aa4d0898f151a1a0c)),Q 0x452887982d3ad166271444c84 0x1c2bde112c20e890708150e814c189cd9d0315b,Q 0x69c1a5c9880c8d0358d1c9439be88171c65456c06624440bc31b433af276201 0x1863e23864710545298551e83164,Q 0xa7717a587160a54d00810c0083c8d826960a6b50f801c1 0x2cc7c470c8e20a8a530aa3d06,Q 0x6aeba7ddd1c31189d3f8ef9c1 0x35d661d5106172a3d06985149e6a0a,Q 0x3de1cd37c80a37140b7d4246221bdfebb81c4d3032efc244121a4418440d456b0a41 0x1863e222070d05452985518b2507,Q 0x40d53d37c80a3a077b7d4246232e4f9bb81f1278aefc204121a4414440cfc66fa41 0xc2df090f38682628cc2a8d010b1d05,Q 0xc2235596110045 0x7be18886ad93a432441544a0730627a07] [B2 44 0 (Q 0x8f793db02095fda25e372c8100c6 0xf7d701cd085516824c389ec6500161) (Q 0x57b7454335faa051d50086 0x425b2736a2d0498713df0a00),Q 0x57b7454335faa051d50085 0x1cc080b62a2503983139f0202,Q 0x2fd314901cecb19a33e181ab0085 0xf796f9d108151281cc189cc6101160,B2 44 0 (Q 0x8f793db02095fda25e372c8100c7 0xf81709ce08351a82cc38a0c6900162) (B2 30 140 (Q 0x2016f090bd42 0xea080a8f41a624517c68288085b) (B4 0 (Q 0x2014492a7d44 0x1d540020aa4d0898d14df1acd4d65948185d) (Q 0x1a59e42d883becc4a67189b7d8b184 0x1c120a11968d0a991155f3d4c) (Q 0x322dc9eedc75b6e31d281743b1c3 0xe090408ab42a550998f151f3242) (Q 0x2cd1d5752e07450de41d0877c1cb202 0xe0103088b3ea4d0898d14df2a41))),Q 0xcc8cc1cd60374a3030071c4080106 0x7beb81061c3080c64b0d45a0930a27b5c,B3 3 0 (P 0x3a41040) (Q 0xcb3596ddc777af31860835535da41 0x7c2b88ea16311e16ea3d0698b109af20e) (Q 0xcc8cc1cd60374a3030071c4080106 0x7beb80e6840632586a2d0498713dae20c),Q 0x5516c5cbe0326e1010071d5800c5 0x7bcb7ce6040614582a2503985139ada0b,Q 0xb779bee47667c44 0x1d0116420203dd59257ea1d02983135ad20a] [B2 45 0 (Q 0xeb680d54f007 0x301a02200b36a3505989145f285d) (Q 0x1bbd9dbc08608144c7 0x1d640580ea3505989145f1b0059c5948685d),B2 45 0 (Q 0x3059062616409 0x301a022001756fd48a0f31a223e7) (Q 0xd09af103a8545644c9 0x1d840580ea450798d111f2b005a059c87862),B2 45 0 (Q 0x35faa01558f61b95385400c9 0x10fc0752283cc68a6f9d0005f) (Q 0x40f22c06611c49 0x1d840580ea450798d14df2b005a059c8785f),Q 0x34803604447 0x3ac802a3505989109f3ace4d65948685d,B2 45 0 (Q 0x13b21d6614c05 0x595b670700544a0730a26be3) (B2 46 0 (Q 0xaa7e8640762b4486 0xeaa02c01516824c38a0f8980acd4d45908605c) (Q 0x6f003604447 0x1d640780aa3505989101f3ace4d65948685d))] [(Q 0x1000801 0x8d63683cec05f),(Q 0x1000801 0x8c634838eb85e),Q 0xb4c531482015fc392d42 0x5e2a551e834c5888f990088e,B2 30 115 (B2 2 0 (P 0x1d81802058620321e17c4) (B2 30 114 (P 0x1d91b62018e2042201805) (B2 33 0 (Q 0x201128452d46 0xeca04184206a550999115df3ac04de5a488855) (P 0x1e11c6229061432301345)))) (Q 0x201047bbbd43 0x1d6402202a3d0698b151f22cb4d85988705e),B2 30 102 (B2 11 0 (Q 0x4093fd8ec0600637983580 0x7690189108952a84cc888cfa5908d5) (Q 0x8069a2bdf50d989f80180 0xecd4aa13322233e961c80c48861)) (Q 0x6018d7907543 0x1d8402202a4d0898f115f32cd4dc5a088060),B2 30 89 (Q 0xe2bfd4524409 0x7604020221e10ea450798d155f3b1f) (B4 1 (Q 0x1cc4950f7f40151a5acd9c0 0x764410455c2556a550999115df4a11) (Q 0xc38735440a 0xec2cd40450040d49a1131e2b3e874c9b887845) (Q 0xec9f8957540d 0x3b62110314122611ea650b995165f4ae3) (Q 0xf014c959bbf12a8c5eba182 0x76c420475c6818a9d4ca1732a2cbeb)),B5 0 (Q 0x629d3210ffc41f1601 0x3b2808499125a3526844c788cfa137045) (B2 30 85 (B2 12 834 (B2 11 0 (P 0x104c00ef105094d181) (Q 0x37391753880f 0x41104600b590a1c709553a86ccc896fb5a3273)) (Q 0x40a2afdaa504cb6129d81 0x776a6d0c997129f634040e4546b849)) (Q 0x402912ff27d82 0x201681db228e050295209153285cca892fa5a2271)) (B2 33 0 (B2 30 85 (Q 0x156e6506202a24f33943 0xeea06100c5d60913093536864cb894fb1a2a72) (Q 0xeb8dfb7618884e 0x58277061880704818ab916093536864cb894fa9a2a72)) (P 0x1608e51365282)) (Q 0xf29361630245250bfa03718b0f3c7f3605af8ef1f22801b8dce56f7e47e3ae327fe180041c3 0x102b14090fada227189332aa650b) (Q 0x1692172642b28c2774383bea914c1c545efff2809fefe43ee01a1c40b969484aadeb8ecc901aabf637b6a43 0x205628121f5a7189332aa650b),B5 0 (Q 0xf89d32295c9c3b1601 0x3b2808499125a3526844c78acfa137045) (Q 0x16b4e4948902858831d41 0x1db408251f42d32d411ea5d0a993161a1a70) (Q 0x9f4bb1e36044133087c76080d3d0c 0x1db4082516995508f52e854c98b0fa1a1a70) (Q 0x3f68ea7660245297268340691b6f9022c4e0542a0986c4490085411abfafa874795c4250a7e7588203 0x102b14090fada22718b332aa650b) (Q 0x1b104206d2b28c6039c97e3c91614c9e4e17f2801907bb17be01b1ca50969487fdbe276cc9004e8c076236a83 0x205628fac242718b332aa650b),B5 0 (Q 0x18e9d41b1485cff1601 0x3ae8084891059f51e834c58a8f9936044) (Q 0x8c89207820647b218becabbddc3 0x3b2810490465c054ea4d0898f159f426e) (Q 0x76950aa9f24f9cd1350609920cd53d0a 0x1d9408249f32d12d011aa4d0898f159a1a6e) (Q 0x8c89207820647b218becabbddc4 0x3b4814498475c2552a550999115df4a6f) (Q 0x18d2141f1485cff1603 0x3b48144a1135a552a84cc88aefa537847),Q 0x3edad100708464c1c01c68590fc261c6af5f40020680020c6e3c69f8603 0x5a2840e0be58a7312a3505,Q 0x3edad100708464c1c01c68590fc261c6af5f40020680020e1928d52dc2 0x5a083ce0be48a530ea2d04,Q 0x17ee76201c2c47d198071bc2291c5835b60e006284000c5 0x3e321e230e0a0e8a330aa2503] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem dA4(z:iW)(J:ℚ)(b:J+1024<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 256 d C E->0<=d.total 256 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):eEu z:=by
 have h:=pay ⟨85117823,85117823,-59301857,12294964,47013985,-59308808,-9652372,0,3918039,103986151,1409826,18680775,-26045660,383068,2475771,0,1322147⟩ (160231) (820493) ⟨by decide,by decide,by decide,ik2⟩
 dsimp only[eEu,iV,coords,cyY,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (4:ℚ)/4*h+(3281972:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem io4:adp .e .psi 512 ⟨4000000500,4000000500,-3999999980,824415225,2676397482,-3500812568,-610483229,0,229590892,1232778744,71010162,1032957096,-1472972983,2427107,141298505,0,79994385⟩ 0 46957403:=jC [Q 0x8b145408 0xa0a8f312213e759a82887041,Q 0x7ad8f0d88028380020bd6c786c5c5 0xa7a8f312212cd4147548705a,B3 2 0 (Q 0x1004400 0x3173a84404505b) (Q 0xb8eeff15712008 0x85be62a2338209c3a8f3122920a) (B7 0 (Q 0x24769eeedcc96c218b3830e70202 0x860cf79c548209c4a9131629a0b) (Q 0x88f0c62a1dfc58a79012df5a85edce81 0xeb54898b14de730d41657887844) (Q 0x1a4219c3c84 0x7caca4ec16021c3442354a98f155a1a0d) (B7 1 (P 0xe040) (P 0x1080) (Q 0x5eeb12e6a04a01c54b4c4 0x7ccca887ad23b258423d4b991159a020e) (Q 0x14dac7819da03054b4c0 0x768b11101a6122a64c98aef49a0a0f) (Q 0x13431c7a5d13e2632cb9a255646640 0xec9611a411ea5cc88acf45a220e) (Q 0x3977c3c49dd2311ea54489184 0x764b090f1a411ea5cc88acf45a020e) (Q 0xf482191de02aa12c54a64035c0 0xf45951d92c244823d4b991159a220e)) (Q 0x1529cf958d648839e97205fc8b 0xf94481113b05082354a98f155a1a0d) (B7 1 (P 0xe040) (P 0x1080) (Q 0xbdd586fba041411c54b4c4 0x7ccca887ad23b258423d4b991159a020e) (Q 0x14dac7819da03054b4c0 0x768b11101a6122a64c98aef49a0a0f) (Q 0x21bae4185d1a41032ec3e316eb5a40 0xec9611a411ea5cc88acf45a220e) (Q 0x22eade2f9dd4111ea54489184 0x764b090f1a411ea5cc88acf45a020e) (Q 0x9725cbdb21d9111cd3a2707dc4 0x764b090f1a411ea5cc88acf45a020e)) (B7 1 (P 0xe040) (P 0x1080) (Q 0x5eeb12e6a04a01c54b4c4 0x7ccca887ad23b258423d4b991159a020e) (Q 0x14dac7819da03054b4c0 0x768b11101a6122a64c98aef49a0a0f) (Q 0x5350a5c1d0a94d29d660ed05a0f1c0 0x43c2f20e38e34aa5cc88acf45a6144) (Q 0x854dd601cbe1c183545004c 0x764b090f1a411ea5cc88acf45a020e) (Q 0x42a6eb00210a45d0bcb7308008c 0x43c2f1c72c234aa5cc88acf45a020e))),B3 2 0 (Q 0x1004400 0x3173a84404505b) (Q 0x334ec867709008 0xf359310e2a2104e1d4798914a02a0a) (B7 0 (Q 0xbbf5753ee0c2f1c31b9d55f270202 0x21833de73a32a4104e254898b14e0320b) (Q 0x3df8a374e7ca83efa4318498f70b824682 0x7582214163c33ea44c58a7019e720b) (Q 0x25a1bb05fe7eb32637afd267649593f4da712e2b086c39106a5b72b924800e0d9149b6ea83 0x3117a0718b020d8ab31ea5408) (Q 0x2b92bb26de1e3cd2184a90c4 0xa359e760b011108d52a63c55810f41a1a0d) (Q 0x28b373226462b08942cb9228249120e155c655a0caff6168cf628839b7441de2645dd004283 0x3117a0718a120d8ab31ea5408) (B7 1 (P 0xe040) (P 0x1080) (Q 0x23690c61e17608958023f31e5e81a44 0x7cc244ec96122411ea5cc88ad025a020e) (Q 0x1fa8d4f6960c13e233056c0b02ae640 0x17ce41621a753264c57814f49a0a0f) (Q 0xe6a014dc8e4ca41032ec75bec335a40 0x178e39611a552e64456812f45a220e) (Q 0x1ed3f8a315e4c1437a42d63adf619ae40 0x178e39611a552e64456812f45a220e) (Q 0x403692f2c4a8c2ae9a42d63adf619ae40 0x178e39611a552e64456812f45a220e)) (B7 1 (P 0xe040) (P 0x1080) (Q 0xea0ec7c98bbecc92796c518b0e3d90e27280aafc337fd03eb0e1b05a94d7c92c0 0x3122c271d073d18ad322a5c09) (Q 0x1fa8d4f6960c13e233056c0b02ae640 0x17ce41621a753264c57814f49a0a0f) (Q 0x5350a5c1d0a94d29d660ed05a0f1c0 0x21e179071c71a552e64456812f45a6144) (Q 0x854dd601cba23fa43645004c 0x3b2584878d208f52e64456812f45a020e) (Q 0x42a6eb00210a45d0bcb7308008c 0x21e178e39611a552e64456812f45a020e))),B3 2 0 (Q 0x1004400 0x3163a643c4485a) (P 0x7ca3308695008270e28a09a8d31c4) (B7 0 (Q 0x15a8bf6b960c2ece3146aa138390242 0x858ce79a544209c4a8f3162920a) (Q 0x7190c520df32250190092137f8af5681 0xead4798b149e6b0c41457487044) (Q 0x5cf87bc37668c51d564198352314305e83 0x1f20cf2be440221c6a9331e2a20c) (Q 0x9fb219fd06dbf7e03 0x1c4c38eb95f22011aa4cc78a8f3da220c) (Q 0xc6fe9053c8219b4ef9013da36feec7a83 0x1d7204342a4cc78a8f3d06046) (Q 0x26113187afb810dae43 0xd9144c38eb95f22011aa4cc78a8f3da220c) (Q 0x9ec219fd06dbf7e03 0x1c4c38eb95f22011aa4cc78a8f3da220c)),Q 0x12ffebdb5204657dcd6a0fca0eecc84 0x3a241c65040a87306273c973cd9d0315b,Q 0x99efbc9352466c61321f730bf088 0xf8992acf198234e1901a8f30a2920a,Q 0x9e90d8f352466bcd0e93730bf088 0x7c4c95678cc11a70c80d4798514a0220a,Q 0x601acbb2e0cc1821a54ad733d1a41 0x6bacc238268e1d47985149e6a0a,Q 0xf99f37b5f890a17916ecf1fc2c6eaa6ed5e2f91ce4d78b860b32c448f4841afd258d56d4a81 0x30c7c4440e1a0a8a530aa3164,Q 0xf2ad8d25f890a172254261fc2c6e96407e30791ce8f708cb8b32c448f48417172fccf2d4a81 0x185be121e70d04c51985518b1c04,Q 0x5c08504638110045 0xf7c3110d5b274864882a8930627a07] [B2 44 0 (Q 0x44bee9434a4ec722afdcf2e00a1850968b35ea4ec04699ab2dc00a05611b0addb64bd40030f8ff82c8640282 0x7c073585a0089f30ea2961) (Q 0x1d8b309c66068a22ca0ea79108190c6 0x6a11c104b64e6d4598713df0a00),Q 0x173d47f180da891e948ccab399b10854b905 0x7446988c080c6d6c544983139f0202,Q 0x547428b2724ec022afdcf2e00a18bd7a1f2a002804699ab2dc00a05611b0addb64bd400310fb53f6f280280 0x7be7318520289d306a2160,B2 44 0 (Q 0x4e5c8942be4ec722afdcf2e00a185a342b355e4ec04699ab2dc00a05611b0addb64bd40031099d9fff740282 0x7c2739862008a130ea3162) (B2 30 281 (B2 11 0 (P 0x1d51ae20505902086c700) (Q 0x75b9b379e01502215a11881c0 0x1d523820ea44c58a4f91010d7)) (Q 0x3c772e1bd20ebe470e60781a70088 0xe98d61001096dd47989145f1a01)),Q 0x4c4bf3d888a9555d5309bf415c657fe83 0x1d21a8235efae0418106a2cc289ec2d33961,B3 3 0 (P 0x3a41040) (Q 0x8c6d89cbd168716d4ab04e00a18fad239751640db006fa7400a04d5eb679eee4b6a00319d2f58f5a00281 0x3e241c73d86a69885314b1d47) (Q 0x18033ee175168716d4ab04e00a19037387e2d1680db006fa7400a04d5eb679eee4b6a00315d2f58f5a00280 0x3e041873585a6789f30cb0d45),Q 0x7cc0663480286abfd4ce3345a005b52ac1380287db006fa7400a04d5eb679eee4b6a0031057e6791280280 0x3df4167318526689d308b0544,Q 0x783c5bd783910f1484 0xe80d2116f756f20a2be420205439831358d265] [B2 45 0 (Q 0x3702079f2a18ca1a31b780a4af734680 0x7586c603a8d31228be85ca8088685d) (Q 0x6f96faff54a9d358ac41a2599583fbeeec0 0xd811cf91941d621a17701d4698914501160),B2 45 0 (Q 0xa24e18ed165826bd3191c15efe9e642 0x1b4241f3b2a3b043f01d4898d1110005f) (Q 0x59182664d4a9d23aac4212c296ce236eec0 0xda120f99951d821e17f01d4898d11101162),B2 45 0 (Q 0x16e79b51b8028912101d707c3a395d00109 0x368483e765443f01d4898d14d0005f) (Q 0x16141a412a65d8e563186ac3d9911ff2c2 0xda120f99951d821e17f01d4898d14d00162),B2 45 0 (Q 0x5e2bdb14c028942ced190d99385740108 0x1b223df332940243b0054798b1493605e) (B2 46 0 (Q 0x4dcb5f3654a9811cac420b1d58a0eee40 0xec0da120f9995202c03522634444da59c8785f) (B2 31 1 (B2 33 0 (Q 0xe40034040c 0x76d6020512752e64c424e044876862) (Q 0x1b4cd43654413 0x3c4fbd060e416954a684495b49dc8c845)) (Q 0x2028b6e7e5cdc0 0x1da7ce8106e0aca9532220ad24de68c88861))),B2 45 0 (Q 0x584a0c2ac02894f5a6cdfed9385740105 0x358463e364c70485e00a8930a2685b) (B2 46 0 (Q 0xf8c7a5171a585ee4314cef206b55e680 0xea8d711af8d93a02c0351661c504d45908605c) (B2 33 0 (Q 0x1ea00440408 0x2c03ae23d020e2c0551e62c417d29b08705e) (Q 0x1b5504365440f 0x1de7d682c700b0c1353a664485ac9cc8a845)))] [(Q 0x1000801 0x8d63683cec05f),(Q 0x1000801 0x8c634838eb85e),Q 0x8e4215e9511462b642 0x75df22012cc36448d4798b11087052,Q 0x112a7b5daada252ac87 0x759f1a012ca3604854698914c86842,B2 30 204 (Q 0x801a30899275c3 0x7646d880a9331e22be64045a088054) (Q 0x6819bb85ce270d2b85d824404a 0x7ccb9cec1681b620021d4998f11590210),B2 30 178 (P 0x1d81b42018da0221e17c3) (B2 30 179 (B2 31 0 (B2 33 0 (Q 0x201448c983adc6 0x3b437441d4b993161f42c04605a889056) (P 0x1e21c8225061432321345)) (Q 0x1017f55247985 0x1d93005b46e082a953222bbe75d281088855)) (Q 0x8074fd3e86a8254c19a201191d8cbc762c0ba8622d8951633ba004f086b93024826bc31458468d8166284 0x180761083207d115a63d49)),B5 0 (Q 0x87f9945ee969185ab32045bebe26d8281 0x3b28086db13224b46a4cc788cfa137045) (B2 30 170 (B2 12 1653 (Q 0xc02f004804 0x20481b4064084cee845) (Q 0x141839bc1c650220f40505 0x77576232228306a6ccb894d0182049)) (Q 0x10b6baf2d60627125931ca235a03 0x1db40a448603155be122a64ca892fada2271)) (B4 1 (P 0xe080) (B2 30 170 (P 0x5d87746fb0340e25c0) (Q 0x500ec00 0xee20628224d6a8c3)) (Q 0x28d405f619bfee28c1c08029af827049da8b149c46038db4bd119c1 0x10432220412df7274899336a7b43) (B2 30 170 (P 0x1e041450871080634b8c6) (B2 12 1654 (B2 33 0 (Q 0x104966ebb371c0 0x7847208241646dc1ada2b813aa94d089efbda3277) (P 0x52c2)) (B2 33 0 (Q 0xeaf9ebd61c813 0xf0b83416390415529a113df7b415809dc8d04e) (P 0x52c2))))) (Q 0x49f64087f146705226b09276b2d26d20cd3a269881ff473394f640c01307f81c6a1d8303 0x102b1f2281206abeb4e31266554c) (Q 0x702048599f0a7054252a153b15686d214d464e9881ff473394f640c023d096b28c658303 0x102b1f228354243eb4e31266554c),B5 0 (Q 0x64b068fd04e6d1698574236f4f2d1b58281 0x3b28086db13224b46a4cc78acfa137045) (Q 0xc749c56f8e0ec624e9d425c5a8e4f809eac2 0x3b681048847606b7aa5cc98b0fa9380d4) (Q 0x2977a8f46209834440f6a793baa10cc 0x3e85d237449a1438855423d4b993161a1a70) (Q 0x177495ec495fef05b1d8692064ca4cd2041f384d1c89e6bdb5a6be80c0062486fbe0d2b0343 0x102b1f2281206abeb4e31666554c) (Q 0x237eab0a0f40af05152e325c3240d0ce206a9109d1c89e6bdb5a6be80c00b70e37a1823b0343 0x102b1f228354243eb4e31666554c),B2 33 0 (B5 0 (Q 0x6b9031979c6d7069858041c4616c5b75f06c1 0x3b080c6d31222211569d4898d155f3a6d) (Q 0xa5416a41725ac06bd3196b8003b18eda750b 0x3b481448047606b76a54c88aefa5378c2) (Q 0x15e39a18ebe4b26cf77e67faa285c27d10c9d578b0082c6f063e1c4f07167a1251c7b5814174a32c3 0x6e205624f9c239694df15e6454a) (Q 0x8c250b6623a7f06c70d24204d6d914ce382c3 0x3b6b79030c212b52e64c587d49c08a048) (Q 0x8c250b6623a7f06c70d24204d6d914ce382c3 0x3b6b79030c212b52e64c587d49c08a048)) (B5 0 (P 0xe200) (Q 0xa5416a41725ac06bd3196b8003b18eda7512 0x3c28304b84e606b92a8ccf8bcfc13b0c2) (P 0x1629461c62642) (P 0x1631471ac2681) (P 0x1631471ac2681)),Q 0xca99dd8d3002c352884463a00a244497441417a874226204c4800b0052e4467d7002c53d80040cb0e1856a60bec3 0x1b0f9588a1038314e62546,Q 0x25fcd98a79002c3f798cd2ae00a24cdc5cc3c46a87c67260e4d800b00f8acd3785002c5b880040c9b612f2f10bec2 0x1aef918820f38314a61d45,Q 0x654ceec69802c329442231d00a2624ba20a0be47211310262400b02972233eb802851ec00411580563b500280 0x1acf8d87a0e38314661544] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem fXj(z:iW)(J:ℚ)(b:J+2048<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 512 d C E->0<=d.total 512 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):eD1 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,824415225,2676397482,-3500812568,-610483229,0,229590892,1232778744,71010162,1032957096,-1472972983,2427107,141298505,0,79994385⟩ (0) (46957403) ⟨by decide,by decide,by decide,io4⟩
 dsimp only[eD1,iV,coords,dJP,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (4:ℚ)/2*h+(187829612:ℚ)/2*b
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
theorem dEy(z:iW)(pay:∀ (d:jA),oU .f 32 d->0<=T0 32 z d):cWx z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem f5f(z:iW)(pay:∀ (d:jA),oU .p 32 d->0<=T0 32 z d):eEe z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem cws(z:iW)(pay:∀ (d:jA),oU .g 32 d->0<=T0 32 z d):eDO z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem btm(z:iW)(pay:∀ (d:jA),oU .g 32 d->0<=T0 32 z d):bnH z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem f5j(z:iW)(pay:∀ (d:jA),oU .p 64 d->0<=T0 64 z d):eEi z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ij4:Rules53 .g 32 ⟨65146,65146,20,45,70,25,-2,0,10,-24144008,0,0,754621,0,0,0,0⟩:=rC [Q 0x2f141805 0x863e2,Q 0xc004a441 0x8a3e0,Q 0xc004a441 0x8a3e0,Q 0xc004a440 0x89bdf,Q 0x2f141803 0x853e0] [Q 0xb8334dd804010456081 0xd039c22483be0,(Q 0x17062a96008043 0xe70d0112f802f107),(Q 0x17062a96008043 0xe70d0112f802f107),Q 0xb832f7d804010856081 0xd139e228843e1,Q 0xb83409d8a4010856081 0x1c31a2229f0848,Q 0xb832a1d804010856080 0xd039c22483be0,Q 0xb8319fd804010856080 0xd039c22483be0,Q 0xb830f3d804010456080 0xcf39a220833df] [Q 0x290083c010a289c34d81 0x3a435052057,(Q 0x290083c0112289c34d81 0x3a835853059),(Q 0x290083c0112289c34d81 0x3a835853059),Q 0x290083c010e289c34d81 0x3a635452858,Q 0x2289c34d89a4020f0042 0x38034851055] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0xe110798fd4d41 0x6b09f7cc75086846,Q 0xa00dcc7ce541 0x6a89e7ca74c86043,Q 0xe110798f64541 0x6b8a07ce75487047,Q 0x5010e63cb141 0x6b09f7cc75086843,Q 0xe110798ef3d41 0x6b09f7cc75086846,Q 0xa011cc75dd41 0x6b09f7cc75086843,Q 0xe110398e83541 0xd414874885844,Q 0xb83406585a011d0045 0x6a8880b0f94e094e,Q 0x280474010bd66acd41 0x6a0870aef90e914d,Q 0xb83406585a011d0043 0x698860acf8ce014c] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem ali(z:iW)(pay:∀ (d:jA),oU .g 32 d->0<=T0 32 z d):aq8 z:=by
 have h:=pay ⟨65146,65146,20,45,70,25,-2,0,10,-24144008,0,0,754621,0,0,0,0⟩ ⟨by decide,by decide,by decide,ij4⟩
 dsimp only[aq8,iV,coords,agP,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ilk:a4N .skip 32 ⟨123466465,100855794,-197194099,45221385,54120302,-97852522,-28654159,-372254,30547724,115579012,0,13105296,-29156200,6402744,4890961,0,0⟩ 0 3201370:=aC [L 0x40c81b5c3c406d7345002a6a90d6322b1a8f5802fdcd94608de71b4180200186cad1449542a250153549c181,L 0x183222d70f101b5d51400a9aa23585801a2b1a2f5802fdcd9460040081379c6d060080061b2b45070d95c1429542a250153545c181,L 0xb5c3c406d7d4c02b14fe9622550a89438cc5ed1600bcc9ae182379c6d060080061b2b450c562a02981,L 0xb5c3c1412d713e502a6a98e9882550a8860c8ac6bc19c0bf7344a60b79c6d0180800061b2b4181154cb55055354dcd81,L 0x5380904dc8c11ffc5045684f305c0183126fd71453804b9829e96cc260d534b55b5c032daa6d4700a7009701c13b1633d0700884067cddf460b06253b181,L 0x21aac4bd8138cd2c50628df0d5804d6a1216161aab09422ea4d2a60c48783b45c0ef503e460043556101c11160e2107028001e87d846089ad43f180,L 0x444bfc50170af639832d70f0504f6a82d1806ed76c4617e918f1422550a886085ea88291c21f047b8470779c6d0180800061b2b41833e919f36089cf31c580,aDz,aDz,L 0xb5c3c141ac8177861b9fd27d422550a8860539e3c81802e1bc5860604a4251801cfe93e070779c6d0180800061b2b4182265efb76087c94a2180,L 0x2214b4060633a02c01c68ac6a3d6086ff1f981c48f968bc0700456351e8201a6d547007018040125181c07046c4d36d5c022b1b51870970dd2a180,L 0xd7d874181ccd9bde871bd135515822c4fc8187047b953981c036c0fa88706e2178df1c01e89aa8a08044209c17020098100740435c1c1355a14b570455a62f61c0] [L 0x24783ff2481232559a1812453d2d6080cfccb53b720231d58a70709cdc62531c113c67822c800ac0bf1382022decf7a64804630804b90373870c5f1904d5c0,L 0x24ab35f19c5215ef04606eb734ac9c36f66f420708decde85821b673bbe7158d464631c15e10047bf3c31c192acd7c67050b0845ddc0,L 0x24783ff2481232559a1812453d2d6080d2c441a1f20237c4a33d709cdc62531c17e84688c70c883b183120118c2012e40dce1c115817e2708070f48c9b5c0,aBD,aBD,L 0x11aeaaa471110a5a141119d016070c6f63a371c216c3c9c608dfe3f3181c61e72c600536aa381c2190fb86470700024a303860ae1ba5541,L _hp,L (iY _hp 0 0x7)] [B2 45 0 (L 0x4e1a1c860c417ad39720013b485e07184a1fa5f7a069da42f511008a8671c2d42e5a48701cd65f039c2e872a658707704029fac958708a4269b580974672e87050accf025c0) (L 0x7f651a5820461fb8586045cfdd036a06feca34b61141d7ad51c219b32ce0a800848f7b19c21239dcc088044508034aa5508709df5b9f55c01418e208480721334ca5c0),B2 45 0 (L 0xb5c3c40c4bd6e99872b2060962d304e41423132f766034717fd4221cf83460480061b2b450d24bc494023254a509bce36940) (L 0x46baaa90204442968060440b090d82068d7555261c538ab59ba00170dd2a070ac8d19c91c1c0100928c0e01c337f8fcc0701cd1fd3a5c07f7545a4705cd1fd3a5c0),B2 45 0 (L 0xaa678450c544776a9c7286e5a8772dbb71291822b60de2270335cbc65821fb28b0c70478405b9788c60c7448b698134b7ef0605bb7129180) (L 0x55808f882041dd21d8605c4d3f5e9c6ab011f161061f3ba51c21fb00e4a70285830998258c0b8887055040100751887114ccf9155c011cc8ad84805aec34ba5c0),L 0xd08a98c1c3f2d20c58691881c3aa6784504a1b96a1dc91137c41160f47b75c039a28e961078405b9788c60e2f7500982,B2 45 0 (L 0x663e1c50c41a7f519c71842365172d283e0e1819e5f7a5005b88c879c0855415f6084c12e751c112100dbd2151825bfc470601283e0e180) (L 0xaecba4861b2c3d0140406230960c8852d141816121b619961e9041bfc7e660b89918d980b86e955098d0291981600049460718277e85706006ff1f9980)] [L (iY _h1 29 0x7),L (iY _h1 28 0xc00000000f),L 0x663e1c50e19bc049801512fc0618419c0c9dc6a897e4132ee1fc182d639b096005622d879c21fc041c4704484036f48546094fd5ec9812702a63602f25bbb181,L 0x3982efc60cc12b6c09c05dd56ea07198f335a1dc62eeab75608bce85509c1dfe61df0708481c08e5c0113c927ee80862c42999201a21007ba62bd1c334af85cf70043829a03201,L 0x2214b450c9d6011980176d48061937a55f586bb6a4411671b1418232e7df36020d0052982bf354ec605800125181c60c6ff1f998113277d96017eab89181,B2 30 11 (B2 11 0 (L 0x5ae1e1431f6f68461f08d0c6aba42b36084aa151181b609f2860c421c8ad1c440030d95a1442feaaa5600686adf21c1f9a8f906004053dee1c0) (L 0x8852d1432f271c661d434c4ad832b02bc860dd4b7e9411bfc7e66059634861821a6d0d96025b5624982cafbab4605800125181c61069fe2518086d5cb46084557ac21c0)) (L 0xdcfc1a060731f0e143bfb664500cb337301c6262323bc71cc239cb5dc1a7eaf646045b4fa791c318601c80709fee4aa21c124101b7a42a184639507f6090b6f33f1c0),L 0,L 0x33e474d61c1287895c6129fed5459c62c0802ff701b66d2dbdc56e4d8b960884ef5849c2d7d874500693f8415c0ee53391a70caa0cfef1c17210057032851c336cdaa8170971ae4cf1c0,L 0xccb37ab8704bb71de18396b1bfc600e3c1e018051587ccc715a1eaf3c1c0496ac64c71471e0f142267b2dc471046097681200c58e37461210401930126870892d5a2c5c2,L 0x16b87801837dbda10071c4a61ea702073455c5e6052a854401c12f7b5ac07085df27c00200b2e719c0705a2ae2f01c2100200c3656801c2ab9c88d1705521d5145c1,L 0x5ae1e1431f6f68461d59030498912a854461177c9f01802cb9c6760468ab8bd8240030d95a1421210d1760397157141,L 0x2b8a9a4604b5c3c1433eded0861e530f539892550a886045ef6b5982bbe4f8060165ce339813455c5e60a000186cad060881b49cd81] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem bm9(z:iW)(J:ℚ)(b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:jA)(C E:ℤ),u9u .skip 32 d C E->0<=T0 32 z d+C*z.mix+E*J):cyp z:=by
 have h:=pay ⟨123466465,100855794,-197194099,45221385,54120302,-97852522,-28654159,-372254,30547724,115579012,0,13105296,-29156200,6402744,4890961,0,0⟩ (0) (3201370) ⟨by decide,by decide,by decide,ilk⟩
 dsimp only[cyp,iV,coords,bIq,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (4:ℚ)/2*h+(3201370:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ilt:adp .z .skip 32 ⟨201711089,100855794,-197194099,44644284,54697403,-97852522,-8768961,-372254,32564126,146808376,0,21465240,-50195817,0,6953599,636422,730746⟩ 0 0:=jC [aJE,aJE,aCq,aCq,L 0x1e0ce906720608ffe1811f8f1a627005e4e0756a051e0cc6a604a516661801c2f09bc70de7409839c0b8a4efd4700f0663501c1cb730fe470510422f6386860075d4992dc1,L 0x3cc42de67048e00ee1813efc1c22700868a36dea053cc3fb5604f2c6961802972599c70e05a741b9c010f892474801e61fda81c112b30bd04805904245b07a86008c218d2dc0,aCz,aCz,L 0x545bb361c42d70f05044c23f61802ee6e0207145a0744d814db030500d434fe18215e67c60704e962314017ecb5887045fbdad21c18011681d53d805933d0501308f9141,aAN,aAN,L 0x35f61d06068539ada1c02f06ee4008144a68bb35c15c41390600fbfeeda1c1117681ee88084441faa120025345d9a080471b13d962019810923b1acd8069ed8706007619b8d9c0] [B2 44 0 (L _hq) (L 0x1c669650df0909a58791adaf460053cf2c1dc7308e1e50084a11ed85e970906601442953d815008df01894192a6a9502d95d5ad80),L 0x719a5850c7c242691c7246b6bd07014f3cb071c7c2387850212847b1853a5c2418701a4a14b58114108b65756b1c0df01885036c0403d80,L 0x1637fadf8810bb71de1818c14f17c700a35b7180202a43d236870840f79a2dc1501db18600dad6a5f1c1563ef9c470c75daf9ff2028410b15dcd449c05bfd6e8600fed97d4dc0,B2 44 0 (L 0x143446081c47cf6945045d634ba9c06ce7a100714a1a23058291e46ea60450b8d199c354605c1a7085842d5a484503d539f1402f6491560483a4ce0dc0) (L 0x7efb359614719a594190f7eb860053fc9d0dc8212847b617a5c2419805e3c2c4605402308e1e500df01894113439b1602d0d82dd80),L 0x29be82011c41602b44605072f1b09c0132e9dd0080955cc7471c27e3692960496855d18019b26ac270480cf2739c0c89204f870b5478e6c9c23e10bc4a1629802b3518c602163f20581,L (iY (BH _hq 4 315 0xffd36e8000069a555) 2 0x1e9a5530003d5de952098b54811d662936708f1f0ab75d07a92433e7),L (iY (BH _hq 12 306 0x11e9e4d8000e15358b) 1 0x6006239a39e8fb5e22bc65bab1a2879eaad16734f4fd89e9e10d91),L (iY (BH _hq 12 306 0x172c5dc8000e2d8ca9) 1 0x4891019a39e8fb5e22bc66054042879eaad16734f4fda9e9e10d91)] [B2 45 0 (L 0x110a5a060cac5cef81c73fdd39a070382bd98c1c91d221206013205755823eaa3e48702c0a25e182604280c0708c040f1ce1fb60885cdb8180b59598160847ce41d9c0) (L 0x20516ce81c4110a5a0604cbc15f41c0ed9c4800715028b675831d2212060d907af549c119d9c3a07047ba2e031c2301004f93df41c221736e060098e617bdc01092188c704a02e9c3dc0),B2 45 0 (L _hr) (L 0x158b9df01c4b5c3c050487d63f81c09e683000714ac5cef983136c0c060ccc149409c1113bd7c0704d03cb471c22010c5933d0181d434fe06008562c23dc02a80181c7048a3dc53dc0),B2 45 0 (L (BH _hr 8 0 0x19411450073c5580402f6458f7437c342dbed87b165fc00fc8e542917baf16c1541aaa197fb9c1218344c7cd6d)) (L 0x201cecd81c49f0b4850476db7791c08a9b2a0071500e766d8310fe8a8602e6b979182b858e407c5173218151b43288708704313835586089f7cc80dc07e620ac0704d228023dc0),L _hs,B2 45 0 (L 0xff9b4650ca1972089c73bdf66067034a91bf35cac2f68326006d3fc39806774021600ca0a4195c0bf82fad6099084c5fdc22d1087d70dc9809e2d8cb6004842ca21c0) (L (iY (sD _hs 38 476 0x8600001c3) 6 0xe1804a1177ca7ae4e87bb66e2868556a37a935b57781c6fe140b0461e4846626add809543f35))] [aSu,azU,L 0x522f3c90701058ad3a4204aa67840609920d6f682051bcc305170448d52d01c0308118e57049fa910102021e9b64ae0800b434df342019ca5447070c780809670953b70853a09301c5,L 0x1469bbd18362001d9c700515b68f820722eca60568168adb47d818b989646017d4f3869c119bebb96280ae082069802030645f2808928d0979a02e610a81246718134f3d7f7700557a4fe3a01,L 0x1b651430700572e468c20438cd2c060886047a78205944101b608808432ddc1d4e16ac070a8cf30e81c0f0467ef0704d0dc5b41c3a010088be0aa5c26f80c406018470f0185,B2 33 0 (B2 30 11 (L 0x442969432b173be6212114c5c373b5d6084f93df58190440dc60c45fec875c5300885cdb9401d2212504a0cda85801a059bff7084712cdc1c0) (L 0x285c4a541110a5a50cac5cef987329668f603030223186354e1a56044f93df581169ad7160d0b0ae2585300885cdb9401d22125052a80cd42e45109b6011c4b37180)) (B2 30 11 (L 0xa005c08602c400c00c801600e800) (L 0x4aa20d504442969432b173be61cbbe1c9d80bef18d8618c88f8a98113e4f7d60465453fd83457931760b9fbc00d82300885cdb9401d2212505477081441cefb45150a3566980)),L 0,L 0x22cfa64b1c11dd21d860cd8b21331c03271ec20701a84ffa9853365a0ba70071641dbca051938f61604cbee7e18022d0b1ac712a51a45e9c03809a6a471550423a8a00860478bb083dc3,L 0x1a4b4ad01c11c6696060cb0c23881c052e2810071898761429c01908dc416814a5c502181308e1e060084a11ec1c1151f8b4870a40442389c0431682c8715404237c06206005e674a1dc2,L _ht,L (iY _ht 10 0x106522a280124c17e67),L 0x1b6514301c0572e468c08138cd2c018286047a780814944101b1c118470f0070042508f6020135385ab00808a33cc3a02003c119fbc080743716d01c32802086f80c401c0653ddabb701d89c40180] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem ceb(z:iW)(J:ℚ)(b:J<=0)(pay:∀ (d:jA)(C E:ℤ),ule .z .skip 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):dIN z:=by
 have h:=pay ⟨201711089,100855794,-197194099,44644284,54697403,-97852522,-8768961,-372254,32564126,146808376,0,21465240,-50195817,0,6953599,636422,730746⟩ (0) (0) ⟨by decide,by decide,by decide,ilt⟩
 dsimp only[dIN,iV,coords,bIr,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (4:ℚ)/4*h+(0:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ipv:adp .z .skip 1024 ⟨4000000500,4000000500,-3999999980,731563495,2546254167,-3277817522,218838687,0,2180425726,4000000010,54709673,404789421,-2180425596,4000000002,363404287,0,0⟩ 0 0:=jC [L 0x4c29f2bc714704b1e8f8ea070162981559c281f6a77c70440515a91bff700ae6b15ddc1,L 0x2f92997b00930f47c7a402044c66e4961d3f6d499a02401319b9240090585e3f6740241c0109319b92582103ed4ff4090045b133250241,B3 2 0 aWu (L 0x593f6d8d8850d89b17f6203edcb2402c8024fc4e818e02144e8a2b60904a0443626c5fd8804ac26a855c1) (L 0x745436f77a29122f7da3118086b33f58f0d28376823f6fb60a015dae889f84282a0cdefbaad0a044f30c41aeff53df45a045613542a0240),L 0x130a7caf08515a91bff1c37a3e3d2070058a604ae202207da9df08050022b09aa15704ae6b179dc1,L 0x911bd25084c29f2bc21456a46ffc70de8f8f481c01629812b880881d26087a01400cae6b179dc1,L 0x2c2be1b97244c29f2bc20d56a46ffc70de8f8f481c01629812b880876ebaf0de01400cae6b179dc0,L 0x1e845bfece2402d41a50dfdc0b0de845bfece242bfd10401cb8a185b8fffd2b6421cd01b058b78b0a9a21c3cbae2815645f53841a4b00786027956342c1ace0a179a9e0b04552210423c2a6459839b05b6e9d00605281,azX,azX,L 0x7d85a45aa2411810d2f4850a087d85a45aa24214626376ea8a188393b454e022135c76c778a048226e9c02028093cff9a2289058d59e41ec328040e4b5049b0a071d0aaf2678281188830c855ab16632e83,L (iY TP 117 0x24e713d3d),L 0x596e4245a8281f1aebe9222ca08596e4245a82821057bfbadc20b185cd7cb22b64216dd6f2981c4b0464e4e9763bc2c245c97aab04b8b00b554dfb6cb02c189309a740910b04438f102166e07b45fe8b04b37c8a8e0e40] [L 0x13e68aca9c8a2c11f6b1b058dd0b0219ab17784eb0300daa50772f2acb087dac6c163742c21c0d5bc6b3c30c18fafa0f744b2821695a9927e144c01ea4bb2dcb128016d468165b270c021e07e3ae51c430510aebc50d838c45bc3c66c1,L 0x3274a06f948a1c9e393ed202286f27dc1747084be58b187f2809539b22008019cbab5456032b7e76e4880b8108238ec281b2f8a044a856fd396e80,L 0x3316dac6f00280239c635b5a400c00739abe961002c2cc5b6b1bc00a097a940c880002c6fe3e8ae58f9095d46e36fe002c01fdcca840091d0200102105f52995f000c05ae4436722802c0,L 0x1127fa9f536281e87a36b430901116e7606c502c0635c2b7e7d4a0ba1e8dad0c242ec272abddd0a18809685dc6e42ba81574e63ca012106a842f2408a821c03390a0117c201e65bc2c589c4310c806558a71e81,L 0x67702749298a3012f435097d1d0b0040dd636c9edb0340138b0682a82acc08bd0d425f4742c23ab5b9a419c30c19ed4330f3ad6822d2d09c573144c005212d3b05b12c111fd3fafe4c580d14857af14210c5c16463e70c070735f23a0c66c1,L 0x2e94605ec68a2c118e27e3a15d0b0209e0f1e1ecb0300a660211732acb086389f8e85742c21d24209347c30c18f74d3741d7a821695a9927e144c0275ae1926b1280ab71ab26ca70b021e07e3ae51c430510aebc511838c45bc3c66c0,L _hu,L (kS _hu 683 0x2dc0920787 58 0x1b6837c110e000000000007)] [B2 45 0 (L 0xd6506a65002861223a59258400c1ec358577a4c02c68e5166a7129110fc2bf80d3dec2adf9db9200900ca7952d44402c550a00400a4d5dccb0426c3debed1ea609a09477273fb6c02c0) (L 0x3fb9950800918662db58de002c036e0c580d3800c02f235a3e84002c2198b6d637800b0af52819100002c61bf38870e9ea10ab2502a5c2c6c282c009af0800b06ed30e5cdc002c4810004020f68c439fd3ec3db2be8ec7f4fb08417d4a657c00300),B2 45 0 (L 0x6b28353280286911d2c92c200b1d61ac2bbd2602c64728b353899106c0985831ddec256fcedc900900653ca96a2202c5285004146e42c8a2ce26c0debed1ea609a08a3b939fdb602c0) (L 0x16b4e16750b280da1277231a28b00c2a9de50ab66c25ad3859d42ca08ad04243829a2c666c4fcc45291ca8458b603192c12edb7ed20d7bb1081175052bb0badd27a3b015e535ee67a32c0582efeb5b224b055e535ee67a32c0),B2 45 0 (L 0x2f2b9558600a1846b08167a474307a67f4743c8ccb19f52f12cafe445590f44299e3b0ce3319271e5e2c54eea84145513aaeb5dd6c12b846a919db8b055643d10a678ec0) (L 0x607c84acf8a80d76c1f7d73fcb0c607c84acf8a8213a002b685d0b190aae45f95a441ce80cf77e5db08711ca4a8b2a811f0078514885b044cd623610a4ac2155a34195beb473f4ccec01221b2df8764cc05cf8b7b1d4642c0),L 0x67908d76d243f2c749158804bd0010113e3e33a9808bd001022079453c88186468c713b08258729052831195d60433101142c24f3608,B2 45 0 (L 0x8d82bf8b200a18d3c88d729c743071f30a02102cccc185df8d3326368410024b03eb1e3c04ffa769539dd6c1a9e55203e578b17b1aa10380ce49c5bdb8b0040092c0fac78f00) (L 0x123ca178400a006d66bec5c323f059b9eecabc00a007f454871e70030045e875450800b0a6e7bb2af0028266c46d8a0000b184098b0c523e845751b8dbf800b0be7e646a1002815da61cb9b800b110200103106f78b5b0c8fc015d46e36fe002c0)] [aSu,azU,L _hv,L 0x2d1829ace8e42c48fb2c615e00a09dbe678c0190ac64c56f93b9f9091c7996ce5de2c2269c6d0a2a38b047e872477d8cac0b47144b542b8b14d2221045bbb56f8073a01627773ed51c2c1,L (kS _hv 312 0xc2d6712d 70 0x4c24e115d),B2 30 358 (B2 11 0 (L 0x36effd521c7c36984184d1b4a46e0256a46ffc704433adce82032aca8c1888150055ae10f35700d45db9482011b919f900801e89729e1c0) (L 0x36effd521c76f426b8871d60e1954156a46ffc70515f366c1c31a3ff928880abbe5621824014bb1372d5c014024872080858386500200)) (L 0x188dc9a81c52933fdfd881c499822fa20726a936c2f80440fb53fd201476c79c070cb6ab16662022e291e89880b0053416311f708dc8cfc80200),L 0,L (iY (BH _hv 54 248 0x26755638993) 0 0x28503b1c9992b),L (iY (BH _hv 54 248 0x26755638993) 1 0xf4281d8e4cc95),L 0xc48b4d6ebd7b6344172509e99b4d4c0875a6b256e198f746121f6e8f1b9eb084c1439a54cf84b4039600cbb1ea7b0692fc0c6086bef01aa41341799c67c00a4f4585e71a46b45e0c9ee51662e5bafc4b36301,L 0x129c65b897b7b634415a37a7dbe4d4c08b1c628ee0d98f74618e58cf0c876b0872277cdb8af84b4083f339c4bea7b07a0057ef96abef01f7a0a7cd03c67c00f58cf33f51246b4515149ee61262e5bafc4b36301,L 0x1949e20d41000c1fc4285f6c0802c6719f30206c90a628ec523d002c045ebced8e00a050d0f214b9802c14dd52744be00b0050d8e05e470030570c0040c99155079146ec1] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem dEB(z:iW)(J:ℚ)(b:J<=0)(pay:∀ (d:jA)(C E:ℤ),ule .z .skip 1024 d C E->0<=d.total 1024 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):eE5 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,731563495,2546254167,-3277817522,218838687,0,2180425726,4000000010,54709673,404789421,-2180425596,4000000002,363404287,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,ipv⟩
 dsimp only[eE5,iV,coords,cy7,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (4:ℚ)/2*h+(0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem igX:Rules53 .p 1024 ⟨157709071,133235011,-245700226,60459015,62391223,-122850098,-39727615,0,18951987,190121014,0,16248159,-30163671,153171,1228145,2521983,2947544⟩:=rC [Q 0x46148405 0x9c98920e212c952e81885041,Q 0xf19c25b002421000307c67096d84 0x522ca21615e62c83884a65039d2,P 0x1c2b1d4a9080ac70646c4c40930c2,Q 0x86ed6fd8886ed6fc0080901084 0x512c852c4242b9c198723a26a05,Q 0xff35fd48ff35fc0070855882 0x4cac652841c2a9c098323225a03,Q 0x179ce5f98b5fc2120c2333edc0 0xc811271261c8289c81885058,Q 0xe6a1ded8a6e63364fb80100085 0xc811271261c8f89c89885058,Q 0xaa1031c56f3582 0xf702f9cf21420260c8d898b59020c6] [B2 44 0 (Q 0x28be38362900483 0x1688c50a47248acc291912dee200) (Q 0x6005a4d15d41 0x58a7242acc291912deea00),Q 0x206ba954a18020490edfb81c1 0x58a7266148c896f7104055,Q 0xa0e00158c00c4876fdd80 0xe7a2411232a61c8d884f7163056,Q 0x3d6ecd0a22104a31a0e180 0x168114188218e44c1917129eda07] [B2 45 0 (Q 0x101183cc6940 0x16388bc0731247c4e7c48088505a) (Q 0x6010a9b94125dc2 0xb1ce988bc0731247c4e7c28008505a),B2 45 0 (Q 0x2019f7bd7d40 0x16488dc0731a48c447c88088605c) (Q 0x4011128064bddc2 0xb24ea88dc0731a48c447c68008605c),B2 45 0 (P 0x5922348605cc0731a48c507c881c0) (Q 0x246da95888047 0xb24ea88dc0731a48c507c68008605c),Q 0x7a12d405 0x1f01c014931241c425969a08505a,B2 45 0 (P 0x58a70444c8b894f80840589878080) (Q 0xe010533c5525dc1 0x1129629d11138326148d7be80084058)] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0x5012c3c25d581 0x16408c0b6708a7cc5925111f1a0b,Q 0x700fc4e29fd81 0x16388b0b4708a74c4923141f120a,B2 30 409 (Q 0xabbc97981301e7f9380180 0xeb20211a10d6ecc790d115f28d1) (B4 1 (Q 0x1010af0b4145 0xb30eb88299322223be77008b48785f) (Q 0xcae00254c409 0x1d6102808a010d08b32243c467c8b2d4f26c) (Q 0x1f84b917a062f2e61140c 0xecccb915125f3ace40c50490887) (Q 0x726636c60e38efa7122021c6f63d7f29146020c4a58be2e93810726636c00242 0xb85031517d332e45449)),B2 30 358 (B2 11 0 (Q 0xaaec7e18bfcd13c520408 0xeb4c790d14df2b0040643460844) (Q 0x13b503c5885012c3c40a583 0x1802ca3aa474424c790d14df2a0d)) (Q 0xc00c4939a8d83 0x3a8804404c690b149f12c94d45908605c),Q 0xa96b454d5511697fb2511c0 0xb214d08c0b6834e1cc5925111f1269,B2 33 0 (Q 0x286c8936f99fa870f007 0x2c0192235071c198b24e293e25369a8a7844) (Q 0x7944c64a9063c618904e 0x5825084a2123913324d4597d2a893884b),Q 0x2a750694d15520701038e3dc2 0xb184520b38130e4844f7c0a6133859,Q 0x7a4f5b587b3f2cc4008104000c5 0x442cb0b480ce094e989246283e2,Q 0x4004511ff9d82 0x87594824e0cc392113df0859,Q 0xc8ba7d588803 0x432c90b0704a64c291f139f0208] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem aZG(z:iW)(pay:∀ (d:jA),oU .p 1024 d->0<=T0 1024 z d):aU4 z:=by
 have h:=pay ⟨157709071,133235011,-245700226,60459015,62391223,-122850098,-39727615,0,18951987,190121014,0,16248159,-30163671,153171,1228145,2521983,2947544⟩ ⟨by decide,by decide,by decide,igX⟩
 dsimp only[aU4,iV,coords,aPl,Ct,coord]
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
theorem b1x(z:iW)(pay:∀ (d:jA),oU .f 64 d->0<=T0 64 z d):bRe z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ikl:Rules53 .f 256 ⟨48460301,4988350,-98951796,22731854,26744169,-49475883,-8732230,7994089,12183109,93963976,0,1011851,-19506515,0,1362304,0,468580⟩:=rC [B2 42 0 (B7 0 (Q 0x4031aca9650e80225940 0xd613eb3263c45616a690485b) (B2 30 0 (B2 31 0 (B2 11 0 (Q 0x4614840b 0xa2995121802cf53a83088047) (B2 0 (-1) (Q 0x103577964440c 0x407ca420684cb892c3d4fa0d) (Q 0x10117cbd9d47 0x204cb892c056329e41a47c67890))) (B2 11 0 (Q 0x40366e5f0518982f5540 0x512cf9951218729d4186048805e) (Q 0x4031ace46519305ea940 0x512cf9951218729d4186048805e))) (Q 0x80335943251050046a580 0x536142644465b88286608d)) (Q 0x64ff7b992502193fc90181 0x1f188e61a43e64c4753882ca1045) (Q 0x64ff7b992502193fc90181 0x1f188e61a43e64c4753882ca1045) (Q 0x64ff7b992502193fc90181 0x1f188e61a43e64c4753882ca1045) (Q 0x64ff7b992502193fc90181 0x1f188e61a43e64c4753882ca1045) (Q 0x64ff7b992502193fc90181 0x1f188e61a43e64c4753882ca1045)) (Q 0x5dc8465fdc56644c10 0x1051902316a4cf89ac4d51a11),Q 0x9550d0b918eb03707f842 0x1688c539c41c204c1896f194a203,B2 30 31 (P 0xe810b18e2040) (Q 0x29f45b9434baf338c04 0x1cf100c0d6384a2c842e6144d7bee754b205)] [Q 0x6f113f99c112103faef1ed82 0x710203145ab30625bdd,Q 0x1fd9e70071e80237001c61c7192762067a977402002bbe730070040083 0xc51ee20239258a25cc1,Q 0x81b33d58a100205aca960180 0x58872260c4a7b6a4d03854] [B2 45 0 (Q 0x1010d2f0b540 0x603989139f13075328088505a) (Q 0xa05459a9c317f212e0628c19c0 0x2cef81711d3c07312273075328084585a),B2 45 0 (Q 0x3012f231cd42 0x166b0921980e634447c8a6d0005c) (Q 0xda57f69dc18e543ce60d5447 0x2d2f89721d5c0731a223095368084005c),B2 45 0 (Q 0x501b54afed40 0xb3701cc68a0f8984a9b4045908605c) (Q 0xe1465d581d4a806a60dfc47 0x3e25c6754b260398d14184a9b4046a44005c),Q 0x4bb1506191deca0080fc0085 0x3a6b2d00167989109f13a060ea653405a,B2 45 0 (P 0x2c9894c154b9c1210163064c27865800) (B2 46 0 (Q 0x1417f0801c330020cf9672cedc0 0x2ca3a4c1901166c0330e26be173ea6133859) (Q 0x8b6c068ee1e505fc20070cc0085 0x3a6b2d01967c03312203e2740c1d4c85a))] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0x4e72614ccb3a0b51c5446 0x2c811852e62c447c6e854d04f,Q 0x9d40bb994700d87f68a581 0x1f02c75325884584e3853122820a,Q 0x1a26210c546ced51dc07 0x16488d536530281c398d111f23a2,B2 30 89 (Q 0x413134c407 0xea88040443021cc68a4f9184a90) (B4 1 (Q 0x1baea09980ef567f464ec09 0x700758413e44085988704599115185a92) (Q 0x24dbd450c08 0xeaaca40450040cc78a6f95d1a9c4d66a886045) (Q 0x92d5f55c500edfcb1147 0xec4ca8acf9966a9f40c50448060) (Q 0x5c80d851d775d394713113304032a82745104c440142 0x61a840e329f0a8f9a2b4ca)),Q 0x193fbc7604406 0x1d44005a04710a599316223e3742a6934843,Q 0xa5dbc1d846910b840516d83 0xb214d05b29e231071e998b145f1ba1,Q 0x3f3bd0e07191543d5185340fa2414e9008aa1ea8020619704404ee9da4d2ee42 0x31858c4291394d7c2e7e27cc3,Q 0x4e72614ccb3a0b51c5445 0xb1c45a0338252a624507c4e814c84e,Q 0x4e72614ccb3a0b51c5444 0x16308a38252661c4f7c2e7d4c04d,Q 0x4e72614ccb3a0b51c5443 0x1628893805226144e7c0e794b84c] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem bAl(z:iW)(pay:∀ (d:jA),oU .f 256 d->0<=T0 256 z d):bnI z:=by
 have h:=pay ⟨48460301,4988350,-98951796,22731854,26744169,-49475883,-8732230,7994089,12183109,93963976,0,1011851,-19506515,0,1362304,0,468580⟩ ⟨by decide,by decide,by decide,ikl⟩
 dsimp only[bnI,iV,coords,bnP,Ct,coord]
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
theorem f6b(z:iW)(pay:∀ (d:jA),oU .f 256 d->0<=T0 256 z d):eFe z:=by change (0:ℚ)<=0;exact le_rfl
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
end ProximityPrize.SubmissionBinaryLower.oG.Frame
end
