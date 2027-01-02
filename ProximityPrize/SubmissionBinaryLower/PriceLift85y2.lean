import ProximityPrize.SubmissionBinaryLower.PriceLift85x10
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x18
import ProximityPrize.SubmissionBinaryLower.PriceRate74x20
import ProximityPrize.SubmissionBinaryLower.PriceRate74x14
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x32
import ProximityPrize.SubmissionBinaryLower.PriceRate74x17
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x34
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x47
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.PriceRate74x50
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreEarly60Part0N71
set_option Elab.async false
set_option linter.all false
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _hc:=0x154d38282a065b45db40580e7df84bd9c25f2cc1d60845cc857ea012e021807a801b2ec5e63602101c886e30904c0c80cfa384b07108ed6540dc0
private def _he:=0x803600880810054071000801
private def _hy:=0x719bd62ba0618790594f80d62f02549c221f2b626097442c7f9c1e99ce08070090f974cbe00476b2a06705669febc620110120114da0641c4
private def _hz:=0x2a7000500818acf15fe02062a700056122c37f401c22b10b8dd28008e480c01c22f396775c80460080676a580070b6e5fff5dc023821acdc80459a97f35e00
open ProximityPrize.SubmissionBinaryLower.Fj ProximityPrize.SubmissionBinaryLower.Fj.O9
private def cqc:=L _hc
private def cNB:=L 0x39a5caa01c61cd2e0f608b967fc01c3239203007038954ee01c01cd2e0f00804483485e02008010089e32001c23b72eb8f700e6974601c3
private def cqR:=L 0x231286440106c19262172cff9435aeaeba600712a92982241a42f60040044f19050f9a5c7941
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open jZ.jY
private abbrev T0(g:ℤ)(z:iW)(d:jA):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem lS9(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 16 d C->0<=T0 16 z d+C*z.mix):cis z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLi(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 256 d C->0<=T0 256 z d+C*z.mix):jY9 z:=by change (0:ℚ)<=0;exact le_rfl
theorem frZ(z:iW)(pay:∀ (d:jA),oU .f 256 d->0<=T0 256 z d):jZa z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTa(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):ePK z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLj(z:iW)(pay:∀ (d:jA),oU .a 512 d->0<=T0 512 z d):jZb z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLk(z:iW)(pay:∀ (d:jA),oU .f 64 d->0<=T0 64 z d):jZc z:=by change (0:ℚ)<=0;exact le_rfl
theorem fr0(z:iW)(pay:∀ (d:jA),oU .p 128 d->0<=T0 128 z d):jZd z:=by change (0:ℚ)<=0;exact le_rfl
theorem dsg(z:iW)(pay:∀ (d:jA),oU .p 16 d->0<=T0 16 z d):c2g z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTb(z:iW)(pay:∀ (d:jA),oU .even 128 d->0<=T0 128 z d):jZe z:=by change (0:ℚ)<=0;exact le_rfl
theorem eeX(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 16 d C->0<=T0 16 z d+C*z.mix):cCg z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLl(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 256 d C->0<=T0 256 z d+C*z.mix):jZf z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLm(z:iW)(pay:∀ (d:jA),oU .p 512 d->0<=T0 512 z d):jZg z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTc(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 512 d C->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):jZh z:=by change (0:ℚ)<=0;exact le_rfl
theorem ejA(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 512 d C->0<=T0 512 z d+C*z.mix):dOH z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTd(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):jZi z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTe(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=T0 64 z d):jZj z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLn(z:iW)(pay:∀ (d:jA),oU .even 128 d->0<=T0 128 z d):ePL z:=by change (0:ℚ)<=0;exact le_rfl
theorem fr1(z:iW)(pay:∀ (d:jA),oU .even 128 d->0<=T0 128 z d):dOI z:=by
 have h:=pay ⟨57947579,3804687,-85917901,19090096,23873978,-39149140,-25771198,0,8580883,100000000,781165,100000000,5123,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,miJ⟩⟩
 dsimp only[dOI,iV,coords,c3x,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem hLo(z:iW)(pay:∀ (d:jA),oU .f 32 d->0<=T0 32 z d):jZk z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTf(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 512 d C->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):gBd z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTg(z:iW)(pay:∀ (d:jA),oU .p 64 d->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):jZl z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTh(z:iW)(pay:∀ (d:jA),oU .p 64 d->0<=T0 64 z d):jZm z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTi(z:iW)(pay:∀ (d:jA),oU .p 512 d->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):jZn z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTj(z:iW)(pay:∀ (d:jA),oU .f 128 d->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):jZo z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTk(z:iW)(pay:∀ (d:jA),oU .a 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):gBe z:=by change (0:ℚ)<=0;exact le_rfl
theorem bEO(z:iW)(pay:∀ (d:jA),oU .a 32 d->0<=T0 32 z d):cit z:=by
 have h:=pay ⟨100000000,8157797,-100000000,26621254,23540388,-50155869,-5767818,40410,12611256,0,0,100000000,-21529143,6486060,1561057,0,1075237⟩ ⟨by decide,by decide,by decide,leD⟩
 dsimp only[cit,iV,coords,a3o,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem fr2(z:iW)(pay:∀ (d:jA),oU .p 32 d->0<=T0 32 z d):ePM z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTl(z:iW)(pay:∀ (d:jA),oU .f 128 d->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):ePN z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTm(z:iW)(pay:∀ (d:jA),oU .f 128 d->0<=T0 128 z d):jZp z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTn(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 32 d C->0<=T0 32 z d+C*z.mix):jZq z:=by change (0:ℚ)<=0;exact le_rfl
theorem lSw(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 128 d C->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):jZr z:=by change (0:ℚ)<=0;exact le_rfl
theorem fx8(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 2048 d C->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):ePO z:=by change (0:ℚ)<=0;exact le_rfl
theorem lSx(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 2048 d C->0<=T0 2048 z d+C*z.mix):jZs z:=by change (0:ℚ)<=0;exact le_rfl
theorem lSy(z:iW)(pay:∀ (d:jA)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->adu .f 32 d E->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23)(ha:z.x20=z.x8-z.x27):jZt z:=by change (0:ℚ)<=0;exact le_rfl
theorem hVD(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 2048 d C->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):gBf z:=by change (0:ℚ)<=0;exact le_rfl
theorem lSz(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 2048 d C->0<=T0 2048 z d+C*z.mix):jZu z:=by change (0:ℚ)<=0;exact le_rfl
theorem lSA(z:iW)(pay:∀ (d:jA),oU .a 2048 d->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):jZv z:=by change (0:ℚ)<=0;exact le_rfl
theorem ejh(z:iW)(pay:∀ (d:jA),oU .f 128 d->0<=T0 128 z d):cCh z:=by change (0:ℚ)<=0;exact le_rfl
theorem lSB(z:iW)(pay:∀ (d:jA)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->adu .a 32 d E->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+E*z.x23)(ha:z.x20=z.x8-z.x27):jZw z:=by
 have h:=pay ⟨100000000,65380449,-100000000,27117085,22987650,-50000000,-9400755,3403889,1015957,-100000000,0,100000000,-18752188,907247,4417453,910520,0⟩ (48697136) (by decide) (by decide) (by decide) mi9
 change 29520783076160+((-2031914)*z.cr+(173245150*z.db+((-172407270)*z.dt+(100209470*z.du+(200000000*z.joint+((-27117085)*z.x10+((-18801510)*z.x14+(54024700*z.x15+((-45975300)*z.x17+(27245696*z.x18+((-181270396)*z.x19+((-6807778)*z.x20+((-97394272)*z.x23+((-200000000)*z.x4+((-130760898)*z.x5+(200000000*z.x6+((-1821040)*z.xr)))))))))))))))))<=0
 rw[ha]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem lSC(z:iW)(pay:∀ (d:jA),oU .even 1024 d->0<=d.total 1024 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):jZx z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLp(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 1024 d C->0<=T0 1024 z d+C*z.mix):jZy z:=by change (0:ℚ)<=0;exact le_rfl
theorem lSD(z:iW)(pay:∀ (d:jA),oU .f 128 d->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):ePP z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTv(z:iW)(pay:∀ (d:jA),oU .f 128 d->0<=T0 128 z d):jZz z:=by change (0:ℚ)<=0;exact le_rfl
theorem fr3(z:iW)(pay:∀ (d:jA),oU .p 1024 d->0<=T0 1024 z d):jZA z:=by change (0:ℚ)<=0;exact le_rfl
theorem dsP(z:iW)(pay:∀ (d:jA),oU .f 512 d->0<=T0 512 z d):gBg z:=by
 have h:=pay ⟨100000000,17978,-100000000,23039903,26978075,-33158531,-9229751,0,8238161,-16859446,0,100000000,-18999439,0,1317293,0,475654⟩ ⟨by decide,by decide,by decide,miN⟩
 dsimp only[gBg,iV,coords,aVC,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem lTw(z:iW)(pay:∀ (d:jA),oU .even 256 d->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):jZB z:=by change (0:ℚ)<=0;exact le_rfl
theorem hVF(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 16 d C->0<=d.total 16 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):dOJ z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTx(z:iW)(pay:∀ (d:jA),oU .f 128 d->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):ePQ z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLq(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 256 d C->0<=T0 256 z d+C*z.mix):jZC z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTy(z:iW)(pay:∀ (d:jA),oU .f 256 d->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):jZD z:=by change (0:ℚ)<=0;exact le_rfl
theorem ds3(z:iW)(pay:∀ (d:jA),oU .f 256 d->0<=T0 256 z d):c2h z:=by change (0:ℚ)<=0;exact le_rfl
theorem fyb(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 32 d C->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):ePR z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTz(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 32 d C->0<=T0 32 z d+C*z.mix):gBh z:=by change (0:ℚ)<=0;exact le_rfl
theorem lTA(z:iW)(pay:∀ (d:jA),oU .f 256 d->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):jZE z:=by change (0:ℚ)<=0;exact le_rfl
theorem bET(z:iW)(pay:∀ (d:jA),oU .f 256 d->0<=T0 256 z d):boF z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem fXr(z:iW)(J:ℚ)(b:J+128<=(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:jA)(C E:ℤ),ule .d .psi 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):cWg z:=by change (0:ℚ)<=0;exact le_rfl
theorem f4U(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .d .psi 64 d C E->0<=d.total 64 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):cWg z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem fXB(z:iW)(J:ℚ)(b:J+256<=(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:jA)(C E:ℤ),ule .d .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):cWt z:=by change (0:ℚ)<=0;exact le_rfl
theorem f5p(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .d .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):cWt z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem f4R(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .z .psi 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):eDZ z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem i14(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .z .psi 32 d C E->0<=d.total 32 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):gdu z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ijJ:Rules53 .p 512 ⟨51360186,51360186,-110416810,27698446,62123281,-89821587,-23661287,0,8041079,246341419,1639437,19230966,-29748319,352658,1222667,2295091,2995417⟩:=rC [Q 0x1c140405 0x9c98920e213c964681885041,Q 0x2104dc5802024002050826e2d84 0xa498b20e212ca40e74885857,B3 2 0 (Q 0x1004400 0x3133a043043057) (Q 0x5a1d91d882d0ec8e0080bf445 0x838ca792534209c398923e27206) (B7 0 (Q 0x5a1d91d882d0ec8e0080bf446 0x840cb794538209c498b24227a07) (Q 0x1df48c3181e323ed802a2990ddbce41 0xe94c592113de530940e56885844) (Q 0x62e0983dc6d201c46a18119d888 0x5ae570850cb08671a63c928a2f31d0a09) (Q 0x6762114069e9a5c3 0xf84ea0cc98f24a28b0b41257086846) (Q 0x4576e4f9c810e58d3a9f90936c88 0xc28a10cd08671a63c928a2f31d0a09) (Q 0x2d020e86c84 0x5ae32c461d42b8434234c7925145a1a09) (Q 0x134e313c13dbcedc3 0xf84ea0cc98f24a28b0b41257086846)),Q 0x1c140404 0x1029e513730e4744d790c8884841,Q 0x83fe6d061c9d482 0x1ed31118a218e71040813064644b736d9101958,Q 0xb96747b7600e0bdf0f808091e885 0xe884062d30e4144e7c2b61030c4,Q 0x7a9214396128f4210adbc5bddc0 0x745822c898723e2740279281885056,Q 0xfe10ab35f5ecdc0 0xf702f90a5ac73c6308298323626204] [B2 44 0 (Q 0x197287580209f90e511172b9000c3 0x1ee3050bc7248acc291912d0015d) (Q 0x7fee7ed81717a354606003 0x3921066148c896f758aa00),Q 0x1a8454801c9891867d172047407c3002417200306c72bc800201 0x7b87258aa089852322595d,Q 0x6b00118100c63d04140 0x1cf11530e46c427b8b1904856,Q 0xfdecb1a9d478120661aa7dd1c0 0x734444c1917129edb0440e57082846] [B2 45 0 (Q 0x137428a182a7f0775605c05 0x6034044018c2da98923e273e2) (Q 0xc010852d4ebb7e02 0x59674f01cc491f139f0ba060e8008505a),B2 45 0 (Q 0x129be001828b15cb3606407 0x6034044018d2dc98d246223e4) (Q 0x801123fc5027dc2 0x59a75701cc6923111f1ba26128008605c),B2 45 0 (Q 0x1ffb9fb648c047 0x2c921980e634918a0f910005c) (Q 0x1f13440087 0xb3701cc6923141f1ba26128008605c),Q 0xe28010c847bf4295800c5 0x3a6b2d004c4907109f0ba04d05888505a,B2 45 0 (Q 0x51d2d2b653003 0x2c5382423004c2917129f0056) (Q 0x1c020652012b7dc1 0x3a322d64e0d985131efb9e60a80084058)] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0x5012c0c216d81 0x30841c42c2d9c298b24a223e3,Q 0x700fb7dd4c581 0x30741a4282d1c2989246283e2,B2 30 204 (Q 0x201051c2df583 0xeb08098f21a22be56148088685d) (B2 0 307 (Q 0x200f4a220d45 0x406167588f08140453a6448788cf99d226c) (Q 0xca04350409 0x40840596758824c890f119f320e)),B2 30 179 (B2 2 0 (P 0x1d61802058520321a1744) (Q 0x803db877d50faaf480180 0x1d598f21a29be561480c4685d)) (B2 31 0 (Q 0xf00865c614d85 0xeaaca404600b508198f21a29be57469ac8605d) (B2 0 333 (Q 0x35d141534409 0x40616478411c640653a644878a8f99d226c) (Q 0x24a93450c09 0x82080b2ceb1812d4416644878a8f99d220e))),Q 0x7204e67dcd10fb30a523971efa03 0xc204620d38053a62c92888f8d3485e,B5 0 (Q 0x286ecb565cdb38e30a88d067c8be45 0xc284720f384542634948a6f9535841) (B2 30 170 (Q 0x55740e81c13c116ff91c9fdc5 0x10040968a0f3b212264c978acfa1a226e) (B2 12 4239 (Q 0x4058e662b161456179d40 0x81206e09081d909332a4c4577ced156726f) (Q 0x102061be1c583 0xec881704b39031129952622bbe76809bca8049))) (Q 0x18868cdc020500e435dc1 0x2cc120844e215208f3224b4557cce95a1a6d) (Q 0xe052d05f8e7a03ad3ea0784e5f65dc3 0x61a245091d92a612264c978acfa1a226e) (Q 0x97fdb204f4e852b6ed41e4a597fadc3 0x1d97ccb3502968126448244c992f159a226e),Q 0x21160e701cd46fb30ee8f6e2509a40 0xc184520b298170e14c392113df0a67,Q 0x95b860514405 0x18391a130834e0cc4923141f1243,Q 0x3e28348404 0x1831c111930e4844f7c290885059,Q 0x68b3e55648cc43 0xe0ac544c22e6148f89cf8084858] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem dEp(z:iW)(pay:∀ (d:jA),oU .p 512 d->0<=T0 512 z d):cyk z:=by
 have h:=pay ⟨51360186,51360186,-110416810,27698446,62123281,-89821587,-23661287,0,8041079,246341419,1639437,19230966,-29748319,352658,1222667,2295091,2995417⟩ ⟨by decide,by decide,by decide,ijJ⟩
 dsimp only[cyk,iV,coords,cyT,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ijV:adu .f 1024 ⟨4000000500,4000000500,-3999999980,1000848424,999151691,-1999999975,-383384694,0,4000000010,4000000010,0,2600357250,-991339001,4000000002,247834781,0,0⟩ 3893361439:=spC [Q 0x3c0132140805 0x44259281885041,Q 0xf048802 0x1019e3896b1883840,Q 0x16e753411c35f420ad252ff55600 0x39e126263dd40845863082] [Q 0x56fe2b537047443 0x163056381131ef202,Q 0x1b86e4dfdc4e61e0407f81b00083 0x163056381131eea02,Q 0x19669f973810ffc82 0x58a73844c4b7b882081855] [B2 45 0 (P 0xb204610b0b7135f1a0538583c0) (Q 0xdf3c33c00244c00213b1fceeff5640 0x59075301c4f7c48084605b),B2 45 0 (P 0xb284744f3884342ee117ca81c0) (Q 0x6f9e19e00244600211b862c5fdc2 0x59475847603888f910005d),B2 45 0 (P 0xb284744f3884342ee117ca81c0) (Q 0x37cf0cf00204300212c6c7fa71fe42 0x594758476038a2f910005d),Q 0xdf3c33c610c05 0x1135f09c214ab311485b,Q 0xdf3c33c61ac50f97adc0 0xf78512c90b1129011e6] [Q 0x1000801 0x8b632834eb05d,Q 0x1000801 0x8a630830ea85c,Q 0x50107902bb75c1 0xb244685c888f91061c2,Q 0x70092a46a2d1c2 0x59016ca7be310c82ce0c51,Q 0x10147902bb75c1 0xb29f28880bb111069c2,Q 0x5142c8d3ce90270dc43a00246ee52d448d8189c3710e9ce17d20dbdbfc5824a42 0x100ac978e53028452,B5 0 (Q 0x36686494d601c78444032600 0xb2c47c467c8840f6045) (B2 30 341 (Q 0x3b8d12235c1ed58c0497056f4a6cfdc31361bd6de80100b 0x301749da40cc0c24449) (Q 0x40739b0bd78702116a4a582 0x807ceb38ec90c8928bca8048)) (B2 33 0 (Q 0x184d0a61d800c0b 0x1d95808bc61094892fa488048) (P 0x1608e31325282)) (Q 0x32638904b837668649446a80cda288218082e5ead896801931c4825a01 0x1672107987bc24449) (Q 0x32638904b837668649446a80cda288218082e5ead896801931c4825a01 0x1672107987bc24449),Q 0x9f889894bae5b710c06 0x592235071ea8a4f88a7843,Q 0x715a94586b55e1d8371cfec84 0xf817088b0b470a28228,Q 0x52bb8238607776f60fb400a158000c5 0x112b302da0338253e28be3,Q 0x800583364845c2 0x110b2c2d14e414706283e2,Q 0x6e4f584b70e003 0x7051388959513df0859] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem f5n(z:iW)(pay:∀ (d:jA)(E:ℤ),0<=d.n->0<=d.p->0<=d.l->adu .f 1024 d E->0<=T0 1024 z d+E*z.x23):dIA z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1000848424,999151691,-1999999975,-383384694,0,4000000010,4000000010,0,2600357250,-991339001,4000000002,247834781,0,0⟩ (3893361439) (by decide) (by decide) (by decide) ijV
 dsimp only[dIA,iV,coords,dJU,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ijM:aeO 32 ⟨63163194,63163194,-114482362,30347745,26893561,-57241166,-32814995,3947670,8388805,55267367,0,986920,120,0,0,0,0⟩:=evC (B3 0 0 (B2 42 0 (B7 0 (Q 0x5051e94e100350549d44 0x68ac8792e0085056) (B2 30 0 (Q 0x46140406 0x100f7485845) (Q 0x100cb4b4a942 0x348403dd59259085857)) (B2 30 1 (B2 30 0 (P 0x6a88020811c3) (B2 31 1 (Q 0x101046885 0x58e3344090f2a4f84d405b) (Q 0x1e1f1e538c0a 0x3596688179c6008785b))) (Q 0x296ae1539408 0x6a2cb100f3086859)) (B2 30 0 (P 0x6a0802061182) (Q 0x101046883 0x58a32c4010d2a0f7cd3059)) (B2 30 0 (P 0x6a0802061182) (Q 0x101046883 0x58a32c4010d2a0f7cd3059)) (B2 30 0 (P 0x6a0802061182) (B2 31 1 (Q 0x101046884 0x58c3304090e2a2f80d385a) (Q 0x1e1f1e538c09 0x3556608179a6008705a))) (B2 30 0 (P 0x6a0802061182) (Q 0x101046883 0x58a32c4010d2a0f7cd3059))) (Q 0x1913840d 0x190b448905e)) (Q 0x39e24bd58e4d101216ae4d80 0xc410a72c83052) (Q 0x39e247ed8e43101216ae4d80 0xc410a72c83052)) (B2 40 (-1) (Q 0xad2e0bd8430100434ba8a1c0 0x5a8c246c04d) (B2 40 0 (B2 0 1 (B2 33 0 (Q 0x71882f0024c404 0x580724213d6620814ae8d4) (P 0x4820a2284)) (B2 30 0 (Q 0x800bab8f502 0x1056b910196201021c9) (B2 0 2 (Q 0x484164f17cf606e1cee9981 0x1ca5b081863851) (Q 0x484164f17cf606e1cee9981 0x1ca5b081863851)))) (Q 0x700734a9f940 0xe3ad54064146904e))) (B2 33 0 (B2 40 2 (B2 30 12 (Q 0x78779471c28615314f043 0x2c262473c8b081408521ef0c5) (B2 30 13 (B2 0 19 (B2 40 1 (P 0x1d21a82098aa072161640) (Q 0x2f8bd22b70105aab3a1c21743725088048d081988078317084cb41816201 0x31918674503be1)) (Q 0x201da26589da5c01c6006845 0x2c4104c1c8585829cf81051c3)) (Q 0x4d68e4762a404 0x2c318c20085057384814a4bdf))) (B2 30 10 (Q 0xe30927557741c803 0xd1100c25051cf7b8990a3841) (B4 0 (B3 1 0 (B2 31 0 (Q 0x101465c0c1 0xe9202108f816326830059c85845) (B2 30 11 (B2 11 0 (B2 2 0 (P 0x1d640c60cb48c0104c481) (Q 0x19db31480a 0x3aa30043b0140a445c23e35929acc1848)) (Q 0x1ba1314809 0x751802c840832c433e24d460888047)) (B2 31 1 (Q 0xb01a04f4c2 0x59075065881408441c194d7c49a8d4847) (Q 0x102204f4c0 0x59075065881408441c194d7c49a8d4847)))) (Q 0x5a748751d006 0x1d1106804a010a7beb3133844) (B2 30 11 (Q 0xf160dd452010cf0f7d582 0xb18a088061283ce9be04d069c87045) (B3 1 1 (Q 0x601604f4c2 0x58e74c6508140643dc014c7c29a4d4046) (Q 0x301c4b3b7f580 0xb1ce98ca10280c8794c7c29a4d4046) (Q 0x1ce1269616c08 0x74d63a03280328483e14d26a087846)))) (Q 0x99f170186401154ea53d41 0x40659c45acd0b4f84e98d0) (B2 40 7 (Q 0x29e4d9e986128218bb93a1d80 0x1d340459c45acd0b4f85218d0) (Q 0x7f69cc50c407 0xe9ac640459c6488f7c090c8685a)) (Q 0x14ea53d44133e2e06188045 0x382898b2889596161ef8ce)))) (B4 0 (B2 40 2 (Q 0x7877a131c28219314f04b 0x2c363475c8f080404541f30cd) (Q 0xf15b7542d411fca60e80b 0xeb20128af916226c35636448840)) (B2 40 5 (Q 0x99f170186401294ea53d42 0x4085b448ad30c0f9cec8d6) (Q 0x10530d499c66b8230bc3cf1d80 0x4085b448ad30c0f9cec8d6)) (B2 40 7 (Q 0x29e4d9e98612822cbb93a1d80 0x1d84045b0482d20bef99218d5) (Q 0x5e10c4cd8d741a80c 0x6d0495be554492107ca90ce11ac)) (Q 0x14ea53d44133e2e0618804a 0x3828acb508e5a0175f20d3))) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem cd7(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=T0 32 z d):bRc z:=by
 have h:=pay ⟨63163194,63163194,-114482362,30347745,26893561,-57241166,-32814995,3947670,8388805,55267367,0,986920,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,ijM⟩⟩
 dsimp only[bRc,iV,coords,bRt,Ct,coord]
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
theorem b1q(z:iW)(pay:∀ (d:jA),oU .even 256 d->0<=T0 256 z d):bQ8 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ipq:a4N .skip 256 ⟨176595511,159375500,-249999980,60447914,64552201,-124999975,-34886235,0,42221712,198732729,0,18881211,-37856303,9036580,6075390,0,0⟩ 0 4518288:=aC [L 0x7d10d1840106c1656316bab8cd801c4aa7760890690bd80100113c641445cb3fe500e69707981,L 0x9f48a24620041afd958540196baa0cd801c4aa7760100081241a42f60040044f190506278c91425cb3fe500e69607981,cqR,cqR,L 0x4cdd24fe72933744a11c0b67fcee61666e7d9421f24775470c4085e508a00981143fa70266e7d801c1c20d27ca7015840172926607089c20fc15c1,L 0x207f2f1b7260d83c401c38360d58071841b0595822e59ff0070c534d4080200e2553b8070041b0594020110052e86580200402278c800708c66caa01c0,L 0xb537798871a87231491c62d40b37608b39cbc21c2db4277007044c166581c021ed3bd7880445f2e1b12007c10085940701c35a817603708600f1ef1c0,cNB,cNB,L 0xd3b94f67206acf143760b993cac21c24314b179880492fc7cf6200acf14370080566c4f93120027c202ad208701c2159e2d483809db975c79c0,L 0xb5d5e0a02065aeae3360a2c37f401c42a6ffb2808016bab8cc020136276468080060080676a580070618a58bcdc0b5d5f54070847240601c0,L 0x158cde627206e69705560850c0ca422023a3030b9880515f01c36200e69705500805f72e04f120037c203c0e6c701c11cd2e7783805db975c79c0] [L (iY (iY (BH _hc 4 300 0x171b81c00003e4923d) 216 0x5caefd) 2 0x3be4fbb74e252331230d66f3eddf618ecc5347),L 0x1c4aaae1871dc034e0725161bfa18534bcded87005e7d97580c000ced4b018115106a647065547c2d80,L 0x5534e0a0a24616d176d01490e97dd3c362021facad19709173215fa20139f095ce880ce242944f0241c0c200cfa384b0201d9762f31a805d6a1f366600,cqc,cqc,L (iY (iY (iY (iY _hc 304 0x2aed86c000007ada09) 220 0x1aaf609) 124 0x9bb619) 0 0x180000000001),L _hy,L (iY _hy 0 0x7)] [B2 45 0 (L 0x3182ab098725d4ccf972de6b0f59821502373d70348065998236b3f02470454405a7d0d060b1f485d4013b2378d70618a57b580) (L _hz),B2 45 0 (L 0x389555c1872b3c57f872cf5f9a19822ac4a4cc702cfec3b1822801f7887046040676a58060d363e529802ed0607609b13b23580) (L 0x54e000a0081959e2bfc020654e000a61d97ab1d7da0047240600708fb808e852013002033b52c001c31161bfa0080093c0532160027718a51480493c05321600),B2 45 0 (L 0x235d5599871b05b6fb72d262d26582184ab74f701e1293a9821bee40bc707c0040a277060f575d25412ed0607605262d26580) (L (iY _hz 11 0x19688ad56b010d591983bc97475a2c29084c110c239fb00ec18c325829780fc35e8e9000194d25829)),L 0x21d89ec170dd4c83d42f8c66146c16dbedc916b210dbbd8fe1c0163b41e613c0040a277060d5ba29dd82,B2 45 0 (L 0x6a1800c9c7511124f172fc9e09e981124212c600ff1b7025c0185fca527097ad79eb1c12d103079d9418213b2378d703c9e09e980) (L 0x1e3306c18630c00400a95e815855678aff618c30841161bfa60a341dc6d8047240650915583e98130033b52c142520450b6004586fe980)] [L (iY _he 29 0x7),L (iY _he 28 0xc00000000f),L 0x46baab31c72334aefa72c76971ab9c2173d9318700bd51c5e9c24cfa1adc70478408144ee060ab745f118156783d96006bde95c9c1,L 0x3182ab09871563f4f6725e6b0f598121c48791708609cc02e2532537093fa69589c11510169f4341838a9d7c7600b39fb32dc1,L 0x1c4aaae187d89543a62f82b8d51826911b9e60054763831c2232865a870700033b52c060d161bfa1812fb05c9603c9da79181,B2 30 89 (L 0x389555c61c4d2f2a41c6f44c4096088b0dfd181daf80050c6970b649c2543ceec60580019da9606112af592580272e820a70457d66201c0) (B4 1 (L 0x3383328185712aab861c644713c1c716afdc57705161bfa1816c81240dc65cb2982475b7e5070700033b52c06106f4c20d82201da796707605031180) (L 0x284409061f89555d456e9fdb502608741467b2a15460572cff946462cf746074b0cc0181100113c64143af473d50a20c0a1d80af8e97160118b3dd180) (L 0x3c59e406346b3e5851a44117071cafacc54139f07ec61457e57879c22beeecda7068002b16fa0611080843d801562526671057d66201c1) (L 0x2b5255a7081eac1b5277a0761ead176046a76b5b42011b4c61c808096487dc33a00a88988df08112608013cb5ad8081083d4d1fce00ab3a6e3f880d87ab45c0202)),L 0,L 0x10ac2bba02062edbab0308184368a5daa00a58e2bce714ebda68582998a1cb070d835de1a1c045c34c00280c63fdd401c11a8201c8c05a01c3f71912af7084542b83e200,L 0xff79389d881444f361f4200113c5b0008013c898fc02058aab6dc8a81844f16c1822e8858ff081052da5a496a40113cd87d081202080229b40c80808b9a4a7c3e02,L 0xe2555700081c8f7307780247e72351a6062c37f40020175f961a00808aa8a04d002401584eb8a009079c8d468020218003019da9600020215e569a173906b1f7135ce01,L 0x712aab861c5678aff1c94586fe861055450269c0ac275c5605ce46a3582c000ced4b01824949191600e6971e181,L 0x2c76355185e25557061c8f730779c98b0dfd0605d7e5869822aa281347005613ae29c1e72351a6086040676a58060a0bbb82581] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem aGg(z:iW)(J:ℚ)(b:4*J<=3*(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:jA)(C E:ℤ),u9u .skip 256 d C E->0<=T0 256 z d+C*z.mix+E*J):eE9 z:=by
 have h:=pay ⟨176595511,159375500,-249999980,60447914,64552201,-124999975,-34886235,0,42221712,198732729,0,18881211,-37856303,9036580,6075390,0,0⟩ (0) (4518288) ⟨by decide,by decide,by decide,ipq⟩
 dsimp only[eE9,iV,coords,a6i,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (4:ℚ)/4*h+(4518288:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem inZ:Rules53 .a 64 ⟨60253361,49685907,-47804406,19341580,19977137,-39318577,-6557257,294758,12195045,53033180,0,4080266,-15942481,3633012,1296005,558688,605501⟩:=rC [Q 0x8fe8640c405 0x297230204654c4907109f1a06,Q 0x600898fdc640c406 0xa608c8813a432e62c83885011f2207,Q 0x8ff1c40c403 0x2950ac704644c291b131f0a04,Q 0x8fe8640c404 0x14b1c222e20464cc391d135f1205,Q 0x126f2f52ec02 0x340502c652841c2a9c098323225a03,Q 0xa840cb3f4206085323ead81 0x69ac87be744b04c3905139cf29740c69444858,Q 0x62cba0d8b6010cbe08f4181 0x1a6b20e108498723e273c973ca5d03058,Q 0xc7c370591f00852a923180 0x39e344254c191b131efb9c58ca5902082] [B2 44 0 (Q 0x3b5fdd5288043 0x162bdc39217a6148c896a5100115) (Q 0x172e1250c403 0x82b54e4cc291912deea00),Q 0xbb605081a4324e604c03 0x7b6b714a115100724aecc291912d041a2,Q 0x86e83818712fc9476298044 0x14a9ca082b5a61c8d884f750495e,Q 0x86e83818712fc9476298042 0x1499c8080b5260c8b894f6d0395c] [B2 45 0 (Q 0x700520a7a143 0x1c22158026248f89cf894c85a) (Q 0x17c11e9433006e575f143 0x1f01c21498026248f89cb2d4c85a),B2 45 0 (Q 0xc55214f7c86 0x603923111f229b4044002e4c7) (Q 0xc4edb01982f23388670c5f487 0x1d5c06808404c6923111f33a259aa6cb485c),B2 45 0 (P 0xa6c8605cc0731a48c507c881c0) (Q 0x28c2d995ab818ac660d7447 0xeae0340420166be32c931a48c50744a6cd485c),Q 0x588871db166260fc05 0x1c098920e213e4596a653405a,B2 45 0 (Q 0x3c477551bc03 0x1c12118026148b898f814b858) (Q 0x8b8eea59e5f047a50cc03 0x1c1c0130a46c4c7c4b254b858)] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0x2dbc0ad47a00e4e389d42 0xb653e62c92888f8d0088b,Q 0x39898c1d842a10e3941ba981 0x8b0b4708a74c4923141f120d,Q 0x996d8dd8f2342d19613007 0x86b34a84c6927149f220f,B2 36 0 (B2 30 22 (B2 11 0 (Q 0xc454d4100d32fac945 0xebcc890f151f330040843860852) (Q 0x6b3eb0581500e02a2e945 0x1d699121e2a3e66008104705e)) (Q 0x20084515e545 0xeab8140420263c868a6f8d6529c4d65a88605d)) (B2 30 22 (Q 0x80375dcb9510a5ff14980 0xebcc890f151f33814084786908e) (Q 0x40d0c954e409 0x1d6100b2d1616b21c116644878a8f99c0a9e)),Q 0x4b093e504406 0xea2002d0238852cc98b24a223e3742a6934843,Q 0x137ae0a58e40ce94bf58164f086 0x1d4534800a710d086b3e624928a2f8dd0a69,Q 0x3f90af225cd39d0678071a1c484 0x7491388c7beb848504298724227a8d,Q 0x4851011623005 0x10194d214b2ce0cc4923141f105a,Q 0xdae98420404 0x10108c212b28e0cc392113df0859,Q 0xab6ce951d803 0x1090b0704a64c291f139f0208] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem ezN(z:iW)(pay:∀ (d:jA),oU .a 64 d->0<=T0 64 z d):cWC z:=by
 have h:=pay ⟨60253361,49685907,-47804406,19341580,19977137,-39318577,-6557257,294758,12195045,53033180,0,4080266,-15942481,3633012,1296005,558688,605501⟩ ⟨by decide,by decide,by decide,inZ⟩
 dsimp only[cWC,iV,coords,cXT,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ig5:Rules53 .f 256 ⟨184275684,155528756,-245700226,56101729,66748509,-122850098,-21105453,0,30442978,184275194,0,23010745,-49076263,0,3487471,0,1170882⟩:=rC [Q 0x46148405 0x139312212c952e81885041,P 0x3656329440641c2acc188472c0,B2 41 0 (B2 30 31 (P 0xe890c1902080) (B2 43 (-2) (Q 0x1c114ae5f1540 0x40826acc3a432442cc489ef7d4ca07) (Q 0x101588869940 0xf7d701d22043244284c98913d4ca07))) (Q 0x300f1a721ed81 0xa5c8004c5b074464084987139ef206)] [Q 0x5002829343d82 0xb74e20c511215660c4b,Q 0xa57bc7dc202ac7780f628c0c83 0x5281096a8c539330625bdc,Q 0xac7780f1cac0c2075323f01dc0 0x2d018872260c4a7b6a4d03854] [B2 45 0 (Q 0x7010e7e06ed80 0x16388bc07312273e25328088505a) (Q 0xd3f507181197e190b707005 0xe9e0340420165cc489cf854c85a),B2 45 0 (Q 0x6018a98973580 0x16488dc0731a223e45368088605c) (Q 0x69fa8381c36010dfea6b1a5c3 0xeaac9404237004c6888f8d4d85c),B2 45 0 (Q 0x501885cdef580 0x16488dc0731a283e45368088605c) (Q 0x905d55d811163199370cfc47 0xeae0398d14171a9b4043244005c),Q 0xac4d62988f312bc05 0x3e038029024cc4884b2d4d268,B2 45 0 (Q 0xaf963a523c03 0x162889382423004c2894f814b858) (B2 46 0 (Q 0xd3f5071814916481607004 0x74901600102b2a61c4d7c0a6133859) (Q 0x34fd41d433004d664db583 0x2013d020a624407c0b2d4c85a))] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0x7a81554a5410de287052046 0x8959816ca7cc5888f8d059c2,B2 30 115 (Q 0x80e2609811014aec748180 0x1d440422c21adb98b145f18cf) (Q 0x19a6649481016bb1d2140 0x1d340422c21adb98b145f18c8),Q 0x11dd10d4a37264f38c8047f087 0x8a59a170e195098d111f220c,B2 30 89 (Q 0x570616986e8ab82504407 0x1d540423021adc98d149f20c0) (B4 1 (Q 0x4afdd08200ca9036145 0xeb082991151c02cb4585988705e) (Q 0xc822350408 0x3aa80840cc78a6f8d6529c4d650086045) (B2 30 90 (Q 0x3231a46c40c 0x7686e08040e5088884899715df3ae1) (Q 0xb010c7a6d05fdc8 0x402ce224184ec95599715df4a11)) (Q 0x240e3e760dbad32aa1c220bdd7bca814620839ba338ab7109038f9c0202 0x1081c65c0fa22b4ca)),B5 0 (Q 0x92d47e16185448 0x3803aaf8d652022ca24263c465389ac87045) (B2 30 85 (Q 0x3021c9887942 0x3b220102912995125f32d153e9b8b4048) (Q 0x1022c498a942 0x3b020166a0522332a24be653e9b8a7848)) (Q 0x63a250c6020aa3977981 0x16609042271264c487caa7936847) (Q 0x63a2508e66da3460d80b 0xb3448941426716654497cca7d37048) (Q 0x63a2508e66da3460d80b 0xb3448941426716654497cca7d37048),Q 0x3548c9680820d757d5dea053ddef2961112cf17e1c85182086d7f26ffe03 0xb3114a9b7c452e28cc5,Q 0x2819bd948a067f0fa71040484 0x1efae05302282c9c298713d13961,Q 0xdc8e5558754289690081100085 0x88596169019c129d312283e2,Q 0xa9eff9453723955609004 0x404225651c198713df0859,Q 0x9726e5588803 0x86592160e094c985139f0208] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem bdL(z:iW)(pay:∀ (d:jA),oU .f 256 d->0<=T0 256 z d):bd7 z:=by
 have h:=pay ⟨184275684,155528756,-245700226,56101729,66748509,-122850098,-21105453,0,30442978,184275194,0,23010745,-49076263,0,3487471,0,1170882⟩ ⟨by decide,by decide,by decide,ig5⟩
 dsimp only[bd7,iV,coords,aZ2,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem ig2:Rules53 .p 256 ⟨37297847,500,-84692685,20905736,21440732,-42346328,-13998739,0,2266587,87261079,0,11634812,-10121894,90899,381854,821847,1021510⟩:=rC [B2 42 0 (B7 0 (Q 0x101090395943 0x37d664c790d115c030b5348248685b) (B2 11 0 (Q 0x46148409 0x504c890f119802cd53682887045) (B2 0 (-1) (Q 0x24851c54440a 0x2010699322223be3632a75058cd) (Q 0xfa14840a 0xc05620cd11c10264c8888ea7105905))) (Q 0x4041401d9260b54256942 0xf8c4730d53843c2ecc991111d05941) (Q 0x4041401d9260b54256942 0xf8c4730d53843c2ecc991111d05941) (Q 0x4041401d9260b54256942 0xf8c4730d53843c2ecc991111d05941) (Q 0x4041401d9260b54256942 0xf8c4730d53843c2ecc991111d05941) (Q 0x4041401d9260b54256942 0xf8c4730d53843c2ecc991111d05941)) (Q 0x2029f1758545 0x32053ad499f23a26b135448448a863),Q 0x101490291940 0x1bab28e94c590710a0230953081c85859,Q 0x62c8d0978c66e5707f843 0xb48e78c6985236263dc52a81084041,Q 0x6c08a558971ab7e5607f844 0x5a631d4b1090ae70661c8e89b009eea05,Q 0x18e04dd491fd808f6704cc42 0xb4462a9420e154e04c191912de3203,Q 0xb02577ee2123f82007e073565c4 0xe884061832261c8289cf254ba06,Q 0xb02577ee2123f82011e317565c4 0x7442030c19130e47c4e804f254ba06,Q 0x1604aefddc613b198d61d5ce7971837f100594cc2 0x30652a428e03dc40930646c4c] [B2 44 0 (Q 0x22b91f52840083 0x162bdc0bca50e491598523225a00) (Q 0x121069695b541 0xe4ac55288108005598523225bdd),Q 0x1c639254a1002064120a0181 0x2c539330a4644b7b8a5104055,Q 0x6a80118200c48241540 0xe788a987236213dc58ca5504856,Q 0x1c639254a1002059115d2580 0x162293228218e44c1917129eda07] [B2 45 0 (Q 0x701395585540 0x301cc491f139f13075328088505a) (Q 0x101131c81d40 0xb2f01cc491f139f03075328088505a),B2 45 0 (Q 0x1013ca62902 0x18490cc0731a48c447c8a6d0005c) (Q 0x1018fe6a4940 0xb3701cc6923111f13095368088605c),B2 45 0 (P 0x612a6c8605cc0731a48c507c881c0) (P 0x2cd612a6c8605cc0731a48c507c481c0),Q 0x7b12d405 0xb2ce04c4907109f03075329a08505a,B2 45 0 (P 0x38322e253e060aa5c840589878080) (Q 0x700732700941 0xb24e5e0d985131ef30552e80084058)] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0x10a487a011e72283181 0x18429a0b653c414c5925111f0a0b,Q 0x7071bd47e00e9384a1181 0x183a990b4538414c4923141f020a,B2 30 102 (B2 11 0 (Q 0xf63b50520409 0x75c40a0321c1126448788cf998029e) (Q 0xda511d9845021b3a5c0180 0xc2d4e9d60bd32243c467c880ca9084)) (Q 0x201048aabd43 0x1d540220263c8688af8d6529c4d65948685d),B2 30 89 (Q 0x74cf69550c07 0x7544020221810e634858a4f9184a90) (B4 1 (Q 0x300ccc7d8a35b2023622c09 0x3803ac209f22042cc43822cc890f15185a9e) (Q 0xc3b1350408 0x1d540420663c868a6f8d6529c4d650086045) (B2 30 90 (Q 0x200da9adc548 0x3b420265c8a8aef9d872a040e50888861) (Q 0x1c048717da519000670180 0xb39500613b2554444cb91515df4a11)) (Q 0x601531e170e201e7ae9c814420c9cd971c5c28890cc6a707d8899e182 0x30d53e840301c67cd32a44c56)),Q 0x264ecfbe9c62ed8081615bc0bdd95c0176c0408081a1ac86 0xc214d20021810df094f4d331649444,B5 0 (Q 0xa108d301f410ea540 0xb284720f38531a4a4537c6a7135845) (Q 0xa108d301ca100102 0x598240a0a0e3893224b4557caa7936847) (B2 33 0 (Q 0xa108d3023410ea542 0x580c3448a1238b3264bc567cca7d37048) (P 0x1608e21305282)) (Q 0x2842146c66721811461c65614c08111276503a39d901 0x166a0f38aa7c243e64dd3264bc56) (Q 0x2842146c66721811461c65614c08111276503a39d901 0x166a0f38aa7c243e64dd3264bc56),Q 0x9ded777ea06b99d9ee61473b27cd96005ccecf70081887acc4 0xc194c200214109ef94d4cf30e4844f,B3 4 0 (Q 0x5fb1bb984231173d88f940 0x590a682d94f118838e14c5925145f0a44) (Q 0x142ca3944701caa0c9140 0x594a702e95111c840e24c7929109f1a46) (Q 0x3a219f3d1c61cb717d61715cbf729c0e5b8be8071a15886 0xc214d201218100a7be148931649451),B3 5 0 (Q 0x6a2aa798470120204a140 0x58ea642d14e116834e14c4923141f0243) (Q 0x38b885f0169a501c5c0106601ea269500 0xc294e11d11c814a8be398f20d23442) (Q 0x4b6bd4585fabc5dee7025b5ea201c687221270dce405c0 0xc1d4ca01216168a73e098924521c50),Q 0x860703514f962ca40200430381807186600c3 0xc154b9181127051314c7bd30a47c4e] (by decide+kernel)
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
theorem fDh(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 128 d C->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):es3 z:=by change (0:ℚ)<=0;exact le_rfl
theorem cOx(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 128 d C->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):cuV z:=by change (0:ℚ)<=0;exact le_rfl
theorem ems(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 128 d C->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):dAo z:=by change (0:ℚ)<=0;exact le_rfl
theorem fDi(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 128 d C->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix):es4 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
end
