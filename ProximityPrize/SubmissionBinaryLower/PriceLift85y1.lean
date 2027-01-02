import ProximityPrize.SubmissionBinaryLower.PriceLift85x8
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRate74x10
import ProximityPrize.SubmissionBinaryLower.PriceRate74x22
import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.PriceRate74x46
import ProximityPrize.SubmissionBinaryLower.PriceRate74x8
import ProximityPrize.SubmissionBinaryLower.PriceRate74x39
import ProximityPrize.SubmissionBinaryLower.PriceRate74x56
import ProximityPrize.SubmissionBinaryLower.PriceRate74x47
import ProximityPrize.SubmissionBinaryLower.PriceRate74x7
import ProximityPrize.SubmissionBinaryLower.PriceRate74x54
import ProximityPrize.SubmissionBinaryLower.PriceRate74x57
import ProximityPrize.SubmissionBinaryLower.PriceRate74x9
import ProximityPrize.SubmissionBinaryLower.Rates85BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.Rates85ZBundle01
import ProximityPrize.SubmissionBinaryLower.Rates85Join70E64
import ProximityPrize.SubmissionBinaryLower.Rates85ZBundle00
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.Rates85PointA3263
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Psi63
import ProximityPrize.SubmissionBinaryLower.Rates85PointG32Skip63
import ProximityPrize.SubmissionBinaryLower.Rates85PointP3263
import ProximityPrize.SubmissionBinaryLower.Rates85StableE12863
set_option Elab.async false
set_option linter.all false
private def iY(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def kS(a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def sD(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def BH(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
open ProximityPrize.SubmissionBinaryLower.Fj ProximityPrize.SubmissionBinaryLower.Fj.O9
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open jZ.jY
private abbrev T0(g:ℤ)(z:iW)(d:jA):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem eBT(z:iW)(pay:∀ (d:jA),oU .p 64 d->0<=T0 64 z d):c1Z z:=by
 have h:=pay ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩ ⟨by decide,by decide,by decide,meP⟩
 dsimp only[c1Z,iV,coords,boN,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem f9D(z:iW)(pay:∀ (d:jA),oU .a 512 d->0<=T0 512 z d):gA1 z:=by change (0:ℚ)<=0;exact le_rfl
theorem eBU(z:iW)(pay:∀ (d:jA),oU .a 1024 d->0<=T0 1024 z d):gA2 z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,(hDC (P:=1024) (by decide))⟩
 dsimp only[gA2,iV,coords,baB,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem cVq(z:iW)(pay:∀ (d:jA),oU .a 2048 d->0<=T0 2048 z d):dOC z:=by
 have h:=pay ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,(hDC (P:=2048) (by decide))⟩
 dsimp only[dOC,iV,coords,a3l,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem aRg(z:iW)(pay:∀ (d:jA),oU .g 64 d->0<=T0 64 z d):aPE z:=by
 have h:=pay ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,llz⟩
 dsimp only[aPE,iV,coords,arL,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem i8I(z:iW)(pay:∀ (d:jA),oU .even 1024 d->0<=T0 1024 z d):gA3 z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8J(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=T0 64 z d):jX8 z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8K(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=T0 64 z d):gA4 z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9E(z:iW)(pay:∀ (d:jA),oU .f 32 d->0<=T0 32 z d):cCd z:=by
 have h:=pay ⟨32402856,16200099,-25212982,5805843,6801247,-12606491,-2361413,1178919,1786060,27570969,0,5000000000,-5210257,20,558406,0,99223⟩ ⟨by decide,by decide,by decide,meM⟩
 dsimp only[cCd,iV,coords,baC,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem eBV(z:iW)(pay:∀ (d:jA),oU .p 32 d->0<=T0 32 z d):ePH z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9F(z:iW)(pay:∀ (d:jA),oU .f 32 d->0<=T0 32 z d):jX9 z:=by change (0:ℚ)<=0;exact le_rfl
theorem eBW(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 32 d C->0<=T0 32 z d+C*z.mix):cCe z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9G(z:iW)(pay:∀ (d:jA),oU .a 32 d->0<=T0 32 z d):jYf z:=by change (0:ℚ)<=0;exact le_rfl
theorem cVr(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 32 d C->0<=T0 32 z d+C*z.mix):cir z:=by
 have h:=pay ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ (0) ⟨by decide,by decide,by decide,l3e⟩
 dsimp only[cir,iV,coords,bKj,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem f9H(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 32 d C->0<=T0 32 z d+C*z.mix):gA5 z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9I(z:iW)(pay:∀ (d:jA),oU .a 256 d->0<=T0 256 z d):jYg z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8L(z:iW)(pay:∀ (d:jA),oU .a 2048 d->0<=T0 2048 z d):gA6 z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9J(z:iW)(pay:∀ (d:jA),oU .f 32 d->0<=T0 32 z d):jYq z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9K(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 32 d C->0<=T0 32 z d+C*z.mix):gA7 z:=by change (0:ℚ)<=0;exact le_rfl
theorem bQy(z:iW)(pay:∀ (d:jA),oU .g 32 d->0<=T0 32 z d):bav z:=by
 have h:=pay ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,mHr⟩
 dsimp only[bav,iV,coords,ayx,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem f9L(z:iW)(pay:∀ (d:jA),oU .even 128 d->0<=T0 128 z d):cCf z:=by
 have h:=pay ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,men⟩⟩
 dsimp only[cCf,iV,coords,bvl,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem eBX(z:iW)(pay:∀ (d:jA),oU .even 1024 d->0<=T0 1024 z d):dOD z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9M(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=T0 32 z d):c2a z:=by
 have h:=pay ⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,lK4⟩⟩
 dsimp only[c2a,iV,coords,bCw,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem i8M(z:iW)(pay:∀ (d:jA),oU .p 64 d->0<=T0 64 z d):gA8 z:=by change (0:ℚ)<=0;exact le_rfl
theorem cVs(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=T0 64 z d):dOE z:=by
 have h:=pay ⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,llC⟩⟩
 dsimp only[dOE,iV,coords,bjk,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem i8N(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 32 d C->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):jYt z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8O(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 128 d C->0<=d.total 128 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):jYv z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8P(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 256 d C->0<=d.total 256 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):jYw z:=by change (0:ℚ)<=0;exact le_rfl
theorem bHN(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 256 d C->0<=T0 256 z d+C*z.mix):bJ2 z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9N(z:iW)(pay:∀ (d:jA),oU .p 256 d->0<=T0 256 z d):dOF z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8Q(z:iW)(pay:∀ (d:jA),oU .even 2048 d->0<=d.total 2048 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):gA9 z:=by change (0:ℚ)<=0;exact le_rfl
theorem b1U(z:iW)(pay:∀ (d:jA),oU .even 512 d->0<=T0 512 z d):b5t z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9O(z:iW)(pay:∀ (d:jA),oU .even 512 d->0<=d.total 512 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27)(hz:2*z.dt+z.du=0):gBa z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9P(z:iW)(pay:∀ (d:jA),oU .f 32 d->0<=T0 32 z d):jYx z:=by change (0:ℚ)<=0;exact le_rfl
theorem eBY(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 1024 d C->0<=T0 1024 z d+C*z.mix):jYy z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8R(z:iW)(pay:∀ (d:jA)(C E:ℤ),uiA .psi 32 d C E->0<=T0 32 z d+C*z.mix+E*z.x23):jYz z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8S(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):jYS z:=by change (0:ℚ)<=0;exact le_rfl
theorem cVt(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=T0 64 z d):c2b z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9Q(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 64 d C->0<=T0 64 z d+C*z.mix):jY0 z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8T(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 64 d C->0<=d.total 64 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix)(ha:z.x20=z.x8-z.x27):jY1 z:=by change (0:ℚ)<=0;exact le_rfl
theorem biu(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .psi 64 d C->0<=T0 64 z d+C*z.mix):bjc z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8U(z:iW)(pay:∀ (d:jA)(C E:ℤ),uiA .psi 256 d C E->0<=T0 256 z d+C*z.mix+E*z.x23):jY2 z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9R(z:iW)(pay:∀ (d:jA),oU .f 512 d->0<=T0 512 z d):jY3 z:=by change (0:ℚ)<=0;exact le_rfl
theorem f9S(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .skip 2048 d C->0<=T0 2048 z d+C*z.mix):jY4 z:=by change (0:ℚ)<=0;exact le_rfl
theorem i8V(z:iW)(pay:∀ (d:jA),oU .p 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr)(ha:z.x20=z.x8-z.x27):jY5 z:=by change (0:ℚ)<=0;exact le_rfl
theorem hVE(z:iW)(pay:∀ (d:jA),oU .p 32 d->0<=T0 32 z d):ePI z:=by change (0:ℚ)<=0;exact le_rfl
theorem lS5(z:iW)(pay:∀ (d:jA),oU .a 128 d->0<=T0 128 z d):jY6 z:=by change (0:ℚ)<=0;exact le_rfl
theorem uAwQ(z:iW)(pay:∀ (d:jA),oU .even 128 d->0<=T0 128 z d):dOG z:=by change (0:ℚ)<=0;exact le_rfl
theorem frY(z:iW)(pay:∀ (d:jA)(C:ℤ),LF .aux 128 d C->0<=T0 128 z d+C*z.mix):gBb z:=by change (0:ℚ)<=0;exact le_rfl
theorem lS6(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=T0 64 z d):jY7 z:=by change (0:ℚ)<=0;exact le_rfl
theorem lS7(z:iW)(pay:∀ (d:jA)(C E:ℤ),u9u .skip 32 d C E->0<=T0 32 z d+C*z.mix+E*z.aln):gBc z:=by change (0:ℚ)<=0;exact le_rfl
theorem hLg(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=T0 32 z d):ePJ z:=by change (0:ℚ)<=0;exact le_rfl
theorem ds1(z:iW)(pay:∀ (d:jA),oU .a 64 d->0<=T0 64 z d):c2c z:=by
 have h:=pay ⟨51536180,94734527,-143797368,39756202,32143083,-71898684,-11779729,0,11495864,70042072,0,5000000000,-29243568,5974807,2149175,1903317,995798⟩ ⟨by decide,by decide,by decide,llB⟩
 dsimp only[c2c,iV,coords,a3m,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (1:ℚ)*h
theorem hLh(z:iW)(pay:∀ (d:jA),oU .f 64 d->0<=T0 64 z d):c2e z:=by change (0:ℚ)<=0;exact le_rfl
theorem lS8(z:iW)(pay:∀ (d:jA),oU .even 64 d->0<=T0 64 z d):jY8 z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem io6:adp .e .psi 128 ⟨30339569,26683295,-32687780,5591757,20885500,-26477117,-4403145,0,4000000010,43598271,644031,1665812,-11552465,4252893,1091719,0,616899⟩ 16225 384062:=jC [Q 0x4614c408 0x282a3d06989109f3acd53682887041,Q 0x8010955490545 0xd7598282a3d06989109e6a9b4147548705c,B7 0 (Q 0xa377f3d8838fc58b270c94088 0x10b19cf35c495108270ea3d069891494da0a) (Q 0x21e524485d6ebc219cf044524601 0x3ab51e834c48a4f358629b41457487043) (B8 0 (P 0xe040) (P 0x1080) (Q 0xb35cc41379efbd44 0xa010361c76068cc78aaf41d2a9e41a11aa550b) (Q 0xd675a7ef20546c22856e8695dc0 0x1c0be53b0242a550998f1558da9e41a58087046) (Q 0x6607cc4960c6e8c32a61f124d5c1 0x2dc1a05848904038f52e854c88acf454fa0e) (Q 0xc6d49c9420247622856e8695dc0 0x1c0be5120c6cec111a9542663c5553c834a1846) (Q 0xc002cb4de0b219034e7380f5388b 0xec04661c580602d1a9542663c557a0e954f20d) (Q 0x365141d99d197d629d7580b5748b 0x16d8cf3b04442354aa1331e2abd074aa7906940)) (B8 0 (P 0xe040) (P 0x1080) (B7 1 (P 0xe080) (P 0x10c0) (Q 0xad2a8251440c 0x505909d921e11da2ac0a9742a644567a2e994fa0e) (Q 0x14130c8342d40 0x1f39421a4c88ed11309153285cc98aed055020f) (Q 0x5cce3aa5d31e8c32cc53100fdc0 0x14164276469047a9742a644567a2d154fa0e) (Q 0x7f638da9d364dc32cc53100fdc0 0x14164276469047a9742a644567a2d154fa0e) (Q 0x7f29ab11d349ac32c41bb0055c0 0x14164276469047a9742a644567a2d154fa0e)) (Q 0x278c446d82a01b7cc84 0xe05f2890636760b011108d52a84cc78aad014f20d) (Q 0x6607cc4960c6e8c32a61f124d5c1 0x2dc1a05848904038f52e854c88acf454fa0e) (Q 0x4e89106452691c6c80c6be961a1600 0x3b152a84cc78aaf4187a9e41a58088846) (Q 0xe02b58182a02988a6500 0xb6c679d82c04442354aa1331e2abd074ad114f20d) (Q 0x2ec0db6d833712b114c900 0xec16021c3442354aa1331e2abd074ad114f20d)) (Q 0x6d9603ef20246c21856e8695dc3 0x1c03e411ec38eb910a934226345453a830a1045) (B8 0 (P 0xe040) (P 0x1080) (B3 2 0 (P 0xc70ec94120811c0) (P 0xe0c0) (B7 1 (P 0xe0c0) (P 0x1100) (Q 0x2813249f78540 0x509911105a67682454ca173262bbd274ed195020f) (Q 0x14134c8342d40 0x1f41431a6c8ced914093536864ca8b0d0550a10) (Q 0x271b3a2593d7023081b58e7dc0 0x14264476869848a9942e64c577a4d195020f) (Q 0x78ebbbf9d39f743318520ab75c0 0x14264476869848a9942e64c577a4d195020f) (Q 0x2fc64f11932594332b3c84d580 0x14264476869848a9942e64c577a4d195020f))) (Q 0x9e3f3c7dc22811b7cc84 0xe05f2890636760b011108d52a84cc78aad014f20d) (Q 0x6607cc4960c6e8c32a61f124d5c1 0x2dc1a05848904038f52e854c88acf454fa0e) (Q 0x32d066b5825012b11f3e540 0xb6c679d82c04442354aa1331e2abd074ad114f20d) (Q 0x78eaf95dc24111862992944 0xb6c679d82c04442354aa1331e2abd074ad014f20d) (Q 0x3c33d3e69c224422b11f3e540 0xb6c679d82c04442354aa1331e2abd074ad114f20d)) (B7 1 (P 0xe040) (P 0x1080) (B8 0 (P 0xe080) (P 0x10c0) (Q 0xad2a8251440c 0x501909d921e11da2ac1a9742a644567a2e994fa0e) (Q 0x76afb31dc21e11b7cc85 0xe09f3091638764b091208f52e854c88acd014fa0e) (Q 0x6607cc4960c6e8c32e61f124d5c1 0x2dd1a25888984039153285cc98aef495020f) (Q 0x37efb9d71c38fe21b4250c0585 0x16e1d921e34823d4ba153222b3d174ca7d07140) (Q 0xc002cb4de0b219034e7380f5388c 0xec84761e584602d2a9742a644567a2e994fa0e) (Q 0x365141d99d197d629d7580b5748c 0x16e0d03b244823d4ba153222b3d174ca7d07140)) (B8 0 (P 0xe0c0) (P 0x1100) (Q 0x1412cc8342d41 0x1f39401a4c88ed11309153285cc98aed095020f) (Q 0x278c446d82a02f7cc81 0xe0df389263a768b111309153285cc98aed015020f) (Q 0x6607cc4960c6e8c33261f124d5c1 0x2de1a458c8a040393536864ca8b0f4d50a10) (Q 0x1913062299140 0x1f3ad263a768b111309153285cc98aed055020f) (Q 0xe02b58182a03188a6500 0xb74689da2c444c2454ca173262bbd274ed055020f) (Q 0x314220f98237133114c900 0xb74689da2c444c2454ca173262bbd274ed055020f)) (Q 0x37902e705c38f021b4250c0584 0x16d9d821c3442354aa1331e2abd074aa7906940) (B8 0 (P 0xe080) (P 0x10c0) (Q 0xf93ad691d35e74328f4106855c1 0xec94021e34823d4ba153222b3d174cd154fa0e) (Q 0x9e46dd61c22812b7cc81 0xe09f3091638764b091208f52e854c88acd014fa0e) (Q 0x3204a45bf304b0b5bd180 0x16e8d13b458889848a9942e64c577a4d055020f) (Q 0x9b61370a203185c32c56e8695dc0 0x16e1d921e34823d4ba153222b3d174ca7d07141) (Q 0xc002cb4de0b219034e7380f5388c 0xec84761e584602d2a9742a644567a2e994fa0e) (Q 0x71a0ec89c3b412c82cf7d40 0xb70ec96121e34823d4ba153222b3d174cd054fa0e)) (B8 0 (P 0xe080) (P 0x10c0) (Q 0x2b9d69fa1d3c6ac328f4106855c1 0xec94021e34823d4ba153222b3d174cd154fa0e) (Q 0x4f2140b9c21412b7cc81 0xe09f3091638764b091208f52e854c88acd014fa0e) (Q 0x504adf32051b15a940 0x16e8d13b458889848a9942e64c577a4d055020f) (Q 0x37efb9d71c38fe21b4250c0585 0x16e1d921e34823d4ba153222b3d174ca7d07140) (Q 0xc002cb4de0b219034e7380f5388c 0xec84761e584602d2a9742a644567a2e994fa0e) (Q 0x365141d99d197d629d7580b5748c 0x16e0d03b244823d4ba153222b3d174ca7d07140))),P 0xe559670c86041a8b412614505328188,B2 36 0 (B3 2 0 (Q 0x1008400 0x3173a84404505b) (P 0xe080) (B7 0 (P 0xe0c0) (Q 0x8ec19c3d60cec4831881bb5740a02 0x61a5788784138b52283cc68a6f394e20b) (Q 0x67acc1bdc945a538dfd80a5888b 0x1c03e5120c3cb011108671ea55099911554f20d) (Q 0xaf6674dc0e4cc3f0a41c78cd03708643 0x61e5808884438f52a84cc88aaf414f20d) (Q 0xa520ba3dc296c21c907a58ddc3 0x30f3b0446a5509991155e83a553c834a1047) (Q 0xf5c6d047be4ce324241c78cd03708643 0x61e5808884438f52a84cc88aaf414f20d) (Q 0xc19d44fd7e4cc1f5241c78cd03708643 0x61e5808884438f52a84cc88aaf414f20d))) (Q 0x2289fcc6009dc87 0x3e5198434ea15008751a82cc48a2e054da09),B3 2 0 (Q 0x1000400 0x3153a443844059) (Q 0x3364de2d95759ab4d570163c86 0x3093a653c66042a8b41261c50796e054ca08) (Q 0x322b6dcd2203dff210b11f0a5dc0 0x3a442065d44a0730a27bca53081ca7041),Q 0x616ab6d4724c1aaba71c56ae5ba661dc33ecf21c433821869e12f1dc1 0xc31f1910386a71053a28a530aa3d06,Q 0x13d080145cb57b4304048 0xd761871041841a8f41a6145279ae894e20a,Q 0x13d080145cb57b4304048 0x1aec31051ea106106a3d06985149e6a9c,Q 0x1bfa490298917179498e1c38e07b05a8814576dca22607109c1006fc9122260c8 0x618f8c881c3538829d1452985518b2507,Q 0x13d080145cb57b4304047 0xd661671041841a8d41661451798e854da09,Q 0x2c8776a822032b4dc7fdc8915fe0cd079e0c30a08412f1e67c73200 0x30921af884529938481dcfc4f983510b0d03] [B2 44 0 (Q 0x3792fca01c980c4fe1d72cac00c6 0xf7d701cd085516824c389ec6500161) (Q 0x60ee71b0484bcdc86 0x3a423504100084c7164d45a0930e27be1),Q 0x10508a2e4e046518e3c5c290b6931905 0x74446040636b62a2503983139f0202,Q 0x3792fca01c980c4fe1d72cac00c5 0xf796f9cc08151281cc189cc6101160,B2 44 0 (Q 0x3792fca01c980c4fe1d72cac00c7 0xf81709ce08351a82cc38a0c6900162) (B2 30 70 (B2 11 0 (B2 2 0 (P 0x1d618020906103088c741) (B2 30 69 (P 0x1d71b22010690408ac782) (B2 33 0 (Q 0x4014f7907546 0x1d7184206a5d0a991155f2ac045a59c8285f) (P 0x1df1c222d0a9432181345)))) (Q 0xd46402182502175ae68180 0xea20b10410ea450798b149f231c)) (B2 36 0 (Q 0x4014968be543 0x3803a8206a450798b149f12cc4545908105c) (B2 34 0 (Q 0xc0168efc4d45 0x1d610752a84cc78a8f01c0ace4585988205e) (Q 0x891373aca86981 0x1da10e844a1108092b8aa750d997161f5386)))),Q 0x1366f5b01c923a605ef718cb662741c4ac02148ddcbb61c0 0x1063e0386c65cfc4f984586a2d04,B3 3 0 (P 0x3a41040) (Q 0x16134ce7718597450e02017186229971e8bb2d39dcb32003192de618a0201 0x1f11cf63658d073a1885316a3d06) (Q 0x1366f5b01c923a605ef718cb662741c4ac02144306e87a200 0x1f01cd632831cfc4f986586a2d04),Q 0x1366f5b01c2f2a30ec07189fac092dcbac021083625ba1c0 0x3df398c2905c4e984582a2503,Q 0xcd36ff09d2aa03e98170991884 0x3a022c84040a8740a60c4d7bcc250515f] [B2 45 0 (Q 0x77c7f9c6906f94c7 0x3ad80d0110059b51a82cc48a2f954e05d) (Q 0x6c27cc35760817cc7 0xeb2ce40580ea3505989145f23a36005948685d),B2 45 0 (Q 0x1983874d98559e889 0x3b180d6820220152283cc6888f9d8786e) (Q 0x5681a6f5760567cc9 0xec2d040580ea450798d111f33a560059c8785f),B2 45 0 (Q 0x1bc97e501d5939e6f09739ae00c9 0x168603a9141e634537cec3d0005f) (Q 0xf8119afcd9dcdc2 0xb41f316764076087862c0752283cc68a6e954fa00),Q 0x19003604447 0x3ad51a82cc4884f9d6729c4565948685d,B2 45 0 (Q 0x255730155c65f2f540d4f40143 0x1c12178026144d7c616ea2505) (Q 0xdba63701d8ac020c92ccfbe0601 0x1d45988a6a250398513df13a160058c8585b)] [Q 0x1000801 0x8d63683cec05f,Q 0x1000801 0x8c634838eb85e,Q 0x501636a7b942 0x10890e59e706a3d0698b111f305e,B2 30 57 (Q 0x111af8508408 0x75c4020221c10ea3d0698b151f331e) (B2 36 0 (B4 1 (P 0xe080) (Q 0x6e5635440a 0x1c09d8105526844c78acf9966a9f45c50087846) (Q 0x16de3e5425033b4b3f540 0x3b681ca0893090b8ea650b995165f5ba9) (Q 0x1014802 0x77048b1f40e54c6f063)) (B2 34 0 (Q 0x4d88d45040b 0xec883780b391796922211aa550999115dc0aa1) (Q 0x50222284604546 0x1dd10e824a1115094b96a750d99916df6b81))),B2 30 51 (B2 11 0 (B2 2 0 (P 0x1db1802090211208ac881) (B2 30 50 (P 0x1dc1bc2010291308cc5c2) (Q 0x20190cf8dd46 0x3b63044054ca1732a243e940a5ac89857))) (Q 0xe2c0cbd855029d53060180 0xecd4aa13322233e961c80c90884)) (B2 36 0 (Q 0x4018adc9e544 0x3803b2206a5509991119f3ace45e5a488861) (B2 34 0 (Q 0x4018e0a00d46 0x1db10753285cca890f01c0ad04625ac89863) (B2 30 52 (Q 0x401b239a754b 0x3c250c40551a2133e26bf075c8288c068) (Q 0xcb0228409e0145c7 0x2010d9e023012d74551a2133e26bf0)))),B2 30 44 (Q 0x4017035e0543 0xec080a9141e634557ce8088785f) (B2 2 0 (B2 0 83 (P 0x182101871da2422182) (Q 0x30c332440b 0xc1104101671d92d2416a550999115d50211)) (Q 0x602536a2a5580 0x76040a0322011170549a1131e2b3e8)),B2 36 0 (B5 0 (P 0xe080) (B2 30 42 (Q 0x2324b502a38aed51100e 0x80204c54ee849a9b43265c4a7d8d1151a32) (B2 12 399 (B2 33 0 (Q 0x40bd95cc050a3f2dd01 0xb00ef0d3104e0d1a11509753e874cd898fb1a32a5) (P 0x582ca46d0892844790e1cf0a4d348)) (Q 0x102d302e2543 0x205c12d23ba45aa750d99912df5b405488ccaa04a))) (B2 33 0 (Q 0x83eb5096e1fb1761180e 0xb0061095702858f9157093536864cb894fa9a22a3) (P 0x1608e61385282)) (Q 0x823af31460eae9632a292200e9c3 0x31112a858f9157093536864cb894fb1a22a3) (Q 0xaae5742c6815d3a36d6cb64113e369df07da192091109b1e1326c18031a0a0d2ee03 0x8c988916092fb151baa89532ea6d0c)) (Q 0x38bcb57a700ba04ca 0x1d945c24c892d108b526844c788cfa1c0a94),B5 0 (Q 0xd407b27bba47dafa3210607bf55601 0x1d961a8b849d49a1131e2b3e8716a7c88845) (Q 0xf929949a2830db09fedfa061eb70e583b909532d3e408a4418978421d8a80153a03 0x118313282fa823aa18b1326a5d0a) (Q 0x3bb3ea9fcd646219fa4228b82a061a03 0xedbe96028c0b5095a9742a64c58750a848a047) (Q 0xaa84ee40ca46a8cd320cc3e8d7e204 0x1dc7d2b411896b12d53285cca8b2a888a848) (Q 0x19a378fa739144a498e882b680358c76fd12fa1ef19110819c5b6e4c19007b13ea38ee43 0x8c588114090fad513a98b332aa650b),B5 0 (Q 0xc6cdd48c2a4ef457b53e73ac3f4c8 0x30b11ee25081ec2a2112a3d0698b151e0a9d) (Q 0x471b2810da4c1911dc81081861fe0c77a642308fcc9b68134ca0c62f8c81d1a8047a753150da41 0x22e622fa02329f8ad31ea4d08) (Q 0x5c5f712dad686363fa41b1229fc91a03 0xecbe76028b8b4093a9342263c5674ca7c89046) (Q 0x9e159a1020e8670efa41865f4af880244 0xed3e861c8bcb4894a954266445774ea8089847) (Q 0x7b5f80d0e2451ba1fe0e22da0103ffed8e2be845ee3f318f0ca084c2911461a52443ac1900a85106ceee43 0x117b127d211d503a78af322a5509),Q 0x4d40d9146072e3c9166809184380107 0x80d8810d0c0b74e0d46a0b31229be5,Q 0x4d40d9146072e3c9166809184380106 0x8098790c0beb70e0d45a0930e293e4,Q 0x1393c8b2902491709e05b8190cb0436ba020418fe188e080a1454600145 0x3e3636231071c18a330aa2503] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem fXx(z:iW)(J:ℚ)(b:J+512<=2*(2*(z.x18-z.x19)+(z.x15-2*z.x19)))(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5181 z:=by
 have h:=pay ⟨30339569,26683295,-32687780,5591757,20885500,-26477117,-4403145,0,4000000010,43598271,644031,1665812,-11552465,4252893,1091719,0,616899⟩ (16225) (384062) ⟨by decide,by decide,by decide,io6⟩
 dsimp only[F5181,iV,coords,dJX,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (4:ℚ)/2*h+(1536248:ℚ)/2*b
theorem f5w(z:iW)(pay:∀ (d:jA)(C E:ℤ),ule .e .psi 128 d C E->0<=d.total 128 z.db (2*z.dt+z.du) (z.back+z.lI) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):eED z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem i2g(z:iW)(pay:∀ (d:jA),oU .a 64 d->0<=T0 64 z d):gd6 z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem cwv(z:iW)(pay:∀ (d:jA),oU .p 256 d->0<=T0 256 z d):cfr z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem inQ:Rules53 .a 256 ⟨36005612,24046836,-30724577,6436504,18380949,-24817313,2063467,0,15937363,31632131,625029,8429645,-17085020,5312453,951004,0,885408⟩:=rC [Q 0x46148405 0x139312212c952e81885041,Q 0x2c6248406 0x7486a0a498b10a022ca53081c85841,B2 36 0 (B3 2 0 (Q 0x1008400 0x3143a243443858) (P 0xe080) (B7 0 (P 0xe0c0) (Q 0x7624c44d8b429f702370f2d40a01 0xe9cc68a0f2d8529941056c86045) (Q 0x3db75a3989539756b0380658889 0xf8846b0c2ba438219c79911494da0a) (Q 0x901210b771ced84 0xd7140c9d669d52ba43823cc88a4d0d4da0a) (Q 0x923e64d892a83460670464889 0xf8846b0c21c508219c79911494da0a) (B7 1 (P 0xe040) (P 0x1080) (Q 0x32b42fcedcb6ae531761f431b1c4 0x16c95e21e100e44c98a6f394e20b) (Q 0x22d54dd98b4f622a46d32bd80 0xc394e9100bc724afcca8a8f3da0a0c) (Q 0x194e4905d72e49ab880fd5bd7787600 0xeb4c98a6f3986a9c41657887848) (Q 0x66b48145195877c95090fd5bd7787600 0xeb4c98a6f3986a9c41657887848) (Q 0xd8f771453fa81e189c90fd5bd7787600 0xeb4c98a6f3986a9c41657887848)) (B7 1 (P 0xe040) (P 0x1080) (Q 0x14f18c5d87d0c6c70e9ebbd51dc0 0xb64eb0cd99314de729c41657887848) (Q 0x22d54dd98b4f622a46d32bd80 0xc394e9100bc724afcca8a8f3da0a0c) (Q 0xc8d2172020e1f903258fb61e15c0 0x1862cf3ac12264c5379ca7105944) (Q 0x59230d1dc8592e6a1c70b8608a 0xb64af10c19e100e44c98a6f394e20b) (Q 0xa7f62b91c8b2056cbb70870fcca 0xb64af10c19e100e44c98a6f394e20b)))) (Q 0x703d0041 0xf8864a97214161031c3989139a294d),P 0x708714c389ab214b2052121101,Q 0x89f73205515101 0x7b6319829ce20810225b6452880e61158,Q 0x16f535b6104e082f81c253be6c500fa670541c2f810e08a9a5181 0x31452e711ef91840ce7a274c3,Q 0x21e45d007277b3f16d8896ca80100808dc00c0931237a00808b8b10360201 0xb258b9c223081a274c3,Q 0x2ec788da9c26dc28193a8190bb522cdcb2d4e3011d952639202 0x18310a52af70439c04091326095e] [B2 44 0 (Q 0x21562611832697c1561901083 0x7b8c446285e528724ae91598512dac200) (Q 0x1a8233454e041e8acc68f7907337bd03 0xe7089082c614a2d598512deea00),B2 44 0 (Q 0x55a3077c0245469fba4b7289c00c4 0x1ee2dd39457820cc3898c654b200) (Q 0x545e0e6c604cb5172dfd8051129504 0xe788a084c654aad6987131ef200),Q 0xb3c4a2c02061a6d377372b40084 0x1ee2dd39457820cc3884c654aa09,Q 0xb3c4a2c02061a6d377372b40082 0x1ed2db390570204c1894c5d49a07] [B2 45 0 (Q 0x252d6e4878cddd4c5 0xe9e03404401654c489cf894c85a) (Q 0x30eebc269d3c4d9e75c680cea7cc5 0x3a6b2d01603989139f0ba0600a64b105a),B2 45 0 (Q 0x27562ad078cbe54c7 0xeae03404401664c6888f914d85c) (Q 0x1657f7335d38229b26ee80c9b0cc7 0x3aaf8971a0211b80e63444600a6cb205c),B2 45 0 (Q 0x21cb31400205e8a43356344e00c7 0x2cd7c843035e0398d1414e200) (Q 0x5ae74735d340ae6dbee80c4d0cc7 0x3aaf8971a0211b80e63450600a6cb205c),Q 0xe800d3391621a60c4445 0x74df0200149312212cb5329a0b105a,B2 45 0 (Q 0x71ba3c0878dd9d4c3 0x2251d1c18804802c8984f814b858) (B2 46 0 (Q 0xd612a3ae614139f30c4b636eb5a00 0x2ca7c0748b084863880b00cc389ae7d4c267) (Q 0x1f600d3391621a60c4445 0x3a6f81018a4c05312202cb5329a0b105a))] [(Q 0x1000801 0x8a630830ea85c),(Q 0x1000801 0x8962e82cea05b),Q 0x4e8270065c5d486 0x1d44022388584298b111f1a8f,Q 0x49946aa02092716d8a5734fc00c5 0x10a61ab2d4c84e387312283e2,Q 0x9c5b6295c75c324f9c0814fc00c7 0x53653c8605f5a131a293e4,B2 30 89 (Q 0x100cb03a8d43 0x3aa202634527c880886050) (B2 36 0 (B4 1 (P 0xe080) (Q 0xc51b350409 0x1d670280c414c88a8f9165a9d4d850086846) (Q 0x40313fce351a41aa0141 0xecccb8aef9d672a040e5a448861) (Q 0x2b6f1a985d41fe6322b1372943 0xec88540e4456104899715df4a95)) (Q 0x4bc409d1da31e21d1422f7d81 0xa74eb08208ab78a94c88a8f99c020e)),B5 0 (Q 0xf0bc2821cdb1c6318d098efa5601 0xc284720f38454263c467caa7135845) (B2 30 85 (Q 0x16989d26166129e5404ec0c408a60209583c02883cd66d80 0x188a052841213729f7d112665344) (Q 0x186f41f60e00b 0x1d8100814892d1284122654497d0d114fa6e)) (Q 0x3f36f72d822ec969fa70e704a 0xe00ec0da7cab050216712444023cc9890d0d4f26d) (Q 0xe63932e0de45110aa41c8efce5c9c3 0x1d97ccb3502968126448244ca892d114fa6e) (Q 0xcf860dca7e461158241c53fc4339c3 0xecbe65b8814b40cd126444244ca892d114fa6e),Q 0xc32ce846e0655ec30b290ae50ca03 0xea30845223a624517c6a688605e,Q 0x8e5e3a58024e9fd49f8c0f921ec00104 0xe9227112c31654c389ef854c042,Q 0x472f1d2c02573d800404cf4fbefee03 0xe9a01114c3565cc48a0f894c84e,Q 0x9c5b6295c75c324f9c0814fc00c4 0x2982984242e2cd38330e27be1,Q 0x9c5b6295c75c324f9c0814fc00c3 0x2972964202dacc38330a273e0] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem f5N(z:iW)(pay:∀ (d:jA),oU .a 256 d->0<=T0 256 z d):dII z:=by
 have h:=pay ⟨36005612,24046836,-30724577,6436504,18380949,-24817313,2063467,0,15937363,31632131,625029,8429645,-17085020,5312453,951004,0,885408⟩ ⟨by decide,by decide,by decide,inQ⟩
 dsimp only[dII,iV,coords,dJ7,Ct,coord]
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
theorem ezK(z:iW)(pay:∀ (d:jA),oU .f 1024 d->0<=T0 1024 z d):dIK z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem igI:adu .g 32 ⟨98892137,88929853,-138072741,33702566,35333930,-69036355,-16537385,14698300,5183254,142409999,0,-300057,-25461014,0,3889968,202652,1032590⟩ 10000010:=spC [Q 0x8d148805 0x3de11331241c4252e81885041,P 0x3dc14031d4a9080ac70646c4c40930c2,Q 0x83146952c8843 0xf706888752a4202b1c198523626204,Q 0x20c520b62d9042 0x1a026562a9420e154e04c191912de3203,Q 0x32f07418803 0x1637b8b7824a9539e4586308298323626204] [Q 0xfa1047de24185c1 0x1631cf114f748205698523626209,Q 0x1d10a037f89980 0x58c159011c5983236263de,Q 0x22786dad8b601084996dec1c0 0x58c7282b4c191b131eea02,Q 0xda10f7aa5a8d80 0x1639d011730a41c4d7bc82882857,Q 0x22786dad8b60109328a8141 0x58e828e1cc291d135ef057,Q 0xba108663fec85c0 0x1631cf114f748205698523626209,Q 0xdd54a92dc660109328a8140 0x58c73e6148d898f7504856,Q 0x397361758ba0107d13e2e580 0x2c522a21ce4cc191912dee208] [B2 45 0 (Q 0x700484f39143 0x16408c38442f004c492113df185b) (Q 0x574240d5d81b8a7186122845 0x75301a02100b326249089ef88b405b),B2 45 0 (Q 0x2dbc9420807 0x594758474447c859486e1198d2490005d) (Q 0x99454144c0197d3f50580 0xeb60398d24a223e35c88084705d),B2 45 0 (Q 0x13139b539007 0xb28474537c859486e1198d2510005d) (Q 0xa89287b5c1861c98510a847 0xeb60398d24a28be35c88084005d),Q 0x1744399454410c05 0x3e138029662483884b313485b,B2 45 0 (Q 0x7b10786ca58181 0x58c22a25be03a458484e0d98523100059) (Q 0x4ca2a018460104723dd25dc1 0xe93df5c089c4560098523a26859)] [(Q 0x1000801 0x8b632834eb05d),(Q 0x1000801 0x8a630830ea85c),Q 0x501138fd7d981 0x2c911a170e14c5927111f220c,Q 0x700eb35824981 0x2c87c62182d9c298924a28a0b,Q 0x1010db211942 0x2ca7ca221069c198d2162205d,B2 30 11 (B2 33 0 (B2 2 0 (P 0x1d81802098620421e17c5) (Q 0x1f158dd50127910a1984 0x5823002fbe53ae54c42dca99121e2aa0f)) (P 0x1de1c02210514322a12c5)) (Q 0xa009fd799d44 0x1651d52d4201f2a01219722634858a6e8d3585d),B2 33 0 (B5 0 (Q 0xc018985a24020e626fa580 0x1d74062456814e99125a23be774aa7936846) (B2 30 10 (Q 0x4bc00752340c 0x1db1008188a4cb933129f42d35429c0b5049) (Q 0xcbfbe153440c 0x8058a44ca121138d32e4cc4a7d0a8538049)) (Q 0xde8725484cbdeaf61240b 0x582249099c599526224be75409bcb7048) (Q 0x4a2d0d48a422e2a610c0c 0x2cf1265050a9c6997266253e85429c0d7849) (Q 0x4a2d0d48a422e2a610c0c 0x2cf1265050a9c6997266253e85429c0d7849)) (Q 0x4a2d0d4a719ba1508c0e 0x5825c44aa133913364dc4c7d4a8d3904b),Q 0xb3c3663608c06 0x1d54005a44790b98b24e293e259aa6d35043,Q 0x883aa5add02f31359b712e844 0x3a6800464c3923141f02cb5329a0b3842,Q 0x38053700769892 0xf856416311882ce0c5148616e62485,B3 5 0 (Q 0x29ccd814d5399b438a045 0xb204605b380808a5cc4925145f1a43) (Q 0x1cdd73af1cd41714d463b0448 0x10316b11cb3c2f1c198f20e213e6) (Q 0x5bd3cb58e68112a96a43580 0x5a1f0ae311882ce0cc49251452185b),Q 0x5a856481cdb6e82f5388043 0xe0a272cc225654c292113df0859] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem cwE(z:iW){sel:Gj.KO}(pay:∀ (d:jA)(C E:ℤ),uiA sel 32 d C E->0<=T0 32 z d+C*z.mix+E*z.x23):b2T z:=by
 have h:=pay ⟨98892137,88929853,-138072741,33702566,35333930,-69036355,-16537385,14698300,5183254,142409999,0,-300057,-25461014,0,3889968,202652,1032590⟩ (0) (10000010) ⟨by decide,by decide,by decide,biX igI⟩
 dsimp only[b2T,iV,coords,b3r,Ct,coord]
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.oG.Frame
section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
theorem igK:adu .g 64 ⟨4000000500,2453522089,-3999999980,975789030,1024211085,-1999999975,-414062502,185643566,288237025,2000000010,0,908296842,-947942330,0,236985614,0,0⟩ 3511519431:=spC [Q 0x46148405 0x272212c952e81885041,Q 0x6a3a0ae9d1d4739152c8843 0x18c21d4a9080ac70626204,Q 0x27e182ffdd14fc303562ec03 0x18c21d4a9080ac70626204,Q 0xebf73badc8ebf73bac08098842 0x132b194a1070aa70225a03,B2 42 0 (Q 0x38237c8664404 0x7bab00e815f0951354b20534845c63883) (Q 0x23e24840e 0x642d13b42342a4577cea810790b)] [Q 0x2a10bab6eaad80 0x1691cf18c22a263dd52a82482056,Q 0x37f10bc0c20e5710329330f52e02 0xa54e7840898b58af0c6,Q 0x1fceb2789c8aee78c5c7090443 0x5a4a542b1c0898f75010ca,Q 0x6e10cb024c005c0 0x1699d018e22e26bde52c82882857,Q 0x6e8c2b65e040108bbc3b781c1 0x3a11356f29640631c45057,Q 0x581260027107c43 0x1691cf18c22a263dd52a82482056,Q 0xe95310ee2045e10b81fa4d55c0 0x2d239e3184544c7baa5504856,Q 0xa2e9ac1e2049e10781fa4d55c0 0x2d139c31444c4b7b8a5104055] [B2 45 0 (Q 0x6f108f021eb48202 0xb884644d3a858c85e0f5348006405b) (Q 0x89e3bac2204bc11388073b58e00 0x1d4c0713d7129a4043204605b),B2 45 0 (Q 0x100936c27ed84 0xb64eb08e8a659486e115388006505d) (Q 0x158b6b7596b5e599c4710f847 0x1d6c06808402ce888f914e05d),B2 45 0 (Q 0x100936c27ed84 0xb64eb08e8a659486e115388006505d) (Q 0xe8a561b0e0c2c01df02713c07 0xeb603404201674517c8a706505d),Q 0x1f846eab4a56611405 0x7c270052c42598a693485b,B2 45 0 (Q 0xcea2914176bbc46 0xb804544b53074884859c1a804a00c3) (Q 0x7810eef7e051ff120507387100e67dc95de1dbc07108043 0x530f804511940380226966)] [(Q 0x1000801 0x8b632834eb05d),(Q 0x1000801 0x8a630830ea85c),Q 0xe0147ae3a0e41020ff7e1c840602 0x8a59aa6c2e150888f8d061c1,Q 0x5091949f181d0c54f4c6e06854d1da0736ae989869200a5109b7a5d167a02 0x105be238232027c51,Q 0x3229c555803831877c750a447 0x2ca7c87584420129a10a22291,B2 30 22 (B2 33 0 (Q 0x6367ed9e724408 0xeb88158080c870447ccc7ae4c54) (P 0x1de1c02210514322a12c5)) (Q 0x100c83251565c3 0x5b2754650807c8804b510cb9114d3585d),B2 33 0 (B5 0 (Q 0xf7dc5f89c4602173c83795c0 0xeba0312311df2ad053c9b4b6046) (B2 30 21 (Q 0x2405b40d5b027084e5147ef603 0x40215222b4cedc4a7d4a8538049) (Q 0x40633a2b804713df6b3a980 0x7690316f123129f42d35429c061049)) (Q 0x3df6813171040b 0x3b2f9d622052d23044a4495409bc89048) (Q 0xf7d93d484d747a2571040c 0x58a33c4994142a71a253e85429c0d7849) (Q 0xf7d93d484d747a2571040c 0x58a33c4994142a71a253e85429c0d7849)) (Q 0xb9e2ed185337131f00e 0xb04a1095426722263ea5469c8d884b),Q 0x69e4c446ca8fc608406 0x7550014f217149f12cd5369a8d4843,Q 0x823dbf66464d63960e0671cbd084 0xe9a002ce226283e0596a6534042,Q 0x1748dd144b8b944c624405 0x1643e22c6231059c18a2a692185b,B3 5 0 (Q 0x2169f6f7181c72705eaee0636e8ab327350e6a8bf120045110b2d74843a00 0x808a5be219013e28a43) (Q 0x92d719f83091c47ed3c15e2a8e1cbe36cb922a1860c0c17ab25217e8913ce67195dc1 0x14ebe541c14a211d7) (Q 0x2a89eb59c60d6b9ada0671c45085 0xea2012d022a28be1598a6921840),Q 0xbee98230081c5e1c17bc0246144cd087481c970f0600024620020716412647601 0x14c3e0412134f3c4f] (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows jZ.jY
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem cwH(z:iW){sel:Gj.KO}(pay:∀ (d:jA)(C E:ℤ),uiA sel 64 d C E->0<=T0 64 z d+C*z.mix+E*z.x23):b2U z:=by
 have h:=pay ⟨4000000500,2453522089,-3999999980,975789030,1024211085,-1999999975,-414062502,185643566,288237025,2000000010,0,908296842,-947942330,0,236985614,0,0⟩ (0) (3511519431) ⟨by decide,by decide,by decide,biX igK⟩
 dsimp only[b2U,iV,coords,b3s,Ct,coord]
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
theorem dEr(z:iW)(pay:∀ (d:jA),oU .even 1024 d->0<=T0 1024 z d):cWq z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem bQc(z:iW)(pay:∀ (d:jA),oU .even 512 d->0<=T0 512 z d):bId z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem bAk(z:iW)(pay:∀ (d:jA),oU .f 512 d->0<=T0 512 z d):bt2 z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem cwJ(z:iW)(pay:∀ (d:jA),oU .f 512 d->0<=T0 512 z d):cfz z:=by change (0:ℚ)<=0;exact le_rfl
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
theorem iej:aeO 32 ⟨1000000010,767548193,-444444434,434027780,260416677,-260416661,-399305556,0,104166677,510416673,0,0,0,0,0,0,0⟩:=
  evC (P 0x6aa9020a1440) (P 0x28b2061300) (B4 2 (B2 40 2 (B2 32 0 (Q 0x4d43e21dd1584dbc4621404 0xe08e7917102f0102949) (B2 30 12 (Q 0x1009f0b48ad82 0xe888060e81885058) (B2 40 1 (Q 0x2c1fbcfc5c0617e8f261afc46 0x40857380a650394f) (B2 4 0 (B4 0 (Q 0x10152a05cd583 0x3a88004229b4d45088685c) (Q 0x39df0f6fd81cf3c8b 0x432032241714f154) (Q 0x1014401 0x8d63283ceb05d) (Q 0x1014400 0x8c630838ea85c)) (B2 30 13 (B2 2 0 (P 0xea8c0102c2d0514221c1706) (Q 0xc02add8cd2614c6ae9389c0 0x7504205c)) (Q 0x278462910a51fa0e11c5 0x5b2a2201081d3)))))) (B4 0 (B2 36 0 (P 0xe100) (B2 31 0 (Q 0x8474cf3614c08 0xea2033005a0482ca5349a486045) (B2 30 11 (Q 0xd3ecc9985101cd3ec65581 0xea88040854565a9b4d46a086846) (B2 32 10 (B2 31 2 (Q 0x12021840b 0xeb206104b354ea6c3005ac87848) (B2 30 12 (B2 33 0 (Q 0x103289be4b580 0x76440a083045b08931459ea7d3704a) (P 0x3125cc2)) (B2 31 3 (Q 0x903084745379c0 0xec081410450a8acf53e9b8d684a) (B2 4 8 (Q 0x2034423a29bdc0 0x1d91048248aad05409bca904b) (B2 30 13 (B2 2 0 (P 0x1dc1802058920c22e5542) (Q 0x211d34d649810 0xee20b2843004c2d25449c48b84d)) (B2 31 5 (Q 0x703c423a1c11c0 0xed88141645caa2d25449c4d804d) (B2 4 12 (Q 0x104211d0e0980 0x1dc1048308c2d35469c8aa84e) (B2 30 14 (Q 0x10416135eb181 0x1de1008348cad45489ccab84f) (Q 0xaf148c12 0x3ba834402d45489cc8c84f))))))))) (B2 31 2 (Q 0x12021840b 0xeb206104b354ea6c3005ac87848) (B2 30 12 (B2 33 0 (Q 0x103289be4b580 0x76440a083045b08931459ea7d3704a) (P 0xe286)) (B2 31 4 (B2 2 0 (B2 31 3 (Q 0x903884745379c0 0xed083414458a9ad15429c0d784c) (B2 4 8 (Q 0x203c423a29bdc0 0x1db10882c8bad25449c4aa04d) (B2 30 13 (P 0x1dd18620189a0d2305581) (Q 0x11130423a1c11c4 0xee080418460aaad35469c8d884e)))) (Q 0x1a806454b40e 0xc0104b408a215392a813784b)) (B2 30 13 (Q 0x3030423a29bdc1 0xed080412454a9ad05409bcd684b) (B2 31 5 (Q 0x7038423a1c11c0 0xed081414458a9ad15429c0d784c) (B2 3 48 (Q 0x103e11d0e0980 0x3b882c412d25449c48b84d) (B2 31 6 (P 0xee20c3005c480895186c613) (B2 30 14 (Q 0x204108e870581 0xef08041a464abad45489ccd884f) (Q 0xaf148c12 0x3ba834402d45489cc8c84f))))))))))))) (Q 0x6ca78035c3c264efb871f2047 0x10188e0b0a68e0950) (Q 0x2c2b1356023e056d1808402021cbb53d853010b041 0x532829211d2) (Q 0x6ca78035c3c264efb871f2045 0xe0a261181594c14e))) (B2 40 2 (B2 30 13 (B2 2 0 (P 0xe80c0102c190294321215c2) (Q 0x635750bdc8500d8d5d2c01c0 0x1cf40a22421317)) (Q 0x2910651fa0e11c1 0x8041673885056)) (B4 0 (B4 1 (B2 36 0 (P 0xe040) (B2 31 0 (Q 0x8474cf3614c09 0xeaa053005a448acb5369a886847) (B2 30 11 (Q 0xd3ecc99851020d3ec65581 0xeb08040c5496629c4d66a487048) (B2 32 10 (B2 31 2 (Q 0x12021840c 0xeba08104b394f26d3005b08804a) (B2 30 12 (B2 33 0 (Q 0x102f1aba2b982 0xb00ed0d01028288a9535409bcd684c) (P 0x3125d02)) (B2 31 3 (Q 0x903484745379c0 0xec881414454a92d05409bcd704c) (B2 4 8 (Q 0x2038423a29bdc0 0x1da10482c8b2d15429c0a984d) (B2 30 13 (B2 2 0 (P 0x1dd18020589a0e2305582) (Q 0x211d34d649811 0xeea0d2843004cad35469c88c04f)) (B2 31 5 (Q 0x7040423a1c11c0 0xee08141a460aaad35469c8d884f) (B2 4 12 (Q 0x104611d0e0980 0x1dd1048388cad45489ccab050) (B2 30 14 (Q 0x10456135eb181 0x1df10083c8d2d554a9d0ac051) (Q 0xaf148c13 0x3bc83c402d554a9d08d051))))))))) (B2 31 2 (Q 0x12021840c 0xeba08104b394f26d3005b08804a) (B2 30 12 (B2 33 0 (Q 0x102f1aba2b982 0xb00ed0d01028288a9535409bcd684c) (P 0xe286)) (B2 31 4 (B2 2 0 (B2 31 3 (Q 0x903c84745379c0 0xed88341845caa2d25449c4d804e) (B2 4 8 (Q 0x2040423a29bdc0 0x1dc1088348c2d35469c8aa84f) (B2 30 13 (P 0x1de1862018a20f23255c1) (Q 0x11134423a1c11c4 0xee88041c464ab2d45489ccd9050)))) (Q 0x1a806454b40f 0xc0104b448aa16396a853804d)) (B2 30 13 (Q 0x3034423a29bdc1 0xed880416458aa2d15429c0d704d) (B2 31 5 (Q 0x703c423a1c11c0 0xed88141845caa2d25449c4d804e) (B2 3 48 (Q 0x104211d0e0980 0x3ba834412d35469c88c04f) (B2 31 6 (P 0xeea0e3005c880896186c654) (B2 30 14 (Q 0x204508e870581 0xef88041e468ac2d554a9d0d9051) (Q 0xaf148c13 0x3bc83c402d554a9d08d051))))))))))))) (Q 0x8474cf3614c05 0x1d140250046ac752e99884843) (B5 0 (P 0xe080) (Q 0x423a4218748d99e3570d80c 0x28a205099c85a4a793684a) (Q 0xc6aec61926014dc34b995c6 0x582249099c853c9b4a804a) (B2 31 0 (P 0x28e6b80) (B2 30 11 (Q 0x4020c00 0xeda0c29045061b11) (Q 0x698cbc99ca7015571b433dc9 0x805a24550b1cb5429c0a984d))) (B2 31 0 (P 0x28e6b80) (B2 30 11 (Q 0x4020c00 0xeda0c29045061b11) (Q 0x698cbc99ca7015571b433dc9 0x805a24550b1cb5429c0a984d)))) (B2 33 0 (B5 0 (P 0xe0c0) (Q 0x423a4218748d99e3570d80d 0x28c2050a1c95a6a7d3704b) (Q 0x423a42190b2d061b60480d 0x58830449a14392a7d3704b) (B7 2 (P 0xe080) (B2 31 1 (B2 30 11 (P 0x3ba30989a0e2942640) (P 0x3b8201069812e24544)) (B2 30 11 (P 0x1dd184c4d071812e02640) (B2 31 2 (Q 0x120218412 0xeea0e102b51522733005c88b050) (B2 30 12 (P 0xef8c4100c550811a2b06c81) (B2 31 3 (P 0x3be205081802e84607) (B3 1 2 (Q 0x3869a294b7b91ae7619015 0x16608262e46dc3a003a2a9d3b053) (Q 0x2050423a29bdc0 0x1e01048448e2d754e9d8ac853) (B2 31 5 (P 0x2826d80) (B2 30 13 (P 0x1e31902018ca1423c5702) (B3 1 3 (Q 0x507f7554a12d915d942fbfcee00 0x78d67a142863685038a5549e48f856) (Q 0x105e11d0e0980 0x1e31028508facf5549e4ae056) (Q 0x189c921b15c63575895c0 0x2cf3c8c690a09f5549e4ae856)))))))))) (P 0x3740) (Q 0x270ae4c1863d14ffc62ca44f 0x600b444aa16396a853804d) (P 0x5200) (P 0x2080) (B2 31 1 (B2 30 11 (Q 0x400cc00 0xf121328a46864b1e) (P 0x3c2201091812ec4686)) (B2 30 11 (P 0x1e260884cc09751942780) (B2 31 2 (Q 0x120218417 0xf1213102b3954a783005dc8d855) (B2 30 12 (P 0x1831e41982010a91f2ba6dc1) (B2 31 3 (P 0x3c82050a9802f24749) (B3 1 2 (Q 0x3869a294b7b91ae761901a 0x168882638481c32003acab13d858) (Q 0x2064423a29bdc0 0x1e510485890ad15589ecaf058) (B2 31 5 (P 0x2826ec0) (B2 30 13 (P 0x30a3d0340402192465842) (B3 1 3 (Q 0x507f7554a12d9171942fbfcee00 0x7a16a21928637c52b8955e9f89205b) (Q 0x107211d0e0980 0x1e8102864922d455e9f8b085b) (Q 0x189c921b17063575895c0 0x2d43d2c7d0c8a455e9f8b105b))))))))))) (B7 2 (P 0xe080) (B2 31 1 (B2 30 11 (P 0x3ba30989a0e2942640) (P 0x3b8201069812e24544)) (B2 30 11 (P 0x1dd184c4d071812e02640) (B2 31 2 (Q 0x120218412 0xeea0e102b51522733005c88b050) (B2 30 12 (P 0xef8c4100c550811a2b06c81) (B2 31 3 (P 0x3be205081802e84607) (B3 1 2 (Q 0x3869a294b7b91ae7619015 0x16608262e46dc3a003a2a9d3b053) (Q 0x2050423a29bdc0 0x1e01048448e2d754e9d8ac853) (B2 31 5 (P 0x2826d80) (B2 30 13 (P 0x1e31902018ca1423c5702) (B3 1 3 (Q 0x507f7554a12d915d942fbfcee00 0x78d67a142863685038a5549e48f856) (Q 0x105e11d0e0980 0x1e31028508facf5549e4ae056) (Q 0x189c921b15c63575895c0 0x2cf3c8c690a09f5549e4ae856)))))))))) (P 0x3740) (Q 0x270ae4c1863d14ffc62ca44f 0x600b444aa16396a853804d) (P 0x5200) (P 0x2080) (B2 31 1 (B2 30 11 (Q 0x400cc00 0xf121328a46864b1e) (P 0x3c2201091812ec4686)) (B2 30 11 (P 0x1e260884cc09751942780) (B2 31 2 (Q 0x120218417 0xf1213102b3954a783005dc8d855) (B2 30 12 (P 0x1831e41982010a91f2ba6dc1) (B2 31 3 (P 0x3c82050a9802f24749) (B3 1 2 (Q 0x3869a294b7b91ae761901a 0x168882638481c32003acab13d858) (Q 0x2064423a29bdc0 0x1e510485890ad15589ecaf058) (B2 31 5 (P 0x2826ec0) (B2 30 13 (P 0x30a3d0340402192465842) (B3 1 3 (Q 0x507f7554a12d9171942fbfcee00 0x7a16a21928637c52b8955e9f89205b) (Q 0x107211d0e0980 0x1e8102864922d455e9f8b085b) (Q 0x189c921b17063575895c0 0x2d43d2c7d0c8a455e9f8b105b)))))))))))) (P 0x5242))) (Q 0x6ca78035c3c264efb871f2046 0x10188d0aea64e094f) (Q 0x31aa81d60c405 0x3a2804a208d52e90886058) (Q 0x6ca78035c3c264efb871f2044 0xe0a251161554b94d))) (B2 40 2 (B2 30 12 (Q 0x1011f0b48ad81 0xe908061081c85859) (B2 40 1 (Q 0x2c1fbcfc5c0617e8f261afc47 0x40858380a6904150) (B4 0 (Q 0x10192a05cd582 0x3a880041a9b4d45188685c) (Q 0x39df0f6fd81cf3c8b 0x42a032241714f154) (Q 0x100c401 0x8d63283ceb05d) (Q 0x100c400 0x8c630838ea85c)))) (B4 0 (Q 0x8474840618c07 0x1d34005104790b59aa6534042) (Q 0x6ca78035c3c264efb871f2049 0x1018900b4a70e0952) (Q 0x2c2b1356023e056d1808402021cbb53d853018b041 0x536831211d4) (Q 0x6ca78035c3c264efb871f2047 0xe0a2811c1614d150))) (B2 40 2 (Q 0x1034c00 0x745031421a622981858) (B4 0 (Q 0xe2d423997145447 0x1d34005104790e58aa6534042) (Q 0x6ca78035c3c264efb871f2049 0x1018900b4a70e0952) (Q 0x2b761d49863018b041 0xa682d95110c841211d4) (Q 0x6ca78035c3c264efb871f2047 0xe0a2811c1614d150)))) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.jZ.jY
namespace ProximityPrize.SubmissionBinaryLower.oG.Frame
open Lean (RArray)
open FQ RationalRows
open jZ.jY
theorem ifP(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):fUQ z:=by change (0:ℚ)<=0;exact le_rfl
theorem ifQ(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):fUR z:=by
 have h:=pay ⟨1000000010,767548193,-444444434,434027780,260416677,-260416661,-399305556,0,104166677,510416673,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,iej⟩⟩
 change (418702222688256+((-208333354)*z.cr+(3055555586*z.db+(2500000070*z.dt+(1388888914*z.du+((-1020833346)*z.joint+((-434027780)*z.x10+((-798611112)*z.x14+((-32)*z.x15+((-520833354)*z.x17+(399305556*z.x18+((-920138846)*z.x19+((-2000000020)*z.x4+((-1535096386)*z.x5+888888868*z.x6))))))))))))))<=0
 norm_num [jA.total,jA.offset] at h
 linear_combination (2:ℚ)*h
theorem ifR(z:iW)(pay:∀ (d:jA),oU .even 32 d->0<=d.total 32 z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr):fUU z:=by change (0:ℚ)<=0;exact le_rfl
end ProximityPrize.SubmissionBinaryLower.oG.Frame
end
