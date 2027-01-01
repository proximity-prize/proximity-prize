import ProximityPrize.SubmissionLower.QuinticPanel1N1
import ProximityPrize.SubmissionLower.QuinticSpectrum
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
namespace PackedQuinticQuinticPanel1N4
private def read(bits packet i:Nat):Nat:=
 (packet >>> (i*bits))%(1 <<< bits)
private def up(signed factor:Nat):Nat:=
 if signed%2=0 then signed/2*factor else 0
private def down(signed factor:Nat):Nat:=
 if signed%2=1 then signed/2*factor else 0
def atIndex(n block step ob rb mb ab bb cb eb fb header data i:Nat):Nat:=
 if i<n then
  let j:=i%block
  let h:=read (ob+rb+mb+ab+bb+cb+eb+fb) header (i/block)
  let off:=read ob h 0
  let h:=h >>> ob
  let r:=read rb h 0
  let h:=h >>> rb
  let v:=read mb h 0
  let h:=h >>> mb
  let a:=read ab h 0
  let h:=h >>> ab
  let b:=read bb h 0
  let h:=h >>> bb
  let c:=read cb h 0
  let h:=h >>> cb
  let e:=read eb h 0
  let f:=h >>> eb
  let q2:=step*step
  let q3:=step*q2
  let q4:=step*q3
  let d:=120*step*q4
  let residual:=(data >>> (off+j*r))%(1 <<< r)
  let p:=((((up f 1*j+up e step)*j+up c q2)*j+up b q3)*j+up a q4)*j
  let m:=((((down f 1*j+down e step)*j+down c q2)*j+down b q3)*j+down a q4)*j
  ((residual*d+up v d+p)-(down v d+m))/d
 else 0
end PackedQuinticQuinticPanel1N4
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
def neM7:WindowRows:=
 ⟨⟨⟨0,fun _=>0,fun _=>0⟩,fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0⟩,
⟨⟨0,fun _=>0,fun _=>0⟩,fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0⟩,
⟨⟨0,entry 27 0x5f5ebcd,entry 23 0x29485c8347d8⟩,entry 28 0x8dd8ece,entry 34 0x229e7736c,entry 15 0x4001⟩,
(PackedQuinticQuinticPanel1N4.atIndex 1025 48 9 13 5 35 37 33 32 29 25 0x2beb015046ae20024cc7004acd100443f3b82e24014c4272ed1195a4f0c839d470000f8c8002f9e40094caa4106963f227b52f490a9e5453a489780241cf01146a460613af500f124aef16a0f092e53115ff4c83fc000043e0003aa3000e426f046bd0ab8cd5630092876111350dec000010b000118580050f55820612ddc71ee896093a0e388484f0000004280006094001df1f40f1aeeda3e2c428c097bae422c2750000a4cc0030cb4000b90160829c0c321d0d9cb248fb11da66318000001e00011ef000163d2041dd97d924697d3122ed3b95b0980000000700008a780016d0502176abac9d430dde909ed681284ba000000800004b0400116f20112e804254472abd87db9720cc15b8000003000029a6000c0ee008ea2b472d0dbf5963afcde3f812c4000005c0001a7d00080cfa04ad35be980c256701b6ca915f055c0000054000117b80054efc027bba6accd382f428c9baf48482ab000004c0000c53400386a80156654fa6d79b3e505b716337c252800003c800091020026406c0bba60993a778c04828b1531fc1a7000003a400075db001b01a206934d4b9f4cc851311a85ffaa0d2600003cc0006a0e80144ede03ce576d50d38e09d0763014ad868a00004e500071204010fbaf82508280291c3955782ea62118053d80008ed000a1db20114e8e8189cec914ff33f398108bfab3439980020de401b35ab01c1ee1214464cdbad254c0d304825f4a12c8a153c516a706539c145736f74fc33b7e03beb41f800053f226e000 0x20738747d3600dde9ebd716cc91aaa21f63704bd6f4abb53da6952e3efb42f9494e871d030fdc8c9e84991e09e4850ebc30a36e000000000000ed66095d707f9606d7ef9e5e72c9afd65c18255cb968a58e162d596d6b35c9d7a7609589763c9931653994964918e3622d8255ef17585c116ca5acd6c85c3178160958f1675dac36e65c3571a5bfd6ab182500416b859194918b837b736b66626060616365696b6f7173737372706e6b68666463626364676b71777d838789867e6b1bcd488166f97a12844d87d98697821f7bc274956d7166f961a25db35b4f5a775b0f5ce65fb8633166f96ab46e08709f7234729071926f386b9a66f961c15c8a58235593561e5b4f66f76cef66f957e542da2b621571056100000a902acf66f904a49144924a49224a49244924948a6dc8d990044405500011040111afa8910014000416a94444000154c3b37309d3a6c7b94b6bd4ba32e20512f09d04201100000501a03805b07e09d0b80cb0d70dc0da0d00c20b109d08a07906b06206006407008309d0bd0df10212113613c12b0f909d1059500010054040055141549100000555001545400156401fc407000c7e5040000050000044150159548fef0008a5781c0ff7f8797016faa9545555aa9aaaa555550536e48da4da4db4db69b6936db4936db6da09c9648e391b71b71b9238db9246dc92491b0a5db5b6c92492492ddadb248e4924bb6dac025d2a5293941ee735ac6b5ae73e108c20f7b9cd6b18c6b9cf8ce95b566e00aa357c18f0deb14a6468701f3d7afe0c48d265cd9d3a6cb931a24180f9ebd7d0a34da76f167d39ae460007658a3d587316223c187b0e4da7b145ccb15592ac566b0d6daf7628cc1a435a6c8d91adb4b664c517a2d356ca854b29a55eb618a36277f08a414cd9e132e1e31400000018f6a453f220d28331d2ab63c4f90773770e474d1ac87c3190885b29a0a7e44137ed024cadc46e7c08be6011a67c2452c04bca989f5f714fc882c15c85bf738bdee718365c30ae60605598bb65816606429f9104d5ae08c7750fd0181ca1443549b86914c0e189e21294853f220ddb8b2523f8631ccd0456d29c0b967e556f772561e5bd0a7e44)⟩
theorem nB2L:WindowRows.Booked 1 12176043 Interval.bill1 b1_12:=
 ⟨neM7,by decide+kernel⟩
end Iris71.Certificate.Corridor.Auction
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option maxRecDepth 26000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
def naw3:Docket:=
 ⟨neM7,Sequence72.packed 0 0 0 0 0,Sequence72.packed 0 0 0 0 0⟩
theorem nf9L:naw3.ok 1 12176043 b1_12 Interval.bill1=true:=by decide+kernel
end Iris71.Certificate.Corridor.Auction
end
