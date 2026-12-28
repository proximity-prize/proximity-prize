import ProximityPrize.SubmissionLower.QuinticSpectrum
import ProximityPrize.SubmissionLower.QuinticPanel0N0
import ProximityPrize.SubmissionLower.QuinticPanel0N1
set_option linter.all false

set_option Elab.async false

namespace PackedSmallQuinticCut0N0

def read (b p i : Nat) : Nat :=
  (p >>> (i*b)) % (1 <<< b)

def atIndex (n block ob rb pb sb tb header data i : Nat) : Nat :=
  if i<n then
    let h := read (ob+rb+pb+sb+tb) header (i/block)
    let r := read rb (h >>> ob) 0
    let j := i%block
    let y := (data >>> ((h % (1 <<< ob))+j*r)) % (1 <<< r)
    let v := read pb (h >>> (ob+rb)) 0
    if sb=0 then v+y else
      let s := read sb (h >>> (ob+rb+pb)) 0
      let t := read tb (h >>> (ob+rb+pb+sb)) 0
      let gain := y + (if v%2=0 then v/2 else 0) +
        (if s%2=0 then s/2*j else 0) +
        (if t%2=0 then t/2*(j*(j-1)/2) else 0)
      let loss := (if v%2=1 then v/2 else 0) +
        (if s%2=1 then s/2*j else 0) +
        (if t%2=1 then t/2*(j*(j-1)/2) else 0)
      gain-loss
  else 0

def rows (n block ob rb pb sb tb header data : Nat) : List Nat :=
  (List.range n).map (atIndex n block ob rb pb sb tb header data)

end PackedSmallQuinticCut0N0
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option maxRecDepth 26000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
def record0_0 : Docket :=
  ⟨parcel0_0, Sequence72.packed 0 0 0 0 0, Sequence72.packed 0 0 0 0 0⟩
theorem aligned0_0 : record0_0.ok 0 11912438 b0_0 Interval.bill0 = true := by decide +kernel
def record0_1 : Docket :=
  ⟨parcel0_1, Sequence72.packed 0 0 0 0 0, Sequence72.packed 0 0 0 0 0⟩
theorem aligned0_1 : record0_1.ok 0 11912438 b0_1 Interval.bill0 = true := by decide +kernel
def record0_2 : Docket :=
  ⟨parcel0_2, Sequence72.packed 0 0 0 0 0, Sequence72.packed 0 0 0 0 0⟩
theorem aligned0_2 : record0_2.ok 0 11912438 b0_2 Interval.bill0 = true := by decide +kernel
def record0_3 : Docket :=
  ⟨parcel0_3, Sequence72.packed 0 0 0 0 0, Sequence72.packed 0 0 0 0 0⟩
theorem aligned0_3 : record0_3.ok 0 11912438 b0_3 Interval.bill0 = true := by decide +kernel
def record0_4 : Docket :=
  ⟨parcel0_4, Sequence72.packed 0 0 0 0 0, Sequence72.packed 0 0 0 0 0⟩
theorem aligned0_4 : record0_4.ok 0 11912438 b0_4 Interval.bill0 = true := by decide +kernel
def record0_5 : Docket :=
  ⟨parcel0_5, ⟨⟨96,((PackedSmallQuinticCut0N0.atIndex 97 32 12 6 37 28 28 0xf5b355a17014c199f62ede421594398c7950081980330cea07b48c1c4b531bdfce960002d2de14e91d4086acbe9a96000 0x1f6ee8ab1d896e472a0c5d7241e72e59629c294f8a1f9811b6bf62ebe710ae86b9b25c39a227502c9adbf5889f9d7a7e78430b6164de2bef3afb5359260180dd1f6ee87e0d4acd7e02343f28000000000479c7390cdfeea1172a009221cfb5342ba3c6a333baff02395b0ddd3bee74243afbd996361fb89b2d07ac701f6ee8ba7b875a02fbb05551c7d46a63d2c351f4bbb30766677000000000d66f1d0c9973388c7b02455d4ffa53837203bba01a25ab1d99623b972c6b9b567b8759dc85803fa8b585c163f17b7be17375639861c3351298ba0a44efd05893a66ab9d5f1d35c317c751adb21dec1517b75ca4313b92f70eb3a4a8a74ddf082ae03891bf423e57ca3f512b668461c9b0b119c0c05100000007371082bc44b72221a3c8d119e4a8ab990df181160683bbda01b8e27798772a599f1995b7aa5484134b51a91c2854505e9144a446fe652a2a2)),fun j => if j=0 then 215000 else ((PackedSmallQuinticCut0N0.atIndex 97 16 10 5 24 18 0 0x13ef8440cc145008bdcb29421ce80295dd93d20992009ac2ca400177003d76640000bb8013033200005dc003a5990000 0x44c022600ce4044c0157c067201e140898020d007d001db00708014b4035200000000015e028a04b008980fa01c20320057809600fa019002580320032000008fc019c8055f01130033900898011300000006400320012c00640036b015180721023f00)) (j-1)⟩,((PackedSmallQuinticCut0N0.atIndex 97 16 10 5 26 15 0 0x18ee22702a000018ee22702a000018ee22702a08b178fce66459097ff934b9711509a0795b04528b0a067982f4d2c00 0x8ea63ea1daf84b4fd491c1bdcc995c29e90392000009e6c786e50d332b75e82b1d4cba99877654432210b825d769583545200052290f551d997ae3ca3ae0842b6cca84e00018060120300781202a0600d81e0421)),((PackedSmallQuinticCut0N0.atIndex 97 16 11 5 26 20 16 0xae7e640500ae12c5a8748ac1d24f8171fe7d30decbfda82e0693b2c3b592c60a2078004bc68a0e66bd3c3970000019e6da0294c16300000067a069a74dc6000 0x5ec5e9d22d5a6fa8dae54371c3d8fd60ff335ec71772a3de70000019ac43b304bb297b184a6a32c3679292169fd5992b84ff691d4a702d2c14f604fa0000088020a94a6e77b82a6b0248000024356f7fe26b962c77bb874cc50c51b6104200be233677b644de1c78d01b2b3e50503000c61d222849432703a02a0002417ef48ae25deae11f582107aa779b40e00008040670497ab6bcd6dbde20e01d61c41aa3))⟩, Sequence72.packed 0 0 0 0 0⟩
theorem aligned0_5 : record0_5.ok 0 11912438 b0_5 Interval.bill0 = true := by decide +kernel
end Iris71.Certificate.Corridor.Auction
