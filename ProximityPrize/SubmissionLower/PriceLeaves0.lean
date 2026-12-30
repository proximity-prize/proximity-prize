import ProximityPrize.SubmissionLower.Ribbon7112
import ProximityPrize.SubmissionLower.QuinticKinetics
import ProximityPrize.SubmissionLower.AxisBook0
import ProximityPrize.SubmissionLower.AxisBook3

set_option linter.all false
set_option Elab.async false

namespace SparsePriceLeaves0

def read (bits packet i : Nat) : Nat :=
  (packet >>> (i*bits)) % (1 <<< bits)

private def pop64 (x : Nat) : Nat :=
  let a := x-((x >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333)+((a >>> 2) &&& 0x3333333333333333)
  let c := (b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((c*0x0101010101010101) >>> 56) % 256

def atIndex (n default slope offset down width reg flags ranks data i : Nat) : Nat :=
  if i<n then
    let block := i/64
    let j := i%64
    let mask := read 64 flags block
    if mask.testBit j then
      let rank := read reg ranks block+pop64 (mask % (1 <<< j))
      slope*i+offset+read width data rank-down
    else default
  else 0

def flagIndex (n default slope offset down flags i : Nat) : Nat :=
  if i<n then
    if flags.testBit i then slope*i+offset-down else default
  else 0

def runIndex (n width reg flags ranks data i : Nat) : Nat :=
  if i<n then
    let block := i/64
    let j := i%64
    let mask := read 64 flags block
    let rank := read reg ranks block+pop64 (mask % (1 <<< (j+1)))
    read width data (rank-1)
  else 0

def tagIndex (n width reg tags ranks data : Nat) (a b c : Nat → Nat) (i : Nat) : Nat :=
  if i<n then
    let group := i/32
    let j := i%32
    let bits := read 64 tags group
    let tag := read 2 bits j
    if tag=0 then a i else if tag=1 then b i else if tag=2 then c i else
      let extras := (bits &&& (bits >>> 1)) &&& 0x5555555555555555
      let rank := read reg ranks group+pop64 (extras % (1 <<< (2*j)))
      read width data rank
  else 0

end SparsePriceLeaves0

namespace PackedRepeatPriceLeaves0
def p0 : Nat := 0x151efe64a772a362647c2d5450f58fef5a851b5122534fcb17e61da9e32719ea6d375eaefb69a6276c75bfd490ecca8aa6859cd9e355cbfa3f445b0
def p1 : Nat := 0x1837cdb6afe97652deb9e4c0bb269aa771790d7edc3deb5da3872bab1afed5b598bf31e94842da00000000
def p2 : Nat := 0x3e80008b11bf275c62ec9915805a5a140000a5e184adbbf55ac9ebcc9095e2e2765f3f1619a17fc4dc242562511f1c08992c41cbc1f6710ef42071a5c35d54196bd0bf68059b8c29cf254e79000000
end PackedRepeatPriceLeaves0

namespace PackedSmallPriceLeaves0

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

end PackedSmallPriceLeaves0
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000
def sheet76 : Sheet :=
  ⟨⟨⟨1827595000,51769,11491,268674,17157,217465601,3655817,1670000000,8400,157,6823,37301,215494,4368,358,560653,149729,(entry 43 PackedRepeatPriceLeaves0.p0),(entry 31 0x18705cb130595aff5f971dc8bcdbacbf74d7eac2e2ebfdf5b0b2603b34ee58b5cb2efde9a8abe580000000)⟩,7800,604660,22313,31080,1812252⟩,a3_12,97,((PackedSmallPriceLeaves0.atIndex 98 16 10 5 24 17 0 0x5288e82e60bf684692680260a5e23b049f4550bf683024380150bf68242db80150bf68183738015000000347d85400 PackedRepeatPriceLeaves0.p2)),
  fun i => ⟨0,0,((fun j : ℕ => entry 27 0x2faf6758000000 (entry 1 0x3ffffffffffffffffffffffff j))) i,((fun j : ℕ => entry 27 0x2faf5e68000000 (entry 1 0x3ffffffffffffffffffffffff j))) i,((fun j : ℕ => entry 27 0x2faf6758000000 (entry 1 0x3ffffffffffffffffffffffff j))) i,((fun j : ℕ => entry 27 0x2faf5e68000000 (entry 1 0x3ffffffffffffffffffffffff j))) i,((fun j : ℕ => entry 27 0x2faf5e68000000 (entry 1 0x3ffffffffffffffffffffffff j))) i,0⟩,forest3⟩
def path76_4 : Script :=
  ⟨4,0,(fun _ => 0),(fun _ => 0)⟩
theorem pass76_4 : path76_4.fits sheet76 = true := by decide +kernel
def path76_5 : Script :=
  ⟨5,9,(fun _ => 0),(fun _ => 0)⟩
theorem pass76_5 : path76_5.fits sheet76 = true := by decide +kernel
def path76_6 : Script :=
  ⟨6,422,(fun _ => 0),(fun _ => 0)⟩
theorem pass76_6 : path76_6.fits sheet76 = true := by decide +kernel
def path76_7 : Script :=
  ⟨7,605,(fun _ => 0),(fun _ => 0)⟩
theorem pass76_7 : path76_7.fits sheet76 = true := by decide +kernel
def path76_1 : Script :=
  ⟨1,0,(fun i => (entry 8 0x21193161091149d900) ((entry 4 0x437004004004380040400404700404004047650040400430043004321) i)),(fun _ => 0)⟩
theorem pass76_1 : path76_1.fits sheet76 = true := by decide +kernel
def path76_2 : Script :=
  ⟨2,0,(fun i => (entry 8 0x21193161091149d900) ((entry 4 0x437004004004380040400404700404004047650040400430043004321) i)),(fun _ => 0)⟩
theorem pass76_2 : path76_2.fits sheet76 = true := by decide +kernel
def path76_3 : Script :=
  ⟨3,0,(fun _ => 0),(fun _ => 0)⟩
theorem pass76_3 : path76_3.fits sheet76 = true := by decide +kernel
def path76_9 : Script :=
  ⟨9,0,(fun _ => 0),(fun _ => 0)⟩
theorem pass76_9 : path76_9.fits sheet76 = true := by decide +kernel
def path76_10 : Script :=
  ⟨10,0,(fun _ => 0),(fun _ => 0)⟩
theorem pass76_10 : path76_10.fits sheet76 = true := by decide +kernel
def path76_11 : Script :=
  ⟨11,0,(fun _ => 0),(fun _ => 0)⟩
theorem pass76_11 : path76_11.fits sheet76 = true := by decide +kernel
def path76_12 : Script :=
  ⟨12,0,(fun _ => 0),(fun _ => 0)⟩
theorem pass76_12 : path76_12.fits sheet76 = true := by decide +kernel
def path76_13 : Script :=
  ⟨13,0,(fun _ => 592896152),(fun _ => 0)⟩
theorem pass76_13 : path76_13.fits sheet76 = true := by decide +kernel
def path76_14 : Script :=
  ⟨14,0,(fun i => (entry 30 0x8d5b8261efa9010000000280000011000000840000031000001040000051000001a40000000) ((entry 4 0x999876987987987987987654321) i)),(fun i => (entry 29 0xe7c3ee3df4799219435e8e0000000) ((entry 2 0x3e424924924000) i))⟩
theorem pass76_14 : path76_14.fits sheet76 = true := by decide +kernel
def panel76 : QuotePanel := ⟨sheet76,5411000,[path76_4,path76_5,path76_6,path76_7,path76_1,path76_2,path76_3,path76_9,path76_10,path76_11,path76_12,path76_13,path76_14]⟩
theorem validPanel76 : Verified panel76 := by
  refine ⟨by decide +kernel,?_⟩
  exact .step pass76_4 <| .step pass76_5 <| .step pass76_6 <| .step pass76_7 <| .step pass76_1 <| .step pass76_2 <| .step pass76_3 <| .step pass76_9 <| .step pass76_10 <| .step pass76_11 <| .step pass76_12 <| .step pass76_13 <| .step pass76_14 <| .nil
end Iris71.Certificate.Corridor.Auction
-- Verified interpolated bounds
set_option maxRecDepth 32000
set_option maxHeartbeats 400000000
namespace Iris71.Certificate.Corridor.Auction
open Ribbon.Store

def ledger3_12 : Bundle72 := ⟨⟨[
⟨(both ⟨5411001,152271138,147464900⟩ ⟨5411001,152271138,147464900⟩),(both ⟨94046780,48702672,57274167,110⟩ ⟨94046780,48702672,57274167,110⟩),0,0,0,0,8192,[]⟩],(fun _ => 0),(fun _ => 0)⟩,⟨[
],(fun _ => 0),(fun _ => 0)⟩,⟨[
⟨(both ⟨5411001,152271138,147464900⟩ ⟨5411001,152271138,147464900⟩),(both ⟨94046780,48702672,57274167,110⟩ ⟨94046780,48702672,57274167,110⟩),0,0,0,0,8192,[]⟩],(fun _ => 0),(fun _ => 0)⟩,⟨[
],(fun _ => 0),(fun _ => 0)⟩,((fun j : ℕ => entry 57 0x23288e5e0000001194472e00000000000000 (entry 2 0x2aaa555aaa556aa555aa56a95aa56a56a56a5a96a5a9696a5 j) + (entry 113 0x80020000000000000000000007ffc0010000000000000000000003ffa0008000000000000000000001ffb0004000000000000000000000ffc80020000000000000000000007fdc0010000000000000000000003fea0008000000000000000000001ff30004000000000000000000000ff880020000000000000000000007fbc0010000000000000000000003fda0008000000000000000000001feb0004000000000000000000000ff480020000000000000000000007f9c0010000000000000000000003fca0008000000000000000000001fe20000000000000000000000000000 (entry 4 0xfffffffeeeeeeeeeeeeddddddddddccccccccccbbbbbbbaaaaaaa99999988888877777766666555554444433332222211 j) <<< 57)))⟩

theorem paid3_12 : Stamped 3 12096628 b3_12 sheet76 Interval.bill3 Interval.highBill3 record3_12 :=
  ⟨ledger3_12,by decide +kernel⟩
end Iris71.Certificate.Corridor.Auction
