import ProximityPrize.SubmissionLower.Ribbon7112
import ProximityPrize.SubmissionLower.PortVotes0
import ProximityPrize.SubmissionLower.PortVotes1
import ProximityPrize.SubmissionLower.PortVotes2
import ProximityPrize.SubmissionLower.PortVotes3
import ProximityPrize.SubmissionLower.PortVotes4
set_option Elab.async false
set_option linter.all false

namespace Iris71.Certificate.Corridor.Auction
open Ribbon.Store
set_option autoImplicit false

/- A strip has four 59-bit corners followed by two plane parameters
and a final rate. Extend the previous strip along its two rays, then
add the signed residual in each slot. Three fixed sets of bit widths
share this predictor. Tag 3 stores a full strip. -/
namespace PriceTape
private def field (n i m : Nat) := Nat.mod (Nat.shiftRight n i) m
private def extend (p : Nat) :=
  let a := field p 59 576460752303423488
  let b := field p 177 576460752303423488
  let c := Nat.mod p 576460752303423488
  let top := Nat.shiftLeft (Nat.shiftRight p 236) 236
  let l := Nat.add a (Nat.shiftLeft a 60)
  let r := Nat.add (Nat.shiftLeft b 118) (Nat.shiftLeft (Nat.add b a) 177)
  (Nat.add top (Nat.add l r), Nat.add (Nat.shiftLeft c 59) (Nat.shiftLeft c 177))

private def step0 (p n : Nat) :=
  let e := extend p
  let d := e.1
  let d := Nat.add d (Nat.shiftLeft (field n 0 64) 40)
  let d := Nat.add d (Nat.shiftLeft (field n 6 1024) 59)
  let d := Nat.add d (Nat.shiftLeft (field n 16 2048) 79)
  let d := Nat.add d (Nat.shiftLeft (field n 27 1024) 99)
  let d := Nat.add d (Nat.shiftLeft (field n 37 128) 158)
  let d := Nat.add d (Nat.shiftLeft (field n 44 2048) 177)
  let d := Nat.add d (Nat.shiftLeft (field n 55 2048) 197)
  let d := Nat.add d (Nat.shiftLeft (field n 66 1024) 217)
  let d := Nat.add d (Nat.mul (Nat.shiftLeft (field n 76 16384) 236) 549755813889)
  let d := Nat.add d (Nat.mul (Nat.shiftLeft (field n 90 8192) 253) 549755813889)
  let d := Nat.add d (Nat.shiftLeft (field n 103 2048) 275)
  let d := Nat.add d (Nat.shiftLeft (field n 114 2048) 292)
  let d := Nat.add d (Nat.shiftLeft (field n 125 2048) 314)
  Nat.sub d (Nat.add e.2 0x1000014001200002000200000400008000080000100000000000001000020000100000200000000000)

private def step1 (p n : Nat) :=
  let e := extend p
  let d := e.1
  let d := Nat.add d (Nat.shiftLeft (field n 0 512) 40)
  let d := Nat.add d (Nat.shiftLeft (field n 9 4096) 59)
  let d := Nat.add d (Nat.shiftLeft (field n 21 4096) 79)
  let d := Nat.add d (Nat.shiftLeft (field n 33 2048) 99)
  let d := Nat.add d (Nat.shiftLeft (field n 44 1024) 158)
  let d := Nat.add d (Nat.shiftLeft (field n 54 8192) 177)
  let d := Nat.add d (Nat.shiftLeft (field n 67 4096) 197)
  let d := Nat.add d (Nat.shiftLeft (field n 79 4096) 217)
  let d := Nat.add d (Nat.mul (Nat.shiftLeft (field n 91 16384) 236) 549755813889)
  let d := Nat.add d (Nat.mul (Nat.shiftLeft (field n 105 32768) 253) 549755813889)
  let d := Nat.add d (Nat.shiftLeft (field n 120 4096) 275)
  let d := Nat.add d (Nat.shiftLeft (field n 132 16384) 292)
  let d := Nat.add d (Nat.shiftLeft (field n 146 2048) 314)
  Nat.sub d (Nat.add e.2 0x1000060001400008000200001000010000200000800000000000002000040000400001000000000000)

private def step2 (p n : Nat) :=
  let e := extend p
  let d := e.1
  let d := Nat.add d (Nat.shiftLeft (field n 0 4096) 40)
  let d := Nat.add d (Nat.shiftLeft (field n 12 16384) 59)
  let d := Nat.add d (Nat.shiftLeft (field n 26 16384) 79)
  let d := Nat.add d (Nat.shiftLeft (field n 40 8192) 99)
  let d := Nat.add d (Nat.shiftLeft (field n 53 8192) 158)
  let d := Nat.add d (Nat.shiftLeft (field n 66 32768) 177)
  let d := Nat.add d (Nat.shiftLeft (field n 81 32768) 197)
  let d := Nat.add d (Nat.shiftLeft (field n 96 16384) 217)
  let d := Nat.add d (Nat.mul (Nat.shiftLeft (field n 110 32768) 236) 549755813889)
  let d := Nat.add d (Nat.mul (Nat.shiftLeft (field n 125 262144) 253) 549755813889)
  let d := Nat.add d (Nat.shiftLeft (field n 143 16384) 275)
  let d := Nat.add d (Nat.shiftLeft (field n 157 262144) 292)
  let d := Nat.add d (Nat.shiftLeft (field n 175 2048) 314)
  Nat.sub d (Nat.add e.2 0x1000400003000040000400004000080000800004000000000000008000100001000008000000000000)

private def strips : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, p, tape =>
    let tag := Nat.mod tape 4
    let n := Nat.shiftRight tape 2
    let w := match tag with
      | 0 => step0 p n
      | 1 => step1 p n
      | 2 => step2 p n
      | _ => Nat.mod n 546812681195752981093125556779405341338292357723303109106442651602488249799843980805878294255763456
    let size := match tag with
      | 0 => 136
      | 1 => 157
      | 2 => 186
      | _ => 328
    w :: strips k w (Nat.shiftRight n size)

def unpackPrice (n : Nat) : Card :=
  ⟨both ⟨field n 0 8388608,field n 23 268435456,field n 51 268435456⟩ ⟨field n 79 8388608,field n 102 268435456,field n 130 268435456⟩,
   both ⟨field n 158 134217728,field n 185 134217728,field n 212 67108864,field n 238 8192⟩ ⟨field n 251 134217728,field n 278 134217728,field n 305 67108864,field n 331 8192⟩,
   0,field n 344 16384,field n 358 16384,field n 372 16384,field n 386 16384,
   strips (field n 400 64) 0 (Nat.shiftRight n 406)⟩

end PriceTape
end Iris71.Certificate.Corridor.Auction
