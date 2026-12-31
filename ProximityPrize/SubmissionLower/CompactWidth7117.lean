import ProximityPrize.SubmissionLower.PeakSchedule7114
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
namespace Iris71.Certificate.Corridor.Auction.Peak
def packedToken (b x : Nat) (i : Nat) : Nat :=
  let p := entry 141 x i
  let t := Nat.mod p 1180591620717411303424
  let q := Nat.shiftRight p 93
  let q := Nat.land (Nat.lor q (Nat.shiftLeft q 112)) 0xffffffff0000000000000000000000000000ffffffff
  let q := Nat.land (Nat.lor q (Nat.shiftLeft q 56)) 0xffff00000000000000ffff00000000000000ffff
  let q := Nat.land (Nat.lor q (Nat.shiftLeft q 28)) 0xff0000000ff0000000ff0000000ff0000000ff0000000ff
  let q := Nat.land (Nat.lor q (Nat.shiftLeft q 14)) 0x3c000f0003c000f0003c000f0003c000f0003c000f0003c000f
  let q := Nat.land (Nat.lor q (Nat.shiftLeft q 7)) 0x180c06030180c06030180c06030180c06030180c06030180c0603
  let a := Nat.add q (entry 216 b (Nat.mod (Nat.shiftRight p 85) 256))
  let y := Nat.add (Nat.shiftRight t 56) (Nat.shiftLeft (Nat.mod (Nat.shiftRight p 70) 16384) 14)
  let z := Nat.mul (Nat.mod (Nat.shiftRight p 84) 2) (Nat.mod (Nat.shiftRight p 28) 16384)
  Nat.add t (Nat.add (Nat.shiftLeft (Nat.mod a 4722366482869645213696) 70)
    (Nat.add (Nat.shiftLeft y 142) (Nat.add (Nat.shiftLeft 6 170)
      (Nat.add (Nat.shiftLeft z 180) (Nat.shiftLeft (Nat.shiftRight a 72) 194)))))

def compactWidth (h x i : Nat) : Nat :=
  let p := entry 124 h (Nat.shiftRight i 5)
  let j := Nat.mod i 32
  let a := Nat.mod p 17179869184
  let d := Nat.mod (Nat.shiftRight p 34) 17179869184
  let q := Nat.mod (Nat.shiftRight p 68) 17179869184
  let w := Nat.mod (Nat.shiftRight p 102) 64
  let v := Nat.add (Nat.shiftRight p 108) (Nat.mul j w)
  let r := Nat.mod (Nat.shiftRight x v) (Nat.shiftLeft 1 w)
  let y := Nat.shiftRight (Nat.mul j (Nat.add (Nat.shiftLeft d 4) (Nat.mul (Nat.sub 32 j) q))) 9
  Nat.sub (Nat.add (Nat.add a y) r) (Nat.shiftLeft 1 (Nat.sub w 1))

def useOuter (s : Supply) : Times :=
  ⟨⟨s.n-1,s.w,fun j => if j=0 then 215000 else s.z (j-1)⟩,fun i => 2*i⟩
end Iris71.Certificate.Corridor.Auction.Peak
