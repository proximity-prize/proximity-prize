set_option Elab.async false
set_option linter.all false
set_option autoImplicit false

/- Both kinds of certificate columns store the least significant field first.
   The sparse reader uses a bit mask and a prefix rank. The block reader adds
   an unsigned residual to a signed quadratic prediction. -/
namespace PackedFields19

def low (x width : Nat) : Nat :=
 Nat.land x (Nat.sub (Nat.shiftLeft 1 width) 1)

def read (width data i : Nat) : Nat :=
 low (Nat.shiftRight data (Nat.mul i width)) width

private def pop64 (x : Nat) : Nat :=
 let a := Nat.sub x (Nat.land (Nat.shiftRight x 1) 0x5555555555555555)
 let b := Nat.add (Nat.land a 0x3333333333333333) (Nat.land (Nat.shiftRight a 2) 0x3333333333333333)
 let c := Nat.land (Nat.add b (Nat.shiftRight b 4)) 0x0f0f0f0f0f0f0f0f
 Nat.land (Nat.shiftRight (Nat.mul c 0x0101010101010101) 56) 255

private def bit (x i : Nat) : Bool :=
 Nat.beq (Nat.land (Nat.shiftRight x i) 1) 1

def sparse (n default slope offset down width reg flags ranks data i : Nat) : Nat :=
 bif Nat.blt i n then
  let block := Nat.shiftRight i 6
  let j := Nat.land i 63
  let mask := read 64 flags block
  bif bit mask j then
   let rank := Nat.add (read reg ranks block) (pop64 (low mask j))
   Nat.sub (Nat.add (Nat.add (Nat.mul slope i) offset) (read width data rank)) down
  else default
 else 0

def flagIndex (n default slope offset down flags i : Nat) : Nat :=
 bif Nat.blt i n then
  bif bit flags i then Nat.sub (Nat.add (Nat.mul slope i) offset) down else default
 else 0

def runIndex (n width reg flags ranks data i : Nat) : Nat :=
 bif Nat.blt i n then
  let block := Nat.shiftRight i 6
  let j := Nat.land i 63
  let mask := read 64 flags block
  let rank := Nat.add (read reg ranks block) (pop64 (low mask (Nat.succ j)))
  read width data (Nat.sub rank 1)
 else 0

def tagIndex (n width reg tags ranks data : Nat) (a b c : Nat → Nat) (i : Nat) : Nat :=
 bif Nat.blt i n then
  let group := Nat.shiftRight i 5
  let j := Nat.land i 31
  let bits := read 64 tags group
  let tag := read 2 bits j
  bif Nat.beq tag 0 then a i else bif Nat.beq tag 1 then b i else bif Nat.beq tag 2 then c i else
   let extras := Nat.land (Nat.land bits (Nat.shiftRight bits 1)) 0x5555555555555555
   let rank := Nat.add (read reg ranks group) (pop64 (low extras (Nat.mul 2 j)))
   read width data rank
 else 0

private def positive (n : Nat) : Nat :=
 bif Nat.beq (Nat.land n 1) 0 then Nat.shiftRight n 1 else 0
private def negative (n : Nat) : Nat :=
 bif Nat.beq (Nat.land n 1) 1 then Nat.shiftRight n 1 else 0

def block (n size ob rb pb sb tb header data i : Nat) : Nat :=
 bif Nat.blt i n then
  let width := Nat.add (Nat.add (Nat.add (Nat.add ob rb) pb) sb) tb
  let h := Nat.shiftRight header (Nat.mul (Nat.div i size) width)
  let r := low (Nat.shiftRight h ob) rb
  let j := Nat.mod i size
  let y := low (Nat.shiftRight data (Nat.add (low h ob) (Nat.mul j r))) r
  let v := low (Nat.shiftRight h (Nat.add ob rb)) pb
  bif Nat.beq sb 0 then Nat.add v y else
   let base := Nat.add (Nat.add ob rb) pb
   let s := low (Nat.shiftRight h base) sb
   let t := low (Nat.shiftRight h (Nat.add base sb)) tb
   let tri := Nat.shiftRight (Nat.mul j (Nat.sub j 1)) 1
   let gain := Nat.add (Nat.add (Nat.add y (positive v)) (Nat.mul (positive s) j)) (Nat.mul (positive t) tri)
   let loss := Nat.add (Nat.add (negative v) (Nat.mul (negative s) j)) (Nat.mul (negative t) tri)
   Nat.sub gain loss
 else 0
end PackedFields19
