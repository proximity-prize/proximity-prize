import Mathlib.Data.Nat.Basic
set_option linter.all false

set_option Elab.async false

namespace Iris71
/-- Rows for Page.Stamped.gather. The first byte counts the cells.
For a cell, byte 0 means the terminal word 1, byte 1 a single angle,
and bytes 2 to 254 give the tail length plus two. Byte 255 carries
separate lengths for the tail and its significant bits. The second
angle uses a six-bit decrement or an absolute ten-bit value. -/
def angleCells : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, r =>
    let t := r%256
    let a := (r>>>8)%1024
    if t = 0 then 1 :: angleCells n (r>>>8)
    else if t = 1 then (a+2048) :: angleCells n (r>>>18)
    else
      let diff := (r>>>18)%2 = 0
      let b := if diff then a - (r>>>19)%64 else (r>>>19)%1024
      let h := r >>> (if diff then 25 else 29)
      let m := if t = 255 then h%512 else t-2
      let k := if t = 255 then (h>>>9)%512 else m
      let z := if t = 255 then h>>>18 else h
      let tail := (1<<<m) + z%(1<<<k)
      (a+b*2048+tail*4194304) :: angleCells n (z>>>k)

def angleRows (rs : List Nat) : List (List Nat) :=
  rs.map fun r => angleCells (r%256) (r>>>8)

end Iris71
