import ProximityPrize.SubmissionBinaryLower.ArrayShapes78
import Mathlib.Tactic.Ring
open ProximityPrize.SubmissionBinaryLower.CutArray78
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
def uCOO (r w q t stride : Nat) : Nat -> Nat -> Nat -> Nat :=
 Nat.rec (motive := fun _ => Nat -> Nat -> Nat) (fun _ _ => 0)
  (fun _ rest pos k =>
    let g := k % (1 <<< t)
    let large := Nat.beq (g+1) (1 <<< t)
    let gap := bif large then (k >>> t) % (1 <<< r) else g
    let rem := k >>> (bif large then t+r else t)
    let wid := bif Nat.beq q 0 then w else bif Nat.beq (rem % 2) 0 then q else w
    let u := bif Nat.beq q 0 then rem else rem >>> 1
    let j := pos + (gap <<< stride)
    let wt := (u % (1 <<< wid)) + 1
    j + (wt <<< r) + (rest (j + (1 <<< stride)) (u >>> wid) <<< (r+w+1)))
def uAWu (r h k : Nat) : Nat :=
 uCOO r (h >>> 17) ((h >>> 12) % 32) ((h >>> 8) % 16) ((h >>> 7) % 2)
   (h%128) 0 k
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower
section
private abbrev b {α:Type}:=@Lean.RArray.branch α
private abbrev l {α:Type}:=@Lean.RArray.leaf α
abbrev jYA (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24:ℤ) : Lean.RArray ℤ:=(b 12 (azK 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) (azL 12 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24))
abbrev jYB (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25:ℤ) : Lean.RArray ℤ:=(b 13 (azL 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12) (azL 13 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25))
abbrev jYC (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ) : Lean.RArray ℤ:=(b 11 (azJ 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) (azJ 11 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21))
abbrev jYD (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23:ℤ) : Lean.RArray ℤ:=(b 12 (azK 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) (azK 12 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23))
abbrev jYE (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:ℤ) : Lean.RArray ℤ:=(b 10 (azI 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) (azI 10 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19))
abbrev jYF (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22:ℤ) : Lean.RArray ℤ:=(b 11 (azJ 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) (azK 11 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22))
abbrev jYG (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ) : Lean.RArray ℤ:=(b 10 (azI 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) (azJ 10 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20))
abbrev jYH (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18:ℤ) : Lean.RArray ℤ:=(b 9 (azH 0 x0 x1 x2 x3 x4 x5 x6 x7 x8) (azI 9 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18))
abbrev jYI (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:ℤ) : Lean.RArray ℤ:=(b 9 (azH 0 x0 x1 x2 x3 x4 x5 x6 x7 x8) (azH 9 x9 x10 x11 x12 x13 x14 x15 x16 x17))
abbrev jYJ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28:ℤ) : Lean.RArray ℤ:=(b 14 (azM 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13) (azN 14 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28))
abbrev jYK (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26:ℤ) : Lean.RArray ℤ:=(b 13 (azL 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12) (azM 13 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26))
abbrev jYL (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27:ℤ) : Lean.RArray ℤ:=(b 14 (azM 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13) (azM 14 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27))
abbrev jYM (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:ℤ) : Lean.RArray ℤ:=(azP 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16)
abbrev jYN (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44:ℤ) : Lean.RArray ℤ:=(b 22 (b 11 (azJ 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) (azJ 11 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21)) (b 33 (azJ 22 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32) (azK 33 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44)))
abbrev jYO (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40:ℤ) : Lean.RArray ℤ:=(b 20 (b 10 (azI 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) (azI 10 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19)) (b 30 (azI 20 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29) (azJ 30 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40)))
abbrev jYP (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48:ℤ) : Lean.RArray ℤ:=(b 24 (b 12 (azK 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) (azK 12 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23)) (b 36 (azK 24 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35) (azL 36 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48)))
abbrev jYQ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35:ℤ) : Lean.RArray ℤ:=(b 18 (b 9 (azH 0 x0 x1 x2 x3 x4 x5 x6 x7 x8) (azH 9 x9 x10 x11 x12 x13 x14 x15 x16 x17)) (b 27 (azH 18 x18 x19 x20 x21 x22 x23 x24 x25 x26) (azH 27 x27 x28 x29 x30 x31 x32 x33 x34 x35)))
abbrev jYR (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ) : Lean.RArray ℤ:=(b 17 (azP 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16) (azP 17 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33))
abbrev jYT (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ) : Lean.RArray ℤ:=(b 16 (azO 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15) (azO 16 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31))
abbrev jYU (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56:ℤ) : Lean.RArray ℤ:=(b 28 (b 14 (azM 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13) (azM 14 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)) (b 42 (azM 28 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41) (azN 42 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56)))
abbrev jYV (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45:ℤ) : Lean.RArray ℤ:=(b 23 (b 11 (azJ 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) (azK 11 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22)) (b 34 (azJ 23 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33) (azK 34 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45)))
abbrev jYW (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43:ℤ) : Lean.RArray ℤ:=(b 22 (b 11 (azJ 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) (azJ 11 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21)) (b 33 (azJ 22 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32) (azJ 33 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43)))
abbrev jYX (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46:ℤ) : Lean.RArray ℤ:=(b 23 (b 11 (azJ 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10) (azK 11 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22)) (b 35 (azK 23 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34) (azK 35 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46)))
abbrev jYY (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ) : Lean.RArray ℤ:=(b 15 (azN 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (azO 15 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30))
abbrev jYZ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39:ℤ) : Lean.RArray ℤ:=(b 20 (b 10 (azI 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) (azI 10 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19)) (b 30 (azI 20 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29) (azI 30 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39)))
abbrev jYa (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34:ℤ) : Lean.RArray ℤ:=(b 17 (azP 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16) (b 26 (azH 17 x17 x18 x19 x20 x21 x22 x23 x24 x25) (azH 26 x26 x27 x28 x29 x30 x31 x32 x33 x34)))
abbrev jYb (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41:ℤ) : Lean.RArray ℤ:=(b 21 (b 10 (azI 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) (azJ 10 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20)) (b 31 (azI 21 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30) (azJ 31 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41)))
abbrev jYc (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49:ℤ) : Lean.RArray ℤ:=(b 25 (b 12 (azK 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) (azL 12 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24)) (b 37 (azK 25 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36) (azL 37 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49)))
abbrev jYd (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29:ℤ) : Lean.RArray ℤ:=(b 15 (azN 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (azN 15 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29))
abbrev jYe (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55:ℤ) : Lean.RArray ℤ:=(b 28 (b 14 (azM 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13) (azM 14 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)) (b 42 (azM 28 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41) (azM 42 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55)))
abbrev jYh (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36:ℤ) : Lean.RArray ℤ:=(b 18 (b 9 (azH 0 x0 x1 x2 x3 x4 x5 x6 x7 x8) (azH 9 x9 x10 x11 x12 x13 x14 x15 x16 x17)) (b 27 (azH 18 x18 x19 x20 x21 x22 x23 x24 x25 x26) (azI 27 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36)))
abbrev jYi (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ) : Lean.RArray ℤ:=(b 16 (azO 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15) (azP 16 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32))
abbrev jYj (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37:ℤ) : Lean.RArray ℤ:=(b 19 (b 9 (azH 0 x0 x1 x2 x3 x4 x5 x6 x7 x8) (azI 9 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18)) (b 28 (azH 19 x19 x20 x21 x22 x23 x24 x25 x26 x27) (azI 28 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37)))
abbrev jYk (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38:ℤ) : Lean.RArray ℤ:=(b 19 (b 9 (azH 0 x0 x1 x2 x3 x4 x5 x6 x7 x8) (azI 9 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18)) (b 29 (azI 19 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28) (azI 29 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38)))
abbrev jYl (x0 x1 x2 x3 x4 x5 x6:ℤ) : Lean.RArray ℤ:=(azF 0 x0 x1 x2 x3 x4 x5 x6)
abbrev jYm (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:ℤ) : Lean.RArray ℤ:=(azL 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12)
abbrev jYn (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:ℤ) : Lean.RArray ℤ:=(azM 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13)
abbrev jYo (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:ℤ) : Lean.RArray ℤ:=(azJ 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)
abbrev jYp (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:ℤ) : Lean.RArray ℤ:=(azN 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)
abbrev jYr (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:ℤ) : Lean.RArray ℤ:=(azO 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15)
abbrev jYs (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59:ℤ) : Lean.RArray ℤ:=(b 30 (b 15 (azN 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (azN 15 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29)) (b 45 (azN 30 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44) (azN 45 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59)))
abbrev jYu (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42:ℤ) : Lean.RArray ℤ:=(b 21 (b 10 (azI 0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) (azJ 10 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20)) (b 32 (azJ 21 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) (azJ 32 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42)))
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower
section
end
end ProximityPrize.SubmissionBinaryLower
