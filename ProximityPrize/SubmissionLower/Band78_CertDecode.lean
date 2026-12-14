import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Band78_CaseI2Core

set_option autoImplicit false
set_option Elab.async false

/-!
# Compact Pure-Init RPN Certificate Decoder (`Band78_CertDecode`)

Zero-Mathlib, structurally recursive decoder reconstructing `I2Cert` trees from
packed 16-bit RPN opcodes in 256-bit `Nat` words with `O(log K)` `RTree` lookup tables
and RLE-packed `Nat` `E`-lists, plus `checkI2Cert_S` for low-RAM top-split checking.
-/

namespace Koala6978.Band78.CertDecode

open Koala6978.Band78.CaseI2Core

inductive RTree (α : Type) where
  | leaf (v : α) : RTree α
  | node (l r : RTree α) : RTree α

def RTree.get {α : Type} : RTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, i =>
    if Nat.beq (Nat.mod i 2) 0 then RTree.get l (Nat.div i 2)
    else RTree.get r (Nat.div i 2)

def pushRep (w : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc => pushRep w k (w :: acc)

def decodeEListGo : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if Nat.beq n 0 then acc
    else
      let chunk := Nat.mod n 65536
      let rest := Nat.div n 65536
      if Nat.beq chunk 0 then acc
      else
        let c := Nat.sub chunk 1
        let w := Nat.mod c 8192
        let rep := Nat.add (Nat.div c 8192) 1
        decodeEListGo fuel rest (pushRep w rep acc)

def decodeEList (n : Nat) : List Nat :=
  decodeEListGo 256 n []

def stepOp (mTab eTab : RTree Nat) (st : List I2Cert) (code : Nat) : List I2Cert :=
  if Nat.blt code 8192 then
    I2Cert.L code :: st
  else if Nat.blt code 24576 then
    I2Cert.E (decodeEList (eTab.get (Nat.sub code 8192))) :: st
  else
    let q := Nat.sub code 24576
    let idx := Nat.div q 4096
    let mid := Nat.mod q 4096
    match st with
    | r :: l :: rest => I2Cert.S idx (mTab.get mid) l r :: rest
    | _ => st

def decodeWord (mTab eTab : RTree Nat) : Nat → Nat → List I2Cert → List I2Cert
  | 0, _, st => st
  | fuel + 1, w, st =>
    if Nat.beq w 0 then st
    else
      let tok := Nat.mod w 65536
      let rest := Nat.div w 65536
      if Nat.beq tok 0 then st
      else decodeWord mTab eTab fuel rest (stepOp mTab eTab st (Nat.sub tok 1))

def decodeWords (mTab eTab : RTree Nat) : List Nat → List I2Cert → List I2Cert
  | [], st => st
  | w :: ws, st => decodeWords mTab eTab ws (decodeWord mTab eTab 16 w st)

def decodeCert (mTab eTab : RTree Nat) (words : List Nat) : I2Cert :=
  match decodeWords mTab eTab words [] with
  | c :: _ => c
  | [] => I2Cert.L 0

def splitIn (cur : List (List FastIvl)) (idx mask : Nat) : List (List FastIvl) :=
  cur.set idx (splitByMask mask (cur.getD idx [])).1

def splitOut (cur : List (List FastIvl)) (idx mask : Nat) : List (List FastIvl) :=
  cur.set idx (splitByMask mask (cur.getD idx [])).2

theorem checkI2Cert_S {books : List BookS2} {bprofs : List FastProf} {part : List Nat}
    {cur : List (List FastIvl)} {idx mask : Nat} {l r : I2Cert}
    (hl : checkI2Cert books bprofs part (splitIn cur idx mask) l = true)
    (hr : checkI2Cert books bprofs part (splitOut cur idx mask) r = true) :
    checkI2Cert books bprofs part cur (I2Cert.S idx mask l r) = true := by
  simp only [checkI2Cert, splitIn, splitOut] at hl hr ⊢
  simp only [hl, hr, Bool.and_self]

end Koala6978.Band78.CertDecode
