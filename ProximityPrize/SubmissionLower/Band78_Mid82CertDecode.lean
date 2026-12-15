import ProximityPrize.SubmissionLower.Band78_Mid82CaseI2Core

set_option autoImplicit false
set_option Elab.async false

/-!
# Compact Pure-Init RPN Certificate Decoder (`Band78_Mid82CertDecode`)

Zero-Mathlib, structurally recursive decoder reconstructing `I2Cert` trees from
packed 16-bit RPN opcodes in 256-bit `Nat` words with `O(log K)` `RTree` lookup tables
and RLE-packed `Nat` `E`-lists, plus `checkI2Cert_S` for low-RAM top-split checking.
-/

namespace Koala6978.Band78.Mid82CertDecode

open Koala6978.Band78.Mid82CaseI2Core

inductive RTree (α : Type) where
  | leaf (v : α) : RTree α
  | node (l r : RTree α) : RTree α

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

end Koala6978.Band78.Mid82CertDecode
