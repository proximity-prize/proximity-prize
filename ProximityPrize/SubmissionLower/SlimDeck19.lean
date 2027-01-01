import ProximityPrize.SubmissionLower.LedgerDeck19
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Contact
open Swell Swell.MarkMove18
/- The first 323 bits contain fixed-width parameters and two presence flags.
   The following optional fields have 70 and 71 bits, then come n pairs of
   widths 21 and 32. All decoded bundles go through the original checks. -/
/-- Iterate over the consecutive indices in increasing order without
allocating a separate list of indices. -/
def readLevels19 (read : ℕ → ℕ × ℕ) : ℕ → ℕ → List (ℕ × ℕ)
 | 0,_ => []
 | n+1,i => read i :: readLevels19 read n (Nat.succ i)

def field19 (x off mask : ℕ) := Nat.land (Nat.shiftRight x off) mask

def header19 (x : ℕ) (levels : List (ℕ × ℕ)) : Bundle :=
 let a:=Nat.mul (field19 x 321 1) 70
 let b:=Nat.mul (field19 x 322 1) 71
 let y:=Nat.shiftRight x 323
 ⟨⟨Nat.land x 4194303,field19 x 22 1048575,field19 x 42 4194303,
   field19 x 64 4194303,field19 x 86 32767,field19 x 101 31,
   ⟨field19 x 106 2417851639229258349412351,
    Nat.land y (Nat.sub (Nat.shiftLeft 1 a) 1),
    field19 y a (Nat.sub (Nat.shiftLeft 1 b) 1)⟩⟩,
  ⟨field19 x 187 4951760157141521099596496895,field19 x 279 4294967295,levels⟩⟩

def payload19 (x : ℕ) : ℕ :=
 Nat.shiftRight x (Nat.add 323 (Nat.add (Nat.mul 70 (field19 x 321 1))
  (Nat.mul 71 (field19 x 322 1))))

def slim19(x:ℕ):Bundle:=
 let z:=payload19 x
 header19 x (readLevels19 (fun i=>
   let u:=Nat.shiftRight z (Nat.mul 53 i)
   (Nat.land u 2097151,field19 u 21 4294967295)) (field19 x 311 1023) 0)
end Aster71.Contact
