set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace LedgerField
def plain(b packet i:Nat):Nat:=
 Nat.mod (Nat.shiftRight packet (Nat.mul i b)) (Nat.shiftLeft 1 b)
end LedgerField
