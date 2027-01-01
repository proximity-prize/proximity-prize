set_option Elab.async false
set_option linter.all false
/- Each ordinate after the first two is restored from a second difference
   shifted by 1075. The abscissae follow an integer staircase. -/
namespace Aster71.Swell
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
local infixl:70 (priority:=high) "/" => Nat.div
local infixl:70 (priority:=high) "%" => Nat.mod
private def ndb7(p q d i y g:Nat):List Nat→ List (Nat×Nat)
 | []=>[]
 | z :: rest=>
  let h:=g+z-1075
  let v:=y+h
  (d*(p*i/q)+(d-1),v) :: ndb7 p q d (i+1) v h rest
def mesh18(p q d y g:Nat)(ds:List Nat):List (Nat×Nat):=
 (d*(p/q)+(d-1),y) ::
 (d*(p*2/q)+(d-1),y+g) :: ndb7 p q d 3 (y+g) g ds
end
end Aster71.Swell
