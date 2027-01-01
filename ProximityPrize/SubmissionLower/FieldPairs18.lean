set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Swell
-- Each low digit codes both the next increment of x above its minimum
-- and the signed change in the y increment shifted by a fixed offset.
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
local infixl:70 (priority:=high) "/" => Nat.div
local infixl:70 (priority:=high) "%" => Nat.mod
private def nd8J(dx c w b:Nat):Nat→Nat→Nat→Nat→Nat→ List (Nat×Nat)
 | 0,_,_,_,_=>[]
 | n+1,x,y,g,v=>
  let r:=v%b
  let a:=x+dx+r%w
  let h:=g+r/w-c
  let z:=y+h
  (a,z) :: nd8J dx c w b n a z h (v/b)
def naa6(n x y g dx c w b v:Nat):List (Nat×Nat):=
 (x,y) :: nd8J dx c w b n x y g v
end
end Aster71.Swell
