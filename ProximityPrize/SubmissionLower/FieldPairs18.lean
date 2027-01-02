set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
namespace aaa.aap
-- Each low digit codes both the next increment of x above its minimum
-- and the signed change in the y increment shifted by a fixed offset.
private def gcR(dx c w b:Nat):Nat→Nat→Nat→Nat→Nat→ List (Nat×Nat)
 | 0,_,_,_,_=>[]
 | n+1,x,y,g,v=>
  let r:=v%b
  let a:=x+dx+r%w
  let h:=g+r/w-c
  let z:=y+h
  (a,z) :: gcR dx c w b n a z h (v/b)
def gcQ(n x y g dx c w b v:Nat):List (Nat×Nat):=
 (x,y) :: gcR dx c w b n x y g v
end aaa.aap
