import ProximityPrize.SubmissionLower.SlimDeck19
set_option linter.all false

set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 3300000
namespace aaa.aap.bF8
private def db0{α:Sort _}(n:ℕ)(f:ℕ→α):α:=
 Nat.casesOn (Nat.add n 1) (f 0) f
private def db1(q d s:ℕ):=d*(s%(1 <<< q)+1)+(s >>> q)
private def db2(q d w z k:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ List (ℕ×ℕ)
 | 0,_,_,_,_,_=>[]
 | n+1,x,y,a,b,r=>
  db0 (r%(1 <<< z)) fun s=>
  db0 (db1 q d (s%(1 <<< w))) fun i=>
  db0 (b*i/a+(s >>> w)-k) fun j=>
  db0 (x+i) fun x=>
  db0 (y+j) fun y=>
  (x,y) :: db2 q d w z k n x y i j (r >>> z)
def bG0(t:ℕ):List (ℕ×ℕ):=
 let q:=(t >>> 10)%16
 let d:=(t >>> 14)%262144
 let w:=(t >>> 32)%32
 let z:=(t >>> 37)%64
 let k:=(t >>> 43)%32768
 let y:=(t >>> 58)%536870912
 let j:=(t >>> 87)%536870912
 let r:=t >>> 116
 let x:=db1 q d (r%(1 <<< w))
 let i:=db1 q d ((r >>> w)%(1 <<< w))
 (x,y) :: (match t%1024 with
  | 0=>[]
  | n+1=>(x+i,y+j) :: db2 q d w z k n (x+i) (y+j) i j (r >>> (w+w)))
def bH1(s:ℕ)(v:List (ℕ×ℕ)):Bundle:=
 ⟨⟨s%2097152,(s >>> 21)%1048576,(s >>> 41)%4194304,(s >>> 63)%2097152,(s >>> 84)%32768,(s >>> 99)%32,⟨(s >>> 104)%302231454903657293676544,(s >>> 182)%9444732965739290427392,(s >>> 255)%18889465931478580854784⟩⟩,⟨(s >>> 329)%309485009821345068724781056,(s >>> 417)%1073741824,v⟩⟩
end aaa.aap.bF8
