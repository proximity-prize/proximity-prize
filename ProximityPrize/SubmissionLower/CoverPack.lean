import ProximityPrize.SubmissionLower.JetFund
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Step14.CoverPack
open Bevel
-- Each knot stores a 20-bit abscissa followed by a 31-bit ordinate.
def knots:ℕ→ℕ→ List Swell.Node
 | 0,_=>[]
 | n+1,v=>⟨v%1048576,(v/1048576)%2147483648⟩ :: knots n (v/2251799813685248)

-- The fourteen fields below precede the nodes for the fast and slow grids.
-- They encode a,w,z,p,R,l,d,c,alt,cut and the two origins and lengths.
def sh(v:ℕ):Sheet:=
 let n:=(v/509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344)%64
 let m:=(v/8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215296)%64
 let r:=v/559936185544451052639360570142111069530411374308662383724997275240947967795040236345219373317901778944
 ⟨(v/1)%4194304,(v/4194304)%1048576,(v/4398046511104)%1048576,(v/4611686018427387904)%1048576,(v/4835703278458516698824704)%524288,(v/2535301200456458802993406410752)%33554432,(v/85070591730234615865843651857942052864)%32768,(v/2787593149816327892691964784081045188247552)%309485009821345068724781056,(v/862718293348820473429344482784628181556388621521298319395315527974912)%8388608,(v/7237005577332262213973186563042994240829374041602535252466099000494570602496)%262144,
  ⟨(v/1897137590064188545819787018382342682267975428761855001222473056385648716020711424)%268435456,knots n r⟩,⟨(v/32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358016)%268435456,knots m (r/(2251799813685248^n))⟩⟩


-- The upper endpoint, trim and stride occupy 56 bits. The next two bits
-- select a unit for the charge. The wage unit is 1 or 1/16 of the charge unit.
-- Order, excess level, wage, and optional explicit grant amounts follow.
def window(T:Stipend)(b h i a v:ℕ):Window:=
 let j:=v%4194304
 let y:=(v/4194304)%524288
 let e:=(v/2199023255552)%32768
 let r:=(v/72057594037927936)%4
 let q:=if r=0 then 1 else if r=1 then 8796093022208 else if r=2 then 562949953421312 else 36028797018963968
 let z:=v/288230376151711744
 let width:=604462909807314587353088/q
 let c:=(z%width)*q
 let M:=(z/width)%32
 let t:=(z/width)/32
 let w:=if t%2=0 then t/2 else t/4194304
 let d:=if t%2=0 then 0 else (t/2)%2097152
 let m:=(e*(j+47234-h)+j+131071*(a-b)+178304)/178305+d
 let B:=(w%1180591620717411303424)*(if r=0 then 1 else q/16)
 let p:=w/1180591620717411303424
 let C:=if p=0 then (T.floorAt M-Vault.level M j)*B/262144 else (p-1)%4722366482869645213696
 let decayAmount:=if p=0 then (T.depthAt M*B+262143)/262144 else (p-1)/4722366482869645213696
 ⟨i,j,y,m,e,c,M,B,C,decayAmount⟩

def expand(T:Stipend)(b h:ℕ):ℕ→ List (Sheet×ℕ)→ List (Sheet×Window)
 | _,[]=>[]
 | i,(s,v)::xs=>(s,window T b h i s.a v)::expand T b h (v%4194304+1) xs


-- Repeated sheets within a block are written once per run.
def prependRows(s:Sheet)(rest:List (Sheet×ℕ)):List ℕ→ List (Sheet×ℕ)
 | []=>rest
 | v::vs=>(s,v)::prependRows s rest vs

def readRows:List (Sheet×List ℕ)→ List (Sheet×ℕ)
 | []=>[]
 | (s,vs)::rs=>prependRows s (readRows rs) vs


-- As in window above, but give the trim once per run. The upper endpoint
-- and stride now occupy 22 and 15 bits, followed by the same two unit bits.
def rowAtTrim(T:Stipend)(b h i a y v:ℕ):Window:=
 let j:=v%4194304
 let e:=(v/4194304)%32768
 let r:=(v/137438953472)%4
 let q:=if r=0 then 1 else if r=1 then 8796093022208 else if r=2 then 562949953421312 else 36028797018963968
 let z:=v/549755813888
 let width:=604462909807314587353088/q
 let c:=(z%width)*q
 let M:=(z/width)%32
 let t:=(z/width)/32
 let w:=if t%2=0 then t/2 else t/4194304
 let d:=if t%2=0 then 0 else (t/2)%2097152
 let m:=(e*(j+47234-h)+j+131071*(a-b)+178304)/178305+d
 let B:=(w%1180591620717411303424)*(if r=0 then 1 else q/16)
 let p:=w/1180591620717411303424
 let C:=if p=0 then (T.floorAt M-Vault.level M j)*B/262144 else (p-1)%4722366482869645213696
 let decayAmount:=if p=0 then (T.depthAt M*B+262143)/262144 else (p-1)/4722366482869645213696
 ⟨i,j,y,m,e,c,M,B,C,decayAmount⟩

def runEnd:ℕ→ List ℕ→ℕ
 | i,[]=>i
 | _,v::vs=>runEnd (v%4194304+1) vs

end Aster71.Step14.CoverPack
