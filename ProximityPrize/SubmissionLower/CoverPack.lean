import ProximityPrize.SubmissionLower.Price107
import ProximityPrize.SubmissionLower.WidePay18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Step14
open Bevel Swell
variable{a b w z p r u i j t l y g d c q v χ L h M:ℕ}
variable{k:Info}{s:Sheet}{x:Window}
def Info.common(k:Info)(M:ℕ):=
 if 23≤M then (if k.gap=1 then 2*Vault.pairOrder M*178295-132023 else 0)
 else if k.gap=1 then M*178295 else 0
def Info.double(k:Info)(g M:ℕ):=
 if k.u=6∧k.gap=2∧k.b=12∧k.r=2∧g≤3∧M=9 then 1605740 else
 if k.u=6∧k.gap=2∧k.b=13∧k.r=2∧g≤3∧M=10 then 1758740 else
 if k.u=6∧k.gap=2∧k.b=16∧k.r=3∧g=4∧M=12 then 2156738 else
 if k.u=6∧k.b≤7∧M=7 then 1322517 else
 if k.u=6∧k.b≤7∧M=8 then 1500812 else
 if k.u=7∧k.b≤13∧M=10 then 1754759 else
 if k.u=6∧k.b=11∧k.r=2∧g≤3∧M=8 then 1493725 else
 if k.u=6∧k.b≤9∧M=7 then 1286491 else
 if k.u=6∧k.b≤11∧k.r=3∧M=8 then 1492000 else
 if k.u=6∧k.b≤10∧M=8 then 1447192 else 0
def Info.linear(k:Info)(M:ℕ):=
 if k.b≤16 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0
def Info.summit(k:Info)(g M:ℕ):=
 if k.parity=1 then (if k.b=7∧g=3∧M=5 then 1052036 else if M=8 then 1576668 else if M=10 then 1842616 else 0) else
 if k.parity=2 then (if M=7 then 1441781 else if M=9 then 1703923 else if M=10 then 1756865 else 0) else 0
def Info.slope(k:Info)(g M:ℕ):=
 if 7≤k.b∧k.b≤14∧4≤g∧k.b-3=M then 262144+(k.b-1)*131672 else 0
def Info.depth(k:Info)(g M:ℕ):=
 if k.family=1∧k.parity=2∧M=10 then 6 else if k.family=1∧k.parity=1∧M=10 then 8 else if k.family=1∧k.parity=1∧M=8 then 4 else if M=22 then 22 else if M=21 then 12 else if M=19 then 22 else if M=17 then 22 else if M=16 then 22 else if M=15 then 22 else if M=18 then 22 else
 if k.family=2∧k.u=6∧k.gap=2∧k.b=12∧k.r=2∧g≤3∧M=9 then 12 else
 if k.family=2∧k.u=6∧k.gap=2∧k.b=13∧k.r=2∧g≤3∧M=10 then 13 else
 if k.family=2∧k.u=6∧k.gap=2∧k.b=16∧k.r=3∧g=4∧M=12 then 15 else 0
def Info.crest(k:Info)(g M:ℕ):=
 if k.family=0∧3≤k.parity∧2*k.parity<k.b+g+M then 262144+k.parity*131071 else 0
def Info.fund(k:Info)(g:ℕ):Stipend:=
 ⟨fun M=>if 23≤M then k.common M else
   if M=22 then (if k.family=1∧k.parity=2∧(k.b+g≤16∨k.b≤12) then 1831158 else 0) else
   if M=21 then (if k.family=1∧k.parity=1 then 3419284 else 0) else
   if M=20 then (if k.family=1∧k.parity=2 then 3014633 else 0) else
   if M=19 then (if k.family=2∧k.u=6∧k.r=3∧k.b≤13 then 2915867 else 0) else
   if M=17 then (if k.family=1∧k.parity=1∧k.b≤13 then 1886300 else 0) else
   if M=16 then (if k.family=1∧k.parity=2∧k.b≤13∧k.r=3 then 1804888 else 0) else
   if M=15 then (if k.family=1∧k.parity=2∧k.b≤13∧(k.b+g≤16∨k.b≤12) then 1803933 else 0) else
   if M=18 then (if k.family=2∧k.u=6∧k.b=11∧k.r=2∧k.gap=2∧g≤3 then 1586300 else 0) else max (k.common M) (if k.family=2 then max (k.double g M) (if k.u=6 then k.slope g M else 0) else if k.family=1 then
   max (k.linear M) (max (k.summit g M) (k.slope g M)) else k.crest g M),k.depth g⟩
def Sheet.tip(s:Sheet)(k:Info):=if s.z=s.w then k.u else 1
def Sheet.edge(s:Sheet)(k:Info):=if s.z=s.w then k.u else k.r
def Sheet.check(s:Sheet)(k:Info)(g:ℕ)(x:Window):=
 s.test k g && decide (s.cut≤x.trim∧(s.z=s.w→s.p=s.w)) &&
  (if k.family=2 then x.quad (k.fund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
   else x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)
def Covered(k:Info)(g i j:ℕ):Prop:=
 ∀L,i≤L→ L<j→ ∃s:Sheet,∃x:Window,x.lower≤L∧L≤x.upper∧s.check k g x=true
def scan(k:Info)(g i j:ℕ):List (Sheet×Window)→Bool
 | []=>decide (j≤ i)
 | (s,x)::rest=>
  decide (x.lower≤ i) && s.check k g x && scan k g (x.upper+1) j rest
theorem scanned{xs:List (Sheet×Window)}(hx:scan k g i j xs=true):
  Covered k g i j:=by
 intro L hl hr
 induction xs generalizing i with
 | nil=>
  simp only[scan,decide_eq_true_eq] at hx
  omega
 | cons x xs ih=>
  obtain⟨s,x⟩:=x
  rw[scan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
  by_cases hu:L≤x.upper
  · exact⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
  exact ih hx.2 (by omega)
theorem Covered.join(ha:Covered k g i j)(hb:Covered k g j l):Covered k g i l:=by
 intro L hl hr
 by_cases hx:L<j
 · exact ha L hl hx
 exact hb L (by omega) hr
theorem Sheet.terms(hc:s.check k g x=true):
  s.test k g=true∧s.cut≤x.trim∧(s.z=s.w→s.p=s.w) ∧
  (if k.family=2 then x.quad (k.fund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
   else x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true:=by
 rw[check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩
end Aster71.Step14
end
section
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
 let n:=(v/509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344)%256
 let m:=(v/34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184)%64
 let r:=v/2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776
 ⟨(v/1)%4194304,(v/4194304)%1048576,(v/4398046511104)%1048576,(v/4611686018427387904)%1048576,(v/4835703278458516698824704)%524288,(v/2535301200456458802993406410752)%33554432,(v/85070591730234615865843651857942052864)%65536,(v/5575186299632655785383929568162090376495104)%309485009821345068724781056,(v/1725436586697640946858688965569256363112777243042596638790631055949824)%8388608,(v/14474011154664524427946373126085988481658748083205070504932198000989141204992)%262144,
  ⟨(v/3794275180128377091639574036764685364535950857523710002444946112771297432041422848)%134217728,knots n r⟩,⟨(v/130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064)%268435456,knots m (r/(2251799813685248^n))⟩⟩
-- A row begins with the upper endpoint, trim, stride, charge and order.
-- The previous endpoint supplies the lower bound. The variable tail stores
-- the excess over the minimum level, the wage and any explicit grant pair.
def window(T:Stipend)(b h i a v:ℕ):Window:=
 let j:=v%4194304
 let y:=(v/4194304)%524288
 let e:=(v/2199023255552)%65536
 let c:=(v/144115188075855872)%604462909807314587353088
 let M:=(v/87112285931760246646623899502532662132736)%32
 let t:=v/2787593149816327892691964784081045188247552
 let w:=if t%2=0 then t/2 else t/4194304
 let d:=if t%2=0 then 0 else (t/2)%2097152
 let m:=(e*(j+47224-h)+j+131071*(a-b)+178294)/178295-1+d
 let B:=w%1180591620717411303424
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
end Aster71.Step14.CoverPack
end
