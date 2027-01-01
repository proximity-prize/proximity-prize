import ProximityPrize.SubmissionLower.Reach18
import ProximityPrize.SubmissionLower.TicketCost18
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Swell
open Biv Banner Contact
local infixl:65 " +ₚ " => Nat.add
local infixl:65 " -ₚ " => Nat.sub
local infixl:70 " *ₚ " => Nat.mul
local infixl:70 " /ₚ " => Nat.div
local infixl:70 " %ₚ " => Nat.mod
private def tierMoments(q r:ℕ):ℕ×ℕ:=
 let a:=(q +ₚ 5) *ₚ (q +ₚ 6) *ₚ (q +ₚ 7) /ₚ 6
 let b:=(q +ₚ 4) *ₚ (q +ₚ 5) *ₚ (q +ₚ 6) /ₚ 6
 let c:=(q +ₚ 3) *ₚ (q +ₚ 4) *ₚ (q +ₚ 5) /ₚ 6
 let d:=(q +ₚ 5) *ₚ (q +ₚ 6) *ₚ (q +ₚ 7) *ₚ (q +ₚ 8) /ₚ 24
 let e:=(q +ₚ 4) *ₚ (q +ₚ 5) *ₚ (q +ₚ 6) *ₚ (q +ₚ 7) /ₚ 24
 let f:=(q +ₚ 3) *ₚ (q +ₚ 4) *ₚ (q +ₚ 5) *ₚ (q +ₚ 6) /ₚ 24
 let g:=(q +ₚ 2) *ₚ (q +ₚ 3) *ₚ (q +ₚ 4) *ₚ (q +ₚ 5) /ₚ 24
 match r with
 | 0=>(a *ₚ 1 +ₚ (b *ₚ 19 +ₚ c *ₚ 16),d *ₚ 0 +ₚ (e *ₚ 65 +ₚ (f *ₚ 245 +ₚ g *ₚ 86)))
 | 1=>(a *ₚ 2 +ₚ (b *ₚ 23 +ₚ c *ₚ 11),d *ₚ 1 +ₚ (e *ₚ 97 +ₚ (f *ₚ 244 +ₚ g *ₚ 54)))
 | 2=>(a *ₚ 4 +ₚ (b *ₚ 25 +ₚ c *ₚ 7),d *ₚ 4 +ₚ (e *ₚ 134 +ₚ (f *ₚ 227 +ₚ g *ₚ 31)))
 | 3=>(a *ₚ 7 +ₚ (b *ₚ 25 +ₚ c *ₚ 4),d *ₚ 10 +ₚ (e *ₚ 173 +ₚ (f *ₚ 197 +ₚ g *ₚ 16)))
 | 4=>(a *ₚ 11 +ₚ (b *ₚ 23 +ₚ c *ₚ 2),d *ₚ 21 +ₚ (e *ₚ 208 +ₚ (f *ₚ 160 +ₚ g *ₚ 7)))
 | _=>(a *ₚ 16 +ₚ (b *ₚ 19 +ₚ c *ₚ 1),d *ₚ 38 +ₚ (e *ₚ 236 +ₚ (f *ₚ 119 +ₚ g *ₚ 3)))
private def momentsSmall(w:ℕ):ℕ×ℕ:=
 if 4≤w/6 then TicketCost18.atom (w /ₚ 6 -ₚ 4) fun q=>tierMoments q (w %ₚ 6)
 else (momentN 0 w,momentN 1 w)
private theorem momentsSmall_eq(w:ℕ):
  momentsSmall w=(momentN 0 w,momentN 1 w):=by
 unfold momentsSmall
 split
 · next hn=>
    obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le' hn
    have hr:=Nat.mod_lt w (by decide:0<6)
    change tierMoments (w/6-4) (w%6)=_
    unfold momentN
    rw[hq,Nat.add_sub_cancel]
    generalize w%6=r at *
    interval_cases r<;>rfl
 · rfl
private def boxMass(a w:ℕ):=
 let t:=momentsSmall w
 (a +ₚ 1) *ₚ t.1 -ₚ t.2
private theorem boxMass_eq(a w:ℕ):boxMass a w=massFast a w:=by
 simp only[boxMass,momentsSmall_eq,massFast]
 rfl
private def prefixSmall(a w j:ℕ):=
 TicketCost18.atom j fun j=>
 let d:=w -ₚ j
 (2 *ₚ boxMass (a -ₚ d) j +ₚ d *ₚ (boxMass a j +ₚ boxMass (a -ₚ d +ₚ 1) j)
   -ₚ d *ₚ (boxMass (a -ₚ 1) (j -ₚ 1) +ₚ boxMass (a -ₚ d) (j -ₚ 1))) /ₚ 2
private theorem prefixSmall_eq(a w j:ℕ):prefixSmall a w j=prefixMass a w j:=by
 simp only[prefixSmall,boxMass_eq,prefixMass]
 rfl
private def rebateSmall(a w b u z q:ℕ):List (ℕ×ℕ)→ℕ
 | []=>0
 | p::ps=>
  let s:=Tiers.stop w u q p.1
  (if q<s then (prefixSmall a w s -ₚ prefixSmall (a -ₚ b) (w -ₚ u) (s -ₚ q)) *ₚ (Tiers.first z ps -ₚ p.2)
   else 0) +ₚ rebateSmall a w b u z q ps
private theorem rebateSmall_eq(a w b u z q:ℕ)(xs:List (ℕ×ℕ)):
  rebateSmall a w b u z q xs=Tiers.rebate a w b u z q xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
  simp only[rebateSmall,Tiers.rebate,prefixSmall_eq,ih]
  rfl
namespace Tiers
private def preNode18(row:Lane18)(b u a w l e p loss k y:ℕ):Bool:=
 decide (loss=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
  (2130706433+1)*l≤loss*(k+1))) &&
 Lane18.nodeTest row b u a w l e p k y
/-- A stored threshold K keeps the original stop rule. Its corresponding
multiplicity index is K / row.mult. Only attainable widths need a cap check. -/
def fastTier18(o:Tiers)(row:Lane18)(b u a w l e p loss:ℕ):Bool:=
 decide (0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult) &&
 (valid o.z o.levels &&
  Tests.check (fun q=>decide ((boxMass a w-boxMass (a-b) (w-u))*o.z ≤
   o.cap+rebateSmall a w b u o.z (q+3) o.levels)) (min u row.q-2)) &&
 preNode18 row b u a w l e p loss (row.q*w/(6*row.mult)) o.z &&
 o.levels.all (fun t=>
  let k:=t.1/row.mult
  decide (t.1+1≤row.mult*(k+1)) && preNode18 row b u a w l e p loss k t.2)
theorem fastTier18_eq : fastTier18=test18:=by
 funext o row b u a w l e p loss
 simp only[fastTier18,test18,rebateSmall_eq,boxMass_eq]
 rfl
end Tiers
def quickMeter18(b u a w m e δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
  hot (a-b) (w-u) m &&
  Tests.check (fun j=>decide (TicketCost18.fastCost4 a w (m-e*j) ≤
   δ+TicketCost18.fastCost4 (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem quickMeter18_eq : quickMeter18=meterTest:=by
 funext b u a w m e δ
 unfold quickMeter18 meterTest
 simp only[TicketCost18.fastCost4_eq]
def Block.shortBill18(b u a w l c i:ℕ)(z:Block):Bool:=
 let m:=z.depth
 let e:=z.scale
 let j:=z.top
 let δ:=z.charge
 decide ((i=(131071+953)*b∨132145*b≤ i)∧132145*b≤j ∧
  e*(j+178295-131071-953)+j+131071*(a-b)≤m*178295) &&
  corner b u a w l m e δ c i 953 &&
  corner b u a w l m e δ c (max i (132145*b)) 1074 &&
  corner b u a w l m e δ c j 953 &&
  corner b u a w l m e δ c j 1074 &&
  quickMeter18 b u a w m e δ
theorem shortBill18_eq : Block.shortBill18=Block.na2k:=by
 funext b u a w l c i z
 simp only[Block.shortBill18,Block.na2k,quickMeter18_eq]
def Window18.passesFast18(b u p loss i:ℕ)(row:Lane18)(z:Window18):Bool:=
 decide (z.a≤z.l) && z.block.shortBill18 b u z.a z.w z.l z.tier.cap i &&
  z.tier.fastTier18 row b u z.a z.w z.l z.block.scale p loss
def readyQ18(b u p loss j:ℕ)(row:Lane18):ℕ→ List Window18→Bool
 | i,[]=>decide (j< i)
 | i,z::zs=>z.passesFast18 b u p loss i row && readyQ18 b u p loss j row (z.block.top+1) zs
theorem readyQ18_eq : readyQ18=ready18:=by
 funext b u p loss j row i zs
 induction zs generalizing i with
 | nil=>rfl
 | cons z zs ih=>
  rw[readyQ18,ready18,ih]
  simp only[Window18.passesFast18,Window18.passes,shortBill18_eq,Tiers.fastTier18_eq]
end Aster71.Swell
end
namespace Aster71.Swell
noncomputable def prefixForLane18:=prefixSmall
theorem prefixForLane18_eq (a w j:ℕ):prefixForLane18 a w j=prefixMass a w j:=prefixSmall_eq ..
end Aster71.Swell
