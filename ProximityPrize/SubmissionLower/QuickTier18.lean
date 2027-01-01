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
 bif Nat.ble 24 w then TicketCost18.atom (w /ₚ 6 -ₚ 4) fun q=>tierMoments q (w %ₚ 6)
 else (momentN 0 w,momentN 1 w)
private theorem momentsSmall_eq(w:ℕ):
  momentsSmall w=(momentN 0 w,momentN 1 w):=by
 unfold momentsSmall
 by_cases hn:24≤w
 · rw[Nat.ble_eq.mpr hn];change tierMoments (w/6-4) (w%6)=_
   have h4:4≤w/6:=by omega
   obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le' h4
   have hr:=Nat.mod_lt w (by decide:0<6)
   unfold momentN
   rw[hq,Nat.add_sub_cancel]
   generalize w%6=r at *
   interval_cases r<;>rfl
 · have hf:Nat.ble 24 w=false:=by cases hq:Nat.ble 24 w;rfl;exact absurd (Nat.ble_eq.mp hq) hn
   rw[hf];rfl
private def boxMass(a w:ℕ):=
 match momentsSmall w with | (t1,t2)=>(a +ₚ 1) *ₚ t1 -ₚ t2
private theorem boxMass_eq(a w:ℕ):boxMass a w=massFast a w:=by
 unfold boxMass;rw[momentsSmall_eq];rfl
private def prefixSmall(a w j:ℕ):=
 TicketCost18.atom j fun j=>
 let d:=w -ₚ j
 match momentsSmall j with
 | (m0,m1)=>match momentsSmall (j -ₚ 1) with
  | (n0,n1)=>
   (2 *ₚ ((a -ₚ d +ₚ 1) *ₚ m0 -ₚ m1) +ₚ d *ₚ (((a +ₚ 1) *ₚ m0 -ₚ m1) +ₚ ((a -ₚ d +ₚ 1 +ₚ 1) *ₚ m0 -ₚ m1))
     -ₚ d *ₚ (((a -ₚ 1 +ₚ 1) *ₚ n0 -ₚ n1) +ₚ ((a -ₚ d +ₚ 1) *ₚ n0 -ₚ n1))) /ₚ 2
private theorem prefixSmall_eq(a w j:ℕ):prefixSmall a w j=prefixMass a w j:=by
 unfold prefixSmall prefixMass
 have ha:∀(n:ℕ)(f:ℕ→ℕ),TicketCost18.atom n f=f n:=fun _ _=>rfl
 have hs:j -ₚ 1 = j - 1 := rfl
 rw[ha,hs,momentsSmall_eq j,momentsSmall_eq (j-1)]
 rfl
private def rebateSmall(a w b u z q:ℕ):List (ℕ×ℕ)→ℕ
 | []=>0
 | p::ps=>
  TicketCost18.atom (Tiers.stop w u q p.1) fun s=>
  (bif Nat.blt q s then (prefixSmall a w s -ₚ prefixSmall (a -ₚ b) (w -ₚ u) (s -ₚ q)) *ₚ (Tiers.first z ps -ₚ p.2)
   else 0) +ₚ rebateSmall a w b u z q ps
private theorem rebateSmall_eq(a w b u z q:ℕ)(xs:List (ℕ×ℕ)):
  rebateSmall a w b u z q xs=Tiers.rebate a w b u z q xs:=by
 have hlt (u v x y:ℕ):(bif Nat.blt u v then x else y)=(if u<v then x else y):=by
  by_cases h:u<v
  · rw[Nat.blt_eq.mpr h,if_pos h];rfl
  · have hf:Nat.blt u v=false:=by cases hq:Nat.blt u v;rfl;exact absurd (Nat.blt_eq.mp hq) h
    rw[hf,if_neg h];rfl
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
  unfold rebateSmall Tiers.rebate
  change (bif Nat.blt q (Tiers.stop w u q x.1) then _ else 0) + rebateSmall a w b u z q xs = _
  rw[hlt,prefixSmall_eq,prefixSmall_eq,ih];rfl
namespace Tiers
private def preNode18(mn n m1 m2 b a l e p loss k y:ℕ):Bool:=
 TicketCost18.atom (k +ₚ 1) fun k1=>
 (Nat.beq loss 0 || (Nat.blt (100 *ₚ b *ₚ a *ₚ a) (2130706433 *ₚ k1 *ₚ k1) &&
  Nat.ble (2130706434 *ₚ l) (loss *ₚ k1))) &&
 Lane18.fastNode mn n m1 m2 e p l k y
def fastTier18(o:Tiers)(row:Lane18)(b u a w l e p loss:ℕ):Bool:=
 Nat.blt 0 e && Nat.blt 0 a && Nat.ble w a && Nat.ble u w && Nat.ble (w -ₚ u) (a -ₚ b) &&
 Nat.blt (b *ₚ a) 2130706433 && Nat.blt l 4000000 && Nat.blt 0 row.mult &&
 (valid o.z o.levels &&
  TicketCost18.atom ((boxMass a w -ₚ boxMass (a -ₚ b) (w -ₚ u)) *ₚ o.z) fun base=>
  Tests.check (fun q=>Nat.ble base (o.cap +ₚ rebateSmall a w b u o.z (q +ₚ 3) o.levels)) (min u row.q -ₚ 2)) &&
 Lane18.atom (Lane18.both row b u a w l) fun m =>
 Lane18.atom (Lane18.drift row b u l) fun n =>
 Lane18.atom (1074 *ₚ (m +ₚ n)) fun mn =>
 Lane18.atom (39 *ₚ 1074 *ₚ m *ₚ 47224) fun m1 =>
 Lane18.atom (39 *ₚ 1074 *ₚ (m *ₚ row.hazard)) fun m2 =>
 preNode18 mn n m1 m2 b a l e p loss (row.q *ₚ w /ₚ (6 *ₚ row.mult)) o.z &&
 o.levels.all (fun t=>
  TicketCost18.atom (t.1 /ₚ row.mult) fun k=>
  Nat.ble (t.1 +ₚ 1) (row.mult *ₚ (k +ₚ 1)) && preNode18 mn n m1 m2 b a l e p loss k t.2)
theorem fastTier18_eq : fastTier18=test18:=by
 funext o row b u a w l e p loss
 have hpn (k y:ℕ):preNode18 (1074 *ₚ (Lane18.both row b u a w l +ₚ Lane18.drift row b u l))
   (Lane18.drift row b u l) (39 *ₚ 1074 *ₚ Lane18.both row b u a w l *ₚ 47224)
   (39 *ₚ 1074 *ₚ (Lane18.both row b u a w l *ₚ row.hazard)) b a l e p loss k y =
   (decide (loss=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧ (2130706433+1)*l≤loss*(k+1))) &&
    Lane18.nodeTest row b u a w l e p k y):=by
  unfold preNode18
  rw [show TicketCost18.atom (k +ₚ 1) (fun k1 => (Nat.beq loss 0 || (Nat.blt (100 *ₚ b *ₚ a *ₚ a) (2130706433 *ₚ k1 *ₚ k1) && Nat.ble (2130706434 *ₚ l) (loss *ₚ k1))) &&
    Lane18.fastNode (1074 *ₚ (Lane18.both row b u a w l +ₚ Lane18.drift row b u l)) (Lane18.drift row b u l)
      (39 *ₚ 1074 *ₚ Lane18.both row b u a w l *ₚ 47224) (39 *ₚ 1074 *ₚ (Lane18.both row b u a w l *ₚ row.hazard)) e p l k y) =
    ((Nat.beq loss 0 || (Nat.blt (100*b*a*a) (2130706433*(k+1)*(k+1)) && Nat.ble (2130706434*l) (loss*(k+1)))) &&
      Lane18.fastNode (Nat.mul 1074 (Nat.add (Lane18.both row b u a w l) (Lane18.drift row b u l))) (Lane18.drift row b u l)
        (Nat.mul (Nat.mul (Nat.mul 39 1074) (Lane18.both row b u a w l)) 47224) (Nat.mul (Nat.mul 39 1074) (Nat.mul (Lane18.both row b u a w l) row.hazard)) e p l k y) from rfl]
  rw [Lane18.fastNode_eq]
  have hp : (Nat.beq loss 0 || (Nat.blt (100*b*a*a) (2130706433*(k+1)*(k+1)) && Nat.ble (2130706434*l) (loss*(k+1)))) = decide (loss=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧ (2130706433+1)*l≤loss*(k+1))) := by apply Bool.eq_iff_iff.mpr;simp only[Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,Nat.ble_eq,decide_eq_true_eq]
  rw[hp]
 unfold fastTier18 test18
 repeat rw [Lane18.atom_eq]
 have h0:(Nat.blt 0 e && Nat.blt 0 a && Nat.ble w a && Nat.ble u w && Nat.ble (w -ₚ u) (a -ₚ b) &&
   Nat.blt (b *ₚ a) 2130706433 && Nat.blt l 4000000 && Nat.blt 0 row.mult) =
   decide (0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433∧l<4000000∧0<row.mult):=by
  apply Bool.eq_iff_iff.mpr;simp only[Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,decide_eq_true_eq,and_assoc];rfl
 have h1:(fun q=>Nat.ble ((boxMass a w -ₚ boxMass (a -ₚ b) (w -ₚ u)) *ₚ o.z) (o.cap +ₚ rebateSmall a w b u o.z (q +ₚ 3) o.levels)) =
   (fun q=>decide ((massFast a w-massFast (a-b) (w-u))*o.z ≤ o.cap+Tiers.rebate a w b u o.z (q+3) o.levels)):=by
  funext q;rw[←boxMass_eq,←boxMass_eq,←rebateSmall_eq];apply Bool.eq_iff_iff.mpr;simp only[Nat.ble_eq,decide_eq_true_eq];rfl
 have h2:(fun t:ℕ×ℕ=>TicketCost18.atom (t.1 /ₚ row.mult) fun k=>Nat.ble (t.1 +ₚ 1) (row.mult *ₚ (k +ₚ 1)) &&
   preNode18 (1074 *ₚ (Lane18.both row b u a w l +ₚ Lane18.drift row b u l)) (Lane18.drift row b u l)
     (39 *ₚ 1074 *ₚ Lane18.both row b u a w l *ₚ 47224) (39 *ₚ 1074 *ₚ (Lane18.both row b u a w l *ₚ row.hazard)) b a l e p loss k t.2) =
   (fun t:ℕ×ℕ=>decide (t.1+1≤row.mult*(t.1/row.mult+1)) && (decide (loss=0∨(100*b*a*a<2130706433*(t.1/row.mult+1)*(t.1/row.mult+1) ∧ (2130706433+1)*l≤loss*(t.1/row.mult+1))) && Lane18.nodeTest row b u a w l e p (t.1/row.mult) t.2)):=by
  funext t
  change (Nat.ble (t.1+1) (row.mult*(t.1/row.mult+1)) && preNode18 _ _ _ _ b a l e p loss (t.1/row.mult) t.2)=_
  rw[hpn];have ht : Nat.ble (t.1+1) (row.mult*(t.1/row.mult+1)) = decide (t.1+1≤row.mult*(t.1/row.mult+1)) := by apply Bool.eq_iff_iff.mpr;simp only[Nat.ble_eq,decide_eq_true_eq]
  rw[ht]
 change (((Nat.blt 0 e && Nat.blt 0 a && Nat.ble w a && Nat.ble u w && Nat.ble (w -ₚ u) (a -ₚ b) &&
   Nat.blt (b *ₚ a) 2130706433 && Nat.blt l 4000000 && Nat.blt 0 row.mult) &&
   (valid o.z o.levels && Tests.check (fun q=>Nat.ble ((boxMass a w -ₚ boxMass (a -ₚ b) (w -ₚ u)) *ₚ o.z) (o.cap +ₚ rebateSmall a w b u o.z (q +ₚ 3) o.levels)) (min u row.q - 2))) &&
   (preNode18 _ _ _ _ b a l e p loss (row.q * w / (6 * row.mult)) o.z &&
   List.all o.levels (fun t:ℕ×ℕ=>TicketCost18.atom (t.1 /ₚ row.mult) fun k=>Nat.ble (t.1 +ₚ 1) (row.mult *ₚ (k +ₚ 1)) && preNode18 _ _ _ _ b a l e p loss k t.2))) = _
 rw[←Bool.and_assoc,h0,h1,hpn,h2]; rfl
end Tiers
def quickMeter18(b u a w m e δ:ℕ):=
 TicketCost18.atom (a -ₚ b) fun a'=>TicketCost18.atom (w -ₚ u) fun w'=>
 TicketCost18.atom (e +ₚ 1) fun e1=>
 Nat.ble b a && Nat.ble u w && Nat.ble w a && Nat.ble w' a' &&
  hot a' w' m &&
  Tests.check (fun j=>Nat.ble (TicketCost18.fastCost4 a w (m -ₚ e *ₚ j))
   (δ +ₚ TicketCost18.fastCost4 a' w' (m -ₚ e1 *ₚ j))) (b +ₚ u +ₚ 1)
theorem quickMeter18_eq : quickMeter18=meterTest:=by
 funext b u a w m e δ
 unfold quickMeter18 meterTest
 change ((Nat.ble b a && Nat.ble u w && Nat.ble w a && Nat.ble (w-u) (a-b)) && hot (a-b) (w-u) m && Tests.check _ _) = _
 have h0:(Nat.ble b a && Nat.ble u w && Nat.ble w a && Nat.ble (w-u) (a-b))=decide (b≤a∧u≤w∧w≤a∧w-u≤a-b):=by
  apply Bool.eq_iff_iff.mpr;simp only[Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,and_assoc]
 have h1:(fun j=>Nat.ble (TicketCost18.fastCost4 a w (m -ₚ e *ₚ j)) (δ +ₚ TicketCost18.fastCost4 (a -ₚ b) (w -ₚ u) (m -ₚ (e +ₚ 1) *ₚ j))) =
   (fun j=>decide (Biv.costFast a w (m - e * j) ≤ δ + Biv.costFast (a - b) (w - u) (m - (e + 1) * j))):=by
  funext j;apply Bool.eq_iff_iff.mpr;simp only[Nat.ble_eq,decide_eq_true_eq,TicketCost18.fastCost4_eq];rfl
 rw[h0,h1];rfl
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
