import ProximityPrize.SubmissionLower.HingeEdges
import ProximityPrize.SubmissionLower.BevelTangent
import ProximityPrize.SubmissionLower.Debit
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section PairWalk
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv
open Tests Contact
variable {a b c d e h i j k l m n p q r s t u v w L:ℕ}
def feasible (d b u i:ℕ) (x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.toll
 decide (d≤178295∧e*(j+178295-d)+j≤ m*178295) &&
  endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ
def pairFits (b u n c v p:ℕ) (x:Step):=
 decide (Below b u (x.total+c+b) (x.width+v+u) n∧Below c v (x.total+b+c) (x.width+u+v) p)
def walk (d b u:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178295≤ i)
 | i,x::xs=>feasible d b u i x && walk d b u x.high xs
theorem traverse {xs:List Step} (h:walk d (b+c) (u+v) i xs=true)
  (hf:xs.all (pairFits b u n c v p)=true)
  (hi:i≤L) (hl:L≤(b+c+(u+v))*178295) (hj:i<L):
  ∃a w m e δ,Meter (b+c) (u+v) a w m e δ∧Gain d L (b+c) (u+v) a w m e δ ∧
   Below b u (a+c+b) (w+v+u) n∧Below c v (a+b+c) (w+u+v) p:=by
 induction xs generalizing i with
 | nil=>
  rw[walk,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[walk,Bool.and_eq_true] at h
  rw[List.all_cons,Bool.and_eq_true,pairFits,decide_eq_true_eq] at hf
  by_cases hx:L≤x.high
  · have he:=h.1
    simp only[feasible,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain⟨⟨⟨⟨hd,he⟩,h₁⟩,h₂⟩,hm⟩:=he
    exact⟨_,_,_,_,_,meter_sound hm,
     interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hx,hf.1⟩
  exact ih h.2 hf.2 (by omega) (by omega)
theorem walked {x:Step} {xs:List Step}
  (h:walk d (b+c) (u+v) (d*(b+c)) (x::xs)=true)
  (hf:(x::xs).all (pairFits b u n c v p)=true)
  (hc:Below b u (251+b) (109+u) n∧Below c v (251+c) (109+v) p):
  JointCertificate d b u n c v p:=by
 refine⟨hc.1,hc.2,fun L hi hl=> ?_⟩
 rw[walk,Bool.and_eq_true] at h
 rw[List.all_cons,Bool.and_eq_true,pairFits,decide_eq_true_eq] at hf
 by_cases hx:L≤x.high
 · have he:=h.1
   simp only[feasible,Bool.and_eq_true,decide_eq_true_eq] at he
   obtain⟨⟨⟨⟨hd,he⟩,h₁⟩,h₂⟩,hm⟩:=he
   exact⟨_,_,_,_,_,meter_sound hm,
    interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hx,hf.1⟩
 exact traverse h.2 hf.2 (by omega) hl (by omega)
end Aster71.Biv
end
end PairWalk
namespace Aster71.Swell
def attachTiers:List Coupon→ List (Tiers×Tiers)→ List Coupon
 | z::zs,t::ts=>{ z with fst:=t.1,snd:=t.2 } :: attachTiers zs ts
 | zs,_=>zs
theorem ready.attach {b u i:ℕ} {zs:List Coupon} (hr:ready b u i zs=true)
  (ts:List (Tiers×Tiers)):ready b u i (attachTiers zs ts)=true:=by
 induction zs generalizing i ts with
 | nil=>cases ts<;>exact hr
 | cons z zs ih=>
  cases ts with
  | nil=>exact hr
  | cons t ts=>
   rw[ready,Bool.and_eq_true] at hr
   rw[attachTiers,ready,Bool.and_eq_true]
   exact⟨hr.1,ih hr.2 ts⟩
def blank:Tiers:=⟨0,0,[]⟩
end Aster71.Swell
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
noncomputable section
private def frAtom {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn (Nat.add x 1) (f 0) f
private theorem frAtom_eq {α : Type} (x : ℕ) (f : ℕ → α) : frAtom x f = f x := rfl
namespace Aster71.Tests
def r103(n y:Nat):List Window:=
 (List.range n).map fun i=>frAtom (Nat.shiftRight y (Nat.mul 94 i)) fun x=>
  ⟨Nat.mod x 256,Nat.mod (Nat.shiftRight x 8) 256,Nat.mod (Nat.shiftRight x 16) 16384,
   Nat.mod (Nat.shiftRight x 30) 16384,Nat.mod (Nat.shiftRight x 44) 549755813888,
   Nat.mod (Nat.shiftRight x 83) 64,Nat.mod (Nat.shiftRight x 89) 32⟩
end Aster71.Tests
namespace Aster71
def t103(n y:Nat):List (Nat×Nat):=
 (List.range n).map fun i=>frAtom (Nat.shiftRight y (Nat.mul 53 i)) fun x=>
  (Nat.mod x 2097152,Nat.mod (Nat.shiftRight x 21) 4294967296)
end Aster71
namespace Aster71.Swell
open Biv
private def tierMoments(q r:ℕ):ℕ×ℕ:=
 let a:=(q+5)*(q+6)*(q+7)/6
 let b:=(q+4)*(q+5)*(q+6)/6
 let c:=(q+3)*(q+4)*(q+5)/6
 let d:=(q+5)*(q+6)*(q+7)*(q+8)/24
 let e:=(q+4)*(q+5)*(q+6)*(q+7)/24
 let f:=(q+3)*(q+4)*(q+5)*(q+6)/24
 let g:=(q+2)*(q+3)*(q+4)*(q+5)/24
 match r with
 | 0=>(a*1+(b*19+c*16),d*0+(e*65+(f*245+g*86)))
 | 1=>(a*2+(b*23+c*11),d*1+(e*97+(f*244+g*54)))
 | 2=>(a*4+(b*25+c*7),d*4+(e*134+(f*227+g*31)))
 | 3=>(a*7+(b*25+c*4),d*10+(e*173+(f*197+g*16)))
 | 4=>(a*11+(b*23+c*2),d*21+(e*208+(f*160+g*7)))
 | _=>(a*16+(b*19+c*1),d*38+(e*236+(f*119+g*3)))
private def momentsSmall(w:ℕ):ℕ×ℕ:=
 if 4≤w/6 then tierMoments (w/6-4) (w%6) else (momentN 0 w,momentN 1 w)
private theorem momentsSmall_eq(w:ℕ):
  momentsSmall w=(momentN 0 w,momentN 1 w):=by
 unfold momentsSmall
 split
 · next hn=>
    obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le' hn
    have hr:=Nat.mod_lt w (by decide:0<6)
    unfold momentN
    rw[hq,Nat.add_sub_cancel]
    generalize w%6=r at *
    interval_cases r<;>rfl
 · rfl
private def boxMass(a w:ℕ):=
 match momentsSmall w with | (t1,t2)=>Nat.sub (Nat.mul (Nat.add a 1) t1) t2
private theorem boxMass_eq(a w:ℕ):boxMass a w=massFast a w:=by
 unfold boxMass; rw[momentsSmall_eq]; rfl
private def prefixSmall(a w j:ℕ):=
 frAtom (Nat.sub w j) fun d=>
 frAtom (Nat.sub a d) fun ad=>
 match momentsSmall j with
 | (j1,j2)=>
  match momentsSmall (Nat.sub j 1) with
  | (k1,k2)=>
   Nat.div (Nat.sub (Nat.add (Nat.mul 2 (Nat.sub (Nat.mul (Nat.add ad 1) j1) j2))
     (Nat.mul d (Nat.add (Nat.sub (Nat.mul (Nat.add a 1) j1) j2) (Nat.sub (Nat.mul (Nat.add (Nat.add ad 1) 1) j1) j2))))
    (Nat.mul d (Nat.add (Nat.sub (Nat.mul (Nat.add (Nat.sub a 1) 1) k1) k2) (Nat.sub (Nat.mul (Nat.add ad 1) k1) k2)))) 2
private theorem prefixSmall_eq(a w j:ℕ):prefixSmall a w j=prefixMass a w j:=by
 unfold prefixSmall prefixMass massFast
 rw[frAtom_eq,frAtom_eq,momentsSmall_eq,momentsSmall_eq]; rfl
private def rebateSmall(a w b u z q:ℕ):List (ℕ×ℕ)→ℕ
 | []=>0
 | p::ps=>
  frAtom (Tiers.stop w u q p.1) fun s=>
  Nat.add (bif Nat.blt q s then Nat.mul (Nat.sub (prefixSmall a w s) (prefixSmall (Nat.sub a b) (Nat.sub w u) (Nat.sub s q))) (Nat.sub (Tiers.first z ps) p.2)
   else 0) (rebateSmall a w b u z q ps)
private theorem rebateSmall_eq(a w b u z q:ℕ)(xs:List (ℕ×ℕ)):
  rebateSmall a w b u z q xs=Tiers.rebate a w b u z q xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
  unfold rebateSmall Tiers.rebate
  rw[frAtom_eq,ih]
  congr 1
  by_cases h : q < Tiers.stop w u q x.1
  · rw [Nat.blt_eq.mpr h, if_pos h, cond_true, prefixSmall_eq, prefixSmall_eq]; rfl
  · have hb : Nat.blt q (Tiers.stop w u q x.1) = false := by rw [Bool.eq_false_iff]; intro hx; exact h (Nat.blt_eq.mp hx)
    rw [hb, if_neg h, cond_false]
private def fastPlainNode(mn n m1 m2 e p l k y:ℕ):Bool:=
 frAtom (Nat.mul 952 k) fun k952=>
 Nat.blt 0 k && Nat.blt k952 y && Nat.ble y (Nat.mul 952 l) &&
 frAtom (Nat.sub y k952) fun dy=>
 frAtom (Nat.add (Nat.mul 38 y) (Nat.mul 40 k952)) fun y2=>
 frAtom (Nat.mul y y) fun yy=>
 frAtom (Nat.mul 952 (Nat.add mn (Nat.mul n y))) fun lhsA=>
 frAtom (Nat.mul p yy) fun pyy=>
 frAtom (Nat.mul dy y2) fun dyy=>
 Nat.blt (Nat.add (Nat.mul lhsA dyy) (Nat.mul m1 yy)) (Nat.mul pyy dyy) &&
 frAtom (Nat.mul dyy e) fun dyye=>
 Nat.blt (Nat.add (Nat.mul lhsA dyye) (Nat.mul (Nat.mul m2 y) yy)) (Nat.mul pyy dyye)
private theorem fastPlainNode_eq(b u a w l e p k y:ℕ):
  fastPlainNode (Nat.mul 952 (Nat.add (plainBoth b u a w l) (plainDrift b u l)))
   (plainDrift b u l) (Nat.mul (Nat.mul (Nat.mul 39 952) (plainBoth b u a w l)) 47224)
   (Nat.mul (Nat.mul 39 952) (Nat.mul (plainBoth b u a w l) (hazard u))) e p l k y =
  plainNodeTest b u a w l e p k y := by
 unfold fastPlainNode plainNodeTest cutTest
 generalize plainBoth b u a w l = m
 generalize plainDrift b u l = n
 generalize hazard u = hz
 repeat rw [frAtom_eq]
 apply Bool.eq_iff_iff.mpr
 simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq, and_assoc]
 have h0 : 40 * (952 * k) = 40 * 952 * k := by ring
 have h1 : (y - 952 * k) * (38 * y + 40 * 952 * k) * e = (y - 952 * k) * ((38 * y + 40 * 952 * k) * e) := by ring
 change (0 < k ∧ 952 * k < y ∧ y ≤ 952 * l ∧
   952 * (952 * (m + n) + n * y) * ((y - 952 * k) * (38 * y + 40 * (952 * k))) + 39 * 952 * m * 47224 * (y * y) <
    p * (y * y) * ((y - 952 * k) * (38 * y + 40 * (952 * k))) ∧
   952 * (952 * (m + n) + n * y) * ((y - 952 * k) * (38 * y + 40 * (952 * k)) * e) + 39 * 952 * (m * hz) * y * (y * y) <
    p * (y * y) * ((y - 952 * k) * (38 * y + 40 * (952 * k)) * e)) ↔ _
 rw [h0, h1]
private def quickTier(h:Tiers)(b u a w l e p i j:ℕ):=
 decide (admitted b u) && Nat.blt 0 e && Nat.ble 4 i && Nat.ble i j &&
 Nat.ble (Nat.add j u) w && Nat.ble w a && Nat.ble (Nat.sub w u) (Nat.sub a b) &&
 Nat.blt (Nat.mul b a) 2130706433 && Nat.blt l 4000000 && Tiers.valid h.z h.levels &&
 (frAtom (Nat.mul (Nat.sub (boxMass a w) (boxMass (Nat.sub a b) (Nat.sub w u))) h.z) fun base =>
  Tests.check (fun q=>Nat.ble base (Nat.add h.cap (rebateSmall a w b u h.z (Nat.add q 3) h.levels))) (Nat.sub u 2)) &&
 frAtom (plainBoth b u a w l) fun m=>
 frAtom (plainDrift b u l) fun n=>
 frAtom (Nat.mul 952 (Nat.add m n)) fun mn=>
 frAtom (Nat.mul (Nat.mul (Nat.mul 39 952) m) 47224) fun m1=>
 frAtom (Nat.mul (Nat.mul 39 952) (Nat.mul m (hazard u))) fun m2=>
 fastPlainNode mn n m1 m2 e p l (Nat.div (Nat.mul u w) 6) h.z &&
 h.levels.all (fun t=>fastPlainNode mn n m1 m2 e p l t.1 t.2)
private theorem quickTier_eq(h:Tiers)(b u a w l e p i j:ℕ):
  quickTier h b u a w l e p i j=h.test b u a w l e p i j:=by
 unfold quickTier Tiers.test
 repeat rw [frAtom_eq]
 simp only [fastPlainNode_eq]
 apply Bool.eq_iff_iff.mpr
 simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq, and_assoc]
 have hchk : Tests.check (fun q=>Nat.ble (Nat.mul (Nat.sub (boxMass a w) (boxMass (Nat.sub a b) (Nat.sub w u))) h.z)
   (Nat.add h.cap (rebateSmall a w b u h.z (Nat.add q 3) h.levels))) (Nat.sub u 2) =
   Tests.check (fun q=>decide ((massFast a w-massFast (a-b) (w-u))*h.z ≤
    h.cap+Tiers.rebate a w b u h.z (q+3) h.levels)) (u-2) := by
  congr 1; funext q; apply Bool.eq_iff_iff.mpr
  simp only [Nat.ble_eq, decide_eq_true_eq, boxMass_eq, rebateSmall_eq]; rfl
 rw [hchk]; rfl
private def compactFit(b u c v x y:ℕ)(z:Coupon):=
 frAtom (Nat.div z.w 3) fun i=>
 frAtom (Nat.div (Nat.mul 2 z.w) 3) fun j=>
 quickTier z.fst b u z.a z.w z.l z.block.scale x i j &&
  quickTier z.snd c v z.a z.w z.l z.block.scale y i j &&
  Nat.ble (Nat.add (z.fst.cost z.a z.w b u i j) (z.snd.cost z.a z.w c v i j)) z.c
private theorem compactFit_eq(b u c v x y:ℕ):
  compactFit b u c v x y=fitsOne b u c v x y:=by
 funext z
 unfold compactFit fitsOne
 rw [frAtom_eq, frAtom_eq, quickTier_eq, quickTier_eq]
 apply Bool.eq_iff_iff.mpr
 simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]; rfl
theorem naa0{b u c v x y:ℕ}{zs:List Coupon}
  (h:zs.all (compactFit b u c v x y)=true):
  zs.all (fitsOne b u c v x y)=true:=by
 rw[compactFit_eq] at h
 exact h
end Aster71.Swell
namespace Aster71.Contact
open Swell Biv Tests
private def compactBridge(b u n A U i:ℕ)(y:Bridge):=
 let⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,o⟩:=y
 frAtom (boxMass A U) fun mAU=>
 frAtom (Nat.mul 132023 b) fun b132=>
 frAtom (max i b132) fun mi=>
 frAtom (Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul q r) mAU) (Nat.mul 262144 p)) 1) (Nat.mul 262144 p)) fun slope=>
 decide (0<r∧M≤186∧w≤a∧w-u≤a-b∧a≤l∧U≤A ∧
  (i=131071*b∨b132≤ i)∧mi≤j ∧
  e*(j+178295-131071)+j+131071*(a-b)≤ m*178295 ∧
  Allows b u 0 0 n x∧0<p ∧
  262144*δ+q*(132023*degFast A U)+q*r*(952*b)*mAU ≤
   p*(262144*δ₀)+q*(M*178295*mAU)) &&
  quickTier o b u a w l e x (w/3) (2*w/3) &&
  corner b u a w l m e (δ₀+slope*i) o.cap i 0 &&
  corner b u a w l m e (δ₀+slope*mi) o.cap mi 952 &&
  corner b u a w l m e (δ₀+slope*j) o.cap j 0 &&
  corner b u a w l m e (δ₀+slope*j) o.cap j 952 &&
  twinMeterTest b u a w m e A U M r p q δ
private theorem compactBridge_eq(b u n A U i:ℕ)(y:Bridge):
  compactBridge b u n A U i y=y.test b u n A U i:=by
 cases y
 unfold compactBridge Bridge.test
 repeat rw [frAtom_eq]
 simp only [boxMass_eq, quickTier_eq]; rfl
private def compactBands(b u n A U j:ℕ):ℕ→ List Bridge→Bool
 | i,[]=>decide (j≤ i)
 | i,y::ys=>compactBridge b u n A U i y && compactBands b u n A U j (y.top+1) ys
private theorem compactBands_eq(b u n A U j i:ℕ)(ys:List Bridge):
  compactBands b u n A U j i ys=bridges b u n A U j i ys:=by
 induction ys generalizing i with
 | nil=>rfl
 | cons y ys ih=>simp only[compactBands,bridges,compactBridge_eq,ih]
theorem nab4{b u n A U j i:ℕ}{ys:List Bridge}
  (h:compactBands b u n A U j i ys=true):
  bridges b u n A U j i ys=true:=by
 rw[compactBands_eq] at h
 exact h
end Aster71.Contact
namespace Aster71.Tests
def sameEnd(h:ℕ):ℕ→ℕ→ List (List Window)
 | 0,_=>[]
 | n+1,v=>
  [⟨v%256,h,(v/256)%16384,40*(h-1),(v/8589934592)%549755813888,
   (v/4194304)%64,(v/268435456)%32⟩]::sameEnd h n (v/0x1000000000000000000)
def firstRun(h:ℕ)(xs:List (List Window)):ℕ→ℕ→ List (List Window)
 | 0,_=>xs
 | n+1,i=>[⟨(i+2)/3,h,0,0,0,0,0⟩]::firstRun h xs n (i+1)
end Aster71.Tests
namespace Aster71.Swell
def fundKnots(u w:ℕ):ℕ→ℕ→ List (ℕ×ℕ)
 | 0,_=>[]
 | n+1,v=>(v%524288,((v/524288)%w)*u)::fundKnots u w n (v/(524288*w))
def fundTier(x:ℕ):Tiers:=
 frAtom (Nat.mod x 4) fun r=>
 frAtom (if r=0 then 70368744177664 else if r=1 then 0x400000000000000 else if r=2 then 0x10000000000000000 else 0x400000000000000000) fun c=>
 frAtom (if r=0 then 1 else if r=1 then 256 else if r=2 then 8192 else 131072) fun u=>
 frAtom (Nat.div 0x8000000000000000000000 c) fun f=>
 frAtom (Nat.div 1073741824 u) fun w=>
 frAtom (Nat.div x 64) fun h=>
 frAtom (Nat.div h f) fun hf=>
 ⟨Nat.mul (Nat.mod h f) c,Nat.mul (Nat.mod hf w) u,fundKnots u w (Nat.mod (Nat.div x 4) 16) (Nat.div hf w)⟩
def tp17(x y:ℕ):Tiers×Tiers:=(fundTier x,fundTier y)
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Biv
def ny3J:List Step:=[⟨3331,1898,3571,34,5905262,0xc0b51a8b122⟩,⟨3331,1898,3613,30,7065208,0xd861c0d9b5e⟩,⟨3331,1898,3741,29,8025030,0xf180a316141⟩]
theorem na3H:walk 132023 36 9 4752828 ny3J=true :=Kq
theorem ny8e:Contact.JointCertificate 132023 8 5 0x4e28e2290f0000 28 4 8300000000000000:=walked na3H Kq Kq
theorem ny8f:Contact.JointCertificate 132023 9 5 0x537d202038c000 27 4 7656000000000000:=walked na3H Kq Kq
theorem ny8g:Contact.JointCertificate 132023 12 6 0x2752f82fdb8c000 24 3 0x6b4376cb0f000:=walked na3H Kq Kq
theorem ny8h:Contact.JointCertificate 132023 12 6 0x30d98d59a960000 24 3 0x6651728988000:=walked na3H Kq Kq
theorem ne9K:Contact.JointCertificate 132023 13 6 0x25ecdb1efa30000 23 3 0x6700120554000:=walked na3H Kq Kq
theorem ny8i:Contact.JointCertificate 132023 17 6 0x25bf6196bd10000 19 3 0x4a59e7b5dc000:=walked na3H Kq Kq
end Aster71.Biv
end
noncomputable section
namespace Aster71.Swell
def nyg5:List Coupon:=[⟨200261,91552,482721,0x14820000000000000000,⟨193754,2181,3756725,0x491706c18f52564cd⟩,blank,blank⟩,⟨121367,56096,286678,0x2e00000000000000000,⟨118696,1276,4070553,0xa8dfe529b9cc94c2⟩,blank,blank⟩,⟨134586,71214,300615,0x67f0000000000000000,⟨135694,1460,4440485,0x1667d01d56a2f6102⟩,blank,blank⟩,⟨35000,21733,96832,0xd0000000000000000,⟨36490,385,4931556,0x277e8f195916bd7⟩,blank,blank⟩,⟨35000,22262,69734,0xe3c00000000000000,⟨37375,367,5603707,0x2d7e93f5664bd13⟩,blank,blank⟩,⟨35000,22400,40131,0x130000000000000000,⟨37740,340,6241690,0x31caba486cdadcf⟩,blank,blank⟩]
theorem naM3:ready 25 10 3276775 nyg5=true :=Kq
def nyh9:List (Tiers×Tiers):=[tp17 0x948950211a800887 0xa5095021238008c7,tp17 0x16ae16d342b300004a86 0x2c840006d82,tp17 0x72073e80db0002c7 0x7c073e80e00002c7,tp17 0x8b0d046be08573000005385 0x88d58000077c1,tp17 0x8c4090ec11060000186 0x11580000202,tp17 0x11100000242 0x11420000242]
theorem nyg6:JointPlan 13 5 0x537d202038c000 12 5 7720000000000000:=planned (x:=23462882517) (y:=7685767295) (ready.attach naM3 nyh9) (Aster71.Swell.naa0 Kq) Kq
def nyi0:List (Tiers×Tiers):=[tp17 0x958950211a8008c7 0xa689502124000887,tp17 0x16cc16d342b400004d06 0x2c9c0006ac2,tp17 0x72873e80db000307 0x7d073e80e08002c7,tp17 0x8baa046be0859c000005705 0x890d800007381,tp17 0x8ca090ec110a0000186 0x115e0000202,tp17 0x11120000242 0x11460000202]
theorem nyg7:JointPlan 14 5 0x537d202038c000 11 5 6735000000000000:=planned (x:=23459997739) (y:=6703652073) (ready.attach naM3 nyi0) (Aster71.Swell.naa0 Kq) Kq
def nyi5:List (Tiers×Tiers):=[tp17 0xa089502121000987 0xa089502120800807,tp17 0x6205b4d0b1000187 0x6205b4d0b0800147,tp17 0x79873e80df000307 0x79073e80de800287,tp17 0x94a08d7c11000000186 0x10fa00001c2,tp17 0x931e0487608a10800006385 0x89e9800007581,tp17 0x11360000242 0x11320000202]
theorem nyh1:JointPlan 15 5 0x29ec0998598000 10 5 7925000000000000:=planned (x:=11757112961) (y:=7896536851) (ready.attach naM3 nyi5) (Aster71.Swell.naa0 Kq) Kq
def nyi6:List (Tiers×Tiers):=[tp17 0x9889ef1150800947 0x10889ef10d284f78149800b4b,tp17 0x17561858c337e00050c6 0x28ca1858c20880c2c432bc000640a,tp17 0x1d6e1ee884146000b486 0x31341ee88263e0f7443e1c000e04a,tp17 0x1abd20e26006da90389809f928000047c9 0xe67f0324e0a2f8000008585,tp17 0x6ef7039f80a303000005d05 0xb20f026a60966d000008285,tp17 0x14720000242 0x10b40000242]
theorem nyh2:JointPlan 7 6 0x1e9905eb20c8000 18 4 0xd998bb4334000:=planned (x:=137764297982) (y:=3804875614) (ready.attach naM3 nyi6) (Aster71.Swell.naa0 Kq) Kq
def nyi7:List (Tiers×Tiers):=[tp17 0x228e23c3054060025b06 0x338217d744fb6002c586,tp17 0x152415e98337e0005406 0x1fd80e9b831140006406,tp17 0x1aa21bd144146000bd06 0x25c4128b83c3c000e206,tp17 0x820b043ea09f99000005905 0x1e1f0087d00bb1e016a209d260000074c9,tp17 0x6f04039f80a3080000061c5 0xa6f5026a609239800007905,tp17 0x14720000282 0x10680000242]
theorem nyh3:JointPlan 8 6 0x2342bc236550000 17 4 0xe030c0efe8000:=planned (x:=158759290007) (y:=3922191073) (ready.attach naM3 nyi7) (Aster71.Swell.naa0 Kq) Kq
def nyi8:List (Tiers×Tiers):=[tp17 0x8b08f0c150800a07 0xc405f5d136800a87,tp17 0x153a15e98338c0005746 0x1e240e9b82fbc0005d46,tp17 0x1ab81bd144158000c4c6 0x23d8128b83ab6000d2c6,tp17 0x827e043ea09fcf000005d45 0xc5e302d46098708000072c5,tp17 0x6f67039f80a3320000066c5 0x9df1026a608ed10000070c5,tp17 0x14760000282 0x102a0000202]
theorem nyh4:JointPlan 9 6 0x240400a66918000 16 4 0xe40e48ad6c000:=planned (x:=162154282032) (y:=3991506532) (ready.attach naM3 nyi8) (Aster71.Swell.naa0 Kq) Kq
def nyi9:List (Tiers×Tiers):=[tp17 0x8b88f0c151000a47 0xbe85f5d130000a07,tp17 0x154c15e98339a0005a46 0x1cd60e9b82eb400057c6,tp17 0x1acc1bd144168000cc46 0x225c128b8398c000c606,tp17 0x82e1043ea09ffe000006185 0xbcb702d46094d1800006ac5,tp17 0x6fc073f0146c00001c6 0x97004d4c118600001c6,tp17 0x14780000282 0xff80000202]
theorem nyh5:JointPlan 10 6 0x251a8908df7c000 15 4 0xe40e48ad6c000:=planned (x:=167049274057) (y:=3992821991) (ready.attach naM3 nyi9) (Aster71.Swell.naa0 Kq) Kq
def nyj0:List (Tiers×Tiers):=[tp17 0x1db61dcd4544c002b006 0x2cac13de04a4a0026286,tp17 0x122a1242833a80006006 0x1b000c2c42db20005546,tp17 0x16c4172e8417a000dac6 0x1f880f7443866000bf86,tp17 0x6f38038980a032000006905 0xa9b9025ba09142800006585,tp17 0xa560adec147000001c6 0xae4073f011340000186,tp17 0x147c00002c2 0xfca0000202]
theorem nyh6:JointPlan 11 6 0x25b40334adc8000 14 4 0xe40e48ad6c000:=planned (x:=169744266082) (y:=3994137449) (ready.attach naM3 nyj0) (Aster71.Swell.naa0 Kq) Kq
def nyj1:List (Tiers×Tiers):=[tp17 0xe30ee6a0778773515180094b 0xef869f6154800ac7,tp17 0x22b82485412381242833b200051ca 0x2500103b034640005f86,tp17 0x1db41ee884184000d986 0x33281ee88288e0f7443fde000c50a,tp17 0x1aede0e26006f8b038980a053800005a09 0xf3070324e0a816000007305,tp17 0x7058039f80a398800007545 0xbbae026a609a14800006e85,tp17 0x147e00002c2 0x10f60000202]
theorem nyh7:JointPlan 12 6 0x2752f82fdb8c000 13 4 0x8f049e6414000:=planned (x:=177039258108) (y:=2499452908) (ready.attach naM3 nyj1) (Aster71.Swell.naa0 Kq) Kq
def nyj2:List (Tiers×Tiers):=[tp17 0xe20ee6a0760773515080094b 0xf8069f615b000b07,tp17 0x22922485411fc12428338c000514a 0x264c103b035720006246,tp17 0x2bcc2e5d01694172e8415a000b98a 0x2d24149b0410c000d886,tp17 0x1ace80e26006e560389809fd7800005989 0xfbe40324e0abb7800007645,tp17 0x6f78039f80a339000007505 0x1f21009a980c289026a609cb0800006609,tp17 0x147600002c2 0x11240000202]
theorem nyh8:JointPlan 12 6 0x30d98d59a960000 13 4 0x886c98b760000:=planned (x:=219939258108) (y:=2383452908) (ready.attach naM3 nyj2) (Aster71.Swell.naa0 Kq) Kq
def nyi1:List (Tiers×Tiers):=[tp17 0xcd8d693051847861528009cb 0xe185f5d14e800a47,tp17 0x1f6e20de40c620af4c33ca000564a 0x22da0e9b833760005ac6,tp17 0x1b101bd1441a0000e3c6 0x2f941bd1424300945c3ece000bc0a,tp17 0xd820e2600706071301416000018a 0xeae0649c149800001c6,tp17 0x70ef039f80a3d9800007a45 0xb54a026a6097a8000006785,tp17 0x148200002c2 0x10ca00001c2]
theorem ne9h:JointPlan 13 6 0x25ecdb1efa30000 12 4 0x89556d5c70000:=planned (x:=170734250133) (y:=2400768367) (ready.attach naM3 nyi1) (Aster71.Swell.naa0 Kq) Kq
def nyi2:List (Tiers×Tiers):=[tp17 0x7907735152800c07 0xa904f7811e800847,tp17 0x12781242833da00069c6 0x198a0c2c42c080004986,tp17 0x1716172e841b4000f386 0x1dd80f744367c000a386,tp17 0x70e3038980a0e08000076c5 0x99db025ba08b43800005405,tp17 0xa663056f60a405000007945 0x85378000068c1,tp17 0x14860000302 0xf7800001c2]
theorem nyg8:JointPlan 14 6 0x2625b3094698000 11 4 0xca5cd17668000:=planned (x:=171729242158) (y:=3546083826) (ready.attach naM3 nyi2) (Aster71.Swell.naa0 Kq) Kq
def nyi3:List (Tiers×Tiers):=[tp17 0x8f88f0c154000cc7 0xf288f0c0bd82fae1410007cb,tp17 0x15ea15e9834120006fc6 0x256215e981c90074dc3162000454a,tp17 0x1b741bd1441f40010386 0x2cba1bd1420c00945c3c5000094ca,tp17 0x8642043ea0a1a1000008005 0x1df4a087d00b97b016a209c94000004e49,tp17 0x72c073f014940000246 0xa5c04d4c12380000146,tp17 0x14920000342 0x105e0000182]
theorem nyg9:JointPlan 17 6 0x25bf6196bd10000 8 4 0x63228a47d0000:=planned (x:=169914218234) (y:=1734030202) (ready.attach naM3 nyi3) (Aster71.Swell.naa0 Kq) Kq
def nyi4:List (Tiers×Tiers):=[tp17 0x8e08b1318d000dc7 0x8b03b9a0d3800687,tp17 0x15ae154dc3cc60007a46 0x14f409214207e0003806,tp17 0x1b081b0b84cf000112c6 0x18880b974286000080c6,tp17 0x83f7042060bc69000008205 0x7a3201c4c06750800004405,tp17 0xc337065740bfe50000085c5 0x63210000051c1,tp17 0x17fc0000342 0xb8c0000142]
theorem nyh0:JointPlan 10 7 0x1ca4cd108068000 15 3 0x5987443857000:=planned (x:=128920241650) (y:=1570730524) (ready.attach naM3 nyi4) (Aster71.Swell.naa0 Kq) Kq
end Aster71.Swell
end
noncomputable section
namespace Aster71.Biv
def nyz1:List Step:=[⟨1881,955,1854,19,4349089,879701419824⟩,⟨1516,864,1516,15,4813558,496321802148⟩,⟨1484,845,1524,14,5656120,500740710195⟩,⟨1484,845,1521,12,6742308,553241588540⟩,⟨1484,845,1643,13,7311694,632318249088⟩]
theorem naI5:walk 132023 31 10 4092713 nyz1=true :=Kq
theorem nyz2:Contact.JointCertificate 132023 16 5 0x29ec0998598000 15 5 9650000000000000:=walked naI5 Kq Kq
theorem nyz3:Contact.JointCertificate 132023 17 5 0x29ec0998598000 14 5 9465000000000000:=walked naI5 Kq Kq
theorem nyA0:Contact.JointCertificate 132023 18 5 0x29ec0998598000 13 5 9385000000000000:=walked naI5 Kq Kq
theorem nyA1:Contact.JointCertificate 132023 19 5 0x29ec0998598000 12 5 8915000000000000:=walked naI5 Kq Kq
theorem nyA2:Contact.JointCertificate 132023 20 5 0x29ec0998598000 11 5 0x54f204b0946000:=walked naI5 Kq Kq
theorem nyA3:Contact.JointCertificate 132023 7 6 0x1e9905eb20c8000 24 4 0xd998bb4334000:=walked naI5 Kq Kq
theorem nyA4:Contact.JointCertificate 132023 8 6 0x2342bc236550000 23 4 0xe030c0efe8000:=walked naI5 Kq Kq
theorem nyA5:Contact.JointCertificate 132023 9 6 0x240400a66918000 22 4 0xe40e48ad6c000:=walked naI5 Kq Kq
theorem nyA6:Contact.JointCertificate 132023 10 6 0x251a8908df7c000 21 4 0xe40e48ad6c000:=walked naI5 Kq Kq
theorem nyA7:Contact.JointCertificate 132023 11 6 0x25b40334adc8000 20 4 0xe40e48ad6c000:=walked naI5 Kq Kq
theorem nyz4:Contact.JointCertificate 132023 12 6 0xb8bdb978520000 19 4 0xf0c9e9b44c000:=walked naI5 Kq Kq
theorem nyz5:Contact.JointCertificate 132023 12 6 0x2752f82fdb8c000 19 4 0x8f049e6414000:=walked naI5 Kq Kq
theorem nyz6:Contact.JointCertificate 132023 12 6 0x30d98d59a960000 19 4 0x886c98b760000:=walked naI5 Kq Kq
theorem ne9n:Contact.JointCertificate 132023 13 6 0x25ecdb1efa30000 18 4 0x89556d5c70000:=walked naI5 Kq Kq
theorem nyz7:Contact.JointCertificate 132023 14 6 0x2625b3094698000 17 4 0xca5cd17668000:=walked naI5 Kq Kq
theorem nyz8:Contact.JointCertificate 132023 17 6 0x25bf6196bd10000 14 4 0x63228a47d0000:=walked naI5 Kq Kq
theorem nyz9:Contact.JointCertificate 132023 10 7 0x1ca4cd108068000 21 3 0x5987443857000:=walked naI5 Kq Kq
end Aster71.Biv
end
noncomputable section
namespace Aster71.Swell
section
def ny5p:List Coupon:=[⟨117227,47628,399422,0x1bb0000000000000000,⟨106337,1200,2947514,0x6428bdf0cd5908f8⟩,blank,blank⟩,⟨67873,27578,138126,0x2ea400000000000000,⟨61963,668,3172271,0xba0356055e4bb47⟩,blank,blank⟩,⟨35000,14268,102268,0x38000000000000000,⟨32217,338,3371680,0xd9ed0ff3e1c00a⟩,blank,blank⟩,⟨59951,26237,93667,0x219c00000000000000,⟨56132,595,3564339,0x8b22f82e07a491a⟩,blank,blank⟩,⟨192824,80725,511295,0xd6c0000000000000000,⟨180705,1823,3761667,0x369e905dcdda893c5⟩,blank,blank⟩,⟨35000,16918,92557,0x61000000000000000,⟨33841,360,3965129,94532256429023449⟩,blank,blank⟩,⟨38381,18867,55366,0x7a800000000000000,⟨37428,385,4214042,0x2089d078eda09ff⟩,blank,blank⟩,⟨35000,19952,75037,0x8b800000000000000,⟨35175,367,4535303,0x2004b1f223f20bc⟩,blank,blank⟩,⟨86741,53789,130812,0x19d0000000000000000,⟨89750,924,4963637,0x5f7c4256ec40b91a⟩,blank,blank⟩,⟨35000,20159,35000,0xf0000000000000000,⟨33854,277,5171686,0x23945adf8c9bec6⟩,blank,blank⟩]
theorem naB2:ready 18 11 2359278 ny5p=true :=Kq
def ny5I:List (Tiers×Tiers):=[tp17 0x179c0f810320e0003746 0x14020ceb8275e0003786,tp17 0xbcbc047d00db59000016b05 0x9f5d03bd80b03f800017485,tp17 0x6bbd0252807656800001bc5 0x5b3901ef605d34000001c05,tp17 0xa4b3044520cba68000103c5 0x8b7a038f00a515800011605,tp17 0x249c1a47052be001a206 0x1f0e15e5c415a001acc6,tp17 0x9720842c110800000c6 0x7d206e240d9000000c6,tp17 0x70de0312209119000003ac5 0x146100a3c406008028f0075d8000003809,tp17 0x7b58033f409c53800003e45 0x6a4b02b4c07d95000004c05,tp17 0x133411824335e0002c06 0x10780e97429c00003946,tp17 0x132e0000182 0xf9c00001c2]
theorem ny5q:JointPlan 3 6 0x324e71ea050000 15 5 8475000000000000:=planned (x:=14133108786) (y:=8430564797) (ready.attach naB2 ny5I) (Aster71.Swell.naa0 Kq) Kq
def ny5J:List (Tiers×Tiers):=[tp17 0x17e40f81032540003986 0x1cb419d7013dc0ceb8274a0002eca,tp17 0xbe82047d00dc16000017985 0x9e6c03bd80b00a8000169c5,tp17 0x6cf102528076ec800001cc5 0x5a9701ef605d0d800001b45,tp17 0xa60088a419860000446 0xe5e0e3c008ae071e014a000003ca,tp17 0x25001a470531e001b386 0x1ed815e5c41400019fc6,tp17 0x9880842c111a00000c6 0x7ca06e240d8a00000c6,tp17 0x71ab031220916f800003dc5 0x145880a3c405f95028f0075c1000003649,tp17 0x7c66033f409cd88000041c5 0x69ae02b4c07d74800004945,tp17 0x135211824337c0002ec6 0x10640e97429b80003706,tp17 0x133800001c2 0xf9a00001c2]
theorem ny5r:JointPlan 4 6 0x324e71ea050000 14 5 8090000000000000:=planned (x:=14131864870) (y:=8048738053) (ready.attach naB2 ny5J) (Aster71.Swell.naa0 Kq) Kq
def ny5T:List (Tiers×Tiers):=[tp17 0x182a0f810329a0003bc6 0x1c4419d7013340ceb826fa0002cca,tp17 0xc045047d00dcd4000018805 0x9a4703bd80af24000015bc5,tp17 0x6e220252807783000001e05 0x57ca01ef605c65800001a05,tp17 0xa76088a419980000486 0xe420e3c0087e071e0148c000038a,tp17 0x25621a4705380001c546 0x1df015e5c40d80018ec6,tp17 0x7620581c112e00000c6 0x6000496c0d7800000c6,tp17 0x727703122091c6800004085 0x1436c0a3c405dbe028f007564000003409,tp17 0x7d72033f409d5d800004585 0x674d02b4c07cf8000004605,tp17 0x137211824339a0003186 0x101e0e974299c00034c6,tp17 0x134200001c2 0xf9000001c2]
theorem ny5A:JointPlan 5 6 0x324e71ea050000 13 5 8345000000000000:=planned (x:=14130620954) (y:=8306911309) (ready.attach naB2 ny5T) (Aster71.Swell.naa0 Kq) Kq
def ny5U:List (Tiers×Tiers):=[tp17 0x1a38129ac32e20003c46 0x14d40f810270200030c6,tp17 0xc204047d00dd92800019685 0x9aac03bd80af39800015245,tp17 0x784102c960781a000001e05 0x5fe60252805c75800001885,tp17 0xa8a088a419a800004c6 0xe440e3c00882071e0148c000038a,tp17 0x25c41a47053e2001d746 0x1e0615e5c40e000183c6,tp17 0x774802c0e089f4800003005 0x6011024b606bc0000002985,tp17 0x7342031220921d800004345 0x1438e0a3c405ddc028f00756a000003249,tp17 0x7e7c033f409de3000004945 0x15af60ad300676602b4c07cfd800003889,tp17 0x13921182433b80003486 0x10200e974299c0003286,tp17 0x134c00001c2 0xf900000182]
theorem ny5B:JointPlan 6 6 0x324e71ea050000 12 5 7620000000000000:=planned (x:=14129377037) (y:=7585084564) (ready.attach naB2 ny5U) (Aster71.Swell.naa0 Kq) Kq
def ny5V:List (Tiers×Tiers):=[tp17 0x1a78129ac33280003e86 0x14500f81026bc0002ec6,tp17 0xc3c1047d00de5280001a545 0x971e03bd80ae77000014505,tp17 0x795602c96078b2800001f45 0x5db20252805be7800001785,tp17 0xa9e088a419b800004c6 0xe2c0e3c00858071e0147c000034a,tp17 0x990691c1518007c7 0xb70af2e0750579710280050b,tp17 0x787202c0e08a89000003245 0x5db8024b606b3e8000027c5,tp17 0x740c0312209275000004645 0x141c20a3c405c48028f00751b000003009,tp17 0x7f85033f409e69800004cc5 0x158900ad300655702b4c07c938000035c9,tp17 0x13b01182433d80003746 0xfe20e97429860003006,tp17 0x135600001c2 0xf880000182]
theorem ny5C:JointPlan 7 6 0x324e71ea050000 11 5 7695000000000000:=planned (x:=14127173528) (y:=7663257820) (ready.attach naB2 ny5V) (Aster71.Swell.naa0 Kq) Kq
def ny5W:List (Tiers×Tiers):=[tp17 0x1688174182bfe0003146 0x199a1361428500003206,tp17 0xcd60d77419500000586 0xd380b38816600000546,tp17 0x6b5d037bc06942000001945 0x760602e7205f2b000001905,tp17 0xc200ccf818020000446 0xbd60aad014de0000406,tp17 0x9789daa129800647 0xa28836310a800607,tp17 0x7e050421607c64800002945 0x6e20800003781,tp17 0x8ae8049b2089f8800003dc5 0x83fd03d6a076dc800003905,tp17 0x6428033f40923d800004405 0x705c02b4c07ede0000042c5,tp17 0x18b81a43831240003186 0x16e415e302a080002f06,tp17 0x126800001c2 0xfb40000182]
theorem ny5D:JointPlan 7 6 0x1e9905eb20c8000 11 5 4785000000000000:=planned (x:=137767173528) (y:=4753257820) (ready.attach naB2 ny5W) (Aster71.Swell.naa0 Kq) Kq
def ny5X:List (Tiers×Tiers):=[tp17 0x184a174182d8e00035c6 0x17601361426f60002d86,tp17 0xd760d77419dc0000606 0xc5e0b38815e40000506,tp17 0x729b037bc06ca3800001b45 0x6c9e02e7205c5f800001705,tp17 0xc8a0ccf818660000486 0xb3e0aad0148a00003c6,tp17 0xa089daa1328006c7 0x9688363103800587,tp17 0x847a0421607f92800002c45 0x6ba2800003481,tp17 0x8ede049b208beb000004185 0x7e6003d6a07557800003585,tp17 0x6b3c033f40950c000004945 0x66ce02b4c07cde800003e05,tp17 0x195e1a43831c600034c6 0x161215e3029960002c06,tp17 0x12a000001c2 0xf8e0000182]
theorem ny5E:JointPlan 8 6 0xb8bdb978520000 10 5 6435000000000000:=planned (x:=51961664756) (y:=6406431076) (ready.attach naB2 ny5X) (Aster71.Swell.naa0 Kq) Kq
def ny5Y:List (Tiers×Tiers):=[tp17 0x1686174182bfc00032c6 0x18d01361427d40002f86,tp17 0xcd60d774194e00005c6 0xcea0b38816340000506,tp17 0x6b54037bc0693e000001a05 0x72ac02e7205e280000017c5,tp17 0xc1e0ccf818020000446 0xb9e0aad014be00003c6,tp17 0x9789daa129800687 0x9e083631080005c7,tp17 0x7e060421607c65000002a85 0x6d33800003541,tp17 0x8ae9049b2089f8800004005 0x81ea03d6a0764b800003685,tp17 0x939b04df0092410000044c5 0x8d17040f207e1c800003c85,tp17 0x18ba1a438312400033c6 0x169415e3029dc0002cc6,tp17 0x126800001c2 0xfa60000182]
theorem ny5F:JointPlan 8 6 0x2342bc236550000 10 5 4930000000000000:=planned (x:=158761664756) (y:=4901431076) (ready.attach naB2 ny5Y) (Aster71.Swell.naa0 Kq) Kq
def ny5Z:List (Tiers×Tiers):=[tp17 0x14ae0f8102f6e0003d46 0x12a00ceb826b40002d46,tp17 0xe260d7741a840000646 0xc340b38815cc00004c6,tp17 0x5f4102528070b0000001f05 0x554e01ef605bd48000016c5,tp17 0x981c044520c6d2000013245 0x84fa038f00a3c400000e1c5,tp17 0x830691c13d000787 0x7485797102000587,tp17 0x8ca0842c106e00000c6 0x78606e240d6600000c6,tp17 0x69d60312208e3c000004805 0x1415a0a3c405bec028f007509800002c89,tp17 0x731b033f409870000004f05 0x64bf02b4c07c75000003ac5,tp17 0x124e11824328a0003a86 0xfce0e974297e0002bc6,tp17 0x12e20000202 0xf860000182]
theorem ny5G:JointPlan 9 6 0x753d533d968000 9 5 6375000000000000:=planned (x:=32956155984) (y:=6349604332) (ready.attach naB2 ny5Z) (Aster71.Swell.naa0 Kq) Kq
def ny50:List (Tiers×Tiers):=[tp17 0x169e174182c100003446 0x181c1361427660002d06,tp17 0xcde0d77419560000606 0xca60b388160c00004c6,tp17 0x6bb2037bc06967800001ac5 0x6fb402e7205d468000016c5,tp17 0xc240ccf818080000486 0xb6e0aad014a40000386,tp17 0x9809daa12a000687 0x9a08363106000587,tp17 0x7e5c0421607c8f800002c05 0x6c65800003341,tp17 0x8b1e049b208a13000004245 0x801803d6a075cd800003405,tp17 0x93ed04df009269000004785 0x8aaf040f207d73800003985,tp17 0x18c41a438312e0003606 0x164e15e3029b60002a86,tp17 0x126c00001c2 0xf9a0000182]
theorem ny5H:JointPlan 9 6 0x240400a66918000 9 5 5015000000000000:=planned (x:=162156155984) (y:=4989604332) (ready.attach naB2 ny50) (Aster71.Swell.naa0 Kq) Kq
def ny5K:List (Tiers×Tiers):=[tp17 0x18ea174182e2600039c6 0x16aa13614268c00029c6,tp17 0xdb00d7741a120000646 0xc1a0b38815be0000486,tp17 0x7533037bc06dec800001d45 0x699b02e7205b82800001505,tp17 0xcb20ccf8188c00004c6 0xb0e0aad014700000386,tp17 0xa389daa135800747 0x9288363101800547,tp17 0x872a04216080da000003005 0x6ad3800003101,tp17 0x9079049b208cb3000004685 0x7c8503d6a074d9800003145,tp17 0x6e11033f40963b800005085 0x636c02b4c07c320000037c5,tp17 0x19a61a438320c00039c6 0x15ca15e30297000027c6,tp17 0x12b80000202 0xf820000142]
theorem ny5s:JointPlan 10 6 0xb8bdb978520000 8 5 6020000000000000:=planned (x:=51950647212) (y:=5997777588) (ready.attach naB2 ny5K) (Aster71.Swell.naa0 Kq) Kq
def ny5L:List (Tiers×Tiers):=[tp17 0x16b0174182c2000035c6 0x177e1361427080002b06,tp17 0xce40d774195c0000606 0xc6a0b38815ea00004c6,tp17 0x6c01037bc0698b800001b85 0x6d1d02e7205c84800001585,tp17 0xc2a0ccf8180c0000486 0xb440aad0148e0000386,tp17 0x9889daa12a8006c7 0x9708363104000547,tp17 0x7ea60421607cb4000002d85 0x6bb3800003141,tp17 0x8b4c049b208a29800004485 0x7e8303d6a075610000031c5,tp17 0x943304df00928c000004a85 0x8895040f207ce1000003645,tp17 0x18cc1a43831360003846 0x161215e3029940002846,tp17 0x126e0000202 0xf8e0000182]
theorem ny5t:JointPlan 10 6 0x251a8908df7c000 8 5 5015000000000000:=planned (x:=167050647212) (y:=4992777588) (ready.attach naB2 ny5L) (Aster71.Swell.naa0 Kq) Kq
def ny5M:List (Tiers×Tiers):=[tp17 0x1938174182e720003bc6 0x164013614264e0002806,tp17 0xdcc0d7741a2e0000686 0xbf40b38815aa0000446,tp17 0x767b037bc06e93000001e85 0x67e002e7205b05000001445,tp17 0xcc60ccf818a00000506 0xaf20aad014600000346,tp17 0x7c0691c1378007c7 0x7005797100000507,tp17 0x8887042160817f8000031c5 0x6a5e800002f01,tp17 0x66dc0312208d17800004c05 0x13ea00a3c40597d028f007492800002889,tp17 0x6f76033f4096d4000005405 0x617902b4c07bd10000034c5,tp17 0x11e811824322e0003f06 0xf6c0e974295a0002706,tp17 0x12c40000202 0xf7a0000142]
theorem ny5u:JointPlan 11 6 0xb8bdb978520000 7 5 5825000000000000:=planned (x:=51945138439) (y:=5805950844) (ready.attach naB2 ny5M) (Aster71.Swell.naa0 Kq) Kq
def ny5N:List (Tiers×Tiers):=[tp17 0x16c6174182c320003746 0x16de1361426aa00028c6,tp17 0xcec0d77419620000646 0xc2e0b38815ca0000486,tp17 0x6c5b037bc069b4000001c45 0x6a7902e7205bc2000001485,tp17 0xc2e0ccf8181000004c6 0xb1a0aad014760000346,tp17 0x9889daa12b000707 0x9388363102000507,tp17 0x7f00842c0f9c00000c6 0xd6200000c2,tp17 0x8b7f049b208a430000046c5 0x7cea03d6a074f4000002f85,tp17 0x948204df0092b2800004d45 0x8674040f207c4e800003385,tp17 0x18d41a438313e0003ac6 0x15d415e3029740002606,tp17 0x12720000202 0xf840000142]
theorem ny5v:JointPlan 11 6 0x25b40334adc8000 7 5 5015000000000000:=planned (x:=169745138439) (y:=4995950844) (ready.attach naB2 ny5N) (Aster71.Swell.naa0 Kq) Kq
def ny5O:List (Tiers×Tiers):=[tp17 0x1986174182ec00003e06 0x160613614262e0002686,tp17 0xde80d7741a4800006c6 0xbde0b388159e0000446,tp17 0x5ba60252806f3a800002105 0x506f01ef605ac0800001405,tp17 0xcd80ccf818b20000506 0xae20aad014580000346,tp17 0x7e8691c139000807 0x6e857970ff800507,tp17 0x89e904216082258000033c5 0x6a19000002d41,tp17 0x67e60312208d7c800004f05 0x13da60a3c40589a028f0074678000026c9,tp17 0x70d7033f40976d8000057c5 0x603902b4c07b93800003205,tp17 0x121011824325200041c6 0xf460e974294c00024c6,tp17 0x12ce0000202 0xf760000142]
theorem ny5w:JointPlan 12 6 0xb8bdb978520000 6 5 5295000000000000:=planned (x:=51939629667) (y:=5279124100) (ready.attach naB2 ny5O) (Aster71.Swell.naa0 Kq) Kq
def ny5P:List (Tiers×Tiers):=[tp17 0x16d4174182c3e00038c6 0x186c1361427980002986,tp17 0xcf20d77419660000686 0xcc40b388161e0000486,tp17 0x6c91037bc069cc800001d05 0x710702e7205dab8000014c5,tp17 0xc320ccf818140000506 0xb800aad014ae0000346,tp17 0x9909daa12b000747 0x9c08363106800507,tp17 0x7f2d0421607cf6800003085 0x6c94800002e81,tp17 0x8b9f049b208a53000004905 0x807903d6a075e8000002e85,tp17 0x6599033f4092cb0000053c5 0x69ca02b4c07d7b000003405,tp17 0x18da1a43831440003d06 0x164c15e3029b40002486,tp17 0x12740000202 0xf9a0000142]
theorem ny5x:JointPlan 12 6 0x2752f82fdb8c000 6 5 0xb2c5c5fd19000:=planned (x:=177039629667) (y:=3129124100) (ready.attach naB2 ny5P) (Aster71.Swell.naa0 Kq) Kq
def ny5Q:List (Tiers×Tiers):=[tp17 0x1698174182c0c0003886 0x18b21361427c200029c6,tp17 0xcdc0d77419540000686 0xcde0b388162e0000486,tp17 0x6b9f037bc0695f000001d05 0x722d02e7205e03800001505,tp17 0xc240ccf818080000506 0xb920aad014b80000346,tp17 0x9809daa12a000747 0x9d08363107800507,tp17 0x7e590421607c8d800003085 0x6cdf800002e81,tp17 0x8b1d049b208a12800004905 0x812203d6a07615800002e85,tp17 0x64a4033f40926d000005345 0x6ae102b4c07db5000003445,tp17 0x18c41a43831300003cc6 0x166415e3029c00002486,tp17 0x126c0000202 0xf9e0000142]
theorem ny5y:JointPlan 12 6 0x30d98d59a960000 6 5 0xaa87bee538000:=planned (x:=219939629667) (y:=2984124100) (ready.attach naB2 ny5Q) (Aster71.Swell.naa0 Kq) Kq
def ny5R:List (Tiers×Tiers):=[tp17 0x16f8174182c5e0003a86 0x17a81361427220002746,tp17 0xcfe0d77419720000686 0xc7a0b38815f40000446,tp17 0x6d29037bc06a11800001e05 0x6dc502e7205cb68000013c5,tp17 0xc3a0ccf8181c0000506 0xb4a0aad014900000306,tp17 0x9989daa12b800787 0x97883631040004c7,tp17 0x7fb60421607d3b000003245 0x6bae000002c41,tp17 0x8bf5049b208a7d000004b85 0x7e6c03d6a0755b000002c05,tp17 0x663b033f40930a000005705 0x661402b4c07cba000003085,tp17 0x18ea1a43831540003f46 0x15fa15e3029880002246,tp17 0x12780000202 0xf8c0000142]
theorem ne9G:JointPlan 13 6 0x25ecdb1efa30000 5 5 0xabaac8b38c000:=planned (x:=170734120895) (y:=3006980030) (ready.attach naB2 ny5R) (Aster71.Swell.naa0 Kq) Kq
def ny5S:List (Tiers×Tiers):=[tp17 0x2376242d0137c1216834420003dca 0x21520dc802e060003106,tp17 0x122e12da00752064881ddc000070a 0xe12072e8166e0000486,tp17 0x1523e0ad6405b9a02b5807cd3800001f89 0x94be02106069da800001805,tp17 0x2241c11ef4068f002fd20e1ef000014849 0xbb7a036a809ea480000c2c5,tp17 0x3b923d5081fee1ea84580c001e58a 0x31aa175b8487e0016246,tp17 0x7aaa03dac0930a800003c45 0x95000233e0749b800002445,tp17 0x188ce0ce5804926022640a224000004dc9 0x7d0e0274e06f6d000002cc5,tp17 0x1a2dc0da3804f550245e0ac51800005489 0x952c0299007f1c800003585,tp17 0x22ee24c4c0cac0c41839b60003f4a 0x14be0e01c274e0002406,tp17 0x159c0000282 0xe760000142]
theorem ny5z:JointPlan 10 7 0x1ca4cd108068000 8 4 0x775f05a074000:=planned (x:=128924696902) (y:=2089822498) (ready.attach naB2 ny5S) (Aster71.Swell.naa0 Kq) Kq
end
section
def ny6F:List Coupon:=[⟨108387,42102,277254,0x13a6c00000000000000,⟨97900,1047,3055145,0x43fdd9e57422bb18⟩,blank,blank⟩,⟨69221,27461,199154,0x359000000000000000,⟨63257,661,3288224,0xc3089c3b78267ad⟩,blank,blank⟩,⟨191786,81276,464050,0xe6f0000000000000000,⟨178238,1869,3505681,0x34e421d93da863543⟩,blank,blank⟩,⟨35000,15070,97932,0x47078c00000000000,⟨32864,338,3712832,0xff71ece1f80371⟩,blank,blank⟩,⟨121600,56353,201248,0x2c80000000000000000,⟨116384,1208,3935503,0xae82ad4e2ed6da25⟩,blank,blank⟩,⟨127757,61317,268347,0x3e80000000000000000,⟨124158,1271,4193451,0xed022fc1707c1502⟩,blank,blank⟩,⟨35491,17643,98036,0x7bc00000000000000,⟨34897,348,4459249,0x1930652d35ebd26⟩,blank,blank⟩,⟨129258,75335,269564,0x7af0000000000000000,⟨131808,1341,4842025,0x19747af67b0b14458⟩,blank,blank⟩,⟨135871,86773,311442,0xbec0000000000000000,⟨143211,1422,5383358,0x28793cf8ae8d3f6fa⟩,blank,blank⟩,⟨35000,17809,74505,0xb0000000000000000,⟨34878,292,5528354,0x1ca2b97280a6e85⟩,blank,blank⟩]
theorem nau7:ready 20 11 2621420 ny6F=true :=Kq
def ny61:List (Tiers×Tiers):=[tp17 0x1846148ec2b120002106 0x14c611218228200022c6,tp17 0xd1208f041c840000646 0xb7c0773016ac00006c6,tp17 0x8f869d4148800687 0x7e05830108000747,tp17 0x6dad0273e07bd5800001f85 0x60f1020b406294000002345,tp17 0x7586e100db800147 0x6405bb80b2800187,tp17 0x18e213f5c3c9c0006e86 0x15f410a2030e60008406,tp17 0xa030044ea08f42800002f45 0x7209800004b41,tp17 0x9f09323127000307 0x8507a9d0ee000407,tp17 0x85070fc1548004c7 0x7585e271130006c7,tp17 0x11de0000142 0xe3a0000142]
theorem ny6G:JointPlan 3 6 0x324e71ea050000 17 5 8475000000000000:=planned (x:=14131751787) (y:=8423641329) (ready.attach nau7 ny61) (Aster71.Swell.naa0 Kq) Kq
def ny62:List (Tiers×Tiers):=[tp17 0x187c148ec2b420002246 0x14b61121822780002206,tp17 0xd3608f041ca80000686 0xb6e0773016a60000686,tp17 0x90869d414a000707 0x7d85830107800747,tp17 0x6ede0273e07c6b800002105 0x607e020b406279000002245,tp17 0x1d801b84036ee00051c6 0x18de16ee02c820005786,tp17 0x191c13f5c3cd200073c6 0x15de10a2030dc0008006,tp17 0xa1a9044ea08fea800003185 0x71ec000004941,tp17 0xa009323127800347 0x8487a9d0ee0003c7,tp17 0x86070fc156000507 0x7505e27112800687,tp17 0x11f20000142 0xe360000142]
theorem ny6H:JointPlan 4 6 0x324e71ea050000 16 5 8090000000000000:=planned (x:=14130507870) (y:=8041814585) (ready.attach nau7 ny62) (Aster71.Swell.naa0 Kq) Kq
def ny7d:List (Tiers×Tiers):=[tp17 0x18b2148ec2b720002386 0x145211218223e00020c6,tp17 0xd5c08f041ccc00006c6 0xb1607730167a0000646,tp17 0x92069d414b800747 0x7a058301060006c7,tp17 0x700c0273e07d02000002245 0x5db9020b4061d18000020c5,tp17 0x1da81b84037140005506 0x189016ee02c560005486,tp17 0x195613f5c3d080007946 0x155810a2030a20007b06,tp17 0xa324044ea09093800003405 0x71448000046c1,tp17 0xa109323128800387 0x8307a9d0ed0003c7,tp17 0x87870fc157000587 0x7285e27111800647,tp17 0x12040000142 0xe240000142]
theorem ny6R:JointPlan 5 6 0x324e71ea050000 15 5 8345000000000000:=planned (x:=14129263954) (y:=8299987841) (ready.attach nau7 ny7d) (Aster71.Swell.naa0 Kq) Kq
def ny7g:List (Tiers×Tiers):=[tp17 0x18ea148ec2ba200024c6 0x146811218224a0002006,tp17 0xd8008f041cf00000706 0xb2a0773016840000606,tp17 0x93869d414c800787 0x7b058301068006c7,tp17 0x71370273e07d998000023c5 0x5e4d020b4061f4800002005,tp17 0x1dd21b840373a0005886 0x189e16ee02c5e0005206,tp17 0x198e13f5c3d3e0007e86 0x157210a2030ae0007746,tp17 0xa4a3044ea0913d800003645 0x7163800004501,tp17 0xa209323129800387 0x8387a9d0ed000387,tp17 0x89070fc1588005c7 0x7305e27111800607,tp17 0x12180000142 0xe260000142]
theorem ny6U:JointPlan 6 6 0x324e71ea050000 14 5 7620000000000000:=planned (x:=14128020038) (y:=7578161097) (ready.attach nau7 ny7g) (Aster71.Swell.naa0 Kq) Kq
def ny7h:List (Tiers×Tiers):=[tp17 0x1920148ec2bd20002606 0x141411218221a0001ec6,tp17 0xda408f041d140000746 0xae00773016620000606,tp17 0x95069d414e0007c7 0x7805830105000687,tp17 0x72610273e07e32000002545 0x5bfb020b40616a800001ec5,tp17 0x16ae1258037600005f46 0x127e0f4942c3a00052c6,tp17 0x19c813f5c3d740008406 0x150010a20307e0007286,tp17 0xa625044ea091e88000038c5 0x70d90000042c1,tp17 0xa30932312a8003c7 0x8207a9d0ec800387,tp17 0x8a870fc159800607 0x7105e271108005c7,tp17 0x122a0000182 0xe180000142]
theorem ny6V:JointPlan 7 6 0x324e71ea050000 13 5 7695000000000000:=planned (x:=14125816529) (y:=7656334353) (ready.attach nau7 ny7h) (Aster71.Swell.naa0 Kq) Kq
def ny7i:List (Tiers×Tiers):=[tp17 0x13c4148ec26c40001f86 0x236c0002c82,tp17 0xcee0d688195400005c6 0xee00b2c817500000606,tp17 0x9809ebe12b000647 0xa60844910e000687,tp17 0x710075bc0de20000086 0x7e80621c0ca40000086,tp17 0x1a061b84033940005246 0x1a1216ee02d2e00052c6,tp17 0x72077c20e10001c7 0x76063cc0c7000207,tp17 0x81db0000048c1 0x8dda0396e07470800003305,tp17 0x8b89323114800347 0x8a87a9d0f1800387,tp17 0xa10a97a13e800547 0x9f88d3b1170005c7,tp17 0x105e0000142 0xe7c0000142]
theorem ny6W:JointPlan 7 6 0x1e9905eb20c8000 13 5 4785000000000000:=planned (x:=137765816529) (y:=4746334353) (ready.attach nau7 ny7i) (Aster71.Swell.naa0 Kq) Kq
def ny7j:List (Tiers×Tiers):=[tp17 0x1504148ec27e000021c6 0x22540002a02,tp17 0xdd20d6881a260000646 0xd9c0b2c8168a0000586,tp17 0xa009ebe1330006c7 0x9988449106800607,tp17 0x77e075bc0e4e0000086 0x7460621c0c420000086,tp17 0x6c06e100d2000187 0x6305bb80b2000147,tp17 0x76877c20e6000207 0x6e863cc0c30001c7,tp17 0x8576000004d01 0x839a0396e07170800002ec5,tp17 0x9109323119800387 0x8387a9d0ed000347,tp17 0xa70a97a144800587 0x9708d3b111800547,tp17 0x10c60000142 0xe280000142]
theorem ny6X:JointPlan 8 6 0xb8bdb978520000 12 5 6435000000000000:=planned (x:=51960307757) (y:=6399507609) (ready.attach nau7 ny7j) (Aster71.Swell.naa0 Kq) Kq
def ny7k:List (Tiers×Tiers):=[tp17 0x13c2148ec26c20002046 0x23100002b02,tp17 0xceba06b440ca93800016d05 0xb87500001ea81,tp17 0x9809ebe12b000687 0xa18844910b800647,tp17 0x70ec4603ade06f0c2f800001e4a284 0x640e900000028bd640,tp17 0x6886e100ce800187 0x6685bb80b4000147,tp17 0x72077c20e1000207 0x73863cc0c60001c7,tp17 0x81dc000004b01 0x8a700396e0736c800003085,tp17 0x8b89323114800387 0x8807a9d0f0000347,tp17 0xa10a97a13e800587 0x9c88d3b115000587,tp17 0x105e0000142 0xe600000142]
theorem ny6Y:JointPlan 8 6 0x2342bc236550000 12 5 4930000000000000:=planned (x:=158760307757) (y:=4894507609) (ready.attach nau7 ny7k) (Aster71.Swell.naa0 Kq) Kq
def ny7l:List (Tiers×Tiers):=[tp17 0x1662148ec29300002486 0x222600028c2,tp17 0xeca0d6881b2000006c6 0xd640b2c8166a0000546,tp17 0x80869d413c000787 0x7885830105800607,tp17 0x802f03ade07669800002285 0x72980310e06186800001bc5,tp17 0x7006e100d6000187 0x6205bb80b1000147,tp17 0x16da13f5c3ad40008486 0x151210a2030860006b46,tp17 0x944c044ea089d2000003785 0x70ec800003ec1,tp17 0x978932311f8003c7 0x8207a9d0ec800347,tp17 0xaf8a97a14c800607 0x9588d3b111000507,tp17 0x11440000182 0xe1a0000102]
theorem ny6Z:JointPlan 9 6 0x753d533d968000 11 5 6375000000000000:=planned (x:=32954798984) (y:=6342680865) (ready.attach nau7 ny7l) (Aster71.Swell.naa0 Kq) Kq
def ny7m:List (Tiers×Tiers):=[tp17 0x13d2148ec26d00002146 0x22c00002982,tp17 0xcf6f06b440cae3800017805 0xb6b580001d9c1,tp17 0x9889ebe12b8006c7 0x9e08449109800607,tp17 0x714703ade06f37000001f85 0x6331800002781,tp17 0x6886e100ce800187 0x6505bb80b3000147,tp17 0x72077c20e1800207 0x71063cc0c48001c7,tp17 0x820c800004d41 0x87760396e0728d800002e05,tp17 0x8c09323114800387 0x8607a9d0ee800347,tp17 0xa10a97a13e8005c7 0x9a08d3b113800507,tp17 0x10640000142 0xe480000102]
theorem ny60:JointPlan 9 6 0x240400a66918000 11 5 5015000000000000:=planned (x:=162154798984) (y:=4982680865) (ready.attach nau7 ny7m) (Aster71.Swell.naa0 Kq) Kq
def ny63:List (Tiers×Tiers):=[tp17 0x1576148ec284a0002446 0x221200027c2,tp17 0xe220d6881a760000686 0xd4a0b2c8165a0000546,tp17 0xa309ebe136000747 0x96884491048005c7,tp17 0x7a5903ade073b2800002245 0x71c10310e06148800001ac5,tp17 0x6d06e100d3800187 0x6185bb80b1000147,tp17 0x1e1c1df0839e40008046 0x1b1218f30307000062c6,tp17 0x8e1e044ea086ee000003785 0x70aa800003cc1,tp17 0x930932311b8003c7 0x8187a9d0ec000307,tp17 0xaa0a97a147800647 0x9488d3b1108004c7,tp17 0x10f00000182 0xe120000102]
theorem ny6I:JointPlan 10 6 0xb8bdb978520000 10 5 6020000000000000:=planned (x:=51949290212) (y:=5990854121) (ready.attach nau7 ny63) (Aster71.Swell.naa0 Kq) Kq
def ny64:List (Tiers×Tiers):=[tp17 0x13de148ec26da0002206 0x22800002842,tp17 0xd00a06b440cb278000182c5 0xb54080001ca41,tp17 0x9889ebe12c0006c7 0x9b884491078005c7,tp17 0x719403ade06f5b000002045 0x6278800002601,tp17 0x6886e100cf000187 0x6385bb80b2000147,tp17 0x72877c20e1800207 0x6f863cc0c38001c7,tp17 0x8236800004fc1 0x84ef0396e071d2800002c05,tp17 0x8c093231150003c7 0x8407a9d0ed800307,tp17 0xa18a97a13f000607 0x9808d3b1128004c7,tp17 0x10680000182 0xe320000102]
theorem ny6J:JointPlan 10 6 0x251a8908df7c000 10 5 5015000000000000:=planned (x:=167049290212) (y:=4985854121) (ready.attach nau7 ny64) (Aster71.Swell.naa0 Kq) Kq
def ny65:List (Tiers×Tiers):=[tp17 0x15ae148ec287e0002586 0x21ea0002682,tp17 0xe4a0d6881a9c00006c6 0xd1a0b2c816400000506,tp17 0xa489ebe137800787 0x9488449103800587,tp17 0x7bbf03ade0745a000002385 0x70410310e060da8000019c5,tp17 0x1b681b84034f40006106 0x181416ee02c1200044c6,tp17 0x79877c20e8800247 0x6b863cc0c1800187,tp17 0x8fb0044ea087ab8000039c5 0x7039800003a81,tp17 0x940932311c800407 0x8007a9d0eb8002c7,tp17 0xab8a97a149000687 0x9388d3b10f800487,tp17 0x11060000182 0xe060000102]
theorem ny6K:JointPlan 11 6 0xb8bdb978520000 9 5 5825000000000000:=planned (x:=51943781440) (y:=5799027377) (ready.attach nau7 ny65) (Aster71.Swell.naa0 Kq) Kq
def ny66:List (Tiers×Tiers):=[tp17 0x13ee148ec26e80002306 0x223e0002702,tp17 0xd0c0d68819700000646 0x167a0000702,tp17 0x9909ebe12c000707 0x9888449106000587,tp17 0x71eb03ade06f84800002145 0x61be8000024c1,tp17 0x6906e100cf000187 0x6205bb80b1800147,tp17 0x72877c20e2000207 0x6d863cc0c28001c7,tp17 0x8265800005201 0x825e0396e071168000029c5,tp17 0x8c89323115000407 0x8287a9d0ec800307,tp17 0xa20a97a13f800647 0x9588d3b111000487,tp17 0x106e0000182 0xe1e0000102]
theorem ny6L:JointPlan 11 6 0x25b40334adc8000 9 5 5015000000000000:=planned (x:=169743781440) (y:=4989027377) (ready.attach nau7 ny66) (Aster71.Swell.naa0 Kq) Kq
def ny67:List (Tiers×Tiers):=[tp17 0x15e6148ec28b40002686 0x21e00002582,tp17 0xe720d6881ac60000706 0xd0c0b2c8163800004c6,tp17 0xa609ebe1390007c7 0x9408449103800547,tp17 0x7d2803ade075020000024c5 0x6fc30310e060b7000001905,tp17 0x1b961b84035200006446 0x180016ee02c080004246,tp17 0x164a13f5c3a5e0009046 0x145e10a20303a0005e86,tp17 0x9148044ea0886a000003c05 0x7010000003881,tp17 0x958932311e000447 0x7f87a9d0eb0002c7,tp17 0xad0a97a14a0006c7 0x9288d3b10f000447,tp17 0x111c0000182 0xe020000102]
theorem ny6M:JointPlan 12 6 0xb8bdb978520000 8 5 5295000000000000:=planned (x:=51938272667) (y:=5272200633) (ready.attach nau7 ny67) (Aster71.Swell.naa0 Kq) Kq
def ny68:List (Tiers×Tiers):=[tp17 0x13f6148ec26f00002406 0x23360002702,tp17 0xd12106b440cba3800019885 0xb94000001bc01,tp17 0x9989ebe12c800747 0xa30844910c0005c7,tp17 0x722003ade06f9d800002245 0x645c0000024c1,tp17 0x1a2e1b84033bc0006046 0x19b416ee02cf80004586,tp17 0x1c9e1df0838720008306 0x1ce418f3031760006046,tp17 0x84ed044ea08283000003805 0x7395000003a41,tp17 0x8c89323115800407 0x8887a9d0f00002c7,tp17 0xa20a97a13f800687 0x9c88d3b115000487,tp17 0x10700000182 0xe640000102]
theorem ny6N:JointPlan 12 6 0x2752f82fdb8c000 8 5 0xb2c5c5fd19000:=planned (x:=177038272667) (y:=3122200633) (ready.attach nau7 ny68) (Aster71.Swell.naa0 Kq) Kq
def ny69:List (Tiers×Tiers):=[tp17 0x13ce148ec26cc00023c6 0x235e0002742,tp17 0xcf4506b440cad08000195c5 0xba2300001be41,tp17 0x9889ebe12b800747 0xa48844910d0005c7,tp17 0x713a03ade06f30800002205 0x64c98000024c1,tp17 0x6886e100ce800187 0x6805bb80b4800147,tp17 0x1c781df08384c0008286 0x1d2418f30319a00060c6,tp17 0x83fa044ea0820c0000037c5 0x73ff800003a81,tp17 0x8c09323114800407 0x8987a9d0f0800307,tp17 0xa18a97a13f000687 0x9d88d3b116000487,tp17 0x10640000182 0xe700000102]
theorem ny6O:JointPlan 12 6 0x30d98d59a960000 8 5 0xaa87bee538000:=planned (x:=219938272667) (y:=2977200633) (ready.attach nau7 ny69) (Aster71.Swell.naa0 Kq) Kq
def ny7a:List (Tiers×Tiers):=[tp17 0x161c148ec28ea00027c6 0x217e0002402,tp17 0xe980d6881aee0000746 0xc920b2c815f00000486,tp17 0xa789ebe13a800807 0x8f88449101000507,tp17 0x7e9603ade075ac000002645 0x6bf40310e05fa4000001785,tp17 0x6f86e100d58001c7 0x5e05bb80af800107,tp17 0x169613f5c3a9c0009586 0x137810a202fdc0005946,tp17 0x92e3044ea0892a000003e85 0x6f00000003601,tp17 0x968932311f000487 0x7d07a9d0ea000287,tp17 0xae8a97a14b800707 0x8f88d3b10d800407,tp17 0x11320000182 0xde60000102]
theorem ny6P:JointPlan 13 6 0xb8bdb978520000 7 5 5755000000000000:=planned (x:=51932763895) (y:=5735373888) (ready.attach nau7 ny7a) (Aster71.Swell.naa0 Kq) Kq
def ny7b:List (Tiers×Tiers):=[tp17 0x1410148ec27060002506 0x22ec0002582,tp17 0xd24906b440cc2800001a445 0xb79d80001ac41,tp17 0x9a09ebe12d000787 0x9f8844910a000547,tp17 0x72b103ade06fe2800002345 0x6389800002341,tp17 0x1a401b84033ce0006346 0x195016ee02cc00004246,tp17 0x73077c20e2800247 0x71863cc0c5000187,tp17 0x858d044ea082d1000003a05 0x72bb8000037c1,tp17 0x8d09323116000447 0x8607a9d0ee8002c7,tp17 0xa28a97a1400006c7 0x9a08d3b113800447,tp17 0x107a0000182 0xe4c0000102]
theorem ne9I:JointPlan 13 6 0x25ecdb1efa30000 7 5 0xabaac8b38c000:=planned (x:=170732763895) (y:=3000373888) (ready.attach nau7 ny7b) (Aster71.Swell.naa0 Kq) Kq
def ny7c:List (Tiers×Tiers):=[tp17 0x1422148ec27140002606 0x21aa0002342,tp17 0xd320d688199000006c6 0x16100000642,tp17 0x269227af84b4e001e3c6 0x406a001b802,tp17 0x730f03ade0700f800002445 0x6016800002101,tp17 0x6986e100cf8001c7 0x5f05bb80af800107,tp17 0x73877c20e2800247 0x69863cc0c0000187,tp17 0x85f6044ea08304800003c05 0x6f62000003441,tp17 0x234424c8c45760010c06 0x3a7e000df02,tp17 0xa30a97a140800707 0x9088d3b10e0003c7,tp17 0x10800000182 0xdf00000102]
theorem ny6Q:JointPlan 14 6 0x2625b3094698000 6 5 0xfcf405d402000:=planned (x:=171727255123) (y:=4433547144) (ready.attach nau7 ny7c) (Aster71.Swell.naa0 Kq) Kq
def ny7e:List (Tiers×Tiers):=[tp17 0x145a148ec27460002906 0x22a20002142,tp17 0xd58f06b440cda480001d245 0xb5e5800017881,tp17 0x9c09ebe12f000847 0x9c08449108000487,tp17 0x744f03ade070ab000002785 0x6294800001ec1,tp17 0x6a06e100d08001c7 0x6385bb80b2000107,tp17 0x74877c20e3800287 0x6f063cc0c3800147,tp17 0x8760044ea083b4800004185 0x7199000002f81,tp17 0x238824c8c45b80012846 0x3b2a000c382,tp17 0xa48a97a1420007c7 0x9608d3b111000347,tp17 0x109400001c2 0xe2c00000c2]
theorem ny6S:JointPlan 17 6 0x25bf6196bd10000 3 5 0x7beb2cd9c4000:=planned (x:=169910728806) (y:=2167672377) (ready.attach nau7 ny7e) (Aster71.Swell.naa0 Kq) Kq
def ny7f:List (Tiers×Tiers):=[tp17 0x10c6007fea16f128000bb285 0x43a74124601c29c04918147a800007f449,tp17 0x28b3614db80b0c60536e0f04b00001bb09 0x1564103f900e2a4000019e05,tp17 0xef0f6ee07f87b771618007cb 0xd905e11132000687,tp17 0x164260b72005f8002dc8083920000024c9 0xb419022e0079388000021c5,tp17 0x24d42685c0e0c0cd743cb2000674a 0x1b8c0eacc2dd00004846,tp17 0x285a29ea40fba0df8c42520008cca 0x22de0ff7c35b80006d46,tp17 0x19f800d66806d990359a099ac800003b49 0x8aa1800004081,tp17 0x217222550514c0012dc6 0x2fda1d6d4232a09cf0404a000bdca,tp17 0x38fe3b514155613c5c5dbe001a40a 0x31381698c4bfa0015706,tp17 0x135600001c2 0x10b80000102]
theorem ny6T:JointPlan 10 7 0x1ca4cd108068000 10 4 0x775f05a074000:=planned (x:=128922079831) (y:=2086762326) (ready.attach nau7 ny7f) (Aster71.Swell.naa0 Kq) Kq
end
end Aster71.Swell
end
noncomputable section
namespace Aster71.Biv
def ny8q:List Step:=[⟨4614,1720,3869,45,1767030,0xbdafb4e8a6d⟩,⟨5019,1892,4239,48,1929288,19058080644178⟩,⟨4452,1688,3781,42,2045144,0xb083ed85542⟩,⟨4564,1777,3912,44,2138616,0xcff9b618899⟩,⟨4398,1728,3781,42,2209956,0xb841539506f⟩,⟨4564,1777,3935,43,2283684,0xd4a14309ec8⟩,⟨4564,1761,3936,42,2341981,0xd2ea85c3c52⟩,⟨4564,1761,3951,42,2402837,0xd4e6b794c99⟩,⟨4287,1677,3732,40,2459310,0xab8372e313e⟩,⟨4908,1955,4290,46,2519006,21144792939769⟩,⟨4755,1915,4177,45,2574447,19181985872787⟩,⟨4908,1955,4302,45,2619778,21471997541398⟩,⟨4234,1750,3741,40,2678220,0xbb088b31ac0⟩,⟨4234,1750,3755,40,2742089,0xbcc2fdbef3b⟩,⟨4150,1721,3691,39,2803234,0xb0f1bc6a9ed⟩,⟨4163,1739,3714,39,2869972,0xb754090b2ea⟩,⟨4163,1739,3730,39,2944398,0xb946ce7dd29⟩,⟨4693,1975,4223,44,3016187,21093282117599⟩,⟨4375,1894,3972,42,3094602,0xf7ace332d01⟩,⟨4375,1894,3974,41,3189603,0xfaaf5e340aa⟩,⟨4176,1840,3812,39,3292272,0xda606775cf9⟩,⟨4058,1843,3751,39,3419614,0xd24222f409d⟩,⟨3973,1820,3699,38,3571387,0xc8706289659⟩,⟨4052,1981,3830,40,3729368,0xfc27949e96a⟩,⟨3973,1820,3691,36,3745014,0xcce54da9270⟩]
theorem nc6X:walk 132023 9 12 1188207 ny8q=true :=Kq
theorem ny8r:Contact.JointCertificate 132023 5 6 0x324e71ea050000 4 6 0x2393ae10c7e000:=walked nc6X Kq Kq
theorem ny8s:Contact.JointCertificate 132023 6 6 0x324e71ea050000 3 6 9144000000000000:=walked nc6X Kq Kq
theorem ny8t:Contact.JointCertificate 132023 7 6 0x1e9905eb20c8000 2 6 5742000000000000:=walked nc6X Kq Kq
end Aster71.Biv
end
noncomputable section
namespace Aster71.Swell
section
def nzq0:List Coupon:=[⟨106679,43954,156863,0x1770000000000000000,⟨97401,964,3462164,0x4f8cb4b2b95a15b0⟩,blank,blank⟩,⟨85421,35587,119589,0xa23400000000000000,⟨78529,754,3672062,0x225f877634bcd883⟩,blank,blank⟩,⟨67294,29285,99771,0x44c400000000000000,⟨62812,601,3909044,0xeeb4d9a664a302d⟩,blank,blank⟩,⟨111236,50920,175406,0x2ab0000000000000000,⟨105367,1017,4087941,0x7e7af36082db17ca⟩,blank,blank⟩,⟨61366,28083,85452,0x4c9800000000000000,⟨58105,549,4170151,0xbd48c2014f20ca4⟩,blank,blank⟩,⟨35000,17048,35000,0x86800000000000000,⟨33570,322,4289573,0x1721c664fcfd0ec⟩,blank,blank⟩,⟨60357,28562,84499,0x484800000000000000,⟨57976,538,4458901,0xc5031c153b8c26f⟩,blank,blank⟩,⟨49008,24490,49008,0x229400000000000000,⟨48017,454,4657301,0x626a31ee5f6ccc2⟩,blank,blank⟩,⟨90668,48784,116444,0x2303400000000000000,⟨89999,840,4905657,0x56be2a591f0c916a⟩,blank,blank⟩,⟨222522,125754,311530,0x57c00000000000000000,⟨224642,2049,5264617,0xe400412ee86894417⟩,blank,blank⟩,⟨195638,124223,333163,0x4f04a800000000000000,⟨204139,1846,5777075,0xb93cdbc64c164674c⟩,blank,blank⟩,⟨36661,23463,60336,0x200000000000000000,⟨38927,339,6241690,0x3ecc0c395fdea24⟩,blank,blank⟩]
theorem naj6:ready 23 12 3014633 nzq0=true :=Kq
def nzt4:List (Tiers×Tiers):=[tp17 0x1e4019c1011be089582de80002c8a 0x16c4112b42e020002fc6,tp17 0x1a6c172b010640b9582506000124a 0x10760b958251800014c6,tp17 0x2bca41310c0d7ee04c420f4d7800020149 0xd8e304c420f553000024885,tp17 0x7b863740d6000147 0x7c063740d6800147,tp17 0x108c0db641d0c0000746 0x1d180000a42,tp17 0x94290429808768800003785 0x878b800004e81,tp17 0xcc0d04a600ec4f80001ee05 0xecae000029681,tp17 0xd460bf54184a00003c6 0xd4c0bf5418500000386,tp17 0x1bb017d2031840003706 0x31920004c42,tp17 0xdb0a3be203802647 0xdb8a3be2040024c7,tp17 0x12a8f29f207002087 0x207802bc3,tp17 0x187400003c2 0x187a00003c2]
theorem nzq1:JointPlan 12 6 0x324e71ea050000 11 6 0x2d6ccc9c192000:=planned (x:=14091859229) (y:=12723868798) (ready.attach naj6 nzt4) (Aster71.Swell.naa0 Kq) Kq
def nzt5:List (Tiers×Tiers):=[tp17 0x1c2a1c9d80f980e4ec2974000240a 0x28bc1c9d81dac0e4ec3528000364a,tp17 0x293a414da00919c0379a10c2900003e2c9 0x192e706f3415577800064085,tp17 0x21ffc1128c077e402dc20dcf400001b709 0x332ca1128c1194f02dc211b91000029409,tp17 0x11ea1093430120004686 0x22fa109343e0e0006446,tp17 0xdb00db641a6a0000646 0x21440000b82,tp17 0x820085300fdc0000106 0xb240853012980000106,tp17 0x9da094c01ade00006c6 0x1250094c021d60000946,tp17 0xbaa0bf5416c60000386 0xfec0bf541aa40000446,tp17 0x178817d202da60003086 0x37980005542,tp17 0xa98a3be1d8002187 0x1330a3be248802c87,tp17 0x2a25c1437e3a923001cd1645 0x4ae34803233441,tp17 0x161e0000382 0x1c2c0000442]
theorem nzq2:JointPlan 12 6 0xb8bdb978520000 11 6 6354000000000000:=planned (x:=51931859229) (y:=6291868798) (ready.attach naj6 nzt5) (Aster71.Swell.naa0 Kq) Kq
def nzu6:List (Tiers×Tiers):=[tp17 0x1ed819c101256089582e740002e8a 0x15b0112b42d180002d06,tp17 0x1ae2172b010ca0b9582572000130a 0xfc60b958246200013c6,tp17 0x2c9461310c0df2704c420f7ca000021ac9 0xcfab04c420f068800022885,tp17 0x1f9c18dd036140005386 0x1db618dd034660004946,tp17 0x10ec0db641d6000007c6 0x1c8c00009c2,tp17 0x96800429808879000003a05 0x85c8800004b81,tp17 0xd2c804a600eeff800020585 0xe83b800027901,tp17 0xd7ab05faa0c3ce80000f045 0xbff8800013801,tp17 0x1c3e17d2032040003986 0x30c200048c2,tp17 0x1298f59d2098026c7 0x1fb003003,tp17 0x1328f29f20e002247 0x1fd002943,tp17 0x18c60000402 0x17f80000382]
theorem nzr2:JointPlan 13 6 0x324e71ea050000 10 6 0x300117a8348000:=planned (x:=14085849659) (y:=13455878368) (ready.attach naj6 nzu6) (Aster71.Swell.naa0 Kq) Kq
def nzv7:List (Tiers×Tiers):=[tp17 0x19a619c100bac089582994000260a 0x1c96112b432ba0003646,tp17 0x16e0172b00ca80b95821a00000fca 0x15080b95828ca0001746,tp17 0x12dc1310c0a6c098841bb6000070a 0x195e1310c11a20988421d0000094a,tp17 0x192c18dd0303c0004606 0x257a18dd03b1a0005806,tp17 0xdc40db641a7e0000686 0x1fd40000ac2,tp17 0x82870429807f1f800003405 0x902c800005141,tp17 0xe020df241af200006c6 0x205e0000b42,tp17 0xbb6205faa0b68e80000d7c5 0xcea9000014fc1,tp17 0x17a817d202dc60003246 0x357c0004fc2,tp17 0xf58f59d1d9802187 0x230003503,tp17 0xf58f29f1d6801d07 0x23a802e43,tp17 0x16320000382 0x1ad800003c2]
theorem nzr9:JointPlan 13 6 0xb8bdb978520000 10 6 6906000000000000:=planned (x:=51925849659) (y:=6849878368) (ready.attach naj6 nzv7) (Aster71.Swell.naa0 Kq) Kq
def nzw7:List (Tiers×Tiers):=[tp17 0x1f7219c1012ea089582f0000030ca 0x1554112b42cb60002b46,tp17 0x1b58172b011420b95825e0000140a 0xf7a0b95824140001306,tp17 0x2d61c1310c0e6c604c420fac6000023509 0xcb9a04c420ee500000211c5,tp17 0x206418dd036c00005786 0x1d2c18dd033ec0004606,tp17 0x114c0db641db40000806 0x1c500000942,tp17 0x98e0042980898c000003c45 0x85020000048c1,tp17 0xd9a804a600f1b7800021dc5 0xe64b8000262c1,tp17 0xdb0c05faa0c55600000fa45 0xbedc800012d41,tp17 0x1cce17d2032840003c46 0x30640004602,tp17 0xe90a3be20f002a47 0xcb0a3be1f68020c7,tp17 0x13a0f29f215002447 0x1f7802743,tp17 0x19160000402 0x17bc0000342]
theorem nzs8:JointPlan 14 6 0x324e71ea050000 9 6 0x2e6d46d9ecc000:=planned (x:=14079840089) (y:=13017887938) (ready.attach naj6 nzw7) (Aster71.Swell.naa0 Kq) Kq
def nzw8:List (Tiers×Tiers):=[tp17 0x19c819c100bea0895829b6000274a 0x1b40112b431aa0003306,tp17 0x16fa172b00ccc0b95821bc000104a 0x13ee0b95827f40001606,tp17 0x12f41310c0a88098841bce000074a 0x10ae09884211600009c6,tp17 0x195818dd030660004846 0x23ec18dd039ca0005286,tp17 0xdda0db641a9400006c6 0x1f300000a42,tp17 0x83150429807f648000035c5 0x8e20000004dc1,tp17 0xe180df241b080000706 0x1fb60000ac2,tp17 0xbc2c05faa0b6f080000df05 0xcbbd8000141c1,tp17 0x17c817d202de60003446 0x34840004bc2,tp17 0xf70f59d1db0022c7 0x225003283,tp17 0xf70f29f1d8001e47 0x22d802b83,tp17 0x164600003c2 0x1a380000382]
theorem nzs9:JointPlan 14 6 0xb8bdb978520000 9 6 6816000000000000:=planned (x:=51919840089) (y:=6765887938) (ready.attach naj6 nzw8) (Aster71.Swell.naa0 Kq) Kq
def nzw9:List (Tiers×Tiers):=[tp17 0x187c19c10095408958287200024ca 0x1f24112b434c00003806,tp17 0x15f8172b00b6a0b95820bc0000f4a 0x171e0b9582a5e0001806,tp17 0x12161310c0966098841af400006ca 0x1ad61310c1364098842326000098a,tp17 0x17c418dd02ee00004506 0x284618dd03d760005ac6,tp17 0xd120db6419d20000686 0x20fa0000b02,tp17 0x7df80429807ce4000003405 0x93b2000005101,tp17 0xd4c0df241a4200006c6 0x21860000b42,tp17 0xb4ec05faa0b36400000d885 0xd39a000014e01,tp17 0x16a217d202cc60003246 0x37100004f82,tp17 0xea0f59d1ce802147 0x242003503,tp17 0xe80f29f1c9801cc7 0x24e802e03,tp17 0x15980000382 0x1bc400003c2]
theorem nzt0:JointPlan 14 6 0x2625b3094698000 9 6 5340000000000000:=planned (x:=171719840089) (y:=5289887938) (ready.attach naj6 nzw9) (Aster71.Swell.naa0 Kq) Kq
def nzx0:List (Tiers×Tiers):=[tp17 0x201019c101378089582f8e00032ca 0x14c0112b42c1a0002946,tp17 0x1bd0172b011d00b958265000014ca 0xefa0b958239a0001206,tp17 0x2e3261310c0ee8d04c420fdcb000025049 0xc4ee04c420eafe00001f785,tp17 0x212e18dd037700005b46 0x1c5618dd0332c0004246,tp17 0x11ae0db641e0a0000846 0x1bf20000902,tp17 0x9b490429808aa1000003ec5 0x83cc000004641,tp17 0xe0ac04a600f4780000236c5 0xe344800024a01,tp17 0xde7905faa0c6e1800010485 0xbd238000121c1,tp17 0x1d6217d2033060003f06 0x2fd40004302,tp17 0xf00a3be215002c47 0xc38a3be1f0801f07,tp17 0x1420f29f21c002647 0x1f0002543,tp17 0x196a0000442 0x17620000302]
theorem nzt1:JointPlan 15 6 0x324e71ea050000 8 6 0x2ef03e76c5c000:=planned (x:=14073830519) (y:=13167897508) (ready.attach naj6 nzx0) (Aster71.Swell.naa0 Kq) Kq
def nzx1:List (Tiers×Tiers):=[tp17 0x1c921c9d810200e4ec29d8000278a 0x16ea0e4ec30080003006,tp17 0xcee0b95821d60001446 0x12440b95826ac0001446,tp17 0x130c1310c0aa6098841be4000078a 0xf3e098841ffe0000906,tp17 0x66863740c2800147 0x86863740df800147,tp17 0xdf00db641aa80000706 0x1e3800009c2,tp17 0x83a40429807fa9000003745 0x8b09000004a01,tp17 0xe2e0df241b1c0000746 0x1eb80000a02,tp17 0xbcf705faa0b75280000e645 0xc75a000013181,tp17 0x17ea17d202e060003606 0x33140004782,tp17 0xf88f59d1dc802407 0x215002f43,tp17 0xf90f29f1da001f87 0x21a002883,tp17 0x165800003c2 0x19520000342]
theorem nzt2:JointPlan 15 6 0xb8bdb978520000 8 6 7146000000000000:=planned (x:=51913830519) (y:=7101897508) (ready.attach naj6 nzx1) (Aster71.Swell.naa0 Kq) Kq
def nzx2:List (Tiers×Tiers):=[tp17 0x20b019c10140408958301e000350a 0x1376112b42ad60002646,tp17 0x1c4a172b012620b95826c200015ca 0xdde0b958229c00010c6,tp17 0x2f0661310c0f67904c42100d9800026c09 0xb65504c420e43700001d305,tp17 0x88063740e1000187 0x6b063740c7000107,tp17 0x12120db641e6000008c6 0x1b340000882,tp17 0x9dba0429808bb9000004145 0x815e8000042c1,tp17 0x12640df241eea0000906 0x1ba800008c2,tp17 0xe1f305faa0c870000010f05 0xb9b2800011401,tp17 0x1df617d2033880004206 0x2ebc0003f42,tp17 0x13d8f59d21a802c87 0x1e4002983,tp17 0x14a8f29f223002847 0x1e20022c3,tp17 0x19bc0000482 0x16ba0000302]
theorem nzt3:JointPlan 16 6 0x324e71ea050000 7 6 0x39dfab2f642000:=planned (x:=14067820950) (y:=16251907078) (ready.attach naj6 nzx2) (Aster71.Swell.naa0 Kq) Kq
def nzt6:List (Tiers×Tiers):=[tp17 0x1cb41c9d8104c0e4ec29fa00028ca 0x169c0e4ec2fce0002e46,tp17 0xd100b95821f000014c6 0x12060b958267e0001386,tp17 0x13241310c0ac2098841bfc00007ca 0xf04098841fd200008c6,tp17 0x67063740c3000147 0x85063740de000147,tp17 0xe060db641abc0000746 0x1e100000982,tp17 0x84330429807fee000003905 0x8a77800004781,tp17 0xe440df241b320000786 0x1e8a00009c2,tp17 0xbde0bf5416f800003c6 0x18d200004c2,tp17 0x180c17d202e2600037c6 0x32ca00044c2,tp17 0xfa0f59d1dd802547 0x211802d43,tp17 0xfa8f29f1db8020c7 0x215802683,tp17 0x166c0000402 0x191c0000342]
theorem nzq3:JointPlan 16 6 0xb8bdb978520000 7 6 6420000000000000:=planned (x:=51907820950) (y:=6381907078) (ready.attach naj6 nzt6) (Aster71.Swell.naa0 Kq) Kq
def nzt7:List (Tiers×Tiers):=[tp17 0x23d41c9d817c80e4ec30b000035ca 0x21621c9d815180e4ec2e6e000254a,tp17 0x1abc14da0103406f342734000174a 0x18c214da00e6c06f34256a000104a,tp17 0x16441128c116c0b7080d5e05b84208000009ce 0x147e1128c0bd605b841ee8000074a,tp17 0x29fa212681c181093438d60005a0a 0x18381093435da00044c6,tp17 0x12780db641eb80000906 0x1d440000902,tp17 0xa0408530119c0000146 0x95608530110000000c6,tp17 0xef2094c01f4400009c6 0xcfe094c01dbc0000686,tp17 0xe580bf5419420000486 0xd5e0bf5418600000306,tp17 0x1e8e17d20340e00044c6 0x31a600040c2,tp17 0xff8a3be2208030c7 0xdc0a3be204801e47,tp17 0x1108a1bf22a002c47 0xe38a1bf2068019c7,tp17 0x1a1200004c2 0x186e0000302]
theorem ne9Y:JointPlan 17 6 0x324e71ea050000 6 6 7404000000000000:=planned (x:=14061811380) (y:=7368310905) (ready.attach naj6 nzt7) (Aster71.Swell.naa0 Kq) Kq
def nzt8:List (Tiers×Tiers):=[tp17 0x1d661ee7813e2149a40af80a4d0289200023ce 0x33421ee782bc8149a426280a4d03d0c0003a0e,tp17 0x1610172b00ef60f720085207b9020d40000f4e 0x2762172b01f980b95830d0000190a,tp17 0xa8fc858f903cde41fc681306209884049110196a0d83f000019fd1 0x8365c2621838bac0cb5c190e1032d61447f80002ac8d,tp17 0x1c8a1dd600b0c09f202f06000420a 0x307c13e4046f400066c6,tp17 0xd260db6419e60000706 0x25980000b82,tp17 0x7e8085300fa60000106 0xd060853014320000106,tp17 0x932094c01a5600007c6 0x17fc094c026240000986,tp17 0xb5c0bf54167800003c6 0x128c0bf541ce00000406,tp17 0x16c017d202ce40003706 0x3d380005002,tp17 0xa08a3be1cf802687 0x1848a3be286802a87,tp17 0x9f0a1bf1cb0021c7 0x1a60a1bf29b8025c7,tp17 0x15aa0000402 0x1f5200003c2]
theorem nzq4:JointPlan 17 6 0x25bf6196bd10000 6 6 0x94b3cf6bb8000:=planned (x:=169901811380) (y:=2580310905) (ready.attach naj6 nzt8) (Aster71.Swell.naa0 Kq) Kq
def nzt9:List (Tiers×Tiers):=[tp17 0x24761c9d818880e4ec3142000384a 0x20cc1c9d814940e4ec2de0000238a,tp17 0x1b3e14da0109c06f3427a8000184a 0x184a14da00df206f3424fc0000f4a,tp17 0x16b41128c11e80b7080dd405b8420e40000a4e 0x14181128c0b7205b841e8a00006ca,tp17 0x2ac0212681d0610934398a0005e0a 0x17641093435320004146,tp17 0x12e00db641f120000986 0x1cf00000882,tp17 0xa2c0853011be0000146 0x9320853010de00000c6,tp17 0xf6a094c01f9e0000a46 0xc96094c01d680000646,tp17 0xe920bf54197400004c6 0xd2a0bf5418320000306,tp17 0x1f2817d20349400047c6 0x31300003e02,tp17 0x1070a3be2268032c7 0xd58a3be1ff801c47,tp17 0x11a0a1bf231002e87 0xdc0a1bf200801807,tp17 0x1a6600004c2 0x182600002c2]
theorem nzq5:JointPlan 18 6 0x324e71ea050000 5 6 7764000000000000:=planned (x:=14055801810) (y:=7729667905) (ready.attach naj6 nzt9) (Aster71.Swell.naa0 Kq) Kq
def nzu0:List (Tiers×Tiers):=[tp17 0x25181c9d8194c0e4ec31d80003a8a 0x157e1313c2b6a0002346,tp17 0x1bc014da0110606f34281c000194a 0x100c0de68230e0000f06,tp17 0x2e4821128c0e68702dc210a3b80002d249 0x24ad41128c0979b02dc20e7370000174c9,tp17 0x1df8109343a420007086 0x147a1093432500003a06,tp17 0x13480db641f6c00009c6 0x1b860000802,tp17 0xa5440429808f0f000004905 0x8263000003d41,tp17 0xfe2094c01ffa0000a86 0xb16094c01bfa0000586,tp17 0xecc0bf5419a600004c6 0xc500bf54176400002c6,tp17 0x1fc417d20351a0004ac6 0x2f2c0003942,tp17 0x10f0a3be22c803547 0xbb0a3be1e9001947,tp17 0x1238a1bf2388030c7 0xbd8a1bf1e7001507,tp17 0x1abe0000502 0x16f60000282]
theorem nzq6:JointPlan 19 6 0x324e71ea050000 4 6 0x2bff2eb0e60000:=planned (x:=14049792240) (y:=12351024905) (ready.attach naj6 nzu0) (Aster71.Swell.naa0 Kq) Kq
def nzu1:List (Tiers×Tiers):=[tp17 0x25be1c9d81a140e4ec326e0003d0a 0x1e0e1c9d811e00e4ec2b480001e0a,tp17 0x3887614da011b490379a14488800068b09 0xff0e06f341179b0000397c5,tp17 0x17981128c12e80b7080f0205b8421ae0000b4e 0x12401128c095c05b841cd200005ca,tp17 0x2c56212681eee109343afc000670a 0x144e1093432260003786,tp17 0x13b40db641fc60000a46 0x1b7200007c2,tp17 0xa7d80429809030800004b85 0x8220000003b01,tp17 0x105c094c020580000b06 0xb02094c01be40000546,tp17 0xf060bf5419da0000506 0xc420bf5417580000286,tp17 0x206417d2035a40004dc6 0x2f0c0003702,tp17 0x1170a3be233003787 0xb90a3be1e78017c7,tp17 0x12d8a1bf240003347 0xbb8a1bf1e58013c7,tp17 0x1b160000542 0x16e40000282]
theorem nzq7:JointPlan 20 6 0x324e71ea050000 3 6 0x2bff2eb0e60000:=planned (x:=14043782671) (y:=12352381904) (ready.attach naj6 nzu1) (Aster71.Swell.naa0 Kq) Kq
def nzu2:List (Tiers×Tiers):=[tp17 0x1c461909c334c0002f46 0x136e11e2822bc0002746,tp17 0x16c01445c29680001406 0xf9a0e7ac1c0c00010c6,tp17 0x12cc10ae8222600008c6 0xcda0bea817180000786,tp17 0x20c21d01c3b6e0004a86 0x28280005b42,tp17 0x20780000a42 0x160c0000882,tp17 0x9942000005001 0x713d0377e069c6000003085,tp17 0x21000000a82 0xc4e0b9f016640000646,tp17 0x1b7e0000542 0xa2609f7012fc0000346,tp17 0xde800143 0x5284f660980000c7,tp17 0x23f803043 0xd48ccad189002047,tp17 0x23e002783 0xd30ca2f186001c87,tp17 0x1b0e0000342 0x12680000342]
theorem nzq8:JointPlan 3 7 0x3ab0da3bb08000 20 5 0x2445f0df282000:=planned (x:=16460143850) (y:=10143246230) (ready.attach naj6 nzu2) (Aster71.Swell.naa0 Kq) Kq
def nzu3:List (Tiers×Tiers):=[tp17 0x152410b1433780003186 0xff80bec423280002986,tp17 0x16e61445c298a00014c6 0x10300e7ac1c6000010c6,tp17 0x12ec10ae822420000906 0xd560bea8175c0000786,tp17 0x20fc1d01c3ba40004d46 0x28a00005a42,tp17 0x1048a00002a341 0xb226800021301,tp17 0x9996800005281 0x740b0377e06a86000003005,tp17 0x211a0000b02 0xcb80b9f0169e0000646,tp17 0xdc5e800015381 0xa63304fb8098e480000c805,tp17 0xdf000143 0x5484f660998000c7,tp17 0x241803243 0xda8ccad18c801fc7,tp17 0x240002983 0xd98ca2f18a801c47,tp17 0x1b280000382 0x129a0000342]
theorem nzq9:JointPlan 4 7 0x3ab0da3bb08000 19 5 7505000000000000:=planned (x:=16457900646) (y:=7441707964) (ready.attach naj6 nzu3) (Aster71.Swell.naa0 Kq) Kq
def nzu4:List (Tiers×Tiers):=[tp17 0x154c10b1433a20003346 0xf700bec422ec00027c6,tp17 0x170a1445c29ac0001546 0xfde0e7ac1c320001046,tp17 0x130c10ae822600000986 0xd120bea817360000746,tp17 0x21361d01c3bd80005006 0x285e00057c2,tp17 0x1055800002b7c1 0xb1258000203c1,tp17 0x99eb000005501 0x72800377e06a1c000002e45,tp17 0x21340000b42 0xc7e0b9f0167e0000606,tp17 0xdcd6800015e41 0xa40b04fb80985080000c105,tp17 0xdf800143 0x5384f660988000c7,tp17 0x243003443 0xd70ccad18a801e87,tp17 0x242002b43 0xd60ca2f188001b07,tp17 0x1b400000382 0x127e0000342]
theorem nzr0:JointPlan 5 7 0x3ab0da3bb08000 18 5 8105000000000000:=planned (x:=16455657443) (y:=8045169697) (ready.attach naj6 nzu4) (Aster71.Swell.naa0 Kq) Kq
def nzu5:List (Tiers×Tiers):=[tp17 0x157610b1433cc0003506 0xf3a0bec422d60002686,tp17 0x17301445c29ce0001606 0xfbe0e7ac1c200000fc6,tp17 0x132e10ae8227c00009c6 0xcf80bea817280000706,tp17 0x21701d01c3c0c0005306 0x28440005542,tp17 0x1062680002cc41 0xb0be00001f641,tp17 0x9a3f8000057c1 0x71e00377e069f1800002d05,tp17 0x21500000bc2 0xc660b9f016720000606,tp17 0xdd4f000016941 0xa32a04fb80981500000bac5,tp17 0x37fa00052c2 0x14a413d98260c0002c06,tp17 0x245003643 0xd58ccad189801d87,tp17 0x244002d03 0xd48ca2f187001a07,tp17 0x1b5800003c2 0x12720000302]
theorem nzr1:JointPlan 6 7 0x3ab0da3bb08000 17 5 8105000000000000:=planned (x:=16453414240) (y:=8048631431) (ready.attach naj6 nzu5) (Aster71.Swell.naa0 Kq) Kq
def nzu7:List (Tiers×Tiers):=[tp17 0x159e10b1433f800036c6 0xf020bec422be0002586,tp17 0x17561445c29f000016c6 0xf9e0e7ac1c0e0000f46,tp17 0x134e10ae8229a0000a06 0xcdc0bea8171800006c6,tp17 0x21aa1d01c3c4000055c6 0x28280005302,tp17 0x106f600002e0c1 0xb05700001e8c1,tp17 0x9a94800005a41 0x713f0377e069c6800002b85,tp17 0x216a0000c02 0xc4e0b9f0166600005c6,tp17 0xddc8000017481 0xa24804fb8097d900000b4c5,tp17 0x38220005582 0x148213d9825fa0002a86,tp17 0x246803803 0xd48ccad189001c87,tp17 0x246802f03 0xd30ca2f186001907,tp17 0x1b700000402 0x12660000302]
theorem ne9Z:JointPlan 7 7 0x3ab0da3bb08000 16 5 8105000000000000:=planned (x:=16451171036) (y:=8052093165) (ready.attach naj6 nzu7) (Aster71.Swell.naa0 Kq) Kq
def nzu8:List (Tiers×Tiers):=[tp17 0x15cc10b1434220003886 0xfbc0bec4230e0002506,tp17 0x177c1445c2a100001786 0x100c0e7ac1c4c0000f06,tp17 0x136e10ae822b60000a46 0xd380bea8174a00006c6,tp17 0x21e61d01c3c7600058c6 0x28800005182,tp17 0x20fa0000c02 0xc740b6d416360000586,tp17 0xa6409b60135e0000106 0xd4c0000102,tp17 0x21840000c42 0xc9c0b9f0169000005c6,tp17 0xee40df341bca0000446 0x13140000402,tp17 0x38480005842 0x14ec13d98263600029c6,tp17 0x248803a03 0xd88ccad18b801c07,tp17 0x248803103 0xd78ca2f189001887,tp17 0x1b8a0000402 0x128a0000302]
theorem nzr3:JointPlan 8 7 0x3ab0da3bb08000 15 5 6260000000000000:=planned (x:=16448927833) (y:=6210554899) (ready.attach naj6 nzu8) (Aster71.Swell.naa0 Kq) Kq
def nzu9:List (Tiers×Tiers):=[tp17 0x165410b1434920003ac6 0x18ac17d880f880bec422f80001e8a,tp17 0x11e20d83c2a6800018c6 0xc6209a741c3a0000f46,tp17 0x13c18085741180500002a885 0xd1c705f540b9da000019a05,tp17 0x8a074070f4000187 0x5b852e00a2000107,tp17 0x213c0000c42 0xc5e0b6d4162a0000546,tp17 0xa80804db009bc40000040c5 0x6a29000003b41,tp17 0x10e3e000032641 0xc84305cf80b410000015545,tp17 0xf0e0df341bf00000446 0x130e0000402,tp17 0x38ae0005b82 0x14cc13d9826240002846,tp17 0x24d003c43 0xd78ccad18a801ac7,tp17 0x24d803303 0xd60ca2f188001787,tp17 0x1bca0000442 0x127e00002c2]
theorem nzr4:JointPlan 9 7 0x3ab0da3bb08000 14 5 6145000000000000:=planned (x:=16442671787) (y:=6099016632) (ready.attach naj6 nzu9) (Aster71.Swell.naa0 Kq) Kq
def nzv0:List (Tiers×Tiers):=[tp17 0x173410b1435440003d86 0x17b817d880df40bec4224e0001c0a,tp17 0x12920d83c2af40001a06 0xb2c09a741bba0000e46,tp17 0xf720b1f0237c0000b86 0xfc00fe34093207f1816d2000054a,tp17 0x23781d01c3dda0006106 0x157c14b8027ae0003486,tp17 0x21a80000cc2 0xbb60b6d415d00000506,tp17 0xab0904db009d25800004385 0x6900800003901,tp17 0x111b78000344c1 0xbdf405cf80b147000013f85,tp17 0xf520df341c2e0000486 0x12da00003c2,tp17 0x39520005f42 0x13e813d9825a800025c6,tp17 0x94f800fae42 0x336a332b461380064106,tp17 0x256803583 0xcc8ca2f182001607,tp17 0x1c300000482 0x123400002c2]
theorem ne90:JointPlan 10 7 0x3ab0da3bb08000 13 5 9320000000000000:=planned (x:=16433449729) (y:=9277478366) (ready.attach naj6 nzv0) (Aster71.Swell.naa0 Kq) Kq
def nzv1:List (Tiers×Tiers):=[tp17 0x18181909c2f5c0003206 0x172a11e2824ea0002546,tp17 0x137c1445c26540001546 0x12780e7ac1db80000fc6,tp17 0x100e10ae81f8e0000986 0xf380bea818780000706,tp17 0x1bee1d01c36e20005086 0x2a8a0005142,tp17 0x1e380000b82 0x17360000782,tp17 0x93a09b6012420000106 0xdb40000102,tp17 0x1ebc0000bc2 0xe520b9f0178c00005c6,tp17 0xd400df341a380000406 0x13a80000402,tp17 0x345c0005702 0x174c13d9827a60002a06,tp17 0x21c803903 0xf18ccad19b801c07,tp17 0x217003003 0xf18ca2f19c001887,tp17 0x19420000402 0x136a00002c2]
theorem nzr5:JointPlan 10 7 0x1ca4cd108068000 13 5 0x9536c70891000:=planned (x:=128913449729) (y:=2582478366) (ready.attach naj6 nzv1) (Aster71.Swell.naa0 Kq) Kq
def nzv2:List (Tiers×Tiers):=[tp17 0x181a10b1435fc0004046 0x185617d880efc0bec422bc0001c4a,tp17 0x13460d83c2b840001b46 0x139a134e80bf809a741c0c0000c0a,tp17 0x19d2163e0100e0b1f023f80000a8a 0x9da07f1817160000646,tp17 0x24761d01c3eba00065c6 0x165614b8028240003446,tp17 0x22160000d42 0xc220b6d4160a0000506,tp17 0xae1704db009e8b000004645 0x69bd0000037c1,tp17 0x13da1045422a800009c6 0x16620000742,tp17 0xf960df341c6e00004c6 0x12fa00003c2,tp17 0x39f80006302 0x147813d9825f40002546,tp17 0x15611e8c25b802e07 0x188802383,tp17 0x25f003843 0xd28ca2f185801587,tp17 0x1c9a00004c2 0x12620000282]
theorem ne91:JointPlan 11 7 0x3ab0da3bb08000 12 5 6100000000000000:=planned (x:=16424227670) (y:=6060940100) (ready.attach naj6 nzv2) (Aster71.Swell.naa0 Kq) Kq
def nzv3:List (Tiers×Tiers):=[tp17 0x17f81909c2f3e00032c6 0x142e11e2823260002106,tp17 0x13641445c263c00015c6 0x102c0e7ac1c5e0000e06,tp17 0xff810ae81f7a0000986 0xd520bea8175a0000646,tp17 0x1bca1d01c36c00005286 0x28980004b82,tp17 0x1e260000bc2 0x16420000702,tp17 0x91ca000005e41 0x73d60377e06a78000002705,tp17 0x1eaa0000c02 0xcb00b9f0169a0000546,tp17 0xd166800018681 0xa5e104fb8098cf00000a185,tp17 0x34440005942 0x150613d98264400025c6,tp17 0x21b803a83 0xd98ccad18c001947,tp17 0x216003183 0xd88ca2f1898015c7,tp17 0x19340000402 0x12920000282]
theorem nzr6:JointPlan 11 7 0x24dc01ed8b70000 12 5 4740000000000000:=planned (x:=165904227670) (y:=4700940100) (ready.attach naj6 nzv3) (Aster71.Swell.naa0 Kq) Kq
def nzv4:List (Tiers×Tiers):=[tp17 0x1bce1407c36b400041c6 0x1626157600bc207274229c0001bca,tp17 0x13fe0d83c2c160001c86 0x1378134e80bbe09a741bf40000b8a,tp17 0x1a5a163e010ae0b1f024740000b0a 0x9aa07f1817020000606,tp17 0x257c1d01c3f9e0006ac6 0x161614b8028000003246,tp17 0x22860000dc2 0xc020b6d415f800004c6,tp17 0xb13404db009ff4000004945 0x6984000003601,tp17 0x145c10454231a0000a06 0x16520000702,tp17 0xfde0df341cae00004c6 0x12f00000382,tp17 0x3aa200066c2 0x144c13d9825dc0002386,tp17 0x15e91e8c263003047 0x187802243,tp17 0x99fc00eac82 0x3412328bc610c0051346,tp17 0x1d0400004c2 0x12520000282]
theorem ne92:JointPlan 12 7 0x3ab0da3bb08000 11 5 6100000000000000:=planned (x:=16415005611) (y:=6064401834) (ready.attach naj6 nzv4) (Aster71.Swell.naa0 Kq) Kq
def nzv5:List (Tiers×Tiers):=[tp17 0x18081909c2f4e0003446 0x13ac11e2822de0001f86,tp17 0x13701445c26480001646 0xfca0e7ac1c260000d46,tp17 0x100410ae81f8400009c6 0xd000bea8172c0000606,tp17 0x1bdc1d01c36d200054c6 0x284800048c2,tp17 0x1e300000c02 0x161c00006c2,tp17 0x91ea8000060c1 0x71f10377e069f6000002545,tp17 0x1eb40000c82 0xc6a0b9f016740000506,tp17 0xd3c0df341a340000446 0x130400003c2,tp17 0x34520005bc2 0x14a213d98260c0002406,tp17 0x21c803c43 0xd58ccad189801807,tp17 0x217003303 0xd40ca2f1870014c7,tp17 0x193c0000442 0x12700000282]
theorem nzr7:JointPlan 12 7 0x24dc01ed8b70000 11 5 5120000000000000:=planned (x:=165895005611) (y:=5084401834) (ready.attach naj6 nzv5) (Aster71.Swell.naa0 Kq) Kq
def nzv6:List (Tiers×Tiers):=[tp17 0x255c1e0bc154e0a03c37700003e0a 0xf880e4ec22340001d86,tp17 0x14ba0d83c2ca80001dc6 0x1304134e80af609a741ba60000aca,tp17 0x35c36163e011505058f81279880002d649 0x905103f8c0b5fb800016845,tp17 0x9a874071028001c7 0x55052e009e8000c7,tp17 0x22f80000e42 0xb9a0b6d415c00000486,tp17 0xb45e04db00a161000004c45 0x68cd000003401,tp17 0x10420ad8c238e0000ac6 0x161a00006c2,tp17 0x10260df341cf00000506 0x12d00000382,tp17 0x1da558001aa081 0x13bd209ecc12c860000862c5,tp17 0x16711e8c26a8032c7 0x1840020c3,tp17 0x17291b0f271802cc7 0x180801c03,tp17 0x1d700000502 0x12240000242]
theorem nzr8:JointPlan 13 7 0x3ab0da3bb08000 10 5 7965000000000000:=planned (x:=16405783553) (y:=7932863567) (ready.attach naj6 nzv6) (Aster71.Swell.naa0 Kq) Kq
def nzv8:List (Tiers×Tiers):=[tp17 0x18861909c2fc80003646 0x146411e2823460001f46,tp17 0x13d41445c26a80001706 0x10560e7ac1c760000d46,tp17 0x105810ae81fd60000a46 0xd720bea8176c0000606,tp17 0x1c721d01c37640005846 0x28b80004782,tp17 0xf3bf000031141 0xb28780001a3c1,tp17 0x954c04db0092db000004205 0x6aa7000003501,tp17 0x1efe0000cc2 0xcca0b9f016aa0000506,tp17 0xd660df341a5e0000486 0x13220000382,tp17 0x34be0005ec2 0x152613d9826560002346,tp17 0x221003e83 0xdb0ccad18d001787,tp17 0x21c003543 0xda0ca2f18a801447,tp17 0x197e0000482 0x129c0000282]
theorem nzs0:JointPlan 13 7 0x186cc6acd4b0000 10 5 0xd29ad88e49000:=planned (x:=109885783553) (y:=3672863567) (ready.attach naj6 nzv8) (Aster71.Swell.naa0 Kq) Kq
def nzv9:List (Tiers×Tiers):=[tp17 0x262e1e0bc16240a03c382e00040ca 0xf0c0e4ec21fc0001c06,tp17 0x17ab9081be169e5000078885 0x2220c1160407b9202e560dbd3000029809,tp17 0x1b6e163e011f80b1f025760000c0a 0xf740fe3408ac07f18169e000048a,tp17 0x1fa213568416e0007886 0xf120dd0027520002ec6,tp17 0x236a0000ec2 0xb620b6d415a20000446,tp17 0xb79604db00a2d1800004f45 0x686d000003241,tp17 0x10da0ad8c24040000b46 0x15fe0000682,tp17 0x10700df341d320000546 0x12c00000342,tp17 0x8b86f290f0000147 0x960000c3,tp17 0x11e8bf08272803747 0x182801f83,tp17 0x17d91b0f27a802f47 0x17e801ac3,tp17 0x1dde0000542 0x120c0000242]
theorem nzs1:JointPlan 14 7 0x3ab0da3bb08000 9 5 9280000000000000:=planned (x:=16396561494) (y:=9251325301) (ready.attach naj6 nzv9) (Aster71.Swell.naa0 Kq) Kq
def nzw0:List (Tiers×Tiers):=[tp17 0x19081909c30460003846 0x12d011e2822660001cc6,tp17 0x143a1445c270c0001806 0xf220e7ac1bca0000c46,tp17 0x10ae10ae8202a0000ac6 0xc740bea816e00000586,tp17 0x1d0e1d01c37fa0005c06 0x27c400043c2,tp17 0x1ec40000cc2 0x15da0000642,tp17 0x974504db0093d2800004445 0x6920000003281,tp17 0x1f4a0000d42 0xbf20b9f016340000486,tp17 0xd940df341a8a0000486 0x12de0000382,tp17 0x352e0006202 0x13fe13d9825b20002086,tp17 0x2260040c3 0xce8ccad185801587,tp17 0x222003783 0xcd0ca2f182001287,tp17 0x19c00000482 0x12380000242]
theorem nzs2:JointPlan 14 7 85000000000000000 9 5 5930000000000000:=planned (x:=84876561494) (y:=5901325301) (ready.attach naj6 nzw0) (Aster71.Swell.naa0 Kq) Kq
def nzw1:List (Tiers×Tiers):=[tp17 0x18281909c2f6e00036c6 0x133011e28229a0001d06,tp17 0x138a1445c26620001746 0xf6a0e7ac1bf20000c46,tp17 0x101a10ae81f9a0000a46 0xcb00bea817000000586,tp17 0x1c041d01c36f80005986 0x27fc0004402,tp17 0x1e440000c82 0x15f60000682,tp17 0x93e504db00922b000004345 0x697a0000032c1,tp17 0x1ec80000d02 0xc260b9f0164e0000486,tp17 0xd480df341a400000486 0x12ee0000382,tp17 0x347000060c2 0x144213d9825d80002106,tp17 0x21d803fc3 0xd18ccad1870015c7,tp17 0x218803683 0xd00ca2f1840012c7,tp17 0x19500000482 0x124e0000242]
theorem nzs3:JointPlan 14 7 0x24dc01ed8b70000 9 5 5020000000000000:=planned (x:=165876561494) (y:=4991325301) (ready.attach naj6 nzw1) (Aster71.Swell.naa0 Kq) Kq
def nzw2:List (Tiers×Tiers):=[tp17 0x27061e0bc17420a03c38ee00043ca 0x15061576009680727421e8000178a,tp17 0x1f4c18538126e081bc2dd40001c8a 0xbf40b9581b6c0000b86,tp17 0x3411a1404c0f8820356212fb8000032d49 0x1beac0e4c80629f026200b47c800011789,tp17 0x20d7809ab4212d10001f84c5 0xed2106e80139ca8000b2a85,tp17 0x11ee580003c441 0xb4aa05b6a0acb380000fe85,tp17 0xbadb04db00a446000005245 0x6847800003081,tp17 0x11740ad8c247c0000bc6 0x15f20000642,tp17 0x10b8806f9a0eb96800015585 0x95c080000c881,tp17 0x23901bca43ca600052c6 0x255a0002dc2,tp17 0x1288bf0827a0039c7 0x181801e03,tp17 0x13b0bcb42840033c7 0x17d801983,tp17 0x1e4c0000582 0x12040000242]
theorem nzs4:JointPlan 15 7 0x3ab0da3bb08000 8 5 9280000000000000:=planned (x:=16387339435) (y:=9254787035) (ready.attach naj6 nzw2) (Aster71.Swell.naa0 Kq) Kq
def nzw3:List (Tiers×Tiers):=[tp17 0x19281909c306600039c6 0x128e11e2822420001b86,tp17 0x14541445c27240001886 0xeee0e7ac1bb00000bc6,tp17 0x10c610ae820400000b06 0xc480bea816c80000546,tp17 0x1d381d01c38220005e86 0x279a0004142,tp17 0xf6ad800033d41 0xae2c000018141,tp17 0x97ca04db009412800004645 0x68df8000030c1,tp17 0x1f5e0000d82 0xbce0b9f016200000446,tp17 0xda00df341a9600004c6 0x12d40000342,tp17 0x354a00064c2 0x13ca13d9825980001f06,tp17 0x227004283 0xcc8ccad184801487,tp17 0x223803943 0xca8ca2f181001187,tp17 0x19d200004c2 0x12280000242]
theorem nzs5:JointPlan 15 7 85000000000000000 8 5 6015000000000000:=planned (x:=84867339435) (y:=5989787035) (ready.attach naj6 nzw3) (Aster71.Swell.naa0 Kq) Kq
def nzw4:List (Tiers×Tiers):=[tp17 0x18381909c2f7e0003806 0x141011e2823160001d06,tp17 0x13981445c266e0001806 0x10160e7ac1c520000c46,tp17 0x102410ae81fa40000a86 0xd3c0bea8174e0000586,tp17 0x1c181d01c370c0005bc6 0x288000042c2,tp17 0x1e4e0000cc2 0x16360000642,tp17 0x942704db00924b800004505 0x6a4b800003181,tp17 0x1ed20000d42 0xc9a0b9f0168e0000486,tp17 0xd4e0df341a440000486 0x13120000342,tp17 0x34800006342 0x14de13d98262e0002046,tp17 0x21e004183 0xd80ccad18b001547,tp17 0x219003803 0xd68ca2f188801247,tp17 0x195800004c2 0x12800000242]
theorem nzs6:JointPlan 15 7 0x24dc01ed8b70000 8 5 0xb94f3e5f7c000:=planned (x:=165867339435) (y:=3234787035) (ready.attach naj6 nzw4) (Aster71.Swell.naa0 Kq) Kq
def nzw5:List (Tiers×Tiers):=[tp17 0x18481909c2f8c0003986 0x12c011e28225c0001ac6,tp17 0x13a41445c267a0001886 0xf140e7ac1bc40000b86,tp17 0x103010ae81fb00000b06 0xc680bea816da0000506,tp17 0x71074070dc800187 0x9f000103,tp17 0xf2ae0000340c1 0xae9a000017601,tp17 0x94809b60124e0000146 0xd2200000c2,tp17 0x1edc0000d82 0xbe80b9f0162e0000446,tp17 0xd520df341a4a00004c6 0x12da0000342,tp17 0x348e00065c2 0x13ea13d9825a80001e06,tp17 0x21f004343 0xce0ccad1850013c7,tp17 0x21a0039c3 0xcc0ca2f1818010c7,tp17 0x196200004c2 0x12300000202]
theorem nzs7:JointPlan 16 7 0x24dc01ed8b70000 7 5 4740000000000000:=planned (x:=165858117377) (y:=4718248769) (ready.attach naj6 nzw5) (Aster71.Swell.naa0 Kq) Kq
def nzw6:List (Tiers×Tiers):=[tp17 0x2ba0216281df010b143a7800048ca 0x19b01a3b0118010b140a8407274223800014ce,tp17 0x22fe1b07817d60d83c2f080001eca 0x1308134e80b0009a741ba8000098a,tp17 0x747f82c7c02dc0a0ed401183003b501381000003424d 0x1f4f40fe340909203f8c0b608800010609,tp17 0x263fb0b9a4221f400021a105 0x3196218dcc0be060424c13c6b000090709,tp17 0x16a80fff424ca0000c06 0x15c000005c2,tp17 0x94e0679414e80000186 0x4e0049fc0d1a0000086,tp17 0x14600d040256e0000cc6 0x9d0094c0161a0000406,tp17 0xd4c094cc1dfa0000606 0x6f806a4812d00000206,tp17 0x252a1bca43e0a0005a46 0x258e0002ac2,tp17 0x15b8e53d28a003e07 0xa88a3be1840012c7,tp17 0x1540bcb4297003987 0x91086ca180001047,tp17 0x1f300000602 0x12200000202]
theorem ne93:JointPlan 17 7 0x3ab0da3bb08000 6 5 4650000000000000:=planned (x:=16368895318) (y:=4631710502) (ready.attach naj6 nzw6) (Aster71.Swell.naa0 Kq) Kq
end
section
def nz5g:List Coupon:=[⟨46634,19468,82969,0x107000000000000000,⟨43114,422,3683086,0x31275b365f7a13a⟩,blank,blank⟩,⟨90894,39153,127251,0xf54c00000000000000,⟨84672,808,3891193,0x308857a275c4a3c2⟩,blank,blank⟩,⟨49781,21962,104413,0x18003b000000000000,⟨47091,443,4174703,0x4c1900ac5cf8133⟩,blank,blank⟩,⟨107909,49666,180273,0x2800000000000000000,⟨103526,977,4367504,0x7582fad5357226f1⟩,blank,blank⟩,⟨69629,33218,133113,0x800000000000000000,⟨67577,628,4603832,0x169b1c316718bcfb⟩,blank,blank⟩,⟨37999,19583,74995,0xe5c00000000000000,⟨37515,346,4884630,0x2709713e3be7cdd⟩,blank,blank⟩,⟨168573,100236,239645,0x20da0000000000000000,⟨171604,1606,5244857,0x53769f592648a928e⟩,blank,blank⟩,⟨120751,77281,152126,0xa400000000000000000,⟨125647,1131,5764137,0x1b529f6c15c17bf0c⟩,blank,blank⟩,⟨227000,141926,317800,0x77000000000000000000,⟨242472,2069,6465617,0x160b726b3d06e2756d⟩,blank,blank⟩,⟨35000,20157,35000,0x130000000000000000,⟨37005,302,6598358,0x2b6a6cd341efddf⟩,blank,blank⟩]
theorem na3K:ready 25 12 3276775 nz5g=true :=Kq
def nz5m:List (Tiers×Tiers):=[tp17 0xea14049000b8c580000a845 0xaa320490009d94800005ec5,tp17 0x1e6416f0c128a07a582c0200023ca 0x11ba0f4b426b800016c6,tp17 0x54ff81c988230b8098800e8e7026200daf080000fa0d 0x202560e4c409c58039300b507000008289,tp17 0x20d21366839ba0006546 0x17021366831b20003786,tp17 0x18be0e6ac27fa00014c6 0x112a0e6ac21aa0000b06,tp17 0xea8c043fe0bd0a800009605 0xa16a043fe09e88000004c85,tp17 0xd5082841b9801487 0x9608284187000ac7,tp17 0x9b864a014d8006c7 0x71064a012a800387,tp17 0x14e8ddc2274004dc7 0xf68ddc2229802747,tp17 0x154600002c2 0x135800001c2]
theorem nz5h:JointPlan 19 6 0x324e71ea050000 6 6 0x2bff2eb0e60000:=planned (x:=14048435241) (y:=12346953906) (ready.attach na3K nz5m) (Aster71.Swell.naa0 Kq) Kq
def nz5n:List (Tiers×Tiers):=[tp17 0xd4d4046f80c84380000a7c5 0x7c69032b207c8c000005345,tp17 0x15d20ede8305e0002806 0xd480a9ec1eea00014c6,tp17 0x2b9a410ae40ef33042b80e9c180000f3c9 0x82f402fa808d42800008645,tp17 0x1d7612dc83ec00006486 0x113c0d79027600003386,tp17 0x15040c9d82afc0001446 0xbca0902c1a720000a46,tp17 0xc5f603b7e0caa6800009085 0x6d8f02a7e07c5e8000048c5,tp17 0x1150e4671e5001287 0x139800e43,tp17 0xcf0b018170800607 0x8087dc80f1000387,tp17 0x12b0d7992b0004947 0xb0899ff1bc002847,tp17 0x17ae00002c2 0xfa400001c2]
theorem nfe1:JointPlan 12 7 0x3ab0da3bb08000 13 5 6100000000000000:=planned (x:=16412388541) (y:=6056901411) (ready.attach na3K nz5n) (Aster71.Swell.naa0 Kq) Kq
def nz5o:List (Tiers×Tiers):=[tp17 0xe9c09db8197000002c6 0x7ce070a80f540000146,tp17 0x169d9076f4187e30000a7145 0xc5d0054f60f44200004e385,tp17 0x2cd7010ae40fb21042b80ee43000010249 0x77de02fa808ad6000007d45,tp17 0x1eb012dc83fb20006986 0xffa0d79026da0003046,tp17 0x15fe0c9d82bba0001546 0xae20902c1a100000986,tp17 0xcf5f03b7e0ce3e8000098c5 0x655902a7e07aa7800004405,tp17 0x46d63919c7aac004d506 0x4d920036182,tp17 0xd38b018174800647 0x7d07dc80ef000347,tp17 0x1360d7992b8804d47 0xa7899ff1b8002607,tp17 0x17e80000302 0xf860000182]
theorem nz5i:JointPlan 13 7 0x3ab0da3bb08000 12 5 7965000000000000:=planned (x:=16403166482) (y:=7925363144) (ready.attach na3K nz5o) (Aster71.Swell.naa0 Kq) Kq
def nz5p:List (Tiers×Tiers):=[tp17 0xf1b804edc0cec880000b745 0x78c90385407995800004985,tp17 0x19dc11d7c31a00002ac6 0xd8e0cbe81e580001246,tp17 0x2b4a20f0340e6d9028080f2d88000115c9 0x15d400ab900594801c9808994000006689,tp17 0x8c05a891030001c7 0x46040ab09a8000c7,tp17 0x18e60f2342c7c0001606 0xbc60ad0019de00008c6,tp17 0xeb008ec81a3e0000286 0x6e2065fc0f3a0000106,tp17 0xe1098441f1001547 0x7386cc3135000987,tp17 0xa507565178800707 0x57853da0ee000347,tp17 0x165102b82c1804f47 0xbc0b8cc1b58022c7,tp17 0x18220000302 0xf760000182]
theorem nz5j:JointPlan 14 7 0x3ab0da3bb08000 11 5 9280000000000000:=planned (x:=16393944423) (y:=9243824878) (ready.attach na3K nz5p) (Aster71.Swell.naa0 Kq) Kq
def nz5q:List (Tiers×Tiers):=[tp17 0x1002f052cc0d21e80000bfc5 0x7bfd03b240793e0000046c5,tp17 0x1aa811d7c32440002c86 0x12d8131e008a6065f41e460000f8a,tp17 0x2c9d6dc0f0340f4943c028080f7820e000012585888 0x2b5072c157200fc3ee007260056821201c98089257a800005a7e28c,tp17 0x242416a2441a40007186 0x112e102ac267c0002ac6,tp17 0x19de0f2342d420001706 0xb9e0ad0019cc0000886,tp17 0xf457047640d59c00000a5c5 0x6cb4032fe07974000003bc5,tp17 0xe9098441f7001647 0x7286cc3134800907,tp17 0xaa8756517c800747 0x56853da0ed800307,tp17 0x170102b82ca805347 0xba8b8cc1b4802107,tp17 0x185c0000342 0xf720000182]
theorem nz5k:JointPlan 15 7 0x3ab0da3bb08000 10 5 9280000000000000:=planned (x:=16384722365) (y:=9247286612) (ready.attach na3K nz5q) (Aster71.Swell.naa0 Kq) Kq
def nz5r:List (Tiers×Tiers):=[tp17 0x10c280552a0d58180000c885 0x1404e0a23805cce0288e078dd800003b09,tp17 0x1b7611d7c32ec0002e86 0x12ba131e00862065f41e340000eca,tp17 0x6168c215c827e8e0b1ec106af02c7a0fc3f80001254d 0x2f14017d4010c8807f140573401fc4088ac80000554d,tp17 0x256416a2442a200076c6 0x10f4102ac26620002906,tp17 0x1c2210d202e0a0001806 0xc700c03819b80000806,tp17 0x109e504f520d96180000ad45 0x7491038a80791d000003885,tp17 0xf1098441fd001747 0x7106cc3134000887,tp17 0x2bdc1d5946024001de86 0x154c14f683b32000b0c6,tp17 0x17b102b82d3805787 0xb90b8cc1b4001f87,tp17 0x18980000342 0xf6c0000182]
theorem nz5l:JointPlan 16 7 0x3ab0da3bb08000 9 5 9385000000000000:=planned (x:=16375500306) (y:=9355748345) (ready.attach na3K nz5r) (Aster71.Swell.naa0 Kq) Kq
end
section
def nxs9:List Coupon:=[⟨407169,159210,566644,0xda400000000000000000,⟨360850,3859,2795180,0x36525d338482ca0202⟩,blank,blank⟩,⟨717415,286373,973087,0x8b1400000000000000000,⟨643118,6688,3037604,0x233839ac1c6244f10cb⟩,blank,blank⟩,⟨617897,254543,832566,0x617c00000000000000000,⟨557638,5696,3189177,0x150aeaa27d2675efc7b⟩,blank,blank⟩,⟨721686,300370,996674,0xaa2800000000000000000,⟨657348,6599,3378802,0x29062b45ba0bb75b794⟩,blank,blank⟩,⟨715919,306657,979005,0xc4f800000000000000000,⟨656901,6569,3497365,0x2ac135a49580e13acd6⟩,blank,blank⟩,⟨796496,347520,1073698,0x13bb800000000000000000,⟨739556,7436,3645608,0x4561997b857726425c8⟩,blank,blank⟩,⟨414177,186642,570423,0x16f000000000000000000,⟨389187,3894,3830957,0x58d5d64c30a37772dc⟩,blank,blank⟩,⟨636325,299395,825084,0xba8800000000000000000,⟨603212,6045,3946821,0x224af5a598053c8afd5⟩,blank,blank⟩,⟨677677,327979,887523,0x1044000000000000000000,⟨647648,6438,4091711,0x2fa5e08c3fbcb45d5c2⟩,blank,blank⟩,⟨644384,325406,803576,0xc8e000000000000000000,⟨623414,6178,4272841,0x2b8af083d9d0e5c6175⟩,blank,blank⟩,⟨740616,411930,993151,0x1d06c00000000000000000,⟨732631,7379,4499285,0x5f89b43892a04f30a38⟩,blank,blank⟩,⟨797531,481909,975480,0x3992800000000000000000,⟨808129,8189,4782361,0x9e4ccfc6b799a52624d⟩,blank,blank⟩,⟨646444,415168,821055,0x2363400000000000000000,⟨660331,6547,4993352,0x4f9bb082b77dbafce5f⟩,blank,blank⟩]
theorem nxt0:ready 16 12 2097136 nxs9=true :=Kq
def nxt2:List (Tiers×Tiers):=[tp17 0x14f963610af0b1b0247005ecb 0x20e163611888b1b02f5007b8b,tp17 0x2be2e9c3169174e141883cf4b 0x4032e9c32db174e154a84e20b,tp17 0x14094b6f3a402cf87 0x28494b6f4b0034847,tp17 0x278a9e7814894f3c44c046b0b 0x3579f6da592063787,tp17 0x18198f4b46305b5c7 0x30818f4b5a58699c7,tp17 0x1b49c4804f8094187 0x3591c4806550a7a07,tp17 0x1891a09c0cb8d04e2ab809d0b 0x2001387536680d207,tp17 0x176985d644784c187 0x55606e703,tp17 0x1999ab0e4b006ac47 0x5d70997c3,tp17 0x1959a7b44a6063807 0x2d41a7b45b2865607,tp17 0x200a185e5e28ea507 0x38f2185e7328e61c7,tp17 0x254a737c6e1197307 0x82b201f83,tp17 0x5ed92fcc3 0x711906683]
theorem nxt1:JointPlan 12 6 0x30d98d59a960000 4 6 0xcca2e51310000:=planned (x:=219936608727) (y:=3571774403) (ready.attach nxt0 nxt2) (Aster71.Swell.naa0 Kq) Kq
end
section
def nxB5:List Coupon:=[⟨209096,82594,432462,0x12560000000000000000,⟨186906,2078,2800499,0x3a96fcf7533f6f97a⟩,blank,blank⟩,⟨767658,313761,1507264,0xa80c00000000000000000,⟨702668,7623,3188220,0x2f20a3b633902d7e754⟩,blank,blank⟩,⟨689723,292991,1306406,0x824400000000000000000,⟨639452,6788,3430583,0x225aa5cf68db6dd6983⟩,blank,blank⟩,⟨730651,322630,1365637,0xd70c00000000000000000,⟨684733,7251,3582078,0x2fd32eb707517ecb0a6⟩,blank,blank⟩,⟨391205,177664,726166,0x133000000000000000000,⟨370848,3887,3771479,0x446dc07930e95b7f3e⟩,blank,blank⟩,⟨787763,371475,1471919,0x1342000000000000000000,⟨758611,7891,4008282,0x4e9509acaa1cecf1ece⟩,blank,blank⟩,⟨759135,386875,1378916,0x1280c00000000000000000,⟨749693,7851,4304320,0x530636efbc49b87eea3⟩,blank,blank⟩,⟨800045,473779,1309689,0x23d0c00000000000000000,⟨815608,8589,4674379,0x936cb55d4b33b09bab6⟩,blank,blank⟩,⟨778862,504660,1222953,0x348a000000000000000000,⟨817729,8431,5136991,0xaa42265aa7ea9dba5e9⟩,blank,blank⟩,⟨502838,344201,744342,0xefa000000000000000000,⟨526658,5186,5350020,0x220d51f4bd37f50f795⟩,blank,blank⟩]
theorem nxB6:ready 19 11 2490349 nxB5=true :=Kq
def nxB8:List (Tiers×Tiers):=[tp17 0x20261f5dc5974002a206 0x4614001f382,tp17 0x3d23fd5b314331151ab9988a1118cc4554d8610d3 0x2ee1d2e82740e97441584700b,tp17 0x35537a291c19bd144f284f98b 0x2eb9fcaa2420fe553c6032acb,tp17 0x1ec9ea1b571887e47 0x26d1180f41e84f287,tp17 0x10e90de32ff80c247 0x15089a382428070c7,tp17 0x3a1bc7611ee1e3b06438b738b 0x2e919e974b707ce87,tp17 0x4afceb5b3c53ef7c1fd1f7be1340fbdf6838b0c13 0x3d3acfa12e89afc727688fed4d00774cf,tp17 0x5b6e063f37939d59163934737f4162e8f 0x46e37148344a10c52a48b0415a80da24f,tp17 0x2e62fea0876a1fe07 0x2fe9b6125f1128c07,tp17 0x5c50a1a43 0x40984dfc3]
theorem nxB7:JointPlan 10 7 0x1ca4cd108068000 9 4 0x775f05a074000:=planned (x:=128923388366) (y:=2088292412) (ready.attach nxB6 nxB8) (Aster71.Swell.naa0 Kq) Kq
end
section
def nxD1:List Coupon:=[⟨552681,223648,618931,0x3dfc00000000000000000,⟨498268,5059,3194109,0xd05000edbb4f2c0131⟩,blank,blank⟩,⟨649750,267839,729641,0x7a8800000000000000000,⟨590917,5878,3388238,0x1a7c7ae9d6aac99dcf8⟩,blank,blank⟩,⟨659544,276279,719158,0x902c00000000000000000,⟨603216,5933,3509595,0x1d83973a058c0fc055b⟩,blank,blank⟩,⟨689822,295219,752949,0xafa000000000000000000,⟨638617,6322,3661357,0x25a50ec0c82659b46e5⟩,blank,blank⟩,⟨704235,304690,777511,0xdabc00000000000000000,⟨653963,6387,3756221,0x2a52ae0e094e0487e8e⟩,blank,blank⟩,⟨792057,349269,857244,0x170f800000000000000000,⟨739536,7149,3874824,0x477ee866e0607359251⟩,blank,blank⟩,⟨775677,349499,839881,0x15b7000000000000000000,⟨732687,7116,4023106,0x4618efb6581057f643f⟩,blank,blank⟩,⟨663653,307813,721734,0xc57800000000000000000,⟨633817,6114,4208465,0x28d73ec60ca8cf7500a⟩,blank,blank⟩,⟨646980,311763,688255,0xbbb800000000000000000,⟨626992,6014,4440243,0x2923d5b8592e812bba1⟩,blank,blank⟩,⟨721877,373081,747609,0x1dc6400000000000000000,⟨704529,6691,4585130,0x4b1177e3652d53b55cc⟩,blank,blank⟩,⟨362103,198871,366917,0x23ec00000000000000000,⟨357890,3396,4766329,0x5854fff7c36b5fab0d⟩,blank,blank⟩,⟨705717,415016,711935,0x2dd4000000000000000000,⟨708662,6716,4992928,0x5e8fc8e7f280010f0be⟩,blank,blank⟩,⟨657683,407658,659686,0x284a400000000000000000,⟨672468,6329,5276217,0x528aa432bd498a0d958⟩,blank,blank⟩,⟨661970,430979,668870,0x2ff4400000000000000000,⟨687081,6294,5630448,0x62148604b156b2e6b47⟩,blank,blank⟩,⟨618499,422134,659215,0x2a6ac00000000000000000,⟨654404,5827,6063356,0x56e8b1683267df75c93⟩,blank,blank⟩]
theorem nc6Q:ready 22 12 2883562 nxD1=true :=Kq
def nxD4:List (Tiers×Tiers):=[tp17 0x1d71f3360f58f99b33381654b 0x3339f3362870f99b46d02628b,tp17 0x2912b97f15195cbf3d502d48b 0x428ab97f32895cbf55084d40b,tp17 0x2a5acf7a15b967bd3f40327cb 0x3819dfa656e05bb87,tp17 0x26da92f81421497c43904044b 0x420a92f83389497c5c206ae4b,tp17 0x1f6a10f945c054f47 0x3da210f95fa082fc7,tp17 0x22c248b64ff090547 0x44c248b66ce0dc0c7,tp17 0x2dfb0c2117c186104ff87864b 0x43da49196c30d5b07,tp17 0x2882af1514e9578a46704694b 0x3b72034f5f087c6c7,tp17 0x2902b7e615195bf3475047acb 0x4322b7e633515bf35f087180b,tp17 0x1d09e5c85550a8687 0x7051303c3,tp17 0xf7102f22d780ce07 0x3b1016c43,tp17 0x5ed94a703 0x7a098e403,tp17 0x5d2924583 0x76f15c643,tp17 0x62795c343 0x7df99e5c3,tp17 0x608132683 0x7d096ffc3]
theorem nxD2:JointPlan 12 6 0x2752f82fdb8c000 10 6 0xd686ed961e000:=planned (x:=177032537729) (y:=3718556868) (ready.attach nc6Q nxD4) (Aster71.Swell.naa0 Kq) Kq
def nxD5:List (Tiers×Tiers):=[tp17 0x1d61f3360f30f99b3320163cb 0x3489f3362a00f99b47f02734b,tp17 0x2b02dc5f1eda0b1f0d40d13f3d38298cf 0x40a273bf331939df56684f50b,tp17 0x2a42cf7a159167bd3f20324cb 0x39c9dfa658405de07,tp17 0x26c292f813f1497c4378400cb 0x43aa92f83579497c5d886db0b,tp17 0x1f4a10f945a054b87 0x3f7a10f9611886047,tp17 0x229a48b64fd08ff07 0x46d248b66e88e1087,tp17 0x2ddb0c21179186104fd877f8b 0x45e249196dd0da7c7,tp17 0x2862af1514b9578a4650464cb 0x3d32034f60707f2c7,tp17 0x28e2b7e614f15bf347384770b 0x44b2b7e635295bf360687448b,tp17 0x1ce1e5c85530a8047 0x71d934603,tp17 0xf6102f22d680cdc7 0x3bd017103,tp17 0x5eb94a003 0x7b9193403,tp17 0x5d0923f43 0x786960b03,tp17 0x62595bc43 0x7f89a3803,tp17 0x606132003 0x7ea174ac3]
theorem nxD3:JointPlan 12 6 0x30d98d59a960000 10 6 0xcca2e51310000:=planned (x:=219932537729) (y:=3544556868) (ready.attach nc6Q nxD5) (Aster71.Swell.naa0 Kq) Kq
def nxD6:List (Tiers×Tiers):=[tp17 0x1d81f3360f70f99b334016fcb 0x2b997669456027007,tp17 0x2922b97f15395cbf3d602ea0b 0x4092b97f30315cbf534048a0b,tp17 0x2a6acf7a15d167bd3f5033fcb 0x35e9dfa6551856987,tp17 0x26ea92f81441497c43a04244b 0x37e9ee3a5a406d5c7,tp17 0x18098cbb45d05aec7 0x35698cbb5da87ecc7,tp17 0x1b81c6c750009a407 0x3c49c6c76aa8d4a47,tp17 0x22da4919500892207 0x412249196a00c9507,tp17 0x2892af151501578a468048e4b 0x390a034f5d1875147,tp17 0x2912b7e615395bf347604a20b 0x40f2b7e630b95bf35d286a34b,tp17 0x1d29e5c85560ae587 0x6e1921683,tp17 0xf8102f22d800d5c7 0x39e815a03,tp17 0x5ef1553c3 0x77b979843,tp17 0x5d392e443 0x74b949b43,tp17 0x629168b43 0x7b9187303,tp17 0x60993de83 0x7a715a283]
theorem ne8M:JointPlan 13 6 0x25ecdb1efa30000 9 6 0xce00240aa8000:=planned (x:=170726528159) (y:=3574566438) (ready.attach nc6Q nxD6) (Aster71.Swell.naa0 Kq) Kq
end
end Aster71.Swell
end
noncomputable section
namespace Aster71.Biv
section
def nxJ8:List Step:=[⟨3736,1769,3594,35,4200751,0xb12403ac6ef⟩,⟨3576,1739,3481,34,4367886,0xa0760c03e98⟩,⟨3359,1705,3311,32,4621284,9669988792327⟩,⟨3258,1799,3267,31,4998629,0x9b43fbecd91⟩,⟨1417,844,1440,13,5583781,467281241255⟩,⟨1378,887,1421,12,6320231,528737888637⟩,⟨1246,846,1296,10,7212258,426979743214⟩,⟨1637,1192,1753,13,7490028,1615324628841⟩]
theorem ne8W:walk 132023 31 11 4092713 nxJ8=true :=Kq
theorem nxJ9:Contact.JointCertificate 132023 10 6 0x324e71ea050000 21 5 0x257212fbeec000:=walked ne8W Kq Kq
theorem nxK0:Contact.JointCertificate 132023 11 6 0x324e71ea050000 20 5 0x264342083b2000:=walked ne8W Kq Kq
end
section
def nxK1:List Step:=[⟨3216,1230,2768,27,2552239,3791831223879⟩,⟨2934,1146,2550,25,2676920,2782404094482⟩,⟨3236,1253,2815,27,2756627,4093598994770⟩,⟨3196,1255,2805,27,2870528,4069600464892⟩,⟨2933,1189,2586,25,2939184,3089359364486⟩,⟨3078,1239,2718,26,2992220,3725785319042⟩,⟨2973,1207,2634,25,3071559,3328497391632⟩,⟨2950,1210,2626,25,3135131,3319072974614⟩,⟨3059,1256,2733,26,3190248,3876744145117⟩,⟨2607,1088,2336,22,3274377,2128712940285⟩,⟨3066,1281,2759,26,3341869,4123571795883⟩,⟨3143,1297,2824,26,3400882,4476905645141⟩,⟨3090,1309,2798,26,3496815,4454673724952⟩,⟨3073,1338,2796,26,3574314,4643394283272⟩,⟨2706,1189,2479,23,3695490,2880521187861⟩,⟨3057,1355,2814,26,3793456,4836797193045⟩,⟨2133,965,1975,18,3949703,1210055139150⟩,⟨2123,985,1988,18,4170755,1281316374665⟩,⟨1341,640,1263,11,4481084,220536534414⟩,⟨1296,697,1253,11,4927948,257076797152⟩,⟨1280,784,1274,11,5528354,340717572374⟩]
theorem na0r:walk 132023 18 13 2376414 nxK1=true :=Kq
theorem nxK2:Contact.JointCertificate 132023 15 7 0x24dc01ed8b70000 3 6 0xde5f17a5c8000:=walked na0r Kq Kq
theorem nxK3:Contact.JointCertificate 132023 13 7 0x186cc6acd4b0000 5 6 0xfcb9d0aabe000:=walked na0r Kq Kq
theorem nxK4:Contact.JointCertificate 132023 11 7 0x24dc01ed8b70000 7 6 5688000000000000:=walked na0r Kq Kq
theorem nxK5:Contact.JointCertificate 132023 12 7 0x24dc01ed8b70000 6 6 6144000000000000:=walked na0r Kq Kq
theorem nxK6:Contact.JointCertificate 132023 14 7 0x24dc01ed8b70000 4 6 6024000000000000:=walked na0r Kq Kq
theorem nxK7:Contact.JointCertificate 132023 16 7 0x24dc01ed8b70000 2 6 5688000000000000:=walked na0r Kq Kq
theorem nxK8:Contact.JointCertificate 132023 14 7 85000000000000000 4 6 7116000000000000:=walked na0r Kq Kq
theorem nxK9:Contact.JointCertificate 132023 16 7 85000000000000000 2 6 6918000000000000:=walked na0r Kq Kq
theorem nxL0:Contact.JointCertificate 132023 15 7 85000000000000000 3 6 7218000000000000:=walked na0r Kq Kq
end
section
def nxL1:List Step:=[⟨2955,1155,2565,25,2674724,2865427406797⟩,⟨2956,1165,2580,25,2775561,2954734674091⟩,⟨2829,1119,2481,24,2841885,2521473979133⟩,⟨2858,1139,2508,24,2893208,2679238277419⟩,⟨2836,1137,2503,24,2966088,2656855546434⟩,⟨2639,1061,2329,22,3012405,2012811870217⟩,⟨2839,1160,2520,24,3081604,2807950404935⟩,⟨2737,1116,2434,23,3135498,2431862077266⟩,⟨2837,1162,2532,24,3179063,2850388196269⟩,⟨2860,1183,2557,24,3247355,3024355838407⟩,⟨2719,1138,2441,23,3298740,2543744025985⟩,⟨2753,1144,2476,23,3375024,2662589191819⟩,⟨2761,1157,2489,23,3439737,2757813419406⟩,⟨2733,1159,2481,23,3538295,2744742203918⟩,⟨2648,1125,2407,22,3617475,2448675049506⟩,⟨2243,986,2059,19,3739951,1366364516318⟩,⟨2608,1158,2403,22,3842786,2582217552067⟩,⟨2152,975,1994,18,4003786,1265386425278⟩,⟨2049,942,1915,17,4232900,1097611900431⟩,⟨1237,595,1165,10,4558291,163116827052⟩,⟨1493,818,1460,13,5018645,478694308927⟩,⟨930,581,931,8,5698874,99077851911⟩,⟨1894,1297,1410,0,5706688,2205836902639⟩]
theorem nas0:walk 132023 19 13 2508437 nxL1=true :=Kq
theorem nxL2:Contact.JointCertificate 132023 4 7 0x3ab0da3bb08000 15 6 9006000000000000:=walked nas0 Kq Kq
theorem nxL3:Contact.JointCertificate 132023 15 7 0x24dc01ed8b70000 4 6 0xde5f17a5c8000:=walked nas0 Kq Kq
theorem nxM4:Contact.JointCertificate 132023 13 7 0x186cc6acd4b0000 6 6 0xfcb9d0aabe000:=walked nas0 Kq Kq
theorem nxN2:Contact.JointCertificate 132023 8 7 0x3ab0da3bb08000 11 6 7512000000000000:=walked nas0 Kq Kq
theorem nxN3:Contact.JointCertificate 132023 5 7 0x3ab0da3bb08000 14 6 9726000000000000:=walked nas0 Kq Kq
theorem nxN4:Contact.JointCertificate 132023 11 7 0x24dc01ed8b70000 8 6 5688000000000000:=walked nas0 Kq Kq
theorem nxN5:Contact.JointCertificate 132023 9 7 0x3ab0da3bb08000 10 6 7374000000000000:=walked nas0 Kq Kq
theorem nxN6:Contact.JointCertificate 132023 6 7 0x3ab0da3bb08000 13 6 9726000000000000:=walked nas0 Kq Kq
theorem nxN7:Contact.JointCertificate 132023 3 7 0x3ab0da3bb08000 16 6 0x2b87210bc9c000:=walked nas0 Kq Kq
theorem nxN8:Contact.JointCertificate 132023 7 7 0x1e32b4789740000 12 6 9726000000000000:=walked nas0 Kq Kq
theorem nxL4:Contact.JointCertificate 132023 7 7 0x3ab0da3bb08000 12 6 9786000000000000:=walked nas0 Kq Kq
theorem nxL5:Contact.JointCertificate 132023 12 7 0x24dc01ed8b70000 7 6 6144000000000000:=walked nas0 Kq Kq
theorem nxL6:Contact.JointCertificate 132023 12 7 0x3ab0da3bb08000 7 6 7374000000000000:=walked nas0 Kq Kq
theorem nxL7:Contact.JointCertificate 132023 7 8 0x4313428d5c0000 12 5 0x23cfb4e3560000:=walked nas0 Kq Kq
theorem nxL8:Contact.JointCertificate 132023 6 8 0x4313428d5c0000 13 5 0x23cfb4e3560000:=walked nas0 Kq Kq
theorem nxL9:Contact.JointCertificate 132023 11 7 0x2315429b2830000 8 6 7320000000000000:=walked nas0 Kq Kq
theorem nxM0:Contact.JointCertificate 132023 11 7 0x3ab0da3bb08000 8 6 7374000000000000:=walked nas0 Kq Kq
theorem nxM1:Contact.JointCertificate 132023 5 8 0x4313428d5c0000 14 5 0x24384c697c3000:=walked nas0 Kq Kq
theorem nxM2:Contact.JointCertificate 132023 14 7 0x24dc01ed8b70000 5 6 6024000000000000:=walked nas0 Kq Kq
theorem nxM3:Contact.JointCertificate 132023 16 7 0x24dc01ed8b70000 3 6 5688000000000000:=walked nas0 Kq Kq
theorem nxM5:Contact.JointCertificate 132023 4 8 0x4313428d5c0000 15 5 0x24384c697c3000:=walked nas0 Kq Kq
theorem nxM6:Contact.JointCertificate 132023 12 7 0x2315429b2830000 7 6 7320000000000000:=walked nas0 Kq Kq
theorem nxM7:Contact.JointCertificate 132023 10 7 0x3ab0da3bb08000 9 6 0x27c6b3e2e7c000:=walked nas0 Kq Kq
theorem nxM8:Contact.JointCertificate 132023 14 7 85000000000000000 5 6 7116000000000000:=walked nas0 Kq Kq
theorem nxM9:Contact.JointCertificate 132023 16 7 85000000000000000 3 6 6918000000000000:=walked nas0 Kq Kq
theorem nxN0:Contact.JointCertificate 132023 15 7 85000000000000000 4 6 7218000000000000:=walked nas0 Kq Kq
theorem nxN1:Contact.JointCertificate 132023 10 7 0x195026560650000 9 6 0x27bbc9eb2b0000:=walked nas0 Kq Kq
end
section
def nxV9:List Step:=[⟨3382,1214,2654,27,1108740,3709221450656⟩,⟨3404,1243,2757,27,1642327,4241671260709⟩,⟨2004,737,1637,15,1949559,530469365810⟩,⟨2986,1128,2481,23,2180333,2853149226636⟩,⟨2010,763,1693,15,2524555,613483537359⟩,⟨2793,1076,2383,21,2746126,2431340262568⟩,⟨3477,1363,2991,26,2923808,6180845053023⟩,⟨1934,766,1676,14,3193509,616243460968⟩,⟨2345,989,2072,18,3393729,1545357067627⟩,⟨1873,795,1670,14,3688252,655339797089⟩,⟨3302,1463,2973,25,3745014,7075467809024⟩]
theorem nxW0:walk 132023 6 15 792138 nxV9=true :=Kq
theorem nxW1:Contact.JointCertificate 132023 3 9 0x4b75aadf078000 3 6 8862000000000000:=walked nxW0 Kq Kq
end
end Aster71.Biv
end
noncomputable section
namespace Aster71.Swell
section
def nx0a:List Coupon:=[⟨616497,234167,1598737,0x2fa400000000000000000,⟨535996,7647,1882962,0xc2ba1f8109cd4df23f⟩,blank,blank⟩,⟨544549,211057,1453828,0x191000000000000000000,⟨480936,6767,2076810,0x7fdfd4b01682f4aecb⟩,blank,blank⟩,⟨593132,234124,1566771,0x25dc00000000000000000,⟨528177,7317,2197995,0xbeb0ca6eb203cc0915⟩,blank,blank⟩,⟨631801,253629,1624912,0x38fc00000000000000000,⟨564908,7716,2273765,0x101376a3d66a92c9994⟩,blank,blank⟩,⟨736747,298085,1874449,0x679400000000000000000,⟨661556,8852,2368627,0x1eb7d5346936edc95a2⟩,blank,blank⟩,⟨452009,186200,1203339,0xe35c0000000000000000,⟨410733,5518,2487278,0x49c0e371c13ab69524⟩,blank,blank⟩,⟨667434,280842,1704108,0x57cc00000000000000000,⟨608793,8074,2561446,0x172a0058b9797ebff78⟩,blank,blank⟩,⟨693264,297400,1884416,0x63e000000000000000000,⟨638965,8535,2654164,0x1c81857a27a50cf224f⟩,blank,blank⟩,⟨737001,321003,1864220,0x754000000000000000000,⟨683305,8955,2770097,0x26533d084c9e12a5a30⟩,blank,blank⟩,⟨740770,335611,1864570,0xa30800000000000000000,⟨694969,9279,2842608,0x2aebac3adf506fb558e⟩,blank,blank⟩,⟨789910,362044,1985599,0xd9c800000000000000000,⟨743085,9714,2933275,0x39bc0a87c42b59273b0⟩,blank,blank⟩,⟨762808,360634,1861059,0xcd8800000000000000000,⟨727848,9628,3046670,0x3698fb1e15b457a2ba5⟩,blank,blank⟩,⟨795488,395552,1898623,0xff0400000000000000000,⟨768348,10114,3188444,0x496c251fa8a7f86f069⟩,blank,blank⟩,⟨755405,406640,1746362,0xfa4c00000000000000000,⟨743270,9818,3365664,0x48898d30150e6bdcb6f⟩,blank,blank⟩,⟨751308,452612,1702970,0x1727800000000000000000,⟨758859,10132,3587202,0x5d157911ce7646c8e52⟩,blank,blank⟩,⟨470248,304248,1011026,0x5b8400000000000000000,⟨482088,6412,3745014,0x11030dac87ca314e092⟩,blank,blank⟩]
theorem ne8Y:ready 12 9 1572852 nx0a=true :=Kq
def nx0d:List (Tiers×Tiers):=[tp17 0x1bd930e73ab021987 0xce898731c280ad87,tp17 0x254a25a0191912d034f812a0b 0x121112d00ba8896819680604b,tp17 0x292a61b21b8130d93ab01b68b 0xcd0986c1c200a747,tp17 0x1d594a3f3f682adc7 0xdb8a51f1e680e207,tp17 0x224184214a8850d47 0x194184211008c21023b016c0b,tp17 0x744067e80511033f40ba96029630a 0x2e4226f70594000f7406,tp17 0x1fc96dae46103c687 0x21901b643,tp17 0x21f9833d4a784aac7 0x1000c19e23a019347,tp17 0x37c343f223b9a1f94fd853c8b 0x10e8d0fc264821787,tp17 0x24b1b4fe53186ef47 0x27f034143,tp17 0x2769d76959b894107 0x2b0845b83,tp17 0x2681d59358d08af07 0x2ac042983,tp17 0x293a030a6100bb1c7 0x13e901852ec043e87,tp17 0x28fa117a6310baa87 0x214a117a13f908bd2fd83b40b,tp17 0x2bea4d566d78f4807 0x15a126ab3508620c7,tp17 0x493042303 0x238819543]
theorem nx0b:JointPlan 4 6 0x324e71ea050000 8 3 4854000000000000:=planned (x:=14138830801) (y:=4852120274) (ready.attach ne8Y nx0d) (Aster71.Swell.naa0 Kq) Kq
def nx0e:List (Tiers×Tiers):=[tp17 0x1b9130e73a7820647 0x1c500f403,tp17 0x251a25a018d112d034c811f0b 0xdd0b735198807207,tp17 0x28fa61b21b3930d93a801a64b 0xd18986c1c400b0c7,tp17 0x1d094a3f3f3829407 0xe08a51f1e880eec7,tp17 0x21e984214a484dc47 0x197984211060c21023d81810b,tp17 0x1ce99fa01408cfd02e8009f4b 0xbc89bdc167004187,tp17 0x1f716dae45d83a047 0x21b01ca43,tp17 0x2199833d4a3047a07 0x1060c19e23c81ab47,tp17 0x377b43f22359a1f94f985054b 0x1148d0fc267023747,tp17 0x2459b4fe52d06a3c7 0x2818369c3,tp17 0x2701d76959688d9c7 0x2b38492c3,tp17 0x2621d593589084c47 0x2ae845f03,tp17 0x28da030a60b8b2547 0x144901852ee8483c7,tp17 0x442422f5289a117a62c895a8b 0x300064a43,tp17 0x2b8a4d566d30e63c7 0x35308c3c3,tp17 0x49003ed83 0x23981aec3]
theorem nx0c:JointPlan 3 6 0x324e71ea050000 9 3 5085000000000000:=planned (x:=14139848551) (y:=5082850259) (ready.attach ne8Y nx0e) (Aster71.Swell.naa0 Kq) Kq
end
section
def nx0E:List Coupon:=[⟨401287,158997,1024173,0x928c0000000000000000,⟨359220,4928,2276160,0x28d9d775343f409b7f⟩,blank,blank⟩,⟨537009,217189,1368148,0x1aac00000000000000000,⟨485826,6449,2469989,0x8d4173a3273757cc86⟩,blank,blank⟩,⟨778674,324078,1984350,0x8f7800000000000000000,⟨710530,9332,2591184,0x2a39890357bc41cfd01⟩,blank,blank⟩,⟨448950,188605,1200387,0xebc00000000000000000,⟨415183,5441,2742682,0x4e3021d1ea8f6460a8⟩,blank,blank⟩,⟨733546,319953,1847510,0x95a400000000000000000,⟨683479,8914,2837375,0x2631a0aaae504f694ee⟩,blank,blank⟩,⟨322634,143092,796248,0x58000000000000000000,⟨302401,3872,2955748,0x1826e66fff100abd6f⟩,blank,blank⟩,⟨637823,291953,1557286,0x533800000000000000000,⟨607855,7863,3103752,0x194059920f57b134e4e⟩,blank,blank⟩,⟨610938,292051,1466414,0x466c00000000000000000,⟨590866,7575,3288854,0x17ffbe618520acd9202⟩,blank,blank⟩,⟨778877,410474,1755824,0x1a97c00000000000000000,⟨765259,9952,3404552,0x4f1f3817430c5f7a6f5⟩,blank,blank⟩,⟨709385,401873,1637050,0x1694000000000000000000,⟨706073,9150,3549256,0x40d8d8f6e450b5c3d48⟩,blank,blank⟩,⟨515321,310615,1179246,0x784400000000000000000,⟨520365,6680,3730164,0x15312baff73036be58d⟩,blank,blank⟩,⟨732104,465716,1567485,0x239b400000000000000000,⟨752379,9538,3956311,0x64604be69440a6cb683⟩,blank,blank⟩,⟨545725,364208,1187002,0xca3800000000000000000,⟨573155,7153,4239038,0x23e9a558a7ad346bf5d⟩,blank,blank⟩,⟨643800,444425,909348,0x1bbf000000000000000000,⟨563142,3702,4280016,0x4abf30a53a28d84c3ea⟩,blank,blank⟩]
theorem na6K:ready 15 9 1966065 nx0E=true :=Kq
def nx0K:List (Tiers×Tiers):=[tp17 0x1c419e0e1308cf072828066cb 0x8b867831320023c7,tp17 0xb01ca4f7086f475d5066f246b3052e617910db88050dd52 0x49f446b302f5623598683e019d24a,tp17 0x398b4bf425f1a5fa51d06820b 0x1499195126d8230c7,tp17 0x23b20e3d1dd9a4fe1518d27f1258693f2fc80b1d3 0xe50d27e09a0693f16a80398b,tp17 0x2499a09b50606cc87 0x1108d04d263821207,tp17 0x192974a21030ba5123e803a4b 0x111001c43,tp17 0x2cba8bae1e7145d748d83c14b 0x11a8f46122c015107,tp17 0x35cb2edf2c728be61db945f318e8a2f9489834813 0x158145f20de8a2f922a811e4b,tp17 0x64e144683 0x306865143,tp17 0x62a9123c3 0x2f4857043,tp17 0x4c085ae03 0x24781d643,tp17 0x7139ac743 0x36788d403,tp17 0x588097743 0x2aa032c43,tp17 0x6f714cfc3 0x34c06ef43]
theorem nx0F:JointPlan 7 6 0x324e71ea050000 8 3 4617000000000000:=planned (x:=14132956932) (y:=4615099504) (ready.attach na6K nx0K) (Aster71.Swell.naa0 Kq) Kq
def nx0L:List (Tiers×Tiers):=[tp17 0x1c199e0e12d8cf0728000634b 0x9106783134802607,tp17 0x267235981d4979101670bc8836b813ecf 0x12c91acc0e48bc880ab05e441a480690f,tp17 0x39434bf42591a5fa51886460b 0x1230d2fd272026dc7,tp17 0x23820e3d18e93bbe1210693f2fa00b08f 0x1139071e0c289ddf0898349f16d803acf,tp17 0x2441a09b501868b87 0x11a8d04d268023507,tp17 0x1008ba5123c8041c7 0x7d85d28113001647,tp17 0x32b2f84b20297c2548a039c4b 0xfc8be1222f8175c7,tp17 0x35932edf2431e8ec1888a2f948603404f 0x1a11976f11e8f4760bf8517c22e01250f,tp17 0x649938c83 0x30a86ac83,tp17 0x625907843 0x2f885c3c3,tp17 0x4bd0571c3 0x24a81f3c3,tp17 0x70f199cc3 0x36b8966c3,tp17 0x584890803 0x2ad036303,tp17 0x6f013ca43 0x352076ec3]
theorem nx0G:JointPlan 6 6 0x324e71ea050000 9 3 4572000000000000:=planned (x:=14134759803) (y:=4569829488) (ready.attach na6K nx0L) (Aster71.Swell.naa0 Kq) Kq
def nx0M:List (Tiers×Tiers):=[tp17 0x12a8cf0727e006fc7 0xdd8cf060920678313500220b,tp17 0x264235981d1179101620bc883688132cf 0x12d91acc0c608d661a50073cb,tp17 0x38f34bf42531a5fa514060a4b 0x1250d2fd273028c47,tp17 0x23520e3d18b13bbe11c8693f2f700a98f 0xea8d27e0a28693f16e00408b,tp17 0x23e1a09b4fd864b07 0x269030f43,tp17 0xfe0ba5123a803f07 0x7e05d28113801787,tp17 0x327af84b1fe17c2548603774b 0xfe0be12230818947,tp17 0x35532edf23f1e8ec1828a2f9482831c4f 0x15e945f20e90a2f922f01440b,tp17 0x64492d1c3 0x30b8701c3,tp17 0x6210fcf43 0x2f98611c3,tp17 0x4b98535c3 0x24b020f43,tp17 0x70a187203 0x36c89f203,tp17 0x580889883 0x2ad839683,tp17 0x6e912c703 0x35307e443]
theorem nx0H:JointPlan 5 6 0x324e71ea050000 10 3 5007000000000000:=planned (x:=14135777552) (y:=5004559473) (ready.attach na6K nx0M) (Aster71.Swell.naa0 Kq) Kq
def nx0N:List (Tiers×Tiers):=[tp17 0x6f306783849d233c1c9ee801706ca 0x4dd400d9c42,tp17 0x260a35981cd9791015d8bc883658126cf 0x13291acc0ce08d661a9007b4b,tp17 0x38ab4bf424d1a5fa50f85cf4b 0x1308d2fd27882b447,tp17 0x1d59a4fe1460d27f2f480a9cb 0x1189071e0c989ddf0938349f17100420f,tp17 0x2389a09b4f9060b07 0x26e033503,tp17 0xfb8ba51238803c87 0x8305d28115801907,tp17 0x323af84b1f917c2548283524b 0x1078be1223481a207,tp17 0x2bba8be61cc945f347e831c0b 0x1a71976f1278f4760cd0517c233014acf,tp17 0x640121983 0x310075fc3,tp17 0x61c8f2703 0x2fe0667c3,tp17 0x4b604fa43 0x24e022d43,tp17 0x705974a43 0x3710a8843,tp17 0x57d082a83 0x2b183cf43,tp17 0x6e211c583 0x35a086903]
theorem nx0I:JointPlan 4 6 0x324e71ea050000 11 3 4854000000000000:=planned (x:=14136795302) (y:=4851289458) (ready.attach na6K nx0N) (Aster71.Swell.naa0 Kq) Kq
def nx0O:List (Tiers×Tiers):=[tp17 0x1bb19e0e1248cf072798058cb 0x1388038c3,tp17 0x25da35981ca179101588bc88362811b0f 0xee8bc881aa008fc7,tp17 0x2471a5fa50b0687c7 0x1ca9a5fa1350d2fd27a826fcb,tp17 0x1d31a4fe1420d27f2f180a30b 0xf18d27e0ac8693f17280484b,tp17 0x2329a09b4f485cb07 0x270035743,tp17 0xf90ba51236803a07 0x8485d28116801a47,tp17 0x1f417c2547f03bc47 0x19597c2510b0be1223681774b,tp17 0x2b7a8be61c7145f347b02f70b 0x167945f20f68a2f9234816ccb,tp17 0x63b916283 0x31207b883,tp17 0x6180e7fc3 0x2ff86b7c3,tp17 0x4b284bf03 0x24f824a03,tp17 0x700962283 0x3730b1803,tp17 0x57907bc03 0x2b3040503,tp17 0x6db10c5c3 0x35c88e3c3]
theorem nx0J:JointPlan 3 6 0x324e71ea050000 12 3 5085000000000000:=planned (x:=14137813052) (y:=5082019443) (ready.attach na6K nx0O) (Aster71.Swell.naa0 Kq) Kq
end
section
def nx1l:List Coupon:=[⟨514278,201385,530554,0x2f3800000000000000000,⟨453643,4429,2995157,0x9555279321088cf5d7⟩,blank,blank⟩,⟨676103,270109,698065,0x879800000000000000000,⟨603799,5741,3268579,0x1e07c9226ec99733896⟩,blank,blank⟩,⟨717425,294449,717601,0xb0d400000000000000000,⟨646972,6039,3482684,0x294137e3f474201e04e⟩,blank,blank⟩,⟨432232,180569,449093,0x1c7000000000000000000,⟨393869,3689,3631423,0x5bcffcea44eae8c7a7⟩,blank,blank⟩,⟨505184,215044,506887,0x3d3400000000000000000,⟨462328,4299,3724447,0xb3eec0d44312304b28⟩,blank,blank⟩,⟨755116,324972,758781,0x1335c00000000000000000,⟨694050,6371,3840764,0x3a39ab6ba78a57fffe4⟩,blank,blank⟩,⟨538952,236228,541877,0x504400000000000000000,⟨500728,4620,3986268,0xff7ed650a446e69b40⟩,blank,blank⟩,⟨445625,197993,454075,0x247800000000000000000,⟨417069,3784,4168160,0x7d8919dcf8378b403f⟩,blank,blank⟩,⟨635063,295306,639182,0xc47800000000000000000,⟨600218,5492,4281903,0x23ffff64fb8e255fc2e⟩,blank,blank⟩,⟨361556,171649,366459,0x15fc00000000000000000,⟨343949,3116,4424170,0x403fc23d70e5b96244⟩,blank,blank⟩,⟨577391,284516,587649,0x9f0000000000000000000,⟨555272,5016,4602053,0x1cd04c14b78e85c18f8⟩,blank,blank⟩,⟨513186,266547,515283,0x72bc00000000000000000,⟨501081,4531,4824554,0x14986555781e8aaf46f⟩,blank,blank⟩,⟨776904,448712,803189,0x3318000000000000000000,⟨777814,7155,5102750,0x8b5ea35027b03dc082d⟩,blank,blank⟩,⟨763991,477194,768356,0x443ac00000000000000000,⟨779626,7069,5450496,0x9fcbf1305166d606137⟩,blank,blank⟩,⟨775999,509369,801445,0x6450c00000000000000000,⟨800323,7122,5706688,0xc2486a88c9b5a855ace⟩,blank,blank⟩]
theorem nx1m:ready 19 13 2490349 nx1l=true :=Kq
def nx1o:List (Tiers×Tiers):=[tp17 0x244263d812b931ec360812fcb 0x2b415da041381c3c7,tp17 0x340b6f421fa20f8e0cd8afda487837acf 0x47d2f1a7405a5aec33c12d762fd096bb57b04fed3,tp17 0x43dc7e3038b3be7d2d92feca226a3f1817c17f650dd8bfb24ef84341b 0x4d1b35903d59ecf03288a4505e806d94f,tp17 0x1bf1d63a0e90eb1d30700b68b 0x26112e4a3a5011087,tp17 0x13e146ac39a81b787 0x28e91801448821bc7,tp17 0x25fa7ab6572088fc7 0x430a200967c8aa607,tp17 0x1b99cd613f5025887 0x36320f4b2ad107a54ae82abcb,tp17 0x1ea2039a0fe101cd35180f78b 0x2dd9b9f22460dcf93f281500b,tp17 0x1b29c0994f2059287 0x366180835cc86b507,tp17 0xfc904c02e0009f87 0x1fb0df8036000c047,tp17 0x1a19b0354c3848647 0x33e172765908569c7,tp17 0x186194e9476034d47 0x2f095b1152383de87,tp17 0x28e2a9a378197c6c7 0x4cba48428891b5147,tp17 0x2b6ad4e77fa1c1147 0x8f0282983,tp17 0x884329a43 0x998b1b683]
theorem nx1n:JointPlan 10 7 0x1ca4cd108068000 9 6 0xb30e8870ae000:=planned (x:=128913979374) (y:=3099726390) (ready.attach nx1m nx1o) (Aster71.Swell.naa0 Kq) Kq
end
section
def nx3n:List Coupon:=[⟨233726,97787,291607,0x268f0000000000000000,⟨216109,2097,3718206,0x7a47f9bab9714dca7⟩,blank,blank⟩,⟨785686,339374,936807,0x14d8400000000000000000,⟨732692,6984,3912414,0x42b9fd293fbdcb1d7b8⟩,blank,blank⟩,⟨658698,290814,792891,0xaa2400000000000000000,⟨622148,5851,4155285,0x23931f83e1f15aa2135⟩,blank,blank⟩,⟨793739,365630,1755520,0x21f5000000000000000000,⟨757323,7117,4307092,0x5377c0987f0d5b6bb89⟩,blank,blank⟩,⟨645187,305544,731513,0xddf3c0000000000000000,⟨621773,5786,4496946,0x2788e29c13150fb695b⟩,blank,blank⟩,⟨587562,290499,1258348,0xc62800000000000000000,⟨574592,5319,4734337,0x1ea7e76594a5e22ef66⟩,blank,blank⟩,⟨725648,386119,1523355,0x2391400000000000000000,⟨725119,6729,5031078,0x56615794e46cff79945⟩,blank,blank⟩,⟨698312,415774,1368582,0x2de1800000000000000000,⟨713891,6561,5402051,0x62383682c160c068e74⟩,blank,blank⟩,⟨702457,448196,1309429,0x42d9c00000000000000000,⟨734735,6583,5865770,0x7b161e74480c191e2a3⟩,blank,blank⟩,⟨799994,540370,1495488,0x8682400000000000000000,⟨853173,7312,6415775,0xf8c2947b188ca95f688⟩,blank,blank⟩,⟨726616,511368,1321455,0x67f7800000000000000000,⟨778899,6394,6776692,0xbff328e8a39e576fc62⟩,blank,blank⟩]
theorem nau6:ready 26 12 3407846 nx3n=true :=Kq
def nx3K:List (Tiers×Tiers):=[tp17 0x928948c1a4801347 0xb106a1b149801007,tp17 0x1f92038a5b20a8507 0x2539703e46f08b687,tp17 0x1b09b9c64e1858c47 0x1fb93b8d3cb049b07,tp17 0x63493ff03 0x31018cbb5180c6cc7,tp17 0x1c31d02651f064747 0x3f006ab83,tp17 0x4ec076043 0x25413b36403049807,tp17 0x688153d03 0x2f99a2f75498d50c7,tp17 0x704193883 0x59d93ee83,tp17 0x78d9f8a43 0x602995103,tp17 0x91bbe9d03 0x743b352c3,tp17 0x89eafff03 0x6e127ecc3]
theorem nx3o:JointPlan 10 7 0x1ca4cd108068000 16 5 0x9536c70891000:=planned (x:=128909524123) (y:=2571227732) (ready.attach nau6 nx3K) (Aster71.Swell.naa0 Kq) Kq
def nx3L:List (Tiers×Tiers):=[tp17 0xb48948c1c3801247 0x8d06a1b1388010c7,tp17 0x266a038a61689cbc7 0x1df1703e437893447,tp17 0x20c1b9c65378522c7 0x19913b8d39c84e2c7,tp17 0x6fc135943 0x25a98cbb4b30caf87,tp17 0x2191d02657005ab07 0x3c5876243,tp17 0x57d86fb83 0x1ce93b363b404c1c7,tp17 0x73913a3c3 0x2549a2f74e60e0407,tp17 0x7a91671c3 0x53e1617c3,tp17 0x8311b6283 0x5a19c6943,tp17 0x9e1357ec3 0x6ccb9f6c3,tp17 0x957a87683 0x6702d53c3]
theorem nx3p:JointPlan 4 7 0x3ab0da3bb08000 22 5 7505000000000000:=planned (x:=16453975040) (y:=7430457329) (ready.attach nau6 nx3L) (Aster71.Swell.naa0 Kq) Kq
def nx3W:List (Tiers×Tiers):=[tp17 0xb98948c1c88014c7 0x8c86a1b138000f47,tp17 0x2772038a6278b34c7 0x1dc9703e436885147,tp17 0x21c9b9c654605e6c7 0x19713b8d39b846847,tp17 0x71f95e183 0x25618cbb4b08b6947,tp17 0x2291d02657e069307 0x3c486b683,tp17 0x59807f5c3 0x1cb13b363b28441c7,tp17 0x75a969b43 0x24f9a2f74e40c7887,tp17 0x7c99a44c3 0x25c1c32453b8f4107,tp17 0x852206f83 0x59f193d83,tp17 0xa0a402203 0x6c9333e43,tp17 0x97f30f6c3 0x66ca7eec3]
theorem nx3A:JointPlan 8 7 0x3ab0da3bb08000 18 5 6260000000000000:=planned (x:=16445002227) (y:=6199304264) (ready.attach nau6 nx3W) (Aster71.Swell.naa0 Kq) Kq
def nx3Z:List (Tiers×Tiers):=[tp17 0x1160befd1f7001d07 0xb68b5e506d05af213000094b,tp17 0x3c7aaf636c38fad87 0x2d1ae07c19b1703e41c05028b,tp17 0x3cfaf55429617aaa5cd0772cb 0x1a7995b6385030c47,tp17 0x5812e49187498f387 0x24aa10fa47f8797c7,tp17 0x2cb9d026600899e47 0x16914b893af8392c7,tp17 0x429a3761698891e07 0x1be1954538f02ce07,tp17 0x555af22389c99ff87 0x247a1aab4b6081687,tp17 0x4e5a77999021f5e47 0x50e8e0683,tp17 0x98fb13743 0x57111a283,tp17 0xb94635143 0x690233103,tp17 0xaf74ce243 0x6361b1543]
theorem nx3D:JointPlan 17 7 0x3ab0da3bb08000 9 5 6505000000000000:=planned (x:=16364969712) (y:=6475459868) (ready.attach nau6 nx3Z) (Aster71.Swell.naa0 Kq) Kq
def nx30:List (Tiers×Tiers):=[tp17 0xbc8948c1cb801587 0x8b06a1b137800ec7,tp17 0x283a038a6320ba407 0x1d81703e434881187,tp17 0x2279b9c654f062287 0x19313b8d39a044647,tp17 0x73616b1c3 0x24e98cbb4ad0b0a87,tp17 0x2341d02658706d907 0x3c3068983,tp17 0x5a9884583 0x1c593b363af841d07,tp17 0x770978803 0x2491a2f74e08c0947,tp17 0x7de9b6ac3 0x2559c3245380eb047,tp17 0x867a1ee03 0x59b986683,tp17 0xa24c34303 0x6c4b176c3,tp17 0x998337203 0x668a68383]
theorem nx3E:JointPlan 9 7 0x3ab0da3bb08000 17 5 6145000000000000:=planned (x:=16438746181) (y:=6087765998) (ready.attach nau6 nx30) (Aster71.Swell.naa0 Kq) Kq
def nx31:List (Tiers×Tiers):=[tp17 0x3efa28ed06e980068046 0x2a1428ed05c4000313c6,tp17 0x36b24d305f20e29c7 0x255a4d304fe86ae87,tp17 0x369a89232649449151a06d2cb 0x1ef9e6da447838287,tp17 0x52427ac67971744c7 0x2aba7ac658908b647,tp17 0x29018dd854688d487 0x1a298dd847b040787,tp17 0x3e59e6535eb089807 0x2089e653460832947,tp17 0x4ffa86677b918c847 0x2aca86675ca88f247,tp17 0x4a721d5f8109e6e47 0x24821d5f6318a9b87,tp17 0x88d2e8c43 0x6a7139703,tp17 0xa605f0903 0x805a65903,tp17 0x9d5ca2ac3 0x7971d12c3]
theorem nx3F:JointPlan 22 6 0x324e71ea050000 4 6 0x51ba042069c000:=planned (x:=14029728032) (y:=22968989405) (ready.attach nau6 nx31) (Aster71.Swell.naa0 Kq) Kq
def nx32:List (Tiers×Tiers):=[tp17 0x3d9e28ed06d7e0064606 0x2d8828ed05f980035d46,tp17 0x456b73c92e31b9e45e38c4a8b 0x28224d3052a8749c7,tp17 0x35b289232531449150d86900b 0x2159e6da46d03d4c7,tp17 0x4faa7ac6776163987 0x30ea7ac65e109f787,tp17 0x28018dd853a088387 0x1cb98dd849e8467c7,tp17 0x3c69e6535d2883507 0x2511e6534a1039ac7,tp17 0x4d8a866779a17a787 0x305286676198a2c47,tp17 0x47f21d5f7f29d0a47 0x29ca1d5f67c0c0487,tp17 0x86eacba83 0x6f11567c3,tp17 0xa39db2b83 0x85faa10c3,tp17 0x9b1471803 0x7eb9ff843]
theorem nx3G:JointPlan 21 6 0x324e71ea050000 5 6 0x2bff2eb0e60000:=planned (x:=14035737601) (y:=12347632406) (ready.attach nau6 nx32) (Aster71.Swell.naa0 Kq) Kq
def nx33:List (Tiers×Tiers):=[tp17 0xb60948c1c4801307 0x8906a1b136801047,tp17 0x26aa038a61b0a2547 0x1d11703e43188e207,tp17 0x20f9b9c653b0552c7 0x18d13b8d39784b6c7,tp17 0x70493f843 0x24398cbb4a80c2a87,tp17 0x21d1d02657385e487 0x3c1072f43,tp17 0x584073943 0x1bd93b363ac048fc7,tp17 0x741945fc3 0x23f9a2f74db8d6f07,tp17 0x7b1176383 0x533955803,tp17 0x8391ca183 0x5971b6d83,tp17 0x9eb381ec3 0x6bfb7e383,tp17 0x961aa9103 0x663abaa83]
theorem nx3H:JointPlan 5 7 0x3ab0da3bb08000 21 5 8105000000000000:=planned (x:=16451731837) (y:=8033919063) (ready.attach nau6 nx33) (Aster71.Swell.naa0 Kq) Kq
def nx34:List (Tiers×Tiers):=[tp17 0xf18a3b41b2001847 0xb78a3b417f800e07,tp17 0x347a4d305d50d2e87 0x285a4d3052d878fc7,tp17 0x34d2892324214491501064f0b 0x2191e6da47003fb87,tp17 0x4d2a7ac6755153707 0x316a7ac65e80a6607,tp17 0x27098dd852e083487 0x1ce98dd84a1049787,tp17 0x3a81e6535ba07d4c7 0x2571e6534a683c587,tp17 0x4b22866777b168d87 0x30ca86676208aae07,tp17 0x457a1d5f7d49bae87 0x682123303,tp17 0x8502af183 0x6f7967343,tp17 0xa14576943 0x867ac4443,tp17 0x98d4417c3 0x7f321ba43]
theorem nx3I:JointPlan 20 6 0x324e71ea050000 6 6 0x2bff2eb0e60000:=planned (x:=14041747171) (y:=12346275406) (ready.attach nau6 nx34) (Aster71.Swell.naa0 Kq) Kq
def nx35:List (Tiers×Tiers):=[tp17 0xb70948c1c6001387 0x8706a1b136000fc7,tp17 0x26ea038a61f0a7ec7 0x1cb9703e42f88a147,tp17 0x2141b9c653e8583c7 0x18893b8d3958493c7,tp17 0x70d949a03 0x23b18cbb4a40bc947,tp17 0x2211d026577061e47 0x3bf070143,tp17 0x58a877743 0x1b713b363a9046a07,tp17 0x74a151d43 0x2379a2f74d80cfd87,tp17 0x7b9185703 0x53014b683,tp17 0x8419de483 0x5939a9643,tp17 0x9f5bac683 0x6bb361b03,tp17 0x96b2cad43 0x65f2a3b43]
theorem nx3J:JointPlan 6 7 0x3ab0da3bb08000 20 5 8105000000000000:=planned (x:=16449488633) (y:=8037380797) (ready.attach nau6 nx35) (Aster71.Swell.naa0 Kq) Kq
def nx3M:List (Tiers×Tiers):=[tp17 0xc98948c1d6001787 0x8686a1b136000e07,tp17 0x2aea038a6550cb3c7 0x1ca1703e42f078bc7,tp17 0x24c9b9c656d86b447 0x2812771b18793b8d395035f0b,tp17 0x3c322b6d781929e47 0x4a28d69c3,tp17 0x2579d0265a4877ec7 0x3be862d83,tp17 0x2e21b94b5e206c4c7 0x3a8050003,tp17 0x3b2a4a8d7b7933c07 0x4d60e9b03,tp17 0x8241e2b03 0x2421c32452e0d8247,tp17 0x8ae257383 0x59116ad03,tp17 0xa7c4aa143 0x6b82dd683,tp17 0x9ebb94903 0x65c239903]
theorem nx3q:JointPlan 11 7 0x3ab0da3bb08000 15 5 6145000000000000:=planned (x:=16420302064) (y:=6094689465) (ready.attach nau6 nx3M) (Aster71.Swell.naa0 Kq) Kq
def nx3N:List (Tiers×Tiers):=[tp17 0xec0a3b41ad801787 0xb88a3b4180800e87,tp17 0x336a4d305c68cb507 0x289a4d3053107d747,tp17 0x33f28923231144914f4860f4b 0x21c1e6da4730421c7,tp17 0x4aaa7ac6735143b87 0x31ea7ac65ef0ad587,tp17 0x26118dd852207e6c7 0x1d198dd84a404c7c7,tp17 0x3899e6535a1877647 0x25d9e6534ab83f107,tp17 0x4279f6c275c962687 0x2959f6c26270b82c7,tp17 0x430a1d5f7b71a5bc7 0x68892fe83,tp17 0x832a935c3 0x6fe1780c3,tp17 0x9ef53bdc3 0x86fae7c03,tp17 0x969c129c3 0x7fb238183]
theorem nx3r:JointPlan 19 6 0x324e71ea050000 7 6 0x2bff2eb0e60000:=planned (x:=14047756741) (y:=12343871578) (ready.attach nau6 nx3N) (Aster71.Swell.naa0 Kq) Kq
def nx3O:List (Tiers×Tiers):=[tp17 0x37742523079860069c46 0x1db01a86c4bcc00300c6,tp17 0x2f2a038a68b8e6447 0x2cf2e07c1971703e41a857f0b,tp17 0x2f2a37ff59c876287 0x218a1cf213990e7938402e94b,tp17 0x46022b6d7f815fb87 0x47d0bf983,tp17 0x28f9d0265d1888507 0x16694b893ae83f8c7,tp17 0x3579b94b63b080247 0x17693b3638d833dc7,tp17 0x44524a8d82716d0c7 0x1e79a2f74b4896f07,tp17 0x44fa77998909aac07 0x50d0fb043,tp17 0x91c2b1983 0x56f93e103,tp17 0xb04d67783 0x68ea7f243,tp17 0xa6ec2b143 0x6349ee543]
theorem nx3s:JointPlan 14 7 0x3ab0da3bb08000 12 5 9280000000000000:=planned (x:=16392635888) (y:=9240074666) (ready.attach nau6 nx3O) (Aster71.Swell.naa0 Kq) Kq
def nx3P:List (Tiers×Tiers):=[tp17 0xb88948c1c7001447 0x8586a1b135000f47,tp17 0x272a038a6230ad8c7 0x1c61703e42d086007,tp17 0x2181b9c654285b507 0x18393b8d3938470c7,tp17 0x716953d03 0x23118cbb49f8b65c7,tp17 0x2251d02657a865887 0x3bd06d343,tp17 0x59187b683 0x1b013b363a6044487,tp17 0x75215dac3 0x22e9a2f74d38c8947,tp17 0x7c1194c03 0x52b9411c3,tp17 0x8499f2803 0x58f19bb43,tp17 0x9ffbd7043 0x6b5b44d03,tp17 0x9752ed003 0x65a28cb03]
theorem nx3t:JointPlan 7 7 0x3ab0da3bb08000 19 5 8155000000000000:=planned (x:=16447245430) (y:=8090842530) (ready.attach nau6 nx3P) (Aster71.Swell.naa0 Kq) Kq
def nx3Q:List (Tiers×Tiers):=[tp17 0xd00948c1db801887 0x8486a1b135000d87,tp17 0x2c4a038a6670d4047 0x1c31703e42c074947,tp17 0x2601b9c657d070007 0x27da771b18193b8d392833fcb,tp17 0x3f6a2b6d7a893b4c7 0x49d0d0103,tp17 0x2699d0265b387d447 0x3bc05ff43,tp17 0x3081b94b5ff072ac7 0x3a404d743,tp17 0x3e224a8d7dc146307 0x4d10e1e83,tp17 0x8479f9943 0x2381c3245290ced07,tp17 0x8d2274883 0x58c15d383,tp17 0xaa94e7983 0x6b1ac0943,tp17 0xa16bc55c3 0x656222903]
theorem nx3u:JointPlan 12 7 0x3ab0da3bb08000 14 5 6145000000000000:=planned (x:=16411080005) (y:=6098151199) (ready.attach nau6 nx3Q) (Aster71.Swell.naa0 Kq) Kq
def nx3R:List (Tiers×Tiers):=[tp17 0xb38948c1c20011c7 0x8486a1b1350010c7,tp17 0x262a038a612897347 0x1c29703e42b893447,tp17 0x2089b9c653404f347 0x18113b8d39284e3c7,tp17 0x6f312ba43 0x22c18cbb49d0c8d87,tp17 0x15b0c20eca02 0x624852e24eefe1690506,tp17 0x57706be43 0x1ac93b363a484ba07,tp17 0x73112ea83 0x22b1a2f74d18df807,tp17 0x7a1158203 0x52a165603,tp17 0x8289a2403 0x58d9cc983,tp17 0x9d6b2e143 0x6b3bac303,tp17 0x94e266243 0x6582df983]
theorem nx3v:JointPlan 3 7 0x3ab0da3bb08000 23 5 0x2445f0df282000:=planned (x:=16456218244) (y:=10131995595) (ready.attach nau6 nx3R) (Aster71.Swell.naa0 Kq) Kq
def nx3S:List (Tiers×Tiers):=[tp17 0x1160da460bb86d231a900144b 0xd58a3b419a8010c7,tp17 0x428373c92ab1b9e45b80aeccb 0x2eb24d3058708f007,tp17 0x33128923220944914e805d0cb 0x2709e6da4bc84b747,tp17 0x48327ac6715134647 0x3f6a7ac66a38d5a87,tp17 0x25198dd8516079a47 0x21a18dd84ea056187,tp17 0x36b9e653589871ac7 0x2fd1e65353084d247,tp17 0x4672866773e947287 0x3d7286676ca8d95c7,tp17 0x40a21d5f79a191287 0x36e21d5f723900ec7,tp17 0x814a77fc3 0x7989a9603,tp17 0x9ca502403 0x92d34cbc3,tp17 0x946be4e03 0x8ae286803]
theorem nx3w:JointPlan 18 6 0x324e71ea050000 8 6 7764000000000000:=planned (x:=14053766311) (y:=7717862008) (ready.attach nau6 nx3S) (Aster71.Swell.naa0 Kq) Kq
def nx3T:List (Tiers×Tiers):=[tp17 0xd70948c1e1001987 0x7c06a1b131800cc7,tp17 0x2dba038a6790dd0c7 0x1a69703e42086e547,tp17 0x2739b9c658c874d07 0x26f2771b16913b8d389030d0b,tp17 0x42aa2b6d7d014d347 0x4880c6e43,tp17 0x27c9d0265c2882c07 0x17294b893b3842887,tp17 0x32f9b94b61d079507 0x39504a0c3,tp17 0x41324a8d801959587 0x4be0d7b03,tp17 0x86ba111c3 0x2111c3245168c17c7,tp17 0x8f7292bc3 0x57994c843,tp17 0xad6d26b83 0x69aa9d6c3,tp17 0xa423f7783 0x640206883]
theorem nx3x:JointPlan 13 7 0x3ab0da3bb08000 13 5 7965000000000000:=planned (x:=16401857947) (y:=7921612933) (ready.attach nau6 nx3T) (Aster71.Swell.naa0 Kq) Kq
def nx3U:List (Tiers×Tiers):=[tp17 0x1110da460b806d231a500138b 0xe20a3b41a58011c7,tp17 0x418b73c92989b9e45aa0a7c8b 0x314a4d305aa8992c7,tp17 0x32328923210144914db85934b 0x2951e6da4db850f07,tp17 0x45c27ac66f59257c7 0x455a7ac66f10ebd07,tp17 0x24298dd850a074f07 0x23f18dd850785c547,tp17 0x34e9e65357206c287 0x3449e65356a855287,tp17 0x44228667721137007 0x42fa86677128efd87,tp17 0x3e421d5f77d97d207 0x3c821d5f76891b587,tp17 0x7f7a5d6c3 0x7de9ca2c3,tp17 0x9a64ca483 0x983390b03,tp17 0x9243b83c3 0x9002bc0c3]
theorem nx3y:JointPlan 17 6 0x324e71ea050000 9 6 7428000000000000:=planned (x:=14059775880) (y:=7375852439) (ready.attach nau6 nx3U) (Aster71.Swell.naa0 Kq) Kq
def nx3V:List (Tiers×Tiers):=[tp17 0xbe07f531a0801587 0xa087f531838010c7,tp17 0x2871b9e459c0bbbc7 0x2221b9e453a090a87,tp17 0x2871e6da4cf860547 0x2259e6da47b049607,tp17 0x3c31dc146d6920047 0x2af9dc146040c8cc7,tp17 0x23398dd84fe070547 0x1da98dd84ac855a47,tp17 0x2e217a4155b069f07 0x21497a414bc849a47,tp17 0x3b21f6c2704130b87 0x2b21f6c263d8d3107,tp17 0x3bf21d5f761169a47 0x6a1157a03,tp17 0x7db243843 0x7181acc83,tp17 0x982493643 0x890b57203,tp17 0x901b8c7c3 0x81b291343]
theorem nx3z:JointPlan 16 6 0x324e71ea050000 10 6 0x39dfab2f642000:=planned (x:=14065785450) (y:=16231842869) (ready.attach nau6 nx3V) (Aster71.Swell.naa0 Kq) Kq
def nx3X:List (Tiers×Tiers):=[tp17 0x2e761fd4c67140052bc6 0x2b521fd4c63ce0047646,tp17 0x3fab73c92759b9e458e09a58b 0x24c1b9e456289b687,tp17 0x308a89231f9944914c385244b 0x24c9e6da49e04f287,tp17 0x39a9dc146b8911a47 0x31c9dc146590e0d07,tp17 0x22518dd84f286bd47 0x1fc18dd84ce05be87,tp17 0x2c397a415440648c7 0x26517a414fc052407,tp17 0x38c1f6c26e71210c7 0x3151f6c268c0eb307,tp17 0x39a21d5f745156a47 0x6ec173143,tp17 0x7bea2a183 0x7639cf043,tp17 0x95f45e103 0x8ee39e5c3,tp17 0x8e0362003 0x873ac9203]
theorem nx3B:JointPlan 15 6 0x324e71ea050000 11 6 0x2ef03e76c5c000:=planned (x:=14071795020) (y:=13147833299) (ready.attach nau6 nx3X) (Aster71.Swell.naa0 Kq) Kq
def nx3Y:List (Tiers×Tiers):=[tp17 0x2d821fd4c660c004fa46 0x2c881fd4c6506004a986,tp17 0x3ec373c92689b9e458089430b 0x25c1b9e45728a2647,tp17 0x2fba89231ee144914b784ee0b 0x25d1e6da4ac052f07,tp17 0x3729dc1469a903a47 0x34a9dc1467c0ef107,tp17 0x21718dd84e7067707 0x20898dd84db8602c7,tp17 0x2a597a4152d85f587 0x28797a41516057847,tp17 0x3669f6c26cb111dc7 0x3401f6c26ad0fa807,tp17 0x376a1d5f729944487 0x70c186483,tp17 0x7a2a11503 0x7841e7ac3,tp17 0x93c429d03 0x916bd2243,tp17 0x8beb38643 0x89aaf25c3]
theorem nx3C:JointPlan 14 6 0x324e71ea050000 12 6 0x2e6d46d9ecc000:=planned (x:=14077804590) (y:=12997823729) (ready.attach nau6 nx3Y) (Aster71.Swell.naa0 Kq) Kq
end
end Aster71.Swell
end
end
