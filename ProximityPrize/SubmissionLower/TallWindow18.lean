import ProximityPrize.SubmissionLower.TallPair18
import ProximityPrize.SubmissionLower.TallCost18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Swell.TallLane18
open Contact Banner Bevel.Tilt.Four
variable{b u g r p i j:ℕ}{row:Lane18}
structure Window where
 a:ℕ
 w:ℕ
 l:ℕ
 y:ℕ
 z:ℕ
 pair:ℕ
 J:ℕ
 block:Block
 tier:Tiers
def test(o:Tiers)(row:Lane18)(b u g r y z t J a w l e p:ℕ):Bool:=
 let start:=Wide18.initial b u g r y z t J a w l
 decide (0<e∧12*b*a<2130706433∧l<4000000) &&
 Ledger18.test o (Lane18.nodeTest row b u a w l e p)
  (fun k=>min start ((l-k)*Brunn18.cutTall b u a w J (k+1)))
  start l (Angular18.last 6 row.q u w)
def passes(b u g r p i:ℕ)(row:Lane18)(x:Window):Bool:=
 decide (x.a≤x.l∧x.w≤x.a∧3*x.J≤2*x.w∧x.w-u≤2*(x.pair-r)+1) &&
 Wide18.passes b u g r x.y x.z x.pair x.J x.a x.w x.l x.tier.cap i x.block &&
 test x.tier row b u g r x.y x.z x.pair x.J x.a x.w x.l x.block.scale p
def ready(b u g r p j:ℕ)(row:Lane18):ℕ→ List Window→Bool
 | i,[]=>decide (j< i)
 | i,x::xs=>passes b u g r p i row x && ready b u g r p j row (x.block.top+1) xs
structure Fund(b u g r p i j:ℕ) (row:Lane18):Prop where
 get:∀L h,953≤h→h≤1074→i≤L→ L≤j→(131071+h)*b≤L →
  ∃(a w l y z t J m e δ:ℕ) (o:Tiers),w≤a∧3*J≤2*w∧w-u≤2*(t-r)+1∧test o row b u g r y z t J a w l e p=true ∧
   Biv.allowed (131071+h) L m e∧Wide18.Funding b u g r y z t J L h l a w m e δ o.cap
theorem ready_sound{xs:List Window}(h:ready b u g r p j row i xs=true):
  Fund b u g r p i j row:=by
 induction xs generalizing i with
 | nil=>
  rw[ready,decide_eq_true_eq] at h
  exact⟨fun L _ _ _ hi hj=>by omega⟩
 | cons x xs ih=>
  simp only[ready,passes,Bool.and_eq_true,decide_eq_true_eq] at h
  refine⟨fun L h₀ hf hg hi hj hd=> ?_⟩
  by_cases he:L≤x.block.top
  · obtain⟨ha,hm⟩:=Wide18.coupon18 h.1.1.1.1 h.1.1.2 hf hg hi he hd
    exact⟨_,_,_,_,_,_,_,_,_,_,_,h.1.1.1.2.1,h.1.1.1.2.2.1,h.1.1.1.2.2.2,h.1.2,ha,hm⟩
  exact(ih h.2).get L h₀ hf hg (Nat.lt_of_not_ge he) hj hd
end Aster71.Swell.TallLane18
end
