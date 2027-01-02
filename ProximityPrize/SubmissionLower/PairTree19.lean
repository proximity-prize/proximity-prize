import ProximityPrize.SubmissionLower.PairTariff19
import ProximityPrize.SubmissionLower.OrchardDuoLookup19
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 58000
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bo9.fSe
open Finset aap adI Biv aiH aeP
variable{a b c d e f g i j k x y l n m p q r s t u v w z δ:ℕ}
structure Choice where
 bits:ℕ
 path:List Shelf
def active(t:Choice)(b u:ℕ):=t.bits == 0 || ((t.bits >>> (32*u+b))%2 == 1)
def fSk(ts:List Choice)(x y b u r:ℕ):=
 match fSi r b with
 | none=>true
 | some (n,m)=>
  ts.any fun t=>active t b u && check t.path b u n (x-b) (y-u) m
def fSn(ts:List Choice)(x y u:ℕ):=
 if 3≤u∧u≤y-u∧y-u≤15 then
  let v:=y-u
  let r:=fSj (1024*u+64*v+x)
  aaq.check (fun i=>fSk ts x y (r%32+i) u r) ((r >>> 5)%32)
 else true
def charge(x y:ℕ)(ts:List Choice):=
 ts.all (fun t=>finish x y (131962*x) t.path) && aaq.check (fSn ts x y) 11
structure Complete(x y:ℕ):Prop where
 aKV:∀{b u c v n m:ℕ},b+c=x→u+v=y →
  dGS b u c v=some (n,m)→dGR b u n c v m
private theorem anp{b r n m:ℕ}(h:fSi r b=some (n,m)):
  r%32≤b∧b<r%32+((r >>> 5)%32):=by
 unfold fSi at h
 dsimp only at h
 split at h
 · assumption
 · contradiction
theorem complete{x y:ℕ}(ts:List Choice)(h:charge x y ts=true):Complete x y:=by
 constructor
 intro b u c v n m hb hu hlookup
 subst x y
 unfold dGS at hlookup
 split at hlookup
 case isFalse=>contradiction
 case isTrue h₀=>
  obtain⟨hshape,hrows⟩:=Bool.and_eq_true_iff.mp h
  have hi:=aaq.checked hrows (show u<11 by omega)
  unfold fSn at hi
  rw[Nat.add_sub_cancel_left,if_pos (by omega)] at hi
  let r:=fSj (1024*u+64*v+(b+c))
  change fSi r b=some (n,m) at hlookup
  obtain⟨h₁,h₂⟩:=anp hlookup
  have hz:=aaq.checked hi (show b-r%32<(r >>> 5)%32 by omega)
  change fSk ts (b+c) (u+v) (r%32+(b-r%32)) u r=true at hz
  rw[Nat.add_sub_of_le h₁,fSk,hlookup] at hz
  simp only[Nat.add_sub_cancel_left,List.any_eq_true,Bool.and_eq_true] at hz
  obtain⟨t,ht,_,hq⟩:=hz
  exact check.sound hq ((List.all_eq_true.mp hshape) t ht)
def nGO(y i j:ℕ):= ∀x,i≤x→x<j→ Complete x y
theorem singleton(h:Complete x y):nGO y x (x+1):=by
 intro t h₀ h₁
 rwa[show t=x by omega]
theorem append(ha:nGO y i j)(hb:nGO y j k):nGO y i k:=by
 intro x hi hk
 rcases lt_or_ge x j with hl | hl
 · exact ha x hi hl
 · exact hb x hl hk
theorem aA8(y i j:ℕ)
  (h:aaq.check (fun k=>charge (i+k) y []) (j-i)=true):nGO y i j:=by
 intro x hi hj
 have h₀:charge (i+(x-i)) y []=true:=aaq.checked h (show x-i<j-i by omega)
 rw[Nat.add_sub_of_le hi] at h₀
 exact complete [] h₀
end aaa.bo9.fSe
end
