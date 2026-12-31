import ProximityPrize.SubmissionLower.EntryAutoPort
import ProximityPrize.SubmissionLower.EntryNarrowClaim
import ProximityPrize.SubmissionLower.EntryNarrowBundle
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Entry
section
open Finset Census Aster71.Tests Aster71.Layers
variable{b h l r a c u t n m z:ℕ}
set_option maxHeartbeats 2400000
namespace Auto

def extgate(l h u n code i j:ℕ):Port:=
 if code=9 then
  let s:=6040
  let v:=127
  let k:=Reachmv h u s h u
  let y:=Reachmv h u s 144503 63003
  let f:=6112100000
  let p:=max (144503*20*v) (63003*s)
  let e:=Quote.root (190000*y*p*min (6*(720*n)+3*k*f) (12*(720*n)+k*f)) (f*(s*v*6*f))
  ⟨3,⟨l,h,s,s,e,i,j⟩⟩
 else gate l h u n code i j

def extprice(P:Port)(u n:ℕ):=
 if P.kind=3 then
  let D:=P.win
  let K:=Reachmv D.hi u 6040 D.hi u
  let stop:=fun b=>
   Quote.center (Reachhv b u 6040) (Reachmv b u 6040 b u) 0
    (Reachmv b u 6040 144503 63003+D.eps) (720*n) 6112100000 K (144500/D.lo+1)
  max (stop D.lo) (stop D.hi)
 else price P 1 u 0 0 n

def extdual(l h u a c t n m z:ℕ):=
 let P:=extgate l h u n (z%10) 1 1
 let Q:=extgate a c t m (z/10%10) (z/100%512) (z/51200)
 let v:=extprice P u n
 0<n∧0<m∧v≤coupledBudget∧P.extValid u 0 0 n v ∧
  Q.extValid0 t l u m (coupledBudget-v)

instance:Decidable (extdual l h u a c t n m z):=by unfold extdual;dsimp only;infer_instance




end Auto
end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary
open scoped Pointwise
set_option maxHeartbeats 2400000
section
namespace Auto
variable{b h l r a c u t n d price code:ℕ}

def payBudget(price:ℕ):=price*coupledBudget/1000000

def payVolume(l u a c d:ℕ):=(a*l+c*u-d)*1000000000000

def bill(l h u n code:ℕ):=extgate l h u n (code%10) (code/10%512) (code/5120)

def Pay(mode l h u r t price a c d code:ℕ):=
 let n:=payVolume l u a c d
 let P:=bill l h u n code
 3≤u∧0<n∧price≤1000000 ∧
 if mode=0 then P.extValid0 u r t n (payBudget price)
 else P.extValid u r t n (payBudget price)

instance {mode:ℕ}:Decidable (Pay mode l h u r t price a c d code):=by
 unfold Pay;dsimp only;infer_instance

theorem bill_lo(l h u n code:ℕ):(bill l h u n code).win.lo=l:=by
 unfold bill extgate;split<;>rfl

theorem bill_hi(l h u n code:ℕ):(bill l h u n code).win.hi=h:=by
 unfold bill extgate;split<;>rfl

theorem pay_bound(price:ℕ):
  (payBudget price:ℚ)*1000000≤price*midLongSum:=by
 have h:payBudget price*1000000≤price*coupledBudget:=
  Nat.div_mul_le_self _ _
 exact(show(payBudget price:ℚ)*1000000≤(price:ℚ)*coupledBudget from
  by exact_mod_cast h).trans (mul_le_mul_of_nonneg_left coupledBudget_lt.le (Nat.cast_nonneg _))

theorem pay_volume_le{N:ℕ}(hl:l≤b)
  (hn:(a*b+c*u)*1000000000000<N+d*1000000000000):
  payVolume l u a c d≤N:=by
 unfold payVolume
 rw[Nat.sub_mul]
 exact Nat.sub_le_iff_le_add.mpr
  ((Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left a hl) le_rfl)).trans hn.le)

theorem Pay.extra(hc:Pay 1 l h u 0 0 price a c d code)(hl:l≤b)(hh:b≤h):
  ∃σ₀:ℚ,ExtPortCost b u 0 0 (payVolume l u a c d) σ₀ ∧
   σ₀*1000000≤price*midLongSum:=by
 obtain⟨hu,_,_,hp⟩:=hc
 rw[if_neg (by decide:¬(1:ℕ)=0)] at hp
 exact⟨_,Port.extSound hp hu
  (by rw[bill_lo];exact hl) (by rw[bill_hi];exact hh),pay_bound _⟩

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {D:Form k}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem Pay.deny(hc:Pay 0 l h u r t price a c d code)
  (w:Bundle (k:=k) (E:=E) g D σ)(p:ReadyFactor k f jets R b u T)
  (hl:l≤b)(hh:b≤h)(hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hz:σ*1000000≤(↑(1000000-price:ℕ))*midLongSum)
  (hn:(a*b+c*u)*1000000000000<T.card+d*1000000000000):False:=by
 obtain⟨hu,hv,hm,hp⟩:=hc
 rw[if_pos rfl] at hp
 apply w.deny p hr ht hD hv (pay_volume_le hl hn)
  (Port.extSound0 hp hu (by rw[bill_lo];exact hl) (by rw[bill_hi];exact hh))
 rw[Nat.cast_sub hm,Nat.cast_ofNat,sub_mul] at hz
 linarith only[hz,pay_bound price]

end Auto
end
section
namespace Auto
variable{mode b h l r a c u t N d price code i z:ℕ}

def scanKind(z:ℕ):=
 let k:=z/512%16
 if k<10 then k else z/8192%2097152

def scanNext(z:ℕ):=if z/512%16<10 then z/8192 else z/17179869184

def scan(mode h u r t price a c d:ℕ):ℕ→ℕ→ℕ→Bool
 | 0,_,_=>false
 | i+1,l,z=>
  decide (Pay mode l (z%512) u r t price a c d (scanKind z)) &&
   (decide (h≤z%512) || scan mode h u r t price a c d i (z%512+1) (scanNext z))

def Range(mode l h u r t price a c d z:ℕ):Prop:=
 scan mode h u r t price a c d 292 l z=true

instance:Decidable (Range mode l h u r t price a c d z):=by
 unfold Range;infer_instance

theorem scan_at(hc:scan mode h u r t price a c d i l z=true)(hl:l≤b)(hh:b≤h):
  ∃j k code,j≤b∧b≤k∧Pay mode j k u r t price a c d code:=by
 induction i generalizing l z with
 | zero=>rw[scan] at hc;contradiction
 | succ i ih=>
  rw[scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hc
  rcases le_or_gt b (z%512) with he|he
  · exact⟨_,_,_,hl,he,hc.1⟩
  exact ih (hc.2.resolve_left (not_le.mpr (he.trans_le hh))) he

theorem Range.at_degree(hc:Range mode l h u r t price a c d z)(hl:l≤b)(hh:b≤h):
  ∃j k code,j≤b∧b≤k∧Pay mode j k u r t price a c d code:=
 scan_at hc hl hh

theorem Range.extra(hc:Range 1 l h u 0 0 price a c d z)(hl:l≤b)(hh:b≤h)
  (hn:(a*b+c*u)*1000000000000<N+d*1000000000000):
  ∃(n:ℕ) (σ₀:ℚ),0<n∧n≤N∧ExtPortCost b u 0 0 n σ₀ ∧
   σ₀*1000000≤price*midLongSum:=by
 obtain⟨j,k,q,hj,hk,hp⟩:=hc.at_degree hl hh
 obtain⟨τ,h₁,h₂⟩:=hp.extra hj hk
 exact⟨_,_,hp.2.1,pay_volume_le hj hn,h₁,h₂⟩

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {D:Form k}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem Range.deny(hc:Range 0 l h u r t price a c d z)
  (w:Bundle (k:=k) (E:=E) g D σ)(p:ReadyFactor k f jets R b u T)
  (hl:l≤b)(hh:b≤h)(hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hz:σ*1000000≤(↑(1000000-price:ℕ))*midLongSum)
  (hn:(a*b+c*u)*1000000000000<T.card+d*1000000000000):False:=by
 obtain⟨j,k,q,hj,hk,hp⟩:=hc.at_degree hl hh
 exact hp.deny w p hj hk hr ht hD hz hn

end Auto
end
section
namespace Auto
variable{b A U r t u l price p q shift N:ℕ}{zs:List ℕ}

def stripScan(A U r t price p q shift:ℕ):ℕ→ List ℕ→Bool
 | i,[]=>decide (min (min U 128) (3*A)< i)
 | i,z::xs=>
  decide (Range 0 ((i+2)/3) (min A 292) i r t price p q (q*shift) z) &&
  stripScan A U r t price p q shift (i+1) xs

def Strip(A U r t price p q l shift:ℕ)(zs:List ℕ):Prop:=
 stripScan A U r t price p q shift l zs=true

instance:Decidable (Strip A U r t price p q l shift zs):=by
 unfold Strip;infer_instance

theorem Strip.at_index(h:Strip A U r t price p q l shift zs)
  (hl:l≤u)(hu:u≤ min (min U 128) (3*A)):
  ∃z,Range 0 ((u+2)/3) (min A 292) u r t price p q (q*shift) z:=by
 unfold Strip at h
 induction zs generalizing l with
 | nil=>
  rw[stripScan,decide_eq_true_eq] at h
  exact False.elim ((not_le.mpr h) (hl.trans hu))
 | cons z xs ih=>
  rw[stripScan,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases hl.eq_or_lt with he|he
  · subst u;exact⟨z,h.1⟩
  exact ih h.2 he

theorem shift_bound
  (hn:(p*b+q*(u-shift))*1000000000000<N):
  (p*b+q*u)*1000000000000<N+(q*shift)*1000000000000:=by
 have hh:q*u≤q*(u-shift)+q*shift:=by
  rw[←Nat.mul_add]
  exact Nat.mul_le_mul_left q (by omega)
 have hx:=Nat.mul_le_mul_right 1000000000000 (Nat.add_le_add (le_refl (p*b)) hh)
 rw[←Nat.add_assoc,Nat.add_mul _ (q*shift)] at hx
 exact lt_of_le_of_lt hx (Nat.add_lt_add_right hn _)

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {D:Form k}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem Strip.deny(hc:Strip A U r t price p q l shift zs)
  (w:Bundle (k:=k) (E:=E) g D σ)(ready:ReadyFactor k f jets R b u T)
  (hb:b≤A)(hu:u≤U)(hl:l≤u)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hz:σ*1000000≤(↑(1000000-price:ℕ))*midLongSum)
  (hn:(p*b+q*(u-shift))*1000000000000<T.card):False:=by
 have h:=ready.incidence.index_le
 obtain⟨z,hz'⟩:=hc.at_index hl
  (le_min (le_min hu ready.weight) (h.trans (Nat.mul_le_mul_left 3 hb)))
 exact hz'.deny w ready (by omega) (le_min hb ready.degree) hr ht hD hz (shift_bound hn)

end Auto
end
end
end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Contact.Entry.Auto
open Census Aster71.Tests Aster71.Layers
variable{b A U r t u l h price p q j shift z N:ℕ}
set_option maxHeartbeats 2600000
def ActiveLimit(b u j p q:ℕ):Prop:=
 j≠0→ ∀m:ℕ,b≤ m→u-j+1≤ m→m≤593 →
  (↑((p*b+q*(u-j))*1000000000000:ℕ):ℚ) <
   mid_projectedCost m (u-j:ℕ) (2*(m-1)) (2*(u-j)-1)

def cheapWall(m w s v n:ℕ):=
 7729500000*(2*m*v^2+4*w*v*s)≤4*n+7729500000*(3*w*v^2)

instance {m w s v n:ℕ}:Decidable (cheapWall m w s v n):=by
 unfold cheapWall;infer_instance

private theorem cheapWall.bound{m w s v n:ℕ}(h:cheapWall m w s v n):
  mid_projectedCost m w s v≤(n:ℚ):=by
 unfold cheapWall at h
 have hc:7729500000*(2*(m:ℚ)*v^2+4*w*v*s) ≤
   4*(n:ℚ)+7729500000*(3*w*v^2):=by exact_mod_cast h
 unfold mid_projectedCost mid_planeFee
 push_cast
 linarith only[hc]

def exempt(U p q u l h j:ℕ):=
 U<u-j ∨
  let w:=u-j
  let m:=max h (w+1)
  m≤593∧cheapWall m w (2*(m-1)) (2*w-1) ((p*l+q*w)*1000000000000)

instance:Decidable (exempt U p q u l h j):=by
 unfold exempt;dsimp only;infer_instance

private theorem exempt.impossible(h₀:exempt U p q u l h j)(hl:l≤b)(hh:b≤h)
  (hu:u-j≤U)(hj:j≠0)(ha:ActiveLimit b u j p q):False:=by
 obtain⟨hm,hc⟩:=h₀.resolve_left (not_lt.mpr hu)
 have hz:=ha hj _ (hh.trans (le_max_left ..)) (le_max_right ..) hm
 have hp:(p*l+q*(u-j))*1000000000000≤(p*b+q*(u-j))*1000000000000:=
  Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ hl) le_rfl)
 exact hz.not_ge (hc.bound.trans (Nat.cast_le.mpr hp))

def Phase(U r t price p q u l h shift z:ℕ):=
 (shift=3→U<u) ∧
 (shift%3<1→exempt U p q u l h 1) ∧
 (shift%3<2→exempt U p q u l h 2) ∧
 (shift≠3→ Pay 0 l h u r t price p q (q*(shift%3)) z)

instance:Decidable (Phase U r t price p q u l h shift z):=by
 unfold Phase;infer_instance

theorem Phase.active(h₀:Phase U r t price p q u l h shift z)
  (hl:l≤b)(hh:b≤h)(hu:u-j≤U)(hj:j≤2)
  (ha:ActiveLimit b u j p q)(hn:(p*b+q*(u-j))*1000000000000<N):
  Pay 0 l h u r t price p q (q*(shift%3)) z ∧
  (p*b+q*u)*1000000000000<N+q*(shift%3)*1000000000000:=by
 obtain⟨he,h₁,h₂,hc⟩:=h₀
 have hs:j≤ shift%3:=by
  by_contra! hn
  rcases (show j=1∨j=2 by omega) with rfl|rfl
  · exact(h₁ hn).impossible hl hh hu (by decide) ha
  exact(h₂ hn).impossible hl hh hu (by decide) ha
 have hne:shift≠3:=by
  intro hk
  have hlt:=he hk
  subst shift
  omega
 refine⟨hc hne,shift_bound ?_⟩
 exact lt_of_le_of_lt (Nat.mul_le_mul_right _
  (Nat.add_le_add le_rfl (Nat.mul_le_mul_left q (Nat.sub_le_sub_left hs u)))) hn

end Aster71.Contact.Entry.Auto
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary
open scoped Pointwise
set_option maxHeartbeats 2600000
namespace Auto
variable{b A U r t u l h i price p q j z:ℕ}{zs:List ℕ}

def phaseScan(A U r t price p q u:ℕ):ℕ→ℕ→ℕ→Bool
 | 0,_,_=>false
 | i+1,l,z=>
  decide (Phase U r t price p q u l (z%512) (z/512%4) (scanKind (z/4))) &&
   (decide (A≤z%512) || phaseScan A U r t price p q u i (z%512+1) (scanNext (z/4)))

theorem phase_at(hc:phaseScan A U r t price p q u i l z=true)
  (hl:l≤b)(hh:b≤A):
  ∃j k shift code,j≤b∧b≤k∧Phase U r t price p q u j k shift code:=by
 induction i generalizing l z with
 | zero=>rw[phaseScan] at hc;contradiction
 | succ i ih=>
  rw[phaseScan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hc
  rcases le_or_gt b (z%512) with he|he
  · exact⟨_,_,_,_,hl,he,hc.1⟩
  exact ih (hc.2.resolve_left (not_le.mpr (he.trans_le hh))) he

def across(A U r t price p q:ℕ):ℕ→ List ℕ→Bool
 | i,[]=>decide (min (min (U+2) 128) (3*A)< i)
 | i,z::xs=>
  phaseScan (min A 292) U r t price p q i 292 ((i+2)/3) z &&
  across A U r t price p q (i+1) xs

def StripAll(A U r t price p q l:ℕ)(zs:List ℕ):Prop:=
 across A U r t price p q l zs=true

instance:Decidable (StripAll A U r t price p q l zs):=by
 unfold StripAll;infer_instance

theorem StripAll.at_index(h:StripAll A U r t price p q l zs)
  (hl:l≤u)(hu:u≤ min (min (U+2) 128) (3*A)):
  ∃z,phaseScan (min A 292) U r t price p q u 292 ((u+2)/3) z=true:=by
 unfold StripAll at h
 induction zs generalizing l with
 | nil=>
  rw[across,decide_eq_true_eq] at h
  exact False.elim ((not_le.mpr h) (hl.trans hu))
 | cons z xs ih=>
  rw[across,Bool.and_eq_true] at h
  rcases hl.eq_or_lt with he|he
  · subst u;exact⟨z,h.1⟩
  exact ih h.2 he

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {D:Form k}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem StripAll.deny(hc:StripAll A U r t price p q l zs)
  (w:Bundle (k:=k) (E:=E) g D σ)(ready:ReadyFactor k f jets R b u T)
  (hb:b≤A)(hu:u-j≤U)(hl:l≤u)(hj:j≤2)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hz:σ*1000000≤(↑(1000000-price:ℕ))*midLongSum)
  (hn:(p*b+q*(u-j))*1000000000000<T.card)
  (ha:ActiveLimit b u j p q):False:=by
 have h:=ready.incidence.index_le
 obtain⟨z,hz'⟩:=hc.at_index hl
  (le_min (le_min (by omega) ready.weight) (h.trans (Nat.mul_le_mul_left 3 hb)))
 obtain⟨a,c,m,code,ho,hc,hp⟩:=
  phase_at hz' (b:=b) (by omega) (le_min hb ready.degree)
 obtain⟨hp,hv⟩:=hp.active ho hc hu hj ha hn
 exact hp.deny w ready ho hc hr ht hD hz hv

end Auto
end Aster71.Contact.Entry
end
set_option maxHeartbeats 2600000
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary
open scoped Pointwise
namespace Auto
variable{b A U r t u l price p q j A' U' r' t' l' price' p' q':ℕ}
 {zs:List ℕ}

def cheaper(A l p q p' q':ℕ):=
  (p'≤p∧p'+3*q'≤p+3*q) ∨
  (q'≤q∧p'*A+q'*(l-2)≤p*A+q*(l-2))

instance:Decidable (cheaper A l p q p' q'):=by unfold cheaper;infer_instance

theorem cheaper.point(hc:cheaper A l p q p' q')(hb:b≤A)(hi:u≤3*b)
  (hl:l≤u)(hj:j≤2):
  p'*b+q'*(u-j)≤p*b+q*(u-j):=by
 rcases hc with ⟨hp,he⟩|⟨hq,he⟩
 · rcases le_total q' q with h|h
   · exact Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ h)
   have hw:u-j≤3*b:=(Nat.sub_le ..).trans hi
   nlinarith only[Nat.mul_le_mul_right b he,hw,h]
 rcases le_total p' p with h|h
 · exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ hq)
 have hw:l-2≤u-j:=by omega
 nlinarith only[he,hb,h,hq,hw]

def supportsStrip(A U r t price p q l A' U' r' t' price' p' q' l':ℕ):=
 A≤A'∧U≤U'∧r'≤r∧t'≤t∧price'≤price∧l'≤l ∧
  cheaper A l p q p' q'

instance:Decidable (supportsStrip A U r t price p q l A' U' r' t' price' p' q' l'):=by
 unfold supportsStrip;infer_instance

def StripLicense(A U r t price p q l:ℕ):Prop:=
 ∃A' U' r' t' price' p' q' l' zs,
  StripAll A' U' r' t' price' p' q' l' zs ∧
  supportsStrip A U r t price p q l A' U' r' t' price' p' q' l'

theorem StripAll.license(hc:StripAll A' U' r' t' price' p' q' l' zs)
  (hs:supportsStrip A U r t price p q l A' U' r' t' price' p' q' l'):
  StripLicense A U r t price p q l:=
 ⟨_,_,_,_,_,_,_,_,_,hc,hs⟩

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {D:Form k}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem StripLicense.deny(hc:StripLicense A U r t price p q l)
  (w:Bundle (k:=k) (E:=E) g D σ)(ready:ReadyFactor k f jets R b u T)
  (hb:b≤A)(hu:u-j≤U)(hl:l≤u)(hj:j≤2)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hz:σ*1000000≤(↑(1000000-price:ℕ))*midLongSum)
  (hn:(p*b+q*(u-j))*1000000000000<T.card)
  (ha:ActiveLimit b u j p q):False:=by
 obtain⟨A',U',r',t',price',p',q',l',zs,hs,ha',hu',hr',ht',hx,hl',hcmp⟩:=hc
 have hvol:=Nat.mul_le_mul_right 1000000000000 (hcmp.point hb ready.incidence.index_le hl hj)
 have hz':σ*1000000≤(↑(1000000-price':ℕ))*midLongSum:=
  hz.trans (mul_le_mul_of_nonneg_right
   (Nat.cast_le.mpr (Nat.sub_le_sub_left hx 1000000))
   ((Nat.cast_nonneg _).trans coupledBudget_lt.le))
 refine hs.deny w ready (hb.trans ha') (hu.trans hu') (hl'.trans hl) hj
  (hr'.trans hr) (ht'.trans ht) hD hz' (lt_of_le_of_lt hvol hn) ?_
 intro hj m hb hm hm'
 exact lt_of_le_of_lt (Nat.cast_le.mpr hvol) (ha hj m hb hm hm')

end Auto
end Aster71.Contact.Entry
end
