import ProximityPrize.SubmissionLower.EntryDualCut
import ProximityPrize.SubmissionLower.EntryTiltPair
import ProximityPrize.SubmissionLower.EntryZipShared
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Entry
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary
open scoped Pointwise
section
variable{b b' u r r' t n m:ℕ}
set_option maxHeartbeats 2000000
structure JointOffer where
 gate:Port
 price:ℕ

def JointOffer.good(D:JointOffer)(mode u r t n:ℕ):=
 D.gate.valid mode u r t n D.price

instance {D:JointOffer} {mode:ℕ}:Decidable (D.good mode u r t n):=by
 unfold JointOffer.good;infer_instance

def DualGrant(b u r t n m:ℕ):Prop:=
 ∃l σ σ',l≤b∧PortCost 1 b u 0 0 n σ∧PortCost 1 r t l u m σ' ∧
  (occupancy 144500 63000 r t l u 0 144500:ℚ)+σ+σ'≤ midLongSum

def JointOffer.pair(d e:JointOffer)(u t n m:ℕ):=
 3≤u∧3≤t∧d.good 1 u 0 0 n∧e.good 1 t d.gate.win.lo u m ∧
  tiltTotal (d.gate.win.lo+e.gate.win.lo) (u+t) d.price e.price

instance {d e:JointOffer}:Decidable (d.pair e u t n m):=by
 unfold JointOffer.pair;infer_instance

theorem JointOffer.pair_sound{d e:JointOffer}(h:d.pair e u t n m)
  (hd:d.gate.win.lo≤b)(hd':b≤d.gate.win.hi)
  (he:e.gate.win.lo≤r)(he':r≤e.gate.win.hi):
  DualGrant b u r t n m:=by
 obtain⟨hu,ht,h₁,h₂,h₃⟩:=h
 refine⟨d.gate.win.lo,d.price,e.price,hd,Port.sound h₁ hu hd hd',Port.sound h₂ ht he he',?_⟩
 apply le_trans _ h₃.sound
 refine add_le_add (add_le_add (Nat.cast_le.mpr ?_) le_rfl) le_rfl
 unfold occupancy
 refine Finset.sum_le_sum fun j _=> ?_
 unfold roomAt
 simp only[Nat.sub_zero]
 apply debit_order
 · simpa only[zero_mul,mul_zero,zero_add,add_comm,add_zero,mul_add] using
    Nat.mul_le_mul_left (j+1) (Nat.add_le_add_left he d.gate.win.lo)
 · simp only[zero_mul,mul_zero,add_zero,zero_add,mul_add,le_refl]

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H D:Form k}{c c':ℕ}{f:Family}
local notation "jets" => fieldJet E ρ f

theorem Leading.grant_deny
  (a:Leading ρ f E F D c)(b:Leading ρ f E F H c')
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)(hc':1035≤c')
  (hn:0<n)(hm:0< m)(h₁:n≤(hits f jets D).card)
  (h₂:m≤(sites f jets D H).card)
  (h:DualGrant D.totalDegree (Raw.index D) H.totalDegree (Raw.index H) n m):False:=by
 obtain⟨l,σ,σ',hl,hx,hy,hb⟩:=h
 refine a.dual_cut b g fit hc hc' hl le_rfl hn hm h₁ h₂
  (hx.convert (by decide) le_rfl) (hy.convert (by decide) le_rfl) ?_
 simp only[Nat.one_ne_zero,if_false]
 linarith only[hb]

end
section
variable{u t b r l h a c n n' m γ p mode κ ε:ℕ}
 {x y σ σ':ℚ}
set_option maxHeartbeats 1800000
theorem TiltLicensed.step(hl:TiltLicensed mode l u a t n m γ p κ ε σ)
  (hh:TiltLicensed mode h u c t n m γ p κ ε σ')
  (hb:b≤292)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (he:(b:ℚ)=x*l+y*h)(hf:(r:ℚ)=x*a+y*c)(hn:0<n):
  TiltLicensed mode b u r t n m γ p κ ε (x*σ+y*σ'):=by
 have hh₀:=ThincostH_blend hs he (blend_const hs 5920) u
 have hk:=Thinself_blend hs he (blend_const hs 5920) u
 have hz:=ThincostM_blend hs he (blend_const hs 5920) u 144503 63003
 have hp:=blend_pos hl.pos hh.pos hx hy hs hh₀
 have hd:0<density tiltFee n:=by unfold density tiltFee;positivity
 refine⟨⟨⟨?_,hl.hu,hl.htop,hb,
  blend_le hl.cap hh.cap hx hy hk (blend_const hs _),hp⟩,hl.hε,?_⟩,?_⟩
 · have ho:=occupancy_blend hx hy hs he 7619 3284 u 0 0 0 7619
   have hc:=mul_le_mul_of_nonneg_left hl.cheap.le hx
   have hd':=mul_le_mul_of_nonneg_left hh.cheap.le hy
   rcases eq_or_lt_of_le hx with hx|hx
   · have hy':0<y:=by linarith only[hx,hs]
     have he':=mul_lt_mul_of_pos_left hh.cheap hy'
     linarith only[ho,hc,he',congrArg (fun w=>w*midShortSum) hs]
   have he':=mul_lt_mul_of_pos_left hl.cheap hx
   linarith only[ho,hd',he',congrArg (fun w=>w*midShortSum) hs]
 · refine blend_le hl.margin hh.margin hx hy ?_ (blend_const hs _)
   rw[hz]
   ring
 refine TiltValue.blend hl.cost hh.cost hx hy hs hp hl.pos hh.pos hh₀ hk.ge ?_ ?_
  le_rfl hd hd hd (blend_const hs _).ge le_rfl le_rfl
 · apply le_of_eq
   unfold ThincostM
   rw[he,hf]
   linear_combination (ThinvRate u:ℚ)*(-220*(ThinvRate u:ℚ)*u*t+12*u*t*5920)*hs
 rw[hz]
 exact le_of_eq (by linear_combination -(ε:ℚ)*hs)

structure TiltPost where
 p:ℕ
 j:ℕ
 γ:ℕ
 κ:ℕ
 ε:ℕ
 κ':ℕ
 ε':ℕ

namespace TiltPost
variable{d:TiltPost}

def left(d:TiltPost)(m:ℕ):=if m=0 then 1 else 2
def right(d:TiltPost)(m:ℕ):=if d.p=1∧0< m then 2 else 0
def extra(d:TiltPost)(m:ℕ):=if d.p=1 then m else 0

def Price(d:TiltPost)(u t n n' m b r:ℕ):Prop:=
 ∃σ σ':ℚ,
  TiltLicensed (d.left m) b u r t n m d.γ d.p d.κ d.ε σ ∧
  TiltLicensed (d.right m) r t b u n' (d.extra m) d.γ d.p d.κ' d.ε' σ' ∧
  (occupancy 144500 63000 (b+r) (u+t) 0 0 0 144500:ℚ)+σ+σ'≤ midLongSum

structure Conditions(d:TiltPost) (u t n n' m l a:ℕ):Prop where
 hp:0<d.p
 hn:0<n
 hn':0<n'
 hcharge:m=0∨tiltCharge d.j d.γ d.p m d.κ d.κ'
 hc:coupledLight l u 0 0 0
 hc':coupledLight a t 0 0 0

theorem Price.step(h₀:d.Price u t n n' m l a)
  (h₁:d.Price u t n n' m h c)
  (hb:b≤292)(hr:r≤292)(hn:0<n)(hn':0<n')
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (he:(b:ℚ)=x*l+y*h)(hf:(r:ℚ)=x*a+y*c):
  d.Price u t n n' m b r:=by
 obtain⟨σ₀,τ₀,f₀,g₀,c₀⟩:=h₀
 obtain⟨σ₁,τ₁,f₁,g₁,c₁⟩:=h₁
 refine⟨x*σ₀+y*σ₁,x*τ₀+y*τ₁,f₀.step f₁ hb hx hy hs he hf hn,
  g₀.step g₁ hr hx hy hs hf he hn',?_⟩
 · have eh:((b+r:ℕ):ℚ)=x*((l+a:ℕ):ℚ)+y*((h+c:ℕ):ℚ):=by
    simp only[Nat.cast_add,he,hf]
    ring
   have ho:=occupancy_blend hx hy hs eh 144500 63000 (u+t) 0 0 0 144500
   have hpay:=add_le_add (mul_le_mul_of_nonneg_left c₀ hx) (mul_le_mul_of_nonneg_left c₁ hy)
   linarith only[ho,hpay,congrArg (fun w=>w*midLongSum) hs]

theorem Price.trap(h₀:d.Price u t n n' m l a)(h₁:d.Price u t n n' m h a)
  (h₂:d.Price u t n n' m l (292-l))(h₃:d.Price u t n n' m h (292-h))
  (hl:l≤b)(hh:b≤h)(hh':h≤292)(ha:a≤r)(hr:b+r≤292)
  (hn:0<n)(hn':0<n'):
  d.Price u t n n' m b r:=by
 obtain⟨x,y,_,_,hx,hy,hs,he,_⟩:=coupled_bracket (s₁:=5920) (s₂:=5920) hl hh hh'
 have low:d.Price u t n n' m b a:=h₀.step h₁ (by omega) (by omega) hn hn'
  hx hy hs he (blend_const hs _)
 have high:d.Price u t n n' m b (292-b):=by
  refine h₂.step h₃ (by omega) (by omega) hn hn' hx hy hs he ?_
  rw[Nat.cast_sub (by omega:b≤292),Nat.cast_sub (by omega:l≤292),
   Nat.cast_sub hh',he]
  push_cast
  linear_combination -292*hs
 obtain⟨x',y',_,_,hx',hy',hs',he',_⟩:=
  coupled_bracket (s₁:=5920) (s₂:=5920) ha (by omega:r≤292-b) (by omega)
 exact low.step high (by omega) (by omega) hn hn' hx' hy' hs' (blend_const hs' _) he'

end TiltPost

local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H D:Form k}{c':ℕ}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f

theorem Leading.tilt_entry{q:TiltPost}
  (a:Leading ρ f E F H c)(h:Leading ρ f E F D c')
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)(hc':1035≤c')
  (hc₀:IsRelPrime (toE H) (toE D))
  (hn:0<n)(hn':0<n')(hp:0<q.p)
  (h₁:n≤(sites f jets D H).card)(h₂:n'≤(sites f jets H D).card)
  (h₃:m≤(hits f jets H ∩ hits f jets D).card)
  (hj:m=0∨tiltCharge q.j q.γ q.p m q.κ q.κ')
  (hp₀:q.Price (Raw.index H) (Raw.index D) n n' m H.totalDegree D.totalDegree):False:=by
 obtain⟨σ,τ,hx,hy,hb⟩:=hp₀
 have hpos:0<H.totalDegree+D.totalDegree:=by
  have hu:=a.incidence.index_le
  have hv:=a.incidence.mem_index a.active
  omega
 have hx':(g.supply.unevenX (toE H) (toE D) q.p:ℚ)<σ:=by
  unfold TiltPost.left at hx
  by_cases hm:m=0
  · subst m
    exact a.tilt_primary h g fit hc hn h₁ le_rfl le_rfl hp hx
  rw[if_neg hm] at hx
  have hq:=hj.resolve_left hm
  exact a.tilt_shared h g fit hc hn h₁ le_rfl le_rfl hp hc' hy.toTiltTarget
   (Nat.pos_of_ne_zero hm) h₃ hq.1 hq.2.1 hq.sound hx
 unfold TiltPost.right TiltPost.extra at hy
 by_cases hm:q.p=1∧0< m
 · rw[if_pos hm,if_pos hm.1] at hy
   have hq:=hj.resolve_left hm.2.ne'
   have hs:((q.κ':ℚ)+(q.p:ℚ)*q.κ)*tiltFee ≤
     (q.j:ℚ)*(2*(q.γ:ℚ)+2-((q.p:ℚ)+1)*(q.j+1))*720*m:=by
    have he:=hq.sound
    rw[hm.1] at he ⊢
    simpa only[Nat.cast_one,one_mul,add_comm] using he
   have hy':=h.tilt_shared a g fit hc' hn' h₂ le_rfl le_rfl hp hc hx.toTiltTarget
    hm.2 (by rw[inter_comm];exact h₃) hq.1 hq.2.1 hs hy
   rw[hm.1] at hx' hy'
   exact g.supply.combined h.incidence.toTypeCap a.incidence.toTypeCap hc₀.symm hpos
    le_rfl le_rfl ((Nat.cast_le.mpr (g.supply.zip_le_uneven _ _)).trans_lt hx')
    ((Nat.cast_le.mpr (g.supply.zip_le_uneven _ _)).trans_lt hy') hb
 rw[if_neg hm,show(if q.p=1 then m else 0)=0 by split<;>omega] at hy
 have hy':=h.tilt_secondary a g fit hc' hn' h₂ le_rfl le_rfl hp hy
 exact g.supply.uneven hp a.incidence.toTypeCap h.incidence.toTypeCap le_rfl le_rfl hx' hy' hb

end
end
section
open Finset Census Aster71.Tests Aster71.Layers
variable{b h l r a u t p n n' m γ j κ κ' ε ε' σ σ':ℕ}
set_option maxHeartbeats 1800000
namespace Quote

def up(a b:ℕ):=(a+b-1)/b

def near(n:ℕ):=
 let x:=2^((n.log2+2)/2)
 let y:=(x+n/x)/2
 let z:=(y+n/y)/2
 let u:=(z+n/z)/2
 let v:=(u+n/u)/2
 let w:=(v+n/v)/2
 (w+n/w)/2

def root(n d:ℕ):=near ((n-1)/d)+1

def center(h k c z d f κ N:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=centerI h z g f q N
 let p:=premI h z g N
 let a:=if b=0 then p else min p (up (p^2*q) (4*b*d))
 b+2+up (a*κ*f) d

def shared(h g z n m γ κ:ℕ):=
 let d:=720*n
 let a:=rawI h z g 6160000000 d 144500
 let t:=up (premI h z g 144500^2) (2*a)
 a+2+up (t*κ*6160000000) d-tiltDiscountI h z g 6160000000 d γ 144500 n m

def tilt(mode b u r t n m γ p κ ε:ℕ):=
 let h:=Thinhv b u 5920
 let k:=Thinmv b u 5920 b u
 let c:=Thinmv b u 5920 r t
 let z:=Thinmv b u 5920 144503 63003+ε
 if mode=0 then up (center h (p*k+c) 0 (p*z) (720*n*p) 6160000000 (κ*p) 144500) (p^3)
 else
  let g:=k+p*c
  tiltCorrI h k c z p 144500 +
  if mode=1 then center h g 0 z (720*n) 6160000000 κ 144500 else shared h g z n m γ κ

def slack(b u n κ:ℕ):=
 let y:=Thinmv b u 5920 144503 63003
 let f:=6160000000
 root (194000*y*63003*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)) (f*(123*6*f))

def offer(h u s t n n' m p j:ℕ):TiltPost:=
 let k:=Thinmv h u 5920 h u
 let d:=Thinmv s t 5920 s t
 let e:=slack h u (n+m) k
 let f:=slack s t (n'+if p=1 then m else 0) d
 let γ:=if m=0 then 0 else
  max j (up ((k+p*d)*6160000000+j*((p+1)*(j+1)-2)*720*m) (j*1440*m))
 ⟨p,j,γ,k,e,d,f⟩

end Quote

namespace TiltPost
variable{d:TiltPost}

def point(d:TiltPost)(u t n n' m b r:ℕ):=
 let x:=Quote.tilt (d.left m) b u r t n m d.γ d.p d.κ d.ε
 let y:=Quote.tilt (d.right m) r t b u n' (d.extra m) d.γ d.p d.κ' d.ε'
 tiltStopI (d.left m) b u r t n m d.γ d.p d.κ d.ε x ∧
 tiltStopI (d.right m) r t b u n' (d.extra m) d.γ d.p d.κ' d.ε' y ∧
 tiltTotal (b+r) (u+t) x y

instance:Decidable (d.point u t n n' m b r):=by
 unfold point;dsimp only;infer_instance

def ready(d:TiltPost)(u t n n' m l a:ℕ):=
 3≤u∧u≤102∧3≤t∧t≤102∧0<n∧0<n'∧0<d.p∧0<d.ε∧0<d.ε' ∧
 (m=0∨tiltCharge d.j d.γ d.p m d.κ d.κ') ∧
 coupledLight l u 0 0 0∧coupledLight a t 0 0 0

instance:Decidable (d.ready u t n n' m l a):=by
 unfold ready;infer_instance

theorem at_point(hc:d.ready u t n n' m l a)(hp:d.point u t n n' m b r)
  (hl:l≤b)(ha:a≤r)(hb:b≤292)(hr:r≤292):
  d.Price u t n n' m b r:=by
 obtain⟨hu,hu',ht,ht',_,_,_,he,he',_,h₁,h₂⟩:=hc
 obtain⟨hx,hy,hz⟩:=hp
 exact⟨_,_,hx.sound hu hu' hb he h₁ hl,hy.sound ht ht' hr he' h₂ ha,hz.sound⟩

def check(d:TiltPost)(u t n n' m l h a:ℕ):=
 h+a≤292∧d.ready u t n n' m l a ∧
 d.point u t n n' m l a∧d.point u t n n' m h a ∧
 d.point u t n n' m l (292-l)∧d.point u t n n' m h (292-h)

instance:Decidable (d.check u t n n' m l h a):=by unfold check;infer_instance

theorem certified(hc:d.check u t n n' m l h a)(hl:l≤b)(hh:b≤h)
  (ha:a≤r)(hr:b+r≤292):
  d.Price u t n n' m b r:=by
 obtain⟨hw,hq,h₀,h₁,h₂,h₃⟩:=hc
 exact Price.trap (at_point hq h₀ le_rfl le_rfl (by omega) (by omega))
  (at_point hq h₁ (by omega) le_rfl (by omega) (by omega))
  (at_point hq h₂ le_rfl (by omega) (by omega) (by omega))
  (at_point hq h₃ (by omega) (by omega) (by omega) (by omega)) hl hh (by omega) ha hr
  hq.2.2.2.2.1 hq.2.2.2.2.2.1

end TiltPost
end
end Aster71.Contact.Entry
end
set_option maxHeartbeats 2400000
noncomputable section
namespace Aster71.Contact.Entry
open Finset Census Aster71.Tests Aster71.Layers
variable{b h l r a c u t n m z:ℕ}
namespace Auto

def gate(l h u n code i j:ℕ):Port:=
 let v:=if code=4 then 123 else vRate u
 let q:=code%5
 let s:=if q=4 then 5920 else max ((if q=1 then 40 else if q=2 then 46 else 33)*v)
  (40*((if q=3 then h else l)-1))
 let w:=if q=4 then s else max s (40*(h-1))
 let k:=if code=4 then Thinmv h u w h u else mv h u w h u
 let y:=if code=4 then Thinmv h u w 144503 63003 else mv h u w 144503 63003
 let f:=if code=4 then 6160000000 else if code<4 then 7729500000 else 117768^2
 let curve:=if code=4 then 194000 else 117768
 let p:=max (144503*20*v) (63003*s)
 let e:=Quote.root (curve*y*p*min (6*(720*n)+3*k*f) (12*(720*n)+k*f)) (f*(s*v*6*f))
 ⟨(if code=4 then 2 else if code<4 then 1 else 0),⟨l,h,s,w,e,i,j⟩⟩

def price(P:Port)(mode u r t n:ℕ):=
 let D:=P.win
 let K:=if P.kind=2 then Thinmv D.hi u D.right D.hi u else mv D.hi u D.right D.hi u
 let f:=if P.kind=2 then 6160000000 else if P.kind=1 then 7729500000 else 117768^2
 let N:=if mode=2 then 144501 else 144500/(D.lo+r)+1
 let stop:=fun b s=>
  let d:=if P.kind=2 then Thinhv b u s else hv b u s
  let v:=if P.kind=2 then Thinmv b u s else mv b u s
  Quote.center d (v b u+v r t) 0 (v 144503 63003+D.eps) (720*n) f K N
 max (stop D.lo D.left) (stop D.hi D.right)

def dual(l h u a c t n m z:ℕ):=
 let P:=gate l h u n (z%10) 1 1
 let Q:=gate a c t m (z/10%10) (z/100%512) (z/51200)
 let v:=price P 1 u 0 0 n
 0<n∧0<m∧v≤coupledBudget∧P.valid 1 u 0 0 n v ∧
  Q.valid 0 t l u m (coupledBudget-v)

instance:Decidable (dual l h u a c t n m z):=by unfold dual;dsimp only;infer_instance

theorem dual_price(hg:dual l h u a c t n m z)
  (hu:3≤u)(ht:3≤t)(hl:l≤b)(hh:b≤h)(ha:a≤r)(hc:r≤c):
  ∃σ σ':ℚ,PortCost 1 b u 0 0 n σ∧PortCost 0 r t l u m σ'∧σ+σ'≤midLongSum:=by
 obtain⟨_,_,hv,hp,hq⟩:=hg
 refine⟨_,_,Port.sound hp hu hl hh,Port.sound hq ht ha hc,?_⟩
 rw[←Nat.cast_add,Nat.add_sub_of_le hv]
 exact coupledBudget_lt.le

def zip(l h u a c t n m z:ℕ):=
 let P:=gate l h u n (z%10) 1 1
 let Q:=gate a c t m (z/10) 1 1
 let v:=price P 2 u a t n
 let w:=price Q 2 t l u m
 0<n∧0<m∧P.valid 2 u a t n v∧Q.valid 2 t l u m w∧tiltTotal (a+l) (t+u) v w

instance:Decidable (zip l h u a c t n m z):=by unfold zip;dsimp only;infer_instance

theorem zip_price(hg:zip l h u a c t n m z)
  (hu:3≤u)(ht:3≤t)(hl:l≤b)(hh:b≤h)(ha:a≤r)(hc:r≤c):
  ∃σ σ':ℚ,PortCost 2 b u a t n σ∧PortCost 2 r t l u m σ' ∧
   (occupancy 144500 63000 (a+l) (t+u) 0 0 0 144500:ℚ)+σ+σ'≤ midLongSum:=by
 obtain⟨_,_,hp,hq,hv⟩:=hg
 exact⟨_,_,Port.sound hp hu hl hh,Port.sound hq ht ha hc,hv.sound⟩

end Auto
end Aster71.Contact.Entry
end
