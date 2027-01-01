import ProximityPrize.SubmissionLower.CoastStock18
import ProximityPrize.SubmissionLower.CoastStock18
set_option linter.all false
set_option Elab.async false
namespace Iris71.Geo.Radial.Quintic.Uniform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
open ProximityPrize.Benchmark Atlas71.Physical Atlas71.Physical.Mixed
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
structure Receipt(q:Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.capW<p7000
 budget:q.A+q.a*(q.capW+q.capW/2)≤p7000
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 endBox:q.capD<5*I₀∨q.capW<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 motion:0<c
 ceiling:τ*c₀≤τ₀*c
 cost:p7000*M+2900*p7000*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p7000 M top i j m
  (if m<R₀ then b i j m else 0)
 surplus:36*(spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
  6*1024^2*principal S q.capD q.capW J (q.A-1) (q.B-1) h
variable{a:Page}{q:Tray}{h J S τ c fee I₀ v:ℕ}
theorem fromAudit(ok:a.Audit 0 a.stop v)(hv:v<Page.reject)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.totalSix q τ c c I₀ v:ℤ) <
   6*1024^2*Atlas71.Physical.Mixed.principal S q.capD q.capW J (q.A-1) (q.B-1) h):
  ∃b,Receipt q τ c c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.afford hv fit.matchesTray fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
  fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
 have hh:spending q τ c c a.cut p7000 I₀ a.length b≤a.totalSix q τ c c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end
section
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
structure Book where
 p:Page
 x:Stock
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 tailCount:ℕ
 V:ℕ
namespace Book
def rail(r:Book)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def panel(r:Book)(a b:ℕ):Tray:=⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47226+h-2*m
def breadth(r:Book)(h:ℕ):=3*(h-r.save)
def full(r:Book):=jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:Book):=r.tailCount*r.A*r.p.B
def margin(r:Book)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*gross r.x r.J r.A r.p.B h -
  36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)
def Ready(r:Book):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<p7000∧r.A+r.ah*(r.p.W+r.p.W/2)≤p7000 ∧
 (r.p.D<5*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47226+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 p7000*r.p.M+2900*p7000*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5547∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178295+r.p.W ∧
 r.V<Page.reject∧0<r.margin (max r.lo 981:ℕ)∧0<r.margin r.p.top∧981<r.p.top
instance (r:Book):Decidable r.Ready:=by unfold Ready;infer_instance
structure Checked(r:Book):Prop where
 stock:r.x.Verified
 audit:r.p.Audit 0 r.p.stop r.V
 drift:Quintic.drift r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop=r.F
 tails:depthTail r.p.D r.p.W=r.tailCount
 ready:r.Ready
variable{r:Book}{a b h m:ℕ}
theorem interpolate(r:Book)(l t h:ℤ):
  (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t:=by
 unfold margin gross Stock.bank
 ring
theorem profit(ok:r.Checked)(low:r.lo≤h)(cut:981≤h)(high:h≤r.p.top):0<r.margin h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo 981:ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo 981:ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo 981:ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo 981:ℕ):ℤ))*r.margin h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)
theorem drift_le(ok:r.Checked)(ha:r.al≤a)(hb:r.p.lo≤b):
  driftSix (r.panel a b) (r.rail b)≤r.F:=by
 rw[←ok.drift,drift,blocks_eq]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold driftSix
 apply sum_le_sum
 intro i _
 simp only[boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)
theorem tail_eq(ok:r.Checked)(a b:ℕ):
  tailSix (r.panel a b)=r.tail:=by
 rw[tail,←ok.tails,depthTail,blocks_eq]
 simp only[tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]
end Book
end
end Iris71.Geo.Radial.Quintic.Uniform
namespace Iris71.Geo.Radial.Quintic.Uniform.Book
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable{r:Book}{a b h m:ℕ}
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
structure Window(r:Book) (a b h m:ℕ):Prop where
 low:r.lo≤h
 cutoff:981≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem fits(ok:r.Checked)(w:r.Window a b h m):Mixed.Fits r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase
theorem height(ok:r.Checked)(w:r.Window a b h m):
  2*h≤r.breadth h∧tangent h m≤r.p.τ+(h-r.lo)∧r.breadth h=r.p.c+3*(h-r.lo) ∧
  tangent h m*r.p.c≤r.p.τ*r.breadth h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.breadth h=r.p.c+3*(h-r.lo):=by unfold breadth;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]
theorem within(ok:r.Checked)(w:r.Window a b h m):
  r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
  (by omega),hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold rail at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[panel]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold rail
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*p7000) hb') (p7000*r.p.M)) hfee
end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
theorem cash(ok:r.Checked)(w:r.Window a b h m):
  36*(r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V:ℤ) <
   6*1024^2*Mixed.principal r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h:=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=profit ok w.low w.cutoff w.high
 have hs:=gross_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V:ℤ) ≤
   1024^2*((r.p.c+3*((h:ℤ)-r.lo))*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.breadth h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
  have h₃:=drift_le ok w.tags.1 w.tags.2.2.1
  have h₄:boxSix (r.panel a b) 0 0=r.full:=by simp[panel,boxSix,full]
  rw[Page.totalSix,h₄,tail_eq ok]
  push_cast
  have h₅:0≤(r.p.c:ℤ)+3*((h:ℤ)-r.lo):=by omega
  rw[h₂]
  gcongr
 unfold margin at hx
 dsimp only at hx
 linarith only[hh,hx,hs]
theorem produce(ok:r.Checked)(w:r.Window a b h m):
  ∃f,Receipt (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact fromAudit ok.audit hv (within ok w) (cash ok w)
end
end Iris71.Geo.Radial.Quintic.Uniform.Book
namespace Iris71.Geo.Radial.Quintic.Uniform.Catalog
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem Row.single{r:Book}(ok:r.Checked):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩
variable{l t s k f A B x y:ℕ}
theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'
def Column(l t s k f g A B:ℕ):Prop:=
 Row l t s k f A B 17 80∧Row l t s k g A B 81 100
def Lane(l t s k:ℕ):Prop:=
 Column l t s k 730 980 1 900 ∧
 Column l t s k 770 980 901 3000 ∧
 Column l t s k 830 980 3001 6000 ∧
 Column l t s k 919 980 6001 11000
theorem Column.find{g:ℕ}(c:Column l t s k f g A B){a b:ℕ}(ha:A≤a)(ha':a≤B)
  (hb:17≤b)(hb':b≤100):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=(if 80<b then g else f)∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 split
 · exact c.2 a b ha ha' (by omega) hb'
 · exact c.1 a b ha ha' hb (by omega)
theorem Lane.find(u:Lane l t s k){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:17≤b)(hb':b≤100):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=Quintic.Catalog.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Quintic.Catalog.charge
 by_cases h:a≤900
 · simp only[if_pos h]
   exact Column.find u.1 ha h hb hb'
 simp only[if_neg h]
 by_cases j:a≤3000
 · simp only[if_pos j]
   exact Column.find u.2.1 (by omega) j hb hb'
 simp only[if_neg j]
 by_cases k':a≤6000
 · simp only[if_pos k']
   exact Column.find u.2.2.1 (by omega) k' hb hb'
 simp only[if_neg k']
 exact Column.find u.2.2.2 (by omega) ha' hb hb'
end Iris71.Geo.Radial.Quintic.Uniform.Catalog
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Uniform
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
section
/-- A single uniform lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<5*I₀∨w₀<I₀∨A≤planeA F*I₀∨B≤planeB F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ c c cut p7000 M R₀ μ (b i))
  (hsurplus:36*bill (tray F A B d₀ w₀) τ c c cut I₀ R₀ b <
   (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+2900*p7000*planeB F:=by
 obtain⟨nh,U,u⟩:=obtain_uniform (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) le_rfl u.cap
  (bundle g s U₀ A B d₀ w₀ τ c c) (fun _=>bundle_box F hA hB)
  (fun _ _ hv _ hz=>bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply bin_empty
   simpa only[tray,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end
section
variable{τ₀ c₀ lo hi top fee:ℕ}
theorem subset_of_receipt(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate p7000 top)
  (rc:Receipt (tray F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.motion
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine count_subset l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.endBox (fun i j m=>quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
 intro i hi'
 exact(of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
  hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char c
end
section
variable{book:Book}{m:ℕ}
/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound(ok:book.Checked)(win:book.Window (planeA F) (planeB F) h m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
  (l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hprice':μ≤rate p7000 book.p.top):
  Γ.card<book.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=Book.produce ok win
 have hf:tray F book.A book.p.B book.p.D book.p.W=book.panel (planeA F) (planeB F):=by
  simp only[tray,hx,hy,Book.panel]
 rw[←hf] at hb'
 exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end
end Iris71.Geo.Radial.Quintic.Uniform
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Uniform.Catalog
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem Lane.price(u:Lane 981 1256 0 0)
  (hl:981≤h)(hu:h≤1256)(hm':m≤h)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:17≤planeB F)(hb':planeB F≤100)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge true (planeA F) (planeB F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,hl,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hc win hx hy ha ha' (by omega) on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=naR0 hi
 unfold rate
 gcongr
end Iris71.Geo.Radial.Quintic.Uniform.Catalog
end
