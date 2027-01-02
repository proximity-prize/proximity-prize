import ProximityPrize.SubmissionLower.PeakLots7114
import ProximityPrize.SubmissionLower.QuinticWide20
import ProximityPrize.SubmissionLower.QuinticContact
import ProximityPrize.SubmissionLower.TernarySupply
import ProximityPrize.SubmissionLower.QuinticTopGridCJoin
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
set_option synthInstance.maxHeartbeats 180000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
-- Proof-evaluation ideas from iwantaname21's PR #1027, adapted for 71.20.
namespace ahk.Geo.ahm.ahl.ChargeMoments20
open Finset baw.avW.Mixed baw.avW.Mixed.dQE
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
private def radix:ℕ:=0x100000000000000000000000000000000
private def tri(d:ℕ):=d *ₙ (d +ₙ 1) *ₙ (d +ₙ 2)
private def jj(d w:ℕ):=
 bif Nat.ble (2 *ₙ d) w then tri d else
  3 *ₙ ((w +ₙ 1) /ₙ 2) *ₙ ((w +ₙ 2) /ₙ 2) *ₙ (2 *ₙ d +ₙ 1 -ₙ w) +ₙ tri (w -ₙ d -ₙ 1)
private theorem joe(d w:ℕ):jj d w=baq d w:=by
 unfold jj baq
 cases h:Nat.ble (2 *ₙ d) w with
 | true=>rw[if_pos (show 2*d≤w from Nat.ble_eq.mp h)];rfl
 | false=>
   rw[if_neg (show ¬(2*d≤w) from fun ht=>by have he:=Nat.ble_eq.mpr ht; change Nat.ble (2 *ₙ d) w=true at he;rw[h] at he;contradiction)]
   rfl
private def val(D W A x a n i:ℕ):=
 let j:=n +ₙ i +ₙ 1
 jj (D +ₙ 1 -ₙ x *ₙ j) (W +ₙ 1 -ₙ j) *ₙ (A -ₙ a *ₙ j) *ₙ (radix +ₙ j)
private theorem ve(D W A x a n i:ℕ):
 val D W A x a n i=radix*rsc D W A x a (n+i)+rsc D W A x a (n+i)*(n+i+1):=by
 rw[mul_comm radix,←Nat.mul_add]
 unfold val rsc
 rw[←joe]
 rfl
private theorem sep{r s t u v z:ℕ}(he:r*u+v=r*s+t)(hv:v≤z*u)(ht:t<r)(hc:z*s<r):
 u=s∧v=t:=by
 have hu:u≤s:=by
  by_contra! h
  have h':=Nat.mul_le_mul_left r h
  rw[Nat.mul_succ] at h'
  omega
 have hl:s≤u:=by
  by_contra! h
  have h':=Nat.mul_le_mul_left r h
  rw[Nat.mul_succ] at h'
  have hh:=Nat.mul_le_mul_left z hu
  omega
 have e:=le_antisymm hu hl
 exact ⟨e,Nat.add_left_cancel (e ▸ he: r*s+v=r*s+t)⟩
private theorem extendDrift{D W A x a n u v:ℕ}(h:hIS D W A x a n u v)(m s t:ℕ)
 (hs:blocks (val D W A x a n) m=radix*s+t)(ht:t<radix∧(n+m)*s<radix):
 hIS D W A x a (n+m) (u+s) (v+t):=by
 apply hIS.extend h m s t
 all_goals
  have he:=hs
  rw[dQM] at he
  simp only[ve,sum_add_distrib,←Finset.mul_sum] at he
  have h₁:(∑i∈range m,rsc D W A x a (n+i)*(n+i+1))≤(n+m)*∑i∈range m,rsc D W A x a (n+i):=by
   rw[Finset.mul_sum]
   apply sum_le_sum
   intro j hj
   rw[mul_comm (n+m)]
   exact Nat.mul_le_mul_left _ (by have:=mem_range.mp hj;omega)
  rw[dQM]
  first|exact (sep he h₁ ht.1 ht.2).1|exact (sep he h₁ ht.1 ht.2).2

private def Moments (f : ℕ → ℕ) (n s t : ℕ) : Prop :=
  (∑ i ∈ range n, f i) = s ∧ (∑ i ∈ range n, f i * i) = t

private theorem unpack {f : ℕ → ℕ} {n s t : ℕ}
    (h : blocks (fun i => Nat.mul (f i) (Nat.add radix i)) n = radix*s+t)
    (hb : t < radix ∧ n*s < radix) : Moments f n s t := by
  change blocks (fun i => f i * (radix + i)) n = _ at h
  rw [dQM] at h
  simp only [mul_add, sum_add_distrib, ← Finset.sum_mul] at h
  rw [mul_comm _ radix] at h
  refine sep h ?_ hb.1 hb.2
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm n]
  exact Nat.mul_le_mul_left _ (mem_range.mp hi).le

private theorem secantPay {f : ℕ → ℕ} {n s t : ℕ} (h : Moments f n s t)
    (B b cost : ℕ) (hcost : cost + b*t ≤ B*s) :
    cost ≤ blocks (fun i => f i * (B-b*i)) n := by
  rw [dQM]
  rw [← h.1, ← h.2, Finset.mul_sum, Finset.mul_sum] at hcost
  apply Nat.le_of_add_le_add_right (hcost.trans _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_comm B, mul_left_comm b, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

private def small (x y : ℕ) := Nat.sub x (Nat.sub x y)
private def large (x y : ℕ) := Nat.add x (Nat.sub y x)
private theorem small_eq (x y : ℕ) : small x y = min x y := by change x-(x-y)=_; omega
private theorem large_eq (x y : ℕ) : large x y = max x y := by change x+(y-x)=_; omega
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
local infixl:70 (priority:=high) "/" => Nat.div
private def squareSum (a b n : ℕ) :=
  n*(6*a*(a+1)+3*b*(2*a+1)*(n-1)+b*b*(n-1)*(2*n-1))
private def weight (k D W A hi i : ℕ) :=
  let d := D-5*i
  let w := W-i
  let a := w+4-d
  let T := (d+4*w+1)/k
  let b := large a (T/4+1)
  let U := small d (w/2)+1
  (squareSum a 1 (U-a)-squareSum (4*b-T) 4 (U-b))*(A-hi*i)
end

private theorem ordinary (D W A hi : ℕ) :
    weight 4 D W A hi = fun i => hIW.lower (D-5*i) (W-i)*(A-hi*i) := by
  funext i
  simp only [weight, small_eq, large_eq]
  rfl
private theorem ternary (D W A hi : ℕ) :
    weight 3 D W A hi = fun i => d32.hIW.lower (D-5*i) (W-i)*(A-hi*i) := by
  funext i
  simp only [weight, small_eq, large_eq]
  rfl

private theorem row0 :
    Moments (fun i => hIW.lower (88021-5*i) (28892-i)*(2091702233-900*i)) 17605
      75081227617098308176060908 339279634052688519500640744936 := by
  rw [← ordinary]
  exact unpack Kq Kq

private theorem row1 :
    Moments (fun i => hIW.lower (52000-5*i) (17068-i)*(2107664633-900*i)) 10401
      9223260113668575574815324 24632122156087417636141992024 := by
  rw [← ordinary]
  exact unpack Kq Kq

private theorem row2 :
    Moments (fun i => hIW.lower (37000-5*i) (12145-i)*(2076055433-3000*i)) 7401
      2325578644127803880986824 4414873317350193605423169948 := by
  rw [← ordinary]
  exact unpack Kq Kq

private theorem row3 :
    Moments (fun i => hIW.lower (37000-5*i) (12145-i)*(2021404433-6000*i)) 7401
      2257783044396061318990824 4279005075917427714404937948 := by
  rw [← ordinary]
  exact unpack Kq Kq

private theorem row4 :
    Moments (fun i => hIW.lower (37000-5*i) (12145-i)*(1930319433-11000*i)) 7401
      2144790378176490382330824 4052558006862817896041217948 := by
  rw [← ordinary]
  exact unpack Kq Kq

private theorem row5 :
    Moments (fun i => d32.hIW.lower (52000-5*i) (17068-i)*(2107664633-900*i)) 10401
      10676355331866150157999404 32795031511385051615552704908 := by
  rw [← ternary]
  exact unpack Kq Kq

private theorem row6 :
    Moments (fun i => d32.hIW.lower (88021-5*i) (28892-i)*(2091702233-900*i)) 17605
      86899343805685126492236720 451622334065969583501264762276 := by
  rw [← ternary]
  exact unpack Kq Kq

private theorem row7 :
    Moments (fun i => d32.hIW.lower (37000-5*i) (12145-i)*(2076055433-3000*i)) 7401
      2691460072978192148078220 5876180840853345899665228824 := by
  rw [← ternary]
  exact unpack Kq Kq

private theorem row8 :
    Moments (fun i => d32.hIW.lower (52000-5*i) (17068-i)*(2053900433-3000*i)) 10401
      10370911840007664532770204 31798169663910702152102569308 := by
  rw [← ternary]
  exact unpack Kq Kq

private theorem row9 :
    Moments (fun i => d32.hIW.lower (37000-5*i) (12145-i)*(2021404433-6000*i)) 7401
      2611850384551804589954220 5691314438804047958560228824 := by
  rw [← ternary]
  exact unpack Kq Kq

private theorem row10 :
    Moments (fun i => d32.hIW.lower (37000-5*i) (12145-i)*(1930319433-11000*i)) 7401
      2479167570507825326414220 5383203768721884723385228824 := by
  rw [← ternary]
  exact unpack Kq Kq
end ahk.Geo.ahm.ahl.ChargeMoments20

section
namespace ahk.Geo.ahm.ahl.Uniform
section
open ProximityPrize.Benchmark baw.avW baw.avW.Mixed
structure dQH(q:baG) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<5*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 agt:0<c
 af6:τ*c₀≤τ₀*c
 cost:bb9*M+2900*bb9*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut bb9 M top i j m
  (if m<R₀ then b i j m else 0)
 bhu:36*(dQ9 q τ t c cut bb9 I₀ R₀ b:ℤ) <
  6*1024^2*principal S q.dQS q.dQT J (q.A-1) (q.B-1) h
variable{a:Page}{q:baG}{h J S τ c fee I₀ v:ℕ}
theorem dQZ(ok:a.dQz 0 a.stop v)(hv:v<Page.aPM)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.dRe q τ c c I₀ v:ℤ) <
   6*1024^2*baw.avW.Mixed.principal S q.dQS q.dQT J (q.A-1) (q.B-1) h):
  ∃b,dQH q τ c c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.aEm hv fit.dQ2 fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.dQY,
  fit.steps,fit.agt,fit.af6,fit.cost,hc,?_⟩
 have hh:dQ9 q τ c c a.cut bb9 I₀ a.length b≤a.dRe q τ c c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end
section
open Finset ProximityPrize.Benchmark baw.avW.Mixed.dQE
open baw.avW
open scoped Classical
structure a9d where
 p:Page
 x:cfs
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 dRc:ℕ
 V:ℕ
namespace a9d
def aSZ(r:a9d)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def ak5(r:a9d)(a b:ℕ):baG:=⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47226+h-2*m
def dQP(r:a9d)(h:ℕ):=3*(h-r.save)
def full(r:a9d):=baq (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:a9d):=r.dRc*r.A*r.p.B
def aEZ(r:a9d)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*aaL r.x r.J r.A r.p.B h -
  36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*bb9*r.V)
def dcu(r:a9d):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<bb9∧r.A+r.ah*(r.p.W+r.p.W/2)≤bb9 ∧
 (r.p.D<5*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47226+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 bb9*r.p.M+2900*bb9*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5588∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178276+r.p.W ∧
 r.V<Page.aPM∧0<r.aEZ (max r.lo 1145:ℕ)∧0<r.aEZ r.p.top∧1145<r.p.top
instance (r:a9d):Decidable r.dcu:=by unfold dcu;infer_instance
structure aEg(r:a9d):Prop where
 atj:r.x.dQJ
 dLS:r.p.dQz 0 r.p.stop r.V
 aaE:ahl.aaE r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop=r.F
 tails:dQV r.p.D r.p.W=r.dRc
 ready:r.dcu
variable{r:a9d}{a b h m:ℕ}
theorem interpolate(r:a9d)(l t h:ℤ):
  (t-l)*r.aEZ h=(t-h)*r.aEZ l+(h-l)*r.aEZ t:=by
 unfold aEZ aaL cfs.dQK
 ring
theorem dQ7(ok:r.aEg)(low:r.lo≤h)(cut:1145≤h)(high:h≤r.p.top):0<r.aEZ h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo 1145:ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo 1145:ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo 1145:ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo 1145:ℕ):ℤ))*r.aEZ h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)
theorem dQX(ok:r.aEg)(ha:r.al≤a)(hb:r.p.lo≤b):
  dQW (r.ak5 a b) (r.aSZ b)≤r.F:=by
 rw[←ok.aaE,aaE,dQM]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold dQW
 apply sum_le_sum
 intro i _
 simp only[dQO,ak5,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)
theorem aen(ok:r.aEg)(a b:ℕ):
  dRd (r.ak5 a b)=r.tail:=by
 rw[tail,←ok.tails,dQV,dQM]
 simp only[dRd,limit,baG.depth,baG.agE,ak5,dQO,mul_zero,Nat.sub_zero,sum_mul]
end a9d
end
end ahk.Geo.ahm.ahl.Uniform
namespace ahk.Geo.ahm.ahl.Uniform.a9d
open Finset ProximityPrize.Benchmark baw.avW.Mixed.dQE
open baw.avW
open scoped Classical
variable{r:a9d}{a b h m:ℕ}
section
structure aj0(r:a9d) (a b h m:ℕ):Prop where
 low:r.lo≤h
 ahw:1145≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem fits(ok:r.aEg)(w:r.aj0 a b h m):Mixed.ajh r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase
theorem height(ok:r.aEg)(w:r.aj0 a b h m):
  2*h≤r.dQP h∧tangent h m≤r.p.τ+(h-r.lo)∧r.dQP h=r.p.c+3*(h-r.lo) ∧
  tangent h m*r.p.c≤r.p.τ*r.dQP h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.dQP h=r.p.c+3*(h-r.lo):=by unfold dQP;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]
theorem adG(ok:r.aEg)(w:r.aj0 a b h m):
  r.p.Within (r.ak5 a b) (tangent h m) (r.dQP h) (r.aSZ b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
  (by omega),hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold aSZ at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[ak5]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold aSZ
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*bb9) hb') (bb9*r.p.M)) hfee
end
section
theorem a4T(ok:r.aEg)(w:r.aj0 a b h m):
  36*(r.p.dRe (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) (r.aSZ b) r.V:ℤ) <
   6*1024^2*Mixed.principal r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h:=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=dQ7 ok w.low w.ahw w.high
 have hs:=dQ0 ok.atj r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.dRe (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) (r.aSZ b) r.V:ℤ) ≤
   1024^2*((r.p.c+3*((h:ℤ)-r.lo))*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*bb9*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.dQP h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
  have h₃:=dQX ok w.tags.1 w.tags.2.2.1
  have h₄:dQO (r.ak5 a b) 0 0=r.full:=by simp[ak5,dQO,full]
  rw[Page.dRe,h₄,aen ok]
  push_cast
  have h₅:0≤(r.p.c:ℤ)+3*((h:ℤ)-r.lo):=by omega
  rw[h₂]
  gcongr
 unfold aEZ at hx
 dsimp only at hx
 linarith only[hh,hx,hs]
theorem dQ6(ok:r.aEg)(w:r.aj0 a b h m):
  ∃f,dQH (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) r.x.S r.J h r.p.cut (r.aSZ b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact dQZ ok.dLS hv (adG ok w) (a4T ok w)
end
end ahk.Geo.ahm.ahl.Uniform.a9d
namespace ahk.Geo.ahm.ahl.Uniform.dQA
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:a9d,r.aEg∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem Row.single{r:a9d}(ok:r.aEg):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩
variable{l t s k f A B x y:ℕ}
theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'
def dQB(l t s k f g A B:ℕ):Prop:=
 Row l t s k f A B 17 80∧Row l t s k g A B 81 100
def dQD(l t s k:ℕ):Prop:=
 dQB l t s k 730 980 1 900 ∧
 dQB l t s k 770 980 901 3000 ∧
 dQB l t s k 830 980 3001 6000 ∧
 dQB l t s k 919 980 6001 11000
theorem dQB.find{g:ℕ}(c:dQB l t s k f g A B){a b:ℕ}(ha:A≤a)(ha':a≤B)
  (hb:17≤b)(hb':b≤100):
  ∃r:a9d,r.aEg∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=(if 80<b then g else f)∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 split
 · exact c.2 a b ha ha' (by omega) hb'
 · exact c.1 a b ha ha' hb (by omega)
theorem dQD.find(u:dQD l t s k){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:17≤b)(hb':b≤100):
  ∃r:a9d,r.aEg∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=ahl.dQA.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold ahl.dQA.charge
 by_cases h:a≤900
 · simp only[if_pos h]
   exact dQB.find u.1 ha h hb hb'
 simp only[if_neg h]
 by_cases j:a≤3000
 · simp only[if_pos j]
   exact dQB.find u.2.1 (by omega) j hb hb'
 simp only[if_neg j]
 by_cases k':a≤6000
 · simp only[if_pos k']
   exact dQB.find u.2.2.1 (by omega) k' hb hb'
 simp only[if_neg k']
 exact dQB.find u.2.2.2 (by omega) ha' hb hb'
end ahk.Geo.ahm.ahl.Uniform.dQA
noncomputable section
namespace ahk.Geo.ahm.ahl.Uniform
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
section
/-- A single uniform lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem dQU(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<5*I₀∨w₀<I₀∨A≤bbf F*I₀∨B≤bbg F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ c c cut bb9 M R₀ μ (b i))
  (hsurplus:36*aav (dRf F A B d₀ w₀) τ c c cut I₀ R₀ b <
   (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+2900*bb9*bbg F:=by
 obtain⟨nh,U,u⟩:=dQ3 (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound l graph asH hx hy ha ha' hb on₀ hprice hμ hr (by omega) le_rfl u.cap
  (aLv g s U₀ A B d₀ w₀ τ c c) (fun _=>dQQ F hA hB)
  (fun _ _ hv _ hz=>dQR _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply dQL
   simpa only[dRf,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.dRb) (by norm_num)
end
section
variable{τ₀ c₀ lo hi top fee:ℕ}
theorem dRa(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate bb9 top)
  (rc:dQH (dRf F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.agt
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine dQU l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.dQY (fun i j m=>dQ8 bb9 (b i j m)) ?_ (bhu rc.bhu)
 intro i hi'
 exact(dQ4 rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.agt rc.af6
  hμ hprice' (b i) (rc.cover i hi')).dQ5 hc hτ rc.char c
end
section
variable{dQN:a9d}{m:ℕ}
/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem a9d.dQ1(ok:dQN.aEg)(win:dQN.aj0 (bbf F) (bbg F) h m)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h (a9d.tangent h m) (dQN.dQP h))
  (l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hprice':μ≤rate bb9 dQN.p.top):
  Γ.card<dQN.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=a9d.dQ6 ok win
 have hf:dRf F dQN.A dQN.p.B dQN.p.D dQN.p.W=dQN.ak5 (bbf F) (bbg F):=by
  simp only[dRf,hx,hy,a9d.ak5]
 rw[←hf] at hb'
 exact dRa l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (a9d.fits ok win) (a9d.height ok win).1 b hprice' hb'
end
end ahk.Geo.ahm.ahl.Uniform
end
noncomputable section
namespace ahk.Geo.ahm.ahl.Uniform.dQA
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem dQD.agx(u:dQD 1145 1336 0 0)
  (hl:1145≤h)(hu:h≤1336)(hm':m≤h)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:17≤bbg F)(hb':bbg F≤100)(on₀:On g s P Γ)
  (hp:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→dQC g s U₀ h τ C)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hw:μ≤rate bb9 h):
  Γ.card<ahl.dQA.charge true (bbf F) (bbg F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.aj0 (bbf F) (bbg F) h m:=⟨by omega,hl,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:dQC g s U₀ h (a9d.tangent h m) (b.dQP h):=by
  unfold a9d.tangent a9d.dQP
  apply lif<;>omega
 rw[←h₄]
 apply a9d.dQ1 hc win hx hy ha ha' (by omega) on₀ hp hμ hr hs ch agree he hh law graph asH
 apply hw.trans
 have hprice:=beg hi
 unfold rate
 gcongr
end ahk.Geo.ahm.ahl.Uniform.dQA
end
end
section
namespace ahk.Geo.ahm.ahl.Uniform.dQA.rua.aAv
def rxp:Page:=⟨88021,28892,179000,17,18,34208737,1336,46699,3225,47,2,244,190,10530⟩
private theorem rym:rxp.d06 0 244 6406986384582378996194144:=
 Page.d06.wide20 1 Kq
private theorem ryn:rxp.d06 244 488 6027467524112336428034400:=
 Page.d06.wide20 1 Kq
private theorem ryy:rxp.d06 488 732 5664411285045463462107520:=
 Page.d06.wide20 1 Kq
private theorem ryJ:rxp.d06 732 976 5318264075872210691827456:=
 Page.d06.wide20 1 Kq
private theorem ryM:rxp.d06 976 1220 4988150814508577445329728:=
 Page.d06.wide20 1 Kq
private theorem ryN:rxp.d06 1220 1464 4673458051130621274113568:=
 Page.d06.wide20 1 Kq
private theorem ryO:rxp.d06 1464 1708 4373485380498710886941600:=
 Page.d06.wide20 1 Kq
private theorem ryP:rxp.d06 1708 1952 4088366178091808876217792:=
 Page.d06.wide20 1 Kq
private theorem ryQ:rxp.d06 1952 2196 3817029796363666606211072:=
 Page.d06.wide20 1 Kq
private theorem ryR:rxp.d06 2196 2440 3559532141094011342197792:=
 Page.d06.wide20 1 Kq
private theorem ryo:rxp.d06 2440 2684 3314937328581333524518496:=
 Page.d06.wide20 1 Kq
private theorem ryp:rxp.d06 2684 2928 3083159158045338540961600:=
 Page.d06.wide20 1 Kq
private theorem ryq:rxp.d06 2928 3172 2864009750337427495053440:=
 Page.d06.wide20 1 Kq
private theorem ryr:rxp.d06 3172 3416 2656183958121877956427360:=
 Page.d06.wide20 1 Kq
private theorem rys:rxp.d06 3416 3660 2460027878457087308809440:=
 Page.d06.wide20 1 Kq
private theorem ryt:rxp.d06 3660 3904 2274755722036947414265600:=
 Page.d06.wide20 1 Kq
private theorem ryu:rxp.d06 3904 4148 2099916542717055892822400:=
 Page.d06.wide20 1 Kq
private theorem ryv:rxp.d06 4148 4392 1935417906253732085671680:=
 Page.d06.wide20 1 Kq
private theorem ryw:rxp.d06 4392 4636 1780790706635383887631040:=
 Page.d06.wide20 1 Kq
private theorem ryx:rxp.d06 4636 4880 1635478065975409983862240:=
 Page.d06.wide20 1 Kq
private theorem ryz:rxp.d06 4880 5124 1499175406539342269320640:=
 Page.d06.wide20 1 Kq
private theorem ryA:rxp.d06 5124 5368 1371373377294103918326560:=
 Page.d06.wide20 1 Kq
private theorem ryB:rxp.d06 5368 5612 1251902898940890664243360:=
 Page.d06.wide20 1 Kq
private theorem ryC:rxp.d06 5612 5856 1140470890759069389263840:=
 Page.d06.wide20 1 Kq
private theorem ryD:rxp.d06 5856 6344 1976094833102938898412000:=
 Page.d06.wide20 2 Kq
private theorem ryE:rxp.d06 6344 6832 1616301642347573290290560:=
 Page.d06.wide20 2 Kq
private theorem ryF:rxp.d06 6832 7320 1307609697663053433526240:=
 Page.d06.wide20 2 Kq
private theorem ryG:rxp.d06 7320 7808 1045025371611096647562720:=
 Page.d06.wide20 2 Kq
private theorem ryH:rxp.d06 7808 8296 823867066077242455634880:=
 Page.d06.wide20 2 Kq
private theorem ryI:rxp.d06 8296 9028 900548711730108781104480:=
 Page.d06.wide20 3 Kq
private theorem ryK:rxp.d06 9028 9760 591485624525259233116960:=
 Page.d06.wide20 3 Kq
private theorem ryL:rxp.d06 9760 10530 382699440475026357446640:=
 Page.d06.wide20 4 Kq
theorem rul:rxp.d06 0 rxp.stop 86928383609527085437447248:=
 (Page.d06.append (Page.d06.append (Page.d06.append (Page.d06.append (Page.d06.append rym ryn) (Page.d06.append ryy ryJ)) (Page.d06.append (Page.d06.append ryM ryN) (Page.d06.append ryO ryP))) (Page.d06.append (Page.d06.append (Page.d06.append ryQ ryR) (Page.d06.append ryo ryp)) (Page.d06.append (Page.d06.append ryq ryr) (Page.d06.append rys ryt)))) (Page.d06.append (Page.d06.append (Page.d06.append (Page.d06.append ryu ryv) (Page.d06.append ryw ryx)) (Page.d06.append (Page.d06.append ryz ryA) (Page.d06.append ryB ryC))) (Page.d06.append (Page.d06.append (Page.d06.append ryD ryE) (Page.d06.append ryF ryG)) (Page.d06.append (Page.d06.append ryH ryI) (Page.d06.append ryK ryL)))))
def rxq:Page:=⟨88021,28892,179000,19,21,34200037,1336,46699,3225,57,5,709,723,9422⟩
private theorem ryS:rxq.d06 0 9217 97745222751904501046835240:=
 Page.d06.wide20 13 Kq
private theorem ryT:rxq.d06 9217 9422 146761547199393461040000:=
 Page.d06.wide20 1 Kq
theorem rum:rxq.d06 0 rxq.stop 97891984299103894507875240:=
 (Page.d06.append ryS ryT)
def rxr:Page:=⟨37000,12145,80708,22,24,34191337,1336,46699,3225,24,4,607,474,3669⟩
private theorem ryU:rxr.d06 0 3669 2011253521648478429118400:=
 Page.d06.wide20 7 Kq
theorem ruo:rxr.d06 0 rxr.stop 2011253521648478429118400:=
 ryU
def rxB:Page:=⟨52000,17068,105747,17,18,36086049,1336,46699,3225,28,1,247,193,6221⟩
private theorem ryV:rxB.d06 0 247 732681408767913569947684:=
 Page.d06.wide20 1 Kq
private theorem ryW:rxB.d06 247 494 658489742262273060081137:=
 Page.d06.wide20 1 Kq
private theorem ry1:rxB.d06 494 741 590088831804764613848748:=
 Page.d06.wide20 1 Kq
private theorem ry2:rxB.d06 741 988 527096684960360263663083:=
 Page.d06.wide20 1 Kq
private theorem ry3:rxB.d06 988 1235 469220471950872381822875:=
 Page.d06.wide20 1 Kq
private theorem ry4:rxB.d06 1235 1482 416196485464707008636640:=
 Page.d06.wide20 1 Kq
private theorem ry5:rxB.d06 1482 1729 367788256665786750148810:=
 Page.d06.wide20 1 Kq
private theorem ry6:rxB.d06 1729 2223 607330015980426666220319:=
 Page.d06.wide20 2 Kq
private theorem ry7:rxB.d06 2223 2717 462159001120033174152403:=
 Page.d06.wide20 2 Kq
private theorem ry8:rxB.d06 2717 3211 344474409481460911247725:=
 Page.d06.wide20 2 Kq
private theorem ryX:rxB.d06 3211 3952 347409577783555335667853:=
 Page.d06.wide20 3 Kq
private theorem ryY:rxB.d06 3952 4693 202032870884449382912745:=
 Page.d06.wide20 3 Kq
private theorem ryZ:rxB.d06 4693 5928 146101313267691828136350:=
 Page.d06.wide20 5 Kq
private theorem ry0:rxB.d06 5928 6221 14181713632840103339367:=
 Page.d06.wide20 2 Kq
theorem ruy:rxB.d06 0 rxB.stop 5885250784027135049825739:=
 (Page.d06.append (Page.d06.append (Page.d06.append ryV (Page.d06.append ryW ry1)) (Page.d06.append (Page.d06.append ry2 ry3) (Page.d06.append ry4 ry5))) (Page.d06.append (Page.d06.append ry6 (Page.d06.append ry7 ry8)) (Page.d06.append (Page.d06.append ryX ryY) (Page.d06.append ryZ ry0))))
def rxC:Page:=⟨37000,12145,75243,19,21,36077349,1336,46699,3225,24,2,370,377,3961⟩
private theorem ry9:rxC.d06 0 3961 1199319920499891337014972:=
 Page.d06.wide20 11 Kq
theorem ruz:rxC.d06 0 rxC.stop 1199319920499891337014972:=
 ry9
def rxD:Page:=⟨37000,12145,80708,22,24,36068649,1336,46699,3225,24,4,676,527,3669⟩
private theorem rza:rxD.d06 0 3669 1957936528145989959914384:=
 Page.d06.wide20 6 Kq
theorem ruA:rxD.d06 0 rxD.stop 1957936528145989959914384:=
 rza
def rxM:Page:=⟨37000,12145,75243,17,18,38902016,1336,46699,3225,20,1,279,218,4427⟩
private theorem rzb:rxM.d06 0 837 499449739540411307347308:=
 Page.d06.wide20 3 Kq
private theorem rzc:rxM.d06 837 1953 343984144047079930362342:=
 Page.d06.wide20 4 Kq
private theorem rzd:rxM.d06 1953 4185 175100211180049037703768:=
 Page.d06.wide20 8 Kq
private theorem rze:rxM.d06 4185 4427 2839994133282165024220:=
 Page.d06.wide20 1 Kq
theorem ruJ:rxM.d06 0 rxM.stop 1021374088900822440437638:=
 (Page.d06.append (Page.d06.append rzb rzc) (Page.d06.append rzd rze))
def rxN:Page:=⟨37000,12145,75243,19,21,38893316,1336,46699,3225,24,2,537,419,3961⟩
private theorem rzf:rxN.d06 0 3961 1161764986795203291499398:=
 Page.d06.wide20 8 Kq
theorem ruK:rxN.d06 0 rxN.stop 1161764986795203291499398:=
 rzf
def rxO:Page:=⟨37000,12145,80708,22,24,38884616,1336,46699,3225,24,4,790,617,3669⟩
private theorem rzg:rxO.d06 0 3669 1906391003112216072870752:=
 Page.d06.wide20 5 Kq
theorem ruL:rxO.d06 0 rxO.stop 1906391003112216072870752:=
 rzg
def rxX:Page:=⟨37000,12145,75243,17,18,43079035,1336,46699,3225,22,2,330,337,4427⟩
private theorem rzh:rxX.d06 0 4427 826467490372263116452248:=
 Page.d06.wide20 14 Kq
theorem ruU:rxX.d06 0 rxX.stop 826467490372263116452248:=
 rzh
def rxY:Page:=⟨37000,12145,75243,19,21,43070335,1336,46699,3225,24,4,582,454,3961⟩
private theorem rzi:rxY.d06 0 3961 1116739413620617662231424:=
 Page.d06.wide20 7 Kq
theorem ruV:rxY.d06 0 rxY.stop 1116739413620617662231424:=
 rzi
def rxZ:Page:=⟨37000,12145,80708,22,24,43061635,1336,46699,3225,24,4,952,743,3669⟩
private theorem rzj:rxZ.d06 0 3669 1839651294911932852579600:=
 Page.d06.wide20 4 Kq
theorem ruW:rxZ.d06 0 rxZ.stop 1839651294911932852579600:=
 rzj
end ahk.Geo.ahm.ahl.Uniform.dQA.rua.aAv
end
section
namespace ahk.Geo.ahm.ahl.d5j.dQA.rua.aAv
theorem ruc:rxg.d06 0 rxg.stop 378559312906312374101110240:=
 rzk
theorem rud:rxh.d06 0 rxh.stop 29356709923365114857297926:=
 (Page.d06.append rzl (Page.d06.append rzm rzn))
theorem rue:rxi.d06 0 rxi.stop 31081597101514763309094558:=
 (Page.d06.append (Page.d06.append (Page.d06.append rzo rzp) (Page.d06.append rzq rzr)) (Page.d06.append (Page.d06.append rzs rzt) (Page.d06.append rzu (Page.d06.append rzv rzw))))
theorem ruf:rxj.d06 0 rxj.stop 31795742715683505522908280:=
 (Page.d06.append (Page.d06.append (Page.d06.append rzx rzy) (Page.d06.append rzz rzA)) (Page.d06.append (Page.d06.append rzB rzC) (Page.d06.append rzD (Page.d06.append rzE rzF))))
theorem rug:rxk.d06 0 rxk.stop 28223616516260486535481344:=
 (Page.d06.append (Page.d06.append rzG (Page.d06.append rzH rzI)) (Page.d06.append (Page.d06.append rzJ rzK) (Page.d06.append rzL rzM)))
theorem ruh:rxl.d06 0 rxl.stop 29176000849083457937536112:=
 (Page.d06.append (Page.d06.append (Page.d06.append rzN rzO) (Page.d06.append rzP (Page.d06.append rzQ rzR))) (Page.d06.append (Page.d06.append rzS rzT) (Page.d06.append rzU (Page.d06.append rzV rzW))))
theorem rui:rxm.d06 0 rxm.stop 30121387330775573709308640:=
 (Page.d06.append (Page.d06.append (Page.d06.append (Page.d06.append rzX rzY) (Page.d06.append rz5 rz6)) (Page.d06.append (Page.d06.append rz7 rz8) (Page.d06.append rz9 (Page.d06.append rAa rAb)))) (Page.d06.append (Page.d06.append (Page.d06.append rAc rzZ) (Page.d06.append rz0 rz1)) (Page.d06.append (Page.d06.append rz2 rz3) (Page.d06.append rz4 (Page.d06.append rAd rAe)))))
theorem ruj:rxn.d06 0 rxn.stop 31062485092065797365553502:=
 (Page.d06.append (Page.d06.append (Page.d06.append (Page.d06.append (Page.d06.append rAf rAg) (Page.d06.append rAr rAC)) (Page.d06.append (Page.d06.append rAF rAG) (Page.d06.append rAH rAI))) (Page.d06.append (Page.d06.append (Page.d06.append rAJ rAK) (Page.d06.append rAh rAi)) (Page.d06.append (Page.d06.append rAj rAk) (Page.d06.append rAl rAm)))) (Page.d06.append (Page.d06.append (Page.d06.append (Page.d06.append rAn rAo) (Page.d06.append rAp rAq)) (Page.d06.append (Page.d06.append rAs rAt) (Page.d06.append rAu rAv))) (Page.d06.append (Page.d06.append (Page.d06.append rAw rAx) (Page.d06.append rAy rAz)) (Page.d06.append (Page.d06.append rAA rAB) (Page.d06.append rAD rAE)))))
theorem ruk:rxo.d06 0 rxo.stop 32013259401879865148888184:=
 (Page.d06.append (Page.d06.append (Page.d06.append (Page.d06.append (Page.d06.append rAL (Page.d06.append rAM rAT)) (Page.d06.append rAU (Page.d06.append rAV rAW))) (Page.d06.append (Page.d06.append rAX (Page.d06.append rAY rAZ)) (Page.d06.append rA0 (Page.d06.append rAN rAO)))) (Page.d06.append (Page.d06.append (Page.d06.append rAP (Page.d06.append rAQ rAR)) (Page.d06.append rAS (Page.d06.append rA1 rA2))) (Page.d06.append (Page.d06.append rA3 (Page.d06.append rA4 rA5)) (Page.d06.append rA6 (Page.d06.append rA7 rA8))))) (Page.d06.append (Page.d06.append (Page.d06.append (Page.d06.append rA9 (Page.d06.append rBa rBb)) (Page.d06.append rBc (Page.d06.append rBd rBe))) (Page.d06.append (Page.d06.append rBf (Page.d06.append rBg rBh)) (Page.d06.append rBi (Page.d06.append rBj rBk)))) (Page.d06.append (Page.d06.append (Page.d06.append rBl (Page.d06.append rBm rBn)) (Page.d06.append rBo (Page.d06.append rBp rBq))) (Page.d06.append (Page.d06.append rBr (Page.d06.append rBs rBt)) (Page.d06.append (Page.d06.append rBu rBv) (Page.d06.append rBw rBx))))))
theorem rup:rxs.d06 0 rxs.stop 4614002213151659782437624:=
 rBy
theorem ruq:rxt.d06 0 rxt.stop 5135643542103355366003824:=
 (Page.d06.append rBz rBA)
theorem rur:rxu.d06 0 rxu.stop 5483204993697368937167850:=
 (Page.d06.append (Page.d06.append rBB rBC) (Page.d06.append rBD rBE))
theorem rus:rxv.d06 0 rxv.stop 5614723703001934316484120:=
 (Page.d06.append (Page.d06.append rBF rBG) (Page.d06.append rBH (Page.d06.append rBI rBJ)))
theorem rut:rxw.d06 0 rxw.stop 5015403183666852468569120:=
 (Page.d06.append (Page.d06.append rBK rBL) (Page.d06.append rBM rBN))
theorem ruu:rxx.d06 0 rxx.stop 5185369176377838499872128:=
 (Page.d06.append (Page.d06.append rBO rBP) (Page.d06.append rBQ (Page.d06.append rBR rBS)))
theorem ruv:rxy.d06 0 rxy.stop 5357200612004369509420688:=
 (Page.d06.append (Page.d06.append rBT (Page.d06.append rBU rBV)) (Page.d06.append rBW (Page.d06.append rBX rBY)))
theorem ruw:rxz.d06 0 rxz.stop 5523311576085790962965062:=
 (Page.d06.append (Page.d06.append (Page.d06.append rBZ (Page.d06.append rB0 rB5)) (Page.d06.append (Page.d06.append rB6 rB7) (Page.d06.append rB8 rB9))) (Page.d06.append (Page.d06.append rCa (Page.d06.append rCb rCc)) (Page.d06.append (Page.d06.append rB1 rB2) (Page.d06.append rB3 rB4))))
theorem rux:rxA.d06 0 rxA.stop 5695877432678057669393088:=
 (Page.d06.append (Page.d06.append (Page.d06.append (Page.d06.append rCd rCe) (Page.d06.append rCp (Page.d06.append rCr rCs))) (Page.d06.append (Page.d06.append rCt rCu) (Page.d06.append rCv (Page.d06.append rCw rCx)))) (Page.d06.append (Page.d06.append (Page.d06.append rCf rCg) (Page.d06.append rCh (Page.d06.append rCi rCj))) (Page.d06.append (Page.d06.append rCk (Page.d06.append rCl rCm)) (Page.d06.append rCn (Page.d06.append rCo rCq)))))
theorem ruB:rxE.d06 0 rxE.stop 3936814555957154840381560:=
 rCy
theorem ruC:rxF.d06 0 rxF.stop 4455143101539102348578112:=
 rCz
theorem ruD:rxG.d06 0 rxG.stop 4962022605251787913728824:=
 (Page.d06.append rCA rCB)
theorem ruE:rxH.d06 0 rxH.stop 4536967619752803893481712:=
 (Page.d06.append rCC rCD)
theorem ruF:rxI.d06 0 rxI.stop 4869903432313530669963380:=
 (Page.d06.append rCE (Page.d06.append rCF rCG))
theorem ruG:rxJ.d06 0 rxJ.stop 4693415801542508235575900:=
 (Page.d06.append rCH (Page.d06.append rCI rCJ))
theorem ruH:rxK.d06 0 rxK.stop 4860291945036136099077216:=
 (Page.d06.append rCK (Page.d06.append rCL rCM))
theorem ruI:rxL.d06 0 rxL.stop 5025866405481437903640064:=
 (Page.d06.append (Page.d06.append rCN rCO) (Page.d06.append rCP rCQ))
theorem ruM:rxP.d06 0 rxP.stop 3258832756871373163211100:=
 rCR
theorem ruN:rxQ.d06 0 rxQ.stop 3718082444774800021256512:=
 rCS
theorem ruO:rxR.d06 0 rxR.stop 4207456437092075828397352:=
 rCT
theorem ruP:rxS.d06 0 rxS.stop 3842517580736584354440144:=
 rCU
theorem ruQ:rxT.d06 0 rxT.stop 4164334544635624164663456:=
 (Page.d06.append rCV rCW)
theorem ruR:rxU.d06 0 rxU.stop 4183761505135869157972560:=
 rCX
theorem ruS:rxV.d06 0 rxV.stop 4334409348605190965796900:=
 (Page.d06.append rCY rCZ)
theorem ruT:rxW.d06 0 rxW.stop 4494628240929697092120340:=
 (Page.d06.append rC0 rC1)
end ahk.Geo.ahm.ahl.d5j.dQA.rua.aAv
end
section
namespace ahk.Geo.ahm.ahl.d5j.dQA.rua
open ChargeMoments20
open baw.avW.Mixed.dQE
open ahk.Geo.ahm.ahl (aaE dQV hIS)
theorem rbR:dQV 37000 12145=13854749722921008 :=Kq
theorem q40:dQV 52000 17068=54041066286024870 :=Kq
theorem qIX:dQV 88021 28892=443663901883923216 :=Kq
private theorem rx1:hIS 52000 17068 2107664633 5 1 10401 130780805078631722664552432 330569604223269297671507157624:=
 extendDrift (hIS.zero 52000 17068 2107664633 5 1) 10401 130780805078631722664552432 330569604223269297671507157624 Kq Kq
private theorem rx3:hIS 88021 28892 2091702233 5 1 17605 1065539502522892753471140024 4558655868583201072703698690584:=
 extendDrift (hIS.zero 88021 28892 2091702233 5 1) 17605 1065539502522892753471140024 4558655868583201072703698690584 Kq Kq
theorem rwu:aaE 88021 28892 2091702233 605000 5 1 1 17605=640092743157766914777336015829416:=hIS.close rx3 Kq
def ruX:a9d:=⟨aAv.rxg,dRD,4808,2091702233,1,900,1075,801,0,730,640092743157766914777336015829416,443663901883923216,378559312906312374101110240,3225,14802101268728803629338309035064⟩
theorem rvH:ruX.aEg:=⟨dRC,aAv.ruc.dLS,rwu,qIX,by decide+kernel,by decide+kernel,secantPay row0 ruX.p.B ruX.p.hi (3*ruX.fui) Kq⟩
theorem rwv:aaE 52000 17068 2107664633 357415 5 1 4 10401=45420743030286079965464978852784:=hIS.close rx1 Kq
def ruY:a9d:=⟨aAv.rxh,q44,2829,2107664633,1,900,1075,801,0,730,45420743030286079965464978852784,54041066286024870,29356709923365114857297926,3225,1049579593530109811085255691772⟩
theorem rvI:ruY.aEg:=⟨q41,aAv.rud.dLS,rwv,q40,by decide+kernel,by decide+kernel,secantPay row1 ruY.p.B ruY.p.hi (3*ruY.fui) Kq⟩
theorem rww:aaE 52000 17068 2107664633 375138 5 1 7 10401=46746862426024862093234320132248:=hIS.close rx1 Kq
def ruZ:a9d:=⟨aAv.rxi,q44,2829,2107664633,1,900,1075,801,0,730,46746862426024862093234320132248,54041066286024870,31081597101514763309094558,3225,1079435417705538448419931028832⟩
theorem rvJ:ruZ.aEg:=⟨q41,aAv.rue.dLS,rww,q40,by decide+kernel,by decide+kernel,secantPay row1 ruZ.p.B ruZ.p.hi (3*ruZ.fui) Kq⟩
theorem rwx:aaE 52000 17068 2107664633 357415 5 1 10 10401=43437325404946464179435935907040:=hIS.close rx1 Kq
def ru0:a9d:=⟨aAv.rxj,q44,2829,2107664633,1,900,1075,801,0,730,43437325404946464179435935907040,54041066286024870,31795742715683505522908280,3225,1008526056603297448358352371732⟩
theorem rvK:ru0.aEg:=⟨q41,aAv.ruf.dLS,rwx,q40,by decide+kernel,by decide+kernel,secantPay row1 ru0.p.B ru0.p.hi (3*ru0.fui) Kq⟩
theorem rwy:aaE 52000 17068 2107664633 339692 5 1 12 10401=40458357988091335563309058839456:=hIS.close rx1 Kq
def ru1:a9d:=⟨aAv.rxk,q44,2829,2107664633,1,900,1075,801,0,730,40458357988091335563309058839456,54041066286024870,28223616516260486535481344,3225,945827402886418920842154378640⟩
theorem rvL:ru1.aEg:=⟨q41,aAv.rug.dLS,rwy,q40,by decide+kernel,by decide+kernel,secantPay row1 ru1.p.B ru1.p.hi (3*ru1.fui) Kq⟩
theorem rwz:aaE 52000 17068 2107664633 339692 5 1 13 10401=40127788383868066265637551681832:=hIS.close rx1 Kq
def ru2:a9d:=⟨aAv.rxl,q44,2829,2107664633,1,900,1075,801,0,730,40127788383868066265637551681832,54041066286024870,29176000849083457937536112,3225,937616695501056448296773714632⟩
theorem rvM:ru2.aEg:=⟨q41,aAv.ruh.dLS,rwz,q40,by decide+kernel,by decide+kernel,secantPay row1 ru2.p.B ru2.p.hi (3*ru2.fui) Kq⟩
theorem rwA:aaE 52000 17068 2107664633 339692 5 1 14 10401=39797218779644796967966044524208:=hIS.close rx1 Kq
def ru3:a9d:=⟨aAv.rxm,q44,2829,2107664633,1,900,1075,801,0,730,39797218779644796967966044524208,54041066286024870,30121387330775573709308640,3225,929405988115693975751393050624⟩
theorem rvN:ru3.aEg:=⟨q41,aAv.rui.dLS,rwA,q40,by decide+kernel,by decide+kernel,secantPay row1 ru3.p.B ru3.p.hi (3*ru3.fui) Kq⟩
theorem rwC:aaE 52000 17068 2107664633 339692 5 1 15 10401=39466649175421527670294537366584:=hIS.close rx1 Kq
def ru4:a9d:=⟨aAv.rxn,q44,2829,2107664633,1,900,1075,801,0,730,39466649175421527670294537366584,54041066286024870,31062485092065797365553502,3225,921195280730331503206012386616⟩
theorem rvO:ru4.aEg:=⟨q41,aAv.ruj.dLS,rwC,q40,by decide+kernel,by decide+kernel,secantPay row1 ru4.p.B ru4.p.hi (3*ru4.fui) Kq⟩
theorem rwD:aaE 52000 17068 2107664633 339692 5 1 16 10401=39136079571198258372623030208960:=hIS.close rx1 Kq
def ru5:a9d:=⟨aAv.rxo,q44,2829,2107664633,1,900,1075,801,0,730,39136079571198258372623030208960,54041066286024870,32013259401879865148888184,3225,912984573344969030660631722608⟩
theorem rvP:ru5.aEg:=⟨q41,aAv.ruk.dLS,rwD,q40,by decide+kernel,by decide+kernel,secantPay row1 ru5.p.B ru5.p.hi (3*ru5.fui) Kq⟩
private theorem ryf:hIS 37000 12145 2076055433 5 901 7401 32998931538426410008276272 59326098917481484758424705068:=
 extendDrift (hIS.zero 37000 12145 2076055433 5 901) 7401 32998931538426410008276272 59326098917481484758424705068 Kq Kq
theorem rwI:aaE 37000 12145 2076055433 254314 5 901 1 7401=8332764176345892550086347132340:=hIS.close ryf Kq
def ru9:a9d:=⟨aAv.rxs,rbU,2013,2076055433,901,3000,1075,801,0,770,8332764176345892550086347132340,13854749722921008,4614002213151659782437624,3225,192727529116889245124337882964⟩
theorem rvT:ru9.aEg:=⟨rbS,aAv.rup.dLS,rwI,rbR,by decide+kernel,by decide+kernel,secantPay row2 ru9.p.B ru9.p.hi (3*ru9.fui) Kq⟩
theorem rwJ:aaE 37000 12145 2076055433 254314 5 901 4 7401=8154785879593448095811073017136:=hIS.close ryf Kq
def rva:a9d:=⟨aAv.rxt,rbU,2013,2076055433,901,3000,1075,801,0,770,8154785879593448095811073017136,13854749722921008,5135643542103355366003824,3225,188312655799539051518914713016⟩
theorem rvU:rva.aEg:=⟨rbS,aAv.ruq.dLS,rwJ,rbR,by decide+kernel,by decide+kernel,secantPay row2 rva.p.B rva.p.hi (3*rva.fui) Kq⟩
theorem rwK:aaE 37000 12145 2076055433 266925 5 901 7 7401=8392957108472099098150170968124:=hIS.close ryf Kq
def rvb:a9d:=⟨aAv.rxu,rbU,2013,2076055433,901,3000,1075,801,0,770,8392957108472099098150170968124,13854749722921008,5483204993697368937167850,3225,193673739909220769494533155556⟩
theorem rvV:rvb.aEg:=⟨rbS,aAv.rur.dLS,rwK,rbR,by decide+kernel,by decide+kernel,secantPay row2 rvb.p.B rvb.p.hi (3*rvb.fui) Kq⟩
theorem rwL:aaE 37000 12145 2076055433 254314 5 901 10 7401=7798829286088559187260524786728:=hIS.close ryf Kq
def rvc:a9d:=⟨aAv.rxv,rbU,2013,2076055433,901,3000,1075,801,0,770,7798829286088559187260524786728,13854749722921008,5614723703001934316484120,3225,180954533603955395509876096436⟩
theorem rvW:rvc.aEg:=⟨rbS,aAv.rus.dLS,rwL,rbR,by decide+kernel,by decide+kernel,secantPay row2 rvc.p.B rvc.p.hi (3*rvc.fui) Kq⟩
theorem rwM:aaE 37000 12145 2076055433 241704 5 901 12 7401=7264060561554039187539311586672:=hIS.close ryf Kq
def rvd:a9d:=⟨aAv.rxw,rbU,2013,2076055433,901,3000,1075,801,0,770,7264060561554039187539311586672,13854749722921008,5015403183666852468569120,3225,169707726930688128661653756240⟩
theorem rvX:rvd.aEg:=⟨rbS,aAv.rut.dLS,rwM,rbR,by decide+kernel,by decide+kernel,secantPay row2 rvd.p.B rvd.p.hi (3*rvd.fui) Kq⟩
theorem rwN:aaE 37000 12145 2076055433 241704 5 901 13 7401=7204734462636557702780886881604:=hIS.close ryf Kq
def rve:a9d:=⟨aAv.rxx,rbU,2013,2076055433,901,3000,1075,801,0,770,7204734462636557702780886881604,13854749722921008,5185369176377838499872128,3225,168236102491571397459846032924⟩
theorem rvY:rve.aEg:=⟨rbS,aAv.ruu.dLS,rwN,rbR,by decide+kernel,by decide+kernel,secantPay row2 rve.p.B rve.p.hi (3*rve.fui) Kq⟩
theorem rwO:aaE 37000 12145 2076055433 241704 5 901 14 7401=7145408363719076218022462176536:=hIS.close ryf Kq
def rvf:a9d:=⟨aAv.rxy,rbU,2013,2076055433,901,3000,1075,801,0,770,7145408363719076218022462176536,13854749722921008,5357200612004369509420688,3225,166764478052454666258038309608⟩
theorem rvZ:rvf.aEg:=⟨rbS,aAv.ruv.dLS,rwO,rbR,by decide+kernel,by decide+kernel,secantPay row2 rvf.p.B rvf.p.hi (3*rvf.fui) Kq⟩
theorem rwP:aaE 37000 12145 2076055433 241704 5 901 15 7401=7086082264801594733264037471468:=hIS.close ryf Kq
def rvg:a9d:=⟨aAv.rxz,rbU,2013,2076055433,901,3000,1075,801,0,770,7086082264801594733264037471468,13854749722921008,5523311576085790962965062,3225,165292853613337935056230586292⟩
theorem rv0:rvg.aEg:=⟨rbS,aAv.ruw.dLS,rwP,rbR,by decide+kernel,by decide+kernel,secantPay row2 rvg.p.B rvg.p.hi (3*rvg.fui) Kq⟩
theorem rwQ:aaE 37000 12145 2076055433 241704 5 901 16 7401=7026756165884113248505612766400:=hIS.close ryf Kq
def rvh:a9d:=⟨aAv.rxA,rbU,2013,2076055433,901,3000,1075,801,0,770,7026756165884113248505612766400,13854749722921008,5695877432678057669393088,3225,163821229174221203854422862976⟩
theorem rv1:rvh.aEg:=⟨rbS,aAv.rux.dLS,rwQ,rbR,by decide+kernel,by decide+kernel,secantPay row2 rvh.p.B rvh.p.hi (3*rvh.fui) Kq⟩
private theorem rx8:hIS 37000 12145 2021404433 5 3001 7401 32069488069860729463151472 57587200639020927939618621468:=
 extendDrift (hIS.zero 37000 12145 2021404433 5 3001) 7401 32069488069860729463151472 57587200639020927939618621468 Kq Kq
theorem rwU:aaE 37000 12145 2021404433 254314 5 3001 1 7401=8098132588359540624752284828740:=hIS.close rx8 Kq
def rvl:a9d:=⟨aAv.rxE,rbU,2013,2021404433,3001,6000,1075,801,0,830,8098132588359540624752284828740,13854749722921008,3936814555957154840381560,3225,187116273974929218378205866964⟩
theorem rv5:rvl.aEg:=⟨rbS,aAv.ruB.dLS,rwU,rbR,by decide+kernel,by decide+kernel,secantPay row3 rvl.p.B rvl.p.hi (3*rvl.fui) Kq⟩
theorem rwV:aaE 37000 12145 2021404433 254314 5 3001 4 7401=7925370986442477840933428964336:=hIS.close rx8 Kq
def rvm:a9d:=⟨aAv.rxF,rbU,2013,2021404433,3001,6000,1075,801,0,830,7925370986442477840933428964336,13854749722921008,4455143101539102348578112,3225,182837268899011790663800929016⟩
theorem rv6:rvm.aEg:=⟨rbS,aAv.ruC.dLS,rwV,rbR,by decide+kernel,by decide+kernel,secantPay row3 rvm.p.B rvm.p.hi (3*rvm.fui) Kq⟩
theorem rwW:aaE 37000 12145 2021404433 254314 5 3001 7 7401=7752609384525415057114573099932:=hIS.close rx8 Kq
def rvn:a9d:=⟨aAv.rxG,rbU,2013,2021404433,3001,6000,1075,801,0,830,7752609384525415057114573099932,13854749722921008,4962022605251787913728824,3225,178558263823094362949395991068⟩
theorem rv7:rvn.aEg:=⟨rbS,aAv.ruD.dLS,rwW,rbR,by decide+kernel,by decide+kernel,secantPay row3 rvn.p.B rvn.p.hi (3*rvn.fui) Kq⟩
theorem rwX:aaE 37000 12145 2021404433 241704 5 3001 10 7401=7175451538047408474765377173608:=hIS.close rx8 Kq
def rvo:a9d:=⟨aAv.rxH,rbU,2013,2021404433,3001,6000,1075,801,0,830,7175451538047408474765377173608,13854749722921008,4536967619752803893481712,3225,166215379042537966728967935556⟩
theorem rv8:rvo.aEg:=⟨rbS,aAv.ruE.dLS,rwX,rbR,by decide+kernel,by decide+kernel,secantPay row3 rvo.p.B rvo.p.hi (3*rvo.fui) Kq⟩
theorem rwY:aaE 37000 12145 2021404433 241704 5 3001 12 7401=7060277136769366618886139930672:=hIS.close rx8 Kq
def rvp:a9d:=⟨aAv.rxI,rbU,2013,2021404433,3001,6000,1075,801,0,830,7060277136769366618886139930672,13854749722921008,4869903432313530669963380,3225,163362708991926348252697976924⟩
theorem rv9:rvp.aEg:=⟨rbS,aAv.ruF.dLS,rwY,rbR,by decide+kernel,by decide+kernel,secantPay row3 rvp.p.B rvp.p.hi (3*rvp.fui) Kq⟩
theorem rwZ:aaE 37000 12145 2021404433 241704 5 3001 14 7401=6945102735491324763006902687736:=hIS.close rx8 Kq
def rvq:a9d:=⟨aAv.rxJ,rbU,2013,2021404433,3001,6000,1075,801,0,830,6945102735491324763006902687736,13854749722921008,4693415801542508235575900,3225,161936373966620539014562997608⟩
theorem rwb:rvq.aEg:=⟨rbS,aAv.ruG.dLS,rwZ,rbR,by decide+kernel,by decide+kernel,secantPay row3 rvq.p.B rvq.p.hi (3*rvq.fui) Kq⟩
theorem rw0:aaE 37000 12145 2021404433 241704 5 3001 15 7401=6887515534852303835067284066268:=hIS.close rx8 Kq
def rvr:a9d:=⟨aAv.rxK,rbU,2013,2021404433,3001,6000,1075,801,0,830,6887515534852303835067284066268,13854749722921008,4860291945036136099077216,3225,160510038941314729776428018292⟩
theorem rwc:rvr.aEg:=⟨rbS,aAv.ruH.dLS,rw0,rbR,by decide+kernel,by decide+kernel,secantPay row3 rvr.p.B rvr.p.hi (3*rvr.fui) Kq⟩
theorem rw1:aaE 37000 12145 2021404433 241704 5 3001 16 7401=6829928334213282907127665444800:=hIS.close rx8 Kq
def rvs:a9d:=⟨aAv.rxL,rbU,2013,2021404433,3001,6000,1075,801,0,830,6829928334213282907127665444800,13854749722921008,5025866405481437903640064,3225,159083703916008920538293038976⟩
theorem rwd:rvs.aEg:=⟨rbS,aAv.ruI.dLS,rw1,rbR,by decide+kernel,by decide+kernel,secantPay row3 rvs.p.B rvs.p.hi (3*rvs.fui) Kq⟩
private theorem ryc:hIS 37000 12145 1930319433 5 6001 7401 30534721903329930017087472 54730749494919993471872433468:=
 extendDrift (hIS.zero 37000 12145 1930319433 5 6001) 7401 30534721903329930017087472 54730749494919993471872433468 Kq Kq
theorem rw5:aaE 37000 12145 1930319433 254314 5 6001 1 7401=7710676516628527828893710920740:=hIS.close ryc Kq
def rvw:a9d:=⟨aAv.rxP,rbU,2013,1930319433,6001,11000,1075,801,0,919,7710676516628527828893710920740,13854749722921008,3258832756871373163211100,3225,177764182071662507134652506964⟩
theorem rwh:rvw.aEg:=⟨rbS,aAv.ruM.dLS,rw5,rbR,by decide+kernel,by decide+kernel,secantPay row4 rvw.p.B rvw.p.hi (3*rvw.fui) Kq⟩
theorem rw6:aaE 37000 12145 1930319433 254314 5 6001 4 7401=7546484268143767848478093620336:=hIS.close ryc Kq
def rvx:a9d:=⟨aAv.rxQ,rbU,2013,1930319433,6001,11000,1075,801,0,919,7546484268143767848478093620336,13854749722921008,3718082444774800021256512,3225,173711624064799689238611289016⟩
theorem rwi:rvx.aEg:=⟨rbS,aAv.ruN.dLS,rw6,rbR,by decide+kernel,by decide+kernel,secantPay row4 rvx.p.B rvx.p.hi (3*rvx.fui) Kq⟩
theorem rw7:aaE 37000 12145 1930319433 254314 5 6001 7 7401=7382292019659007868062476319932:=hIS.close ryc Kq
def rvy:a9d:=⟨aAv.rxR,rbU,2013,1930319433,6001,11000,1075,801,0,919,7382292019659007868062476319932,13854749722921008,4207456437092075828397352,3225,169659066057936871342570071068⟩
theorem rwj:rvy.aEg:=⟨rbS,aAv.ruO.dLS,rw7,rbR,by decide+kernel,by decide+kernel,secantPay row4 rvy.p.B rvy.p.hi (3*rvy.fui) Kq⟩
theorem rw8:aaE 37000 12145 1930319433 241704 5 6001 10 7401=6833056927973257470131385997608:=hIS.close ryc Kq
def rvz:a9d:=⟨aAv.rxS,rbU,2013,1930319433,6001,11000,1075,801,0,919,6833056927973257470131385997608,13854749722921008,3842517580736584354440144,3225,157942091830426478171478695556⟩
theorem rwk:rvz.aEg:=⟨rbS,aAv.ruP.dLS,rw8,rbR,by decide+kernel,by decide+kernel,secantPay row4 rvz.p.B rvz.p.hi (3*rvz.fui) Kq⟩
theorem rw9:aaE 37000 12145 1930319433 241704 5 6001 12 7401=6723595428983417483187641130672:=hIS.close ryc Kq
def rvA:a9d:=⟨aAv.rxT,rbU,2013,1930319433,6001,11000,1075,801,0,919,6723595428983417483187641130672,13854749722921008,4164334544635624164663456,3225,155240386492517932907451216924⟩
theorem rwl:rvA.aEg:=⟨rbS,aAv.ruQ.dLS,rw9,rbR,by decide+kernel,by decide+kernel,secantPay row4 rvA.p.B rvA.p.hi (3*rvA.fui) Kq⟩
theorem rxa:aaE 37000 12145 1930319433 229093 5 6001 14 7401=6229060552070683748798406154344:=hIS.close ryc Kq
def rvB:a9d:=⟨aAv.rxU,rbU,2013,1930319433,6001,11000,1075,801,0,919,6229060552070683748798406154344,13854749722921008,4183761505135869157972560,3225,144873550003835753538246137120⟩
theorem rwm:rvB.aEg:=⟨rbS,aAv.ruR.dLS,rxa,rbR,by decide+kernel,by decide+kernel,secantPay row4 rvB.p.B rvB.p.hi (3*rvB.fui) Kq⟩
theorem rxb:aaE 37000 12145 1930319433 229093 5 6001 15 7401=6174329802575763755326533720876:=hIS.close ryc Kq
def rvC:a9d:=⟨aAv.rxV,rbU,2013,1930319433,6001,11000,1075,801,0,919,6174329802575763755326533720876,13854749722921008,4334409348605190965796900,3225,143522697334881480906232397804⟩
theorem rwn:rvC.aEg:=⟨rbS,aAv.ruS.dLS,rxb,rbR,by decide+kernel,by decide+kernel,secantPay row4 rvC.p.B rvC.p.hi (3*rvC.fui) Kq⟩
theorem rxc:aaE 37000 12145 1930319433 229093 5 6001 16 7401=6119599053080843761854661287408:=hIS.close ryc Kq
def rvD:a9d:=⟨aAv.rxW,rbU,2013,1930319433,6001,11000,1075,801,0,919,6119599053080843761854661287408,13854749722921008,4494628240929697092120340,3225,142171844665927208274218658488⟩
theorem rwo:rvD.aEg:=⟨rbS,aAv.ruT.dLS,rxc,rbR,by decide+kernel,by decide+kernel,secantPay row4 rvD.p.B rvD.p.hi (3*rvD.fui) Kq⟩
theorem ryi:Row 1075 1336 801 0 730 1 900 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single rvH) (Row.single rvI)) (Row.extend 9 (Row.single rvJ) (Row.single rvK))) (Row.extend 13 (Row.extend 12 (Row.single rvL) (Row.single rvM)) (Row.extend 14 (Row.single rvN) (Row.extend 15 (Row.single rvO) (Row.single rvP)))))
theorem ryl:Row 1075 1336 801 0 770 901 3000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single rvT) (Row.single rvU)) (Row.extend 9 (Row.single rvV) (Row.single rvW))) (Row.extend 13 (Row.extend 12 (Row.single rvX) (Row.single rvY)) (Row.extend 14 (Row.single rvZ) (Row.extend 15 (Row.single rv0) (Row.single rv1)))))
theorem ryj:Row 1075 1336 801 0 830 3001 6000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single rv5) (Row.single rv6)) (Row.extend 9 (Row.single rv7) (Row.single rv8))) (Row.extend 14 (Row.extend 13 (Row.single rv9) (Row.single rwb)) (Row.extend 15 (Row.single rwc) (Row.single rwd))))
theorem ryk:Row 1075 1336 801 0 919 6001 11000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single rwh) (Row.single rwi)) (Row.extend 9 (Row.single rwj) (Row.single rwk))) (Row.extend 14 (Row.extend 13 (Row.single rwl) (Row.single rwm)) (Row.extend 15 (Row.single rwn) (Row.single rwo))))
theorem lookup{a b:ℕ}(ha:0<a)(ha':a≤11000)
  (hb:1≤b)(hb':b≤16):
  ∃r:a9d,r.aEg∧r.lo=1075∧r.p.top=1336∧r.simple=801∧r.save=0 ∧
   r.fee=ahl.dQA.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold ahl.dQA.charge
 rw[if_neg (show ¬ 80<b by omega)]
 by_cases h:a≤900
 · rw[if_pos h]
   exact ryi a b ha h hb hb'
 rw[if_neg h]
 by_cases j:a≤3000
 · rw[if_pos j]
   exact ryl a b (by omega) j hb hb'
 rw[if_neg j]
 by_cases t:a≤6000
 · rw[if_pos t]
   exact ryj a b (by omega) t hb hb'
 rw[if_neg t]
 exact ryk a b (by omega) ha' hb hb'
noncomputable section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}{bm1:Bool}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem agx(hor:rub F H)
  (hl:1145≤h)(hu:h≤1336)(hm':m≤h)(hm:801≤ m)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(hb':bbg F≤16)(on₀:On g s P Γ)
  (hp:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→dQC g s U₀ h τ C)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hw:μ≤rate bb9 h):
  Γ.card<ahl.dQA.charge true (bbf F) (bbg F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=lookup ha ha' hb hb'
 have win:b.aj0 (bbf F) (bbg F) h m:=⟨by omega,by omega,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:dQC g s U₀ h (a9d.tangent h m) (b.dQP h):=by
  unfold a9d.tangent a9d.dQP
  apply lif<;>omega
 rw[←h₄]
 apply a9d.dQ1 hor hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph asH
 apply hw.trans
 have hprice:=beg hi
 unfold rate
 gcongr
end
end ahk.Geo.ahm.ahl.d5j.dQA.rua
namespace ahk.Geo.ahm.ahl.d32.d5j.dQA.rua
open ChargeMoments20
open baw.avW.Mixed.dQE
open ahk.Geo.ahm.ahl (aaE dQV hIS)
theorem rbR:dQV 37000 12145=13854749722921008 :=Kq
theorem q40:dQV 52000 17068=54041066286024870 :=Kq
theorem qIX:dQV 88021 28892=443663901883923216 :=Kq
private theorem rx1:hIS 52000 17068 2107664633 5 1 10401 130780805078631722664552432 330569604223269297671507157624:=
 extendDrift (hIS.zero 52000 17068 2107664633 5 1) 10401 130780805078631722664552432 330569604223269297671507157624 Kq Kq
private theorem rx3:hIS 88021 28892 2091702233 5 1 17605 1065539502522892753471140024 4558655868583201072703698690584:=
 extendDrift (hIS.zero 88021 28892 2091702233 5 1) 17605 1065539502522892753471140024 4558655868583201072703698690584 Kq Kq
theorem rwu:aaE 52000 17068 2107664633 375138 5 1 1 10401=48730280051364477879263363077992:=hIS.close rx1 Kq
def ruX:a9d:=⟨aAv.rxg,q44,2829,2107664633,1,900,1075,801,0,730,48730280051364477879263363077992,54041066286024870,31612037066995983442272756,3225,976680372987862170781230575757⟩
theorem rvH:ruX.aEg:=⟨q41,aAv.ruc.dLS,rwu,q40,by decide+kernel,by decide+kernel,secantPay row5 ruX.p.B ruX.p.hi (4*ruX.fui) Kq⟩
theorem rwv:aaE 52000 17068 2107664633 392861 5 1 4 10401=50056399447103260007032704357456:=hIS.close rx1 Kq
def ruY:a9d:=⟨aAv.rxh,q44,2829,2107664633,1,900,1075,801,0,730,50056399447103260007032704357456,54041066286024870,33280308440814755996242200,3225,999388360740989326882121906349⟩
theorem rvI:ruY.aEg:=⟨q41,aAv.rud.dLS,rwv,q40,by decide+kernel,by decide+kernel,secantPay row5 ruY.p.B ruY.p.hi (4*ruY.fui) Kq⟩
theorem rww:aaE 52000 17068 2107664633 392861 5 1 7 10401=49064690634433452114018182884584:=hIS.close rx1 Kq
def ruZ:a9d:=⟨aAv.rxi,q44,2829,2107664633,1,900,1075,801,0,730,49064690634433452114018182884584,54041066286024870,36108541804888541176382088,3225,974792087107450538170457377668⟩
theorem rvJ:ruZ.aEg:=⟨q41,aAv.rue.dLS,rww,q40,by decide+kernel,by decide+kernel,secantPay row5 ruZ.p.B ruZ.p.hi (4*ruZ.fui) Kq⟩
theorem rwx:aaE 52000 17068 2107664633 375138 5 1 10 10401=45755153613355054200219798659376:=hIS.close rx1 Kq
def ru0:a9d:=⟨aAv.rxj,q44,2829,2107664633,1,900,1075,801,0,730,45755153613355054200219798659376,54041066286024870,36692404943212469673410892,3225,911090309965092067550125165941⟩
theorem rvK:ru0.aEg:=⟨q41,aAv.ruf.dLS,rwx,q40,by decide+kernel,by decide+kernel,secantPay row5 ru0.p.B ru0.p.hi (4*ru0.fui) Kq⟩
theorem rwy:aaE 52000 17068 2107664633 357415 5 1 12 10401=42776186196499925584092921591792:=hIS.close rx1 Kq
def ru1:a9d:=⟨aAv.rxk,q44,2829,2107664633,1,900,1075,801,0,730,42776186196499925584092921591792,54041066286024870,32819517957073295189314090,3225,855587290700579859833681130441⟩
theorem rvL:ru1.aEg:=⟨q41,aAv.rug.dLS,rwy,q40,by decide+kernel,by decide+kernel,secantPay row5 ru1.p.B ru1.p.hi (4*ru1.fui) Kq⟩
theorem rwz:aaE 52000 17068 2107664633 357415 5 1 13 10401=42445616592276656286421414434168:=hIS.close rx1 Kq
def ru2:a9d:=⟨aAv.rxl,q44,2829,2107664633,1,900,1075,801,0,730,42445616592276656286421414434168,54041066286024870,33765910047233322218917632,3225,847388532822733596929792954214⟩
theorem rvM:ru2.aEg:=⟨q41,aAv.ruh.dLS,rwz,q40,by decide+kernel,by decide+kernel,secantPay row5 ru2.p.B ru2.p.hi (4*ru2.fui) Kq⟩
theorem rwA:aaE 52000 17068 2107664633 357415 5 1 14 10401=42115046988053386988749907276544:=hIS.close rx1 Kq
def ru3:a9d:=⟨aAv.rxm,q44,2829,2107664633,1,900,1075,801,0,730,42115046988053386988749907276544,54041066286024870,34706984873508535443067105,3225,839189774944887334025904777987⟩
theorem rvN:ru3.aEg:=⟨q41,aAv.rui.dLS,rwA,q40,by decide+kernel,by decide+kernel,secantPay row5 ru3.p.B ru3.p.hi (4*ru3.fui) Kq⟩
theorem rwC:aaE 52000 17068 2107664633 339692 5 1 15 10401=39466649175421527670294537366584:=hIS.close rx1 Kq
def ru4:a9d:=⟨aAv.rxn,q44,2829,2107664633,1,900,1075,801,0,730,39466649175421527670294537366584,54041066286024870,33318773922361783896434085,3225,783686755680375126309460742487⟩
theorem rvO:ru4.aEg:=⟨q41,aAv.ruj.dLS,rwC,q40,by decide+kernel,by decide+kernel,secantPay row5 ru4.p.B ru4.p.hi (4*ru4.fui) Kq⟩
theorem rwD:aaE 88021 28892 2091702233 600000 5 1 16 17605=566385207616404434919424835350656:=hIS.close rx3 Kq
def ru5:a9d:=⟨aAv.rxo,dRD,4808,2091702233,1,900,1075,801,0,730,566385207616404434919424835350656,443663901883923216,484045815384823188390412288,3225,11228412234588890639830448950896⟩
theorem rvP:ru5.aEg:=⟨dRC,aAv.ruk.dLS,rwD,qIX,by decide+kernel,by decide+kernel,secantPay row6 ru5.p.B ru5.p.hi (4*ru5.fui) Kq⟩
private theorem ryf:hIS 37000 12145 2076055433 5 901 7401 32998931538426410008276272 59326098917481484758424705068:=
 extendDrift (hIS.zero 37000 12145 2076055433 5 901) 7401 32998931538426410008276272 59326098917481484758424705068 Kq Kq
private theorem ryg:hIS 52000 17068 2053900433 5 901 10401 127303569231734844129026832 321558709383613459416627448824:=
 extendDrift (hIS.zero 52000 17068 2053900433 5 901) 10401 127303569231734844129026832 321558709383613459416627448824 Kq Kq
theorem rwI:aaE 37000 12145 2076055433 266925 5 901 1 7401=8748913701976988006700719198532:=hIS.close ryf Kq
def ru9:a9d:=⟨aAv.rxs,rbU,2013,2076055433,901,3000,1075,801,0,770,8748913701976988006700719198532,13854749722921008,5445460936511020179927354,3225,175197359364285975356695796757⟩
theorem rvT:ru9.aEg:=⟨rbS,aAv.rup.dLS,rwI,rbR,by decide+kernel,by decide+kernel,secantPay row7 ru9.p.B ru9.p.hi (4*ru9.fui) Kq⟩
theorem rwJ:aaE 37000 12145 2076055433 279536 5 901 4 7401=8987084930855639009039817149520:=hIS.close ryf Kq
def rva:a9d:=⟨aAv.rxt,rbU,2013,2076055433,901,3000,1075,801,0,770,8987084930855639009039817149520,13854749722921008,5778672388811872400074680,3225,179275724478727961226800483244⟩
theorem rvU:rva.aEg:=⟨rbS,aAv.ruq.dLS,rwJ,rbR,by decide+kernel,by decide+kernel,secantPay row7 rva.p.B rva.p.hi (4*rva.fui) Kq⟩
theorem rwK:aaE 37000 12145 2076055433 279536 5 901 7 7401=8809106634103194554764543034316:=hIS.close ryf Kq
def rvb:a9d:=⟨aAv.rxu,rbU,2013,2076055433,901,3000,1075,801,0,770,8809106634103194554764543034316,13854749722921008,6291991775930244468252800,3225,174868588848087951802051561626⟩
theorem rvV:rvb.aEg:=⟨rbS,aAv.rur.dLS,rwK,rbR,by decide+kernel,by decide+kernel,secantPay row7 rvb.p.B rvb.p.hi (4*rvb.fui) Kq⟩
theorem rwL:aaE 52000 17068 2053900433 375138 5 901 10 10401=44540819260618411362708593214576:=hIS.close ryg Kq
def rvc:a9d:=⟨aAv.rxv,q44,2829,2053900433,901,3000,1075,801,0,770,44540819260618411362708593214576,54041066286024870,32235332916854963568977216,3225,885185814883444383455305131441⟩
theorem rvW:rvc.aEg:=⟨q41,aAv.rus.dLS,rwL,q40,by decide+kernel,by decide+kernel,secantPay row8 rvc.p.B rvc.p.hi (4*rvc.fui) Kq⟩
theorem rwM:aaE 37000 12145 2076055433 254314 5 901 12 7401=7680177088253596217743675376592:=hIS.close ryf Kq
def rvd:a9d:=⟨aAv.rxw,rbU,2013,2076055433,901,3000,1075,801,0,770,7680177088253596217743675376592,13854749722921008,5759417271613525518285980,3225,153490451727283951787595423798⟩
theorem rvX:rvd.aEg:=⟨rbS,aAv.rut.dLS,rwM,rbR,by decide+kernel,by decide+kernel,secantPay row7 rvd.p.B rvd.p.hi (4*rvd.fui) Kq⟩
theorem rwN:aaE 37000 12145 2076055433 254314 5 901 13 7401=7620850989336114732985250671524:=hIS.close ryf Kq
def rve:a9d:=⟨aAv.rxx,rbU,2013,2076055433,901,3000,1075,801,0,770,7620850989336114732985250671524,13854749722921008,5927901420835769073137046,3225,152021406517070615312679116592⟩
theorem rvY:rve.aEg:=⟨rbS,aAv.ruu.dLS,rwN,rbR,by decide+kernel,by decide+kernel,secantPay row7 rve.p.B rve.p.hi (4*rve.fui) Kq⟩
theorem rwO:aaE 37000 12145 2076055433 254314 5 901 14 7401=7561524890418633248226825966456:=hIS.close ryf Kq
def rvf:a9d:=⟨aAv.rxy,rbU,2013,2076055433,901,3000,1075,801,0,770,7561524890418633248226825966456,13854749722921008,6099296852023047638300160,3225,150552361306857278837762809386⟩
theorem rvZ:rvf.aEg:=⟨rbS,aAv.ruv.dLS,rwO,rbR,by decide+kernel,by decide+kernel,secantPay row7 rvf.p.B rvf.p.hi (4*rvf.fui) Kq⟩
theorem rwP:aaE 37000 12145 2076055433 254314 5 901 15 7401=7502198791501151763468401261388:=hIS.close ryf Kq
def rvg:a9d:=⟨aAv.rxz,rbU,2013,2076055433,901,3000,1075,801,0,770,7502198791501151763468401261388,13854749722921008,6268074188279182965154368,3225,149083316096643942362846502180⟩
theorem rv0:rvg.aEg:=⟨rbS,aAv.ruw.dLS,rwP,rbR,by decide+kernel,by decide+kernel,secantPay row7 rvg.p.B rvg.p.hi (4*rvg.fui) Kq⟩
theorem rwQ:aaE 37000 12145 2076055433 254314 5 901 16 7401=7442872692583670278709976556320:=hIS.close ryf Kq
def rvh:a9d:=⟨aAv.rxA,rbU,2013,2076055433,901,3000,1075,801,0,770,7442872692583670278709976556320,13854749722921008,5844533449651968447158016,3225,147614270886430605887930194974⟩
theorem rv1:rvh.aEg:=⟨rbS,aAv.rux.dLS,rwQ,rbR,by decide+kernel,by decide+kernel,secantPay row7 rvh.p.B rvh.p.hi (4*rvh.fui) Kq⟩
private theorem rx8:hIS 37000 12145 2021404433 5 3001 7401 32069488069860729463151472 57587200639020927939618621468:=
 extendDrift (hIS.zero 37000 12145 2021404433 5 3001) 7401 32069488069860729463151472 57587200639020927939618621468 Kq Kq
theorem rwU:aaE 37000 12145 2021404433 266925 5 3001 1 7401=8502560902408554284012088042132:=hIS.close rx8 Kq
def rvl:a9d:=⟨aAv.rxE,rbU,2013,2021404433,3001,6000,1075,801,0,830,8502560902408554284012088042132,13854749722921008,4729704676011610871960776,3225,170023555145019574074462371757⟩
theorem rv5:rvl.aEg:=⟨rbS,aAv.ruB.dLS,rwU,rbR,by decide+kernel,by decide+kernel,secantPay row9 rvl.p.B rvl.p.hi (4*rvl.fui) Kq⟩
theorem rwV:aaE 37000 12145 2021404433 266925 5 3001 4 7401=8329799300491491500193232177728:=hIS.close rx8 Kq
def rvm:a9d:=⟨aAv.rxF,rbU,2013,2021404433,3001,6000,1075,801,0,830,8329799300491491500193232177728,13854749722921008,5238237932135251811740548,3225,165755069315916538105542200139⟩
theorem rv6:rvm.aEg:=⟨rbS,aAv.ruC.dLS,rwV,rbR,by decide+kernel,by decide+kernel,secantPay row9 rvm.p.B rvm.p.hi (4*rvm.fui) Kq⟩
theorem rwW:aaE 37000 12145 2021404433 279536 5 3001 7 7401=8561466012623442375634179526716:=hIS.close rx8 Kq
def rvn:a9d:=⟨aAv.rxG,rbU,2013,2021404433,3001,6000,1075,801,0,830,8561466012623442375634179526716,13854749722921008,5534349630599779313632744,3225,169721094786709204057600195626⟩
theorem rv7:rvn.aEg:=⟨rbS,aAv.ruD.dLS,rwW,rbR,by decide+kernel,by decide+kernel,secantPay row9 rvn.p.B rvn.p.hi (4*rvn.fui) Kq⟩
theorem rwX:aaE 37000 12145 2021404433 266925 5 3001 10 7401=7984276096657365932555520448920:=hIS.close rx8 Kq
def rvo:a9d:=⟨aAv.rxH,rbU,2013,2021404433,3001,6000,1075,801,0,830,7984276096657365932555520448920,13854749722921008,5668235951117094547788470,3225,158640926267411478157341914109⟩
theorem rv8:rvo.aEg:=⟨rbS,aAv.ruE.dLS,rwX,rbR,by decide+kernel,by decide+kernel,secantPay row9 rvo.p.B rvo.p.hi (4*rvo.fui) Kq⟩
theorem rwY:aaE 37000 12145 2021404433 266925 5 3001 12 7401=7869101695379324076676283205984:=hIS.close rx8 Kq
def rvp:a9d:=⟨aAv.rxI,rbU,2013,2021404433,3001,6000,1075,801,0,830,7869101695379324076676283205984,13854749722921008,5393434832040355037989248,3225,155795269048009454178061799697⟩
theorem rv9:rvp.aEg:=⟨rbS,aAv.ruF.dLS,rwY,rbR,by decide+kernel,by decide+kernel,secantPay row9 rvp.p.B rvp.p.hi (4*rvp.fui) Kq⟩
theorem rwZ:aaE 37000 12145 2021404433 254314 5 3001 14 7401=7349498980052268561537242749656:=hIS.close rx8 Kq
def rvq:a9d:=⟨aAv.rxJ,rbU,2013,2021404433,3001,6000,1075,801,0,830,7349498980052268561537242749656,13854749722921008,5394187950804462000777720,3225,146137929138412740267443575386⟩
theorem rwb:rvq.aEg:=⟨rbS,aAv.ruG.dLS,rwZ,rbR,by decide+kernel,by decide+kernel,secantPay row9 rvq.p.B rvq.p.hi (4*rvq.fui) Kq⟩
theorem rw0:aaE 37000 12145 2021404433 254314 5 3001 15 7401=7291911779413247633597624128188:=hIS.close rx8 Kq
def rvr:a9d:=⟨aAv.rxK,rbU,2013,2021404433,3001,6000,1075,801,0,830,7291911779413247633597624128188,13854749722921008,5557758986346212608331200,3225,144715100528711728277803518180⟩
theorem rwc:rvr.aEg:=⟨rbS,aAv.ruH.dLS,rw0,rbR,by decide+kernel,by decide+kernel,secantPay row9 rvr.p.B rvr.p.hi (4*rvr.fui) Kq⟩
theorem rw1:aaE 37000 12145 2021404433 254314 5 3001 16 7401=7234324578774226705658005506720:=hIS.close rx8 Kq
def rvs:a9d:=⟨aAv.rxL,rbU,2013,2021404433,3001,6000,1075,801,0,830,7234324578774226705658005506720,13854749722921008,5720468992330654228534648,3225,143292271919010716288163460974⟩
theorem rwd:rvs.aEg:=⟨rbS,aAv.ruI.dLS,rw1,rbR,by decide+kernel,by decide+kernel,secantPay row9 rvs.p.B rvs.p.hi (4*rvs.fui) Kq⟩
private theorem ryc:hIS 37000 12145 1930319433 5 6001 7401 30534721903329930017087472 54730749494919993471872433468:=
 extendDrift (hIS.zero 37000 12145 1930319433 5 6001) 7401 30534721903329930017087472 54730749494919993471872433468 Kq Kq
theorem rw5:aaE 37000 12145 1930319433 266925 5 6001 1 7401=8095749894551421576339201030132:=hIS.close ryc Kq
def rvw:a9d:=⟨aAv.rxP,rbU,2013,1930319433,6001,11000,1075,801,0,919,8095749894551421576339201030132,13854749722921008,3962694686204179793002606,3225,161400548112908905270739996757⟩
theorem rwh:rvw.aEg:=⟨rbS,aAv.ruM.dLS,rw5,rbR,by decide+kernel,by decide+kernel,secantPay row10 rvw.p.B rvw.p.hi (4*rvw.fui) Kq⟩
theorem rw6:aaE 37000 12145 1930319433 266925 5 6001 4 7401=7931557646066661595923583729728:=hIS.close ryc Kq
def rvx:a9d:=⟨aAv.rxQ,rbU,2013,1930319433,6001,11000,1075,801,0,919,7931557646066661595923583729728,13854749722921008,4452622803300553014771000,3225,157363145286367491728201075139⟩
theorem rwi:rvx.aEg:=⟨rbS,aAv.ruN.dLS,rw6,rbR,by decide+kernel,by decide+kernel,secantPay row10 rvx.p.B rvx.p.hi (4*rvx.fui) Kq⟩
theorem rw7:aaE 37000 12145 1930319433 266925 5 6001 7 7401=7767365397581901615507966429324:=hIS.close ryc Kq
def rvy:a9d:=⟨aAv.rxR,rbU,2013,1930319433,6001,11000,1075,801,0,919,7767365397581901615507966429324,13854749722921008,4366787708052260323775782,3225,153325742459826078185662153521⟩
theorem rwj:rvy.aEg:=⟨rbS,aAv.ruO.dLS,rw7,rbR,by decide+kernel,by decide+kernel,secantPay row10 rvy.p.B rvy.p.hi (4*rvy.fui) Kq⟩
theorem rw8:aaE 37000 12145 1930319433 254314 5 6001 10 7401=7218099771174247887646859019528:=hIS.close ryc Kq
def rvz:a9d:=⟨aAv.rxS,rbU,2013,1930319433,6001,11000,1075,801,0,919,7218099771174247887646859019528,13854749722921008,4524705727264070901192510,3225,142817945017546589526117107004⟩
theorem rwk:rvz.aEg:=⟨rbS,aAv.ruP.dLS,rw8,rbR,by decide+kernel,by decide+kernel,secantPay row10 rvz.p.B rvz.p.hi (4*rvz.fui) Kq⟩
theorem rw9:aaE 37000 12145 1930319433 254314 5 6001 12 7401=7108638272184407900703114152592:=hIS.close ryc Kq
def rvA:a9d:=⟨aAv.rxT,rbU,2013,1930319433,6001,11000,1075,801,0,919,7108638272184407900703114152592,13854749722921008,4834153552340762886418090,3225,140126343133185647164424492592⟩
theorem rwl:rvA.aEg:=⟨rbS,aAv.ruQ.dLS,rw9,rbR,by decide+kernel,by decide+kernel,secantPay row10 rvA.p.B rvA.p.hi (4*rvA.fui) Kq⟩
theorem rxa:aaE 37000 12145 1930319433 241704 5 6001 14 7401=6614133929993577496243896263736:=hIS.close ryc Kq
def rvB:a9d:=⟨aAv.rxU,rbU,2013,1930319433,6001,11000,1075,801,0,919,6614133929993577496243896263736,13854749722921008,4306775274061530153686168,3225,130964966424979256642057356836⟩
theorem rwm:rvB.aEg:=⟨rbS,aAv.ruR.dLS,rxa,rbR,by decide+kernel,by decide+kernel,secantPay row10 rvB.p.B rvB.p.hi (4*rvB.fui) Kq⟩
theorem rxb:aaE 37000 12145 1930319433 241704 5 6001 15 7401=6559403180498657502772023830268:=hIS.close ryc Kq
def rvC:a9d:=⟨aAv.rxV,rbU,2013,1930319433,6001,11000,1075,801,0,919,6559403180498657502772023830268,13854749722921008,4467895416323728086707184,3225,129619165482798785461211049630⟩
theorem rwn:rvC.aEg:=⟨rbS,aAv.ruS.dLS,rxb,rbR,by decide+kernel,by decide+kernel,secantPay row10 rvC.p.B rvC.p.hi (4*rvC.fui) Kq⟩
theorem rxc:aaE 37000 12145 1930319433 241704 5 6001 16 7401=6504672431003737509300151396800:=hIS.close ryc Kq
def rvD:a9d:=⟨aAv.rxW,rbU,2013,1930319433,6001,11000,1075,801,0,919,6504672431003737509300151396800,13854749722921008,4620853571876293779146208,3225,128273364540618314280364742424⟩
theorem rwo:rvD.aEg:=⟨rbS,aAv.ruT.dLS,rxc,rbR,by decide+kernel,by decide+kernel,secantPay row10 rvD.p.B rvD.p.hi (4*rvD.fui) Kq⟩
theorem ryi:Row 1075 1336 801 0 730 1 900 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single rvH) (Row.single rvI)) (Row.extend 9 (Row.single rvJ) (Row.single rvK))) (Row.extend 13 (Row.extend 12 (Row.single rvL) (Row.single rvM)) (Row.extend 14 (Row.single rvN) (Row.extend 15 (Row.single rvO) (Row.single rvP)))))
theorem ryl:Row 1075 1336 801 0 770 901 3000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single rvT) (Row.single rvU)) (Row.extend 9 (Row.single rvV) (Row.single rvW))) (Row.extend 13 (Row.extend 12 (Row.single rvX) (Row.single rvY)) (Row.extend 14 (Row.single rvZ) (Row.extend 15 (Row.single rv0) (Row.single rv1)))))
theorem ryj:Row 1075 1336 801 0 830 3001 6000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single rv5) (Row.single rv6)) (Row.extend 9 (Row.single rv7) (Row.single rv8))) (Row.extend 14 (Row.extend 13 (Row.single rv9) (Row.single rwb)) (Row.extend 15 (Row.single rwc) (Row.single rwd))))
theorem ryk:Row 1075 1336 801 0 919 6001 11000 1 16:=
 (Row.extend 11 (Row.extend 6 (Row.extend 3 (Row.single rwh) (Row.single rwi)) (Row.extend 9 (Row.single rwj) (Row.single rwk))) (Row.extend 14 (Row.extend 13 (Row.single rwl) (Row.single rwm)) (Row.extend 15 (Row.single rwn) (Row.single rwo))))
theorem lookup{a b:ℕ}(ha:0<a)(ha':a≤11000)
  (hb:1≤b)(hb':b≤16):
  ∃r:a9d,r.aEg∧r.lo=1075∧r.p.top=1336∧r.simple=801∧r.save=0 ∧
   r.fee=ahl.dQA.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold ahl.dQA.charge
 rw[if_neg (show ¬ 80<b by omega)]
 by_cases h:a≤900
 · rw[if_pos h]
   exact ryi a b ha h hb hb'
 rw[if_neg h]
 by_cases j:a≤3000
 · rw[if_pos j]
   exact ryl a b (by omega) j hb hb'
 rw[if_neg j]
 by_cases t:a≤6000
 · rw[if_pos t]
   exact ryj a b (by omega) t hb hb'
 rw[if_neg t]
 exact ryk a b (by omega) ha' hb hb'
noncomputable section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}{bm1:Bool}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem agx(hor:Orthogonal F H)
  (hl:1145≤h)(hu:h≤1336)(hm':m≤h)(hm:801≤ m)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(hb':bbg F≤16)(on₀:On g s P Γ)
  (hp:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→dQC g s U₀ h τ C)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hw:μ≤rate bb9 h):
  Γ.card<ahl.dQA.charge true (bbf F) (bbg F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=lookup ha ha' hb hb'
 have win:b.aj0 (bbf F) (bbg F) h m:=⟨by omega,by omega,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:dQC g s U₀ h (a9d.tangent h m) (b.dQP h):=by
  unfold a9d.tangent a9d.dQP
  apply lif<;>omega
 rw[←h₄]
 apply a9d.dQ1 hor hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph asH
 apply hw.trans
 have hprice:=beg hi
 unfold rate
 gcongr
end
end ahk.Geo.ahm.ahl.d32.d5j.dQA.rua
namespace ahk.Geo.ahm.ahl.Uniform.dQA.rua
open ChargeMoments20
open baw.avW.Mixed.dQE
open ahk.Geo.ahm.ahl (aaE dQV hIS)
theorem rbR:dQV 37000 12145=13854749722921008 :=Kq
theorem q40:dQV 52000 17068=54041066286024870 :=Kq
theorem qIX:dQV 88021 28892=443663901883923216 :=Kq
private theorem rx0:hIS 37000 12145 2114311133 5 1 3668 29556115154483372191149840 41761251955582273595554160472:=
 extendDrift (hIS.zero 37000 12145 2114311133 5 1) 3668 29556115154483372191149840 41761251955582273595554160472 Kq Kq
private theorem rx4:hIS 88021 28892 2091702233 5 1 9421 964441699080301339749569664 3401202538835685571115011914744:=
 extendDrift (hIS.zero 88021 28892 2091702233 5 1) 9421 964441699080301339749569664 3401202538835685571115011914744 Kq Kq
private theorem rx2:hIS 88021 28892 2091702233 5 1 10529 1000204876942898157256652880 3756998983853936323097763247872:=
 extendDrift rx4 1108 35763177862596817507083216 355796445018250751982751333128 Kq Kq
theorem rwE:aaE 88021 28892 2091702233 179000 5 1 17 10530=115167690247261852656278890306176:=hIS.close rx2 Kq
def ru6:a9d:=⟨aAv.rxp,dRD,4808,2091702233,1,900,1075,801,0,730,115167690247261852656278890306176,443663901883923216,86928383609527085437447248⟩
theorem rvQ:ru6.aEg:=⟨dRC,aAv.rul.dLS,rwE,qIX,by decide+kernel⟩
theorem rwG:aaE 88021 28892 2091702233 179000 5 1 19 9422=108012215897495913963987743475864:=hIS.close rx4 Kq
def ru7:a9d:=⟨aAv.rxq,dRD,4808,2091702233,1,900,1075,801,0,730,108012215897495913963987743475864,443663901883923216,97891984299103894507875240⟩
theorem rvR:ru7.aEg:=⟨dRC,aAv.rum.dLS,rwG,qIX,by decide+kernel⟩
theorem rwH:aaE 37000 12145 2114311133 80708 5 1 22 3669=1466667398865233983701129756336:=hIS.close rx0 Kq
def ru8:a9d:=⟨aAv.rxr,rbU,2013,2114311133,1,900,1075,801,0,730,1466667398865233983701129756336,13854749722921008,2011253521648478429118400⟩
theorem rvS:ru8.aEg:=⟨rbS,aAv.ruo.dLS,rwH,rbR,by decide+kernel⟩
private theorem ryd:hIS 37000 12145 2076055433 5 901 3668 29003558921760733376829840 40968073335023787869408113272:=
 extendDrift (hIS.zero 37000 12145 2076055433 5 901) 3668 29003558921760733376829840 40968073335023787869408113272 Kq Kq
private theorem rye:hIS 37000 12145 2076055433 5 901 3960 29871624247695278898582744 44275810737853412048370625740:=
 extendDrift ryd 292 868065325934545521752904 3307737402829624178962512468 Kq Kq
private theorem ryh:hIS 52000 17068 2053900433 5 901 6220 119512965175169092936399638 265088429298925486003996567848:=
 extendDrift (hIS.zero 52000 17068 2053900433 5 901) 6220 119512965175169092936399638 265088429298925486003996567848 Kq Kq
theorem rwR:aaE 52000 17068 2053900433 105747 5 901 17 6221=8131634230296872808677510866170:=hIS.close ryh Kq
def rvi:a9d:=⟨aAv.rxB,q44,2829,2053900433,901,3000,1075,801,0,770,8131634230296872808677510866170,54041066286024870,5885250784027135049825739⟩
theorem rv2:rvi.aEg:=⟨q41,aAv.ruy.dLS,rwR,q40,by decide+kernel⟩
theorem rwS:aaE 37000 12145 2076055433 75243 5 901 19 3961=1406390219250121041247019517732:=hIS.close rye Kq
def rvj:a9d:=⟨aAv.rxC,rbU,2013,2076055433,901,3000,1075,801,0,770,1406390219250121041247019517732,13854749722921008,1199319920499891337014972⟩
theorem rv3:rvj.aEg:=⟨rbS,aAv.ruz.dLS,rwS,rbR,by decide+kernel⟩
theorem rwT:aaE 37000 12145 2076055433 80708 5 901 22 3669=1439521620086941936250204234736:=hIS.close ryd Kq
def rvk:a9d:=⟨aAv.rxD,rbU,2013,2076055433,901,3000,1075,801,0,770,1439521620086941936250204234736,13854749722921008,1957936528145989959914384⟩
theorem rv4:rvk.aEg:=⟨rbS,aAv.ruA.dLS,rwT,rbR,by decide+kernel⟩
private theorem rx5:hIS 37000 12145 2021404433 5 3001 3668 28198109326887011302161840 39800975878260338653372100472:=
 extendDrift (hIS.zero 37000 12145 2021404433 5 3001) 3668 28198109326887011302161840 39800975878260338653372100472 Kq Kq
private theorem rx6:hIS 37000 12145 2021404433 5 3001 3960 29039934032416288683945144 43008717849284717859467462940:=
 extendDrift rx5 292 841824705529277381783304 3207741971024379206095362468 Kq Kq
private theorem rx7:hIS 37000 12145 2021404433 5 3001 4426 30113105804764719485239764 47496923877327294159497230092:=
 extendDrift rx6 466 1073171772348430801294620 4488206028042576300029767152 Kq Kq
theorem rw2:aaE 37000 12145 2021404433 75243 5 3001 17 4427=1458352714153347787516442651088:=hIS.close rx7 Kq
def rvt:a9d:=⟨aAv.rxM,rbU,2013,2021404433,3001,6000,1075,801,0,830,1458352714153347787516442651088,13854749722921008,1021374088900822440437638⟩
theorem rwe:rvt.aEg:=⟨rbS,aAv.ruJ.dLS,rw2,rbR,by decide+kernel⟩
theorem rw3:aaE 37000 12145 2021404433 75243 5 3001 19 3961=1367886117264689170116202674132:=hIS.close rx6 Kq
def rvu:a9d:=⟨aAv.rxN,rbU,2013,2021404433,3001,6000,1075,801,0,830,1367886117264689170116202674132,13854749722921008,1161764986795203291499398⟩
theorem rwf:rvu.aEg:=⟨rbS,aAv.ruK.dLS,rw3,rbR,by decide+kernel⟩
theorem rw4:aaE 37000 12145 2021404433 80708 5 3001 22 3669=1400191538232669457800691572336:=hIS.close rx5 Kq
def rvv:a9d:=⟨aAv.rxO,rbU,2013,2021404433,3001,6000,1075,801,0,830,1400191538232669457800691572336,13854749722921008,1906391003112216072870752⟩
theorem rwg:rvv.aEg:=⟨rbS,aAv.ruL.dLS,rw4,rbR,by decide+kernel⟩
private theorem rx9:hIS 37000 12145 1930319433 5 6001 3668 26865569198315866298721840 37876681519773825683732396472:=
 extendDrift (hIS.zero 37000 12145 1930319433 5 6001) 3668 26865569198315866298721840 37876681519773825683732396472 Kq Kq
private theorem rya:hIS 37000 12145 1930319433 5 6001 3960 27664457496711459996177144 40920806529480758977673978940:=
 extendDrift rx9 292 798888298395593697455304 3044125009706933293941582468 Kq Kq
private theorem ryb:hIS 37000 12145 1930319433 5 6001 4426 28682267068858818127411764 45177447099810160276563922092:=
 extendDrift rya 466 1017809572147358131234620 4256640570329401298889943152 Kq Kq
theorem rxd:aaE 37000 12145 1930319433 75243 5 6001 17 4427=1390123220365371327659256683088:=hIS.close ryb Kq
def rvE:a9d:=⟨aAv.rxX,rbU,2013,1930319433,6001,11000,1075,801,0,919,1390123220365371327659256683088,13854749722921008,826467490372263116452248⟩
theorem rwp:rvE.aEg:=⟨rbS,aAv.ruU.dLS,rxd,rbR,by decide+kernel⟩
theorem rxe:aaE 37000 12145 1930319433 75243 5 6001 19 3961=1304061451364925963916551246132:=hIS.close rya Kq
def rvF:a9d:=⟨aAv.rxY,rbU,2013,1930319433,6001,11000,1075,801,0,919,1304061451364925963916551246132,13854749722921008,1116739413620617662231424⟩
theorem rwq:rvF.aEg:=⟨rbS,aAv.ruV.dLS,rxe,rbR,by decide+kernel⟩
theorem rxf:aaE 37000 12145 1930319433 80708 5 6001 22 3669=1334979365422652772195129540336:=hIS.close rx9 Kq
def rvG:a9d:=⟨aAv.rxZ,rbU,2013,1930319433,6001,11000,1075,801,0,919,1334979365422652772195129540336,13854749722921008,1839651294911932852579600⟩
theorem rwr:rvG.aEg:=⟨rbS,aAv.ruW.dLS,rxf,rbR,by decide+kernel⟩
theorem ryi:Row 1075 1336 801 0 730 1 900 17 24:=
 (Row.extend 18 (Row.single rvQ) (Row.extend 21 (Row.single rvR) (Row.single rvS)))
theorem ryl:Row 1075 1336 801 0 770 901 3000 17 24:=
 (Row.extend 18 (Row.single rv2) (Row.extend 21 (Row.single rv3) (Row.single rv4)))
theorem ryj:Row 1075 1336 801 0 830 3001 6000 17 24:=
 (Row.extend 18 (Row.single rwe) (Row.extend 21 (Row.single rwf) (Row.single rwg)))
theorem ryk:Row 1075 1336 801 0 919 6001 11000 17 24:=
 (Row.extend 18 (Row.single rwp) (Row.extend 21 (Row.single rwq) (Row.single rwr)))
theorem lookup{a b:ℕ}(ha:0<a)(ha':a≤11000)
  (hb:17≤b)(hb':b≤24):
  ∃r:a9d,r.aEg∧r.lo=1075∧r.p.top=1336∧r.simple=801∧r.save=0 ∧
   r.fee=ahl.dQA.charge true a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold ahl.dQA.charge
 rw[if_neg (show ¬ 80<b by omega)]
 by_cases h:a≤900
 · rw[if_pos h]
   exact ryi a b ha h hb hb'
 rw[if_neg h]
 by_cases j:a≤3000
 · rw[if_pos j]
   exact ryl a b (by omega) j hb hb'
 rw[if_neg j]
 by_cases t:a≤6000
 · rw[if_pos t]
   exact ryj a b (by omega) t hb hb'
 rw[if_neg t]
 exact ryk a b (by omega) ha' hb hb'
noncomputable section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem agx
  (hl:1145≤h)(hu:h≤1336)(hm':m≤h)(hm:801≤ m)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:17≤bbg F)(hb':bbg F≤24)(on₀:On g s P Γ)
  (hp:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→dQC g s U₀ h τ C)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hw:μ≤rate bb9 h):
  Γ.card<ahl.dQA.charge true (bbf F) (bbg F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=lookup ha ha' hb hb'
 have win:b.aj0 (bbf F) (bbg F) h m:=⟨by omega,by omega,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:dQC g s U₀ h (a9d.tangent h m) (b.dQP h):=by
  unfold a9d.tangent a9d.dQP
  apply lif<;>omega
 rw[←h₄]
 apply a9d.dQ1 hc win hx hy ha ha' (by omega) on₀ hp hμ hr hs ch agree he hh law graph asH
 apply hw.trans
 have hprice:=beg hi
 unfold rate
 gcongr
end
end ahk.Geo.ahm.ahl.Uniform.dQA.rua
noncomputable section
namespace ahk.Geo.ahm.ahl.Top
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
theorem agx
  (hl:1145≤h)(hu:h≤1336)(hm':m≤h)(hm:801≤ m)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(hb':bbg F≤24)(on₀:On g s P Γ)
  (hp:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→dQC g s U₀ h τ C)
  (law:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hw:μ≤rate bb9 h):
  Γ.card<ahl.dQA.charge true (bbf F) (bbg F)*100000000000000:=by
 by_cases hh:17≤bbg F
 · exact Uniform.dQA.rua.agx hl hu hm' hm hx hy ha ha' hh hb' on₀ hp hμ hr hs ch agree he lif law graph asH hw
 by_cases hor:d5j.Orthogonal F H
 · obtain⟨G₀,law₀,data⟩:=hor
   letI:Fact (Irreducible (plane F)):=⟨law₀.dZ7⟩
   obtain⟨L,T,den,num,cert,hden⟩:=data
   by_cases hh':4≤degreeOf 0 den
   · have hwide:d5j.rub F H:=⟨G₀,law₀,L,T,den,num,cert,hh'⟩
     exact d5j.dQA.rua.agx hwide hl hu hm' hm hx hy ha ha' hb (by omega) on₀ hp hμ hr hs ch agree he lif law graph asH hw
   have hthree:d32.d5j.Orthogonal F H:=⟨G₀,law₀,L,T,den,num,cert,by omega⟩
   exact d32.d5j.dQA.rua.agx hthree hl hu hm' hm hx hy ha ha' hb (by omega) on₀ hp hμ hr hs ch agree he lif law graph asH hw
 have bnd:=d5j.dQA.d5m hor (by omega) hu hx hy ha' (by omega) on₀ hs ch agree he law graph asH
 refine lt_of_lt_of_le bnd ?_
 unfold ahl.dQA.charge
 split_ifs<;>decide
end ahk.Geo.ahm.ahl.Top
end
end
