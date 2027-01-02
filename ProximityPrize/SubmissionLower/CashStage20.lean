import ProximityPrize.SubmissionLower.CouponPanel20
import ProximityPrize.SubmissionLower.UpperBid20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 48000
set_option synthInstance.maxHeartbeats 180000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
namespace ahk.Geo.ahm.ahl.dZP
set_option backward.isDefEq.respectTransparency false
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
def tangent(h m:ℕ):=47207+h-2*m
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
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47207+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 bb9*r.p.M+2900*bb9*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5588∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178276+r.p.W ∧
 r.V<Page.aPM∧0<r.aEZ (max r.lo 1097:ℕ)∧0<r.aEZ r.p.top∧1097<r.p.top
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
theorem dQ7(ok:r.aEg)(low:r.lo≤h)(cut:1097≤h)(high:h≤r.p.top):0<r.aEZ h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo 1097:ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo 1097:ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo 1097:ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo 1097:ℕ):ℤ))*r.aEZ h:=by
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
end ahk.Geo.ahm.ahl.dZP
namespace ahk.Geo.ahm.ahl.dZP.a9d
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark baw.avW.Mixed.dQE
open baw.avW
open scoped Classical
variable{r:a9d}{a b h m:ℕ}
section
structure aj0(r:a9d) (a b h m:ℕ):Prop where
 low:r.lo≤h
 ahw:1097≤h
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
  ∃f,Uniform.dQH (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) r.x.S r.J h r.p.cut (r.aSZ b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact Uniform.dQZ ok.dLS hv (adG ok w) (a4T ok w)
end
end ahk.Geo.ahm.ahl.dZP.a9d
noncomputable section
namespace ahk.Geo.ahm.ahl.dZP
set_option backward.isDefEq.respectTransparency false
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
  (he:(a+891≤B₀.natDegree∧1097≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<5*I₀∨w₀<I₀∨A≤bbf F*I₀∨B≤bbg F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ c c cut bb9 M R₀ μ (b i))
  (hsurplus:36*aav (dRf F A B d₀ w₀) τ c c cut I₀ R₀ b <
   (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+2900*bb9*bbg F:=by
 obtain⟨nh,U,u⟩:=dZQ (A-1) (B-1) agree hlift fit ht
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
  (he:(a+891≤B₀.natDegree∧1097≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate bb9 top)
  (rc:Uniform.dQH (dRf F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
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
  (he:(a+891≤B₀.natDegree∧1097≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s U₀ h (a9d.tangent h m) (dQN.dQP h))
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
end ahk.Geo.ahm.ahl.dZP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZP
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.Lift.d3g baw.avW.Mixed
open scoped Classical
/-- Tag and root ranges covered by a numerical certificate. -/
def Row(s k f A x y:ℕ):Prop:=
 ∀a b,1≤a→a≤A→x≤b→ b≤y →
  ∃r:a9d,r.aEg∧r.lo=1097∧r.p.top=1144∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem Row.single{r:a9d}(ok:r.aEg)
  (l:r.lo=1097:=by rfl) (t:r.p.top=1144:=by rfl) (z:r.al=1:=by rfl):
  Row r.simple r.save r.fee r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,l,t,rfl,rfl,rfl,z.symm ▸ ha,ha',hb,hb'⟩
variable{s k f A x y:ℕ}
theorem Row.extend(m:ℕ)(u:Row s k f A x m)(v:Row s k f A (m+1) y):
  Row s k f A x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{w:K}{Γ U₀:Finset K}
variable{d:ℕ}{r:I→K}{B₀ V:Polynomial K}{F₀:a5j}{a:ℕ}
structure aeT(r:I→K) (g:a5j) (U₀:Finset K) (B₀ V:Polynomial K)
  (F₀:a5j)(a:ℕ)(w:K)(Γ:Finset K)(P:Ideal R)(F:R)(d:ℕ)(H:Raw):Prop where
 ch:Chord r g U₀ B₀ V F₀ a w
 agree:∀z∈U₀,178276≤(marks r (g z)).card
 hl:a+1097≤B₀.natDegree
 hu:B₀.natDegree+a≤1144
 hs:Γ⊆U₀
 hx:bbh F=5
 hy:bbi F=1
 ha:0<bbf F
 hb:0<bbg F
 on₀:On g w P Γ
 law:baC P F d
 graph:bay P F H
 asH:dQI P
theorem Row.agx(row:Row s k f A x y)
  (z:aeT r g U₀ B₀ V F₀ a w Γ P F d H)(hta:bbf F≤A)(hA:A≤11000)
  (htb:x≤bbg F)(htb':bbg F≤y)
  (hs:s≤d3i B₀)(hc:3*k+2*d3i B₀≤2*(B₀.natDegree+a)):
  Γ.card<f*100000000000000:=by
 obtain⟨b,ok,e₀,e₁,e₂,e₃,e₄,tags⟩:=row _ _ z.ha hta htb htb'
 have hl:=z.hl
 have hu:=z.hu
 obtain⟨hm,lf⟩:=d3j z.ch hl hu
 let h:=B₀.natDegree+a
 have hh:h≤1144:=hu
 have heq:B₀.natDegree≤a+h:=by unfold h;omega
 have win:b.aj0 (bbf F) (bbg F) h (d3i B₀):=
  ⟨by unfold h;omega,by unfold h;omega,by omega,by omega,hm,tags⟩
 have agx:=d3l z.ch z.agree heq hu z.hs
 have hq:d3k≤rate bb9 b.p.top:=by rw[e₁];decide+kernel
 rw[←e₄]
 apply a9d.dQ1 ok win z.hx z.hy z.ha (hta.trans hA) z.hb z.on₀ agx
  (by decide+kernel) (by decide+kernel) z.hs z.ch z.agree
  ⟨⟨by omega,by omega⟩,le_rfl,heq⟩ _ z.law z.graph z.asH hq
 exact lf _ _ (by unfold a9d.dQP h;omega) (by unfold a9d.dQP h;omega)
  (by unfold a9d.dQP a9d.tangent h;omega) (by unfold a9d.tangent h;omega)
end ahk.Geo.ahm.ahl.dZP
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Geo.ahm.ahl.dZP
open baw.avW.Mixed.dQE
theorem bGD:dQV 88021 28892=443663901883923216:=by decide+kernel
end ahk.Geo.ahm.ahl.dZP
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{e i j k τ t c n p M N i₀:ℕ}{q:baG}{μ:ℚ}
def dxy(q:baG)(i j:ℕ):ℚ:=
 (q.dQS:ℚ)+1-q.x*i-j
def wxy(q:baG)(i j:ℕ):ℚ:=
 (q.dQT:ℚ)+1-q.y*i-2*j
def d3K(q:baG)(i j:ℕ):=
 wxy q i j*(2*dxy q i j+1-wxy q i j)/2
def vertical(q:baG)(i j:ℕ):ℚ:=
 dxy q i j+4*wxy q i j-4
lemma d5c(d w:ℕ):jets d w=bbN d w+jets (d-1) (w-2):=by
 cases d with
 | zero=>simp[jets,bbN]
 | succ d=>rw[d5b,Nat.add_sub_cancel]
lemma d3Y(hD:wxy q i j≤dxy q i j)(hw:0≤wxy q i j):
  dZJ q i j-dZJ q i (j+1)=d3K q i j*rate q i:=by
 let d:=q.dQS+1-q.x*i-j
 let w:=q.dQT+1-q.y*i-2*j
 have hd:(d:ℚ)=dxy q i j:=by
  have l:(q.x:ℚ)*i+j≤q.dQS+1:=by unfold dxy at *;linarith
  have h:q.x*i+j≤q.dQS+1:=by exact_mod_cast l
  dsimp only[d,dxy]
  push_cast [Nat.cast_sub (show j≤q.dQS+1-q.x*i by omega),Nat.cast_sub (show q.x*i≤q.dQS+1 by omega)]
  ring
 have hw':(w:ℚ)=wxy q i j:=by
  have l:(q.y:ℚ)*i+2*j≤q.dQT+1:=by unfold wxy at *;linarith
  have h:q.y*i+2*j≤q.dQT+1:=by exact_mod_cast l
  dsimp only[w,wxy]
  push_cast [Nat.cast_sub (show 2*j≤q.dQT+1-q.y*i by omega),Nat.cast_sub (show q.y*i≤q.dQT+1 by omega)]
  ring
 have hle:w≤d:=Nat.cast_le (α:=ℚ) |>.mp (by rw[hd,hw'];exact hD)
 have h₂:=d5d d w
 rw[min_eq_right hle] at h₂
 have h₃:=congrArg (Nat.cast:ℕ→ℚ) h₂
 push_cast [Nat.cast_sub (show w≤2*d+1 by omega)] at h₃
 have hj:2*(bbN d w:ℚ)=2*d3K q i j:=by
  unfold d3K;rw[←hd,←hw'];linarith only[h₃]
 have h₀:=d48 q i j
 have h₁:=d48 q i (j+1)
 rw[bbD] at h₀ h₁
 rw[show q.dQS+1-q.x*i-(j+1)=d-1 by unfold d;omega,
  show q.dQT+1-q.y*i-2*(j+1)=w-2 by unfold w;omega] at h₁
 rw[d5c] at h₀
 have h₄:=congrArg (Nat.cast:ℕ→ℚ) h₀
 have h₅:=congrArg (Nat.cast:ℕ→ℚ) h₁
 push_cast only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h₄ h₅
 unfold dZJ rate
 rw[Nat.cast_mul]
 dsimp only[d,w] at h₅ hj
 linear_combination h₄/6-h₅/6 +
  ((↑(q.A-q.a*i):ℚ)*↑(q.B-q.b*i))*hj/2
lemma d3W(hx:q.x=5)(hy:q.y=1):
  d3K q i j=d3K q (i+1) j+vertical q i j:=by
 unfold d3K vertical dxy wxy
 rw[hx,hy];push_cast;ring
lemma d3X(hj:j≤limit q i)
  (h:q.agE i+4≤q.depth i):
  bfY e q i j≤aha q i j-aha q i (j+1)+d03 e q i j -
    (min (e*j) (q.depth i-j+4*(q.agE i-2*j)+1):ℕ)*rate q i:=by
 let C:=min (e*j) (q.depth i-j+4*(q.agE i-2*j)+1)
 have he:aqm e q i j j =
   aqm e q i (j+1) j+C*((q.A-q.a*i)*(q.B-q.b*i)):=by
  unfold aqm
  calc
   _= ∑r∈range (limit q i+1),
     (d49 e q i (j+1) j r+if r=j then C*((q.A-q.a*i)*(q.B-q.b*i)) else 0):=by
      apply sum_congr rfl
      intro r _
      by_cases hr:r=j
      · subst r
        have he:q.agE i-2*j+4≤q.depth i-j:=by unfold limit at hj;omega
        simp[d49,he,C,mul_assoc]
      · have he:(j≤r)=(j+1≤r):=propext (by omega)
        simp[d49,hr,he]
   _=_:=by rw[sum_add_distrib];simp[hj]
 have hs:=d5a e q i j j (Nat.le_succ _)
 have hsum:(∑u∈range (j+1),if u<j then (0:ℚ) else d03 e q i j) =
   d03 e q i j:=by
  rw[sum_range_succ,sum_eq_zero (fun i hi=>if_pos (mem_range.mp hi)),if_neg (lt_irrefl j),zero_add]
 rw[hsum] at hs
 unfold bfY dZK dZE
 rw[he,Nat.cast_add,Nat.cast_mul]
 unfold dZK dZE at hs
 unfold C rate d03 at *
 linarith only[hs]
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{e i j k τ t c n p M N i₀:ℕ}{q:baG}{μ:ℚ}
def clipped(q:baG)(e i j:ℕ):=
 max 0 (vertical q i j-e*j)+e*(((q.dQT:ℚ)-i)/2-j)
def d3P(e:ℕ)(q:baG)(i j:ℕ):ℚ:=
 clipped q e i j*(q.A*((q.B:ℚ)-q.b*i)) +
  d3K q i j*(q.b*q.A+(80:ℚ)*q.B)
structure Front(q:baG) (i:ℕ):Prop where
 hx:q.x=5
 hy:q.y=1
 hl:q.a≤80
 low:i≤q.dQT
 afE:5*i+(q.dQT-i)+4≤q.dQS
 tag:q.a*(i+1)≤q.A
 tax:q.b*(i+1)≤q.B
lemma Front.degree(h:Front q i)(hj:j≤limit q i):
  wxy q i j≥1∧dxy q i j≥wxy q i j+4:=by
 have h₀:i+2*j≤q.dQT:=by
  unfold limit baG.agE at hj
  rw[h.hy] at hj
  have:=h.low;omega
 have h₁:5*i+q.dQT+4≤q.dQS+i:=by have:=h.afE;omega
 have h₂:(i:ℚ)+2*j≤q.dQT:=by exact_mod_cast h₀
 have h₃:5*(i:ℚ)+q.dQT+4≤(q.dQS:ℚ)+i:=by exact_mod_cast h₁
 unfold wxy dxy;rw[h.hx,h.hy];push_cast
 constructor<;>linarith only[h₂,h₃,Nat.cast_nonneg (α:=ℚ) j]
lemma Front.aaL(h:Front q i)(hj:j≤limit q i):
  aha q i j-aha q i (j+1)≤vertical q i j*rate q i +
   d3K q i j*(q.b*q.A+(80:ℚ)*q.B):=by
 obtain⟨hw,hd⟩:=h.degree hj
 have hw':wxy q (i+1) j=wxy q i j-1:=by unfold wxy;rw[h.hy];push_cast;ring
 have hd':dxy q (i+1) j=dxy q i j-5:=by unfold dxy;rw[h.hx];push_cast;ring
 have h₁:wxy q (i+1) j≤dxy q (i+1) j:=by linarith
 have h₂:0≤wxy q (i+1) j:=by linarith
 have hr:=d3Y (show wxy q i j≤dxy q i j by linarith) (by linarith)
 have hr':=d3Y h₁ h₂
 have hinc:rate q i-rate q (i+1)≤q.b*q.A+(80:ℚ)*q.B:=by
  have ha:=h.tag
  have hb:=h.tax
  have ha':q.a*i≤q.A:=(Nat.mul_le_mul_left _ (Nat.le_succ _)).trans ha
  have hb':q.b*i≤q.B:=(Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hb
  unfold rate
  push_cast [Nat.cast_sub ha',Nat.cast_sub hb',Nat.cast_sub ha,Nat.cast_sub hb]
  have hz:(q.a:ℚ)≤80:=by exact_mod_cast h.hl
  linarith only[mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α:=ℚ) q.B),
   (show(0:ℚ)≤q.a*q.b*(2*(i:ℚ)+1) by positivity)]
 have harea:0≤d3K q (i+1) j:=by
  unfold d3K
  have:=show 0≤2*dxy q (i+1) j+1-wxy q (i+1) j by linarith
  positivity
 have hgrow:d3K q (i+1) j≤d3K q i j:=by
  rw[d3W (i:=i) h.hx h.hy]
  apply le_add_of_nonneg_right
  unfold vertical;linarith
 change dZJ q i j-dZJ q (i+1) j-(dZJ q i (j+1)-dZJ q (i+1) (j+1))≤_
 have hpay:=mul_le_mul_of_nonneg_left hinc harea
 have hpay':=mul_le_mul_of_nonneg_right hgrow (show 0≤q.b*q.A+(80:ℚ)*q.B by positivity)
 have hchange:=congrArg (fun x=>x*rate q i) (d3W (i:=i) (j:=j) h.hx h.hy)
 linarith only[hr,hr',hpay,hpay',hchange]
lemma Front.d3Q(h:Front q i)(hj:j≤limit q i):
  bfY e q i j≤d3P e q i j:=by
 have hD:=h.afE
 have hw:=h.low
 have h₀:q.agE i+4≤q.depth i:=by
  unfold baG.agE baG.depth;rw[h.hx,h.hy];omega
 let y:=q.depth i-j+4*(q.agE i-2*j)+1
 have hy:(y:ℚ)=vertical q i j:=by
  have hwd:2*j≤q.dQT-i:=by unfold limit baG.agE at hj;rw[h.hy] at hj;omega
  have hd:j≤q.dQS-5*i:=by omega
  unfold y baG.agE baG.depth vertical dxy wxy
  rw[h.hx,h.hy,Nat.one_mul]
  push_cast [Nat.cast_sub hwd,Nat.cast_sub hd,Nat.cast_sub hw,Nat.cast_sub (show 5*i≤q.dQS by omega)]
  ring
 have hd:=d3X (e:=e) hj h₀
 have hv:=h.aaL hj
 have he:(limit q i-j:ℕ)≤q.dQT:=by unfold limit baG.agE;omega
 have hk:((limit q i-j:ℕ):ℚ)≤((q.dQT:ℚ)-i)/2-j:=by
  have hl:2*(limit q i-j)+i+2*j≤q.dQT:=by
   unfold limit baG.agE at *;rw[h.hy] at *;omega
  have hm:2*(((limit q i-j:ℕ):ℚ))+(i:ℚ)+2*j≤(q.dQT:ℚ):=by exact_mod_cast hl
  linarith
 have hrate:rate q i≤q.A*((q.B:ℚ)-q.b*i):=by
  have hb:=(Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h.tax
  unfold rate
  rw[Nat.cast_mul,Nat.cast_sub hb,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..))
   (sub_nonneg.mpr (by exact_mod_cast hb))
 have hn:0≤rate q i:=Nat.cast_nonneg _
 have h₁:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk
  (Nat.cast_nonneg (α:=ℚ) e)) hn
 have h₂:0≤clipped q e i j:=by
  unfold clipped
  have:0≤((q.dQT:ℚ)-i)/2-j:=(Nat.cast_nonneg _).trans hk
  positivity
 have h₃:=mul_le_mul_of_nonneg_left hrate h₂
 change bfY e q i j≤_+_-(min (e*j) y:ℕ)*rate q i at hd
 rw[Nat.cast_min,Nat.cast_mul,hy] at hd
 unfold d3P clipped
 unfold clipped at h₃
 unfold d03 at hd
 rcases le_total ((e:ℚ)*j) (vertical q i j) with hle|hle
 · rw[min_eq_left hle] at hd
   rw[max_eq_right (sub_nonneg.mpr hle)] at h₃ ⊢
   linarith only[hd,hv,h₁,h₃]
 · rw[min_eq_right hle] at hd
   rw[max_eq_left (sub_nonpos.mpr hle)] at h₃ ⊢
   linarith only[hd,hv,h₁,h₃]
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{e i j k τ t c n p M N i₀:ℕ}{q:baG}{μ:ℚ}
def roundUp(τ:ℕ)(u:ℚ):= ⌈(τ:ℚ)*u⌉₊
lemma reached{u:ℚ}{x:ℕ}:roundUp τ u≤x↔(τ:ℚ)*u≤x:=
 Nat.ceil_le
lemma d05{u:ℚ}{x:ℕ}:x<roundUp τ u↔(x:ℚ)<τ*u:=by
 rw[←not_le,reached,not_le]
lemma aa5(τ:ℕ){u:ℚ}(hu:0≤u):
  roundUp τ u≤(τ:ℚ)*u+1:=
 (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg τ) hu)).le
lemma d3I{u v:ℚ}{i j:ℕ}(hu:0≤u)(hv:0≤v)
  (h:(i:ℚ)+τ*u≤j+τ*v):
  i+roundUp τ u≤j+roundUp τ v:=by
 have hh:=h.trans (add_le_add_right (Nat.le_ceil ((τ:ℚ)*v)) (j:ℚ))
 have hj:i≤j+roundUp τ v:=by
  unfold roundUp
  exact_mod_cast ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg τ) hu)).trans hh)
 exact(Nat.le_sub_iff_add_le' hj).mp (reached.mpr (by
  rw[Nat.cast_sub hj,Nat.cast_add]
  unfold roundUp
  linarith only[hh]))
structure af0(τ c:ℕ):Prop where
 wide:46000≤τ
 arh:τ≤15*c
 d3F:40*c≤3*τ
structure Shape(K:ℕ) where
 u:ℕ→ℚ
 v:ℕ→ℚ
 g:ℚ
 h:ℚ
 u0:∀j≤K,0≤u j
 v0:∀j≤K,0≤v j
 g0:0≤g
 h0:0≤h
 width:g+h<1/15
 slope:∀j k,j≤k→k≤K →
  u k≤u j∧u j≤u k+g*(↑k-↑j)∧v j≤v k+h*(↑k-↑j)
variable{K₀:ℕ}{z:Shape K₀}
lemma af0.pos(hs:af0 τ c):(0:ℚ)<τ:=by
 have:=hs.wide;exact_mod_cast (by omega:0<τ)
lemma af0.lo(hs:af0 τ c):(τ:ℚ)/15≤c:=by
 have:(τ:ℚ)≤15*c:=by exact_mod_cast hs.arh
 linarith
lemma af0.hi(hs:af0 τ c):(c:ℚ)*(40/3)≤τ:=by
 have:40*(c:ℚ)≤3*τ:=by exact_mod_cast hs.d3F
 linarith
lemma af0.d3E(hs:af0 τ c){r:ℕ→ℚ}{j k:ℕ}
  (hj:j≤k)(hr:0≤r j)(hr':0≤r k)
  (h:r j≤r k+(1/15)*((k:ℚ)-j)):
  c*j+roundUp τ (r j)≤c*k+roundUp τ (r k):=by
 apply d3I hr hr'
 push_cast
 linarith only[mul_le_mul_of_nonneg_left h hs.pos.le,
  mul_le_mul_of_nonneg_right hs.lo (sub_nonneg.mpr (Nat.cast_le (α:=ℚ)|>.mpr hj))]
def Shape.round(z:Shape K₀){τ c:ℕ}(hs:af0 τ c):dZs K₀ c where
 low j:=roundUp τ (z.u j)
 high j:=roundUp τ (z.u j+z.v j)
 le j hj:=Nat.ceil_mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (z.v0 _ hj)) hs.pos.le)
 mono₁ j k hj hk:=by
  refine hs.d3E hj (z.u0 _ (hj.trans hk)) (z.u0 _ hk) ?_
  have hl:=(z.slope j k hj hk).2.1
  exact hl.trans (add_le_add_right (mul_le_mul_of_nonneg_right
   (by linarith [z.h0,z.width]) (sub_nonneg.mpr (Nat.cast_le.mpr hj))) _)
 mono₂ j k hj hk:=by
  refine hs.d3E (r:=fun j=>z.u j+z.v j) hj
   (add_nonneg (z.u0 _ (hj.trans hk)) (z.v0 _ (hj.trans hk)))
   (add_nonneg (z.u0 _ hk) (z.v0 _ hk)) ?_
  obtain⟨_,hu,hv⟩:=z.slope j k hj hk
  linarith only[hu,hv,mul_le_mul_of_nonneg_right z.width.le
   (sub_nonneg.mpr (Nat.cast_le (α:=ℚ)|>.mpr hj))]
lemma Shape.slope_pos(z:Shape K₀):0<1/15-z.g:=by linarith [z.h0,z.width]
lemma Shape.af6(hs:af0 τ c){x:ℕ}{v:ℚ}
  (hj:j≤k)(hk:k≤K₀)(hn:c*(k-j)+roundUp τ (z.u k)≤x)
  (h:x<roundUp τ (z.u j+v)):
  (k:ℚ)-j<v/(1/15-z.g):=by
 have hb:(c:ℚ)*((k:ℚ)-j)+τ*z.u k≤x:=by
  have hh:((c*(k-j)+roundUp τ (z.u k):ℕ):ℚ)≤x:=by exact_mod_cast hn
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_sub hj] at hh
  exact(add_le_add_right (Nat.le_ceil _) _).trans hh
 have ht:=d05.mp h
 have hl:=(z.slope j k hj hk).2.1
 rw[lt_div_iff₀ z.slope_pos]
 apply lt_of_mul_lt_mul_left _ hs.pos.le
 linarith only[hb,ht,mul_le_mul_of_nonneg_left hl hs.pos.le,
  mul_le_mul_of_nonneg_right hs.lo (sub_nonneg.mpr (Nat.cast_le (α:=ℚ)|>.mpr hj))]
def Shape.ajE(z:Shape K₀)(τ j x:ℕ):ℚ:=
 max 0 (((K₀:ℚ)-j)+1-40/3*((x:ℚ)-roundUp τ (z.u j))/τ)
lemma Shape.d01(hs:af0 τ c){x:ℕ}
  (hj:j≤k)(hk:k≤K₀)(hn:k<K₀→x<c*(k+1-j)+roundUp τ (z.u (k+1))):
  ((K₀-k:ℕ):ℚ)≤z.ajE τ j x:=by
 unfold ajE
 by_cases hx:k<K₀
 · apply le_max_of_le_right
   have h₁:(x:ℚ)<c*((k:ℚ)+1-j)+τ*z.u (k+1):=by
    by_cases hh:c*(k+1-j)≤x
    · have ht:=d05.mp (show x-c*(k+1-j)<roundUp τ (z.u (k+1)) by specialize hn hx;omega)
      rw[Nat.cast_sub hh,Nat.cast_mul,Nat.cast_sub (by omega:j≤k+1),Nat.cast_add,Nat.cast_one] at ht
      linarith only[ht]
    · have ht:=Nat.cast_lt (α:=ℚ)|>.mpr (lt_of_not_ge hh)
      rw[Nat.cast_mul,Nat.cast_sub (by omega:j≤k+1),Nat.cast_add,Nat.cast_one] at ht
      exact ht.trans_le (le_add_of_nonneg_right (mul_nonneg hs.pos.le (z.u0 _ hx)))
   have ht:(τ:ℚ)*z.u (k+1)≤roundUp τ (z.u j):=
    (mul_le_mul_of_nonneg_left (z.slope j (k+1) (by omega) hx).1 hs.pos.le).trans (Nat.le_ceil _)
   have hl:0≤(k:ℚ)+1-j:=by
    have:=Nat.cast_le (α:=ℚ) |>.mpr hj
    linarith
   rw[Nat.cast_sub hk,le_sub_comm,div_le_iff₀ hs.pos]
   linarith only[h₁,ht,mul_le_mul_of_nonneg_right hs.hi hl]
 rw[show K₀-k=0 by omega,Nat.cast_zero]
 exact le_max_left _ _
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{e i j k τ t c n p M N i₀:ℕ}{q:baG}{μ:ℚ}
variable{K₀:ℕ}{z:Shape K₀}
lemma d4Z(a b:ℚ)(ha:0≤a)(hb:0≤b)(N:ℕ):
  (∑x∈range N,max 0 (a-b*x)) ≤
   (N:ℚ)*((a+max 0 (a-b*(N-1:ℚ)))/2):=by
 let f:ℕ→ℚ:=fun x=>max 0 (a-b*x)
 have hsum: ∑x∈range N,(f x+f (N-1-x)) =
   (∑x∈range N,f x) + ∑x∈range N,f x:=by
  rw[sum_add_distrib,sum_range_reflect]
 have hpoint (x) (hx:x∈range N):f x+f (N-1-x)≤a+max 0 (a-b*(N-1:ℚ)):=by
  have hl:=mem_range.mp hx
  have hb₀:=mul_nonneg hb (Nat.cast_nonneg (α:=ℚ) x)
  have hb₁:=mul_nonneg hb (Nat.cast_nonneg (α:=ℚ) (N-1-x))
  have hz:=le_max_left (0:ℚ) (a-b*(N-1:ℚ))
  have hm:=le_max_right (0:ℚ) (a-b*(N-1:ℚ))
  unfold f
  rw[Nat.cast_sub (by omega:x≤N-1),Nat.cast_sub (by omega:1≤N),Nat.cast_one] at hb₁ ⊢
  rcases le_total 0 (a-b*x) with h₀|h₀ <;>
   rcases le_total 0 (a-b*((N:ℚ)-1-x)) with h₁|h₁ <;>
   first | rw[max_eq_right h₀] | rw[max_eq_left h₀]
  all_goals first | rw[max_eq_right h₁] | rw[max_eq_left h₁]
  all_goals
   linarith only[hb₀,hb₁,hz,hm,ha]
 have HH:=sum_le_sum hpoint
 rw[hsum,sum_const,card_range,nsmul_eq_mul] at HH
 change (∑x∈range N,f x)≤_
 linarith only[HH]
lemma Shape.a5y(z:Shape K₀)(hs:af0 τ c)(hj:j≤K₀):
  ∑x∈Ico (roundUp τ (z.u j)) (roundUp τ (z.u j+z.v j)),z.ajE τ j x ≤
   ((τ:ℚ)*z.v j+1)*(((K₀:ℚ)-j+max 0 ((K₀:ℚ)-j-40/3*z.v j))/2+2):=by
 let L:=roundUp τ (z.u j)
 let U:=roundUp τ (z.u j+z.v j)
 let n:=U-L
 let a:=(K₀:ℚ)-j+1
 let b:=(40/3:ℚ)/τ
 have hv:=z.v0 j hj
 have hu:=z.u0 j hj
 have hl:=(z.round hs).le j hj
 change L≤U at hl
 have hu':(U:ℚ)≤(τ:ℚ)*(z.u j+z.v j)+1:=aa5 _ (add_nonneg hu hv)
 have ht:(τ:ℚ)*(z.u j+z.v j)≤U:=Nat.le_ceil _
 have hlow:(τ:ℚ)*z.u j≤L:=Nat.le_ceil _
 have hlow':(L:ℚ)≤(τ:ℚ)*z.u j+1:=aa5 _ hu
 have hlen:(n:ℚ)=(U:ℚ)-L:=Nat.cast_sub hl
 have ha:0≤(K₀:ℚ)-j:=sub_nonneg.mpr (Nat.cast_le.mpr hj)
 have hw:46000≤(τ:ℚ):=by exact_mod_cast hs.wide
 have he:a-b*((n:ℚ)-1)≤(K₀:ℚ)-j-40/3*z.v j+2:=by
  dsimp only[a,b]
  rw[div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ hs.pos]
  linarith only[ht,hlow',hlen,hw]
 have he':max 0 (a-b*((n:ℚ)-1))≤ max 0 ((K₀:ℚ)-j-40/3*z.v j)+2:=by
  have hx:=le_max_left (0:ℚ) ((K₀:ℚ)-j-40/3*z.v j)
  have hy:=le_max_right (0:ℚ) ((K₀:ℚ)-j-40/3*z.v j)
  exact max_le (by linarith only[hx]) (by linarith only[hy,he])
 change ∑x∈Ico L U,_≤_
 rw[sum_Ico_eq_sum_range]
 have eq (x:ℕ):z.ajE τ j (L+x)=max 0 (a-b*x):=by
  unfold Shape.ajE a b
  rw[Nat.cast_add,show roundUp τ (z.u j)=L from rfl]
  congr 1;ring
 simp_rw [eq]
 refine le_trans (d4Z a b (by unfold a;linarith only[ha]) (by unfold b;positivity) n) ?_
 refine mul_le_mul (by linarith only[hlen,hu',hlow]) ?_
  (by unfold a;positivity) (by positivity)
 unfold a;linarith only[he']
def aDc(e:ℕ)(q:baG)(i j:ℕ)(u v R:ℚ):=
 (u+1/46000)*R +
  (v+1/46000)*e*rate q i*
   ((((limit q i:ℕ):ℚ)-j+max 0 (((limit q i:ℕ):ℚ)-j-40/3*v))/2+2)
def d02(e:ℕ)(q:baG)(i τ j x:ℕ)(z:Shape (limit q i))(R:ℚ):ℚ:=
 (if x<roundUp τ (z.u j) then R else 0) +
 if x∈Ico (roundUp τ (z.u j)) (roundUp τ (z.u j+z.v j))
  then z.ajE τ j x*e*rate q i else 0
lemma d00{z:Shape (limit q i)}{R:ℚ}(hs:af0 τ c)(hj:j≤limit q i)
  (hR:0≤R)(N:ℕ):
  ∑x∈range N,d02 e q i τ j x z R≤τ*aDc e q i j (z.u j) (z.v j) R:=by
 have hp:1≤(τ:ℚ)*(1/46000):=by
  have hw:46000≤(τ:ℚ):=by exact_mod_cast hs.wide
  linarith
 have hr:0≤rate q i:=Nat.cast_nonneg _
 have hl:0≤(limit q i:ℚ)-j:=sub_nonneg.mpr (Nat.cast_le.mpr hj)
 unfold d02 aDc
 rw[sum_add_distrib,mul_add,←sum_filter,←sum_filter]
 apply add_le_add
 · have hm:{x∈range N | x<roundUp τ (z.u j)}⊆range (roundUp τ (z.u j)):=
    fun _ hx=>mem_range.mpr (mem_filter.mp hx).2
   rw[sum_const,nsmul_eq_mul,←mul_assoc]
   refine mul_le_mul_of_nonneg_right ?_ hR
   have hc:=Nat.cast_le (α:=ℚ)|>.mpr (card_le_card hm)
   rw[card_range] at hc
   exact hc.trans ((aa5 _ (z.u0 _ hj)).trans (by linarith only[hp]))
 · let T:=Ico (roundUp τ (z.u j)) (roundUp τ (z.u j+z.v j))
   refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show {x∈range N | x∈T}⊆T from fun _ hx=>(mem_filter.mp hx).2)
    (fun x _ _=>mul_nonneg (mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)) hr)) ?_
   rw[←sum_mul,←sum_mul]
   refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (z.a5y hs hj) (Nat.cast_nonneg _)) hr) ?_
   have hh:=mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg (α:=ℚ) e)) hr
   have hc:=le_max_left (0:ℚ) (((limit q i:ℕ):ℚ)-j-40/3*z.v j)
   linarith only[mul_nonneg hh (show 0≤(((limit q i:ℕ):ℚ)-j+
    max 0 (((limit q i:ℕ):ℚ)-j-40/3*z.v j))/2+2 by linarith only[hc,hl])]
end ahk.Geo.ahm.ahl.dZv
end
end
section
noncomputable section
namespace aiS.aiU
def aiZ(l:ℕ):ℕ:=(0x11f846551964659197465d1984661199466919a466d19c467119d467919e467d1a046851a146891a346911a546951a6469d1a846a51aa46ad1ac46b51ae46bd1af46c11b146cd1b446d51b646dd1b846e51ba46ed1bc46f91bf47011c147091c447151c6471d1c947291cb47351ce473d1d147491d447551d647611d9476d1dc47791df47851e247911e5479d1e947a91ec47b91ef47c51f347d11f647e11f947ed1fd47fd20148092044819208482920c483520f48452134855217486521b487521f4885223489522748a522c48b923048c923448d923848ed23d48fd241490d246492124a493524f49452544959258496d25d497d262499126749a526c49b927149cd27649e127b49f52804a092854a2128a4a3528f4a492954a5d29a4a752a04a892a54aa12aa4ab52b04acd2b64ae12bb4af92c14b112c74b292cd4b3d2d24b552d84b6d2de4b852e44b9d2ea4bb52f04bcd2f64be52fc4bfd3034c193094c3130f4c493154c6531c4c7d3224c953294cb132f4cc93364ce533c4cfd3434d193494d353504d4d3574d6935e4d853644da136b4dbd3724dd53794df13804e0d3874e2938e4e453954e6139c4e813a34e9d3aa4eb93b14ed53b94ef13c04f113c74f2d3cf4f493d64f693dd4f853e54fa13ec4fc13f44fdd3fb4ffd403501d40a5039412505941a5075421509542950b543150d543850f14405111448513145051514585171460519146851b147051d147851f148052114885231490525149852714a052914a852b14b052d14b952f54c153154c953354d153554da53794e253994ea53b94f353dd4fb53fd503542150c5441514546551d548552554a952e54c953654ed53f550d548553155055555595575562559956a55bd57355dd57c5601584562558d5649596566959f568d5a856b15b056d55b956f95c2571d5cb57415d457615dd57855e657a95ef57cd5f857f1601581560a5839613586161c588562558a962e58cd63758f1640591564a5939653595d65c598566559a966e59cd67859f16815a1568a5a3d6935a6169d5a856a65aad6af5ad16b95af56c25b1d6cb5b416d55b656de5b8d6e85bb16f15bd96fa5bfd7045c2570d5c497175c717205c9572a5cbd7335ce173d5d097465d2d7505d557595d797635da176d5dc57765ded7805e157895e397935e6179d5e897a65ead7b05ed57ba5efd7c45f217cd5f497d75f717e15f997ea5fbd7f45fe57fe600d8086035812605981b608182560a982f60d183960f9843612184c6145856616d860619586a61bd87461e587e620d8886235892625d89c62858a662ad8b062d58b962f98c363218cd63498d763718e163998eb63c18f563e98ff6411909643d914646591e648d92864b593264dd93c6505946652d950655595a657d96465a596e65cd97865f5983662198d664999766719a166999ab66c19b566e99bf67159ca673d9d467659de678d9e867b59f267e19fd6809a076831a116859a1b6881a2668ada3068d5a3a68fda446929a4f6951a596979a6369a1a6e69cda7869f5a826a1da8c6a49a976a71aa16a99aab6ac5ab66aedac06b15aca6b41ad56b69adf6b91aea6bbdaf46be5afe6c11b096c39b136c61b1e6c8db286cb5b326ce1b3d6d09b476d31b526d5db5c6d85b666db1b716dd9b7b6e05b866e2db906e59b9b6e81ba56ea9bb06ed5bba6efdbc56f29bcf6f51bda6f7dbe46fa5bef6fd1bf96ff9c047025c0e7051c197079c2370a5c2e70cdc3870f9c437121c4d714dc587175c6371a1c6d71c9c7871f5c827221c8d7249c977275ca2729dcad72c9cb772f5cc2731dccc7349cd77371ce2739dcec73c9cf773f1d02741dd0c7445d177471d21749dd2c74c5d3774f1d41751dd4c7545d577571d61759dd6c75c5d7775f1d81761dd8c7645d977671da1769ddac76c5db776f1dc2771ddcc7749dd77771de2779ddec77c9df777f1e02781de0d7849e177875e22789de2d78c9e3778f5e427921e4d7949e587975e6279a1e6d79cde7879f5e837a21e8d7a4de987a79ea37aa1eae7acdeb97af9ec37b25ece7b4ded97b79ee47ba5eee7bd1ef97bfdf047c25f0f7c51f1a7c7df247ca9f2f7cd5f3a7d01f457d29f507d55f5b7d81f657dadf707dd9f7b7e01f867e2df917e59f9c7e85fa67eb1fb17eddfbc7f09fc77f31fd27f5dfdd7f89fe87fb5ff27fe1ffd800e008803a013806201e808e02980ba03480e603e8112049813e054816a05f819606a81be07581ea080821608b8242096826e0a1829a0ab82c60b682f20c1831e0cc834a0d783760e2839e0ed83ca0f883f6103842210e844e119847a12484a612e84d213984fe144852a14f855615a858216585ae17085da17b86061868632191865a19c86861a786b21b286de1bd870a1c887361d387621de878e1e987ba1f487e61ff881220a883e215886a220889622b88c223688ee241891a24c89462568972261899e26c89ca27789f62828a2228d8a4e2988a7a2a38aa62ae8ad22b98afe2c4 >>> (14*l))%16384
private def x20(l:ℕ):ℕ:=(0x1000000000007feff7989673fefef2f2d11ff3ed12da48ff7ef2b41257faf2d84a7c3fcf6862ed55fe398c617fcfefbc8ee3ca7f6d54dd2573fae5a22d70dfd300ab069cfe768017ec57f2a6c60f6d3f8cc3d37e01fc2247683defdef15eccb07ee672f85cd3f6aa4ee3f89fb103e7e034fd65887c8377ea167b5ccbbf47fd01ac19f9f9ec91184fcd9d62c47e7e5b49d6ab43f24cbb1e0adf8df4eedde4fc4bfdb816f7e1418c3e6bbf0110b8cfadf7c0638fdeefbbbfe33bd47dcbd4126f5bedccbe678d1f69d2923676fb29d70b91e7d827b838c73eb7fd210f39f5759f06972fa958804eb87d380f050e53e92a4650dfdf449c549df0f9ff113e4e67cec8eb15c33e6cc1c53a8df3199caff1ef966732f5267c9ffacf5e3be46556a9545f1e526ad244f8cbaea84127c5253d24393e1f5f943801f0ac65663daf82ec4d16d17c039a592543df7e0972335ef6f5baebecf78fb72a42d7bb3cf2e8643dcfd8ddf99dee2e0d069d4f6ee878816c7b62f347b1e3da748e8ab59ece87d977b2f64b3814b057b1107c3f95bd7e314c10bdeb9eb2315ecf5a5cb4c9627abe0debd263d5492b175d5ea50b046f02f4fe43fd1ec7a6a072fd813d2a6dd61745e8fe7de944cf454a54247c7a14f527afc3cffc38a915de7a821c33d6f3a8f28458b79bed990d44bcd494b242a9e64da31482af2fb2f7554e7967b64d491bca8e242a2a1e4ef09ac24cf24b600e410790f8d6237bbc7cad428df9e38c5de2e9ef199888c40a78b660f679f3c4ff6c98961e225a895532f0e5ad6d905785c335112e3c22bffefc25e0baf31d626f02fd36e614780106d79953bf50a1963a9df4c474c29eef77ff859b277a4de0c95cbbc6d65d8125ddd9af632f8eebe36e188e7747bb8dd6a3b98261d82a9dc63360dad0ee027ee475676e9a212bcbbb68fab82891dae8e659b6eed44dd213c0768a946a82d3b395597e8d5d96acbb1524ec855757d2d762a957a81a3b09383210e1d7e8f1d383aebc3f371d1075c9a83c73abad8a405e771d66364cd5e6eb00b77ef797567cfbcb973aa79a9bcf19d4da30f31beea3ba9b1bed75050f18a19ba761d846ac9d34d62d943ce974d05becc74a1697cb55ba442e57c4cdd1bd074deb2e8ac31eb384743ce2230bd3a11ceb47969d0292b5211ae7e1d4e5fb973d77c51a58b9df003ee5c5ce91dc13210e715bfe7f9373713b58d1739abc4a05b9dccf726e4966e647f99f362730a22919cab9781d865ab9cb591939d94e57888c8eaf72a2355c4e439440ca1d04dc9b7c0a0436e4a7742e8e97239771eefeb90f93a65cf9c8132ab95ece3d4c2a2fc271cfeb43e4438dab449a1c9c66b65355b8e3007affb4f716595388bc38a570429465c4c07dcdc06e22aa42240e70fa786bf85386fc948dae9c3128240596e15344e9ac8708e984db09b839c1142f6dc161804a62ce07a64342747021f84c82d3803595bcb65bfad85a3f4cdfa008dcc0e6fb49bd567ab7cc93d5db21bdf69ffbaf2dec439b94756f46865274fb7957236f91dbc3cdcf2a44dde6fd984446ed7bb29e0db75df631b18dba804a1884add085b3f1ad6e683dbd141b72621760da5b8c0f4e809adc28596844d6df81167cd336edf5b126e1b6feeac39f2db46fec1af46d87397f52036b5748cc1f9b53a38f24a2da6451eb3586d15b951b16b67c9faef171b372ec9ccc4d98059753a26ca39425134364378b9bf7db1a912cb01cd89b1bdf5d46c30cd37173360a014adf15afdcb861782d7b49f974ee6bbd67bc41435d03afb6421ae0dea1f3c8d6cceaf7bcc6b4966df7433596275f821dac3cb49bdeed5e404475a76ad4cdc1789b55bc8065169aa692445a84d4f9f1b802c6a5f9f7890db5211e799aada8934560022d40eb965f1669e9df1018cb4e62c3da829a6bb24020ccd322615713a69738f8830e34aaf2d11cada4e0cc1561ed234ef7a6f368fcb3d5744346f73accffda3044955016d14669a79dc68854ee0b91b433b043b021a125a74c668d056d59e5c5680d6386da933f7aa02a7b19f44f156c30cf6639062d16794f4988c433bb625088799d62329e5d6ce74996e0b6671c04da35d337eda8dfa819b7d761c10acd81fc4c2f366a29703d71b34214156f019996c696ec2cc8e66fde0d6628adc0f3bb305103b170997ae2ea3efccb99dec75a965ae4bb0857b2c7d04cdda595c3b8a5e3ccaa468d3b8265337364f5c328a5592654993d76ecd49cc9ae0a34f1b64b827641ca324ca14d081d91e95b1865cc8b6c7e3e36643c6a2745d320eb4b7db218ff987535bcc7bea6c05ed63c03e1b3ac31d09107b3d58e07fd1861ec6c5ab914666343a5a05163192376b30358c14c5d0052c5cbdb04b1a62c6a30a7f83153a90ac0d98a1feab17dec4d139b019d624938a171d3114e708b4fd882974c3144c3d5cc108d961cb68a0a6c30d5f281486186316cda91cc2d9968aeb8614d35378cab096cc8ab2a98437db9dc04c1dc9d6c23160cea089a2a30577635383d823cc982f2cc0dee4e97a5604facae9c43017f08b3c6d80403ed1990bfe07120d8d5fd05bb287bafd83c9154ad7e4243a2dc6bee1461916e5f50af95f5aaf985b465ce57c42dfe2430bde167c250a5ed0aa4e233af584da38c957a421b4e5b4bce0d9f63c05e504dc5258af18149c8cc1783ffd796c8bbdfa07881b5dcf9bda167aed7b11f8e89763c8dca2c8baddbef71925d4e966142bae97241562497437d37c7a0b9db390aa555ccd3f2458cae566e618f257231d5a219cb8d81236d485c4b97e2989ae1590e26b1d702a9b23778b7d44deac085bc9a2510422dd48c71332d6e222ac067ab6cfef815005b47601a900ad9361e223dd6c188b10ec6b5cafa419925ac4d2e05502d52120491dd6a0dc285fa4b4c5715f4405a41fc39c10ad109da302b96801d76a3e8b3bf57faedb59beddb4c91accf058345a165f4cfe2e4cb2b8b1228b4593b78d61a5ac8d4a668c1963e6b1f05c8b1b17fd1cc758b7cf194bcac4b6d0982a961d7836f1eeb0a9c6f27e55833e1f10f32c096e2469695fc74a18724afa1895cece57afb2c7621abc74e6b2c5d5db60b832d0ae98c9d844a572b42fdbe52b850e8d7bbd5ba3cd24774ad8f8b1af2b56a693ed4a0ab42af36e3dd5990945089eac85cfcb0485621a6e7075ab00310ee509577c663b6c2ab7b9a7e864559c7d340382abd94b90ae1556747f9af2aa70edbbe01551718158562a7adad5039d53513e81268a965cbfa326549178c53b42a3803feb6e9513a4ea99e8a85a37a1b0a540ba07568429f510ce5c654f227d2d904a74e330bfab5385905110da9b201d891e54d09ceaad20a641c08475252ff497c269a96ed7ae71414af047a345ca534e2489fb5278cd13b38a92b92dda5d948d5ec7d83aa4279a886a851f21c2e045a8e833f0819d46bac18582aa319eb6689e516b37dad20a8a4bb6e11d9449ecaed3d0a20bd6f8c8050e421236aea86129da336d42820ccd528a0fd5f4855d505cd90ada6281d7fb5a6dd40648b25a6a9fee865219f4fd5608e10927d9bd7e23c53e4649ddfc89edf4e06fdb4f4db8a40872795e3ae6bfd3c274cc68f29dcfb84c3964ec5e23dedca751f2be5e5d3a079798a649cbfc6fb9dd4e3dde4741da70deb23091537e72df72889baf7be3dd74db5ada5ff9a6c9cd4ebb9535c6136f2a09a9ed8c8d314d2d513abef268599b1182933a44b78784998ddf63c734ca4c9e0d72a64150b725093181d976224987c9163b404c1c186e80ca5fcf2cb5d312f5ec0b6fde976af06d8794b933db4f6625b88055c0bd2d3b04762a09658fe1c6494b0a3a8094da573f9bbe4d92b16a7db8e49546bc01e164a810f98fac252f5f61036d28f1adfc56494342ba646149f7bdc126fa4eab1a60a5126cc19db6b693214e88c85496e45b796ba4a5f0e9aa3524a5ee69eb2920e261fc6648e4a83662b24611d88651d227f2e879a090fab3d9003485ae5f35b8241c37dc9c892057dd035448fe6f919cf947d0ffa025823d7403e9f391e2ffc9b7b88ed2f73f5e74746f5ea53e23923704b6b51c078ffe6208dbeaf9edc046bcc97b830234d1c83345919de99cab248caa2385b0d46327af9723a307f10c7e2917b51c8fd5a8b955439b0f45a80b061cea2c2b4f11b41158b1ace5628a8042f94d3451d7a3fd2e227d687fbffd136096f8400896af0fbc364492c94150422380c0559c1113593717f488555f714ca4407f8a1d4a21f29fcd1a8d0f0a12903b4873f8f834af437d08f5399a1ad242084350cde169d2fa8629825475c42f1facc08f2167994773450ab1a1d403e8513390104c4266ceb391e2121ff8829b10884b6639f483fcb49eda241db8535fdf20dc572759250657566e7ba82e5f63dab541501eda6582096a0682d2d0429840af5281cefee729040c49c24e342050db8c54fd01fb414399080b7cf9f25c4038fd96a7c200b08d40d08ffcc90177107fa06963bbd3fad43ae0bf9fc5287e2850fd9d727a4d87e88cd2d7203f216ee6a3a9f7f3ac8196cfb6dea550dc7d70fbef5f43e957fb94f19f393fedfb70f93df985e5e7c58f6974da3e09769c4c59ef3382a9a70f70da1e0a347b40be0ddc33d7d54034819ead23b77be4f4dce52eeec7a2853369fd3cf1185f6e21e6702cce6d0f2abc5308d6790fb6f04393c64c41f7931e20d5a1ebb0f07a439b9f877f6ea14a7e3bd857afc281dda9c6c6c18ee48621cddc76dded7900c3b4bd37a50e9d945761225cec162257d5275c4c1edf3c3abf37e6e799d4e06b3a8b4e9e385e720474ab683fb473a32855b1461d07aa968078e7b08e5ca0c7391e13620b39a5bc3a3d91cc1433b18f0e57d3d41b5672782d94dbd3918dce5af99c7ad0d1d624e3499417700715e4e1b694388be7bcaa39c34538a1764e1159456c987044438546637fedd1c6d59bedcb923d9cdee13f70d4c6f2a0e8a0373771bd604579ba73917b198dcac96ceef06e0fafdd5c836e488e197e1b609c46ea04da779bd2f146cf5282f50f36573ff7ee81b19f54b7154d8424fd75d66bda782c3aa35c9e2f90369ad3444feb78d60cb42f8d46abfa07ce4b353c7238cc11a8c897e1b6cd3d6ca27dd869a4a1c6a1634aeee098421a45c4fee8acd1a09305d9a68897cab5f9342156bbb8319fef6fa646ccf6a1008656676e31c9bf43393ac9e50219b81f97ced0cd334267e5a6652c1bd2663305effe99119713efd9bd8cafc2b5668865372d1dd3f327821284f3992a55517840c8c4cbffcb6641b7480f3a31ea4065a7898e362b84e50c68d2589e1262ff9878b07315c4dff58c189c67564a5cc455391496661e3999446c30ce4a3ca4b1855634edf60c21d07ba15a60c778601633040356360e180e56c4cb40bfe4928ee945fab3565b2b2fb20fb7ff397c741da1b28bdabdaa21e65e8ed12bf5a2f23d97d964978024b02f94bb72e0fd64c5d724c370dd2e9592f5e979738ff67c074b939a6a52f85c55a7088fa2e073c6170e96f1d220e10cb7002c98d445b38e21f84b2d78d5ff61216aa9cfb03c4b4c673d2a965a1bfdf87a72cea600db2a16636014fde8b28c7d4823a58fefb0d9182c5bdac9292961c1b8d0b54b05249e9f3257e1d9d68b82bcd466d5ac15d4cf80d1ecae17daa41f856c49ac8d962b3ea334b6e958d7c0d6510abdd305e23455a73e57a8a2aaff1588d01546214f4900a9a24bfb0605489c4f3f112a21311113214febf627620a7672e59770536c2f0c812299262956c714b756625c1ca52bd853e68524e7d0e0ae2903861baf5946fe669e50ca2f04ac09da5130af6330028749bd8eba14286f93787ca0b48671d765012c6748e127e5a40130593e0f1f8fe509e788c35d744ef4c2a8c9b27569ec791b13996db3e1b49c3c5cd700a4dd6a4649a326c78c5e2e81351e2dd13dc99fff91bec84cb86c0ad4a26386cf635d930a518d0ebc97c361c77fc4b9a19fc76725a940bfec592c2b9dbd7bc95869798ff84a7bae98aff251a07eab15127b1be1024893499b4c264495d2a3ceea248ac2a503e123377b3b250910c6d9937e483e8d44e7023fb711c88111ebcd6a9ecc8ecf0f3514e471fd80a9ea236c137e0b591a41d1c140c8c9180d14dc46010ae675022dca9f589a115c66ddf62c8a53c31c35844e2262f2d8224d34ae31a1114aac5c33c8815d6c0f3c43c32a39f7c21bdb3d269810cce8e8959485d7bc6796042a4175a78e212e278bd311085215b25ec839974b521c4184ede2d3a209e9003503103d5431cd84815b004ba4a4065ae23b13200eed6106c8ff5818088287f1c5fca4483f46586c4911f7f3fcc6508fada95af6407cdd93cd5083e26ed0a68d1eef876c2528f65cbd45ec07a9e9cee4fa3d076c4a7c51e5fc4665168f1de8ffb110785f7bc41043be7d67794e1dcff6e047c0ed600ef86e4762030e2b763ac82bdb70d1d401efebd78e8e13b6262473e0bcdbce439a86cbe8291cb03ce5c2e0e462165829871a1203e51438889967f7b1c2050b8c6b8dfe2a0f3fa86f615b96bd43768b21dbfd1b905a9a9990db62dc4b2246d216f6f1d83648b7249331b005aad7120d6e2c96e1cc6ae15c4f17c3528a8bff951a705112eb90d2626968afc68a122bbfa6340887324f319e03dec1290cde1bd420446660c338c7e32e852bccdb195021595e78c960c5fcbdc64203e4643831c80b9f8f518bffb7ab948c4df849713461df9462fcc30a7b219967182fcc6f8190c05dfa0ae685f9ec60b5bc2f874668d30179f94568d70bbdc274dda45d5dd3b9abc2e66c8ca27e170f534e2d30b75a0d516905b1cbde626e2d46397970c167f09742e20b2d7ad02fac58db85070022c2598b187615eeb6e5dd40ae55074bfa4569a29906f22b04e6ac489155e5bc009e0a9d21d11e945458abf4b9029e423a299b14cdf81f0810a54eef3675852170ca43be28c34fcc6d6143d8c1eb338a0cb7e978b84fd54c0d77427a26b60c8a13ad17da70809c47cc0f6b84d936a9d17226817695c78131c9b6d312097c3d874ba04b5168bdfc0256071a0a1b128c16f174d8933fa49a948490f46d944e243f5cb5af211fb8a814bf08ebb3150a2046cd0556580231e38086c9116af63659c08a367f63258448aa49aeba21fd03cb7fb10da5a29d69885b18f9b0e04248250b0e220dbc030bb91049b67491f0812c62be088400587092f21fba6d6924a0fb90b2ef4907ca6f98e9043dc2caf62701e990ba4f4e0f2858710270782154cbfdc3b7ff1313f21d779b139fc0e979e525cc8739b7532978393cfa1839c1c561be3d600e06dcea43e86f155b7ba1436f9e6075961b348e438980d76144f99306a8f085d6a034b6b5596841a12f25ff0f0ce54498e0e866087c8b5bc32736867bfc18f148658b70c546ddc43e06181b8b6090302fff8a4f617cf90802410bc3902f91705cfabd8b3b42dec7b17a3c16adcadad560b32aba8411058738bb60082ba8db64ed6158bf7a00ca0aa1c05b73f853ec23deb84296520c607a146a16f98d30a10ce5df6e04f6486ab21827214b8d7e61348291073d097fd5c443904adcb4be66024dd5c0c95612262e0d39a08eed6a282704654aeb928c229952934da11042617b77085dd10c8c0841cc753990020552f706c40fe2115728b07ccc515ea983d4408db5301e10f2f17fa0ebfeff22e2073bb2d1db8838bb6a37c501bcc9d62e5a0d9dc20ed1406aa9a5350c8343299e5e0419882f0fd160c7b87d286906197bacf2402fa9987a5241743a84250a0b59416230c058856f11f382b20668785014ff09435120a36eee223304f72c31efb82697049dac412ba525aa660914907624a0465fb8135b0220d734accc107583cf0e407f2264171b03d4c4f07e781d83b31aca00e309de636606cfb066bfb0343889113f018f9c4976cc0beba0e4c1605ad2f083ed02b24673fdb8146fa84870409a68d0e4b4048aa2479ca0220feaa02780fe55eb3888076162a56e603680a46068018fb143a9180b5ae85c6ec051c21ebc84024567242c100fe5e5139c006d045c4e8802d6cb21fe20122b902411006d05e2bf180245776cd1400915e87c1400000000001 >>> (45*l))%35184372088832
private def y20(l:ℕ):ℕ:=(0x80000000000aa6b4f1392faa2bd059ad6a9ec2eb0deaa9ac6a4dedba96c83662a9a92c7a2fbb6a8ec4ee156da8ac01b26c3a86b92db255a82b0294565a7ea5117816a7a97e9eca7a7688b650bfa72777a5ca2a6e6439d27fa6a4ef87fd9a6637ba3b3da621e82e696a5e03566d92a59e638c5b9a55c72dee96a51a639f19fa4d8360e204a495ea6dc64a4538100709a410fa09188a3ce55cb499a38b948b282a348b68d60ca305bc1733fa2c2a56e6d5a27f72d961aa23c249eef6a1f8bb06781a1b53657e51a17196dba06a12ddcda930a0ea089e210a0a61a70308a062129b180a01df169a9c9fd9b7272a79f95641f5119f50f89e4479f0c74f09639ec7d9634529e832643b4f9e3e5bdfb259df97a856b69db482836d49d6f7428a429d2a4fc45759ce515a629a9c9fc61e0e09c5a617c50a9c14e8118be9bcf5a2ea829b89b824d909b4402459c89afe38e2b6b9ab85c4e2cf9a726cda47a9a2c6ad98bb99e6569eb9a99a0307ccad9959f8c6eec9913afd085f98cd55ed2479886eb70878984070ae9c397f9e5fb73a97b34bab44a976ca2126b09725e9855fe96df2258ba396984ce12ac965169737ae960a786485e95c37a093c6957c6eb69ba953556c1b0294ee327f8cf94a702454ed945fc66815d94187f3d03093d12d193899389d051d2a9342693be9a92faf82c8a092b37d78b77926bf97566a92246c777b391dcd6d3c57919538defff914d92edcdf9105e554b6090be306822e9076747c5ed902eb1e59268fe6e8f7bfa8f9f1a06c3d8f5745665248f0f6b69f0a8ec78c64f808e7fa8aa90d8e37c08db128defd4611858da7e4775008d5ff122a7e8d17fab53358cd00180c988c8805d6fff8c4008092b78bf808685b78bb0074559b8b6804f0a948b2001ba8078ad7fdf2cc08a8ff9e92918a47f5ece5089fff24cfd189b7ef58185896fed5c8af8927eca850688dfed890bf8897f04c06e884ff53e2d18807fcac0df87c006e1d838778142b59f873024d3ff186e83926cfc86a0516e6e486586df515586108f0499085c8b4e661b8580dfe36e18539104450284f146512d184a98251b988461c48d3b6841a0d4a87383d25ccffed838ab3639208343114ab9b82fb76ca7ad82b3e42763d826c59a58be8224d7888fd81dd5e1395e8195ed8947a814e862bd508107283cf2180bfd3fdd5a807889af395803149915857fea13e3f007fa2e8e63d17f5bc8d6fd47f14b3f46c57ecdaa7c4647e86acabc407e3fbabf9d27df8d4f405c7db1fb84af97d6b2eacc767d246ea6f797cddbbad6537c9715f9b017c507dc4f4a7c09f347c877bc376ba3bd7b7d0853da67b36a84ba877af056d82477aaa142f4787a63e08682e7a1dbc12c1f79d7a70869c7991a19b584794babfee4d7905c665dfd78bff10293b787a2c06c37783477a3abc77eed40a02f77a94169f977763bff337c771e4fd4e2176d8f13d9587693a45b69e764e695bf137609406c38575c429b8c75757f256da0b753a33b642974f554bda7a74b088ae455746bcfb20e9742729f272b73e297985dc739e18cc3a67359adb5ef77315567ce4172d11347fc3728ce43d9c77248c983a837204c33f83771c0d196126717cf4abbad71392ca463e70f579a376470b1dbcbde3706e53400a9702ae021eee6fe782930176fa43ab43f06f6108a62906f1dec88c716edae67ba766e97f69de076e551d0e0f56e1259ea5af6dcfad507236d8d175d8f56d4a982e7626d082fdf75b6cc5de8c6976c83a450b996c4181475a86bff758acfe6bbd81352b46b7ba4600e46b39df24a9b6af8319bc096ab69bdda5c6a751e023fe6a33b82108169f26a510b769b134a8eae6970173edd9692f1228b0668ee257bc6868ad514d1b9686c95b142c682bf2bc68867eb688253a67aaf71664c676a9e8b98b672a5ef487c66ea386367c66aa2aea0ba666a3699e5e662a5b8406a65ea99b920365aaf149842656b624525e652becbb9c264ec90bc20064ad4e558ef646e25966b8642f168cdcd63f02146b1963b145d15ec6372843a01e6333dc8d60962f54ed7eac62b6db25ba162788182930623a41f9e6b61fc1c96d2661be116420e6180206c4ad614249b978461048d5580c60c6eb49ec76089639ff4d604bf660855600ea3943c25fd16b436ac5f944d761775f574a33fdb5f1a61848e05edd936ef075ea0dffa0355e64472c5e45e27c90c5085deb659fe3e5daf1cecdba5d72eef8b6a5d36dbc8af45cfae361bc65cbf05c89215c834301a235c479b111d85c0c0dfaf465bd09bc2d625b95446c3425b5a07fa4055b1ee66fef75ae3dfcff875aa8f41cd665a6e2358c7d5a336d85d1559f8d2a5bc159be52ba17e5983edc43b55949a3c544f590f74be1ad58d560af6d2589b6799b415861897d3365827c659f9057ee1e2fde757b490fe892577b1ec56bb5741c783c6357088b38a5d56cf69e2e7a5696638136b565d78120ea5624a793bbb55ebf2045a855b35761da2557ad7a9faa554272da502550a28f041c54d1f9e90a55499e5c1b985461ec7733d542a0e0633c53f24a6b49c53baa1a2dd5538313a92d2534ba07a4fa5314481234252dd0a6ca2152a5e7853b7526edf577b95237f1deb8352011f1622e51ca66f8c7f5193c981904515d46ab4125126de707cd50f090cbc3b50ba5db77365084452dc8d504e4728dfb501863a2b2d4fe29a951de4facebf9dc74f7757ca8b24f41de00a7b4f0c7e959234ed739828ca4ea20ec0bc14e6cfe492874e380814bd84e032c1c4b34dce6a5885a4d99c2c20624d6535514b44d30c1feb934cfc68c29aa4cc8299520a4c94046e6334c5ff9466224c2c08150454bf830d219a4bc4737559e4b90cff66684b5d464cc984b29d66ff6f4af680574da4ac343fa15c4a90214f8304a5d184eb424a2a28eeb3c49f7532677c49c496ece2f4991f438c40495f6b00d79492cfb3bc6e48faa4e028e48c867e48284896443f476486439e6d92483248d1890480070f596e47ceb24932b479d0cc27c1476b805782f473a0cfe47c4708b2acbb646d77158c0546a648f82a946753980bf0464442e835a4613652437945e2a02a61945b1f3f04254581606b5c34550e59124b4520835705044f039b25a744c00898761448feffe9df445fefda0c54430081ff08440038c56f643d081bfa2c43a0e3039aa43715c865c94341ee3ce444312981c24642e35a1905942b434286804285263f2204256305202542275255ced41f88c3f44b41c9de03199419b4795fba416cc8ec90c413e61fb77f411012b748d40e1db1493f40b3bb07e364085b285baa4057c1829694029e7f2ee03ffc25cb3233fce7affcdb3fa0e7852683f736b4f9c63f4606538a33f18b8854603eeb81d92053ebe624365d3e9159b85de3e64682c4bd3e378d936f03e0ac9e20263dde1d0c3d43db187065363d8507c474b3d589f3acde3d2c4d5d8833d001220ca43cd3ed78b763ca7df597073c7be7b71383c500685bc33c243bb98393bf887468113bcce920c963ba1613c7003b75ef8d8643b4a94081bd3b1f4ea03ec3af41f49fc73ac905f96013a9e02a27443a7315394283a483db1d3a3a1d7c002f839f2d0185d639c839ee63f399db97649b39734ea41493948f96bcae391eb9c172338f48f9910c38ca7ae6ac738a07b9e4be387691b3f5e384cbd1bb183822fdc987037f953b17e837cfbec7a1c37a63efffaf377cd44e95237537ea77cf372a3dfebf7370112486c036d7fb7892436aef98343e36860c5c944365d33f897f3634704b656360bc14914c35e326e5c0735baa11584735922fcc7ed3569d2fecff35418aa09a3351956a602734f137032fb34c92bac4b834a1349581c347951b3014345182f8fb33429c85ba36340221cf30d33da8f47dcf33b310b9e42338ba61986033644f5b055333d0c72a773315dd54b5332eec1f57af32c7ba4947d32a0c6446e83279e5db45332531902257322c5fad6ca3205b9d17b231df2762b5731b8a85583b31923c9e51a316be4318ea31459f03ae8311f6d0928430f94e3677430d342801aa30ad49da9613087643a70930619194360303bd1dc75d30162507c3e2ff08b0ab8b2fcb03d9f092fa58f6a0c72f802dafb142f5ade9f8932f35a22e4202f1078508e52eeb60fb25a2ec65c22c362ea169bc2842e7c89bc1932e57bc175fe2e3300c2cad2e0e57b32d32de9c0dd5f22dc53c363d62da0c9b2a992d7c69478a72d581ae9cb42d33de8e5c92d0fb42a33d2ceb9bb24b52cc7951ba2a2ca3a05b3e32c7fbd662762c5bec316d52c382cb22352c147edd62a2bf0e2a84982bcd5807fb12ba9def1a002b86775a6642b6321378102b3fdc7e2862b1ca9239a32af9871d19c2ad6765fef42ab376e168a2a908896d8f2a6dab759902a4adf7306a2a2824848572a057a9f7e629e2e1b960129c059c79e1299de2bfb22297b7c971b1295927435d82936e2ba0382914aef09ce28f28bdcbe828d0797403628ae77ac0c3288c867a7ec286aa5d506d2848d5b155d2827160522a280566c62a127e3c7ea2e627c23966f7d27a0bb3253d277f4d42162275def8c17b273ca206377271b64a65a026fa376269d26d91a3056d26b80d0617126970fd9a61267622a1054265545523bb263477e35672613ba4a68125f30c7d89125d26e72d8025b1e02078b2591617c9542570f27d5d32550931906325304345cb7251002f9ee224efd22bb5524cfb0d16da24af9ee169e248f9c52023246fa919954244fc52e86b242ff08740e24102b1a33323f074ddd3723d0cdc89d123b135d11122391acedb70237233151b22352c83dd0c23336c5e70423141f6d97f22f4e161ec222d5b23217022b691d4c8422978040b5d22787d6c9b22259894f399223aa3df585221bcd13c4521fd04e350521de4b44d5321bfa02f31221a1039948a2182757a0552163f5c85782145847b3472127218997d2108ccea82920ea8694fbd20cc4e8010420ae24a2d2a209008f45b22071fb6bc7a2053fc003c020360aa8e222018275ce8e1ffa52138591fdc8ac3f311fbed16571b1fa125ef47d1f838858c151f65f8992ff1f4876a7eb31f2b027c4fe1f0d9c0dc0f1ef04353a6b1ed2f8456f81eb5bada8ee1e988b0a7ea1e7b68ccbdc1e5e5418d0e1e414ce642a1e24532ca2f1e0766e38791dea88028bb1dcdb6815071db0f2577c21d943b7cbb01d7791e8bec1d5af5933eb1d3e6673f791d21e482abe1d056fb72391ce908092c11cccad709891cb05fe541a1c941f5f0571c77ebd5c761c5bc54170d1c3fab99f011c239ed73991c079ef14681bebabe01651bcfc59bad31bb3ec1c1541b981f595d81b7c5f4b9b31b60abeae851b45052f6481b296b1134c1b0ddd888391af25c8d8081ad6e8186101abb80215f41aa024a0bb71a84d58eba71a6992e3a6e1a4e5c97d0a1a3332a38cd1a1814ff36019fd03a32b919e1fe87d2d19c705a595c19ac18f4e431991386e32a19766409fb2195b9bc0bd11940df8afc819262f61437190b8b3c20718f0f31427818d666e1f1e18bbe69e1db18a172414ed188709c42d6186cad1f67618525c4baf718381741bda181dddfa4f01803b06e25717e98e9608717cf786ac3e17b56de5295179b6efe0ed17817bae4fd176793eecc9174db7b86a81733e70413e171a21cab81170068054b616e6b9acc6c16cd16ba28916b37f2673f1699f2eab0d168071ffec01666fc5f378164d9201aa1163432e05f0161adef476d1601963717015e858a169815cf262c9d515b5fed1e64159ce28a7ca1583d14f9e3156acb1a8cd1551cfe48fa1538dfa6f20151ffa5b04915071ffa1c614ee507d93514d58bdec8014bcd2171da14a4231ffc5148b7ef2d071472e5890b7145a56dc2371441d2e59291429599ed891410eb0179013f88706fc313e02da8ef713c7dee0e4313af9aa8709139760f92f8137f31ccc0013670d1cc62134ef2e2ea21336e318d8c131eddb84381306e2bae0312eef21a68f12d70bd09cb12bf2fd73e912a75e28165128f96bcf001277d98f9bf12602699ef512487dd5c341230df3cf5812194ac96821201c07501511ea4039ac211d2ca1157711bb5df5f6d11a3fbe181f118ca3cdf4b117555b54f7115e119196b1146d75cd39112fa71112f111880a86611101641ce2d10ea5168a2b10d34885c3c10bc496e68410a5541cb69108e688ad94107786b2fef1060ae8f5a81049e01a22e10331b4d934101c6023eaf1005ae976d00fef06a26120fd8683f12d0fc1d367d160fab4816f0d0f94c646c860f7e4df1b430f67df1213b0f5179a24ae0f3b1d9cc130f24cafbe290f0e81ba1ed0ef841d1e960ee20b3dba00ecbddf80c40eb5b9fb5fc0e9f9f4237d0e898dc71be0e7385849710e5d867538b0e47909393a0e31a3da3ec0e1bc043d4d0e05e5caf4a0df0146a4040dda4c1c5e30dc48cdbf850daed6a3bc90d99296e5ca0d8385368dd0d6de9f70970d5857aa8c60d42ce4bd730d2d4dd5aea0d17d642da80d02678e26e0ced01b26340cd7a4aa62e0cc25070fcc0cad05010b60c97c2556d20c82886903f0c6d5736b540c582eb96a70c430eec1020c2df7c996e0c18e94cf270c03e3711ac0beee6310ab0bd9f187c140bc505704090bb021e58e70b9b46e2b450b867462bf00b71aa60bf20b5ce8d7c840b482fc2f200b337f1d5750b1ed6e21650b0a370c5100af59f972ca0ae1107dd1b0acc89bb6c90ab80b4b2cb0aa395284510a8f274dec20a7ac1b75b70a66645fd050a520f428b30a3dc25acfe0a297da3e5a0a1541191710a010cb5b2109ece07507c09d8bc526cd09c4a04938e09b08c54c70099c807075c09887c97a6c097480c5bef09608cf6266094ca1244890938bd4b9430924e1677ae09110d7372008fd416af1b08e97d4975808d5c10a7c008c20ca987208ae60221bd089abb6fc2408871e8e05c0873897874a085ffc2aa08084c76a01e30838f8d4855082582c370d081214687ea07feadbf4fe07eb4ec388c07d7f770d0607c4a7c2d0e07b15fb537a079e1f43b51078ae669fc60777b523c3e07648b6cc5007516940bc5073e4e9b68c072b3b788d107182fd3ee407052ba954a06f22ef48b906df39b161206cc4bdba6506b9656f2f406a68667d2d0693aec16af0680de77d43066e1586ee6065b53ea9be0648999ec240635e69f49906233ae81cf061096752a605fdf94262b05eb634bb9705d8d48d25205c64d029ef05b3cca822e05a15379aff058ee17347c057c7690eeb056a12ceabc0557b6288920545609a93705331220da10520cab76f5050e8a5a67f04fc5105dbb04ea1eb5e4f04d7f366a0804c5cf142e404b3b1bab0c04a19b564cd048f8be32a7047d835d73e046b81c15650459870b01a04479336a7e0435a6407e50423c024bc60411e0df9c60400086d5b303ee36ca38503dc6bf275903caa7e257b03b8ea9625f03a7340a29e0395843aaff0383db24070037238c280503609d12701034f08102c8033d79b80eb032bf206722031a70f7b4d0308f68837202f782b45c502e6157889902d4aed127102c34eba9f102b1f5315e602a0a231d46028f55b872f027e0fc1ae3026cd049fcc025b974dd7a024a64c9ba6023938ba22d0228131b9110216f3ea8810205db238c801f4c8c326301e3bcc5dec01d2b72842501c1b7e6df501b0befe46e019fcc6b0be018ee029c42017dfa37075016d1a8f6fa015c412f99b014b6e14245013aa139b060129da9ce1701191a3a5d20108600ecb700f7ac16d6800e6fe4f2af00d656b477800c5b5436d000b519f8bef00a484d12290093f5c94fb00836cde0060072ea0bf0700626d4fde80051f6a68b10041860cb8e00311b7f2cd0020b6faae20010587c06055555555555 >>> (44*l))%17592186044416
private def u8q(D s p t k:ℕ):Prop:=
 0<D∧s≤p∧p≤D∧0<t∧12*t≤10*D ∧
 5*t^2<4*D*t ∧
 4*t*(D^2-s^2)≤3*D*(4*D*t-5*t^2) ∧
 8900*(D-p)^2+5000*p*(D-p)+2000*(p^2-s^2)≤(D-s)*k*D ∧
 35600*t*(D-s)^2≤(4*D*t-5*t^2)*(D-s)*k ∧
 35600*t*(D-p)^2+1000*(10*D-12*t)*(p^2-s^2)≤(4*D*t-5*t^2)*(D-s)*k
private instance (D s p t k:ℕ):Decidable (u8q D s p t k):=by
 unfold u8q
 infer_instance
private theorem u8r{D s p t k:ℕ}(h:u8q D s p t k):
  kud ((s:ℚ)/D) ((1-(s:ℚ)/D)*(k/1000)):=by
 obtain⟨hD,hs,hp,ht,h₁,h₂,h₃,h₄,h₅,h₆⟩:=h
 have hn:0<(D:ℚ):=by exact_mod_cast hD
 have hq:0<(t:ℚ):=by exact_mod_cast ht
 have ht':=Nat.cast_le (α:=ℚ) |>.mpr h₁
 have hh:=Nat.cast_lt (α:=ℚ) |>.mpr h₂
 have h0:=Nat.cast_le (α:=ℚ) |>.mpr h₃
 have h1:=Nat.cast_le (α:=ℚ) |>.mpr h₄
 have h2:=Nat.cast_le (α:=ℚ) |>.mpr h₅
 have h3:=Nat.cast_le (α:=ℚ) |>.mpr h₆
 have hsd:=hs.trans hp
 have hsq:=Nat.pow_le_pow_left hs 2
 have hsq':=Nat.pow_le_pow_left hsd 2
 push_cast [Nat.cast_sub hs,Nat.cast_sub hp,Nat.cast_sub hsd,Nat.cast_sub hsq,
  Nat.cast_sub hsq',Nat.cast_sub h₁,Nat.cast_sub h₂.le] at ht' hh h0 h1 h2 h3
 refine⟨(p:ℚ)/D,(t:ℚ)/D,?_,?_,by positivity,?_,?_,?_,?_,?_,?_⟩
 · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) hn.le
 · exact(div_le_one hn).mpr (Nat.cast_le.mpr hp)
 · field_simp
   linarith only[ht']
 · unfold kuT
   field_simp
   linarith only[hh]
 · unfold kuT
   field_simp
   apply le_of_mul_le_mul_left _ hq
   linarith only[h0]
 · field_simp
   linarith only[h1]
 · unfold kuM kuT
   field_simp
   linarith only[h2]
 · unfold kuM kuT
   field_simp
   linarith only[h3]
private def u8t:ℕ→Bool
 | 0=>true
 | i+1=>
  let j:=i+1
  decide (u8q 17592186044416 (j*17179869184) (x20 j) (y20 j) (aiZ j)) &&
   u8t i
private theorem u8s:u8t 1024=true:=by decide+kernel
private theorem u8u{l m:ℕ}(hm:u8t m=true)(hl:0<l)(hu:l≤ m):
  u8q 17592186044416 (l*17179869184) (x20 l) (y20 l) (aiZ l):=by
 induction m with
 | zero=>omega
 | succ i ih=>
  rw[u8t,Bool.and_eq_true] at hm
  rcases Nat.eq_or_lt_of_le hu with rfl|ht
  · exact of_decide_eq_true hm.1
  exact ih hm.2 (by omega)
theorem u8v{l:ℕ}(hl:0<l)(hu:l≤1024):
  kud (l/1024) ((1-(l:ℚ)/1024)*(aiZ l/1000)):=by
 have h:=u8r (u8u u8s hl hu)
 push_cast at h
 rw[show(l:ℚ)*17179869184/17592186044416=l/1024 by ring] at h
 exact h
theorem aiY{d e b z N u:ℚ}{l:ℕ}(hu:u≤17/250)(hl:0<l)
  (ht:l≤1024)
  (h:d*e*((1-(l:ℚ)/1024)*(aiZ l/1000))+3*b*(d+e)<N*b^2):
  aiR d e b (l/1024) z N u:=by
 have h':(l:ℚ)≤1024:=by exact_mod_cast ht
 exact Or.inr ⟨hu,by positivity,by linarith,Or.inr ⟨_,u8v hl ht,h⟩⟩
end aiS.aiU
end
end
section
namespace ahk.Geo.ahm.ahl.ahj
open aiS (aiR)
open aiS.aiU (aiZ aiY)
private def charge(l:ℕ):ℕ:=if l=0 then 8900 else aiZ l
private def ai4(l:ℕ):Prop:=
 (1024-l)*charge l*4398046511104≤1024000*(aif l)^2
private instance (l:ℕ):Decidable (ai4 l):=by
 unfold ai4
 infer_instance
private def ai3:ℕ→Bool
 | 0=>true
 | n+1=>ai3 n && decide (ai4 n)
private theorem aiV:ai3 1025=true:=by decide+kernel
private theorem aiX{n l:ℕ}(hn:ai3 n=true)(hl:l<n):
  ai4 l:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  simp only[ai3,Bool.and_eq_true,decide_eq_true_eq] at hn
  by_cases h:l=n
  · simpa only[h] using hn.2
  · exact ih hn.1 (by omega)
private theorem aiW{l:ℕ}(hl:l≤1024):
  (1-(l:ℚ)/1024)*(charge l/1000)≤ahu l^2:=by
 have test:=aiX aiV (by omega:l<1025)
 unfold ai4 at test
 have t:(((1024-l)*charge l*4398046511104:ℕ):ℚ) ≤
   (1024000*(aif l)^2:ℕ):=by exact_mod_cast test
 push_cast [Nat.cast_sub hl] at t
 unfold ahu
 norm_num at t ⊢
 linarith only[t]
private theorem ai0{v a b:ℚ}(ha:0≤a)(hb:0≤b)(h:a+b<v):
  a^2+b*v<v^2:=by
 have hv:0<v:=lt_of_le_of_lt (add_nonneg ha hb) h
 have hv':0≤v-a:=by linarith only[h,hb]
 nlinarith only[mul_pos hv (sub_pos.mpr h),mul_nonneg ha hv']
private theorem ai1{l D T d e m p M:ℕ}{mu rho δ V:ℚ}
  (hp:0<p)(hM:0<M)(hd:d≤D)(he:e≤p*T)(hdp:d<p)
  (hV:(D:ℚ)*T≤V)(hρV:V≤M*rho^2)
  (hmu:0≤ mu)(hρ:0≤rho)(hq:mu*D*gate≤(17/250)*rho)
  (hδ:3*((T:ℚ)+1)/M≤δ)(hl:l≤1024)
  (hm:rho*ahu l+(if l=0 then δ/3 else δ)< m):
  aiT mu d e m (p*M)
   ((p:ℚ)*(if l=0 then 0 else V*(l:ℚ)^2/1048576+T+1)):=by
 let s:ℚ:=(l:ℚ)/1024
 let u:ℚ:=17/250
 have hM':0<(M:ℚ):=by exact_mod_cast hM
 have hp':0<(p:ℚ):=by exact_mod_cast hp
 have ha:0≤rho*ahu l:=mul_nonneg hρ (ahv _)
 have hδ':3*((T:ℚ)+1)≤δ*M:=(div_le_iff₀ hM').mp hδ
 have hδ₀:0≤δ:=le_trans (by positivity) hδ
 have hs:0≤ s:=by dsimp[s];positivity
 have hs':s≤1:=by
  apply(div_le_iff₀ (by norm_num:(0:ℚ)<1024)).2
  simpa using (Nat.cast_le (α:=ℚ)).mpr hl
 have hunit:0≤1-s^2:=by nlinarith only[hs,hs']
 have hD:(d:ℚ)≤D:=by exact_mod_cast hd
 have hE:(e:ℚ)≤(p:ℚ)*T:=by exact_mod_cast he
 have hdr:(d:ℚ)+1≤p:=by exact_mod_cast hdp
 have hpair:(d:ℚ)*e≤(p:ℚ)*V:=by
  calc
   _≤(D:ℚ)*((p:ℚ)*T):=mul_le_mul hD hE (by positivity) (by positivity)
   _=(p:ℚ)*((D:ℚ)*T):=by ring
   _≤_:=mul_le_mul_of_nonneg_left hV hp'.le
 have hprod:(d:ℚ)*e*((1-s)*(charge l/1000)) ≤
   (p:ℚ)*M*(rho*ahu l)^2:=by
  have hr:(p:ℚ)*V≤(p:ℚ)*M*rho^2:=by
   simpa only[mul_assoc] using mul_le_mul_of_nonneg_left hρV hp'.le
  have hf:0≤(1-s)*(charge l/1000):=mul_nonneg (sub_nonneg.mpr hs') (by positivity)
  calc
   _≤(p:ℚ)*M*rho^2*(1-s)*(charge l/1000):=by
    rw[mul_assoc ((p:ℚ)*M*rho^2)]
    exact mul_le_mul_of_nonneg_right (hpair.trans hr) hf
   _=((p:ℚ)*M*rho^2)*((1-s)*(charge l/1000)):=by ring
   _≤((p:ℚ)*M*rho^2)*ahu l^2:=by
    exact mul_le_mul_of_nonneg_left (aiW hl) (by positivity)
   _=_:=by ring
 have hsmall:mu*((1-s^2)*d)≤u*m:=by
  have hbound:=mul_le_mul_of_nonneg_left (aii hl)
   (show 0≤ mu*D by positivity)
  have hg:=mul_le_mul_of_nonneg_right hq (ahv l)
  have hs₀:rho*ahu l≤(m:ℚ):=by
   have hi:0≤ if l=0 then δ/3 else δ:=by split<;>positivity
   linarith only[hi,hm]
  calc
   _≤ mu*((1-s^2)*D):=by gcongr
   _≤ mu*D*(gate*ahu l):=by
    simpa only[s,mul_comm,mul_assoc,mul_left_comm] using hbound
   _≤_:=by
    dsimp[u]
    linarith only[hg,mul_le_mul_of_nonneg_left hs₀ (by norm_num:(0:ℚ)≤17/250)]
 have hsize:(d:ℚ)+e+1≤(p:ℚ)*(T+1):=by
  linarith only[hdr,hE]
 refine⟨u,s,by norm_num[u],by norm_num[u],hsmall,?_,?_⟩
 · by_cases h:l=0
   · have base:cost u=89/10:=by norm_num[u,cost]
     have hl':s=0:=by norm_num[s,h]
     have t:(d:ℚ)*e*((1-s)*(charge l/1000))=(d:ℚ)*e*(1-s)*(cost u+2*s):=by
      rw[h,hl',base]
      norm_num[charge]
     have hb:(d:ℚ)+e≤(p:ℚ)*M*(δ/3):=by
      have he':=mul_le_mul_of_nonneg_left hδ' hp'.le
      linarith only[he',hsize]
     have hv:=ai0 ha (show 0≤δ/3 by positivity) (by simpa[h] using hm)
     apply Or.inl
     apply Or.inl
     push_cast
     rw[←t]
     nlinarith only[hprod,mul_lt_mul_of_pos_left hv (mul_pos hp' hM'),
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℚ) m)]
   · have hb:3*((d:ℚ)+e)≤(p:ℚ)*M*δ:=by
      have he':=mul_le_mul_of_nonneg_left hδ' hp'.le
      linarith only[he',hsize]
     have hv:=ai0 ha hδ₀ (by simpa only[if_neg h] using hm)
     apply aiY (by norm_num[u]) (Nat.pos_of_ne_zero h) hl
     push_cast
     rw[←show charge l=aiZ l from by simp[charge,h]]
     change (d:ℚ)*e*((1-s)*(charge l/1000))+3*m*(d+e)<(p:ℚ)*M*(m:ℚ)^2
     nlinarith only[hprod,mul_lt_mul_of_pos_left hv (mul_pos hp' hM'),
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℚ) m)]
 · unfold ticket
   by_cases h:l=0
   · simp[s,h]
   have ht:s≠0:=by simp[s,h]
   rw[if_neg ht,if_neg h]
   have hb:=mul_le_mul_of_nonneg_left hpair (sq_nonneg s)
   dsimp[s] at hb ⊢
   linarith only[hb,hsize]
theorem ai2{τ x D T d e m p M:ℕ}{mu rho δ V:ℚ}
  (hp:0<p)(hM:0<M)(hd:d≤D)(he:e≤p*T)(hdp:d<p)
  (hV:(D:ℚ)*T≤V)(hρV:V≤M*rho^2)
  (hmu:0≤ mu)(hρ:0≤rho)(hq:mu*D*gate≤(17/250)*rho)
  (hδ:3*((T:ℚ)+1)/M≤δ)(hd':δ<1)(hτ:0<τ)
  (hm:x/τ+1≤ m):
  aiT mu d e m (p*M) ((p:ℚ)*ahx τ x rho δ (V/1048576) (T+1)):=by
 have hδ₀:0≤δ:=le_trans (by positivity) hδ
 have hV₀:0≤V:=le_trans (by positivity) hV
 have hm':((x/τ+1:ℕ):ℚ)≤ m:=by exact_mod_cast hm
 rcases ahA hτ hρ hδ₀ hd' (area:=V/1048576) (edge:=(T:ℚ)+1)
   (by positivity) (by positivity) with h|⟨l,hl,hl',hlm,ad3⟩
 · have hh:rho*ahu 0+(if (0:ℕ)=0 then δ/3 else δ)< m:=
    h.1.trans_le hm'
   obtain⟨u,s,h₀,h₁,h₂,h₃,h₄⟩:=
    ai1 hp hM hd he hdp hV hρV hmu hρ hq hδ (by decide:(0:ℕ)≤1024) hh
   have h₄':ticket d e s≤0:=by simpa using h₄
   exact⟨u,s,h₀,h₁,h₂,h₃,h₄'.trans (mul_nonneg (by positivity) h.2)⟩
 · have hh:rho*ahu l+(if l=0 then δ/3 else δ)< m:=by
    simpa only[if_neg hl.ne'] using hlm.trans_le hm'
   obtain⟨u,s,h₀,h₁,h₂,h₃,h₄⟩:=
    ai1 hp hM hd he hdp hV hρV hmu hρ hq hδ hl' hh
   have hcost':V*(l:ℚ)^2/1048576+T+1≤ahx τ x rho δ (V/1048576) (T+1):=by
    linarith only[ad3]
   simp only[if_neg hl.ne'] at h₄
   exact⟨u,s,h₀,h₁,h₂,h₃,h₄.trans
    (mul_le_mul_of_nonneg_left hcost' (Nat.cast_nonneg (α:=ℚ) p))⟩
end ahk.Geo.ahm.ahl.ahj
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
open aiq ahj
/-- One point of a rectangular block, with its four interpolation corners. -/
structure Cell where
 i:ℕ
 j:ℕ
 m:ℕ
 n:ℕ
 x:ℕ
 y:ℕ
 hx:x< m
 hy:y<n
 il:i+m≤17605
 cut:14782≤ i∨i+m≤14782
 endc:16350≤ i∨i+m≤16350
namespace Cell
variable(C:Cell)
def row:=C.i+C.x
def col:=C.j+C.y
def I(x:Bool):=d0U C.i C.m x
def J(y:Bool):=d0U C.j C.n y
def avg(A:Corners):=interp C.m C.n C.x C.y A
theorem ib(x:Bool):C.i≤C.I x∧C.I x<C.i+C.m:=by
 have:=C.hx
 unfold I d0U;split<;>omega
theorem jb(y:Bool):C.j≤C.J y∧C.J y<C.j+C.n:=by
 have:=C.hy
 unfold J d0U;split<;>omega
theorem ir:C.I false≤C.I true:=(C.ib _).1
theorem jr:C.J false≤C.J true:=(C.jb _).1
theorem d0r(u:ℚ):C.avg (fun _ _=>u)=u:=by
 simp only[avg,interp,mul_assoc,←mul_sum,←sum_mul,weight_sum,one_mul]
theorem d0O(A B:Corners):
  C.avg (fun x y=>A x y+B x y)=C.avg A+C.avg B:=by
 simp only[avg,interp,mul_add,sum_add_distrib]
theorem d0T(A B:Corners):
  C.avg (fun x y=>A x y-B x y)=C.avg A-C.avg B:=by
 simp only[avg,interp,mul_sub,sum_sub_distrib]
theorem d0S(α:ℚ)(A:Corners):
  C.avg (fun x y=>α*A x y)=α*C.avg A:=by
 simp only[avg,interp,mul_sum]
 apply sum_congr rfl
 intro x _
 apply sum_congr rfl
 intros
 ring
theorem d0P(A:Corners)(α:ℚ):
  C.avg (fun x y=>A x y/α)=C.avg A/α:=by
 simp only[avg,interp,mul_div_assoc',sum_div]
theorem d0Q{A B:Corners}(h:∀x y,A x y≤B x y):
  C.avg A≤C.avg B:=by
 unfold avg interp
 apply sum_le_sum
 intro x _
 apply sum_le_sum
 intro y _
 exact mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (aiq.aiG C.hx x) (aiq.aiG C.hy y))
theorem d0R{A:Corners}(h:∀x y,0≤A x y):0≤C.avg A:=
 (C.d0r 0).symm.le.trans (C.d0Q h)
private theorem mean{m x:ℕ}(hm:x< m)(i:ℕ):
  ∑j:Bool,aiq.weight m x j*(d0U i m j:ℚ)=(i:ℚ)+x:=by
 have hf (j:Bool):d0U i m j=i+(if j then m-1 else 0):=by
  unfold d0U;split<;>omega
 simp only[hf,Nat.cast_add,mul_add,sum_add_distrib,←sum_mul,weight_sum,one_mul]
 rw[bnT hm]
theorem d0M:C.avg (fun x _=> ↑(C.I x))=C.row:=by
 unfold avg interp I row
 simp only[mul_assoc,←sum_mul,←mul_sum,weight_sum,one_mul,Nat.cast_add]
 exact mean C.hx _
theorem d0N:C.avg (fun _ y=> ↑(C.J y))=C.col:=by
 unfold avg interp J col
 simp only[mul_assoc,←sum_mul,←mul_sum,weight_sum,one_mul,Nat.cast_add]
 exact mean C.hy _
theorem d0s(a b c:ℚ):
  C.avg (fun x y=>a-b*C.I x-c*C.J y)=a-b*C.row-c*C.col:=by
 rw[d0T,d0T,d0r,d0S,d0S,d0M,d0N]
private theorem d0V{m x:ℕ}(hm:x< m)(A B:Bool→ℚ)
  (ha:A true≤A false)(hb:B true≤B false):
  (∑i,aiq.weight m x i*A i)*(∑i,aiq.weight m x i*B i) ≤
   ∑i:Bool,aiq.weight m x i*(A i*B i):=by
 have hs:=weight_sum m x
 have hn:=mul_nonneg (mul_nonneg (aiq.aiG hm true) (aiq.aiG hm false))
  (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
 simp only[Fintype.sum_bool] at hs ⊢
 rw[←one_mul (aiq.weight m x true*(A true*B true)+aiq.weight m x false*(A false*B false)),←hs]
 linarith only[hn]
def d0L(A:Corners):Prop:=
 (∀x,A x true≤A x false)∧(∀y,A true y≤A false y)
private theorem d0W{A B:Corners}(ha:d0L A)(hb:d0L B):
  C.avg A*C.avg B≤C.avg (fun x y=>A x y*B x y):=by
 have hm (f:Corners) (hf:d0L f):
   (∑y,aiq.weight C.n C.y y*f true y)≤ ∑y,aiq.weight C.n C.y y*f false y:=
  sum_le_sum fun y _=>mul_le_mul_of_nonneg_left (hf.2 y) (aiq.aiG C.hy y)
 simp only[avg,interp,mul_assoc (aiq.weight C.m C.x _),←mul_sum]
 refine(d0V C.hx (fun x=> ∑y,aiq.weight C.n C.y y*A x y)
  (fun x=> ∑y,aiq.weight C.n C.y y*B x y) (hm A ha) (hm B hb)).trans ?_
 exact sum_le_sum fun x _=>mul_le_mul_of_nonneg_left
  (d0V C.hy (A x) (B x) (ha.1 x) (hb.1 x)) (aiq.aiG C.hx x)
/-- Nonnegative decreasing corner values together with one interpolation estimate. -/
structure d0q(v:ℚ) (A:Corners):Prop where
 pos:0≤v
 nn:∀x y,0≤A x y
 down:d0L A
 bound:v≤C.avg A
variable{C}{v w:ℚ}{A B:Corners}
theorem d0q.add(a:C.d0q v A)(b:C.d0q w B):
  C.d0q (v+w) (fun x y=>A x y+B x y):=by
 refine⟨add_nonneg a.pos b.pos,fun x y=>add_nonneg (a.nn x y) (b.nn x y),
  ⟨fun x=>add_le_add (a.down.1 x) (b.down.1 x),
   fun y=>add_le_add (a.down.2 y) (b.down.2 y)⟩,?_⟩
 rw[d0O]
 exact add_le_add a.bound b.bound
theorem d0q.mul(a:C.d0q v A)(b:C.d0q w B):
  C.d0q (v*w) (fun x y=>A x y*B x y):=
 ⟨mul_nonneg a.pos b.pos,fun x y=>mul_nonneg (a.nn x y) (b.nn x y),
  ⟨fun x=>mul_le_mul (a.down.1 x) (b.down.1 x) (b.nn _ _) (a.nn _ _),
   fun y=>mul_le_mul (a.down.2 y) (b.down.2 y) (b.nn _ _) (a.nn _ _)⟩,
  (mul_le_mul a.bound b.bound b.pos (C.d0R a.nn)).trans (C.d0W a.down b.down)⟩
theorem d0q.scale(a:C.d0q v A)(w:ℚ)(hw:0≤w):
  C.d0q (w*v) (fun x y=>w*A x y):=
 (show C.d0q w (fun _ _=>w) from
  ⟨hw,fun _ _=>hw,⟨fun _=>le_rfl,fun _=>le_rfl⟩,(C.d0r w).symm.le⟩).mul a
theorem d0q.congr(a:C.d0q v A)(hv:v=w)(he:∀x y,A x y=B x y):
  C.d0q w B:=by
 rwa[←hv,show B=A from funext fun x=>funext fun y=>(he x y).symm]
theorem d0q.line(C:Cell)(a b c:ℚ)(hb:0≤b)(hc:0≤c):
  C.d0q (max 0 (a-b*C.row-c*C.col))
   (fun x y=>max 0 (a-b*C.I x-c*C.J y)):=by
 refine⟨le_max_left ..,fun _ _=>le_max_left ..,⟨?_,?_⟩,?_⟩
 · exact fun _=>max_le_max_left _ (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr C.jr) hc) _)
 · exact fun _=>max_le_max_left _ (sub_le_sub_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr C.ir) hb) _) _)
 · refine max_le (C.d0R fun _ _=>le_max_left ..) ?_
   rw[←C.d0s a b c]
   exact C.d0Q fun _ _=>le_max_right ..
end Cell
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
namespace Cell
variable{C:Cell}{z:a5l}{m n i j k r t:ℕ}
def In(C:Cell)(i j:ℕ):Prop:=
 C.i≤ i∧i<C.i+C.m∧C.j≤j∧j<C.j+C.n
theorem inside(C:Cell):C.In C.row C.col:=by
 have:=C.hx;have:=C.hy;unfold In row col;omega
theorem corner(C:Cell)(x y:Bool):C.In (C.I x) (C.J y):=
 ⟨(C.ib x).1,(C.ib x).2,C.jb y⟩
theorem In.hi(h:C.In i j):i<17605:=h.2.1.trans_le C.il
theorem In.band(h:C.In i j):i<14782↔C.i<14782:=by
 have:=C.cut;unfold In at h;omega
theorem In.fin(h:C.In i j):i<16350↔C.i<16350:=by
 have:=C.endc;unfold In at h;omega
theorem d0w(m n:ℕ):((m-n:ℕ):ℚ)=max 0 ((m:ℚ)-n):=by
 rcases le_total n m with h|h
 · rw[Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
 rw[Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h))]
theorem cast_pos(n:ℤ):(n.toNat:ℚ)=max 0 (n:ℚ):=by
 rcases le_total 0 n with h|h
 · rw[max_eq_right (by exact_mod_cast h:(0:ℚ)≤n)]
   exact_mod_cast Int.toNat_of_nonneg h
 rw[Int.toNat_of_nonpos h,Nat.cast_zero,max_eq_left (by exact_mod_cast h:(n:ℚ)≤0)]
def d0p(C:Cell)(f:ℕ→ℕ→ℕ):Prop:=
 C.d0q (f C.row C.col:ℚ) (fun x y=>(f (C.I x) (C.J y):ℚ))
variable{f g:ℕ→ℕ→ℕ}
theorem d0p.sum(a:C.d0p f)(b:C.d0p g):
  C.d0p (fun i j=>f i j+g i j):=by
 unfold d0p at *
 simpa only[Nat.cast_add] using a.add b
theorem d0p.prod(a:C.d0p f)(b:C.d0p g):
  C.d0p (fun i j=>f i j*g i j):=by
 unfold d0p at *
 simpa only[Nat.cast_mul] using a.mul b
theorem d0p.const(C:Cell)(a:ℕ):C.d0p (fun _ _=>a):=
 ⟨Nat.cast_nonneg _,fun _ _=>Nat.cast_nonneg _,⟨fun _=>le_rfl,fun _=>le_rfl⟩,
  (C.d0r _).symm.le⟩
theorem d0p.line(a b c:ℚ)(hb:0≤b)(hc:0≤c)
  (h:∀i j,C.In i j→(f i j:ℚ)=max 0 (a-b*i-c*j)):C.d0p f:=
 (d0q.line C a b c hb hc).congr (h _ _ C.inside).symm
  (fun x y=>(h _ _ (C.corner x y)).symm)
theorem d0p.copy(a:C.d0p f)(h:∀i j,C.In i j→f i j=g i j):C.d0p g:=
 (show C.d0q _ _ from a).congr (congrArg Nat.cast (h _ _ C.inside))
  (fun x y=>congrArg Nat.cast (h _ _ (C.corner x y)))
theorem d0E{C:Cell}(z:a5l)(h:C.In i j):
  (z.d0B i j:ℚ) =
  (if C.i<14782 then (z.u:ℚ) else 0) -
  (if C.i<14782 then (z.a:ℚ) else 0)*i -
  (if C.i<14782 then (z.g:ℚ) else 0)*j:=by
 by_cases h₀:C.i<14782<;>simp[a5l.d0B,h.band,h₀]
theorem d0F{C:Cell}(z:a5l)(h:C.In i j):
  (z.d0D i j:ℚ) =
  (if C.i<14782 then (z.v:ℚ) else 0) -
  (if C.i<14782 then (z.d:ℚ) else 0)*i -
  (if C.i<14782 then (z.h:ℚ) else 0)*j:=by
 by_cases h₀:C.i<14782<;>simp[a5l.d0D,h.band,h₀]
theorem d0t(C:Cell)(z:a5l):
  C.avg (fun x y=>(z.d0B (C.I x) (C.J y):ℚ))=z.d0B C.row C.col:=by
 rw[d0E z C.inside,←d0s]
 congr 1
 exact funext fun x=>funext fun y=>d0E z (C.corner x y)
theorem d0u(C:Cell)(z:a5l):
  C.avg (fun x y=>(z.d0D (C.I x) (C.J y):ℚ))=z.d0D C.row C.col:=by
 rw[d0F z C.inside,←d0s]
 congr 1
 exact funext fun x=>funext fun y=>d0F z (C.corner x y)
theorem d0I(C:Cell)(z:a5l):C.d0p (fun i j=>(z.d0B i j).toNat):=by
 exact d0p.line (if C.i<14782 then z.u else 0)
   (if C.i<14782 then z.a else 0) (if C.i<14782 then z.g else 0)
  (by split<;>positivity) (by split<;>positivity)
  (fun _ _ h=>by rw[cast_pos,d0E z h])
theorem d0K(C:Cell)(z:a5l):C.d0p (fun i j=>(z.d0D i j).toNat):=by
 exact d0p.line (if C.i<14782 then z.v else 0)
   (if C.i<14782 then z.d else 0) (if C.i<14782 then z.h else 0)
  (by split<;>positivity) (by split<;>positivity)
  (fun _ _ h=>by rw[cast_pos,d0F z h])
theorem d0v(C:Cell)(z:a5l):C.d0p (fun i _=>z.B-z.b*i):=by
 refine d0p.line z.B z.b 0 (by positivity) le_rfl fun _ _ _=> ?_
 rw[d0w,Nat.cast_mul,zero_mul,sub_zero]
theorem d0A(C:Cell):C.d0p (fun i j=>28892-i-2*j):=by
 refine d0p.line 28892 1 2 (by norm_num) (by norm_num) fun i j h=> ?_
 have:=h.hi
 rw[d0w,Nat.cast_sub (by omega:i≤28892)]
 norm_num
theorem d0x(C:Cell):C.d0p (fun i j=>28892-i+1-2*j):=by
 refine d0p.line 28893 1 2 (by norm_num) (by norm_num) fun i j h=> ?_
 have:=h.hi
 rw[d0w,Nat.cast_add,Nat.cast_sub (by omega:i≤28892)]
 norm_num
 ring_nf
theorem d0y(C:Cell):C.d0p (fun i _=>2*(88021-5*i)+2-(28892-i)):=by
 refine d0p.line 147152 9 0 (by norm_num) (by norm_num) fun i j h=> ?_
 have:=h.hi
 rw[d0w,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega:5*i≤88021),
   Nat.cast_sub (by omega:i≤28892)]
 norm_num
 ring_nf
theorem d0z(C:Cell)(z:a5l):
  C.d0p (fun i j=>88021-5*i+4*(28892-i)+1-(9+z.e)*j):=by
 refine d0p.line 203590 9 (9+z.e) (by norm_num) (by positivity) fun i j h=> ?_
 have:=h.hi
 rw[d0w,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega:5*i≤88021),
   Nat.cast_mul (m:=4),Nat.cast_sub (by omega:i≤28892)]
 norm_num
 ring_nf
end Cell
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
namespace Cell
variable{C:Cell}{z:a5l}{m n i j k r t:ℕ}
theorem d31(C:Cell)(hz:z.Valid):
  C.d0p (fun i j=>
   (3000000*(((28892-i:ℕ):ℤ)-2*j)-80*z.steps*z.d0D i j).toNat):=by
 have hd:80*(z.steps:ℚ)*z.d≤3000000:=by exact_mod_cast hz.2.2.2.2.2.2.2.1
 have hh:80*(z.steps:ℚ)*z.h≤6000000:=by exact_mod_cast hz.2.2.2.2.2.2.2.2
 let r:ℚ:=if C.i<14782 then 80*(z.steps:ℚ) else 0
 refine d0p.line (3000000*28892-r*z.v) (3000000-r*z.d) (6000000-r*z.h)
  (by unfold r;split<;>linarith)
  (by unfold r;split<;>linarith) ?_
 intro i j h
 have:=h.hi
 rw[cast_pos]
 push_cast
 rw[Nat.cast_sub (by omega:i≤28892),d0F z h]
 unfold r
 split<;>ring_nf
theorem d3Z(C:Cell)(hz:z.Valid):C.d0p z.fixed:=by
 have hR:=((d0p.const C 2).prod (C.d0z z)).sum ((d0p.const C z.e).prod C.d0A)
 have hZ:=C.d0x.prod C.d0y
 have hr:=(d0p.const C 2127239393).prod (C.d0v z)
 have hp:=(hR.prod hr).sum (hZ.prod (d0p.const C (z.b*2127239393+80*z.B)))
 have hW:=(((d0p.const C 3000000).prod C.d0A).sum (C.d31 hz)).sum
  (d0p.const C 24000000)
 have hu:=(d0p.const C 6000000).prod ((C.d0I z).sum (d0p.const C 22))
 have hv:=((d0p.const C z.steps).prod (C.d0K z)).sum (d0p.const C 22)
 exact(hu.prod hp).sum (((hv.prod (d0p.const C z.e)).prod hr).prod hW)
end Cell
lemma d30(a d:ℕ)(hd:0<d):a≤d*((a+(d-1))/d):=by
 have h1:=Nat.mod_add_div (a+(d-1)) d
 have h2:=Nat.mod_lt (a+(d-1)) hd
 omega
def a5l.first(z:a5l)(i j:ℕ):ℚ:=
 (z.fixed i j:ℚ)/(12000000000000*2130706433)+520000000
def a5l.d26(z:a5l)(i j m n x y:ℕ):=
 interp m n x y (fun s r=>(z.fixed (d0U i m s) (d0U j n r):ℚ))/
  (12000000000000*2130706433)+520000000
theorem Cell.d2Y(C:Cell){z:a5l}(hz:z.Valid):
  z.first C.row C.col≤z.d26 C.i C.j C.m C.n C.x C.y:=
 add_le_add_left (div_le_div_of_nonneg_right
  (show(_:ℚ)≤_ from (show C.d0q _ _ from C.d3Z hz).bound)
  (by norm_num)) _
theorem a5l.d2V(z:a5l)(i j m n:ℕ):
  (∑x∈range m,∑y∈range n,z.d26 i j m n x y)≤z.base i j m n:=by
 simp only[d26,sum_add_distrib,←sum_div,one_eq,one,d0U,if_true,
  Bool.false_eq_true,↓reduceIte,sum_const,card_range,nsmul_eq_mul]
 unfold base
 dsimp only
 rw[Nat.cast_add]
 let a:=m*n*(z.fixed i j+z.fixed i (j+n-1)+z.fixed (i+m-1) j+z.fixed (i+m-1) (j+n-1))
 let d:ℕ:=48000000000000*2130706433
 have hh:(a:ℚ)≤(d:ℚ)*↑((a+(d-1))/d):=by
  exact_mod_cast d30 a d (by decide)
 dsimp[d,a] at hh
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh ⊢
 linarith only[hh]
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{e i j k τ t c n p M N i₀:ℕ}{q:baG}{μ:ℚ}
variable{z:Shape (limit q i)}
variable{W F G:ℚ}{L U:ℕ}
def Point(e:ℕ)(q:baG)(i j τ c p M:ℕ)(μ:ℚ)(z:Shape (limit q i))
  (x:ℕ)(cost:ℚ):Prop:=
 ∀k,j≤k→k≤limit q i →
  c*(k-j)+roundUp τ (z.u k)≤x →
  (k<limit q i→x<c*(k+1-j)+roundUp τ (z.u (k+1))) →
  let r:=sizes e q i (if x<roundUp τ (z.u j+z.v j) then k else limit q i) j
  r 1<p∧aiT μ (r 0) (r 1+p*r 2) (x/τ+1) (p*M) cost
lemma aE6{d y m:ℕ}(hp:aiT μ d y m M F)(h:F≤G):aiT μ d y m M G:=by
 obtain⟨u,s,h₀,h₁,h₂,h₃,h₄⟩:=hp
 exact⟨u,s,h₀,h₁,h₂,h₃,h₄.trans h⟩
lemma Point.mono(h:Point e q i j τ c p M μ z n F)(hle:F≤G):
  Point e q i j τ c p M μ z n G:=by
 intro k hj hk hl hu
 obtain⟨h₁,h₂⟩:=h k hj hk hl hu
 exact⟨h₁,aE6 h₂ hle⟩
def rim(τ x:ℕ):ℚ:=if x<τ*400 then 1300000 else 0
def d0Y(L U:ℕ)(tail:Bool)(x:ℕ):Prop:=
 L≤x∧(tail=true∨x<U)
def d0X(e:ℕ)(q:baG)(i j τ c p M:ℕ)(μ:ℚ)(z:Shape (limit q i))
  (L U:ℕ)(tail:Bool)(f:ℚ):Prop:=
 ∃A:ℕ→ℚ,(∀x,0≤A x)∧(∀n, ∑x∈range n,A x≤τ*f) ∧
  ∀x,d0Y L U tail x→ Point e q i j τ c p M μ z x (p*(A x+rim τ x))
lemma d0X.zero(e:ℕ)(q:baG)(i j τ c p M:ℕ)(μ:ℚ)(z:Shape (limit q i))
  (L:ℕ):d0X e q i j τ c p M μ z L L false 0:=by
 exact⟨fun _=>0,fun _=>le_rfl,fun _=>by simp,fun x hx=>
  False.elim (by simp[d0Y] at hx;omega)⟩
lemma d0X.join{H:ℕ}{tail:Bool}
  (a:d0X e q i j τ c p M μ z L H false F)
  (b:d0X e q i j τ c p M μ z H U tail G):
  d0X e q i j τ c p M μ z L U tail (F+G):=by
 obtain⟨A,hA,hF,h₀⟩:=a
 obtain⟨B,hB,hG,h₁⟩:=b
 refine⟨fun x=>A x+B x,fun x=>add_nonneg (hA x) (hB x),?_,?_⟩
 · intro n
   rw[sum_add_distrib,mul_add]
   exact add_le_add (hF n) (hG n)
 rintro x ⟨hx,hy⟩
 rcases lt_or_ge x H with h|h
 · exact(h₀ x ⟨hx,Or.inr h⟩).mono (mul_le_mul_of_nonneg_left
    (add_le_add_left (le_add_of_nonneg_right (hB _)) _) (Nat.cast_nonneg _))
 exact(h₁ x ⟨h,hy⟩).mono (mul_le_mul_of_nonneg_left
  (add_le_add_left (le_add_of_nonneg_left (hA _)) _) (Nat.cast_nonneg _))
lemma d0X.weaken{tail:Bool}
  (a:d0X e q i j τ c p M μ z L U tail F)(h:F≤G):
  d0X e q i j τ c p M μ z L U tail G:=by
 obtain⟨A,hA,hF,h₀⟩:=a
 exact⟨A,hA,fun n=>(hF n).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)),h₀⟩
def Handle(e:ℕ)(q:baG)(i j τ c p M:ℕ)(μ:ℚ)
  (z:Shape (limit q i))(aas:ℚ):Prop:=
 ∃A:ℕ→ℚ,
  (∀x<roundUp τ (z.u j),bfY e q i j≤A x) ∧
  (∀x,roundUp τ (z.u j)≤x →
   ∀k,j≤k→k≤limit q i →
   c*(k-j)+roundUp τ (z.u k)≤x →
   (k<limit q i→x<c*(k+1-j)+roundUp τ (z.u (k+1))) →
   let r:=sizes e q i (if x<roundUp τ (z.u j+z.v j) then k else limit q i) j
   r 1<p∧aiT μ (r 0) (r 1+p*r 2) (x/τ+1) (p*M)
    (A x-if x<roundUp τ (z.u j+z.v j) then d03 e q i k else 0)) ∧
  ∀n, ∑x∈range n,A x≤aas
lemma d04(τ n:ℕ): ∑x∈range n,rim τ x≤(τ:ℚ)*520000000:=by
 unfold rim
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 have h:{x∈range n | x<τ*400}⊆range (τ*400):=
   fun _ hx=>mem_range.mpr (mem_filter.mp hx).2
 have hc:=Nat.cast_le (α:=ℚ) |>.mpr (card_le_card h)
 rw[card_range,Nat.cast_mul] at hc
 norm_num at hc
 linarith only[hc]
lemma d0X.handle{R W:ℚ}
  (h:d0X e q i j τ c p M μ z (roundUp τ (z.u j)) 0 true F)
  (hs:af0 τ c)(hj:j≤limit q i)
  (hR:0≤R)(hr:0<z.u j→ bfY e q i j≤R)
  (hBill:aDc e q i j (z.u j) (z.v j) R+(p:ℚ)*(F+520000000)≤W):
  Handle e q i j τ c p M μ z ((τ:ℚ)*W):=by
 obtain⟨A,hA,hF,h₀⟩:=h
 refine⟨fun x=>d02 e q i τ j x z R+p*(A x+rim τ x),?_,?_,?_⟩
 · intro x hx
   have he:0<z.u j:=by
    by_contra! h
    have:=d05.mp hx
    have hh:=mul_nonpos_of_nonneg_of_nonpos hs.pos.le h
    linarith only[this,hh,Nat.cast_nonneg (α:=ℚ) x]
   refine(hr he).trans (le_add_of_le_of_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (hA x) (by unfold rim;split<;>norm_num))))
   simp[d02,hx,not_le.mpr hx]
 · intro x hx k hjk hk hk₀ hk₁
   obtain⟨hp,hq⟩:=h₀ x ⟨hx,Or.inl rfl⟩ k hjk hk hk₀ hk₁
   refine⟨hp,aE6 hq (le_sub_iff_add_le'.mpr (add_le_add_left ?_ _))⟩
   unfold d02
   simp only[if_neg (not_lt.mpr hx),zero_add,mem_Ico,hx,true_and]
   split
   · unfold d03
     rw[mul_comm (e:ℚ)]
     exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (z.d01 hs hjk hk hk₁) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
   · exact le_rfl
 · intro n
   rw[sum_add_distrib,←mul_sum,sum_add_distrib]
   refine(add_le_add (d00 hs hj hR n)
    (mul_le_mul_of_nonneg_left (add_le_add (hF n) (d04 τ n)) (Nat.cast_nonneg p))).trans ?_
   exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hBill hs.pos.le)
lemma d0Z
  (hs:af0 τ c)(hx:∀j≤limit q i,(j.factorial:Ω)≠0)
  {T:ℕ→ℚ}
  (ht:∀j≤limit q i,Handle e q i j τ c p M μ z (T j)):
  Covers e q i τ c p (p*M) μ T:=by
 unfold Handle at ht
 choose! A ha hb hc using ht
 exact⟨z.round hs,A,⟨hx,ha,fun j k hj hk x hl=>hb j (hj.trans hk) x hl k hj hk⟩,hc⟩
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {e i j k τ t c n p M N i₀:ℕ} {q:baG} {μ:ℚ}
variable {z:Shape (limit q i)}
variable {W F G:ℚ} {L U:ℕ}
open ahj
def Gauge (r:Fin 3→ℕ) (p M:ℕ) (μ ρ V:ℚ):Prop:=
 r 1<p∧r 0<p∧(r 0:ℚ)*(r 2+1)≤V∧(r 0:ℚ)*(r 2+1)≤M*ρ^2 ∧
  μ*r 0*gate≤(17/250)*ρ∧(r 2:ℚ)+2≤1300000∧3*((r 2:ℚ)+2)/M≤1/8
variable {α β ρ V:ℚ} {tail:Bool}
lemma d8u (hτ:0<τ) (hp:0<p) (hM:0<M) (hμ:0≤μ)
  (hρ:0≤ρ) (hρ':ρ≤130) (hV:0≤V)
  (ha:α≤(L:ℚ)/τ) (hb:tail=false→ L≤U∧(U:ℚ)/τ≤β)
  (h:∀x,d0Y L U tail x→ ∀k,j≤k→k≤limit q i →
   c*(k-j)+roundUp τ (z.u k)≤x →
   Gauge (sizes e q i (if x<roundUp τ (z.u j+z.v j) then k else limit q i) j)
    p M μ ρ V):
  d0X e q i j τ c p M μ z L U tail
   (V*(primitive ρ (1/8) α-if tail then 0 else primitive ρ (1/8) β)/1048576):=by
 classical
 refine⟨fun x=>if d0Y L U tail x then V/1048576*ahn τ x ρ (1/8) else 0,
  fun x=> ?_,?_,?_⟩
 · dsimp only;split
   · exact mul_nonneg (by positivity) (aho ..)
   · exact le_rfl
 · intro n
   rw[←sum_filter,←mul_sum]
   let y:=if tail then max n L else U
   have hs:(range n).filter (d0Y L U tail)⊆Ico L y:=by
    intro x hx
    obtain⟨hy,hx₀,hx'⟩:=mem_filter.mp hx
    refine mem_Ico.mpr ⟨hx₀,?_⟩
    cases tail<;>simp[y] at hx' ⊢
    · exact hx'
    · exact Or.inl (mem_range.mp hy)
   have hin: ∑x∈Ico L y,ahn τ x ρ (1/8)≤(τ:ℚ)*
     (primitive ρ (1/8) α-if tail then 0 else primitive ρ (1/8) β):=by
    dsimp[y]
    split
    · rw[sub_zero]
      exact ahq hτ (le_max_right n L) hρ (by norm_num) ha
    · rename_i hb'
      have hu:=hb (by simpa using hb')
      exact ahr hτ hu.1 hρ (by norm_num) ha hu.2
   refine(mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _=>aho ..)).trans hin) (by positivity:0≤V/1048576)).trans ?_
   exact le_of_eq (by ring)
 intro x hx k hj hk h₀ _
 dsimp only
 let r:=sizes e q i (if x<roundUp τ (z.u j+z.v j) then k else limit q i) j
 obtain⟨ha',hd,hV',hVρ,hq,he,hδ⟩:=h x hx k hj hk h₀
 have ad3:r 1+p*r 2≤p*(r 2+1):=by
  rw[mul_add,mul_one,add_comm]
  exact Nat.add_le_add_left ha'.le _
 have hg:aiT μ (r 0) (r 1+p*r 2) (x/τ+1) (p*M)
   (p*ahx τ x ρ (1/8) (((r 0:ℚ)*(r 2+1))/1048576) ((r 2:ℚ)+2)):=by
  have:=ai2 (x:=x) hp hM (le_refl (r 0)) ad3 hd (le_refl _) (by push_cast;exact hVρ)
    hμ hρ hq (δ:=1/8) (by push_cast;rw[add_assoc];norm_num;exact hδ)
    (by norm_num) hτ (le_refl _)
  push_cast at this
  convert this using 3
  ring
 refine⟨ha',aE6 hg (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
 have hco:ahu 0≤3:=by decide+kernel
 rw[if_pos hx]
 refine(ahy (by norm_num:(0:ℚ)≤1/8) (by positivity)
  (by linarith only[hρ',mul_le_mul_of_nonneg_left hco hρ])).trans ?_
 apply add_le_add
 · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hV' (by norm_num))
    (aho ..)
 · unfold rim
   split<;>first | exact he | exact le_rfl
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
variable{z:a5l}{a i j k τ c t p M:ℕ}
def a5l.tr(z:a5l)(a:ℕ):baG:=tagged a z.b z.B
def d20(i:ℕ):ℕ:=min (88021-5*i) ((28892-i)/2)
theorem d3e(z:a5l)(a i:ℕ):limit (z.tr a) i=d20 i:=by
 simp[a5l.tr,tagged,limit,baG.depth,baG.agE,d20]
theorem d34(z:a5l)(a i:ℕ):d32.d35 (z.tr a) i≤d38 i:=by
 simp only[a5l.tr,tagged,d32.d35,d38,limit,baG.depth,baG.agE,one_mul]
 split<;>omega
theorem d33{a i k j:ℕ}(ha:a≤80)(hk:k≤d20 i):
  (sizes z.e (z.tr a) i k j 1)<2130706433:=by
 have hw:d32.d35 (z.tr a) i≤28892:=by
  refine(min_le_left ..).trans ?_
  exact Nat.sub_le ..
 have h₀:(z.tr a).left i≤2127239392:=by
  simp only[a5l.tr,tagged,baG.left];omega
 change (z.tr a).left i+a*d37 (d32.d35 (z.tr a) i) k j<_
 refine lt_of_le_of_lt (Nat.add_le_add h₀ (Nat.mul_le_mul ha
  (show d37 (d32.d35 (z.tr a) i) k j≤43338 by
   unfold d20 at hk;unfold d37;omega))) (by decide)
theorem a5l.Valid.d3U(hz:z.Valid)(hi:i<17605):
  z.b*(i+1)≤z.B:=by
 have h₁:=Nat.mul_le_mul hz.2.2.1 (show i+1≤17605 by omega)
 have h₂:=hz.2.2.2.1
 omega
theorem a5l.Valid.mag(hz:z.Valid):31950000≤z.M:=by
 have:=hz.2.2.1
 unfold a5l.M;omega
theorem a5l.Valid.aEZ(hz:z.Valid):
  0<1000000-15*z.g:=by
 have:=hz.2.2.2.2.2.2.1
 omega
theorem a5l.Valid.prime(hz:z.Valid):
  15*(z.g+z.steps*z.h)<1000000:=hz.2.2.2.2.2.2.1
def a5l.start(z:a5l)(i j:ℕ):ℚ:=
 (z.d0B i j).toNat/(1000000:ℚ)
def a5l.unit(z:a5l)(i j:ℕ):ℚ:=
 (z.d0D i j).toNat/(1000000:ℚ)
def a5l.pt(z:a5l)(i j t:ℕ):ℚ:=z.start i j+t*z.unit i j
theorem a5l.nonneg(z:a5l)(i j t:ℕ):0≤z.pt i j t:=by
 unfold a5l.pt a5l.start a5l.unit;positivity
private theorem d36{r g:ℚ}(hg:0≤g)(hjk:j≤k):
  (max 0 (r-g*k))/1000000≤ max 0 (r-g*j)/1000000 ∧
  max 0 (r-g*j)/1000000≤ max 0 (r-g*k)/1000000+(g/1000000)*((k:ℚ)-j):=by
 have hc:g*j≤g*k:=mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjk) hg
 refine⟨div_le_div_of_nonneg_right (max_le_max_left _ (sub_le_sub_left hc _)) (by norm_num),?_⟩
 have hs:=le_max_left (0:ℚ) (r-g*k)
 have ht:=le_max_right (0:ℚ) (r-g*k)
 rw[max_comm (0:ℚ) (r-g*j)]
 rcases le_total 0 (r-g*j) with h|h
 · rw[max_eq_left h];linarith
 · rw[max_eq_right h];linarith
theorem a5l.ordered(z:a5l)(i:ℕ)(hjk:j≤k):
  z.start i k≤z.start i j ∧
  z.start i j≤z.start i k+((z.g:ℚ)/1000000)*((k:ℚ)-j) ∧
  z.unit i j≤z.unit i k+((z.h:ℚ)/1000000)*((k:ℚ)-j):=by
 by_cases hi:i<14782
 · simp only[a5l.start,a5l.unit,a5l.d0B,a5l.d0D,if_pos hi,Cell.cast_pos]
   push_cast
   obtain⟨h₁,h₂⟩:=d36 (r:=(z.u:ℚ)-z.a*i) (g:=z.g) (Nat.cast_nonneg _) hjk
   exact⟨h₁,h₂,(d36 (g:=z.h) (Nat.cast_nonneg _) hjk).2⟩
 · have hs:(0:ℚ)≤(k:ℚ)-j:=sub_nonneg.mpr (Nat.cast_le.mpr hjk)
   simp[a5l.start,a5l.unit,a5l.d0B,a5l.d0D,hi]
   constructor<;>positivity
def a5l.shape(hz:z.Valid)(i K:ℕ):Shape K where
 u:=z.start i
 v j:=(z.steps:ℚ)*z.unit i j
 g:=z.g/1000000
 h:=z.steps*z.h/1000000
 u0 _ _:=by unfold a5l.start;positivity
 v0 _ _:=by unfold a5l.unit;positivity
 g0:=by positivity
 h0:=by positivity
 width:=by
  have h:(15:ℚ)*((z.g:ℚ)+z.steps*z.h)<1000000:=by exact_mod_cast hz.prime
  linarith
 slope j k hj hk:=by
  obtain⟨hu,hg,hv⟩:=z.ordered i hj
  refine⟨hu,hg,?_⟩
  linarith only[mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℚ) z.steps)]
def a5l.mid(z:a5l)(i j t:ℕ):ℚ:=
 if t=z.steps then
  (if i<16350 then ((28892:ℚ)-i)/2 else (88021:ℚ)-5*i)
 else (j:ℚ)+(t+1:ℚ)*z.unit i j/(1/15-z.g/1000000)
lemma a5l.truncate(hz:z.Valid)(hs:af0 τ c)
  {x:ℕ}(hi:i<17605)(hjk:j≤k)(hk:k≤d20 i)(ht:t≤z.steps)
  (h₀:c*(k-j)+roundUp τ (z.start i k)≤x)
  (h:t<z.steps→x<roundUp τ (z.pt i j (t+1))):
  (↑(if x<roundUp τ (z.pt i j z.steps) then k else d20 i:ℕ):ℚ)≤z.mid i j t:=by
 unfold a5l.mid
 by_cases ht':t=z.steps
 · rw[if_pos ht']
   refine le_trans (b:=(d20 i:ℚ)) (by split<;>first | exact_mod_cast hk | exact le_rfl) ?_
   split
   · have hy:2*(d20 i:ℚ)+i≤28892:=by
      exact_mod_cast (by unfold d20;omega:2*d20 i+i≤28892)
     linarith
   · have hy:(d20 i:ℚ)+5*i≤88021:=by
      exact_mod_cast (by unfold d20;omega:d20 i+5*i≤88021)
     linarith
 · rw[if_neg ht']
   have hg:=h (lt_of_le_of_ne ht ht')
   have hl:=lt_of_lt_of_le hg (show roundUp τ (z.pt i j (t+1)) ≤
     roundUp τ (z.pt i j z.steps) from Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
       (show t+1≤z.steps by omega)) (by unfold a5l.unit;positivity)) _) hs.pos.le))
   rw[if_pos hl]
   have hs':=Shape.af6 (z:=a5l.shape hz i (d20 i)) hs hjk hk h₀
    (v:=↑(t+1:ℕ)*z.unit i j) hg
   change (k:ℚ)-j < ↑(t+1:ℕ)*z.unit i j/(1/15-(z.g:ℚ)/1000000) at hs'
   push_cast at hs';linarith
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
namespace Cell
variable{C:Cell}{z:a5l}{i j r s a m n t k:ℕ}
theorem d46(z:a5l)(hi:C.In i j)(hr:C.In r s)
  (hir:i≤r)(hjs:j≤ s):
  (z.d0D r s).toNat≤(z.d0D i j).toNat:=by
 have hd:(z.d:ℤ)*i≤z.d*r:=mul_le_mul_of_nonneg_left
  (by exact_mod_cast hir) (by positivity)
 have hh:(z.h:ℤ)*j≤z.h*s:=mul_le_mul_of_nonneg_left
  (by exact_mod_cast hjs) (by positivity)
 simp only[a5l.d0D,hi.band,hr.band]
 split<;>omega
theorem af5(z:a5l)(hi:C.In i j)(hr:C.In r s)
  (hir:i≤r)(hjs:j≤ s):
  z.cap r s t+j≤z.cap i j t+s:=by
 simp only[a5l.cap,hi.fin,hr.fin]
 split
 · split<;>omega
 have hv:=Nat.div_le_div_right (c:=1000000-15*z.g)
  (Nat.add_le_add_right (Nat.mul_le_mul_left (15*(t+1)) (d46 z hi hr hir hjs))
    (1000000-15*z.g-1))
 omega
theorem d47(hi:C.In i j)(hr:C.In r s)(hir:i≤r):
  d38 r≤d38 i:=by
 simp only[d38,hi.fin,hr.fin]
 split<;>omega
theorem d45(z:a5l)(hi:C.In i j)(hr:C.In r s)
  (hir:i≤r)(hjs:j≤ s):
  z.dy r s t≤z.dy i j t∧z.ty r s t≤z.ty i j t:=by
 have hcap:=af5 (t:=t) z hi hr hir hjs
 have hw:=d47 hi hr hir
 unfold a5l.dy a5l.ty
 constructor
 · have hh:=Nat.mul_le_mul_left z.e hcap
   have hh':=Nat.mul_le_mul_left z.e hjs
   simp only[Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at hh hh' ⊢
   omega
 exact Nat.add_le_add (Nat.sub_le_sub_left (Nat.mul_le_mul_left z.b hir) _)
  (Nat.mul_le_mul_left z.b (by omega))
theorem d43(h:C.In i j)(z:a5l):
  z.mid i j z.steps≤z.cap i j z.steps:=by
 have:=h.hi
 simp only[a5l.mid,a5l.cap,↓reduceIte]
 split
 · have hh:(28892:ℚ)≤2*↑((28892-i+1)/2:ℕ)+i:=
    by exact_mod_cast (by omega:28892≤2*((28892-i+1)/2)+i)
   linarith
 · rw[Nat.cast_sub (by omega:5*i≤88021)];norm_num
theorem d40(C:Cell)(z:a5l):
  z.mid C.row C.col z.steps=C.avg (fun x y=>z.mid (C.I x) (C.J y) z.steps):=by
 have hh (i j:ℕ) (h:C.In i j):
   z.mid i j z.steps =
    (if C.i<16350 then (14446:ℚ) else 88021) -
    (if C.i<16350 then (1:ℚ)/2 else 5)*i:=by
  simp only[a5l.mid,↓reduceIte,h.fin]
  split<;>ring
 rw[hh _ _ C.inside]
 have hfun:(fun x y=>z.mid (C.I x) (C.J y) z.steps) =
    (fun x _=>(if C.i<16350 then (14446:ℚ) else 88021) -
     (if C.i<16350 then (1:ℚ)/2 else 5)*C.I x):=by
  funext x y;exact hh _ _ (C.corner x y)
 rw[hfun,d0T,d0S,d0r,d0M]
theorem d44(hz:z.Valid)(h:C.In i j):
  z.mid i j t≤z.cap i j t:=by
 by_cases hn:t=z.steps
 · rw[hn];exact d43 h z
 have hd:15*(z.g:ℚ)<1000000:=by exact_mod_cast (by
  have:=hz.aEZ;omega:15*z.g<1000000)
 let d:=1000000-15*z.g
 let c:=15*(t+1)*(z.d0D i j).toNat
 have hc:(15:ℚ)*(t+1)*(z.d0D i j).toNat ≤
   (1000000-15*(z.g:ℚ))*↑((c+(d-1))/d):=by
  have hh:(c:ℚ)≤(d:ℚ)*↑((c+(d-1))/d):=by
   exact_mod_cast d30 c d hz.aEZ
  have hdd:(d:ℚ)=1000000-15*(z.g:ℚ):=by
   unfold d;rw[Nat.cast_sub (by have:=hz.aEZ;omega:15*z.g≤1000000)]
   norm_num
  rw[hdd] at hh
  unfold c at *
  push_cast at hh
  exact hh
 simp only[a5l.mid,a5l.cap,if_neg hn,Nat.cast_add]
 refine add_le_add_right ((div_le_iff₀ (show 0<(1:ℚ)/15-z.g/1000000 by linarith)).mpr ?_) _
 unfold a5l.unit
 dsimp only[d,c] at hc
 linarith only[hc]
theorem d4j(C:Cell)(z:a5l):
  z.unit C.row C.col≤C.avg (fun x y=>z.unit (C.I x) (C.J y)):=by
 unfold a5l.unit
 rw[d0P]
 exact div_le_div_of_nonneg_right (show C.d0q _ _ from C.d0K z).bound (by norm_num)
theorem d4i(C:Cell)(z:a5l):
  z.start C.row C.col≤C.avg (fun x y=>z.start (C.I x) (C.J y)):=by
 unfold a5l.start
 rw[d0P]
 exact div_le_div_of_nonneg_right (show C.d0q _ _ from C.d0I z).bound (by norm_num)
theorem d42(C:Cell)(hz:z.Valid)(t:ℕ):
  z.mid C.row C.col t≤C.avg (fun x y=>(z.cap (C.I x) (C.J y) t:ℚ)):=by
 refine le_trans (b:=C.avg (fun x y=>z.mid (C.I x) (C.J y) t)) ?_
  (C.d0Q fun x y=>d44 hz (C.corner x y))
 by_cases ht:t=z.steps
 · rw[ht,C.d40]
 have hh:=hz.aEZ
 have hd:15*(z.g:ℚ)<1000000:=by exact_mod_cast (by omega:15*z.g<1000000)
 simp only[a5l.mid,if_neg ht]
 rw[d0O,d0N,d0P,d0S]
 exact add_le_add_right (div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left (C.d4j z) (by positivity)) (by linarith)) _
theorem d41(C:Cell):
  (d38 C.row:ℚ)=C.avg (fun x _=>(d38 (C.I x):ℚ)):=by
 have hs (i j:ℕ) (h:C.In i j):
   (d38 i:ℚ)=(if C.i<16350 then (28892:ℚ) else 176042) -
    (if C.i<16350 then (1:ℚ) else 10)*i:=by
  have:=h.hi
  simp only[d38,h.fin]
  split
  · rw[Nat.cast_sub (by omega:i≤28892)];norm_num
  · rw[Nat.cast_mul,Nat.cast_sub (by omega:5*i≤88021)];norm_num;ring
 rw[hs _ _ C.inside]
 have hfun:(fun x (_:Bool)=>(d38 (C.I x):ℚ)) =
   (fun x _=>(if C.i<16350 then (28892:ℚ) else 176042) -
    (if C.i<16350 then (1:ℚ) else 10)*C.I x):=
  funext fun x=>funext fun y=>hs _ _ (C.corner x y)
 rw[hfun,d0T,d0r,d0S,d0M]
end Cell
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
namespace Cell
variable{C:Cell}{z:a5l}{i j r s a m n t k:ℕ}
theorem d8p(C:Cell)(f g:Bool→Bool→ℕ)(a b:ℕ)
  (ha:(a:ℚ)≤C.avg (fun x y=>(f x y:ℚ)))
  (hb:C.avg (fun x y=>(g x y:ℚ))≤b):
  ↑(a-b:ℕ)≤C.avg (fun x y=>((f x y-g x y:ℕ):ℚ)):=by
 rw[d0w]
 refine max_le (C.d0R (fun _ _=>Nat.cast_nonneg _)) ?_
 refine(sub_le_sub ha hb).trans ?_
 rw[←d0T]
 exact C.d0Q fun x y=>by rw[d0w];exact le_max_right ..
theorem d8q(C:Cell):
  ↑(88021-5*C.row:ℕ)≤C.avg (fun x _=>((88021-5*C.I x:ℕ):ℚ)):=by
 have hr:=C.inside.hi
 rw[Nat.cast_sub (by omega:5*C.row≤88021),Nat.cast_mul]
 refine le_trans (b:=C.avg (fun x _=>(88021:ℚ)-5*C.I x)) ?_ (C.d0Q ?_)
 · rw[d0T,d0r,d0S,d0M];norm_num
 intro x y
 rw[d0w]
 apply le_trans _ (le_max_right ..)
 norm_num
theorem d4d(C:Cell)(hz:z.Valid)(a:ℕ)
  (hmid:(k:ℚ)≤z.mid C.row C.col t):
  C.d0q ((sizes z.e (z.tr a) C.row k C.col 0):ℚ)
   (fun x y=>(z.dy (C.I x) (C.J y) t:ℚ)):=by
 refine⟨Nat.cast_nonneg _,fun _ _=>Nat.cast_nonneg _,⟨?_,?_⟩,?_⟩
 · intro x
   exact Nat.cast_le.mpr (d45 z (C.corner x false) (C.corner x true) le_rfl C.jr).1
 · intro y
   exact Nat.cast_le.mpr (d45 z (C.corner false y) (C.corner true y) C.ir le_rfl).1
 let f:=fun x (y:Bool)=>88021-5*C.I x+4*d38 (C.I x)+z.e*z.cap (C.I x) (C.J y) t
 let g:=fun (_:Bool) y=>(9+2*z.e)*C.J y
 let a₀:=88021-5*C.row+4*d32.d35 (z.tr a) C.row+z.e*k
 refine C.d8p f g a₀ ((9+2*z.e)*C.col) ?_ ?_
 · unfold a₀ f
   simp only[Nat.cast_add,Nat.cast_mul]
   rw[d0O,d0O,d0S,d0S]
   have hw:(d32.d35 (z.tr a) C.row:ℚ)≤d38 C.row:=
    Nat.cast_le.mpr (d34 ..)
   rw[C.d41] at hw
   exact add_le_add (add_le_add C.d8q (mul_le_mul_of_nonneg_left hw (by positivity)))
    (mul_le_mul_of_nonneg_left (hmid.trans (C.d42 hz t)) (by positivity))
 · unfold g
   simp only[Nat.cast_mul]
   rw[d0S,d0N]
theorem d4e(C:Cell)(hz:z.Valid)(a:ℕ)
  (hmid:(k:ℚ)≤z.mid C.row C.col t):
  C.d0q ((sizes z.e (z.tr a) C.row k C.col 2:ℚ)+1)
   (fun x y=>(z.ty (C.I x) (C.J y) t:ℚ)):=by
 refine⟨by positivity,fun _ _=>Nat.cast_nonneg _,⟨?_,?_⟩,?_⟩
 · intro x
   exact Nat.cast_le.mpr (d45 z (C.corner x false) (C.corner x true) le_rfl C.jr).2
 · intro y
   exact Nat.cast_le.mpr (d45 z (C.corner false y) (C.corner true y) C.ir le_rfl).2
 have ht:z.b*(C.row+1)≤z.B:=hz.d3U C.inside.hi
 have hu:z.b*C.row+1≤z.B:=by
  have:=hz.2.1
  rw[Nat.mul_add,Nat.mul_one] at ht
  omega
 have hy:((z.tr a).right C.row:ℚ)+1= ↑(z.B-z.b*C.row:ℕ):=by
  change ↑(z.B-z.b*C.row-1:ℕ)+(1:ℚ)=_
  rw[Nat.cast_sub (by omega:1≤z.B-z.b*C.row)]
  norm_num
 have hc:C.avg (fun _ y=>((2*C.J y:ℕ):ℚ))≤ ↑(2*C.col:ℕ):=by
  simp only[Nat.cast_mul]
  rw[d0S,d0N]
 have hw:(d32.d35 (z.tr a) C.row:ℚ)≤d38 C.row:=
  Nat.cast_le.mpr (d34 ..)
 rw[C.d41] at hw
 have h₁:=C.d8p (fun x _=>d38 (C.I x)) (fun _ y=>2*C.J y)
  (d32.d35 (z.tr a) C.row) (2*C.col) hw hc
 have h₂:=C.d8p (fun x y=>z.cap (C.I x) (C.J y) t) (fun _ y=>2*C.J y)
  k (2*C.col) (hmid.trans (C.d42 hz t)) hc
 change (((z.tr a).right C.row+z.b*d37 (d32.d35 (z.tr a) C.row) k C.col:ℕ):ℚ)+1≤_
 unfold a5l.ty d37
 simp only[Nat.cast_add,Nat.cast_mul]
 rw[add_right_comm,hy,d0O,d0S,d0O]
 exact add_le_add (show C.d0q _ _ from C.d0v z).bound
  (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity))
end Cell
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
def d27:ℚ:=11048/((129/1000)*2130706433)
private theorem d4b{m x y d t ρ:ℚ}(hm:0≤ m)(hx:0≤x)
  (hy:0≤y)(hd:0≤d)(ht:0≤t)(hs:1000000000000000000≤4*m*x*y)
  (hr:x*d+y*t≤1000000000*ρ):
  d*t≤ m*ρ^2:=by
 have h₀:0≤x*d+y*t:=by positivity
 have h₁:=mul_le_mul_of_nonneg_right hs (mul_nonneg hd ht)
 have h₂:=mul_le_mul_of_nonneg_left (sq_nonneg (x*d-y*t)) hm
 have h₃:=mul_le_mul_of_nonneg_left (mul_self_le_mul_self h₀ hr) hm
 linarith only[h₁,h₂,h₃]
namespace Cell
variable{C:Cell}{z:a5l}{i j r s a m n t k xco:ℕ}
def ak5(C:Cell)(z:a5l)(t xco:ℕ):=
 z.aBV C.i C.j C.m C.n t xco
def radius(s:air):Corners:=fun x y=>(s.R x y:ℚ)/1000000
def volume(s:air):Corners:=fun x y=>s.V x y
structure d4a(C:Cell) (z:a5l) (t xco:ℕ):Prop where
 nonzero:0<xco
 bio:∀x y,z.radius (C.I x) (C.J y) t xco≤130000000 ∧
  z.ty (C.I x) (C.J y) t≤1299999
theorem d4a.d4g(h:C.d4a z t xco):
  0≤C.avg (radius (C.ak5 z t xco))∧C.avg (radius (C.ak5 z t xco))≤130:=by
 refine⟨C.d0R fun x y=>by unfold radius;positivity,?_⟩
 refine le_trans (C.d0Q (B:=fun _ _=>130) ?_) (C.d0r _).le
 intro x y
 change (z.radius (C.I x) (C.J y) t xco:ℚ)/1000000≤_
 have hh:(z.radius (C.I x) (C.J y) t xco:ℚ)≤130000000:=by exact_mod_cast (h.bio x y).1
 linarith
theorem d4f(C:Cell)(z:a5l)(t xco:ℕ):
  0≤C.avg (volume (C.ak5 z t xco)):=
 C.d0R fun x y=>Nat.cast_nonneg _
theorem d4c(z:a5l)(i j t xco:ℕ):
  (253:ℚ)*z.dy i j t≤z.radius i j t xco ∧
  xco*(z.dy i j t:ℚ)+z.opposite xco*(z.ty i j t:ℚ)≤1000*z.radius i j t xco:=by
 unfold a5l.radius
 constructor
 · exact_mod_cast le_max_left ..
 · have hh:=d30 (xco*z.dy i j t+z.opposite xco*z.ty i j t) 1000 (by decide)
   exact_mod_cast hh.trans (Nat.mul_le_mul_left 1000 (le_max_right (253*z.dy i j t) _))
theorem d39(hz:z.Valid)(h:C.d4a z t xco)(ha:a≤80)
  (hk:k≤d20 C.row)(hm:(k:ℚ)≤z.mid C.row C.col t):
  Gauge (sizes z.e (z.tr a) C.row k C.col) 2130706433 z.M d27
   (C.avg (radius (C.ak5 z t xco))) (C.avg (volume (C.ak5 z t xco))):=by
 let r:=sizes z.e (z.tr a) C.row k C.col
 let ρ:=C.avg (radius (C.ak5 z t xco))
 have hD:=C.d4d hz a hm
 have hT:=C.d4e hz a hm
 have hg:253*(r 0:ℚ)≤1000000*ρ:=by
  refine le_trans (mul_le_mul_of_nonneg_left hD.bound (by norm_num:(0:ℚ)≤253)) ?_
  unfold ρ
  rw[←d0S,←d0S]
  refine C.d0Q (fun x y=> ?_)
  change 253*(z.dy (C.I x) (C.J y) t:ℚ)≤1000000*((z.radius (C.I x) (C.J y) t xco:ℚ)/1000000)
  linarith only[(d4c z (C.I x) (C.J y) t xco).1]
 have hρ':ρ≤130:=h.d4g.2
 have hT':(r 2:ℚ)+1≤1299999:=by
  refine hT.bound.trans ?_
  refine le_trans (C.d0Q (B:=fun _ _=>1299999) ?_) (C.d0r _).le
  intro x y
  exact_mod_cast (h.bio x y).2
 have hmag:(31950000:ℚ)≤z.M:=by exact_mod_cast hz.mag
 refine⟨d33 ha hk,?_,?_,?_,?_,?_,?_⟩
 · have h':(r 0:ℚ)<2130706433:=by linarith only[hg,hρ']
   exact_mod_cast h'
 · have hvol:=(hD.mul hT).bound
   change _≤C.avg (fun x y=>((z.dy (C.I x) (C.J y) t*z.ty (C.I x) (C.J y) t:ℕ):ℚ))
   simpa only[Nat.cast_mul] using hvol
 · refine d4b (x:=xco) (y:=z.opposite xco) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) ?_ ?_
   · have hX:=h.nonzero
     have hM:0<z.M:=lt_of_lt_of_le (by decide) hz.mag
     have ht:0<4*z.M*xco:=by positivity
     have hx:=d30 1000000000000000000 (4*z.M*xco) ht
     unfold a5l.opposite
     exact_mod_cast hx
   · refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_left hD.bound (Nat.cast_nonneg xco))
      (mul_le_mul_of_nonneg_left hT.bound (Nat.cast_nonneg (z.opposite xco)))) ?_
     rw[←d0S,←d0S,←d0O,←d0S]
     refine C.d0Q (fun x y=> ?_)
     change xco*(z.dy (C.I x) (C.J y) t:ℚ)+z.opposite xco*(z.ty (C.I x) (C.J y) t:ℚ) ≤
      1000000000*((z.radius (C.I x) (C.J y) t xco:ℚ)/1000000)
     linarith only[(d4c z (C.I x) (C.J y) t xco).2]
 · change d27*(r 0:ℚ)*gate≤17/250*ρ
   unfold d27 gate
   linarith only[hg,Nat.cast_nonneg (α:=ℚ) (r 0)]
 · change (r 2:ℚ)+2≤1300000
   linarith only[hT']
 · change 3*((r 2:ℚ)+2)/z.M≤1/8
   rw[div_le_iff₀ (by linarith:(0:ℚ)<z.M)]
   linarith only[hT',hmag]
end Cell
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
namespace Cell
variable{C:Cell}{z:a5l}{a τ c t k xco:ℕ}
def lines(s:air)(p:Cut):Corners:=
 fun x y=>primitive ((s.R x y:ℚ)/1000000) (1/8) ((s.u x y:ℚ)/1000000) -
  if s.tail then 0 else ahj.line ((s.R x y:ℚ)/1000000) (1/8)
   ((s.v x y:ℚ)/1000000) p.j
def d21(m n x y:ℕ)(s:air)(p:Cut):=
 aiq.interp m n x y (volume s)*aiq.interp m n x y (lines s p)/1048576
lemma d23(m n:ℕ){s:air}{p:Cut}(hc:p.Valid s):
  (∑x∈range m,∑y∈range n,d21 m n x y s p)≤p.fee s m n:=by
 unfold d21
 simp only[←sum_div,bnS]
 exact Cut.ait hc
lemma d4k(C:Cell)(z:a5l)(g:Prop)[Decidable g]:
  C.avg (fun x y=>(↑(if g then z.d0B (C.I x) (C.J y) else 0:ℤ):ℚ)/1000000)
   ≤ z.start C.row C.col:=by
 unfold a5l.start
 by_cases hg:g
 · simp only[if_pos hg,d0P,d0t,cast_pos]
   exact div_le_div_of_nonneg_right (le_max_right ..) (by norm_num)
 simp only[if_neg hg,d0r,Int.cast_zero,zero_div]
 positivity
lemma d4l(C:Cell)(z:a5l)(g:Prop)[Decidable g]:
  C.avg (fun x y=>(↑(if g then z.d0D (C.I x) (C.J y) else 0:ℤ):ℚ)/1000000)
   ≤ z.unit C.row C.col:=by
 unfold a5l.unit
 by_cases hg:g
 · simp only[if_pos hg,d0P,d0u,cast_pos]
   exact div_le_div_of_nonneg_right (le_max_right ..) (by norm_num)
 simp only[if_neg hg,d0r,Int.cast_zero,zero_div]
 positivity
lemma lower(C:Cell)(z:a5l)(t xco:ℕ):
  C.avg (fun x y=>((C.ak5 z t xco).u x y:ℚ)/1000000)≤z.pt C.row C.col t:=by
 let hu:=0<z.d0B C.i C.j+z.d0B (C.i+C.m-1) (C.j+C.n-1)
 let hv:=0<z.d0D C.i C.j+z.d0D (C.i+C.m-1) (C.j+C.n-1)
 letI:Decidable hu:=inferInstanceAs (Decidable (0<z.d0B C.i C.j+z.d0B (C.i+C.m-1) (C.j+C.n-1)))
 letI:Decidable hv:=inferInstanceAs (Decidable (0<z.d0D C.i C.j+z.d0D (C.i+C.m-1) (C.j+C.n-1)))
 refine le_trans ?_ (add_le_add (C.d4k z hu)
  (mul_le_mul_of_nonneg_left (C.d4l z hv) (Nat.cast_nonneg t)))
 rw[←d0S,←d0O]
 apply le_of_eq
 congr 1
 funext x y
 change (↑((if hu then z.d0B (C.I x) (C.J y) else 0) +
  (t:ℤ)*(if hv then z.d0D (C.I x) (C.J y) else 0)):ℚ)/1000000=_
 rw[Int.cast_add,Int.cast_mul,Int.cast_natCast]
 ring
lemma upper(C:Cell)(z:a5l)(t xco:ℕ):
  z.pt C.row C.col (t+1)+22/1000000 ≤
   C.avg (fun x y=>((C.ak5 z t xco).v x y:ℚ)/1000000):=by
 refine le_trans (add_le_add
  (add_le_add (C.d4i z) (mul_le_mul_of_nonneg_left (C.d4j z) (Nat.cast_nonneg (t+1))))
  (C.d0r (22/1000000)).symm.le) ?_
 rw[←d0S,←d0O,←d0O]
 apply le_of_eq
 congr 1
 funext x y
 change _=(↑(↑((z.d0B (C.I x) (C.J y)).toNat+(t+1)*(z.d0D (C.I x) (C.J y)).toNat+22:
  ℕ):ℤ):ℚ)/1000000
 unfold a5l.start a5l.unit
 push_cast
 ring
def d4m(C:Cell)(z:a5l)(t xco:ℕ)(p:Cut):=
 d21 C.m C.n C.x C.y (C.ak5 z t xco) p
lemma interpolate(C:Cell)(z:a5l)(t xco:ℕ)(p:Cut)(hp:p.j≤1024):
  C.avg (volume (C.ak5 z t xco)) *
    (primitive (C.avg (radius (C.ak5 z t xco))) (1/8) (z.pt C.row C.col t) -
    if t=z.steps then 0 else
    primitive (C.avg (radius (C.ak5 z t xco))) (1/8) (z.pt C.row C.col (t+1)+22/1000000))
    /1048576≤C.d4m z t xco p:=by
 unfold d4m d21
 refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (C.d4f ..)) (by norm_num)
 have hθ:(C.ak5 z t xco).tail=true↔t=z.steps:=decide_eq_true_iff
 have hi:=Cut.interp (s:=C.ak5 z t xco) (rho:=C.avg (radius (C.ak5 z t xco)))
  hp C.hx C.hy rfl (C.lower ..) (C.upper ..)
 unfold lines
 simpa only[hθ] using hi
lemma d24(C:Cell)(z:a5l)(t xco:ℕ)(p:Cut)(hp:p.j≤1024):
  0≤C.d4m z t xco p:=by
 refine le_trans ?_ (C.interpolate z t xco p hp)
 refine div_nonneg (mul_nonneg (C.d4f ..) ?_) (by norm_num)
 split
 · exact sub_nonneg.mpr (ahC ..)
 · refine sub_nonneg.mpr (ahB _ _ ?_)
   unfold a5l.pt a5l.unit
   push_cast
   have h:(0:ℚ)≤(z.d0D C.row C.col).toNat:=Nat.cast_nonneg _
   linarith only[h]
end Cell
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
variable{z:a5l}{a τ c i j t k xco:ℕ}
def a5l.d3b(z:a5l)(i j t τ:ℕ):=roundUp τ (z.pt i j t)
def a5l.d3c(z:a5l)(i j t τ:ℕ):=
 if t=z.steps then 0 else z.d3b i j (t+1) τ
theorem a5l.d8t{s t:ℕ}(hs:s≤t):
  z.d3b i j s τ≤z.d3b i j t τ:=
 Nat.ceil_mono (mul_le_mul_of_nonneg_left (add_le_add_right
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
   (show 0≤z.unit i j by unfold a5l.unit;positivity)) (z.start i j)) (Nat.cast_nonneg τ))
theorem a5l.d8r(z:a5l)(hs:af0 τ c):
  z.pt i j t≤(z.d3b i j t τ:ℚ)/τ:=by
 apply(le_div_iff₀ hs.pos).mpr
 rw[mul_comm]
 exact Nat.le_ceil _
theorem a5l.d8s(z:a5l)(hs:af0 τ c):
  (z.d3b i j t τ:ℚ)/τ≤z.pt i j t+22/1000000:=by
 have ht:(46000:ℚ)≤τ:=by exact_mod_cast hs.wide
 rw[div_le_iff₀ hs.pos]
 unfold a5l.d3b
 linarith only[ht,aa5 τ (z.nonneg i j t)]
def a5l.pay(hz:z.Valid)(a i j τ c L U:ℕ)(tail:Bool)(F:ℚ):=
 d0X z.e (z.tr a) i j τ c 2130706433 z.M d27
  (a5l.shape hz i (limit (z.tr a) i)) L U tail F
namespace Cell
variable{C:Cell}
lemma d3f{p:Cut}(hz:z.Valid)(ha:a≤80)(hs:af0 τ c)
  (ht:t≤z.steps)(h:C.d4a z t xco)(hp:p.j≤1024):
  a5l.pay hz a C.row C.col τ c (z.d3b C.row C.col t τ)
   (z.d3c C.row C.col t τ) (decide (t=z.steps)) (C.d4m z t xco p):=by
 have hM:0<z.M:=lt_of_lt_of_le (by decide) hz.mag
 have hτ:0<τ:=lt_of_lt_of_le (by decide) hs.wide
 apply d0X.weaken (F:=C.avg (volume (C.ak5 z t xco)) *
   (primitive (C.avg (radius (C.ak5 z t xco))) (1/8) (z.pt C.row C.col t) -
    if decide (t=z.steps) then 0 else primitive (C.avg (radius (C.ak5 z t xco))) (1/8)
     (z.pt C.row C.col (t+1)+22/1000000)) /1048576)
 · refine d8u hτ (by decide) hM (by unfold d27;norm_num)
    h.d4g.1 h.d4g.2 (C.d4f ..) (z.d8r hs) ?_ ?_
   · intro hh
     have ht':t≠z.steps:=by simpa using hh
     rw[a5l.d3c,if_neg ht']
     exact⟨a5l.d8t (Nat.le_succ t),z.d8s hs⟩
   · intro x hx k hj hk h₀
     rw[d3e] at hk
     have hf:t<z.steps→x<roundUp τ (z.pt C.row C.col (t+1)):=by
      intro hh
      rcases hx.2 with h₁|h₁
      · simp[hh.ne] at h₁
      · simpa only[a5l.d3c,if_neg hh.ne,a5l.d3b] using h₁
     have hm:=a5l.truncate hz hs C.inside.hi hj hk ht h₀ hf
     have hlim:(if x<roundUp τ (z.pt C.row C.col z.steps) then k else d20 C.row)
       ≤ d20 C.row:=by split<;>first | exact hk | exact le_rfl
     change Gauge (sizes _ _ _ (if x<roundUp τ (z.pt C.row C.col z.steps) then k else
      limit (z.tr a) C.row) _) _ _ _ _ _
     rw[d3e]
     exact d39 hz h ha hlim hm
 · simpa using (C.interpolate z t xco p hp)
end Cell
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
namespace a5l
variable{z:a5l}{a i j:ℕ}
def d3L(z:a5l)(i j:ℕ):ℕ:=
 2*(88021-5*i+4*(28892-i)+1-(9+z.e)*j)+z.e*(28892-i-2*j)
def d3N(i j:ℕ):ℕ:=
 (28892-i+1-2*j)*(2*(88021-5*i)+2-(28892-i))
def net(z:a5l)(i:ℕ):ℕ:=2127239393*(z.B-z.b*i)
def abe(z:a5l)(i j:ℕ):ℕ:=
 z.d3L i j*z.net i+d3N i j*(z.b*2127239393+80*z.B)
def d3S(z:a5l)(i j:ℕ):ℕ:=
 3000000*(28892-i-2*j) +
  (3000000*(((28892-i:ℕ):ℤ)-2*j)-80*z.steps*z.d0D i j).toNat+24000000
theorem d3M(z:a5l)(a:ℕ)(hi:i<14782)(hj:j≤d20 i):
  (z.d3L i j:ℚ)=2*clipped (z.tr a) z.e i j:=by
 have hw:2*j≤28892-i:=by unfold d20 at hj;omega
 unfold d3L
 rw[Nat.cast_add,Nat.cast_mul,Cell.d0w,Nat.cast_mul (m:=z.e),Nat.cast_sub hw]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub (by omega:5*i≤88021),Nat.cast_sub (by omega:i≤28892)]
 have hD:(88021:ℚ)-5*i+4*(28892-i)+1-(9+z.e)*j =
   vertical (z.tr a) i j-z.e*j:=by
  simp only[vertical,dxy,wxy,tr,tagged,Nat.cast_ofNat,Nat.cast_one];ring
 rw[hD]
 unfold clipped
 simp only[tr,tagged,Nat.cast_ofNat];ring
theorem d3O(z:a5l)(a:ℕ)(hi:i<14782)(hj:j≤d20 i):
  (d3N i j:ℚ)=2*d3K (z.tr a) i j:=by
 have hw:2*j≤28892-i+1:=by unfold d20 at hj;omega
 have hd:28892-i≤2*(88021-5*i)+2:=by omega
 unfold d3N d3K
 rw[Nat.cast_mul,Nat.cast_sub hw,Nat.cast_sub hd]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub (by omega:5*i≤88021),Nat.cast_sub (by omega:i≤28892),wxy,dxy,tr,tagged]
 ring
theorem d3V(hz:z.Valid)(a:ℕ)(hi:i<14782)(hj:j≤d20 i):
  (z.abe i j:ℚ)/2=d3P z.e (z.tr a) i j:=by
 have hb:=hz.d3U (by omega:i<17605)
 rw[Nat.mul_add,Nat.mul_one] at hb
 unfold abe net d3P
 rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul (m:=d3N i j),
  z.d3M a hi hj,d3O z a hi hj,Nat.cast_mul,
  Nat.cast_sub (by omega:z.b*i≤z.B)]
 simp only[tr,tagged,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
 ring
theorem d2W(hz:z.Valid)(ha:a≤80)(hj:j≤d20 i)
  (h:0<z.start i j):bfY z.e (z.tr a) i j≤(z.abe i j:ℚ)/2:=by
 have hi:i<14782:=by
  by_contra hn
  simp[start,d0B,hn] at h
 have hf:Front (z.tr a) i:=by
  refine⟨rfl,rfl,ha,by change i≤28892;omega,?_,?_,hz.d3U (by omega)⟩
  · change 5*i+(28892-i)+4≤88021
    omega
  · exact(Nat.mul_le_mul ha (show i+1≤14782 by omega)).trans (by decide:80*14782≤2127239393)
 rw[d3V hz a hi hj]
 exact hf.d3Q ((d3e z a i).symm ▸ hj)
theorem d3R(z:a5l)(a i:ℕ):
  rate (z.tr a) i≤z.net i:=by
 apply Nat.cast_le.mpr
 exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
theorem d3T(z:a5l)(a:ℕ)(hj:j≤d20 i):
  (((limit (z.tr a) i:ℚ)-j+max 0
    ((limit (z.tr a) i:ℚ)-j-40/3*(z.steps*z.unit i j)))/2+2)
   ≤ (z.d3S i j:ℚ)/12000000:=by
 have hw:2*j≤28892-i:=by unfold d20 at hj;omega
 have hl:2*(d20 i:ℚ)≤ ↑(28892-i:ℕ):=by
  exact_mod_cast (by unfold d20;omega:2*d20 i≤28892-i)
 rw[d3e]
 unfold d3S unit
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hw,Cell.cast_pos (3000000*(((28892-i:ℕ):ℤ)-2*j)-80*z.steps*z.d0D i j)]
 push_cast
 have hm:(z.d0D i j:ℚ)≤((z.d0D i j).toNat:ℚ):=by
  rw[Cell.cast_pos];exact le_max_right ..
 have hm':=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) z.steps)
 have h₀:=le_max_left (0:ℚ) (3000000*((↑(28892-i:ℕ):ℚ)-2*j)-80*z.steps*z.d0D i j)
 have h₁:=le_max_right (0:ℚ) (3000000*((↑(28892-i:ℕ):ℚ)-2*j)-80*z.steps*z.d0D i j)
 rcases le_total 0 ((d20 i:ℚ)-j-40/3*(z.steps*((z.d0D i j).toNat/(1000000:ℚ)))) with h|h
 · rw[max_eq_right h];linarith only[hl,h₁,hm']
 · rw[max_eq_left h];linarith only[hl,h₀]
theorem d2Z(z:a5l)(a:ℕ)(hj:j≤d20 i):
  aDc z.e (z.tr a) i j (z.start i j) (z.steps*z.unit i j) ((z.abe i j:ℚ)/2)
   ≤ (z.fixed i j:ℚ)/12000000000000:=by
 have hy:0≤(limit (z.tr a) i:ℚ)-j:=by rw[d3e];exact sub_nonneg.mpr (Nat.cast_le.mpr hj)
 have h₀:z.start i j+1/46000≤((z.d0B i j).toNat+22:ℚ)/1000000:=
  by unfold start;linarith
 have h₁:z.steps*z.unit i j+1/46000≤(z.steps*(z.d0D i j).toNat+22:ℚ)/1000000:=
  by unfold unit;linarith
 have hp:0≤rate (z.tr a) i:=Nat.cast_nonneg _
 have hh:0≤z.steps*z.unit i j+1/46000:=by unfold unit;positivity
 refine le_trans (add_le_add (mul_le_mul_of_nonneg_right h₀
  (show(0:ℚ)≤(z.abe i j:ℚ)/2 by positivity))
  (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℚ) z.e))
   (z.d3R a i) hp (by positivity)) (z.d3T a hj) (by positivity) (by positivity))) ?_
 change _≤((6000000*((z.d0B i j).toNat+22)*z.abe i j +
  (z.steps*(z.d0D i j).toNat+22)*z.e*z.net i*z.d3S i j:ℕ):ℚ)/12000000000000
 push_cast
 exact le_of_eq (by ring)
end a5l
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
/-- Work with lower prices so that a bound for every covering table can be
carried into the geometry. The strict final budget absorbs a common tolerance. -/
theorem d29(P:ℚ→ Prop)(V δ:ℚ)(hd:0<δ):
  ∃w:ℚ,0≤w∧(∀x,0≤x→ P x→w≤x) ∧
   (w≤V→ ∃x:ℚ,P x∧x≤w+δ):=by
 classical
 let Q (n:ℕ):= ∃x:ℚ,0≤x∧P x∧x≤(n+1:ℚ)*δ
 have fe (x:ℚ) (h:0≤x) (p:P x):Q ⌊x/δ⌋₊ := by
  refine⟨x,h,p,(div_le_iff₀ hd).mp ?_⟩
  exact(Nat.lt_floor_add_one _).le
 by_cases hp:∃n:ℕ,Q n
 · refine⟨Nat.find hp*δ,by positivity, ?_,?_⟩
   · intro x hx hP
     have hm:=Nat.find_min' hp (fe x hx hP)
     exact(le_div_iff₀ hd).mp ((Nat.cast_le.mpr hm).trans
      (Nat.floor_le (div_nonneg hx hd.le)))
   intro _
   obtain⟨x,_,h₁,h₂⟩:=Nat.find_spec hp
   exact⟨x,h₁,by linarith only[h₂]⟩
 · refine⟨max 0 V+1,by positivity,fun x h hP=>False.elim (hp ⟨_,fe x h hP⟩),?_⟩
   intro h
   linarith only[h,le_max_right (0:ℚ) V]
end ahk.Geo.ahm.ahl.dZv
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
def a5l.aos(z:a5l)(i j m n w x y t:ℕ):ℚ:=
 Cell.d21 m n x y (z.aBV i j m n (z.d3a i t) (arm w t)) (bhv w t)
def a5l.parts(z:a5l)(i j m n w x y:ℕ):=
 ∑t∈range (z.count i+1),z.aos i j m n w x y t
def a5l.bfK(z:a5l)(i j m n w x y:ℕ):=
 z.d26 i j m n x y+z.parts i j m n w x y
variable{z:a5l}{i j m n w a τ c t:ℕ}
theorem d3d(h:valid z i j m n w):
  (∑x∈range m, ∑y∈range n,z.bfK i j m n w x y)≤aav z i j m n w:=by
 unfold a5l.bfK a5l.parts aav
 rw[Nat.cast_add,Nat.cast_sum]
 simp only[sum_add_distrib]
 refine add_le_add (z.d2V ..) ?_
 have id (x:ℕ):
   (∑y∈range n, ∑t∈range (z.count i+1),z.aos i j m n w x y t) =
   ∑t∈range (z.count i+1), ∑y∈range n,z.aos i j m n w x y t:=sum_comm
 simp only[id]
 rw[sum_comm]
 exact sum_le_sum fun t ht=>
  Cell.d23 m n (h.2.2.2.2.2 t ht).2.1
namespace Cell
variable{C:Cell}
theorem d25(h:valid z C.i C.j C.m C.n w)(ht:t∈range (z.count C.i+1)):
  0≤z.aos C.i C.j C.m C.n w C.x C.y t:=
 C.d24 z (z.d3a C.i t) (arm w t) (bhv w t)
  (h.2.2.2.2.2 t ht).2.1.1
theorem d2X(h:valid z C.i C.j C.m C.n w):
  0≤z.bfK C.i C.j C.m C.n w C.x C.y:=by
 have hf:=C.d0R (fun x y=>Nat.cast_nonneg (α:=ℚ) (z.fixed (C.I x) (C.J y)))
 unfold a5l.bfK a5l.d26
 exact add_nonneg (add_nonneg (div_nonneg hf (by norm_num)) (by norm_num))
  (sum_nonneg fun _ ht=>d25 (C:=C) h ht)
theorem d22(hz:z.Valid)(ha:a≤80)(hs:af0 τ c)
  (h:valid z C.i C.j C.m C.n w)(ht:t∈range (z.count C.i+1)):
  let s:=z.d3a C.i t
  a5l.pay hz a C.row C.col τ c (z.d3b C.row C.col s τ)
   (z.d3c C.row C.col s τ) (decide (s=z.steps))
    (z.aos C.i C.j C.m C.n w C.x C.y t):=by
 have hn:z.d3a C.i t≤z.steps:=by
  rw[mem_range] at ht
  unfold a5l.count at ht
  unfold a5l.d3a
  split<;>split at ht<;>omega
 have hk:=h.2.2.2.2.2 t ht
 exact C.d3f (xco:=arm w t) (p:=bhv w t) hz ha hs hn ⟨hk.1,hk.2.2⟩ hk.2.1.1
theorem avr(hz:z.Valid)(ha:a≤80)(hs:af0 τ c)
  (h:valid z C.i C.j C.m C.n w):
  a5l.pay hz a C.row C.col τ c (roundUp τ (z.start C.row C.col)) 0 true
   (z.parts C.i C.j C.m C.n w C.x C.y):=by
 have pp:=fun t ht=>C.d22 (t:=t) hz ha hs h ht
 by_cases hi:C.i<14782
 · simp only[a5l.count,a5l.d3a,if_pos hi,mem_range] at pp
   have a4b (t:ℕ) (ht:t≤z.steps):
     a5l.pay hz a C.row C.col τ c (roundUp τ (z.start C.row C.col))
      (z.d3b C.row C.col t τ) false
       (∑k∈range t,z.aos C.i C.j C.m C.n w C.x C.y k):=by
    induction t with
    | zero=>
     simp only[a5l.d3b,a5l.pt,Nat.cast_zero,zero_mul,add_zero,range_zero,sum_empty]
     exact d0X.zero ..
    | succ t ih=>
     rw[sum_range_succ]
     have hm:=pp t (by omega)
     have hne:t≠z.steps:=by omega
     simp only[a5l.d3c,if_neg hne,decide_eq_false hne] at hm
     exact d0X.join (ih (by omega)) hm
   have hf:=pp z.steps (by omega)
   simp only[a5l.d3c,↓reduceIte,decide_true] at hf
   unfold a5l.parts
   rw[a5l.count,if_pos hi,sum_range_succ]
   exact d0X.join (a4b _ le_rfl) hf
 · have hrow:¬ C.row<14782:=fun hh=>hi (C.inside.band.mp hh)
   have hf:=pp 0 (mem_range.mpr (by omega))
   have hp:z.d3b C.row C.col z.steps τ=roundUp τ (z.start C.row C.col):=by
    simp[a5l.d3b,a5l.pt,a5l.unit,a5l.d0D,hrow]
   simp only[a5l.d3a,if_neg hi,hp,a5l.d3c,↓reduceIte,decide_true] at hf
   simpa only[a5l.parts,a5l.count,if_neg hi,zero_add,sum_range_one] using hf
end Cell
end ahk.Geo.ahm.ahl.dZv
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Finset aiq ahj
variable{z:a5l}{a τ c i j m n w:ℕ}{δ:ℚ}{V:ℕ}
/-- Local invoices are measured in units p times the order weight. -/
def d2T(hz:z.Valid)(a τ c i j:ℕ)(v:ℚ):Prop:=
 i<17605→j≤d20 i →
  Handle z.e (z.tr a) i j τ c 2130706433 z.M d27
   (a5l.shape hz i (limit (z.tr a) i)) (τ*(2130706433*v))
theorem Cell.accepts{C:Cell}(hz:z.Valid)(ha:a≤80)(hs:af0 τ c)
  (h:valid z C.i C.j C.m C.n w):
  d2T hz a τ c C.row C.col (z.bfK C.i C.j C.m C.n w C.x C.y):=by
 intro _ hj
 have hc:=C.avr hz ha hs h
 unfold a5l.pay at hc
 have he:=d0X.handle (R:=(z.abe C.row C.col:ℚ)/2)
  (W:=2130706433*z.bfK C.i C.j C.m C.n w C.x C.y) hc hs
  (by rw[d3e];exact hj) (by positivity) (fun hh=>a5l.d2W hz ha hj hh)
 refine he ?_
 have hf:=C.d2Y hz
 unfold a5l.first at hf
 unfold a5l.bfK
 rw[Nat.cast_ofNat]
 change aDc z.e (z.tr a) C.row C.col (z.start C.row C.col)
   (z.steps*z.unit C.row C.col) _+_≤_
 linarith only[hf,z.d2Z a hj]
theorem d28(hz:z.Valid)(ha:a≤80)(hs:af0 τ c)
  (dQN:d2U z V)(hd:0<δ):
  ∃f:ℕ→ℕ→ℚ,
  (∑i∈range 17605, ∑j∈range (d20 i+1),f i j)≤V ∧
  ∀i<17605, ∀j≤d20 i,
   ∃v:ℚ,d2T hz a τ c i j v∧v≤f i j+δ:=by
 classical
 choose f fn fl fr using (fun i j=>d29 (d2T hz a τ c i j) V δ hd)
 have hsum:(∑i∈range 17605, ∑j∈range (d20 i+1),f i j)≤V:=by
  apply dQN f fn
  intro i j m n w h
  refine le_trans ?_ (d3d h)
  refine sum_le_sum fun x hx=>sum_le_sum fun y hy=> ?_
  let C:Cell:=⟨i,j,m,n,x,y,mem_range.mp hx,mem_range.mp hy,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  exact fl (i+x) (j+y) _ (Cell.d2X (C:=C) h) (C.accepts hz ha hs h)
 refine⟨f,hsum,?_⟩
 intro i hi j hj
 have hx:f i j≤ ∑k∈range (d20 i+1),f i k:=
  single_le_sum (fun k _=>fn i k) (mem_range.mpr (by omega:j<d20 i+1))
 refine fr i j (hx.trans (le_trans ?_ hsum))
 exact single_le_sum (f:=fun i=> ∑j∈range (d20 i+1),f i j)
  (fun i _=>sum_nonneg fun j _=>fn i j) (mem_range.mpr hi)
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{z:a5l}{a τ c t i j V:ℕ}{δ goal:ℚ}
theorem d4O(f:ℕ→ℕ→ℚ)(hδ:0≤δ)
  (hf:(∑i∈range 17605,∑j∈range (d20 i+1),f i j)≤V):
  (∑i∈range 17605, ∑j∈range (limit (z.tr a) i+1),
   (τ:ℚ)*(2130706433*(f i j+δ))) ≤
   (τ:ℚ)*(2130706433*(V+17605*(17605*δ))):=by
 simp only[d3e,←mul_sum,sum_add_distrib]
 refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (add_le_add hf ?_) (by norm_num)) (Nat.cast_nonneg _)
 calc
  _≤ ∑_i∈range 17605,(17605:ℚ)*δ:=by
   refine sum_le_sum fun i _=> ?_
   simp only[sum_const,card_range,nsmul_eq_mul]
   exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by unfold d20;omega:d20 i+1≤17605)) hδ
  _=_:=by simp[nsmul_eq_mul]
theorem d4L{q:baG}{e p M:ℕ}{μ W W':ℚ}{Z₀:Shape (limit q i)}
  (h:Handle e q i j τ c p M μ Z₀ W)(hW:W≤W'):
  Handle e q i j τ c p M μ Z₀ W':=by
 obtain⟨u,h₁,h₂,h₃⟩:=h
 exact⟨u,h₁,h₂,fun n=>(h₃ n).trans hW⟩
theorem d4I(hz:z.Valid)(hs:af0 τ c)(f:ℕ→ℕ→ℚ)
  (h:∀i<17605, ∀j≤d20 i, ∃v:ℚ,d2T hz a τ c i j v∧v≤f i j+δ):
  ∀i<17605,Covers z.e (z.tr a) i τ c 2130706433 (2130706433*z.M) d27
   (fun j=>(τ:ℚ)*(2130706433*(f i j+δ))):=by
 intro i hi
 refine d0Z (z:=a5l.shape hz i _) hs ?_ ?_
 · intro j hj
   rw[d3e] at hj
   exact d4K (by change j<2130706433;unfold d20 at hj;omega)
 intro j hj
 rw[d3e] at hj
 obtain⟨v,hv,hv'⟩:=h i hi j hj
 exact d4L (hv hi hj)
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv' (by norm_num)) hs.pos.le)
theorem d4N(hs:af0 τ c){x y:ℚ}
  (h:36*(x+(τ:ℚ)*(2130706433*y))<goal):
  ∃δ:ℚ,0<δ∧36*(x+(τ:ℚ)*(2130706433*(y+17605*(17605*δ))))<goal:=by
 let gap:=goal-36*(x+(τ:ℚ)*(2130706433*y))
 let unit:=36*(τ:ℚ)*2130706433*17605*17605
 have hg:0<gap:=sub_pos.mpr h
 have ht:=hs.pos
 have hu:0<unit:=by unfold unit;positivity
 refine⟨gap/(2*unit),by positivity,?_⟩
 have he:2*unit*(gap/(2*unit))=gap:=mul_div_cancel₀ _ (by positivity)
 generalize gap/(2*unit)=δ at he ⊢
 unfold unit gap at he
 linarith only[he,h]
theorem d4M(hz:z.Valid)(ha:a≤80)(hs:af0 τ c)
  (dQN:d2U z V)
  (hpos:∀i j,0≤dZK z.e (z.tr a) i (j+1))
  (hgrant:36*(dZD z.e (z.tr a) t c 17605+
    (τ:ℚ)*(2130706433*V))<goal):
  ∃aas:ℚ,dZr z.e (z.tr a) τ t c 2130706433 (2130706433*z.M)
   17605 d27 aas∧36*aas<goal:=by
 obtain⟨δ,hδ,hg⟩:=d4N hs hgrant
 obtain⟨f,hf,ht⟩:=d28 hz ha hs dQN hδ
 have hc:0<c:=by have:=hs.wide;have:=hs.arh;omega
 have hτ:0<τ:=by have:=hs.wide;omega
 refine⟨_,dWr _ hpos hc hτ (d4I hz hs f ht) t,?_⟩
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
  (add_le_add_right (d4O (a:=a) (z:=z) (τ:=τ) f hδ.le hf) _) (by norm_num)) hg
end ahk.Geo.ahm.ahl.dZv
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZv
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
open baw.Lift baw.Lift.d3g baw.avW.Mixed
variable{e A B d₀ w₀ d:ℕ}{P:Ideal R}{F:R}{H:Raw}
theorem d8n(he₀:e=3∨e=4)(hor:Orthogonal e F H)
  (l:baC P F d)(hx:bbh F=5)(hy:bbi F=1)
  (i k:ℕ):0≤dZK e (dRf F A B d₀ w₀) i (k+1):=by
 obtain⟨G,law,hg⟩:=hor
 letI:Fact (Irreducible (plane F)):=⟨law.dZ7⟩
 obtain⟨L,T,den,num,g,hden⟩:=hg
 obtain⟨htop,hcop,hfull⟩:=g.d4T l hx hy
 have hp:d4P e L T den:=by
  refine⟨hden,?_⟩
  intro d w j hd
  rcases he₀ with rfl|rfl
  · exact a6D.d4Q.d32.d4U (d:=d) (w:=w) (j:=j) (den:=den) g.aGe htop hcop
     (g.d4v 0) (g.d4F 0) hfull hd hden.le
  · exact a6D.d4Q.d4U (d:=d) (w:=w) (j:=j) (den:=den) g.aGe htop hcop
     (g.d4v 0) (g.d4F 0) hfull hd hden.le
 obtain⟨E,_,_,_,h₁,hr⟩:=agE g law l hp A B d₀ w₀ i (k+1) (k+1) (by omega)
 have hf:=Submodule.finiteDimensional_of_le h₁
 have h₂:=Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono h₁)
 exact nonneg_of_le_add_right (h₂.trans hr)
lemma d8l{h:ℕ}(hl:1097≤h)(hu:h≤1144):
  Mixed.ajh 64468 88021 28892 4776 h:=by
 refine⟨by omega,?_,by decide,by decide,by decide,by omega,by omega⟩
 unfold Mixed.altitude
 change _≤6*2130706433
 omega
theorem d8m{h v:ℕ}(hl:1097≤h)(hv:v≤h):
  ∃s u,d0m s u∧s≤v∧h+2*v≤3*(h-u):=by
 by_cases h₁:1086≤v
 · exact⟨1086,0,Or.inl ⟨rfl,rfl⟩,h₁,by omega⟩
 by_cases h₂:1000≤v
 · exact⟨1000,3,Or.inr (Or.inl ⟨rfl,rfl⟩),h₂,by omega⟩
 exact⟨0,20,Or.inr (Or.inr ⟨rfl,rfl⟩),by omega,by omega⟩
theorem d8o{s u h:ℕ}(hl:1097≤h)(hu:h≤1144)(ht:d0m s u):
  af0 (47207+h-2*s) (3*(h-u))∧2*h≤3*(h-u)∧3*(h-u)≤47207+h-2*s:=by
 unfold d0m at ht
 exact⟨⟨by omega,by omega,by omega⟩,by omega,by omega⟩
theorem decompose(hor:d5j.Orthogonal F H):∃e,(e=3∨e=4)∧Orthogonal e F H:=by
 obtain⟨G,law,hg⟩:=hor
 letI:Fact (Irreducible (plane F)):=⟨law.dZ7⟩
 obtain⟨L,T,den,num,g,hden⟩:=hg
 have hd:degreeOf 0 den≤4:=g.d4q 0
 exact⟨degreeOf 0 den,by omega,G,law,L,T,den,num,g,rfl⟩
variable{g:a5j}{w:K}{Γ U₀:Finset K}
variable{r:I→K}{B₀ V:Polynomial K}{F₀:a5j}{a:ℕ}
theorem d5l(cert:dcu)(cfu:ajS)
  (q:dZP.aeT r g U₀ B₀ V F₀ a w Γ P F d H)(hor:d5j.Orthogonal F H)
  (ha:bbf F≤80)(hb:bbg F≤19):
  Γ.card<682*100000000000000:=by
 obtain⟨e,he,hor'⟩:=decompose hor
 obtain⟨z,hze,hzb,hzB,hz,dQN⟩:=cert e (bbg F) he q.hb hb
 have he':z.e=3∨z.e=4:=hze.symm ▸ he
 have hx:z.tr (bbf F)=dRf F 2127239393 z.B 88021 28892:=by
  simp only[a5l.tr,tagged,dRf,q.hx,q.hy,hzb]
 rw[←hze] at hor'
 have hpos:∀i j,0≤dZK z.e (z.tr (bbf F)) i (j+1):=by
  rw[hx];exact d8n he' hor' q.law q.hx q.hy
 let h:=B₀.natDegree+a
 have hl:1097≤h:=by have:=q.hl;unfold h;omega
 have hu:h≤1144:=q.hu
 obtain⟨hv,hm⟩:=d3j q.ch q.hl q.hu
 obtain⟨s,u,ht,hsv,hv'⟩:=d8m hl hv
 obtain⟨hs,hlo,hhi⟩:=d8o hl hu ht
 have hlf:=hm (3*(h-u)) (47207+h-2*s) (by omega) hv' hhi (by omega)
 have ags:=cfu e (bbg F) he q.hb hb (bbf F) h s u q.ha ha hl hu ht
 rw[←hze,←hzB,←hzb] at ags
 rw[←hze,←hzb] at dQN
 have hm₀:
   36*(dZD z.e (z.tr (bbf F)) (2*h) (3*(h-u)) 17605+
    ((47207+h-2*s:ℕ):ℚ)*(2130706433*d0n z.e z.b)) <
    (Mixed.aaP 64468 88021 28892 4776 2127239392 (z.B-1) h:ℚ):=by
  rw[←mul_assoc ((47207+h-2*s:ℕ):ℚ),mul_comm ((47207+h-2*s:ℕ):ℚ)]
  exact ags
 obtain⟨aas,hpay,hfee⟩:=d4M hz ha hs dQN hpos hm₀
 rw[hx] at hpay
 have hB:0<z.B:=lt_of_lt_of_le (by decide) hz.2.2.2.1
 have hprice:=d3l q.ch q.agree (by show B₀.natDegree≤a+h;unfold h;omega)
  hu q.hs
 have hbound:=dQU (S:=64468) (J:=4776) (h:=h) he' hor'
  q.law q.graph q.asH q.hx q.hy q.ha (ha.trans (by decide)) q.hb q.on₀
  (μ:=d27) hprice (by decide+kernel) (by decide+kernel)
  q.hs q.agree hlf (d8l hl hu) hlo (by decide:0<2127239393) hB
  (Or.inl (by decide:88021<5*17605)) hpay hfee
 apply hbound.trans_le
 rw[←hzb]
 change 2130706433*z.M+2900*2130706433*z.b≤_
 have hb₀:=hz.2.2.1
 unfold a5l.M
 omega
end ahk.Geo.ahm.ahl.dZv
end
end
end
