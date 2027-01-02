import ProximityPrize.SubmissionLower.SexticWide
import ProximityPrize.SubmissionLower.UpperBid20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
set_option synthInstance.maxHeartbeats 180000
section
-- Restored from the verified 71.17 sextic pivot geometry.
namespace ahk.Geo.ahm.dRh.d5j
structure Page where
 D:ℕ
 W:ℕ
 B:ℕ
 lo:ℕ
 hi:ℕ
 M:ℕ
 top:ℕ
 τ:ℕ
 c:ℕ
 cut:ℕ
 step:ℕ
 di:ℕ
 dj:ℕ
 stop:ℕ
namespace Page
def aPM:ℕ:=1000000000000000000000000000000000000000000
def kcV(x y:ℕ):=(x+y-1)/y
def kgt(a:Page)(D T m l:ℕ):Bool:=
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 let target:=a.M*m*m*1000*1024^2
 let cross:=D*T*(1024-l)
 let edge:=(T+1)*m*1000*1024^2
 decide (D<2130706433) && decide (l≤1024) && decide (q<10000) &&
  ((decide (cross*(K*1024+2000*l)+edge<target) ||
   decide (cross*(K*1024+1127*l)+3*edge<target)) ||
   decide (q≤680∧0<l∧cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
    target*1024+cross*(5200*l*1024)))
def anp(a:Page)(i j m δ l:ℕ):ℕ:=
 let x:=a.D-6*i-j
 let y:=a.W-i-2*j
 let t:=min (a.D-6*i) ((a.W-i)/2)-j
 let g:=min (y+min (t-j) δ) (x+2*t)
 let D:=x+5*g
 let T:=a.B+a.hi*(g-i)-a.lo*(i-g)
 if kgt a D T (a.cut+m+1) l then
  if l=0 then 0 else D*T*l*l+(T+1)*1024^2
 else aPM
/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance(z aE7:ℕ):ℕ:=
 let w:=z/2048
 if w=1 then 1 else
  let u:=w%8
  if u=7 then w/8 else
   (w/8)*2048+(if u=6 then 0 else 2*(z%2048)+1-aE7-u)
def scan(a:Page)(i j:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>aPM
 | n+1,m,z,aE7=>
  let cap:=min (a.D-6*i) ((a.W-i)/2)-j
  if z=1 then anp a i j m cap 0
  else
   let δ:=min cap (2*((a.τ*(m+a.step)-1)/a.c))
   a.step*anp a i j m δ (z%2048)+scan a i j n (m+a.step) (advance z aE7) (z%2048)
def row(a:Page)(i:ℕ):ℕ→ List ℕ→ℕ
 | j,[]=>if min (a.D-6*i) ((a.W-i)/2)<j then 0 else aPM
 | j,z::zs=>
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (min (a.D-6*i) ((a.W-i)/2)+1-j)
  a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows(a:Page):ℕ→ List (List ℕ)→ℕ
 | _,[]=>0
 | i,z::zs=>a.row i 0 z+a.rows (i+a.di) zs
/-- A finite sequence of disjoint row checks. The geometric interpretation
is proved once in the pricing argument. -/
inductive d06(a:Page):ℕ→ℕ→ℕ→ Prop where
 | gather {i j v:ℕ} (w:List (List ℕ))
   (ht:a.rows i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
   d06 a i j v
 | append {i j k u v:ℕ} (l:d06 a i j u) (r:d06 a j k v):d06 a i k (u+v)
end Page
end ahk.Geo.ahm.dRh.d5j
end
section
-- Restored from the verified 71.17 sextic pivot geometry.
noncomputable section
namespace ahk.Geo.ahm.dRh.d5j
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
section
variable{i j k τ t c cut p M m n R₀ d e:ℕ}{μ:ℚ}{q:baG}
structure Table(q:baG) (i τ c cut p M R₀:ℕ) (μ:ℚ) (b:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤b j m
 agx:∀j k m:ℕ,j≤k→k≤limit q i→c*(k-j)<τ*(m+1) →
  let r:=q.sizes i (min (limit q i) (2*k)) j
  r 1<p∧aiT μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m<R₀ then b j m else 0)
theorem Table.wide{b:ℕ→ℕ→ℚ}(tab:Table q i τ c cut bb9 M R₀ μ b)
  (hc:0<c)(hu:0<τ)(hw:q.dQT<bb9)(t:ℕ):
  nm8 q i τ t c cut bb9 M R₀ μ b:=by
 refine⟨tab.nonneg,?_⟩
 intro n hn
 let k:=min (limit q i) ((n-start i τ t cut)/c)
 let m:=fun j=>(n-(start i τ t cut+c*j))/τ
 have hk:k≤limit q i:=min_le_left _ _
 have hh (j:ℕ) (hj:j≤k):=kfs (q:=q) hc hu hn hj
 have hp (j:ℕ) (hj:j≤k):=tab.agx j k (m j) hj hk (hh j hj).2.2.1
 have hprice (j:ℕ) (hj:j≤k):=(hp j hj).2
 unfold aiT at hprice
 choose! u s hs using hprice
 have hkd:k≤q.depth i:=hk.trans (min_le_left _ _)
 have hkw:2*k≤q.agE i:=by unfold limit at hk;omega
 let row:d4R q i τ t c (n+1) bb9 M μ:=
  ⟨k,fun j=>cut+m j+1,u,s,hkd,hkw,fun j hj=>d4K
   (by unfold baG.agE at hkw;omega),fun j hj=>(hh j hj).2.2.2,
   fun j hj=>(hp j hj).1,fun _ _=>Nat.succ_pos _,fun j hj=>(hs j hj).1,
   fun j hj=>(hs j hj).2.1,fun j hj=>(hs j hj).2.2.1,fun j hj=>(hs j hj).2.2.2.1⟩
 refine⟨row,rfl,?_⟩
 unfold d4R.pay rGJ residual
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
  (fun j hj _=>dZB (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
 apply sum_le_sum
 intro j hj
 have hj':j≤k:=Nat.le_of_lt_succ (mem_range.mp hj)
 refine(hs j hj').2.2.2.2.trans ?_
 have hn':=tab.nonneg j (hj'.trans hk)
 split
 next h=>exact dZA hn' h (hh j hj').1 (hh j hj').2.1
 exact dZB hn' _ _ _
end
section
variable{i j i₀ j₀ k m τ c c₀ τ₀ p lo hi δ b g:ℕ}{q:baG}
/-- Maximal shift in a rectangle whose normal level is at most m.
The right endpoint is open, which saves one at exact quotients. -/
def aL8(q:baG)(i j δ:ℕ):=
 let t:=limit q i-j
 min (q.agE i-2*j+min (t-j) δ) (q.depth i-j+2*t)
def kdS(q:baG)(i j δ:ℕ):=q.depth i-j+5*aL8 q i j δ
private lemma kgw{a b c d:ℕ}(h:a≤b)(k:c≤d):a-d≤b-c:=by omega
theorem kf8(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.dQT+q.dQT/2)≤p)(hb:q.b*i<q.B)
  (hi₀:i₀≤ i)(hj₀:j₀≤j)(hk:k≤limit q i)(hδ:k-j-j≤δ):
  let r:=q.sizes i k j
  r 1<p∧r 0≤kdS q i₀ j₀ δ∧r 1+p*r 2≤p*kgE q.B lo hi i₀ (aL8 q i₀ j₀ δ):=by
 have hw:q.agE i≤q.agE i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.dQT
 have hd:q.depth i≤q.depth i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.dQS
 let g:=width (q.depth i) (q.agE i) j (k-j)
 have hlim:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
 have hk':k≤limit q i₀:=hk.trans hlim
 have hle:k-j≤limit q i₀-j₀:=kgw hk' hj₀
 have hg:g≤aL8 q i₀ j₀ δ:=by
  unfold g aL8 width
  exact min_le_min
   (Nat.add_le_add (kgw hw (Nat.mul_le_mul_left _ hj₀)) (le_min (kgw hle hj₀) hδ))
   (Nat.add_le_add (kgw hd hj₀) (Nat.mul_le_mul_left _ hle))
 have hg':g≤q.dQT+q.dQT/2:=by
  have hw':q.agE i≤q.dQT:=Nat.sub_le _ _
  have hk'':k≤q.dQT/2:=(le_trans hk (min_le_right _ _)).trans (Nat.div_le_div_right hw')
  exact le_trans (min_le_left _ _) (Nat.add_le_add ((Nat.sub_le _ _).trans hw')
   ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hk'')))
 have hc:=Nat.mul_le_mul_left q.a hg'
 have ht:=kgF hl hu hi₀ hb hg
 have hr:q.left i+q.a*g<p:=by unfold baG.left;omega
 change q.left i+q.a*g<p∧q.depth i-j+5*g≤kdS q i₀ j₀ δ ∧
  q.left i+q.a*g+p*(q.right i+q.b*g)≤_
 refine⟨hr,?_,?_⟩
 · exact Nat.add_le_add (kgw hd hj₀) (Nat.mul_le_mul_left _ hg)
 refine le_trans ?_ (Nat.mul_le_mul_left p ht)
 rw[Nat.mul_succ]
 unfold baG.right
 omega
end
section
variable{i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h:ℕ}{q:baG}{μ:ℚ}
/-- A test at the bottom left corner of one cell, with any safe upper
bound on the vertical displacement. The zero-angle continuation can cover
all remaining normal orders. -/
def Covers(q:baG)(lo hi τ₀ c₀ cut p M h i j m v:ℕ):Prop:=
 ∃i₀ j₀ m₀ δ l u K:ℕ,i₀≤ i∧j₀≤j∧m₀≤ m ∧
  (2*shift τ₀ c₀ m≤δ∨limit q i₀-j₀≤δ) ∧
  let d:=kdS q i₀ j₀ δ
  let e:=kgE q.B lo hi i₀ (aL8 q i₀ j₀ δ)
  apZ d e (cut+m₀+1) M p h l u K∧units d e l≤v
theorem dQ4(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.dQT+q.dQT/2)≤p)(hb:q.b*i<q.B)
  (hc₀:0<c₀)(hc:0<c)(ht:τ*c₀≤τ₀*c)
  (hm:0≤μ)(hr:μ≤rate p h)(b:ℕ→ℕ→ℕ)
  (hcell:∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p M h i j m
   (if m<R₀ then b j m else 0)):
  Table q i τ c cut p (p*M) R₀ μ (fun j m=>dQ8 p (b j m)):=by
 refine⟨fun _ _ _ _=>by unfold dQ8;positivity,?_⟩
 intro j k m hj hk ad3
 obtain⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩:=hcell j (hj.trans hk) m
 have hs:min (limit q i) (2*k)-j-j≤δ:=by
  rcases hδ with hδ|hδ
  · have hx:=shift_le ht hc hc₀ ad3;omega
  · have hd:q.depth i≤q.depth i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.dQS
    have hw:q.agE i≤q.agE i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.dQT
    have hx:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
    omega
 obtain⟨hA,hD,hE⟩:=kf8 hl hu ha ha' hb hi₀ hj₀ (min_le_left _ _) hs
 refine⟨hA,?_⟩
 obtain⟨u',s',hu',hl',ha'',hc',hpay⟩:=
  a.khv.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
 refine⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hv
 have h₂:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
  (by norm_num:(0:ℚ)≤1024^2)
 by_cases hh:m<R₀
 · simpa[hh,dQ8] using h₂
 simpa[hh] using h₂
end
end ahk.Geo.ahm.dRh.d5j
end
noncomputable section
namespace ahk.Geo.ahm.dRh.d5j.Page
set_option backward.isDefEq.respectTransparency false
section
open baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry ProximityPrize.Benchmark
open scoped Classical
variable{a:Page}{q:baG}{D T m l i j i₀ j₀ n δ:ℕ}
theorem kcW(x y:ℕ)(hy:0<y):x≤kcV x y*y:=by
 unfold kcV
 have h:=(Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
 rw[Nat.succ_mul] at h
 omega
theorem kgu(hm:0< m)(ht:a.kgt D T m l=true):
  ∃q K:ℕ,apZ D T m a.M bb9 a.top l q K:=by
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 simp only[kgt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨hd,hl⟩,hq⟩,ht⟩:=ht
 refine⟨q,K,hm,hd,hl,hq,le_max_left _ _,?_,?_,?_⟩
 · have hy:0<y:=Nat.sub_pos_of_lt hq
   exact le_trans (kcW _ (y^2) (by positivity)) (Nat.mul_le_mul_right _ (le_max_right _ _))
 · have hx:=kcW ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000)
    (129*2130706433*m*1024^2) (by positivity)
   change _≤q*129*2130706433*m*1024^2
   simpa only[q,mul_assoc] using hx
 · rcases ht with (h|h)|h
   · exact Or.inl (Or.inl h)
   · left
     right
     change D*T*(1024-l)*(K*1024+1127*l)+3*((T+1)*m*1000*1024^2)<a.M*m*m*1000*1024^2 at h
     linarith only[h]
   · exact Or.inr h
structure Matches(a:Page) (q:baG):Prop where
 six:q.x=6
 linear:q.y=1
 total:q.dQS=a.D
 agE:q.dQT=a.W
 tags:q.B=a.B
def cap(a:Page)(i:ℕ):=min (a.D-6*i) ((a.W-i)/2)
theorem Matches.max(h:a.Matches q)(i:ℕ):limit q i=a.cap i:=by
 simp only[limit,cap,baG.depth,baG.agE,h.six,h.linear,h.total,h.agE,one_mul]
def kfd(a:Page)(q:baG)(i j n v:ℕ):=
 Covers q a.lo a.hi a.τ a.c a.cut bb9 a.M a.top i j n v
theorem kf9(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(hm:m≤n)
  (hd:δ≤a.cap i₀-j₀)(hd':2*shift a.τ a.c n≤δ∨a.cap i₀-j₀≤δ)
  (ht:a.anp i₀ j₀ m δ l<aPM):
  a.kfd q i j n (a.anp i₀ j₀ m δ l):=by
 let x:=a.D-6*i₀-j₀
 let y:=a.W-i₀-2*j₀
 let t:=a.cap i₀-j₀
 let g:=min (y+min (t-j₀) δ) (x+2*t)
 let D:=x+5*g
 let T:=a.B+a.hi*(g-i₀)-a.lo*(i₀-g)
 have hx:aL8 q i₀ j₀ δ=g:=by
  simp only[aL8,h.max,baG.agE,baG.depth,h.total,h.agE,h.six,h.linear,one_mul]
  rfl
 have hy:kdS q i₀ j₀ δ=D:=by rw[kdS,hx,baG.depth,h.total,h.six]
 have hz:kgE q.B a.lo a.hi i₀ (aL8 q i₀ j₀ δ)=T:=by rw[hx,h.tags];rfl
 have ht':a.kgt D T (a.cut+m+1) l=true:=by
  change (if a.kgt D T (a.cut+m+1) l then units D T l else aPM)<aPM at ht
  split at ht
  · assumption
  exact False.elim ((lt_irrefl aPM) ht)
 obtain⟨u,K,hs⟩:=kgu (Nat.succ_pos _) ht'
 refine⟨i₀,j₀,m,δ,l,u,K,hi,hj,hm,by rw[h.max];exact hd',?_⟩
 dsimp only
 rw[hy,hz]
 refine⟨hs,?_⟩
 change units D T l≤ if a.kgt D T (a.cut+m+1) l then units D T l else aPM
 rw[ite_eq_left ht']
end
section
open Finset
open scoped Classical
section
variable{a:Page}{q:baG}{i j i₀ j₀ m n u v:ℕ}
def length(a:Page):=144*a.step
def gaW(a:Page)(q:baG)(i j m v:ℕ):Prop:=
 ∃b:ℕ→ℕ,(∑k∈range a.length,b k)≤v ∧
  ∀k,m≤k→a.kfd q i j k (if k<a.length then b k else 0)
theorem kfd.mono(h:a.kfd q i j n u)(hu:u≤v):a.kfd q i j n v:=by
 obtain⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩:=h
 exact⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩
theorem gaW.extend(h:a.gaW q i j (m+a.step) v)(hm:m+a.step≤a.length)
  (hs:∀k,m≤k→k< m+a.step→a.kfd q i j k u):
  a.gaW q i j m (a.step*u+v):=by
 obtain⟨b,hb,hd⟩:=h
 let r:=fun k=>if k∈Ico m (m+a.step) then u else 0
 refine⟨fun k=>r k+b k,?_,?_⟩
 · rw[sum_add_distrib]
   refine Nat.add_le_add ?_ hb
   unfold r
   rw[←sum_filter]
   have hx:(range a.length).filter (fun k=>k∈Ico m (m+a.step))=Ico m (m+a.step):=by
    ext k
    simp only[mem_filter,mem_range,mem_Ico]
    omega
   rw[hx,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left]
 intro k hk
 by_cases h:k< m+a.step
 · rw[ite_eq_left (h.trans_le hm)]
   apply(hs k hk h).mono
   dsimp only[r]
   rw[ite_eq_left (mem_Ico.mpr ⟨hk,h⟩)]
   omega
 refine(hd k (by omega)).mono ?_
 split
 · exact Nat.le_add_left _ _
 · exact le_rfl
theorem aSh(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(ha:0<a.step)
  (f m z aE7:ℕ)(hm:m+f*a.step≤a.length)
  (ht:a.scan i₀ j₀ f m z aE7<aPM):
  a.gaW q i j m (a.scan i₀ j₀ f m z aE7):=by
 induction f generalizing m z aE7 with
 | zero=>rw[scan] at ht;exact False.elim ((lt_irrefl _) ht)
 | succ f ih=>
  let t:=a.cap i₀-j₀
  let δ:=min t (2*((a.τ*(m+a.step)-1)/a.c))
  rw[scan] at ht ⊢
  by_cases hz:z=1
  · simp only[hz,ite_true] at ht ⊢
    refine⟨fun _=>0,by simp,?_⟩
    intro k hk
    simp only[ite_self]
    have hy:=kf9 h hi hj hk (le_rfl:t≤a.cap i₀-j₀) (Or.inr le_rfl) ht
    have he:a.anp i₀ j₀ m t 0=0:=by
     change a.anp i₀ j₀ m t 0<aPM at ht
     simp only[anp,ite_true] at ht ⊢
     split at ht
     next hx=>simp only[hx,ite_true]
     exact False.elim ((lt_irrefl _) ht)
    rwa[he] at hy
  · simp only[hz,ite_false] at ht ⊢
    rw[Nat.succ_mul] at hm
    have hs:a.anp i₀ j₀ m δ (z%2048)<aPM:=
     lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
    refine gaW.extend (ih (m+a.step) (advance z aE7) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
     (by omega) ?_
    intro k hk hk'
    refine kf9 h hi hj hk (min_le_left _ _) ?_ hs
    have hh:shift a.τ a.c k≤(a.τ*(m+a.step)-1)/a.c:=
     Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
    unfold cap
    omega
end
section
variable{a:Page}{q:baG}{i j x m v:ℕ}
def least(a:Page)(q:baG)(i j:ℕ):=
 sInf {v | a.gaW q i j 0 v∨aPM≤v}
theorem kd8(h:a.least q i j<aPM):a.gaW q i j 0 (a.least q i j):=by
 have hne:{v | a.gaW q i j 0 v∨aPM≤v}.Nonempty:=⟨aPM,Or.inr le_rfl⟩
 exact(show a.gaW q i j 0 (a.least q i j)∨aPM≤a.least q i j from
  Nat.sInf_mem hne).resolve_right h.not_ge
theorem least_le(h:a.Matches q)(ha:0<a.step)(hi:i≤x){y:ℕ}(hj:j≤y)(z:ℕ):
  a.least q x y≤a.scan i j 144 0 z 0:=by
 apply Nat.sInf_le
 by_cases hn:a.scan i j 144 0 z 0<aPM
 · exact Or.inl (aSh h hi hj ha 144 0 z 0 (by unfold length;omega) hn)
 exact Or.inr (le_of_not_gt hn)
theorem kgH{n j r w u:ℕ}(f:ℕ→ℕ)(hn:n≤u)
  (h:∀y,j≤y→f y≤w):
  ∑y∈Ico j n,f y≤w*min r (u-j) + ∑y∈Ico (j+r) n,f y:=by
 by_cases hj:j≤n
 · let b:=min (j+r) n
   have hb:j≤b:=le_min (Nat.le_add_right _ _) hj
   have hc:b≤n:=min_le_right _ _
   rw[←sum_Ico_consecutive _ hb hc]
   apply Nat.add_le_add
   · calc
      _≤ ∑_∈Ico j b,w:=sum_le_sum fun _ hy=>h _ (mem_Ico.mp hy).1
      _=w*(b-j):=by rw[sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
      _≤_:=Nat.mul_le_mul_left w (by unfold b;omega)
   · by_cases ht:j+r≤n
     · simp[b,min_eq_left ht]
     simp[b,min_eq_right (le_of_not_ge ht)]
 · rw[Ico_eq_empty_of_le (by omega:n≤j),sum_empty]
   exact Nat.zero_le _
theorem kcd(a:Page)(hi:i≤x):a.cap x≤a.cap i:=by
 unfold cap;omega
theorem kfN(h:a.Matches q)(ha:0<a.step)(hi:i≤x)(w:List ℕ)(j:ℕ)
  (hr:a.row i j w<aPM):
  (∑y∈Ico j (a.cap x+1),a.least q x y)*min a.di (a.stop-i)≤a.row i j w:=by
 induction w generalizing j with
 | nil=>
  rw[row] at hr ⊢
  split at hr
  next hh=>
   have hx:a.cap i<j:=hh
   rw[Ico_eq_empty_of_le (Nat.succ_le_of_lt ((kcd a hi).trans_lt hx)),sum_empty,zero_mul]
   exact Nat.zero_le _
  exact False.elim ((lt_irrefl _) hr)
 | cons z zs ih=>
  rw[row] at hr ⊢
  have hh:=kgH (r:=a.dj) (a.least q x) (Nat.succ_le_succ (kcd a hi))
   (fun y hy=>least_le h ha hi (j:=j) hy z)
  refine le_trans (Nat.mul_le_mul_right _ hh) ?_
  rw[Nat.add_mul]
  exact Nat.add_le_add (by unfold cap;apply le_of_eq;ring)
   (ih _ ((Nat.le_add_left _ _).trans_lt hr))
end
section
variable{a:Page}{q:baG}{i j k u v:ℕ}
def line(a:Page)(q:baG)(i:ℕ):= ∑y∈range (a.cap i+1),a.least q i y
theorem ked(h:a.Matches q)(ha:0<a.step)(w:List ℕ)(i:ℕ)
  (hr:a.row i 0 w<aPM):
  ∑x∈Ico i (min a.stop (i+a.di)),a.line q x≤a.row i 0 w:=by
 let n:=min a.di (a.stop-i)
 have hn: #(Ico i (min a.stop (i+a.di)))=n:=by rw[Nat.card_Ico];unfold n;omega
 by_cases h₀:n=0
 · rw[card_eq_zero.mp (hn.trans h₀),sum_empty];exact Nat.zero_le _
 apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
 rw[Finset.sum_mul]
 calc
  _≤ ∑_∈Ico i (min a.stop (i+a.di)),a.row i 0 w:=by
   apply sum_le_sum
   intro x hx
   have hh:=kfN h ha (mem_Ico.mp hx).1 w 0 hr
   have he:Ico 0 (a.cap x+1)=range (a.cap x+1):=by ext;simp
   rw[he] at hh
   exact hh
  _=_:=by rw[sum_const,hn,smul_eq_mul,mul_comm]
theorem kfO(h:a.Matches q)(ha:0<a.step)(w:List (List ℕ))(i:ℕ)
  (hr:a.rows i w<aPM):
  ∑x∈Ico i (min a.stop (i+a.di*w.length)),a.line q x≤a.rows i w:=by
 induction w generalizing i with
 | nil=>
  rw[List.length_nil,mul_zero,add_zero,Ico_eq_empty_of_le (min_le_right _ _),sum_empty]
  exact Nat.zero_le _
 | cons w ws ih=>
  rw[rows] at hr ⊢
  have h₁:=ked h ha w i ((Nat.le_add_right _ _).trans_lt hr)
  have h₂:=ih (i+a.di) ((Nat.le_add_left _ _).trans_lt hr)
  rw[List.length_cons,Nat.mul_succ,show i+(a.di*ws.length+a.di)=i+a.di+a.di*ws.length by omega]
  by_cases ht:i+a.di≤a.stop
  · rw[min_eq_right ht] at h₁
    rw[←sum_Ico_consecutive _ (Nat.le_add_right i a.di) (le_min ht (Nat.le_add_right _ _))]
    exact Nat.add_le_add h₁ h₂
  · rw[min_eq_left (by omega:a.stop≤ i+a.di+a.di*ws.length)]
    rw[min_eq_left (by omega:a.stop≤ i+a.di)] at h₁
    exact h₁.trans (Nat.le_add_right _ _)
def dQz(a:Page)(i j v:ℕ):Prop:=
 i≤j∧ ∀q,a.Matches q→ ∑x∈Ico i j,a.line q x≤v
theorem gather(w:List (List ℕ))
  (ht:a.rows i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
  a.dQz i j v:=by
 obtain⟨h,hv,ha,hij,hj,hk⟩:=ht
 refine⟨hij,fun q hq=>le_trans ?_ ((kfO hq ha w i (h.trans_lt hv)).trans h)⟩
 apply sum_le_sum_of_subset
 intro x hx
 simp only[mem_Ico,lt_min_iff] at hx ⊢
 omega
theorem dQz.append(h:a.dQz i j u)(h':a.dQz j k v):a.dQz i k (u+v):=by
 refine⟨h.1.trans h'.1,fun q hq=> ?_⟩
 rw[←sum_Ico_consecutive _ h.1 h'.1]
 exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)
theorem d06.dLS(h:a.d06 i j v):a.dQz i j v:=by
 induction h with
 | gather w ht=>exact Page.gather w ht
 | append _ _ hl hr=>exact hl.append hr
end
section
variable{a:Page}{q:baG}{i j k u v I₀:ℕ}
theorem dQz.aEm(h:a.dQz 0 a.stop v)(hv:v<aPM)
  (hq:a.Matches q)(hi:I₀≤a.stop):
  ∃b:ℕ→ℕ→ℕ→ℕ,kgy q I₀ a.length b≤v ∧
   ∀i<I₀, ∀j≤limit q i, ∀m,a.kfd q i j m (if m<a.length then b i j m else 0):=by
 have hh: ∑x∈range I₀,a.line q x≤v:=by
  refine le_trans ?_ (h.2 q hq)
  apply sum_le_sum_of_subset
  intro x hx
  exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
 have aKV (i:ℕ) (hi:i<I₀) (j:ℕ) (hj:j≤limit q i):
   a.gaW q i j 0 (a.least q i j):=by
  rw[hq.max] at hj
  have hx:a.line q i≤ ∑x∈range I₀,a.line q x:=
   single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr hi)
  have hy:a.least q i j≤a.line q i:=
   single_le_sum (f:=a.least q i) (fun _ _=>Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  exact kd8 (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
 unfold gaW at aKV
 choose! b hb hc using aKV
 refine⟨b,?_,fun i hi j hj m=>hc i hi j hj m (Nat.zero_le _)⟩
 apply le_trans _ hh
 apply sum_le_sum
 intro i hi
 unfold line
 rw[←hq.max]
 exact sum_le_sum fun j hj=>hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))
open baw.avW.Mixed baw.avW ProximityPrize.Benchmark
variable{h J S τ c fee:ℕ}
structure Within(a:Page) (q:baG) (τ c I₀ fee:ℕ):Prop where
 dQ2:a.Matches q
 positive:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:a.lo≤q.b
 high:q.b≤a.hi
 bound:I₀≤a.stop
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<6*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<a.c
 agt:0<c
 af6:τ*a.c≤a.τ*c
 cost:bb9*a.M+5000*bb9*q.b≤fee*100000000000000
def dRe(a:Page)(q:baG)(τ t c I₀ v:ℕ):=
 1024^2*(t*dQW q I₀+τ*a.cut*dQO q 0 0+c*dRd q)+6*τ*bb9*v
end
end
end ahk.Geo.ahm.dRh.d5j.Page
end
end
section
-- Restored from the verified 71.17 sextic pivot geometry.
section
open Finset
open ahk.Geo.ahm.ahl (blocks dQM)
namespace ahk.Geo.ahm.dRh
namespace hIW
open Finset
def aL6(a b n:ℕ):=
 n*(6*a*(a+1)+3*b*(2*a+1)*(n-1)+b*b*(n-1)*(2*n-1))
theorem nP4(a b n:ℕ):
  aL6 a b n=6*∑k∈range n,(a+b*k)*(a+b*k+1):=by
 induction n with
 | zero=>simp[aL6,mul_assoc]
 | succ n ih=>
  rw[sum_range_succ,mul_add,←ih]
  cases n with
  | zero=>simp[aL6,mul_assoc]
  | succ n=>
   unfold aL6
   rw[show n+1+1-1=n+1 by omega,show n+1-1=n by omega,
    show 2*(n+1)-1=2*n+1 by omega,show 2*(n+1+1)-1=2*(n+1)+1 by omega]
   ring
theorem t4p(k v:ℕ):
  2*(∑j∈range k,min (j+1) v)+(k-v)*((k-v)+1)=k*(k+1):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[sum_range_succ,mul_add]
  by_cases hv:k<v
  · rw[min_eq_left (by omega:k+1≤v),show k+1-v=0 by omega]
    rw[show k-v=0 by omega] at ih
    nlinarith
  · rw[min_eq_right (by omega:v≤k+1),show k+1-v=k-v+1 by omega]
    have hm:k-v+v=k:=by omega
    nlinarith
def unit(d w j k:ℕ):ℕ:=
 if j≤k∧k+2≤2*j∧w-2*k+5≤d-k then
  min (3*j) (d-k+5*(w-2*k)+1)
 else 0
theorem one(d w L k:ℕ)(hl:k≤L)(hd:k≤d)(hw:2*k≤w)
  (ha:w+5-d≤k):
  108*(k*(k+1))≤72*(∑j∈range L,unit d w (j+1) k) +
   27*((k+2)*(k+3)) +
   12*((14*k-(d+5*w-2))*((14*k-(d+5*w-2))+1)):=by
 let v:=(d-k+5*(w-2*k)+1)/3
 let q:=(k+1)/2
 have hq:q≤k:=by unfold q;omega
 have ajE:(∑j∈range k,if j<q then j+1 else 0) =
   ∑j∈range q,min (j+1) q:=by
  rw[←Finset.sum_filter]
  have he:(range k).filter (fun j=>j<q)=range q:=by
   ext j
   simp only[mem_filter,mem_range]
   omega
  rw[he]
  apply sum_congr rfl
  intro j hj
  exact(min_eq_left (show j+1≤q from mem_range.mp hj)).symm
 have h:3*(∑j∈range k,min (j+1) v) ≤
   (∑j∈range k,unit d w (j+1) k)+3*(∑j∈range q,min (j+1) q):=by
  rw[←ajE,mul_sum,mul_sum, ←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw[mem_range] at hj
  by_cases hqj:j<q
  · rw[if_pos hqj]
    omega
  rw[if_neg hqj]
  unfold unit
  rw[if_pos (by unfold q at hqj;omega)]
  unfold v
  omega
 have hl':(∑j∈range k,unit d w (j+1) k)≤ ∑j∈range L,unit d w (j+1) k:=
  Finset.sum_le_sum_of_subset (range_mono hl)
 have hv':9*((k-v)*((k-v)+1)) ≤
   (14*k-(d+5*w-2))*((14*k-(d+5*w-2))+1):=by
  by_cases hn:k-v=0
  · rw[hn,zero_mul,mul_zero];omega
  have hv:3*(k-v)+1≤14*k-(d+5*w-2):=by unfold v at *;omega
  calc
   _≤(3*(k-v)+1)*(3*(k-v)+1+1):=by
    rw[show(3*(k-v)+1)*(3*(k-v)+1+1)=9*((k-v)*((k-v)+1))+2 by ring]
    omega
   _≤_:=Nat.mul_le_mul hv (Nat.add_le_add_right hv 1)
 have hq':=Nat.mul_le_mul (show 2*q≤k+2 by unfold q;omega)
  (show 2*(q+1)≤k+3 by unfold q;omega)
 rw[show 2*q*(2*(q+1))=4*(q*(q+1)) by ring] at hq'
 have h₁:=t4p k v
 have h₂:=t4p q q
 rw[Nat.sub_self,zero_mul,add_zero] at h₂
 omega
def lower(d w:ℕ):ℕ:=
 let a:=w+5-d
 let T:=d+5*w-2
 let b:=max a (T/14+1)
 let U:=min d (w/2)+1
 (36*aL6 a 1 (U-a)-9*aL6 (a+2) 1 (U-a)-4*aL6 (14*b-T) 14 (U-b))/36
theorem t4o(d w L:ℕ)(hl:min d (w/2)≤L):
  lower d w≤4*(∑k∈range (min d (w/2)+1), ∑j∈range L,unit d w (j+1) k):=by
 let a:=w+5-d
 let T:=d+5*w-2
 let b:=max a (T/14+1)
 let U:=min d (w/2)+1
 let g (k:ℕ):= ∑j∈range L,unit d w (j+1) k
 have hq:aL6 a 1 (U-a)=6*(∑k∈Ico a U,k*(k+1)):=by
  simp[nP4,sum_Ico_eq_sum_range]
 have hj:aL6 (a+2) 1 (U-a)=6*(∑k∈Ico a U,(k+2)*(k+3)):=by
  rw[nP4,sum_Ico_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro k _
  rw[show a+2+1*k=a+k+2 by omega]
 have hb:aL6 (14*b-T) 14 (U-b)=6*(∑k∈Ico a U,(14*k-T)*((14*k-T)+1)):=by
  have he: ∑k∈Ico b U,(14*k-T)*((14*k-T)+1) =
    ∑k∈Ico a U,(14*k-T)*((14*k-T)+1):=by
   apply sum_subset
   · intro k hk
     simp only[mem_Ico] at *
     unfold b at *
     omega
   · intro k hk hn
     have h:14*k-T=0:=by
      simp only[mem_Ico] at hk hn
      unfold b at hn
      omega
     rw[h,zero_mul]
  rw[←he,nP4,sum_Ico_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro k _
  rw[show 14*(b+k)-T=14*b-T+14*k by unfold b;omega]
 have hSum:108*(∑k∈Ico a U,k*(k+1))≤72*(∑k∈Ico a U,g k)
   + 27*(∑k∈Ico a U,(k+2)*(k+3)) +
   12*(∑k∈Ico a U,(14*k-T)*((14*k-T)+1)):=by
  rw[mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro k hk
  rw[mem_Ico] at hk
  unfold U at hk
  exact one d w L k (by omega) (by omega) (by omega) hk.1
 have ht: ∑k∈Ico a U,g k≤ ∑k∈range U,g k:=by
  apply sum_le_sum_of_subset
  exact fun i hi=>mem_range.mpr (mem_Ico.mp hi).2
 change (36*aL6 a 1 (U-a)-9*aL6 (a+2) 1 (U-a)-4*aL6 (14*b-T) 14 (U-b))/36≤4*(∑k∈range U,g k)
 rw[hq,hj,hb]
 omega
theorem t4n(q:baG)(i:ℕ):
  lower (q.depth i) (q.agE i)*(q.A-q.a*i)*(q.B-q.b*i) ≤
   4*(∑j∈range (limit q 0),aqm q i (j+1)):=by
 have hL:min (q.depth i) (q.agE i/2)≤limit q 0:=by
  unfold limit baG.depth baG.agE
  omega
 have h:=t4o (q.depth i) (q.agE i) (limit q 0) hL
 have he (j k:ℕ):d49 q i j k =
   unit (q.depth i) (q.agE i) j k*(q.A-q.a*i)*(q.B-q.b*i):=by
  unfold d49 unit
  split<;>simp
 simp_rw [aqm,he,←Finset.sum_mul]
 rw[Finset.sum_comm,←mul_assoc,←mul_assoc]
 exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
end hIW
namespace hIW
def aid(D W A B a b n:ℕ):ℕ:=
 blocks (fun i=>lower (D-6*i) (W-i)*(A-a*i)*(B-b*i)) n
theorem hIY{D W A B a b ahi bhi n:ℕ}(ha:a≤ahi)(hb:b≤bhi)(hb₀:0<b):
  aid D W A B ahi bhi n ≤
   4*aln ⟨6,1,a,b,A,B,D,W⟩ (min n ((B-1)/b+1)):=by
 let f (i:ℕ):=lower (D-6*i) (W-i)*(A-ahi*i)*(B-bhi*i)
 have he: ∑i∈range (min n ((B-1)/b+1)),f i= ∑i∈range n,f i:=by
  apply sum_subset (range_mono (min_le_left _ _))
  intro i hi hno
  simp only[mem_range] at hi hno
  have hlt:B-1< i*b:=(Nat.div_lt_iff_lt_mul hb₀).mp (by omega)
  have:=Nat.mul_le_mul_right i hb
  rw[mul_comm i b] at hlt
  simp only[f,show B-bhi*i=0 by omega,mul_zero]
 rw[aid,dQM,←he,aln,mul_sum]
 apply sum_le_sum
 intro i _
 refine le_trans ?_ (t4n ⟨6,1,a,b,A,B,D,W⟩ i)
 simp only[f,baG.depth,baG.agE,one_mul]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right i ha) A))
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right i hb) B)
end hIW
end ahk.Geo.ahm.dRh
namespace ahk.Geo.ahm.dRh.hIW
open Finset
/-- The same two sums apply at every second-seed width in a lane. -/
def kBC(D W A a n u v:ℕ):Prop:=
 blocks (fun i=>lower (D-6*i) (W-i)*(A-a*i)) n=u ∧
 blocks (fun i=>lower (D-6*i) (W-i)*(A-a*i)*i) n=v
theorem kBC.close{D W A a n u v B b r:ℕ}
  (h:kBC D W A a n u v)(he:4*r+v*b≤u*B):
  4*r≤aid D W A B a b n:=by
 have h':u*B≤aid D W A B a b n+v*b:=by
  rcases h with ⟨rfl,rfl⟩
  rw[aid,dQM,dQM,dQM,sum_mul,sum_mul, ←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw[Nat.mul_assoc _ i b, ←Nat.mul_add,Nat.mul_comm i b]
  apply Nat.mul_le_mul_left
  omega
 exact Nat.le_of_add_le_add_right (he.trans h')
end ahk.Geo.ahm.dRh.hIW
end
end
section
set_option backward.isDefEq.respectTransparency false
open ahk.Geo.ahm.ahl (aaE dQV dQM)
namespace ahk.Geo.ahm.dRh.nfe
set_option backward.isDefEq.respectTransparency false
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
 dQY:q.dQS<6*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 agt:0<c
 af6:τ*c₀≤τ₀*c
 cost:bb9*M+5000*bb9*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,d5j.Covers q lo hi τ₀ c₀ cut bb9 M top i j m
  (if m<R₀ then b i j m else 0)
 bhu:36*(dQ9 q τ t c cut bb9 I₀ R₀ b:ℤ) <
  6*1024^2*principal S q.dQS q.dQT J (q.A-1) (q.B-1) h+36*6*1024^2*c*aln q I₀
variable{a:d5j.Page}{q:baG}{h J S τ c fee I₀ v:ℕ}
theorem dQZ(ok:a.dQz 0 a.stop v)(hv:v<d5j.Page.aPM)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.dRe q τ c c I₀ v:ℤ) <
   6*1024^2*baw.avW.Mixed.principal S q.dQS q.dQT J (q.A-1) (q.B-1) h+36*6*1024^2*c*aln q I₀):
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
 p:d5j.Page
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
 fui:ℕ
namespace a9d
def aSZ(r:a9d)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def ak5(r:a9d)(a b:ℕ):baG:=⟨6,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47207+h-2*m
def dQP(r:a9d)(h:ℕ):=3*(h-r.save)
def full(r:a9d):=baq (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:a9d):=r.dRc*r.A*r.p.B
def aEZ(r:a9d)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*aaL r.x r.J r.A r.p.B h -
  36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail-6*z*r.fui)+6*y*bb9*r.V)
def dcu(r:a9d):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<bb9∧r.A+r.ah*(r.p.W+r.p.W/2)≤bb9 ∧
 (r.p.D<6*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47207+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 bb9*r.p.M+5000*bb9*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5526∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178276+r.p.W ∧
 r.V<d5j.Page.aPM∧0<r.aEZ (max r.lo 1097:ℕ)∧0<r.aEZ r.p.top∧1097<r.p.top
instance (r:a9d):Decidable r.dcu:=by unfold dcu;infer_instance
structure aEg(r:a9d):Prop where
 atj:r.x.dQJ
 dLS:r.p.dQz 0 r.p.stop r.V
 aaE:ahl.aaE r.p.D r.p.W r.A r.p.B 6 r.al r.p.lo r.p.stop=r.F
 tails:dQV r.p.D r.p.W=r.dRc
 ready:r.dcu
 aKV:4*r.fui≤hIW.aid r.p.D r.p.W r.A r.p.B r.ah r.p.hi r.p.stop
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
end
end ahk.Geo.ahm.dRh.nfe
namespace ahk.Geo.ahm.dRh.nfe.a9d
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
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (5000*bb9) hb') (bb9*r.p.M)) hfee
end
section
theorem a4T(ok:r.aEg)(w:r.aj0 a b h m):
  36*(r.p.dRe (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) (r.aSZ b) r.V:ℤ) <
   6*1024^2*Mixed.principal r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h +
    36*6*1024^2*r.dQP h*aln (r.ak5 a b) (r.aSZ b):=by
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
  rw[d5j.Page.dRe,h₄,aen ok]
  push_cast
  have h₅:0≤(r.p.c:ℤ)+3*((h:ℤ)-r.lo):=by omega
  rw[h₂]
  gcongr
 unfold aEZ at hx
 dsimp only at hx
 have hb:0<b:=lt_of_lt_of_le ok.ready.2.2.2.2.1 w.tags.2.2.1
 have hsav:4*r.fui≤4*aln (r.ak5 a b) (r.aSZ b):=
  ok.aKV.trans (hIW.hIY w.tags.2.1 w.tags.2.2.2 hb)
 have hsav':(r.fui:ℤ)≤aln (r.ak5 a b) (r.aSZ b):=by omega
 have hsav'':=mul_le_mul_of_nonneg_left hsav' (show(0:ℤ)≤r.dQP h by omega)
 have h₂:(r.dQP h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
 rw[h₂] at hsav'' ⊢
 linarith only[hh,hx,hs,hsav'']
theorem dQ6(ok:r.aEg)(w:r.aj0 a b h m):
  ∃f,dQH (r.ak5 a b) (tangent h m) (r.dQP h) (r.dQP h) r.x.S r.J h r.p.cut (r.aSZ b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact dQZ ok.dLS hv (adG ok w) (a4T ok w)
end
end ahk.Geo.ahm.dRh.nfe.a9d
namespace ahk.Geo.ahm.dRh.nfe.dQA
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
end ahk.Geo.ahm.dRh.nfe.dQA
noncomputable section
namespace ahk.Geo.ahm.dRh.nfe
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ:Finset K}
variable{d A B τ t c d₀ w₀ cut R₀ I₀ M:ℕ}{μ:ℚ}
def Orthogonal(F:R)(H:Raw):Prop:=
 ∃G:Root F, ∃law:Law F (dZ8 H) (d0l H) (dZ5 H) G,
  letI:Fact (Irreducible (plane F)):=⟨law.dZ7⟩
  ∃L T den num:MvPolynomial (Fin 3) Ω,Data F H G (bbf F) (bbg F) L T den num ∧
   3≤degreeOf 0 den
/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem nm9(hor:Orthogonal F H)(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=6)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Γ,dZ2 (dZ9 τ t c) (point g s z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)(b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,nm8 (dRf F A B d₀ w₀) i τ t c cut bb9 M R₀ μ (b i))(H₀:ℕ)
  (hsurplus:aav (dRf F A B d₀ w₀) τ t c cut I₀ R₀ b-(c:ℚ)*aln (dRf F A B d₀ w₀) I₀ < ∑n∈range H₀,(finrank Ω (U n):ℚ)):
  Γ.card<M+5000*bb9*bbg F:=by
 obtain⟨G,law,Hg⟩:=hor
 letI:Fact (Irreducible (plane F)):=⟨law.dZ7⟩
 let ok (z:K):=Smooth F (dZ8 H) (dZ5 H) (point g s z)
 let good:=Γ.filter ok
 let bad:=Γ.filter fun z=> ¬ok z
 have hbad':=nnb hprice hμ hr (show bad⊆Γ from filter_subset _ _) l graph
  law asH (fun z hz=>on₀ z (mem_filter.mp hz).1) (fun z hz=>(mem_filter.mp hz).2) hx hy ha ha' hb
 have hbad:bad.card≤5000*bb9*bbg F:=by exact_mod_cast hbad'
 have hcount:good.card+bad.card=Γ.card:=card_filter_add_card_filter_not ok
 by_contra! hh
 obtain⟨Δ,hsub,hcard⟩:=exists_subset_card_eq (show M≤good.card by omega)
 have hΓ:Δ⊆Γ:=hsub.trans (filter_subset _ _)
 have hok (z:K) (hz:z∈Δ):Smooth F (dZ8 H) (dZ5 H) (point g s z):=
  (mem_filter.mp (hsub hz)).2
 apply hsurplus.not_ge
 obtain⟨L,T,den,num,gdata,hden⟩:=Hg
 exact nnc (Z₅:=point g s) (Y₂:=pair g s) (p:=bb9) law l gdata hx hy hden
  (fun z hz=>(hok z hz).1) (fun z hz=>(hok z hz).2) hc₀ ht hc (fun z _=>d0g g s z)
  (fun z _=>rfl) (pair_injective g s).injOn (d0f hprice hΓ) hμ U hU
  (fun n v hv z hz=>hon n v hv z (hΓ hz)) hend b (by rw[hcard];exact hpay) H₀
end ahk.Geo.ahm.dRh.nfe
end
namespace ahk.Geo.ahm.dRh.nfe
variable{q:baG}{τ t c cut p I₀ R₀:ℕ}
lemma nna{R:ℤ}{b:ℕ→ℕ→ℕ→ℕ}
  (h:36*(dQ9 q τ t c cut p I₀ R₀ b:ℤ) <
   6*1024^2*R+36*6*1024^2*c*aln q I₀):
  36*(aav q τ t c cut I₀ R₀ (fun i j m=>dQ8 p (b i j m)) -
   (c:ℚ)*aln q I₀)<(R:ℚ):=by
 have hh:36*(dQ9 q τ t c cut p I₀ R₀ b:ℚ) <
   6*1024^2*(R:ℚ)+36*6*1024^2*c*aln q I₀:=by exact_mod_cast h
 rw[kgq] at hh
 linarith only[hh]
end ahk.Geo.ahm.dRh.nfe
noncomputable section
namespace ahk.Geo.ahm.dRh.nfe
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
theorem dQU(hor:Orthogonal F H)(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=6)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:B₀.natDegree≤a+h)(hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<6*I₀∨w₀<I₀∨A≤bbf F*I₀∨B≤bbg F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,nm8 (dRf F A B d₀ w₀) i τ c c cut bb9 M R₀ μ (b i))
  (hsurplus:36*(aav (dRf F A B d₀ w₀) τ c c cut I₀ R₀ b-(c:ℚ)*aln (dRf F A B d₀ w₀) I₀) <
   (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+5000*bb9*bbg F:=by
 obtain⟨nh,U,u⟩:=dZQ (A-1) (B-1) agree hlift fit ht
 have hh:=fit.low
 refine nm9 hor l graph asH hx hy ha ha' hb on₀ hprice hμ hr (by omega) le_rfl u.cap
  (aLv g s U₀ A B d₀ w₀ τ c c) (fun _=>dRi F hA hB)
  (fun _ _ hv _ hz=>dQR _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply dQL
   simpa only[dRf,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.dRb) (by norm_num)
end
section
variable{τ₀ c₀ lo hi top fee:ℕ}
theorem dRa(hor:Orthogonal F H)(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=6)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:B₀.natDegree≤a+h)(hlift:dQC g s U₀ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate bb9 top)
  (rc:dQH (dRf F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.agt
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine dQU hor l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.dQY (fun i j m=>dQ8 bb9 (b i j m)) ?_ (nna rc.bhu)
 intro i hi'
 exact(d5j.dQ4 rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.agt rc.af6
  hμ hprice' (b i) (rc.cover i hi')).wide hc hτ rc.char c
end
section
variable{dQN:a9d}{m:ℕ}
/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem a9d.dQ1(hor:Orthogonal F H)(ok:dQN.aEg)(win:dQN.aj0 (bbf F) (bbg F) h m)
  (hx:bbh F=6)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178276≤(marks r (g z)).card)
  (he:B₀.natDegree≤a+h)(hlift:dQC g s U₀ h (a9d.tangent h m) (dQN.dQP h))
  (l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hprice':μ≤rate bb9 dQN.p.top):
  Γ.card<dQN.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=a9d.dQ6 ok win
 have hf:dRf F dQN.A dQN.p.B dQN.p.D dQN.p.W=dQN.ak5 (bbf F) (bbg F):=by
  simp only[dRf,hx,hy,a9d.ak5]
 rw[←hf] at hb'
 exact dRa hor l graph asH hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (a9d.fits ok win) (a9d.height ok win).1 b hprice' hb'
end
end ahk.Geo.ahm.dRh.nfe
end
namespace ahk.Geo.ahm.dRh.nfe
theorem nm7(D W A B a b:ℕ){n m:ℕ}(h:n≤ m):
  hIW.aid D W A B a b n≤hIW.aid D W A B a b m:=by
 rw[hIW.aid,hIW.aid,dQM,dQM]
 exact Finset.sum_le_sum_of_subset (Finset.range_mono h)
end ahk.Geo.ahm.dRh.nfe
end
