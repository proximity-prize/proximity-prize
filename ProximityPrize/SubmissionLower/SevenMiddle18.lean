import ProximityPrize.SubmissionLower.SixRate18
import ProximityPrize.SubmissionLower.DiscMark18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
open Aster71.Contact Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
variable{k:Type} [Field k][CharP k 2130706433]{ι:Type} [Fintype ι]{pin msg:ι→k}
 {H:Form k}{ν:Shape}{u t:ℕ}{μ:ι→ℕ}
theorem local_mid(hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)
  (hH:Raw.index H=u)(hf:fiber H ν≠0)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))(ht:3≤t)(ht':t≤5)
  (hmin:∀x∈H.support,ord x=u→t≤Harvest.size (Harvest.pos x)):
  ∀i,2*μ i+t≤2*ν.degree+mid (pin i) (msg i) (fiber H ν):=by
 intro i
 obtain⟨j,hj,he⟩:=mid_attain hf (pin i) (msg i)
 have hs:=(Harvest.na2t hu hν hw hH (fiber_coeff H ν) (hm i) hj ht ht' hmin).2.2
 omega
end Aster71.Disc18.Triad18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def tableDeep:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 7,0,5,(3,2,0),t=>if t=0 then 56 else if t=1 then 20 else if t=2 then 4 else 0
 | 7,0,5,(4,0,1),t=>if t=0 then 28 else if t=1 then 4 else if t=8 then 4 else 0
 | 7,0,5,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,5,(7,0,0),t=>if t=0 then 4 else 0
 | 7,1,5,(3,2,0),t=>if t=0 then -252 else if t=1 then -92 else if t=8 then -52 else if t=2 then -22 else if t=32 then -52 else if t=9 then -10 else if t=33 then -10 else if t=4 then 2 else 0
 | 7,1,5,(4,0,1),t=>if t=0 then 42 else if t=1 then 32 else if t=8 then 12 else if t=2 then 17 else if t=32 then 12 else if t=9 then 7 else if t=3 then 6 else if t=33 then 5 else if t=10 then 2 else if t=4 then 1 else 0
 | 7,1,5,(5,1,0),t=>if t=0 then -168 else if t=1 then -48 else if t=8 then -32 else if t=2 then -8 else if t=32 then -32 else if t=9 then -4 else if t=33 then -4 else 0
 | 7,1,5,(7,0,0),t=>if t=0 then -24 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 7,3,7,(7,0,0),t=>if t=0 then -24 else if t=1 then -20 else if t=8 then -16 else if t=2 then -16 else if t=32 then -12 else if t=9 then -12 else if t=3 then -12 else if t=16 then -8 else if t=33 then -8 else if t=10 then -8 else if t=4 then -8 else if t=40 then -4 else if t=17 then -4 else if t=34 then -4 else if t=11 then -4 else if t=5 then -4 else 0
 | 7,5,7,(7,0,0),t=>if t=0 then -24 else if t=1 then -20 else if t=8 then -20 else if t=2 then -16 else if t=32 then -20 else if t=9 then -16 else if t=3 then -12 else if t=16 then -16 else if t=33 then -16 else if t=10 then -12 else if t=4 then -8 else if t=40 then -16 else if t=17 then -12 else if t=34 then -12 else if t=11 then -8 else if t=5 then -4 else if t=64 then -16 else if t=24 then -12 else if t=41 then -12 else if t=18 then -8 else if t=35 then -8 else if t=12 then -4 else 0
 | _,_,_,_,_=>0
def deepRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (tableDeep u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem nDw1:deepRules 7 0 5 4=true:=by decide+kernel
theorem nDw2:deepRules 7 1 5 3=true:=by decide+kernel
theorem nDw3:deepRules 7 3 7 2=true:=by decide+kernel
theorem nDw4:deepRules 7 5 7 1=true:=by decide+kernel
theorem recover_deep{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:deepRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (tableDeep u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem nB2F[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:deepRules u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←pos_ord,head_pos,h₀]
  simpa only[head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=recover_deep hu h₀ hn hr
 have h₁:=probe_plus_diff hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+r≤ν.degree+z+j
 omega
theorem nb2V[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=7)(hH:Raw.index H=7)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=7→n≤size (pos x))
  (hn:5≤n):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+4≤ν.degree+2*z+j∧(7≤n→2*m+6≤2*(ν.degree+j)+3*z):=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have hh (k r t:ℕ) (ht:t≤n) (hx:deepRules 7 k t r=true)
   (hr:r≤7)(he':z=k):m+r≤ν.degree+z+j:=
  nB2F (Or.inr rfl) hν hw hH he hm hj
   (fun x h h'=>ht.trans (hmin x h h')) (by rw[←he'] at hx;exact hx) hr
 have h₀:=na2t (Or.inr rfl) hν hw hH he hm hj (n:=5)
  (by decide) (by decide) (fun x h h'=>hn.trans (hmin x h h'))
 change m+4≤ν.degree+2*z+j∧(7≤n→2*m+6≤2*(ν.degree+j)+3*z)
 by_cases h:z=0
 · have:=hh 0 4 5 hn nDw1 (by decide) h
   omega
 by_cases h:z=1
 · have:=hh 1 3 5 hn nDw2 (by decide) h
   omega
 by_cases h:z=3∧7≤n
 · have:=hh 3 2 7 h.2 nDw3 (by decide) h.1
   omega
 by_cases h:z=5∧7≤n
 · have:=hh 5 1 7 h.2 nDw4 (by decide) h.1
   omega
 omega
open Aster71.Disc18 Scalar7109.Discs
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem local_deep[CharP k 2130706433](hν:ν 0=0)(hw:ord ν=7)
  (hH:Raw.index H=7)(hf:fiber H ν≠0)
  (hm:∀i,Precision (pin i) (msg i) H (μ i))(hn:5≤n)
  (hmin:∀x∈H.support,ord x=7→n≤size (pos x)):
  LocalLaw pin msg μ H ν 10 ∧
  (7≤n→ ∀i,2*μ i+6≤2*ν.degree+Triad18.mid (pin i) (msg i) (fiber H ν)):=by
 constructor
 · intro i
   refine⟨(localLaw_of_precision (Or.inr rfl) hν hw hH hf hm i).1,?_⟩
   obtain⟨j,hj,he⟩:=attained hf (pin i) (msg i) 2
   have hs:=(nb2V hν hw hH (fiber_coeff H ν) (hm i) hj hmin hn).1
   rw[he]
   omega
 intro hn' i
 obtain⟨j,hj,he⟩:=Triad18.mid_attain hf (pin i) (msg i)
 have hs:=(nb2V hν hw hH (fiber_coeff H ν) (hm i) hj hmin hn).2 hn'
 omega
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxSeven18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
def minOrder(H:Form k)(n:ℕ):=
 ∀x∈H.support,ord x=7→n≤Harvest.size (Harvest.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=7):
  ∃ν:Shape,ν 0=0∧ord ν=7∧fiber H ν≠0 ∧
   3≤ν.degree∧ν.degree≤7∧minOrder H ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=7:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=7)
 obtain⟨y,hy,hmin⟩:=exists_min_image T (fun y=>Harvest.size (Harvest.pos y))
  ⟨x,mem_filter.mpr ⟨hx,hw⟩⟩
 obtain⟨hy,hv⟩:=mem_filter.mp hy
 have ht:(y.erase 0).degree=Harvest.size (Harvest.pos y):=by
  simp[deg_eq,Harvest.size,Harvest.pos]
 refine⟨y.erase 0,Finsupp.erase_same ..,by simpa[ord_eq] using hv,erase_ne hy,?_⟩
 rw[ht]
 have hr:minOrder H (Harvest.size (Harvest.pos y)):=
  fun z hz ht=>hmin z (mem_filter.mpr ⟨hz,ht⟩)
 rw[ord_eq] at hv
 refine⟨?_,?_,hr⟩<;>simp only[Harvest.size,Harvest.pos]<;>omega
def order2(n:ℕ):=if n≤4 then 7 else 10
def order3(n:ℕ):=if n=7 then 6 else min n 5
theorem combined(hν:ν 0=0)(hw:ord ν=7)(hf:fiber H ν≠0)
  (hu:Raw.index H=7)(hn:3≤ν.degree)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  LocalLaw (grid ρ) (word ρ fam) μ H ν (order2 ν.degree) ∧
  ∀i,2*μ i+order3 ν.degree≤2*ν.degree+Triad18.mid (grid ρ i) (word ρ fam i) (fiber H ν):=by
 have hv:=Triad18.local_mid (Or.inr rfl) hν hw hu hf hm (t:=min ν.degree 5)
  (by omega) (by omega) (fun y hy hz=>(min_le_left ..).trans (hmin y hy hz))
 unfold order2 order3
 split
 next hs=>
  rw[if_neg (by omega)]
  exact⟨localLaw_of_precision (Or.inr rfl) hν hw hu hf hm,hv⟩
 next hs=>
  have hj:=Harvest.local_deep hν hw hu hf hm (by omega) hmin
  refine⟨hj.1,?_⟩
  split
  · exact hj.2 (by omega)
  exact hv
def bar(b n a r p w c:ℕ):AffineBar:=
 ⟨a+r+2*p,(r*((order2 n+2)/3)+p*order3 n)*262144+w*(132145*b),w,
  (a+r+2*p)*n*262144+c*(b-n)⟩
include E in
theorem pay{a r p w c d:ℕ}
  (hν:ν 0=0)(hw:ord ν=7)(hf:fiber H ν≠0)
  (hu:Raw.index H=7)(hn:3≤ν.degree)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (h:Triad18.Profile 132145 d a r p w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:Triad18.Line (grid ρ) (word ρ fam) 132145 a r p w c (fiber H ν))
  (hc:w*132145≤c):
  (bar H.totalDegree ν.degree a r p w c).Pays (altitude 132145 H) (∑i,μ i):=by
 obtain⟨h₁,h₂⟩:=combined hν hw hf hu hn hmin hm
 have ht:=Triad18.total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc h₁ h₂
 simp only[bar,AffineBar.Pays,add_assoc]
 simpa only[add_assoc] using ht
def Available(b j q n:ℕ):Prop:=
 ∃a r p w c d:ℕ,Triad18.Profile 132145 d a r p w c ∧
  b≤d+n∧(a+r+2*p)*(83849+132145)≤c∧w*132145≤c ∧
  ∃x:MeanRow,x.check b 7 (unit18*q+1) (132145*b) j (bar b n a r p w c)=true
theorem settle(hl:Reach18.High b 7 (unit18*q) j)
  (hj:j≤(b+7)*178295)
  (h:∀n,3≤n→n≤7→ Available b j q n):Bound18 b 7 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g pkt r hb hu
 subst b
 obtain⟨s,hs⟩:=hl.high
 have hq:=hl.tall
 rw[←hu] at hs hq
 have ht:=Nat.le_of_lt_succ (High18.upper r.toAtom r.full g
  (pkt.widebox r.toAtom) pkt.fits r.large hq hs)
 have he:=ht.trans hj
 choose μ hm using fun i=>precision_exists r.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨ν,hν,hw,hf,hn,hn',hmin⟩:=exists_minimal r.prime.ne_zero hu
 obtain⟨a,v,p,w,c,d,hp,hd,hline,hc,x,hx⟩:=h _ hn hn'
 have hcap:=hp.constant
 have hz:=pay (E:=E) hν hw hf hu hn hmin hm hp hd
  ((DiscDone18.fits_data ρ pkt.fits).lineCap (grid_inj ρ) IRSProfile.card_index
   (by omega) (by rw[zero_add];exact hline) _) hc
 rw[←hu] at hx he
 have hh:=quote_weight r.toAtom r.full g (pkt.widebox r.toAtom) pkt.fits he hm hx
  (altitude_degree _ r.prime.ne_zero) ht hz
 exact(not_lt_of_ge (Nat.cast_le.mpr r.large:((unit18*q+1:ℕ):ℚ)≤_)) hh
end Aster71.Contact.FluxSeven18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 64000
noncomputable section
namespace Aster71.Contact.FluxSeven18
open Disc18 Swell High18 Reach18
theorem nc6F:Triad18.Profile 132145 9 14 16 0 46 6479820:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨14,0,32,1,by decide+kernel⟩
 · exact⟨12,34,276,5,by decide+kernel⟩
 · exact⟨74,66,1086,17,by decide+kernel⟩
 · exact⟨13,3,227,3,by decide+kernel⟩
 · exact⟨44,19,1196,13,by decide+kernel⟩
 · exact⟨46,0,1262,13,by decide+kernel⟩
 · exact⟨27,5,1172,10,by decide+kernel⟩
 · exact⟨44,14,2532,19,by decide+kernel⟩
theorem prof8_9_7_7_44_6479820:Triad18.Profile 132145 8 9 7 7 44 6479820:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨14,1,30,1,by decide+kernel⟩
 · exact⟨7,3,47,1,by decide+kernel⟩
 · exact⟨44,0,425,7,by decide+kernel⟩
 · exact⟨44,0,653,9,by decide+kernel⟩
 · exact⟨4,0,87,1,by decide+kernel⟩
 · exact⟨44,0,1305,13,by decide+kernel⟩
 · exact⟨44,0,1685,15,by decide+kernel⟩
theorem na3r:Triad18.Profile 132145 7 4 0 13 43 6816794:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨13,2,30,1,by decide+kernel⟩
 · exact⟨43,0,258,5,by decide+kernel⟩
 · exact⟨43,0,468,7,by decide+kernel⟩
 · exact⟨43,0,712,9,by decide+kernel⟩
 · exact⟨43,0,1032,11,by decide+kernel⟩
 · exact⟨43,0,1422,13,by decide+kernel⟩
theorem nv5R:Triad18.Profile 132145 3 0 0 15 45 7097202:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨15,0,30,1,by decide+kernel⟩
 · exact⟨9,0,54,1,by decide+kernel⟩
theorem ne76:Triad18.Profile 132145 6 2 0 14 44 6939487:=by
 refine⟨by decide,by decide,?_⟩
 intro i hi hj
 interval_cases i
 · exact⟨14,1,30,1,by decide+kernel⟩
 · exact⟨44,0,264,5,by decide+kernel⟩
 · exact⟨44,0,474,7,by decide+kernel⟩
 · exact⟨44,0,716,9,by decide+kernel⟩
 · exact⟨4,0,96,1,by decide+kernel⟩
end Aster71.Contact.FluxSeven18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 64000
noncomputable section
namespace Aster71.Contact.FluxSeven18
open Disc18 Swell High18 Reach18
private theorem no66:High 10 7 54950000000000000 2597299:=by
 refine⟨by decide,by decide+kernel,[⟨5222,3103,5224,91,2610958,47138855922709⟩,⟨3839,2291,3850,67,2633393,13948402228718⟩,⟨4566,2778,4553,77,2682260,29275581478625⟩,⟨3333,2065,3361,57,2779700,8776764690346⟩,⟨5820,3792,5936,99,2869989,93510432216811⟩,⟨4339,2836,4331,66,3031015,29660401588110⟩],?_⟩
 decide+kernel
theorem na7i:Bound18 10 7 54950:=by
 apply settle no66 (by decide)
 intro n hn hn'
 interval_cases n
 · exact⟨14,16,0,46,6479820,9,nc6F,by decide,by decide,by decide,
    ⟨3200,1248,2379,96212253761,1367836079385⟩,by decide+kernel⟩
 · exact⟨9,7,7,44,6479820,8,prof8_9_7_7_44_6479820,by decide,by decide,by decide,
    ⟨3200,1056,2379,61294771504,1069909744175⟩,by decide+kernel⟩
 · exact⟨4,0,13,43,6816794,7,na3r,by decide,by decide,by decide,
    ⟨3200,960,2379,47206557552,926610875989⟩,by decide+kernel⟩
 · exact⟨4,0,13,43,6816794,7,na3r,by decide,by decide,by decide,
    ⟨3200,960,2379,47206557552,926610875989⟩,by decide+kernel⟩
 · exact⟨0,0,15,45,7097202,3,nv5R,by decide,by decide,by decide,
    ⟨3200,1120,2379,72051331250,1166906238423⟩,by decide+kernel⟩
private theorem no7f:High 11 7 54950000000000000 2650219:=by
 refine⟨by decide,by decide+kernel,[⟨5974,3534,5928,99,2661161,81041420184914⟩,⟨5242,3103,5214,87,2690569,48325433572000⟩,⟨4120,2472,4126,69,2750720,19154308081613⟩,⟨5298,3216,5370,90,2847539,54785930338002⟩,⟨5686,3719,5850,97,2953949,87643947403882⟩,⟨3144,2083,3254,52,3209310,8692049937995⟩],?_⟩
 decide+kernel
theorem na7j:Bound18 11 7 54950:=by
 apply settle no7f (by decide)
 intro n hn hn'
 interval_cases n
 · exact⟨14,16,0,46,6479820,9,nc6F,by decide,by decide,by decide,
    ⟨3200,1376,2379,124653197938,1573157482746⟩,by decide+kernel⟩
 · exact⟨9,7,7,44,6479820,8,prof8_9_7_7_44_6479820,by decide,by decide,by decide,
    ⟨3200,1152,2379,77749082313,1216294489080⟩,by decide+kernel⟩
 · exact⟨4,0,13,43,6816794,7,na3r,by decide,by decide,by decide,
    ⟨3200,960,2379,47206494060,926613208987⟩,by decide+kernel⟩
 · exact⟨4,0,13,43,6816794,7,na3r,by decide,by decide,by decide,
    ⟨3200,1024,2379,56222667155,1022494631291⟩,by decide+kernel⟩
 · exact⟨2,0,14,44,6939487,6,ne76,by decide,by decide,by decide,
    ⟨3200,1216,2379,89881796440,1316312794627⟩,by decide+kernel⟩
private theorem no7o:High 12 7 54950000000000000 2697185:=by
 refine⟨by decide,by decide+kernel,[⟨5876,3452,5850,97,2698702,75629994280866⟩,⟨5213,3062,5190,86,2699077,46840648106718⟩,⟨5921,3493,5902,98,2713174,78755878500257⟩,⟨4108,2428,4104,68,2743111,18398595267042⟩,⟨5725,3432,5763,96,2798871,72277308441587⟩,⟨4571,2777,4593,74,2901128,30724390279957⟩,⟨2521,1598,2592,42,3096952,3212761954427⟩,⟨5263,3543,5500,85,3387605,73652063926347⟩],?_⟩
 decide+kernel
theorem na7k:Bound18 12 7 54950:=by
 apply settle no7o (by decide)
 intro n hn hn'
 interval_cases n
 · exact⟨14,16,0,46,6479820,9,nc6F,by decide,by decide,by decide,
    ⟨3200,1536,2378,165244175423,1843485619818⟩,by decide+kernel⟩
 · exact⟨9,7,7,44,6479820,8,prof8_9_7_7_44_6479820,by decide,by decide,by decide,
    ⟨3200,1248,2378,96312959925,1365324293792⟩,by decide+kernel⟩
 · exact⟨4,0,13,43,6816794,7,na3r,by decide,by decide,by decide,
    ⟨3200,1024,2378,56105082045,1022311250706⟩,by decide+kernel⟩
 · exact⟨2,0,14,44,6939487,6,ne76,by decide,by decide,by decide,
    ⟨3200,1248,2378,96261030146,1365739732024⟩,by decide+kernel⟩
 · exact⟨4,0,13,43,6816794,7,na3r,by decide,by decide,by decide,
    ⟨3200,960,2378,47182185981,925650929796⟩,by decide+kernel⟩
end Aster71.Contact.FluxSeven18
end
end
