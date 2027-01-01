import ProximityPrize.SubmissionLower.HarvestStep18
import ProximityPrize.SubmissionLower.DiscCenter18
import ProximityPrize.SubmissionLower.HarvestFive18
import ProximityPrize.SubmissionLower.FiveMark18
import ProximityPrize.SubmissionLower.SixRate18
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def tableLast:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 5,0,5,(5,0,0),t=>if t=0 then 4 else 0
 | 5,4,5,(5,0,0),t=>if t=0 then 4 else if t=1 then 4 else if t=8 then 4 else if t=2 then 4 else if t=32 then 4 else if t=9 then 4 else if t=3 then 4 else if t=16 then 4 else if t=33 then 4 else if t=10 then 4 else if t=4 then 4 else 0
 | _,_,_,_,_=>0
def lastRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (tableLast u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem nA4d:lastRules 5 0 5 5=true:=by decide+kernel
theorem nA4e:lastRules 5 4 5 1=true:=by decide+kernel
theorem recover_last{u k n r:ℕ}(hu:u=5)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:lastRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (tableLast u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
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
theorem special_last[CharP k 2130706433]{h:Poly}
  {l:ℕ}(hu:u=5)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:lastRules u l n r=true)(hr':r≤u)
  (hz:Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)≤l∨u≤l):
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
 obtain⟨f,hf,hf'⟩:=recover_last hu h₀ hn hr
 have h₁:=probe_plus_diff (b:=z) hν h₀ he' hg hG (fun x he hk=>hf' x he (by unfold z at hk;omega)) hmin β j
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
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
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
open Scalar7109.Discs Disc18.Triad18
open Disc18.Hexa18
theorem six_single[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:2≤n)(hn':n≤5)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+min n 4≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z ∧
  m+n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} (ht:fiveRules 5 l p r=true) (hp:p≤n) (hr:r≤5)
   (hx:z≤l∨5≤l):m+r≤ν.degree+z+j:=
  special_bound5 rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 have top {l r:ℕ} (ht:lastRules 5 l 5 r=true) (hp:5≤n) (hr:r≤5)
   (hx:z≤l):m+r≤ν.degree+z+j:=
  special_last rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr (Or.inl hx)
 change m+min n 4≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j
 have hb:=liftRow nfh1 hn Dp (by omega)
 by_cases hz:z=0
 · by_cases h5:n=5
   · have h:=top nA4d (by omega) Dp (by omega)
     omega
   by_cases h4:n=4
   · have h:=liftRow nfg6 (by omega) Dp (by omega)
     omega
   by_cases h3:n=3
   · have h:=liftRow nfg5 (by omega) Dp (by omega)
     omega
   have h:=liftRow nfg4 hn Dp (by omega)
   omega
 by_cases h1:z=1
 · by_cases h4:4≤n
   · have h:=liftRow nfg8 (by omega) Dp (by omega)
     omega
   have h:=liftRow nfg7 hn Dp (by omega)
   omega
 by_cases h5:n=5∧z≤4
 · have h:=top nA4e (by omega) Dp (by omega)
   omega
 by_cases h4:n=4∧z≤3
 · have h:=liftRow nfh0 (by omega) Dp (by omega)
   omega
 by_cases h3:n=3∧z≤2
 · have h:=liftRow nfg9 (by omega) Dp (by omega)
   omega
 omega
theorem six_local[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:Precision α β H m)
  (hn:2≤n)(hn':n≤5)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  m+min n 4≤ν.degree+level α β 3 h∧3*m+n≤3*ν.degree+narrow α β h ∧
  m+n≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=attained hne α β 3
   rw[hh,←add_assoc ν.degree]
   exact(six_single hν hw hH he hm hj hn hn' hmin).1
 · obtain⟨j,hj,hh⟩:=narrow_attain hne α β
   rw[hh]
   have hz:=(six_single hν hw hH he hm hj hn hn' hmin).2.1
   omega
 obtain⟨j,hj,hh⟩:=attained hne α β 4
 rw[hh,←add_assoc ν.degree]
 exact(six_single hν hw hH he hm hj hn hn' hmin).2.2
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
namespace Aster71.Contact.FluxSix18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p o f t w c:ℕ}
open FluxFive18
def bar(b n a r p o f t w c:ℕ):AffineBar:=
 ⟨a+r+2*p+o+3*f+t,(r*((order2 n+2)/3)+p*order3 n+o*min n 4+f*n+t*n)*262144+w*(132145*b),w,
  (a+r+2*p+o+3*f+t)*n*262144+c*(b-n)⟩
include E in
theorem pay{a r p o f t w c d:ℕ}
  (hν:ν 0=0)(hw:ord ν=5)(hf:fiber H ν≠0)
  (hu:Raw.index H=5)(hn:2≤ν.degree)(hn':ν.degree≤5)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (h:Hexa18.Net 132145 d a r p o f t w c)(hd:H.totalDegree≤d+ν.degree)
  (hl:Hexa18.Line (grid ρ) (word ρ fam) 132145 a r p o f t w c (fiber H ν))
  (hc:w*132145≤c):
  (bar H.totalDegree ν.degree a r p o f t w c).Pays (altitude 132145 H) (∑i,μ i):=by
 obtain⟨h₁,h₂⟩:=combined hν hw hf hu hn hmin hm
 have hx (i:I):=Harvest.six_local hν hw hu (fiber_coeff H ν) hf (hm i) hn hn' hmin
 have ht:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc h₁ h₂
  (fun i=>(hx i).1) (fun i=>(hx i).2.1) (fun i=>(hx i).2.2)
 simp only[bar,AffineBar.Pays,add_assoc]
 simpa only[add_assoc] using ht
open DiscMark18 DiscDone18
def Protected(b n i j q a r p o f t w c:ℕ):Prop:=
 (a+r+2*p+o+3*f+t)*(83849+132145)≤c ∨
 ∃a' r' p' o' f' t' w' c' d':ℕ,Hexa18.Net 132145 d' a' r' p' o' f' t' w' c' ∧
  b≤d'+n∧(a'+r'+2*p'+o'+3*f'+t')*(83849+132145)≤c'∧w'*132145≤c' ∧
  ∃x:DiscMark18.Row,x.test b 5 (unit18*q) 1=true ∧
   ∀L h S U,i≤L→ L≤j→132145≤h→U≤262144→U+178295≤h+262144 →
    w*h+c<(a+r+2*p+o+3*f+t)*U+w*132145 →
    (bar b n a' r' p' o' f' t' w' c').Pays L S→x.financed b 5 h L S U
def Ticket(b q n i j:ℕ):Prop:=
 ∃a r p o f t w c d:ℕ,Hexa18.Net 132145 d a r p o f t w c ∧
  b≤d+n∧w*132145≤c∧Protected b n i j q a r p o f t w c ∧
  ∃x:MeanRow,x.check b 5 (unit18*q+1) i j (bar b n a r p o f t w c)=true
def SpanTicket(b q n i j:ℕ):Prop:=
 ∀L,i≤L→ L≤j→ ∃i' j',i'≤L∧L≤j'∧Ticket b q n i' j'
theorem Ticket.full{i:ℕ}(h:Ticket b q n i j):SpanTicket b q n i j:=
 fun _ hi hj=>⟨_,_,hi,hj,h⟩
theorem SpanTicket.join{i f:ℕ}(h₁:SpanTicket b q n i f)
  (h₂:SpanTicket b q n (f+1) j):SpanTicket b q n i j:=by
 intro L hi hj
 by_cases h:L≤f
 · exact h₁ L hi h
 exact h₂ L (by omega) hj
theorem settle_marked(hl:Reach18.High b 5 (unit18*q) j)
  (hj:j≤(b+5)*178295)(hq₀:0<unit18*q)
  (h:∀n,2≤n→n≤5→ SpanTicket b q n (132145*b) j):Bound18 b 5 q:=by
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
 obtain⟨i,j',hlow,hhigh,a,v,p,o,f,t,w,c,d,hp,hd,hc,hline,x,hx⟩:=
  h _ hn hn' _ (altitude_degree 132145 r.prime.ne_zero) ht
 have hdata:=DiscDone18.fits_data ρ pkt.fits
 by_cases hok:Hexa18.Line (grid ρ) (word ρ fam) 132145 a v p o f t w c (fiber H ν)
 · have hz:=pay (E:=E) hν hw hf hu hn hn' hmin hm hp hd hok hc
   rw[←hu] at hx he
   have hh:=quote_weight r.toAtom r.full g (pkt.widebox r.toAtom) pkt.fits he hm hx
    hlow hhigh hz
   exact(not_lt_of_ge (Nat.cast_le.mpr r.large:((unit18*q+1:ℕ):ℚ)≤_)) hh
 have hcap:=hp.constant
 rcases hline with hline | ⟨a',v',p',o',f',t',w',c',d',hp',hd',hline',hc',x',hx',hfin⟩
 · exact hok (hdata.lineCap (grid_inj ρ) IRSProfile.card_index
    (by omega) (by rw[zero_add];exact hline) _)
 have hcap':=hp'.constant
 have hz:=pay (E:=E) hν hw hf hu hn hn' hmin hm hp' hd'
  (hdata.lineCap (grid_inj ρ) IRSProfile.card_index
   (by omega) (by rw[zero_add];exact hline') _) hc'
 obtain⟨Q,hQ,h₁,hcost⟩:=marked_fail hok
 rw[zero_add] at hcost
 have hminQ:=height_floor hQ.ne_zero 132145
 rw[h₁,mul_one] at hminQ
 have hfund:=hfin _ _ _ _ hlow hhigh hminQ (agree_total_le IRSProfile.card_index hQ h₁ _ _)
  (hdata.linear (grid_inj ρ) IRSProfile.card_index hQ h₁) hcost hz
 rw[←hu] at hx' hfund
 have hbad:=x'.linear r.toAtom r.full g pkt.fits hm hQ h₁ hq₀ hx' hfund
 exact(not_lt_of_ge hbad) r.large
end Aster71.Contact.FluxSix18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 65000
noncomputable section
namespace Aster71.Contact.FluxSix18
open Disc18 Swell High18 Reach18 DiscDone18 DiscMark18 Biv
theorem nv58:Hexa18.Net 132145 5 1 3333 0 0 2222 0 15556 2191634238:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨4445,0,11110,1,by decide+kernel⟩
 · exact⟨4444,3333,31112,2,by decide+kernel⟩
 · exact⟨6666,1112,56667,3,by decide+kernel⟩
 · exact⟨5000,0,74997,3,by decide+kernel⟩
theorem nv6b:Hexa18.Net 132145 6 2331 1307 3181 0 0 0 14488 2159953207:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨3181,588,13769,1,by decide+kernel⟩
 · exact⟨7244,0,55055,3,by decide+kernel⟩
 · exact⟨5000,0,73007,3,by decide+kernel⟩
 · exact⟨7244,0,137637,5,by decide+kernel⟩
theorem nv6l:Hexa18.Net 132145 7 795 0 1919 0 1789 0 13708 2160018455:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨3427,0,13708,1,by decide+kernel⟩
 · exact⟨6854,0,57416,3,by decide+kernel⟩
 · exact⟨5000,0,72615,3,by decide+kernel⟩
 · exact⟨1250,0,30455,1,by decide+kernel⟩
 · exact⟨3427,0,100480,3,by decide+kernel⟩
theorem nv6e:Hexa18.Net 132145 7 1130 0 1849 1638 1178 0 16303 2159984025:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨3027,819,13946,1,by decide+kernel⟩
 · exact⟨2500,0,17692,1,by decide+kernel⟩
 · exact⟨5000,0,73076,3,by decide+kernel⟩
 · exact⟨1555,0,25922,1,by decide+kernel⟩
 · exact⟨31810,3104,872869,27,by decide+kernel⟩
theorem nv6g:Hexa18.Net 132145 7 3111 0 3025 839 0 0 14703 2115962004:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨6050,839,27900,2,by decide+kernel⟩
 · exact⟨4901,0,34570,2,by decide+kernel⟩
 · exact⟨5000,0,70667,3,by decide+kernel⟩
 · exact⟨1288,0,28857,1,by decide+kernel⟩
 · exact⟨4901,0,120487,4,by decide+kernel⟩
theorem nv6n:Hexa18.Net 132145 8 2446 4449 0 0 1035 0 15484 2160001002:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨4516,0,10968,1,by decide+kernel⟩
 · exact⟨2070,4449,35860,2,by decide+kernel⟩
 · exact⟨13548,11936,188712,9,by decide+kernel⟩
 · exact⟨1344,484,26076,1,by decide+kernel⟩
 · exact⟨14516,4194,311616,11,by decide+kernel⟩
 · exact⟨1250,0,30968,1,by decide+kernel⟩
 · exact⟨5175,309,180640,5,by decide+kernel⟩
theorem nv6r:Hexa18.Net 132145 8 5035 4965 0 0 0 0 14965 2119879542:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1021,1972,17958,1,by decide+kernel⟩
 · exact⟨15105,9860,179370,9,by decide+kernel⟩
 · exact⟨5000,0,69895,3,by decide+kernel⟩
 · exact⟨30070,4755,598320,22,by decide+kernel⟩
 · exact⟨14965,0,360000,12,by decide+kernel⟩
 · exact⟨1000,0,35930,1,by decide+kernel⟩
end Aster71.Contact.FluxSix18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 65000
noncomputable section
namespace Aster71.Contact.FluxSix18
open Disc18 Swell High18 Reach18 DiscDone18 DiscMark18 Biv
private def na6d:Row:=⟨24500,9555,21054,3675,6098868833665746,314607121638835,3134589274216686⟩
private theorem nr5J(L h S U:ℕ)(hl:1321450≤L)(hr:L≤2146263)
  (hd:132145≤h)(hu:U≤262144)(hlow:U+178295≤h+262144)
  (hm:14965*h+2119879542<10000*U+14965*132145)
  (hs:10000*S+23336527192≤15484*L+22522888016):
  na6d.financed 10 5 h L S U:=by
 apply funded Dp Dp
 · simp only[na6d,Row.budget];omega
 · simp only[na6d,Row.budget];omega
 · simp only[na6d,Row.budget]
   rw[show 24500-10=(24490:ℕ) by decide,show 9555-5=(9550:ℕ) by decide]
   rw[show massFast 24500 9555=488121028884477 by decide+kernel,
     show massFast 24490 9550=487168728516304 by decide+kernel,
     show degFast 24500 9555=7019481293832909519 by decide+kernel,
     show degFast 24490 9550=7002811668364143386 by decide+kernel]
   omega
private theorem nB5p:Ticket 10 38000 2 1321450 2146263:=
 ⟨5035,4965,0,0,0,0,14965,2119879542,8,nv6r,by decide,by decide,
  Or.inr ⟨2446,4449,0,0,1035,0,15484,2160001002,8,nv6n,by decide,by decide,by decide,
   na6d,by decide+kernel,nr5J⟩,
  ⟨17000,7820,12605,118967281692100,977301260231042⟩,by decide+kernel⟩
private def na6e:Row:=⟨24500,10535,22244,5145,8691693268981369,397669758101424,5424991617077899⟩
private theorem nr5K(L h S U:ℕ)(hl:1321450≤L)(hr:L≤1733856)
  (hd:132145≤h)(hu:U≤262144)(hlow:U+178295≤h+262144)
  (hm:14703*h+2115962004<10000*U+14703*132145)
  (hs:10000*S+25212304630≤16303*L+22984208175):
  na6e.financed 10 5 h L S U:=by
 apply funded Dp Dp
 · simp only[na6e,Row.budget];omega
 · simp only[na6e,Row.budget];omega
 · simp only[na6e,Row.budget]
   rw[show 24500-10=(24490:ℕ) by decide,show 10535-5=(10530:ℕ) by decide]
   rw[show massFast 24500 10535=639573143885938 by decide+kernel,
     show massFast 24490 10530=638412986558216 by decide+kernel,
     show degFast 24500 10535=9331892777369169531 by decide+kernel,
     show degFast 24490 10530=9311067700029734185 by decide+kernel]
   omega
private theorem nB5q:Ticket 10 38000 3 1321450 1733856:=
 ⟨3111,0,3025,839,0,0,14703,2115962004,7,nv6g,by decide,by decide,
  Or.inr ⟨1130,0,1849,1638,1178,0,16303,2159984025,7,nv6e,by decide,by decide,by decide,
   na6e,by decide+kernel,nr5K⟩,
  ⟨17000,6970,12603,88190020660376,827726679162366⟩,by decide+kernel⟩
private theorem nB5r:Ticket 10 38000 3 1733857 2146263:=
 ⟨795,0,1919,0,1789,0,13708,2160018455,7,nv6l,by decide,by decide,
  Or.inl Dp,
  ⟨3200,1408,2377,132927328914,1160442582838⟩,by decide+kernel⟩
private theorem nB5s:Ticket 10 38000 4 1321450 2146263:=
 ⟨2331,1307,3181,0,0,0,14488,2159953207,6,nv6b,by decide,by decide,
  Or.inl Dp,
  ⟨3200,992,2377,51944516085,695196706419⟩,by decide+kernel⟩
private theorem nB5t:Ticket 10 38000 5 1321450 2146263:=
 ⟨1,3333,0,0,2222,0,15556,2191634238,5,nv58,by decide,by decide,
  Or.inl Dp,
  ⟨3200,1088,2377,66617257154,799831145173⟩,by decide+kernel⟩
end Aster71.Contact.FluxSix18
namespace Aster71.Swell.Flux18
open Reach18 Contact Contact.FluxSix18
private theorem no64:High 10 5 38000000000000000 2146263:=by
 refine⟨by decide,by decide+kernel,[⟨9538,5944,9666,211,2149934,457333797087230⟩,⟨9113,5628,9236,201,2160225,374755124935708⟩,⟨8846,5561,9009,197,2183513,347204722307544⟩,⟨8294,5252,8504,186,2210963,275641579525612⟩,⟨7088,4575,7333,161,2276760,155040200204873⟩,⟨4673,3096,4840,102,2356360,31852084059229⟩,⟨8684,5954,9028,184,2462651,421066722527457⟩,⟨6676,4622,7050,140,2674425,157027988845519⟩],?_⟩
 decide+kernel
theorem nc7w:Bound18 10 5 38000:=by
 apply settle_marked no64 Dp Dp
 intro n hn hn'
 interval_cases n
 · exact nB5p.full
 · exact SpanTicket.join nB5q.full (nB5r.full)
 · exact nB5s.full
 · exact nB5t.full
end Aster71.Swell.Flux18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.Bank18
open Contact
def prices:List (ℕ×ℕ×ℕ):=[(10,5,38000)]
theorem settled:Settled18 prices:=
 naa1 Flux18.nc7w (nae2)
end Aster71.Swell.Bank18
end
