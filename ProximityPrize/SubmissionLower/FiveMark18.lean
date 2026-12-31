import ProximityPrize.SubmissionLower.MeanFive18
import ProximityPrize.SubmissionLower.DiscNine18
import ProximityPrize.SubmissionLower.DiscMark18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxFive18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
def minOrder(H:Form k)(n:ℕ):=
 ∀x∈H.support,ord x=5→n≤Harvest.size (Harvest.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=5):
  ∃ν:Shape,ν 0=0∧ord ν=5∧fiber H ν≠0 ∧
   2≤ν.degree∧ν.degree≤5∧minOrder H ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=5:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=5)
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
def order2(n:ℕ):=3*Harvest.dcut (min n 4)
def order3(n:ℕ):=min n 4
theorem combined(hν:ν 0=0)(hw:ord ν=5)(hf:fiber H ν≠0)
  (hu:Raw.index H=5)(hn:2≤ν.degree)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  LocalLaw (grid ρ) (word ρ fam) μ H ν (order2 ν.degree) ∧
  ∀i,2*μ i+order3 ν.degree≤2*ν.degree+Triad18.mid (grid ρ i) (word ρ fam i) (fiber H ν):=by
 have h (i:I):=Harvest.five_local hν hw hu (fiber_coeff H ν) hf (hm i)
  (show 2≤min ν.degree 4 by omega) (min_le_right ..)
  (fun x hx hz=>(min_le_left ..).trans (hmin x hx hz))
 have he:(order2 ν.degree+2)/3=Harvest.dcut (min ν.degree 4):=by unfold order2;omega
 refine⟨fun i=>⟨(h i).1,?_⟩,fun i=>(h i).2.2⟩
 rw[he]
 exact(h i).2.1
def bar(b n a r p w c:ℕ):AffineBar:=
 ⟨a+r+2*p,(r*((order2 n+2)/3)+p*order3 n)*262144+w*(132145*b),w,
  (a+r+2*p)*n*262144+c*(b-n)⟩
include E in
theorem pay{a r p w c d:ℕ}
  (hν:ν 0=0)(hw:ord ν=5)(hf:fiber H ν≠0)
  (hu:Raw.index H=5)(hn:2≤ν.degree)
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
open DiscMark18 DiscDone18
def Protected(b n i j q a r p w c:ℕ):Prop:=
 (a+r+2*p)*(83849+132145)≤c ∨
 ∃a' r' p' w' c' d':ℕ,Triad18.Profile 132145 d' a' r' p' w' c' ∧
  b≤d'+n∧(a'+r'+2*p')*(83849+132145)≤c'∧w'*132145≤c' ∧
  ∃x:DiscMark18.Row,x.test b 5 (unit18*q) 1=true ∧
   ∀L h S U,i≤L→ L≤j→132145≤h→U≤262144 →
    w*h+c<(a+r+2*p)*U+w*132145 →
    (bar b n a' r' p' w' c').Pays L S→x.financed b 5 h L S U
def Ticket(b q n i j:ℕ):Prop:=
 ∃a r p w c d:ℕ,Triad18.Profile 132145 d a r p w c ∧
  b≤d+n∧w*132145≤c∧Protected b n i j q a r p w c ∧
  ∃x:MeanRow,x.check b 5 (unit18*q+1) i j (bar b n a r p w c)=true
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
 obtain⟨i,j',hlow,hhigh,a,v,p,w,c,d,hp,hd,hc,hline,x,hx⟩:=
  h _ hn hn' _ (altitude_degree 132145 r.prime.ne_zero) ht
 have hdata:=DiscDone18.fits_data ρ pkt.fits
 by_cases hok:Triad18.Line (grid ρ) (word ρ fam) 132145 a v p w c (fiber H ν)
 · have hz:=pay (E:=E) hν hw hf hu hn hmin hm hp hd hok hc
   rw[←hu] at hx he
   have hh:=quote_weight r.toAtom r.full g (pkt.widebox r.toAtom) pkt.fits he hm hx
    hlow hhigh hz
   exact(not_lt_of_ge (Nat.cast_le.mpr r.large:((unit18*q+1:ℕ):ℚ)≤_)) hh
 have hcap:=hp.constant
 rcases hline with hline | ⟨a',v',p',w',c',d',hp',hd',hline',hc',x',hx',hfin⟩
 · exact hok (hdata.lineCap (grid_inj ρ) IRSProfile.card_index
    (by omega) (by rw[zero_add];exact hline) _)
 have hcap':=hp'.constant
 have hz:=pay (E:=E) hν hw hf hu hn hmin hm hp' hd'
  (hdata.lineCap (grid_inj ρ) IRSProfile.card_index
   (by omega) (by rw[zero_add];exact hline') _) hc'
 obtain⟨Q,hQ,h₁,hcost⟩:=marked_fail hok
 rw[zero_add] at hcost
 have hminQ:=height_floor hQ.ne_zero 132145
 rw[h₁,mul_one] at hminQ
 have hfund:=hfin _ _ _ _ hlow hhigh hminQ (agree_total_le IRSProfile.card_index hQ h₁ _ _)
  hcost hz
 rw[←hu] at hx' hfund
 have hbad:=x'.linear r.toAtom r.full g pkt.fits hm hQ h₁ hq₀ hx' hfund
 exact(not_lt_of_ge hbad) r.large
end Aster71.Contact.FluxFive18
end
