import ProximityPrize.SubmissionLower.EntryStockCost
import ProximityPrize.SubmissionLower.EntryGridPrices
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
section
private theorem projected_stack{u c:ℕ}(hu:u≤128)(hc:1740≤c):
  mid_projectedCost 292 u (2*(292-1)) (2*u-1)≤((c*u*1000000000000:ℕ):ℚ):=by
 let w:ℚ:=((2*u-1:ℕ):ℚ)
 have hw:w≤2*(u:ℚ):=by
  unfold w
  exact_mod_cast (show 2*u-1≤2*u by omega)
 have hu':(u:ℚ)≤128:=by exact_mod_cast hu
 have hc':(1740:ℚ)≤c:=by exact_mod_cast hc
 have wn:0≤w:=by unfold w;positivity
 have he:0≤2*(582:ℚ)-w:=by linarith
 have hn:0≤2*(292:ℚ)-u:=by linarith
 unfold mid_projectedCost mid_planeFee
 simp only[show 2*(292-1:ℕ)=582 from rfl,Nat.cast_mul,Nat.cast_ofNat]
 change (7729500000:ℚ)*((2*292-u)*w^2+2*u*w*(2*582-w))/4≤c*u*1000000000000
 calc
  _≤(7729500000:ℚ)*((2*292)*(2*u)^2+2*u*(2*u)*(2*582))/4:=by
   gcongr<;>linarith
  _=(7729500000:ℚ)*1748*u*u:=by ring
  _≤7729500000*1748*128*(u:ℚ):=by gcongr
  _≤1740*(u:ℚ)*1000000000000:=by linarith [Nat.cast_nonneg (α:=ℚ) u]
  _≤_:=by gcongr


variable{D G:Form k}{j i n:ℕ}
open JointSeed.Ordinary

def fee(c:ℕ):Trial:=⟨c,0,0,0,[]⟩

theorem prime_leading(g:MidConcrete k f jets)(s:RawSeed ρ f F)
  (a:Atom F H)(hc:1740≤c)
  (hi:c*Raw.index H*1000000000000<(hits f jets H).card):
  Leading ρ f E F H c:=by
 have hn:=s.ne
 have hb:=s.degree
 have hu:=s.order
 have hh:altitude 132125 F≤1100000000:=s.height.le.trans (by decide)
 have deg:=(degree_factor hn a.divides).trans hb
 have wt:=(index_factor hn a.divides).trans hu
 have ic:Incidence f jets (toE H) H.totalDegree (Raw.index H) (hits f jets H):=
  ⟨a.typeCap,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt hi),
   fun _ hz=>(mem_filter.mp hz).2⟩
 have box:PolyBox k 1100000000 (toE H):=
  polyBox_map (altitude_iff.mp ((altitude_factors _ hn a.divides).trans hh))
 refine⟨a,ic,deg,wt,box,?_,box.mid_short le_rfl (ic.degree.le.trans (by omega)),hi⟩
 by_contra hs
 have bound:=ic.mid_projected g box le_rfl a.positive hs deg (by decide) (by omega)
 exact hi.not_ge ((Nat.cast_le (α:=ℚ)).mp (bound.trans (projected_stack wt hc)))

theorem more(g:MidConcrete k f jets)(fit:Fits f 132125)
  (s:RawSeed ρ f F)(hd:D∣F)
  (hl:292+(fee c).price (128-Raw.index D)<(Raw.rest f jets D).card):
  ∃H,Excess f jets F D H (fee c):=by
 let W:=fee c
 obtain⟨G,rfl⟩:=hd
 have hn:=s.ne
 have ht:=right_ne_zero_of_mul hn
 have hx:locus jets (Raw.rest f jets D) G=Raw.rest f jets D:=by
  refine filter_true_of_mem fun z hz=> ?_
  obtain⟨hz,hd⟩:=mem_filter.mp hz
  have he:=s.hits (E:=E) fit hz
  rw[map_mul,map_mul] at he
  exact(mul_eq_zero.mp he).resolve_left hd
 have hb:=(degree_factor hn (dvd_mul_left G D)).trans s.degree
 have hi:=s.order
 rw[index_mul (left_ne_zero_of_mul hn) ht] at hi
 have hu:=W.price_mono (show Raw.index G≤128-Raw.index D by omega)
 by_contra! hh
 have ht':∀H,Atom G H→(locus jets (Raw.rest f jets D) H).card≤W.price (Raw.index H):=by
  intro H hH
  apply le_of_not_gt
  intro he
  exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
   mul_dvd_mul_left _ hH.divides,he⟩
 have hm:=Raw.spread (T:=Raw.rest f jets D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
 rw[hx] at hm
 exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))

def SmallSeed(ρ:K →+* k)(f:Family)(E:Type)[Field E]
  [Algebra (Polynomial k) E](F:Form k):Prop:=
 ∀H,Leading ρ f E F H 2069→H.totalDegree≤150∧Raw.index H≤65

structure Ticket(ρ:K →+* k) (f:Family) (E:Type) [Field E]
  [Algebra (Polynomial k) E](F D H:Form k):Prop
  extends Leading ρ f E F H 2069 where
 step:Excess f (fieldJet E ρ f) F D H (fee 2069)
 total:H.totalDegree≤150
 limited:Raw.index H≤18
 prior:PriorStock (E:=E) f (fieldJet E ρ f) (MvPolynomial.map (algebraMap (Polynomial k) E) H) H.totalDegree (Raw.index H) (Raw.index H)


def OrderedAfter(f:Family)(y:K→ Coord→E)(F D:Form k)(j:ℕ):=
 ∀G,Excess f y F D G (fee 2069)→j≤Raw.index G



inductive Chain(ρ:K →+* k) (f:Family) (E:Type) [Field E]
  [Algebra (Polynomial k) E](F:Form k):Form k→ℕ→ Prop
 | first {H:Form k}:Ticket ρ f E F 1 H→ Chain ρ f E F H (Raw.index H)
 | add {D H:Form k} {j:ℕ}:Chain ρ f E F D j→Ticket ρ f E F D H →
   j≤Raw.index H→ Chain ρ f E F (D*H) (Raw.index H)

structure Stock(ρ:K →+* k) (f:Family) (E:Type) [Field E]
  [Algebra (Polynomial k) E](F D:Form k)(j:ℕ):Prop where
 divides:D∣F
 bound:Raw.index D≤18
 order:OrderedAfter f (fieldJet E ρ f) F D j
 prior:PriorStock f (fieldJet E ρ f) (MvPolynomial.map (algebraMap (Polynomial k) E) D)
  D.totalDegree (Raw.index D) j
 steps:Chain ρ f E F D j

theorem Stock.expand(a:Stock ρ f E F D j)
  (g:MidConcrete k f jets)(s:RawSeed ρ f F)
  (h:Ticket ρ f E F D H)(ho:OrderedAfter f jets F (D*H) (Raw.index H)):
  Stock ρ f E F (D*H) (Raw.index H):=by
 have nd:=ne_zero_of_dvd_ne_zero s.ne a.divides
 have nh:=h.prime.ne_zero
 have ic:Full f jets (toE H) H.totalDegree (Raw.index H) (sites f jets D H):=
  ⟨h.step.incidence,h.active,h.total.trans (by decide)⟩
 have sorted:=a.order H h.step
 refine⟨h.step.joint,?_,ho,?_,a.steps.add h sorted⟩
 · rw[index_mul nd nh]
   exact(a.prior.bound ic g (h.toLeading.access g le_rfl h.total (h.limited.trans (by decide)))
    h.box le_rfl h.total sorted h.limited (fun _ hx=>(site_mem.mp hx).1.2)
    h.step.large.le).trans (by decide)
 · rw[index_mul nd nh,totalDegree_mul_of_isDomain nd nh,map_mul]
   simpa only[max_eq_right sorted] using a.prior.mul h.prior h.step.coprime



structure FinalStock(ρ:K →+* k) (f:Family) (E:Type) [Field E]
  [Algebra (Polynomial k) E](F D:Form k)(j:ℕ):Prop
  extends Stock ρ f E F D j where
 terminal:∀H, ¬ Excess f (fieldJet E ρ f) F D H (fee 2069)
 raised:2069*Raw.index D*1000000000000+107999999999708 ≤
  (hits f (fieldJet E ρ f) D).card




end
section
open Aster71.Tests MidGrid
variable{D:Form k}
def ticketLimit(u:ℕ):=([14,17,20,23,26,29,31,34,36,40,40,35,29,22,17,11]:List ℕ)[u-3]?.getD 0

private theorem ticket_cert{b u:ℕ}(hl:3≤u)(ht:u≤18)
  (h:b≤prior2069Bound u)(he:ticketLimit u<b):
  MidGrid.Certificate b u (MidGrid.allowance u):=by
 interval_cases u
 · exact MidGrid.band3_15_59 he h
 · exact MidGrid.band4_18_59 he (h.trans (by decide:57≤59))
 · exact MidGrid.band5_21_56 he h
 · exact MidGrid.band6_24_55 he h
 · exact MidGrid.band7_27_54 he h
 · exact MidGrid.band8_30_53 he h
 · exact MidGrid.band9_32_51 he h
 · exact MidGrid.band10_35_49 he h
 · exact MidGrid.band11_37_47 he h
 · exact MidGrid.band12_41_44 he h
 · exact(he.not_ge h).elim
 · exact(he.not_ge h).elim
 · exact(he.not_ge h).elim
 · exact(he.not_ge h).elim
 · exact(he.not_ge h).elim
 · exact(he.not_ge h).elim

theorem Ticket.full(a:Ticket ρ f E F D H):
  Full f jets (toE H) H.totalDegree (Raw.index H) (hits f jets H):=
 ⟨a.incidence,a.active,a.total.trans (by decide)⟩

theorem Ticket.limit(a:Ticket ρ f E F D H)(g:MidConcrete k f jets)
  (fit:Fits f 132125):H.totalDegree≤ticketLimit (Raw.index H):=by
 by_contra! high
 exact MidGrid.reject a.toAtom a.full g a.box fit a.many.le
  (ticket_cert a.full.low a.limited (a.low2069 g le_rfl a.total a.limited) high)

theorem Ticket.early(a:Ticket ρ f E F D H)(g:MidConcrete k f jets)
  (fit:Fits f 132125)(hu:Raw.index H≤5):
  (hits f jets H).card≤ stockEarly H.totalDegree (Raw.index H):=by
 have hb:=a.limit g fit
 have hl:=a.full.low
 apply stockEarly_graph a.full g a.short _ hu
 refine hb.trans ?_
 generalize Raw.index H=u at hl hu ⊢
 interval_cases u<;>decide

theorem Ticket.promote(a:Ticket ρ f E F D H)(g:MidConcrete k f jets)
  (hb:core H.totalDegree (Raw.index H))
  (hh:stockPrice H.totalDegree (Raw.index H)<(hits f jets H).card):
  MidPrimeCase f jets F H:=
 stock_promote a.toAtom a.full g a.short hb hh

end
section
open Aster71.Tests
variable{D:Form k}{j i r t z n:ℕ}
def earlyPower(u:ℕ):=if u≤3 then 4 else 16
def twoGrades(b u n:ℕ):=
 (u=3∧9≤b∧b≤14∧n≤11115000000000000∧n+23940000000000000≤3420000000000000*b) ∨
 (u=4∧5≤b∧b≤17∧n≤51300000000000000∧n+6840000000000000≤3420000000000000*b)

private theorem price_pair(hl:3≤u)(hu:u≤4)
  (hb:b≤ticketLimit u)(hn:2069*u*1000000000000<n)(hh:n≤ stockEarly b u):
  twoGrades b u n∧paidPrior b u (earlyPower u) (2069*u*1000000000000):=by
 interval_cases u
 · change b≤14 at hb
   have hd:9≤b:=by
    change n≤855000000000000*max (b-1) (3-2) at hh
    omega
   refine⟨Or.inl ⟨rfl,hd,hb,?_⟩,?_⟩
   · change n≤855000000000000*max (b-1) (3-2) at hh
     omega
   · interval_cases b<;>decide+kernel
 · change b≤17 at hb
   have hd:5≤b:=by
    change n≤3420000000000000*(max (b-1) (4-2)-1) at hh
    omega
   refine⟨Or.inr ⟨rfl,hd,hb,?_⟩,?_⟩
   · change n≤3420000000000000*(max (b-1) (4-2)-1) at hh
     omega
   · interval_cases b<;>decide+kernel

theorem Ticket.first_bound(a:Ticket ρ f E F D H)(g:MidConcrete k f jets)
  (fit:Fits f 132125)(hu:Raw.index H≤4):
  twoGrades H.totalDegree (Raw.index H) (hits f jets H).card ∧
  Prior (toE H) f.labels jets 144500 63000 H.totalDegree (Raw.index H) (earlyPower (Raw.index H)):=by
 obtain⟨hv,hw⟩:=price_pair a.full.low hu (a.limit g fit) a.many (a.early g fit (by omega))
 refine⟨hv,a.full.mid_prior g.toMidSetup (hw.sound.trans_le ?_)⟩
 exact mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr a.many.le) le_rfl) (by positivity)

def earlyRecord(r t j n:ℕ):=
 ∃x y:ℕ,0<x+y∧t=3*x+4*y∧(j=3∧y=0∨j=4∧0<y) ∧
  9*x+5*y≤r∧r≤14*x+17*y ∧
  n≤11115000000000000*x+51300000000000000*y ∧
  n+23940000000000000*x+6840000000000000*y≤3420000000000000*r ∧
  t≤12∧(t=11→ r≤42)∧(t=12→0<y→ r≤37)

def earlyStop(r t z b u:ℕ):=
 (u=4∧t=7∧43≤r+b)∨(u=4∧t=8∧38≤r+b) ∨
 (u=4∧t=9∧z≤4∧27≤r)∨(u=4∧t=10∧23≤r) ∨
 (u=4∧t=11∧17≤r)∨(u=4∧t=12∧15≤r)∨(u=3∧t=12∧15≤r)


private theorem record_init(h:twoGrades b u n):earlyRecord b u u n:=by
 rcases h with h|h
 · exact⟨1,0,by omega⟩
 · exact⟨0,1,by omega⟩

private theorem record_add(h:earlyRecord r t j m)(h₀:twoGrades b u n)
  (hj:j≤u)(hc:¬earlyStop r t (earlyPower j) b u)
  (hn:i≤ m+n):earlyRecord (r+b) (t+u) u i:=by
 obtain⟨x,y,hp,ht,hd,hr,hr',hcost,hcost',hs,_,_⟩:=h
 unfold earlyStop earlyPower at hc
 have hz:j=3→(if j≤3 then 4 else 16:ℕ)≤4:=by rintro rfl;decide
 rcases h₀ with ho|ho
 · obtain⟨hu,hb,hb',h₁,h₂⟩:=ho
   refine⟨x+1,y,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
 · obtain⟨hu,hb,hb',h₁,h₂⟩:=ho
   have top:t≤8:=by
    by_contra! h
    interval_cases t<;>omega
   have ds:t=7→ r+b≤42:=by intro e;by_contra! h;exact hc (Or.inl ⟨hu,e,h⟩)
   have dt:t=8→ r+b≤37:=by intro e;by_contra! h;exact hc (Or.inr (Or.inl ⟨hu,e,h⟩))
   clear hc hz
   refine⟨x,y+1,?_,?_,Or.inr ⟨hu,by omega⟩,?_,?_,?_,?_,?_,?_,?_⟩
   · omega
   · omega
   · omega
   · omega
   · linarith only[hn,h₁,hcost]
   · linarith only[hn,h₂,hcost']
   · omega
   · exact fun ht=>ds (by omega)
   · exact fun ht _=>dt (by omega)

def earlyRate(t:ℕ):=
 if t=3 then 2030 else if t=4 then 1722 else if t=6 then 1989 else if t=7 then 1673 else
 if t=9 then 1946 else if t=10 then 1622 else if t=11 then 1358 else if t=12 then 1369 else 1352

theorem earlyRecord.cost(h:earlyRecord r t j n):
  t≤12∧n≤106020000000000000 ∧
  n+292+earlyRate t*(128-t)*1000000000000<264940000000000000:=by
 obtain⟨x,y,hp,ht,_,hr,hr',hcost,hcost',hs,h₁,h₂⟩:=h
 have hx:x≤4:=by omega
 have hy:y≤3:=by omega
 interval_cases x<;>interval_cases y<;>first | omega | (
  subst t
  norm_num[earlyRate]
  omega)

private theorem reject_early(a:Ticket ρ f E F D H)(g:MidConcrete k f jets)
  (p:Prior (toE D) f.labels jets 144500 63000 D.totalDegree (Raw.index D) z)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D){z' lo:ℕ}(hz:z≤z')
  (hb:lo≤H.totalDegree)(hu:Raw.index H=u)
  {R:List Window}(hc:priorCover u r t z' (2069*u*1000000000000) lo R=true):False:=by
 rw[←hu] at hc
 have h:Full f jets (toE H) H.totalDegree (Raw.index H) (sites f jets D H):=
  ⟨a.step.incidence,a.active,a.total.trans (by decide)⟩
 exact a.step.large.not_ge (h.mid_afford g (p.narrow le_rfl le_rfl hr ht hz)
  (fun _ hx=>(site_mem.mp hx).1.2) (a.access g le_rfl a.total (a.limited.trans (by decide)))
   a.box le_rfl (by have:=h.low;omega) (priorCover.sound hc hb a.total h.low)).le

theorem early_projected{u c:ℕ}(hu:u≤128)(hc:1350≤c):
  mid_projectedCost 292 u (2*(292-1)) (2*u-1)≤((c*u*1000000000000:ℕ):ℚ):=by
 let w:ℚ:=((2*u-1:ℕ):ℚ)
 have hw:w≤2*(u:ℚ):=by
  unfold w
  exact_mod_cast (show 2*u-1≤2*u by omega)
 have hu':(u:ℚ)≤128:=by exact_mod_cast hu
 have hc':(1350:ℚ)≤c:=by exact_mod_cast hc
 have wu:0≤(u:ℚ):=Nat.cast_nonneg _
 have wn:0≤w:=by unfold w;positivity
 have he:w*(1164-w)≤(2*u)*(1164-2*(u:ℚ)):=by
  nlinarith only[mul_nonneg (sub_nonneg.mpr hw)
   (show 0≤1164-2*(u:ℚ)-w by linarith)]
 have hx:(1748-3*(u:ℚ))*(u:ℚ)≤1364*128:=by
  nlinarith only[mul_nonneg (sub_nonneg.mpr hu')
   (show 0≤1364-3*(u:ℚ) by linarith)]
 unfold mid_projectedCost mid_planeFee
 simp only[show 2*(292-1:ℕ)=582 from rfl,Nat.cast_mul,Nat.cast_ofNat]
 change (7729500000:ℚ)*((2*292-u)*w^2+2*u*w*(2*582-w))/4≤c*u*1000000000000
 calc
  _=(7729500000:ℚ)*((584-u)*w^2+2*u*(w*(1164-w)))/4:=by ring
  _≤(7729500000:ℚ)*((584-u)*(2*u)^2+2*u*((2*u)*(1164-2*u)))/4:=by
   have hh:0≤584-(u:ℚ):=by linarith
   gcongr
  _=(7729500000:ℚ)*((1748-3*u)*u)*u:=by ring
  _≤(7729500000:ℚ)*(1364*128)*u:=by gcongr
  _≤1350*(u:ℚ)*1000000000000:=by linarith
  _≤_:=by gcongr


open JointSeed.Ordinary
theorem prime_early(g:MidConcrete k f jets)(s:RawSeed ρ f F)
  (a:Atom F H)(hc:1350≤c)
  (hi:c*Raw.index H*1000000000000<(hits f jets H).card):
  Leading ρ f E F H c:=by
 have hn:=s.ne
 have hb:=s.degree
 have hu:=s.order
 have hh:altitude 132125 F≤1100000000:=s.height.le.trans (by decide)
 have deg:=(degree_factor hn a.divides).trans hb
 have wt:=(index_factor hn a.divides).trans hu
 have ic:Incidence f jets (toE H) H.totalDegree (Raw.index H) (hits f jets H):=
  ⟨a.typeCap,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt hi),
   fun _ hz=>(mem_filter.mp hz).2⟩
 have box:PolyBox k 1100000000 (toE H):=
  polyBox_map (altitude_iff.mp ((altitude_factors _ hn a.divides).trans hh))
 refine⟨a,ic,deg,wt,box,?_,box.mid_short le_rfl (ic.degree.le.trans (by omega)),hi⟩
 by_contra hs
 have bound:=ic.mid_projected g box le_rfl a.positive hs deg (by decide) (by omega)
 exact hi.not_ge ((Nat.cast_le (α:=ℚ)).mp (bound.trans (early_projected wt hc)))


set_option maxHeartbeats 11000000 in
private theorem wall0:priorCover 4 26 7 16 (2069*4*1000000000000) 15
  [⟨15,48,560,1880,1252696762,1,1⟩,⟨49,82,1920,3240,2944876052,1,1⟩,⟨83,150,3280,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall1:priorCover 4 29 7 16 (2069*4*1000000000000) 12
  [⟨12,46,440,1800,1225966265,1,1⟩,⟨47,81,1840,3200,2926712071,1,1⟩,⟨82,150,3240,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall2:priorCover 4 32 7 16 (2069*4*1000000000000) 9
  [⟨9,44,320,1720,1198643869,1,1⟩,⟨45,79,1760,3120,2890043914,1,1⟩,⟨80,150,3160,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall3:priorCover 4 35 7 16 (2069*4*1000000000000) 6
  [⟨6,42,200,1640,1170688133,1,1⟩,⟨43,78,1680,3080,2871535393,1,1⟩,⟨79,150,3120,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall4:priorCover 4 38 7 16 (2069*4*1000000000000) 5
  [⟨5,77,160,3040,1590928656,1,1⟩,⟨78,150,3080,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall5:priorCover 4 21 8 16 (2069*4*1000000000000) 17
  [⟨17,50,640,1960,1278872477,1,1⟩,⟨51,83,2000,3280,2962929420,1,1⟩,⟨84,150,3320,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall6:priorCover 4 22 8 16 (2069*4*1000000000000) 16
  [⟨16,49,600,1920,1265851800,1,1⟩,⟨50,83,1960,3280,2962929420,1,1⟩,⟨84,150,3320,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall7:priorCover 4 23 8 16 (2069*4*1000000000000) 15
  [⟨15,48,560,1880,1252696762,1,1⟩,⟨49,82,1920,3240,2944876052,1,1⟩,⟨83,150,3280,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall8:priorCover 4 24 8 16 (2069*4*1000000000000) 14
  [⟨14,48,520,1880,1252696762,1,1⟩,⟨49,82,1920,3240,2944876052,1,1⟩,⟨83,150,3280,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall9:priorCover 4 25 8 16 (2069*4*1000000000000) 13
  [⟨13,47,480,1840,1239403088,1,1⟩,⟨48,81,1880,3200,2926712071,1,1⟩,⟨82,150,3240,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall10:priorCover 4 26 8 16 (2069*4*1000000000000) 12
  [⟨12,46,440,1800,1225966265,1,1⟩,⟨47,81,1840,3200,2926712071,1,1⟩,⟨82,150,3240,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall11:priorCover 4 27 8 16 (2069*4*1000000000000) 10
  [⟨10,10,360,360,558616484,1,1⟩,⟨11,11,400,400,587444860,1,1⟩,⟨12,12,440,440,614925187,1,1⟩,⟨13,14,480,520,666500813,1,1⟩,⟨15,18,560,680,759232009,1,1⟩,⟨19,27,720,1040,934905322,1,1⟩,⟨28,45,1080,1760,1212381535,1,1⟩,⟨46,80,1800,3160,2908435404,1,1⟩,⟨81,150,3200,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall12:priorCover 4 29 8 16 (2069*4*1000000000000) 8
  [⟨8,10,280,360,558616484,1,1⟩,⟨11,12,400,440,614925187,1,1⟩,⟨13,16,480,600,714369246,1,1⟩,⟨17,25,640,960,898829414,1,1⟩,⟨26,43,1000,1680,1184747947,1,1⟩,⟨44,79,1720,3120,2890043914,1,1⟩,⟨80,150,3160,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall13:priorCover 4 31 8 16 (2069*4*1000000000000) 6
  [⟨6,8,200,280,495965225,1,1⟩,⟨9,10,320,360,558616484,1,1⟩,⟨11,15,400,560,690848869,1,1⟩,⟨16,24,600,920,880239254,1,1⟩,⟨25,42,960,1640,1170688133,1,1⟩,⟨43,78,1680,3080,2871535393,1,1⟩,⟨79,150,3120,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall14:priorCover 4 33 8 16 (2069*4*1000000000000) 5
  [⟨5,41,160,1600,1156458450,1,1⟩,⟨42,77,1640,3040,2852907564,1,1⟩,⟨78,150,3080,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall15:priorCover 4 27 9 4 (2069*4*1000000000000) 5
  [⟨5,7,160,240,461464756,1,1⟩,⟨8,9,280,320,528219389,1,1⟩,⟨10,14,360,520,666500813,1,1⟩,⟨15,23,560,880,1545100550,1,1⟩,⟨24,41,920,1600,2074408104,1,1⟩,⟨42,77,1640,3040,2852907564,1,1⟩,⟨78,150,3080,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall16:priorCover 4 23 10 16 (2069*4*1000000000000) 5
  [⟨5,23,216,880,861249330,1,1⟩,⟨24,41,920,1600,1156458450,1,1⟩,⟨42,77,1640,3040,2852907564,1,1⟩,⟨78,150,3080,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall17:priorCover 4 17 11 16 (2069*4*1000000000000) 5
  [⟨5,23,160,880,861249330,1,1⟩,⟨24,41,920,1600,1156458450,1,1⟩,⟨42,77,1640,3040,2852907564,1,1⟩,⟨78,150,3080,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall18:priorCover 4 15 12 16 (2069*4*1000000000000) 5
  [⟨5,77,160,3040,1590928656,1,1⟩,⟨78,150,3080,5960,3991846614,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 11000000 in
private theorem wall19:priorCover 3 15 12 16 (2069*3*1000000000000) 9
  [⟨9,44,320,1720,855498744,1,1⟩,⟨45,79,1760,3120,2065489608,1,1⟩,⟨80,150,3160,5960,2853602660,1,1⟩]=true:=by decide+kernel

set_option maxHeartbeats 9000000 in
private theorem early_clear(a:Ticket ρ f E F D H)(g:MidConcrete k f jets)
  (p:Prior (toE D) f.labels jets 144500 63000 D.totalDegree (Raw.index D) z)
  (hz:z≤16)(hh:twoGrades H.totalDegree (Raw.index H) n):
  ¬earlyStop D.totalDegree (Raw.index D) z H.totalDegree (Raw.index H):=by
 have hb:Raw.index H=4→5≤H.totalDegree∧H.totalDegree≤17:=by
  rcases hh with hd|hd<;>omega
 have hb':Raw.index H=3→9≤H.totalDegree:=by
  rcases hh with hd|hd<;>omega
 intro hc
 rcases hc with he|he|he|he|he|he|he
 · have h:=hb he.1
   by_cases h0:15≤H.totalDegree
   · exact reject_early a g p (r:=26) (t:=7) (z':=16) (lo:=15) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall0
   by_cases h1:12≤H.totalDegree
   · exact reject_early a g p (r:=29) (t:=7) (z':=16) (lo:=12) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall1
   by_cases h2:9≤H.totalDegree
   · exact reject_early a g p (r:=32) (t:=7) (z':=16) (lo:=9) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall2
   by_cases h3:6≤H.totalDegree
   · exact reject_early a g p (r:=35) (t:=7) (z':=16) (lo:=6) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall3
   exact reject_early a g p (r:=38) (t:=7) (z':=16) (lo:=5) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall4
 · have h:=hb he.1
   by_cases h0:17≤H.totalDegree
   · exact reject_early a g p (r:=21) (t:=8) (z':=16) (lo:=17) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall5
   by_cases h1:16≤H.totalDegree
   · exact reject_early a g p (r:=22) (t:=8) (z':=16) (lo:=16) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall6
   by_cases h2:15≤H.totalDegree
   · exact reject_early a g p (r:=23) (t:=8) (z':=16) (lo:=15) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall7
   by_cases h3:14≤H.totalDegree
   · exact reject_early a g p (r:=24) (t:=8) (z':=16) (lo:=14) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall8
   by_cases h4:13≤H.totalDegree
   · exact reject_early a g p (r:=25) (t:=8) (z':=16) (lo:=13) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall9
   by_cases h5:12≤H.totalDegree
   · exact reject_early a g p (r:=26) (t:=8) (z':=16) (lo:=12) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall10
   by_cases h6:10≤H.totalDegree
   · exact reject_early a g p (r:=27) (t:=8) (z':=16) (lo:=10) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall11
   by_cases h7:8≤H.totalDegree
   · exact reject_early a g p (r:=29) (t:=8) (z':=16) (lo:=8) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall12
   by_cases h8:6≤H.totalDegree
   · exact reject_early a g p (r:=31) (t:=8) (z':=16) (lo:=6) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall13
   exact reject_early a g p (r:=33) (t:=8) (z':=16) (lo:=5) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall14
 · exact reject_early a g p (r:=27) (t:=9) (z':=4) (lo:=5) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall15
 · exact reject_early a g p (r:=23) (t:=10) (z':=16) (lo:=5) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall16
 · exact reject_early a g p (r:=17) (t:=11) (z':=16) (lo:=5) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall17
 · exact reject_early a g p (r:=15) (t:=12) (z':=16) (lo:=5) (u:=4) (by omega) (by omega) (by omega) (by omega) (by omega) wall18
 · exact reject_early a g p (r:=15) (t:=12) (z':=16) (lo:=9) (u:=3) (by omega) (by omega) (by omega) (by omega) (by omega) wall19

theorem Chain.early_bound(h:Chain ρ f E F D j)(g:MidConcrete k f jets)
  (fit:Fits f 132125)(hn:F≠0)(hj:j≤4):
  earlyRecord D.totalDegree (Raw.index D) j (hits f jets D).card ∧
  Prior (toE D) f.labels jets 144500 63000 D.totalDegree (Raw.index D) (earlyPower j):=by
 induction h with
 | first a=>
  obtain⟨h₁,h₂⟩:=a.first_bound g fit hj
  exact⟨record_init h₁,h₂⟩
 | @add D H j h a ho ih=>
  obtain⟨h₁,h₂⟩:=a.first_bound g fit hj
  obtain⟨i₁,i₂⟩:=ih (ho.trans hj)
  have hn':=ne_zero_of_dvd_ne_zero hn a.step.joint
  have hz:earlyPower j≤16:=by unfold earlyPower;split<;>decide
  have hc:=early_clear a g i₂ hz h₁
  have hp:earlyPower j≤earlyPower (Raw.index H):=by unfold earlyPower;split_ifs<;>omega
  have hd:=left_ne_zero_of_mul hn'
  have he:=right_ne_zero_of_mul hn'
  rw[totalDegree_mul_of_isDomain hd he,index_mul hd he,map_mul]
  refine⟨record_add i₁ h₁ ho hc ?_,
   (i₂.narrow le_rfl le_rfl le_rfl le_rfl hp).two h₂ a.step.coprime⟩
  rw[hits,locus_mul]
  exact card_union_le _ _



end
end Aster71.Contact.Entry
end
