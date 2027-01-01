import ProximityPrize.SubmissionLower.BrVault19
import ProximityPrize.SubmissionLower.BoxCutPack19
import ProximityPrize.SubmissionLower.SlimDeck19
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace BoxFlight19
open Scalar7109.Discs DiscMark18 BoxOrder19
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:Form k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
theorem marked_fail{P:Scalar7109.Discs.Biv k}
  {a b w c d:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
  (h:¬LineCap pin msg d a b w c P):
  ∃Q:Scalar7109.Discs.Biv k,Irreducible Q∧Q.natDegree=1 ∧
   w*height d Q+c<(a+b)*(∑i,agree pin msg Q i)+w*d:=by
 unfold LineCap at h
 push Not at h
 obtain⟨Q,_,hp,hd,ht⟩:=h
 refine⟨Q,hp,hd,ht.trans_le (Nat.add_le_add_right ?_ _)⟩
 rw[mul_sum]
 apply sum_le_sum
 intro i _
 rw[add_mul]
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (level_shape hp.ne_zero _ _).1) _
theorem agree_total_le{ι:Type} [Fintype ι]{P:Scalar7109.Discs.Biv k}
  (hc:Fintype.card ι=262144)(hp:Irreducible P)(hd:P.natDegree=1)
  (pin msg:ι→k):(∑i,agree pin msg P i)≤262144:=by
 refine(sum_le_sum (s:=univ) (fun i _=>agree_le hp hd pin msg i)).trans ?_
 rw[sum_const,card_univ,hc,smul_eq_mul,mul_one]
theorem pole_gap(H:Form k)(hh:h≤1107):
  altitude 132178 H+h*H.totalDegree≤altitude (131071+h) H+1107*H.totalDegree:=by
 have hd:altitude 132178 H≤altitude (131071+h) H+(1107-h)*H.totalDegree:=by
  refine altitude_iff.mpr fun x hx=> ?_
  have h₀:=Nat.add_le_add (Raw.ceiling (131071+h) H x hx)
   (Nat.mul_le_mul_left (1107-h) (show x.degree≤H.totalDegree from MvPolynomial.le_totalDegree hx))
  rw[add_assoc,←add_mul,show 131071+h+(1107-h)=132178 by omega] at h₀
  exact h₀
 have hc:=Nat.add_le_add_right hd (h*H.totalDegree)
 rw[add_assoc,←add_mul,Nat.sub_add_cancel hh] at hc
 exact hc
structure Tariff where
 dim:ℕ
 a:ℕ
 r:ℕ
 p:ℕ
 o:ℕ
 f:ℕ
 g:ℕ
 w:ℕ
 c:ℕ
namespace Tariff
variable{v:Tariff}
structure Valid(b n:ℕ) (v:Tariff):Prop where
 net:Hexa18.Net 132178 v.dim v.a v.r v.p v.o v.f v.g v.w v.c
 fits:b≤v.dim+n
 scale:BoxOrder19.norm v.a v.r v.p v.o v.f v.g=10000
 height:v.w*132178≤v.c
def Cap(ρ:K →+* k)(fam:Family)(P:Scalar7109.Discs.Biv k)(v:Tariff):Prop:=
 LineCap (grid ρ) (word ρ fam) 132178 0 10000 v.w v.c P
def base(b u n:ℕ)(v:Tariff):=bar b u n v.a v.r v.p v.o v.f v.g v.w v.c
def rule(b u n c w:ℕ)(v:Tariff):Rule:=
 ⟨10000,(v.base b u n).h,(v.base b u n).f,(v.base b u n).g,c,w⟩
def Price(b u n L h s:ℕ)(v:Tariff):Prop:=
 10000*s+((v.base b u n).h+(v.base b u n).f*(h*b)) ≤
  (v.base b u n).g+(v.base b u n).f*(L+1107*b)
theorem scale_base(hv:v.Valid b n):(v.base b u n).c=10000:=by
 unfold base bar
 split
 · exact hv.scale
 split
 · exact hv.scale
 split<;>exact hv.scale
theorem apply_cost{ν:Shape}{μ:I→ℕ}(hcost:Handles ρ fam H μ u ν)
  (hh:h≤1107)(hv:v.Valid H.totalDegree ν.degree)
  (hc:v.Cap ρ fam (fiber H ν)):
  v.Price H.totalDegree u ν.degree (altitude (131071+h) H) h (∑i,μ i):=by
 have hline:Hexa18.Line (grid ρ) (word ρ fam) 132178 v.a v.r v.p v.o v.f v.g v.w v.c
   (fiber H ν):=by
  unfold Hexa18.Line
  change LineCap _ _ _ 0 (BoxOrder19.norm _ _ _ _ _ _) _ _ _
  rw[hv.scale]
  exact hc
 have hu:(v.base H.totalDegree u ν.degree).Pays (altitude 132178 H) (∑i,μ i):=
  hcost hv.net hv.fits hline hv.height
 unfold AffineBar.Pays at hu
 rw[scale_base hv] at hu
 have hd:=Nat.mul_le_mul_left (v.base H.totalDegree u ν.degree).f (pole_gap H hh)
 rw[Nat.mul_add,Nat.mul_add] at hd
 unfold Price
 rw[Nat.mul_add _ (altitude _ _)]
 omega
end Tariff
variable{v v':Tariff}
def Desk(ρ:K →+* k)(fam:Family)(P:Scalar7109.Discs.Biv k)
  (b u n L h s:ℕ):Prop:=
 ∀v:Tariff,v.Valid b n→v.Cap ρ fam P→v.Price b u n L h s
def Start(d b u W i j n:ℕ)(v:Tariff):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:Scalar7109.Discs.Biv k)(L h s:ℕ),Fits fam 132178 →
  924≤h→h≤1107→i≤L→ L≤j→(131071+h)*b≤L →
  Desk ρ fam P b u n L h s→v.Cap ρ fam P→ Stock ρ fam d b u W L h s
theorem begin_rate(hv:v.Valid b n)
  (hw:Window d b u W 0 i j 0 0 (v.rule b u n 0 0)):
  Start d b u W i j n v:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 exact⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,
  hw _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp[Tariff.rule]⟩⟩
theorem Start.step(hprev:Start d b u W i j n v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b n)
  (hw:Window d b u W 1 i j 132178 m (v'.rule b u n v.c v.w)):
  Start d b u W i j n v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
 obtain⟨Q,hQ,hg,hr⟩:=marked_fail hcap
 rw[Nat.zero_add] at hr
 have ho:132178≤height 132178 Q:=by
  simpa only[hg,mul_one] using height_floor hQ.ne_zero 132178
 have hu:=agree_total_le IRSProfile.card_index hQ hg (grid ρ) (word ρ fam)
 have hn:height 132178 Q≤m:=by
  by_contra! h
  have hy:=Nat.mul_le_mul_left v.w (show m+1≤height 132178 Q from h)
  omega
 exact⟨1,_,_,agree_le hQ hg _ _,linear_mark hQ hg fit ρ,
  hw _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩
def Done(d b u W i j n:ℕ):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:Scalar7109.Discs.Biv k)(L h s:ℕ),Fits fam 132178 →
  924≤h→h≤1107→i≤L→ L≤j→(131071+h)*b≤L →
  Desk ρ fam P b u n L h s→ Stock ρ fam d b u W L h s
theorem Start.done(hprev:Start d b u W i j n v)
  (hw:10000≤v.w)(hc:10000*(262144-178286+132178)≤v.c):
  Done d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
  ((BoxTiny19.fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index (by rwa[zero_add]) (by rwa[zero_add]) P)
theorem Done.join(h₁:Done d b u W i t n)(h₂:Done d b u W (t+1) j n):Done d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 by_cases h:L≤t
 · exact h₁ k ρ fam P L _ s fit hf hh hi h hd hq
 exact h₂ k ρ fam P L _ s fit hf hh (by omega) hj hd hq
theorem pack(hlo:5≤u)(hhi:u≤7)
  (hp:∀n,(u+2)/3≤n→n≤u→Done d b u W i j n):Low d b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 obtain⟨ν,_,_,_,hn,hn',_,hh⟩:=basis (E:=E) ha.prime.ne_zero hu hlo hhi hm
 subst b
 exact hp ν.degree hn hn' k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (altitude_degree _ ha.prime.ne_zero) (fun _ hv hc=>Tariff.apply_cost hh ht hv hc)
end BoxFlight19
end Aster71.Contact
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
-- This specializes the moment argument from the Harvest18 contributors to weight eight.
def restrict8(m:ℕ)(g:ℕ→ℤ)(x:Tri):ℤ:=
 if wt x≤ m then g (x.1+9*x.2.1+45*x.2.2) else 0
def tripleList8:List Tri:=[(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,3,0),(0,4,0),(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,2,0),(1,2,1),(1,3,0),(2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,2,0),(2,3,0),(3,0,0),(3,0,1),(3,1,0),(3,1,1),(3,2,0),(4,0,0),(4,0,1),(4,1,0),(4,2,0),(5,0,0),(5,0,1),(5,1,0),(6,0,0),(6,1,0),(7,0,0),(8,0,0)]
theorem in_list8{x:Tri}(hx:wt x≤8):x∈tripleList8:=by
 rcases x with ⟨a,b,c⟩
 change a+2*b+3*c≤8 at hx
 have ha:a≤8:=by omega
 have hb:b≤4:=by omega
 have hc:c≤2:=by omega
 interval_cases a<;>interval_cases b<;>interval_cases c<;>first | decide | omega
def tableEight:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 8,0,3,(0,1,2),t=>if t=0 then 32 else if t=1 then 32 else if t=9 then 20 else if t=2 then 32 else if t=10 then 20 else if t=3 then 12 else if t=18 then 8 else if t=11 then 8 else if t=19 then 4 else 0
 | 8,0,3,(0,4,0),t=>if t=0 then 8 else if t=1 then 8 else if t=2 then 8 else if t=3 then 8 else if t=4 then 4 else 0
 | 8,0,3,(1,2,1),t=>if t=0 then 96 else if t=1 then 68 else if t=9 then 20 else if t=2 then 40 else if t=10 then 12 else if t=3 then 12 else if t=11 then 4 else 0
 | 8,0,3,(2,0,2),t=>if t=0 then 48 else if t=1 then 20 else if t=9 then 20 else if t=2 then 4 else if t=10 then 4 else if t=18 then 4 else 0
 | 8,0,3,(2,3,0),t=>if t=0 then 64 else if t=1 then 36 else if t=2 then 16 else if t=3 then 4 else 0
 | 8,0,3,(3,1,1),t=>if t=0 then 128 else if t=1 then 44 else if t=9 then 20 else if t=2 then 8 else if t=10 then 4 else 0
 | 8,0,3,(4,2,0),t=>if t=0 then 80 else if t=1 then 24 else if t=2 then 4 else 0
 | 8,0,3,(5,0,1),t=>if t=0 then 32 else if t=1 then 4 else if t=9 then 4 else 0
 | 8,0,3,(6,1,0),t=>if t=0 then 32 else if t=1 then 4 else 0
 | 8,0,3,(8,0,0),t=>if t=0 then 4 else 0
 | 8,1,3,(0,1,2),t=>if t=0 then -224 else if t=1 then -168 else if t=9 then -108 else if t=2 then -72 else if t=45 then -68 else if t=10 then -52 else if t=3 then -16 else if t=18 then -32 else if t=46 then -36 else if t=11 then -12 else if t=54 then -16 else if t=19 then -8 else if t=47 then -8 else if t=27 then -4 else if t=55 then -4 else 0
 | 8,1,3,(0,4,0),t=>if t=0 then -56 else if t=1 then -56 else if t=9 then -16 else if t=2 then -32 else if t=45 then -16 else if t=10 then -12 else if t=3 then -8 else if t=46 then -12 else if t=11 then -4 else if t=4 then 4 else if t=47 then -4 else if t=5 then 4 else 0
 | 8,1,3,(1,2,1),t=>if t=0 then -672 else if t=1 then -504 else if t=9 then -264 else if t=2 then -240 else if t=45 then -184 else if t=10 then -140 else if t=3 then -76 else if t=18 then -56 else if t=46 then -100 else if t=11 then -40 else if t=4 then -16 else if t=54 then -28 else if t=19 then -16 else if t=47 then -24 else if t=12 then -4 else if t=5 then -4 else if t=55 then -8 else 0
 | 8,1,3,(2,0,2),t=>if t=0 then -336 else if t=1 then -112 else if t=9 then -112 else if t=2 then -28 else if t=45 then -72 else if t=10 then -28 else if t=3 then -4 else if t=18 then -28 else if t=46 then -12 else if t=11 then -4 else if t=54 then -12 else if t=19 then -4 else if t=27 then -4 else 0
 | 8,1,3,(2,3,0),t=>if t=0 then -448 else if t=1 then -280 else if t=9 then -100 else if t=2 then -128 else if t=45 then -100 else if t=10 then -48 else if t=3 then -36 else if t=46 then -48 else if t=11 then -12 else if t=47 then -12 else if t=5 then 4 else 0
 | 8,1,3,(3,1,1),t=>if t=0 then -896 else if t=1 then -392 else if t=9 then -272 else if t=2 then -128 else if t=45 then -192 else if t=10 then -88 else if t=3 then -24 else if t=18 then -48 else if t=46 then -56 else if t=11 then -16 else if t=54 then -24 else if t=19 then -8 else if t=47 then -8 else if t=55 then -4 else 0
 | 8,1,3,(4,2,0),t=>if t=0 then -560 else if t=1 then -224 else if t=9 then -104 else if t=2 then -68 else if t=45 then -104 else if t=10 then -28 else if t=3 then -12 else if t=46 then -28 else if t=11 then -4 else if t=47 then -4 else 0
 | 8,1,3,(5,0,1),t=>if t=0 then -224 else if t=1 then -56 else if t=9 then -56 else if t=2 then -8 else if t=45 then -40 else if t=10 then -8 else if t=18 then -8 else if t=46 then -4 else if t=54 then -4 else 0
 | 8,1,3,(6,1,0),t=>if t=0 then -224 else if t=1 then -56 else if t=9 then -36 else if t=2 then -8 else if t=45 then -36 else if t=10 then -4 else if t=46 then -4 else 0
 | 8,1,3,(8,0,0),t=>if t=0 then -28 else if t=1 then -4 else if t=9 then -4 else if t=45 then -4 else 0
 | 8,2,3,(0,1,2),t=>if t=0 then 224 else if t=1 then 84 else if t=9 then 84 else if t=2 then 24 else if t=45 then 84 else if t=10 then 24 else if t=3 then 4 else if t=18 then 24 else if t=46 then 24 else if t=11 then 4 else if t=54 then 24 else if t=19 then 4 else if t=47 then 4 else if t=90 then 24 else if t=27 then 4 else if t=55 then 4 else if t=63 then 4 else if t=91 then 4 else 0
 | 8,2,3,(0,4,0),t=>if t=0 then 56 else if t=9 then 16 else if t=2 then -24 else if t=45 then 16 else if t=10 then -4 else if t=3 then -24 else if t=18 then 4 else if t=46 then -4 else if t=11 then -8 else if t=4 then -12 else if t=54 then 4 else if t=47 then -8 else if t=12 then -4 else if t=90 then 4 else if t=48 then -4 else if t=6 then 4 else 0
 | 8,2,3,(1,2,1),t=>if t=0 then 1120 else if t=1 then 504 else if t=9 then 432 else if t=2 then 192 else if t=45 then 412 else if t=10 then 152 else if t=3 then 52 else if t=18 then 120 else if t=46 then 144 else if t=11 then 36 else if t=54 then 108 else if t=19 then 24 else if t=47 then 36 else if t=5 then -12 else if t=90 then 96 else if t=27 then 16 else if t=55 then 20 else if t=48 then 4 else if t=13 then -4 else if t=6 then -8 else if t=63 then 8 else if t=91 then 16 else 0
 | 8,2,3,(2,0,2),t=>if t=0 then 336 else if t=1 then 168 else if t=9 then 144 else if t=2 then 84 else if t=45 then 124 else if t=10 then 64 else if t=3 then 44 else if t=18 then 48 else if t=46 then 48 else if t=11 then 28 else if t=4 then 24 else if t=54 then 36 else if t=19 then 16 else if t=47 then 16 else if t=12 then 12 else if t=5 then 12 else if t=90 then 24 else if t=27 then 8 else if t=55 then 8 else if t=20 then 4 else if t=48 then 4 else if t=13 then 4 else if t=6 then 4 else if t=63 then 4 else 0
 | 8,2,3,(2,3,0),t=>if t=0 then 1120 else if t=1 then 504 else if t=9 then 396 else if t=2 then 176 else if t=45 then 396 else if t=10 then 136 else if t=3 then 36 else if t=18 then 88 else if t=46 then 136 else if t=11 then 28 else if t=54 then 88 else if t=19 then 16 else if t=47 then 28 else if t=5 then 4 else if t=90 then 88 else if t=55 then 16 else if t=6 then 8 else if t=91 then 16 else 0
 | 8,2,3,(3,1,1),t=>if t=0 then 1568 else if t=1 then 672 else if t=9 then 600 else if t=2 then 240 else if t=45 then 540 else if t=10 then 200 else if t=3 then 60 else if t=18 then 168 else if t=46 then 168 else if t=11 then 44 else if t=54 then 136 else if t=19 then 32 else if t=47 then 32 else if t=5 then -12 else if t=90 then 104 else if t=27 then 24 else if t=55 then 20 else if t=13 then -4 else if t=6 then -8 else if t=63 then 12 else if t=91 then 8 else 0
 | 8,2,3,(4,2,0),t=>if t=0 then 1568 else if t=1 then 672 else if t=9 then 528 else if t=2 then 228 else if t=45 then 528 else if t=10 then 168 else if t=3 then 48 else if t=18 then 108 else if t=46 then 168 else if t=11 then 32 else if t=54 then 108 else if t=19 then 16 else if t=47 then 32 else if t=90 then 108 else if t=55 then 16 else if t=6 then 4 else if t=91 then 16 else 0
 | 8,2,3,(5,0,1),t=>if t=0 then 448 else if t=1 then 168 else if t=9 then 168 else if t=2 then 48 else if t=45 then 144 else if t=10 then 48 else if t=3 then 8 else if t=18 then 48 else if t=46 then 36 else if t=11 then 8 else if t=54 then 36 else if t=19 then 8 else if t=47 then 4 else if t=90 then 24 else if t=27 then 8 else if t=55 then 4 else if t=63 then 4 else 0
 | 8,2,3,(6,1,0),t=>if t=0 then 672 else if t=1 then 252 else if t=9 then 212 else if t=2 then 72 else if t=45 then 212 else if t=10 then 56 else if t=3 then 12 else if t=18 then 40 else if t=46 then 56 else if t=11 then 8 else if t=54 then 40 else if t=19 then 4 else if t=47 then 8 else if t=90 then 40 else if t=55 then 4 else if t=91 then 4 else 0
 | 8,2,3,(8,0,0),t=>if t=0 then 84 else if t=1 then 24 else if t=9 then 24 else if t=2 then 4 else if t=45 then 24 else if t=10 then 4 else if t=18 then 4 else if t=46 then 4 else if t=54 then 4 else if t=90 then 4 else 0
 | 8,8,3,(0,1,2),t=>if t=99 then -4 else 0
 | 8,8,3,(0,4,0),t=>if t=36 then 4 else 0
 | 8,8,3,(1,2,1),t=>if t=64 then 4 else 0
 | 8,8,3,(2,0,2),t=>if t=92 then 4 else 0
 | 8,8,3,(2,3,0),t=>if t=29 then -4 else 0
 | 8,8,3,(3,1,1),t=>if t=57 then -4 else 0
 | 8,8,3,(4,2,0),t=>if t=22 then 4 else 0
 | 8,8,3,(5,0,1),t=>if t=50 then 4 else 0
 | 8,8,3,(6,1,0),t=>if t=15 then -4 else 0
 | 8,8,3,(8,0,0),t=>if t=8 then 4 else 0
 | 8,0,4,(0,4,0),t=>if t=0 then 8 else if t=1 then 8 else if t=2 then 8 else if t=3 then 8 else if t=4 then 4 else 0
 | 8,0,4,(1,2,1),t=>if t=0 then 96 else if t=1 then 68 else if t=9 then 20 else if t=2 then 40 else if t=10 then 12 else if t=3 then 12 else if t=11 then 4 else 0
 | 8,0,4,(2,0,2),t=>if t=0 then 48 else if t=1 then 20 else if t=9 then 20 else if t=2 then 4 else if t=10 then 4 else if t=18 then 4 else 0
 | 8,0,4,(2,3,0),t=>if t=0 then 64 else if t=1 then 36 else if t=2 then 16 else if t=3 then 4 else 0
 | 8,0,4,(3,1,1),t=>if t=0 then 128 else if t=1 then 44 else if t=9 then 20 else if t=2 then 8 else if t=10 then 4 else 0
 | 8,0,4,(4,2,0),t=>if t=0 then 80 else if t=1 then 24 else if t=2 then 4 else 0
 | 8,0,4,(5,0,1),t=>if t=0 then 32 else if t=1 then 4 else if t=9 then 4 else 0
 | 8,0,4,(6,1,0),t=>if t=0 then 32 else if t=1 then 4 else 0
 | 8,0,4,(8,0,0),t=>if t=0 then 4 else 0
 | 8,3,4,(0,4,0),t=>if t=0 then 280 else if t=1 then 196 else if t=9 then 160 else if t=2 then 120 else if t=45 then 140 else if t=10 then 100 else if t=3 then 60 else if t=18 then 76 else if t=46 then 84 else if t=11 then 52 else if t=4 then 20 else if t=54 then 60 else if t=19 then 40 else if t=47 then 40 else if t=12 then 20 else if t=90 then 44 else if t=27 then 24 else if t=55 then 28 else if t=20 then 16 else if t=48 then 12 else if t=13 then 4 else if t=6 then -4 else if t=63 then 12 else if t=91 then 16 else if t=28 then 8 else if t=56 then 8 else if t=21 then 4 else 0
 | 8,3,4,(1,2,1),t=>if t=0 then -448 else if t=1 then -252 else if t=9 then -240 else if t=2 then -120 else if t=45 then -220 else if t=10 then -120 else if t=3 then -40 else if t=18 then -112 else if t=46 then -104 else if t=11 then -48 else if t=54 then -96 else if t=19 then -48 else if t=47 then -36 else if t=12 then -12 else if t=5 then 12 else if t=90 then -80 else if t=27 then -40 else if t=55 then -36 else if t=20 then -16 else if t=48 then -4 else if t=6 then 8 else if t=63 then -28 else if t=91 then -24 else if t=28 then -12 else if t=56 then -8 else if t=21 then -4 else if t=49 then 4 else 0
 | 8,3,4,(2,0,2),t=>if t=0 then -112 else if t=1 then -84 else if t=9 then -60 else if t=2 then -60 else if t=45 then -60 else if t=10 then -40 else if t=3 then -40 else if t=18 then -24 else if t=46 then -40 else if t=11 then -24 else if t=4 then -24 else if t=54 then -24 else if t=19 then -12 else if t=47 then -24 else if t=12 then -12 else if t=5 then -12 else if t=90 then -24 else if t=27 then -4 else if t=55 then -12 else if t=20 then -4 else if t=48 then -12 else if t=13 then -4 else if t=6 then -4 else if t=63 then -4 else if t=91 then -12 else if t=56 then -4 else if t=49 then -4 else 0
 | 8,3,4,(2,3,0),t=>if t=0 then 448 else if t=1 then 420 else if t=9 then 300 else if t=2 then 320 else if t=45 then 240 else if t=10 then 240 else if t=3 then 200 else if t=18 then 160 else if t=46 then 192 else if t=11 then 152 else if t=4 then 96 else if t=54 then 112 else if t=19 then 104 else if t=47 then 116 else if t=12 then 72 else if t=5 then 28 else if t=90 then 64 else if t=27 then 56 else if t=55 then 68 else if t=20 then 48 else if t=48 then 48 else if t=13 then 20 else if t=63 then 20 else if t=91 then 32 else if t=28 then 24 else if t=56 then 24 else if t=21 then 12 else if t=49 then 8 else 0
 | 8,3,4,(3,1,1),t=>if t=0 then -1344 else if t=1 then -840 else if t=9 then -720 else if t=2 then -480 else if t=45 then -660 else if t=10 then -400 else if t=3 then -240 else if t=18 then -320 else if t=46 then -352 else if t=11 then -192 else if t=4 then -96 else if t=54 then -272 else if t=19 then -144 else if t=47 then -156 else if t=12 then -72 else if t=5 then -24 else if t=90 then -224 else if t=27 then -96 else if t=55 then -108 else if t=20 then -48 else if t=48 then -48 else if t=13 then -16 else if t=63 then -60 else if t=91 then -72 else if t=28 then -24 else if t=56 then -24 else if t=21 then -8 else if t=49 then -4 else 0
 | 8,3,4,(4,2,0),t=>if t=0 then -224 else if t=1 then 84 else if t=2 then 180 else if t=45 then -60 else if t=10 then 120 else if t=3 then 160 else if t=18 then 60 else if t=46 then 72 else if t=11 then 120 else if t=4 then 96 else if t=54 then 12 else if t=19 then 80 else if t=47 then 84 else if t=12 then 72 else if t=5 then 36 else if t=90 then -36 else if t=27 then 40 else if t=55 then 44 else if t=20 then 48 else if t=48 then 48 else if t=13 then 24 else if t=6 then 4 else if t=63 then 4 else if t=91 then 8 else if t=28 then 24 else if t=56 then 24 else if t=21 then 12 else if t=49 then 12 else 0
 | 8,3,4,(5,0,1),t=>if t=0 then -672 else if t=1 then -420 else if t=9 then -360 else if t=2 then -240 else if t=45 then -324 else if t=10 then -200 else if t=3 then -120 else if t=18 then -160 else if t=46 then -172 else if t=11 then -96 else if t=4 then -48 else if t=54 then -132 else if t=19 then -72 else if t=47 then -76 else if t=12 then -36 else if t=5 then -12 else if t=90 then -104 else if t=27 then -48 else if t=55 then -52 else if t=20 then -24 else if t=48 then -24 else if t=13 then -8 else if t=63 then -28 else if t=91 then -32 else if t=28 then -12 else if t=56 then -12 else if t=21 then -4 else if t=49 then -4 else 0
 | 8,3,4,(6,1,0),t=>if t=0 then -448 else if t=1 then -140 else if t=9 then -160 else if t=45 then -180 else if t=10 then -16 else if t=3 then 40 else if t=18 then -32 else if t=46 then -32 else if t=11 then 28 else if t=4 then 32 else if t=54 then -48 else if t=19 then 16 else if t=47 then 16 else if t=12 then 24 else if t=5 then 12 else if t=90 then -64 else if t=27 then 4 else if t=55 then 4 else if t=20 then 16 else if t=48 then 16 else if t=13 then 8 else if t=63 then -8 else if t=91 then -8 else if t=28 then 8 else if t=56 then 8 else if t=21 then 4 else if t=49 then 4 else 0
 | 8,3,4,(8,0,0),t=>if t=0 then -140 else if t=1 then -60 else if t=9 then -60 else if t=2 then -20 else if t=45 then -60 else if t=10 then -20 else if t=3 then -4 else if t=18 then -20 else if t=46 then -20 else if t=11 then -4 else if t=54 then -20 else if t=19 then -4 else if t=47 then -4 else if t=90 then -20 else if t=27 then -4 else if t=55 then -4 else if t=63 then -4 else if t=91 then -4 else 0
 | 8,0,5,(2,3,0),t=>if t=0 then 64 else if t=1 then 36 else if t=2 then 16 else if t=3 then 4 else 0
 | 8,0,5,(3,1,1),t=>if t=0 then 128 else if t=1 then 44 else if t=9 then 20 else if t=2 then 8 else if t=10 then 4 else 0
 | 8,0,5,(4,2,0),t=>if t=0 then 80 else if t=1 then 24 else if t=2 then 4 else 0
 | 8,0,5,(5,0,1),t=>if t=0 then 32 else if t=1 then 4 else if t=9 then 4 else 0
 | 8,0,5,(6,1,0),t=>if t=0 then 32 else if t=1 then 4 else 0
 | 8,0,5,(8,0,0),t=>if t=0 then 4 else 0
 | 8,1,5,(2,3,0),t=>if t=0 then -392 else if t=1 then -224 else if t=9 then -84 else if t=2 then -96 else if t=45 then -84 else if t=10 then -36 else if t=3 then -28 else if t=46 then -36 else if t=11 then -8 else if t=4 then -4 else if t=47 then -8 else 0
 | 8,1,5,(3,1,1),t=>if t=0 then -1008 else if t=1 then -336 else if t=9 then -276 else if t=2 then -84 else if t=45 then -196 else if t=10 then -64 else if t=3 then -12 else if t=18 then -44 else if t=46 then -32 else if t=11 then -8 else if t=54 then -20 else if t=19 then -4 else 0
 | 8,1,5,(4,2,0),t=>if t=0 then -560 else if t=1 then -224 else if t=9 then -104 else if t=2 then -68 else if t=45 then -104 else if t=10 then -28 else if t=3 then -12 else if t=46 then -28 else if t=11 then -4 else if t=47 then -4 else 0
 | 8,1,5,(5,0,1),t=>if t=0 then -224 else if t=1 then -56 else if t=9 then -56 else if t=2 then -8 else if t=45 then -40 else if t=10 then -8 else if t=18 then -8 else if t=46 then -4 else if t=54 then -4 else 0
 | 8,1,5,(6,1,0),t=>if t=0 then -224 else if t=1 then -56 else if t=9 then -36 else if t=2 then -8 else if t=45 then -36 else if t=10 then -4 else if t=46 then -4 else 0
 | 8,1,5,(8,0,0),t=>if t=0 then -28 else if t=1 then -4 else if t=9 then -4 else if t=45 then -4 else 0
 | 8,2,5,(2,3,0),t=>if t=0 then -2352 else if t=1 then -1176 else if t=9 then -996 else if t=2 then -496 else if t=45 then -836 else if t=10 then -416 else if t=3 then -156 else if t=18 then -320 else if t=46 then -320 else if t=11 then -132 else if t=4 then -24 else if t=54 then -224 else if t=19 then -96 else if t=47 then -84 else if t=12 then -24 else if t=5 then 4 else if t=90 then -128 else if t=27 then -48 else if t=55 then -48 else if t=20 then -16 else if t=48 then -8 else 0
 | 8,2,5,(3,1,1),t=>if t=0 then 2744 else if t=1 then 1344 else if t=9 then 1104 else if t=2 then 564 else if t=45 then 944 else if t=10 then 444 else if t=3 then 184 else if t=18 then 324 else if t=46 then 348 else if t=11 then 136 else if t=4 then 36 else if t=54 then 232 else if t=19 then 88 else if t=47 then 88 else if t=12 then 24 else if t=90 then 140 else if t=27 then 40 else if t=55 then 44 else if t=20 then 12 else if t=48 then 8 else 0
 | 8,2,5,(4,2,0),t=>if t=0 then -1848 else if t=1 then -1008 else if t=9 then -848 else if t=2 then -468 else if t=45 then -688 else if t=10 then -388 else if t=3 then -168 else if t=18 then -296 else if t=46 then -292 else if t=11 then -136 else if t=4 then -36 else if t=54 then -200 else if t=19 then -96 else if t=47 then -88 else if t=12 then -28 else if t=90 then -104 else if t=27 then -48 else if t=55 then -48 else if t=20 then -16 else if t=48 then -12 else 0
 | 8,2,5,(5,0,1),t=>if t=0 then 1064 else if t=1 then 504 else if t=9 then 424 else if t=2 then 204 else if t=45 then 360 else if t=10 then 164 else if t=3 then 64 else if t=18 then 124 else if t=46 then 128 else if t=11 then 48 else if t=4 then 12 else if t=54 then 88 else if t=19 then 32 else if t=47 then 32 else if t=12 then 8 else if t=90 then 52 else if t=27 then 16 else if t=55 then 16 else if t=20 then 4 else if t=48 then 4 else 0
 | 8,2,5,(6,1,0),t=>if t=0 then -168 else if t=1 then -168 else if t=9 then -128 else if t=2 then -108 else if t=45 then -88 else if t=10 then -84 else if t=3 then -48 else if t=18 then -60 else if t=46 then -60 else if t=11 then -36 else if t=4 then -12 else if t=54 then -36 else if t=19 then -24 else if t=47 then -24 else if t=12 then -8 else if t=90 then -12 else if t=27 then -12 else if t=55 then -12 else if t=20 then -4 else if t=48 then -4 else 0
 | 8,2,5,(8,0,0),t=>if t=0 then 84 else if t=1 then 24 else if t=9 then 24 else if t=2 then 4 else if t=45 then 24 else if t=10 then 4 else if t=18 then 4 else if t=46 then 4 else if t=54 then 4 else if t=90 then 4 else 0
 | 8,4,5,(2,3,0),t=>if t=1 then -28 else if t=9 then -4 else if t=2 then -40 else if t=10 then -20 else if t=3 then -40 else if t=46 then -16 else if t=11 then -24 else if t=4 then -32 else if t=54 then 4 else if t=19 then -8 else if t=47 then -20 else if t=12 then -20 else if t=5 then -20 else if t=90 then 8 else if t=27 then 8 else if t=55 then -4 else if t=20 then -8 else if t=48 then -16 else if t=13 then -12 else if t=6 then -8 else if t=63 then 12 else if t=28 then 4 else if t=56 then -4 else if t=21 then -4 else if t=49 then -8 else if t=14 then -4 else 0
 | 8,4,5,(3,1,1),t=>if t=0 then 224 else if t=1 then 168 else if t=9 then 144 else if t=2 then 120 else if t=45 then 140 else if t=10 then 100 else if t=3 then 80 else if t=18 then 80 else if t=46 then 96 else if t=11 then 64 else if t=4 then 48 else if t=54 then 76 else if t=19 then 48 else if t=47 then 60 else if t=12 then 36 else if t=5 then 24 else if t=90 then 72 else if t=27 then 32 else if t=55 then 44 else if t=20 then 24 else if t=48 then 32 else if t=13 then 16 else if t=6 then 8 else if t=63 then 28 else if t=91 then 40 else if t=28 then 12 else if t=56 then 20 else if t=21 then 8 else if t=49 then 12 else if t=14 then 4 else 0
 | 8,4,5,(4,2,0),t=>if t=0 then 336 else if t=1 then 168 else if t=9 then 192 else if t=2 then 60 else if t=45 then 200 else if t=10 then 80 else if t=18 then 100 else if t=46 then 88 else if t=11 then 16 else if t=4 then -24 else if t=54 then 108 else if t=19 then 32 else if t=47 then 24 else if t=12 then -12 else if t=5 then -24 else if t=90 then 116 else if t=27 then 48 else if t=55 then 40 else if t=48 then -4 else if t=13 then -16 else if t=6 then -12 else if t=63 then 56 else if t=91 then 48 else if t=28 then 12 else if t=56 then 8 else if t=21 then -8 else if t=49 then -8 else if t=14 then -8 else 0
 | 8,4,5,(5,0,1),t=>if t=0 then 224 else if t=1 then 168 else if t=9 then 144 else if t=2 then 120 else if t=45 then 136 else if t=10 then 100 else if t=3 then 80 else if t=18 then 80 else if t=46 then 92 else if t=11 then 64 else if t=4 then 48 else if t=54 then 72 else if t=19 then 48 else if t=47 then 56 else if t=12 then 36 else if t=5 then 24 else if t=90 then 64 else if t=27 then 32 else if t=55 then 40 else if t=20 then 24 else if t=48 then 28 else if t=13 then 16 else if t=6 then 8 else if t=63 then 24 else if t=91 then 32 else if t=28 then 12 else if t=56 then 16 else if t=21 then 8 else if t=49 then 8 else if t=14 then 4 else 0
 | 8,4,5,(6,1,0),t=>if t=0 then 448 else if t=1 then 252 else if t=9 then 256 else if t=2 then 120 else if t=45 then 260 else if t=10 then 124 else if t=3 then 40 else if t=18 then 128 else if t=46 then 128 else if t=11 then 44 else if t=54 then 132 else if t=19 then 48 else if t=47 then 48 else if t=12 then 4 else if t=5 then -12 else if t=90 then 136 else if t=27 then 52 else if t=55 then 52 else if t=20 then 8 else if t=48 then 8 else if t=13 then -8 else if t=6 then -8 else if t=63 then 56 else if t=91 then 56 else if t=28 then 12 else if t=56 then 12 else if t=21 then -4 else if t=49 then -4 else if t=14 then -4 else 0
 | 8,4,5,(8,0,0),t=>if t=0 then 140 else if t=1 then 80 else if t=9 then 80 else if t=2 then 40 else if t=45 then 80 else if t=10 then 40 else if t=3 then 16 else if t=18 then 40 else if t=46 then 40 else if t=11 then 16 else if t=4 then 4 else if t=54 then 40 else if t=19 then 16 else if t=47 then 16 else if t=12 then 4 else if t=90 then 40 else if t=27 then 16 else if t=55 then 16 else if t=20 then 4 else if t=48 then 4 else if t=63 then 16 else if t=91 then 16 else if t=28 then 4 else if t=56 then 4 else 0
 | 8,0,6,(4,2,0),t=>if t=0 then 80 else if t=1 then 24 else if t=2 then 4 else 0
 | 8,0,6,(5,0,1),t=>if t=0 then 32 else if t=1 then 4 else if t=9 then 4 else 0
 | 8,0,6,(6,1,0),t=>if t=0 then 32 else if t=1 then 4 else 0
 | 8,0,6,(8,0,0),t=>if t=0 then 4 else 0
 | 8,5,6,(4,2,0),t=>if t=0 then -80 else if t=1 then -56 else if t=9 then -60 else if t=2 then -36 else if t=45 then -60 else if t=10 then -40 else if t=3 then -20 else if t=18 then -44 else if t=46 then -40 else if t=11 then -24 else if t=4 then -8 else if t=54 then -44 else if t=19 then -28 else if t=47 then -24 else if t=12 then -12 else if t=90 then -44 else if t=27 then -32 else if t=55 then -28 else if t=20 then -16 else if t=48 then -12 else if t=13 then -4 else if t=6 then 4 else if t=63 then -32 else if t=91 then -28 else if t=28 then -20 else if t=56 then -16 else if t=21 then -8 else if t=49 then -4 else if t=7 then 4 else 0
 | 8,5,6,(5,0,1),t=>if t=0 then -32 else if t=1 then -28 else if t=9 then -24 else if t=2 then -24 else if t=45 then -24 else if t=10 then -20 else if t=3 then -20 else if t=18 then -16 else if t=46 then -20 else if t=11 then -16 else if t=4 then -16 else if t=54 then -16 else if t=19 then -12 else if t=47 then -16 else if t=12 then -12 else if t=5 then -12 else if t=90 then -16 else if t=27 then -8 else if t=55 then -12 else if t=20 then -8 else if t=48 then -12 else if t=13 then -8 else if t=6 then -8 else if t=63 then -8 else if t=91 then -12 else if t=28 then -4 else if t=56 then -8 else if t=21 then -4 else if t=49 then -8 else if t=14 then -4 else if t=7 then -4 else 0
 | 8,5,6,(6,1,0),t=>if t=0 then -192 else if t=1 then -140 else if t=9 then -140 else if t=2 then -96 else if t=45 then -140 else if t=10 then -96 else if t=3 then -60 else if t=18 then -96 else if t=46 then -96 else if t=11 then -60 else if t=4 then -32 else if t=54 then -96 else if t=19 then -60 else if t=47 then -60 else if t=12 then -32 else if t=5 then -12 else if t=90 then -96 else if t=27 then -60 else if t=55 then -60 else if t=20 then -32 else if t=48 then -32 else if t=13 then -12 else if t=63 then -60 else if t=91 then -60 else if t=28 then -32 else if t=56 then -32 else if t=21 then -12 else if t=49 then -12 else if t=7 then 4 else 0
 | 8,5,6,(8,0,0),t=>if t=0 then -84 else if t=1 then -60 else if t=9 then -60 else if t=2 then -40 else if t=45 then -60 else if t=10 then -40 else if t=3 then -24 else if t=18 then -40 else if t=46 then -40 else if t=11 then -24 else if t=4 then -12 else if t=54 then -40 else if t=19 then -24 else if t=47 then -24 else if t=12 then -12 else if t=5 then -4 else if t=90 then -40 else if t=27 then -24 else if t=55 then -24 else if t=20 then -12 else if t=48 then -12 else if t=13 then -4 else if t=63 then -24 else if t=91 then -24 else if t=28 then -12 else if t=56 then -12 else if t=21 then -4 else if t=49 then -4 else 0
 | 8,0,7,(6,1,0),t=>if t=0 then 32 else if t=1 then 4 else 0
 | 8,0,7,(8,0,0),t=>if t=0 then 4 else 0
 | 8,1,7,(6,1,0),t=>if t=0 then -224 else if t=1 then -56 else if t=9 then -36 else if t=2 then -8 else if t=45 then -36 else if t=10 then -4 else if t=46 then -4 else 0
 | 8,1,7,(8,0,0),t=>if t=0 then -28 else if t=1 then -4 else if t=9 then -4 else if t=45 then -4 else 0
 | 8,3,7,(6,1,0),t=>if t=0 then 1232 else if t=1 then 840 else if t=9 then 700 else if t=2 then 520 else if t=45 then 568 else if t=10 then 424 else if t=3 then 280 else if t=18 then 320 else if t=46 then 320 else if t=11 then 220 else if t=4 then 120 else if t=54 then 216 else if t=19 then 152 else if t=47 then 144 else if t=12 then 88 else if t=5 then 32 else if t=90 then 112 else if t=27 then 76 else if t=55 then 76 else if t=20 then 48 else if t=48 then 40 else if t=13 then 20 else 0
 | 8,3,7,(8,0,0),t=>if t=0 then 532 else if t=1 then 360 else if t=9 then 300 else if t=2 then 220 else if t=45 then 244 else if t=10 then 180 else if t=3 then 116 else if t=18 then 136 else if t=46 then 136 else if t=11 then 92 else if t=4 then 48 else if t=54 then 92 else if t=19 then 64 else if t=47 then 60 else if t=12 then 36 else if t=5 then 12 else if t=90 then 48 else if t=27 then 32 else if t=55 then 32 else if t=20 then 20 else if t=48 then 16 else if t=13 then 8 else 0
 | 8,6,7,(6,1,0),t=>if t=0 then 32 else if t=1 then 28 else if t=9 then 28 else if t=2 then 24 else if t=45 then 28 else if t=10 then 24 else if t=3 then 20 else if t=18 then 24 else if t=46 then 24 else if t=11 then 20 else if t=4 then 16 else if t=54 then 24 else if t=19 then 20 else if t=47 then 20 else if t=12 then 16 else if t=5 then 12 else if t=90 then 24 else if t=27 then 20 else if t=55 then 20 else if t=20 then 16 else if t=48 then 16 else if t=13 then 12 else if t=6 then 8 else if t=63 then 20 else if t=91 then 20 else if t=28 then 16 else if t=56 then 16 else if t=21 then 12 else if t=49 then 12 else if t=14 then 8 else if t=7 then 4 else 0
 | 8,6,7,(8,0,0),t=>if t=0 then 28 else if t=1 then 24 else if t=9 then 24 else if t=2 then 20 else if t=45 then 24 else if t=10 then 20 else if t=3 then 16 else if t=18 then 20 else if t=46 then 20 else if t=11 then 16 else if t=4 then 12 else if t=54 then 20 else if t=19 then 16 else if t=47 then 16 else if t=12 then 12 else if t=5 then 8 else if t=90 then 20 else if t=27 then 16 else if t=55 then 16 else if t=20 then 12 else if t=48 then 12 else if t=13 then 8 else if t=6 then 4 else if t=63 then 16 else if t=91 then 16 else if t=28 then 12 else if t=56 then 12 else if t=21 then 8 else if t=49 then 8 else if t=14 then 4 else 0
 | 8,0,8,(8,0,0),t=>if t=0 then 4 else 0
 | 8,1,8,(8,0,0),t=>if t=0 then -28 else if t=1 then -4 else if t=9 then -4 else if t=45 then -4 else 0
 | 8,4,8,(8,0,0),t=>if t=0 then 28 else if t=1 then 24 else if t=9 then 20 else if t=2 then 20 else if t=45 then 16 else if t=10 then 16 else if t=3 then 16 else if t=18 then 12 else if t=46 then 12 else if t=11 then 12 else if t=4 then 12 else if t=54 then 8 else if t=19 then 8 else if t=47 then 8 else if t=12 then 8 else if t=5 then 8 else if t=90 then 4 else if t=27 then 4 else if t=55 then 4 else if t=20 then 4 else if t=48 then 4 else if t=13 then 4 else if t=6 then 4 else 0
 | 8,7,8,(8,0,0),t=>if t=0 then -4 else if t=1 then -4 else if t=9 then -4 else if t=2 then -4 else if t=45 then -4 else if t=10 then -4 else if t=3 then -4 else if t=18 then -4 else if t=46 then -4 else if t=11 then -4 else if t=4 then -4 else if t=54 then -4 else if t=19 then -4 else if t=47 then -4 else if t=12 then -4 else if t=5 then -4 else if t=90 then -4 else if t=27 then -4 else if t=55 then -4 else if t=20 then -4 else if t=48 then -4 else if t=13 then -4 else if t=6 then -4 else if t=63 then -4 else if t=91 then -4 else if t=28 then -4 else if t=56 then -4 else if t=21 then -4 else if t=49 then -4 else if t=14 then -4 else if t=7 then -4 else 0
 | _,_,_,_,_=>0
def eightRules(u k n loss:ℕ):Bool:=
 tripleList8.all fun v=>if wt v=u∧n≤size v then
  tripleList8.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict8 (u-loss) (tableEight u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem nz7r:eightRules 8 0 3 3=true :=Kq
theorem nel5:eightRules 8 1 3 2=true :=Kq
theorem nz7z:eightRules 8 2 3 1=true :=Kq
theorem nz7A:eightRules 8 8 3 0=true :=Kq
theorem nz7s:eightRules 8 0 4 4=true :=Kq
theorem nel8:eightRules 8 3 4 1=true :=Kq
theorem nz7t:eightRules 8 0 5 5=true :=Kq
theorem nel6:eightRules 8 1 5 3=true :=Kq
theorem nel7:eightRules 8 2 5 2=true :=Kq
theorem nem0:eightRules 8 4 5 1=true :=Kq
theorem nz7u:eightRules 8 0 6 6=true :=Kq
theorem ncX6:eightRules 8 5 6 1=true :=Kq
theorem nz7v:eightRules 8 0 7 7=true :=Kq
theorem nz7x:eightRules 8 1 7 4=true :=Kq
theorem nel9:eightRules 8 3 7 2=true :=Kq
theorem ncX7:eightRules 8 6 7 1=true :=Kq
theorem nz7w:eightRules 8 0 8 8=true :=Kq
theorem nz7y:eightRules 8 1 8 5=true :=Kq
theorem ncX5:eightRules 8 4 8 2=true :=Kq
theorem ncX8:eightRules 8 7 8 1=true :=Kq
theorem recover_eight{u k n r:ℕ}(hu:u=8)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:eightRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict8 (u-r) (tableEight u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list8 (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list8 (by omega))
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
theorem special_bound8[CharP k 2130706433]{h:Poly}
  {l:ℕ}(hu:u=8)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:eightRules u l n r=true)(hr':r≤u)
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
 obtain⟨f,hf,hf'⟩:=recover_eight hu h₀ hn hr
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
set_option maxHeartbeats 15000000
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
def cTwo(n:ℕ):ℕ:=if n≤4 then 3 else 4
def cMid(n:ℕ):ℕ:=if n≤5 then n else if n=6 then 5 else 6
theorem eight_single[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=8)(hH:Raw.index H=8)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:3≤n)(hn':n≤8)
  (hmin:∀x∈H.support,ord x=8→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+cTwo n≤ν.degree+2*z+j∧2*m+cMid n≤2*(ν.degree+j)+3*z∧m+cMid n≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} (ht:eightRules 8 l p r=true) (hp:p≤n) (hr:r≤8)
   (hx:z≤l∨8≤l):m+r≤ν.degree+z+j:=
  special_bound8 rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 change m≤ν.degree+z+j∧m+cTwo n≤ν.degree+2*z+j∧2*m+cMid n≤2*(ν.degree+j)+3*z∧m+cMid n≤ν.degree+3*z+j∧3*m+n≤3*(ν.degree+j)+4*z∧m+n≤ν.degree+4*z+j
 have h₀:=liftRow nz7A hn Dp (by omega)
 interval_cases n
 · simp only[cTwo,cMid] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow nz7r Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow nel5 Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow nz7z Dp Dp (by omega)
     omega
   omega
 · simp only[cTwo,cMid] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow nz7s Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow nel5 Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow nel8 Dp Dp (by omega)
     omega
   by_cases h3:z=3
   · have hx:=liftRow nel8 Dp Dp (by omega)
     omega
   omega
 · simp only[cTwo,cMid] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow nz7t Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow nel6 Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow nel7 Dp Dp (by omega)
     omega
   by_cases h3:z=3
   · have hx:=liftRow nem0 Dp Dp (by omega)
     omega
   by_cases h4:z=4
   · have hx:=liftRow nem0 Dp Dp (by omega)
     omega
   omega
 · simp only[cTwo,cMid] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow nz7u Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow nel6 Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow nel7 Dp Dp (by omega)
     omega
   by_cases h3:z=3
   · have hx:=liftRow ncX6 Dp Dp (by omega)
     omega
   by_cases h4:z=4
   · have hx:=liftRow ncX6 Dp Dp (by omega)
     omega
   by_cases h5:z=5
   · have hx:=liftRow ncX6 Dp Dp (by omega)
     omega
   omega
 · simp only[cTwo,cMid] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow nz7v Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow nz7x Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow nel9 Dp Dp (by omega)
     omega
   by_cases h3:z=3
   · have hx:=liftRow nel9 Dp Dp (by omega)
     omega
   by_cases h4:z=4
   · have hx:=liftRow ncX7 Dp Dp (by omega)
     omega
   by_cases h5:z=5
   · have hx:=liftRow ncX7 Dp Dp (by omega)
     omega
   by_cases h6:z=6
   · have hx:=liftRow ncX7 Dp Dp (by omega)
     omega
   omega
 · simp only[cTwo,cMid] ;norm_num
   by_cases h0:z=0
   · have hx:=liftRow nz7w Dp Dp (by omega)
     omega
   by_cases h1:z=1
   · have hx:=liftRow nz7y Dp Dp (by omega)
     omega
   by_cases h2:z=2
   · have hx:=liftRow ncX5 Dp Dp (by omega)
     omega
   by_cases h3:z=3
   · have hx:=liftRow ncX5 Dp Dp (by omega)
     omega
   by_cases h4:z=4
   · have hx:=liftRow ncX5 Dp Dp (by omega)
     omega
   by_cases h5:z=5
   · have hx:=liftRow ncX8 Dp Dp (by omega)
     omega
   by_cases h6:z=6
   · have hx:=liftRow ncX8 Dp Dp (by omega)
     omega
   by_cases h7:z=7
   · have hx:=liftRow ncX8 Dp Dp (by omega)
     omega
   omega
theorem eight_local[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=8)(hH:Raw.index H=8)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:Precision α β H m)
  (hn:3≤n)(hn':n≤8)
  (hmin:∀x∈H.support,ord x=8→n≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+cTwo n≤ν.degree+level α β 2 h ∧
  2*m+cMid n≤2*ν.degree+mid α β h ∧
  m+cMid n≤ν.degree+level α β 3 h∧3*m+n≤3*ν.degree+narrow α β h ∧
  m+n≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=attained hne α β 1
   rw[hh]
   have ht:=(eight_single hν hw hH he hm hj hn hn' hmin).1
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 2
   rw[hh]
   have ht:=(eight_single hν hw hH he hm hj hn hn' hmin).2.1
   omega
 · obtain⟨j,hj,hh⟩:=mid_attain hne α β
   rw[hh]
   have ht:=(eight_single hν hw hH he hm hj hn hn' hmin).2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 3
   rw[hh]
   have ht:=(eight_single hν hw hH he hm hj hn hn' hmin).2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=narrow_attain hne α β
   rw[hh]
   have ht:=(eight_single hν hw hH he hm hj hn hn' hmin).2.2.2.2.1
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 4
   rw[hh]
   have ht:=(eight_single hν hw hH he hm hj hn hn' hmin).2.2.2.2.2
   omega
end Aster71.Contact.Harvest
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.BoxEight19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ:I→ℕ}
 {b j q n d a r p w c:ℕ}
def minOrder(H:Form k)(n:ℕ):=
 ∀x∈H.support,ord x=8→n≤Harvest.size (Harvest.pos x)
theorem exists_minimal(hH:H≠0)(hu:Raw.index H=8):
  ∃ν:Shape,ν 0=0∧ord ν=8∧fiber H ν≠0 ∧
   3≤ν.degree∧ν.degree≤8∧ν.degree≤H.totalDegree∧minOrder H ν.degree:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hH) ord
 have hw:ord x=8:=he.symm.trans hu
 let T:=H.support.filter (fun y=>ord y=8)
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
 have hm:y.degree≤H.totalDegree:=MvPolynomial.le_totalDegree hy
 rw[deg_eq] at hm
 refine⟨?_,?_,?_,hr⟩<;>simp only[Harvest.size,Harvest.pos]<;>omega
open Harvest (cTwo cMid)
open BoxOrder19 (norm)
def bar(b u n a r p o f g w c:ℕ):AffineBar:=
 ⟨norm a r p o f g,(r*cTwo n+p*cMid n+o*cMid n+f*n+g*n)*262144+w*(132178*b),w,
  norm a r p o f g*n*262144+c*(b-n)⟩
def Handles(ρ:K →+* k)(fam:Family)(H:Form k)(μ:I→ℕ)(u:ℕ)(ν:Shape):Prop:=
 ∀{d a r p o f g w c:ℕ},Hexa18.Net 132178 d a r p o f g w c →
  H.totalDegree≤d+ν.degree →
  Hexa18.Line (grid ρ) (word ρ fam) 132178 a r p o f g w c (fiber H ν) →
  w*132178≤c→(bar H.totalDegree u ν.degree a r p o f g w c).Pays (altitude 132178 H) (∑i,μ i)
include E in
theorem basis(hh:H≠0)(hy:Raw.index H=8)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  ∃ν:Shape,3≤ν.degree∧ν.degree≤8∧ν.degree≤H.totalDegree∧Handles ρ fam H μ 8 ν:=by
 obtain⟨ν,hν,hw,hf,hn,hn',hb,hmin⟩:=exists_minimal hh hy
 refine⟨ν,hn,hn',hb,?_⟩
 intro d a r p o f g w c h hd hl hc
 have hx (i:I):=Harvest.eight_local hν hw hy (fiber_coeff H ν) hf (hm i) hn hn' hmin
 have htwo:(3*cTwo ν.degree+2)/3=cTwo ν.degree:=by omega
 have hh:LocalLaw (grid ρ) (word ρ fam) μ H ν (3*cTwo ν.degree):=by
  intro i
  rw[htwo]
  exact⟨(hx i).1,(hx i).2.1⟩
 have ht:=Hexa18.disc_total_rate E (grid_inj ρ) IRSProfile.card_index h hf hd hl hc hh
  (fun i=>(hx i).2.2.1) (fun i=>(hx i).2.2.2.1)
  (fun i=>(hx i).2.2.2.2.1) (fun i=>(hx i).2.2.2.2.2)
 simpa only[bar,AffineBar.Pays,BoxOrder19.norm,htwo,add_assoc] using ht
end Aster71.Contact.BoxEight19
end
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace BoxEight19
open BoxFlight19 (Window Low Stock marked_fail agree_total_le pole_gap)
open Scalar7109.Discs DiscMark18
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:Form k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
structure Tariff where
 dim:ℕ
 a:ℕ
 r:ℕ
 p:ℕ
 o:ℕ
 f:ℕ
 g:ℕ
 w:ℕ
 c:ℕ
namespace Tariff
variable{v:Tariff}
structure Valid(b n:ℕ) (v:Tariff):Prop where
 net:Hexa18.Net 132178 v.dim v.a v.r v.p v.o v.f v.g v.w v.c
 fits:b≤v.dim+n
 scale:BoxOrder19.norm v.a v.r v.p v.o v.f v.g=10000
 height:v.w*132178≤v.c
def Cap(ρ:K →+* k)(fam:Family)(P:Scalar7109.Discs.Biv k)(v:Tariff):Prop:=
 LineCap (grid ρ) (word ρ fam) 132178 0 10000 v.w v.c P
def base(b u n:ℕ)(v:Tariff):=bar b u n v.a v.r v.p v.o v.f v.g v.w v.c
def rule(b u n c w:ℕ)(v:Tariff):Rule:=
 ⟨10000,(v.base b u n).h,(v.base b u n).f,(v.base b u n).g,c,w⟩
def Price(b u n L h s:ℕ)(v:Tariff):Prop:=
 10000*s+((v.base b u n).h+(v.base b u n).f*(h*b)) ≤
  (v.base b u n).g+(v.base b u n).f*(L+1107*b)
theorem scale_base(hv:v.Valid b n):(v.base b u n).c=10000:=by
 exact hv.scale
theorem apply_cost{ν:Shape}{μ:I→ℕ}(hcost:Handles ρ fam H μ u ν)
  (hh:h≤1107)(hv:v.Valid H.totalDegree ν.degree)
  (hc:v.Cap ρ fam (fiber H ν)):
  v.Price H.totalDegree u ν.degree (altitude (131071+h) H) h (∑i,μ i):=by
 have hline:Hexa18.Line (grid ρ) (word ρ fam) 132178 v.a v.r v.p v.o v.f v.g v.w v.c
   (fiber H ν):=by
  unfold Hexa18.Line
  change LineCap _ _ _ 0 (BoxOrder19.norm _ _ _ _ _ _) _ _ _
  rw[hv.scale]
  exact hc
 have hu:(v.base H.totalDegree u ν.degree).Pays (altitude 132178 H) (∑i,μ i):=
  hcost hv.net hv.fits hline hv.height
 unfold AffineBar.Pays at hu
 rw[scale_base hv] at hu
 have hd:=Nat.mul_le_mul_left (v.base H.totalDegree u ν.degree).f (pole_gap H hh)
 rw[Nat.mul_add,Nat.mul_add] at hd
 unfold Price
 rw[Nat.mul_add _ (altitude _ _)]
 omega
end Tariff
variable{v v':Tariff}
def Desk(ρ:K →+* k)(fam:Family)(P:Scalar7109.Discs.Biv k)
  (b u n L h s:ℕ):Prop:=
 ∀v:Tariff,v.Valid b n→v.Cap ρ fam P→v.Price b u n L h s
def Start(d b u W i j n:ℕ)(v:Tariff):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:Scalar7109.Discs.Biv k)(L h s:ℕ),Fits fam 132178 →
  924≤h→h≤1107→i≤L→ L≤j→(131071+h)*b≤L →
  Desk ρ fam P b u n L h s→v.Cap ρ fam P→ Stock ρ fam d b u W L h s
theorem begin_rate(hv:v.Valid b n)
  (hw:BoxFlight19.Window d b u W 0 i j 0 0 (v.rule b u n 0 0)):
  Start d b u W i j n v:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 exact⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,
  hw _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp[Tariff.rule]⟩⟩
theorem Start.step(hprev:Start d b u W i j n v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b n)
  (hw:BoxFlight19.Window d b u W 1 i j 132178 m (v'.rule b u n v.c v.w)):
  Start d b u W i j n v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
 obtain⟨Q,hQ,hg,hr⟩:=marked_fail hcap
 rw[Nat.zero_add] at hr
 have ho:132178≤height 132178 Q:=by
  simpa only[hg,mul_one] using height_floor hQ.ne_zero 132178
 have hu:=agree_total_le IRSProfile.card_index hQ hg (grid ρ) (word ρ fam)
 have hn:height 132178 Q≤m:=by
  by_contra! h
  have hy:=Nat.mul_le_mul_left v.w (show m+1≤height 132178 Q from h)
  omega
 exact⟨1,_,_,agree_le hQ hg _ _,linear_mark hQ hg fit ρ,
  hw _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩
def Done(d b u W i j n:ℕ):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:Scalar7109.Discs.Biv k)(L h s:ℕ),Fits fam 132178 →
  924≤h→h≤1107→i≤L→ L≤j→(131071+h)*b≤L →
  Desk ρ fam P b u n L h s→ Stock ρ fam d b u W L h s
theorem Start.done(hprev:Start d b u W i j n v)
  (hw:10000≤v.w)(hc:10000*(262144-178286+132178)≤v.c):
  Done d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
  ((BoxTiny19.fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index (by rwa[zero_add]) (by rwa[zero_add]) P)
theorem Done.join(h₁:Done d b u W i t n)(h₂:Done d b u W (t+1) j n):Done d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 by_cases h:L≤t
 · exact h₁ k ρ fam P L _ s fit hf hh hi h hd hq
 exact h₂ k ρ fam P L _ s fit hf hh (by omega) hj hd hq
theorem pack(hu:u=8)
  (hp:∀n,(u+2)/3≤n→n≤u→Done d b u W i j n):Low d b u W i j:=by
 subst u
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 obtain⟨ν,hn,hn',_,hh⟩:=basis (E:=E) ha.prime.ne_zero hu hm
 subst b
 exact hp ν.degree hn hn' k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (altitude_degree _ ha.prime.ne_zero) (fun _ hv hc=>Tariff.apply_cost hh ht hv hc)
end BoxEight19
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nqZ2:Hexa18.Net 132178 10 2819 4637 0 0 848 0 15486 2160360000:=Hexa18.naa4 0xc0080dc4000009c4020012e67c00001e3f008004f070079406ad004001e3e8000004e202c01304f8419038b500c004c69416bc0fbe00c003d6f83e3011a30080023c00487406a0004000ab68000011a3 Kq
theorem nqZ3:Hexa18.Net 132178 9 1060 1306 1915 0 1268 0 14489 2160369395:=Hexa18.naa4 0x4002853c40000389903801f460c0000389903001776c800003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 Kq
theorem nqZ4:Hexa18.Net 132178 8 1848 4432 174 0 1124 0 15730 2179293141:=Hexa18.naa4 0x1c00edc3400001eb9004001ec50000004e200c00548c0157c0f36004001a0500990051202400bc9d0c9e0320a0040010ff022a00512004000b310000010ae Kq
theorem nqZ5:Hexa18.Net 132178 7 0 4999 0 0 1667 0 16667 2270822415:=Hexa18.naa4 0x400215d8000004e202801046780000411b004001869408ac068300c003f78c3410138900800208d04e1c0d06004000d05000000d06 Kq
theorem nqZ6:Hexa18.Net 132178 6 0 0 1702 1616 1660 0 16597 2193758266:=Hexa18.naa4 0xc00499080000137200c0049430000013880040011e90000009c4004000cf700ca00d220040009c4000001388 Kq
theorem nqZ7:Hexa18.Net 132178 5 1 0 0 1950 2683 0 16583 2191907774:=Hexa18.naa4 0xc00493d4000013880140053d600000318b004000e4a80f3c0a7b0040009c4000001388 Kq
theorem nqZ8:Hexa18.Net 132178 10 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0xc0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nqZ9:Hexa18.Net 132178 9 2328 1306 3183 0 0 0 14489 2160367575:=Hexa18.naa4 0x40027f928000038990040024780000003e80300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 Kq
theorem nq0a:Hexa18.Net 132178 5 0 0 0 0 2927 1219 16584 2192039952:=Hexa18.naa4 0xc00493e0000013880140051b240000327f008001ba10130c16de0040009c4000001388 Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem na9U:Info 0 13 8 65000000000000000 65000000000000000 64896080267 ⟨6,12,6,1,1,88215⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,130,2194837,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAV3:Window 0 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,30923390124,15486,29467920000,0,0⟩:=
 (buy na9U (slim19 0x21918b3a3a3a60cdcba0915d5e0479f18b07474c145f71e81d1d21bce0c9443a4b15c72020a5b0a42000dd6022f0c27851591d348010872e505b1fed3b4900123c5b2588ec9bcda594755ad) Kq)
theorem ndm8:BoxEight19.Tariff.Valid 13 3 ⟨10,2819,4637,0,0,848,0,15486,2160360000⟩:=
 ⟨nqZ2,by decide,by decide,by decide⟩
theorem nwg4:Done 0 13 8 65000000000000000 (131995*13) 3000195 3:=
 ((begin_rate ndm8 nAV3).done Dp Kq)
theorem nAV6:Window 0 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,29261349146,14489,29929084555,0,0⟩:=
 (buy na9U (slim19 0x242ae1f43aa1c10692918d253033de2008876ac0c800af82f621cb247ed85240800a1f3c37e934e0f09b000b80569e26b8f7cafe3871868) Kq)
theorem ndm9:BoxEight19.Tariff.Valid 13 4 ⟨9,1060,1306,1915,0,1268,0,14489,2160369395⟩:=
 ⟨nqZ3,by decide,by decide,by decide⟩
theorem nwg7:Done 0 13 8 65000000000000000 (131995*13) 3000195 4:=
 ((begin_rate ndm9 nAV6).done Dp Kq)
theorem nAV9:Window 0 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,33377682612,15730,30541545128,0,0⟩:=
 (buy na9U (slim19 0x4946b9387a826cda7c01939d5f39c7200916a051080905e08ebb234aad8bbcc0805c2f9f4c72ad5034b200103485e0281e41d6f854afc80) Kq)
theorem ncM8:BoxEight19.Tariff.Valid 13 5 ⟨8,1848,4432,174,0,1124,0,15730,2179293141⟩:=
 ⟨nqZ4,by decide,by decide,by decide⟩
theorem nwh0:Done 0 13 8 65000000000000000 (131995*13) 3000195 5:=
 ((begin_rate ncM8 nAV9).done Dp Kq)
theorem nAW2:Window 0 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,36502935150,16667,31624396905,0,0⟩:=
 (buy na9U (slim19 0x74bd3c28d07c81e43bddc341f21789a1d983abf49b12010ad0e9d08012784becab7aec87abe1b0015f1e9cc5c9cc5f3e3c02a745f4209ce9ccea8a87226d) Kq)
theorem ncM9:BoxEight19.Tariff.Valid 13 6 ⟨7,0,4999,0,0,1667,0,16667,2270822415⟩:=
 ⟨nqZ5,by decide,by decide,by decide⟩
theorem nwh3:Done 0 13 8 65000000000000000 (131995*13) 3000195 6:=
 ((begin_rate ncM9 nAW2).done Dp Kq)
theorem nAW5:Window 0 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,36783733490,16597,31512629596,0,0⟩:=
 (buy na9U (slim19 0x385251a45f2483abc514010335513ca008d742baa802f057f2be939d960b14db001e10ec9443f9e269f7401534616159ce9cd1d6bc7cc18) Kq)
theorem ncN0:BoxEight19.Tariff.Valid 13 7 ⟨6,0,0,1702,1616,1660,0,16597,2193758266⟩:=
 ⟨nqZ6,by decide,by decide,by decide⟩
theorem nwh6:Done 0 13 8 65000000000000000 (131995*13) 3000195 7:=
 ((begin_rate ncN0 nAW5).done Dp Kq)
theorem nAW8:Window 0 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,37188544678,16583,31931058870,0,0⟩:=
 (buy na9U (slim19 0x38af85305f2483b927283fdc175c2a2008d7f4a5b002f4d8245a2b702d6caa2c001d9e8e56bb0f0f7389c013cc610139ce9cd1d6bc7cc18) Kq)
theorem ndn0:BoxEight19.Tariff.Valid 13 8 ⟨5,1,0,0,1950,2683,0,16583,2191907774⟩:=
 ⟨nqZ7,by decide,by decide,by decide⟩
theorem nwh9:Done 0 13 8 65000000000000000 (131995*13) 3000195 8:=
 ((begin_rate ndn0 nAW8).done Dp Kq)
theorem na6b:Info 2 13 8 65000000000000000 65000000000000000 64896080267 ⟨8,24,11,2,2,88223⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,142,2394367,180400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAV4:Window 2 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,30923390124,15486,29467920000,0,0⟩:=
 (Window.joinL (k:=2359254) (buy na6b (slim19 0x25bd967c63d3e5bc6acfbc22c3e8fd20087fc2066003755b99f45a21b0375973804e3d1dbda71587bd038030b08bd0254bca92b7b8afc80) Kq) (Window.joinL (k:=2679725) (buy na6b (slim19 0x68dc05a922efc22624ecc48bbe86f337e1b02e7868a20108f038e60042edefb7e5c5b0c200e3a8054d7f1584a97420272c020f4896bf43c541474d8afc80) Kq) (Window.joinL (k:=2839960) (buy na6b (slim19 0x654c258126d441fef858049b527ad9d88bb778febd220108c4c07d8041b08591c081f15a98b53805f9e8dbdf6647d71cdc02ee48d261505a554baf0afc80) Kq) (buy na6b (slim19 0x1e914acc5eb310c28c4a323832848dad620bd664193445ec2f59a89175bbf471389cf82020938130f8046767f379ad454d80d853807237462fde38fba3590036248fbe4541219631f8afc80) Kq))))
theorem nwg5:Done 2 13 8 65000000000000000 (131995*13) 3000195 3:=
 ((begin_rate ndm8 nAV4).done Dp Kq)
theorem nAV7:Window 2 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,29261349146,14489,29929084555,0,0⟩:=
 (buy na6b (slim19 0x29353abc637fa70571c75366d0e445a0088599a1d003af68bf64344fc48cc61880477c5c9befb8c6a042801e448959a43d9052a7e8afc80) Kq)
theorem nwg8:Done 2 13 8 65000000000000000 (131995*13) 3000195 4:=
 ((begin_rate ndm9 nAV7).done Dp Kq)
theorem nAW0:Window 2 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,33377682612,15730,30541545128,0,0⟩:=
 (buy na6b (slim19 0x2e7dec7474762a34761b6acb2a867ea008996594d805bbbb3696e41016f2868a005e3ccb521025ceecfac01e608975e417ab55d620afc80) Kq)
theorem nwh1:Done 2 13 8 65000000000000000 (131995*13) 3000195 5:=
 ((begin_rate ncM8 nAW0).done Dp Kq)
theorem nAW3:Window 2 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,36502935150,16667,31624396905,0,0⟩:=
 (buy na6b (slim19 0xcc23ef12234385c327588ea8ac29493c2c61b9a1256197027171081960b80ea8a83972f5084e2e41a25c3ac138ba17b138c5e35d31936a038701b6a2801292123aeb2ad904b5ddf001c4f7f5e6622c0ad384033fc699949ce9ccea8a87cc18) Kq)
theorem nwh4:Done 2 13 8 65000000000000000 (131995*13) 3000195 6:=
 ((begin_rate ncM9 nAW3).done Dp Kq)
theorem nAW6:Window 2 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,36783733490,16597,31512629596,0,0⟩:=
 (buy na6b (slim19 0x304a9a8054d3624f2276ea8ac1b77d200887f58178021a65887460451c25c916801cbdc7d259d53728760023d06547e9ce9ccfe7a07cc18) Kq)
theorem nwh7:Done 2 13 8 65000000000000000 (131995*13) 3000195 7:=
 ((begin_rate ncN0 nAW6).done Dp Kq)
theorem nAW9:Window 2 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,37188544678,16583,31931058870,0,0⟩:=
 (buy na6b (slim19 0x304a9a8054d3624f2276ea8ac1b77d200887f58178021a65887460451c25c916801cbdc7d259d53728760023d06547e9ce9ccfe7a07cc18) Kq)
theorem nwi0:Done 2 13 8 65000000000000000 (131995*13) 3000195 8:=
 ((begin_rate ndn0 nAW9).done Dp Kq)
theorem na60:Info 3 13 8 65000000000000000 64956603639275041 64852683906 ⟨8,22,6,1,2,88287⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,238,4023867,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAV5:Window 3 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,30924176556,15486,29468179250,0,0⟩:=
 (Window.joinL (k:=2359254) (buy na60 (slim19 0x2db3fb9c47890192cdb2af54eca969a008a82583780179fff543058c53b65e9000137c86acb06c8fcd10401e806225f7973c0d69b07cc18) Kq) (Window.joinL (k:=2679725) (buy na60 (slim19 0x25eb171c3e17a0ecee1271748d8559b26487c2f41b05ab441f0bc23b55b46e4026fb05a020b905ea4001676047b3f32b893409cc8014d4847309f92986550013cc6072c5e0144e8d8c7cc18) Kq) (buy na60 (slim19 0x5ad783449788e2c6d8bfa49eb615b7b0a9240920a9c5519918e4c52e6bca888c04287578664287013bbdaf42056f899e84270fb5384af9052479f78247f1fe43b22b11c0f1ac1ca4d08a132080ddc20430fc7506b2ee208b324233be60fc7587d18f2a07a49dd50c030c3b2cf7685c6621c9ad7c82c5a00dcfc6911540786a927ca0a29f4335459c44d9d818b03e8e24f5b0bdb6fef118e485af8e808850e02b8cc48c3ed4e14cf74f81d91509ecd83c0ddc204b9517e0677cc23e4ed8c300c21101b25e162d00809b2ab0a29f03ca1198849eb41c825f00214380d5f51980ec8a064239c10677c82ecc07a82c5a015dd06ac127ac0a3c287e0764504d1987802c5a024b502080ec8811cae34803b2223e923f561103049d2148b9a84860012fa83991545cac3a1730001527f1499dc9727eea80132060d345e0144e8d8c7cc18) Kq)))
theorem nri5:BoxEight19.Tariff.Valid 13 3 ⟨10,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nqZ8,by decide,by decide,by decide⟩
theorem nwg6:Done 3 13 8 65000000000000000 (131995*13) 3000195 3:=
 ((begin_rate nri5 nAV5).done Dp Kq)
theorem nAV8:Window 3 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,29261349146,14489,29929068175,0,0⟩:=
 (buy na60 (slim19 0x7b1bfa50b6f20260ab5102dbc81a065f112e8ea35c1a010abb610f0013cd74cee52ac4a1db0038010bb8e0155a85a0a7e801498600e28ec9bccdd047b2cd) Kq)
theorem nri6:BoxEight19.Tariff.Valid 13 4 ⟨9,2328,1306,3183,0,0,0,14489,2160367575⟩:=
 ⟨nqZ9,by decide,by decide,by decide⟩
theorem nwg9:Done 3 13 8 65000000000000000 (131995*13) 3000195 4:=
 ((begin_rate nri6 nAV8).done Dp Kq)
theorem nAW1:Window 3 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,33377682612,15730,30541545128,0,0⟩:=
 (buy na60 (slim19 0x327fc8c04be2c1d430adc63f46a539a008b616625801aa4fa1211b1c2a82f2180011615ba74de5fdb93dc014f45a47a6b8f7ce3a88730b8) Kq)
theorem nwh2:Done 3 13 8 65000000000000000 (131995*13) 3000195 5:=
 ((begin_rate ncM8 nAW1).done Dp Kq)
theorem nAW4:Window 3 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,36502935150,16667,31624396905,0,0⟩:=
 (buy na60 (slim19 0x142a753f2234288c4d44d8ea8a43ba8d3b461b9a189a3bb22717109b4b8d20ea8a0393f48f84e2e01311d288138b81ab652269c8008a4e2038b660ea0801430648a013e3294b8840801aaadcb944311f3133802a74670dc9ce9ccea8a87cc18) Kq)
theorem nwh5:Done 3 13 8 65000000000000000 (131995*13) 3000195 6:=
 ((begin_rate ncM9 nAW4).done Dp Kq)
theorem nAW7:Window 3 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,36783733490,16597,31512629596,0,0⟩:=
 (buy na60 (slim19 0x36b85e6054d3424f2276ea8ac1b77d2008c85adbb802757f4ea26f1402c8854a001cbdc7d259d53728760023d06547e9ce9ccfe7a07cc18) Kq)
theorem nwh8:Done 3 13 8 65000000000000000 (131995*13) 3000195 7:=
 ((begin_rate ncN0 nAW7).done Dp Kq)
theorem nAX0:Window 3 13 8 65000000000000000 0 1715935 3000195 0 0 ⟨10000,37191311568,16584,31931719760,0,0⟩:=
 (buy na60 (slim19 0x36f3b0f054d342559a3a82f38bc42aa008c8c830e00277c2326679eca091c5ff801c867f5ce0e0651aac4022f8650e39ce9ccfe7a07cc18) Kq)
theorem nri7:BoxEight19.Tariff.Valid 13 8 ⟨5,0,0,0,0,2927,1219,16584,2192039952⟩:=
 ⟨nq0a,by decide,by decide,by decide⟩
theorem nwi1:Done 3 13 8 65000000000000000 (131995*13) 3000195 8:=
 ((begin_rate nri7 nAX0).done Dp Kq)
theorem no2Z:Low 0 13 8 65000000000000000 (131995*13) 3000195:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwg4
 · exact nwg7
 · exact nwh0
 · exact nwh3
 · exact nwh6
 · exact nwh9
theorem no20:Low 2 13 8 65000000000000000 (131995*13) 3000195:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwg5
 · exact nwg8
 · exact nwh1
 · exact nwh4
 · exact nwh7
 · exact nwi0
theorem no21:Low 3 13 8 65000000000000000 (131995*13) 3000195:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwg6
 · exact nwg9
 · exact nwh2
 · exact nwh5
 · exact nwh8
 · exact nwi1
theorem ngf2:naa5 13 8 65000:=
 by
 refine conclude (j:=3000195) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨6908,4031,6835,100,3019301,160031280217864⟩,⟨2502,1465,2478,36,3061439,2777294624253⟩,⟨2074,1226,2066,30,3136198,1349728333804⟩,⟨870,525,865,12,3316027,44146403552⟩,⟨1310,846,1327,18,3631459,276263867295⟩,⟨2564,1764,2668,37,3744006,4811060135436⟩],by decide+kernel⟩
 exact⟨no2Z,fun _=>no20,fun _=>no21⟩
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nq0Q:Hexa18.Net 132178 11 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0xfc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nq0R:Hexa18.Net 132178 10 1412 1529 1261 1090 1149 0 16119 2160425735:=Hexa18.naa4 0x34024311009a028ea00c006f42c00c80b9a02c019784403842a71004001e7c8000004e202800f4c8400003ef700c0046654000013a5004001161c01e0096a008001da6028ec12d40040009d280000136b Kq
theorem nq0S:Hexa18.Net 132178 9 1934 4193 313 247 1000 0 16000 2180917011:=Hexa18.naa4 0x40025ab0000003e801c00ea61000001f40004001ed44000004e202c01305884a74399500c004dd181c580f6302400bd048cb5031c50040010f7822b00521004000b3c800001097 Kq
theorem nq0T:Hexa18.Net 132178 8 0 5659 0 321 1340 0 17641 2331752098:=Hexa18.naa4 0x40022bf0000004ec00400206c0026c053c004001e82007a8053c004001b4901130053c00400175c014f0053c0040010ea02eb8053c004000e4c000000a78 Kq
theorem nq0U:Hexa18.Net 132178 7 0 0 2359 1616 1222 0 16814 2222440892:=Hexa18.naa4 0x9c050958c418cb4a400c004b1f40000138800c00490180000144d0040012568000009c4004000c8980ca00dfd004000a268000012c3 Kq
theorem nq0V:Hexa18.Net 132178 6 0 0 0 0 2927 1219 16585 2192175794:=Hexa18.naa4 0x4001c9580000056600c00493e0000013880140051b240000327f008001ba10130c16de0040009c4000001388 Kq
theorem nq0W:Hexa18.Net 132178 10 1614 1256 1331 1000 1156 0 15744 2141986114:=Hexa18.naa4 0x340234b6c0640296815c0c8883c04014dd80040024424000003e8004001e00c000004e2014007b16400001ec000c00460280000138800c0032a1800d01d25004000eac811a009b70040009c4000001388 Kq
theorem nq0X:Hexa18.Net 132178 10 2899 1339 2423 916 0 0 15594 2134634331:=Hexa18.naa4 0x1040ac7f240f80d15401400be974000012460040023eac000003e8004001dd04000004e200c004a08c0000124600c0045a1c0000138800c003300c04d01c65008001d990233c12ee0040009c4000001388 Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem naA5:Info 0 14 8 65000000000000000 65000000000000000 64885048159 ⟨6,13,6,1,1,88229⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,152,2560643,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA0B:Window 0 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 (Window.joinL (k:=2447347) (buy naA5 (slim19 0x64c2bd58afb201abcde602bec812d8b019754d539a1a010942e2b2800c16f27bb94dc1e33eb5c800d4b32499794ed6cec80180c58b7982a6acc5a6871868) Kq) (Window.joinL (k:=2745775) (buy naA5 (slim19 0x10cce0031dd4c873fede08cc8e830cc7d40553b613cdc4662217c079ba86b0cc8e82a984068442f80dcc0fe4110be13e4d5597484df389a03898d085b0009ecb6070f039a1363ea3000ec33fbe362ea04671801af85a0fb870ed4cc8cc71868) Kq) (Window.joinL (k:=2894989) (buy naA5 (slim19 0x4e9ad2988b9562515e4d841afb116f3a371eca58829c9430e5e703cdfd64c6abd81c38d70c3143c0d00f9a01694605f2d5ca8a43742b2a0e0849e5a135f2bda20d7d089500c60e5e703bd7340862878198665d4290dc0a936d06106be0434aee80628781afb601020d7c0b26c4700835e1b6a6f618c9803cfea088a613f99800baebfd8476b84cf090b0801199c0ee34f4c33eee0016985c1a07bf1b0ddaf4755ad) Kq) (buy naA5 (slim19 0x490404b0846d22313a0b43f90910d29c501e754080db6ee8e91203d9103746f3d01d5a227034f870df5e7d919293869f5e390beb18321e60505a0cc17a0ede62a6060b19556c13dd285311e8309451426acaa5c44dca11e836c61fc84083d1a3b0e91203c733e9069f0c1b87aba82fac60c6fbd3a15303059122e90945102778c5f83f908114f4d501a7c2078573180a98103413c8403f90816bf0d48153000a499d8c054c00c2efe4ec625190f8a0c897c1ba50007cb717f028dbb430df97000f40da4f8b6c58d299c02d9057e7e7dd0f0ce94066c88) Kq))))
theorem ncN2:BoxEight19.Tariff.Valid 14 3 ⟨11,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq0Q,by decide,by decide,by decide⟩
theorem nwk9:Done 0 14 8 65000000000000000 (131995*14) 3044203 3:=
 ((begin_rate ncN2 nA0B).done (by decide) Kq)
theorem nlI5:Window 0 14 8 65000000000000000 0 1847930 2148919 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 buy naA5 (slim19 0x253595543d196108d045d4693fca5920088c3474b000c817726e8d6806e6f574800b0f40ea4cabab6ea78011e456e748ec9bcb74a871868) Kq
theorem nlI8:Window 0 14 8 65000000000000000 0 2148920 2298133 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 buy naA5 (slim19 0x10e41fae1e3df8747625c8cf5fc30e66ee45667e13c997de228ff0790b3cf0cf5f82baf8868451fc0ebd56a01147e1388671ce94c80e97203899cccb3800b9a1d0c774f50cff25040013bb8941aa74e859d8802900642459f3524cf5e07cc18) Kq
theorem nlI9:Window 0 14 8 65000000000000000 0 2298134 2372740 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 buy naA5 (slim19 0x49a5d3988551622b481ae3ebce104b10041d688879df1930db95038b2ecc065f2e1a3b32de2f0da0c0e7fa91590e857fb83389cd8027d5e6044694811e6386a1f5e707f4284e0db95037d0d5205e1b4181d88ec273600a4058a60faf3044bf45205e1b01cc25cf81f5e40c6f500007d780f933f64194d181cba0889bc55d1000b3e08044f15d4dc7af138016c6cc71a70c30ae180039f068004a296c0d3bbc7cc18) Kq
theorem nlJ0:Window 0 14 8 65000000000000000 0 2372741 2410044 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 buy naA5 (slim19 0x11b83181205960813975d0eb4443a5dd6f469dec1a12f36e2f0da0b7dfb0c1495f84fb0fad08d29021cf8df03ad100df612a01786d059328ca08d290226bfc102f0d80d4dba180bc3600190ccb9124d79ada0589a51f66000b8901027a98d15cec643801d3f77da60dc4df775006b007243ea3e3d8d3bbc7c17e) Kq
theorem nlJ1:Window 0 14 8 65000000000000000 0 2410045 2447347 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 buy naA5 (slim19 0x11b7b43020596081352958eb4443a5b755469dec1a119de42f0da0b7d390a1495f84fa9f8988d29021cb69983ad100df38dcc1786d0591923708d290225b56882f0d80d42cc4c0bc36000fcbb6233043084a0589a4e52e000b6929d106a017504c33b001d032859b9bb916b67006b0071dfea303ccd3bbc7b160) Kq
theorem nlJ2:Window 0 14 8 65000000000000000 0 2447348 2484651 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 buy naA5 (slim19 0x4831168c83d9420e6f0843bee60edbf0e41af8106a312d70bfc782ecb331853e741446230a23f570898e89f0efb9838c056185fe3c16a0435823f5608b4a7d60bfc70358f9a802ff180589d32eb1800c2f4612c201070585f7f801f3632f03df34f61d6c06c7073c55a296c0d7bec7cc18) Kq
theorem nlJ3:Window 0 14 8 65000000000000000 0 2484652 2521954 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 buy naA5 (slim19 0x11292b7a1f4c307645eec8d69cc31b133cc596c0142d5a9623c4d07ce12760d69c82d1677e8478980f2953f011e260001c27a687493e1ea0389c6d36f000ca736eff3184d37cf45e801f1941c43252b7f8030069a0737e1a373d4d69b07cc18) Kq
theorem nlJ4:Window 0 14 8 65000000000000000 0 2521955 2596561 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 buy naA5 (slim19 0x4b36ed3c8992824233d524208e1155b3761fa44084d00278f22083f7a340c738f81e46c5c8370760e688d2a1a23806d70cb70c61a833d0615c5d8c818753d002c05e0b81c5b014a2c0564d74709a148284a1cc04789a12b8fbe02104708a7df7c0f22083fa86e506e0ec1d123fdc3186a0d2e492e1602f05eddf1009a1482a52b9384208c12bbd87c1b83a083eddec0b01703a162c304208819e770d01602c0bf0cce00580a002070265317a3a65a0c89c5ec8a000b0e7a712a69c52cd944c001e39e99690f431a70b0068d8721849e3c84d69b07a295) Kq
theorem nlJ5:Window 0 14 8 65000000000000000 0 2596562 2671168 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 buy naA5 (slim19 0x11909ac0201b2880108a68e97fc39d2c7086913219d1c8302eb320b5f57cd146e604ec8be688c198215fd37c3a5fe0dbec974175990576782508c198216c9f502eb300cb6fba00bacc0016311a9200a998fa05899100ba000a5372011cbe8161c74af801ac25c23405e06ffffc066246deaf967460d2248746c3) Kq
theorem nlI6:Window 0 14 8 65000000000000000 0 2671169 2745775 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 buy naA5 (slim19 0x108dd7911e3c9072080e50cf5642fde75305663e136855aa228e6077c17d10cf5602aef63d0451cc0e2b9ba01147200014b30c610de776a0389703b5c000a03fe469d0290ef9dd2c0018bb743a59f97a3e778061606a885907e2ccf548707ee) Kq
theorem nlI7:Window 0 14 8 65000000000000000 0 2745776 2820382 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 buy naA5 (slim19 0x216aa8863ce200cad86ad16d4c045cf20c879c40142fac0c1e71000147e0d5622522f52020a649a6380106726256f8c521daa04300256057e91578b820db806bbc76c909f3524e44dc7cc18) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA0E:Window 0 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,34700551076,16119,32090017350,0,0⟩:=
 (Window.joinL (k:=2148919) nlI5 (Window.joinL (k:=2298133) nlI8 (Window.joinL (k:=2372740) nlI9 (Window.joinL (k:=2410044) nlJ0 (Window.joinL (k:=2447347) nlJ1 (Window.joinL (k:=2484651) nlJ2 (Window.joinL (k:=2521954) nlJ3 (Window.joinL (k:=2596561) nlJ4 (Window.joinL (k:=2671168) nlJ5 (Window.joinL (k:=2745775) nlI6 (Window.joinL (k:=2820382) nlI7 (Window.joinL (k:=2894989) (buy naA5 (slim19 0x252a9bfa43d990e145fd61971984d3925a087b3015fcf05021ecc002071b4fe84973622020b92ace68016d5e2436f90bada4e72880328bd94ac4f6d3394d0070e47be9a9df4a8fe6e480f6c) Kq) (buy naA5 (slim19 0xb9a61171543bc5bd8a6e4a84ea2d6f19f2533fa1678f492292c00b1d2e18945c1857eefe14a11162b7a4e684fa11157e8a97275cb0a9ff92a9374705405687099d4429857b304c02714842570258d68a22dc1b128ccc501f27ec929702793c8b84863e138bfef523be189a7113f91a5244c412b808b59e25a4e80644c541294a6a621eed092b6f5b90bd80486460b0841ca23b6b78c4126b119da13e201f808aff8ad0fd5d8448920787cdf821c9431e3d88110a706811e5038834b9810eee3440af8ca475a241fdcbfa839e980fb0e0e41c80e87b9b7a00e068c3cd81c586e6521df1493e364ae0ebb50d31ab1a073f01de8d1ee4390319946727e1c072a4832ac50dc66c6618e2506c4aaa48c3740353131405feac1a1e9c162f0db0cd263bf17130864ac2f38b4f983162f79058ad81838111a2b6f20bdf62d51543b85d16b298a67f42d9980a4517061653fb3827d080aedb890137470558c53209804c29d5f4f84a33214731df22431f09fdbda611a5204e109f80898a8261a415c42f6012966354209350910034c0fd5d846a804a87b1002268d6483bb8c10bf44f61cf4c082548160e06883f599e306c95c1ec58dd8347b80eefcb8e19562073ebe2a0c3740382f88905e1b41b363f0c2d3e60d2b41dc15b79065e2cc90a67f0313a45084fa1017c3f190260120b76c2761218f058687860898a82a9415e041268147dd1981ec4009daee200e7a604bca9ec06c9582469d9a032ac4117d45a01786c08664c1c0adbc0408efbd04fa101f0764782431c0eeda75c1049a07316638073d303791a39032ac01ae7d9c815b780d12ac18090c60661068e039e90320d1d3015b7818aed488073d00c3f501001cf400368d4343d2bd70322f0bb9af7d801183204d109a7bbbc362600322ba1901ff020453ac070e47a4ba99c96d01e207cc18) Kq)))))))))))))
theorem ncN3:BoxEight19.Tariff.Valid 14 4 ⟨10,1412,1529,1261,1090,1149,0,16119,2160425735⟩:=
 ⟨nq0R,by decide,by decide,by decide⟩
theorem nwl2:Done 0 14 8 65000000000000000 (131995*14) 3044203 4:=
 ((begin_rate ncN3 nA0E).done (by decide) Kq)
theorem nA0J:Window 0 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,36049274368,16000,32735453099,0,0⟩:=
 (buy naA5 (slim19 0x324c84cc54d3e2aefc66ba4edd19fea008c0142ff0022ff6f56121740b7f386a8019a5e5da4e1a1f6b0a401760620cd9ce9ccfe7a07cc18) Kq)
theorem ncN4:BoxEight19.Tariff.Valid 14 5 ⟨9,1934,4193,313,247,1000,0,16000,2180917011⟩:=
 ⟨nq0S,by decide,by decide,by decide⟩
theorem nwl5:Done 0 14 8 65000000000000000 (131995*14) 3044203 5:=
 ((begin_rate ncN4 nA0J).done (by decide) Kq)
theorem nA0M:Window 0 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 (Window.joinL (k:=2447347) (buy naA5 (slim19 0x2b1339704789a1c3bc76bbd93d75392008a33afb58015b30dce69364c60c208780124e9c4bce1d4445d3c0153c605bd9ce9ccd69b07cc18) Kq) (Window.joinL (k:=2596561) (buy naA5 (slim19 0x11d25ab0205d207a962968ddec4334d0d905c77c14cfa74c24fcb080946570ddec02e3c54c849f940f61f090127e40d3179507118922232038a28fe1f800dcd8f880134129e3ae6a001bad785ffafef35028c047146c2e7a069a0ddea87cc18) Kq) (Window.joinL (k:=2671168) (buy naA5 (slim19 0x12b0bf7e2229608845bc98f872c3d87b8046fcd41b79acca31b090c1a232c15bd4053d7b0309511c2384fe8c3e1ca0ea1625c18d8405d0d553095118239951d031b080d8d45080c6c200021e265a7ed00402058a2dc7d0000d5b546da6bae1ce79fdc0022d382a3e4096d91a4006d3c75bbca069a0df98c7cc18) Kq) (Window.joinL (k:=2745775) (buy naA5 (slim19 0x476946a8826f81ebe8a0c37e6a0ce7f324174ac053b84f589511c2049903037e6a0b9350b012a2303d1f90504a888038a2dda0a800d7195e9c7f85244dcd3d80210b88c38dd65d73454068cc7244b9c1e4cdf98c788c4) Kq) (Window.joinL (k:=2820382) (buy naA5 (slim19 0x2241f3023e7990cfcd7ce176d98476167e07cf30147d86101f3cc00264b9f03d5fc4aaa020aa90bb30010d3c92ec78617279d6df0024d79439dd9f803d11c06bcc73b519c1e4cea464788c4) Kq) (Window.joinL (k:=2894989) (buy naA5 (slim19 0x928634b10b8303780eedc6451213060604217060569c220085c18020b68031f001566e27dce3b317a8701a002f45f7778c9daafe95c06f7079ac19b0078fac907e6d0) Kq) (Window.joinL (k:=2969596) (buy naA5 (slim19 0x1f81a8e8393e60849d3750e4f98010bb640ba801b52ef11ba50555a1e1f400316cbd11ae4a37d5404070ec7990c99a665019707cc18) Kq) (buy naA5 (slim19 0x201c734a3a61e086e9cb50e9878010bf0f799801cd30d313a5833fb2e262003442812b1e8eafb673c072707ab6e9797e906b6c7cc18) Kq))))))))
theorem ncN5:BoxEight19.Tariff.Valid 14 6 ⟨8,0,5659,0,321,1340,0,17641,2331752098⟩:=
 ⟨nq0T,by decide,by decide,by decide⟩
theorem nwl8:Done 0 14 8 65000000000000000 (131995*14) 3044203 6:=
 ((begin_rate ncN5 nA0M).done (by decide) Kq)
theorem nA0P:Window 0 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,39608686664,16814,33907166244,0,0⟩:=
 (buy naA5 (slim19 0x34c4fdf05c09c2df92ca39cb93f574a008ccef3d6002ae461ef934f694f1b4b7802103a064173a553ddec023d0656b39ce9cd141b87cc18) Kq)
theorem ncN6:BoxEight19.Tariff.Valid 14 7 ⟨7,0,0,2359,1616,1222,0,16814,2222440892⟩:=
 ⟨nq0U,by decide,by decide,by decide⟩
theorem nwm1:Done 0 14 8 65000000000000000 (131995*14) 3044203 7:=
 ((begin_rate ncN6 nA0P).done (by decide) Kq)
theorem nA0S:Window 0 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,39385202012,16585,34124574764,0,0⟩:=
 (buy naA5 (slim19 0x366c028c5c09c342895d3d399059f6a008d01dab6002c1e0d4645538daaf7404001da77b7f0ef8c8bb01801780621589ce9cd141b87cc18) Kq)
theorem ncN7:BoxEight19.Tariff.Valid 14 8 ⟨6,0,0,0,0,2927,1219,16585,2192175794⟩:=
 ⟨nq0V,by decide,by decide,by decide⟩
theorem nwm4:Done 0 14 8 65000000000000000 (131995*14) 3044203 8:=
 ((begin_rate ncN7 nA0S).done (by decide) Kq)
theorem nay2:Info 2 14 8 65000000000000000 65000000000000000 64885048159 ⟨8,26,11,2,2,88238⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,165,2793429,180400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nlH7:Window 2 14 8 65000000000000000 0 1847930 2447347 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 buy nay2 (slim19 0x59ecfd510a34c1bf6eda0428d25265915a0ce75cc9fa0107d38692803055445a2e3386ef8b9790052cab4f25c7b45d67b003b888e6d954bca92b7b8afc80) Kq
theorem nlH8:Window 2 14 8 65000000000000000 0 2447348 2596561 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 buy nay2 (slim19 0x1b350e22517370af1688c1e8b4842f12958a2e6c1843905828b9a5cb7f6140d4d1e0f4a0208266e728030815d830ff7ad2ed68bf0054225ee562c97745348034408d63b5573b93170cafc80) Kq
theorem nlH9:Window 2 14 8 65000000000000000 0 2596562 2671168 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 buy nay2 (slim19 0x1b6eba64545630af18d0c1fa05841f5b438a8ac4193554e42a2b24b1be2888d5497465a020842847100346efe84634b1ec71a63f8066b1f10d8c440a997c005024945fa7372a93c434afc80) Kq
theorem nlI0:Window 2 14 8 65000000000000000 0 2671169 2745775 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 buy nay2 (slim19 0x1ad4bc5c5603b0a8f2edc20416840d978b8ac0741993b5ac2b01e32fda59aeb535031ca0208255fb78035b4b0bfdf7ab8bd7ad9700794f7ebd4cc93a67cb40687c9adac74f909428e0afc80) Kq
theorem nlI1:Window 2 14 8 65000000000000000 0 2745776 2820382 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 buy nay2 (slim19 0x5c17cba126d441ea1733c49b5201f87655a9a910a682010817f68f803e83acdddf21a8012f8b3009c3672bc8adbec876740994ca7cd2790e5d4baf0afc80) Kq
theorem nlI2:Window 2 14 8 65000000000000000 0 2820383 2894989 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 buy nay2 (slim19 0x6d2ad28120de800858f7fd9800d5fb7adb1117d72f1330001b6a0e9ee0b542d64b8061306b0a57dd0f0d8a686f851) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA0C:Window 2 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 (Window.joinL (k:=2447347) nlH7 (Window.joinL (k:=2596561) nlH8 (Window.joinL (k:=2671168) nlH9 (Window.joinL (k:=2745775) nlI0 (Window.joinL (k:=2820382) nlI1 (Window.joinL (k:=2894989) nlI2 (Window.joinL (k:=2969596) (buy nay2 (slim19 0x1a2eb45c4ab66000f6f87aa1246d4f200858dc8d5000dcbd9917da759c2bf8af801d0ba904abc77f81580062806aece5ec69ce02306e06f) Kq) (buy nay2 (slim19 0x6b702b511d0d8008580c4d5800bb317e2d0804dc44ee3c8016ddf340b4360e6758005cc863af07dd0f0d5ca065685) Kq))))))))
theorem nwl0:Done 2 14 8 65000000000000000 (131995*14) 3044203 3:=
 ((begin_rate ncN2 nA0C).done (by decide) Kq)
theorem nA0F:Window 2 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,33778289152,15744,31905621140,0,0⟩:=
 (Window.joinL (k:=2447347) (buy nay2 (slim19 0xb4e3dd51f4bf8514d1fb0d69b4242cd970596b60feda5c223c4906f3ec430d69b8308d9b704789415ba874c11e2613135bbc4557f06d9203863b6edc000db2a569138a93be23adf00164f4ff07006748702c031b8669577973c0d69b07cc18) Kq) (Window.joinL (k:=2521954) (buy nay2 (slim19 0x2bda1a8c899161531d418420850a3b70a71fa3f84ef0f9b0f21e42603fe4c738ea124820063706f08c75cd91a234843577f20c618c203b654c5d8be0f663f302c0590757d96414a29837e8f0889a1341a8c3e0c478920c9398442104305f18ab30f21e82cd475986e0dc1514cdd03186209e3f4641602d04b3656e09a1382417137042084116223441b836086a23000b017041928ea042088202b65581602c0fe961240580a11e53097538ece72fa0c85aa2131000abc980d2402229f4c95a00170e62ce78ae9be9d7c035bc67d0151bdf0d69b07cc18) Kq) (Window.joinL (k:=2559258) (buy nay2 (slim19 0x3ec4d908c396415954ee030e5a0026800344d3ca0cca0105700200000d682eaf04295d175c36a0020e4c1fe64f257a1dfc06b24742f15fb568dc0947cc18) Kq) (Window.joinL (k:=2596561) (buy nay2 (slim19 0x3e3d7570c28e415528cc430a3a001b80e5554b13e35a0105663b47000cdf0821b24de1d070f9e001f795fe9d019bbdee7c06a48726d85da37cdadfc7a295) Kq) (Window.joinL (k:=2671168) (buy nay2 (slim19 0xb1ceb922544085203e1690f06425c801a079f62115264063634707e7d56917b6f8398256f8a29d41a17aecc43c1a0bda6e1a1b1a3056c187a0a29d8284ce68836344133437a00d8d20016204d1b59f292aa058602f67e001123fef909399d12c5f0f8030c448ab2d9805b2700076c87fcd967c4a0f3ec0875c3) Kq) (Window.joinL (k:=2745775) (buy nay2 (slim19 0x5053325107aa4208d32a862dfe0ce7e24220f550534d4ce083d5802061994860012ea7fcad0391750f110f0032e112f77332fadeff407494800a767c4a0f72fc875c3) Kq) (Window.joinL (k:=2820382) (buy nay2 (slim19 0x108406fa341ed05980a070d07b80105c50734800ffeffc4407e2aa644c7100278d88eea92e9b1ba7006dcc774db5f4360ea8a87cc18) Kq) (Window.joinL (k:=2894989) (buy nay2 (slim19 0x1c39b4e051f6e001ceeac0b1b984cca00860931ca00149ed5927c085fa7a92b2002d543a753c2f6d3b3d006dcc793fc5dfcf4f5e487e6d0) Kq) (Window.joinL (k:=2969596) (buy nay2 (slim19 0x63fcce31193c8008541385d800b36f69a5a733379ec1b10017f8732ea2e8c2f23dc05e0466f6a5ec69cd2ed86a400) Kq) (buy nay2 (slim19 0x692975f12d0e80085972499800dc7efe01c4b5c6e381f3001cbed6375e9b130faf80627c69d585ec69ce1cb06bac1) Kq))))))))))
theorem nrn8:BoxEight19.Tariff.Valid 14 4 ⟨10,1614,1256,1331,1000,1156,0,15744,2141986114⟩:=
 ⟨nq0W,by decide,by decide,by decide⟩
theorem nA0G:Window 2 14 8 65000000000000000 1 1847930 3044203 132178 162631 ⟨10000,34700551076,16119,32090017350,2141986114,15744⟩:=
 (buy nay2 (slim19 0xce04ec02310facae5da6b96a41fb58059685b4f553584976008558396c800ca21d90e20dff231e78e002e9ce0b8a7f3ad76e1ec5ae08ba2069b5c4d265875a15) Kq)
theorem nwl3:Done 2 14 8 65000000000000000 (131995*14) 3044203 4:=
 (((begin_rate nrn8 nA0F).step (m:=162631) Kq ncN3 nA0G).done (by decide) Kq)
theorem nA0K:Window 2 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,36049274368,16000,32735453099,0,0⟩:=
 (buy nay2 (slim19 0x2b9d9ae84e2e21c0964b3b7441b8d3a0087bc2638001a7cdc0a558191e7a07aa001a205af7cbb73bfcb200291c66da89ce9ccea8a87cc18) Kq)
theorem nwl6:Done 2 14 8 65000000000000000 (131995*14) 3044203 5:=
 ((begin_rate ncN4 nA0K).done (by decide) Kq)
theorem nA0N:Window 2 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 (Window.joinL (k:=2447347) (buy nay2 (slim19 0x1e53f7ec47892112bf14991a2c2449a008611b9410010294438a097410be7d300017245a1f6596b786f40037a067dfe7973c0d69b07cc18) Kq) (Window.joinL (k:=2596561) (buy nay2 (slim19 0xa08cfd11fef78469250d8dafc41e776e645b3e60cdac584247f7058c73d70dafc826a8175848fec116ecebc123fa0c6a552373b1326a6a0385a051cc800bcd1e4f2f12b8cf1e3df001b22c010f6b1894b6500476c6c42d5a9690dafc47cc18) Kq) (Window.joinL (k:=2671168) (buy nay2 (slim19 0xa50de562295a84c263fb8fb8642314fe08712fa101606bc324e10757b132160228356c24f096ea4183e4c503ee1a0b041b5e19271050a6aba096ea825799cd0324e411dc80ec0c93a00116880b0dfb729620585948bf8800ccf1399a592aac4eebe58024a0df18f77b816c21406e78774156089cce25f47e6d0) Kq) (Window.joinL (k:=2745775) (buy nay2 (slim19 0x1332c7403f49b07c3222917bba8310a88187e93413aa4d3c1fa4e001728632ff8915b5a0205d798f6000f82ba1a1b50a952792098028edc347c6661737fb406e7877fa46089cced5447e6d0) Kq) (Window.joinL (k:=2820382) (buy nay2 (slim19 0x3e724868c417c154724383105e000e4cbd00a740388a010570a884000cf02b748896ad68bb616002097190785ef03792c80682472c9f5c0cccdc9a8788c4) Kq) (Window.joinL (k:=2894989) (buy nay2 (slim19 0x1bc915a050de2000573c4cb9a0e8a720085f215b68013bcc77a8d613d4df97bd002c08bd6e9bca661984406d1c78f765b5380f29a47e483) Kq) (Window.joinL (k:=2969596) (buy nay2 (slim19 0x70b452414c3f80086160a310014457d86ba6626fd58bba002b2fd4a1e377037087006d1c7576d599e4cf92f4788c4) Kq) (buy nay2 (slim19 0x71c554a150b18008629e03d0014c69c1ede013e2b2177b002be7eed26343bac654006d1c74fdd599e4cfc85076ef3) Kq))))))))
theorem nwl9:Done 2 14 8 65000000000000000 (131995*14) 3044203 6:=
 ((begin_rate ncN5 nA0N).done (by decide) Kq)
theorem nA0Q:Window 2 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,39608686664,16814,33907166244,0,0⟩:=
 (buy nay2 (slim19 0x27e09c4c4e2e21887b626c0cf973442008757b5a700189307f21cc46d678f011001bff0e1eb9ada5f97bc02fe868b1c9ce9ccea8a87cc18) Kq)
theorem nwm2:Done 2 14 8 65000000000000000 (131995*14) 3044203 7:=
 ((begin_rate ncN6 nA0Q).done (by decide) Kq)
theorem nA0T:Window 2 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,39385202012,16585,34124574764,0,0⟩:=
 (buy nay2 (slim19 0x29f6ec984e2e21a33312e76b04b210a00878fcf938019a48b8a97dbcc160f0e5001b17652a23dcccc077002bd4679709ce9ccea8a87cc18) Kq)
theorem nwm5:Done 2 14 8 65000000000000000 (131995*14) 3044203 8:=
 ((begin_rate ncN7 nA0T).done (by decide) Kq)
theorem naq8:Info 3 14 8 65000000000000000 64952160151574290 64837208311 ⟨8,24,6,1,2,88315⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,280,4727340,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nlI3:Window 3 14 8 65000000000000000 0 1847930 2447347 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 buy naq8 (slim19 0x1df660d2339800b8240141359004066d598673001296936019cc00f0635ee8af6c8b32202093ac406800b1feaf83ed8aacdd312e800ea08c56d1c66f3abb8024d05caa05c4958c17a0730b8) Kq
theorem nlI4:Window 3 14 8 65000000000000000 0 2447348 2596561 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 buy naq8 (slim19 0x48c6103c7ded62263d8d03b428103270151bc73079985b80cf68c38cf3654604c21a696d2e2c71e0c35dae6145ee059ba13f09426428e4379842aae1276b0cc1da14083e5e710cf6883a1409e858e3c192175b4250980aa27a3a0ed0a045fdd92058e381bdc2ab01da140aedbe800768412bb476e9cf68e9182088998976f800a6a0a54cc2729a06130a800eaa41b5d1af337337c01bc85b0dc4d4510c800c730b8) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA0D:Window 3 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 (Window.joinL (k:=2447347) nlI3 (Window.joinL (k:=2596561) nlI4 (Window.joinL (k:=2671168) (buy naq8 (slim19 0x135cfe6621f83098940a390b7144b2014c08390824fb145c40b431233104f1fd0108f44bd10fa304467880dc7af0022a754423c63f110931201da7e885f5ef60e8ef041d13120724f62053b89a3813a0fdf6e121b7fc87ca80da8d7ae03d2a5d4869aee1e005e1233c360eb5c4ae1957a0735b0830c66cc3883ffa8610e41bad43102f7310d8c4611172f806a0f6dd0b52bc33de62fc586dc195a8ec62b22d0c62f59d15075860c562e0a3ea82f399ea44fcd217084fcc26d280b39ed8212df38577dc7b892a982a962b3c472ca14b6c74c228240a113fde10b7104e3946b88168425f46c9c3e8c012662fa21e31f08e91ffe0e8ef044f9a83070274215561dc35eb81017184219e1b07c1cde10c66c83bc146305ee601cba6e1c2d4ae0dca537615916069bd7b40a3ea8329555b84da501826a50c24aa60b81b6c8114120578470c08168029800c583c63c13a05d441c09c09413c680cf0d0459b34d05ee60209bf1002b22c0f38d5b013694072c865808a090368705703c63819f74b7019e180c695f4c0ac8a05f6e1a00450402e2e878019e18168b1e2808a080b1da3600228210f82783f35c166c421f89d3c068000ad326b8aacfff8e986be80115746c8fa0e585f7ac029305e6da5f90e4cf0d8730b8) Kq) (Window.joinL (k:=2708472) (buy naq8 (slim19 0x112d1cd41ecbc076666008d32c031b2af8057fd01419c5f22332007c3673d0d32c02d4b6168466400f9d353811990000a9873a2993ddb720389c6c5c8800caea4cd0855be2ec2cdf001a9e23d2b982e04f368063086c7e878ee78d32c0730b8) Kq) (Window.joinL (k:=2745775) (buy naq8 (slim19 0x1fe6e4f83910e0c195b82156650426516907221c13c159701c88600071763e056db264a0209e6f87a000e4c8e8da5a40e71ce354001b9005c857fb8d1406c064146d130784a08d5ff8730b8) Kq) (Window.joinL (k:=2820382) (buy naq8 (slim19 0x4b5f2d3487c8823873af83fe5e10af74551df3c07cda8708dfa483a1cd1f467d581ae642002fec60c5f18f315f7005a58ff689fbe828dcfe0c47e2a1246ee301ff2f081693d80dfa4838bb80b85fd8c187e878827efa0a66ba660ff97045a330505fd881d0fb5981ff2c0c87dd9407fca021f74f822307e49ba0889f5fe7e000c439371be0ac840cbb84001b63d6174f0158a26a405e546c51669f738d7a80730b8) Kq) (Window.joinL (k:=2894989) (buy naq8 (slim19 0x116c9cd81f2d7078267858d5c9c3274f35859142146c126823a1a07dee7d50d5c982dfb12d0474340fe6653011d0c001d59bbc8ce22fc3a0389ea4650000cc4f793bb8eb02cf8bb4801a9c9d1e85692035aec05fe86ab5c7dd0f0d5ca06f851) Kq) (Window.joinL (k:=2969596) (buy naq8 (slim19 0x1ff93ab83902a0c23ab311560f84277cab87205413da9ff01c814003036d2579d42135a0209eb04f2800d2bac1aff55541d924e880188c77cb8e58447f40805e0466f6a7dd0f0d5ca06a400) Kq) (buy naq8 (slim19 0x1ad90ae42f82307212c990be0880109eb522c800e96bee90647c692275078016ddf340b4360e6758005cc863af07dd0f0d5ca065685) Kq)))))))))
theorem nwl1:Done 3 14 8 65000000000000000 (131995*14) 3044203 3:=
 ((begin_rate ncN2 nA0D).done (by decide) Kq)
theorem nlJ6:Window 3 14 8 65000000000000000 0 1847930 2447347 0 0 ⟨10000,33410799960,15594,31832103310,0,0⟩:=
 buy naq8 (slim19 0x13c99d3d223428893c5a78ea8a43a19407861b9a17cd1dda271710949c1c30ea8a035a328a04e2e010eca788138b81e2bff6303716f38d2038b361c7f8015717ee6c114f04875698001de9532fb86ba494ba002e786dab67973c0ea8a8875c3) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA0H:Window 3 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,33410799960,15594,31832103310,0,0⟩:=
 (Window.joinL (k:=2447347) nlJ6 (Window.joinL (k:=2596561) (buy naq8 (slim19 0xb1cfb0e1356dc58048ef0991182b90a4104bb61158f81062571b0aab5a86128430547795fc927c229ca2d6c486b614ac48b923cc58a39bdc711b18050eace308be6c2803d0384520b13c91d962227009c82a0110ded44d5e2da885514263d904e41d6012e601a22081a89569e1b900c2849d1dfc47ebbe247769b63e8b41202f7511edc508e51b608f397c4645de207826822b173683b409111ffd551d36f0873a3650e66d042ba36147191220ebabd237f5e103d20071b919880235fa8d94203f2ef8586afbc1f261bc834ab30f5a5fc619ec40790d9eb8cc1743ba428c4646641d60ce7e316080e77c2871846e871f903c0beec8381a04d05dd0e1b9bc9c82e15c0d954ffc16a1906ae5d088b1c1c34909e7c573b819d731b22acb10cb30df814fc3063d45c08a49703108248050a62181316ce278060bd112a11356d85cc4f910976c02d80d6344a10c164f9b642435b0aef6c4611b18055b88df88a41429fafa78437b4148cef6e20eb00a0e3519100c284eafddc07d1682677314c3ce5e12cb4f7e1da04092d93280e66d047ac38906febc22f6239436508110b33d81a559084dbb9b0cc17040af9e9862c101f78efd42fbb20f4d34be170ae076f117b0b1c1839bd2088559601c0166182925c0d925a4e13c030692277b0976c032da6c60486b41892952c229040bdc73c01075805b80b6507d1682c1140503b40815326fbc1bfae0a2eebb00d2ac04e2cbdb062c10257562c02e15c11ecdcfc1565808911f5809e010416e2260486b01f3359b820eb00eddb2cc0ed02071491e206956035f7a4402e1581a36774013c000cc94af4083ac0642d422034ab0314514f013c001859d210069540c192c2c01a542189987884d54098a22f0b3964910012b98125a19b2a9e97efc001cdb2cf58260dc579d00255c6c2ae639170ea8a8875c3) Kq) (Window.joinL (k:=2633865) (buy naq8 (slim19 0x14a21ed7250a909683a1590d64043fb7ee07939e1e5abfba35e0d0d5c04211792585c571f18a1a282722e11843590103dee7e1af06068b48f80a1a282915e1d035e0c1050ada80d78200091f4ed524f2bcaa058b39eb668015bbaed30b7be063d6a70802fd4f4b8e8696f7b11c076387f4859056f0f273c875c3) Kq) (Window.joinL (k:=2671168) (buy naq8 (slim19 0x522826289360a2575bb0442fd610ebc40d1e253878e62370d65e03537a8fc5dc9216fe92722831a09ba34a510bf584093bb686b2f01a023a702831a0a32cdc60d65e040ba014035978058b2ca3d780151620950e98fca4e283f802e6f0c57249ca9a6674071e07d4d88ece68f12a0858c6) Kq) (Window.joinL (k:=2708472) (buy naq8 (slim19 0x13e6d1b823adc889307c90f4a7c3996078865f08174abc7028c6a08ff375f0f4a783481ae80518d4121cb330146340013d64e104030df6a038b53dd890016e83e26cc4ad2d105d71803021efae828e1ab0bb4072d07de6c8c969cf4a7c858c6) Kq) (Window.joinL (k:=2745775) (buy naq8 (slim19 0x245e3d24410eb0dcaf0f71865804bad7be0821d416825174208740014cf053987cdf5d2020b49e0ee801813cb34465cb2829b3cb802e49165c0bcb32bd45c071e47c06d88d324f3f7482cb6) Kq) (Window.joinL (k:=2820382) (buy naq8 (slim19 0x15a12a6826e0d89dc306e11ac04473ea1a47f3ce1fce1828388ce0dfe8de718bda060b222f0a9a6828d6f42c46b0010e751301c46706c746320a9a682a305b50388cc108611940e2320055434f9855467d62058bc500548018c83a2232366c235873d0036a574f2384fd72757c07670814538c18d8fe7a0875c3) Kq) (Window.joinL (k:=2894989) (buy naq8 (slim19 0x45b0c9747cb5c1e08c7c2357270c9cd0b316450851acdca88e8681f79d6a4357260b7d894c11d0d03f8b1b60474300389ea1154000c959adf4c4245d8f98a90019fc437c6c3359e5bb805fe8699cd7dd0f0d5ca06e06f) Kq) (Window.joinL (k:=2969596) (buy naq8 (slim19 0x7d882178e0fd02f93e030545ee103edaf21c1fa04c4d9e20707e80209beb72f000c78d5e4fae64029f6e020017f8732ea2e8c2f23dc05e0466f6a6bf324d2ed86a400) Kq) (buy naq8 (slim19 0x1c716e3c32db60776a81c0cb6d8010a8b960c001301506b5a12a1f36ac5d801eb668856ecf5db04cc063cc6bc75679b38e4db46dd57) Kq))))))))))
theorem nrn9:BoxEight19.Tariff.Valid 14 4 ⟨10,2899,1339,2423,916,0,0,15594,2134634331⟩:=
 ⟨nq0X,by decide,by decide,by decide⟩
theorem nA0I:Window 3 14 8 65000000000000000 1 1847930 3044203 132178 163395 ⟨10000,34700551076,16119,32090017350,2134634331,15594⟩:=
 (buy naq8 (slim19 0x14441cfc23485b921a672544e824a240621b3d50049067b060089d4233380143d4652c475421003e80803119ccc40b03c3c09bae5a388e00b78c034d3b207739e) Kq)
theorem nwl4:Done 3 14 8 65000000000000000 (131995*14) 3044203 4:=
 (((begin_rate nrn9 nA0H).step (m:=163395) Kq ncN3 nA0I).done (by decide) Kq)
theorem nA0L:Window 3 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,36049274368,16000,32735453099,0,0⟩:=
 (buy naq8 (slim19 0x390d017054d342b540812cfb0cb58ca008cc9d78c802cc1cd636fd365d4ac7b3801ffa21e5775f8dc6fc001fe46a8b39ce9ccfe7a0852c0) Kq)
theorem nwl7:Done 3 14 8 65000000000000000 (131995*14) 3044203 5:=
 ((begin_rate ncN4 nA0L).done (by decide) Kq)
theorem nlJ7:Window 3 14 8 65000000000000000 0 1847930 2447347 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy naq8 (slim19 0x734a8268bec28203a7b3c2fb0a171c09f310688fea7a010a69bb150013f830ac45fbf27462af680148bf6f9ba95987c1200253063d867973c0d69b07cc18) Kq
theorem nlJ8:Window 3 14 8 65000000000000000 0 2447348 2521954 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 buy naq8 (slim19 0x1213e59b1fef707cec7690dafc4349e5f305b3e61564ada2247f6083e7c300dafc02ef3c31048fec102d9964123fa0cecde58df6a38024a038a453f47800f9a05f2e08fc4ae29370801a9593bdab1dd6d362c0458c6b5f37bde48dafc47cc18) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA0O:Window 3 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,41106799836,17641,34382656784,0,0⟩:=
 (Window.joinL (k:=2447347) nlJ7 (Window.joinL (k:=2521954) nlJ8 (Window.joinL (k:=2559258) (buy naq8 (slim19 0x4dc0721089e1224afbaf240e27113fa55c1e6a20813bfa58e31883c3d9788696fe1beecc4230a9d0cdf7d64164dd05e3de600a23602ac0b0d848fec1331b442207130881ecc20e31883b5c6c0061538195dbccc288d80ada6a2e10389049811210615381f2f2eb0207100db1f958081c40c8e9c4083581f08da088a44349c800e7b67211f8d068c616c5801ae8cc46b07a4252148046d06be367ce1c4dafc47cc18) Kq) (Window.joinL (k:=2596561) (buy naq8 (slim19 0x4d3003a08a9ca246435b8413aa11183f3f1e93807ff33640e44d43b925e5469ff41b95b0c230ec00cb123e1166c285cbc18f8a312829f805784962012d2b0c8209d50863b7670e44d03b20c4c861d8019b5427c28c4a0b08522c104ea04b0d325061d8020094190209d40e292df8082740004ab115bb40a7832088a32f601000ea0c1dcd03965889ccba80213c07783323041538c06bbc74abf85aee8dc2607cc18) Kq) (Window.joinL (k:=2633865) (buy naq8 (slim19 0x12a2bb752174c087f11690f35103d667a906d7e21b6a592e30a9d0c10db16154a485365fcf091fd8235716683cd440eaa3be01854e05e85a3f091fd82513cae830a9c0eb745580c2a60008d6f799981d42da058a23b009000e5d5f360eb34b9a679ae001f72a8a38a8566e825006a84725a7821ac4dafc479833) Kq) (Window.joinL (k:=2671168) (buy naq8 (slim19 0x12cba40621b948891d8d30f54383def40206e5e61ba80b76310d80c2c5d381575e8542742589328823992ffc3d50e0ec478fa1886c05f2103a09328825471a40310d80ec5a8700c4360000b0b8ef3251dd62058a39d16c800edbf9738162f387facd60020e367af97b498999700684c7320981bbe8dcbcc7acf7) Kq) (Window.joinL (k:=2708472) (buy naq8 (slim19 0x11d0a2dd1fef707ace9cd0dafc4338ccc805b3e614d9e50a247f6080e3b1f0dafc02f06d3d048fec103bba54123fa0001a4654503a534e2038a23caec000eb8b71871e6729130dfa001ef54b5e8358796d14c066ec70caa7e5770dafc4779ef) Kq) (Window.joinL (k:=2745775) (buy naq8 (slim19 0x20abecda3a6560c64f03215e6004413a9a074cac14549e341d32a0000273032d143d762020a23b5db800fe702adae392ae017a5c801eddee93ef9337fb3fc066ec70a937e5770dafc476fc5) Kq) (Window.joinL (k:=2820382) (buy naq8 (slim19 0x4d10adfc8a7ee2321c47e3ef3e0fdda4201c54207153fe98c972c31ddd968582221589418625c5809198af00fbcf83c48a71864b941830962825c58096bc9f40c97203b270900325c8058a7bc245000f9d05a5d68cc7b49f6d280227afb1608225a60e2406a18734797e4f5ce2a14788c4) Kq) (Window.joinL (k:=2894989) (buy naq8 (slim19 0x48b6f7e4826e61f5340dc37e630d25b04d174a905510ec209510820c0e3e037e620be6e88412a21041167d904a880038a58ff33000f1f4073f61d3a168e85f801fd5624dffa88ee8900065246fb517aedc0df98c747b5) Kq) (Window.joinL (k:=2969596) (buy naq8 (slim19 0x8e9e9990ff50036135b005fbe0127eb2c81fea005769fb107fa80020b119eb38015853aebe5d9be6cbac8a802a5bcbfab2670e6665c06c347836c7ffa74ef5b07c9d3) Kq) (buy naq8 (slim19 0x205311ac39b60087f95830e6d80010bfa742d801f9c4f98904a4d244f72f0032e91de67499730148c071607a5287ad43503b347c9d3) Kq))))))))))))
theorem nwm0:Done 3 14 8 65000000000000000 (131995*14) 3044203 6:=
 ((begin_rate ncN5 nA0O).done Dp Kq)
theorem nA0R:Window 3 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,39608686664,16814,33907166244,0,0⟩:=
 (buy naq8 (slim19 0x30ef0a304e2e21887b626c0cf973442008b5de68f801ef06141d85d028966add001bff0e1eb9ada5f97bc02fe868b1c9ce9ccea8a87cc18) Kq)
theorem nwm3:Done 3 14 8 65000000000000000 (131995*14) 3044203 7:=
 ((begin_rate ncN6 nA0R).done Dp Kq)
theorem nA0U:Window 3 14 8 65000000000000000 0 1847930 3044203 0 0 ⟨10000,39385202012,16585,34124574764,0,0⟩:=
 (buy naq8 (slim19 0x36c2866854d34238d1feb56532116e2008c86c43800286751671bbba2f14ca89801da6a979375006e1a44026d4663c59ce9ccfe7a07cc18) Kq)
theorem nwm6:Done 3 14 8 65000000000000000 (131995*14) 3044203 8:=
 ((begin_rate ncN7 nA0U).done Dp Kq)
theorem no3a:Low 0 14 8 65000000000000000 (131995*14) 3044203:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwk9
 · exact nwl2
 · exact nwl5
 · exact nwl8
 · exact nwm1
 · exact nwm4
theorem no3b:Low 2 14 8 65000000000000000 (131995*14) 3044203:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwl0
 · exact nwl3
 · exact nwl6
 · exact nwl9
 · exact nwm2
 · exact nwm5
theorem no3c:Low 3 14 8 65000000000000000 (131995*14) 3044203:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwl1
 · exact nwl4
 · exact nwl7
 · exact nwm0
 · exact nwm3
 · exact nwm6
theorem ngf7:naa5 14 8 65000:=
 by
 refine conclude (j:=3044203) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨7853,4521,7785,113,3058514,262410517097019⟩,⟨4357,2550,4332,63,3087724,25783504577571⟩,⟨1673,988,1665,24,3128521,571211109380⟩,⟨1126,666,1124,16,3214763,118511423816⟩,⟨728,444,728,10,3408588,22415754721⟩,⟨470,297,473,6,3878136,4388514006⟩,⟨6560,4614,5066,9,3922292,226816785706200⟩],by decide+kernel⟩
 exact⟨no3a,fun _=>no3b,fun _=>no3c⟩
end Aster71.Contact.BoxEight19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nq1J:Hexa18.Net 132178 12 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x2c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nq1K:Hexa18.Net 132178 11 2549 1479 2435 1102 0 0 16118 2160390229:=Hexa18.naa4 0xac07b4e281ed8832001400dd55003e00fb603001bfe2803dc2dde02c019636803fc2a5f004001e7c4000004e2014007a65000001f7b004001782c0000068800c0033e3404101c89008001d8d0285413060040009cc000001378 Kq
theorem nq1P:Hexa18.Net 132178 10 2225 3599 492 507 895 0 16000 2160360000:=Hexa18.naa4 0xc0082a5c000009c40040024fa8000003e801400aa73000001575004001e64c000004e2004001a83804ec058300400192e006f0056b02400b8728bb1034d10040010d282014056b004000aba80000119b Kq
theorem nq1Q:Hexa18.Net 132178 9 1762 3509 0 0 1462 343 16000 2160360000:=Hexa18.naa4 0x40024fa8000003e801400af630000014c2004001e530000004e20040019b30039805b600c00497a00e80112200c003c6f03aa0124e0040010ad01e1805b6004000a6100000124e Kq
theorem nq1R:Hexa18.Net 132178 8 0 0 2609 1620 1054 0 16904 2234336943:=Hexa18.naa4 0x3c0235e38023c3d400a80571b703920c42700c004bddc000013880040018468000006e10040012808000009c400c00257a823302aed004000a5180000126d Kq
theorem nq1S:Hexa18.Net 132178 7 0 0 0 0 2927 1219 16585 2192175794:=Hexa18.naa4 0x4001ee78000004e2004001c9580000056600c00493e0000013880140051b240000327f008001ba10130c16de0040009c4000001388 Kq
theorem nq1T:Hexa18.Net 132178 11 2980 1640 2065 1250 0 0 16205 2141986114:=Hexa18.naa4 0x540418b381a54387703402404280fa0280a060039f198143c56d602c019659009c42981004001e014000004e2008002fb5400000ca900c004565000001388004001252009100811004000f7f8169408110040009c4000001388 Kq
theorem nq1U:Hexa18.Net 132178 11 2639 1612 2255 1239 0 0 16345 2160449410:=Hexa18.naa4 0x5403e259416d83da91040b671b44c10c87f020012dcd805ac1e36058033675c12ac5323004001e7c4000004e2008003034400000cc50040017304000006a600c0035bbc0f501a6d008001e4102c8c119e0040009f900000131e Kq
theorem nq1V:Hexa18.Net 132178 11 2582 0 3709 0 0 0 13709 2160360000:=Hexa18.naa4 0x5003ee7580000358d0480335df80000358d04002949480000358d03802026a80000358d0300180f100000358d004001d378000004e200c00468f80000138801800702500000358d01000358d00000358d0040009c4000001388 Kq
theorem nq1W:Hexa18.Net 132178 12 4704 5296 0 0 0 0 15296 2145698770:=Hexa18.naa4 0x2c022530000001de001c01435c0000014b000c007f1d0000009c40040025b30000003bc01400bd1400b9011cc004001de00000004e202c012be803740397000c00494600de0113800c003c5403a4012600140059a00aec01010004000a58000001260 Kq
theorem nq1L:Hexa18.Net 132178 11 3126 1589 2263 759 0 0 15370 2123609835:=Hexa18.naa4 0xc0089510000808d700c007d480000009c401400bf720000012030040023a14000003e8004001d86c000004e20040018c300000060100c0044f7800001388004001167804f008d7004000f1c8125808d70040009c4000001388 Kq
theorem nq1M:Hexa18.Net 132178 11 2503 1292 2528 1149 0 0 16118 2160360000:=Hexa18.naa4 0x20417401786b39875b1040b4dfd03b30caf500c007260c01840b31058032fd8c0ba45431004001e7c0000004e2014007a63c00001f7b00c0046cac000013880040011164000009c4008001d300262413c00040009c4000001388 Kq
theorem nq1N:Hexa18.Net 132178 10 3120 3599 1387 507 0 0 16000 2160360000:=Hexa18.naa4 0xc0082778000009c40040024fa8000003e801400aa73000001575004001e64c000004e2004001a83804ec058300400192e006f0056b02400b8728bb1034d10040010d282014056b004000aba80000119b Kq
theorem nq1O:Hexa18.Net 132178 9 1762 3166 0 686 1462 0 16000 2160360000:=Hexa18.naa4 0x40024fa8000003e801400af630000014c2004001e530000004e20040019b30039805b600c00497a00e80112200c003c6f03aa0124e0040010ad01e1805b6004000a6100000124e Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem naC0:Info 0 15 8 65000000000000000 65000000000000000 64874016052 ⟨6,14,6,1,1,88245⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,175,2954588,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA1T:Window 0 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,35017993572,15486,33788951100,0,0⟩:=
 (Window.joinL (k:=2541102) (buy naC0 (slim19 0x42f0af3c777041f92a6aa3834d0ed682161a58c06f1dcd50c4b8c33c3f0a45b55c17fca16a2a27a0b0bb28c13522850c95ba88c840249b0db83f3b610690d281c1a6074288350c4b8832876a60544f415bd6be023210094396280e0d303e5b9790544f01a3a42b01c1a40b68de40070680e7df688846af8794a0888d7852400076146d81cc1ba5211762000d9c7baa87af763c068020e85aec78ec9bcbdb0871868) Kq) (Window.joinL (k:=2610906) (buy naC0 (slim19 0x13e4c06d24485090e8740107df441728cf476be21d3c4b5634c640ce26a451716c0595599689e52c25e4f8a041f7c0fa4661c1a632063e024a09e528267fac2034c640ed9ada80d318069a891533ec3cb132058ad68e5a001151fb93b1ac54b9e12e0002a96def52ee3e5fa894065787b24dab31b4ed7a8875c3) Kq) (Window.joinL (k:=2680710) (buy naC0 (slim19 0x13e46f1f24485090e5eca107df44171266076be21d3b827a34c640ce1f8321716c059517aa89e52c25e2897c41f7c0fa2eb481a632063d138809e5282675e68834c640ed3436c0d3180670eb4629b6f26252058ad665c3801106ed2a8c6658c0acc7e802a05012dc1013bc7c2c065787a6ecab31b4ed7a8858c6) Kq) (Window.joinL (k:=2750514) (buy naC0 (slim19 0x12596048217e587e6cd348e5ab8351767285fb221589f71226474085150030e5ab82fdc19084c8e80fed80481323a003da12def56279ea2038a7623bf000eedea4a8991d3064057180253f7e151594abdd3c006b2c75fcd9ce9cce5a9c7cc18) Kq) (Window.joinL (k:=2820318) (buy naC0 (slim19 0x21a343623d3ec0cc49b0816f788466586a87a7d8147527581e9f600295b39e98ad95c32020a7603598010409b430e5040534511d8024d32fb19f84a67becc06b2c756a69ce9cce5a9c7b160) Kq) (Window.joinL (k:=2890122) (buy naC0 (slim19 0x1f48a8c4390320bddc5e9156128414e85187206412d8baf41c818000def9d147b0704420209bc55ad800bbdfca1bcad3321528bb001a9fc7455ada3ee8b0005fe86aab48aa0fcd5ca06f851) Kq) (Window.joinL (k:=2959926) (buy naC0 (slim19 0x1a92e80430256070ae18d0c09580109dcdb78000eb2f2f1681675a0ba97e001bc5502ac0f24f2ace8061306b97e88c5f8d8a686f851) Kq) (buy naC0 (slim19 0x43464cd87b0b81cf26e3834bbd0c244a9315f8e84ea63bc08c9f81e3ea51834bbc0ac4ec4a1193f037c99c10464f8038998cea9000919103148a767fe8cab8001715403f95663e8d2d405cc8652527dd0f0d2ed866c88) Kq))))))))
theorem ncN8:BoxEight19.Tariff.Valid 15 3 ⟨12,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq1J,by decide,by decide,by decide⟩
theorem nwp9:Done 0 15 8 65000000000000000 (131995*15) 3099534 3:=
 ((begin_rate ncN8 nA1T).done (by decide) Kq)
theorem nlL1:Window 0 15 8 65000000000000000 0 1979925 2261886 0 0 ⟨10000,36828621300,16118,34250052519,0,0⟩:=
 buy naC0 (slim19 0x123ee455205a687e013720ddd9c3506e90c5c7001587d24a24f9a084748600ddd982ebfaae049f340fc76174127cc1e6066d0f6a643942a038a5eed5a800f60c95125e26cfa794138018d81be303dcd6c7560021f06a60f9ece08ddd80875c3) Kq
theorem nlL2:Window 0 15 8 65000000000000000 0 2261887 2331690 0 0 ⟨10000,36828621300,16118,34250052519,0,0⟩:=
 buy naC0 (slim19 0x4811d7f88291a21f5af8a3d71b0ff13c961ccd48773d4b98d70e037785a7063d8c19a9133e2e1540bcb0429151f10564327c0999c427271eb0451fe119b84601eb8d07d556e40d70e037104c605c2a817d98424266700a2d40760f5c6044a4a8e05c2a81cf4b5d81eb8c0ca3339c07ae20c92ced734e8b168ca0889870b5d000a8b85f5a2d941b3449808016b52fc283f7870839c04008690ffa069a0cf5e07cc18) Kq
theorem nlL3:Window 0 15 8 65000000000000000 0 2331691 2366592 0 0 ⟨10000,36828621300,16118,34250052519,0,0⟩:=
 buy naC0 (slim19 0x47e64430833d221e4a2583dc270feb8c781cf320772b2fb0d8288377fddfc645be19b6ed8c2e51d0bd8181a153ad056b1ba309a660275915f4457ac11b1d1aa1ee1307df28820d828837544b485ca3817f660d8269980a3928080f709044f0c7f05ca381d1256801ee100caef88807b84000236eb745885a8e20889809fe9800a9dc5ec6e2c1af6c9094001c2161ad8099cf796f8069d8719cfa143c0d06e87c17e) Kq
theorem nlL4:Window 0 15 8 65000000000000000 0 2366593 2401494 0 0 ⟨10000,36828621300,16118,34250052519,0,0⟩:=
 buy naC0 (slim19 0x1199a891201b2880600ef8e97fc39fed58c6913219ea77f02eb320b6d5e8b146e604f4a80408c19821ac8b683a5fe0ded79a0175990593f0dd08c19822a22a402eb300d82e4bc0bacc000655d5f01791aaf20589942c8d000b4576462ab473ba41e03001d1902cf610b39c6e7406ab4729bba069a0d22487cc18) Kq
theorem nlL5:Window 0 15 8 65000000000000000 0 2401495 2436396 0 0 ⟨10000,36828621300,16118,34250052519,0,0⟩:=
 buy naC0 (slim19 0x11f89f9820c9b883139ec8ee7543b3697386b4e61a7567b62fb110baa608c14dd7850ef33f08f134225d79583b9d40e35748817d8805afe94808f1302345fe782fb100dbc69a40bec40000996f1ced40347a0589c7ebe6800c203924c4278ed3956e0801f6605d334e4831c28c06cec74a52a25ff4d69b07e6d0) Kq
theorem nlL6:Window 0 15 8 65000000000000000 0 2436397 2471298 0 0 ⟨10000,36828621300,16118,34250052519,0,0⟩:=
 buy naC0 (slim19 0x11f89f9820c9b883139ec8ee7543b3697386b4e61a7567b62fb110baa608c14dd7850ef33f08f134225d79583b9d40e35748817d8805afe94808f1302345fe782fb100dbc69a40bec4000c6b38b9dda622f20589c7ebe6800c203924c4278ed3956e0801f9999450b7c3c0c1e406cec74fa7a25ff4d69b07e6d0) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA1X:Window 0 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,36828621300,16118,34250052519,0,0⟩:=
 (Window.joinL (k:=2261886) nlL1 (Window.joinL (k:=2331690) nlL2 (Window.joinL (k:=2366592) nlL3 (Window.joinL (k:=2401494) nlL4 (Window.joinL (k:=2436396) nlL5 (Window.joinL (k:=2471298) nlL6 (Window.joinL (k:=2541102) (buy naC0 (slim19 0x4c6a8ef88bab2254b9264442181231797b2136c08de9cda902e5c45243efc7e0ac21aa03403d516106108cd1dcea87f697fc8e7a543de5c460706a81e0ba650368130e925d7c1a669870f858a0cc64836af907462ca21a71e28e2fb110cc62f3916fe80629d61b0b12402f859a2c5529e16ded45a28e0e0afdc4491396705463b84095e34286e5c404789a135655522210c093b474c102e5846602e107aa2c2175db5c39e940fdf79ea1b4090783012f0cc64838bb4aa05f6201ab4d9142c4900c894f901470705de1c6c095e302bd05c2844218146409901ea8a097789420da0404634d0e05f620208695d028e0c0f17afa8110860708f69006d02034eb65a028e08193775a80da040c3cfac40368000079300c8f0c2e12a1489c83d34800afc7a3a0783964e715c9801ebcec4db3fb717df9c0694072e11a02c04d69b07bcbe) Kq) (Window.joinL (k:=2610906) (buy naC0 (slim19 0x11f17ffc20beb082de0c98ee2503b1d6ac86b2a41a698f2a2fa100ba4c78914d67050c480b08ee302248d6603b8940e2b279c17d0805aa853f08ee302315ca282fa100da015cc0be84001543e3c6410ee9320589c4e93c800bdbe8211a8ee7ebaf639001f87dfbbe9ba74d1a5406994744e1a008ecd652c7cc18) Kq) (Window.joinL (k:=2680710) (buy naC0 (slim19 0x49aa1de8868862192d75a3d26b0f29a1e91b84a06c5cd528c3af02fc06344559ca14b0847824b0d08c624400f49a839ec6d2061d781718f13c24b0c08e3e8120c3af036bb1a2030eb8058a076ef6800c41cc72af730f313c21500200fa3e606a7b59f54406b0472d6d9de48cdc234796a9) Kq) (Window.joinL (k:=2750514) (buy naC0 (slim19 0xf6dd9d21c25906a540350c10182caab3a4506b41221c8c0202af07029fff0c10182872d1804055c0d8f447410156000011079193aa939a0388cb509d0007bdcb212c4b6b7aafebf0013a879b0aaa795735d405b8c65a95889170c0ffc6bc22) Kq) (Window.joinL (k:=2820318) (buy naC0 (slim19 0x1d085bfe34dd50b04f8aa13d3003cbf1c0069ba811a4b4841a6ea00071a17a113543ff20209075c5d00090651c80ae11b776ce6d00147fdd6ef5252db1dec05cc86578a86c3a8c63c46a50e) Kq) (Window.joinL (k:=2890122) (buy naC0 (slim19 0x1f473f38390080bdd40e8156030414bbaf07201012d814cc1c804000d2d84cc29e9269a0209bbe466000bbc8f5e5783d6a6c369a801a9da81f5b128d2ae6805fe86aab48aa0fcd5c046f851) Kq) (Window.joinL (k:=2959926) (buy naC0 (slim19 0x1a3ba2e22f80706f655b70be0180109bbc7d2800df37f5d21caee1eac1dd001a5058813e57d5e332c05fe86a2898aa0fcd5c046e06f) Kq) (buy naC0 (slim19 0x48db60608544e1f590178391d80d25df7017cc48552867f0984ec20bd903c391d80ba6d5481309d03c4487d04c270038a64b389800c8895be06a3eec27ad9c801fdf35ee68b84a7c32c064786daff86eaf4e47446f851) Kq))))))))))))))
theorem nrt5:BoxEight19.Tariff.Valid 15 4 ⟨11,2549,1479,2435,1102,0,0,16118,2160390229⟩:=
 ⟨nq1K,by decide,by decide,by decide⟩
theorem nwq2:Done 0 15 8 65000000000000000 (131995*15) 3099534 4:=
 ((begin_rate nrt5 nA1X).done (by decide) Kq)
theorem nA13:Window 0 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,37979048704,16000,34710800000,0,0⟩:=
 (buy naC0 (slim19 0x3204601c54d3e29622f7d76ff6647ca008bf89ce88022eba80e4f35ce40e8dd4801aa2d15875bbb96ac5c01ac0631809ce9ccfe7a07cc18) Kq)
theorem ndn5:BoxEight19.Tariff.Valid 15 5 ⟨10,2225,3599,492,507,895,0,16000,2160360000⟩:=
 ⟨nq1P,by decide,by decide,by decide⟩
theorem nwq5:Done 0 15 8 65000000000000000 (131995*15) 3099534 5:=
 ((begin_rate ndn5 nA13).done (by decide) Kq)
theorem nA16:Window 0 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,38241192704,16000,35171880000,0,0⟩:=
 (buy naC0 (slim19 0x22dfdc063e8bc0d36f96f17746847f7c4a87d17814ceba601f45e196cb38a6228cd7052020ad4a2720011931310ac08eee3a9d05001bc03b4bb916be66d6802fe868ed39ce9ccea8a87cc18) Kq)
theorem ndn6:BoxEight19.Tariff.Valid 15 6 ⟨9,1762,3509,0,0,1462,343,16000,2160360000⟩:=
 ⟨nq1Q,by decide,by decide,by decide⟩
theorem nwq8:Done 0 15 8 65000000000000000 (131995*15) 3099534 6:=
 ((begin_rate ndn6 nA16).done (by decide) Kq)
theorem nA19:Window 0 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,42100793968,16904,36224775544,0,0⟩:=
 (buy naC0 (slim19 0x8a8bd5e8f3edc24689bc03cfb62d1d8eee915d4ec0ea010cc687cc00216c3b1460ce0840e08880020f5b1603a244cb45b80226c653589ce9cd1269c7cc18) Kq)
theorem ncN9:BoxEight19.Tariff.Valid 15 7 ⟨8,0,0,2609,1620,1054,0,16904,2234336943⟩:=
 ⟨nq1R,by decide,by decide,by decide⟩
theorem nwr1:Done 0 15 8 65000000000000000 (131995*15) 3099534 7:=
 ((begin_rate ncN9 nA19).done (by decide) Kq)
theorem nA2c:Window 0 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,41577374142,16585,36316750558,0,0⟩:=
 (buy naC0 (slim19 0x363508945c09c327bb2aa2e11ed72ba008cfb4012002c19de8b02d62c27849e3001ebe82fb5bcd72adf6401a78630429ce9cd141b87cc18) Kq)
theorem ncO0:BoxEight19.Tariff.Valid 15 8 ⟨7,0,0,0,0,2927,1219,16585,2192175794⟩:=
 ⟨nq1S,by decide,by decide,by decide⟩
theorem nwr4:Done 0 15 8 65000000000000000 (131995*15) 3099534 8:=
 ((begin_rate ncO0 nA2c).done (by decide) Kq)
theorem nao7:Info 2 15 8 65000000000000000 65000000000000000 64874016052 ⟨8,28,11,2,2,88255⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,191,3223187,180400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nlJ9:Window 2 15 8 65000000000000000 0 1979925 2261886 0 0 ⟨10000,35017993572,15486,33788951100,0,0⟩:=
 buy nao7 (slim19 0x19f396824d2b10a76ab881cf028405223009a56417eac5bc2695a4492873147ea2ba13a0207c34388802aace2deba4773c91dba5804f5559ba3cb11af9f30043d48f44d68c61d21618afc80) Kq
theorem nlK0:Window 2 15 8 65000000000000000 0 2261887 2401494 0 0 ⟨10000,35017993572,15486,33788951100,0,0⟩:=
 buy nao7 (slim19 0xe2a529a2b1708645ac769277942bc2ae787b1d212baa686313ef07d7b908127798337ce520627dc169bbbb4189f6477b4d87d8b6f2e8920387e60299002b1aeff8d7b7bcddecb800053ae12cb5ebe9c60308043d48fd66675f1927794afc80) Kq
theorem nlK1:Window 2 15 8 65000000000000000 0 2401495 2436396 0 0 ⟨10000,35017993572,15486,33788951100,0,0⟩:=
 buy nao7 (slim19 0xe1910472c4d08683ad651423042fdb046890fc215cf58a84070109dabf021c3108468805b0c15041f7bd984508c20e5927cc2038106964af50c150831211398407041778e728101c22eb8539ad130bd4a8a058795cd69802682bd3876c6762005eb10054a4ed05db43fb90504059cc9150a77885521f84ab136) Kq
theorem nlK2:Window 2 15 8 65000000000000000 0 2436397 2471298 0 0 ⟨10000,35017993572,15486,33788951100,0,0⟩:=
 buy nao7 (slim19 0x396f72ccb78b21b478280565fb0cebfd31287cd861a544412e4ec2df774008c5b6158f797240c7b0a1275d71db0d84af26270d7ef4230c64fc612ba1078ab3c2b2fd07be42f112e4e83a554c70818f41b8e75d435fbe0d16cfb61597f064475e80818f83088d3402b2fc17cd30c40acbe26912c49ba54be542a08878a2458002688bc33811539a4721e50059d55b22aea2ccf97300651c9415f7c7fe52382cab136) Kq
theorem nlK3:Window 2 15 8 65000000000000000 0 2471299 2506200 0 0 ⟨10000,35017993572,15486,33788951100,0,0⟩:=
 buy nao7 (slim19 0xd9eff852d24486495aca9484dc2e7033b493bca1559a6a841a9309c738bf1cba084771b2d8c4fbc20973b30521360ee6b7f420d4906dd95e30c4fb83362337841a94189cb6cc106a6009779f712d2e4cf9a05875c69fd00287946ae9cbb0412d62d1006e4aa1b788705e9161c090549e10381df5927794ab136) Kq
theorem nlK4:Window 2 15 8 65000000000000000 0 2506201 2541102 0 0 ⟨10000,35017993572,15486,33788951100,0,0⟩:=
 buy nao7 (slim19 0x1850d5c84ecb109ebc5141d8c283fabf0489d9641a1e21e02765a006a8f7a7ecf446f42020758e7c0802a655c075795b7a8dc8d1006d5a9183358bb137ffc090549d7b37fd05d27794a9aeb) Kq
theorem nlK5:Window 2 15 8 65000000000000000 0 2541103 2576004 0 0 ⟨10000,35017993572,15486,33788951100,0,0⟩:=
 buy nao7 (slim19 0x19736b68529530a607be91ef7f84284ef50a52a41b3dc740294aa005867e1656e40cc420207b16ebc803274ab2cea8b14d0352e10081ec86facf2081a62d809708a3f1e84e7ad35af8afc80) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA1U:Window 2 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,35017993572,15486,33788951100,0,0⟩:=
 (Window.joinL (k:=2261886) nlJ9 (Window.joinL (k:=2401494) nlK0 (Window.joinL (k:=2436396) nlK1 (Window.joinL (k:=2471298) nlK2 (Window.joinL (k:=2506200) nlK3 (Window.joinL (k:=2541102) nlK4 (Window.joinL (k:=2576004) nlK5 (Window.joinL (k:=2610906) (buy nao7 (slim19 0x1970f4e6529530a5ef6931ef7f842759aa0a52a41b3451d0294aa000343bfcb838a85b20207b0cdb18031e7c946ccec5e1b7653a008044cfb57f3d7312f5809708a308b84e7ad35af8ade9f) Kq) (Window.joinL (k:=2680710) (buy nao7 (slim19 0x7b57c0199e0943d147e80ccd0e1e3e9154654e90ef9732e321a58769cf9d18c6b43ab72240c401a1d0fefa860e6f0e6228cb2fe68871e2dc217accc385a403cbb32a1be18cfe5c7f70dcafa9a2db2b86d45d0b1692e4361b47c0b26361aca01825817d0d43473e2b7ef8690d1279578fc3400696ca994219bd58ac53b030cbd5912294b2864e10b3945f1c31ec18dca0c5218b409604f4890c39254127175860c32949345342fdf15b497f5e17ae8e404ae110bb6e7b424e3885cb57d5122b4c2dda72208f26a16ad5f1c467970b36ea0922afc858ba6aa91116c2bdf5d288657615b1210c4211d0ab976fa207bf854d461e8ff78429ef47e07d88614ba93c43daa50a3ef2581e48285106a0d8edd9c280bb69874b9213ca81fc3942b09c7d03d1c14684d54d218dc3b426369fe06be9e12e1f0c434db109548df419e09849c359d8ca9d424724b6c631ae120208e83073708e5c92017acc846570568b8fec22c138a05a4ba112c29722c0bf087c34bc1578f84315bb80a760421267578517c61061d43a27a450818a163134538400637f895c241fa570f048ad20fa4d4de233cb07bbf3081111683d2fd1f88423c1e4211843fde20ef72ba21ed53076730bd0edd983a9af268728541d0082f8370ee0e5af9621a6d9071b76d00ca9d838508ec060e6c1be559b02e3fa0dd28e6e1605f06d9e8dd0a76083659ffc04f48c1af544482570a0d603e52119e506a3b19708423834c058503daa41a34be581ca160d06464c0d36d0679e873060e68338c28d82c0bc19a7ed4c13d220cc69c4e08cf3065d806103daa832c4a4201a6dc1952317c0b02e0ca2d58a04679064f30cb01a6d8326efd9008cf41935e1940233e005e7fef0999d52b222f07c86b0a002f9c3e03b75c2a003bc8600886a693178ace924eac0990ca5dd584e7ad39d4cafc80) Kq) (Window.joinL (k:=2750514) (buy nao7 (slim19 0x69493581580ec2ac4dc908105a1106feb82b01d06e9331b0ac0780207fe052f803850ce95c430bd132123d00926d2a6f1db1892d340097bca67aa83b6bd428e0afc80) Kq) (Window.joinL (k:=2820318) (buy nao7 (slim19 0x5ce0e879228dc1fca975448a3600e69b47dfa746aa72010817d0d1003e4d5ea32331fc5e7274880942f2f8a9b7e35b2154097bca5ad883b6bd46df4ad6db) Kq) (Window.joinL (k:=2890122) (buy nao7 (slim19 0x19b78d9c47436000def9d147b07044200855c4d9d800caa3ad275567cc5c05a5001a9fc7455ada3ee8b0005fe86aab45ec69cd5ca06f851) Kq) (Window.joinL (k:=2959926) (buy nao7 (slim19 0x67d97a3120de800856c21e6800d260604a6a27b53379b8001bc5502ac0f24f2ace8061306b97e5ec69cd8a686f851) Kq) (buy nao7 (slim19 0xa959dfe21a6e85076a078fd6142621588876c5a12046946376d5087c80c119bbd8406cf618be08c1e8c42bc571960e79420c2797306db0c1411d0d833f980687eb0c18a83d94376d60bb99c0217c110598b56009e5c82af8cf583f58414c544e417c120a21299407eb104fde3d401fac808858e5393800a0b7c4e67d6cbd951c710018a6e49bcc030c9f4ec05e0466fd17dd0f0d5ca068d3f) Kq))))))))))))))
theorem nwq0:Done 2 15 8 65000000000000000 (131995*15) 3099534 3:=
 ((begin_rate ncN8 nA1U).done (by decide) Kq)
theorem nlL7:Window 2 15 8 65000000000000000 0 1979925 2261886 0 0 ⟨10000,36894945270,16205,34047607254,0,0⟩:=
 buy nao7 (slim19 0x19ba88784c9550a5edd5e1cb7f83fb76a18992ac17eab508264aa41e3b1581d01f8a0fa0207b291a70029b7685e4c3f2611fe279804e7bf9f805ceb2c905c044e88f49d69a8191f2fcafc80) Kq
theorem nlL8:Window 2 15 8 65000000000000000 0 2261887 2331690 0 0 ⟨10000,36894945270,16205,34047607254,0,0⟩:=
 buy nao7 (slim19 0x3a869250b8a0e1bd1b94856e250d307eec28ba1863c510a9301842f057d748d2fa1615cc484129b0a5566a71dddc84d094880d935c23ba4c5461bea10915bd22b71307c9da701301883aac6910825341bb78158364d60d2a45b815b89064dc32b08253830d0be902b71417f06b840adc62f98e1f24c4a502a520887ad6283802896384ee5fbdb3ef0c57005b50cee9f0c4a8ee07005d6494d007c61b5253bcafc80) Kq
theorem nlL9:Window 2 15 8 65000000000000000 0 2331691 2349141 0 0 ⟨10000,36894945270,16205,34047607254,0,0⟩:=
 buy nao7 (slim19 0x3a1c97b4b8a0e1b9c471056e250d1583eb28ba1862eae251301842e9710108d2fa15ddd0324129b0a38f5a41dddc84c2185a8d935c236c3c3c61bea10a870ea2b71307d62b941301883b156910825341bef4350364d60d47b73a15b89065d2ef2082538315094582b7141831c9340adc62a0f769c3f6811deb20887a03d4a0028931c209a6e901a0679d805db4e17f67e039c7610063e8963837f0e21253bcafc80) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA1Y:Window 2 15 8 65000000000000000 0 1979925 2541102 0 0 ⟨10000,36894945270,16205,34047607254,0,0⟩:=
 (Window.joinL (k:=2261886) nlL7 (Window.joinL (k:=2331690) nlL8 (Window.joinL (k:=2349141) nlL9 (Window.joinL (k:=2366592) (buy nao7 (slim19 0x3a24e510bfd921c71fd465d9590de8d2102d9f586cc55e31639ec352254d8ad21a19f10d9a5439d0ca88a3128f17862c4c0813e2fc303013489a6a2178cde1a4ade10b81753824439859e8d93918c0c2be5d17887b2a156d0de6418250a74688d1f95b851990f68f351c27cb2d3074fb21366e12e3826909752d0d1ae7d849c08290cde2c23f0e4946243a118376dc2ecad0888b6e21639e8428a6958a873c206e65cc4f8be0fcf89cc256f107b5efc7118c083c323b888304c1d63c3bc3cd460e5c3a161c1350705f4980cde28370551e05d95c1af9a2cc2a1ce0d3ec3f012b790683bfe2083048335d83403826c195d63c8176560c8dbf3e095bd063a61ae038268318fcd8012b7c18b6e5e804ade0cfa53de99d43a2aca14876cbe7a002893cf587d86840e6caf1806b75cdca8e2431ae834086c89dbf485347926ca8afc80) Kq) (Window.joinL (k:=2384043) (buy nao7 (slim19 0x3840be00bb19a1ab2eb8e580c10cb160b02945a8605f9509342a42da6870c8f13a1595fc2a420910a30b7931e44284cdd2cb8dc1e424333d08630da110ae8e42c061080715dc1342a83c9bcf30841241cb2a8f03707a0da9ca3c16031068e7db008412832dd50b82c06418f913240b01a005d8e5bbe6d66ab0a0887669668002a4f9b1370649f250253600743f143ba6a306b115809694a201285ea9129288b0b70) Kq) (Window.joinL (k:=2401494) (buy nao7 (slim19 0xdb11cc32d663865860c014a2d42ee6c60094946159483b64209109e4aad61ce3f8485f6980c61b4211049d0528b60f24d3202104906fd98f20c61b8346a0308420941923950410826003af49342083c3dc205876644c8802a9e82104a0bc53777f1700737d29cb97b6f3a1eb409694a18c685ea9129288afc80) Kq) (Window.joinL (k:=2418945) (buy nao7 (slim19 0xdc12c702da60865f3e6514bfd42f16e9809565615a923b84265f09ed40b11d0c9848965650c731c2125008c52ff60f2bf74a2132f06ffb7df0c731834718fe84265c192448e01099600770fbfc792e961aa05876f18b5002b34eb285d5823ce0e79b807514ebbf416045ea430096fca1ddd8569d52aca8afc80) Kq) (Window.joinL (k:=2436396) (buy nao7 (slim19 0xdaf3b282d6848657eb4f14a3c42ee26a24949b21591f48a420c109e32d8e1ce5484851a720c624421086918528f20f205d042106106fb1c3c0c6248345452d8420c419181da410832000f371340e4501a020587655db3802a985ba2db7782c784ca180746b75e23e61cc15c78096fca218f8569d529364afc80) Kq) (Window.joinL (k:=2453847) (buy nao7 (slim19 0xd2dc70c2b57e85dc4d449293642952bb787bd6a121469c83189107e5fba212936837d8e1e06312419896a4818c4a0024eb0663e09aa0420387655db3802b73d3a7335afc06e93410074cacb05e0ec3cacac4096fca25418569d529364afc80) Kq) (Window.joinL (k:=2471298) (buy nao7 (slim19 0x3551f148afb1e17b1fe204b4c30a6f34dd1f5fb848f7c898c8cb41fd508a84b4c20e0b29c619197066966fa064658038781981a002ccc5ee6f714f81fc777880772ef7fdd2ebec4900c093d8a12e18569d52d30caed90) Kq) (Window.joinL (k:=2506200) (buy nao7 (slim19 0x38e3d2d0bddbe1c0a6a0e5d6c30dd178ae2df5386cedfea169a2c35a82aa4b1cde1a6cb2be576530d02ac2c2af1b86682edb95186c3288b8e4a5bfe18e85d54515e30c46613327ee3860c640c1396ac2fad970099b1e177c796a4b5730b914fa524eab85b2528c9214f42ce0e29c8da4216182264455050ae0321721e74855a4f721093342a256d748196214bcd6fc3f4950a33d3811ee3c8504cbef0f1174277ef54075882136c91b839425098d3fd01be0484b253e58d8fb424f21afc697a21229c5ea333b508edc31318dcc8463970f0c0df42284ae045d6c210f7861a2d3450856fcfc15d94841970fc0a8c34203dec70515e20fd9a3e2272d507caf07412d5c83d4f1e4090a7c1e26c534455060ed4ce2a21267074c10ce0fd2583975d450788bc1c49c2c0394260dee7fe41b1f706dd35400cced83622edb0606fc1ab31a2c2d3460d2cf9f41518706818e2a09cb58337038984853c196fd19c212660c96c4dc0f117063c5ceb06c7d8317777f03037c188c8c0c151860c3204ea090a7061095d503c458304f2458181bc1813d33c090a60c0397320303706006c8c00c0d81f87365bc58024b787d334f40b7b0c06c0068a0f698c155b673c5808ecc9cef380c9c1214f0a9da2) Kq) (buy nao7 (slim19 0xcf7a0652ac1685c19c289252e4288954307a28a11b44aa630dd107b74ed31252e836671c0861ba418cfc5c8186ea0097fa0368227e70ea03874d762100277f2d5286e24c07e5fc580691fb9da2ecd472690c08ecc9bb3280c9c1252e4a7942) Kq))))))))))))
theorem nrt6:BoxEight19.Tariff.Valid 15 4 ⟨11,2980,1640,2065,1250,0,0,16205,2141986114⟩:=
 ⟨nq1T,by decide,by decide,by decide⟩
theorem nA1Z:Window 2 15 8 65000000000000000 1 1979925 2541102 132178 161764 ⟨10000,37338194078,16345,34250703510,2141986114,16205⟩:=
 (buy nao7 (slim19 0x33b64cb089856f55004091a3d752d2c00852d44e7800c668cab54628dd32a25d80304b60d2923b665b4aaa6d989140569b5c4ce47877195) Kq)
theorem nrt7:BoxEight19.Tariff.Valid 15 4 ⟨11,2639,1612,2255,1239,0,0,16345,2160449410⟩:=
 ⟨nq1U,by decide,by decide,by decide⟩
theorem noG0:Done 2 15 8 65000000000000000 1979925 2541102 4:=
 ((begin_rate nrt6 nA1Y).step (m:=161764) Kq nrt7 nA1Z).done (by decide) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA10:Window 2 15 8 65000000000000000 0 2541103 3099534 0 0 ⟨10000,31069591414,13709,34249720000,0,0⟩:=
 (Window.joinL (k:=2610906) (buy nao7 (slim19 0x1b30de98529eb0ae383281efb88421a7938a53d419763240294f6462c1c7045d4b3a35202082b008500334a182fecaa20f257f90806273bbf6c8c7bd7b45c04f9493c7470fec135d34afc80) Kq) (Window.joinL (k:=2680710) (buy nao7 (slim19 0x615c3d6918e0c1efb2c244638259408adc855e8c3592010866ca2a803bfd1c90cac5fcde4b14d005fc31028f73d733d54c041c090f5e6329953bfd0afc80) Kq) (Window.joinL (k:=2820318) (buy nao7 (slim19 0x297313a46c4627007ea77f4bf86802a0088b77922804a72e7f1e23b50db77c50005e384691dd51e043338032148dd3f5092c144d24afc80) Kq) (buy nao7 (slim19 0x3031d9b0700da90762cce98438c2f8a00899824ec005ab3c3fb3943cc9e05984005ae0687a2f48fb07744021148a5de48ffcd50290afc80) Kq))))
theorem nrt8:BoxEight19.Tariff.Valid 15 4 ⟨11,2582,0,3709,0,0,0,13709,2160360000⟩:=
 ⟨nq1V,by decide,by decide,by decide⟩
theorem nwq3:Done 2 15 8 65000000000000000 (131995*15) 3099534 4:=
 (Done.join noG0 ((begin_rate nrt8 nA10).done (by decide) Kq))
theorem nA14:Window 2 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,37979048704,16000,34710800000,0,0⟩:=
 (buy nao7 (slim19 0x5ec73e38d07b4247772ac341ee196cb38a6228cd70520107843374001822b92eecedf606e721c001bc03b4bb916be66d6802fe868ed39ce9ccea8a87cc18) Kq)
theorem nwq6:Done 2 15 8 65000000000000000 (131995*15) 3099534 5:=
 ((begin_rate ndn5 nA14).done (by decide) Kq)
theorem nA17:Window 2 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,38241192704,16000,35171880000,0,0⟩:=
 (Window.joinL (k:=2541102) (buy nao7 (slim19 0x2299ac1049f2a155d60d8187e177ad200869e58ed8013c0238c57c8f9761b3030017b5ec68722850f499002f8c667ff7973c0ddd807cc18) Kq) (Window.joinL (k:=2820318) (buy nao7 (slim19 0x22df5c944e2e21c26e6950e4599c31a0086d2363880167ecb17635aac34549c3001969f1cad529fe7e180027c465b575e0144ea8a87cc18) Kq) (buy nao7 (slim19 0x18a5c47c40a770a511a60183ec8439fa1c8814ec1bcba6702053a2031e583f33a083812020732dc660015ede1661976b19f8cde3001af61fe85e09d620a980245c65be45e0144f273c7cc18) Kq)))
theorem nwq9:Done 2 15 8 65000000000000000 (131995*15) 3099534 6:=
 ((begin_rate ndn6 nA17).done (by decide) Kq)
theorem nA2a:Window 2 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,42100793968,16904,36224775544,0,0⟩:=
 (buy nao7 (slim19 0x28cbc4d850d16196a1c5306588623c200878b65e7801b8478e33634e43fa231c801eb451ee1323cb8c3b4033ec6a08a9ce9ccf273c7cc18) Kq)
theorem nwr2:Done 2 15 8 65000000000000000 (131995*15) 3099534 7:=
 ((begin_rate ncN9 nA2a).done (by decide) Kq)
theorem nA2d:Window 2 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,41577374142,16585,36316750558,0,0⟩:=
 (buy nao7 (slim19 0x28c38ef44e2e217f20aa5902efc80e200876f1ebd80198faf2aa91e6986945f8001c865a93b3bdd11e22403184695ed9ce9ccea8a87cc18) Kq)
theorem nwr5:Done 2 15 8 65000000000000000 (131995*15) 3099534 8:=
 ((begin_rate ncO0 nA2d).done (by decide) Kq)
theorem naz3:Info 3 15 8 65000000000000000 64947716663873539 64821732716 ⟨8,26,6,1,2,88344⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,324,5487091,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nlK6:Window 3 15 8 65000000000000000 0 1979925 2261886 0 0 ⟨10000,34491864192,15296,33612705240,0,0⟩:=
 buy naz3 (slim19 0x200f5b8e367c10c5e4994146e8845cf8ef06cf8014a5fa101b3e015baebc3411227b45a0209d98dc8000eb06e3b100e8de2d5f78801169590d6f7fad68f8001e9860f4f53fa34cc5187b2cd) Kq
theorem nlK7:Window 3 15 8 65000000000000000 0 2261887 2401494 0 0 ⟨10000,34491864192,15296,33612705240,0,0⟩:=
 buy naz3 (slim19 0x11676d371e044078bfd3f0cdd4033253b7c55c3014f802b2224e0083172cd0cdd402f6ddd88449c00f0efa801127013de32453d5d624cc20389dbade9800d8eaecf0786eb60d87448012b6cd6513d8c5aa23402578629f85d16fccdd407b2cd) Kq
theorem nlK8:Window 3 15 8 65000000000000000 0 2401495 2541102 0 0 ⟨10000,34491864192,15296,33612705240,0,0⟩:=
 buy naz3 (slim19 0x4c70df24851c8241be2923ea4010ffbf701d5ce07f8d35c8db3e03b8eb41065ca81babb4542efb00cc838e71588605dd6c2609c9a02ab7389846788134276741f5200895530d0db3e03c535ac05df601a04759c272680af52d760fa9004797a0105df601cbf21581f5200c6f35d407d481462c6227f928ec262088a1547ba800d74319602c9ebc8535f7001451ba56b323e5b921c029b8640ba6119bcd36987b2cd) Kq
theorem nlK9:Window 3 15 8 65000000000000000 0 2541103 2610906 0 0 ⟨10000,34491864192,15296,33612705240,0,0⟩:=
 buy naz3 (slim19 0x4e2426b887c8824eabf683fe5e1161cc171df3c082729d80dfa483cebf36467d581c4fa01a2fec60d14d8e115f70060113cc09fbe82bbf5ffc47e2a13bc09921ff2f08cce9af0dfa483de716185fd8c1aba513827efa0b4680d40ff97049db45605fd881d2afdc81ff2c0c671f4807fca160aac894ec0ee5202088a4e6321800e4ae08c7234b276f91888014ef6a043087c819b6c0271863b085e97a4d7a807b2cd) Kq
theorem nlL0:Window 3 15 8 65000000000000000 0 2610907 2680710 0 0 ⟨10000,34491864192,15296,33612705240,0,0⟩:=
 buy naz3 (slim19 0x1481e37323dac8a19a47f11a48c4f92bf0c8adda272c2fa8444b713477cf021940097c73e59081284aa950a481c2824b7843a3fbde120d2d6e1f4d388df4f6a8f5dc445c0487078a7622430ebc3b30510d2fa6a1d06708423a000e3a6040d7bfd06f8c41fcedcd836a2c0f98eb421abfa87a537a10d16fc3befd93c667121d5b013c321530e5f0a1c1878e07084dd30bf3983708c4d45d5601ae7962c2d87a0d25655316321866b84730ad0343222c7ac543ae1874c1b028fa10bec11e213eb505cee71b89acd02d3e48b44b1fc1602bcfc246c80ab32fb111a48853287a408896c285be8144204a1391e23e1fdef097af1ae0f5dc049682ee076608237cacec38e981122c7e61b5160843ae480d16f83fb0ae08642a41ea266902fce60eb67c6216c3d070e044c0ad0303607d57051f4019d0930026b340c4f180c1236405db383d0889682c7a07803fbdc150ed5bc1d98209f15e6a0da8b04ae4c090642a023260e602d87810712d58147d007bf99ec091b203b0aa1d03fbd81c3089a81b5140d82aa440b61e06824fd8048d90328366701b51018b3b5a8091b00c319a240246c1553d98603377526ba1f8a6841b3000e2ab9eeaf9ffe0fc8a9180164f74c440a927ca22c02c246522964ac50da8b07b2cd) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA1V:Window 3 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,34491864192,15296,33612705240,0,0⟩:=
 (Window.joinL (k:=2261886) nlK6 (Window.joinL (k:=2401494) nlK7 (Window.joinL (k:=2541102) nlK8 (Window.joinL (k:=2610906) nlK9 (Window.joinL (k:=2680710) nlL0 (Window.joinL (k:=2750514) (buy naz3 (slim19 0x5242acc49114e282cd8a446c58139c2fae228048990faba90cee84a9ef76082ed6245b12203fb1c11b3575d1ef66889c94828f09f842fbf96074c5e2089af60389e00fcab5721b6c887a84c088d45083b5a0044669e61cb8dc12318a40de262a517e2a86b42f568b801833b98c2c5876e18e8e19c2a7680bfa89381458c85c056e189bb282c1b80d44a4f6151a45602362c0a1377c810cee84ccf15587f63824819d0c3c27e114e14f81c4f0082dd2940d45083da63cb8631481cefd0342e0060d86cc04153b4064b309a09bb282e9b746046c58157118bc1fd8e09e7deee0e2780498c9cb063148221f8ef02a7680fdc0bb811b160767dcd00713c037cec8102a7681aa272080e2780cf0b5980389e1145662022c92225b2148a857611000efba05a555121f09db850019d87a408fc6e46ba4c0398868aff6e77f4deee47b2cd) Kq) (Window.joinL (k:=2820318) (buy naz3 (slim19 0x514576fc91bf2270f9e2c45f5512be47aa2185908fa5f9f10083844acfbd47a6d620c37d843a4c70f9843ae1bb11876769778d1e00381593e4631b81a7807a62ea390c72a89d15dca85d4af220a33c82b807cb44bc9c142de77222faa094de5d81008384427a6f87498c1f12d000347800e1da3f01751c065db7e70a33c82d992d7045f54144716741d26208fb29680ba8e03fc6bbd045f501cb3a5e01751c0d55aaf805d460632d7a8e9c80d24aa0c8a8d777d000fbb45c01c67a8fc1386a80211b91155b87767ab6005a84715376fed78e35d87b2cd) Kq) (Window.joinL (k:=2890122) (buy naz3 (slim19 0x139ef94823202887497018f0dc838ce7cd4645be16fcf92c2824c08da74070f0dc833a5a7085049811cc61281412600786ea3220ead3cc2038b2a7706801532134651bab7fa4bf34802b37addae23dba42c3806b7c789b68072b8f0dcc7e6d0) Kq) (Window.joinL (k:=2959926) (buy naz3 (slim19 0x20abf9e63a2500c69957715cde0441abfa0744a014841db81d128001be1096d0a57f242020a217774000f2dc6551ddd9097e292b001c159530d73ada9726c061306b97e7dd0f0da0ac6f851) Kq) (Window.joinL (k:=3029730) (buy naz3 (slim19 0x2010fd0e3902a0c2fbd4d1560f842d5e2c072054142a90101c814000cd15e36c4947a3a0209f0e71a800d74f56e5d274fd2e9abd0018497b92d6a700d177405e046669c7dd0f0d5ca068d3f) Kq) (buy naz3 (slim19 0x6a99d240bb7d81c65f3a02edf60018ec06edb83557020109d37e3f000e6aa9c3eca30a00ca25b001619a295b291a82c3fc05868625e17dd0f0d2ed864a55) Kq)))))))))))
theorem nrt4:BoxEight19.Tariff.Valid 15 3 ⟨12,4704,5296,0,0,0,0,15296,2145698770⟩:=
 ⟨nq1W,by decide,by decide,by decide⟩
theorem nA1W:Window 3 15 8 65000000000000000 1 1979925 3099534 132178 163280 ⟨10000,35017993572,15486,33788951100,2145698770,15296⟩:=
 (buy naz3 ⟨⟨501423,227778,1978381,629472,6421,25,⟨4696292185559301490679,11763446668003011619,2384192309846864148971⟩⟩,⟨3715485380612248434760002,346174000,[(151852,178262052)]⟩⟩ Kq)
theorem nwq1:Done 3 15 8 65000000000000000 (131995*15) 3099534 3:=
 (((begin_rate nrt4 nA1V).step (m:=163280) Kq ncN8 nA1W).done (by decide) Kq)
theorem nlM0:Window 3 15 8 65000000000000000 0 1979925 2541102 0 0 ⟨10000,34892075020,15370,33845468185,0,0⟩:=
 buy naz3 (slim19 0x50c6bce88ba9e2778538a4420f1346a42c21367096893b2902e38496ebdf47e09c23cc711c3d50d1170cbad1dce6887db05f0e7a30421803cc70698202151423680c0f9b54361a665879306910cc62c3ac3402462c961c7733662fb0a0dc673f716fe506a8abd58b122433713c405529218ceaf9628e090bf26fd91396405bed140095e202c23baa4478901528a7ce221070a1fdf6d102e384d5c72e87aa1824ddc10039e8c1187130c1b406084fe0f50cc6283ee468d05f6141da65f0c2c4880dee42f61470406854674095e2030a178b84420c169089801ea860a6aed7a0da0304c8af2905f61022f51ae028e081002d2c411082078712f006d010391c264028e081b6a48900da000d5f428c0368014a74c75fe0052bfd2148a539e6f000e48de253265451ef96ee0015de0fefa2d4b7b6e4802d2c65f617973c0d69b07cc18) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA11:Window 3 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,34892075020,15370,33845468185,0,0⟩:=
 (Window.joinL (k:=2541102) nlM0 (Window.joinL (k:=2610906) (buy naz3 (slim19 0x1485e7e323de40a1ba2a811a6404fa28ff08aeb0273407ee44520134b655421974097e64129082c04ab8b1f481cf024bf24e43fc401210fa1b1f50408e131c78f5f4045cf3ba878b30224a78903b36010d6abc71d09408440ec40e3bc040e646c06f9701fd610ca36a800f9c81d21ac2407a6ff120d18403bfdf638667b01d62008c321a00e628687187b4070a084a8bf4c037167ad45d5f01aee62702d8c00d28c87616344066d32668ad14032301aac54430187b5d0c28fe00bef5ce313ed405d0892b89adc02d4b3e244b27016092a68247000ab6642c11a6405341eb1088a40286887a0420b0139825ec1fe20097e11f30f5f40498103f8766c0238901e438ef01128e8241b5400846bddb0d18403fc906d8643401eae82ac2fd300ebc833216c60071108d80ad140361fe5c051fc019dc93f826b700c5516941238005de3bb1088a402c922c583fc40151af25c1d9b009f7753c0daa004b161d6064340233f03982d8c0107dd814147f007c6c6d0091c003b4693903fc401c4fb6301b5400d92d6e00b630068aac16048e0032c841501b54018d6dde0091c00c4369ec0247015a07de3ca3945ece21f8a6a47fc800e651d0011a1313fe57650016cd61abc227f236a0002c54660a86587f8daa047cc18) Kq) (Window.joinL (k:=2645808) (buy naz3 (slim19 0x4fc1b9e48e0542658335a442b81267c4c820aa288d1bc820f9f4c437ccb18774c22035dd2838cee0f56b61d1afbe0749432a0cc828373971f86092e1a1486742d7250c4638c1154d985c11e0689f1002af9684849d9c13f528aa2215c0936ee8d0f9f48439be578719dc1ec12bf83320a0dfb26e016b920654336b09f1002d8ea0d0442b8146484e01c676091c10900b5c904160ce20442b81dc3b78816b900df6373005ae408c983855160a6fee20c8a5a65a7800f2444944539ab4aa026f801dde19c16ec13ea91a4053806f6b37db5e0dd8d87cc18) Kq) (Window.joinL (k:=2680710) (buy naz3 (slim19 0x130f3543221e808b12bf10f823c3ed627246fa9a1c11b69031a0c0c5c4ff715b65055802a2894e2424325bbc3e08e0f0cda9418d0606156f27094e20266b7f7831a0c0f64e7980c68200046c9af9bd5f5d82058a5e12c300102f186090043caabd6578022cbc6055946f4f58ac0699074f2782a414df5387cc18) Kq) (Window.joinL (k:=2715612) (buy naz3 (slim19 0x1272e5c520fee87f39bb10e241c356f060c5e46015a179c825b5a085f46af0e2418312191784b6b4112bbc2812dac0006e9d71c85db652a038a7f5eed801185ec2b16f88b15547278023fa21d4edbe598a03006a907583181bad4e241c7cc18) Kq) (Window.joinL (k:=2750514) (buy naz3 (slim19 0x4abc7e3885bfc20356444395230d86801d17e2405795c3c098db421e0730c395220c67dc4e131b60451e84404c6d8038aa1dae600122e31551249abd40b52900253d60b3fe201cca54c06bb0761d2810b5ce54907cc18) Kq) (Window.joinL (k:=2820318) (buy naz3 (slim19 0x50ce5eb8914aa2618362c445f611e4a003200cb085e98330ef4dc3e5726906f1b01cdcd374334780d471c7a1780c860feee28aaee42be2f36c4ceb413a37f08222fb08bcfbb10ef4d83d785d18668f01aa74a4c2abb80b64546c1117d04d07a690668f0209b8e40222f80e493d9c088be000ee7293aa57cc612088aad8eb8001108bfd745e077fa7133180263a1fc2d768514e1fc06c5476ef0788c64e6c207cc18) Kq) (Window.joinL (k:=2890122) (buy naz3 (slim19 0x13344ba5225f38846b2ae8ebb18379aeca06234a1680f8de2748408ac2de70ebb1832a414904e908117de8ac13a420009a43dbdbd402902038aedad9680135d1edd21d22a86ca9f2802770634ac728608a404069e475bdd7f854cebb1c7b160) Kq) (Window.joinL (k:=2959926) (buy naz3 (slim19 0x81dbfdd0e718031560a2056a9010ed583e1ce30051abdc50738c0020a110384800ee73510b9a911fdca430001bc5502ac0f24f2ace8061306b97e7dd0f0d8a686f851) Kq) (Window.joinL (k:=3029730) (buy naz3 (slim19 0x1fd977843902a0c138f011560f841f8ff2872054136dd1a81c814000cd15e36c4947a3a0209e32567000d2f0fbc5dd6d9a2d08798018497b92d6a700d177405e046669c686d6cd5ca068d3f) Kq) (buy naz3 (slim19 0x6a99d240bb7d81c65f3a02edf60018ec06edb83557020109d37e3f000e6aa9c3eca30a00ca25b001619a295b291a82c3fc05868625e17dd0f0d2ed864a55) Kq)))))))))))
theorem nrt9:BoxEight19.Tariff.Valid 15 4 ⟨11,3126,1589,2263,759,0,0,15370,2123609835⟩:=
 ⟨nq1L,by decide,by decide,by decide⟩
theorem nA12:Window 3 15 8 65000000000000000 1 1979925 3099534 132178 164567 ⟨10000,36828359156,16118,34249720000,2123609835,15370⟩:=
 (buy naz3 (slim19 0x152e5aea2493bab6eaaaebce496c5d2086b6f2d72134b5d46008a3b07c180172b2395f5b34dc8324fe8030dc0ecfc2d112dc2c6a553888f1978c034db76477195) Kq)
theorem nru0:BoxEight19.Tariff.Valid 15 4 ⟨11,2503,1292,2528,1149,0,0,16118,2160360000⟩:=
 ⟨nq1M,by decide,by decide,by decide⟩
theorem nwq4:Done 3 15 8 65000000000000000 (131995*15) 3099534 4:=
 (((begin_rate nrt9 nA11).step (m:=164567) Kq nru0 nA12).done (by decide) Kq)
theorem nA15:Window 3 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,37979048704,16000,34710800000,0,0⟩:=
 (buy naz3 (slim19 0x2551da3a3e8b40e771fa7177438526b43007d168190c066c1f45a196cb38a6228cd7052020b6efce0801759e6d689e75037df636801bc03b4bb916be66d6802fe868ed39ce9ccea8a87cc18) Kq)
theorem nru1:BoxEight19.Tariff.Valid 15 5 ⟨10,3120,3599,1387,507,0,0,16000,2160360000⟩:=
 ⟨nq1N,by decide,by decide,by decide⟩
theorem nwq7:Done 3 15 8 65000000000000000 (131995*15) 3099534 5:=
 ((begin_rate nru1 nA15).done (by decide) Kq)
theorem nA18:Window 3 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,38241192704,16000,35171880000,0,0⟩:=
 (Window.joinL (k:=2541102) (buy naz3 (slim19 0x30a35a6449f2a1b84863f01db2eb112008b06075b001be579475f517e82c70740014ebc5060327d63f17801e28628e67973c0ddd807cc18) Kq) (buy naz3 (slim19 0x16d6383f26e0d8a77995391ac044c228b707f3ce22457306388ce0f3db3a118bda06ad049f8a9a682de2255c46b001335a0801c46707c46f330a9a682ffa9518388cc11bf35f80e232292a634546736f41aa058c5ecb0b001c00201f49994ee2c29858023202d032b98409ffa40266c6e1b97973c0fe7a0875c3) Kq))
theorem nru2:BoxEight19.Tariff.Valid 15 6 ⟨9,1762,3166,0,686,1462,0,16000,2160360000⟩:=
 ⟨nq1O,by decide,by decide,by decide⟩
theorem nwr0:Done 3 15 8 65000000000000000 (131995*15) 3099534 6:=
 ((begin_rate nru2 nA18).done (by decide) Kq)
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA2b:Window 3 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,42100793968,16904,36224775544,0,0⟩:=
 (buy naz3 (slim19 0x2587102e3e8b40e929699177438535476b07d1681992ede01f45a161ad1b7fe43384302020b7c07fc00158db4295264077afb5728017025d548833deb358002c986037a9ce9ccea8a87226d) (by decide+kernel))
theorem nwr3:Done 3 15 8 65000000000000000 (131995*15) 3099534 7:=
 ((begin_rate ncN9 nA2b).done Dp (by decide+kernel))
theorem nA2e:Window 3 15 8 65000000000000000 0 1979925 3099534 0 0 ⟨10000,41577374142,16585,36316750558,0,0⟩:=
 (buy naz3 (slim19 0x36818b8854d342190528109d5101a72008c7f310a002947210e0f3117c34d4ba801ef40ae649daa2e3b8002b24679cd9ce9ccfe7a07cc18) (by decide+kernel))
theorem nwr6:Done 3 15 8 65000000000000000 (131995*15) 3099534 8:=
 ((begin_rate ncO0 nA2e).done Dp (by decide+kernel))
theorem no3l:Low 0 15 8 65000000000000000 (131995*15) 3099534:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwp9
 · exact nwq2
 · exact nwq5
 · exact nwq8
 · exact nwr1
 · exact nwr4
theorem no3m:Low 2 15 8 65000000000000000 (131995*15) 3099534:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwq0
 · exact nwq3
 · exact nwq6
 · exact nwq9
 · exact nwr2
 · exact nwr5
theorem no3n:Low 3 15 8 65000000000000000 (131995*15) 3099534:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwq1
 · exact nwq4
 · exact nwq7
 · exact nwr0
 · exact nwr3
 · exact nwr6
theorem ngg2:naa5 15 8 65000:=
 by
 refine conclude (j:=3099534) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨6581,3824,6559,95,3113690,133441783133182⟩,⟨6173,3568,6160,89,3139920,102549112459671⟩,⟨4054,2366,4030,57,3184005,19556348880935⟩,⟨1098,649,1090,15,3295253,108197520380⟩,⟨819,510,821,11,3553053,38405191755⟩,⟨2220,1463,2295,31,3820102,2491809966080⟩,⟨2081,1429,2175,28,4100578,2206648062244⟩],by decide+kernel⟩
 exact⟨no3l,fun _=>no3m,fun _=>no3n⟩
end Aster71.Contact.BoxEight19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nq2E:Hexa18.Net 132178 13 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nq2F:Hexa18.Net 132178 12 2871 2541 1791 1006 0 0 16344 2160384893:=Hexa18.naa4 0xb4090472c1fe8790001c015794c047013be1040b361f42060cede02c01965f4003c2aef01400aeb14000014da004001e7c4000004e2014007884c00001fec00c004312c000014da00c003a7dc2c5014fd0080020110376c0dfe004000a6d000001236 Kq
theorem nq2G:Hexa18.Net 132178 11 3118 3250 1390 852 0 0 16344 2160360000:=Hexa18.naa4 0x5403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c Kq
theorem nq2H:Hexa18.Net 132178 10 1199 3021 0 618 1649 215 16552 2187810256:=Hexa18.naa4 0xc0085b64000009c40040025e5c000003e801400ae4280000157f004001f0f0000004e200c0048038007c135300c004632008b0135300c003c3903530135300400104f81e1c0671004000abf800001191 Kq
theorem nq2I:Hexa18.Net 132178 9 0 0 2355 1657 1211 0 16880 2231220479:=Hexa18.naa4 0xdc08c784045b0cb8507c04bc480071c780709c050efec48d4b39b00c004b3b0000013880040018474000006cd0040012594000009c4008001922019e41bdc004000a338000012a9 Kq
theorem nq2J:Hexa18.Net 132178 8 0 0 0 0 2927 1219 16585 2192175794:=Hexa18.naa4 0x1340b6add839092483004001ee78000004e2004001c9580000056600c00493e0000013880140051b240000327f008001ba10130c16de0040009c4000001388 Kq
theorem nq2K:Hexa18.Net 132178 13 4265 4475 630 0 0 0 15105 2130958440:=Hexa18.naa4 0x4003620400000271058044764000003b0101c0148f48000013f100c007d6f4000009c4040025982400003b01008004833001a40791004001d808000004e2058024edc0599c745e00c00461a404ec12b602400b1a08a2d0395d0040011b38209003a90040009f880000131f Kq
theorem nq2L:Hexa18.Net 132178 13 3905 4877 609 0 0 0 15486 2160385925:=Hexa18.naa4 0x400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nq2M:Hexa18.Net 132178 12 3640 2043 1627 1063 0 0 15796 2108929771:=Hexa18.naa4 0xd00a0218026248ba40b408a23a82624781c01400d450803500fcb010009844801840e56058030c0cc04ec5533004001d24c000004e200c00471c80000127d00c004393c0000138802400ab1688b903db900400105a81844065b0040009c4000001388 Kq
theorem nq2N:Hexa18.Net 132178 12 2627 1567 2278 1250 0 0 16345 2160449410:=Hexa18.naa4 0x54042c8bc0a64391c05403d9f7c17003e4a03402484bc0fa0280a020012f50806041e0a02c019ba4c09c42981004001e7c8000004e2008003034c00000cc500c0045afc000013e70040011d5404a008e6008001e2a02c0411cc0040009f3800001329 Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nq2O:Hexa18.Net 132178 12 3184 0 3408 0 0 0 13408 2127285771:=Hexa18.naa4 0x2c02553c000001a3001400f83c000000d180240197b4000001a300040028cf00000034601c00fe90000001a3000c005ec4000000d18004001ca10000004e200c0044cc00000138800c00377c000001a30004000d18000000d180040009c4000001388 (by decide+kernel)
theorem nq2P:Hexa18.Net 132178 12 2582 0 3709 0 0 0 13709 2160360000:=Hexa18.naa4 0x5804b6d080000358d05003ee7580000358d0480335df80000358d04002949480000358d03802026a80000358d0300180f100000358d004001d378000004e200c00468f80000138801800702500000358d01000358d00000358d0040009c4000001388 (by decide+kernel)
theorem nq2Q:Hexa18.Net 132178 13 4990 5010 0 0 0 0 15010 2123606657:=Hexa18.naa4 0x40035c000000027102c0222f4000001d5101c014bbd00000139200c007c998000009c4020012c56400001d5100400233f0001403e5004001d510000004e202c0125340279c3a8e0040016d780028067c02400aff509ce03a7a00400119701f6003e20040009c900000137e (by decide+kernel)
theorem nq2R:Hexa18.Net 132178 12 4051 1885 1562 940 0 0 15328 2083171850:=Hexa18.naa4 0xa407ce80c14e86cbc02401ab5ac04f01868034021349c040029bc06003ad98804e450ca0040022820000003e8004001c678000004e200c004aa340000112300c00429040000138800c0037008275015ed0080020f602c240c340040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem naj6:Info 0 16 8 65000000000000000 65000000000000000 64862983945 ⟨6,15,6,1,1,88261⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,200,3376672,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nlM3:Window 0 16 8 65000000000000000 0 2111920 2245872 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x47cb35247fda821ddbc1c3c2a90feafbc01c33f87738fcf8d2950378d41f061c5219bf2c022d1ff0bdbec2714aea056c31088966a82753e26843afe11a384f41e15407cedaed0d2950366301205a3fc17730128259aa0a057c180f0aa043c0cd305a3f81cacec581e1540c8f81ec07854143bbf0dd26922c43a08897b61d3000a601ec255026cc99e9e580123706252c255c8ffdc0239862de2975efccb0e07cc18) (by decide+kernel)
theorem nlN4:Window 0 16 8 65000000000000000 0 2245873 2278628 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x963a08690ded44a567b408587224c7f0d0420bc1232567c20aa00900583410270c473c3b4c7fc8e233ad2343f2ca116bc7e21f3a7089d11448f6f44442206d47a0aa21adb9883c4d810a53c5c1dcae0839cbed0eb77c4107df98744c62020a7ba396e60fdeb4651c5b507d6886f0dffb43dedc7b86e8e21e939de8368f40f1830961aebc0773471a0d47ec3ad3c1d468cfe1d069d7233b020e51b1a8197c3071008500c902437b9d12c6311a1b79a81230d100d8b3883180ca06accc8c8bd85c349ff9d45d53619ecbff02df1e0cc4c64d169d1064996938b2098318640f457952185ff0702b12d0bfe5c7e152d805e662dd0a68d02e6cad4451d6e16d32be22833b0b37fd0113bdf0583349789b1082b5347944c18a15467fa2255490a71aa61124e605200d2208f940283a1bac465a613b9f2102275709ab680e10ded04bcee5a084178252139bc409c2122d8bf61f96508e53ad40f6f40459dadb8789b02208b89c3adde10a159d41cb7308214db70dffb03f99add06d1e81f151990351fa0f2f15de19d810769fee90c902039e570e861a201c3e53942f6160dc57f8016f8f06b62fe00b2098344f3890562581977cd2029a340c64a77e1419d060717b109b1082ee200604aa9016c776a823e500b0fe72c113ab055e94b708417829ae36103f2c814367cc41e26c09cc4e0a0e5b904bf76ee06d1e824ccdff833b0011d2cb2c1868808a19a8e0b7c7042e0c9905625820644290283380fb19a9c12aa4079b8a58089d503b0cf1003f2c81cad3cd81cb700df1f7880cec006caf29c05be30350ca4202833819f4c8a8113a80cbc4cb0072dc0644ba0402df103189b7c0113a8188f4dd005be00c397a84016f81146493025e44d113a2f097c73e2000a0cfd884d85b0ccdb1428013e19c5c87b5b81abbc02dcc650c89cb4e8cc9787cc18) (by decide+kernel)
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nlN5:Window 0 16 8 65000000000000000 0 2278629 2295006 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x96c438310ffc04b29c8848795c2578ba7c4396c12ae485e21b15095019c090cba04a487a9885f4c2508139a42c641275f949214918933f23b10978449673e948453e249775ae41f5d123da60b20e0d8917c8a11063644885f1ec82b2e2426cf7041255120557492078a08fba145902f4847a4b73c8112023b6322c4054e11cd04612010608df77d70ffb2846c36bf47f710234595463f8471194b5f81fa8288c350a88fc70c45e232b47dd0222d4f0163eb3f115c636d1f3fe88a727690f92ec4500e8e87c2f2226453ee3de38112415661ed7b088b006b8f5ed0441fb1307a8e421f3af883d13010ebc3401e6f7086ed75f0f2ab0433e690078ed4218314303c42910b375a21e0738852b0970ef694425d32f8774c6211270a43b721107b23e91d9ef883687c20ec274417bfdd475ab820a1d62e3aa1a1042d6bd1d36c081a61338e8e58409ab854740a82031338e39d12100a857c1cce807fe389b0e5a383fb985187269a1fc09a103900b0fd238cd1c66487e2124b8e261c3ed8419870c8a1f4ff870383030f99e80f1bfe087c5ec1e0df2003df710706f27c1edf6000375fc0f619be81b95d07a9c3ea8dbde03d15cf1c6d86c1e6ebf7a368f40f294bb81b2d9078d9e050d89c43c34a03c6be5e1dfe283035bed0ef100271ac558771761d0d55a43b53614c6a44e1d8d88e234ee50eb8b0931a5d1875550870d21883a7234ec68a401d1cf2dc341de0e8065a619f4e073928f20ced683990f89c670301cac54e0334d60e481b11198ca871d03b30cb94c38afcf00656221c3bc040327cf0e0fcc87192468700dc798c852c37ce959863c121bcb23bc31ac70dd782b018bc306e4b79a8c511036ed6f04622041b5a90a830dc00d9f34ed1853f06c890c68c1cf0360c38d0607f41ae9fe68300b90d66ebe917ebb86ac6c520be8d4352b15a05ede61a7964642f3b10d2e9f0417837869045ee8bb4b43449e2f85d3d61a08d3f22e6aa0cf656e9171b4067421f10b80983368c3885b9c819983bd62d9a20cbe0afc16b300657fc0a8b4c78328794dc59fb81927ad662cc9b0c85c3e6164ac863bd8910b185c31a6799c585aa18b7176c2bf930c4d790d15e28861fb3370ae43c30c560a856b9c18468b3c2b28c0c15331c157a5060390520ab0202fe438d85518c17d5f7a42a5840bdce9791512105e76b950a7c002f0324e05377e17656dfe2987d0ba4a4d114a9d85cb49570a47e42e22025c51d6e16f4dd1828b750b6c5c8c1441985af254c0a13c42d40f408503601684564e27e6e0b34195813d96059303cb09dfa82c5fd7844e9501613c872271660afbd29f137120576e2b209ab8c2b7ecf944cf4215a344ea2645f0ac391121308e855abfdf09776c2a9db9e84b5321532ba88257570a8b4c1d12a0a853e9fac09435029bcb94449b2414c23ab424a500a530c741238705227dcf090f3028dbab64481141451b44c23d480a1acdd611d0385065ea308db1427fab3244670613e138bc2304109e28c061167f84ea3de108a6f42719ae4844cf61370b6ea2233909aa4fbe10ffc04ce1fe58872d82639415c432e81301e1fe21632097393c01097804b31c52883eb825637edc418d8129711fc2092a093e389d102f484987337080a9c248e5a483feca122c922a1fc230908fe010fc70847ddab007d67c23b9bcfc3e4ba11c25f721ef1c08d3eeb70f5ed0463582b87a26022e5d2903caac115877581e214089f057b0ef690448e90e876e40221286883b09c10eef0421d50d086a4d900e8e5842e9306073a24214006843968e1085c0c01c8050835c2570e261841453cb870604206e50d037c80101d006a1bafe08016faf0dbde03fa315b06d1e81f9d6568362700fb4a75a1adf607cd51c40d55a03e029d8069dc81ecd7600348620f4ccea61a0ef079975370ced683c643a20669ac1dfe763c32e520ee5705a193e70765d7380c85283ac7d6286358c1d309b78314440e7ea772186e0073285620c1cf0392ddf98601701c63de202fa340e187076179d806ff7e2a0bb4b037966ab85cd541b9878502e0260db2e8ce16cd106ccd06f0b4c7836019270599341ace68902c6160d4e102c15fc9069a7c450ae438346fd570565181a05ef1c2ac080cea071e152c20668922d0a7c0032e13e58530f8193f1250291f80c86d164145ba063714520a13c031565b384fcdc187a1a50277ea0c2493a4138b30606155209ab882fcf4a384c8bc17b717a425dda0bc356d812bab05d59dbd0943502e4cad70494a016f65cbc243cc0b6344fe11ea405a5b7dd08db102ccebc584608016380730229bc0b046dce1119c05767abd0872d82b56330042c64157c76ec20fae0aa70238104950547f0d4080a9829e369b03f84414c3da681f59e0a4b21aa0f78e051a354307a26028773e283c428140ea2ec1db9009f0f1140ea8604ed5799073a202712329839008135d14981c1800998afb60dd7f04c1783106d1e825b54fe035bec12afb6e41a772094287cc0d0770496ad080669a824614d28327cc1206e92018d6208eec5540c370046d1d03060170231768d82f3b011634e3417354089da1f40b6680444e60605993021d89ac02bf9010c5726015946084f78fa0a961041e36be0530f820a660b028b74102df51413f360804961c09c5903f9363a04c8b81f81fcb8257540f9daa9c1252807bd65a808f5203d61bb20460801e6d3108223380f154c1410b18077a46840824a03b517c503f8401d699f101ef1c0e95cec80f10a073bb53607543039669950390081c790ce01bafc0e200ea80d6fa0702217e0683b037a49db0327c81b9d8ff0186e00db518700bcec06ce128c05b340360fc7c02bf901ad905f8152c00d55dc380a2dc06a000cc04e2c034abdc30257501a2d8d0011ea40d03675c088ce067871d6041250337cfc701ef18199cfa700ea840cbea17c06ebe0657d79e0341d03286b780186e019292fc00b6680c8874a4054b0063ea37c02716031cc461011ea018d3ad70082480c6198e803aa0062d2d1201a0e0315078800b668189dc56804e2c0c4aab74020920623bcd600d070311539a004e281888550001a0c0c440e94006820f209f4b35e783415aa709734df68009f69281fed14558df5cb8014cd01a179beafa4be40351c669d79dfd30cc9787cc18) (by decide+kernel)
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nlN6:Window 0 16 8 65000000000000000 0 2295007 2303195 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x25495d964416d1284645b21cee09320db890c92c490f505085574244725204232a12034e6620dcc88f185f1905020470b2c40818ee23452072404e7118252e31feab08b10bac0fd714450776947dc682243542a3e6a41101742f1ef898870a0200f5e084304394c79fe22141c56c3c8611080b4f21e068083044aa8ee4fc41017fac7635c20407a043aa1e100018281d14687effad50e6bf03eff5660726d61f3f787e38bdb0f7fa1301c22507afc45e0df2e43cfdcbc46ea501e3ec84036d980eff53de1b303876fa33d8d79d83afcf02c6adca1d3e694034f540e7f348a1a3e2072f99b40d00cc38fcd628671441c3e760e331110dff482f194c086efaa538c87c036fd9308634be1b3ef134312ce0d7f94811859f06afd8110c0eb434ff3f505f8381a3fe7662f48b0d0020141767d867026560b95a83301f7485bbb2194167542d6480c80f2891675c063099178b1c9c3105dbdc57f2c184382142b8050c0214c11583a85f134f48aa3902f0b137c542a617464ba6299c20b8391251491905b1ff570a2a842d11cb44506201649db9227b7f0b056fce139f70572fea489b1782b1a38a04c99a154e4dae25d3c0a87c79f12ad585343a7589386c29249b0848d141453c33423ef90a0aa5c711bb404f5bbe108bf6027313ea44508e135a63fe220b6098e1f2c10c9284b78dda08465425407f5c414081262604c2027309124d210fd710479bdaf07cd482352cd103d782116bf2f61e43008974e9d0ee4f843c5bad87543c2168b12c39afc107764641c5ed081d49d10df2e03ff7bfc06db301f82d5f035e760f850e8c1a7aa07a46e4b0d00c83c335c70662201da21058321f00e95623c18967072cf7d30c0eb0387acbf85e9141bc76d9c2e56a0da8ee6816b2406b7325e0b1c9834d074705700819f445782a8e40cc06a1214ce106437f6a0a2a80313795684f6fc182a537c26c5e0bdcc1f212e9e05d25d650938682db467c847df0166bd98822fd80aff2b2e1105b056471c10846502a4c74f8404e414bbcee01f3520a293ca40f21804fa969707543827070bf038bd8131e1eb81b6cc095d104a0d3d50495ec5f06622023edd718312cc1197eab017a44089d6c720b5920437ef50057008210d8be8299c0103016c813dbe07edf0460974f03e28d36047df01e7691b0220b40eef4854101380753351e0790c03983298038bd81c3d45d81a7a80de0253c0c4b206d2c55205ac9035bbd630299c01a793ef812e9c0d0eb8d80882c0672bac203c8603303dba01a7a81942d8300b5900c86fa9c04ba60638e30801e430318794100b59018aee26803c840c527b5000f2000068e00b6855f8f6a4809627d5c000a222e3863644da0cab69801b54797b6da44db823c068ac714549ed528cdadc7cc18) (by decide+kernel)
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nlN7:Window 0 16 8 65000000000000000 0 2303196 2311384 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x127bd30a21bed0919599a109ad847a66e6082b24234119364046e115786ac1f9a50887451f8f889843165f447a20420f95fd03bfde1033d3131d75d07f580f50e76583e88f44c718e41eb30a7a37b4e0f10db261b51507641fcd0d641839fecdd868fc41c6e6f4c336be0deecd2d192cd06d33a900c51d83578c2b0606a41a2c02342f22e0ccde7cd170850642f3250b3f9830f7f8e057d8417ec62ce2ad9e0bae81d314e3d05b378d40a2d582c7e0d304f46415b072c42690e0a9116d512bf505250f6f891b18280d545046b441379831c2247f09766082109ad84981d840808dc23a95ac83e2261149738a1dfef085f6b530e765840d39ad06f69c1f576bb8359060f2358c619b5f074df3840c51d83855eec05e45c1b206ba42cfe60d0c394a156cf0644d7cd0a2d58302323d04d21c17137aec246c60b0ccea01123f0549248c0808d8286a1aa83bfdc134be1341bda6093502280cdaf046425a805e4582181cd902ad9c0ffc76841348607a27e8c0891f03a7198c03bfd81c09965819b5c0d8064f00ab660688ba5e0448f032e891c019b5818f8c0800891c0c59aecc022460008c9b44dd3942de21f89627d5c000a3a79f5f37b1d5de7998001b5eee97d3dbb19ed68068ac715879ed528cdadc7cc18) (by decide+kernel)
theorem nlN8:Window 0 16 8 65000000000000000 0 2311385 2327762 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x12a26cf42205b892c594a10bdbc483c01d883c4e238aae0440cdf117bb6a61fdcb88990fec0fa93c43a24c507b20e213e21c23c7bf105599cf1db3b8806173b8e94bc3f0b3dfc727ce1ef2fb2e3829f0f30397e1b8ab877382008d803c3a7777f869d8e1ca990c633d7f0e0bc4321961b86e169410c6bbc35e7d2106134e1a6256fe2f85f0ce878db1738b864fef0e0b573c315d73b45890e181dee3e2b33f0bc6aeb1150fb85bf42e90a42bc2cd9fba84fece15dd394226e1f0aa6e1e412e6b852fa8f9092e3c285fc1904748e13a18278228ff0989c8f110bdb84a186410819bc23f246283ea4e116cbcac1e3df08707a010e94b8415764a07053c1f96fcc43600e0f41f87219ebf075caf8b0c6bb838c735f85f0bc1b56c5e82d5ce0d2643881599f06514c7f0a42b830824f684dc3c1740d92424b8e0b2265201147f055365580819b828b7dee03c7bc1370ac901c14e0946629e0cf5f046c56f405f0b821bf83c02b33c10197cc01370e07b0240208a3f03ad851c03c7b81c3a029019ebc0d974dfc0acce0693a16e0451f0333c432019eb8192154d008a3c0c6d9bac0228e000c60106559d5b56a1f8976179a800a869c6d6ff731956444a001c347a6fe53dd3175f006974722549fad20cf5e07d6b2) (by decide+kernel)
theorem nlN9:Window 0 16 8 65000000000000000 0 2327763 2344140 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x49eebd4486f522416c1fe41d54119b26ce2017f88957f060fa2a442ebc3c879ca82095fa483b3ff0fdb207f1ccd487b5b2ec8dfd503bef2e486c9fe1d18a0b834aa90e1cfffa1982a06d6ecf28c57fc34fb78685f75219a033922e1540c618e271637f85f9a0b40ab2a82e14da08524a8162efc16277ff0aaa1d5f12ed5051e8dbd890d50274236c8451fe12c8fe7c20eaa08f8fe480fa2a0447145f0767fc209052c037f540f75bb9e1a5540752b2b70c57f8375df6a85c2a81a18f3bc2acaa0c44e53613bff05c0c3a4090d502b0d072841d5414166d2c1d9fe095aedc40d2aa045a205b05c2a820661ad8277fc0f1b6bb8107540714401606955035883860277f819a045580d2a80c79d928034aa00034c5f28c8d0c0221489760a51000a8cd1873d1b4597cec84801c0342201812cf965e80697471cea9fad20cf5e07cc09) (by decide+kernel)
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nlO0:Window 0 16 8 65000000000000000 0 2344141 2376896 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x49ed6a3486f522416144c41d54119acdc82017f8895515d0fa2a442ea4cdc79ca8209539be3b3ff0fdabd8c1ccd487b580090dfd503bed8b346c9fe1d17c8d634aa90e1c90ac1982a06d6b3820c57fc34f99da85f752199f3e122e1540c610f101637f85f95ed60ab2a82e12b720524a8162ddfe4277ff0aa9897b12ed5051e40aa090d50273fb308451fe12c7add820eaa08f84de90fa2a0446b7c80767fc208d476437f540f7420aa1a5540751d97c0c57f83756c4a85c2a81a1520dc2acaa0c42db8413bff05bfaccb090d502b03af9041d54141167b41d9fe095839460d2aa0458aac305c2a8205981b0277fc0f14a30c1075407109d8406955035695360277f8199012580d2a80c717f70034aa000ca2586c19e8ea2a148975e0ed000a8a7799f30e85dcc2e77001c2ec3101beb2aa21b406974721cd9ed528cf5e07cc18) Kq
theorem nlO1:Window 0 16 8 65000000000000000 0 2376897 2409653 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x4936c814859d4232ed69e4022810e15dd81ebb30815cabb8eb2943dd84ab0703c61d81c8e0357210e0c1bdd1963006abe00c0c0678328fa1c05adb817e1613c2ac1b0b3e2da3140ac85464468895a5c276fd71c457ac125953de20114087efac90eb2903e9aac206ae401ca94d6c3019e0d0979561560d05e3be05095a582a484bc84022812dc48641ab9008630b2e0ab0603bdb5030402281b1653581560c0ca4a914055820000c952ac6915738a0c898215c1800ac98a508cf201f9fd0d2001c6131241722c1f96f8069ec720779f0378d06e87c17e) Kq
theorem nlM4:Window 0 16 8 65000000000000000 0 2409654 2442409 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x488773ac8450e223135203e443100fddc41d2ff8783e1258d9eec38019f6c652ec19f40c742eb320bf4d8ac1567705789b2709baa827be66a0460cc11e160021f22107f58ad00d9ee837fe0e885d6641847bdbc26eaa0a60ea5e0f910046306c205d6601db807c81f2200d060e4007c880003bf3cc1f4e3634a088995c9ab800b4ec0949176040ceabc0801d5858b216dd7e5f7ac06ac8730209f0378d22487cc18) Kq
theorem nlM5:Window 0 16 8 65000000000000000 0 2442410 2475165 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x12513c96216ce08a28fd28fbac440e61cdc75f8c1e5d1db6370db0e245a3e198f8068d8c2f0bcc14304c213c568341619014e2752f0a07fb3811b220483123307dd6020203234370da0e1e947417982061e772009d4b829cfd0f03eeb011a62c28179820775687207dd60343069901f7580889aef37e800b9c35abd9042ff62cf10801e2c70632fc50f0100806b58737059e2b40d457c7cc18) Kq
theorem nlM6:Window 0 16 8 65000000000000000 0 2475166 2507921 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x11d7e6df2089288228f368ec9fc3acefcb46a7b21a488e882f5320b97879d14b4605075fe488df9822305cb43b27e0e27305417a9905ad57e608df98235a7b682f5300ddbe5580bd4c000855576fb78880320589b6d62c000c012e26c5a4df1b60de6801e3516791be53c78d080688c72a239e2b40d4f487c17e) Kq
theorem nlM7:Window 0 16 8 65000000000000000 0 2507922 2573433 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x4a02e9c08720622e332e83f96c1062f9631dcea87aa7a898de8f8391ece0c675501a76b4142fb110c302a6f15dbd05933c9b89ef8c287b063c4789a12334fa81fcb6081833230de8f838dfb8805f620189e111427be20a7e781e0fe5b046acfbe05f6201dbfe3b01fcb40cf40c8007f2c0005d35a3db5c8c79a0889c922c2000bb362e814b92e8795e2f801e97f4d304f62dc2d0406914729d99ad020d69b07b160) Kq
theorem nlM8:Window 0 16 8 65000000000000000 0 2573434 2638945 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x11f9192220c9b88317cb18ee7543b38e7b06b4e61a76b4142fb110bab1da914dd7850f60c788f134226187c03b9d40e37ee2017d8805b17a6c08f13023567df02fb100dc746b00bec4001d30bb6c92b628f20589c922c2000c1763184ea98203853fc001ef323e9aea3f0cbd1806914733809ad020d69b07b160) Kq
theorem nlM9:Window 0 16 8 65000000000000000 0 2638946 2704458 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x129107c021e4d087671278f68003d2870146eece1b5253f4314cd0c0ad1ee15919853828ac093e68236eed943da000ea1fe6218a6605d82069093e682419b2b0314cc0df670a40c532000060cc9b27bd68ba058a1d36ba800d2db2d98c531869f1c03002199d7f9cb64d4c68080689c73b5999b1c8ddd807b160) Kq
theorem nlN0:Window 0 16 8 65000000000000000 0 2704459 2769970 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x11becfb6205a687a50e028ddd9c33666b345c70014e0a2b024f9a0814c5830ddd982ec1034849f340fc89fc8127cc001d3d8c111f803bda038a1d36ba800de1f53721f3566020bea8021fa1cf656cdfa4b5880689c744f599b1c8ddd807b160) Kq
theorem nlN1:Window 0 16 8 65000000000000000 0 2769971 2835482 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x71251b18cddf82af7997c4d33c0ed32d7a19bbf04542815066ef80208cb5f3280087327b94707e49d3f0b60012b74575dc8c7dff04c05aa06376d8051b0c0ffc6828b) Kq
theorem nlN2:Window 0 16 8 65000000000000000 0 2835483 2900994 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x71233c80cddf82af65db84d33c0ed2478c19bbf04536060066ef80208cc2c308008508a86c5b0a8340a2158012762ac993baf1d42b005790622b28051b0c0ffc66c3c) Kq
theorem nlN3:Window 0 16 8 65000000000000000 0 2900995 3032018 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 buy naj6 (slim19 0x107fe0de1e208071ab3858ce95c2fb9d7d45613c135b25d2226e507784a910ce9582aeb110844dc80e3a175011372000b829725bc741a4a0389695de580096a1d179689bd140ec7f001741303128faa0a68a405cac6729d831fb8ce9406a50e) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA3i:Window 0 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,37064902080,15486,35949337025,0,0⟩:=
 (Window.joinL (k:=2245872) nlM3 (Window.joinL (k:=2278628) nlN4 (Window.joinL (k:=2295006) nlN5 (Window.joinL (k:=2303195) nlN6 (Window.joinL (k:=2311384) nlN7 (Window.joinL (k:=2327762) nlN8 (Window.joinL (k:=2344140) nlN9 (Window.joinL (k:=2376896) nlO0 (Window.joinL (k:=2409653) nlO1 (Window.joinL (k:=2442409) nlM4 (Window.joinL (k:=2475165) nlM5 (Window.joinL (k:=2507921) nlM6 (Window.joinL (k:=2573433) nlM7 (Window.joinL (k:=2638945) nlM8 (Window.joinL (k:=2704458) nlM9 (Window.joinL (k:=2769970) nlN0 (Window.joinL (k:=2835482) nlN1 (Window.joinL (k:=2900994) nlN2 (Window.joinL (k:=3032018) nlN3 (buy naj6 (slim19 0x1fdec7f83a2580c14217a15ce104253e988744b012f9dcbc1d12c0001d2fcaa290328220209eda478000b8814ff545586d15de0080190785d312c8e048a3805b48653d47dd0f0da0ac66c88) Kq))))))))))))))))))))
theorem nrA2:BoxEight19.Tariff.Valid 16 3 ⟨13,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq2E,by decide,by decide,by decide⟩
theorem nwu6:Done 0 16 8 65000000000000000 (131995*16) 3163042 3:=
 ((begin_rate nrA2 nA3i).done (by decide) Kq)
theorem nlO2:Window 0 16 8 65000000000000000 0 2111920 2245872 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0xf67aafd1b16b06a892e08b9c042cec03c84d656124b25f41ef5607118bb60b9c0028093ae83deac0da9427c0f7aa0f60478923537f9c7a0388bf39730007f0bc28a467a6b34c755800c134c9a1e11755776401a7058c5a8af730b9be871868) Kq
theorem nlP2:Window 0 16 8 65000000000000000 0 2245873 2278628 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x497e7de8832722354954e3ef4110f4f9481e2a4881fd5eb8e6d443e298ba86e2b21daa3e64347610e1fe18818eb486b5557b8bcdc432d5f328592f21800b14229f810b4b409013ac4854b1ba3092e4427850138443321258b8381f7a0087799df0e6d403e17f47068ec01c3a5ee82f3700cc8b47214fc005c6251c092e4029707c503ef40127a1a2c1a3b00836447a0a7e003a91acc03ef401a7c3aa814fc00c5ad0d8053f013c50d5be94f942a520c898a7dd5000a625a3d18abca5e08f138012dd4ef80a77b0c78f802564635609979a8cc9787cc18) Kq
theorem nlP3:Window 0 16 8 65000000000000000 0 2278629 2295006 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x948ddad10deb44980549485862245cd55e420b411fcc49e20a9c08e58f501026f04665d1887fc7e22cf9d163f2c3113624761f3a308823f648f6f28434b64cc7a09c21425ec23c4d1106f89f91dcaa881ef02c8eb7604030ec90744b81fb52c16396e00fa8ecbb1c5b187bba3ee0dff9c3d167b1c6e8d41e27f44a368ee0ee255a51aeb9075856798d47d439fc22e468cf21c9ac0a233afc0e1bbc63197c006f50c4f0c901036e1c2c46310e1b0dba1e30d0b0d566fe1180c7069308290bd84833d6ea4c5d52c198ad5c42df190c952a1e169ce8632782f8b208030d31a3c57948180952182b1280bd4943c152d585d248908a68bc2dd2602851d641689640e283360b14dbaf13bdd057288d509b0f42ad574a84c182150b6d9a255440a5627e1124e4051356a808f93027dd10884659e138febaa227530998bb8010deb04b4cf6688416824ea74a4409bc1217685a1f96108dcedd30f6f2845721f50789a021ff02c83add810a2c4d01cb70082327890dff983fa8d6e06d1dc1f1cdd60351f40f33107219d7e076c0d0d0c901039f62e4861a141c46fa5c2f6120dc9e89e16f8c06b873e90b20803461f960562501981623c29a2e0c699d501419b0609a19009b0f02ef70a684aa8816d24e2023e4c0b157e3a113a9056176f908416829c607083f2c01442c9581e26809d2af980e5b804c2bfc506d1d824e8264033afc11e0d9001868408a8e5d20b7c60431d25905625020837988283340fc1bdd812aa207a3e112089d403b51d4803f2c01cd0d7481cb700e0444dc0cebe06d45fa005be303559e850283301a1c6178113a80cd081d8072dc064f01b802df1031dd1a20113a818b96b0005be00c4eaa30016f8089b1078966289a78a2f0961b2f9800a08c9bb98aeb5394ffd9001779b50bfb24391ba1404b286b2399ed400cc9607cc18) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nlP4:Window 0 16 8 65000000000000000 0 2295007 2303195 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x25495cb04416d128463e821cee09320d7e10c92c490f4e7885574244724344232a12034def20dcc88f185b5905020470b2a60818ee23451f80404e7118252681feab08b10b6e8fd714450774a47dc68224353303e6a4110173b11ef8988709fe08f5e084304375079fe22141c46a3c8611080b4701e068083044690ee4fc41017d9c7635c204078fa3aa1e100017a21d14687effa918e6bf03eff5440726d61f3f776a38bdb0f7fa0a61c22507afc4180df2e43cfdc9946ea501e3ec72436d980eff534f1b303876fa2f58d79d83afcede46adca1d3e681a34f540e7f33f61a3e2072f99698d00cc38fcd3d0671441c3e74de331110dff4796194c086efaa068c87c036fd9098634be1b3eeffa312ce0d7f93e21859f06afd7c10c0eb434ff3cc85f8381a3fe61e2f48b0d001f6f1767d867026028b95a83301f4a85bbb2194166002d6480c80f1dd1675c063098c10b1c9c3105d92057f2c184380b22b8050c02140e1583a85f1349a0aa3902f0b10a0542a617464a36299c20b83906a1491905b1fef88a2a842d11c84c506201649da1027b7f0b056f0b139f70572fe4209b1782b1a35804c99a154e4c1a25d3c0a87c6d212ad585343a0e09386c292497c448d141453c18c23ef90a0aa4f011bb404f5bb7408bf6027313b344508e135a6240220b6098e1e4a10c9284b78d6788465425407bbc4140812625e762027309124c330fd710479bd3687cd482352c9403d782116bf1041e43008974da10ee4f843c5b2e07543c2168ad2039afc107762561c5ed081d48c70df2e03ff7b7506db301f82d1a435e760f850c5c1a7aa07a46d2f0d00c83c335370662201da20bc4321f00e955fe818967072cf6a40c0eb0387ac2585e9141bc768b42e56a0da8ebea16b2406b731190b1c9834d06a205700819f4403c2a8e40cc0676614ce106437e0e0a2a8031378a584f6fc182a4dd826c5e0bdcbf1212e9e05d25bed0938682db45bc847df0166bd36c22fd80aff28101105b056470290846502a4c67f8404e414bbc83c1f3520a2939400f21804fa94dd0754382706fdd038bd8131e17841b6cc095d0c9c0d3d50495ea7d06622023edc7b0312cc1197e2d017a44089d686a0b5920437ed41057008210d7b18299c010300e3013dbe07edebe20974f03e28af7047df01e767f58220b40eef3ef410138075330560790c03983027038bd81c3d31f81a7a80de01b1c0c4b206d2c02a05ac9035bbac40299c01a7929a812e9c0d0eae080882c0672b54603c8603303af401a7a81942c1c00b5900c86ef4804ba60638dd5401e430318766200b59018aecb6003c840c526fc000f2000055d01779d157fba4809627d23000a222add9bce1b113375d001b54f5631f32abce834068b0714619ed400cdadc7cc18) (by decide+kernel)
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nlP5:Window 0 16 8 65000000000000000 0 2303196 2311384 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x127bd29621bed0919595f909ad847a66c8082b24234118444046e115786301f9a5088744e08f889843165d447a20420f95ecc3bfde1033d28e1d75d07f580b20e76583e88f228718e41eb3096237b4e0f10da981b51507641f848d641839fecb8868fc41c6e6e20336be0deecc93192cd06d33a418c51d83578c030606a41a2c00ec2f22e0ccde725170850642f2cf0b3f9830f7f62057d8417ec61662ad9e0bae811b14e3d05b378758a2d582c7e0a2c4f46415b071382690e0a91160912bf505250f06891b18280d50f446b44137981622247f09765f9e109ad84981d0e8808dc23a957003e226114971961dfef085f6a510e765840d392786f69c1f576764359060f23568819b5f074df25b0c51d83855e5185e45c1b2066a02cfe60d0c36ae156cf0644d6710a2d58302318784d21c171374fc246c60b0ccb861123f054922ec0808d8286a0d083bfdc134bda0c1bda60934fe680cdaf046423b005e4582181bcf82ad9c0ffc6dcc1348607a279f80891f03a7172703bfd81c09825019b5c0d805a800ab660688b4f80448f032e8654019b5818f8a9c00891c0c59a3480224600079a53a0779132221f89627d23000a3a76a29c0a68271284b001b5f73521fb3f2ecfa8068b0715959ed400cdadc7cc18) (by decide+kernel)
theorem nlP6:Window 0 16 8 65000000000000000 0 2311385 2327762 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x12a26cf42205b892c594a10bdbc483c01d883c4e238aae0440cdf117bb6a61fdcb88990fec0fa93c43a24c507b20e213e21c23c7bf105599cf1db3b8806173b8e94bc3f0b3dfc727ce1ef2fb2e3829f0f30397e1b8ab877382008d803c3a7777f869d8e1ca990c633d7f0e0bc4321961b86e169410c6bbc35e7d2106134e1a6256fe2f85f0ce878db1738b864fef0e0b573c315d73b45890e181dee3e2b33f0bc6aeb1150fb85bf42e90a42bc2cd9fba84fece15dd394226e1f0aa6e1e412e6b852fa8f9092e3c285fc1904748e13a18278228ff0989c8f110bdb84a186410819bc23f246283ea4e116cbcac1e3df08707a010e94b8415764a07053c1f96fcc43600e0f41f87219ebf075caf8b0c6bb838c735f85f0bc1b56c5e82d5ce0d2643881599f06514c7f0a42b830824f684dc3c1740d92424b8e0b2265201147f055365580819b828b7dee03c7bc1370ac901c14e0946629e0cf5f046c56f405f0b821bf83c02b33c10197cc01370e07b0240208a3f03ad851c03c7b81c3a029019ebc0d974dfc0acce0693a16e0451f0333c432019eb8192154d008a3c0c6d9bac0228e00127613c287e75c521f8976179a800a869c6d6ff731956444a001c31ee1743dd9ee214006960722119fad20cf5e07d6b2) (by decide+kernel)
theorem nlP7:Window 0 16 8 65000000000000000 0 2327763 2344140 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x49eebd4486f522416c1fe41d54119b26ce2017f88957f060fa2a442ebc3c879ca82095fa483b3ff0fdb207f1ccd487b5b2ec8dfd503bef2e486c9fe1d18a0b834aa90e1cfffa1982a06d6ecf28c57fc34fb78685f75219a033922e1540c618e271637f85f9a0b40ab2a82e14da08524a8162efc16277ff0aaa1d5f12ed5051e8dbd890d50274236c8451fe12c8fe7c20eaa08f8fe480fa2a0447145f0767fc209052c037f540f75bb9e1a5540752b2b70c57f8375df6a85c2a81a18f3bc2acaa0c44e53613bff05c0c3a4090d502b0d072841d5414166d2c1d9fe095aedc40d2aa045a205b05c2a820661ad8277fc0f1b6bb8107540714401606955035883860277f819a045580d2a80c79d928034aa00095c170fb91bce4a1489760a51000a8cd1873d1b4597cec84801c00b86a42abefa91c80696071ca79fad20cf5e07cc09) (by decide+kernel)
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nlP8:Window 0 16 8 65000000000000000 0 2344141 2376896 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x49ecfe8886f522415dd2641d54119ab1842017f889542de8fa2a442e9d5d879ca82094fca03b3ff0fda9e241ccd487b56fe28dfd503bed06346c9fe1d17845634aa90e1c6d5b1982a06d6a1490c57fc34f9070c5f752199ef0342e1540c60e6c11637f85f949f28ab2a82e1209b4524a8162d85ca277ff0aa95a9a12ed5051e283c890d50273ee708451fe12c7433220eaa08f8160b0fa2a04469a768767fc208c50a837f540f739e981a554075194c00c57f837547e085c2a81a13eb582acaa0c4236a013bff05bf54b3090d502b00bc6041d54140fd2041d9fe09575eda0d2aa0458350005c2a8205589c0277fc0f12805410754070f78c2069550355f9ca0277f8198afb180d2a80c6edfd0034aa000509b92c2b279baa148975d3c8000a78da306085ef0d52d01001be5e0a752aa44f1b0c06960719be9ed528cf5e07c17e) Kq
theorem nlP9:Window 0 16 8 65000000000000000 0 2376897 2409653 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x125820f7217a808d0b98d1011d843abfa1c7b33820698d383aec10f7edcd91c1f38764a3dd0d64343850508465c661abe9aee303580cab0f4216c3f05fbb66d0ab6902d120ea4505941524e968257ef09e177d61168a8498e3530808ec220eba243aec00faf49e61ac86072e3b490c0d60344210e055b48179b7ad0257ee0a978fa81011d04b9752106b218219c93f02ada40efdbd241011c06c88bbc055b4032a7be80156d00c898782f6800aebf1cb59dbbec3d3745001cd00e052913f9fe51006a4c7298d9f0378d0e647cc18) Kq
theorem nlO3:Window 0 16 8 65000000000000000 0 2409654 2442409 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x481baf7c8388a21fe83943de5f0ff81d7c1d03c8778cd610d8a4c37af765c6495a19ce2ab42e6c70be3819d154708570bcc909abec2785df5845a2a11c85bb21ef2f07eaa4e10d8a4837b3c4e05cd8c18290aa426afa0a54cae00f797045e855d05cd881d9f62781ef2c0cfe0d9c07bca00079107c481d4df9a08898782f6800b2224bb14764461e667a801cfd3951af6de60e17806a4c72e6f9f0378d0e647cc18) Kq
theorem nlO4:Window 0 16 8 65000000000000000 0 2442410 2475165 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x1242e1182152d089bc9e40fae8040b329b4759cc1e4540f236e2c0e193974197b9068862148bc2e03025fdb0563fc160782ee273440a00039f11a45047f7ad187d74020067a8c36e2c0e132f5c1785c061977f409cd1029ad12203eba011971f4c1785c076ed18207d74034008bc01f5d00889a74e6c000b818724bf016110da611801dfa3ee8961dd9ddcc806b6c737089d5c54d3b207cbbc) Kq
theorem nlO5:Window 0 16 8 65000000000000000 0 2475166 2507921 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x11bc522e2057e8815ee010eb3983a73278469d9e1a1f38a82f0b80b8519121495084ff3fc488d22821f7cf983ace60e0ed7281785c05a2e86608d2282311e0f82f0b80dba86240bc2e0003c58dd62fa5eeca0589a7cda4000bc0141460233c8e24ef5001dafbd15f0055cfdacc068187245b9bb4e4d3b207bbd6) Kq
theorem nlO6:Window 0 16 8 65000000000000000 0 2507922 2573433 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x4b4d1be089928242ec8f04208e115bb8541fa44085024e28f22083f948574738f81e5492a6370760e6fcdec1a23806dadf050c61a833f0af8c5d8c818865bec2c05e0b8ae06114a2c0569b35a89a1482873caa84789a12cf6e8c2104708b407240f220840125f086e0ec1d4c5a103186a0d4e64ec1602f05ffc36209a1482af3a5c84208c131711801b83a0872e40e0b01703bf0bd80420881af276f01602c0c8227040580a00118d0a9c72bf131a0c89c8c581800b572c50d43e8a6bcc893801e1f581bf9221ca63f0068a871d6c98b674d69b07a295) Kq
theorem nlO7:Window 0 16 8 65000000000000000 0 2573434 2638945 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x47df52888326e20c32a683b9d50eccaf561ad39869ccffe8bec442ea49e405375e1438fab223c4d0895b4940ee75038c5b3385f62016b58aac23c4c08caf20c0bec4036add4102fb100589c8a5d6000bc2a268a1ed0bf2ec60e801dc1129f77631af02b0068a8713ce98b674d69b07886c) Kq
theorem nlO8:Window 0 16 8 65000000000000000 0 2638946 2704458 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x417e625c778c41dda5316365700d7bf3131873f86062e228ade342a7c55244c136126a7114209aa07d09cb70d95c033a5ff6856f1814a2f52c209aa07f92b3a0ade3031682bd02b7880588eb30d0000808eada2edcca95a026c80148f1ce1439b347770405cc866a65886494c39e06d336) Kq
theorem nlO9:Window 0 16 8 65000000000000000 0 2704459 2769970 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x3e98ff94721d21af7e62630e7f0b5560ac1460a049a9c450826a81c85115c30e7e0a517a96104d5037cf8470413500388eb30d00008766cfa2e11a3f71d30d0014d250042d92991ecac05cc8672eb886494c39e06d336) Kq
theorem nlP0:Window 0 16 8 65000000000000000 0 2769971 2835482 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x713e2c88cddf82b0825184d33c0edf3b1019bbf045e9f35066ef80208cc780b0008d62139b18adff1a10ac8013fce068fdeeb3ce13405b8c6657d85bb84c0ffc6bc22) Kq
theorem nlP1:Window 0 16 8 65000000000000000 0 2835483 2900994 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 buy naj6 (slim19 0x7c4a3d68e26702f293d1854e6a103ca7341c4ce04b3d3610713380209aafc6a800be117beff5e56c4d62a1801a42e6da426887830d405fe86aaac84ae54d43ec6f64a) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA3r:Window 0 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,39496266496,16344,36410378716,0,0⟩:=
 (Window.joinL (k:=2245872) nlO2 (Window.joinL (k:=2278628) nlP2 (Window.joinL (k:=2295006) nlP3 (Window.joinL (k:=2303195) nlP4 (Window.joinL (k:=2311384) nlP5 (Window.joinL (k:=2327762) nlP6 (Window.joinL (k:=2344140) nlP7 (Window.joinL (k:=2376896) nlP8 (Window.joinL (k:=2409653) nlP9 (Window.joinL (k:=2442409) nlO3 (Window.joinL (k:=2475165) nlO4 (Window.joinL (k:=2507921) nlO5 (Window.joinL (k:=2573433) nlO6 (Window.joinL (k:=2638945) nlO7 (Window.joinL (k:=2704458) nlO8 (Window.joinL (k:=2769970) nlO9 (Window.joinL (k:=2835482) nlP0 (Window.joinL (k:=2900994) nlP1 (Window.joinL (k:=3032018) (buy naj6 (slim19 0x107f18921e208071a3f138ce95c2fb580685613c135876b0226e507768b270ce9582ad766b044dc80e2af46c113720001ff09b1fbd3832a038968f1bf0009640aecffc1d408bf0b580173f3893fc09c07383805cc86724f8146e4ce9406a400) Kq) (buy naj6 (slim19 0x7eae06d0e70603006c83456a24107f4dd41ce0c04bc5e940738300209dccb09800bcde702b1758f581111c801a4d611e88421add7a805cc86835c7f8becd893c6a400) Kq))))))))))))))))))))
theorem ndo2:BoxEight19.Tariff.Valid 16 4 ⟨12,2871,2541,1791,1006,0,0,16344,2160384893⟩:=
 ⟨nq2F,by decide,by decide,by decide⟩
theorem nwu9:Done 0 16 8 65000000000000000 (131995*16) 3163042 4:=
 ((begin_rate ndo2 nA3r).done Dp Kq)
theorem nA3y:Window 0 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,40911581952,16344,36871160000,0,0⟩:=
 (buy naj6 (slim19 0x14f10491251cb890a29248fe7bc3ce009506a08e18b8c13a2a69f098221710fe7b8355b71d854d3c114ffb801534e25bc5bbf65262742f2038be6f9db8014d59b685151469afb4d7801cd60bac631b1dd92cc02100650029ce9ccfe7a07cc18) Kq)
theorem ncO1:BoxEight19.Tariff.Valid 16 5 ⟨11,3118,3250,1390,852,0,0,16344,2160360000⟩:=
 ⟨nq2G,by decide,by decide,by decide⟩
theorem nwv2:Done 0 16 8 65000000000000000 (131995*16) 3163042 5:=
 ((begin_rate ncO1 nA3y).done Dp Kq)
theorem nA3B:Window 0 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,41914555648,16552,37606742560,0,0⟩:=
 (Window.joinL (k:=2638945) (buy naj6 (slim19 0x71ee6f48c53341e75e128314cc1b856d35c4e8b48b6a010a72298680135acae453dccd63a1b6c00151bd303c0a48af16b401d24629369ce9ccddd807cc18) Kq) (Window.joinL (k:=2769970) (buy naj6 (slim19 0x2190ed883c6fc0cb3cb7216a9e845bd88a878df8146d0a881e37e1284ecc25a1c916412020a6eb5bf001086a4ea2afa0557199d8801b5d193706e55137990039f06a04a99a664e2a147cc18) Kq) (Window.joinL (k:=2835482) (buy naj6 (slim19 0x87a76d08f6d603383a4cc5c90411c5deda1edac053045fd07b6b0020a8b4b3e801170273c1bdbc0577e4210026999783be5bd3a96dc06c987725099a664e766c7cc18) Kq) (Window.joinL (k:=2900994) (buy naj6 (slim19 0x1f4f0fc0390320be2012b1561284180037872064130444c81c81800051554c0936f4a220209bdcc5f000c2ab7ea1c280ec820805801ab45d98d97cc3a561805fe86ac2988c5f8d5ca06f851) Kq) (Window.joinL (k:=3032018) (buy naj6 (slim19 0x1113c4e91f2db875a71d98d5cbc3166c7b45914e1409a06c23a1f07bc0b040d5cb82c75ce684743c0ec1d97411d0e000d4258ab9a168d4a0389bdb024000acf5f6069956a09d016a001aacea7901e26755a8005fe86ac3a88c5f8d5ca06e06f) Kq) (buy naj6 (slim19 0x1ed93748383fc0bb251791517e8404e04e0707f8127b68001c1fe000f01003a2c9ba49a02099b6ff8800a8be78a2077102f7943980175363df4a550e47da8059a864c847dd0f0d2ed866c88) Kq))))))
theorem ncO2:BoxEight19.Tariff.Valid 16 6 ⟨10,1199,3021,0,618,1649,215,16552,2187810256⟩:=
 ⟨nq2H,by decide,by decide,by decide⟩
theorem nwv5:Done 0 16 8 65000000000000000 (131995*16) 3163042 6:=
 ((begin_rate ncO2 nA3B).done Dp Kq)
theorem nA3E:Window 0 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,44231159296,16880,38431064311,0,0⟩:=
 (buy naj6 (slim19 0x22e1f4023e8bc0d380bc41774684800c2c87d17814f4c22c1f45e145843761a897b4372020ad5269a80105b532475cfc299f5b37801835793bce1df1d33480318461d999ce9ccea8a87226d) Kq)
theorem ncO3:BoxEight19.Tariff.Valid 16 7 ⟨9,0,0,2355,1657,1211,0,16880,2231220479⟩:=
 ⟨nq2I,by decide,by decide,by decide⟩
theorem nwv8:Done 0 16 8 65000000000000000 (131995*16) 3163042 7:=
 ((begin_rate ncO3 nA3E).done Dp Kq)
theorem nA3H:Window 0 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,43769546272,16585,38508926352,0,0⟩:=
 (buy naj6 (slim19 0x30fd308454d3e23733102aa410c87ea008bd8f711802337afd01f9fb62d6fa30801e1f33b68c3bfce26140259c664c09ce9ccfe7a07cc18) Kq)
theorem ncO4:BoxEight19.Tariff.Valid 16 8 ⟨8,0,0,0,0,2927,1219,16585,2192175794⟩:=
 ⟨nq2J,by decide,by decide,by decide⟩
theorem nww1:Done 0 16 8 65000000000000000 (131995*16) 3163042 8:=
 ((begin_rate ncO4 nA3H).done Dp Kq)
theorem nao8:Info 2 16 8 65000000000000000 65000000000000000 64862983945 ⟨8,30,11,2,2,88273⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,218,3683642,180400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA3j:Window 2 16 8 65000000000000000 0 2111920 2638945 0 0 ⟨10000,35959514400,15105,35566779720,0,0⟩:=
 (Window.joinL (k:=2376896) (buy nao8 (slim19 0xf47b82d2d25086cc0d001359042fb8646080fc2149b0ac43398108be48141359083a9611b86730418e499c419cc26a6282247a112c2b7a03887d766f0039832fdbabcad6083f3828065ce0a04f81cf3c103003818982f05b776d35904beb90) Kq) (Window.joinL (k:=2507921) (buy nao8 (slim19 0xf0d8a672dc0586fa5e7f94cbcc3375da0c95bb617907e9a428c10ab5f5ff1d1d484d3f5df0c7a44228170b8532f20f4679662146106b7fd6a0c7a482f693e28428c4163c6edc10a324e430b10a7e8e0e0a2058813bf98002d54b771e00457319bdae8054fd167ad5cf75cf020040448fac36125312b768afc80) Kq) (Window.joinL (k:=2573433) (buy nao8 (slim19 0xe7efb322c34b866a91d912f2042cbeb3fc7e4d6132361ac328570801c02412f208357a8aa8650ac181d51a41942a43a7e49b91ef9d50b2038815cbdd002fc1c253986e95ca84787005d86b12e8afdcb79ddc04cb092e4c6cf5352f204afc80) Kq) (buy nao8 (slim19 0xeb061c02d250867e5b1c1359042d34e62080fc21349c9ce33981080a215013590836b83c486730418af847019cc243b17e6f17bd89b18a038833588b80328888bc849389a02008e0063dfe85c047e5b4a6b8052109499570835935904afc80) Kq))))
theorem ndo0:BoxEight19.Tariff.Valid 16 3 ⟨13,4265,4475,630,0,0,0,15105,2130958440⟩:=
 ⟨nq2K,by decide,by decide,by decide⟩
theorem nA3k:Window 2 16 8 65000000000000000 1 2111920 2638945 132178 164649 ⟨10000,37064902080,15486,35949337025,2130958440,15105⟩:=
 (buy nao8 (slim19 0x33a5fd4886a8e5aad7170adaa7ed1dc008521458c800b8c12aeaf4346aafa795002928f5c7a6c47aeb22e6689c88f8b69b5c4c9fd471cac) Kq)
theorem nbN5:BoxEight19.Tariff.Valid 16 3 ⟨13,3905,4877,609,0,0,0,15486,2160385925⟩:=
 ⟨nq2L,by decide,by decide,by decide⟩
theorem nA3l:Window 2 16 8 65000000000000000 0 2638946 3163042 0 0 ⟨10000,35959514400,15105,35566779720,0,0⟩:=
 (Window.joinL (k:=2704458) (buy nao8 (slim19 0x1b64713e533ed0af852651f3798429ccde8a67dc1a89f2b0299f63dad8bb90358347eea02083a79c00035f75e4c4affb5b450e310069e651eead6ed076718057289641f740a49382bcafc80) Kq) (Window.joinL (k:=2769970) (buy nao8 (slim19 0x1b49b43a54e6d0ad8afb31fd688435d85a0a9cdc1b5f4ad42a73630e82a87765fee3ac202083c2b45003884e4e416a439d0c8c170076e68dfb222023ce188067e49ae377a3b753e618afc80) Kq) (Window.joinL (k:=2900994) (buy nao8 (slim19 0x41973fd8ce10a1f2f3ccc60f8d0ec9e39a2d74a86fe5a3c15366c34c0e85c9d94618c92e2448ba90b9a0db321558856874a00f26e4282655c46d17e12897814307c7088345771536683e355df0917541c44e05c3c9ba0d2f5336183e3063d9d6f0917582fdc1668307c4175206980c1f25545590ef9c3c8b3f208889a34718037ebab8fc4555e22a51a3806f48e81275c7e78988c04d049523d6633c14747cafc80) Kq) (Window.joinL (k:=3032018) (buy nao8 (slim19 0x1d240ecc5a5250b9830ca21ded8458a1000b4a4c1a8af5902d2925147a31d11c37f27420208c9cdde8042ca3c899ae6fbe75f19d007f21a63afbe8377f794056089874e69897552b48afc80) Kq) (buy nao8 (slim19 0x6828638946a9c20b3d6dc51aa6444a76a12ba892f8b201093ced6c0059d54ab3aeb4e6669ebae80a95c1ec8061c26ccfa406c8c9fc716989756f7ecafc80) Kq)))))
theorem nA3m:Window 2 16 8 65000000000000000 1 2638946 3163042 132178 164649 ⟨10000,37064902080,15486,35949337025,2130958440,15105⟩:=
 (buy nao8 (slim19 0x350848209062eef418dcbb8304061e400856e6753800d9a3715511ecaa5caaea0032f61956a8ac57de24a868e48dc2e6161fcd893c6f851) Kq)
theorem nwu7:Done 2 16 8 65000000000000000 (131995*16) 3163042 3:=
 (Done.join (((begin_rate ndo0 nA3j).step (m:=164649) Kq nbN5 nA3k).done Dp Kq) (((begin_rate ndo0 nA3l).step (m:=164649) Kq nbN5 nA3m).done Dp Kq))
theorem nlQ0:Window 2 16 8 65000000000000000 0 2111920 2376896 0 0 ⟨10000,37833489024,15796,35792917252,0,0⟩:=
 buy nao8 (slim19 0x1a63df164e2b90aa79b691d505841aa6f709c5741948a9782715e3f8241898a80513cda0207e33be4002dddc32ae729c02fc3e0d005505a72399bd6ff3d5c04adc912f36ec54d25238afc80) Kq
theorem nlQ1:Window 2 16 8 65000000000000000 0 2376897 2442409 0 0 ⟨10000,37833489024,15796,35792917252,0,0⟩:=
 buy nao8 (slim19 0xe1958702babf8639a63f12b76c2b4453447cc6a126afa8a31e9107d98ee312b7683747b53063d24192f222818f4a34650be0b7159d8b6a0387e0e7cf002e0619215d69409384d6e005f9b45d0c9e01f8cbbc05d009592278bdbd2b768afc80) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA3s:Window 2 16 8 65000000000000000 0 2111920 2638945 0 0 ⟨10000,37833489024,15796,35792917252,0,0⟩:=
 (Window.joinL (k:=2376896) nlQ0 (Window.joinL (k:=2442409) nlQ1 (Window.joinL (k:=2475165) (buy nao8 (slim19 0x3d98d918bff6a1dc797e45c2470e6197612c26c86efd206151db43577c844a13fe19b91fd64cc910c5b89e72479185ed77771146d42d6b44d88288e15b696b43d6db0a5c71071ccb684ef34d30d6ffc2585887863d2211cb28b82e123086b5011151db83f978d50999241df410ac451b60e4e80f61eb6d06df78c90d6ff834f9d2885c244199d9aec2664a0c71b1a60f5b7061463d105c2482fd5f4301eb6c17b1e08c07ada3b75e34a644d97d8ba0c87f4681b002bec8d621aa671b328450805cf3ec08656341488440521c936e67156c92b768afc80) Kq) (Window.joinL (k:=2507921) (buy nao8 (slim19 0xf6e689631217879c9941182ce43c101ca4be48a1d9dc5345d9510e99c0ee2e02d87325583169d9c38be7414b1ce61bf52eb25757f0dc596372ae4486c8514c950e54356ee31ca55421a4db2a2511ad0cf2009627c5b865e9bdb137f0c3221eca498d9e18a797664addb0c1f25ef24a7285f5499a11efc42ed841048c5fa170333e644a070b4d39d821889858c767f10607c2b92d3107fe5615611d003e6350a7c84321e6a0852449bf0ed1342852f988736b213c205de3826309ad6bdf1b4b784bcfbdf8d41ec251a95d066f0a122893ca31e9108eceb32182ce846315f38bb2a4228046105a76610f5563e2babf0855ff0f150e584190b9b8a235c203beca44dfc20fd976aa256ed07cb602411efc83d5795d88940c1e2e11b04181e0eda3e2a1f31b074fcf930ed138399d06e8704c41c6293843507a0dfdcdda18f4906e674b60bb2a8367ad1505757c1ae6a298288d60d4ad77012b770692af1c089408340c14983e63419c7c3141c1320cc80a7c0c7a50657c9d7057578326a52f8256ec19123a780f98e0c7b3c8a063d306387f740256e831a9c1300c7a418cf2e9c031ea2a7ac7415db88f4b921f87d1d048002b8d8e8d84ad40dce9aea8064fb40921f3bea1fd70064f097e1b7c9e6d2b768afc80) Kq) (Window.joinL (k:=2540677) (buy nao8 (slim19 0x39ceb39cbf1321b6614aa59eaf0cfe8ad22a261862b084313ab642ec330ac921da161eb298437030a7265861ee8b84ed6a460e0cb42526bf4865286118074c02cf570840011d13ab683e56513886e041d8aa1403832e0e13ae08167ab06c2ac7d086e08347ac5102cf5419c6cfd80b3d600a27f1785c488bd1208879a4418802e100c2d4df781bef77da007bc93e8ced71bf68d500945ca2ec5840ac92f78cafc80) Kq) (Window.joinL (k:=2573433) (buy nao8 (slim19 0xd8142aa2c4198600ad7892f78c2a5d3b807e726128f173a32943081f1feb12f788398b21c8652841a5c9054194a20027fe4bc54a463f3a03879974f5002eeeb938a5bb69ea704da80798b13b46ff8d550e3c0945ca19e9840ac92f78cad6db) Kq) (Window.joinL (k:=2606189) (buy nao8 (slim19 0xdbc74602d2508619c2629359042b024f1880fc212d030383398108376a971359083a13bc00673041a8c702819cc2007f305ab6556ff22a0387bb7d38003227b71edd2faf461d7e90082a6a42562d16c44a70096dca45b383562135904afc80) Kq) (buy nao8 (slim19 0x199a898c528cd0a7938ba1ef4d843827f70a519c1bdba7502946600b20fa7700be03a820207bb7d380034195ad58d1c1695e516800836905532e4338be910096dca4ca183562135904afc80) Kq))))))))
theorem nrA3:BoxEight19.Tariff.Valid 16 4 ⟨12,3640,2043,1627,1063,0,0,15796,2108929771⟩:=
 ⟨nq2M,by decide,by decide,by decide⟩
theorem nA3t:Window 2 16 8 65000000000000000 1 2111920 2638945 132178 164623 ⟨10000,39498905632,16345,36411152920,2108929771,15796⟩:=
 (buy nao8 (slim19 0xcc50980212eb6f06d6286a0b115980011f7820e774d756fe008518e861000ae71a43a8b501f1a0af40022779fbafa109f118c2061e07fc2f69b5c4c71806f928) Kq)
theorem nrA4:BoxEight19.Tariff.Valid 16 4 ⟨12,2627,1567,2278,1250,0,0,16345,2160449410⟩:=
 ⟨nq2N,by decide,by decide,by decide⟩
theorem nA3u:Window 2 16 8 65000000000000000 0 2638946 3163042 0 0 ⟨10000,31929428992,13408,36013189252,0,0⟩:=
 (Window.joinL (k:=2704458) (buy nao8 (slim19 0x1b6488fe533ed0af853851f3798429c1d70a67dc1a645da0299f63edd771e9a4544981a02083a82a38035e7a957f86da963ee28d006953d6d291fa2f72820055fc95f9a7281f1382bcafc80) Kq) (Window.joinL (k:=2769970) (buy nao8 (slim19 0x283507386a20a5481bbc08daca9e90200887e8b350046e8b3098ee53aad79d4600655485b03a840b3407c0460492871652bc13e618afc80) Kq) (Window.joinL (k:=2900994) (buy nao8 (slim19 0x29edf7c46d17e7125cebe16784a20aa0088cce7bb804e0b578842c587c046e220060dee7753bbc8500d28033a48e95e4edf254747cafc80) Kq) (buy nao8 (slim19 0x322f6cb074b5e9cd93fbe8a8d2e91220089fdccbc8068ef103ecb82a188f775e0063a11c3a98e54459974022fc8b16448ffcd5e214afc80) Kq))))
theorem nrA5:BoxEight19.Tariff.Valid 16 4 ⟨12,3184,0,3408,0,0,0,13408,2127285771⟩:=
 ⟨nq2O,by decide,by decide,by decide⟩
theorem nA3v:Window 2 16 8 65000000000000000 1 2638946 3163042 132178 169033 ⟨10000,32881619616,13709,36410080000,2127285771,13408⟩:=
 (buy nao8 (slim19 0xd4212082418baa1d96f1053626161a01313f94a2648c872e008575cbdd800da22f72c2734b246d1420030a2c63eab7191dc1de663f08a39e6161fcd893c6f851) Kq)
theorem nrA6:BoxEight19.Tariff.Valid 16 4 ⟨12,2582,0,3709,0,0,0,13709,2160360000⟩:=
 ⟨nq2P,by decide,by decide,by decide⟩
theorem nwv0:Done 2 16 8 65000000000000000 (131995*16) 3163042 4:=
 (Done.join (((begin_rate nrA3 nA3s).step (m:=164623) Kq nrA4 nA3t).done (by decide) Kq) (((begin_rate nrA5 nA3u).step (m:=169033) Kq nrA6 nA3v).done (by decide) Kq))
theorem nA3z:Window 2 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,40911581952,16344,36871160000,0,0⟩:=
 (Window.joinL (k:=2638945) (buy nao8 (slim19 0x24a493b0515f61dae6a2d295040ea52008721c2d5801c40654e843ffb646c59080229db7df32dfa7c08d8036b0706247973c0f41e0875c3) Kq) (Window.joinL (k:=2900994) (buy nao8 (slim19 0x1f39744c4e2e215f304a6616fdc7ff200866df3688015058e197b319261cb590001cdcb7f4cade74120c4037886a0fe5e0144ea8a87cc18) Kq) (Window.joinL (k:=3032018) (buy nao8 (slim19 0x49a237a8d783417256ccc35e0e187e21fc183b7351ba01066245658013686fd69301f06c70c81801eef904e3ea758cb798035906a2b348c2b4f273c7cc18) Kq) (buy nao8 (slim19 0x40887c50bb7dc17cfdf542edf6001389566ad6adaea2010593cf66800b444dd1c9f9b032d5b0d001750d72ecef564223600599864c3c7dd0f0d2ed866c88) Kq))))
theorem nwv3:Done 2 16 8 65000000000000000 (131995*16) 3163042 5:=
 ((begin_rate ncO1 nA3z).done (by decide) Kq)
theorem nlQ3:Window 2 16 8 65000000000000000 0 2111920 2638945 0 0 ⟨10000,41914555648,16552,37606742560,0,0⟩:=
 buy nao8 (slim19 0x1e47fbbc49f2a0e03303d069b1327ca00862849cd00121597ae4374afe5c8757001b77de8b420826f6bd4044c06be5b7973c0ddd807cc18) Kq
theorem nlQ4:Window 2 16 8 65000000000000000 0 2638946 2769970 0 0 ⟨10000,41914555648,16552,37606742560,0,0⟩:=
 buy nao8 (slim19 0x13e768f03c6f507f8f6d016a9b8306c1d5078dec129d7ac41e37a1287f5db714805843a0205fa654b800e96f598583f2cd65f32a801b5ba0e6e1562e74508039e86a02b4e062ce2a147cc18) Kq
theorem nlQ5:Window 2 16 8 65000000000000000 0 2769971 2835482 0 0 ⟨10000,41914555648,16552,37606742560,0,0⟩:=
 buy nao8 (slim19 0x4250ce10cd74c16f479c4335d2001d54636a63a4f96a0105c143b8001062aaf989b6de81d38f50026737ef050b6c31e78806c30770ac5ca424e72387cc18) Kq
theorem nlQ6:Window 2 16 8 65000000000000000 0 2835483 2900994 0 0 ⟨10000,41914555648,16552,37606742560,0,0⟩:=
 buy nao8 (slim19 0x42dc5a30d034c170259e0340d2000e126be12e7641120105d5c78b8010c0fd1aa20e1340a11e700270454dc622eb2bab680695c75b485b66b4ea3b87b160) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA3C:Window 2 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,41914555648,16552,37606742560,0,0⟩:=
 (Window.joinL (k:=2638945) nlQ3 (Window.joinL (k:=2769970) nlQ4 (Window.joinL (k:=2835482) nlQ5 (Window.joinL (k:=2900994) nlQ6 (Window.joinL (k:=3032018) (buy nao8 (slim19 0x2c7c2020942a6146fe1ea43591095fa7691e4e7844bdca60d78341f5c83805e4960e4087d02868b0676692c10d6482ef0aec06bc1c1574be842868a09f59af80d78304be40b5035e08058603399a80103b4fda2439c5355c20b802c27b775906fc29eb1c06cf8791dd5ad58cf273c7cc18) Kq) (buy nao8 (slim19 0x10f0c46831c4b06306b230c71280105dc7b9d800e38318a574af179d725a801e27e4b471796963ecc05fe86bdda7dd0f0dff546e06f) Kq))))))
theorem nwv6:Done 2 16 8 65000000000000000 (131995*16) 3163042 6:=
 ((begin_rate ncO2 nA3C).done (by decide) Kq)
theorem nA3F:Window 2 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,44231159296,16880,38431064311,0,0⟩:=
 (buy nao8 (slim19 0x3a07d8049ad221bdc76fe48db70d5bb1b22226d86654b418feffc30ecd8c07664a175bc85a36a490b2318d8190b6854db6cc8b624c285e74b851f6e133151ea246db091fdd2e0feff8457779f06d49421202a102d8920fdbeb1c1236d07a401b906d4983b6e6c40246dc1d3b2a00091b617ea51c11c79accfda08878b5d568017885a371f69c1030533900212e5220fc41148f270039f06c03c9ce9ccf5e487cc18) Kq)
theorem nwv9:Done 2 16 8 65000000000000000 (131995*16) 3163042 7:=
 ((begin_rate ncO3 nA3F).done (by decide) Kq)
theorem nA3I:Window 2 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,43769546272,16585,38508926352,0,0⟩:=
 (buy nao8 (slim19 0x2c8c3f684e2e2162cef3143c92c72ea0087d465b78019d4a6ed7e6f118a4287080172d3d0d234050303ec02c98607729ce9ccea8a87226d) Kq)
theorem nww2:Done 2 16 8 65000000000000000 (131995*16) 3163042 8:=
 ((begin_rate ncO4 nA3I).done (by decide) Kq)
theorem nay3:Info 3 16 8 65000000000000000 64943273176172788 64806257121 ⟨8,28,6,1,2,88377⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,373,6303120,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA3n:Window 3 16 8 65000000000000000 0 2111920 2638945 0 0 ⟨10000,35683892800,15010,35471206541,0,0⟩:=
 (Window.joinL (k:=2376896) (buy nay3 (slim19 0x191b64062aff80b803c4b138b685397fbf48cb88259844763e8ae10b325f21b5cc074dbf860bba0c3217bc344e2da14e815121f457086960540bba08337ef9583e8ac12b4dd5c0fa2a4c3702a08e92e2c412058d9b52560031a7d4943a5ffb9b5963200473ece412de4e7e5528030bc8be5d81057119714afc80) Kq) (Window.joinL (k:=2507921) (buy nay3 (slim19 0x6ccbfd70bb220336ec4c458100183bee5a294780b60560c93438055169cb48f1a02795de06420c0125098a41e458086b60c00dc2803d765040631201bca9fbc2c0800c6e584413438057ca8a2084180261d7408370a0103559501604006b805db0841802b5c5e702c080116769500b0205ce4b0fb7b032cd3aa088e57615d80380c1fdc18a79130875c1004d14ca36c36fb85178002da88bc4b76e9e529364afc80) Kq) (buy nay3 (slim19 0x73c8618cc82ce3893455e61a581ba132c92f9a48d7c64939730e86941992cb4a563350159057e1c18ffb73f2ab868c2bb63314bff85ebcac20a11de2e0de8164e1e0165ec87025d688adb54af124f08543a60888d96628cd2c70445a413bea55820f4a898b63bd8fde1849bbfbac7a0ee238e9ca83a968111fb8d91c12c883c21168d6d283f43badc668761e53877e30d2c0e82c7a71730e86ee011b0afc3834d5f40452ffe191e87f4270f00be9662b124f085a1fb68088b482a7c3b683f78613f59e5e1d4b4095764080d6d2845a8511861a5820505bd42bf0e0eea0c201387806d88fc3088b4831fe84703a96816b24030186960a4384b209c3c04a46dcb03a96821e83f48138781025a52004e1e655775f95bd6d29322148ecd49bc803b404c63ee3752d7bba058052d56d78f77823e862802da88c4af73089533964afc80) Kq)))
theorem ndo1:BoxEight19.Tariff.Valid 16 3 ⟨13,4990,5010,0,0,0,0,15010,2123606657⟩:=
 ⟨nq2Q,by decide,by decide,by decide⟩
theorem nA3o:Window 3 16 8 65000000000000000 1 2111920 2638945 132178 165344 ⟨10000,37064902080,15486,35949337025,2123606657,15010⟩:=
 (buy nay3 (slim19 0x4c41b6f884e19f0dc44e7b917f3c62400893ff10e000fa17b94330d29cba15e680225d89e67b82eee2fc2465507fe3a748924c752469884) Kq)
theorem nA3p:Window 3 16 8 65000000000000000 0 2638946 3163042 0 0 ⟨10000,35683892800,15010,35471206541,0,0⟩:=
 (Window.joinL (k:=2769970) (buy nay3 (slim19 0x51f6b53c8d8c826bce2d6429c8123f4cc31f395889026f40e923c4005d0106c3e41dc5a42a31f560dc46dab16e5c8653319a0a68742e231af04af0014d79766214e4094faca60e923841a708d063eac1c7095e029a1c0c0e01b410a7204f8b37b063ea81fce3288214e40c93afa8085381c0c8ffba08289c1ba088ace823900112664a4f449fb2814b2100170045ada3569fcfbb00208c64faa50e368e0d047e6d0) Kq) (Window.joinL (k:=2900994) (buy nay3 (slim19 0x148c165d2381409675d0510237c444689007432a1ea9e64a33a4c0d98cf741698105eec40609aee4288e5938408de10d80a9a19d2606b91dc509aee0288c0b0033a4c0e3ed9d40ce921e1e4510d042b21332058b24d6c300136a4b6d9ee91b7c9bc9c8018e80b2acda413abc78022c865ee153b640e86587e6d0) Kq) (buy nay3 (slim19 0x5c3eb0f49c5c42c707d884b0d91560e63323f680a44d2b291331c4ec9fefc8357c25b6f2a43e8b51204970d1db560896ef788e128c415d61a06a5341f021964320910eab077e1774406eaabe18af1fc340043f8514ec185691842586c0b572a7f113318541f12787d16826c6d410384a211c20f5419048081274450af1f83a3780904b0d81a0058d41f45a0b8184280c824050e5d8204b0d8239d6588190481015fd64064122545d7d6b74c282ef20c8bf398418016ebab96ffbfffc8a0ee2801a0d0b6256a04930c6c01c0464d385b7d08f3ec47e6d0) Kq)))
theorem nA3q:Window 3 16 8 65000000000000000 1 2638946 3163042 132178 165344 ⟨10000,37064902080,15486,35949337025,2123606657,15010⟩:=
 (buy nay3 (slim19 0x4aca867882695dbda41445a163ec8e40089133419000e3de814c9c13bcd7cff40021a321bccc9388da68265e047f33b6b5b08c39e065d7d) Kq)
theorem nwu8:Done 3 16 8 65000000000000000 (131995*16) 3163042 3:=
 (Done.join (((begin_rate ndo1 nA3n).step (m:=165344) Kq nbN5 nA3o).done (by decide) Kq) (((begin_rate ndo1 nA3p).step (m:=165344) Kq nbN5 nA3q).done (by decide) Kq))
theorem nlQ2:Window 3 16 8 65000000000000000 0 2111920 2638945 0 0 ⟨10000,36522351616,15328,35483822200,0,0⟩:=
 buy nay3 (slim19 0x19fe3b462c9820b47f865131ca04c8bd74c7f6981f708f0c32f700c5232f5131ca047bc07f865ee0171b8518197b862d4b4755d919fc522038eb6ab6d804164ca7337c614102cb838051f55b348d8ecee039402e348c28f740d8931ca0afc80) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA3w:Window 3 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,36522351616,15328,35483822200,0,0⟩:=
 (Window.joinL (k:=2638945) nlQ2 (Window.joinL (k:=2769970) (buy nay3 (slim19 0x753c1aa0caf6c3948699a6301c1bf96898304410da74f1517839c6a8f7a8cb729a33f24c80591b3194e71512b50c0c51e4921509f85fe4a8bca35c82e9d22064f34916a40739265d78afcc4cf929054553c54b48f8f4294967e0454e013fa6345216a309a8128c9016b04a97dd607bc2223f7ca6e3b6771151ed741c76e885407b00d9d083ff95f6c67f501ea98f763180e0eab60f317839870119d18b23643565136c5427e196137f4279a40c0850331290505b0380088a9c02ae44ee8405ac1424ae961db3b096c6e550d9d08463c80506301c20902ffc2c8d80f04c76613cd206e3483c08a9c0323e72f03b67416c705a018c060a481eb409e6904a3c3df03b67021cc336813cd01015eac804f3467e4d8a4f4aed9351a148efcf108003d61c8ae23d43808f0a2c0055e52ab350dd23cdea402d948c89570d18937df4afc80) Kq) (Window.joinL (k:=2835482) (buy nay3 (slim19 0x1c15d9f0314118cd5b21e9663685d04c260a132229aeb08e47a48126e03471f57f8802ba5e8d6ed836789a08598da16721c6823d2408d86b510d6ed8359734e847a481506b40411e924bb6d5a0e3eefb216a058f4040780047145f8db2c5a5d85118a006e82df709487ec9a4cc051cc95f2199f96542644afc80) Kq) (Window.joinL (k:=2900994) (buy nay3 (slim19 0x1c862ed632ea58d03200e9724b45e19c8f0a6a1e2a0da3dc4a0f1128773752066988043c8e8de2d4362875dc5c92c161b2ba62507808db92d80de2d0370ce4784a0f015829b141283c204a77b4ed692befa2058f831d28804c5a9cadee8cb4fd5d8a480909eb5dd2a8b37d0e2807b08a110f9c02094d440afc80) Kq) (Window.joinL (k:=2966506) (buy nay3 (slim19 0x20268e7c3902a0c3ab68f1560f8434619a8720541488d8181c814001fe35d4d26708ed20209f63d30800ed5d89f8ddd0f662bae4001afdaf0a3b6dba4e19805fe86b4f97dd0f0d5ca06f851) Kq) (Window.joinL (k:=3032018) (buy nay3 (slim19 0x2135425c3aeee0ca0cab5161990455393a075ddc150bc5cc1d7760069a1905198f25b3a020a4a8c530010524c52598b4a5d9e94f801d237e9a8fdb2bb42c4061306c3517dd0f0dd0006f851) Kq) (buy nay3 (slim19 0x12b0c92721197088879e90f0b903dc4f92c6c5341ba369c2302500c326b27151030549c1158906f023d4d99c3c2e40eb006521812805f0daa40906f025abbb50302500f2fc4780c09403ced0bb21250fd40a058a285b15800d12f12b6936fdc0adb3780182d4712e7571ab54dc0504464b097dd0f0d8a686a400) Kq)))))))
theorem nrA7:BoxEight19.Tariff.Valid 16 4 ⟨12,4051,1885,1562,940,0,0,15328,2083171850⟩:=
 ⟨nq2R,by decide,by decide,by decide⟩
theorem nA3x:Window 3 16 8 65000000000000000 1 2111920 3163042 132178 167294 ⟨10000,39496266496,16344,36410378716,2083171850,15328⟩:=
 (Window.joinL (k:=2638945) (buy nay3 (slim19 0x112c56661dd4e3a70192f4991a409e4007479fb2dfbbbf6f6008851b544000aadaaeac53bf8c2e24a78014c98ecbf64c0cc43c1a59706f1c36b4cc4b2fd463510) Kq) (buy nay3 (slim19 0x7f849748e438036f47f2861cee1713bece28c0e0956f9e4104d2839d3ef5061cec152f2ff0209a407621d66082694e595b2e9fc65406420080e4f14fd60c87ce03891214c40009886373aacbffb11df39001d07bb71ab097f9e66da5c747730d67ae3cc39e066c88) Kq))
theorem nwv1:Done 3 16 8 65000000000000000 (131995*16) 3163042 4:=
 (((begin_rate nrA7 nA3w).step (m:=167294) Kq ndo2 nA3x).done (by decide) Kq)
theorem nA3A:Window 3 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,40911581952,16344,36871160000,0,0⟩:=
 (Window.joinL (k:=2638945) (buy nay3 (slim19 0x3067cc8449f2a1a8c42fdbcdb63c692008aff2370801c62f984a14ab8ef3f7d38015915676165d367dcc002134638827973c0ddd807cc18) Kq) (Window.joinL (k:=2900994) (buy nay3 (slim19 0x24517a823e8b40df31d8b1774384e0e1a187d1681685f7d41f45a1a6e8fdbdf367bbd8a020b30096180166505d8e3a5f9a033569801a882a75c3769bcf30802a7c66b135e0144ea8a87cc18) Kq) (Window.joinL (k:=3032018) (buy nay3 (slim19 0x136a152c21e4888e04eb40f67e0405d641c6eebe1cdcb724314c60cc5c3d815916858ee4d9093e5425db06a43d9f80fa2d54218a63062f75e5093e5024ae9570314c40d25a6700c53014069af13c6f2aac42058a89d9ad800ee6dc1c38a27667091cc8014245233fdba53e1d80028845eda653b640ddd807226d) Kq) (buy nay3 (slim19 0x1237a0682069308502d078ebb743c24b56c6a1281ae43fee2f24a0bdb4a6714a00852261a388d6e022baded83aedc0e6325e81792505d5ed9108d6e025131f602f2480efd100c0bc920026663993b6820e820589e77f13800bd89133671886ec14a9c00178e7e6c33eb23932140599864c3c7dd0f0d425066c88) Kq))))
theorem nwv4:Done 3 16 8 65000000000000000 (131995*16) 3163042 5:=
 ((begin_rate ncO1 nA3A).done (by decide) Kq)
theorem nlQ7:Window 3 16 8 65000000000000000 0 2111920 2638945 0 0 ⟨10000,41914555648,16552,37606742560,0,0⟩:=
 buy nay3 (slim19 0x22acc46a3b2880d5c49c7162f304b3ba22076510161e18f41d944143c80cb881d0cc072020aa9485180137b43aa5ea7e75fbac180018898cb4c4cfc6e08a80311c674677973c0ddd807cc18) Kq
theorem nlQ8:Window 3 16 8 65000000000000000 0 2638946 2769970 0 0 ⟨10000,41914555648,16552,37606742560,0,0⟩:=
 buy nay3 (slim19 0x53d602e0937d228f2809a47f2213fd02662312d89c0617291164c4c122a90851982510ab2640c05120c23fa1f79f08c7f8ea8f49d8444f208876b5e212f45e6398e8101b82bb1be1087cfb1d58d7d643c8d3bdc685241d4e81ee325cb0e2b3a6e1848206d79bf70bb0f034cd0c6c59eea196eb1ac2b2ae0c3b7a8714af385dfd2c509e47c2d0f91e04b8b015906ac823f910a4c96ea1116484e88a968818082556c1183d27611b4db681cc74085f502c0d7d603f2349c064b941da701442ec3c0ddeca3a15957067568ad09e4782fdf893047f20160c930c206020a26d3ee0e63a04b7979d064b9023121f782b2ac1054214011fc807a3a6fe0731d039ad39f02b2a81b927b100e6380d6934c00398e129589c2db34c8062a148ab8e3e400107749724d447079deb72801b54e32f9438c006484039c469f9c6cd14ce2a147cc18) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA3D:Window 3 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,41914555648,16552,37606742560,0,0⟩:=
 (Window.joinL (k:=2638945) nlQ7 (Window.joinL (k:=2769970) nlQ8 (Window.joinL (k:=2835482) (buy nay3 (slim19 0x5226fb8c93382277c58a246aa512f29cf221dc48913889c1031b4456e15747baa0212005543ae340fc485991bf8c077c87920d3ff038b670c4641be1ac46dd42f1c30c96dcf11615385e5c8690a4e2c2c0157984c8de146a58c823552096e95691031b045986bf075c681feaba0434ffc0e8cd4a8178e10697a2d30a4e282f821ef046aa4154c6ab81d71a09885ee20bc70044934ef046aa01f4c6a70178e00eb6059005e380042c027178b44ec520c8aaaac4c80113ce204cedb4d06c7e760025df1f8eae31aa210d406b6476d737e6928e5a9c7cc18) Kq) (Window.joinL (k:=2900994) (buy nay3 (slim19 0x1442cbfb24455093d6fc6907c9842cc1f1c76b441dd6997234c1e0d23bb401714d05ae36c209e45c265b4e0841f260feccfa41a60f066bcc4509e458285e04a034c1c1010455c0d306001f7d1524bae2d762058b0563e100140fb622fd04130cda176002a371fe90f532e8d3f806b4478a727cb800ed68c7e6d0) Kq) (Window.joinL (k:=2966506) (buy nay3 (slim19 0x2094fc223a2500c5de93e15cde043be6958744a01435ae241d128000e5594b8594ac48a020a1bc55d800f706ff8548d50b206a56801c27f4eda5cd1ac18bc061306ba636ccae4da0ac6f851) Kq) (Window.joinL (k:=3032018) (buy nay3 (slim19 0x8073c640e576c30bd1a9c560c810ad29101caed04f4ee16072bb00209f70d53000e794a722a855e3a8ae16801aa98ca7992b5a1d11c05fe86a282687b50d71f86d336) Kq) (buy nay3 (slim19 0x4cbc40b088dce23021c263e35e0fd31f7c1bfea0712ab288c712c31dee2e4571821594d0c825538091d8f130f8d783c6aefb063894186eeac02553809a6b2f00c71203df2586031c48058a6e9426800ecbc7d499b60038a79ce001e27e4b471796963ecc05fe86bdda7dd0f0dff546e06f) Kq)))))))
theorem nwv7:Done 3 16 8 65000000000000000 (131995*16) 3163042 6:=
 ((begin_rate ncO2 nA3D).done Dp Kq)
theorem nA3G:Window 3 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,44231159296,16880,38431064311,0,0⟩:=
 (buy nay3 (slim19 0x16060084250a90a1b533010d640499f9a907939e2133e25035e0d0ecd22b2179258681091f0a1a282ce6f2984359012ec4bda1af0607bbc5770a1a2830b37e3035e0c12b86d480d7821b142c1b41451c19da058beae58f8017e6cfbccdd6f5b1916a5001e0387ce3e27cdaab9802e4c68bd99ce9ccf273c7cc18) Kq)
theorem nww0:Done 3 16 8 65000000000000000 (131995*16) 3163042 7:=
 ((begin_rate ncO3 nA3G).done Dp Kq)
theorem nA3J:Window 3 16 8 65000000000000000 0 2111920 3163042 0 0 ⟨10000,43769546272,16585,38508926352,0,0⟩:=
 (buy nay3 (slim19 0x38ba84b854d3423733102aa410c87ea008cc047b3802bc0767adad517bad7d86801e1f33b68c3bfce26140259c664c09ce9ccfe7a07cc18) Kq)
theorem nww3:Done 3 16 8 65000000000000000 (131995*16) 3163042 8:=
 ((begin_rate ncO4 nA3J).done Dp Kq)
theorem no3v:Low 0 16 8 65000000000000000 (131995*16) 3163042:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwu6
 · exact nwu9
 · exact nwv2
 · exact nwv5
 · exact nwv8
 · exact nww1
theorem no3w:Low 2 16 8 65000000000000000 (131995*16) 3163042:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwu7
 · exact nwv0
 · exact nwv3
 · exact nwv6
 · exact nwv9
 · exact nww2
theorem no3x:Low 3 16 8 65000000000000000 (131995*16) 3163042:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwu8
 · exact nwv1
 · exact nwv4
 · exact nwv7
 · exact nww0
 · exact nww3
theorem ngg7:naa5 16 8 65000:=
 by
 refine conclude (j:=3163042) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨6779,3907,6720,94,3175377,149630334519749⟩,⟨3979,2305,3946,55,3200281,17966644482353⟩,⟨1741,1027,1732,24,3272118,685887692310⟩,⟨1095,648,1096,15,3402858,109363982818⟩,⟨683,418,686,9,3654754,18142118876⟩,⟨1866,1224,1924,25,3972464,1257652650877⟩,⟨1923,1323,2013,25,4278864,1661372264277⟩],by decide+kernel⟩
 exact⟨no3v,fun _=>no3w,fun _=>no3x⟩
end Aster71.Contact.BoxEight19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nq3p:Hexa18.Net 132178 14 5085 4915 0 0 0 0 14915 2116254874:=Hexa18.naa4 0x2402161f000001388060050866000003a4305804446c000003a4301c014a49c0000138804802ead2400003a430400257d6c00003a430040022fd8000003e8030015f90000003a430580245f4044d475da00c00441c40000138800c003a188325013dd00400117a81e30041b0040009c4000001388 Kq
theorem nq3q:Hexa18.Net 132178 14 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x3402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nq3r:Hexa18.Net 132178 13 3081 2049 1861 1148 0 0 16206 2142076668:=Hexa18.naa4 0x1dc1afdeb882c11024034029559c0bdc229403c02f83540fd027981040b2c12c3b00cafc03001ba8d805542dd202c0192a2405c82a1a004001e01c000004e2014007745800001fa70040016e1c00000696004001304c0d500745008001fcb031f40e8a0040009e100000134e Kq
theorem nq3s:Hexa18.Net 132178 13 2871 2541 1791 1006 0 0 16344 2160384893:=Hexa18.naa4 0x1dc1b10f485f4115220b4090472c1fe8790001c015794c047013be1040b361f42060cede02c01965f4003c2aef01400aeb14000014da004001e7c4000004e2014007884c00001fec00c004312c000014da00c003a7dc2c5014fd0080020110376c0dfe004000a6d000001236 Kq
theorem nq3t:Hexa18.Net 132178 12 3118 3250 1390 852 0 0 16344 2160360000:=Hexa18.naa4 0xb408ea6780f107b6805403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c Kq
theorem nq3u:Hexa18.Net 132178 11 1915 2762 833 565 957 221 16345 2160449410:=Hexa18.naa4 0x5403e3b0401483e3c00c0082a5c000009c40040024eb0000003e801400aeb00000014da004001e7c0000004e2008003033c00000cc500c0043120000014da00c003a8002c6014fa00400100901bb806fe004000a6d000001236 Kq
theorem nq3v:Hexa18.Net 132178 10 0 0 1110 1888 1964 0 16853 2227595834:=Hexa18.naa4 0x1040cba2d8c5c0b6c004802dcaec1fcc418b07c04e2e983f986f8e06c03900184fc0776000400189980000067600c00493e00000138800400119d0000009c4004000d8700ec00c020040009c4000001388 Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nq3w:Hexa18.Net 132178 9 0 0 0 0 2927 1219 16585 2192175794:=Hexa18.naa4 0xec08d25182238dfe91340b6add839092483004001ee78000004e2004001c9580000056600c00493e0000013880140051b240000327f008001ba10130c16de0040009c4000001388 Kq
theorem nq3x:Hexa18.Net 132178 14 4072 3162 1383 0 0 0 14545 2092253196:=Hexa18.naa4 0x24021062c000013880600517b7c000038d101c0164990000011c101c01474580000138804802f3d80000038d10040025c080000038d0040022a44000003e8030016190c000038d1008003354002940afa00c004306c000013880380105018c6d4636f0040010d4818b405670040009c4000001388 Kq
theorem nq3y:Hexa18.Net 132178 14 4040 4156 902 0 0 0 15058 2127301175:=Hexa18.naa4 0x4003baf00000023200400363540000027102c0225aa400001d6901c014b8f0000013c200c007d390000009c4020012c8c400001d6901400b263002441331004001d690000004e202c01265402a3c3a5e00400171b800e8065c02400b0cd09fe039ea01400583b09fe012da0040009e100000134e Kq
theorem nq3z:Hexa18.Net 132178 13 4099 1815 1577 932 0 0 15256 2079509955:=Hexa18.naa4 0x21c1c4ffac4cc13ecc0040030c34008002a403c02c52ac07f028b81040a533541280d0e40040027984003803500040022664000003e8004001c4bc000004e200c004b5bc000010e400c00426100000138800c0036a202600162c0080020e702aec0c520040009c4000001388 Kq
theorem nq3A:Hexa18.Net 132178 13 2841 1425 2867 0 0 0 14292 2130958440:=Hexa18.naa4 0x80071820000004a702c0241c5000001bea01c01512d800001388004002be300000031a010009db6800000df5004002398c000003e8004001eef0000004a7014008497400001bea00c0045cd4000013880040011adc0000094e008001bdd0164416660040009c4000001388 Kq
theorem nq3B:Hexa18.Net 132178 13 2328 1306 3183 0 0 0 14489 2160367575:=Hexa18.naa4 0x60056587c0000389905804908a40000389901c015989c000013880480320e0c00003899040027f928000038990040024780000003e80300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nq3C:Hexa18.Net 132178 14 7405 2595 0 0 0 0 14979 1979894262:=Hexa18.naa4 0x2401d18980000138802401d189800001388004002e9280000027101c01216280000138801800d84580000138100c006bfa8000009c4004001edac000003e8004001edac000003e80040019ba4000004e200c003d50400001388024008581805f056c7004000ec280130098b0040009c4000001388 Kq
theorem nq3D:Hexa18.Net 132178 14 5357 4643 0 0 0 0 14643 2097897044:=Hexa18.naa4 0x24020c8f00000138802001acc200000131101c015b5f00000122301c0144b5c000013880080052e440000065b040025572c000039330040022758000003e80100075300000013110580239340271477fa00c00435040000138802400a981885f03ec70140055cc885f017b70040009c4000001388 Kq
theorem nq3E:Hexa18.Net 132178 14 5180 4820 0 0 0 0 14820 2108903580:=Hexa18.naa4 0x240212c8000001388008006b4e0000004d302c022178000001cf201c01485700000138800c007c6c8000009a60100095c0400000e790040022ce0000003e8004001d4c0000004d3004001a40002a8056400c0043d500000138802400ac9e091003cb400400115e01d0004540040009c4000001388 Kq
theorem nq3F:Hexa18.Net 132178 13 4147 1744 1593 923 0 0 15183 2075828784:=Hexa18.naa4 0x21c1c324a44a813f1d2901f3f930500daf3403c02c1fac079c28c41040a4593410d0d12306003beed8058c4e3600400224a4000003e8004001c2fc000004e200400195d40000058c00c00423100000138802400a2c606e0043440080020d7029ac0c720040009c4000001388 Kq
theorem nq3G:Hexa18.Net 132178 13 2627 1567 2278 1250 0 0 16345 2160449410:=Hexa18.naa4 0x1dc1bb42c09c410c8e054042c8bc0a64391c05403d9f7c17003e4a03402484bc0fa0280a020012f50806041e0a02c019ba4c09c42981004001e7c8000004e2008003034c00000cc500c0045afc000013e70040011d5404a008e6008001e2a02c0411cc0040009f3800001329 Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nq3H:Hexa18.Net 132178 13 3327 1335 2669 0 0 0 14004 2105233255:=Hexa18.naa4 0x80070cc40000048f02c023df0000001b5a01400ef6f400000dad004002b8400000030a010009c96800000dad0040022d74000003e8004001ec380000048f00c0051fec00000fa400c004460c0000138800400119440000091e008001ca3014dc14da0040009c4000001388 (by decide+kernel)
theorem nq3I:Hexa18.Net 132178 11 1521 2124 1030 463 1154 370 16344 2160360000:=Hexa18.naa4 0x40031004003c02d800c0082a5c000009c40040024e04000003e801400b41c800001415004001e7c0000004e2014007883800001fec00c00452fc0000141500c003675c13c01998008001e8802e341110004000a0a8000012fb (by decide+kernel)
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nav2:Info 0 17 8 65000000000000000 65000000000000000 64851951837 ⟨6,16,6,1,1,88279⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,226,3826895,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA4E:Window 0 17 8 65000000000000000 0 2243915 2728331 0 0 ⟨10000,37379706070,14915,37491888236,0,0⟩:=
 (buy nav2 (slim19 0x47678a5c7dca021b4954e3b31e0fdabff11bbf6076da2ac8cf2e8376f7aa46031019b921ec2c6560bdd633314592056f2f96893fc8277e5da04298211c231821d98f07e309740cf2e8372d132858cac17a5299c24ff209dd9dea0ecc70414316e058ca81b603a701d98c0bdfac50076621361dec5533c012aaa08896cc2c20008bfe6d84dad9a55615cb000ddefb61a24c54e26c0018f0598d4837140c7c6871868) Kq)
theorem ndo4:BoxEight19.Tariff.Valid 17 3 ⟨14,5085,4915,0,0,0,0,14915,2116254874⟩:=
 ⟨nq3p,by decide,by decide,by decide⟩
theorem nA4F:Window 0 17 8 65000000000000000 1 2243915 2728331 132178 166048 ⟨10000,39111810588,15486,38109722950,2116254874,14915⟩:=
 (buy nav2 (slim19 0x12301bce200fd759ff5cfd51d3ff55c0009404917e21692560088c61a1e800d46752707cb537fde17d0021e93dd3b1fae8544c24620081f948a7400c05d06d408) Kq)
theorem na8K:BoxEight19.Tariff.Valid 17 3 ⟨14,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq3q,by decide,by decide,by decide⟩
theorem nA4G:Window 0 17 8 65000000000000000 0 2728332 3209637 0 0 ⟨10000,39111810588,15486,38109722950,0,0⟩:=
 (Window.joinL (k:=2848658) (buy nav2 (slim19 0xff56d1f1d20207859a610db4c43887d42466cbc1a727c3c2ff8b0c512e851645c05b4f7390a47942a0ecf884b624133d91ec2243f08bb960d0f6b603ed572d06da601bf3f3102ff8a0c47bc18148f205518f5a0890f8244eed4836d300f4de9b8148f206746eae06da602d111db01b6980888713dc0800622970aac012237e0e8d0010c3b7e05c342cbb1ec057c061d3e8146e4b906c66c88) Kq) (Window.joinL (k:=2968984) (buy nav2 (slim19 0xf82dfc11c4a406ae731b8c1fd42cea062050d42123c90762054e070dcf550c1fd028beb64840a9c0db2b2a4102a600057f770e426056a20388d87ec90007899a44accf9185640a38012e6c5a0ebba8ce3bd0057c062c0d7cea98c1fb866c88) Kq) (Window.joinL (k:=3089311) (buy nav2 (slim19 0x81750c20ebbd8312217245867010ed29d01d77b04e9f072075de8020a12e009000d2fb38c3ede33dc58fd4001dafd15ef5f5549bd5805fe86c57d85f3f0dd0006f851) Kq) (buy nav2 (slim19 0x1b27b2a0311cd073ab56b0c4730010a12e009000ffe331715e346b44c751001e5eed0bc23640949a805fe86d5ac85f3f0dd0006f851) Kq))))
theorem nwz4:Done 0 17 8 65000000000000000 (131995*17) 3209637 3:=
 (Done.join (((begin_rate ndo4 nA4E).step (m:=166048) Kq na8K nA4F).done (by decide) Kq) ((begin_rate na8K nA4G).done (by decide) Kq))
theorem nlR4:Window 0 17 8 65000000000000000 0 2243915 2367352 0 0 ⟨10000,41181867708,16206,38332756684,0,0⟩:=
 buy nav2 (slim19 0x4a2b0d3c86f522431d7d641d5411a714dc2017f889a9ceb0fa2a4430d8e2079ca820a31b4e3b3ff0fdfb3ea1ccd487b750378dfd503bfc79e86c9fe1d1f7a1634aa90e2088011982a06d8bf7e0c57fc350a88905f75219a7fdac2e1540c65967c1637f85fbb7c40ab2a82e2634d0524a8163800c4277ff0aaecec612ed50520ffe4890d502756a4b4451fe12d3ad6a20eaa08fe97290fa2a044a04950767fc20a90e6c37f540f82c6481a554075997740c57f837986a185c2a81a3803182acaa0c55726e13bff05c99c19090d502b58e0b841d54143f2f2c1d9fe0970e0980d2aa0465f63e05c2a820cc3808277fc0f525e58107540731ab8206955036820ee0277f81a232d280d2a80cbd4b24034aa05c47346af0be54baa14897e4fab000a74f6dc8ac7cd720de620019b6717b392cdec5cfc056806e03d9ce9cccf5e07cc18) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nlR5:Window 0 17 8 65000000000000000 0 2367353 2427515 0 0 ⟨10000,41181867708,16206,38332756684,0,0⟩:=
 buy nav2 (slim19 0x97dbf2f9153fc4b24a67489266252db12a43d6712648724218cd09191ef910973847ffe36c83404239b700440e36119b774b2013488b49fb00fda7444dc30987d5a22209bb903df0510d2b0301e99c085046070f1db041b9b544777402078a8543afd4100a3c911d20387ec179d8e60ec3e98a084718de1ee84f04380a30f4229611ba6b07881b3d0da4283b792b646ba7c1d58cd8e351720e7a865a1a2d28724592c8ce764385b9b8465c1a1bca489e322410db366cd18b3a06c0db998c2aa0354046d05fdb81a3ced8a2f3100cece2af173a1865daf2c8b6ddc3227986c59f5618b0f50e2c3df0c27180a15c0905fae3d48ab1182f121798540f41726a6f8294ae0b622d0c1447085988de089f4542c0071544e292159e5f7e2657d0a9e52e412cd80536c79289379028f3863848430141896c82364c09dbc9ec1153f84d5b36c887acc25ec7e94425ce1295ec102071b091ae7d00fda704757f9207be0822ece8803c76c1117364a1d7ea085c20c30e60e84166aea8701441ff6e5943690a0f9d9d941a8b907a015bb0ce7603b8cd120644801d0d71d430aa80e2ac3001798806e7aab90b6dd835d22de0587bc1a34d46c2ac460cc0fff214a5706342a7f09f450304227904caf8177354f824de40b63cc5811b2605878024087ac82aedbd3840e3414d25f9c1ef820a1862be0ebf504e4930e07014025eec0383517012604de41912008e6bcbc0bcc4044fd14d0587b8216c8480294ac1032e888132be07dae3ae08d9303cfdbc2040e301da12eb01d7e80e69e1a80d45c0705ff9205e62036de7130294a81adaf13011b240d2e3670075fa067d39a402f310334ade0011b20196efae005e600ca91834017980059152919186af6a22f0997119d000ad0fdcdeee9b936ab52b801de5cb72681b4a7fc9006a0473ee19ad020d22487e6d0) (by decide+kernel)
theorem nlR6:Window 0 17 8 65000000000000000 0 2427516 2487678 0 0 ⟨10000,41181867708,16206,38332756684,0,0⟩:=
 buy nav2 (slim19 0x97d9efa9153fc4b23a21089266252d2d9843d67126444a6218cd0918fd5d10973847fed39883404239ae69a40e36119b31d12013488b47c8e0fda7444db14507d5a222092bc63df0510d267731e99c0850213a0f1db041b88b54777402078118e3afd41009f0411d20387ebf0fb8e60ec3e976794718de1ee7b08c380a30f41d9201ba6b0787f2968da4283b77e1e06ba7c1d582698351720e7a31bd1a2d287242e490ce764385a3fa465c1a1bc99838322410db30d5818b3a06c0ae388c2aa0353ed6745fdb81a3c329c2f3100cec83ce173a1865d7f018b6ddc3226111459f5618b02e4a2c3df0c26b31015c0905fab0850ab1182f107650540f41725d2d4294ae0b61c12a144708598570009f4542bfeb2944e292159d7c1e2657d0a9ddf2112cd805368c9f09379028f1a5b8484301417a1ee2364c09db4d1c1153f84d573c7087acc25ea771c425ce1294e2fe2071b091a607e0fda704753a7787be0822eab3a43c76c1116159a1d7ea085b8d270e60e84161f690701441ff47b503690a0f9c61081a8b9079f73960ce7603b879f98644801d0ac82030aa80e29654a1798806e6f73b0b6dd835cc6b10587bc1a31dea82ac460cbf7a6214a570633621d09f450303bb5804caf81770034c24de40b62169211b2605869e78087ac82ae676f040e3414ce9ea41ef820a1672a60ebf504e392d807014025e67a6035170125c077c1912008e4871c0bcc4044eacf50587b821631350294ac102e07c4132be07d85ee408d9303ce8f14040e301d9677401d7e80e645d9c0d45c07032a0605e62036c73080294a81acf0c2811b240d28251c075fa067a23b602f3103331d88011b201962585805e600ca2bd380179800452aed07b397b2222f0996f12e000aa35d0a5baae3179fb90801d807e742dbf0593cb806a047342e9ad020d22487cc18) (by decide+kernel)
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA4S:Window 0 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,41181867708,16206,38332756684,0,0⟩:=
 (Window.joinL (k:=2367352) nlR4 (Window.joinL (k:=2427515) nlR5 (Window.joinL (k:=2487678) nlR6 (Window.joinL (k:=2547842) (buy nav2 (slim19 0x4b621e78899282439b8224208e11616b7d1fa4408531eda8f22083fad6ffc738f81e61a2ca370760e76ab2d1a23806de7cb48c61a8340f3f005d8c818968ce42c05e0b937bc714a2c056e4aff09a148289b28944789a12e49f0a2104708bf7e130f2208407632686e0ec1d8308143186a0d6c8fa01602f0610893509a1482b8a0d784208c136bfa7c1b83a08a30be40b01703da4e4d0420881be5e5e01602c0d05bfa80580a001d3df68a632d2a720c89cb2410000bc6d4daf02c81dd4d34280200c57998ae33ab2ae40699474f2d9ad020d69b07e6d0) Kq) (Window.joinL (k:=2608005) (buy nav2 (slim19 0x11fd538420c9b8833cebf8ee7543b4d78c86b4e61a8239642fb110bb1a89d14dd78513287d08f13422853e943b9d40e4d9d6017d8805bf1aed08f13023e44cb82fb100e2326400bec400077701ee56b7f4620589cb0380000c356bf94c3fbc8cafe02001fa125a5b598207777c06994744719ad020d69b07cc18) Kq) (Window.joinL (k:=2668168) (buy nav2 (slim19 0x47f202308320c20cdb7e43b9a80ed2b2531ad2586a041260bebb42ec47efc5371e144bbbb023c3208a0f2390ee6a0393417c85f5d816fb92cc23c3208f8c9720bebb0388b43702fae80589ca9026800c33f01251d52e5ceaa780020018bc1d44c0565ee40698c74d3b9ad020d69107cc18) Kq) (Window.joinL (k:=2728331) (buy nav2 (slim19 0x45aee4ec7edda1e08d502365f00ca19ba416a790523422b090fd41fe84ae8365f00b9c6188121fa03fb865e0487e80389ed0058000d17811d2386bc0055979802069e5870c847c529440676073a0b9ad020d97a47b160) Kq) (Window.joinL (k:=2848658) (buy nav2 (slim19 0x437499b87b2ba1fca0f2239f670eee3f8c1b2b806fc03380cade83409cae45e306181b6b682b78d0b19fdce13ecb0513cf6a890e8024dbfb5441354109167e81cfb3075dae000cade833ba734856f18165faaac243a00986d4280e7d90400d1fa056f181ae516481cfb00badab64073ec0015697ca88840a9220888ebe2aa00078874d086df06cef41d9001490c031f6b04f8c5d005c1c66976831fb8c39e06bc22) Kq) (Window.joinL (k:=2968984) (buy nav2 (slim19 0x3e9495a0721d21af555f430e7f0b53d9dc1460a0499ab490826a81c7b4ea830e7e0a4aaf44104d50377df010413500388ebd1360007da41cf6ce5781bea7138013bb84b3a3715182254059006411a7f9d1cc39e0681fa) Kq) (Window.joinL (k:=3089311) (buy nav2 (slim19 0x816e1c70ebbd8311d81fc5867010e9d0fa1d77b04e70100075de8020a11ae24800d2b01ea746e1f059fa1e001db3e6080f61a529d60062786d0c28428f0dd0006f851) Kq) (buy nav2 (slim19 0x1b25a09c311cd0738bde40c4730010a127705800ffa874571bcbc976086c001e5eed0bc23640949a805fe86d5ac8428f0dd0006f851) Kq)))))))))))
theorem nrG4:BoxEight19.Tariff.Valid 17 4 ⟨13,3081,2049,1861,1148,0,0,16206,2142076668⟩:=
 ⟨nq3r,by decide,by decide,by decide⟩
theorem nA4T:Window 0 17 8 65000000000000000 1 2243915 3209637 132178 161757 ⟨10000,41656583728,16344,38570763609,2142076668,16206⟩:=
 (buy nav2 (slim19 0x131cd89821ebb9ea7b9222db5c15e80009ce910a84bda1b8e00894587c3000ea9bade71dcff1a4a95b80285eacdac41798eea42c614c8659e811cf0cb84867748) Kq)
theorem ndo5:BoxEight19.Tariff.Valid 17 4 ⟨13,2871,2541,1791,1006,0,0,16344,2160384893⟩:=
 ⟨nq3s,by decide,by decide,by decide⟩
theorem nwz7:Done 0 17 8 65000000000000000 (131995*17) 3209637 4:=
 (((begin_rate nrG4 nA4S).step (m:=161757) Kq ndo5 nA4T).done (by decide) Kq)
theorem nA42:Window 0 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,43071899184,16344,39031520000,0,0⟩:=
 (Window.joinL (k:=2728331) (buy nav2 (slim19 0x2d3c7b5c4b8ba203e8820e9ac8cf09a008abe5ff9801a010019e54ef458353ba0014894be9514bbe83bc00156860ec67dd858e2a147cc18) Kq) (Window.joinL (k:=2968984) (buy nav2 (slim19 0x75923790d07c81efaa204341f218483ae18b960bc2fa010ade00640015d833d4caa3085bc5c91801be3678354e5a3b488802fe86860c9ce9ccea8a87cc18) Kq) (Window.joinL (k:=3089311) (buy nav2 (slim19 0x205bfa7a3aef60c47aca91619c043aabcb075dec139f0d241d77a00377e4ad165a5a282020a11c8b9800d61964a1057a70c13233801e594031ed48259e458062786e2508428f0dd00071033) Kq) (buy nav2 (slim19 0x679cdeb8bb7f41b8b8dd02edfc0015871fda529a479a01099d3c4e800cbcb17137092f2ba5262801787bd0e42f7f774a1805998652167dd0f0d2ed866c88) Kq))))
theorem ncO6:BoxEight19.Tariff.Valid 17 5 ⟨12,3118,3250,1390,852,0,0,16344,2160360000⟩:=
 ⟨nq3t,by decide,by decide,by decide⟩
theorem nwA0:Done 0 17 8 65000000000000000 (131995*17) 3209637 5:=
 ((begin_rate ncO6 nA42).done (by decide) Kq)
theorem nA45:Window 0 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,43309027234,16345,39493583510,0,0⟩:=
 (Window.joinL (k:=2728331) (buy nav2 (slim19 0x70dab9f8c97481e0d1468325d212a0d49055a400c812010a7450108013cdaa405bac3c078c237801b27fd8f48f7c6a76180395c69aa79ce9cce2a147cc18) Kq) (Window.joinL (k:=2848658) (buy nav2 (slim19 0x218c8f283c6fc0cb1990716a9e845f348b878df8149baf3c1e37e11206599d167fc7e52020a6d9f2880106390fa119ea07aec80d001c62464c42bbabb0ef003df06b6eb979edce2a147cc18) Kq) (Window.joinL (k:=2968984) (buy nav2 (slim19 0x12c16d9022347081442730ea8c4364fdbc061ba6160dccf42717608881c460ea8c0314be1304e2ec1096319c138ba0045eee0c7ff005d22038ab23ae2001031abaeaf926494751398028939bb0b12321b429c069bc77a8d979edcea8a87cc18) Kq) (Window.joinL (k:=3089311) (buy nav2 (slim19 0x816e1c70ebbd8311d81fc5867010e9d0fa1d77b04e70100075de8020a11ae24800d2b01ea746e1f059fa1e001db3e6080f61a529d60062786d0c28428f0dd0006f851) Kq) (buy nav2 (slim19 0x7006cf00cb1381da5dcf032c4e002bb5af22613413a2010a678ebb00110f638252f7ee174292a001f2e18f2fbfdfb849d405fe86ba657df83ce47446d336) Kq)))))
theorem ndo7:BoxEight19.Tariff.Valid 17 6 ⟨11,1915,2762,833,565,957,221,16345,2160449410⟩:=
 ⟨nq3u,by decide,by decide,by decide⟩
theorem nwA3:Done 0 17 8 65000000000000000 (131995*17) 3209637 6:=
 ((begin_rate ndo7 nA45).done (by decide) Kq)
theorem nA48:Window 0 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,46188531162,16853,40626038340,0,0⟩:=
 (Window.joinL (k:=2728331) (buy nav2 (slim19 0x2ea992984b8ba2097d9d2fcb7411eba008ae95927001aca1bc4cd11daffdf02e80145dd57d67da30125ec0147c60b2f9ce9cce2a147cc18) Kq) (Window.joinL (k:=2968984) (buy nav2 (slim19 0x787efd40d78501fc33cd835e141713f9d963268882ca010b2b6d278017cdd43d847ce97c78d94801f6dfac71ccce512790038546a9a8946b20f273c7cc18) Kq) (Window.joinL (k:=3089311) (buy nav2 (slim19 0x23fcd4ea418560da7c1571892004b439f30830ac15d8594820c2a05290fed660e2466d2020b35c75200144a251a22ddfb4189651802b14eb530de59a938940629076cdc946b20f5b287cc18) Kq) (buy nav2 (slim19 0x1990233e2e3f406cce03a0b8fd001097ca103000bf9d319db69167182d84801605e0c8c5bb8be7d5c05868633867dd0f0d01ac64a55) Kq))))
theorem ncO7:BoxEight19.Tariff.Valid 17 7 ⟨10,0,0,1110,1888,1964,0,16853,2227595834⟩:=
 ⟨nq3v,by decide,by decide,by decide⟩
theorem nwA6:Done 0 17 8 65000000000000000 (131995*17) 3209637 7:=
 ((begin_rate ncO7 nA48).done (by decide) Kq)
theorem nA5b:Window 0 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,45961718402,16585,40701102146,0,0⟩:=
 (buy nav2 (slim19 0x2cb89d704e2ec17ecb332c882b8b6a2008ade0064001b97362a11b5afa490967001cee83c2dae832e57bc02fe8696389ce9ccea8a87cc18) Kq)
theorem ncO8:BoxEight19.Tariff.Valid 17 8 ⟨9,0,0,0,0,2927,1219,16585,2192175794⟩:=
 ⟨nq3w,by decide,by decide,by decide⟩
theorem nwA9:Done 0 17 8 65000000000000000 (131995*17) 3209637 8:=
 ((begin_rate ncO8 nA5b).done (by decide) Kq)
theorem nau3:Info 2 17 8 65000000000000000 65000000000000000 64851951837 ⟨8,32,11,2,2,88293⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,247,4174794,180400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nlR0:Window 2 17 8 65000000000000000 0 2243915 2487678 0 0 ⟨10000,36257326610,14545,37155864744,0,0⟩:=
 buy nau3 (slim19 0x3d0170a8b95fa1d860fd658fab0e45f4332aa2c86e494c714641c3532c8489bb6a19a1337a4a2630c54f3132338985ece38610af042d7cbb887e0de15ca88c83b51d0a6c27851bce584fa001a0cf9e425f403906064e120ed40c2c7d508938edc146418410ee220944c41ecb97b042bc20e8ec99a1da8f06e0601f0cf9e833f9b6f858fac18970714251320bace31e0ed4705945cf7058fa82b18e5e01da8c15439bb0076a24be52b79316002b8920c87def4d400292ce73fba6246c0dadb3004ddcd98cb62eabe212003b888e91e582aa9212ecafc80) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA4H:Window 2 17 8 65000000000000000 0 2243915 2728331 0 0 ⟨10000,36257326610,14545,37155864744,0,0⟩:=
 (Window.joinL (k:=2487678) nlR0 (buy nau3 (slim19 0x1ba3ff0450d910b3353521e5168457683e8a1b2419e923cc286ca56c479de01264157da02083df0aa00347a980aedca5f536be35005664111ea8a6a58b64c039188f3ba5531592f2e0afc80) Kq))
theorem nrF9:BoxEight19.Tariff.Valid 17 3 ⟨14,4072,3162,1383,0,0,0,14545,2092253196⟩:=
 ⟨nq3x,by decide,by decide,by decide⟩
theorem nA4I:Window 2 17 8 65000000000000000 1 2243915 2728331 132178 168560 ⟨10000,39111810588,15486,38109722950,2092253196,14545⟩:=
 (buy nau3 (slim19 0x381118a0944b637fa07e5ef70edb4c40085a45f6b000fe5f209c522a012e3a6d002f01c9758b3dc8df6bdc6dec8669369b5c4de7087355f) Kq)
theorem nA4J:Window 2 17 8 65000000000000000 0 2728332 3209637 0 0 ⟨10000,37813490564,15058,37646536450,0,0⟩:=
 (Window.joinL (k:=2788495) (buy nau3 (slim19 0x1504436643c870898853e196b2837648b688790c16d9c83421e42007e9540985e3664d202065ffbe700177a4a3bbae5a4e236c168039bdf4258d4a66d67e8076dc846676609d0fe2fc8bed0) Kq) (Window.joinL (k:=2848658) (buy nau3 (slim19 0x1541364c44b0b08af274119c24837ddab688961416fde1e0225860056b5c961c299f15a020672d8ab80185cc4986ecfe465f385b003c22b87617bbd691a4807874856e66609d10196c8bed0) Kq) (Window.joinL (k:=2968984) (buy nau3 (slim19 0x337b47a4ab00e192e7e32536a90c4fb41628aa5860418c213cfb42f02e05c9a51e16f291304b1310b31e3e8247e98575458191b9d42a94f8a089a2e14cd4ee842bb90a2896402052e84f5866d0fa3fc26b8669078f4212e3907c3a6430936255f1c272847d9f778d8e1c2304908468452110fcb30320cb084f957f17fb6840c23da8b783c1f885474579660f5a1dac29b55077951db13cfb83a37d060962641c58963c46e760dcde9c0215dd06b98ad00fa3f8347063c074c8419928474363860c7ae3e4190650618a9c80b78382fb3b4a0536ac175c03282589a0b74ee0210aef05a104c4074c882c569e38320cc15e02bcc14daa0ad19ad808577055d39970320c82aab421810aec1545af88042ba003ad9bc32655d258a14869335fa001785ef16c0f4b329f1a7480402af7de6defec08304076dc8647d64ce2906c2c8bed0) Kq) (Window.joinL (k:=3089311) (buy nau3 (slim19 0x1694c970498b70923a6711b94483a3567909316c179f0e0c24c5a0130fa43fcfc4a1a1a0206e07baa001d723707bea90758aa56c0048223b4139a8528f73807968883be64ce2913cac8bed0) Kq) (buy nau3 (slim19 0x1c940d9c47436009a9ccb41ba6e847a0085c001dd000d6c103978142b2d2491e0017e87d88f3cf01ff7000586864caa8146e4d5ca066c88) Kq)))))
theorem nrG0:BoxEight19.Tariff.Valid 17 3 ⟨14,4040,4156,902,0,0,0,15058,2127301175⟩:=
 ⟨nq3y,by decide,by decide,by decide⟩
theorem nA4K:Window 2 17 8 65000000000000000 1 2728332 3209637 132178 164993 ⟨10000,39111810588,15486,38109722950,2127301175,15058⟩:=
 (buy nau3 (slim19 0xd5ab37023d8fa216e895a04f2e39360014dc7e39276fa6ce0085737f0c000d2f372ee5b47e783d748002d40e7b9e16192fe722664ac868c26161fcd715c6a50e) Kq)
theorem nwz5:Done 2 17 8 65000000000000000 (131995*17) 3209637 3:=
 (Done.join (((begin_rate nrF9 nA4H).step (m:=168560) Kq na8K nA4I).done (by decide) Kq) (((begin_rate nrG0 nA4J).step (m:=164993) Kq na8K nA4K).done (by decide) Kq))
theorem nA4U:Window 2 17 8 65000000000000000 0 2243915 2728331 0 0 ⟨10000,38338879920,15256,37519389415,0,0⟩:=
 (Window.joinL (k:=2487678) (buy nau3 (slim19 0x1af1601c4fceb0ae09ff01ded88430784189f9d41954b6b827e76462c2bec14f9526c8202080d8c648031a96d8f424415f32185d00582a3b0ed474bccc9c0049009175266621d2b470afc80) Kq) (Window.joinL (k:=2608005) (buy nau3 (slim19 0xe8d121a2ba50867525a492b4742d31a3287cb2e136dae2831e130830b50212b4783657cc3863c241713e3dc18f0a4b7b618eafdbb30aba0388197c01802fb48f2c9a2c6108d3b1d005709682d1a9a624117004118906375e5cc92b470afc80) Kq) (buy nau3 (slim19 0x4061e4dcc650e1f2411e65f3110f0bd6382d9cd8742f49f95d09438012f08a695e1af612aa4f5390cf62fdc25ae18638e81191d9342fb7fa8486dae16d5a90c3f7610ae871151dbf585337dc78de1d4279a9708671fe12cf5f462f98908ea6c5b15d098437a4bc09ea741fdb64b04764e0f03c1fc1fbb107116ea90de1d83537a7105f314198e665027a9e0c6333f80fdd9060a557e05f3182f74f5901fbb4177c6edc07eee4cc17a9f9758a0c1220c884f90030031c2b938e4b7c4286d1f4006082af41b1d3d4932b40490092ff666621d355f4afc80) Kq)))
theorem nrG5:BoxEight19.Tariff.Valid 17 4 ⟨13,4099,1815,1577,932,0,0,15256,2079509955⟩:=
 ⟨nq3z,by decide,by decide,by decide⟩
theorem nA4V:Window 2 17 8 65000000000000000 1 2243915 2728331 132178 167700 ⟨10000,41656583728,16344,38570763609,2079509955,15256⟩:=
 (buy nau3 (slim19 0x35453b588985588e95cf2951e16dcfc00854709d9800cd4cdfc053d7aeefbf0980255b16f09941a1de17d8689c80bfd69b5c4ce4787355f) Kq)
theorem nA4W:Window 2 17 8 65000000000000000 0 2728332 3209637 0 0 ⟨10000,36241428584,14292,38188219720,0,0⟩:=
 (Window.joinL (k:=2788495) (buy nau3 (slim19 0x14c75b7c42e030881eba819141836eb7e5885c0416b5a600217020022d6004333d8b62a02064b410380169ce6891d54dc68fcb5b0038552946bb5f3644ae80768c845296609d0fac8c8bed0) Kq) (Window.joinL (k:=2848658) (buy nau3 (slim19 0x1541364c44b0b08af274119c24837ddab688961416fde1e0225860082e063a84e916f9a0206734c7a00185ced30673d88e978851003c0c49eda6d1850cfa807824855a16609d10196c8bed0) Kq) (Window.joinL (k:=2968984) (buy nau3 (slim19 0x332ad89ca57121848dbde4ddaf0b7e690b247e9856c5fc61107e428cdf4e07e83a131d8b143a64308eab4a71ac33842a02250c2a341f4b8a84579660eb0447426ed706e525141107e833dc397074c841874db8030a8e0b98a8de1376b058b2868074c882adf0dd026ed41501842c09bb60e44f42661ca91524a0886b89f140017d8df0454aed7dc271838038bf817ff7563f7cd7005ee47ff256167b506c2c8bed0) Kq) (Window.joinL (k:=3089311) (buy nau3 (slim19 0x56bee550fd6ac1b56188c3f5aa26b0ba482a22ff616a010783dff000258db58be759d6238c9bb003dd6bb9aab31b5cac6c048f87e6495e01451d18490a54) Kq) (buy nau3 (slim19 0x25b4aaac63a1a2fc2e4cf5fec73b78a0087f82f828031c133d695ca3ef05afc20042901ad8776935cca300432c7d8225e01452ae5090a54) Kq)))))
theorem nrG6:BoxEight19.Tariff.Valid 17 4 ⟨13,2841,1425,2867,0,0,0,14292,2130958440⟩:=
 ⟨nq3A,by decide,by decide,by decide⟩
theorem nA4X:Window 2 17 8 65000000000000000 1 2728332 3209637 132178 166496 ⟨10000,36921857314,14489,38570538475,2130958440,14292⟩:=
 (buy nau3 (slim19 0xcbcdc4421af5854ffe89aacee9664c0000939910e24717f6008528fbeb000a580102438bbe6c833890024081536d9ab174b5a685eb07fab16161fcca1c063510) Kq)
theorem ndo6:BoxEight19.Tariff.Valid 17 4 ⟨13,2328,1306,3183,0,0,0,14489,2160367575⟩:=
 ⟨nq3B,by decide,by decide,by decide⟩
theorem nwz8:Done 2 17 8 65000000000000000 (131995*17) 3209637 4:=
 (Done.join (((begin_rate nrG5 nA4U).step (m:=167700) Kq ndo5 nA4V).done (by decide) Kq) (((begin_rate nrG6 nA4W).step (m:=166496) Kq ndo6 nA4X).done (by decide) Kq))
theorem nA43:Window 2 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,43071899184,16344,39031520000,0,0⟩:=
 (Window.joinL (k:=2728331) (buy nau3 (slim19 0x21ffbd1c4aff61221ffd3ad6f6947ba00869834808014e702e6c5f7e804bb569801adcb1dc3755185cd940398469b437973c0e0fe47cc18) Kq) (Window.joinL (k:=2968984) (buy nau3 (slim19 0x151a3b803e8b5088506ab177448348333807d16c14fdd2341f45a1202fa5d363c996c1a02064ebd0b00114ce27032ed8c786ea67801f3b631b20826be789c041946d0c45e0144ea8a87cc18) Kq) (Window.joinL (k:=3089311) (buy nau3 (slim19 0x15d033244716b08d48ec11aa8883839eef08e2d416cefa38238b600e5a2c7bf8803d3420206a4d3c00019b4ed27c380636ebd15d003f2523d525d69aa71b0075a483d7b612cfd0a950875c3) Kq) (buy nau3 (slim19 0x1c1d0f4c464f20015871fda529a479a0085a2f872800cd194ff5982e7beca599801787bd0e42f7f774a1805998652167dd0f0d2ed866c88) Kq))))
theorem nwA1:Done 2 17 8 65000000000000000 (131995*17) 3209637 5:=
 ((begin_rate ncO6 nA43).done (by decide) Kq)
theorem nlR7:Window 2 17 8 65000000000000000 0 2243915 2728331 0 0 ⟨10000,43309027234,16345,39493583510,0,0⟩:=
 buy nau3 (slim19 0x154a7c80393a708db8ffc1575e83986e8d87274c1757b7ac1c9d20ea2d7b38d811c038202063e9093800f2f7e57c7c7f83d78ec080194349154c69587675403c006a4ee7973c0d69b07cc18) Kq
theorem nlR8:Window 2 17 8 65000000000000000 0 2728332 2848658 0 0 ⟨10000,43309027234,16345,39493583510,0,0⟩:=
 buy nau3 (slim19 0xabab638210cd84bdd0378e2a1420fe3a605e6de0e114dd425c5905db8df50e2a182856a3e84b8b4123a64ec12e2e111ee75f25c50cf11a0385fdd966000e658af7600fb16f910f0801c6311b67445086460003df46b6fc4f9388e2a147cc18) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA46:Window 2 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,43309027234,16345,39493583510,0,0⟩:=
 (Window.joinL (k:=2728331) nlR7 (Window.joinL (k:=2848658) nlR8 (Window.joinL (k:=2968984) (buy nau3 (slim19 0x2dfcd84898a36167ea3f64a7510aff793e244c4855fd41291af0429ff7d4889bf214803efa430310a0065292093384e05ce48fd27c260d08747adae1296ec6a3b90f09141b241cda2846ea08a0df5f4229bb7406bf6a10e25784341ed083c0648192128403c3298c196c1f4f02185d1260f4180622cacb076e959115681839ea78d8a3ce41c341b0c4e2e20dbb9c8a253a906afbc8511af08341752c086064195dbecc3f49e0c5adea41dc870605052e0df5f82ef291c8683dc16e5db843065a0b2d3940165650575e6dc0a3ce82abbe3f84a75414ee13d42181a0a444bd20ee43050b89370683d827be8f002cacc139c88cc129d609b330b60772104cf50f102cac8264306480ee441313608003b9200069d768a847ea9da1485df8e35800ef461e39c620f8a04d190028b5169f01e3c0f097c06a5477d105ad58cea8a87cc18) Kq) (Window.joinL (k:=3089311) (buy nau3 (slim19 0x4a2b7638ebbbc1e4c3704586660c4b0f761d777051f2399075dd802059e7706800ca15d6054fd3403f5fd0801db3e6080f61a529d60062786d0c26161fcdd0006f851) Kq) (buy nau3 (slim19 0x1be9ae884c26e002bb5af22613413a20085d146ef8010292c02b6ca2e235bf10001f2e18f2fbfdfb849d405fe86ba656161fce47446d336) Kq)))))
theorem nwA4:Done 2 17 8 65000000000000000 (131995*17) 3209637 6:=
 ((begin_rate ndo7 nA46).done (by decide) Kq)
theorem nA49:Window 2 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,46188531162,16853,40626038340,0,0⟩:=
 (Window.joinL (k:=2728331) (buy nau3 (slim19 0x24d5971851f6e1bb109f8ed5f67731200872cb5af801d69ef2ad108cefce8b280024b90337b42df628da403a5c71b487973c0f5e48875c3) Kq) (Window.joinL (k:=2968984) (buy nau3 (slim19 0x1f620d704e2e213f44a9b8c5d40986200867219da00158c5fd332c48e6bf05c8001e2ce5abad6971b3a5803a5c6b23e5e0144ea8a87cc18) Kq) (Window.joinL (k:=3089311) (buy nau3 (slim19 0x15e373f24716b08d48ec11aa8883839eef08e2d416cefa38238b602b9c499f672526e0a0206a9843d8019bb7a4adc4f726039034803e23ad9530fac56b5780728482fbd612cfd0a950875c3) Kq) (buy nau3 (slim19 0x1c38548846b720028433210bfa6fe5a0085aaee52000d0833338abb5d2fb1b290017c6313f5b3119e125805998652167dd0f0d425066c88) Kq))))
theorem nwA7:Done 2 17 8 65000000000000000 (131995*17) 3209637 7:=
 ((begin_rate ncO7 nA49).done (by decide) Kq)
theorem nA5c:Window 2 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,45961718402,16585,40701102146,0,0⟩:=
 (buy nau3 (slim19 0x2cfbeca44e2e217ecb332c882b8b6a20087dfa304801ce94cc13825a20a4b177001cee83c2dae832e57bc02fe8696389ce9ccea8a87cc18) Kq)
theorem nwB0:Done 2 17 8 65000000000000000 (131995*17) 3209637 8:=
 ((begin_rate ncO8 nA5c).done (by decide) Kq)
theorem nao1:Info 3 17 8 65000000000000000 64938829688472037 64790781526 ⟨8,30,6,1,2,88411⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,424,7175427,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA4L:Window 3 17 8 65000000000000000 0 2243915 2487678 0 0 ⟨10000,35698993494,14979,35582839668,0,0⟩:=
 (buy nao1 (slim19 0x6d989304bd46c34c1e8345ada4195bd8322b8898c2b655694d2045d475b789efe02c99eec84bb5e154838ca23f668a21cba19108ec4cfc856880b542475abcc3c9181136c6ec1c64388197bfa0d3fd43cbe05b4626c81c58dfc42d6d20d29e45c14d200614059b8976bc2c9c56304423a144ec2e81e48c09296b060d3fd0417090f05ada41cdb094025dae0c8c6b720f2460561d68705ada0269eb0b81e48c120b49a407922504063f5963323cbea0c8e35b1f780355e5c4e39328d21948fe0050b473fb2a86998b538039f48e3f287a1bd27458afc80) Kq)
theorem nrG1:BoxEight19.Tariff.Valid 17 3 ⟨14,7405,2595,0,0,0,0,14979,1979894262⟩:=
 ⟨nq3C,by decide,by decide,by decide⟩
theorem nCe5:(Start 3 17 8 65000000000000000 2243915 2487678 3 ⟨14,7405,2595,0,0,0,0,14979,1979894262⟩):=
 begin_rate nrG1 nA4L
theorem nlR1:Window 3 17 8 65000000000000000 1 2243915 2367352 132178 153592 ⟨10000,37379706070,14915,37491888236,1979894262,14979⟩:=
 buy nao1 (slim19 0x36a5b7de601491ab0f9bb2ede50d078fa696d93065b5112cb219a3196daaa56b4e18299f132a2e80bc3e8a39481445b9822bc9f5a42c8894304d55415a28d6c257ea8a806bcd122958517cb6948c9b0277b0f7443f59131beb1220ced093d2e860fd1704763590079dba226eb8d03a95e1095f57d1c1f007fa4d6a8d79843d4d4c3c671c41d644a78313640e110c15176f286b807f90b2198333ce848545d0185d100227d690b8e05bb12bf50576e0a508c9b02936fad8419da135c257a1e76e090ed7940e0f8043811500671c41fab15c42ede40ed8fa661517406f42c92095fa834194968419d8186c46181c1f00b7b927a0bb79056d81a904afd02964a5701c1f013f53708095fa09c358d40257e6731afa3e2263dbe7432bca5627e6fcbbd26148dfa60ac0033d9071dd36388bf1e94f006780d8192e6fe562618a5d1c9b728a3a03527458afc80) Kq
theorem nlR2:Window 3 17 8 65000000000000000 1 2243915 2367352 153593 175007 ⟨10000,37379706070,14915,37491888236,1979894262,14979⟩:=
 buy nao1 (slim19 0x164c9249275e9887e9d878ec3782efe38dc4ebd20e9fbb7613af4dc163864f5adecccc60d376b410528fa336e020dce7dd8803df12cba3afc018cecc8a00874199cce89c02ac414e895cad49db5618927458afc80) Kq
theorem nlR3:Window 3 17 8 65000000000000000 1 2367353 2427515 132178 153592 ⟨10000,37379706070,14915,37491888236,1979894262,14979⟩:=
 buy nao1 (slim19 0x3678ac1c601491a9a6ccb2ede50cfc457896d930655aa07cb219a316991da56b4e1812f1fb2a2e80bb88d801481445b3d22bc9f5a42c5aff904d554158bb828257ea8a74fb571229585121012c8c9b0274d1a2e43f591304e23520ced0931a2740fd1704706b6b079dba2240442c3a95e107ea7f51c1f007ee9c388d79843cef67bc671c41d35267a313640df95ec5176f286ac223f8b219832dd34cc545d0182cebc227d690b75c9d312bf5056aab1c08c9b028d477f4419da132a68fc1e76e09051b2d0e0f8043f708b8671c41ff33d502ede40eff8d5a151740708d249095fa834ca2b90419d818cae1941c1f00bae05f60bb790588438404afd02a45cc301c1f0146a4510095fa09ff56c20257e5d3cfb4113c33519a0273e889f73a201c46e148def21188033f109080acdd768f1668006bfd38b7fec8e260d00868489d93fab9e3d27458afc80) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA4M:Window 3 17 8 65000000000000000 1 2243915 2487678 132178 175007 ⟨10000,37379706070,14915,37491888236,1979894262,14979⟩:=
 (Window.joinL (k:=2367352) (Window.joinN (k:=153592) nlR1 nlR2) (Window.joinN (k:=153592) (Window.joinL (k:=2427515) nlR3 (buy nao1 (slim19 0x36941430601491aa825382ede50d0323fe16d9306591a81cb219a31851fe856b4e1820be6b2a2e80bbf76939481445b7483949f5a42c76bcd64d55415999da0257ea8a7bf1b59229585158d3248c9b0276913be43f591312e7e120ced0938aa0f8fd170473f1ca879dba225c8d5c3a95e108cd8941c1f007f5bb108d79843d289784671c41d51dd94313640e07cb7b176f286b362138b219833178790545d0184a441827d690b84905c12bf505721d4808c9b029109134419da1348c3a81e76e09050cb90e0f8043ce7e98671c41fdd9d202ede40ef3fef4151740702a38e095fa834953c68419d818ae96781c1f00b9ef23c0bb790580460104afd02a029c501c1f014475c4c095fa09ed74660257e589745df3595207f542c642ed171d70e73fe148df5f9068033f9edbdf5ca09cbf8cfd006a2b00e6ee7f2a74e48862c09c9a1a9375d27458afc80) Kq)) (buy nao1 (slim19 0xc35f85e9587bc5468b48493a2c239207b23d83d0e78ed95189b20595858c093a2c214023dc313640c0e876a0c4d9c4972cdbe8fd5e014219436e8519cc597336038ddf09bc00397e4a10ef7644e7a4d3f808177fe955d4b733abd4e7958a975fb4448d27458afc80) Kq)))
theorem nA4N:Window 3 17 8 65000000000000000 1 2243915 2487678 132178 166048 ⟨10000,39111810588,15486,38109722950,2116254874,14915⟩:=
 (buy nao1 (slim19 0x136eb3b421eb67cea3b6deadbc73bae00485c8e6cfd1337d600896fc2b900112eba8e9b0fd891fa2ef0023e5e29570e722a1b5e265507fcd069b5c4cb8486d178) Kq)
theorem nA4O:Window 3 17 8 65000000000000000 0 2487679 2728331 0 0 ⟨10000,36554605494,14643,37234878616,0,0⟩:=
 (buy nao1 (slim19 0x6de8b064bc6f033f8091058acb187e09aa2990f0b8024b69365c8560b1f309018a280b33c6428181288d6941e7b5888651178ddafc3e44891863c241c2d40362c5650c9d8b961365c859346cd08503026cb8d30376be1089ce66162b206e1b37c0850302cb025f02c564121d792c0b1586045704e48e5b63442088e7c3c700038dd56fa551c84014a867004e3218067846573884002ab88ba256cfc912b470afc80) Kq)
theorem nrG2:BoxEight19.Tariff.Valid 17 3 ⟨14,5357,4643,0,0,0,0,14643,2097897044⟩:=
 ⟨nq3D,by decide,by decide,by decide⟩
theorem nA4P:Window 3 17 8 65000000000000000 1 2487679 2728331 132178 167931 ⟨10000,39111810588,15486,38109722950,2097897044,14643⟩:=
 (buy nao1 (slim19 0x540e02809245231724408607ed4403c008a304d2a00177c4ad6b1b5817dceab9002f7271ae301632167c9c6c8c8805a77013cdb67876a59) Kq)
theorem nA4Q:Window 3 17 8 65000000000000000 0 2728332 3209637 0 0 ⟨10000,37091527560,14820,37388970120,0,0⟩:=
 (Window.joinL (k:=2848658) (buy nao1 (slim19 0x15c0ef702591189f4df46911368484b75187af222078d38036a480e66937617e7f8648d4d18a3ed82af8eb7c444da11dac60c1b5240721adde0a3ed82b12d34036a480f4d6bf40da92236225b44b9ed6401a058bcc30198018736fc0381b33e212bba00216c5d138202462427402afc6e6b76167b4f5e48875c3) Kq) (Window.joinL (k:=2968984) (buy nao1 (slim19 0x1586d563251198956428f0fe2f83f4cce1869e9219f742822a5d40a278fb40fe2f83ae1903054ba812c56a18152ea271127f88303b60692038c30e447001c46b405c01cd337ac1a10023a75513f03c35af71c0297c6e7a15e0144fe2fc875c3) Kq) (buy nao1 (slim19 0x18153e47283838a7fc271913cac47afa73c72e9c1db818562df720bd387c1113ca846e65d705bee4188a3cbc16fb837696e5218887178ba038d9628ee00289f7c047b23dfd5b170d802ad4986e2f546d119d002540718017973c113cac8bed0) Kq)))
theorem nrG3:BoxEight19.Tariff.Valid 17 3 ⟨14,5180,4820,0,0,0,0,14820,2108903580⟩:=
 ⟨nq3E,by decide,by decide,by decide⟩
theorem nA4R:Window 3 17 8 65000000000000000 1 2728332 3209637 132178 166762 ⟨10000,39111810588,15486,38109722950,2108903580,14820⟩:=
 (buy nao1 (slim19 0x144a931e235fc90d0ca7e69d16377d40055f5275cf080ccfe0089d8f24a8013adfe53c65bbe30ce1d8802c3d03c011fe9b4720a264ac86a136bf324d43ec6e06f) Kq)
theorem nwz6:Done 3 17 8 65000000000000000 (131995*17) 3209637 3:=
 (Done.join (((nCe5.step (m:=175007) Kq ndo4 nA4M).step (m:=166048) Kq na8K nA4N).done (by decide) Kq) (Done.join (((begin_rate nrG2 nA4O).step (m:=167931) Kq na8K nA4P).done (by decide) Kq) (((begin_rate nrG3 nA4Q).step (m:=166762) Kq na8K nA4R).done (by decide) Kq)))
theorem nA4Y:Window 3 17 8 65000000000000000 0 2243915 2728331 0 0 ⟨10000,38126350382,15183,37471534192,0,0⟩:=
 (Window.joinL (k:=2487678) (buy nao1 (slim19 0x1a6004192d6478c136bac14a20857b852a4948ea276bc86442068117e85261ce2d87a430778c61383450d4305288215c6f42c2103408b98dd10c613834ff917842068131047c41081a55ab9587fd3d8c97c2058e4cc01b8038c8ba97c77caed40da2b804fc5b55aa7fdd9de264035808d41f7d9141291d4afc80) Kq) (Window.joinL (k:=2608005) (buy nao1 (slim19 0x6f187d38bf1ba3484e3e059eee18beee782a27f8b9dcef893ac4056e230c892242286b92084373212b369f51eea18898c6960e0d503ec189dc652cc1c6044c42cf770cb1370e13ac4059a2454086e6426ea030838354108c3e22167bb06dc0905086e602c458d402cf7411c64e980b3dc5e16911ed326535fb2088ea4f7c5803ade6857c82f18ad63f8b8052306d986094b86e2e0030f08cc2c77a2492f864afc80) Kq) (Window.joinL (k:=2668168) (buy nao1 (slim19 0x6feb85f0c1aa634e3afa25b23018e8f2b82ab868bb01d0f13efa8575ee1889418e289ef6c6445a412c796101f54088a0117a8e3d783ee521dc668761c6680542d9180cae645e13efa8595a56c088b4826abf85c38f5e105f0c0216c8c06bd5da1088b482b0176c02d91812c434ec0b64657c5dcb548104f35fa088ec204c9003caf401cc0f49c5c7afbc8058f24fddb259d6bdbf403b9c8f6d5862e5d33964afc80) Kq) (buy nao1 (slim19 0x703d528cc2e8e350753fe5bb8e18f820b22afea8bb65ffc9410705786453c950c628ad42c644caa12cc01881f87888a0e5090e54e03ee089f0673001c5e6e202ddc70ca75f2d14107059092768899542675fb6c39538103ca0bc16ee306a7ccb90899502bab82602ddc4131f6cd40b77051ed1469302bda0ffa088ecd8d80003d85b6514cfab99020245005e1dc0a86854da428a404120911528af37535900afc80) Kq))))
theorem nrG7:BoxEight19.Tariff.Valid 17 4 ⟨13,4147,1744,1593,923,0,0,15183,2075828784⟩:=
 ⟨nq3F,by decide,by decide,by decide⟩
theorem nA4Z:Window 3 17 8 65000000000000000 1 2243915 2728331 132178 168113 ⟨10000,41659355042,16345,38571602330,2075828784,15183⟩:=
 (buy nao1 (slim19 0x4f29a838898518913c853bb3573437c0089965bc90013011731e092def945c0d002562fe451b20f93a5598689c80cb7752e40ce4787355f) Kq)
theorem nrG8:BoxEight19.Tariff.Valid 17 4 ⟨13,2627,1567,2278,1250,0,0,16345,2160449410⟩:=
 ⟨nq3G,by decide,by decide,by decide⟩
theorem noL3:Done 3 17 8 65000000000000000 2243915 2728331 4:=
 ((begin_rate nrG7 nA4Y).step (m:=168113) Kq nrG8 nA4Z).done (by decide) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA40:Window 3 17 8 65000000000000000 0 2728332 3209637 0 0 ⟨10000,35315888168,14004,37853792315,0,0⟩:=
 (Window.joinL (k:=2848658) (buy nao1 (slim19 0x59783cc49ad222a47b52248db613e9be8d2226d0957e5040feffc45d80388766482078d38036a480f031c30190b686e512440b62443246a68c51f6c16b3a92a246db0a22e83d0feff8476b18306d4901ee8386c2d8900d15156a1236d05625a6806d490225541b8246d80e5297ac091b6236225b44b9ed6401a088bcc30198017b5a71a45d25ca70ab1e00216c5d138202462427402afc6e6b76167b4f5e48875c3) Kq) (Window.joinL (k:=2968984) (buy nao1 (slim19 0x27ebb5f243c870f67ce10196b28570197008790c19c762ac21e4228ef50f8af4909d2aa020c433d18801f78cc1a4d999d8777e6e8022aaa625826204d8d30025f06d8a25e0144fe2fc875c3) Kq) (buy nao1 (slim19 0x96ceaf90ed2602c41dcb03b49833827a6fb68d33426a010d64a500002e7b1a06b954d7faa8b9d0023ccb51498c795e33ec01ec46c4b27973c10acb0875c3) Kq)))
theorem nrG9:BoxEight19.Tariff.Valid 17 4 ⟨13,3327,1335,2669,0,0,0,14004,2105233255⟩:=
 ⟨nq3H,by decide,by decide,by decide⟩
theorem nA41:Window 3 17 8 65000000000000000 1 2728332 3209637 132178 169039 ⟨10000,36921857314,14489,38570538475,2105233255,14004⟩:=
 (buy nao1 (slim19 0x14eca6fe24914984230f9390bad87f4002f9534100216937e008a2acf490015fb6b5443d3ad17a9b860030293ee2ee8810ae92e06810885936b5b08db6786f851) Kq)
theorem nwz9:Done 3 17 8 65000000000000000 (131995*17) 3209637 4:=
 (Done.join noL3 (((begin_rate nrG9 nA40).step (m:=169039) Kq ndo6 nA41).done (by decide) Kq))
theorem nA44:Window 3 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,43071899184,16344,39031520000,0,0⟩:=
 (Window.joinL (k:=2728331) (buy nao1 (slim19 0x84a394a8da920253ab33836a4822af11dd5d8a07ccd2010bf6a6df80221c9cf88870f8cdc90cd802152a977f6446ff729002be86e30c7973c0f5e48875c3) Kq) (Window.joinL (k:=2968984) (buy nao1 (slim19 0x13b1ef0f223428887cd880ea8a439b80d1c61b9a179b6e6827171093003740ea8a034c714c84e2e010c02e1c138b817ed30ee680dca35f2038b2a5e2600142a62f60532a432082d7001c13818cd6ccce89520030c4689ae6167b4ea8a87cc18) Kq) (Window.joinL (k:=3089311) (buy nao1 (slim19 0x56b709dc9b6b029adaef04a99c13ffefcc23bf0099485f59118904948b190828d022f6a3c83e2ac10a481911d87887e6d9e40dfcd43bdbb88069af21c40645e31bbd0d4981fb17500863970130ae1142e7151e850d14158bb60c254ce09ef7e92111890493576f87c558218d06f437f340f4814e618dde06ea6eb20ae11031c3a7e04a99c1644125c1f15609f0cd1a0c6ef0474ac2504a998206edc6818ddc0f34537406376000bdc5b289421e20a0c8b4258320013d272a18b89ed3497e47802ca318e346e4346c21006cf079a7b788c64f273c7cc18) Kq) (buy nao1 (slim19 0x2014e454389260c39dbeb1536e0435abf407124c14ab59081c4920028433210bfa6fe5a0209ede9f9800d56acaa6cad87c3f8b828017c6313f5b3119e125805998652167dd0f0d425066c88) Kq))))
theorem nwA2:Done 3 17 8 65000000000000000 (131995*17) 3209637 5:=
 ((begin_rate ncO6 nA44).done (by decide) Kq)
theorem nA47:Window 3 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,43306518064,16344,39492600000,0,0⟩:=
 (Window.joinL (k:=2728331) (buy nao1 (slim19 0x120e5a9e1f4bf07d2bfeb0d69b034f58d48596b415ad2e0823c48087272a90d69b030a801f047890110a7dec11e240ea2d7b38d811c0382038a3bd5ae000fe3f8ad754237705470100194349154c69587675403c006a4ee7973c0d69b07cc18) Kq) (Window.joinL (k:=2788495) (buy nao1 (slim19 0x5168889c8eb142670976a432641216879c1f79f087a6ac70eb05c3f4d0db46d1e21d63a7e6325cb0d9090c7171528637c1958a7df82d3b1dc44b8b0145cedfc21932090ebc760eb0583f7f775864b941b4a5e1c29f7e0b6f9eee10c9904ce10aa064b9020c12958219300e732d640864c11c43eeadfc93d2c9a088abe06148010ec73d9c36b4f2a236d5801bd0c89f9e10da0b57403bf06a9be6da42ce2a147cc18) Kq) (Window.joinL (k:=2848658) (buy nao1 (slim19 0x4fde475c8eb1425aae53e4326411b35bfd1f79f0848a5c38eb05c3dbd31986d1e21c9abb54325cb0d2b83fd171528604e0d48a7df82ba0a3fc4b8b0138d88d62193208b7bdb90eb0583d9bc08864b941ae454cc29f7e0b9b72a810c9904f9f581064b90225e67a8219300f5dddf00864c002aca1f4f966b8c3a088a8cde3f80109169c87b340e3a175bd802409a5286778dadc99406a10756667d9cd0e2a147b160) Kq) (Window.joinL (k:=2908821) (buy nao1 (slim19 0x12efd84421bef882abc8d0e766c36ed855c606ac1643aa9e26912089c4b250e766832c6dc784d22411f1efac13488001a4504a4daf9dd8a038ac5352900131f65bfaac16c31fbf510027175f073465b726c840690476ea77bd2f4e766c7cc18) Kq) (Window.joinL (k:=2968984) (buy nao1 (slim19 0x23a4f1383f61a0d8ba9fe17c4984a6283187ec34167ce6401fb0c000a63b81ca9ba5392020b0cf2a680160ec4c3cc3cd20a7c1fa8028c4f0947b0ecf413b406a70769e27a3044edae47b160) Kq) (Window.joinL (k:=3089311) (buy nao1 (slim19 0x16018aae277250abe3eba933e0053ddd6f09616e28e4d5f0491ed13ed61952399189b42f021151684b8d5f1086b2024bcaf3c416c711d9551a1fbfe88aa2a5c8f64cc433d6c14774d42094bf3039ba00fc5670d1be6b07a03b028d78343aee10f867e861c6d358e3207a0db1b17d180d8069666a48b8b98329fccb05883a184636ae2a5530b9e4f6914345058cc3f8899f002a532ad0491ec14203b9c22a2d098fb7b2105b1848aa8cb87b2642270cfec39ba0104921821af0607aeb6f50c81e839d7bc885c5cc1b27158c2a5520cb75f1c133e005f15f4608a8b02c5db8f83d93014af4b3c1af0609a6130c0b8b904830a7a04cf8021ee1ca81ec9810157e100b8b807b81aa603d9303c3b66400f648148b434c7f80138dc634bd103ab443651802ca89ae5e8237c7f5a006c94798e67973c0f273c7cc18) Kq) (buy nao1 (slim19 0x263b18e8442a00e83e99e198fc04f5e0e608854017951030221500039d3255dbebedd82020bdbe2e7801b6f3f4b53c368c0761540032e0f9fd430ea234d7406c947ab39755b04ff9dc7cc18) Kq)))))))
theorem nrH0:BoxEight19.Tariff.Valid 17 6 ⟨11,1521,2124,1030,463,1154,370,16344,2160360000⟩:=
 ⟨nq3I,by decide,by decide,by decide⟩
theorem nwA5:Done 3 17 8 65000000000000000 (131995*17) 3209637 6:=
 ((begin_rate nrH0 nA47).done (by decide) Kq)
theorem nlR9:Window 3 17 8 65000000000000000 0 2243915 2728331 0 0 ⟨10000,46188531162,16853,40626038340,0,0⟩:=
 buy nao1 (slim19 0x33a1facc4f054203ffb2e12d7e53462008bbd82d38023e06f5220ba3c13ec03e801ab06d79c7f18bcb5780239c677887973c0ed0fc80f6c) Kq
end Aster71.Contact.BoxEight19.Red19
end
section
namespace Aster71.Contact.BoxEight19.Red19
open Swell MarkMove18 Disc18
open BoxFlight19 (Window Low buy conclude naked)
theorem nA5a:Window 3 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,46188531162,16853,40626038340,0,0⟩:=
 (Window.joinL (k:=2728331) nlR9 (Window.joinL (k:=2968984) (buy nao1 (slim19 0x252b63c040a760e3aae93183ec04f18b808814ec16655f102053a1713f9d963268882ca020b79062f801804843836c769ab46be4001f6dfac71ccce512790038546a9a864ce28f273c7cc18) Kq) (Window.joinL (k:=3089311) (buy nao1 (slim19 0x56be44e89b6b029b14dc44a99c1401bfeb23bf009956e68111890494ff884828d022fa49203e2ac10a655451d87887e7c4510dfcd43be3110c69af21c44138631bbd0d4b5b3317500863a5d9f0ae1142e78c6f050d14158f759e254ce09f1615a111890492efc007c55821897b9437f340f46214418dde06e9599f0ae11031b9fc004a99c163ea3401f15609edbd240c6ef0472f3e504a998205fa35018ddc0f2c28280637600c04286a6a67280fa0c8b433f470013d0beecdd2ffcfaf1ad9802c3fdc6bc83fe9c2af806b5c7938a780610f273c7cc18) Kq) (buy nao1 (slim19 0x7ea501a8df4c43043dc6853bca109ea9161be98051e067606fa600209cc8bf4800cd5e5e602ddcef3bcdc200173585908302a6695dc05998652167dd0f0d157c66c88) Kq))))
theorem nwA8:Done 3 17 8 65000000000000000 (131995*17) 3209637 7:=
 ((begin_rate ncO7 nA5a).done Dp Kq)
theorem nA5d:Window 3 17 8 65000000000000000 0 2243915 3209637 0 0 ⟨10000,45961718402,16585,40701102146,0,0⟩:=
 (buy nao1 (slim19 0x8126b5e8d07b024fed8c4341ec17ecb332c882b8b6a2010b919eb2001c397df75bc3534413db0801cee83c2dae832e57bc02fe8696389ce9ccea8a87cc18) Kq)
theorem nwB1:Done 3 17 8 65000000000000000 (131995*17) 3209637 8:=
 ((begin_rate ncO8 nA5d).done Dp Kq)
theorem no3F:Low 0 17 8 65000000000000000 (131995*17) 3209637:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwz4
 · exact nwz7
 · exact nwA0
 · exact nwA3
 · exact nwA6
 · exact nwA9
theorem no3G:Low 2 17 8 65000000000000000 (131995*17) 3209637:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwz5
 · exact nwz8
 · exact nwA1
 · exact nwA4
 · exact nwA7
 · exact nwB0
theorem no3H:Low 3 17 8 65000000000000000 (131995*17) 3209637:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwz6
 · exact nwz9
 · exact nwA2
 · exact nwA5
 · exact nwA8
 · exact nwB1
theorem ngh2:naa5 17 8 65000:=
 by
 refine conclude (j:=3209637) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨5746,3271,5705,79,3224290,75981819033729⟩,⟨3545,2060,3531,49,3259975,11518079189387⟩,⟨1747,1021,1745,24,3337591,690890160250⟩,⟨1200,720,1201,16,3521812,165506876535⟩,⟨629,395,635,8,3914513,14239231195⟩,⟨2916,2005,3111,39,4457150,9055498402507⟩],by decide+kernel⟩
 exact⟨no3F,fun _=>no3G,fun _=>no3H⟩
end Aster71.Contact.BoxEight19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
namespace BoxSail19
open BoxFlight19 (marked_fail agree_total_le pole_gap)
open Scalar7109.Discs DiscMark18
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}{H:Form k}
 {b u W d i j n a r p o f g w c L h t m s:ℕ}
open BoxEight19 (Desk)
variable{v v':BoxEight19.Tariff}
def Start(d b u W i j n:ℕ)(v:BoxEight19.Tariff):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:Scalar7109.Discs.Biv k)(L h s:ℕ),Fits fam 132178 →
  924≤h→h≤1107→i≤L→ L≤j→(131071+h)*b≤L →
  Desk ρ fam P b u n L h s→v.Cap ρ fam P→ Stock ρ fam d b u W L h s
theorem begin_rate(hv:v.Valid b n)
  (hw:BoxSail19.Window d b u W 0 i j 0 0 (v.rule b u n 0 0)):
  Start d b u W i j n v:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 exact⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,
  hw _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp[BoxEight19.Tariff.rule]⟩⟩
theorem Start.step(hprev:Start d b u W i j n v)
  (hb:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (hv:v'.Valid b n)
  (hw:BoxSail19.Window d b u W 1 i j 132178 m (v'.rule b u n v.c v.w)):
  Start d b u W i j n v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
 obtain⟨Q,hQ,hg,hr⟩:=marked_fail hcap
 rw[Nat.zero_add] at hr
 have ho:132178≤height 132178 Q:=by
  simpa only[hg,mul_one] using height_floor hQ.ne_zero 132178
 have hu:=agree_total_le IRSProfile.card_index hQ hg (grid ρ) (word ρ fam)
 have hn:height 132178 Q≤m:=by
  by_contra! h
  have hy:=Nat.mul_le_mul_left v.w (show m+1≤height 132178 Q from h)
  omega
 exact⟨1,_,_,agree_le hQ hg _ _,linear_mark hQ hg fit ρ,
  hw _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩
def Done(d b u W i j n:ℕ):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:Scalar7109.Discs.Biv k)(L h s:ℕ),Fits fam 132178 →
  924≤h→h≤1107→i≤L→ L≤j→(131071+h)*b≤L →
  Desk ρ fam P b u n L h s→ Stock ρ fam d b u W L h s
theorem Start.done(hprev:Start d b u W i j n v)
  (hw:10000≤v.w)(hc:10000*(262144-178286+132178)≤v.c):
  Done d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
  ((BoxTiny19.fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index (by rwa[zero_add]) (by rwa[zero_add]) P)
theorem Done.join(h₁:Done d b u W i t n)(h₂:Done d b u W (t+1) j n):Done d b u W i j n:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 by_cases h:L≤t
 · exact h₁ k ρ fam P L _ s fit hf hh hi h hd hq
 exact h₂ k ρ fam P L _ s fit hf hh (by omega) hj hd hq
theorem pack(hu:u=8)
  (hp:∀n,(u+2)/3≤n→n≤u→Done d b u W i j n):Low d b u W i j:=by
 subst u
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
 obtain⟨ν,hn,hn',_,hh⟩:=BoxEight19.basis (E:=E) ha.prime.ne_zero hu hm
 subst b
 exact hp ν.degree hn hn' k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (altitude_degree _ ha.prime.ne_zero) (fun _ hv hc=>BoxEight19.Tariff.apply_cost hh ht hv hc)
end BoxSail19
end Aster71.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq36:Hexa18.Net 132178 15 6633 3367 0 0 0 0 14807 2024357585:=Hexa18.naa4 0x4003b2e4000001f402401e4494000013880600496dc4000039d700400305100000027101c012bf080000138804802abae8000039d700c0070808000009c4004001ff78000003e800c00574c800000d27004001a7b4000004e200c003f9340000138803800e4ca8544c78e9014004e528363026ab0040009c4000001388 (by decide+kernel)
theorem nq37:Hexa18.Net 132178 15 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x380368a1c00001e3f03402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
theorem nq38:Hexa18.Net 132178 14 3905 2097 1516 966 0 0 15545 2094212832:=Hexa18.naa4 0x98091a20c1cdc4e752001b64788551d2bb72901f331d0592db8800b408755841b8879a01040a8931418e0cff6060039379803ec54ae0040022d68000003e8004001cbc0000004e200c0048788000011e300c0043204000013880040012b580e70070f00800212402fdc0bd80040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq39:Hexa18.Net 132178 14 2764 2110 2006 1114 0 0 16344 2160360000:=Hexa18.naa4 0xb40a5fab028c068221dc1b58dd07a4111561841391a705a71014201c0163a2006b012c21040b4cbc034a0cbea02c0199f2804742a4d0040023e1400440405004001e7c0000004e2014007883800001fec00c00443b00000146e00c00384901ee01782004000f9d0193007d6004000a370000012a2 Kq
theorem nq4a:Hexa18.Net 132178 13 3118 3250 1390 852 0 0 16344 2160360000:=Hexa18.naa4 0x1dc1ac6d9838c11a8c0b408ea6780f107b6805403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c Kq
theorem nq4b:Hexa18.Net 132178 12 1916 3044 833 0 957 503 16344 2160360000:=Hexa18.naa4 0x1c015e4240000138801c014a834000014d900c0082a38000009c40040024ea4000003e801400aeb3c000014d9004001e7b8000004e2014007881000001fec00400165bc000006f300c003a7f42c6014fa0080020120376c0dfc004000a6c800001237 Kq
theorem nq4c:Hexa18.Net 132178 11 1 0 1575 1842 1669 0 16928 2237509184:=Hexa18.naa4 0x1340f3d62cbd20df121040cc6cfcbd20b80204802d57e4175c42cf07c04d96e42eb8721606c038f34c4a007846054020c124102c85ae00c00488f8000013de0040011e68000009c4004000d3200e640cac0040009ef000001332 Kq
theorem nq4d:Hexa18.Net 132178 10 0 0 0 0 2927 1219 16585 2192175794:=Hexa18.naa4 0xc0083d60000009c40ec08d25182238dfe91340b6add839092483004001ee78000004e2004001c9580000056600c00493e0000013880140051b240000327f008001ba10130c16de0040009c4000001388 Kq
theorem nq4e:Hexa18.Net 132178 15 7207 2793 0 0 0 0 14935 1991274561:=Hexa18.naa4 0x400397fc000001f402401d526c0000138801401036f800000ae9004002ef580000027101c0124178000013880480291c0800003a5700c006d238000009c4004001f0c4000003e8004001f0c4000003e80040019ebc000004e200c003de4c000013880240088fc812505475014004af5812502d650040009c4000001388 Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4f:Hexa18.Net 132178 14 3611 1559 958 871 681 0 14940 2064818736:=Hexa18.naa4 0x6c06210180b78399f0080067ba0000004dd1480fa167020fcd5060b4082437811247b1c0e8090e7a405c4bb3f1040a1ad100710d28f0040021f64000003e8004001bfb0000004dd00c004e47800000fe500c0041a1c0000138800c003523820b0172b004001054812fc06670040009c4000001388 (by decide+kernel)
theorem nq4g:Hexa18.Net 132178 14 2008 2496 961 1018 852 0 16345 2160449410:=Hexa18.naa4 0xb40a5102020c069421dc1b36ce0624114b60b4090d7c4213878d0018012862c040410d51040b3b27022a0ce8a02c0196c8000b42add01400aef60000014cf004001e7c4000004e2008003034400000cc500c0043310000014cf00400136c00e500715004000ffd81b740715004000a67800001241 (by decide+kernel)
theorem nq4h:Hexa18.Net 132178 12 1487 2597 0 447 1694 387 16346 2160581588:=Hexa18.naa4 0xb408dea000d187bb00a808260540b2475551040b0f0240020d3920040024e0c000003e800400241f000000401004001e688000004e201400763d000001fed00c00442a400ac13da00c003ab84326013da0080020720359c0d3c004000a0280000130b (by decide+kernel)
theorem nq4i:Hexa18.Net 132178 15 7511 2489 0 0 0 0 14937 1974342786:=Hexa18.naa4 0x400389e8000001f402401cfac80000138802401cfac800001388004002e5d80000027101c011fef80000138800c006bda0000009b900c006b63c000009c4004001ec04000003e8004001ec04000003e800400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4j:Hexa18.Net 132178 15 6952 3048 0 0 0 0 14878 2005978127:=Hexa18.naa4 0x4003a3f0000001f402401dbe000000138801400f300000000be8004002f7500000027101c012794000001388024014ea3800001d0f00c006ea20000009c4004001f580000003e8004001ef80000003f8004001a2b8000004e200c003ea400000138801c006e0881aa43f5d014004c74022402a680040009c4000001388 (by decide+kernel)
theorem nq4k:Hexa18.Net 132178 15 5357 4643 0 0 0 0 14643 2097897044:=Hexa18.naa4 0x7006be6c800003933024020c8f00000138802001acc200000131101c015b5f00000122301c0144b5c000013880080052e440000065b040025572c000039330040022758000003e80100075300000013110580239340271477fa00c00435040000138802400a981885f03ec70140055cc885f017b70040009c4000001388 (by decide+kernel)
theorem nq4l:Hexa18.Net 132178 14 4955 0 807 1214 739 0 13974 1997853022:=Hexa18.naa4 0x3402d319400001b4b01000cf1d40000091900400307b00000027102801b776400001b4b01400ceba005400e6f06c0401f581ccc54d801c00dd3f800001b4b008003807800000919004001a2d8000004e200c003dcc00000138801c00729a814343c51004000ef40034009280040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem naz4:Info 0 18 8 65000000000000000 65000000000000000 64840919730 ⟨6,17,6,1,1,88298⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,255,4305257,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA5X:Window 0 18 8 65000000000000000 0 2375910 2819873 0 0 ⟨10000,37876790172,14807,38229683775,0,0⟩:=
 (buy naz4 (slim19 0x19ae563d2cc5e0bbe2e0d1459f0552abb209287a2632c28e411fd10e8a3831c7de875c616b0c35f83228eb085167c14bc310a208fe0836c8120c35f830da13b0411fc12bfa4501047e64722d3444abf08ea2058df04346002ee37b53b73223e96901f8047d2a996fbd5810578001fe48984ab804e5250d8afc80) Kq)
theorem nrL3:BoxEight19.Tariff.Valid 18 3 ⟨15,6633,3367,0,0,0,0,14807,2024357585⟩:=
 ⟨nq36,by decide,by decide,by decide⟩
theorem nA5Y:Window 0 18 8 65000000000000000 1 2375910 2819873 132178 172502 ⟨10000,41158719096,15486,40270108875,2024357585,14807⟩:=
 (buy naz4 (slim19 0x3b04a2586b1281675f48a2826f07cb0e960d6250252aca4835894a79d8250cd50aa0cb4020928dc0c800a925df90bee23a87e8ea001c42878d04ac602a570c63f8743148aa0fcc8c106f851) Kq)
theorem nba5:BoxEight19.Tariff.Valid 18 3 ⟨15,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq37,by decide,by decide,by decide⟩
theorem nA5Z:Window 0 18 8 65000000000000000 0 2819874 3260542 0 0 ⟨10000,41158719096,15486,40270108875,0,0⟩:=
 (Window.joinL (k:=2930041) (buy naz4 (slim19 0x10bbdce11e7c48735fd488d10b0308111f45719e13b7642022d7307a4aef10d10b02c5ff9a045ae40f1d1f38116b80005e3d90f67ba705a03898a2c78800b165f11d8e9a2e9f69ad001b5550af34c5cbcf61805fe86dc4f87bef0d109473480) Kq) (Window.joinL (k:=3040208) (buy naz4 (slim19 0x102d94551d75086f903b30c9fe02eea83dc5429c1314b43021aa5076799250c9fe02b176f78435480ec36a7010d5200293789f8db9e3e42038938e2f88009b987ac0ee97f48dceed80184e1dd3804d63a489c05cac6b0e287bef0c9fc46f851) Kq) (Window.joinL (k:=3150375) (buy naz4 (slim19 0x7d596688e40c82f9b48e45584a106e13d81c81904cd64930720600209c07ce1000bf62ec24cb59c35894f5001a40f8a6f89213d326005cc869372816f44d5ca06bc22) Kq) (buy naz4 (slim19 0x1c776fc8338c6078deb620ce318010a927e368012d510ee11ba6425ebc8e8021deb5a6b498ddfa84805fe86db077eb37ce7f606f64a) Kq))))
theorem nwD8:Done 0 18 8 65000000000000000 (131995*18) 3260542 3:=
 (Done.join (((begin_rate nrL3 nA5X).step (m:=172502) Kq nba5 nA5Y).done (by decide) Kq) ((begin_rate nba5 nA5Z).done (by decide) Kq))
theorem nA58:Window 0 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,41236439716,15545,39804739648,0,0⟩:=
 (Window.joinL (k:=2599538) (buy naz4 (slim19 0x4d34de688bab225aed0664421812619db12136c08f5e7bd102e5c45d807b87e0ac220072e03d516108a6d6a1dcea880a534a0e7a543e7b7178706a81e522666368130eb34f7f1a669871ec45f0cc648371f0d9462ca21aa407dc2fb110cdc41e416fe8063343108b12402fc321045529e16f9972228e0e0b0bb1e013967054d7e28895e3428ab03844789a13760f042210c094be784102e5846ebde987aa2c21bf5f4c39e94100641ae1b409079783570cc648396949785f6201b115ef82c4900cbaa8221470705f8826a095e302cb300884421814de01241ea8a09b9561a0da040486dc3005f62021ba2b5028e0c0fbdaf141108607621fd806d02037e2fb2028e081ac68ea00da040d0aff98036800d93dabba6ad4ce84a1489e183c4000bcc7871306428ce3ea3480194c37594d13a31b608040c46abc4979edcd69b07cc18) Kq) (Window.joinL (k:=2654622) (buy naz4 (slim19 0x48f11ff084e84214288103c6990f07c2d21b2f806b827d70c151c2f6f02985493c1496dde0243f508c1a95b0f1a603a157b0860a8c175c1ffc243f40922d22e0c151039bff8c0305400589ed4bf4000d1205452c9da314669bf0020d176d406c827be61006aa874f6d979edcd97a47cc18) Kq) (Window.joinL (k:=2709706) (buy naz4 (slim19 0x116e55751fb768783b9798d97c03294e3a85a9e41495f3a2243f507ffd9dc0d97c02eb1b628487e8101db9a0121fa00138d2bd577a6ed820389ee6530000d87db3be1f4d639dc177002043bda525af45889a4066e873587979edcd97a47b160) Kq) (Window.joinL (k:=2819873) (buy naz4 (slim19 0x4c937ed08baf024187ec041bbc10f4c2641ed0007eef7d50e61103b1fc5646ad121b65e1d6314cd0c9f35a71698885c68dc28a455429f4a00449f3412e01c2820dde0866ea000e61103b1b75a06299819a1701c291540af4b37a106ef04a17b4d0629981f5f27e820ddc0dbf8d300837600037ae79e2166b212088a208a6b800d543ef7afdaf3325ff9a80234731c30fff559714406960762fe979edcddd807cc18) Kq) (Window.joinL (k:=2930041) (buy naz4 (slim19 0x127fd6f221b5707f89c6f0e7254359ca3e0604f815c9c0e22686308716dbd0e725030f94fa84d0c410a46e2c134300000cee6f16c8594ca038a8c0337001063001fee8246d13574800283bc4b78188556c610069c07887b946b20e72387e6d0) Kq) (Window.joinL (k:=3040208) (buy naz4 (slim19 0x225f5bde3e7990d104614176d98484474c87cf30154471001f3cc000c481fdd3de48a62020ab044b3001232263a0916395db889700281e0c32fa0e68622b4069c077189946b20ea4647b160) Kq) (Window.joinL (k:=3150375) (buy naz4 (slim19 0x78d64bc0dbfec2dde78b0527f80fceff3c1b7fd0498c98106dff00209676305000a2dbe6c3a91bd45c84eb80163f3812778772e6020058686455177df28ce3d066c88) Kq) (buy naz4 (slim19 0x1a84b96a3005507098e570c01500109d8cf53000e08bb083c891f710805100190ee64ae853455d4c805ac465dea7649d4d816466c88) Kq))))))))
theorem nrL8:BoxEight19.Tariff.Valid 18 4 ⟨14,3905,2097,1516,966,0,0,15545,2094212832⟩:=
 ⟨nq38,by decide,by decide,by decide⟩
theorem nA59:Window 0 18 8 65000000000000000 1 2375910 3260542 132178 166094 ⟨10000,43816638816,16344,40730800000,2094212832,15545⟩:=
 (buy naz4 (slim19 0x127467d0209aa54fe67b2e5ec35a06400d6444ae3949be0c60088ecf559000d5b20bdd864e0a27bb02001dfa5a7f981e2532605c5b8c78c0a8146e4c39e066c88) Kq)
theorem nrL9:BoxEight19.Tariff.Valid 18 4 ⟨14,2764,2110,2006,1114,0,0,16344,2160360000⟩:=
 ⟨nq39,by decide,by decide,by decide⟩
theorem nwE1:Done 0 18 8 65000000000000000 (131995*18) 3260542 4:=
 (((begin_rate nrL8 nA58).step (m:=166094) Kq nrL9 nA59).done (by decide) Kq)
theorem nA6e:Window 0 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,45232216416,16344,41191880000,0,0⟩:=
 (Window.joinL (k:=2819873) (buy naz4 (slim19 0x73603360c97481e941d2c325d21ae51f9b1afa9806b2010a9bfa6a8014b51fd547f7a2a06dd2a00175c4d1a51f090d4e7402258645848f935ce2a147cc18) Kq) (Window.joinL (k:=3040208) (buy naz4 (slim19 0x22d8c3903e8bc0d336ab4177468485bf5a07d178154cb6301f45e150c0554252d426022020ad2dd3a001299f8e860730555b9ad5001de698a8e223c3c84b8037fc6adcb946b20ea8a87cc18) Kq) (Window.joinL (k:=3150375) (buy naz4 (slim19 0x2061cfe63aef60c4b878d1619c043d7cca075dec13c68ed01d77a0019dc488fc5133eba020a147894800d6f2a3b9aca9c2d38496801d381b5c1cd8e7a689805e5c6b535832ac8dd0006e06f) Kq) (buy naz4 (slim19 0x1c724c46337d6078eb6f60cdf58010a8f7d1a8012d1983c5937cfcc58b2b0021df74b71139a6e8ad80618c6e420811584e7b286f851) Kq))))
theorem ncP0:BoxEight19.Tariff.Valid 18 5 ⟨13,3118,3250,1390,852,0,0,16344,2160360000⟩:=
 ⟨nq4a,by decide,by decide,by decide⟩
theorem nwE4:Done 0 18 8 65000000000000000 (131995*18) 3260542 5:=
 ((begin_rate ncP0 nA6e).done (by decide) Kq)
theorem nlS4:Window 0 18 8 65000000000000000 0 2375910 2819873 0 0 ⟨10000,45465786720,16344,41652960000,0,0⟩:=
 buy naz4 (slim19 0x124e4ff8210d187e0a4290e2a3034d17a885e6e8157005b625c5d0853a2620e2a30308e38604b8b810b7c3ec12e2e0ed14cfc7afc6ea81a038a6db875000f6f5ce82ebe93a81ab8e801d6e0ae92bd1c59ca68043cc6cbf79ce9cce2a147cc18) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA6h:Window 0 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,45465786720,16344,41652960000,0,0⟩:=
 (Window.joinL (k:=2819873) nlS4 (Window.joinL (k:=2930041) (buy naz4 (slim19 0x1262e113217e587ec53358e5ab8354c19945fb2215aa844626474086677700e5ab830c8e0904c8e810a0e3181323a004856b328af6f0f32038a7bbe39000fe2559454be6b6d0837c80268da0b1a6312f929180681076dcc9667b0e5a9c7cc18) Kq) (Window.joinL (k:=3040208) (buy naz4 (slim19 0x1f5a5108390320be9706a15612841d6d38072064135012c01c818001f0be2c26040b8720209c0603a000c7ae80561abde7b15d2a801b64c0463634d4976d005fe86bee28428f0d5ca06f851) Kq) (Window.joinL (k:=3150375) (buy naz4 (slim19 0x78d64bc0dbfec2dde78b0527f80fceff3c1b7fd0498c98106dff00209676305000a2dbe6c3a91bd45c84eb80163f3812778772e6020058686455177df28ce3d066c88) Kq) (buy naz4 (slim19 0x1a84b96a3005507098e570c01500109d8cf53000e08bb083c891f710805100190ee64ae853455d4c805ac465dea7649d4d816466c88) Kq)))))
theorem nrM2:BoxEight19.Tariff.Valid 18 6 ⟨12,1916,3044,833,0,957,503,16344,2160360000⟩:=
 ⟨nq4b,by decide,by decide,by decide⟩
theorem nwE7:Done 0 18 8 65000000000000000 (131995*18) 3260542 6:=
 ((begin_rate nrM2 nA6h).done Dp Kq)
theorem nA6k:Window 0 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,48712269952,16928,42962681024,0,0⟩:=
 (Window.joinL (k:=2819873) (buy naz4 (slim19 0x2d41f34c4b8ba1d4d5364761727edb2008abee58a001aaab1c188c5507387f17801626c25de3036120a3801c3062cc69ce9cce2a147cc18) Kq) (Window.joinL (k:=3040208) (buy naz4 (slim19 0x22bcfe043e8bc0d25638e177468489fabb07d178158718081f45e10e64b08eaaef64ce2020acbf6b38012af38e9a552f87e0de9c80202532b11364825cd6c042006d9249ce9ccea8a87cc18) Kq) (Window.joinL (k:=3150375) (buy naz4 (slim19 0x1da7167435f590b429327143c183e2672506beb0122307dc1afac001633e88d6b7db7e202093a9bbb8009ab916046fb598150cdd801553c7b5e2f4c8dae580573863ffe78a43cca57466c88) Kq) (buy naz4 (slim19 0x1a5ea3a42fbe8070028260befa00109cab488000dceb33f8a15791a9027d0018c0554d7e3792dc28c059986587b7649d4d6d7866c88) Kq))))
theorem ncP1:BoxEight19.Tariff.Valid 18 7 ⟨11,1,0,1575,1842,1669,0,16928,2237509184⟩:=
 ⟨nq4c,by decide,by decide,by decide⟩
theorem nwF0:Done 0 18 8 65000000000000000 (131995*18) 3260542 7:=
 ((begin_rate ncP1 nA6k).done Dp Kq)
theorem nA6n:Window 0 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,48153890532,16585,42893277940,0,0⟩:=
 (buy naz4 (slim19 0x30b1936c54d3e1f028f6170342fd372008bcfc8e600240f6dac34f71d73d0afb80210fb967027650192c402ed0694909ce9ccfe7a07cc18) Kq)
theorem ncP2:BoxEight19.Tariff.Valid 18 8 ⟨10,0,0,0,0,2927,1219,16585,2192175794⟩:=
 ⟨nq4d,by decide,by decide,by decide⟩
theorem nwF3:Done 0 18 8 65000000000000000 (131995*18) 3260542 8:=
 ((begin_rate ncP2 nA6n).done Dp Kq)
theorem nay4:Info 2 18 8 65000000000000000 65000000000000000 64840919730 ⟨8,34,11,2,2,88314⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,278,4696643,180400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA50:Window 2 18 8 65000000000000000 0 2375910 2819873 0 0 ⟨10000,37729916316,14935,37733438415,0,0⟩:=
 (buy nay4 (slim19 0x1a5ef4a050e010ab8dafe1e54084420ff88a1c041ba67878287026d18ec1457e7fc5eca0207e17a2d0034aad9e9edd08f978ae75004c71e625bc3073f2efc0218089ec2734abd2f484afc80) Kq)
theorem nrL4:BoxEight19.Tariff.Valid 18 3 ⟨15,7207,2793,0,0,0,0,14935,1991274561⟩:=
 ⟨nq4e,by decide,by decide,by decide⟩
theorem nA51:Window 2 18 8 65000000000000000 1 2375910 2819873 132178 174371 ⟨10000,41158719096,15486,40270108875,1991274561,14935⟩:=
 (Window.joinL (k:=2599538) (buy nay4 (slim19 0x733c15697e37436eaccc8b3dde1a20168c544ff0c687c1c2758885e21d279244842c8f8e5086e6615104f263dd4309f1eb621c1aa84b11c698ca59c236945ac59eee10b77aec2758907e83a4d10dcc83c0e61f0706ac1caa68282cf760dc9bef410dcd06b2af44059ee834ae3458167be39af3fdf66e428543408878b37b3002efd392bc8bb305177512808759e20a480d57ec60489788a98b37b90d12f864a9da2) Kq) (Window.joinL (k:=2709706) (Window.joinN (k:=153274) (buy nay4 (slim19 0xb33288721b9983ff0e2a886e663ad1a0ee683707fc14010790cb5f003736d63765bec090743ec008c0ca8c413318f838ec89404ab1237edfa12f864ad3b3) Kq) (buy nay4 ⟨⟨695714,314969,2024500,732111,9473,8,⟨11768718243259866701588,1788855403097258171,2755132945231544887261⟩⟩,⟨9283624881725374989064904,256132869,[(209979,158908528)]⟩⟩ Kq)) (Window.joinL (k:=2764790) (buy nay4 (slim19 0xb22484021b9983f2f6dc086e650b92644c362051d3f401078aa13900352ea7fc893f52bc33c9a007e44319586be4cd422048f04a2d327b90d12f864a7942) Kq) (buy nay4 (slim19 0x2c89210086e660fcbdb7021b994343529fb21afc6cce001da32dad14b066b601078aa13900352ea7fc893f52bc33c9a007f8655e8f7f3d70549848f04a383f7b90d12f864a7942) Kq))))
theorem nA52:Window 2 18 8 65000000000000000 0 2819874 3260542 0 0 ⟨10000,41158719096,15486,40270108875,0,0⟩:=
 (Window.joinL (k:=2874957) (buy nay4 (slim19 0x459b7698def8c1c9063f8539d60b91b46c1bdf104cf064006f7c802052f66ad800b1a6cf40c01d1516798b801b1010140fae9cd182805fe86d4e6538dd4d109473480) Kq) (Window.joinL (k:=2930041) (buy nay4 (slim19 0x3d271b48b9cf4159ee7002e73e0005e3d90f67ba705a01052f66ad800be79325188e5eb98734e001b5550af34c5cbcf61805fe86dc4f538dd4d109473480) Kq) (Window.joinL (k:=3040208) (buy nay4 (slim19 0x9011a971d74c840275bf0c9fc41c53fbdc542920c6d983621aa1057302dc0c9fc826b2df604354411c3f5a010d5200293789f8db9e3e42038502c8fb80095842e91c5c1219cba8600184e1dd3804d63a489c05cac6b0e250d3e4c9fc46f851) Kq) (Window.joinL (k:=3150375) (buy nay4 (slim19 0x69649c8124348008563d95d000e728fde41325d31eef11001d8499e1d433dc2683805f346ca8c50d3e4db2786f851) Kq) (buy nay4 (slim19 0x6f443a913d0b80085ca7dc18012ccb2dd20ffff67c4ae78026149b75f1872f45c800626c7146e4e19f4edc8473480) Kq)))))
theorem nwD9:Done 2 18 8 65000000000000000 (131995*18) 3260542 3:=
 (Done.join (((begin_rate nrL4 nA50).step (m:=174371) Kq nba5 nA51).done Dp Kq) ((begin_rate nba5 nA52).done Dp Kq))
theorem nA6a:Window 2 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,39403281008,14940,39393222304,0,0⟩:=
 (Window.joinL (k:=2819873) (buy nay4 (slim19 0x1ac8ca825205f0ae3552e1ec238451ae628a40bc1bf4f8f42902e7203051a9afa230caa020800fd578037070ca823ea26da060de804dd8f6c1effb7a8b9ac020ec89c6f73bc8533964afc80) Kq) (buy nay4 (slim19 0x41af3784ceb6e1fc4e140633910f5995592f8b58768a6d196bd143926b8f8ada3e1b859f9652af90d3ccfad27469865be896129ab430cffb808c90e17631904422610b30b93d1f01d8558e94b0e785428d4e0746b7de1376bff2319c90944dc6e16bd1846931190a55f421933d244a6ae0ffa629e21131079cc96b0e78583a2858d0633941bde49bc2957e0d6c1e6c108990682259e06339832ea4d8021134192277e40844e8adbebb6a27e41541a0c887acf110039e4c65c642df3bfb8bfb805122b195c95a840efac0173c883de5fb13942798afc80) Kq))
theorem nrM0:BoxEight19.Tariff.Valid 18 4 ⟨14,3611,1559,958,871,681,0,14940,2064818736⟩:=
 ⟨nq4f,by decide,by decide,by decide⟩
theorem nA6b:Window 2 18 8 65000000000000000 1 2375910 3260542 132178 169435 ⟨10000,43819542308,16345,40732051740,2064818736,14940⟩:=
 (Window.joinL (k:=2819873) (buy nay4 (slim19 0x332356c88243d15aeacf0b184ee913c0084f70fde000a515610dc65e2282217b801c3d69003ae9f53c929660d876420640fb8c36546a400) Kq) (buy nay4 (slim19 0x32da49708243cde095d98cf0d9188cc0084f42d0000097afff303bba93faedd90018f28d73125ea955535459a86ec54640fb8c365461380) Kq))
theorem ndo8:BoxEight19.Tariff.Valid 18 4 ⟨14,2008,2496,961,1018,852,0,16345,2160449410⟩:=
 ⟨nq4g,by decide,by decide,by decide⟩
theorem nwE2:Done 2 18 8 65000000000000000 (131995*18) 3260542 4:=
 (((begin_rate nrM0 nA6a).step (m:=169435) Kq ndo8 nA6b).done Dp Kq)
theorem nA6f:Window 2 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,45232216416,16344,41191880000,0,0⟩:=
 (Window.joinL (k:=2819873) (buy nay4 (slim19 0x1e5711884b8b21ae9d1f4ad14917d6a0085fbc4d9801371a4e2478f6b137f6f3001759f3ed88e394198b40224c645547973c0e2a147cc18) Kq) (Window.joinL (k:=3040208) (buy nay4 (slim19 0x13828ac03e8b50801078217744833d732407d16c158811b81f45a150c0554252d4260220205d2ef60801103ca30dd6f1d64c9f50001de698a8e223c3c84b8037fc6adcb5e0144ea8a87cc18) Kq) (Window.joinL (k:=3150375) (buy nay4 (slim19 0x75a2988147db80086093f96801679e57fc9d7ea5b257b5802d55ab87623b78b9678069bc781ce58ea74f5e487b160) Kq) (buy nay4 (slim19 0x7ab93b815c53800865f0407001b196f5c33e2204cb98250035ee80496cdb7221c2c06d4c7b64d57b9c9053e87cc18) Kq))))
theorem nwE5:Done 2 18 8 65000000000000000 (131995*18) 3260542 5:=
 ((begin_rate ncP0 nA6f).done Dp Kq)
theorem nlS5:Window 2 18 8 65000000000000000 0 2375910 2819873 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nay4 (slim19 0xa79ed2b210cd84b57cb48e2a1421b0050c5e6de0f07130c25c5906bad8350e2a1830f184284b8b416ec2a6012e2e0f0de9104b1d579ec20385ca32ba001007c128f74611af143e2001d4f97f8fdbe507e7740432c6c9747973c0e2a147cc18) Kq
theorem nlS6:Window 2 18 8 65000000000000000 0 2819874 2874957 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nay4 (slim19 0x1313f2183d3e507d2079a16f76832973ca07a7cc14fa92481e9f2002c7e1e350068ce3a0205b03133000fe4d4ca96f78d3a2b3130026354068611ca45cee806810765c25a9690e5a9c7cc18) Kq
theorem nlS7:Window 2 18 8 65000000000000000 0 2874958 2930041 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nay4 (slim19 0x42f6a358cc2541797b388330960008ee586d511d360a0105afc5ca8010d53fcf945f6d3c5ecc88025b0f8c5a808ab2a8640681075a275a9690e5a9c7b160) Kq
theorem nlS8:Window 2 18 8 65000000000000000 0 2930042 3040208 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nay4 (slim19 0x12ccf4e63902b07e98f8c156108354bbc6872054173725481c816001f0be2c26040b872020583776b800cc30905305bee8dff8b4801b64c0463634d4976d005fe86bee27dd0f0d5ca06f851) Kq
theorem nlS9:Window 2 18 8 65000000000000000 0 3040209 3150375 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nay4 (slim19 0x691c1ff112fc800852f63a1800b99fc1eaf425f0f3a14c00163f3812778772e602005868645516161fcce3d066c88) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA6i:Window 2 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 (Window.joinL (k:=2819873) nlS5 (Window.joinL (k:=2874957) nlS6 (Window.joinL (k:=2930041) nlS7 (Window.joinL (k:=3040208) nlS8 (Window.joinL (k:=3150375) nlS9 (buy nay4 (slim19 0x6ca2bc91201d8008567671f800d6edb468481e5764b9c10019b2378c5cbc7658c6c05ac466e196161fcd81646828b) Kq))))))
theorem ndo9:BoxEight19.Tariff.Valid 18 6 ⟨12,1487,2597,0,447,1694,387,16346,2160581588⟩:=
 ⟨nq4h,by decide,by decide,by decide⟩
theorem nwE8:Done 2 18 8 65000000000000000 (131995*18) 3260542 6:=
 ((begin_rate ndo9 nA6i).done (by decide) Kq)
theorem nA6l:Window 2 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,48712269952,16928,42962681024,0,0⟩:=
 (Window.joinL (k:=2819873) (buy nay4 (slim19 0x1ecba6a84b8b21c7ed42e3aa5adf47a008610561b0013b904484e68eee13d4b100168e7ceada07f4e154c01e40635107973c0e2a147cc18) Kq) (Window.joinL (k:=3040208) (buy nay4 (slim19 0x13828ac03e8b50801078217744833d732407d16c158691701f45a1072330865206b14ca0205d08c83801102e5219408a2871151c00206408da3c0d3adbd04043186dde05e0144ea8a87cc18) Kq) (Window.joinL (k:=3150375) (buy nay4 (slim19 0x1ddc514c53b0a005042f1348d1f4a1a0086269a4d80186fe3139cd6bac31e90800318cf88e20da6fcc3b406b787af2c58670cfb1207e483) Kq) (buy nay4 (slim19 0x7f9038616a9480086a0e62a001f961808c8896549b6d68003e7e8e98697dc913198072107fde65ad58d0fef080f6c) Kq))))
theorem nwF1:Done 2 18 8 65000000000000000 (131995*18) 3260542 7:=
 ((begin_rate ncP1 nA6l).done (by decide) Kq)
theorem nA6o:Window 2 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,48153890532,16585,42893277940,0,0⟩:=
 (buy nay4 (slim19 0x22d8b53854d361e5ff03ec3285852920086b3cf40001c2a8c9747b8a65589a6400216e117fb1a49191bc00301869a819ce9ccfe7a07cc18) Kq)
theorem nwF4:Done 2 18 8 65000000000000000 (131995*18) 3260542 8:=
 ((begin_rate ncP2 nA6o).done (by decide) Kq)
theorem nao9:Info 3 18 8 65000000000000000 64934386200771286 64775305931 ⟨8,32,6,1,2,88448⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,479,8104012,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA53:Window 3 18 8 65000000000000000 0 2375910 2819873 0 0 ⟨10000,37495599396,14937,37479461790,0,0⟩:=
 (buy nao9 (slim19 0x1a5dc6cd2e55b0c0d8c67950fac5765b49497a402732618043656115b04121d7c5879006e40ca30033a9a7f0543ea157ceaf821b2b08a65b940ca30035ed9f0043654153d615410d9473f5fd5973580dbab2058e50997b803d1df694b6295e01df70c804899c023319bdbddcc4019b887c4f938bfd2f484afc80) Kq)
theorem nrL5:BoxEight19.Tariff.Valid 18 3 ⟨15,7511,2489,0,0,0,0,14937,1974342786⟩:=
 ⟨nq4i,by decide,by decide,by decide⟩
theorem nA54:Window 3 18 8 65000000000000000 1 2375910 2819873 132178 175499 ⟨10000,37794841848,14878,37953991905,1974342786,14937⟩:=
 (buy nao9 (slim19 0x22e2bbb03d474110aad6b1de45085203948e928040f5afbc7196c1fadb962374cc0f705a801ae710784f56c8d13e43a8e1a1065a1e1c7a66a0315250dd6f2f817e9d86b863b90b9544342acbf459ace194970582b57d0c3ede3914eca05ec90070a16a82dce17b44db80161c290a255d60aa8d15811ef60521e176889808277bc43041c3012f4d2801f62f09162e730ef228459295407196c213b9b7c35ce20fd8006a196870789b9290bf4e839419a6859acc1b1e769829d940cd04f8c136e0060a1e7c08f7b02d6f0df041c30154fc3b81de4409f9eade0d73804a9cf2c05fa7022dd1e4829d94104f5d2c11ef607a827f607791039e147d02fd381b9b1ea011ef40d54746c05fa60687b46c017e90218737a7ebdf2aede11d94433dfb2b32f2e1488ec0bd500091f71b64062281619f51800c426326f03200b395c411a4586f76b8f7cbc51c71868) Kq)
theorem nrL6:BoxEight19.Tariff.Valid 18 3 ⟨15,6952,3048,0,0,0,0,14878,2005978127⟩:=
 ⟨nq4j,by decide,by decide,by decide⟩
theorem nA55:Window 3 18 8 65000000000000000 1 2375910 2819873 132178 173545 ⟨10000,41158719096,15486,40270108875,2005978127,14878⟩:=
 (Window.joinL (k:=2599538) (buy nao9 (slim19 0x1dbca11235c170cd933841709c056cc1fe899964238bfc703d6f60dfac29e1709c053c114907ade81e9e3b081eb78666e1f557ad84b00dc03887372cc8008a1c2fee785d692309728014404f162005f647bf0a5d606b5aa6f7370b84e46ac27) Kq) (Window.joinL (k:=2709706) (buy nao9 (slim19 0x7b012748de8743521fa705f5e8166c91fe27bcb092d464e0fe51839aa1f705f5e81587c4b41fca207d3148807f2816d6cb0bbf71db9de6001238ff3347052efe0388bdb0168009d76beecf417fa9c7c438016c2efb5300b32893a485d606d7ba6f7370bebd46e5c5) Kq) (buy nao9 (slim19 0x2115c5ee3c0c20f9b6c161c41f07564ff98d3ee836fa67b862e6c19a30b2c2deb20be59bfd15317057d94a789b6a8284a550846a4c1258e8bc1fca308498cf50e20f83b57a43862e6c1a4abdac2a62e0b86e32a11a930501bc9207107822a6e2482a62c0f20e5200e20e06d6f97a0388315ad030f09ab3ea0ec000d8013d90c391fde0888bd9b828008e3ca08c2114d0c768e48015c5fa2a2d21e288a2085a386ac096f7370bebd46ac27) Kq)))
theorem nA56:Window 3 18 8 65000000000000000 0 2819874 3260542 0 0 ⟨10000,38490087948,14643,39332775660,0,0⟩:=
 (Window.joinL (k:=3040208) (buy nao9 (slim19 0x50f983908eb14263b92044326411fd71f11f79f086eb3200eb05c3ef708dc6d1e21d3d3886325cb0d80197817152863135430a7df82d17980c4b8b01455feb021932091272640eb0583fec67b064b941bba5b1c29f7e0bd4068610c9904f8f5e1064b9021703500219300e9b88340864c2151d3cbdf4f6475f2088aaf9940801172babac985835dd19dc8014683d0f3fc143326380126460b16688174e2a147cc18) Kq) (buy nao9 (slim19 0x2583da98419240e5e31011896d8502fc77883248177b764420c922a06f1a3b6241ca132020b9505eb0019d2572546fd945d6f30000171e5bd535584595b280109c608835ecc2cf5e4c7cc18) Kq))
theorem nrL7:BoxEight19.Tariff.Valid 18 3 ⟨15,5357,4643,0,0,0,0,14643,2097897044⟩:=
 ⟨nq4k,by decide,by decide,by decide⟩
theorem nA57:Window 3 18 8 65000000000000000 1 2819874 3260542 132178 167931 ⟨10000,41158719096,15486,40270108875,2097897044,14643⟩:=
 (buy nao9 (slim19 0x1466319223c11789b5ad94bd0f1413e004f15352d5cf33e760089cd11738013cd80bbd701f220f37f7802829d5dbb299a865e79e607c7ed99686d6cd68686988e) Kq)
theorem nwE0:Done 3 18 8 65000000000000000 (131995*18) 3260542 3:=
 (Done.join ((((begin_rate nrL5 nA53).step (m:=175499) Kq nrL6 nA54).step (m:=173545) Kq nba5 nA55).done (by decide) Kq) (((begin_rate nrL7 nA56).step (m:=167931) Kq nba5 nA57).done (by decide) Kq))
theorem nA6c:Window 3 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,36141066456,13974,38455702308,0,0⟩:=
 (Window.joinL (k:=2819873) (buy nao9 (slim19 0x46a620007cb2e2282060a3cd4210d887fc1da7688380bde8e7260401eccf0708861f3eb70c36bee0f3716161a9cd07676dd80ced14399ac884645e01bfd364630a9b0d9698ab179230697567b0b67c4331b6a645833818be519e2a9480bf792871487985c8100489e2782ca358444c09215837462247f40a5ad30a117cf84fa1444085d28263721b43fdec124f6bce1e6a108c203670e726042e613f86d7dc1fe0248433b440f27e5f21854d0730a34b0b67c036725c805529019b47b942789e0c1ade8c123fa05afa431085d282aa23f283cd4013f04c801b5f6094ff50e0c2a604593d49055290208acd30247f40f4827740f3500739fb5c06153037387480247f01aae64900c2a40d11f5fc030a812f9e22b3e4b54aa5a1489090b148009a2582cf3d4dc9740b57800ce86f3cbb5966a67c40135059aef69f820bf9c473499) Kq) (buy nao9 (slim19 0x2c758b0c47a301cae1eadd192e5ef92008a58605600174467f88af79f90f2572800e3d27b5b53d19e67fc0098457973520564d6e9073499) Kq))
theorem nrM1:BoxEight19.Tariff.Valid 18 4 ⟨14,4955,0,807,1214,739,0,13974,1997853022⟩:=
 ⟨nq4l,by decide,by decide,by decide⟩
theorem nCh9:(Start 3 18 8 65000000000000000 2375910 3260542 4 ⟨14,4955,0,807,1214,739,0,13974,1997853022⟩):=
 begin_rate nrM1 nA6c
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA6d:Window 3 18 8 65000000000000000 1 2375910 3260542 132178 176802 ⟨10000,43819542308,16345,40732051740,1997853022,13974⟩:=
 (Window.joinL (k:=2599538) (buy nao9 (slim19 0x206d0a3a3aced0f97204c1c3a5077c021f0d869c3964e9f8678081b759c9c316610d1ccd101785f063fa3638b2c6c2f893b2054af0168bf0da27fd40aaa68e112d188507dfe108d23825d8a78c41dd611bbc02a1e948084710620e1d283d9269e0678081c7fe9bc2f0be0d217dae152bc060578d80968c02bfb2d7841dd41400b5e41c3a409143d760bc2f04205b8304b4601e37bfe81c3a40e0b52940968c06b1e768025a31956b93cddb8693038002c12880d3210461e0c886b18e00007f445478b953c211aa9f00144cbfe5534b47762bca5c586bc9d7289d0b77b46bc22) Kq) (Window.joinL (k:=2709706) (buy nao9 (slim19 0x81afaba0eb9ec3f5179f472efc1ee5c88c380810f1183701b4c2075821190d4a20393c6924677161bdc24c23248e0d8d2d2e186c8869638f60bda54332f6e405bf3018d6e42e2c89b0c0b39c5158cf05d59dc90a6a882d2dd24c5074a15d7de4a26ca80a8cb25212ad58516e52608fabc273ce05c44f6412e2151a210b509134e1b0fcdc045b0aa6078af02165a3fc3977e0ffac28a1b4c207a1fb3e0cee283a3c37c061b201bb842f82df980d2b72f6158cf063eb66d0a0e902f4a1d284ab541656b900227b20a8892860fcdc04f5877f072ef8254f8dd033b881188ca5016fcc083e1e8a0a0e903e17df3044f601d54c6c01cbbc0dee71bc0b7e606ab9d9c044f6033a700d016fc81954695805bf048a5ea32b95b3dc79414884bda3000071c402816f67907717c28011dceb0a016281f987085884666e16a74c4b506866c88) Kq) (Window.joinL (k:=2819873) (Window.joinN (k:=154490) (buy nao9 (slim19 0x1e25d99a369470d04f80417643057e181209bf1423f09d343e6080e18b94417643053fbd7c07cc101e5951701f3044f25ea323e8f87f57403889245f58008bc32f3f0c857cc053360013aa5d678c5c6965ed08586c679346a7984bb2186828b) Kq) (buy nao9 (slim19 0x2071492a3ae950f4d95721bb91873194e90cfec435e5ee406107e192160542d0cc0ba906af14cad056161f10987a027792cd0454ec11f84e9a1f304081d1a990ddc883a11a4006107c19b58a982995a0b4286661153b04e234e906ee4021bb2288299580eb0582c0ddc8069feb92037721926143642669f9bee00060158056c4888fe08889245f5800827734cceed614531a9480149e6b269b52261816ca586c69a306a7984bb2186828b) Kq)) (Window.joinL (k:=2874957) (buy nao9 (slim19 0x1e31341436bb60d085dcc1774e057e82d809c60823e7d85c3e8d00e0cb0201774e0534706107d1a01dc46d101f468257f5458909530490403889646ad000870c9b6e8d932b5c90e80011d23045be0b421f36c4566c62cbf64cf10bba7064a55) Kq) (Window.joinL (k:=2930041) (buy nao9 (slim19 0x7b1ad8a0df4843521191c5fb1416641d0027df3092414fa0ff2e0392c02205fb1415228bb01fe5c0784fc5c07f970a01ec4f6973810230000803527ffc72b4060388c12faa80090a83040cf67f22eda3a00133671c0d0ff89cc9ac4566c64345642a5cbf62865fe3) Kq) (Window.joinL (k:=3040208) (buy nao9 (slim19 0x818bf9f0eb9383e4489c47113a1de26a48362ec0e51a49519e9d86d9307c8c5e24344df9d05e3b018ea0d9e2cc270bd70af81533b059ccdb58a03102a7367ac4b6261401c3c2235620965db08107d88465fbf987a80020cdd75c3889c0f39644419e9d0707feda0bc76033b1490854cec179f97ac25b120abcc24a107d804db335707113823052a382f1d80fc7a99012d880726ca5807113034a8aaa025b1018e9f200096c41128d5d66fdab8e8e40c88691d34000716f978855fcb7a272b2801029a3851991dea9e58253805feb5642ef4b7c0061fcb) Kq) (Window.joinL (k:=3150375) (buy nao9 (slim19 0x4154096c76c481c2b81f832e680bdb3c401535604d440f1887bc01e11bbb032e680b01e45210f7803d474a0043de003894c4b6a800a6e00ecaaea891db1109801448efee9e759ad07a80566c613a45ede24cb9a463510) Kq) (buy nao9 (slim19 0x796bf248dc1502e3dc7705287e101289141b82a04d1e8be06e0a802096bc7f9000bc7ae1d6a0096ccfac0400154d4ad866dd7b18e700566c620fe5ede24ce54063510) Kq))))))))
theorem nwE3:Done 3 18 8 65000000000000000 (131995*18) 3260542 4:=
 ((nCh9.step (m:=176802) Kq ndo8 nA6d).done (by decide) Kq)
theorem nlS2:Window 3 18 8 65000000000000000 0 2375910 2819873 0 0 ⟨10000,45232216416,16344,41191880000,0,0⟩:=
 buy nao9 (slim19 0x73c84658c972c1f8e147c325ca1dfc8f8993ed24c5aa010a9bb8670017a0b144edf57a415fc728015ceb5a57e7ee65b32c01a70625bd7973c0e2a147cc18) Kq
theorem nlS3:Window 3 18 8 65000000000000000 0 2819874 3040208 0 0 ⟨10000,45232216416,16344,41191880000,0,0⟩:=
 buy nao9 (slim19 0x5323f6e49658a27f54118482a9132c703722946092f3f171089c0464345147e4a82186e6ae3c2370ff67f1c1c90d879501ea8d87f83978a6a4663c41b262ea0301c60cc90449168d4860026fd8a86342ce5b2884e2e214ea30222415409b433f71089c047b209387846c20ef3ef4361fe0f0bcaa4180e306d5f0e80a863031702d30482a81644164c1e11a0a05a8780c07104897d550482a8215eba40180e00fc62b5006038150c0554252d4260220c8acbc4940012bf04f83cac6cfe6afaa801de698a8e223c3c84b8037fc6adcb7dd858ea8a87cc18) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA6g:Window 3 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,45232216416,16344,41191880000,0,0⟩:=
 (Window.joinL (k:=2819873) nlS2 (Window.joinL (k:=3040208) nlS3 (Window.joinL (k:=3150375) (buy nao9 (slim19 0x13bf417d23dbf8884c36a0f5e443967408866748176824f428fb609210e0e0f5e4035bb07e851f6c12e7f610147da0047dc523bd627ba3a038b3d36ca8017445d1621ab323915510802e5b0d68a7855864ba0069bc795727999b0f5e487cc18) Kq) (buy nao9 (slim19 0x97b9bd1112fac39c95870671e01416d9ae225f5060761a80897d0020bc571d0001ce0428e54b8ed59d780a80347404f34e2daaf3f7406d4c7b64d77124901cb47cc18) Kq))))
theorem nwE6:Done 3 18 8 65000000000000000 (131995*18) 3260542 5:=
 ((begin_rate ncP0 nA6g).done (by decide) Kq)
theorem nlT0:Window 3 18 8 65000000000000000 0 2375910 2599538 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nao9 (slim19 0x67d12aa0ae4cc1d5efbf02b932137a8f9617d3741062010964e738000eb35b2610a14631a3a2f800cd019d9f8c003c7b900132057e568ec9bcc416871868) Kq
theorem nlT1:Window 3 18 8 65000000000000000 0 2599539 2709706 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nao9 (slim19 0x1222f907205cd87d4e6fe0ddea434cfded45c7701589525e24fc60864e73f0ddea031aaed4049f8c11e74514127e21941b8b1d5204b977a038a4f04e000118c79189daf1db5daa9b00165dbb7682fbc86c08402394644fa7c2920ddea87cc18) Kq
theorem nlT2:Window 3 18 8 65000000000000000 0 2709707 2764790 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nao9 (slim19 0x4dc327cc8cc1e24aaf8a8423d2113accab1f0ca881076f60e7d603c20ac206ba361be1ece231ade0cdc02a716c5005e53f308a598c2af184204a84c1363f82e211e908acad560e7d603d743fe0635bc1aeb252c296620bad05f8108f4050a9a7e0635b82322d4b0211e80fd9c69c0847a0e6b40190fb5de9112088a464b068010aaa2976538e109463c2801c5d5db6e88df6a56c0042a86c23b7f8790df8e87cc18) Kq
theorem nlT3:Window 3 18 8 65000000000000000 0 2764791 2819873 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nao9 (slim19 0x50b24b4492bc227ba92d84833f138e143b2384e899f7a901177ec4bbfb3a8896b22541e7ae438b7125208cb2130a8901963f904dcc46d17eec801a222cb46a23ee2f1116f8281edc688642f998f23ac41e765e476c922056d02c3a3a70fdd0c391c88287c763958df98c3d0258786d7801de505ea3591e0ea48b1d1a33e072b582c0ccf683823d240642701b76b3b030e960d6de27617dfa069048710ba548334d9f445ad60190cd4722c40e0c399b5b158b605f67f650a7b282e8261dc5185016a8d978279860b08806813372055e6c6a09510829c5df8c4833e144cd89222efd09dbb95910e2d84c8b3ab8826e4251d7d203ee2e11fbd6181e47508b4f7230e8e98436486b86fcc420931cec3591e0fbb56dc199ed079750f50c3a583a8e70a85d2a41c34f1302c40e0d9371a414f650687653109e61832333f784a884181ba7d822efc0b9249d8104dc058d4fa10791d02a9d64c037e6014721d78199ec09d06a280ba5404b7149d053d90244c71682544011804820104dc08762c4806fcc041b129302e9502003e56812a200faf04ec06fcc07ba7c420254403d53c3a0095101f8a3df98000100ca861f2fb729166a070023dce7e9bb838ab5848069ec765317f8790df98c7cc18) Kq
theorem nlT4:Window 3 18 8 65000000000000000 0 2819874 2874957 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nao9 (slim19 0x4f93acc4909a22587dec2440c511a3f9601fe5c88426f4b8ee2b03d9b62d86e9401c944850330940d2f132b17643860b11f70aa1ec2bffdb504c8de13dae78a2206208dfdd0f0ee2b03ecc08d0661281b76099c2a87a0be26da411031051d588d066128237f2f80220600ff2c55408818002ae467df67ee2862088a8377b80011f04c1c43f466fccb4338026360d438be8e1afda806814765d27dd858e5a9c7cc18) Kq
theorem nlT5:Window 3 18 8 65000000000000000 0 2874958 2930041 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nao9 (slim19 0x127ba8fb217e107fabb8e8e5a9835d578d45fb1415ff36662646f089d0bae0e5a983322a7284c8dc125713c81323600075ba93a2796ef62038a835f918012f9bddc02bd1e15247cf8025b1ceb2bb36ba800f80681475a387dd858e5a9c7b160) Kq
theorem nlT6:Window 3 18 8 65000000000000000 0 2930042 3040208 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nao9 (slim19 0x4c92dd548b21e2562498c43de9123dbdcd2116188e54457901e74455e33b87d8ee21c996663d15210722af11db1607ffd9968e6c183e359db46ffc01e369744364ba0ea964371a4ca071bdd298cb9bc37192cc8626921aaa42ba2f8230ce4440d16e7e8639ddbd8b075c300e445854d621727a79e28b8c0b2487f213833055ae013095500291e35784743413b406f221ef4096d39df101e70480a82107a2a42258fccc39b061058e3621b25d07c3f8760cb9b83ae86b005f0441bdfdbe42c1d60d2a1e84145c60634b92c0955002ebbdaa843de815f7dc541e8a80a51e5000d92e04d95e8705f0402482f04028b8c113ced5810f7a082ee10006c9703ea885f028b881e4fff480d92c0edc68840364a001f0be2c26040b8721489cc3818800cb15f2f13d1853ad10e1801b64c0463634d4976d005fe86bee27dd0f0d5ca06f851) Kq
theorem nlT7:Window 3 18 8 65000000000000000 0 3040209 3150375 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 buy nao9 (slim19 0xfea67421ce0606de33eb0c60282e4d91305281012e59500210070761def40c60282b9b3a584200c0f77ff1c10802000168f3072f65f27a03890e6b73800a12295b2b94a244c48d380146d210221a5f0a4f780569063d0d664af8c602c66c88) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA6j:Window 3 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,45472642280,16346,41655619056,0,0⟩:=
 (Window.joinL (k:=2599538) nlT0 (Window.joinL (k:=2709706) nlT1 (Window.joinL (k:=2764790) nlT2 (Window.joinL (k:=2819873) nlT3 (Window.joinL (k:=2874957) nlT4 (Window.joinL (k:=2930041) nlT5 (Window.joinL (k:=3040208) nlT6 (Window.joinL (k:=3150375) nlT7 (buy nao9 (slim19 0x7e8551e0e40a8306114385583e10fd5de41c8150546616d0720500209cc6f2e000df48071e03cb9592019f80187f9878010850326a8059986587b7dd0f0d5ca066c88) Kq)))))))))
theorem nwE9:Done 3 18 8 65000000000000000 (131995*18) 3260542 6:=
 ((begin_rate ndo9 nA6j).done Dp Kq)
theorem nA6m:Window 3 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,48712269952,16928,42962681024,0,0⟩:=
 (Window.joinL (k:=2819873) (buy nao9 (slim19 0x768cea80c972c212b79e4325ca1eddef7011d203bf82010ac5603080188c17a4cc2fdce8d046500155d7e76980f13228900183061cb29ce9cce2a147cc18) Kq) (Window.joinL (k:=3040208) (buy nao9 (slim19 0x5429f01898a3229159b2e4a751140b2efc244c409c5d58011af004c30ee7089bee2519d8a64302f120dbc472093388c7559b0fd278443f19647adac212215763b90d1012877d1cda287ca1e080df5f03c58ea246bf681d3114b8341ec0e1b35b81921186cf2b740c196c3487efe45d124194c93742caca0c2b5c661568085d89f880a3ce42cdeeba04e2e2157dbcc6253a80a46c9b011af004e7c8aa88605c25657de83f49e11c8aa861dc860870ac400df5f03ff4e800683d81e39b7bc3065a0e4103f41656506b542f50a3ce0326a26184a75017a3ec74218160b1357020ee4305302d9d0683d826ee26802cac8124fe41c129d408a8fab80772104212dda02cac81fdeb3380ee400f98208003b901072330865206b14ca148ac5207780127775416f580fdae3faf00206408da3c0d3adbd04043186dde07dd858ea8a87cc18) Kq) (Window.joinL (k:=3150375) (buy nao9 (slim19 0x3f3b4b8c72d261b471be0313590b7d10e11481004af48dc0833981d3c5384313580ac175c61067303c91f7b0419c80388ff2f770009a12c6b831061548eb720013628d5bc0a6b666b540558461f376161fcc4d6864a55) Kq) (buy nao9 (slim19 0x7f1d5c50e67e03065393c566f410ceff601ccfc050709020733f00209dd2780000e28f8c86758f081c90970019b2378c5cbc7658c6c05ac466e196161fcd81646828b) Kq))))
theorem nwF2:Done 3 18 8 65000000000000000 (131995*18) 3260542 7:=
 ((begin_rate ncP1 nA6m).done Dp Kq)
theorem nA6p:Window 3 18 8 65000000000000000 0 2375910 3260542 0 0 ⟨10000,48153890532,16585,42893277940,0,0⟩:=
 (buy nao9 (slim19 0x818d4f18e2338237a9868388ce22b6b2eafdd8ae2d3a010be074dd002194eeef3e15634b25e1d801ee5df04d3aa1ae4758025a0669f69ce9ccfe7a07cc18) Kq)
theorem nwF5:Done 3 18 8 65000000000000000 (131995*18) 3260542 8:=
 ((begin_rate ncP2 nA6p).done Dp Kq)
theorem no3O:Low 0 18 8 65000000000000000 (131995*18) 3260542:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwD8
 · exact nwE1
 · exact nwE4
 · exact nwE7
 · exact nwF0
 · exact nwF3
theorem no3P:Low 2 18 8 65000000000000000 (131995*18) 3260542:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwD9
 · exact nwE2
 · exact nwE5
 · exact nwE8
 · exact nwF1
 · exact nwF4
theorem no3Q:Low 3 18 8 65000000000000000 (131995*18) 3260542:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwE0
 · exact nwE3
 · exact nwE6
 · exact nwE9
 · exact nwF2
 · exact nwF5
theorem ngh7:naa5 18 8 65000:=
 by
 refine conclude (j:=3260542) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨5818,3315,5799,80,3272489,80837129442557⟩,⟨4789,2745,4784,66,3303383,37700405874743⟩,⟨2050,1178,2048,28,3342233,1272752988090⟩,⟨2162,1273,2160,29,3436305,1677218696642⟩,⟨696,415,696,9,3630979,18585094765⟩,⟨499,306,499,6,4030902,5384629963⟩,⟨809,542,848,10,4635436,50328448604⟩],by decide+kernel⟩
 exact⟨no3O,fun _=>no3P,fun _=>no3Q⟩
end Aster71.Contact.BoxSail19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4w:Hexa18.Net 132178 16 7511 2489 0 0 0 0 14937 1974342786:=Hexa18.naa4 0x2c02a8cc40000138800400389e8000001f402401cfac80000138802401cfac800001388004002e5d80000027101c011fef80000138800c006bda0000009b900c006b63c000009c4004001ec04000003e8004001ec04000003e800400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 (by decide+kernel)
theorem nq4x:Hexa18.Net 132178 16 7015 2985 0 0 0 0 14892 2002332233:=Hexa18.naa4 0x2c02b8c8400001388004003a0fc000001f402401da36c00001388004003169800000255004002f5580000027101c0126b780000138800c006f128000009b200c006e438000009c4004001f3c4000003e8004001f3c4000003e8004001a1bc000004e200c003e74c0000138801c006d2c017943ff0004000f378061008a10040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4y:Hexa18.Net 132178 16 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x400444a8000001f40380368a1c00001e3f03402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
theorem nq4z:Hexa18.Net 132178 15 5380 0 441 1554 728 0 14277 1993127532:=Hexa18.naa4 0x29c26d970010e143da06805848d4000037c502001957bc0000129700400305c8000002710500359e64000037c5028019e19c12541c700100096ed007280c85004001f854000003e801800a832807381ad506c02cd50c26007de600c003db040000138803800df03820347cc3014004a8c80df02e370040009c4000001388 (by decide+kernel)
theorem nq4A:Hexa18.Net 132178 15 2062 1714 1601 1213 603 0 16344 2160360000:=Hexa18.naa4 0x9009189c8126c4b910b40a7b1b8310066f904403f1f181500268d00c00998c8020c081400c0090b5c0334089c1040b618544730c9350c40730f742310b9e70280172e24074c2643004001e7c0000004e2014007883800001fec00c00454b40000140b00c0036414128019d4008001e7402dbc1138004000a05800001305 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4B:Hexa18.Net 132178 15 1201 1306 2056 0 1127 0 14489 2160367575:=Hexa18.naa4 0x700753f300000389906806597f8000038990600571cb800003899058049a9a80000389905003d83200000389904803268a00000389904002830840000389903801f2734000038990300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 Kq
theorem nq4C:Hexa18.Net 132178 14 3118 3250 1390 852 0 0 16344 2160360000:=Hexa18.naa4 0x24021e9e8044014641dc1ac6d9838c11a8c0b408ea6780f107b6805403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c Kq
theorem nq4D:Hexa18.Net 132178 13 1496 2315 1042 0 1166 607 16344 2160436746:=Hexa18.naa4 0x400389e40000027101c015d548000013880040030970000002e000c0082a80000009c40040024e10000003e8004002417800000402004001e7c8000004e2014007886000001fec00400171a8000006ae00c0036378124019e0004000f38016d408a0004000a05000001306 Kq
theorem nq4E:Hexa18.Net 132178 12 1310 0 822 1904 1714 0 16344 2160360000:=Hexa18.naa4 0x1c015ea7800001388204185fee953a16d1805403c289831403e4c06c04325b846a05ee002c01b1498235025ac02401205e81b4027b00040019de8000005c800c0045678000013880040010940000009c4004000e9400ee009e80040009c4000001388 Kq
theorem nq4F:Hexa18.Net 132178 11 0 0 0 0 2927 1219 16585 2192175794:=Hexa18.naa4 0x1000b22a000000cf500c0083d60000009c40ec08d25182238dfe91340b6add839092483004001ee78000004e2004001c9580000056600c00493e0000013880140051b240000327f008001ba10130c16de0040009c4000001388 Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4G:Hexa18.Net 132178 16 7398 2602 0 0 0 0 14977 1980257168:=Hexa18.naa4 0x2c02ac708000013880040038f08000001f402401d1a900000138802401d1a9000001388004002e9600000027101c01217b000001388048028926800003a8100c006c050000009c4004001edc8000003e8004001edc8000003e80040019bc0000004e200c003d5580000138803800cfdf809ec86db0140049d7006602fa20040009c4000001388 (by decide+kernel)
theorem nq4H:Hexa18.Net 132178 16 7079 2921 0 0 0 0 14907 1998641347:=Hexa18.naa4 0x2c02b6b84000013880040039dfc000001f402401d886c0000138801400fb2f800000b69004002f3580000027101c0125d780000138801800dd2b80000136900c006de38000009c4004001f2c4000003e8004001f2c4000003e8004001a0bc000004e200c003e44c00001388024008b3c81a5052f5014004bb581a502be50040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4I:Hexa18.Net 132178 15 5545 11 622 1292 636 0 14964 1978086973:=Hexa18.naa4 0x4003a774000001f402401de4b000001388008005fcdc000004df004002fc940000027101c01289600000138807404556a4206459ad0d807b6ee84174ae5a004001f1b4000003e807803078e0033091ab040019c65802204dcb00c003d36c0000138801c0067920032443ac014004999803d0301d0040009c4000001388 (by decide+kernel)
theorem nq4J:Hexa18.Net 132178 15 4516 972 355 1732 690 0 15482 2046412934:=Hexa18.naa4 0xa009a7e500db44eca084075c108049846fa0040032fd800000271074055319813cc4d050740537bb4136c4e241340cb1a5ca880e2141040a9a7cca880bb0402c018321c1c9826ae08c03dd54c3c40a17c06c02f3aac3c407a6c0040015b14007006700240099ca84e10494101400508f84e1022310040009c4000001388 (by decide+kernel)
theorem nq4K:Hexa18.Net 132178 15 4005 877 844 976 818 0 14491 2035385260:=Hexa18.naa4 0x1c01ae3d800000dbb02401f7ea40000138806004e0cf00000389b1d016512304c2d201401c0136f080000138804802d16040000389b00c00755e8013c09960040020e70000003e8030014f4680000389b004001b074000004e200c00400240000138803800edd08671c72e5004000fd680cb007630040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4L:Hexa18.Net 132178 15 1992 1714 1531 1213 673 0 16344 2160360000:=Hexa18.naa4 0x90091b128126c4b910b40a7e2f0310066f904403f31b01500268d00c00998c8020c081400c0090b5c0334089c1040b618544730c9350c40730f742310b9e70280172e24074c2643004001e7c0000004e2014007883800001fec00c00454b40000140b00c0036414128019d4008001e7402dbc1138004000a05800001305 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem na18:Info 0 19 8 65000000000000000 65000000000000000 64829887622 ⟨6,18,6,1,1,88318⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,285,4811757,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nl1B:Window 0 19 8 65000000000000000 0 2507905 2517705 0 0 ⟨1,0,0,7077888,0,0⟩:=
 buy na18 (slim19 0x1317acf422d6309517e7b90fe5448bc9998848ca2376c4da409341147bb5e1f702086a155b0f4b4c4182ecbc76f461fdacd8639c720f7a38ae1c0a1078395c80d98443a511c6c695c01c4326e032fb00daf0c8a18a3f869e5fec0be53c332aaaa05bc3c18b1b7c82c2ee0be752af153de85bb10058a32342c1516b44e2b81529af2a2562c0a24db3311d7d84dab269887f28251a2ebc4093411b0bcf41e969086b00c10e71c83ff45d786cc201e4cbed432fb00e522d3a17ca706c085ae0b0bb832ce0ec85191817d4cb6c2562c0b2695aa10fe50534a7b507a5a026d08578366101211dd3c17ca6086a32320a32303ed6e79043f901d7a09901b3080df217dc0a32206ae880e036610341430f00d9801489c69eac800b4384b3fbd9d9529cb46001e63debd417231b5ebc068d0726e1902238d61c87a48d) (by decide+kernel)
theorem nl1C:Window 0 19 8 65000000000000000 0 2517706 2524029 0 0 ⟨1,0,0,7077888,0,0⟩:=
 buy na18 (slim19 0x271bdc484760b135967d1234f2899270c51176fc4bc15bf48a3302578a9e64457212888e5621ca6092a660710b498488427f4841fe23daa19e414d911b99c6a2045988c2f67c8ff2344548f99c7e0cc223d32ca3e44010eaf9e41ec0d085bb00a8f2fd0420f1fc477f9a20a0745c3b3a7101cb2c71d3c087f498fe0e6d6c3ed6cf4071e681f0482063830e0f4ed5a01bb74078db8f90dab083ba048486bd361d697d8e352750e8174311a327872719570ce8a4386bd9ac65c041bcf9082321dc0db4a46618adb06c0c5a90c26403539e5385fad21a36ee8e2f1430ce881951728e865acc678b63dc320ae594599a0189fd8be2c0aa0c1d2e4315a4205f53fe80aa1782edf76a85386e170aa204290110b52d697141f5859037b309df142bb861584d73c1577b5a425f780a89b3eb129a9052bd277091cb02896ac944760a13e7a09c22edf09c211ec1115c84c838e0085a4c257bb684414d8125b1f881fe4608fc56510f9100465a1db8797e822695a4c3b3a610d333a61cdad08390c910e0c38404591d06d5841f622a68352740f51436c19d140778f8180c87703a4c9588613201c69cc542f1420dd74e0a16c7b06bd313e0b02a83478c880550bc19858b58290100c683e2413be2060753f1097de02ed8642848e5816bd462022ede0b086fba10b490559cb1f07f9182980e2083cbf4141ceb301cdac09be84e40dab004b84710067450249313503099011b6b7e016c7a08949e0e0aa17042864ae04ef8820409ff02472c0fa609a010b480799bec40797e03b254dd036ac01cd086b8184c80e1100c00aa1606e22920048e50360b84b01e5f81a9aa3080c2640d243180048e4068400320184c033e45440061302f09e13c6a800b42b11ecdf6cb181d244001e669bf4416993689a0068d071743902238d867878ffc) (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nBe8:Window 0 19 8 65000000000000000 0 2507905 3320796 0 0 ⟨1,0,0,7077888,0,0⟩:=
 (Window.joinL (k:=2517705) nl1B (Window.joinL (k:=2524029) nl1C (Window.joinL (k:=2536676) (buy na18 (slim19 0x4dd1fb508e052264d09da45e2012d8a8472260b8945e48390e83848fbde3c8500c23e457aa415fd11a56a9e201fa08ac5a3c0fc7ac443027e07bfc4217edffe3cdda1072deba1dde888132d920ea7203f67980872f7e1f1b08d2385b70f412ec71b9d7077a75298d86943aa2e06c69f381cb9328833d930e109342195c586e24f7f0c660835e308a460ef21a59fcb22f5700ce1597f171b4064ae68f0b457c31297df857eac17fe25d62ad4d0bb3e9e914da205b475b38a24f02c7848904ee6615a6cb622652a0a88e9d212990851f536b09046427d264b445e201355946621d0709613fc61057f048c003f07e3d4233c5f583cdda110d0c421d4e4083e58fa0e16d83fb4da106c3481ebd659433d920ed14b0c18cc10722882a0bd5c036e8c1185a2bc1a61ad302ad4c0ca93d7e1449e0611c8810994a82e8076d048230163e689021d060aa1334c0fc7a0513482507539026befda0361a4127abe4818cc008d01f9e0b457043468b005127820214030241180f5f48480fc7a075fe83a06c34038d23a902d1581b7fce901208c0d64130c06c3406918ef202411033fa8750090401f89e13c6a800b5316ddd0a99de6fa8d1801e631fd77e7c7bbe808068d0716ef902238d867878ffc) Kq) (Window.joinL (k:=2561970) (buy na18 (slim19 0x134c01552335b096aad45912cec4980fed885f8023d6777c41445117650701fc650880bfe60f753c4233302c783a820306f4c3a6590fa3c55f1c56f0797bc268dbd8c3aed3ebc6a7ce1c8eafc63386c0dd3911918e7886b0002b0c05d833b2ad485cbf618f3312a2ca800c06cfa31578285ca2c940a4e282c88fcc04f01e15611aea25c940a3f51b11208c84e74bfe8896742579eefc4144411de1f8c1eea708806f970e99604095e4206dec41e987ca03386c0e7592ce180bb06d0f9010b2a003347d7e052714180cc07425c940b401e58112ce05403ac907ba982723a82036f601236e2f4180ba087a824a0a4e203f49222044b381dabc0201b7b00e07d7f40a4e206b8361a036f60345bcb400dbd81489e16b01000b70d8ce67f6f294662ac801e6414176c549a34a6c068d07170690e740d867878ffc) Kq) (Window.joinL (k:=2612558) (buy na18 (slim19 0x126faff5219bd88b132f48fd0e041569954769e81e932eae375b10e3e56ca19b36869a0fc60bdca830acb35456fcc1647c768278a30a1ebe0511caf848e401107e8702078ea20375b00e4b4ee817b9506357a2009e2882a9269203f438120ff85817b9407b02f1007e87036368c101fa180889bfcbaf000ba5052cad84c1217663f001e5e1c3dbb9a5bbcf30068d072a8f90e740d58207a9e6) Kq) (Window.joinL (k:=2713735) (buy na18 (slim19 0x12323fe8212a3089447620f9b60407dc21c750d61e2df49a369fd0e0f5ad5195c806845e068bb488300da79055d6a15ff71062704709fe3222118ed047fc51007cdb020137190369fc0e1fba7e1769106233c1209c1182a1c55583e6d811e2459c17690079f4e1807cdb035d2bb801f36808899f4717000b1154cba6127bb8a52b2001d50a93da0ddfa2d2a00676c71f8e90e740d2b0078ffc) Kq) (Window.joinL (k:=2814912) (buy na18 (slim19 0x4644f05c7fef8200be61a3a2710e7c31321a2b3067a3f790ba1682dbef2145169e13de824a22e44087559e70e89c0383271385d0b416aa431c22e4408e8e80c0ba16038c5d4e02e858058990daf9000b138eee53d33c3428822801cb91bdc051c394c0080640c70da391d580d157c77612) Kq) (Window.joinL (k:=2916089) (buy na18 (slim19 0x455648287e3d61de28c68361a50c9176c1168af851ca6e28904641fbebafc361a40b8cea521208c03f5f2b50482300389e1ca7e000c5508d9c8206e7da42e9801e1e920aa9f5d64c4f8062b46f94c8b295cd867874eaf) Kq) (Window.joinL (k:=3017266) (buy na18 (slim19 0x79137f10dc1b02e028b58528a20fe70aac1b83604ac8c5506e0d802096a4183000a7c5393844d98953bc8d8016d3d6f14f07cc1f78805b8c6620d7b3e90ce57c697b8) Kq) (Window.joinL (k:=3118443) (buy na18 (slim19 0x7b6afcc0e07c02ee18d94542e8102fc97a1c0f804bd32f60703e002099a3bdf000b0df117c0c92502e300080183e985016877e9908805a54669a27a518cd2728697b8) Kq) (buy na18 (slim19 0x4553b05c7e5701dd974e4362550c8af842168f885181c888906381f8b5098362540b66f99c120c703d892ef0483180389e299f8000ae7551705fc377a7c4de001b23b700e083bd81fe805cc8697e18146e4d89386a400) Kq)))))))))))
theorem nap5:Info 2 19 8 65000000000000000 65000000000000000 64829887622 ⟨8,36,11,2,2,88335⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,310,5249190,180400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA68:Window 2 19 8 65000000000000000 0 2507905 2916089 0 0 ⟨10000,39469942182,14937,39453804576,0,0⟩:=
 (buy nap5 (slim19 0xe1daede2ba508646f9b692b4742c2d8a707cb2e133d638e31e130857792c12b4783a7b376863c241a99d45818f0a696923f641dd077e820387dadff980326e1f3d27d8d94ed4f7d804afa9cd6c7772fe729001fe889a91701c0d2b470afc80) Kq)
theorem ndp2:BoxEight19.Tariff.Valid 19 3 ⟨16,7511,2489,0,0,0,0,14937,1974342786⟩:=
 ⟨nq4w,by decide,by decide,by decide⟩
theorem nA69:Window 2 19 8 65000000000000000 1 2507905 2916089 132178 175499 ⟨10000,39747000264,14892,39901635728,1974342786,14937⟩:=
 (Window.joinL (k:=2713735) (buy nap5 (slim19 0x15db850244b490a98607d20fa88522009f0fcd6427c3183878ebe133dc33639b67094e821a1b7b7847feee98d0dd422ccf8fc62efa10d1d6142eb850821352e15fc583ee3fb30a4e4c1e6c4d6c4cf360eb8ea3c23ba10720bbce107d48374167d078ebc1acc77ec36f6e0d03c19418bbf0654cb450afe283161d7104cf34182218c420faa0bd402ea0dbdb05d0fef9057f182dee1df020fac16c228000afe20b52fe8a02bf90af63539f39f5c081e14ef39939187ca9b560c85a205b6000ddcebe5bbd40d45283b680177407d40535fbac45c62ac4680917973c0d65c87cc18) Kq) (Window.joinL (k:=2814912) (buy nap5 (slim19 0x5132b7d902d14241f09006eec20ff29e0e2e37b0705f416127ca831b23bf86eec41647271024f960a510d26093e50737deb61f7c90530618219e657267e875560385a75e94800e98103fadc75a93fd42f00180aaa61c1de8d3cf54426f066ade5e0144ddd807cc18) Kq) (buy nap5 (slim19 0x9cd12e51e93a840119af8b776419fb0ae03d2760ae99f100f49d0733120cecf910b9d81bb0c855e6804ada360205db9fdd8010a3b624e0c1eba5fab01001901f9f299f3f26bbd842440663e85e0144e55387cc18) Kq)))
theorem nrP9:BoxEight19.Tariff.Valid 19 3 ⟨16,7015,2985,0,0,0,0,14892,2002332233⟩:=
 ⟨nq4x,by decide,by decide,by decide⟩
theorem nA7a:Window 2 19 8 65000000000000000 1 2507905 2916089 132178 173751 ⟨10000,43205627604,15486,42430494800,2002332233,14892⟩:=
 (Window.joinL (k:=2713735) (buy nap5 (slim19 0x336571a0889d4959fc091e2a8c8dd2400851ed002000cb5bdd0d6d293a890c96001de4dfbd3512a72fa10a647874eaf538dd4ccec073480) Kq) (buy nap5 (slim19 0x56bedf5123d242ace310c8f982151eb87446a3b0a6b452722bd98523a6151114ac288dd99c8654a13ff7af44201d09dc2a84206cb84dc5baa8fec3c2655a56c7d10e12e48c123d601094f18431e1bc849621c68ec3c424267c0873cd611ce4a7438be308c4dfd61bcae845164e18d9b542203a4a86a89a10be8884341c7083dd6871979f840e53430c72dc1feeeb78614620fb61f682f7a907baaf881729183cd4b810b4a6c1deb3610580260eb6b5082ad8d073c3b8c14d82838ebc4d0a21f41bfc67144ebee0dc23b382636f06c38ffb128748353381988f9841a271de4457b20cdb3e48219530651f7c110365831b6dad87d10c187150543c37a0c04c7ae1cf3505e918330de5782e839fe06a89c16e20a5832f3e0b429ebe18519058ade870b94882ba9e040580241581cef429b060a9915fa13afb053990040943a8293c45f8457b4145a052c206ca0a0d0a900f0df04f79b1206f2b8274e703832f3c1374a2e81729209a3629c0a6c104c7729e04a1d825f39200206cc12dae2100de56096098de05ca504ab322e0250e8253b79980de5412941da404a1e0947fa10012872648f80d53ad300284000107430415fbb8561f857e2318800ccbfdcd08f9bbd9611ab8025e372ab9a38d7c85dc867dc791d850d3e4de570772b7) Kq))
theorem nbN7:BoxEight19.Tariff.Valid 19 3 ⟨16,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq4y,by decide,by decide,by decide⟩
theorem nA7b:Window 2 19 8 65000000000000000 0 2916090 3320796 0 0 ⟨10000,43205627604,15486,42430494800,0,0⟩:=
 (Window.joinL (k:=3017266) (buy nap5 (slim19 0x11c1a73838f21074847d0155ac82f2627a871e441392cff81c7920031d38f1a6eb0534a02054aeb60800bde0382cb2e75634673f801be0c1bcb50483dadcc05fe86cd5a50d3e4d58bc71033) Kq) (Window.joinL (k:=3118443) (buy nap5 (slim19 0xf931e382f747057d9f220bdd18010549ffff000c53e87517366638a0e9f001ab49a8e6fa6514cfd805cac69fc450d3e4d58bc6d335) Kq) (Window.joinL (k:=3219620) (buy nap5 (slim19 0x6c683d7116b7800854ab2e3800c83ff1a676a7c63b3f4900173206ab83efe2a7d680586864de6640fb8d109466c88) Kq) (buy nap5 (slim19 0x6ff8e03124348008583e1b8800e58d128911ee9b7af0d4801a19ed718c56d020fa80586865a71640fb8db27866c88) Kq))))
theorem nwI3:Done 2 19 8 65000000000000000 (131995*19) 3320796 3:=
 (Done.join ((((begin_rate ndp2 nA68).step (m:=175499) Kq nrP9 nA69).step (m:=173751) Kq nbN7 nA7a).done (by decide) Kq) ((begin_rate nbN7 nA7b).done (by decide) Kq))
theorem nA7h:Window 2 19 8 65000000000000000 0 2507905 2916089 0 0 ⟨10000,38710273262,14277,40382672980,0,0⟩:=
 (buy nap5 (slim19 0xe882b372db9186be3d1d94c87c31d6ac9495a3a16eb0688428190a7eac091d18a84ca85c68c784c22f8aaf85321e1002f3c22140d076779230c784837bdcbd04281c1ada3c5810a06658d563eb7aafe1caa0587cbbc1e8031883306dde2de59985ba804cfaf53cad7809eb154025a08b1ab7838392b470afc80) Kq)
theorem nrQ2:BoxEight19.Tariff.Valid 19 4 ⟨15,5380,0,441,1554,728,0,14277,1993127532⟩:=
 ⟨nq4z,by decide,by decide,by decide⟩
theorem nA7i:Window 2 19 8 65000000000000000 1 2507905 2916089 132178 176186 ⟨10000,45976956048,16344,42891160000,1993127532,14277⟩:=
 (Window.joinL (k:=2713735) (buy nap5 (slim19 0xd06d7d0293fe85606a950f77f42329f7bc527fe0eca6270149ff9b523f1684562c8b340030ebd30b5cc9f7860207bca0300039055c25bae73f5ef692b0098df392b51e794fcdb089718af41b7ef6e9355f4afc80) Kq) (Window.joinL (k:=2814912) (buy nap5 (slim19 0x33cfc434a4ffa155360003ddfd08adc712149ff83a1452f8527fdb5a2d728e1ecd3aa640207b4b9990036ba6acd3b30ba3375827808d1dba3837b5b765ebc69200a86427aae95355f4a9da2) Kq) (buy nap5 (slim19 0x1bb8b96e5a3bd0c5c5bc926abe8577d32d101cf4267aba80671fe10ed5fae26abf078ac9040ce3f837965df0338fdba1303af8f0e3caec40387b4b9990034cf18253279de121d66a008fc7351b658b1090ca469200a9af97aae95355f4a9da2) Kq)))
theorem ndp3:BoxEight19.Tariff.Valid 19 4 ⟨15,2062,1714,1601,1213,603,0,16344,2160360000⟩:=
 ⟨nq4A,by decide,by decide,by decide⟩
theorem nA7j:Window 2 19 8 65000000000000000 0 2916090 3320796 0 0 ⟨10000,40752111398,14489,42891273625,0,0⟩:=
 (Window.joinL (k:=3017266) (buy nap5 (slim19 0x11c1a73838f21074847d0155ac82f2627a871e441392cff81c7920031d38f1a6eb0534a02054aeb60800bde0382cb2e75634673f801be0c1bcb50483dadcc05fe86cd5a50d3e4d58bc71033) Kq) (Window.joinL (k:=3118443) (buy nap5 (slim19 0xf931e382f747057d9f220bdd18010549ffff000c53e87517366638a0e9f001ab49a8e6fa6514cfd805cac69fc450d3e4d58bc6d335) Kq) (Window.joinL (k:=3219620) (buy nap5 (slim19 0x6c683d7116b7800854ab2e3800c83ff1a676a7c63b3f4900173206ab83efe2a7d680586864de6640fb8d109466c88) Kq) (buy nap5 (slim19 0x6ff8e03124348008583e1b8800e58d128911ee9b7af0d4801a19ed718c56d020fa80586865a71640fb8db27866c88) Kq))))
theorem ndp4:BoxEight19.Tariff.Valid 19 4 ⟨15,1201,1306,2056,0,1127,0,14489,2160367575⟩:=
 ⟨nq4B,by decide,by decide,by decide⟩
theorem nwI5:Done 2 19 8 65000000000000000 (131995*19) 3320796 4:=
 (Done.join (((begin_rate nrQ2 nA7h).step (m:=176186) Kq ndp3 nA7i).done (by decide) Kq) ((begin_rate ndp4 nA7j).done (by decide) Kq))
theorem nlU5:Window 2 19 8 65000000000000000 0 2507905 2916089 0 0 ⟨10000,47392533648,16344,43352240000,0,0⟩:=
 buy nap5 (slim19 0x4897de38d07b41b0db028341ee14b9a10686891f80ca010604c13b801400359263873e5b3fce0001d90f364b096ac2d2000380c6a44d7973c0ea8a87cc18) Kq
theorem nlU6:Window 2 19 8 65000000000000000 0 2916090 3017266 0 0 ⟨10000,47392533648,16344,43352240000,0,0⟩:=
 buy nap5 (slim19 0x13824d283e8b50800a4bf17744833d384b07d16c1585f2541f45a0083ba4442f00472a20205d07ee480115b855b59063e5c1b29e0028d7414ca5eeddff8180690877eaf58ea74ea8a87cc18) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA7q:Window 2 19 8 65000000000000000 0 2507905 3320796 0 0 ⟨10000,47392533648,16344,43352240000,0,0⟩:=
 (Window.joinL (k:=2916089) nlU5 (Window.joinL (k:=3017266) nlU6 (Window.joinL (k:=3118443) (buy nap5 (slim19 0x1198b11635e0d062bd3fe0d78380105fd4593001477ee146a5a8a21c2b9b002ce722ac59c6954cd1c0695878efa58ea74f273c7cc18) Kq) (Window.joinL (k:=3219620) (buy nap5 (slim19 0x1ab16aec44dc2000ca84540c43b5a9a008538f887800c084bdc6f0fe9d2d92780016999513ae8ad3a7f280586864de66161fcce94066c88) Kq) (buy nap5 (slim19 0x1d41df8447436000e8bab06f639ad52008588c6e3000d8fddce1bf0828a1ab4200172e3858185a1fc45e805584624047dd0f0d5ca063510) Kq)))))
theorem ndp5:BoxEight19.Tariff.Valid 19 5 ⟨14,3118,3250,1390,852,0,0,16344,2160360000⟩:=
 ⟨nq4C,by decide,by decide,by decide⟩
theorem nwI7:Done 2 19 8 65000000000000000 (131995*19) 3320796 5:=
 ((begin_rate ndp5 nA7q).done (by decide) Kq)
theorem nA7s:Window 2 19 8 65000000000000000 0 2507905 3320796 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 (Window.joinL (k:=2713735) (buy nap5 (slim19 0x12c5da823a65707b4e6e115e608327f067074cac155e33f81d32a178db007b92ba161b202059968fa000e9670c3e7d50fdb33d09801645b265414d42f3644025a864d385e0144dafc47cc18) Kq) (Window.joinL (k:=2814912) (buy nap5 (slim19 0x2abdab588d69a14b1088043e0d0a0268762086584d69a910f8e2c2563fdd876c96120bc7bc3890b08b3ff1c1ade48431bea40cba2420521300602920f8e8ada2d409077bf29a153638399688409e61c1baf6f944988e0d4fdedc21f0706671cf60f8e28314e6a787121417c1a96032e8a0b76d36816a05058b461309e6182b0424d043e0c14ee907c1c4860a3a41b40b50305056b7d043e0827a7387016a0413af739005a820a0e8ba0abfd60949a0c85838643000da171310c8976e37ee9e801dce7eb8bde5d7f424004d0c6f09a5a1b20dc9a87cc18) Kq) (Window.joinL (k:=2865501) (buy nap5 (slim19 0xa25478d210cd8485dc2d0e2a142000f10c5e6de0e11fe3a25c59062fb89e0e2a182c139a304b8b4144af25012e2e0005c996c1bb57beea0385a43050800f64fa83a57636127d95500262718bf8ed6dc4d328068147781558ea74e2a147e6d0) Kq) (Window.joinL (k:=2916089) (buy nap5 (slim19 0x42a9f180c972c17b406f4325ca002e39e1192e24f8d20105a35b5a0010a997fa8fcd6e608756280247fbe99722e2a7db1c066b07526758ea74e2a147b160) Kq) (Window.joinL (k:=3017266) (buy nap5 (slim19 0x1349e22e3db5107eb9efe1723e83361eb007b6a415632a201edaa002da84202ff360e720205bebe618010b5b30031ef7e1d2b0688027e1e25bce37151e1380690877eaf58ea74e766c7cc18) Kq) (Window.joinL (k:=3118443) (buy nap5 (slim19 0x442717d8d07b417eceee0341ee0016cce440bba44e9a0105cbf98f8011eda258f08ac2839f11400272fcd67f52bc160f1c0657c74c5a56891cea8a8788c4) Kq) (Window.joinL (k:=3219620) (buy nap5 (slim19 0x1aa9c47444bf20007a9b4eb92e94db20085370d4b800bf9b85bdace60d5834f2801688720fe0e6deb24f40586864de66161fcce3d066c88) Kq) (buy nap5 (slim19 0x6f330c71243480085800eb3800e463f0e189698fa5afc7801a19ed718c56d020fa80586865a716161fcdb27866c88) Kq))))))))
theorem ndp6:BoxEight19.Tariff.Valid 19 6 ⟨13,1496,2315,1042,0,1166,607,16344,2160436746⟩:=
 ⟨nq4D,by decide,by decide,by decide⟩
theorem nwI9:Done 2 19 8 65000000000000000 (131995*19) 3320796 6:=
 ((begin_rate ndp6 nA7s).done (by decide) Kq)
theorem nA7u:Window 2 19 8 65000000000000000 0 2507905 3320796 0 0 ⟨10000,48478858384,16344,44274400000,0,0⟩:=
 (Window.joinL (k:=2916089) (buy nap5 (slim19 0x1f63e9584e2e21c86ab2c7212e3c7fa00862cc582001605ae57c92a7b191830500198445768890ae7d3fc025506567b7973c0ea8a87cc18) Kq) (Window.joinL (k:=3118443) (buy nap5 (slim19 0x47139a78d78341928244435e0e1ac984fce430a75bfa0106134b968014c23bb6c867727f7f6c3001e0b3e5ecc08057774c02e78689b45e0144f273c7cc18) Kq) (Window.joinL (k:=3219620) (buy nap5 (slim19 0x1e1ad030538b2003846d78b18e4e4620086297a6800187037e5ae404354ba5c8002fb3de8026d8f47e2b806a4c78ea557b9c8faa147b160) Kq) (buy nap5 (slim19 0x1f20225c578460034ffbc76395fb9fa00866cae61001c5379bef95d3f24d545f0036fe532759b1a33b02c06a4c7b15f572a75068d47cc18) Kq))))
theorem ndp7:BoxEight19.Tariff.Valid 19 7 ⟨12,1310,0,822,1904,1714,0,16344,2160360000⟩:=
 ⟨nq4E,by decide,by decide,by decide⟩
theorem nwJ1:Done 2 19 8 65000000000000000 (131995*19) 3320796 7:=
 ((begin_rate ndp7 nA7u).done (by decide) Kq)
theorem nA7w:Window 2 19 8 65000000000000000 0 2507905 3320796 0 0 ⟨10000,50346062662,16585,45085453734,0,0⟩:=
 (buy nap5 (slim19 0x23bc6a1454d3621028093dc46fe301a0086dbbd4c001d79df931bc091ea44ba30020208234d22aaee61a40291c67d979ce9ccfe7a07cc18) Kq)
theorem ndp8:BoxEight19.Tariff.Valid 19 8 ⟨11,0,0,0,0,2927,1219,16585,2192175794⟩:=
 ⟨nq4F,by decide,by decide,by decide⟩
theorem nwJ3:Done 2 19 8 65000000000000000 (131995*19) 3320796 8:=
 ((begin_rate ndp8 nA7w).done (by decide) Kq)
theorem nai9:Info 3 19 8 65000000000000000 64929942713070535 64759830336 ⟨8,34,6,1,2,88486⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,537,9088874,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA7c:Window 3 19 8 65000000000000000 0 2507905 2916089 0 0 ⟨10000,39469942182,14937,39453804576,0,0⟩:=
 (Window.joinL (k:=2713735) (buy nai9 (slim19 0x6cb60ee8bfd82344be70a5c15d191e91b92c1fc8c0bb29d951a545c41d978a12622c139e8c4cbcd15037c672473489fec69d9144144be065d88274423e662ae3d63e10eef91d1cc6d07f5cd618d6dd83ba5397063c241bd0c09e2e0ae0ce93b05151a505f63b2c0997982bcbc3144510413fbfac21eb1f090f9a8b0d6dd84157f2805c15c1d54d408265e60d2bc58e0f58f05f72ae505c1582c1415d01eb1c14ec395c07ac66a4ac0fa39cd2861c20c8e1a9e49003a2af5460309515679fdb804982a4ec40d755733d801f988904ca140dd2b470afc80) Kq) (buy nai9 (slim19 0x6e7ac9c8c2ca2342a3e465baa7188befcf2af7e0b81a2aa140d4855ecde1494f4e27e7f61044bfd126dc4df1f82908747af18e52a03d9833a8671fc1bcba00c2dd530c698e47140d48579b5fc8897f8261d8008394a81059db6416ea906f301b80897f82fa507402dd50154f49580b7547558df22a43957258a088e944fdf8040dde3fcf08a63201242f004e0409a06cfdffcc38401e1c8931a9bd075355f4afc80) Kq))
theorem nA7d:Window 3 19 8 65000000000000000 1 2507905 2916089 132178 175499 ⟨10000,39659264278,14977,39548434688,1974342786,14937⟩:=
 (Window.joinL (k:=2713735) (buy nai9 (slim19 0x35b177f25f5441957c7a82cdc58beba46f150748595d81f09d03429b0591248e611359e68921a5408ee6cf30f6bbc4185e4087026e1dd0c4623277e0d72a107166e28600f70989d0342a64f5b4434a8127c35541c09b07fb27280b3710371d3550434a818138834166e20ae42c22059b825faae7a5ddcdadfe6665aad607268c14036088e2d0815003ccf2201239846c4e610b005322291386cbfad59948274c8d4cba6ce952ecf8afc80) Kq) (buy nai9 (slim19 0x397fa3a865db61c15048231afb0db523639838d86afe67e4bccec342a07c25beb7196a7d982cb7b8c6006a595bcdc6056d468a8eee2ed6f76a51fb816c15b4727bfc0b0bad9b9340e055b5fc5c950f029879e92480b9141a480322c7c89b8798890c4e44b1f5ba0812f2243dfebe3e1ba11766cef1dcfd086717458e48e8409944106d4f41efdd01c342bb0ed7fe1d18d7d8718d74f0bccec36305974596f619ceb2e82a3bb0c43a9b413dfe05d09cb80950f02c01629c458f814c2d588204bc09c4f75c0ee7e8495d34b86d4f42259a46c31afa100cfa0a165bd077d8c6a09eff037ed8fb8458f81a2626f41dcfc0c47de080c6be05cf2f0204f7f82c58cd501dcfc15665d0809efe0a7965b8027bf11369023ddb4d4ac82762fb56688826609ae148eb556c40040dbe1a25d1a33b62a35680531f9d292eb64369f08421148afb79eecc139064afc80) Kq))
theorem nrQ0:BoxEight19.Tariff.Valid 19 3 ⟨16,7398,2602,0,0,0,0,14977,1980257168⟩:=
 ⟨nq4G,by decide,by decide,by decide⟩
theorem nCk9:(Start 3 19 8 65000000000000000 2507905 2916089 3 ⟨16,7398,2602,0,0,0,0,14977,1980257168⟩):=
 (begin_rate ndp2 nA7c).step (m:=175499) Kq nrQ0 nA7d
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA7e:Window 3 19 8 65000000000000000 1 2507905 2916089 132178 174989 ⟨10000,39734339346,14907,39842581552,1980257168,14977⟩:=
 (Window.joinL (k:=2713735) (buy nai9 (slim19 0x26f494fa45c09130584d022068894864b090966048708874814c0234f0ffc3ef271133054f1e9f7885f4be10ee2dc4128f54473afc1fac023a382460f61dd921b3868776ef530d2f5439e7ff40661381c0c9c74315640d92cb1817d16068fbc518b7bcc32b19c145877618732dfa2a8820bc71c17146a505aa7db789c8442b8d37e84adb214e4481623ba10a0193281103404c8e1f98814c0248b5de83d3ee116a160a1cebf08489b9f0d9c303eef5ef8661381dd5bd542fa2c0e1f80b6161dd06ad82340a3528327145304adb017c82bf4220680b338a0a0f4fb054622c806ce1827c073c82fa2c12c27878146a408e232160881a043add3d036708207af230146a40fbfdb4c06ce007bb9cee01b3810676e1dafd93780d81686af30e1093afeee1489f790e2000ee29bd931564c79f82b000175989ce1f9a6e1d298a261867da67dd858d65c87cc18) Kq) (Window.joinL (k:=2814912) (Window.joinN (k:=153583) (buy nai9 (slim19 0x2691a82845d6e1230563f20dd9888c52468f67e04008198c7307a1dd9c704356810dd9eea218a630664c5ee8b4c2c2eeda450522a01560596a24f9509a8c7f0106ec8453554c8730781eafc284314c60d77761a148a805dba53c08376028a063b0314c411c85304106ec080f2c80041bb15434da571e6751f2e0a920e5d8115846bae088a30f8b20010cbc3d076101cda1ce9b00203fe687caa82929f1864bf071d377d8c7cddd807cc18) Kq) (buy nai9 (slim19 0x10864eef1d94406598a990b1798241c82dc3b2880ba25c940eca23eedc68afb28bdf13e048360afc982a218be020a3726f28013e2fae0fab836841c77b8028b865e8631dc85b708e5ccc7cf2f98b674ddd807cc18) Kq)) (buy nai9 (slim19 0x27d0751c471a81324e51e222130930dcc2905a94467ad47c7d24621b7c6e83bba1101951b71c71007ab813c8d82783a54311c6663a1ba6f1043059b0d1262a816c0c8628f6c70aaa602e48e7544fa2c15a7106e24f950a161f3e1110984ad3a4987d2442284cf5838e200fd6a6f21998e073a64ae0b6060348709684fa2c17ca6c84222120ac238840e38804de2eb605b03023779768222101066ba700b60607c9eafa02d81095921792e01c58e161a484cec0838a866360c8a55d851801096e9b9c46968805869e801770acf6e5f8ee44b6c6215465e767973c0ddd807cc18) Kq)))
theorem nrQ1:BoxEight19.Tariff.Valid 19 3 ⟨16,7079,2921,0,0,0,0,14907,1998641347⟩:=
 ⟨nq4H,by decide,by decide,by decide⟩
theorem nA7f:Window 3 19 8 65000000000000000 1 2507905 2916089 132178 173956 ⟨10000,43205627604,15486,42430494800,1998641347,14907⟩:=
 (Window.joinL (k:=2713735) (buy nai9 (slim19 0x2112bf863bc4c0e4aa228199d7860900720aac48278eaf24444ea0f90b132199d705d5c7fb0889d02235b01022274954c0a62a361a9cde403896613cf000d22184838829071825f2001dc52bc93c25439f9f0a647874b7c77013cccec073480) Kq) (Window.joinL (k:=2814912) (buy nai9 (slim19 0x8a78ab58faa583bcd7a506b6b8193b48a22cc220a52076011e74040c986686b6b81823da5423ce808bc4f4008f3a223137d3b9b00e9f0e004504d0f93dd673060389d794cd000f7d0b0bbf2852001d6a800223d0707f720031331c8647876ef9743c30d6d70772b7) Kq) (buy nai9 (slim19 0x24318f2e41a541084d4501dd6c0779670d0d6d70358d91905f7c017af45b629c640a5134f711e74046966180775b01d86c25c2fbe00c0f131011e7404d8484905f7c01fddad5817df085814a09a6fc64fd040589d75d92000e619aa2a43b81c2ba5e58020f88096e0f63d07bd48647874f7d743c30d6d7073480) Kq)))
theorem nA7g:Window 3 19 8 65000000000000000 0 2916090 3320796 0 0 ⟨10000,43205627604,15486,42430494800,0,0⟩:=
 (Window.joinL (k:=2966678) (buy nai9 (slim19 0x11f9792320a000833bd6e0ed45c3b5dd8046ac5c1a93eae62f7460bbff1d414c2e851d853808e5d022f7d8bc3b5160e9af5c017ba305f3528b08e5d0261845602f7440f922aa40bdd0001f6f2a6b1c416aba0589c6d85d000dc47689bd2284a6cb64b801ba57e5cee8aecce5e005fe86c68c6f3d1cd58bc71033) Kq) (Window.joinL (k:=3017266) (buy nai9 (slim19 0x44c016387c9161dae7fac3562e0c842c11163e8851d5dba88e5d0200cf0443562e0be591aa11cba04453e4b0472e80389c6c380800e2bc3d4eff7e5da38913801b44fcd755bbe3ea02005fe86bb8f6f3d1cd58bc6f7ff) Kq) (Window.joinL (k:=3118443) (buy nai9 (slim19 0x47e55d288280020cdfef43b5170ed6ed801ab1706a4ae670bdd182efd139c530ba147486c62397408bd0c7d0ed4583a630fe05ee8c17c7ddb4239740982a56e0bdd103e26d1702f7400589c6f5ce800d4f9d5c3e87adff1e627001ab49a8e6fa6514cfd805cac69fc46f3d1cd58bc6d335) Kq) (Window.joinL (k:=3219620) (buy nai9 (slim19 0x7b4931b8def8c2f06b470539d4106979be1bdf104fde3d006f7c002098eef9e000d25aa1c26f2965afd75d80173206ab83efe2a7d680586864de6640fb8d109466c88) Kq) (buy nai9 (slim19 0x1b2527ac30b36075f8f7d0c2cd8010a03e7c6801188db9164a408d56b9bf001a19ed718c56d020fa80586865a71640fb8db27866c88) Kq)))))
theorem nwI4:Done 3 19 8 65000000000000000 (131995*19) 3320796 3:=
 (Done.join (((nCk9.step (m:=174989) Kq nrQ1 nA7e).step (m:=173956) Kq nbN7 nA7f).done (by decide) Kq) ((begin_rate nbN7 nA7g).done (by decide) Kq))
theorem nA7k:Window 3 19 8 65000000000000000 0 2507905 2713735 0 0 ⟨10000,40262839800,14964,40157064595,0,0⟩:=
 (buy nai9 (slim19 0x1ae3f2c52f43e0c4af070157bf05923ab8c9aafa27faf4a044bfd11b44c1b1e13e87b7515b8ce3f834bb1e1055efc15f31420225fe08da31410ce3f83776c2e844bfc161607fc112fe77fdb1f0cb13952be2058e9969168042a85ccac33593a72fac8004bafaede4b4980ab47801c0088264966395355f4afc80) Kq)
theorem nrQ3:BoxEight19.Tariff.Valid 19 4 ⟨15,5545,11,622,1292,636,0,14964,1978086973⟩:=
 ⟨nq4I,by decide,by decide,by decide⟩
theorem nCl0:(Start 3 19 8 65000000000000000 2507905 2713735 4 ⟨15,5545,11,622,1292,636,0,14964,1978086973⟩):=
 begin_rate nrQ3 nA7k
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA7l:Window 3 19 8 65000000000000000 1 2507905 2713735 132178 175171 ⟨10000,42557523580,15482,41181954010,1978086973,14964⟩:=
 (Window.joinL (k:=2612558) (buy nai9 (slim19 0x35b9e70e615551a3b059b2f7ac8ccca4ac17257463df1478b46c230ad00d257d6517b588522abb50b8a6f7494c5b859d2543ca16e42ba974124e5761535606825fbd0a4b473a1265f84fe07ae88e70626b4193244d8712bc6607213c5890f9b1010063c460a26307b72621ccdd8c3b597104afa7f1c7ce07d81bd90da6803c5902a8687481cfa5e6c31da80de5218517bd606a71d860b46c032e2a6445576a18492dc8285b90b92423d12fde8580f95708e70429cf0c084278a13d11a801edc909609afb0e3e7046e3f258687482173d6442f7ac0fc5c7d0155da076f5bd8097ef0381d2c50427881a8511881c7ce0c93d3b20bdeb05ff77ee04bf782e1edde81c7cc16639d3c097ee0b003e4c025fb5214030c2e006f6d201c5b02ec8856dd3336148dbf86d300390b6eb90ffd423ec7f688077067e3e2271ef8f8e067480a1c22b65d612b1f4afc80) Kq) (Window.joinN (k:=153674) (Window.joinL (k:=2663147) (buy nai9 (slim19 0x350cbd12602691906b3162d3f50bc46a591535b0583163d89e5da2922f0204986e131896d221ef808d116db8f8dc440bbc00c711e41d7faa3432e740d562f90169fa85f9e5f809e5d82a702a6843df012a6b01e1c4790821116b0b4fd0388770b043df018d3349c169fa0b4934e405a7e85a943672ed75b3ba20d0ba1f00f411d6f26088e03bdf1803e1102982c7178459aefc808900c0187d59ce9ce0088790a8bd2b2927d316b8afc80) Kq) (buy nai9 (slim19 0x35f70b7c61e4119f221122efcd8c749a371683d05f834eb8ac49c2db211ec523a715d1f2c3272808a65d18d9299684f1908fc8cf682583dd404290d11bee02e1f533885ea4da0eaf003ef5f5bc6da341d7faa3432e740dc4c52c177e6866661530ac49c2f63bee44e50015d47832233da0a0216af0fa998491446306da34213948402efcc0f12a0341394006d8b6a107d4c8321aef702efcc1745c0940fa980b16bd0403ea66da260700eaf837f040007e5a4221b6d60ce0c8e02ce1c003d174315facebee5125f9808dd72cbac24684b285869420ab0f8b2927d316b8afc80) Kq)) (buy nai9 (slim19 0x16f3ddff2946688ca83d48f7a683198deec528cc0f99448414a33fa0f00bca53568011a0eb3c69a82fe5b585e020e34e698004a98765ffd4ad76b8ce0d809d4d88cf94678706aa8e8848b0db3b65d6135904afc80) Kq)))
theorem nrQ4:BoxEight19.Tariff.Valid 19 4 ⟨15,4516,972,355,1732,690,0,15482,2046412934⟩:=
 ⟨nq4J,by decide,by decide,by decide⟩
theorem nA7m:Window 3 19 8 65000000000000000 1 2507905 2713735 132178 169319 ⟨10000,45976956048,16344,42891160000,2046412934,15482⟩:=
 (buy nai9 (slim19 0x133e311221406425a030215d271af1c00215db8a9d59bfdee00892627088010feb7e045695c6876b9b001d63e08d0da8c9fad4d45fe875dae731f2cc78246d335) Kq)
theorem nA7n:Window 3 19 8 65000000000000000 0 2713736 2916089 0 0 ⟨10000,39848280914,14491,41016538900,0,0⟩:=
 (buy nai9 (slim19 0x19c10c7c2d2ec8b25f83a135d304b69a2508117e1edeebd233a330c1271c3135d3046d3f4c867464189af59019d1876d5b895197e5ff532038e9c283c0045e6668a042048630ae43804d658ba12399c97f43801ce888c049866e535d34afc80) Kq)
theorem nrQ5:BoxEight19.Tariff.Valid 19 4 ⟨15,4005,877,844,976,818,0,14491,2035385260⟩:=
 ⟨nq4K,by decide,by decide,by decide⟩
theorem nA7o:Window 3 19 8 65000000000000000 1 2713736 2916089 132178 172620 ⟨10000,45976956048,16344,42891160000,2035385260,14491⟩:=
 (buy nai9 (slim19 0x140e533222d6e34f3fe1245c481fc720006c9f0425f966706008992a3470013e4179b5a14f0388ac0b002003421c3e6a024d38ce61307582e6f3d1cd10946f851) Kq)
theorem nrQ6:BoxEight19.Tariff.Valid 19 4 ⟨15,1992,1714,1531,1213,673,0,16344,2160360000⟩:=
 ⟨nq4L,by decide,by decide,by decide⟩
theorem nA7p:Window 3 19 8 65000000000000000 0 2916090 3320796 0 0 ⟨10000,40752111398,14489,42891273625,0,0⟩:=
 (Window.joinL (k:=2966678) (buy nai9 (slim19 0x11f9792320a000833bd6e0ed45c3b5dd8046ac5c1a93eae62f7460bbff1d414c2e851d853808e5d022f7d8bc3b5160e9af5c017ba305f3528b08e5d0261845602f7440f922aa40bdd0001f6f2a6b1c416aba0589c6d85d000dc47689bd2284a6cb64b801ba57e5cee8aecce5e005fe86c68c6f3d1cd58bc71033) Kq) (Window.joinL (k:=3017266) (buy nai9 (slim19 0x44c016387c9161dae7fac3562e0c842c11163e8851d5dba88e5d0200cf0443562e0be591aa11cba04453e4b0472e80389c6c380800e2bc3d4eff7e5da38913801b44fcd755bbe3ea02005fe86bb8f6f3d1cd58bc6f7ff) Kq) (Window.joinL (k:=3118443) (buy nai9 (slim19 0x47e55d288280020cdfef43b5170ed6ed801ab1706a4ae670bdd182efd139c530ba147486c62397408bd0c7d0ed4583a630fe05ee8c17c7ddb4239740982a56e0bdd103e26d1702f7400589c6f5ce800d4f9d5c3e87adff1e627001ab49a8e6fa6514cfd805cac69fc46f3d1cd58bc6d335) Kq) (Window.joinL (k:=3219620) (buy nai9 (slim19 0x7b4931b8def8c2f06b470539d4106979be1bdf104fde3d006f7c002098eef9e000d25aa1c26f2965afd75d80173206ab83efe2a7d680586864de6640fb8d109466c88) Kq) (buy nai9 (slim19 0x6e6907d8c47181e96871c311c600151b731db1baf1fa010a2408028012602c6fed13528cc6e52801a84474bce78a9dee600586865a718146e4dd00066c88) Kq)))))
theorem nwI6:Done 3 19 8 65000000000000000 (131995*19) 3320796 4:=
 (Done.join (((nCl0.step (m:=175171) Kq nrQ4 nA7l).step (m:=169319) Kq ndp3 nA7m).done (by decide) Kq) (Done.join (((begin_rate nrQ5 nA7n).step (m:=172620) Kq nrQ6 nA7o).done (by decide) Kq) ((begin_rate ndp4 nA7p).done (by decide) Kq)))
theorem nlU7:Window 3 19 8 65000000000000000 0 2507905 2916089 0 0 ⟨10000,47392533648,16344,43352240000,0,0⟩:=
 buy nai9 (slim19 0x1259b9da210cd07eae33a0e2a10355efa945e6dc15ce98c425c58089092440e2a10332ae7904b8b01297c91c12e2c111a45c36043f85e4a038a706119801320a3169fd7da5470994001caceb8571cbca427c003bd46b4027dd858e2a147cc18) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA7r:Window 3 19 8 65000000000000000 0 2507905 3320796 0 0 ⟨10000,47392533648,16344,43352240000,0,0⟩:=
 (Window.joinL (k:=2916089) nlU7 (Window.joinL (k:=3017266) (buy nai9 (slim19 0x52d5c1a4969822870abe84975f13bb668323cfe099f58bd1172684b08e42487e70248bcfb0421d511c9c2232023988a6e1660f9c404347d7e47935c20acb7303ac4c0fdaf41f1c77487afe6978dc61c3b93a1f46a84a1cd49122336c20deffd5e18cb006bb03a08beff433f1e1e45bd361906b0a02c1390c0aafe7151eb05c94b688a19d02c6c6b6c4d22415489a0824baf0a2e4e2c1172684dc99d90843a8251419843e71011a45e041d6260860bbe30dc6183f87931066d841e0c58b42fbfc0e2f164a1609c06aebf690a19d03249e2e04975c179edbfc210ea0b1604b80eb13053421d5066d802722b6482c1381274358c125d608bfd42207589042ea23c02c1382056ff380eb100fd8454803ac4002da84202ff360e72148a995c4e001255231eb4dffdca3e6d70027e1e25bce37151e1380690877eaf7bde48e766c7cc18) Kq) (Window.joinL (k:=3118443) (buy nai9 (slim19 0x1089efc51de2c878d917d8d95a036bb6ae861cee188ab5e02b7860adfbd561304a84bfe23208269420a140b8365680dbcbdfe15bc305abd3bd0826902519ce302b7840f9bea0c0ade0000e31ea76cfabe9ea0588fda0188009f42975e4913a743d6fe0013c54b1e1dcb27b1d5805584634867dd0f0c39e066c88) Kq) (Window.joinL (k:=3219620) (buy nai9 (slim19 0x1ea3972a376be0baf866214c870413bed786ed7c13d274c41bb5e001f3285010f714332020980844d800ce847f163c0457b1dda20016d8ff6d576b8cc55780586864de662b8dccfd4c66c88) Kq) (buy nai9 (slim19 0x1a2e70882e854074682600ba15001099c274f000f9f1f2f9597011b31d1e8017b3bafa899b7d0a7c4056a86522e7dd0f0d157c66c88) Kq)))))
theorem nwI8:Done 3 19 8 65000000000000000 (131995*19) 3320796 5:=
 ((begin_rate ndp5 nA7r).done (by decide) Kq)
theorem nlU8:Window 3 19 8 65000000000000000 0 2507905 2713735 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 buy nai9 (slim19 0x4d3826e489e12246f78bc40e271121c61a1e6a2080623520e31883bdd5410696fe1bc64bcc30a9d0ccff043164dd05df0d7a8a23602ab8ce7048fec1342441a20713089880cb0e31883cb8ed00615381a898d70288d80b8648241038904fd440306153822e39728207100fca2758081c418c4b62455f002d432088a3252b200103d409305be2634836678015af498f8d78dbdf7400223c63ffa7999b0dafc47cc18) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nlV1:Window 3 19 8 65000000000000000 0 2713736 2739030 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 buy nai9 (slim19 0x27fcf2fa487a713dc037e23fcc89dcc9dd11de304e5c86c88defc26e9637c467701352483522fb18997ee4d915d544c35de3889e9025d6212e4473a12c8ac0f21f960953272810dc7c4a0fbb9485e2224c32cda42704123f3c7920f7b090e72b2905ba047ea563881db623b08912406cd11b5faf71ff6008c9d8388fdac845c5a5687dd48229e54243e697112cea391ef448885593a8f59f043a1e9ac79cdc218c8d063c66010a41b241df298840f7ff0ed914417f36ec75c70207b58203a62a101b8f6e1cf0e07fcbe238e583c3f5da97071c021f6abc4a385f30f935c1b1bef307b8ae070dd7603d3d9adc6db961e5ae7e4365bd0f0b88461aed78774d41e0d56883b1f2f1469b281d4bf74e345870e842fe219ebc8731368a8cd5ac3902df8c65abc1c3e10ca325500dfd677b18ea186ede6aa8c54d436e8fad861a4e1b3180ca3051a0d774aba17e8606aaf3540bd3fc34d2216c5d9e21a26638a2e4e30cf1e74416e6b066850690b532032bd9bcc59976191c63562c4ad0c6d056015e4f8625f33d0ad24830ab342c5590818137b022a4760be8bc4814e3485e3e0c20a516c2e9b57085189c170be264284400b65184f13e1905a227c909d0942c8e3d0c4d82e1605bfea2640a0ae23a0012dfe0560d0f8094fb82a847144497c21501432a243d30a603a5d11de3051fef9888cee0287e52d44575413febf1a2239d09df386510dc784df93f7884e08267c9bc8416e812fe746620366095f66780fdac849fd25b07cd2c247ff6e43d67c1200d5361e33008e0f04e0ed910460c9e3074c54228939683960e11064a401c2f908641d330dd760422981706cb7820999c94355a2100f77da1a2c307e933eb0cd5a83e56a44064aa01eb25fe8315340f1d0f381828d07709dea0bd3f83a9705c85c9c41cd5578c2d4c80e2ff0cc1625606fad2070ad24836eef128548ec1b048cb02945a0d48f128142200688379c09d0903361e3204c81419420dec253ee0c6a283a121e90619f59908cee02ff92b18447381792ba54213820b951ea0101b305b0cfe007cd282cbbc5303c66015fa23a01d3140acc135c0e17c054e041b06cb7829b3c5b834584147dd0ac192a80a11efc80c14604f30e4005c9c026ee0d102c4ac132453541523a096a2ab80a11004a1c6e104c8102479a660243d011f5a96c111ce08d8d8b6080d9045c485903c66022681d981c2f810faa74c0d16008628b2a060a30424dcba02c4a820cbd93814220103c99fc090f4080bd0880406c03fdc8e501c2f81fb669f00c1440fc3f4d40508807d8b9780203603e8f12700c1401f35f2400406c0f9718e00101a0aa3244da3f979e3ca480a1078b1000f7fef86a522e74db3cc5001c9f95b3a61e60af07804a246dd0d7eda28daf207cc18) (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nlV2:Window 3 19 8 65000000000000000 0 2739031 2751677 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 buy nai9 (slim19 0xa108b2792499c5048b41091dcc280688c848b6513f45c72243f209f2ba9912118c4f5a3a98901c4278f51a447d6113b8c3b723cf009d4efad11d97c4e6beef88e5bc271831ca46f5d137d36d3235ee09b728a691a1684d7dc34c8c9b226a12256461581341b25822eeb89996a2f1169584c8fdd008adaa262a36044535413063fa8227e9897bb29b9131484ba22ec8891a225b3663a4455012cadb7e220e7895e025210f9384ab4a83c87598253ca8724374b128f7ee7219e50940550d90c12449c757508599024c6042a4294712542edf212e30922ae1990891448da284883d88244f70fc41b431218e77920be109050b8190510447ed1c788218023d8e72440d3e11dda4d3204de88e76b551018f047002460805762362783c3ff3a11a26fbd1fddc88c9d1fc0fe0e0461363407e96e22ec1c8c3f1361167445d1f6da88ac3d8a8fa8d04526c9c07cd662275d4e03e332112c1edf1efd8088eac170f70bc443a489c7b15c21ff99983d52d10f1081f1e8d6087122108f38ac434e03507955421897c743c72910b5fc551e1d408539d938f009c4261eac47794c211375ec3b925107afbf81dad208361cc18ec8884175f01075d42209d7e903ab20104003511d3cf8818a4100e9078408a36e47413a2027a83a39d1c10051b4e1cccd87fb31a80e58683f9eb08c725321fb1eb9438f180fca40481c5cb87ddc5cf8e20583eb34e80709281f3c4160381130f8f6ea11bec907c05eba8de8443dc834b86ed201ec6bb9e3730f0f54af5b1b7c707a300ea0db0343cdd54f46d1181e5153323650b0f19feeb1b0c50785aa9a8d78243bf2b1e86b5101ddc011e357060edf59d41a9c287685a0e8d40103b083db4699061d66d790349020ea4c9301a2c0874b13d48d08003a1e1cd867cfe1cf1cfb633afe0e6a499919bbe872dd63b0ccff0393441d4660f61c7ceb3032cfa0e2fd7ba194bc07109f998c97dc384a9f6c644ec1c08236e31ef50df57ccb18dba06f3748d0c5fcc37615aa4628e41b938af6310f10dbb3594186b806d6537c8c27bc367866b460cdc1b1f1b6c302ed0d80fef017fb586b93ad70befa8358fb7385f0d21aaacea62f4e80d46e242178b3869c2f508bb79834a771d05d4ca1a36b77e2e6e40d0cdc89171b1867f2f6b0b7f8833bf8aa85b8c219c2d0182d8e00cd2ef0116aaf866239b60b477432d7f65c59cb8194f12ca2cadb0c9916dc163ad064553008b0f6431f0db6c580b018db92e02bcd70c5f5dc515cab062879f10ad754310a2f30564a818684b142aed30c25c122155a9060baf4e0a9f443023e78c5489e17f536682a0ce0bec3e7b14ea685eef1e00a67302f3e2c2452c96178268bc292ca0bb2dfc7147a485d246a60a2f202e58f3d05108e170fdd90284c60b79a2d0140a285b5ac8a09f7102d7446744f486169d90c2276c10b40858e139a00599228d89befc2c901c444d87c162b96f2268bd0b07925d1329e057cade30986ec2bac9f004bc7415b9eca625ab90acec78a12b9c05604db8094edc2ac9c8404a06c154896ea24cb50a9623a212499854401598916c829e792b04846214d7933023eb00a5db18411d978527ce3e88deb829062a384685a1466f78a230ac0a25702f11695850bb3ed88a6a828258b5444c5213f6c258222a809ed62ef10f9384efb217886e942745b3dc430481386f2ae214a309b589601089104d3ce910836842666d2b4414401317a0262069f097def631018f04b8095887fe74258864183f83812a888a61f89b094673d30fa8d049c53cd87c66424ab6f3c3dc2e123a30c41ea96090f59780f38a8480cf93078e5023cfa60c3c02611cc71481dc9208d88ca00ec88846572c707564022f50e183a41e115f4d3e1ce8e08a20ef30e586844a3e4d071e30221bbec03881610f2c8e41c089086be2b60de84042f335c86e61c2143c26036c0c108700e21b285083616610d7820414594386ae0c206d540c35004101bfbea1a4810800ad7d0d08003f9b1df0675fc1f988368333fc0fb1c9ea1967d07cbac700c97d83df3f7c863de81ec563c0317f20f4874fc18878079723ca0c27b83c50a7f0605d81df439102fbea0ee01f8c17a74076319b30bb7983ab161b05cdc81d251e002dfe20e78d77e16c70072f957e0b477039166210595b41c5832482c3d80e12ad4a15e6b06fcaab10ad7503780477055da41b8dc6582a7d00dadc9c41506706ca63100a673035ef62f0525941ac6042828bc80d4a42ae142630698cd8609f710346412f04ed801a011c9c26fbe0ce8314e1345e0667f7270986e832df17a04b570193f716c253b60c87c75a1265a0637f93c0916c83160eae047d601881418c237ae0c292554118560608e48c08a6a82fea33304455017c6d53821ba40bcc707c10a5105dacc4c0836802e7b8ef840d3c1710a5801ff9c0b71e6780fc4d05adcfe007c6602d15fdf83d52c165f0d341e3940b19b5fe0ee49058207510756402bba45f039d1c15b27f181c78c0ac413d20e04405578db706e6182a69457836508150b6d741ab820a714c9c0d240052e8a130675f829243a1032cf8146a79c018f7a0a21a0700c43c05071d360605d827ec30582f4e813d02d641737209d55b8a0b63804e16b5a0595b026c250482bcd4133d1f6415768098ccaf20a83304bda39e05259025a817e0284c412b2113013b600948508c09a2f049befa804b570249ed97024cb4122fae6411f580908435208c2b047c7e2204455023a7fd48214a011b6ad241034e08ccff3e07e26045f7d7103d52822c52c281dc901147e2840e7460896ef14070220445230503650821f7dec01a48010e40b0c0cb3e086671140621e042d9dea02f4e821419d1016c70108be3d40af34083be32c0541904191cb40284c020a3d8081345c104034a40932c0817a7a8046150407cfa50214a0202009d80fc4c1001a4b80772407fa10220381103f9de7101a4801fb766a80c43c0fd0cef005b1c07e365de02a0c03ef6c4c0134581f6afbf808c280fae33a003f1207d3e9c201c0803e897b900c4381f3badc0054180f9a3c780230a07cbc83e00e0403e574ea0054181f2a52e801c080f9529740070200101036a0d8355ab2a70a180243000fa928f1aadf2c0085cef80223d23b35c506748e3006850754be7e2dacdc1bc7cc18) (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nlV3:Window 3 19 8 65000000000000000 0 2751678 2764324 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 buy nai9 (slim19 0x9fdac259226344f1b33088fa6427248c0c470d6135dcd222323d8994af369160804bd3d9348978825813bac43f69128c495b21986892bffca909ac8488ef200834ae23def83840dfb11bb471d200d008c38cc38fd514454bbd987d1d2223da2e63dc8e10eab7871e819085b552f8f0f5c420a985476ef8209d4d943ab20101ab5411cf6287f366d28e49a83ecbb09870c1c1efe3324379b30f4b4df41b6ab878bc9110d83f03b8f89906a9421d60761c348450e7ca50319df507248e538cbe3c38567994646661bc46668316d80daed36c1853e06bdc4080bf884352136dc5e38c1a2a420e2e56a0ce20b2116c87865782518b32cc31f05b04580b018927cba2b3fd0c16786e153d085f1e7290a6d182ec4f49051dd616fd843e2828f0b4c66d113b1a058d124a09a7602ba014844bafa156c0c3c251220a842558122630529366e88e1ac28836afc4582013deda9621fb409be2ef5109ac84c68d37081bf4257065b03f5441256d9161ee4708faf2cd0f0f584655bd7875640226aecbc3926a10d5fb741bcd9083b8baf0d83f040631368690881f763c5832f8e0f5e27aa18b6c0780f37d0bf8803a99e5485cad41c97bf0c2ccb20df23950159fe06ccc9010a6d183507dc085051c19d719bc269d80c9664f612891062149b108e1a82fc10c3043f68173f0d6c206fc0b508e700f7230581bce30756402ae1b0a0379b014df3d501a4220a293b900c5b604f2b8ca05cad026920d202b3fc12cd425c14146092c135809448047a8aa3043f68230796201ee441125a0180de6c08681420062db0420f8a202b3f82082b580128901008fd6007b9007ed9fb00316d03ee1e4d0128901f41eb68062d80f94f184018b600007cc75039ff8b9a2f0a17f851000faf3755175e5d06d048d8021ffc07c82dbec5e5280685074ecd7e2dacdc1bc7c17e) (by decide+kernel)
theorem nlV4:Window 3 19 8 65000000000000000 0 2764325 2776971 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 buy nai9 (slim19 0x4f1decf88fa7826a0dd724613412d9986722296093179bd90a49447b1b2f481a3a22ec165a3f11510ffd6101ea870844e42f8ee418404fa874739fc1f3c7f0a380f60f28d1891b2778759ce8e0d239c38fab1e0659be1b941528310d80d55b6dc17a680670df278b632031b8ac1c5798017f619782a0b90b88689d14258858b292989a2a42a9380184994414683da02309a09c42bb810a4904aa817207e228239c32003b90610f495ae1c07b080ef4680d23983d2a50a8621b01cf63a882d8c80db041341505c06756f2409a2a030b02fb84613416ea15a41f88a0ac779d20e03d0512a5a60621b02642f2382a0b81218edd41184c089b66360701e04204c7c02a0b81ffbca500e03c0fb1d5900380e00037459565152f462148a1f5b928010189b679e39c3d191de58022a21aff16772aa7d14068bc75a1d7e8374dcbcc7cc18) (by decide+kernel)
theorem nlV5:Window 3 19 8 65000000000000000 0 2776972 2789618 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 buy nai9 (slim19 0x4f1decf88fa7826a0dd724613412d9986722296093179bd90a49447b1b2f481a3a22ec165a3f11510ffd6101ea870844e42f8ee418404fa874739fc1f3c7f0a380f60f28d1891b2778759ce8e0d239c38fab1e0659be1b941528310d80d55b6dc17a680670df278b632031b8ac1c5798017f619782a0b90b88689d14258858b292989a2a42a9380184994414683da02309a09c42bb810a4904aa817207e228239c32003b90610f495ae1c07b080ef4680d23983d2a50a8621b01cf63a882d8c80db041341505c06756f2409a2a030b02fb84613416ea15a41f88a0ac779d20e03d0512a5a60621b02642f2382a0b81218edd41184c089b66360701e04204c7c02a0b81ffbca500e03c0fb1d5900380e00084fd7ff0bab8132148a1f5b928010189b679e39c3d191de58022b5575d77606391834068bc75bf97e8374dcbcc7cc18) (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nlV6:Window 3 19 8 65000000000000000 0 2789619 2814912 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 buy nai9 (slim19 0x140b16ca2468709de3b9811ea404db7b2108d024263ef1684559412d1198a2218a8941689490c25c48d25e0083c3223ccdaa840b9b119853741fc8e88a523438f9a7843f13fb07a840215cd8d63c1a210609d171d7920809718b8e72983f14ede47144e1eef5ff2377a90f2a3dd71b295876e73518d4ab43a3eb0406805e1c85179232db00df5902418d9906d45b908c22d035700c705ec6c1a1eed542e3b80cc3107c1689c863b6df60afaec30ab60e45587a17be1238299bf0b9372ae143a085a40ab109d3082bf3f9784c48815645e2e24fc60a67adb311ea4050ec08508ab28274eb30443096131482be205cd094122a70f9a7847c4eec07834422c2791839ca610d25b7e1bbd4082263700d4ab03ee267d865b601e5bf930308b40ea51c1c171dc070f12830afae8366584485337c1a2e190c274c20c9774ca127e3060d793608ab282e8790b040b98165994f41e0d00abc21a80ddea05283ec0065b6027aa0d782e3b81315ca7c14cde093274e2093f104710101040b982269aac01bbd410b91e540b8ee0829467c049f80400af4701bbd01f9600d0093f00fac608c024fc001cada3c71a2d54b21f8a2ce6ed0010223a73195627ae44ac00022dca5c23fe456107e4068bc757e57e8374ddea87c17e) Kq
theorem nlV7:Window 3 19 8 65000000000000000 0 2814913 2840207 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 buy nai9 (slim19 0x1401b99e2451a099e28b0116edc49ddfa5c85a74236639a63febd10ef28ed1e8200815d9538e870c3da333786e68c1d4d1cb6344c90de512d718b2606923e338b9f3c3193d554572a4174d656428ad50ae9f7dc12e2c05178db708b76c25da39003febc1181815c1d0e1080ec12a0d13203b0bef185cf9c1ae9b88828ad40c373856116ed0587dfd707438028190f682e7cc124a32d8116ec0878ced405cf904073f580173e00c8a63cf418011d6d120e55a5a905e8638025fbc32db228bf32a4006814774647f8790e2a147e6d0) Kq
theorem nlV8:Window 3 19 8 65000000000000000 0 2840208 2865501 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 buy nai9 (slim19 0x131b76b2229fb88b8df4c0fbcf83f28a920715081c4af372325cb0c84ca2e160888574fbee097160255fbb843ef3e0fa8d2a8192e50669d73f097160296b5f38325c8112293cc0c9720005c996c1bb57beea058a63cf4180129de364893184dcf7fe300262718bf8ed6dc4d32806814778157f8790e2a147e6d0) Kq
theorem nlU9:Window 3 19 8 65000000000000000 0 2865502 2916089 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 buy nai9 (slim19 0x4ea16a988eb1425171b5a43264116fd96d1f79f082a86a48eb05c3ced95986d1e21c464320325cb0d0c9c881715285fc26e48a7df82b9ba6cc4b8b013b2c42e2193208d0f8ac0eb0583e80e19064b941b6800d429f7e0be801a810c990526c715064b9023ff1d3821930104788880864c002e39e1192e24f8d2088a631edc80119dc3ca715434551161180247fbe99722e2a7db1c066b0752677dd858e2a147b160) Kq
theorem nlV0:Window 3 19 8 65000000000000000 0 2916090 3017266 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 buy nai9 (slim19 0x14e07cae25f6d8a4728eb12ae4850f0f7549309427d473a4485011398502e238dc89a33d439179c04bd30ee08965025464056437df12518ca62124b0900071090453846ba74487fc0a22ba85cc3eabd110bf83b1ebba085d63510f10b041a69b94761c62031458239d9b0fc7b33a1c52907bb6f070ddc243c98a4586c7821dab1b82350780e85166119e98071a5e600ca79c37922e1c62d3e1b28f9de303560d4497e717806867a71ce0b731432956c88592f818ac14c42b6340c06ed2e1517585dc081a8a3e8c2da5c0e04f8b4163635b6269120acd0e1712ae4853faa64890a0028c7ea2445e7013c9ff9c21bef0998761b1045384a61f0c07d5782402bb943c42c116b5a941cecd086b4cba0ddc20410d15386a0f01f62ee18329e60f216bba181ab0749a47a0b7310381d670856c681afba9bc28fa20cf7181c134890639b885090a002fcd3fa0437dc16ee675c1f55e0aff995a0e7660546950206a0f028822a88303541375176815b1a095bfb9e09a440482e4f40437d822e3c2501cecc10ecc5300c0d4083f1c5404d220409fdf401cec81fd72a5009a440fca3c1402690002da84202ff360e721f8a995c4e0012315abcc9b798c7fdd148027e1e25bce37151e1380690877eaf7bde48e766c7cc18) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA7t:Window 3 19 8 65000000000000000 0 2507905 3320796 0 0 ⟨10000,47627938960,16344,43814317698,0,0⟩:=
 (Window.joinL (k:=2713735) nlU8 (Window.joinL (k:=2739030) nlV1 (Window.joinL (k:=2751677) nlV2 (Window.joinL (k:=2764324) nlV3 (Window.joinL (k:=2776971) nlV4 (Window.joinL (k:=2789618) nlV5 (Window.joinL (k:=2814912) nlV6 (Window.joinL (k:=2840207) nlV7 (Window.joinL (k:=2865501) nlV8 (Window.joinL (k:=2916089) nlU9 (Window.joinL (k:=3017266) nlV0 (Window.joinL (k:=3118443) (buy nai9 (slim19 0x13bdd6f123d520901f60990499c413218fc754521d2fc1d0341ec0ce70ced16cd7059dea4509c5c42664a1484126610088c961a0f60687d83409c5c029ca9810341ec111255580d07a0016cce440bba44e9a058abd1c95801377819f7cce30352406180272fcd67f52bc160f1c0657c74c5a7a3014ea8a8788c4) Kq) (Window.joinL (k:=3219620) (buy nai9 (slim19 0x1e69060036ff30b999ca2149fb040c77c586dfe413b53fa81b7f80007a9b4eb92e94db202096e1ea5000c9f08a190356e59ea9a4801688720fe0e6deb24f40586864de662b8dcce3d066c88) Kq) (buy nai9 (slim19 0x1b3896f430742078895bc0c1d08010a00854400119d93da75151a3edf43c8019d33143d26d741522c0586865a717dd0f0da0ac66c88) Kq))))))))))))))
theorem nwJ0:Done 3 19 8 65000000000000000 (131995*19) 3320796 6:=
 ((begin_rate ndp6 nA7t).done Dp Kq)
theorem nA7v:Window 3 19 8 65000000000000000 0 2507905 3320796 0 0 ⟨10000,48478858384,16344,44274400000,0,0⟩:=
 (Window.joinL (k:=2916089) (buy nai9 (slim19 0x77937fc8d07b020942d6c341ec1fdcb5d966b4da2eba010af65105801ac244390730ae9d9ed870017c8ee6b1f7c776ad1001d4c6352f7973c0ea8a87cc18) Kq) (Window.joinL (k:=3118443) (buy nai9 (slim19 0x132f9d7222342884ab3488ea8a43802986c61b9a16ee7f4627171090a9c8e0ea8a036dd78384e2e014908098138b816ff28396d4020b8b2038ae66e078015dede2cfaa1ad1d7f466001d227849086c3e2d9b0031846973a9ce9ccea8a87cc18) Kq) (Window.joinL (k:=3219620) (buy nai9 (slim19 0x1e75849a371660b9e489314a86040e060106e2cc13bb7d601b8b2000ca84540c43b5a9a0209720bc6000cae920dbb314a6f1a0530016999513ae8ad3a7f280586864de662b8dcce94066c88) Kq) (buy nai9 (slim19 0x6ad4f378be08c1d9c9c202f822000e8bab06f639ad520109cf9a3680101561b14e590fe352d8f00172e3858185a1fc45e805584624047dd0f0d5ca063510) Kq))))
theorem nwJ2:Done 3 19 8 65000000000000000 (131995*19) 3320796 7:=
 ((begin_rate ndp7 nA7v).done Dp Kq)
theorem nA7x:Window 3 19 8 65000000000000000 0 2507905 3320796 0 0 ⟨10000,50346062662,16585,45085453734,0,0⟩:=
 (buy nai9 (slim19 0x234231fc3e8b40d7e68691774384c03d8007d1681847b8781f45a144bb6c3fd19155bca020ae77301001598c56dd0a24dfcc158c8018c67e34aa5b205e9cc02fe8620f29ce9ccea8a87226d) Kq)
theorem nwJ4:Done 3 19 8 65000000000000000 (131995*19) 3320796 8:=
 ((begin_rate ndp8 nA7x).done Dp Kq)
theorem no3X:Low 2 19 8 65000000000000000 (131995*19) 3320796:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwI3
 · exact nwI5
 · exact nwI7
 · exact nwI9
 · exact nwJ1
 · exact nwJ3
theorem no3Y:Low 3 19 8 65000000000000000 (131995*19) 3320796:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwI4
 · exact nwI6
 · exact nwI8
 · exact nwJ0
 · exact nwJ2
 · exact nwJ4
theorem ngi1:naa5 19 8 65000:=
 by
 refine conclude (j:=3320796) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨5461,3104,5467,75,3330856,63184428144691⟩,⟨4404,2517,4405,60,3354654,27091210300279⟩,⟨2047,1185,2036,27,3417029,1300381647681⟩,⟨1001,585,996,13,3501007,75849908757⟩,⟨793,474,791,10,3710024,31930902041⟩,⟨803,500,819,10,4166542,38985895110⟩,⟨1446,986,1538,18,4813722,558090488964⟩],by decide+kernel⟩
 exact⟨naked nBe8,fun _=>no3X,fun _=>no3Y⟩
end Aster71.Contact.BoxSail19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4S:Hexa18.Net 132178 17 7511 2489 0 0 0 0 14937 1974342786:=Hexa18.naa4 0x2c02a8cc40000138802c02a8cc40000138800400389e8000001f402401cfac80000138802401cfac800001388004002e5d80000027101c011fef80000138800c006bda0000009b900c006b63c000009c4004001ec04000003e8004001ec04000003e800400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4T:Hexa18.Net 132178 17 4117 5087 398 0 0 0 15486 2160360000:=Hexa18.naa4 0x400468fc800001e3f0040044494000001f4038036890400001e3f03402f547800001e3f00400379b00000027102c0226a1000001e3f0fc0b6d0c01448bbc300c0080c64000009c4020012e67c00001e3f008004f070079406ad004001e3e8000004e202c01304f8419038b500c004c69416bc0fbe00c003d6f83e3011a30040012258255002c5004000ab68000011a3 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4U:Hexa18.Net 132178 17 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x40046914800001e3f00400444a8000001f40380368a1c00001e3f03402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
theorem nq4V:Hexa18.Net 132178 16 5576 0 655 1287 609 0 14954 1977629554:=Hexa18.naa4 0x3c036ee8400001d35004003a694000001f402401dde38000013880040030f9c00000261004002fc1c0000027101c012874c0000138807404553f8201459a80240148b0c0ac41d19004001f178000003e80f0060e4b8045123710800337ea802e09bcd00c003d2f40000138801c00678a802c043b101400498a80330303b0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4W:Hexa18.Net 132178 16 2790 2211 1955 1089 0 0 16344 2160360000:=Hexa18.naa4 0x2f435e7488b81157d516416f5fd04f00b51921c1f0a868740139471dc1b47ee8740112370b4091031c28fc77b40540422810128038f501400de1c003b00fbd058033236806f454e5008004725c004c0823004001e7bc000004e2014007882400001fec00c0043f580000148700c0038ce8221016e9004000fb6819c807a3004000a43800001289 (by decide+kernel)
theorem nq4X:Hexa18.Net 132178 16 1201 1306 2056 0 1127 0 14489 2160367575:=Hexa18.naa4 0x78085d554000038990700753f300000389906806597f8000038990600571cb800003899058049a9a80000389905003d83200000389904803268a00000389904002830840000389903801f2734000038990300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq4Y:Hexa18.Net 132178 15 3118 3250 1390 852 0 0 16344 2160360000:=Hexa18.naa4 0x4c04ce7d00a6c27c9024021e9e8044014641dc1ac6d9838c11a8c0b408ea6780f107b6805403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c (by decide+kernel)
theorem nq4Z:Hexa18.Net 132178 14 1496 2315 1042 0 1166 607 16344 2160436746:=Hexa18.naa4 0x400389e40000027100400389e40000027101c015d548000013880040030970000002e000c0082a80000009c40040024e10000003e8004002417800000402004001e7c8000004e2014007886000001fec00400171a8000006ae00c0036378124019e0004000f38016d408a0004000a05000001306 (by decide+kernel)
theorem nq40:Hexa18.Net 132178 13 1310 0 822 1904 1714 0 16344 2160360000:=Hexa18.naa4 0x40038e880040026801c015ea7800001388204185fee953a16d1805403c289831403e4c06c04325b846a05ee002c01b1498235025ac02401205e81b4027b00040019de8000005c800c0045678000013880040010940000009c4004000e9400ee009e80040009c4000001388 (by decide+kernel)
theorem nq41:Hexa18.Net 132178 12 0 0 0 0 2927 1219 16585 2192175794:=Hexa18.naa4 0x19c15b29c46e690da501000b22a000000cf500c0083d60000009c40ec08d25182238dfe91340b6add839092483004001ee78000004e2004001c9580000056600c00493e0000013880140051b240000327f008001ba10130c16de0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq42:Hexa18.Net 132178 17 7398 2602 0 0 0 0 14977 1980257168:=Hexa18.naa4 0x2c02ac7080000138802c02ac708000013880040038f08000001f402401d1a900000138802401d1a9000001388004002e9600000027101c01217b000001388048028926800003a8100c006c050000009c4004001edc8000003e8004001edc8000003e80040019bc0000004e200c003d5580000138803800cfdf809ec86db0140049d7006602fa20040009c4000001388 (by decide+kernel)
theorem nq43:Hexa18.Net 132178 14 2958 2142 701 0 940 678 15817 2090659426:=Hexa18.naa4 0x800776f0007404471dc18ba32c0d4120aa01c0148db00000138801c0148db00000138800c007a740000009c401400c04dc0000116d0040022bac000003e8004001ca04000004e20040018b10000005cf00c0042c7c0000138802400a64e87a9040e90040010538160806690040009c4000001388 (by decide+kernel)
theorem nq44:Hexa18.Net 132178 14 1496 2297 1042 35 1166 590 16345 2160449410:=Hexa18.naa4 0x400389e40000027100400389e40000027101c015d548000013880040030970000002e000c0082a80000009c40040024e10000003e8004002417800000402004001e7c8000004e2008003034c00000cc500400171a8000006ae00c0036378124019e0004000f38016d408a0004000a05000001306 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq45:Hexa18.Net 132178 14 1205 2379 1060 0 1432 0 14871 2160420442:=Hexa18.naa4 0x6806382f400003a1702001c745c0000135d0580484f7400003a1705003c4a7000003a1701801064980000135d0400277b8400003a170040024c88000003e8010007ad580000135d028010737400003a1700c00466640000138800800223f80000135d008001d540252c13780040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nbL6:Info 0 20 8 78500000000000000 78500000000000000 78318855515 ⟨6,19,6,1,1,88339⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,316,5346397,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nBf0:Window 0 20 8 78500000000000000 0 2639900 3372861 0 0 ⟨1,0,0,7340032,0,0⟩:=
 (Window.joinL (k:=2825885) (buy nbL6 (slim19 0x11286a4e1f507083df8680f07e43f44d1dc733c81e4d666a371cf0e7c75421a4dd06e942320c869434a3b17c5f32018ff76e02d17b0bd70303154b305976c4e0a05442a1d5c604b27813c140d623127093ae01010489044b25388783f01fccc980371ce0ea3eff6190d206b3248e0b45e830bbbff0502a0160010f02312609dcb0940f07e0464c2ae0643481f358df8281500de49d500f07e0645f6060502a02ec3b400140a80c88eadd950007c69cf8913c19cce361180147c6a0e161f2cdead005cc8669388efd48c36506bc22) Kq) (Window.joinL (k:=3008210) (buy nbL6 (slim19 0x11afa5c92048708558f978f31243ea1f88c71f0a1d4cd9ca352c00da510c918afd86524ccc0b64dc2e94e5a0538e4154e921225fae09ab3168111748458cd880798901eee0250352c00d94b49216c9b05e0a1ea097eb82813cf583cc4810dd175c16c9a071850540798903166c8c01e62008895b32480009c5371bec5465e83a426801aaffdc0a13cbec732805fe86e6d18efd48cd15c73480) Kq) (Window.joinL (k:=3190536) (buy nbL6 (slim19 0x43c9d5cc7bac21d2f6c743500a0c42003b1615984f9609488d5701ebf94883500a0b120f8411aae03b21b74046ab80389aac7ef000ab0f732646509ad1b8ad801a0224b7c98087d6d6805c1c6959e873f94d400c6bc22) Kq) (buy nbL6 (slim19 0x82250e48ed1703161141458e8a10ff5fc61da2e04eb651c0768b8020a223c2f000d8a3f537c275b0acbcef801db6c06dfee3d6e606005c1c6ad2c873f94de43c6bc22) Kq))))
theorem naz5:Info 2 20 8 78500000000000000 78500000000000000 78318855515 ⟨8,38,11,2,2,88358⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,345,5832433,180400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA8c:Window 2 20 8 78500000000000000 0 2639900 3008210 0 0 ⟨10000,41444284968,14937,41428147362,0,0⟩:=
 (buy naz5 (slim19 0x1a35259c518770aa3830a1e92c843b619d0a30ec1bc9f60428c3a696b5147858de3f6220207d8cd30803766ef8732bc043b9d02780513aa161428d4b6b944026cc8ba1c7fa58931bbcafc80) Kq)
theorem ndq1:BoxEight19.Tariff.Valid 20 3 ⟨17,7511,2489,0,0,0,0,14937,1974342786⟩:=
 ⟨nq4S,by decide,by decide,by decide⟩
theorem nA8d:Window 2 20 8 78500000000000000 1 2639900 3008210 132178 175499 ⟨10000,45251749680,15486,44590440000,1974342786,14937⟩:=
 (Window.joinL (k:=2734722) (buy naz5 (slim19 0x11ad29c239cc707df4f5e18c55837a0cfe8a523c18694b44420e60ab4f97e18c5504c112bf0841c822eeca08210744c97b06da66b0b13fc0384eb02a000092964c9cf927a326675c8018847b56424cd6b728865fe86dd02561984c62ac6f851) Kq) (Window.joinL (k:=2825885) (buy naz5 (slim19 0x11a950e839cc707dd24c418c558378d1900a523c185dff9c420e60aae7eaa18c5504bd66b70841c822ce9c20210742ffa3d9232775bc89c0384ea26110008e036ff151b745659b55801692d3f2e6e0a81f07845cac696ce561984c62ac6bc22) Kq) (Window.joinL (k:=2917048) (buy naz5 (slim19 0x124a6da23bd110825410419a2b8398e2570aae7419414b44445ca0b136dea19a2b04eadd31088b982420d4b0222e43959d5ebd413dd480c038516cb46800a7ecec31a6a34e8ce94f001c03ba1d8372f41acd445fe870a2d5900fccd15c73480) Kq) (buy naz5 (slim19 0x231ac13c711160e5db9322a66905cae5ff0e2228264ae9503888c1dad8aae158f35a9d402053d1672800b97a3fb91b8392a2256e801bb4b012fbe4fadd09025fe86d1195900fcd400c6f649) Kq))))
theorem ndq2:BoxEight19.Tariff.Valid 20 3 ⟨17,4117,5087,398,0,0,0,15486,2160360000⟩:=
 ⟨nq4T,by decide,by decide,by decide⟩
theorem nA8e:Window 2 20 8 78500000000000000 0 3008211 3372861 0 0 ⟨10000,45252536112,15486,44590880725,0,0⟩:=
 (Window.joinL (k:=3099373) (buy naz5 (slim19 0x3f992ae0c471c161767f4311c60020509fe3e2c2d1da01056f1dd8800e6dfa6317bd3a8f73cd1801fa3ac114454776fbbc05fe86f314579928dd00073480) Kq) (Window.joinL (k:=3190536) (buy naz5 (slim19 0x6a3587d126aa800856f1dd8800fe55f0eecdc550a8b6c1002040fec6a2048e4aef405fe86ff57579928dd00073480) Kq) (buy naz5 (slim19 0x10659e74337d105969a6a0cdf480105a5e62c800fef86b6bebee81fc981e00229d6dcd7a0f8686ef005fe86eb9f538dd4e7b286f851) Kq)))
theorem ndq3:BoxEight19.Tariff.Valid 20 3 ⟨17,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq4U,by decide,by decide,by decide⟩
theorem nwM9:Done 2 20 8 78500000000000000 (131995*20) 3372861 3:=
 (Done.join (((begin_rate ndq1 nA8c).step (m:=175499) Kq ndq2 nA8d).done (by decide) Kq) ((begin_rate ndq3 nA8e).done (by decide) Kq))
theorem nA8j:Window 2 20 8 78500000000000000 0 2639900 3008210 0 0 ⟨10000,42206713616,14954,42127832864,0,0⟩:=
 (buy naz5 (slim19 0x5c12f9990fc341f61beb843f0e6d426a2c827f14dc820107e49dce803bce6d8480e9135b5cc88004f2ae03194a6a6e89dc022c48a8d87b575131bbcafc80) Kq)
theorem ndq4:BoxEight19.Tariff.Valid 20 4 ⟨16,5576,0,655,1287,609,0,14954,1977629554⟩:=
 ⟨nq4V,by decide,by decide,by decide⟩
theorem nA8k:Window 2 20 8 78500000000000000 1 2639900 3008210 132178 175230 ⟨10000,48137011136,16344,45051520000,1977629554,14954⟩:=
 (Window.joinL (k:=2825885) (buy naz5 (slim19 0x4b1d13b8f98b423ca69d0756ea1105f9dc370bf0815591c19b0383d4ed150bed3c1d03956c581320db5d4ee285e106787df012594830d29688841cc1704dc303ab760adc56ac19b0305225ace0b026826f88c28496541297067c1d5ba08efcaac0b0270456dc9f03ab78221e84100eadc4d3b428821cc2b1df40884eb02a00008dfd1723266612a0f7698018ef035663a44b9048065fe86e92a561984c62ac6f851) Kq) (Window.joinL (k:=2917048) (buy naz5 (slim19 0x2204d5a06d60e0def8d4a2904505a0ab610dac1825472c9036b04395905adf4b3fc6724020512fe4b000acc56ab4b04f018ee20e001c030a217def8d667c445fe870a1b561984cd15c73480) Kq) (buy naz5 (slim19 0x21f5833c6d60e0de5b45a29045059a82be0dac18250b037836b0419fd05507df4f1390402051152da800a26d8808b329bc463649001842cf6784fc98f9ba825cac697a9561984cd15c6bc22) Kq)))
theorem ndq5:BoxEight19.Tariff.Valid 20 4 ⟨16,2790,2211,1955,1089,0,0,16344,2160360000⟩:=
 ⟨nq4W,by decide,by decide,by decide⟩
theorem nA8l:Window 2 20 8 78500000000000000 0 3008211 3372861 0 0 ⟨10000,42667238440,14489,45051641200,0,0⟩:=
 (Window.joinL (k:=3099373) (buy naz5 (slim19 0x3f992ae0c471c161767f4311c60020509fe3e2c2d1da01056f1dd8800e6dfa6317bd3a8f73cd1801fa3ac114454776fbbc05fe86f314579928dd00073480) Kq) (Window.joinL (k:=3190536) (buy naz5 (slim19 0x6a3587d126aa800856f1dd8800fe55f0eecdc550a8b6c1002040fec6a2048e4aef405fe86ff57579928dd00073480) Kq) (buy naz5 (slim19 0x10659e74337d105969a6a0cdf480105a5e62c800fef86b6bebee81fc981e00229d6dcd7a0f8686ef005fe86eb9f538dd4e7b286f851) Kq)))
theorem ndq6:BoxEight19.Tariff.Valid 20 4 ⟨16,1201,1306,2056,0,1127,0,14489,2160367575⟩:=
 ⟨nq4X,by decide,by decide,by decide⟩
theorem nwN1:Done 2 20 8 78500000000000000 (131995*20) 3372861 4:=
 (Done.join (((begin_rate ndq4 nA8j).step (m:=175230) Kq ndq5 nA8k).done (by decide) Kq) ((begin_rate ndq6 nA8l).done (by decide) Kq))
theorem nA8p:Window 2 20 8 78500000000000000 0 2639900 3372861 0 0 ⟨10000,49552850880,16344,45512600000,0,0⟩:=
 (Window.joinL (k:=3008210) (buy naz5 (slim19 0xaaa3ae92234384c62f008ea8ac21f7ef9061b9a0f0b9fd02717106adb66b0ea8a8301746004e2e416596480138ba0ffc221355180334ea0385e98e860011e5a389c386e4265e12b80207ec02c85d325786e8043cc6ddde7973c0ea8a87cc18) Kq) (Window.joinL (k:=3099373) (buy naz5 (slim19 0xe9fd4322b787054905460ade180104e9096400095aeb96e757b825e22548013bc40624c765a08308055846323c6161fcc39e066c88) Kq) (Window.joinL (k:=3190536) (buy naz5 (slim19 0x190947fc421420018573372dd39c3a20084f77c73000a7da1971a9b3e41ae5540014112b33b70fa0e80c00558462cfc6161fcc63c465685) Kq) (buy naz5 (slim19 0x4239f5f8be08c18b19fb82f822003945018aa1832a5a010578e184800d47e14af91421f73431b001a82a15ed2d93bdd42405868689ac8146e4d5ca06a400) Kq))))
theorem ndq7:BoxEight19.Tariff.Valid 20 5 ⟨15,3118,3250,1390,852,0,0,16344,2160360000⟩:=
 ⟨nq4Y,by decide,by decide,by decide⟩
theorem nwN3:Done 2 20 8 78500000000000000 (131995*20) 3372861 5:=
 ((begin_rate ndq7 nA8p).done (by decide) Kq)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA8r:Window 2 20 8 78500000000000000 0 2639900 3372861 0 0 ⟨10000,49788256192,16344,45974754444,0,0⟩:=
 (Window.joinL (k:=2825885) (buy naz5 (slim19 0x2af33b988f54e150d05fe45eaf0a507d4f2215b850d6315909b0427956b08815921360885e3eed1097b88261e96c84a396698edb84244cf26c735d611bf6ea637ef308aca89a1b17d843d0c810d1c0c212055a46561a102d419230f1507e5c9bc1798e83daafdf0b5c941e179d145765a0eae6d8029f37072956d91419f837e2dc9099d1c1b415bb84969e0d4ab8cc22f57067b83e9109b083296f0507dda418ae17d83b6e20c0b2ada1bf7905e127bb0d1c082df2e0a061e2c16752e482d7260afc2fee14f9b0560e151099d182a2e414845eac14b3bb201f76a0a2ce38c0dfbd05027226061e2827886ba829f3413897c20117aa09ad003406fdf04cd8403029f38263be6600dfbc1311dc84037ee0648e42b01d84f5a7a148579ae6d800d80e8cd9fdd3d5b71718801fa56761762927401e80574871b016167b4dc3dc7cc18) Kq) (Window.joinL (k:=2917048) (buy naz5 (slim19 0x2af53ca48e4ba13eef4c040adf093635611d1b1843d98230cef9c1f1fd9a85a8d20e3dd67c26ced068331a6102b782fc791f8677cc16153e6c26cee0a5c48ee0cef904f931f5033be80585c374070010c221a5159016600f45d002a5bee2463c63a7301406af47a967628e18e8d8c80f6c) Kq) (Window.joinL (k:=3008210) (buy naz5 (slim19 0x133e20263e17b07de135b1748e832ad5da87c2f414e4cdf01f0be0000a93758f193df520205bf0ecb001113a51ae43144ff1667800285945a5313e9bf862c0698c77de35feab0e8d8c7c9d3) Kq) (Window.joinL (k:=3099373) (buy naz5 (slim19 0xe1a74ce2b78704e915190ade180104d0b9a30008efe9185f5b34a8f96170013bc40624c765a08308055846323c4e7c24c39e066c88) Kq) (Window.joinL (k:=3190536) (buy naz5 (slim19 0x17ca0e70421420018573372dd39c3a20084df4802800a1c16621ce8ce11b7b8c0014112b33b70fa0e80c00558462cfc4e7c24c63c465685) Kq) (buy naz5 (slim19 0x405c0ff8c306c16d0d2c830c1a00023022ec9118911201057327b2000d19c862d92768619d52e801a6dce36f6b2136c3a405868660e5640fb8db67866c88) Kq))))))
theorem nrU4:BoxEight19.Tariff.Valid 20 6 ⟨14,1496,2315,1042,0,1166,607,16344,2160436746⟩:=
 ⟨nq4Z,by decide,by decide,by decide⟩
theorem nwN5:Done 2 20 8 78500000000000000 (131995*20) 3372861 6:=
 ((begin_rate nrU4 nA8r).done (by decide) Kq)
theorem nA8v:Window 2 20 8 78500000000000000 0 2639900 3372861 0 0 ⟨10000,50639175616,16344,46434760000,0,0⟩:=
 (Window.joinL (k:=3008210) (buy naz5 (slim19 0x1e173fa04e2e216bfdf55a7a4ea57da0085f3c40f801593742c3f0e08dc70c4e001cde9163afb76b6d2980318468f917973c0ea8a87cc18) Kq) (Window.joinL (k:=3190536) (buy naz5 (slim19 0x13dfe0ba40a7708179ab6183ec833c295c8814ec15221b982053a17777a90c6c98c4a0a0205f7506b00131c2c5224224cc6363810020362ba88d60891dcd4036046b0a85e0144f273c7cc18) Kq) (buy naz5 (slim19 0x40732b30b7a04182c25d82de82002f3bb4d758fa452a01054f1797800bb04b3e4e2ba4806ead600172ab3a2be3381d26f005584653098146e4ce94066c88) Kq)))
theorem ndq8:BoxEight19.Tariff.Valid 20 7 ⟨13,1310,0,822,1904,1714,0,16344,2160360000⟩:=
 ⟨nq40,by decide,by decide,by decide⟩
theorem nwN7:Done 2 20 8 78500000000000000 (131995*20) 3372861 7:=
 ((begin_rate ndq8 nA8v).done (by decide) Kq)
theorem nA8x:Window 2 20 8 78500000000000000 0 2639900 3372861 0 0 ⟨10000,52538234792,16585,47277629528,0,0⟩:=
 (buy naz5 (slim19 0x20ffce4450d1618a56242fb39b0c192008653bfcf80190db121136c58c4c501e8020494cc44b9e609205c0323c6ac579ce9ccf273c7cc18) Kq)
theorem ndq9:BoxEight19.Tariff.Valid 20 8 ⟨12,0,0,0,0,2927,1219,16585,2192175794⟩:=
 ⟨nq41,by decide,by decide,by decide⟩
theorem nwN9:Done 2 20 8 78500000000000000 (131995*20) 3372861 8:=
 ((begin_rate ndq9 nA8x).done (by decide) Kq)
theorem nan9:Info 3 20 8 78500000000000000 78425499225369784 78244354740 ⟨8,36,6,1,2,88528⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,599,10130015,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA8f:Window 3 20 8 78500000000000000 0 2639900 3008210 0 0 ⟨10000,41444284968,14937,41428147362,0,0⟩:=
 (buy nan9 (slim19 0x7091e844c6f8236fb31dc610ee1ad6c6072f50d8d180148970d20662550c4b38ec31c567a2575a3183c276f2a7680bcad878149ff45bbd5b18a02562c92259e4da5815a2ec1b259c28a7e72ec9232c8515c1fcc8cbc027629c2643f0d130bc16420c1d093333ca0fc59c47052e447952a2238d9723a3c21077d8a51be7787e9cd420d58703cbf100865e941d18ba0e308770de97dd3170d206a39f950aeb443296ffd4527fc180a56b026d2c0b65aad61232c8563c16e887e1828ac1dd03f166132157541d1e108f8fc250d587043262bb0610ec1f545e742bad00e96cbda1369606c992d7087e183290aa883a3c0179f65a41843a0b1bee5809b4b05471bde03a3c028a7b2381369413df30fc04da4734ddf850eb10eca1a148e65b42d803dd6bc2365dc46c0cab7e004c2fee9c4c544d627d401c948906fa6b14531bbcafc80) Kq)
theorem nA8g:Window 3 20 8 78500000000000000 1 2639900 3008210 132178 175499 ⟨10000,41638894184,14977,41528691856,1974342786,14937⟩:=
 (Window.joinL (k:=2825885) (buy nan9 (slim19 0x25a5c178437be11c283051fc1d085944928ee2dc3e8c0eac6f2661d2832fe339af0d85ffdf17d16063c7ae20aeaa02db5ae0c4f64814c81f6a23ba1095df4320fe0e842e85a506f2641d93b5702fa2c0cf685e613d9205a1bd4a07f07026fd6b602fa2c11076d500fe0e07b3ac1e03f8309ffe1682f20e540d8161699a0ea980777560889f1c5ae800f8c1de0bcf14848afab880170833d89f25dc677486267c672e386a188d65c87cc18) Kq) (buy nan9 (slim19 0x27eb3104471a8133215902221309375b63905a9446ade1c07d24621d0c97e3bba1102587351c71007b170190d82783a820dd06663a1bbced343059b0d1cd01b16c0c862dd5f80aaa602e6c846c4fa2c15b6c55e24f950a1ca32d1110984af9d2887d244228e970438e200fd526f01998e073521560b606034289ab84fa2c1774dfcc222120a8444ee0e38804ba0eff05b03022374d28222100fb7fc680b606076d2fee02d8107a6bf08abeedb816c1c8fbccdd074c226fe0c8a5c9ba38010dfbd7b0ee3dfbb534ba0016383c08aa753cc305061b38644297dd858ddd807cc18) Kq))
theorem nrU3:BoxEight19.Tariff.Valid 20 3 ⟨17,7398,2602,0,0,0,0,14977,1980257168⟩:=
 ⟨nq42,by decide,by decide,by decide⟩
theorem nCo3:(Start 3 20 8 78500000000000000 2639900 3008210 3 ⟨17,7398,2602,0,0,0,0,14977,1980257168⟩):=
 (begin_rate ndq1 nA8f).step (m:=175499) Kq nrU3 nA8g
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA8h:Window 3 20 8 78500000000000000 1 2639900 3008210 132178 174989 ⟨10000,45251749680,15486,44590440000,1980257168,14977⟩:=
 (Window.joinL (k:=2734722) (buy nan9 (slim19 0x8bd35010fe0f44337abc479f2e20436c383a6f10f75cded1bf25076522f98d5690387c9cb0659fc1ae8fa78304570cca63a816dd8861076c58acc2c2de0cda0514c815a0c24c261be0a299f5211c8c04c213608841c82380f2803cf96107c58181bf25079ea62d0cb3f83811b8285b76019a73b7c28a640bad583811c8c054a8ebb079f28263fbf3032cfc114955181453207dc7fd6079f203a16b14028a601b8ebbd00a29866eca1c4cc774a4ff40c8913aa9c800ab78fc62c1e943ef75ef801951c03c2b88d6686b885fe86f456799288c62ac6f851) Kq) (Window.joinL (k:=2825885) (buy nan9 (slim19 0x8bd14640fe0f44336014c79f2e20428c183a6f10f7558f31bf250764e5d00d5690387a9c00659fc1ae7ed48304570cc9d5fd16dd886102c058acc2c2dde54c8514c8159f7266261be0a28ec6d11c8c04c1b3be8841c8237dbd1c3cf96107a9d6e1bf25079db6490cb3f838098ce85b76019a2c1ac28a640baae0da11c8c0549310e079f28263399a832cfc114294b81453207d8c4fa079f2039f63b0028a601b7d8bc80a29848846761351736519c0c8913a150800a5e3bed270fa5a1d36f18017529feaf9d3493769065cac6ad6a799288c62ac6bc22) Kq) (Window.joinL (k:=2917048) (buy nan9 (slim19 0x92c193790aef847a572388236622f565e43f7a8110c38771eece884eeef68f0e4840be8b107530e1f83132838f7c0f53953f1bab88772e6998d6d9c39e0b26c682b81c15776c327510d9d7f10186a306983de40bccec330edeac5b26018ae72aa2bf250beb084c1528d05bf98ab0a2c402c4ed86c4e20a15514c78256fa0a3e0f1411e7784ea001b888b9025aa2fb4411b212038f961eece0899b12d0ea6184194edc86eae01f326c443415c0ecf9b6c186a307046f810b64c0351612f854a34190c5d88271040bcba55a11e77058b705408236029a451803a984138786681a0ae0928b3400b64c044d0f8b04e208206a7ad0208d80f5a416c0d0560754c42204e20038a4a1401a0a81bbcad7806828395840ffeadde5ed341489639784800c0b30739d78b768a9336001c0263ee28c9697d84045fe870a0a799288cd15c73480) Kq) (buy nan9 (slim19 0x909bf23106edc4581f8fc7e34a215bfd983c7940ffbebf51cec107a51c4f8dcdc43a63a5e8692be1bd0250431f4d0d37caf017a9e064410cb8b2ca82f64ed7c54232165666ee277070a7e3ec91267b04e946f5088b9024a1b8fc3f1a4110087241cec107da66750d257839be28205ea781a6499ec2a1180bffb3b21267b056da54607e3482728d0083495c11a73fd01508c0801379407e3403af944402a1181be9cea80a844347e51aec0d26229140c89637115800b7181234789cea3974c2801912caf8dfa4aa332d845cac6ae5f799288cd15c6bc22) Kq))))
theorem nA8i:Window 3 20 8 78500000000000000 0 3008211 3372861 0 0 ⟨10000,45252536112,15486,44590880725,0,0⟩:=
 (Window.joinL (k:=3099373) (buy nan9 (slim19 0x11ba245620399881622580ea5d03a8151c46976a1a2d56f22edf60b90353b1481b850737d808c9e4224f521c3a9740e49ad50176fb05caa92908c9e024c15ca02edf40ed5fd100bb7c0014297550cd4c83f20589a509aa000d72c362339dfbff2eb5d001b961cc7081daaabf3005cc86c91872fda4d2ed870e24) Kq) (Window.joinL (k:=3190536) (buy nan9 (slim19 0x46078cb07f30e1e3516603682b0cb8843616b67052fa3d60915c82059eff03682a0be4256e122b9042d3ef2048ae00389f70ce2000efad2484551facdcfab6001c496926e3b3a2c228005cc86a9a172fda4da0ac6d335) Kq) (buy nan9 (slim19 0x131af40922cef8901b0e790616443b31eb47ada81fae81423954e0ec29be51a9e406d787cf8c490c32736b7c5a17a1718cfd228f380a7e37d9126d904b98aa20830b021b0af583954e0ed6390818921067307660a3ce02c448bc04185812cfd3dc18920080653040830b038b75d7020c28088a199bdd000e73d5d76d65fd433b818001e255911a985e69201c05cc86c15b6f3d1cdd2306d335) Kq)))
theorem nwN0:Done 3 20 8 78500000000000000 (131995*20) 3372861 3:=
 (Done.join ((nCo3.step (m:=174989) Kq ndq2 nA8h).done (by decide) Kq) ((begin_rate ndq3 nA8i).done (by decide) Kq))
theorem nA8m:Window 3 20 8 78500000000000000 0 2639900 3008210 0 0 ⟨10000,42206713616,14954,42127832864,0,0⟩:=
 (buy nan9 (slim19 0x6d414e74c07fa33967d765a967184686c82a7680b61256a13d0e854fa80cc933462777702843f0d1239c27b1f23b085c8c718e27803ce8bb3465e941b7b706e2d4b30c44e5fb13d0e8568d3a1887e18259e45ac389e0101ae37016a5906d104ec087e182e62bfb82d4b0148ff5880b52c740fd49093846bfb0a088e6ade68004000e50c92350ee7cdf9b804b83dc406bd916b23e001b9c88a31a6b14531bbcafc80) Kq)
theorem nCo4:(Start 3 20 8 78500000000000000 2639900 3008210 4 ⟨16,5576,0,655,1287,609,0,14954,1977629554⟩):=
 begin_rate ndq4 nA8m
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA8n:Window 3 20 8 78500000000000000 1 2639900 3008210 132178 175230 ⟨10000,48137011136,16344,45051520000,1977629554,14954⟩:=
 (Window.joinL (k:=2734722) (Window.joinN (k:=153704) (buy nan9 (slim19 0x896ef998f98b040d3ffc0756ea1e798f62370be0e45549c19b0306a76db90bed3c316648505813016cb83e6285e00a73dd111259484c239520841c82260d8943ab740f6132f819b0306cf571d0b02602fba70c84965014b4afa41d5ba08f0fdf20b02603e533cd03ab701c1ece100eadc678692eef9d29a2ed4088913be6d800b0873eb14a5a16dc0def80198a2e28eadbeb9849485fe86fa72799288c62ac71033) Kq) (buy nan9 (slim19 0x3aa0d62c69b06166a6da627a2207de7b350d3608270e1a4834d80bb324815b82fc64c9c020913be6d800cc0baaa0d18deff5b163801c7e3b654da308448d0e5fe874cb9799288c62ac71033) Kq)) (Window.joinL (k:=2825885) (Window.joinN (k:=153704) (buy nan9 (slim19 0x895b0680f98b040c95844756ea1e73e3b8370be0e424ce819b0306a5cd5d8bed3c31583e785813016c3e5d8285e00a6fb3ee1259484bfef150841c8224cee043ab740f55cbce19b0306c8df430b02602f7f05384965014922e4c1d5ba08dcd4000b02603d982fc03ab701bb626b00eadc4b73581672ddcd5b14088912a34e000ad49792afe6994c1cb6f001888d8859a2e6454ba465de86d5a47611b0c62ac6f64a) Kq) (buy nan9 (slim19 0x39c73770684621612a984271a507bba3a80d08c026205ec8342309259aba2e3146713bc0208f308b4000bc9a9fda091e1b360c5000198d6a8b51891e31eb0c5cac702c972fda4c383c6d336) Kq)) (Window.joinL (k:=2871467) (buy nan9 (slim19 0x8e3970090241043161fcc798801f893ec838f7c0ec486971a95c06e2b5a48c57d0331e25bc5b2601796623629c6c0ad0cf6412fd404ec7e35088b90239247643cc400fe9612a1a95c070b7a8f0b64c0315e76684bf501569eed81e620093eadb40b64c0406bcae03cc401d0eac800f310391957469948e895bc088964e533000c7a965b89bc83dc4cefa001bc76cee38a1e934b9045fe8703f97dac4ccd15c73480) Kq) (Window.joinL (k:=2917048) (buy nan9 (slim19 0x2424a32041a54107da6fa1dd6c07756e590d6d70356a067c5f7c0179b211829c640a459b2c11e740462a4f78775b01d4526d42fbe00be67a6811e7404bea01e05f7c01edf60f017df0403bf95913f9afd09c0589d490b0800e9e389906c305917dfbe001edff0ffe3a0dbf2904461307100f7b331cd6d7473480) Kq) (buy nan9 (slim19 0x92be58590aef847a35c988236622f416c83f7a8110b6d9f1eece884e822f0f0e4840bb0d787530e1f81480e38f7c0f52a9341bab887726d260d6d9c39dcc9c4682b81c1373b4327510d9c7508186a30697b4878bccec330a6ec45b26018ac26f22bf250be9d7e01528d05befacd0a2c402c49b8e04e20a154ea28e256fa0a3cac0511e7784e946f5088b9025a42474411b2120066141eece089825200ea618418702d86eae01f2b19743415c0ecbbeca186a3070265070b64c03504c71854a3419032ee0271040bc6c2b211e770588d591082360298e10683a984137ba0b41a0ae092256b20b64c0449a9c604e208204d8920208d80f4aedb40d056074cb78a04e2003861c0a01a0a81b9a6d980682819fd05507df4f139041489637115800b48f767a3b0508c17653801842cf6784fc98f9ba825cac697a9799288cd15c6bc22) Kq)))))
theorem nA8o:Window 3 20 8 78500000000000000 0 3008211 3372861 0 0 ⟨10000,42667238440,14489,45051641200,0,0⟩:=
 (Window.joinL (k:=3099373) (buy nan9 (slim19 0x11ba245620399881622580ea5d03a8151c46976a1a2d56f22edf60b90353b1481b850737d808c9e4224f521c3a9740e49ad50176fb05caa92908c9e024c15ca02edf40ed5fd100bb7c0014297550cd4c83f20589a509aa000d72c362339dfbff2eb5d001b961cc7081daaabf3005cc86c91872fda4d2ed870e24) Kq) (Window.joinL (k:=3190536) (buy nan9 (slim19 0x46078cb07f30e1e3516603682b0cb8843616b67052fa3d60915c82059eff03682a0be4256e122b9042d3ef2048ae00389f70ce2000efad2484551facdcfab6001c496926e3b3a2c228005cc86a9a172fda4da0ac6d335) Kq) (buy nan9 (slim19 0x4a1d48f4869b822f352683f584106d0cc81db1607b0e3628ddb4c395e724866ef61a9d5fe22f8230c47522715c6585a0f6f989e5c828fc994447434127fa9a01fac208453c960ddb483a899b485f044199c2238279720b1724320fd6104c6f34905f040213188d81fac00eee387007eb0003945018aa1832a5a0889cae23a800d10a6595f786c2f9ac91001a82a15ed2d93bdd42405868689ac8146e4d5ca06a400) Kq)))
theorem nwN2:Done 3 20 8 78500000000000000 (131995*20) 3372861 4:=
 (Done.join ((nCo4.step (m:=175230) Kq ndq5 nA8n).done (by decide) Kq) ((begin_rate ndq6 nA8o).done (by decide) Kq))
theorem nlX9:Window 3 20 8 78500000000000000 0 2639900 2825885 0 0 ⟨10000,49552850880,16344,45512600000,0,0⟩:=
 buy nan9 (slim19 0x21d2ac263b2880cfb204a162f304911be107651016ae3a781d9441b723a4d826fd20a22020a6f874e801481930c37332205385d9801583f471697e4ef5b9c01c9062e849ce9ccddd807cc18) Kq
theorem nlY0:Window 3 20 8 78500000000000000 0 2825886 2917048 0 0 ⟨10000,49552850880,16344,45512600000,0,0⟩:=
 buy nan9 (slim19 0x1321ef8e229fb88b9cef68fbcf83f1c58c8715081c3af41a325cb0c78eb9c16088856e1443097160251f6b443ef3e0f822942192e50651fa5009716028794658325c8108d8cc00c9720e3655083d11f1176a058a68bba18012a7f90e501eaa6db5499001e2fbe7685a9bef27a00432c6d29a86a188e2a147cc18) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA8q:Window 3 20 8 78500000000000000 0 2639900 3372861 0 0 ⟨10000,49552850880,16344,45512600000,0,0⟩:=
 (Window.joinL (k:=2825885) nlX9 (Window.joinL (k:=2917048) nlY0 (Window.joinL (k:=3008210) (buy nan9 (slim19 0x50f1262c9338226e7976c46aa512abd72321dc488f22d649031b44474fa047baa020ad32643ae340f9077f51bf8c076577dd0d3ff038185778641be1a8424582f1c30c7f078c1615385de93958a4e2c2bf2be944c8de147bdb7623552098153491031b0463a388875c6820431d7034ffc0ebd6bec178e106b285ff0a4e283071a9f046aa415d276541d71a09d3825c0bc7004731ff0046aa020bcdb38178e00f7a9a5405e380056a6e4d37d275fba0c8a829cfc001282284d398b744e41c5200271cd9588139540dd68067f8778cc84d434e5a9c7cc18) Kq) (Window.joinL (k:=3099373) (buy nan9 (slim19 0x41c8171c778b21e022e2c365680d9209481873b861290858ade182aeceffc4c12a12ab835a209a507f705210d95a0351999c056f0c158ba2a0209a4088f762e0ade10376c52c02b7800588f272808009cd65290e4f6e2f0d3d70013bc40624c765a08308055846323c6cbc70c39e066c88) Kq) (Window.joinL (k:=3190536) (buy nan9 (slim19 0x1cdc190c342a10b035357138fc83d8f28d86854012cb08301a1500017b9bcf255fe18da0208f27280800b12eaeeadfcdf31815a18014058cf0a9044f148140558463d2b6cbc70c39e066c88) Kq) (buy nan9 (slim19 0x4a1d48f4869b822f352683f584106d0cc81db1607b0e3628ddb4c395e724866ef61a9d5fe22f8230c47522715c6585a0f6f989e5c828fc994447434127fa9a01fac208453c960ddb483a899b485f044199c2238279720b1724320fd6104c6f34905f040213188d81fac00eee387007eb0003945018aa1832a5a0889cae23a800d10a6595f786c2f9ac91001a82a15ed2d93bdd42405868689ac8146e4d5ca06a400) Kq))))))
theorem nwN4:Done 3 20 8 78500000000000000 (131995*20) 3372861 5:=
 ((begin_rate ndq7 nA8q).done (by decide) Kq)
theorem nA8s:Window 3 20 8 78500000000000000 0 2639900 3008210 0 0 ⟨10000,47522946984,15817,44997871964,0,0⟩:=
 (Window.joinL (k:=2825885) (buy nan9 (slim19 0x123369c7205a207dce0d88ddd7c350b9a0c5c6f415a2ccf424f95086c01ce0ddd78315135d849f2811861ccc127ca1b422af723d0e67942038a575ce880125d127dd5cefa77d6bec80159c1f8d1c7b66adbb801d10630877dd858ddd807cc18) Kq) (Window.joinL (k:=2917048) (buy nan9 (slim19 0x13335bde229fb88c211168fbcf83f58d71c715081c54a34a325cb0c81b39416088856f7aa0097160251f6b443ef3e0f822942192e50651fa50097160287b20a8325c8108d8cc00c97213eea24ceab5387dba058a71c1190012ae8609b449d83a2eebb001b37515cedb7d6fe5300347c6959286a188e2a147cc18) Kq) (buy nan9 (slim19 0x4fe8fc84914682669203245bb7126f6b5a2169d08d5575c8ffaf443995f387a0802044ea7c3a1c30f5f18921b9a3074e2b7f8d13243769297062c981a3224e82e7cf0c58d6cd15ca905cce48b0a2b542b70a2184b8b014408d3622ddb09668de00ffaf0457b4ca0743841fef66c8344c80e9987b8173e706a3934b0a2b503012396845bb415aec93c1d0e009c792280b9f3046fe3cd045bb020b56800173e40f7d1edc05cf80007fca4c12fabee920c8a6030d50011da54d935765291277d1002633ff4b233badfcbc4067f4778bb86a188e2a147cc18) Kq)))
theorem nrU5:BoxEight19.Tariff.Valid 20 6 ⟨14,2958,2142,701,0,940,678,15817,2090659426⟩:=
 ⟨nq43,by decide,by decide,by decide⟩
theorem nA8t:Window 3 20 8 78500000000000000 1 2639900 3008210 132178 165735 ⟨10000,49791161896,16345,45974931740,2090659426,15817⟩:=
 (buy nan9 (slim19 0x512c08888d7f20578d5eef12d247bdc0089b5cb6f001585c1104a34c822ae272002adee48f34a8acdf7b1e645c83ee3799288d43ec71033) Kq)
theorem nrU6:BoxEight19.Tariff.Valid 20 6 ⟨14,1496,2297,1042,35,1166,590,16345,2160449410⟩:=
 ⟨nq44,by decide,by decide,by decide⟩
theorem nA8u:Window 3 20 8 78500000000000000 0 3008211 3372861 0 0 ⟨10000,45448647512,14871,45974526188,0,0⟩:=
 (Window.joinL (k:=3099373) (buy nan9 (slim19 0x1101f65b1ee4e07c260ac8e0af0382639b8651ba1921395c2cefd0b1ada7113a8e84d4e175086cf820ff2684382bc0dc2a4301677e059765d7086cf823a248102cefc0e78aebc0b3be0027caf738a52bc46a0589409c5e000b5fe1e5dbb6c57e290c60017076d04b4f1e2e2fa8058686787e72fda4ca3746bac1) Kq) (Window.joinL (k:=3190536) (buy nan9 (slim19 0x10cc1e291e7c0073f549c0d109430da38d45719213ee671422d6e07c82d240d10902de8e95845adc103da1dc116b600417b636940f4f61203898f3c04800ca637c787f76198b7e00001778435ca5587440ee0058686591372fda4d1094680a5) Kq) (buy nan9 (slim19 0x47a9040c8211421cbab6a3d3550fe276bb1cb100770369a0d63a8377dfa606376a19bf99a62de800be1a4ab150a50572be5689905427afa99444dc011eb8b7a1e9aa08045a7f0d63a838cb60c05bd0018e0f284264140acb19440f4d504a93d3b05bd00207de2601e9a80ea9295807a6a002f3bb4d758fa452a088977bab2800b76c13e37a919d93234900172ab3a2be3381d26f005584653098146e4ce94066c88) Kq)))
theorem nrU7:BoxEight19.Tariff.Valid 20 6 ⟨14,1205,2379,1060,0,1432,0,14871,2160420442⟩:=
 ⟨nq45,by decide,by decide,by decide⟩
theorem nwN6:Done 3 20 8 78500000000000000 (131995*20) 3372861 6:=
 (Done.join (((begin_rate nrU5 nA8s).step (m:=165735) Kq nrU6 nA8t).done (by decide) Kq) ((begin_rate nrU7 nA8u).done (by decide) Kq))
theorem nlY1:Window 3 20 8 78500000000000000 0 2639900 3008210 0 0 ⟨10000,50639175616,16344,46434760000,0,0⟩:=
 buy nan9 (slim19 0x12fe49db223428830acee0ea8a43721e43861b9a16707bac2717108bf1d950ea8a033ad4ac04e2e0125761c8138b816bfdf55a7a4ea57da038aceba0c001571b4d44c4a8db425528801cde9163afb76b6d2980318468f91823cf0ea8a87cc18) Kq
theorem nlY2:Window 3 20 8 78500000000000000 0 3008211 3099373 0 0 ⟨10000,50639175616,16344,46434760000,0,0⟩:=
 buy nan9 (slim19 0x13b91b0f23d5208ff541e90499c411ac964754521d22b728341ec0cdfa84716cd70599a7c709c5c4263c8f58412660ff06a021a0f60678e15c09c5c02932bd80341ec10b3c8800d07a010ef9f091dab2d6b2058abaf03d801487a0f29952f05db2fc700292a89746ed285037a0064ac7778c83d4c4ea8a87cc18) Kq
theorem nlY3:Window 3 20 8 78500000000000000 0 3099374 3190536 0 0 ⟨10000,50639175616,16344,46434760000,0,0⟩:=
 buy nan9 (slim19 0x1d567c4434dcd0b38815613d2d03f14ce7069b98139ea5f01a6e60018573372dd39c3a20209161535000b8f963c4e3fcff55efa60014112b33b70fa0e80c00558462cfc7dd0f0c63c465685) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA8w:Window 3 20 8 78500000000000000 0 2639900 3372861 0 0 ⟨10000,50639175616,16344,46434760000,0,0⟩:=
 (Window.joinL (k:=3008210) nlY1 (Window.joinL (k:=3099373) nlY2 (Window.joinL (k:=3190536) nlY3 (buy nan9 (slim19 0x47a9040c8211421cbab6a3d3550fe276bb1cb100770369a0d63a8377dfa606376a19bf99a62de800be1a4ab150a50572be5689905427afa99444dc011eb8b7a1e9aa08045a7f0d63a838cb60c05bd0018e0f284264140acb19440f4d504a93d3b05bd00207de2601e9a80ea9295807a6a002f3bb4d758fa452a088977bab2800b76c13e37a919d93234900172ab3a2be3381d26f005584653098146e4ce94066c88) (by decide+kernel)))))
theorem nwN8:Done 3 20 8 78500000000000000 (131995*20) 3372861 7:=
 ((begin_rate ndq8 nA8w).done Dp (by decide+kernel))
theorem nA8y:Window 3 20 8 78500000000000000 0 2639900 3372861 0 0 ⟨10000,52538234792,16585,47277629528,0,0⟩:=
 (buy nan9 (slim19 0x2436b76840a760dd1b79b183ec04d531e08814ec181e08b02053a18a56242fb39b0c192020b378279801a2b860fe55f8d6e7081b0020494cc44b9e609205c0323c6ac579ce9ccf273c7cc18) (by decide+kernel))
theorem nwO0:Done 3 20 8 78500000000000000 (131995*20) 3372861 8:=
 ((begin_rate ndq9 nA8y).done Dp (by decide+kernel))
theorem no35:Low 2 20 8 78500000000000000 (131995*20) 3372861:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwM9
 · exact nwN1
 · exact nwN3
 · exact nwN5
 · exact nwN7
 · exact nwN9
theorem no36:Low 3 20 8 78500000000000000 (131995*20) 3372861:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwN0
 · exact nwN2
 · exact nwN4
 · exact nwN6
 · exact nwN8
 · exact nwO0
theorem ngi5:naa5 20 8 78500:=
 by
 refine conclude (j:=3372861) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨5434,3099,5411,72,3388216,63021569812968⟩,⟨2660,1517,2649,35,3428067,3620699034048⟩,⟨1158,666,1153,15,3499287,132250778374⟩,⟨654,381,646,8,3649672,13848096833⟩,⟨425,262,424,5,4062391,2869477636⟩,⟨1051,696,1106,13,4704697,142506525861⟩,⟨2072,1473,2207,25,4992008,2657045260346⟩],by decide+kernel⟩
 exact⟨naked nBf0,fun _=>no35,fun _=>no36⟩
end Aster71.Contact.BoxSail19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq46:Hexa18.Net 132178 18 7511 2489 0 0 0 0 14937 1974342786:=Hexa18.naa4 0xc00c951c000004e202c02a8cc40000138802c02a8cc40000138800400389e8000001f402401cfac80000138802401cfac800001388004002e5d80000027101c011fef80000138800c006bda0000009b900c006b63c000009c4004001ec04000003e8004001ec04000003e800400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq47:Hexa18.Net 132178 18 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x2c033657000001388040046914800001e3f00400444a8000001f40380368a1c00001e3f03402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq48:Hexa18.Net 132178 17 6188 0 1264 1284 0 0 14960 1977411704:=Hexa18.naa4 0x2c02bc4e00000138802c02bc4e000001388004003a4b0000001f402401dd5700000138802401dd57000001388004002fbf80000027101c01286500000138807404544081fd859ba00400248100130033c004001f160000003e800c004d73800300e9502000cde7800a026f700c003d2d00000138801c0067740029043c00140049860030030440040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq49:Hexa18.Net 132178 17 2665 1714 2204 1213 0 0 16344 2160360000:=Hexa18.naa4 0x3443c6aa50ded179912f4366f470ded1528109009164dc126c4b910b40a7a5a0310066f904403f19201500268d00c00998c8020c081400c0090b5c0334089c1040b618544730c9350c40730f742310b9e70280172e24074c2643004001e7c0000004e2014007883800001fec00c00454b40000140b00c0036414128019d4008001e7402dbc1138004000a05800001305 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq5c:Hexa18.Net 132178 15 2865 2453 75 0 1285 677 15844 2094228232:=Hexa18.naa4 0x2a4279f1642229698913011c76581114a28f1dc18ce7740d0120b301c0149e340000138801c0149e340000138800c007ae54000009c40040026604000003820040022ca4000003e8004001c714000004e200c00495700000118a00c0042dd80000138802400a6d107c6040920040010e00187405500040009c4000001388 (by decide+kernel)
theorem nq5d:Hexa18.Net 132178 15 1488 2302 1036 0 1176 610 16344 2160360000:=Hexa18.naa4 0x98096917803d451ef00400389cc0000027100400389cc0000027101c015d4a00000138800c00918d0000008a400c0082a50000009c40040024e00000003e801400b49f000001404004001e7a8000004e201400787c000001fec00400171e0000006ac00400120e0060008a4004000f36016c008a4004000a0200000130c (by decide+kernel)
theorem nq5e:Hexa18.Net 132178 14 1310 0 822 1904 1714 0 16344 2160360000:=Hexa18.naa4 0x1441200b881040c3780040038e880040026801c015ea7800001388204185fee953a16d1805403c289831403e4c06c04325b846a05ee002c01b1498235025ac02401205e81b4027b00040019de8000005c800c0045678000013880040010940000009c4004000e9400ee009e80040009c4000001388 (by decide+kernel)
theorem nq5f:Hexa18.Net 132178 13 0 0 0 0 2927 1219 16585 2192175794:=Hexa18.naa4 0x14012ef4c06300b6f19c15b29c46e690da501000b22a000000cf500c0083d60000009c40ec08d25182238dfe91340b6add839092483004001ee78000004e2004001c9580000056600c00493e0000013880140051b240000327f008001ba10130c16de0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq5g:Hexa18.Net 132178 15 4102 1063 327 0 1074 959 15341 2027742698:=Hexa18.naa4 0x4c04b927c0e5823512a426385c471795d6b10c0d87b4429c09d0d0200192200055c134019c1237444358916c904c02e55ec05e43cde07403d9ac400046c9d00400208a4000003e8004001aaf0000004e2004001aaf0000004e200c003fbd40000138802400940f839b04d13014004ea6839b026030040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq5a:Hexa18.Net 132178 17 2328 1306 3183 0 0 0 14489 2160367575:=Hexa18.naa4 0x8009616ec00003899078084a77000003899070074348400003899068064b08400003899060056587c0000389905804908a40000389901c015989c000013880480320e0c00003899040027f928000038990040024780000003e80300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 (by decide+kernel)
theorem nq5b:Hexa18.Net 132178 16 3118 3250 1390 852 0 0 16344 2160360000:=Hexa18.naa4 0x2f434cb6e86e01620404c04ce7d00a6c27c9024021e9e8044014641dc1ac6d9838c11a8c0b408ea6780f107b6805403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nbL7:Info 0 21 8 78500000000000000 78500000000000000 78307823408 ⟨6,20,6,1,1,88361⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,349,5909175,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nBf5:Window 0 21 8 78500000000000000 0 2771895 3421143 0 0 ⟨1,0,0,7602176,0,0⟩:=
 (Window.joinL (k:=2937089) (buy nbL7 (slim19 0x3fe9dc44747181b8a79e431e780b93fb8114cb204b4c0e98851401d2fd51031e780a9697b410a28039ab35a0428a003891b8b5e00093991252e59fb805bb508016cb7bf1f2708cdb12805cc86934985a330c79c46dd57) Kq) (Window.joinL (k:=3098440) (buy nbL7 (slim19 0x44404cc47c6e41d672f9c3553d0c5b2c73163840504d95988e34c1f15f3c03553c0b3e1ee811c6903cc2d620471a00389bb11ba800b4363c1eb9e6caa10273001b994ebbb5fdcef04b805fe86c53689ff7cd54d86f649) Kq) (Window.joinL (k:=3259792) (buy nbL7 (slim19 0x729d2710d06d82b8b16d84e2900f0a51a81a0db0468f8b90683680208ea699800088bc0ec2f6f510ff67c60013051f2e6cd531defc8054e4619cc7cea98c365063510) Kq) (buy nbL7 (slim19 0x1b240d90311cd0737454f0c4730010a14af13000f6990f963bd0aa035117001b194f00c9a95a5f2c805868666e18146e4dd00066c88) Kq))))
theorem naE1:Info 2 21 8 78500000000000000 78500000000000000 78307823408 ⟨8,40,11,2,2,88382⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,381,6446373,180400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA9c:Window 2 21 8 78500000000000000 0 2771895 3098440 0 0 ⟨10000,43418627754,14937,43402490148,0,0⟩:=
 (buy naE1 (slim19 0xe5939dc2d866865cf2d51382bc2ca8ceac82122136a2f1434075086de6751382b83b89dcc0680ec1b4ef4e01a03a6c3fe6a5fc03dee8ba0388011563003a1ae5f3bd677e4e81c7f8056d6151586eb867b8f0029208cc077ef6e9382bcafc80) Kq)
theorem ndr0:BoxEight19.Tariff.Valid 21 3 ⟨18,7511,2489,0,0,0,0,14937,1974342786⟩:=
 ⟨nq46,by decide,by decide,by decide⟩
theorem nA9d:Window 2 21 8 78500000000000000 1 2771895 3098440 132178 175499 ⟨10000,47299444620,15486,46751266650,1974342786,14937⟩:=
 (Window.joinL (k:=2937089) (buy naE1 (slim19 0x1075710435f7507531a0e1720d833b49ea89a30416a88dcc3dace09eb83661720d04652f9707b598203bb1501ed6423bc0699e579e24d8c038494e9280006c537fdfde010801f10d001111e60cadc3810e374454e461d284b6004b906c63510) Kq) (buy naE1 (slim19 0x1194eb743a7170827535c1a90a83c3eb610bf44c1bb57ecc550220cb2671a2530f05cd40e20ff0682a6112886a42c13651ba02a81208f1fe9a0ff07043041b3055028201fb1281540c2707a95ead119fc91c0584b84f7b80074b4be02797c13d6a85a8012d8a171a2e13887dac454e46305e4b6004bf44863510) Kq))
theorem nbN8:BoxEight19.Tariff.Valid 21 3 ⟨18,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq47,by decide,by decide,by decide⟩
theorem nA9e:Window 2 21 8 78500000000000000 0 3098441 3421143 0 0 ⟨10000,47299444620,15486,46751266650,0,0⟩:=
 (Window.joinL (k:=3259792) (buy naE1 (slim19 0x3e9636f0c99ec199c5cdc4b9ba0a533ed81933d0443e8c0064cf80204ab8bbf0007780d87fefe48c8dccf30011bab23e80f7f5eacf8052a060f4b4b6004bd04c63510) Kq) (buy naE1 (slim19 0x75ee7d0126aa80085a8f1eb000fe0677b4accdcb66ab32001b194f00c9a95a5f2c805868666e18146e4dd00066c88) Kq))
theorem nwQ9:Done 2 21 8 78500000000000000 (131995*21) 3421143 3:=
 (Done.join (((begin_rate ndr0 nA9c).step (m:=175499) Kq nbN8 nA9d).done Dp Kq) ((begin_rate nbN8 nA9e).done Dp Kq))
theorem nA9i:Window 2 21 8 78500000000000000 0 2771895 3098440 0 0 ⟨10000,44196812128,14960,44101758968,0,0⟩:=
 (buy naE1 (slim19 0x1ad07d62533ed0ae3c8311f379845541640a67dc1c6fba5c299f66e20457c76a42eb95a0208069818003c65b71d1ed8a7bf0eec3805585412cc1684d012dc027248c12f7d43dd382bcafc80) Kq)
theorem ndr1:BoxEight19.Tariff.Valid 21 4 ⟨17,6188,0,1264,1284,0,0,14960,1977411704⟩:=
 ⟨nq48,by decide,by decide,by decide⟩
theorem nA9j:Window 2 21 8 78500000000000000 1 2771895 3098440 132178 175228 ⟨10000,50297590512,16344,47211880000,1977411704,14960⟩:=
 (Window.joinL (k:=2937089) (buy naE1 (slim19 0x7f1c124198098341b2e289903c15118d4c3301208bcd3ca0cc050f6f68ab3fb6baa2ec001f7bab00b45c8b8e0204bcc0c3800808ddf1a3f91aa5756a900141ca74be80ceb37fb8657c0668cd4e19f4bf44866c88) Kq) (buy naE1 (slim19 0x1184723839ab107c98e0b18b70836e3c168a4c4418010a5841e820a7aeb9a18b7104a0d17b083d0821d7250020f442c9cc62ce7019d12c40384e156d1000882f5fb7f3b9678fd12a001590289c0386d702378457c0667184e19f4c5b8066c88) Kq))
theorem ndr2:BoxEight19.Tariff.Valid 21 4 ⟨17,2665,1714,2204,1213,0,0,16344,2160360000⟩:=
 ⟨nq49,by decide,by decide,by decide⟩
theorem nA9k:Window 2 21 8 78500000000000000 0 3098441 3421143 0 0 ⟨10000,44582365482,14489,47212008775,0,0⟩:=
 (Window.joinL (k:=3259792) (buy naE1 (slim19 0x3e9636f0c99ec199c5cdc4b9ba0a533ed81933d0443e8c0064cf80204ab8bbf0007780d87fefe48c8dccf30011bab23e80f7f5eacf8052a060f4b4b6004bd04c63510) Kq) (buy naE1 (slim19 0x75ee7d0126aa80085a8f1eb000fe0677b4accdcb66ab32001b194f00c9a95a5f2c805868666e18146e4dd00066c88) Kq))
theorem ndr3:BoxEight19.Tariff.Valid 21 4 ⟨17,2328,1306,3183,0,0,0,14489,2160367575⟩:=
 ⟨nq5a,by decide,by decide,by decide⟩
theorem nwR1:Done 2 21 8 78500000000000000 (131995*21) 3421143 4:=
 (Done.join (((begin_rate ndr1 nA9i).step (m:=175228) Kq ndr2 nA9j).done Dp Kq) ((begin_rate ndr3 nA9k).done Dp Kq))
theorem nA9o:Window 2 21 8 78500000000000000 0 2771895 3421143 0 0 ⟨10000,51713168112,16344,47672960000,0,0⟩:=
 (Window.joinL (k:=2937089) (buy naE1 (slim19 0x12e03b2e3c6f507bfb5fa16a9b8323b8b4078dec14e44ed41e37a0a567db3cc440a46e202059f9c1f80103eb1b570add548a4b2f00204f879634cd85f0f9c04d1c6fe0f5e0144e2a147cc18) Kq) (Window.joinL (k:=3098440) (buy naE1 (slim19 0xacd90bf23d528503004790499c250bf90075456110c6d30341ed07d13e2816cd783933a8c09c5c41a242ec4412660bfa66b61a0f70588206309c5c8297e7138341ec13e86c800d07a004a8ce04150146eba0585cc734b0010ed7711b03f379a990c100299e40e083027f8ed2c0698c78ce95e0144ea8a87cc18) Kq) (Window.joinL (k:=3259792) (buy naE1 (slim19 0x10bb9864341b106f5c802138a282e1432a86836413ad12e01a0da001bc9b435628a1d020204f1bd83000916f38099c256ea3af1a80143a6b5e2d8d6b3d60c0558464579640fb8c365466c88) Kq) (buy naE1 (slim19 0x1a8314fc45ade0053e04ea21926328a00853ef47e800cd507e9ca889447f6ede0017e3d0cff33692493bc05584658d3640fb8d109466c88) Kq))))
theorem ndr4:BoxEight19.Tariff.Valid 21 5 ⟨16,3118,3250,1390,852,0,0,16344,2160360000⟩:=
 ⟨nq5b,by decide,by decide,by decide⟩
theorem nwR3:Done 2 21 8 78500000000000000 (131995*21) 3421143 5:=
 ((begin_rate ndr4 nA9o).done Dp Kq)
theorem nA9q:Window 2 21 8 78500000000000000 0 2771895 3421143 0 0 ⟨10000,49735212968,15844,47142063480,0,0⟩:=
 (Window.joinL (k:=2937089) (buy naE1 (slim19 0x12e03b2e3c6f507bfb5fa16a9b8323df64078dec14e44ed41e37a0efe9bbd4f2fa96c0202059f9c1f80103ee16082b7928e5147f001de04135a1235397f540412c6cc1f5e0144e2a147cc18) Kq) (Window.joinL (k:=3098440) (buy naE1 (slim19 0xacd90bf23d528503004790499c250bf90075456110c6d30341ed07d13e2816cd783933a8c09c5c41a242ec4412660bfa66b61a0f70588206309c5c8297e7138341ec13e86c800d07a00eaf9ea6cc03629120585cc734b0010ed7711b03f379a990c1002945c492adddbd8f410068107865d5e0144ea8a87cc18) Kq) (Window.joinL (k:=3259792) (buy naE1 (slim19 0x56a406a118994235b7db0693960e30ac642313305d3536308c4c8020679b638801b4050e6e1dca6875c58a803ff2073881810d1fb6c072b884c0d64ce29070f8875c3) Kq) (buy naE1 (slim19 0x1c31a7b844dc20030f06d32c5dce92a00855768a5000d0d50732e97d7fdc6bd00017607cf32e98c97f00c05584658d38146e4ce94066c88) Kq))))
theorem nrY7:BoxEight19.Tariff.Valid 21 6 ⟨15,2865,2453,75,0,1285,677,15844,2094228232⟩:=
 ⟨nq5c,by decide,by decide,by decide⟩
theorem nA9r:Window 2 21 8 78500000000000000 1 2771895 3421143 132178 165453 ⟨10000,51947524848,16344,48134040000,2094228232,15844⟩:=
 (buy naE1 (slim19 0xec724a424d55772d07beb312addbd801d33d9fd7b5d4ed9e0085aa70a680108d78ad240c606d4da41002a99e0076d4e93d0919c5cc87e4088146e4dd0006bc22) Kq)
theorem ndr5:BoxEight19.Tariff.Valid 21 6 ⟨15,1488,2302,1036,0,1176,610,16344,2160360000⟩:=
 ⟨nq5d,by decide,by decide,by decide⟩
theorem nwR5:Done 2 21 8 78500000000000000 (131995*21) 3421143 6:=
 (((begin_rate nrY7 nA9q).step (m:=165453) Kq ndr5 nA9r).done Dp Kq)
theorem nA9u:Window 2 21 8 78500000000000000 0 2771895 3421143 0 0 ⟨10000,52799492848,16344,48595120000,0,0⟩:=
 (Window.joinL (k:=3098440) (buy naE1 (slim19 0x1420100a3e8b508614b70177448378f70607d16c17c40e541f45a12ef01a467ec950bc20205f3761b80131f345df51f13f4932f3001f50f1bc41e4d26dda003ac46be9f7973c0ea8a87cc18) Kq) (Window.joinL (k:=3259792) (buy naE1 (slim19 0x117664ba342a30765351b138fc83241bd1068544161aa82c1a152001f03747ce5b0222202051992aa0009cc417fea4fbec70fb8c001444fac6ade67917d6805584645798146e4c39e066c88) Kq) (buy naE1 (slim19 0x1c31a7b844dc20030f06d32c5dce92a00855768a5000d0d50732e97d7fdc6bd00017607cf32e98c97f00c05584658d38146e4ce94066c88) Kq)))
theorem ndr6:BoxEight19.Tariff.Valid 21 7 ⟨14,1310,0,822,1904,1714,0,16344,2160360000⟩:=
 ⟨nq5e,by decide,by decide,by decide⟩
theorem nwR7:Done 2 21 8 78500000000000000 (131995*21) 3421143 7:=
 ((begin_rate ndr6 nA9u).done Dp Kq)
theorem nA9w:Window 2 21 8 78500000000000000 0 2771895 3421143 0 0 ⟨10000,54730406922,16585,49469805322,0,0⟩:=
 (buy naE1 (slim19 0x4ffaf4e8e233c1e290238388ce1b082ea31676c422220106a1bf84801b6c3471c05c067de806f80242d8343ac0f904a998035046bd439ce9ccfe7a07cc18) Kq)
theorem ndr7:BoxEight19.Tariff.Valid 21 8 ⟨13,0,0,0,0,2927,1219,16585,2192175794⟩:=
 ⟨nq5f,by decide,by decide,by decide⟩
theorem nwR9:Done 2 21 8 78500000000000000 (131995*21) 3421143 8:=
 ((begin_rate ndr7 nA9w).done Dp Kq)
theorem naB2:Info 3 21 8 78500000000000000 78421055737669033 78228879145 ⟨8,38,6,1,2,88570⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,663,11227433,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA9f:Window 3 21 8 78500000000000000 0 2771895 3098440 0 0 ⟨10000,43418627754,14937,43402490148,0,0⟩:=
 (Window.joinL (k:=2937089) (buy naB2 (slim19 0x758a90c4d0abc3967634e65ca71c04caec319f78daafcfe982ce06a9cf070bc50233f11d825b9c91949fc782c8890c4dbf7315a1685fb4848ca7f462e7dc384516ec1690bfc42771a0af163bb9315f454d3e3a09398c290ea9ac4740e13d9e99f225ab89965ac9108a7c49ff24f07f3d023a653c83d1311126deaf1d43c883d7ee08dff083f3e4db86ae161e495f8632e530e7a7416182ce06e87b8c8b739034a1a0b45685a1901e98628b760bdad8971315f059b376088e81c2a50710c4229e13e8f40a1e898095846310dff084604135865ca420ba528c2dce40f488f22145bb0723e41108e818358142603d130192d8150197280bea53a40a2dd05af86e903d1302be72200145b8157d67040516e818976be8ed810951a148f08d4f10048cccacf9411e122c0683805c583b4d30fae34b2c4024088f1c6b0bd5140a44b5b5e) Kq) (buy naB2 (slim19 0x1c65bbea32a3a0cf6e5db1704905ddca904a5ba62a04ecee49a831290a458203990811c2300dcf8836fa67085c12416d37ed224d41093918100dcf883ad6f45049a8017fd3bb0126a080c0a0359ba5f55242058f6f524e00549dddbb9fb41f95387740069bd6c636e0765d239c02e2492682b6b3714b750b5b5e) Kq))
theorem nA9g:Window 3 21 8 78500000000000000 1 2771895 3098440 132178 175499 ⟨10000,47299444620,15486,46751266650,1974342786,14937⟩:=
 (Window.joinL (k:=2856413) (buy naB2 (slim19 0x7c4ac640e164c3aa358206a1141b91faa031b820ce9e2201733c8605d9990ac5c02cbab16c4f8d014a61eee2475f097945a31092b0450efa60775381f3672203508a0dfb13081733c06339c2f09f1a02b931ac8424ac12f8ae301a844083ba70609f1a039be4520350881a34d7180d42033dc283437b9f9034408883558d8000762bf60e7a138a5c63908011477e2db2bf4a523fc654e4651396f3d1cb2fd466c88) Kq) (Window.joinL (k:=2937089) (buy naB2 (slim19 0x1f3097e4388920e3c9a2819b2b0671529d0b90682e2c023c523bc146d31a823fa208e6eb8e0f6b383cf280a066cac1985bbfc291de0a71715a0f6b3043575f70523b81bcd2d40148ec2531b47442960d870405887af8cb800857a1920b0dc308ffdd100123238d499c7b793678454e4645ef6f3d1cb906c66c88) Kq) (Window.joinL (k:=3017765) (buy naB2 (slim19 0x20ae502c3b5700ee978991af9006bec1da8c2340304f2aa856500155a66bc25c30094b2dd3102f003f8146b06be401a81a8a02b2800ac975ea102f0044eca0a0565001c1872d8159402aa731c69e12a1ba0c0588e366b98009891f21a93739beee766001477b88a4450e921964457c065d3c6b7c94c234066c88) Kq) (buy naB2 (slim19 0x7d0116b0e292035f60ed4611a016c0100428758094b2dd3102f003a334d00611a01592ebd4205e007b8be4a081780532bcc76c98ca3c8a000f3fd2127c014e060388e3ad448009f453e81572ea64c752600140ba4be62c8bc5d210254cc643d16b7c94c234066c88) Kq))))
theorem nA9h:Window 3 21 8 78500000000000000 0 3098441 3421143 0 0 ⟨10000,47299444620,15486,46751266650,0,0⟩:=
 (Window.joinL (k:=3259792) (buy naB2 (slim19 0x105d0c961dc0b87b765428e00583a05ef18690281b29f5c2310130ca9522a16c0905df58690a80402b558fb04d01e13db81ec2300d090853630fc060412e9b387002c1d1ce324310120cdcd05215008059de47d08c03026d021b03801410a7b91015008073286a0070020338c52e01c0080888a607d400083b361f987d66186cfaf8011bab23e80f7f5eacf8052a060f4b661b10bd04c63510) Kq) (buy naB2 (slim19 0x82b26d58ebbb831f326ac586641184d4fc1d777056ab79e075dd8020a20748a001019966be10f189e81ef6801b194f00c9a95a5f2c805868666e18146e4dd00066c88) Kq))
theorem nwR0:Done 3 21 8 78500000000000000 (131995*21) 3421143 3:=
 (Done.join (((begin_rate ndr0 nA9f).step (m:=175499) Kq nbN8 nA9g).done (by decide) Kq) ((begin_rate nbN8 nA9h).done (by decide) Kq))
theorem nA9l:Window 3 21 8 78500000000000000 0 2771895 3098440 0 0 ⟨10000,44196812128,14960,44101758968,0,0⟩:=
 (buy naB2 (slim19 0x6edfbf4cc48d4345576945c7eb189defbd2b5b60b88d535943bb8561810c0964de27f65e50455f012716bb61fcb888748da80e73cc3d8b04d4680e81bbe77a02e3f50c5ff4b3143bb8573a77688abe025e7118839cf21040117c171fa06eb4eda08abe02fc173282e3f4156690980b8fc7321c6d29fac7a7b3a088ea2bd300042ea6a054f56252df4ff9005309d3108c69781aeb00226c8ae78a8ec75382bcafc80) Kq)
theorem nCs4:(Start 3 21 8 78500000000000000 2771895 3098440 4 ⟨17,6188,0,1264,1284,0,0,14960,1977411704⟩):=
 begin_rate ndr1 nA9l
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA9m:Window 3 21 8 78500000000000000 1 2771895 3098440 132178 175228 ⟨10000,50297590512,16344,47211880000,1977411704,14960⟩:=
 (Window.joinL (k:=2937089) (buy naB2 (slim19 0x211ac8543c34f1029599a1d5e807e2ba980e51443d86f2386f9a41dfc5d38365530e9ac20b1a6ea871bb8048cd9583750fdc063dae1ae26654307580d0e4e7a177ec8655cc9d8b616c31243c84581b817cd72102a95d0b849c31148ef05915f4b89e97c2b04acd04c5c214bfc31824b6209feeec8119f184cf2ea908719024f8e500409ca11bd297e1ed67087f783a0eaf404107da806f9a41f0cd4c834dd40ecc4d5618f6b070a25520bbf60357a1c30581b81956a944291de0bfb32741317005a7598f08cf882a9a2ea0409c8140746241d5e8096701480d3750469025805dfb0211948d0291dc0f8bcbc4119f0075319bc0757a0378434102efd81a83faa0119f00cce79bc05dfa064596460177e0d80be98d730a9ae0c0018fe884c65bc72f6148878c81600078baa9d05dd588657ba1801194c5910c15ef6f450654e4631f3693774b906c63510) Kq) (Window.joinL (k:=3017765) (buy naB2 (slim19 0x2029cfb43a7160eac59cd1a90a06a2c3e58bf4482f834d445502014fe2d4c2530e0921afc70ff0603e5783986a42819fbbed82a8100a8c46800ff060431c6980550201b3094701540826c21c5002c6a9743c0588bfaed70008c138478033481e590d1001290a579ab75c5fbae4454e4626b265c890bf44863510) Kq) (buy naB2 (slim19 0x1ec16f4237c950d45ed8d17e890597fe8d89f63c248911883fc180e47ca4a17e890547280007f8301e07fcb01fe0c14066eaf8bdf9b138c0388bfd61a800971346de8493c74653ee801367c3616d4436e6c6c254e4642d965c890bf44866aa9) Kq)))
theorem nA9n:Window 3 21 8 78500000000000000 0 3098441 3421143 0 0 ⟨10000,44582365482,14489,47212008775,0,0⟩:=
 (Window.joinL (k:=3259792) (buy naB2 (slim19 0x105d0c961dc0b87b765428e00583a05ef18690281b29f5c2310130ca9522a16c0905df58690a80402b558fb04d01e13db81ec2300d090853630fc060412e9b387002c1d1ce324310120cdcd05215008059de47d08c03026d021b03801410a7b91015008073286a0070020338c52e01c0080888a607d400083b361f987d66186cfaf8011bab23e80f7f5eacf8052a060f4b661b10bd04c63510) Kq) (buy naB2 (slim19 0x82b26d58ebbb831f326ac586641184d4fc1d777056ab79e075dd8020a20748a001019966be10f189e81ef6801b194f00c9a95a5f2c805868666e18146e4dd00066c88) Kq))
theorem nwR2:Done 3 21 8 78500000000000000 (131995*21) 3421143 4:=
 (Done.join ((nCs4.step (m:=175228) Kq ndr2 nA9m).done (by decide) Kq) ((begin_rate ndr3 nA9n).done (by decide) Kq))
theorem nA9p:Window 3 21 8 78500000000000000 0 2771895 3421143 0 0 ⟨10000,51713168112,16344,47672960000,0,0⟩:=
 (Window.joinL (k:=2937089) (buy naB2 (slim19 0x515006c4937d227b1d4bc47f22135dedc62312d8971856a91164c49a137208519823db6d6040c0511734aa71f79f087c85ba8f49d841fc233476b5e200a8e20398e80f8bd0b21be108789571e8d7d643a67df34685241c437954325cb0daa0c001848206995d5b8bb0f032ef447459eea188aad062b2ae0bcf582514af385acf0a789e47c2b9430644b8b014e1d2d823f9109fd8e0e1116484c58fad0818082466f1003d27611531d521cc74083ac5480d7d603e6d28a864b941d89d3802ec3c0df32052159570693341709e478318279b847f2017456f4c206020aee57d00e63a0522bc32064b9026aa24202b2ac1240992c11fc808a9e0420731d0425444002b2a82015d8b80e6380fbaa9840398e0a567db3cc440a46e2148a679aa300118af4fb7d452fce7693400204f879634cd85f0f9c04d1c6fe0f86a188e2a147cc18) Kq) (Window.joinL (k:=3017765) (buy naB2 (slim19 0x514bb23c93ac62657efcc457e5120605532093388707b960f33a03ef4249070ed41d34f47e341ec0d79a02a17e36862d7ed68adbbc2cfce6104e2e2144e88e822bf209146c0f0f33a040489dc0683d81c21de602b6ee0c30289a115f90540d8180683d82487d00022bf01071b59008afc003b8ac168810398f2088abd7bf5801493364953936aa17fa5b002bb53d703757214e82006af47b88285b978ea8a880f6c) Kq) (Window.joinL (k:=3098440) (buy naB2 (slim19 0x12df5c19223428825a3248ea8a436f5a40c61b9a167403682717108ca14500ea8a0342546284e2e012ad2d0c138b80028384d6ed20e63ba038abc810e80154a24d9e11a579787f3e0029aa1485802ee883ee40669c77ff5823cf0ea8a87cc18) Kq) (Window.joinL (k:=3259792) (buy naB2 (slim19 0x107062fb1dda2078014d08d91b036479d6461b2a184bb71c2b6bd0abcf00d12ff284ac4c438824381fececd83646c0d5244b215b5e056b1e19082438229741c82b6bc0e151b000adae001bc9b435628a1d020588f150238009b3d32159c19a0da4f8500143a6b5e2d8d6b3d60c05584645796b4cc4c365466c88) Kq) (buy naB2 (slim19 0x1ecadee237be30bbcc9e414e750416d69686f7c413c824681bdf00053e04ea21926328a02098dbfb2000d53a220cedaedd42af248017e3d0cff33692493bc05584658d367ae3cd109466c88) Kq)))))
theorem nwR4:Done 3 21 8 78500000000000000 (131995*21) 3421143 5:=
 ((begin_rate ndr4 nA9p).done (by decide) Kq)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA9s:Window 3 21 8 78500000000000000 0 2771895 3421143 0 0 ⟨10000,47323470898,15341,46144780470,0,0⟩:=
 (Window.joinL (k:=3098440) (buy naB2 (slim19 0x54d9ad2098a32296d04504a7511436a272244c409db6b0391af004cdc571c89bee256ed7de4302f1237d6162093388dc290e0fd27844e3ac1c7adac217336423b90d103a6e411cda287ddafd90df5f03cf1f1dc6bf681d7b8b28341ec0e3f3d0c1921186e0796b0c196c350b9dc05d124198a5c662caca0c47cbf81568085e56cc70a3ce42d399c944e2e215a51486253a80a576be211af004ee96e408605c25903b8c3f49e11d89e641dc86087656d00df5f0401516e8683d81e4778a03065a0e4852ec1656506b928550a3ce0328b74184a75017b69240218160b1d55880ee430535896a0683d8271c13302cac812686ad0129d408b6017607721042809e202cac82017d1500ee400fb56b3803b901ae07164c76e0c974a148adb32a08013514d7605db978f80388801af400d3bf977a2264c029e467435823cf0ea8a87cc18) Kq) (Window.joinL (k:=3259792) (buy naB2 (slim19 0x147752fa250a90957a93110d64043ab21987939e1e52eec635e0d0d6ca4f21792585db2ef18a1a2828280b7c4359010daf7ea1af0606eca41e0a1a282cf1b1a035e0c12b7cc3c0d782017a0607e6abb6e21a058b21056d00171b8bf4671e2e5aecbd7002d47aa890c59cf686640664c795ba9ce9ccf273c7cc18) Kq) (buy naB2 (slim19 0x1e99f988371660bb63e6914a86041f44d206e2cc149fb7d81b8b20030f06d32c5dce92a02097a080a000d376d9bf0aee24ec5a3e0017607cf32e98c97f00c05584658d38146e4ce94066c88) Kq)))
theorem nrY8:BoxEight19.Tariff.Valid 21 6 ⟨15,4102,1063,327,0,1074,959,15341,2027742698⟩:=
 ⟨nq5g,by decide,by decide,by decide⟩
theorem nA9t:Window 3 21 8 78500000000000000 1 2771895 3421143 132178 170878 ⟨10000,51947524848,16344,48134040000,2027742698,15341⟩:=
 (buy naB2 (slim19 0x24484a6841cce11b694502019008a4939f0fa5cc436f661479f8a20dd68543b6171001c10b1ce3507ca7f300e0af03ca1f2a86d21e1d787a5434f610e504fee19ad986f260d78c701835e5bcc8604b01a1cb73e2e8aa0ca391701677e861c87c08ad53c2f3b99345374416ca2dd8281f40afbb048134230549616f093a6428a953ac469d61384feac21b3e095b4daa100c8047a6d88079f88223d1b3039c6a105552e61b48707c72dd80cd6c83b2833e0604b01c10f8f82cefc0d4ad5bc14dd10648b49909a1182f742b68469d4165d77e4201900a87a1800e71a04f49be8066b60255519d02cefc119bad3813422085557ec0806403f732fe0335b01e6f1618134200ec02f60066b6073d8ba8019ad266b247f04a0151ae80345f9784893215c2e148948e918000a6c80c194b5dfd5a0bd2801928dd38bcffd2e1f70e4e406b8bf8146e4ca37466c88) Kq)
theorem nwR6:Done 3 21 8 78500000000000000 (131995*21) 3421143 6:=
 (((begin_rate nrY8 nA9s).step (m:=170878) Kq ndr5 nA9t).done Dp Kq)
theorem nA9v:Window 3 21 8 78500000000000000 0 2771895 3421143 0 0 ⟨10000,52799492848,16344,48595120000,0,0⟩:=
 (Window.joinL (k:=3098440) (buy naB2 (slim19 0x51ac3a4893ac626828bee457e51217fc5a209338877a99a8f33a03f1e246070ed41d41d362341ec0d7bebc917e36862caef80adbbc2cea33404e2e21442f15622bf2090e0e830f33a0400ecfc8683d81c00a6bc2b6ee0c1cd842115f905354ce80683d8241c7a2822bf01035848c08afc12ef01a467ec950bc2088aca9fad8013db368f0101c00f10efc801f50f1bc41e4d26dda003ac46be9f823cf0ea8a87cc18) Kq) (Window.joinL (k:=3259792) (buy naB2 (slim19 0x1084e9221de2c878ad5880d95a036a33adc61cee187d32682b7860ad818131304a84bb7dce082694207820cc365680da4291015bc3059cc96908269024849ed82b7840f41eb100ade0001f03747ce5b022220588fb464a000a06cf862215cfb4d7d47801444fac6ade67917d6805584645798146e4c39e066c88) Kq) (buy naB2 (slim19 0x1e99f988371660bb63e6914a86041f44d206e2cc149fb7d81b8b20030f06d32c5dce92a02097a080a000d376d9bf0aee24ec5a3e0017607cf32e98c97f00c05584658d38146e4ce94066c88) Kq)))
theorem nwR8:Done 3 21 8 78500000000000000 (131995*21) 3421143 7:=
 ((begin_rate ndr6 nA9v).done Dp Kq)
theorem nA9x:Window 3 21 8 78500000000000000 0 2771895 3421143 0 0 ⟨10000,54730406922,16585,49469805322,0,0⟩:=
 (buy naB2 (slim19 0x13b6e460235b88882cc260f273c3967877c650581774940e2868a09394b140f27383766e30050d14145b7dc8143441607acad9a4ce17f52038b359c328018208ec67a29c1bab163f0022177b936a035b1079c037fc6cbb29ce9ccf273c7cc18) Kq)
theorem nwS0:Done 3 21 8 78500000000000000 (131995*21) 3421143 8:=
 ((begin_rate ndr7 nA9x).done Dp Kq)
theorem no4a:Low 2 21 8 78500000000000000 (131995*21) 3421143:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwQ9
 · exact nwR1
 · exact nwR3
 · exact nwR5
 · exact nwR7
 · exact nwR9
theorem no4b:Low 3 21 8 78500000000000000 (131995*21) 3421143:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwR0
 · exact nwR2
 · exact nwR4
 · exact nwR6
 · exact nwR8
 · exact nwS0
theorem ngi9:naa5 21 8 78500:=
 by
 refine conclude (j:=3421143) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨5997,3360,5984,79,3433931,90946713014365⟩,⟨3568,2021,3566,47,3467649,11679744118988⟩,⟨2500,1432,2511,33,3548301,2906648416701⟩,⟨730,426,726,9,3726776,21924946453⟩,⟨957,587,979,12,4142952,76896296264⟩,⟨2230,1517,2382,28,4801993,3183292686461⟩,⟨1472,1043,1558,17,5170294,680187861925⟩],by decide+kernel⟩
 exact⟨naked nBf5,fun _=>no4a,fun _=>no4b⟩
end Aster71.Contact.BoxSail19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq5i:Hexa18.Net 132178 19 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x40050190000001a602c033657000001388040046914800001e3f00400444a8000001f40380368a1c00001e3f03402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq5j:Hexa18.Net 132178 18 6185 0 1264 1287 0 0 14954 1977629554:=Hexa18.naa4 0xc00cf014000004e202c02bc6f00000138802c02bc6f000001388004003a4e0000001f402401dd6b40000138802401dd6b400001388004002fc1c0000027101c012874c0000138807404553f8201459a80240148b0c0ac41d19004001f178000003e80f0060e4b8045123710800337ea802e09bcd00c003d2f40000138801c00678a802c043b101400498a80330303b0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq5k:Hexa18.Net 132178 18 2769 2133 1995 1108 0 0 16344 2160384893:=Hexa18.naa4 0x14018cb5803b0086002c0326ee80a00141c2f435fccd8be01570416416e3f785160b5c40b40a5e2382840683404403e795811402714184138f9bc5b01016c0040032b5c00f002b01040b4b89c3380cc1402c0199c2404382a5601400b309c01301428004001e7c4000004e2014007884c00001fec00c00442b40000147400c00386641f901761008001f45032a40f96004000a3a00000129c (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq5l:Hexa18.Net 132178 17 3440 2792 1393 982 0 0 16150 2134674700:=Hexa18.naa4 0x8409534d018443bdb2f434420d096a15c6e154152c76c3bf8b022008007f2cc0194041f004003909c00c002560b408cf5e41d48796003802b420008e426251040af5bb81be0cf860040024078000003e801400af4100000142f004001dc34000004e202c010fec81928419f00c004721c07d4123a00c003b928379012e10040010cf81d7c0571004000a178000012e1 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq5m:Hexa18.Net 132178 17 3118 3250 1390 852 0 0 16344 2160360000:=Hexa18.naa4 0x2c032dad8061013f02f434cb6e86e01620404c04ce7d00a6c27c9024021e9e8044014641dc1ac6d9838c11a8c0b408ea6780f107b6805403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c (by decide+kernel)
theorem nq5n:Hexa18.Net 132178 16 4275 1060 0 0 1222 999 15279 2019547662:=Hexa18.naa4 0x3443436a209bf182c304c04b56700f98232903402ee2e009981abf21c1b168905d813c7103c02fca900bb0232919c122d6103e49156104c02e346807c43c8e07403d954803ac6ba900400203b8000003e8004001af8c000004c6004001a65c000004e200c003f52c00001388024009190830d04ebd014004dd1830d027ad0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq5o:Hexa18.Net 132178 16 1487 2597 0 447 1694 387 16346 2160581588:=Hexa18.naa4 0x23824808a043c525322642668ec0485d423e06c067eed00ca03b8e1dc1ab219034411b2e0b408dea000d187bb00a808260540b2475551040b0f0240020d3920040024e0c000003e800400241f000000401004001e688000004e201400763d000001fed00c00442a400ac13da00c003ab84326013da0080020720359c0d3c004000a0280000130b (by decide+kernel)
theorem nq5p:Hexa18.Net 132178 15 1310 0 822 1904 1714 0 16344 2160360000:=Hexa18.naa4 0x84084f92010b0454c1441200b881040c3780040038e880040026801c015ea7800001388204185fee953a16d1805403c289831403e4c06c04325b846a05ee002c01b1498235025ac02401205e81b4027b00040019de8000005c800c0045678000013880040010940000009c4004000e9400ee009e80040009c4000001388 (by decide+kernel)
theorem nq5q:Hexa18.Net 132178 14 0 0 0 0 2927 1219 16585 2192175794:=Hexa18.naa4 0x3cc3db82451d9a0283014012ef4c06300b6f19c15b29c46e690da501000b22a000000cf500c0083d60000009c40ec08d25182238dfe91340b6add839092483004001ee78000004e2004001c9580000056600c00493e0000013880140051b240000327f008001ba10130c16de0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq5r:Hexa18.Net 132178 17 3546 2669 1382 1021 0 0 16094 2127282548:=Hexa18.naa4 0x840953b581a443b622f43418f28a2d15ac115415206244174af5f13012d492441749bd71dc1a6f1dc6301149b0d00a1e780218c8c4c0b408bb9f8218c78c41040aed9b82330ce75058031421801a455b105002c32c400844f1f004001d910000004e202c010cb50130c424c00c00458e0036012f802400b10c0a0c039c00040010d501cd405660040009e8000001340 (by decide+kernel)
theorem nq5s:Hexa18.Net 132178 15 1425 0 918 1891 1616 0 16317 2156748426:=Hexa18.naa4 0x10810876341f8c8ad914411e89840c80c3ff03402dfe7402801f6301c015d8f80000138801c0151cc4123c13cc038027f56c1ffc299300400279d002940385008004e6f8065406dd06c035c898502077510040019d48000005c300c00453740000138800400108fc000009c4008001d2a01d8c13cc0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nq5h:Hexa18.Net 132178 19 8000 2000 0 0 0 0 12000 1972716000:=Hexa18.naa4 0xc00f32a0000003e8044051aa40000017700040048a1c0000017700400445c00000019001c01c138000000bb8034030b4c0000017700040037aa0000001f402c023668000001770004002f4400000025800c0080e80000007d00040026d18000002ee01c00f230000001770004001e460000003e8004001a2c0000004b00040015f90000005dc0040011940000007d0004000ea60000009c40040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nc9d:Info 0 22 8 78500000000000000 78500000000000000 78296791300 ⟨6,21,6,1,1,88384⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,384,6500093,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nBf9:Window 0 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨1,0,0,7864320,0,0⟩:=
 (Window.joinL (k:=3193930) (buy nc9d (slim19 0x42265c1c788201c8162c433a570bfbed701584f04df1b8d089b941e37b93433a560af761e01137203bc8fe4044dc803896e3031800a7a47d872ad1041473018019945f15d308283725805cc86b18485a330ce9406dd57) Kq) (buy nc9d (slim19 0x40c8335475f6a1be437da328e40bb94df41510984c3a4b4086d0c1d88ae5c328e40ab3f0a610da103a2405504368003893c7693000920346ab54def2f7c4118016b47447d9c0830d6980558465fdf8146e4ca37466c88) Kq))
theorem naD7:Info 2 22 8 78500000000000000 78500000000000000 78296791300 ⟨8,42,11,2,2,88408⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,419,7091010,180400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA9F:Window 2 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,36467856000,12000,45345924000,0,0⟩:=
 (Window.joinL (k:=3050923) (buy naD7 (slim19 0x37c65258b5afa18dd52864ddd90aff19632071a84d5b0c30cfa44220376184ddda0f25afc219f4906f968cb067d280387c0cf2b0039007f5e98abeaafc6d0000877f60e6629a022f02008e98a3c9e7fe10937760a9da2) Kq) (Window.joinL (k:=3193930) (buy naD7 (slim19 0x215dba0c4e2e21a7786bceb38ad337a00865419e0001864d283319c547636487001b78e374a1a79ac500402978677e69ce9ccea8a87cc18) Kq) (buy naD7 (slim19 0x282fc85858ee63539aaa61b1e52b03a00879e3c1d00298d7f95ad1779225a92a0023a04114eb98620b538019d86b8039ce9cd0acb4875c3) Kq)))
theorem ndr8:BoxEight19.Tariff.Valid 22 3 ⟨19,8000,2000,0,0,0,0,12000,1972716000⟩:=
 ⟨nq5h,by decide,by decide,by decide⟩
theorem nA9G:Window 2 22 8 78500000000000000 1 2903890 3479944 132178 186238 ⟨10000,49346353128,15486,48911652575,1972716000,12000⟩:=
 (Window.joinL (k:=3050923) (buy naD7 (slim19 0xa5ff58022c8785157fc190f7a427d92cdc845861383b9b84079d098dbce01f63c84acf4480f454c2499a4b476c5a11e6892839b0708c081211bff08446fa898d92ec217020886932a105525d832e6f07f99e5d189a483e49a140be08c1e657b8c5b9fa0ed454262c1d7073ba5ae153598386ec420a2e341b8353b44e0ce0d69562e2554106896c9611d0d832f963c087bd418d7fd5c4079e0c1bf6d81e8a905e738990e6c182e0e83586c9741677785432e6e0af6fcbe17c11055acf830b075829df99785171c147c152c255420a08528a10f7b04eb806207a2a826a95cc0364bc13052bc017c12095ff9d20a2e304a15dcc043de824ac38101b25c123239b80a2e2090d0bb80364b04837a8100d92814854a949f800b726b5d330f31d95e2d9001bbf0d68f61daca61a405fe86c565530d0cd5ca06f851) Kq) (Window.joinL (k:=3193930) (buy naD7 (slim19 0x11bdd4bc3902b0744e5921561082efd064072054137742cc1c816002b1dd1d95ff6e2e202054a949f800c727947f0c9b85027feb801c2e9eab2d51a17e13005cac6c4da530d0cd5ca06f851) Kq) (Window.joinL (k:=3336937) (buy naD7 (slim19 0x618953a10a2580084f02eed800af0f835725e903e91b3800153b8061f58d9c0594c054cc642934d72c4c79c4660a6) Kq) (buy naD7 (slim19 0x668cb6611d0d8008540c5da000d6cd856c4c06c40c0a380019306475dd5064bbe10054cc653954d72c4d5ca0660a6) Kq))))
theorem ndr9:BoxEight19.Tariff.Valid 22 3 ⟨19,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq5i,by decide,by decide,by decide⟩
theorem nwS7:Done 2 22 8 78500000000000000 (131995*22) 3479944 3:=
 (((begin_rate ndr8 nA9F).step (m:=186238) Kq ndr9 nA9G).done (by decide) Kq)
theorem nA9J:Window 2 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,46159893240,14954,46083091972,0,0⟩:=
 (buy naD7 (slim19 0x1016c4b333a7e87721721177adc36d8b72ca90e6191d000e4b22d0b6fd53420df3852f21a28e1684257fe8b45deb610fbbe542591707c314f80e168839d317a84b22c1ba6a42812c8a8b1ddc0e790d97558a0588a65daa004931c35cc43a74be90f5100643377638705d64d1f8027848dc2a783a51521c8afc80) Kq)
theorem nds0:BoxEight19.Tariff.Valid 22 4 ⟨18,6185,0,1264,1287,0,0,14954,1977629554⟩:=
 ⟨nq5j,by decide,by decide,by decide⟩
theorem nA9K:Window 2 22 8 78500000000000000 1 2903890 3479944 132178 175230 ⟨10000,52458169888,16344,49372688074,1977629554,14954⟩:=
 (Window.joinL (k:=3193930) (buy naD7 (slim19 0x500cd1310b45c261f8a247dc66121f94003af4f08996b271b8368412b6d70cc6241ed04e5c5e54e0e8ba6fc2b3c306db4b0d13a6f833a9cd388d7f41851f6803ee320b7460961b837056790f40bca9828f0bd904e9bc137d836c1f71a095a232e0bca90488c12303ee38239dfcb80fb8c3ca9d9012af42583c408853e59a6800b2858640d2ae3b6968cf001d2c9803cd3fb6e663045fb46f32250d3e4d43ec6e06f) Kq) (Window.joinL (k:=3336937) (buy naD7 (slim19 0x34797fb086cfc174754e22e9859624c00851edf9b800bfb8547a67ff1972d6a10016d65906206b05461d825584663bc640fb8ca37466c88) Kq) (buy naD7 (slim19 0x6c6e30111aac800855659b8000dc55938f5c59f94d789d001916b47fc480cf476d80558465fdf640fb8d401066c88) Kq)))
theorem nds1:BoxEight19.Tariff.Valid 22 4 ⟨18,2769,2133,1995,1108,0,0,16344,2160384893⟩:=
 ⟨nq5k,by decide,by decide,by decide⟩
theorem nwS9:Done 2 22 8 78500000000000000 (131995*22) 3479944 4:=
 (((begin_rate nds0 nA9J).step (m:=175230) Kq nds1 nA9K).done (by decide) Kq)
theorem nA9N:Window 2 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,53003427592,16150,49396669900,0,0⟩:=
 (Window.joinL (k:=3193930) (buy naD7 (slim19 0xf52a04a32a3a871ce1d2970494349f2014a5baa183d119649a830b208f8a2039985189bc30dcf8c2553fabc5c1261123740c24d4107ee25780dcf883b9b292049a841ca3ce10126a23d41747315f2afde3a0588387b2c0045536d17501b35ef3c6350085fcdbe9c16a29ff80c05f189c5018365814b750afc80) Kq) (Window.joinL (k:=3336937) (buy naD7 (slim19 0x1aa0061444dc2000784a13b57b944fa0085379690800cc20aa656376d561ae3300171eac724116bd345500558464eb9640fb8ce94066c88) Kq) (buy naD7 (slim19 0x6cfa94e11cba800855f17a3800e11994a28a7ee9a8d012001979c7a75bc71a6989c0558465fdf640fb8d58bc66c88) Kq)))
theorem nrZ6:BoxEight19.Tariff.Valid 22 5 ⟨17,3440,2792,1393,982,0,0,16150,2134674700⟩:=
 ⟨nq5l,by decide,by decide,by decide⟩
theorem nA9O:Window 2 22 8 78500000000000000 1 2903890 3479944 132178 162318 ⟨10000,53873485344,16344,49833320000,2134674700,16150⟩:=
 (buy naD7 (slim19 0xde1bc6e24db3b460511135996451680029c6d0dddf8604c60085871a40800fdf6df6ead092a47a77e0031c03b00e821270c0ea85fe8869bb6161fcdd230697b8) Kq)
theorem nds2:BoxEight19.Tariff.Valid 22 5 ⟨17,3118,3250,1390,852,0,0,16344,2160360000⟩:=
 ⟨nq5m,by decide,by decide,by decide⟩
theorem nwT1:Done 2 22 8 78500000000000000 (131995*22) 3479944 5:=
 (((begin_rate nrZ6 nA9N).step (m:=162318) Kq nds2 nA9O).done (by decide) Kq)
theorem nA9R:Window 2 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,49034870068,15279,48041402592,0,0⟩:=
 (Window.joinL (k:=3050923) (buy naD7 (slim19 0xa28f4fc210cd84880c5f8e2a142013f3545e6de0e1cf08825c590636088d0e2a182c4d1b084b8b4146a8b8812e2e056e13524599c5b4020385a5d483801027f6d1635115eb5ccda002397a0809c88b4683c005a14742b15e0144e2a147cc18) Kq) (Window.joinL (k:=3193930) (buy naD7 (slim19 0x13880f203e79308055a79176d68340b4fa07cf2415ab266c1f3ca05a15b5eb14e8037ea0205d12c9e80126ae0c5994af0f23ae5e002734db0903326bfe66405a14754c25e0144ea4647cc18) Kq) (Window.joinL (k:=3336937) (buy naD7 (slim19 0x1decdc3c51f6e00bdc6119de631f07a0086131f500018f873a436b8428eb0fda802fbfc45e31485224ac00658079d035e0144f5e487cc18) Kq) (buy naD7 (slim19 0x74fa0e811d0d80085887ad2000edd5f4f7c5f9ba5e26a000198979b80423951d95c0558465fdf8146e4d5ca066c88) Kq))))
theorem nds3:BoxEight19.Tariff.Valid 22 6 ⟨16,4275,1060,0,0,1222,999,15279,2019547662⟩:=
 ⟨nq5n,by decide,by decide,by decide⟩
theorem nA9S:Window 2 22 8 78500000000000000 1 2903890 3479944 132178 171571 ⟨10000,54114968632,16346,50297945408,2019547662,15279⟩:=
 (buy naD7 (slim19 0x931569d1b8b383e36d380a54341a613d00371660b94e58a0dc5927d13f7f5d83bef12e0088e610d7a87451a602055fb58a000bcee6479b426db19a4af001c548bb29ff7647c94cc59a86f5c48146e4ce94066c88) Kq)
theorem nds4:BoxEight19.Tariff.Valid 22 6 ⟨16,1487,2597,0,447,1694,387,16346,2160581588⟩:=
 ⟨nq5o,by decide,by decide,by decide⟩
theorem nwT3:Done 2 22 8 78500000000000000 (131995*22) 3479944 6:=
 (((begin_rate nds3 nA9R).step (m:=171571) Kq nds4 nA9S).done (by decide) Kq)
theorem nA9V:Window 2 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,54959810080,16344,50755480000,0,0⟩:=
 (Window.joinL (k:=3193930) (buy naD7 (slim19 0xb1c94e32392d852f1b07902b7c26966ca4746c611e85db633be5084bd0ff16a3483d76e8289b3b41c8135c040ade0d4797c219df3063d189b09b3b82f8b4c1033be417116b540cefa0d6ce3b57640d7b08a0585efd01f80126c2a470d40d2de23dfc00223c91aa8bfaa439b40047286fec97973c0e8d887cc18) Kq) (Window.joinL (k:=3336937) (buy naD7 (slim19 0x1aa0061444dc2000784a13b57b944fa0085379690800cc20aa656376d561ae3300171eac724116bd345500558464eb9640fb8ce94066c88) Kq) (buy naD7 (slim19 0x6cfa94e11cba800855f17a3800e11994a28a7ee9a8d012001979c7a75bc71a6989c0558465fdf640fb8d58bc66c88) Kq)))
theorem nds5:BoxEight19.Tariff.Valid 22 7 ⟨15,1310,0,822,1904,1714,0,16344,2160360000⟩:=
 ⟨nq5p,by decide,by decide,by decide⟩
theorem nwT5:Done 2 22 8 78500000000000000 (131995*22) 3479944 7:=
 ((begin_rate nds5 nA9V).done (by decide) Kq)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA9Y:Window 2 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,56922579052,16585,51661981116,0,0⟩:=
 (buy naD7 (slim19 0x2f63d2f893aca16aed5da457e50ad950e120933852fae090f33a427a986f070ed612f3d192341ed090ddaf717e3784536ebf8adbbc2116d7704e2e20fd6708a22bf30798522d0f33a83a701840683dc1c354c7c2b6ee0dae9f52115f906acf1510683d834789e1822bf419f98dd808afe109fea1a39ce4b34b208862ea7498012a5fb1f2480fb3a101e0001b975f02c4f4a6950c00377c6511a9ce9ccea8a87226d) Kq)
theorem nds6:BoxEight19.Tariff.Valid 22 8 ⟨14,0,0,0,0,2927,1219,16585,2192175794⟩:=
 ⟨nq5q,by decide,by decide,by decide⟩
theorem nwT7:Done 2 22 8 78500000000000000 (131995*22) 3479944 8:=
 ((begin_rate nds6 nA9Y).done (by decide) Kq)
theorem nar0:Info 3 22 8 78500000000000000 78416612249968282 78213403550 ⟨8,40,6,1,2,88616⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,732,12381129,98400,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA9H:Window 3 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,36467856000,12000,45345924000,0,0⟩:=
 (Window.joinL (k:=2979419) (buy nar0 (slim19 0x152cf184267ab0a6cdd2892ef28521a6d1c9507e28671b60494b313e09c0f2409409c6e01591b6704cec12a88b42225d0b278446851295c2d92197d09219cf9907db847c31fcc817c6233ccae23f857114c1bf71f266087cf2260f4500429f208877b6a20ab80ec3aa291003d2fa1cb4e87d902be0e0c483d8145786df0c1e1d81c435bfb0ebd4dc11a437873601468cd390386b65a0642b01b93ba9630dcd0d7908d617d20869433c18b9ad8335fd2405a654190f782c2bf9f0c37ba1c1560985f3fdc10a62202e61f538509f816929ac0271710afa69ff12ef28555ef2b0929642976d94446d9c141fe59a2234209c2a5b3107db84bad72207f0ac24a59f243d14011bb6b981d5140892b0270e0c4842430bb06b7f41ffb9888334e40f6c9cbe186e6076ebcb20b9ad83942466057f3c1b8c7598298880d3eb84c138b8065d374c09296030e73c6044684177a8d801fc2a0b456d420ea8a056969d006b7f02998d82030dcc14009a8015fce09a1f9ca09c5c04a60bcd04468023fe7e181d514117af9ec0c3720886a34404e2e042df3ac01d51020f825f009c5c105b302c027160003bb755548abd87a1f8ac01d8300147615e03cdcc85a1e67c802b99a07a11b5c8e196806b2c7b53886a188ea8a880f6c) Kq) (Window.joinL (k:=3050923) (buy nar0 (slim19 0x1458747b24eb18998ea2f915f9448310a34824ce21cf44503cce80fc431971c3b5075119af8d07b0360806f45f8da18c84af62b6ef0b494d60138b885193a8908afc82483db7c3cce8102e9abc1a0f60718cb9c0adbb831583d20457e4155be0001a0f60955302008afc04390cdf022bf0088ac01d8300153e9ae7b51345ea480d0002c1d04e2e89375c4a2006b2c7be6e86a188ea8a880f6c) Kq) (Window.joinL (k:=3193930) (buy nar0 (slim19 0x23a254423e8b40daac26e1774384ceee5007d168182daa981f45a1d770224ea8e97f18a020b0026e48018a68df94b0d58df622570019c4e417d6ee4ea17e80226c657e19ce9ccea8a87cc18) Kq) (buy nar0 (slim19 0x37e81e7458ee63a133e5dae4c4bc28a008ce71fdd003917ba3ef11d3f6a81fe380209fbd72820468fd9f8011d06904d9ce9cd0acb4875c3) Kq))))
theorem nCt2:(Start 3 22 8 78500000000000000 2903890 3479944 3 ⟨19,8000,2000,0,0,0,0,12000,1972716000⟩):=
 begin_rate ndr8 nA9H
theorem nl05:Window 3 22 8 78500000000000000 1 2903890 2943667 132178 159208 ⟨10000,49346353128,15486,48911652575,1972716000,12000⟩:=
 buy nar0 (slim19 0x4c2626948a6bc257d5802441ca1273dfbd2181b09149334107a88477a180481a1e2327f0043fb7b114982e31f4f3887f91640f614c42d3462478d7e20d528483b52c102063021d1cc07eb21a28e48103e30d7a4700e01e84806436edd0ef85ad61aea4875745a30d2ed439934b50674421c3665e03288d0dd1b15218b7d06c423a68c159834fbeb885e7a419eb9c1c2e23e0cacc722168558631f0150afc5c306c7f9455b0617a5124a29bef0b8a1f061452d85a0f48609e3202be78b004ce68156428ce255a00a6a82971220605119b3a88c9e42770b630441ca132ae46e20f51094f0b800fede848480a287b0a4230d81383b52c10fc15a01c90208394e7e0dbb703fa8c998697681ec5e50c3288c0edd0582182b3072c40970b88f837565e1057e2c1aa8f1c029bee0cd563de13c64062c44c70956802f78e8c0464f016cd930020f500af297860f61405410c3d0724082856f37034bb4135c32a0182b2094bcdb80afc50477c88304f19022686ea023278109889540f6140806e7da0697603e5723c02bf101e645b401193c0ee4856806976075718f00232703a41010008c981f89aa3ba1000d2e5ee0f446e6760ad27001be9adc30a6166af65405fe86dd2d76e430d2ed872867) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA9I:Window 3 22 8 78500000000000000 1 2903890 3479944 132178 186238 ⟨10000,49346353128,15486,48911652575,1972716000,12000⟩:=
 (Window.joinL (k:=2943667) (Window.joinN (k:=159208) nl05 (buy nar0 (slim19 0x4c2626948a6bc257d5802441ca1273dfbd2181b09149334107a88477a180481a1e2327f0043fb7b114982e31f4f3887f91640f614c42d3462478d7e20d528483b52c102063021d1cc07eb21a28e48103e30d7a4700e01e84806436edd0ef85ad61aea4875745a30d2ed439934b50674421c3665e03288d0dd1b15218b7d06c423a68c159834fbeb885e7a419eb9c1c2e23e0cacc722168558631f0150afc5c306c7f9455b0617a5124a29bef0b8a1f061452d85a0f48609e3202be78b004ce68156428ce255a00a6a82971220605119b3a88c9e42770b630441ca132ae46e20f51094f0b800fede848480a287b0a4230d81383b52c10fc15a01c90208394e7e0dbb703fa8c998697681ec5e50c3288c0edd0582182b3072c40970b88f837565e1057e2c1aa8f1c029bee0cd563de13c64062c44c70956802f78e8c0464f016cd930020f500af297860f61405410c3d0724082856f37034bb4135c32a0182b2094bcdb80afc50477c88304f19022686ea023278109889540f6140806e7da0697603e5723c02bf101e645b401193c0ee4856806976075718f00232703a41010008c981f89aa3ba1000d2e5ee0f446e6760ad27001be9adc30a6166af65405fe86dd2d76e430d2ed872867) Kq)) (Window.joinL (k:=2979419) (Window.joinN (k:=159208) (buy nar0 (slim19 0x129c23c421cd688f2213c1039a444b394507c64820ebfcb23b7e00fbf7ad31c64e0784b2468d855c394f541066c261b3db0e230ace0cea904d16fc5061b8ba38ad1182e123e5c5120215a6634825dbd0a2336751193c84ba7461881cd02322dd583b7e0103e01fc1b0ab0778c3fd0c2b3836b6b8485688c18ea3e8425dbc0b4bae9e1039a051b4b5106c2a824f4d2402b44410d2827c1039a07c6b09a0568803b112e5015a200c89aa3ba1000d7794803be279f645d79001be8777bd3a428522d805fe86dd0e76e430d2ed872867) Kq) (buy nar0 (slim19 0x129c23c421cd688f2213c1039a444b394507c64820ebfcb23b7e00fbf7ad31c64e0784b2468d855c394f541066c261b3db0e230ace0cea904d16fc5061b8ba38ad1182e123e5c5120215a6634825dbd0a2336751193c84ba7461881cd02322dd583b7e0103e01fc1b0ab0778c3fd0c2b3836b6b8485688c18ea3e8425dbc0b4bae9e1039a051b4b5106c2a824f4d2402b44410d2827c1039a07c6b09a0568803b112e5015a200c89aa3ba1000d7794803be279f645d79001be8777bd3a428522d805fe86dd0e76e430d2ed872867) Kq)) (Window.joinL (k:=3050923) (buy nar0 (slim19 0x11ad38f12014e88568b6b8f18e43eb7b174713ac1d5f21f834d720db2376618887065b10568b52ac2eee56f45308e15861b1825be409cd1a1310fc0046d4dec878c701fb2eac834d720e0b2c0016a5506281872096f902ac858f83c6381280f8f816a540813cd7a078c703a6bf9b01e3180889572920800c09ba0fdca06251d36290018ef3252488bc47d00005ca86b29b73d414cbd046f851) Kq) (Window.joinL (k:=3193930) (buy nar0 (slim19 0x128b372921a6e08bf39ef0fd61041cb352c76c581ed009c4376d30e5e502219bbd86aaf5778be08c313cab50571961695006a279720a48959411d0d04a5275807eb0821436aa0376d20ebd0a3c17c11067652ca09e5c82cea8f903f584136eb86c17c10087c696407eb003d6667201fac00889cc7d26000e939ce33342484edccba001eefb4c3212d88eca3805fe87130b7a0258d5ca074eaf) Kq) (Window.joinL (k:=3336937) (buy nar0 (slim19 0x4274a538788101cae74ee33a500c16cbf41584c04eface3889b801ee2b44833a500b6d616c113700412c6a3044dc00389740d0e800c934bc422f6697c4cac200184de05d2c0f5028b04057c0679126a9680ce940697b8) Kq) (buy nar0 (slim19 0x7fabe950e704030ae8ab856a1810f97fc81ce080525ad060738200209e6e06b000fa29c33191e7eeb1d735001b8fd48e56b358f05c8057c068aac68563cd893c697b8) Kq))))))
theorem nwS8:Done 3 22 8 78500000000000000 (131995*22) 3479944 3:=
 ((nCt2.step (m:=186238) Kq ndr9 nA9I).done (by decide) Kq)
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA9L:Window 3 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,46159893240,14954,46083091972,0,0⟩:=
 (buy nar0 (slim19 0x824ac23ce6f423fa1ec2470a911f0f476c36ec00f26d74a1ac1c0763091f4d06be399566ee6564f1c0959253149f8da409b597f0b86a1bb550b9e3c338bc2365a20d1904fa802ba7e8c221a4e151fb05e0e70bca35b82d8663964edcc1602f6cf2605d8aa17d2b124eac520cee508cd34278798584398a1304ae7a2063c8922fbfd0f7da4461ed080764b22193e3aa38548100cd0fe1ac1c07a833290cac9c3a537a885fc2e1bb4bf942d1060d212d33151fb0634c7b389db982ecf9c34493aa160183f021cc50a50cc000f7da04d2805a870a9023fa916832b2610bf00121688307c9e56109db983a0640f0439881b1e8f0c1c2a40cc3e53e0b4410611cd4f0439882ebb46901688016d4b02805a20bac5bbb0a409e08aa21490aa3f1f006971129b439a085f5d87e807c0c8c9401b9aa893b8022d8970bdac7dfd62e18beb90) Kq)
theorem nA9M:Window 3 22 8 78500000000000000 1 2903890 3479944 132178 175230 ⟨10000,52458169888,16344,49372688074,1977629554,14954⟩:=
 (Window.joinL (k:=3050923) (buy nar0 (slim19 0x23fc986441530106bcfd31db16076da45e0d5c9c35350fb85f046178572ac2991e0a3d4b4c11d0d045fd578076c581d3a51302f8220be79caa11d0d04c2dae805f0401f1e22d017c105d3119760c576f73bc0589c9829b000e2cb0b20e2cf53d48e53801e68e6c40df83aac90865fe870702724c6cd5ca06f851) Kq) (Window.joinL (k:=3193930) (buy nar0 (slim19 0x89a6f2d8f96b83b6d22f06ae4e190ef7ec2c8a10a3d4b4c11d0d040283cc06ae4c17cf395423a1a088b01a008e860f33d932b3aa2c27ba002900bbc722ded12e0389c9d54f800ecab94da66d7e68251fb801e0e0b55c1a75eef19445cac6f264724c6cd5ca06f851) Kq) (Window.joinL (k:=3336937) (buy nar0 (slim19 0x3bb177e46bd9216c9589c2871707f7b1070d7b202705fe1835ec8174754e22e9859624c020940bd0f000c744b4f461e7fc6d77800016d65906206b05461d825584663bc67ae3cca37466c88) Kq) (buy nar0 (slim19 0x7d03e8e0e22302fae0ad854cd210a291861c446050dea6f0711180209b1f129000e51e2ed1c8f47ee55772801916b47fc480cf476d80558465fdf67ae3cd401066c88) Kq))))
theorem nwT0:Done 3 22 8 78500000000000000 (131995*22) 3479944 4:=
 (((begin_rate nds0 nA9L).step (m:=175230) Kq nds1 nA9M).done (by decide) Kq)
theorem nA9P:Window 3 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,52748309608,16094,49271003316,0,0⟩:=
 (Window.joinL (k:=3050923) (buy nar0 (slim19 0x4efc0ee88eb14253f65ba432641180f54e1f79f08317a080eb05c3d17e4886d1e21c54c494325cb0d10c8601715285fd108f0a7df82ba042984b8b013b554382193208d28d220eb0583e8f3da064b941b70429429f7e0beccece10c99052957aa064b902416efd0219301054de240864c0f94ef3baf98ea5a02088a6f65fb80128eade22c3fce1e00c26001e1196112df5e8ba64003dd46c800823cf0e2a147cc18) Kq) (Window.joinL (k:=3193930) (buy nar0 (slim19 0x13c1d7b123d520904117f90499c4144c1f8754521d3a3248341ec0cecf7c816cd705a152e909c5c42684ae8841266101bd6861a0f60693c85909c5c02a434df8341ec115d119c0d07a012651a930c4b2d0ca058abf08a1801509ffe2670f9f22221f80029da5fd5bf31e4bb6780649478477823cf0ea8a87cc18) Kq) (Window.joinL (k:=3336937) (buy nar0 (slim19 0x11c670a3203aa07abcd6b0dcffc33bbd0d45c154151fd90424d550842f63c0dcff830e84c9049aa8116fad78126aa005d4f91c307104362038a1d5fb100104bcb3adf510a06d4d6f001ee847d3e88382950e005b486d0d7724c6cdd0006f851) Kq) (buy nar0 (slim19 0x7eb98b58e40a83082f13c5583e1115b08c1c815055a51f90720500209cfd488000f135479111aa8ac6ff3e00198979b80423951d95c0558465fdf8146e4d5ca066c88) Kq))))
theorem nrZ7:BoxEight19.Tariff.Valid 22 5 ⟨17,3546,2669,1382,1021,0,0,16094,2127282548⟩:=
 ⟨nq5r,by decide,by decide,by decide⟩
theorem nA9Q:Window 3 22 8 78500000000000000 1 2903890 3479944 132178 162882 ⟨10000,53873485344,16344,49833320000,2127282548,16094⟩:=
 (buy nar0 (slim19 0x150e85a624db2b45d485b148092bca2002998931b0eca51e6008a1bacd980176511397df558cdda8578031be9bcd5559c11db3685fe88699a6b5b08dd230697b8) Kq)
theorem nwT2:Done 3 22 8 78500000000000000 (131995*22) 3479944 5:=
 (((begin_rate nrZ7 nA9P).step (m:=162882) Kq nds2 nA9Q).done (by decide) Kq)
theorem nl06:Window 3 22 8 78500000000000000 0 2903890 2979419 0 0 ⟨10000,49034870068,15279,48041402592,0,0⟩:=
 buy nar0 (slim19 0x14763630252e70a12e5a0924bac4f55cd1890010270a5fe246d251335076822d21897279a9111d804a53e964868fa248a332e4219a11f54d742075c08d2c71b0fef54455784187d1e4220c8dc43d60f10b6c5131e1968833aa2a0ec128405fe86c73ace1f916f7e38a840f798eb11bbd0879542590d92fc3b6e4c4c6a3b81d197fb833ef90e3e0d0b1960b06f7c07a0c64d03684568460ca21aa5a3a42f36e0d04b85817045865b68348b36a431a454a05758c18371ce02a7e30bce405c14a8005c099c38a08782cd1931c4de7615cfbb8625c580a9ba4a4124ba8527e02388da482810f15444760137232c0210cd096e65060fef5049203a487ac1c236952b03b04a112262d21c5420848b0fd0d92f8400728a867df01ee79624319340ee78380179b7072e97b40b36a037542ae054fc41a9ec2382821e0ccc731a12e2c0626510808da482f4155184219816b005801eb060ae436cc0e2a1053abe8a067df0283219a02f36c1354201c153f0094eed8809716047df98104219822c835f01c54010e44ff00bcda083d299a04b8b0409efed01c5401fdc0da0097140fce4198025c4004aa450d871bb7eda1f8a6359460011db46c215c722022425a0025fb5335cb0c844cea0066ec77269821700e2a147cc18) Kq
end Aster71.Contact.BoxSail19.Red19
end
section
namespace Aster71.Contact.BoxSail19.Red19
open Swell MarkMove18 Disc18
theorem nA9T:Window 3 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,49034870068,15279,48041402592,0,0⟩:=
 (Window.joinL (k:=2979419) nl06 (Window.joinL (k:=3050923) (buy nar0 (slim19 0x4ea2b78c8eb142517d7c24326411703e071f79f082abc7a8eb05c3cef64b46d1e21c473d6e325cb0d0d24a41715285fc716c8a7df82b9e39044b8b013b432e42193208d1c70c0eb0583e883b6864b941b6c3f4829f7e0bea7c8e10c9905283ca3064b90240cbd2821930104f314c0864c002138dc5a535a3aea088a63444200124de4760e9b78580a36200257de2173ac315d76e4066ec766d5821700e2a147b160) Kq) (Window.joinL (k:=3193930) (buy nar0 (slim19 0x13d5e10723d52090f193090499c41a65e44754521d70c1e0341ec0d0bdb8816cd705b3161589c5c4272b3cb841266107f9f8e1a0f606d111de09c5c02ca70628341ec12d127c40d07a0068b6e90d21fe952a058ac84f450015af5e00ca582e29fbaf9002a461d4ac87f16770680664c78c479ce9ccea8a87cc18) Kq) (Window.joinL (k:=3336937) (buy nar0 (slim19 0x105750e41d7d607102e0c0ca3742fc16e585441a13960ba221b3e07b96b3c0ca3702e89db784367c1135301810d9e005886b1e533cdb4d203894a31ec800bdce601eee43a8dbb8ff8015e94f40da5476036a0053886454f8146e4ca37466c88) Kq) (buy nar0 (slim19 0x7eb98b58e40a83082f13c5583e1115b08c1c815055a51f90720500209cfd488000f135479111aa8ac6ff3e00198979b80423951d95c0558465fdf8146e4d5ca066c88) Kq)))))
theorem nA9U:Window 3 22 8 78500000000000000 1 2903890 3479944 132178 171571 ⟨10000,54114968632,16346,50297945408,2019547662,15279⟩:=
 (buy nar0 (slim19 0x86c43d70f3ab83d8b2e586ec261bde86a231d770c7e86381626e0588d2d709b10026a9a34c4274a1097639e1bb0906fa89cc0b13702e071ca04274812c682a41626e07e029360589b250c07607a64590fea0013b3b1ac5d4b9ec60589286251800aef56c3a50a0cbb773b8801a8a79d80053199a6bcc59a86f5c48146e4c75e066c88) Kq)
theorem nwT4:Done 3 22 8 78500000000000000 (131995*22) 3479944 6:=
 (((begin_rate nds3 nA9T).step (m:=171571) Kq nds4 nA9U).done Dp Kq)
theorem nA9W:Window 3 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,54832013276,16317,50701306390,0,0⟩:=
 (Window.joinL (k:=3050923) (buy nar0 (slim19 0x4ee504048eb142534508243264117bb40f1f79f082f0a830eb05c3d0684f46d1e21c4d9546325cb0d0e4d481715285fcacb20a7df82ba042984b8b013b554382193208d28d220eb0583e8f3da064b941b70429429f7e0bec631410c99052957aa064b902416efd0219301054de240864c0d61b489d77db7e76a088a6c6eb980128d310d1099a2c85ebea001f434c5ca80ed58f4f8043546dfe3823cf0e2a147cc18) Kq) (Window.joinL (k:=3193930) (buy nar0 (slim19 0x13c1d2e623d520904117f90499c4144c1f8754521d3a3248341ec0cecf7c816cd705a152e909c5c42684ae8841266101bd6861a0f60693c85909c5c02a434df8341ec115d119c0d07a01188a1a5f9fbab862058abf04a5001509ffa68d41367fb13408029e23bed3b374d41bb0064b478509823cf0ea8a87cc18) Kq) (Window.joinL (k:=3336937) (buy nar0 (slim19 0x109ad78e1e204072a22bb8ce940304d1de85613013b60cd2226e007b31bff0ce9402d78907044dc0101f6e6011370000784a13b57b944fa0389732ded800c39d09e356ab630a500f80171eac724116bd345500558464eb967ae3cce94066c88) Kq) (buy nar0 (slim19 0x7dce5978e3c802ff2c49c556b010b30c701c790050b2286071e400209c279d0800e91f9d9b9cf292b60701001979c7a75bc71a6989c0558465fdf640fb8d58bc66c88) Kq))))
theorem nrZ8:BoxEight19.Tariff.Valid 22 7 ⟨15,1425,0,918,1891,1616,0,16317,2156748426⟩:=
 ⟨nq5s,by decide,by decide,by decide⟩
theorem nA9X:Window 3 22 8 78500000000000000 1 2903890 3479944 132178 160656 ⟨10000,54959810080,16344,50755480000,2156748426,16317⟩:=
 (buy nar0 ⟨⟨437838,234349,1758914,590750,6345,25,⟨4549080334654101408671,0,2384091658950001127530⟩⟩,⟨3972280148234942539642673,350828853,[(156232,182453741)]⟩⟩ Kq)
theorem nwT6:Done 3 22 8 78500000000000000 (131995*22) 3479944 7:=
 (((begin_rate nrZ8 nA9W).step (m:=160656) Kq nds5 nA9X).done Dp Kq)
theorem nA9Z:Window 3 22 8 78500000000000000 0 2903890 3479944 0 0 ⟨10000,56922579052,16585,51661981116,0,0⟩:=
 (Window.joinL (k:=3193930) (buy nar0 (slim19 0x23192c683e8b40d6c8b161774384bd20b307d168182daa981f45a1354370fbef77d4a12020adcc5a800185dccd27ba1e115a216d001f859a4825e7d1011700380c6ba239ce9ccea8a87cc18) Kq) (buy nar0 (slim19 0x5459b8c098a32292d351e4a7511416d2e8244c409cb90bd91af004c5dfe6489bee252ff0044302f121888ec2093388cc987a0fd2784467f0107adac2135caf63b90d101bfa7d1cda287ce9bfa0df5f03c7ab3746bf681d40b972341ec0e224cac1921186d2484c8c196c349cb85c5d12419547df42caca0c2dd0b31568085d903a48a3ce42cdc08104e2e21579d5be253a80a44069711af004e6459d08605c2558ca7c3f49e11c1fbfa1dc86086d26720df5f03fd72050683d81e29f2803065a0e38a51a1656506b0cf0b0a3ce032442be84a750179076a8218160b08efa00ee43052a9d510683d826bc9ee02cac8123582ac129d4089b00f8077210419d61502cac81fa1aa280ee400f78dbd403b90109fea1a39ce4b34b2148acb2a7480120fc8e7094659651bdf2001b975f02c4f4a6950c00377c6511a7973c0ea8a87226d) Kq))
theorem nwT8:Done 3 22 8 78500000000000000 (131995*22) 3479944 8:=
 ((begin_rate nds6 nA9Z).done Dp Kq)
theorem no4c:Low 2 22 8 78500000000000000 (131995*22) 3479944:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwS7
 · exact nwS9
 · exact nwT1
 · exact nwT3
 · exact nwT5
 · exact nwT7
theorem no4d:Low 3 22 8 78500000000000000 (131995*22) 3479944:=
 by
 apply pack Dp
 intro t hl hu
 change 3≤t at hl
 interval_cases t
 · exact nwS8
 · exact nwT0
 · exact nwT2
 · exact nwT4
 · exact nwT6
 · exact nwT8
theorem ngj2:naa5 22 8 78500:=
 by
 refine conclude (j:=3479944) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨5811,3318,5834,77,3498692,84453298926936⟩,⟨3181,1820,3197,42,3535806,7630439964332⟩,⟨1357,778,1349,17,3605203,253085250588⟩,⟨889,512,886,11,3725364,47324440082⟩,⟨1207,725,1223,15,4008770,183924792892⟩,⟨831,534,866,10,4683173,51752941496⟩,⟨812,562,856,9,5348580,60150434769⟩],by decide+kernel⟩
 exact⟨naked nBf9,fun _=>no4c,fun _=>no4d⟩
end Aster71.Contact.BoxSail19.Red19
end
end
