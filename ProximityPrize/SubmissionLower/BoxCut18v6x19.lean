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
namespace BoxSix19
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
section
open FluxSix18
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]{ν:Shape}
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
theorem top_split(hu:Raw.index H=6)
  (hν:ν 0=0)(hw:ord ν=6)(hf:fiber H ν≠0)(hmin:minOrder H ν.degree):
  (ν.degree=2→(toE H).degreeOf 3=2)∧(3≤ν.degree→(toE H).degreeOf 3≤1):=by
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq]
 have hv (x:Shape) (hx:x∈H.support):ord x≤6:=(Finset.le_sup (f:=ord) hx).trans hu.le
 constructor
 · intro ht
   have h₀:ν 3=2:=by rw[deg_eq] at ht;rw[ord_eq] at hw;omega
   have hn:=Polynomial.leadingCoeff_ne_zero.mpr hf
   rw[←Polynomial.coeff_natDegree,fiber_coeff] at hn
   apply le_antisymm
   · exact degreeOf_le_iff.mpr fun x hx=>by have ho:=hv x hx;rw[ord_eq] at ho;omega
   by_contra! he
   have hl:=degreeOf_le_iff.mp (show H.degreeOf 3≤1 by omega) _ (mem_support_iff.mpr hn)
   simp[Finsupp.single_apply,h₀] at hl
 intro hn
 refine degreeOf_le_iff.mpr fun x hx=> ?_
 have ho:=hv x hx
 by_contra! he
 have htop:ord x=6:=by rw[ord_eq] at ho ⊢;omega
 have hs:=hmin x hx htop
 simp only[Harvest.size,Harvest.pos] at hs
 rw[ord_eq] at ho
 omega
end
theorem pack(hu:u=6)
  (hp:∀n,(if d=0 then 3≤n∧n≤6 else n=2)→Done d b u W i j n):
  Low d b u W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hy hd hm hs ht hi hj
 subst u
 obtain⟨ν,hν,hord,hF,hn,hn',hmin,hh⟩:=
  basis (E:=E) ha.prime.ne_zero hy (by decide) (by decide) hm
 subst b
 obtain⟨hc,hc'⟩:=top_split (E:=E) hy hν hord hF hmin
 have hk:if d=0 then 3≤ν.degree∧ν.degree≤6 else ν.degree=2:=by
  by_cases h0:d=0
  · rw[if_pos h0] at hd ⊢
    omega
  rw[if_neg h0] at hd ⊢
  omega
 exact hp ν.degree hk k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (altitude_degree _ ha.prime.ne_zero) (fun _ hv hc=>Tariff.apply_cost hh ht hv hc)
end BoxSix19
end Aster71.Contact
end
end
section
set_option autoImplicit false
section
/-!
The lower bound simultaneously records the contact cost and the agreement
on a failed line. Interpolating these two prices together keeps their
dependence on that line. The endpoint tests use MoveCheck18.
-/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.BoxSix19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
open Scalar7109.Discs DiscMark18 BoxOrder19
namespace Blend
variable{b u W d i j n a r p o f g w c L h t m s x y:ℕ}
 {v v':BoxSix19.Tariff}
def add(x y:ℕ)(v v':BoxSix19.Tariff):BoxSix19.Tariff:=
 ⟨v.dim,x*v.a+y*v'.a,x*v.r+y*v'.r,x*v.p+y*v'.p,x*v.o+y*v'.o,
  x*v.f+y*v'.f,x*v.g+y*v'.g,x*v.w+y*v'.w,x*v.c+y*v'.c⟩
theorem add_net(x y:ℕ)(hv:v.Valid b n)(hv':v'.Valid b n)(he:v.dim=v'.dim):
  let G:=add x y v v'
  Hexa18.Net 132178 G.dim G.a G.r G.p G.o G.f G.g G.w G.c:=by
 dsimp only[add]
 refine⟨hv.net.char,?_,?_⟩
 · have h₀:=Nat.add_le_add (Nat.mul_le_mul_left x hv.net.constant)
    (Nat.mul_le_mul_left y hv'.net.constant)
   convert h₀ using 1
   ring
 intro d hd hd'
 obtain⟨u₁,t₁,w₁,z₁,hz₁,h₁,g₁,a₁⟩:=hv.net.rate d hd hd'
 obtain⟨u₂,t₂,w₂,z₂,hz₂,h₂,g₂,a₂⟩:=hv'.net.rate d hd (by rwa[←he])
 let P:=x*z₂
 let Q:=y*z₁
 refine⟨P*u₁+Q*u₂,P*t₁+Q*t₂,P*w₁+Q*w₂,z₁*z₂,mul_pos hz₁ hz₂,?_,?_,?_⟩
 · have h₀:=Nat.add_le_add (Nat.mul_le_mul_left P h₁) (Nat.mul_le_mul_left Q h₂)
   convert h₀ using 1<;>dsimp[P,Q]<;>ring
 · have h₀:=Nat.add_le_add (Nat.mul_le_mul_left P g₁) (Nat.mul_le_mul_left Q g₂)
   convert h₀ using 1<;>dsimp[P,Q]<;>ring
 intro e he j hj h₄ h₅ k hk l hl s hs t ht
 have h₀:=Nat.add_le_add
  (Nat.mul_le_mul_left P (a₁ e he j hj h₄ h₅ k hk l hl s hs t ht))
  (Nat.mul_le_mul_left Q (a₂ e he j hj h₄ h₅ k hk l hl s hs t ht))
 convert h₀ using 1<;>dsimp[P,Q]<;>ring
structure Between(x y:ℕ) (z z₀ z₁:Rule):Prop where
 den:(x+y)*z.den=x*z₀.den+y*z₁.den
 fix:(x+y)*z.fix=x*z₀.fix+y*z₁.fix
 slope:(x+y)*z.slope=x*z₀.slope+y*z₁.slope
 cash:(x+y)*z.cash=x*z₀.cash+y*z₁.cash
 left:(x+y)*z.base=x*z₀.base+y*z₁.base
 right:(x+y)*z.rise=x*z₀.rise+y*z₁.rise
variable{z z₀ z₁:Rule}{E:DeckRow}
private theorem combine_lt{a a' b b':ℕ}(h:0<x+y)(ha:a<b)(hb:a'<b'):
  x*a+y*a'<x*b+y*b':=by
 by_cases hx:x=0
 · simp only[hx,zero_mul,zero_add] at *
   exact Nat.mul_lt_mul_of_pos_left hb h
 exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ha (by omega))
  (Nat.mul_le_mul_left _ hb.le)
theorem check_corner(hxy:0<x+y)(hz:Between x y z z₀ z₁)
  (h₀:E.checkCorner b u L h n c z₀=true)(h₁:E.checkCorner b u L h n c z₁=true):
  E.checkCorner b u L h n c z=true:=by
 simp only[DeckRow.checkCorner,decide_eq_true_eq] at h₀ h₁ ⊢
 rw[←Nat.mul_lt_mul_left hxy]
 have h₂:=combine_lt hxy h₀ h₁
 have hh₀ (A B C D:ℕ):
   (x+y)*(z.den*A+B*(z.cash+z.slope*C)+D*(z.rise*132178)) =
    x*(z₀.den*A+B*(z₀.cash+z₀.slope*C)+D*(z₀.rise*132178))+
    y*(z₁.den*A+B*(z₁.cash+z₁.slope*C)+D*(z₁.rise*132178)):=by
  calc
   _=(x+y)*z.den*A+B*((x+y)*z.cash+(x+y)*z.slope*C)+D*((x+y)*z.rise*132178):=by ring
   _=_:=by rw[hz.den,hz.cash,hz.slope,hz.right];ring
 have hh₁ (A B C D:ℕ):
   (x+y)*(z.den*A+B*(z.fix+z.slope*C)+D*(z.base+z.rise*n)) =
    x*(z₀.den*A+B*(z₀.fix+z₀.slope*C)+D*(z₀.base+z₀.rise*n))+
    y*(z₁.den*A+B*(z₁.fix+z₁.slope*C)+D*(z₁.base+z₁.rise*n)):=by
  calc
   _=(x+y)*z.den*A+B*((x+y)*z.fix+(x+y)*z.slope*C)+D*((x+y)*z.base+(x+y)*z.rise*n):=by ring
   _=_:=by rw[hz.den,hz.fix,hz.slope,hz.left,hz.right];ring
 rw[hh₀,hh₁]
 exact h₂
theorem check_blend{l k:ℕ}(hxy:0<x+y)(hz:Between x y z z₀ z₁)
  (h₀:E.check b u i j l k r c z₀=true)(h₁:E.check b u i j l k r c z₁=true):
  E.check b u i j l k r c z=true:=by
 simp only[DeckRow.check,Bool.and_eq_true,decide_eq_true_eq] at h₀ h₁ ⊢
 obtain⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hz₀,hi,hj,hk⟩,ha⟩,hb⟩,hc⟩,he⟩,hg₀⟩,hg₁⟩,hg₂⟩,hg₃⟩:=h₀
 obtain⟨⟨⟨⟨⟨⟨⟨⟨⟨_,hz₁,_⟩,ha'⟩,hb'⟩,hc'⟩,he'⟩,hg₀'⟩,hg₁'⟩,hg₂'⟩,hg₃'⟩:=h₁
 have hpos:0<z.den:=by
  have ha:=combine_lt hxy hz₀ hz₁
  rw[←hz.den,mul_zero,mul_zero,zero_add] at ha
  exact Nat.pos_of_mul_pos_left ha
 refine⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hpos,hi,hj,hk⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
 · exact check_corner hxy hz ha ha'
 · exact check_corner hxy hz hb hb'
 · exact check_corner hxy hz hc hc'
 · exact check_corner hxy hz he he'
 · exact check_corner hxy hz hg₀ hg₀'
 · exact check_corner hxy hz hg₁ hg₁'
 · exact check_corner hxy hz hg₂ hg₂'
 exact check_corner hxy hz hg₃ hg₃'
end Blend
end Aster71.Contact.BoxSix19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.BoxSix19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
open Scalar7109.Discs DiscMark18 BoxOrder19
namespace Blend

variable {b u W d i j n a r p o f g w c L h t m s x y : ℕ}
  {v v' : BoxSix19.Tariff} {z z₀ z₁ : Rule} {row : Lane18}

def Twin (d b u N r i j m n : ℕ) (z₀ z₁ : Rule) : Prop :=
  ∀ (x y : ℕ) (z : Rule), 0<x+y → Between x y z z₀ z₁ → Window d b u N r i j m n z

theorem purchase {N m₀ : ℕ} (h : InfoSix19 d b u N m₀ p row) (pack : Bundle)
    (h₀ : check d b u r i j m n p row z₀ pack=true)
    (h₁ : pack.v.check b u i j m n r pack.o.cap z₁=true) :
    Twin d b u N r i j m n z₀ z₁ := by
  intro l k z hxy hz
  apply buy h pack
  unfold check at h₀ ⊢
  split <;> simp only [*,if_pos,if_neg,if_false,if_true,stamped19_eq,Bundle.check,nEH4,Bool.and_eq_true] at h₀ ⊢
  · exact ⟨h₀.1,check_blend hxy hz h₀.2 h₁⟩
  exact ⟨h₀.1,check_blend hxy hz h₀.2 h₁⟩

theorem Twin.joinL (h₀ : Twin d b u W r i t m n z₀ z₁)
    (h₁ : Twin d b u W r (t+1) j m n z₀ z₁) :
    Twin d b u W r i j m n z₀ z₁ := fun x y z hp hh =>
  Window.joinL (h₀ x y z hp hh) (h₁ x y z hp hh)

theorem Twin.joinN (h₀ : Twin d b u W r i j m t z₀ z₁)
    (h₁ : Twin d b u W r i j (t+1) n z₀ z₁) :
    Twin d b u W r i j m n z₀ z₁ := fun x y z hp hh =>
  Window.joinN (h₀ x y z hp hh) (h₁ x y z hp hh)

def price (b : ℕ) (P Q : BoxSix19.Tariff) : Rule :=
  ⟨40960000,(P.base b 6 2).h,(P.base b 6 2).f,(P.base b 6 2).g,Q.c,Q.w⟩

def step (b x y : ℕ) (v v' : BoxSix19.Tariff) : Rule :=
  price b (add x (y+1) v v') (add (x+1) y v v')

theorem step_between (he : x+y=4095) :
    Between x y (step b x y v v') (step b 4095 0 v v') (step b 0 4095 v v') := by
  rw [←he]
  constructor <;>
    simp only [step,price,add,BoxSix19.Tariff.base,bar,twoBar,BoxOrder19.norm,
      show ¬(6:ℕ)=5 by decide,show ¬(6:ℕ)=7 by decide,if_false,if_true] <;>
    ring

structure Full (b : ℕ) (v : BoxSix19.Tariff) : Prop where
  net : Hexa18.Net 132178 v.dim v.a v.r v.p v.o v.f v.g v.w v.c
  fits : b≤v.dim+2
  size : norm v.a v.r v.p v.o v.f v.g=40960000
  height : v.w*132178≤v.c

theorem full_add (hv : v.Valid b 2) (hv' : v'.Valid b 2)
    (he : v.dim=v'.dim) (hxy : x+y=4096) : Full b (add x y v v') := by
  refine ⟨add_net x y hv hv' he,hv.fits,?_,?_⟩
  · calc
      _ = x*norm v.a v.r v.p v.o v.f v.g + y*norm v'.a v'.r v'.p v'.o v'.f v'.g := by
        dsimp only [add,BoxOrder19.norm]
        ring
      _ = 40960000 := by rw [hv.scale,hv'.scale,←add_mul,hxy]
  dsimp only [add]
  rw [add_mul,mul_assoc,mul_assoc y]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hv.height) (Nat.mul_le_mul_left _ hv'.height)

variable {k : Type} [Field k] [CharP k 2130706433] {ρ : K →+* k} {fam : Family}
  {H : Form k} {P : Scalar7109.Discs.Biv k}
def Cap (ρ : K →+* k) (fam : Family) (P : Scalar7109.Discs.Biv k) (v : BoxSix19.Tariff) : Prop :=
  LineCap (grid ρ) (word ρ fam) 132178 0 40960000 v.w v.c P

theorem cap_left :
    Cap ρ fam P (add 4096 0 v v') ↔ v.Cap ρ fam P := by
  simp only [Cap,BoxSix19.Tariff.Cap,LineCap,add,zero_mul,add_zero]
  have hQ (T : Scalar7109.Discs.Biv k) :
      Disc18.dues (grid ρ) (word ρ fam) 0 40960000 T =
        4096*Disc18.dues (grid ρ) (word ρ fam) 0 10000 T := by
    simp only [Disc18.dues,zero_mul,zero_add,mul_sum,←mul_assoc,show (4096:ℕ)*10000=40960000 by decide]
  simp only [hQ,mul_assoc 4096,←mul_add,Nat.mul_le_mul_left_iff (by decide : 0<4096)]

theorem cap_right :
    Cap ρ fam P (add 0 4096 v v') ↔ v'.Cap ρ fam P := by
  have h := cap_left (ρ:=ρ) (fam:=fam) (P:=P) (v:=v') (v':=v)
  simpa only [Cap,add,zero_mul,zero_add,add_zero] using h

end Blend
end Aster71.Contact.BoxSix19
end
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.BoxSix19
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise
open Scalar7109.Discs DiscMark18 BoxOrder19
namespace Blend
variable{b u W d i j n a r p o f g w c L h t m s x y:ℕ}
 {v v':BoxSix19.Tariff}{z z₀ z₁:Rule}{row:Lane18}
variable{k:Type} [Field k][CharP k 2130706433]{ρ:K →+* k}{fam:Family}
 {H:Form k}{P:Scalar7109.Discs.Biv k}
def Price(b L h s:ℕ)(v:BoxSix19.Tariff):Prop:=
 40960000*s+((v.base b 6 2).h+(v.base b 6 2).f*(h*b)) ≤
  (v.base b 6 2).g+(v.base b 6 2).f*(L+1107*b)
theorem apply_price{ν:Shape}{μ:I→ℕ}(hcost:Handles ρ fam H μ 6 ν)
  (hh:h≤1107)(he:ν.degree=2)(hv:Full H.totalDegree v)
  (hc:Cap ρ fam (fiber H ν) v):
  Price H.totalDegree (altitude (131071+h) H) h (∑i,μ i) v:=by
 have hline:Hexa18.Line (grid ρ) (word ρ fam) 132178 v.a v.r v.p v.o v.f v.g v.w v.c
   (fiber H ν):=by
  unfold Hexa18.Line
  change LineCap _ _ _ 0 (BoxOrder19.norm _ _ _ _ _ _) _ _ _
  rw[hv.size]
  exact hc
 have hu:(v.base H.totalDegree 6 ν.degree).Pays (altitude 132178 H) (∑i,μ i):=
  hcost hv.net (by rw[he];exact hv.fits) hline hv.height
 unfold AffineBar.Pays at hu
 rw[he,show(v.base H.totalDegree 6 2).c=40960000 from hv.size] at hu
 have hd:=Nat.mul_le_mul_left (v.base H.totalDegree 6 2).f (pole_gap H hh)
 rw[Nat.mul_add,Nat.mul_add] at hd
 unfold Price
 rw[Nat.mul_add _ (altitude _ _)]
 omega
def Run(d b W i j:ℕ)(v:BoxSix19.Tariff):Prop:=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:Scalar7109.Discs.Biv k)(L h s:ℕ),Fits fam 132178 →
  924≤h→h≤1107→i≤L→ L≤j→(131071+h)*b≤L →
  Desk ρ fam P b 6 2 L h s →
  (∀G:BoxSix19.Tariff,Full b G→ Cap ρ fam P G→ Price b L h s G) →
  v.Cap ρ fam P→ Stock ρ fam d b 6 W L h s
theorem launch(h:Start d b 6 W i j 2 v):Run d b W i j v:=
 fun k _ _ ρ fam P L h₀ s fit hf hh hi hj hd hq _ hc=>
  h k ρ fam P L h₀ s fit hf hh hi hj hd hq hc
private theorem cross(C:ℕ→ Prop)(h₀:¬C 0)(hk:C t):
  ∃y,y<t∧ ¬ C y∧C (y+1):=by
 induction t with
 | zero=>contradiction
 | succ t ih=>
  by_cases h:C t
  · obtain⟨y,h₁,h₂,h₃⟩:=ih h
    exact⟨y,by omega,h₂,h₃⟩
  exact⟨t,by omega,h,hk⟩
private theorem limit(hxy:x+y=4096)
  (h₀:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (h₁:10000*262144+v'.w*132178≤v'.c+v'.w*(m+1)):
  40960000*262144+(add x y v v').w*132178≤
   (add x y v v').c+(add x y v v').w*(m+1):=by
 dsimp only[add]
 have hh:=Nat.add_le_add (Nat.mul_le_mul_left x h₀) (Nat.mul_le_mul_left y h₁)
 have hr:=congrArg (· * (10000*262144)) hxy
 ring_nf at hh hr ⊢
 omega
theorem Run.extend(hprev:Run d b W i j v)
  (hv:v.Valid b 2)(hv':v'.Valid b 2)(he:v.dim=v'.dim)
  (h₀:10000*262144+v.w*132178≤v.c+v.w*(m+1))
  (h₁:10000*262144+v'.w*132178≤v'.c+v'.w*(m+1))
  (hw:Twin d b 6 W 1 i j 132178 m (step b 4095 0 v v') (step b 0 4095 v v')):
  Run d b W i j v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hfull hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hfull hcap
 let C:=fun r=>Cap ρ fam P (add (4096-r) r v v')
 have hC₀:¬C 0:=fun hx=>hcap (cap_left.mp hx)
 have hC₁:C 4096:=cap_right.mpr hc
 obtain⟨y,hy,hnot,hok⟩:=cross C hC₀ hC₁
 let x:=4095-y
 have heq:x+y=4095:=by dsimp[x];omega
 have hnot':¬Cap ρ fam P (add (x+1) y v v'):=by
  rwa[show x+1=4096-y by omega]
 have hok':Cap ρ fam P (add x (y+1) v v'):=by
  rwa[show x=4096-(y+1) by omega]
 have hs:=hfull _ (full_add hv hv' he (show x+(y+1)=4096 by omega)) hok'
 obtain⟨Q,hQ,hg,hr⟩:=marked_fail hnot'
 rw[Nat.zero_add] at hr
 have ho:132178≤height 132178 Q:=by
  simpa only[hg,mul_one] using height_floor hQ.ne_zero 132178
 have hu:=agree_total_le IRSProfile.card_index hQ hg (grid ρ) (word ρ fam)
 have hn:height 132178 Q≤m:=by
  by_contra! h
  have hb:=limit (show x+1+y=4096 by omega) h₀ h₁
  have ht:=Nat.mul_le_mul_left (add (x+1) y v v').w (show m+1≤height 132178 Q from h)
  omega
 have hz:=hw x y _ (by omega) (step_between heq)
 exact⟨1,_,_,agree_le hQ hg _ _,linear_mark hQ hg fit ρ,
  hz _ _ _ _ _ hf hh hi hj ho hn hd ⟨hs,(Nat.add_comm ..).le.trans hr.le⟩⟩
theorem Run.finish(hprev:Run d b W i j v)(hd₀:d≠0)
  (hw:10000≤v.w)(hc:10000*(262144-178286+132178)≤v.c):
  Low d b 6 W i j:=by
 intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hy hd hm hs ht hi hj
 obtain⟨ν,hν,hord,hF,hn,hn',hmin,hh⟩:=
  basis (E:=E) ha.prime.ne_zero hy (by decide) (by decide) hm
 subst b
 obtain⟨hc',hc''⟩:=top_split (E:=E) hy hν hord hF hmin
 rw[if_neg hd₀] at hd
 have hk:ν.degree=2:=by omega
 have hm₀:Desk ρ fam (fiber H ν) H.totalDegree 6 2
   (altitude (131071+h) H) h (∑i,μ i):=by
  rw (occs:= .pos [1]) [←hk]
  exact fun _ hv hcap=>BoxSix19.Tariff.apply_cost hh ht hv hcap
 exact hprev k ρ fam (fiber H ν) _ _ _ fit hs ht hi hj
  (altitude_degree _ ha.prime.ne_zero) hm₀ (fun _ hv hcap=>apply_price hh ht hk hv hcap)
  ((BoxTiny19.fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index
   (by rwa[zero_add]) (by rwa[zero_add]) _)
end Blend
end Aster71.Contact.BoxSix19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nqO8:Hexa18.Net 132178 7 1877 4166 0 0 1319 0 15486 2160360000:=Hexa18.naa4 0x4001e610000004e202c01304f8419038b500c004c69416bc0fbe00c003d6f83e3011a30040010f48208c0527004000ab68000011a3 Kq
theorem nqO9:Hexa18.Net 132178 6 0 4999 0 0 1667 0 16667 2266534466:=Hexa18.naa4 0x2801046780000411b004001869408ac068300c003f78c3410138900800208d04e1c0d06004000d05000000d06 Kq
theorem nqP2:Hexa18.Net 132178 5 0 6814 1593 0 0 0 18407 2433011502:=Hexa18.naa4 0x14008635c587c1f1d004001dba831c8000000400106b8353c063900400106b800000639 Kq
theorem nqP3:Hexa18.Net 132178 4 0 5473 0 0 1509 0 16982 2244646796:=Hexa18.naa4 0xc0041c943df011af00800212b055840bca004000da3000000bca Kq
theorem nqP4:Hexa18.Net 132178 8 4704 5296 0 0 0 0 15296 2145698770:=Hexa18.naa4 0x1400bd1400b9011cc004001de00000004e202c012be803740397000c00494600de0113800c003c5403a4012600140059a00aec01010004000a58000001260 Kq
theorem nqP5:Hexa18.Net 132178 8 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x1400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nqP6:Hexa18.Net 132178 8 5157 4843 0 0 0 0 15959 2109428702:=Hexa18.naa4 0x40022d98000003e8004001cfd8000004e20580209e8008a487da00c0043e640000138800c0039ac830d014250140056f889270155f0040009c4000001388 Kq
theorem nqP7:Hexa18.Net 132178 8 4502 5498 0 0 0 0 16344 2160360000:=Hexa18.naa4 0x1400c62701374109d004001e450000004e202c011b2902e783f4200c004ca0817580fa402400b8890bb6034c2014005acf0bb600db2004000abd000001196 Kq
theorem nqP8:Hexa18.Net 132178 8 8000 2000 0 0 0 0 12000 1972716000:=Hexa18.naa4 0x1c00f230000001770004001e460000003e8004001a2c0000004b00040015f90000005dc0040011940000007d0004000ea60000009c40040009c4000001388 Kq
theorem nqP9:Hexa18.Net 132178 8 7589 2411 0 0 0 0 12411 1992020436:=Hexa18.naa4 0x8004438c000006ed004001eacc000003e802801014dc0000307b02000adc640000307b03800f8808201c6bc5004000ea60000009c40040009c4000001388 Kq
theorem nqP0:Hexa18.Net 132178 8 6681 3319 0 0 0 0 13319 2034668677:=Hexa18.naa4 0x3801d4d580000340700c005824800000cf7004001a6f4000004e202000a95740000340703800fdd28670c6839014004e0a83330273b0040009c4000001388 Kq
theorem nqP1:Hexa18.Net 132178 8 5554 4446 0 0 0 0 14446 2087603223:=Hexa18.naa4 0x40022130000003e801800afc8000001c37004001974000cc058600c0042bc80000138801c00823685f8c31e90140054a5079a01a060040009c4000001388 Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem na6X:InfoSix19 0 10 6 42000000000000000 42000000000000000 41972795821 ⟨6,9,4,1,1,88203⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,113,1899378,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAK1:Window 0 10 6 42000000000000000 0 1319950 2386160 0 0 ⟨10000,24782664600,15486,22986840000,0,0⟩:=
 (buy na6X (slim19 0x3661bf3058c88c60ee9e36243a0ee7a008cc589c9804fe88cf15cfa0b901f535003dfe2e921fa1090d49c00afc83d998f3171631fcafc80) Kq)
theorem nra6:BoxSix19.Tariff.Valid 10 3 ⟨7,1877,4166,0,0,1319,0,15486,2160360000⟩:=
 ⟨nqO8,by decide,by decide,by decide⟩
theorem nwa8:Done 0 10 6 42000000000000000 (131995*10) 2386160 3:=
 ((begin_rate nra6 nAK1).done Dp Kq)
theorem nAK2:Window 0 10 6 42000000000000000 0 1319950 2386160 0 0 ⟨10000,27709457020,16667,24084966796,0,0⟩:=
 (Window.joinL (k:=1853970) (buy na6X (slim19 0x200f434c3323c1929069bd5774fcc3200877140d8000a322c98db66b00363cc380091126ff47f69b05a1800998550f38ec9bccc8cc71868) Kq) (Window.joinL (k:=2120065) (buy na6X (slim19 0x246359203d79a2b44efa2d6efc6a41a0088b152aa801266a5bf3af916821d441801066436015c8f01f5b0012745f38dacfb90f5e487cc18) Kq) (Window.joinL (k:=2253113) (buy na6X (slim19 0x1e4071ce367bf0b725c4a146e783e28ad886cf7c11a88a281b3de2ee4b079f498117e02020967279c801055d4ec4cbde49497c5f00171dbcd84ddb5e0e5680293864066bcd64d106987cc18) Kq) (Window.joinL (k:=2319637) (buy na6X (slim19 0x48ab8e2882f8a22eb782a3eddc10c096551e1f98805b9438e68283d5943d06e0421d425b46346370dec11a318e27069b7c930bc99432079344590f81799aae229e930b17c7bd13a54853162d6892b0026b732c4441ae11f1be541f6ee0844005a0e68283c79849868c6c1b69fd002f2640c4be4d014f4905808fa1092b00270101803eddc11194e241a31a076d031a0a7a40336075603edd8166ac74814f480a20b424053d2310e7cdfa73cf86a5a0c89700869800d5eae912979506989ab200166a5249dbc800733e40220862c66b6a485106987cc18) Kq) (buy na6X (slim19 0x56d104489db9016d797f0276e40008b3272733fad3da01080ed27d800a47fe9070cd04969e5d0801656c76abbf2e5a93b007d18663b89dfb08ec93466c88) Kq)))))
theorem nra7:BoxSix19.Tariff.Valid 10 4 ⟨6,0,4999,0,0,1667,0,16667,2266534466⟩:=
 ⟨nqO9,by decide,by decide,by decide⟩
theorem nwa9:Done 0 10 6 42000000000000000 (131995*10) 2386160 4:=
 ((begin_rate nra7 nAK2).done Dp Kq)
theorem nAK3:Window 0 10 6 42000000000000000 0 1319950 2386160 0 0 ⟨10000,33562978284,18407,25272257510,0,0⟩:=
 (buy na6X (slim19 0x2adb61a84a6fc432e84c229d23f1a32008a6184bf001f45e6a0e558dee9d9c3f8017aa42415cbb255f318016bc6090b9ce9cd29bd07cc18) Kq)
theorem nra8:BoxSix19.Tariff.Valid 10 5 ⟨5,0,6814,1593,0,0,0,18407,2433011502⟩:=
 ⟨nqP2,by decide,by decide,by decide⟩
theorem nwb0:Done 0 10 6 42000000000000000 (131995*10) 2386160 5:=
 ((begin_rate nra8 nAK3).done Dp Kq)
theorem nAK4:Window 0 10 6 42000000000000000 0 1319950 2386160 0 0 ⟨10000,30558776184,16982,24707227184,0,0⟩:=
 (buy na6X (slim19 0x42c2ff406c48d403b8e6d288c6df2ea008fa0d995808ee5efde6f9eb993144b200549398917b90def95b0009d8839b58f3171b1210afc80) Kq)
theorem nra9:BoxSix19.Tariff.Valid 10 6 ⟨4,0,5473,0,0,1509,0,16982,2244646796⟩:=
 ⟨nqP3,by decide,by decide,by decide⟩
theorem nwb1:Done 0 10 6 42000000000000000 (131995*10) 2386160 6:=
 ((begin_rate nra9 nAK4).done Dp Kq)
theorem na6W:InfoSix19 2 10 6 42000000000000000 42000000000000000 41972795821 ⟨6,18,7,2,2,88214⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,129,2170718,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAJ9:Window 2 10 6 42000000000000000 0 1319950 2386160 0 0 ⟨10000,22994576128,15296,22408470160,0,0⟩:=
 (Window.joinL (k:=1853970) (buy na6W (slim19 0x3b1bd6988f124157113f023c4a1c0484fdde78abc4d20104d37f910008f458c87867a8ad65c8d800dd5cda118b41dd5d0c01cb8608037973c0d69b07cc18) Kq) (Window.joinL (k:=1987018) (buy na6W (slim19 0x7fe44bd183c8838a5ec58a631418b65890453f60a94d8fa1bb2f046ecaac0a63181d1a9b903765c0c008be40dd961e9c808ca60dc2569a038474a5690006feedc32f128285b0c51000eb3a778ddeec45b33c01d5860f284bef78dd9747cc18) Kq) (Window.joinL (k:=2053542) (buy na6W (slim19 0x88b4dfa1a46e83f4b7d78bf1ac1d21592855ff60d507e7e2638906099e0e10b8c82b68b2e072a9c134f3e542fc6a087fb5da131c503b5281f072a9819deeba02638c0bc100f4098e220164bcd707fbf86e2058496decf80077a2e9a40ee098e40f77801023dbaaa5a13a408c00213c61d59547fd0e55387cc18) Kq) (Window.joinL (k:=2120065) (buy na6W (slim19 0x2478195c71f8e11a0e5a636b4d088300481a36a841ad7288c89741fa206045fbca0f36f62a2d96b074eaa0d15a79838109120a41ec1ad6e3884d8020cd3654c24789061e0a351118882e9693787fa6416207d643b43e0a7c30a61b5a704f4e22e0c897825657c485b2d4119748b42907a0841578a123c503ddca7007fa681cefa0b036b4c0d893bc816cb60658ddfe091e30309cd4c036b4817b94cb8123c40bb224c0048f222e621103128111f4a0c84b5d7860007e75f6f6754764c514df001132b9ee781e62b1e540225c623de547fd0ed0fc7cc18) Kq) (Window.joinL (k:=2186589) (buy na6W (slim19 0x95337ef1d13e844fcc168d379c1fb2b5845f29e0e7587a42a4b9068a3b9a1281082ede2f987ee2c14c1ee0c34de60914eaa81525d03edc24907ee281b4ab8582a4bc0cc588140a92e2a122613db4b97abc2058503b3ad800a386b80c622ed90e197d00158d327acecd8a2743c02648664da5bd758fdc5080f6c) Kq) (Window.joinL (k:=2253113) (buy na6W (slim19 0x111e69323535f06cd85d513f43828b11ef86a6bc0ed155641a9ae2d1ed2db35ef2319fa02052a8dfc800c664ee9ac502782d54778018794329fb77942663002d1867e646160710a0d880f6c) Kq) (buy na6W (slim19 0xa38de121ff9c84813f848db4341f396d885b5be0d3c330e248b3057543070db43822e86690491640dca897c1245a4345c8bf3927a5962a0385b85601801032df400b34098be0b93001c931ca3bdef3465250022206948f4f236d2459885505) Kq)))))))
theorem nra5:BoxSix19.Tariff.Valid 10 2 ⟨8,4704,5296,0,0,0,0,15296,2145698770⟩:=
 ⟨nqP4,by decide,by decide,by decide⟩
theorem nAK0:Window 2 10 6 42000000000000000 1 1319950 2386160 132178 163280 ⟨10000,23345329048,15486,22525967400,2145698770,15296⟩:=
 (buy na6W (slim19 0x9d2bc8819c8f69b1478a86caaea7de0b6b1f38833a7333960083e5b1b40006610c337d6db5da46402001b39eb16fd7b0b051d2a53fc7d2b18c54dcce4786f928) Kq)
theorem ndl7:BoxSix19.Tariff.Valid 10 2 ⟨8,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nqP5,by decide,by decide,by decide⟩
theorem nwa7:Done 2 10 6 42000000000000000 (131995*10) 2386160 2:=
 (((begin_rate nra5 nAJ9).step (m:=163280) Kq ndl7 nAK0).done Dp Kq)
theorem na2B:InfoSix19 3 10 6 42000000000000000 41994539664016632 41967335485 ⟨6,16,3,1,2,88306⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,266,4502229,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nz8n:Window 3 10 6 42000000000000000 0 1319950 1496780 0 0 ⟨10000,23633413804,15959,22118309616,0,0⟩:=
 (buy na2B (slim19 0x49a34eb8787c014cd49381e1f010b15fba9198010af20106a0641c8006541bc42d3a7138de4618007d76f569a27e68621801374561788ec9bcb4ba071868) Kq)
theorem na67:BoxSix19.Tariff.Valid 10 2 ⟨8,5157,4843,0,0,0,0,15959,2109428702⟩:=
 ⟨nqP6,by decide,by decide,by decide⟩
theorem nz8o:Blend.Twin 3 10 6 42000000000000000 1 1319950 1496780 132178 164260 ⟨40960000,96802462941184,65368064,90596596187136,8640219963392,65368064⟩ ⟨40960000,96802462941184,65368064,90596596187136,8640219963392,65368064⟩:=
 (Blend.purchase na2B (slim19 0xae568f41304c21e2cfa99d36cdb86c006e43f7a9ed36d66e008539a1be800351a06ef735ed0f76c020009ac121475f448c842da6ae066a8c9e0dcc982605cc60) Kq Kq)
theorem nz8p:Blend.Twin 3 10 6 42000000000000000 1 1319950 1496780 132178 164260 ⟨40960000,96802462941184,65368064,90596596187136,8640219963392,65368064⟩ ⟨40960000,96802462941184,65368064,90596596187136,8640219963392,65368064⟩:=
 (Blend.purchase na2B (slim19 0xae568f41304c21e2cfa99d36cdb86c006e43f7a9ed36d66e008539a1be800351a06ef735ed0f76c020009ac121475f448c842da6ae066a8c9e0dcc982605cc60) Kq Kq)
theorem nz8q:Blend.Twin 3 10 6 42000000000000000 1 1319950 1496780 132178 164260 ⟨40960000,96802462941184,65368064,90596596187136,8640219963392,65368064⟩ ⟨40960000,96802462941184,65368064,90596596187136,8640219963392,65368064⟩:=
 (Blend.purchase na2B (slim19 0xae568f41304c21e2cfa99d36cdb86c006e43f7a9ed36d66e008539a1be800351a06ef735ed0f76c020009ac121475f448c842da6ae066a8c9e0dcc982605cc60) Kq Kq)
theorem nz8r:Blend.Twin 3 10 6 42000000000000000 1 1319950 1496780 132178 164260 ⟨40960000,96803315235124,65368449,90597003637520,8640219963392,65368064⟩ ⟨40960000,100293458919424,66945024,92265512960000,8848783628702,66944639⟩:=
 (Blend.purchase na2B (slim19 0xae568f41304c21e2cfa99d36cdb86c006e43f7a9ed36d66e008539a1be800351a06ef735ed0f76c020009ac121475f448c842da6ae066a8c9e0dcc982605cc60) Kq Kq)
theorem nq8j:BoxSix19.Tariff.Valid 10 2 ⟨8,4502,5498,0,0,0,0,16344,2160360000⟩:=
 ⟨nqP7,by decide,by decide,by decide⟩
theorem nkZ1:Low 3 10 6 42000000000000000 1319950 1496780:=
 (((((Blend.launch (begin_rate na67 nz8n)).extend (m:=164260) na67 na67 Dp Kq Kq nz8o).extend (m:=164260) na67 na67 Dp Kq Kq nz8p).extend (m:=164260) na67 na67 Dp Kq Kq nz8q).extend (m:=164260) na67 nq8j Dp Kq Kq nz8r).finish Dp Dp Kq
theorem nz8s:Window 3 10 6 42000000000000000 0 1496781 2386160 0 0 ⟨10000,16909936000,12000,21024608000,0,0⟩:=
 (buy na2B (slim19 0x20ae08f42dd2a12dba5a10593d0aac200871e6a1d000886f646a0571f07ba6970007e09d4390987ab6b3c00b6055e328ec9bcb74a871868) Kq)
theorem ndd5:BoxSix19.Tariff.Valid 10 2 ⟨8,8000,2000,0,0,0,0,12000,1972716000⟩:=
 ⟨nqP8,by decide,by decide,by decide⟩
theorem nz8t:Blend.Twin 3 10 6 42000000000000000 1 1496781 2386160 132178 186238 ⟨40960000,69263856589948,49152411,86116948803488,8080244736000,49152000⟩ ⟨40960000,72370872107008,50835456,86749362126848,8159296401420,50835045⟩:=
 (Blend.purchase na2B (slim19 0x20ae08f42dd2a12dba5a10593d0aac200871e6a1d000886f646a0571f07ba6970007e09d4390987ab6b3c00b6055e328ec9bcb74a871868) Kq Kq)
theorem ndd6:BoxSix19.Tariff.Valid 10 2 ⟨8,7589,2411,0,0,0,0,12411,1992020436⟩:=
 ⟨nqP9,by decide,by decide,by decide⟩
theorem nz8u:Blend.Twin 3 10 6 42000000000000000 1 1496781 2386160 132178 182892 ⟨40960000,72372548336752,50836364,86749703312776,8159315705856,50835456⟩ ⟨40960000,79236709138432,54554624,88146859687936,8333960252751,54553716⟩:=
 (Blend.purchase na2B (slim19 0x1058939a16e9500e5c30cac25565d8c12dcdd4edd26d1563600871ec32e000887a334a1d7a05c92d318007fda480cee86d87e7440b5c563f88ec9bcb74a871868) Kq Kq)
theorem ndd7:BoxSix19.Tariff.Valid 10 2 ⟨8,6681,3319,0,0,0,0,13319,2034668677⟩:=
 ⟨nqP0,by decide,by decide,by decide⟩
theorem nz8v:Blend.Twin 3 10 6 42000000000000000 1 1496781 2386160 132178 176233 ⟨40960000,79238789657068,54555751,88147283164304,8334002900992,54554624⟩ ⟨40960000,87758513471488,59170816,89881418891264,8550769866862,59169689⟩:=
 (Blend.purchase na2B (slim19 0x1014127216e95048b4853f2c5b0baa212c1ebbb3b6f6096c600870f7038000869f0e5bf6037afa8c4800087be6d952e9b91ddf520c1857b8c8ec9bcb74a871868) Kq Kq)
theorem ndd8:BoxSix19.Tariff.Valid 10 2 ⟨8,5554,4446,0,0,0,0,14446,2087603223⟩:=
 ⟨nqP1,by decide,by decide,by decide⟩
theorem nz8w:Blend.Twin 3 10 6 42000000000000000 1 1496781 2386160 132178 169131 ⟨40960000,87760433382208,59171856,89882001152880,8550822801408,59170816⟩ ⟨40960000,95622467780608,63430656,92266362470400,8848867966098,63429616⟩:=
 (Blend.purchase na2B (slim19 0x112377c61d5153af4d04ab24c602a9a226ca8654ca94ffc7600883d4a9880120d52aeb9e92ca805f67801da9274c61e1f1401dda327877ffab39d9cea8a8875c3) Kq Kq)
theorem nkZ2:Low 3 10 6 42000000000000000 1496781 2386160:=
 (((((Blend.launch (begin_rate ndd5 nz8s)).extend (m:=186238) ndd5 ndd6 Dp Kq Kq nz8t).extend (m:=182892) ndd6 ndd7 Dp Kq Kq nz8u).extend (m:=176233) ndd7 ndd8 Dp Kq Kq nz8v).extend (m:=169131) ndd8 ndl7 Dp Kq Kq nz8w).finish Dp Dp Kq
theorem no2E:Low 0 10 6 42000000000000000 (131995*10) 2386160:=
 by
 apply pack Dp
 intro t ht
 change 3≤t∧t≤6 at ht
 obtain⟨h₁,h₂⟩:=ht
 interval_cases t
 · exact nwa8
 · exact nwa9
 · exact nwb0
 · exact nwb1
theorem no2F:Low 2 10 6 42000000000000000 (131995*10) 2386160:=
 by
 apply pack Dp
 intro t ht
 change t=2 at ht
 subst t
 · exact nwa7
theorem no2G:Low 3 10 6 42000000000000000 (131995*10) 2386160:=
 (Low.glue nkZ1 nkZ2)
theorem ngd5:naa5 10 6 42000:=
 by
 refine conclude (j:=2386160) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨14895,9110,15043,293,2389405,2975918224160247⟩,⟨11131,6815,11249,219,2397231,931267715880653⟩,⟨4374,2691,4424,86,2407357,22450839499986⟩,⟨3210,1971,3251,63,2429642,6509001615295⟩,⟨2436,1510,2478,48,2468475,2217190462217⟩,⟨713,443,715,13,2554072,16421810941⟩,⟨769,495,782,14,2748641,24797672520⟩,⟨1629,1112,1697,31,2852576,585092457824⟩],by decide+kernel⟩
 exact⟨no2E,fun _=>no2F,fun _=>no2G⟩
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nqR4:Hexa18.Net 132178 8 2764 4611 0 0 875 0 15486 2160385925:=Hexa18.naa4 0x1400c32d0115c1117004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e60080023a50480c06d6004000ab70000011a2 Kq
theorem nqR5:Hexa18.Net 132178 7 1456 3165 398 833 1250 0 16479 2178161262:=Hexa18.naa4 0x4001ef28000004e202800f36a40000405f00400178b803a80670004001437811c0067000400105001f3c0670004000b07000001102 Kq
theorem nqS1:Hexa18.Net 132178 6 0 6814 1593 0 0 0 18407 2433011502:=Hexa18.naa4 0x4002088c06e8055c014008635c587c1f1d004001dba831c8000000400106b8353c063900400106b800000639 Kq
theorem nqS2:Hexa18.Net 132178 5 0 6853 0 0 1049 0 17903 2366382734:=Hexa18.naa4 0x4001dd7c18c40419004001ac50106404190080022f706b140832004000f6f000000832 Kq
theorem nqS3:Hexa18.Net 132178 9 5455 4545 0 0 0 0 14545 2092253196:=Hexa18.naa4 0x400254a00000038d0040022448000003e8030015f900000038d1008003354002940afa00c004306c000013880380105018c6d4636f00400110b8199004f90040009c4000001388 Kq
theorem nqS4:Hexa18.Net 132178 9 5075 4925 0 0 0 0 14925 2117020166:=Hexa18.naa4 0x400257ed400003a4d0040023028000003e801000753000000136f05802466c045ec75c600c004423c0000138802400ae76897903b7900400117d81e5004150040009c4000001388 Kq
theorem nqS5:Hexa18.Net 132178 9 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x20012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nqS6:Hexa18.Net 132178 9 8000 2000 0 0 0 0 12000 1972716000:=Hexa18.naa4 0x40026d18000002ee01c00f230000001770004001e460000003e8004001a2c0000004b00040015f90000005dc0040011940000007d0004000ea60000009c40040009c4000001388 Kq
theorem nqS7:Hexa18.Net 132178 9 6744 3256 0 0 0 0 13256 2031709603:=Hexa18.naa4 0x8004b0080000067901c00ea9a0000019e400c005940000000cb8004001a5f8000004e2004001534c0000067901c007eba03110343c014004dac02f4027f80040009c4000001388 Kq
theorem nqS8:Hexa18.Net 132178 9 5357 4643 0 0 0 0 14643 2097897044:=Hexa18.naa4 0x40025572c000039330040022758000003e80100075300000013110580239340271477fa00c00435040000138802400a981885f03ec70140055cc885f017b70040009c4000001388 Kq
theorem nqR6:Hexa18.Net 132178 9 10000 0 0 0 0 0 10000 1971610000:=Hexa18.naa4 0x4002bf200000027101c01117000000138800c00668a0000009c4004001d4c0000003e800400186a0000004e200c003a98000001388004000ea60000009c40040009c4000001388 Kq
theorem nqR7:Hexa18.Net 132178 9 10000 0 0 0 0 0 10000 2075820067:=Hexa18.naa4 0x4002bf200000027101c01117000000138800c00668a0000009c4004001d4c0000003e800400186a0000004e200c003a98000001388004000ea60000009c40040009c4000001388 Kq
theorem nqR8:Hexa18.Net 132178 9 10000 0 0 0 0 0 10000 2134634331:=Hexa18.naa4 0x4002bf200000027101c01117000000138800c00668a0000009c4004001d4c0000003e800400186a0000004e200c003a98000001388004000ea60000009c40040009c4000001388 Kq
theorem nqR9:Hexa18.Net 132178 9 10000 0 0 0 0 0 10000 2160360000:=Hexa18.naa4 0x4002bf200000027101c01117000000138800c00668a0000009c4004001d4c0000003e800400186a0000004e200c003a98000001388004000ea60000009c40040009c4000001388 Kq
theorem nqS0:Hexa18.Net 132178 9 4990 5010 0 0 0 0 15010 2123606657:=Hexa18.naa4 0x20012c56400001d5100400233f0001403e5004001d510000004e202c0125340279c3a8e0040016d780028067c02400aff509ce03a7a00400119701f6003e20040009c900000137e Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem na8x:InfoSix19 0 11 6 42000000000000000 42000000000000000 41969090593 ⟨6,10,4,1,1,88220⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,138,2321462,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAM5:Window 0 11 6 42000000000000000 0 1451945 2458001 0 0 ⟨10000,26830359540,15486,25147407400,0,0⟩:=
 (buy na8x (slim19 0x38de5c0859f8ccd36199f9568e9ccd2008d25f93980568bffadc8e26a1672369803f46dbdec51765834e400aa883d8d9ddb8567e0cafc80) Kq)
theorem nrc1:BoxSix19.Tariff.Valid 11 3 ⟨8,2764,4611,0,0,875,0,15486,2160385925⟩:=
 ⟨nqR4,by decide,by decide,by decide⟩
theorem nwc0:Done 0 11 6 42000000000000000 (131995*11) 2458001 3:=
 ((begin_rate nrc1 nAM5).done Dp Kq)
theorem nAM6:Window 0 11 6 42000000000000000 0 1451945 2458001 0 0 ⟨10000,29050348218,16479,25732888834,0,0⟩:=
 (Window.joinL (k:=1955979) (buy na8x (slim19 0x2233c7dc38a8e237574be5795d2bd3200881732eb000ee7ce30136c2763c1691800e26ef0e8ca4c887f44011305ebbeacfb90e2a147cc18) Kq) (Window.joinL (k:=2206990) (buy na8x (slim19 0x244e546c3ec622a2773cb6d80bbb70a0088c62758801362d7fee502adf5b7ea000126f69c7d11a2530e6c01c90615bdb55f4cfb1687cc18) Kq) (Window.joinL (k:=2332496) (buy na8x (slim19 0x1d02df8433e9c0b004c0b1377a83c00058067d38113a20f019f4e2a47b62370598700ca0209017382000e5de0bf1499c7cb2dfa68015328bdad90eebbeac4024a0635aab94909038e87cc18) Kq) (buy na8x (slim19 0x4b8d8eb08765e2450480840fdb116ce6e61f2438858d6570ee4cc3fd9d71c71bbe1e768e0c3628c0e80186519b9c06e2777d0c2f9034272ed85c120189d5f8e2b53c0b93a103144f4856c4c5d097a54287677404668212c56772207ed08a7df350ee4c83f695a406c5181cca647030be40cf077b615a9e05be2b21097a50283144c840fd8119a55401b14607a24c400ad4f034b6c2a040fd816f1ad1015a9c0a57639c056a638539cf39ca679eeb20c89cf52c9800e8cc4b622a1bbe77a7888016cc958e108fa8ec20001c2861e5fa7444d199e87cc18) Kq))))
theorem nrc2:BoxSix19.Tariff.Valid 11 4 ⟨7,1456,3165,398,833,1250,0,16479,2178161262⟩:=
 ⟨nqR5,by decide,by decide,by decide⟩
theorem nwc1:Done 0 11 6 42000000000000000 (131995*11) 2458001 4:=
 ((begin_rate nrc2 nAM6).done Dp Kq)
theorem nAM7:Window 0 11 6 42000000000000000 0 1451945 2458001 0 0 ⟨10000,35995978730,18407,27705269012,0,0⟩:=
 (buy na8x (slim19 0x267e3b40449b0211f6aa20a58238992008965a0ba80186fb90fc98d782befe18801e7c2cf4e0e73c355f0049906bdd2bfc0d11269c7cc18) Kq)
theorem nrc3:BoxSix19.Tariff.Valid 11 5 ⟨6,0,6814,1593,0,0,0,18407,2433011502⟩:=
 ⟨nqS1,by decide,by decide,by decide⟩
theorem nwc2:Done 0 11 6 42000000000000000 (131995*11) 2458001 5:=
 ((begin_rate nrc3 nAM7).done Dp Kq)
theorem nAM8:Window 0 11 6 42000000000000000 0 1451945 2458001 0 0 ⟨10000,34866035738,17903,27560553670,0,0⟩:=
 (buy na8x (slim19 0x2b12cbf44a6fc42efb4b8f7a9491f82008a68340f001fd5ce7a0f63f69125c340017fae7966c8d959d5100176860db19ce9cd29bd07cc18) Kq)
theorem nrc4:BoxSix19.Tariff.Valid 11 6 ⟨5,0,6853,0,0,1049,0,17903,2366382734⟩:=
 ⟨nqS2,by decide,by decide,by decide⟩
theorem nwc3:Done 0 11 6 42000000000000000 (131995*11) 2458001 6:=
 ((begin_rate nrc4 nAM8).done Dp Kq)
theorem na1c:InfoSix19 2 11 6 42000000000000000 42000000000000000 41969090593 ⟨6,20,7,2,2,88233⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,157,2653099,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nz8F:Window 2 11 6 42000000000000000 0 1451945 1903958 0 0 ⟨10000,23530708070,14545,24073158764,0,0⟩:=
 (buy na1c (slim19 0x1cc7e19845efe5d7c634c3dce4cfd3a0085d900a9001c05b14f792a9fc321465002f58ddc6cbee05a8f7c024f087b0b66c24117bf0afc80) Kq)
theorem nbM9:BoxSix19.Tariff.Valid 11 2 ⟨9,5455,4545,0,0,0,0,14545,2092253196⟩:=
 ⟨nqS3,by decide,by decide,by decide⟩
theorem nz8G:Blend.Twin 2 11 6 42000000000000000 1 1451945 1903958 132178 168560 ⟨40960000,96381780254720,59576320,98603658297344,8569869090816,59576320⟩ ⟨40960000,96381780254720,59576320,98603658297344,8569869090816,59576320⟩:=
 (Blend.purchase na1c (slim19 0xa5d33261aa79423f3b1d61a4875b62100c93243e0e2ed9ee00841b8a50000803d30530ac50479418100184d67579e919242e55a501c761318c54dcd53cc790e5) Kq Kq)
theorem nz8H:Blend.Twin 2 11 6 42000000000000000 1 1451945 1903958 132178 168560 ⟨40960000,96382531988200,59576700,98603881200074,8569869090816,59576320⟩ ⟨40960000,99460880588800,61132800,99516667879424,8671289832966,61132420⟩:=
 (Blend.purchase na1c (slim19 0xa5d33261aa79423f3b1d61a4875b62100c93243e0e2ed9ee00841b8a50000803d30530ac50479418100184d67579e919242e55a501c761318c54dcd53cc790e5) Kq Kq)
theorem ndd9:BoxSix19.Tariff.Valid 11 2 ⟨9,5075,4925,0,0,0,0,14925,2117020166⟩:=
 ⟨nqS4,by decide,by decide,by decide⟩
theorem nz8I:Blend.Twin 2 11 6 42000000000000000 1 1451945 1903958 132178 165974 ⟨40960000,99461990384806,61133361,99517058171255,8671314599936,61132800⟩ ⟨40960000,104006605029376,63430656,101115303219200,8848897383041,63430095⟩:=
 (Blend.purchase na1c (slim19 0x8c7874e167833c2f702aea2e50418e00d33a6d1524f9035e00836b96558003f2a3907e608f62875a000115d9738952b1981f35a788874aea794b04b3c1863b03) Kq Kq)
theorem ncM4:BoxSix19.Tariff.Valid 11 2 ⟨9,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nqS5,by decide,by decide,by decide⟩
theorem nkZ3:Low 2 11 6 42000000000000000 1451945 1903958:=
 ((((Blend.launch (begin_rate nbM9 nz8F)).extend (m:=168560) nbM9 nbM9 Dp Kq Kq nz8G).extend (m:=168560) nbM9 ndd9 Dp Kq Kq nz8H).extend (m:=165974) ndd9 ncM4 Dp Kq Kq nz8I).finish Dp Dp Kq
theorem nz8J:Window 2 11 6 42000000000000000 0 1903959 2073958 0 0 ⟨10000,18496072000,12000,22997324000,0,0⟩:=
 (buy na1c (slim19 0x285d9eb03c9ce2b4ca2016fe18790820086b093a080141309e301a860310307c80118917f02a57fbf1fec016b46307c9ce9ccf273c80f6c) Kq)
theorem nde0:BoxSix19.Tariff.Valid 11 2 ⟨9,8000,2000,0,0,0,0,12000,1972716000⟩:=
 ⟨nqS6,by decide,by decide,by decide⟩
theorem nz8K:Blend.Twin 2 11 6 42000000000000000 1 1903959 2073958 132178 186238 ⟨40960000,75762395588976,49153256,94197570046427,8080244736000,49152000⟩ ⟨40960000,85937147805696,54296576,96371779284992,8321823540285,54295320⟩:=
 (Blend.purchase na1c (slim19 0x24e3d1283d7922f0044f552bed0dd8a00865be58f0014168b603a15b77cac72b0014908d598ae91efdd1c01aa86877a9ce9ccf5e48875c3) Kq Kq)
theorem nde1:BoxSix19.Tariff.Valid 11 2 ⟨9,6744,3256,0,0,0,0,13256,2031709603⟩:=
 ⟨nqS7,by decide,by decide,by decide⟩
theorem nz8L:Blend.Twin 2 11 6 42000000000000000 1 1903959 2073958 132178 176665 ⟨40960000,85939891632898,54297963,96372374971961,8321882533888,54296576⟩ ⟨40960000,97175864025088,59977728,98811713110016,8592920104783,59976341⟩:=
 (Blend.purchase na1c (slim19 0xc37704c1e4e740a0d89dc8db84aac623ff9a6db282fa0d960085023b70000ddb5e9a5907279133f13001fa83971ed34dac37e5839f0790b69ce9ccf273c875c3) Kq Kq)
theorem nde2:BoxSix19.Tariff.Valid 11 2 ⟨9,5357,4643,0,0,0,0,14643,2097897044⟩:=
 ⟨nqS8,by decide,by decide,by decide⟩
theorem nz8M:Blend.Twin 2 11 6 42000000000000000 1 1903959 2073958 132178 167931 ⟨40960000,97177531686466,59978571,98812275509945,8592986292224,59977728⟩ ⟨40960000,104006605029376,63430656,101115303219200,8848878259919,63429813⟩:=
 (Blend.purchase na1c (slim19 0x9da6d6e18ea529fd33c51277b427120dd9c9fb4f468f3c8e0083fd3c1c8006316348e28b197a2cffb0010d31214a6d084be0f5a3db8694d98c54dcc75246f928) Kq Kq)
theorem nkZ4:Low 2 11 6 42000000000000000 1903959 2073958:=
 ((((Blend.launch (begin_rate nde0 nz8J)).extend (m:=186238) nde0 nde1 Dp Kq Kq nz8K).extend (m:=176665) nde1 nde2 Dp Kq Kq nz8L).extend (m:=167931) nde2 ncM4 Dp Kq Kq nz8M).finish Dp Dp Kq
theorem nz8N:Window 2 11 6 42000000000000000 0 2073959 2458001 0 0 ⟨10000,14539580000,10000,22987370000,0,0⟩:=
 (buy na1c (slim19 0x34875e904313e3a34f3c1fbc786af9200883cfc70001f66883dd19f6fd41139a0014439d7c55efadbf83c011d062b8c9ce9cd0c4fc80f6c) Kq)
theorem nde3:BoxSix19.Tariff.Valid 11 2 ⟨9,10000,0,0,0,0,0,10000,1971610000⟩:=
 ⟨nqR6,by decide,by decide,by decide⟩
theorem nz8O:Blend.Twin 2 11 6 42000000000000000 1 2073959 2458001 132178 197161 ⟨40960000,59554119680000,40960000,94157205410603,8075714560000,40960000⟩ ⟨40960000,59554119680000,40960000,97997867429888,8502454784365,40960000⟩:=
 (Blend.purchase na1c (slim19 0x26c92180377be1d0615c445f456f1aa008651525c800e2560a959afcbf5708a3800b68bb31e07becf80ec0132057a8e8ec9bcddefc71868) Kq Kq)
theorem nde4:BoxSix19.Tariff.Valid 11 2 ⟨9,10000,0,0,0,0,0,10000,2075820067⟩:=
 ⟨nqR7,by decide,by decide,by decide⟩
theorem nz8P:Blend.Twin 2 11 6 42000000000000000 1 2073959 2458001 132178 186739 ⟨40960000,59554119680000,40960000,97998396758264,8502558994432,40960000⟩ ⟨40960000,59554119680000,40960000,100165996457984,8743403405512,40960000⟩:=
 (Blend.purchase na1c (slim19 0x279dbb303ea862ec4cc2284c3c4feba0086b186de0015380c49650e67aacc262001332133de3d36199470018386420b9ce9ccfaa1480f6c) Kq Kq)
theorem nde5:BoxSix19.Tariff.Valid 11 2 ⟨9,10000,0,0,0,0,0,10000,2134634331⟩:=
 ⟨nqR8,by decide,by decide,by decide⟩
theorem nz8Q:Blend.Twin 2 11 6 42000000000000000 1 2073959 2458001 132178 180858 ⟨40960000,59554119680000,40960000,100166227989005,8743462219776,40960000⟩ ⟨40960000,59554119680000,40960000,101114347520000,8848808834331,40960000⟩:=
 (Blend.purchase na1c (slim19 0x22f3d8a03aa2a2498d1ca44ddb4cafa00860a58b0000ffc6dbd140c40ca9cd700010633702b5875c7b23401ab0619379ce9ccea8a87cc18) Kq Kq)
theorem nq8k:BoxSix19.Tariff.Valid 11 2 ⟨9,10000,0,0,0,0,0,10000,2160360000⟩:=
 ⟨nqR9,by decide,by decide,by decide⟩
theorem nkZ5:Low 2 11 6 42000000000000000 2073959 2458001:=
 ((((Blend.launch (begin_rate nde3 nz8N)).extend (m:=197161) nde3 nde4 Dp Kq Kq nz8O).extend (m:=186739) nde4 nde5 Dp Kq Kq nz8P).extend (m:=180858) nde5 nq8k Dp Kq Kq nz8Q).finish Dp Dp Kq
theorem nbL2:InfoSix19 3 11 6 42000000000000000 41993857122018711 41962947715 ⟨6,18,3,1,2,88348⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,329,5571508,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAM3:Window 3 11 6 42000000000000000 0 1451945 2458001 0 0 ⟨10000,24450592460,15010,24355339913,0,0⟩:=
 (Window.joinL (k:=1955979) (buy nbL2 (slim19 0xcbfd49d1528f859048028911902609eaec3c7500fcd00ae182ed064ea26b0911902604bd00305d80d4e59300c1761586268980ebd4ff0203872fef2d00069b7af34991db625be72800874bf1878a06f376c000ac8555a85340b0c176c71868) Kq) (Window.joinL (k:=2206990) (buy nbL2 (slim19 0xdafdefd173da064661220a90602da7b23c4c0f8148ef0ea21ce009258f980eca204023b830656a01b92a7742a4180b8e340810e7004ade7720656a01cf7233021ce00abd9c980873818053708ea1b10aa3a058769987e0006f468ed9e5b328dc14d580094fb9286cbe13999f400c8055ee35071d0cad4071868) Kq) (buy nbL2 (slim19 0x1b3e047a2ddc50a8ab4e01132a03bda67485bb8811fb43e416ee2214733c813b1660f5202085aa6f3800b368bc00768bc1b0a225000b3a812b8f2e86eac2c00b4855f03470990e54dc71868) Kq)))
theorem nrc0:BoxSix19.Tariff.Valid 11 2 ⟨9,4990,5010,0,0,0,0,15010,2123606657⟩:=
 ⟨nqS0,by decide,by decide,by decide⟩
theorem nAM4:Window 3 11 6 42000000000000000 1 1451945 2458001 132178 165344 ⟨10000,25392237556,15486,24686353325,2123606657,15010⟩:=
 (buy nbL2 (slim19 0xcde4c6c1678330a4a17c3d63b534a40764fbc4291430fdf60086400f3600065e2c60cca9ffb4043d5800fc8d534d8e0c6bfaf6047746d2c6a74780b3c1868a1f) Kq)
theorem nwb9:Done 3 11 6 42000000000000000 (131995*11) 2458001 2:=
 (((begin_rate nrc0 nAM3).step (m:=165344) Kq ncM4 nAM4).done Dp Kq)
theorem no2J:Low 0 11 6 42000000000000000 (131995*11) 2458001:=
 by
 apply pack Dp
 intro t ht
 change 3≤t∧t≤6 at ht
 obtain⟨h₁,h₂⟩:=ht
 interval_cases t
 · exact nwc0
 · exact nwc1
 · exact nwc2
 · exact nwc3
theorem no2K:Low 2 11 6 42000000000000000 (131995*11) 2458001:=
 (Low.glue nkZ3 (Low.glue nkZ4 nkZ5))
theorem no2L:Low 3 11 6 42000000000000000 (131995*11) 2458001:=
 by
 apply pack Dp
 intro t ht
 change t=2 at ht
 subst t
 · exact nwb9
theorem nge0:naa5 11 6 42000:=
 by
 refine conclude (j:=2458001) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨5897,3627,5920,110,2470343,75465173896146⟩,⟨2266,1393,2276,42,2501939,1647417667409⟩,⟨1981,1232,2003,37,2564777,996166645364⟩,⟨887,564,898,16,2708039,42733231900⟩,⟨2276,1525,2381,43,2909772,2186176443917⟩,⟨1686,1169,1722,28,3030862,727843788192⟩],by decide+kernel⟩
 exact⟨no2J,fun _=>no2K,fun _=>no2L⟩
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nqX3:Hexa18.Net 132178 10 2257 4356 0 0 1129 0 15486 2160360000:=Hexa18.naa4 0xc008281c000009c40200130ec400001e3f0040021e4800000449004001e3e8000004e202c01304f8419038b500c004c69416bc0fbe00c003d6f83e3011a3004001153822080469004000ab68000011a3 Kq
theorem nqX4:Hexa18.Net 132178 9 2871 2541 1791 1006 0 0 16344 2160384893:=Hexa18.naa4 0x2c01965f4003c2aef01400aeb14000014da004001e7c4000004e2014007884c00001fec00c004312c000014da00c003a7dc2c5014fd0080020110376c0dfe004000a6d000001236 Kq
theorem nqY0:Hexa18.Net 132178 8 528 5002 2016 438 0 0 17894 2365193132:=Hexa18.naa4 0x40024050000004e201800b9078000022f300c0053c60000013880140073af81b98276000400159800dc00730004000f9802a8007e0004000e900000009f0 Kq
theorem nqY1:Hexa18.Net 132178 7 0 4485 0 514 1667 0 17180 2270822415:=Hexa18.naa4 0x400215d8000004e201c00b648000002d93004001869408ac068300c003f78c3410138900800208d04e1c0d06004000d05000000d06 Kq
theorem nqY2:Hexa18.Net 132178 11 7398 2602 0 0 0 0 14977 1980257168:=Hexa18.naa4 0x1c01217b000001388048028926800003a8100c006c050000009c4004001edc8000003e8004001edc8000003e80040019bc0000004e200c003d5580000138803800cfdf809ec86db0140049d7006602fa20040009c4000001388 Kq
theorem nqY3:Hexa18.Net 132178 11 6888 3112 0 0 0 0 14864 2009654019:=Hexa18.naa4 0x1c012874000001388024015014000001d0800c006f020000009c4004001f780000003e800c005bc8000000c28004001a3b8000004e200c003ed4000001388004000fd80044008f8014004cd40264029a80040009c4000001388 Kq
theorem nqY4:Hexa18.Net 132178 11 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0xfc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nqY5:Hexa18.Net 132178 11 6118 3882 0 0 0 0 13882 2061116501:=Hexa18.naa4 0x2801c663c00001b1d0240173e5c00001b1d00c0073850000009c401c00e8c4800001b1d01800afc8000001b1d004001a6d00000050e00c00411580000138801c00808f8498433030140051570566020a20040009c4000001388 Kq
theorem nqY6:Hexa18.Net 132178 11 5492 4508 0 0 0 0 14508 2090523633:=Hexa18.naa4 0x1c0141f100000138800400296c80000032601400bb5000000119c0040022320000003e8004001d4c0000004b902c01197000c283c8400c0042eb00000138801c008265061f831ca01400550207d80194c0040009c4000001388 Kq
theorem nqY7:Hexa18.Net 132178 11 10000 0 0 0 0 0 10000 2160360000:=Hexa18.naa4 0x40035b60000001f402401b774000001388004002bf200000027101c01117000000138800c00668a0000009c4004001d4c0000003e800400186a0000004e200c003a98000001388004000ea60000009c40040009c4000001388 Kq
theorem nqX5:Hexa18.Net 132178 11 7511 2489 0 0 0 0 14937 1974342786:=Hexa18.naa4 0x1c011fef80000138800c006bda0000009b900c006b63c000009c4004001ec04000003e8004001ec04000003e800400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 Kq
theorem nqX6:Hexa18.Net 132178 11 7296 2704 0 0 0 0 15026 1986133515:=Hexa18.naa4 0x1c0122e000000138800c006c9e0000009c400c006c9e0000009c4004001ef60000003e8004001ef60000003e80040019d58000004e200c003da200000138800c002d24004401c80014004a7000cc02e700040009c4000001388 Kq
theorem nqX7:Hexa18.Net 132178 11 6709 3291 0 0 0 0 15282 2019968065:=Hexa18.naa4 0x1c012ae680000138800c00700e8000009c400c00700e8000009c4004001fd18000003e8004001d8b800000449004001a684000004e200c003f5a4000013880240091bd831704e9f014004de083170278f0040009c4000001388 Kq
theorem nqX8:Hexa18.Net 132178 11 5842 4158 0 0 0 0 15660 2069941752:=Hexa18.naa4 0x1c013ac380000138800c0075230000009c400c0075230000009c40040021830000003e8004001ba70000004e200400198700000056a00c0041e480000138802400a0fb067a044760140052f5067a01d660040009c4000001388 Kq
theorem nqX9:Hexa18.Net 132178 11 4502 5498 0 0 0 0 16344 2160360000:=Hexa18.naa4 0x1c013d7100000157a00c0080e38000009c400400249d8000003e801400c62701374109d004001e450000004e202c011b2902e783f4200c004ca0817580fa402400b8890bb6034c2014005acf0bb600db2004000abd000001196 Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nqY8:Hexa18.Net 132178 11 8000 2000 0 0 0 0 12000 1972716000:=Hexa18.naa4 0x4002f4400000025800c0080e80000007d00040026d18000002ee01c00f230000001770004001e460000003e8004001a2c0000004b00040015f90000005dc0040011940000007d0004000ea60000009c40040009c4000001388 (by decide+kernel)
theorem nqY9:Hexa18.Net 132178 11 7589 2411 0 0 0 0 12411 1992020436:=Hexa18.naa4 0x5003a2dd00000307b0080054de00000056304002639180000307b008004438c000006ed004001eacc000003e802801014dc0000307b02000adc640000307b03800f8808201c6bc5004000ea60000009c40040009c4000001388 (by decide+kernel)
theorem nqZ0:Hexa18.Net 132178 11 6681 3319 0 0 0 0 13319 2034668677:=Hexa18.naa4 0x50038fbd00000340704802ecd680000340704002572780000340703801d4d580000340700c005824800000cf7004001a6f4000004e202000a95740000340703800fdd28670c6839014004e0a83330273b0040009c4000001388 (by decide+kernel)
theorem nqZ1:Hexa18.Net 132178 11 5554 4446 0 0 0 0 14446 2087603223:=Hexa18.naa4 0x1c0140ab8000013880240174b9400001c3701400bcc400000115e0040022130000003e801800afc8000001c37004001974000cc058600c0042bc80000138801c00823685f8c31e90140054a5079a01a060040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem na6Z:InfoSix19 0 13 6 42000000000000000 42000000000000000 41961680137 ⟨6,12,4,1,1,88258⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,195,3292255,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAT4:Window 0 13 6 42000000000000000 0 1715935 2559393 0 0 ⟨10000,30923390124,15486,29467920000,0,0⟩:=
 (buy na6Z (slim19 0x29d4c62444f34432fb5c3573a11e83a0089dee08f001e5fd4144729857cb0d080017e347788e4973a584801130677079ce9cd13cb0875c3) Kq)
theorem nrg6:BoxSix19.Tariff.Valid 13 3 ⟨10,2257,4356,0,0,1129,0,15486,2160360000⟩:=
 ⟨nqX3,by decide,by decide,by decide⟩
theorem nwe5:Done 0 13 6 42000000000000000 (131995*13) 2559393 3:=
 ((begin_rate nrg6 nAT4).done Dp Kq)
theorem nAT5:Window 0 13 6 42000000000000000 0 1715935 2559393 0 0 ⟨10000,33015314800,16344,29929224037,0,0⟩:=
 (Window.joinL (k:=2138853) (buy na6Z (slim19 0x23a879a43aa3226a11adfc778bb33120088676ac580114ce79b8017ef0c1f496800f28ab446577441e20c011305f0269ce9ccea8a87cc18) Kq) (Window.joinL (k:=2349123) (buy na6Z (slim19 0xebd87df1a84e8658cd148b5d882a9733384bc4e1137d4401e4ec06b11db20b5d88271293283c9d80d7d37a40f2761f1c541f295a8fd622038864c4b3000b5fa594e10999bb015940014c87d81643128402600308c65e8eb97f10f273c7cc18) Kq) (Window.joinL (k:=2401691) (buy na6Z (slim19 0xcd5397d1762505878b8a0a05902530689842cfc0f1cf75e1ab9805db18230a059021f485f8357300b864aec0d5cc001bf470ed1f31918203874eaf8c000631bb2cb97d2876903580011b420c5d3b1ecea5f40751063aaf96c7b8d5ca065685) Kq) (Window.joinL (k:=2454258) (buy na6Z (slim19 0x17f8a8582b9c3091aab25105a9032458a10573840eb08e9815ce000247483b113fa1ac202077244df0006fd19ad7a36d5ccd65d78011f52f2f4a6a0d10ab00751062ab88fb7c0da0ac63510) Kq) (buy na6Z (slim19 0xe14bfd719b6106101cf50b04e428bac6204975e1084a6c01d626065fd0800b04e0249d87003ac4c0c2055940eb12000d207c198b781ed203880598ab0008204d7b11680beaced08801717796da2aa53be0d8076a066a7891b1c0eb10c66c88) Kq)))))
theorem nrg7:BoxSix19.Tariff.Valid 13 4 ⟨9,2871,2541,1791,1006,0,0,16344,2160384893⟩:=
 ⟨nqX4,by decide,by decide,by decide⟩
theorem nwe6:Done 0 13 6 42000000000000000 (131995*13) 2559393 4:=
 ((begin_rate nrg7 nAT5).done Dp Kq)
theorem nAT6:Window 0 13 6 42000000000000000 0 1715935 2559393 0 0 ⟨10000,39208994748,17894,32028745056,0,0⟩:=
 (buy na6Z (slim19 0x26a869a4449b02441b0f3b256bd30da00896fb70d8019c7530146989265e6834801dacd8ba4398291d31003edc6a12bb33d511269c7cc18) Kq)
theorem nrg8:BoxSix19.Tariff.Valid 13 5 ⟨8,528,5002,2016,438,0,0,17894,2365193132⟩:=
 ⟨nqY0,by decide,by decide,by decide⟩
theorem nwe7:Done 0 13 6 42000000000000000 (131995*13) 2559393 5:=
 ((begin_rate nrg8 nAT6).done Dp Kq)
theorem nAT7:Window 0 13 6 42000000000000000 0 1715935 2559393 0 0 ⟨10000,37519172248,17180,31624396905,0,0⟩:=
 (buy na6Z (slim19 0x2c0a952c4a6fc435f9591e19944fab2008a85ef2d00224a92c26b469e32901eb80181a630e5b1edf2e66801534608f79ce9cd29bd07cc18) Kq)
theorem nrg9:BoxSix19.Tariff.Valid 13 6 ⟨7,0,4485,0,514,1667,0,17180,2270822415⟩:=
 ⟨nqY1,by decide,by decide,by decide⟩
theorem nwe8:Done 0 13 6 42000000000000000 (131995*13) 2559393 6:=
 ((begin_rate nrg9 nAT7).done Dp Kq)
theorem naW9:InfoSix19 2 13 6 42000000000000000 42000000000000000 41961680137 ⟨6,24,7,2,2,88277⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,223,3762577,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAS6:Window 2 13 6 42000000000000000 0 1715935 1928583 0 0 ⟨10000,27099386154,14977,27025708848,0,0⟩:=
 (buy naW9 (slim19 0x14d56de83bdb1087cf418167228352645f877b641432a7e01deda6745cd3397718e1512020630e9bd001d6543fe64734c9b647ee8037aece431289a60dfcc02f0c8984f6b106d2b470afc80) Kq)
theorem nrg1:BoxSix19.Tariff.Valid 13 2 ⟨11,7398,2602,0,0,0,0,14977,1980257168⟩:=
 ⟨nqY2,by decide,by decide,by decide⟩
theorem nAS7:Window 2 13 6 42000000000000000 1 1715935 1928583 132178 174989 ⟨10000,27172603552,14864,27349074209,1980257168,14977⟩:=
 (Window.joinL (k:=1823448) (buy naW9 (slim19 0x56129810fd08c26515e746c71610d4f8862d2f5074782121212e8318978a06c71414d30d482425e0905c964090971f7850e8d230a1f4dc5773deed49ca0721e60385f9774080187962a1ee1085193e72600349a33aeac8f8494214832f4885ca731f75212e8a9da2) Kq) (buy naW9 (slim19 0x16d61f92444770ae3d03020219852e88980f0fc4275b8ff07075a12a2db583436908ccdd51181938424b1d20b0b8c1f1d571c505420e8e2b4e2425d06c93c7d1010c8327524387075c17620520303260ad1639c141510501f83e080868254412e03032411a30a281010e08a3b6560404316f26ffe3a29840ffa58231f79b0d72534660885f95bd200177e19f29ee2666995abf0033e0070487b086e7a286314c87aff6f5dd1212e8a9da2) Kq))
theorem nrg2:BoxSix19.Tariff.Valid 13 2 ⟨11,6888,3112,0,0,0,0,14864,2009654019⟩:=
 ⟨nqY3,by decide,by decide,by decide⟩
theorem nAS8:Window 2 13 6 42000000000000000 1 1715935 1928583 132178 173336 ⟨10000,29486054572,15486,29007125175,2009654019,14864⟩:=
 (Window.joinL (k:=1823448) (Window.joinN (k:=152757) (buy naW9 (slim19 0xd01d6e22996b05d38e9f11d2d8297d4f7076d34126511682f87a082cae8211d2d03af1d7505f0f81b6ae63817c3c746c220be1d84c6f9c03839a8367000488ef7aa8d292a672afe001193ca80b80a331696ca818c6fecc66bcd0be1e86f928) Kq) (buy naW9 (slim19 0x84c95e613a8f18de187fca6115ca9c000aff0b658d1c0b560083178d158002a7a7166a5191233605e000965e624663579a682926a1c61cc974afe09d47c59a4f) Kq)) (Window.joinN (k:=152757) (Window.joinL (k:=1876016) (buy naW9 (slim19 0xcd68c482908305c04f721195c828f58770753bc1229b7602ee4e0812c06e1195d03a3a4ce05dc981b16ed68177246e94ad85f17cc93ac403838e73be8004598a8b844dd77b295ec80113014eef3f5f4474c4a7d2c6f660655cc8bb9306f720) Kq) (buy naW9 (slim19 0xcd68c482908305c04f721195c828f58770753bc1229b7602ee4e0812c06e1195d03a3a4ce05dc981b16ed68177246f5ab9f7cbb3fcca1403838e73be8004598a8b844dd77b295ec801167781492fe9b9dc7ca7d2c6ff9b655cc8bb9306f720) Kq)) (buy naW9 (slim19 0x8a8da6e148f51d10511a825d1828480019acba2afd5ed0e600833af4be000326eb65ffe00c62ab504000b42aefbb1da46fc1a926b5865c2d794b04a47a05d2ed) Kq)))
theorem nbN3:BoxSix19.Tariff.Valid 13 2 ⟨11,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nqY4,by decide,by decide,by decide⟩
theorem nAS9:Window 2 13 6 42000000000000000 0 1928584 2138853 0 0 ⟨10000,25888920964,13882,27915161511,0,0⟩:=
 (buy naW9 (slim19 0x15804f523d25908c94b4116ee18374ca4387a4b4153594b81e92e72d02b6948fc3aa8420206608f4d001fe9e5dee2bce624445a40038a4d6dd7e829233980028bc890c1611bfd31bbcafc80) Kq)
theorem nrg3:BoxSix19.Tariff.Valid 13 2 ⟨11,6118,3882,0,0,0,0,13882,2061116501⟩:=
 ⟨nqY5,by decide,by decide,by decide⟩
theorem nAT0:Window 2 13 6 42000000000000000 1 1928584 2138853 132178 172541 ⟨10000,29486054572,15486,29007125175,2061116501,13882⟩:=
 (buy naW9 (slim19 0x92fda2816783229285b719138df68000533b6c266261af4600837c367900042de7f18894a3ad2a150000e9a9ba1764fe755c91072d86ac8a794b04b3c18606f8) Kq)
theorem nAT1:Window 2 13 6 42000000000000000 0 2138854 2349123 0 0 ⟨10000,27292789816,14508,28238639963,0,0⟩:=
 (Window.joinL (k:=2243988) (buy naW9 (slim19 0x10bd3c1c2fd7706d4c31211f0c82ae654485faec106542e417eba23b9cc5050caa4554a0204f81fb6800b32bb29c8ca9a6146c100013d17918a2670e88a2002698668ee5b7d08ef35080f6c) Kq) (buy naW9 (slim19 0x1957707c3eb2628cc3f79701b87ba0a0085311742800f8eb5c6e6ec380a3dfc3001594e99f4a8c39cc02c026d466f695b7d08fac9480f6c) Kq))
theorem nrg4:BoxSix19.Tariff.Valid 13 2 ⟨11,5492,4508,0,0,0,0,14508,2090523633⟩:=
 ⟨nqY6,by decide,by decide,by decide⟩
theorem nAT2:Window 2 13 6 42000000000000000 1 2138854 2349123 132178 168772 ⟨10000,29486054572,15486,29007125175,2090523633,14508⟩:=
 (buy naW9 (slim19 0x24aaba7059e0ca8d2554468d69af56400837b5ff380040ae4684f93a2de15b91000f6b6634e2f5b38aacd46f186c42d794b04b3c185d2ed) Kq)
theorem nAT3:Window 2 13 6 42000000000000000 0 2349124 2559393 0 0 ⟨10000,17183140000,10000,29006840000,0,0⟩:=
 (Window.joinL (k:=2401691) (buy naW9 (slim19 0xdd7e3862ac2105c747c61008c826718920558441081870815612004deeddc7819f7a2a020414d7b880065cb66e2727d323f4c66801214eeb59423e8c4bfc0751064ade8146e4d5ca066c88) Kq) (Window.joinL (k:=2454258) (buy naW9 (slim19 0x1b3df5e04646e33f2037de30106ec7a0085b1ad0b00156c8e0e4898a70f0e288001bb32b9ed68e5790cc402ba4686035e0145191b480f6c) Kq) (buy naW9 (slim19 0x225bff2049c323f0d5c3d5858ffca42008697a730001ccc4c8171f4d6ddeb2c0001c92300d9627d63e2880240c670b37973c1270c480f6c) Kq)))
theorem nrg5:BoxSix19.Tariff.Valid 13 2 ⟨11,10000,0,0,0,0,0,10000,2160360000⟩:=
 ⟨nqY7,by decide,by decide,by decide⟩
theorem nwe4:Done 2 13 6 42000000000000000 (131995*13) 2559393 2:=
 (Done.join ((((begin_rate nrg1 nAS6).step (m:=174989) Kq nrg2 nAS7).step (m:=173336) Kq nbN3 nAS8).done Dp Kq) (Done.join (((begin_rate nrg3 nAS9).step (m:=172541) Kq nbN3 nAT0).done Dp Kq) (Done.join (((begin_rate nrg4 nAT1).step (m:=168772) Kq nbN3 nAT2).done Dp Kq) ((begin_rate nrg5 nAT3).done Dp Kq))))
theorem na2C:InfoSix19 3 13 6 42000000000000000 41992492038022869 41954172175 ⟨6,22,3,1,2,88446⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,476,8047734,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nz87:Window 3 13 6 42000000000000000 0 1715935 1893314 0 0 ⟨10000,26971409050,14937,26960650646,0,0⟩:=
 (buy na2C (slim19 0x4723dc9c78a141d1548c0304080b4f338d12183040d790a06081014088bb41820466c84bf78d8f52b1da028a845d028022e8ec69729a998cb9f2d0031bfd5a35bb73c8d954020d886f5a9eff2121830afc80) Kq)
theorem nde6:BoxSix19.Tariff.Valid 13 2 ⟨11,7511,2489,0,0,0,0,14937,1974342786⟩:=
 ⟨nqX5,by decide,by decide,by decide⟩
theorem nz88:Blend.Twin 3 13 6 42000000000000000 1 1715935 1893314 132178 175499 ⟨40960000,110475157120666,61182041,110430954744035,8086908051456,61181952⟩ ⟨40960000,111563001511936,61546496,110962068131840,8135191086711,61546407⟩:=
 (Blend.purchase na2C (slim19 0x1779b1842784c099d56ae0fceb03c00c4a85ed8415a1bf081f9d606cbe99c07e7503ae67f7858599acf21188a3c20a04e56e160286eebcf1000679f256785fc8cd9ebaa0009a13ecd140dd2f64f861b30595658ec9bcbdb0871868) Kq Kq)
theorem nde7:BoxSix19.Tariff.Valid 13 2 ⟨11,7296,2704,0,0,0,0,15026,1986133515⟩:=
 ⟨nqX6,by decide,by decide,by decide⟩
theorem nB6L:Blend.Run 3 13 42000000000000000 1715935 1893314 ⟨11,7296,2704,0,0,0,0,15026,1986133515⟩:=
 (Blend.launch (begin_rate nde6 nz87)).extend (m:=175499) nde6 nde7 Dp Kq Kq nz88
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nz89:Blend.Twin 3 13 6 42000000000000000 1 1715935 1893314 132178 174458 ⟨40960000,111563749157376,61546752,110962440311890,8135202877440,61546496⟩ ⟨40960000,114625357234176,62595072,112486517616640,8273755359690,62594816⟩:=
 (Blend.purchase na2C (slim19 0x77b78330d27a43abea728672ce1cd0c8a8328e50e21201718c3186ecee940c1f84364a6e705eebe1a96b7182e6dd0d041d1316b2d865e70260b176431d6956456aae185cd8b82a4d50be7357b14a2985d000708a0f442d6329b44e69c162335e6262cc0aca6e5e129250541a27789072028f07bb84628c13e9f95a220c409adde881082104b3627407ff00247ec10c3de7c11b142401debc0891981b0e71d04254af286f6e0200e6d3435a6c0f7949ec19cb30775bc920c61883976f8f85eebc1ba0388c2d65a0d4296e415aab065a993c0a5148309fd1604e69c1735c6082524a0b0e068e118a30540b48608410827d45d083de7c12d243341ce3a08e54fe20d69b04398e0d0630c020126cc82d6580f34d39014a2807354a4609492036b10de04208019f7e8f81ce380c5c04d40c61805e788280528a02d5f64d02104015f240400c6180ab56d34042080547689a01082102616d7acea9f1aa816d42ad047a29716c619879f1e3400085f2f6ccb885a2204ed90011a340084018323cda8a323c6818da843b4d69b07cc18) Kq Kq)
theorem nde8:BoxSix19.Tariff.Valid 13 2 ⟨11,6709,3291,0,0,0,0,15282,2019968065⟩:=
 ⟨nqX7,by decide,by decide,by decide⟩
theorem nz9a:Blend.Twin 3 13 6 42000000000000000 1 1715935 1893314 132178 171536 ⟨40960000,114626461314564,62595450,112487067327197,8273789194240,62595072⟩ ⟨40960000,119147670503424,64143360,114738132058112,8478431442505,64142982⟩:=
 (Blend.purchase na2C (slim19 0xbbf7e52151fd05292afd893dec239d95143f5f80f15610e1a67c06359daf0a8fe82773c8f83f5f80f0fb638151fc05b6020e0547f170726be332b86c2f804be0173e3a2ad8c960406965c1a8005a560b9c792c0e193f8e000fde112acbd4449d0e0a65506adcdab7d58be1e86f928) Kq Kq)
theorem nde9:BoxSix19.Tariff.Valid 13 2 ⟨11,5842,4158,0,0,0,0,15660,2069941752⟩:=
 ⟨nqX8,by decide,by decide,by decide⟩
theorem nz9b:Blend.Twin 3 13 6 42000000000000000 1 1715935 1893314 132178 167395 ⟨40960000,119149548376120,64144044,114739126658840,8478481416192,64143360⟩ ⟨40960000,126839437066240,66945024,118812016640000,8848744141752,66944340⟩:=
 (Blend.purchase na2C (slim19 0xcf121041678329ad8a33ea4161d252001f5de7b7bd2225ee008630385180066216397f47a6072cea9800fb1accdad938f17a39278886ebb5990f80b3c18651a7) Kq Kq)
theorem nq8l:BoxSix19.Tariff.Valid 13 2 ⟨11,4502,5498,0,0,0,0,16344,2160360000⟩:=
 ⟨nqX9,by decide,by decide,by decide⟩
theorem nkZ6:Low 3 13 6 42000000000000000 1715935 1893314:=
 (((nB6L.extend (m:=174458) nde7 nde8 Dp Kq Kq nz89).extend (m:=171536) nde8 nde9 Dp Kq Kq nz9a).extend (m:=167395) nde9 nq8l Dp Kq Kq nz9b).finish Dp Dp Kq
theorem nz9c:Window 3 13 6 42000000000000000 0 1893315 2559393 0 0 ⟨10000,21668344000,12000,26942756000,0,0⟩:=
 (buy na2C (slim19 0x336dcb404c6ee83569375ffc0704c02008b8724d6003df3182cedfcc22a7ede580337240f737994cf2f68011c4856f3833da931bbcafc80) Kq)
theorem ndf0:BoxSix19.Tariff.Valid 13 2 ⟨11,8000,2000,0,0,0,0,12000,1972716000⟩:=
 ⟨nqY8,by decide,by decide,by decide⟩
theorem nz9d:Blend.Twin 3 13 6 42000000000000000 1 1893315 2559393 132178 186238 ⟨40960000,88754458733422,49152411,110357740924796,8080244736000,49152000⟩ ⟨40960000,92528858816512,50835456,111227309244416,8159296401420,50835045⟩:=
 (Blend.purchase na2C (slim19 0x22e345983169a16246ca5306d68f39a0087a2ff54800b4e281ba1aefd70ff8cb80094949e9575c065c1e400fd05712b8ec9bcc5a6871868) Kq Kq)
theorem ndf1:BoxSix19.Tariff.Valid 13 2 ⟨11,7589,2411,0,0,0,0,12411,1992020436⟩:=
 ⟨nqY9,by decide,by decide,by decide⟩
theorem nz9e:Blend.Twin 3 13 6 42000000000000000 1 1893315 2559393 132178 182892 ⟨40960000,92530895099128,50836364,111227778375067,8159315705856,50835456⟩ ⟨40960000,100869472411648,54554624,113148868390912,8333960252751,54553716⟩:=
 (Blend.purchase na2C (slim19 0x29b019f4415cc0c43e8921057308d8c317d8fe1dadb8151e483ee6c4c1ede6010765cc5f800917c6182ebdc40adf954800a93544b5772356e4bd213445aa418ec9bcc416871868) Kq Kq)
theorem ndf2:BoxSix19.Tariff.Valid 13 2 ⟨11,6681,3319,0,0,0,0,13319,2034668677⟩:=
 ⟨nqZ0,by decide,by decide,by decide⟩
theorem nz9f:Blend.Twin 3 13 6 42000000000000000 1 1893315 2559393 132178 176233 ⟨40960000,100871999824102,54555751,113149450670918,8334002900992,54554624⟩ ⟨40960000,111221753823232,59170816,115533887295488,8550769866862,59169689⟩:=
 (Blend.purchase na2C (slim19 0x2bf8aa8049f2a0c186a4a127ca1a6b4e44248270ab761ddd1ed99e38c6ff7e0107fc78b9800d2cfa2b053b31e6cfb0d001353fc688203ff2a5c9424ac69c1c9ce9ccddd807cc18) Kq Kq)
theorem ndf3:BoxSix19.Tariff.Valid 13 2 ⟨11,5554,4446,0,0,0,0,14446,2087603223⟩:=
 ⟨nqZ1,by decide,by decide,by decide⟩
theorem nz9g:Blend.Twin 3 13 6 42000000000000000 1 1893315 2559393 132178 169131 ⟨40960000,111224086129312,59171856,115534687905210,8550822801408,59170816⟩ ⟨40960000,120774879526912,63430656,118813184716800,8848867966098,63429616⟩:=
 (Blend.purchase na2C (slim19 0xdb1d37417a092548387ebcf71f0e2a0a0a36dee65b5a24a600869c9b7680079fc0896921361afa94a800e94c14f232963c3241a3ec465fe293abc0bd04c66c88) Kq Kq)
theorem nkZ7:Low 3 13 6 42000000000000000 1893315 2559393:=
 (((((Blend.launch (begin_rate ndf0 nz9c)).extend (m:=186238) ndf0 ndf1 Dp Kq Kq nz9d).extend (m:=182892) ndf1 ndf2 Dp Kq Kq nz9e).extend (m:=176233) ndf2 ndf3 Dp Kq Kq nz9f).extend (m:=169131) ndf3 nbN3 Dp Kq Kq nz9g).finish Dp Dp Kq
theorem no2T:Low 0 13 6 42000000000000000 (131995*13) 2559393:=
 by
 apply pack Dp
 intro t ht
 change 3≤t∧t≤6 at ht
 obtain⟨h₁,h₂⟩:=ht
 interval_cases t
 · exact nwe5
 · exact nwe6
 · exact nwe7
 · exact nwe8
theorem no2U:Low 2 13 6 42000000000000000 (131995*13) 2559393:=
 by
 apply pack Dp
 intro t ht
 change t=2 at ht
 subst t
 · exact nwe4
theorem no2V:Low 3 13 6 42000000000000000 (131995*13) 2559393:=
 (Low.glue nkZ6 nkZ7)
theorem ngf0:naa5 13 6 42000:=
 by
 refine conclude (j:=2559393) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨7372,4432,7457,136,2570680,180839120770740⟩,⟨3584,2158,3630,66,2594352,10162183987662⟩,⟨1747,1057,1771,32,2622122,580867258766⟩,⟨894,549,905,16,2681374,41313953502⟩,⟨744,465,757,13,2859307,21081372391⟩,⟨489,323,500,8,3199250,4629089040⟩,⟨5741,4088,6150,100,3387434,113510746964253⟩],by decide+kernel⟩
 exact⟨no2T,fun _=>no2U,fun _=>no2V⟩
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq0u:Hexa18.Net 132178 11 3547 4519 967 0 0 0 15486 2160385925:=Hexa18.naa4 0x2801cd34400001e3f00c00812cc000009c4020012e6dc00001e3f01400b86500a2c12e3004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e60080023490469c078e004000ab70000011a2 Kq
theorem nq0v:Hexa18.Net 132178 10 1620 1567 1268 1250 1009 0 16344 2160360000:=Hexa18.naa4 0x34024b0b80fa0280a0740441e4815006e1a02c019c13009c42981004001e7bc000004e2014007882400001fec00400173ac000006a200c00358140df01aaf008001e2b02c0411ca0040009f300000132a Kq
theorem nq0x:Hexa18.Net 132178 9 1578 3768 470 714 1000 0 16666 2202878548:=Hexa18.naa4 0x40026678000003e801400a421800001740004001f5f0000004e2004001a910049c05be00400190f8080805be00c003f1c84060113a0040010a90230405be004000ba0000000fd0 Kq
theorem nq0y:Hexa18.Net 132178 8 1 5819 0 0 1340 160 17640 2331619920:=Hexa18.naa4 0x40022be4000004ec0100081ae009ac14f0004001e81807a8053c00c0051da4338c0fb400400175b014f4053c0080021d405d6c0a78004000e4b800000a79 Kq
theorem nq0z:Hexa18.Net 132178 12 7511 2489 0 0 0 0 14937 1974342786:=Hexa18.naa4 0x4002e5d80000027101c011fef80000138800c006bda0000009b900c006b63c000009c4004001ec04000003e8004001ec04000003e800400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 Kq
theorem nq0A:Hexa18.Net 132178 12 7334 2666 0 0 0 0 14963 1983944174:=Hexa18.naa4 0x4002eb600000027101c01225b000001388048028c07800003a7300c006c650000009c4004001eec8000003e8004001eec8000003e80040019cc0000004e200c003d8580000138803800d19e8102485b1014004a3700a602ee20040009c4000001388 Kq
theorem nq0B:Hexa18.Net 132178 12 7271 2729 0 0 0 0 14949 1987598670:=Hexa18.naa4 0x4002ed580000027101c0123378000013880080048c380000067d00c006cc38000009c4004001efc4000003e8004001efc4000003e80040019dbc000004e200c003db4c0000138803800d35781644848b014004a9580e502e250040009c4000001388 Kq
theorem nq0C:Hexa18.Net 132178 12 7207 2793 0 0 0 0 14935 1991274561:=Hexa18.naa4 0x4002ef580000027101c0124178000013880480291c0800003a5700c006d238000009c4004001f0c4000003e8004001f0c4000003e80040019ebc000004e200c003de4c000013880240088fc812505475014004af5812502d650040009c4000001388 Kq
theorem nq0D:Hexa18.Net 132178 12 7143 2857 0 0 0 0 14921 1994952401:=Hexa18.naa4 0x4002f1580000027101c0124f78000013880480294a1800003a4900c006d838000009c4004001f1c4000003e8004001f1c4000003e80040019fbc000004e200c003e14c0000138800c002e09807701be7014004b55816502ca50040009c4000001388 Kq
theorem nq0E:Hexa18.Net 132178 12 7079 2921 0 0 0 0 14907 1998641347:=Hexa18.naa4 0x4002f3580000027101c0125d780000138801800dd2b80000136900c006de38000009c4004001f2c4000003e8004001f2c4000003e8004001a0bc000004e200c003e44c00001388024008b3c81a5052f5014004bb581a502be50040009c4000001388 Kq
theorem nq0w:Hexa18.Net 132178 12 6952 3048 0 0 0 0 14878 2005978127:=Hexa18.naa4 0x4002f7500000027101c012794000001388024014ea3800001d0f00c006ea20000009c4004001f580000003e8004001ef80000003f8004001a2b8000004e200c003ea400000138801c006e0881aa43f5d014004c74022402a680040009c4000001388 Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq0F:Hexa18.Net 132178 12 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x2c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nq0G:Hexa18.Net 132178 12 6587 3413 0 0 0 0 13413 2039083803:=Hexa18.naa4 0x58044495400003465050038f11c0000346501800f94e80000117700c0070c58000009c403801d448800003465010007530000001177004001a86c000004e200c003fb5c0000138803800fe5f86e6467db014004e978391026210040009c4000001388 Kq
theorem nq0H:Hexa18.Net 132178 12 5805 4195 0 0 0 0 14195 2075820067:=Hexa18.naa4 0x40032be00000027101000b573400000b1704802e8b64000037730040026ee0000003470040021958000003e8030015f9000000377300c004c3880000106300c0042004000013880380102f48ab7c64cd0040010a28153005cb0040009c4000001388 Kq
theorem nq0I:Hexa18.Net 132178 12 7296 2704 0 0 0 0 15026 1986133515:=Hexa18.naa4 0x4002ec900000027101c0122e000000138800c006c9e0000009c400c006c9e0000009c4004001ef60000003e8004001ef60000003e80040019d58000004e200c003da200000138800c002d24004401c80014004a7000cc02e700040009c4000001388 Kq
theorem nq0J:Hexa18.Net 132178 12 6709 3291 0 0 0 0 15282 2019968065:=Hexa18.naa4 0x400301800000027101c012ae680000138800c00700e8000009c400c00700e8000009c4004001fd18000003e8004001d8b800000449004001a684000004e200c003f5a4000013880240091bd831704e9f014004de083170278f0040009c4000001388 Kq
theorem nq0K:Hexa18.Net 132178 12 5842 4158 0 0 0 0 15660 2069941752:=Hexa18.naa4 0x40032a240000027101c013ac380000138800c0075230000009c400c0075230000009c40040021830000003e8004001ba70000004e200400198700000056a00c0041e480000138802400a0fb067a044760140052f5067a01d660040009c4000001388 Kq
theorem nq0L:Hexa18.Net 132178 12 4502 5498 0 0 0 0 16344 2160360000:=Hexa18.naa4 0x1c0159a600000138801c013d7100000157a00c0080e38000009c400400249d8000003e801400c62701374109d004001e450000004e202c011b2902e783f4200c004ca0817580fa402400b8890bb6034c2014005acf0bb600db2004000abd000001196 Kq
theorem nq0M:Hexa18.Net 132178 12 8000 2000 0 0 0 0 12000 1972716000:=Hexa18.naa4 0x2c023668000001770004002f4400000025800c0080e80000007d00040026d18000002ee01c00f230000001770004001e460000003e8004001a2c0000004b00040015f90000005dc0040011940000007d0004000ea60000009c40040009c4000001388 Kq
theorem nq0N:Hexa18.Net 132178 12 7589 2411 0 0 0 0 12411 1992020436:=Hexa18.naa4 0x58045c1000000307b05003a2dd00000307b0080054de00000056304002639180000307b008004438c000006ed004001eacc000003e802801014dc0000307b02000adc640000307b03800f8808201c6bc5004000ea60000009c40040009c4000001388 Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq0O:Hexa18.Net 132178 12 6681 3319 0 0 0 0 13319 2034668677:=Hexa18.naa4 0x580445f5c00003407050038fbd00000340704802ecd680000340704002572780000340703801d4d580000340700c005824800000cf7004001a6f4000004e202000a95740000340703800fdd28670c6839014004e0a83330273b0040009c4000001388 (by decide+kernel)
theorem nq0P:Hexa18.Net 132178 12 5554 4446 0 0 0 0 14446 2087603223:=Hexa18.naa4 0x1c0163d600000115e01c0140ab8000013880240174b9400001c3701400bcc400000115e0040022130000003e801800afc8000001c37004001974000cc058600c0042bc80000138801c00823685f8c31e90140054a5079a01a060040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem na2D:InfoSix19 0 14 6 42000000000000000 42000000000000000 41957974909 ⟨6,13,4,1,1,88279⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,227,3840964,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA0d:Window 0 14 6 42000000000000000 0 1847930 2621003 0 0 ⟨10000,32971085064,15486,31628565175,0,0⟩:=
 (buy na2D (slim19 0x35b76e20583b8ba661bc6a518031d92008ca737f4005594356582030d098248e8041a6813555df208fa94012cc85ae6a318e560ebcafc80) Kq)
theorem nrl4:BoxSix19.Tariff.Valid 14 3 ⟨11,3547,4519,967,0,0,0,15486,2160385925⟩:=
 ⟨nq0u,by decide,by decide,by decide⟩
theorem nwj0:Done 0 14 6 42000000000000000 (131995*14) 2621003 3:=
 ((begin_rate nrl4 nA0d).done (by decide) Kq)
theorem nA0e:Window 0 14 6 42000000000000000 0 1847930 2621003 0 0 ⟨10000,35175107744,16344,32089360000,0,0⟩:=
 (Window.joinL (k:=2235747) (buy na2D (slim19 0x1ae1c0ea2ee8f0a479a0a119758390449a85dd1c1069cfdc1774624409dbbb43a3b3cba02084d822e800c0ae22a2005c20a39ed7001035c2dd878f8580f080191060bafa843b4ea8a87cc18) Kq) (Window.joinL (k:=2332061) (buy na2D (slim19 0x428176c87805e207648643a8c40fd5eb3e1c8ac87b857470de7b43c2ddb506c5041d4c7f9834b170e410534199d586ede7e10c710035da6cdc609aa1a22c6b22ed690cac30e616aff06237fd40afa4c2f872dc054e4e16f93a1028fbc0b17704a13c28855922b60983982934615c492f413cfe3ec2320f0982ce4d10d52048fdd4d080ce022fd89543d79a10befedc1d46208001e8a0de7b03d0addc06962c1d0d2b2c31c400dcc0960176b40689b4890afa4831740bc051f781752831c260e60af8a222119070525ed09080ce0268ecdd03a8c4120262141a58a0865b18c0bb5a03e96bde051f781d2acbc02320c0d9fb81c0ea300665512805dad03073619023208173a8d580bb580b51ffa002ed61f2aa823290c3f18aa148882ce03000b0fe06cc1a282d12d0450015bae14c50c5fab3870033a0667a8b5a37cf5e487cc18) Kq) (Window.joinL (k:=2380218) (buy na2D (slim19 0xe6898371a4ea0717ca4c8cf1dc37da5d6865e341b7b4190321bd0d84b57c18a3086a5e6a48c1c10344bb3505f34e19b4290a2ec4a0ca1490816f770634412a8b464430bf14ac5886817ee24242b6d70bbe6dda154bd85c2e8538a70782d34fd7c51d8216297576281640adc438213a038551ef61899aac29ae13d04b29c1466769c24bf109fb02e311f4a04e1708908c4e0262b3af0447b612a5a2f62167e091aead6104908471905487ef1422adb1d03dcd010e7a8dc1e10b083c5ad70e9d7040283288719481f37455c371ea0f2d86481ab98075fdf250cf1d839494988643781bcaa6a4307040d78ba761762506864d720b4640328403d856dac186c055829c1e0bcb9ff4140b205b0f989099aa82be44390497e01522325c231380a2a181610b3f04e21abe07ef10257e5a903c21411f8dc981c652089ae04e0d5cc041d97bb0643781f7685702ec480f050f4015b6a072a487c0a059036aa3540497e01a102ce02167c0c6e598c0f08405ef5c6c06ae602d6a83102ec4815c78790140b00a7be3b80859e051268580357302780db70140b0135f4e1006ae409945a7801ab8004ff8202a2984a0aa1f8750d0f400061377bdd562659bab7ac00132bd91b99058f4267c076a06756f979fc0d5ca06a400) Kq) (Window.joinL (k:=2428375) (buy na2D (slim19 0xcadd96d171238577439089e33c24ca597041eae0ef8ce421a5df05d1238609e33821f0661834bbc0bb241380d2ee001c11365301fc751a038737a8be00065d79feec938832ef6fc8011c94fb3c4b3013e4540751064f3f95a5c0d2ed866c88) Kq) (Window.joinL (k:=2476532) (buy na2D (slim19 0x1804d85e2b9c30922b46b105a9032a30328573840f01367815ce00016f364a244f5c8da020774b8018007a3cab1814ee359ee73d00135165795825b4089fc0776465f6393abc0da0ac66c88) Kq) (Window.joinL (k:=2524689) (buy na2D (slim19 0x13110cf42262c051cbe6f0898b001070ce6ba0006e0216c116b48da72454800e5b4fe30a82b3b426c069905c0078605c4ce4e45cc9b) Kq) (buy na2D (slim19 0x56c0a6209cb741729a5f4272dc0015b7c1a2f90b915a010806ef97800b3546b6eb24a0e2c6a7e00177472d11b7fdae6004076a0674b78f4e08eb10c66c88) Kq)))))))
theorem nrl5:BoxSix19.Tariff.Valid 14 4 ⟨10,1620,1567,1268,1250,1009,0,16344,2160360000⟩:=
 ⟨nq0v,by decide,by decide,by decide⟩
theorem nwj1:Done 0 14 6 42000000000000000 (131995*14) 2621003 4:=
 ((begin_rate nrl5 nA0e).done (by decide) Kq)
theorem nA0f:Window 0 14 6 42000000000000000 0 1847930 2621003 0 0 ⟨10000,37653946520,16666,32933106932,0,0⟩:=
 (buy na2D (slim19 0x2c5ed75c4a6fc436c488a81278703d2008a8ff7a80023e739ec95b6b887ba9b68018436893b1035cf24300153c60aea9ce9cd29bd07cc18) Kq)
theorem nrl6:BoxSix19.Tariff.Valid 14 5 ⟨9,1578,3768,470,714,1000,0,16666,2202878548⟩:=
 ⟨nq0x,by decide,by decide,by decide⟩
theorem nwj2:Done 0 14 6 42000000000000000 (131995*14) 2621003 5:=
 ((begin_rate nrl6 nA0f).done (by decide) Kq)
theorem nA0g:Window 0 14 6 42000000000000000 0 1847930 2621003 0 0 ⟨10000,41103638624,17640,34381599360,0,0⟩:=
 (buy na2D (slim19 0x26c910e4449b0233227a50b7591f02a0089716151801acfbb93c71aa174e1e67801e84b12f60ba29e9eb4041806b07ab33d511269c7cc18) Kq)
theorem nrl7:BoxSix19.Tariff.Valid 14 6 ⟨8,1,5819,0,0,1340,160,17640,2331619920⟩:=
 ⟨nq0y,by decide,by decide,by decide⟩
theorem nwj3:Done 0 14 6 42000000000000000 (131995*14) 2621003 6:=
 ((begin_rate nrl7 nA0g).done (by decide) Kq)
theorem naF8:InfoSix19 2 14 6 42000000000000000 42000000000000000 41957974909 ⟨6,26,7,2,2,88302⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,260,4389673,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAZ1:Window 2 14 6 42000000000000000 0 1847930 2043119 0 0 ⟨10000,28945751836,14937,28934993432,0,0⟩:=
 (buy naF8 (slim19 0xbb3869b224ac85716ce10f965c284ebee8703aa128d1f9a31e13087c458f15d2883db07a2095a3c1bd7c14c3e5960c7ecc6a18f0905988fe7095a382863582031e1412b49c640c78667654fd0e88b57b9a2058642aec3001cd5fb491016a062df354003874ad09ab7df9cdf7802d2889c6a649f2d2b470afc80) Kq)
theorem ncN1:BoxSix19.Tariff.Valid 14 2 ⟨12,7511,2489,0,0,0,0,14937,1974342786⟩:=
 ⟨nq0z,by decide,by decide,by decide⟩
theorem nB8R:(Start 2 14 6 42000000000000000 1847930 2043119 2 ⟨12,7511,2489,0,0,0,0,14937,1974342786⟩):=
 begin_rate ncN1 nAZ1
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nAZ2:Window 2 14 6 42000000000000000 1 1847930 2043119 132178 175499 ⟨10000,29086663604,14963,29050210088,1974342786,14937⟩:=
 (buy naF8 (slim19 0x18d75f084a5e50c076ee223b2685d1b220111acc2cfe7eb082e3615b84bf43e7830a7901de1dbf5850b1e018e214426cfb0746b17212a441643292108f0f09c17cc4844839ff0b27bc20c35830534ae0fa47da626abf0774e65c11d93838c885f882e341afc8be83b7ea0ccf26981ac5d061302fe0be6282e122768534ac15d9f1a823b260a6239620edfb04f407f105f318260c60c823b24127793300be620925783e02f9926d58f09f3e32c615a6e577f698d4a0e031e0c866811e7801e7f6922aac296f505fdf00412ff55c73cc3ba2c6c833588deff6db5cd355f4afc80) Kq)
theorem nrk6:BoxSix19.Tariff.Valid 14 2 ⟨12,7334,2666,0,0,0,0,14963,1983944174⟩:=
 ⟨nq0A,by decide,by decide,by decide⟩
theorem nAZ3:Window 2 14 6 42000000000000000 1 1847930 2043119 132178 174782 ⟨10000,29093786860,14949,29094064040,1983944174,14963⟩:=
 (buy naF8 (slim19 0x18d5fb684a1530bd855aa22dcc85a31db99057842ad30bb47a04e1448293838a6d09945fdf1a2598482f1c38bfbe421e3e174572820fdc15dc273870765c324116e68370861b07a04c1984fc04344b20bd0c33c15ca10579741d08b73828c7d848344b413353460116e6095ba50e045b928e29a4f5ed76acf58723bce48aa227a191e08867f0c8e80202ca1792cda89e3d04940042f8103830b46313a58834b48e41a70db6939c34afc80) Kq)
theorem nrk7:BoxSix19.Tariff.Valid 14 2 ⟨12,7271,2729,0,0,0,0,14949,1987598670⟩:=
 ⟨nq0B,by decide,by decide,by decide⟩
theorem nAZ4:Window 2 14 6 42000000000000000 1 1847930 2043119 132178 174578 ⟨10000,29101434404,14935,29138174732,1987598670,14949⟩:=
 (buy naF8 (slim19 0x17d539f6479590b5cb06f21afc8567a1288fca642909b2e075e72136caac236bdb092b1fe21943d8450855b8b946c2061932c543760f233df825e5d070d4ad210d7e834624df075e74183f89103287a0b33feac150dd052d8e36086bf827279ff83287c12f3219810d7e094aecd20435f28783fa326cf9a91826534b2e2ffe5b6f7d608863c79b4001cac8a8d693ae387a001780409aecd971015ad3650837a48ef877259052f2e0afc80) Kq)
theorem nrk8:BoxSix19.Tariff.Valid 14 2 ⟨12,7207,2793,0,0,0,0,14935,1991274561⟩:=
 ⟨nq0C,by decide,by decide,by decide⟩
theorem nAZ5:Window 2 14 6 42000000000000000 1 1847930 2043119 132178 174371 ⟨10000,29109081948,14921,29182308812,1991274561,14935⟩:=
 (buy naF8 (slim19 0x5fafc8a91bc442c762ee480fc2148d24643a0b10971900b19cc0844fa6170b49441f43fde44d6420e1158f0203f10649caad0ce6082cd4c2b84d64414520e5019cc209bcce9406731367507fbae4bb33fd86a9b8fe15d08a3429e058667c01c801f7332353cd522707cab500446197f7f5e9ac1e8d0a39389018779b2cd35904afc80) Kq)
theorem nrk9:BoxSix19.Tariff.Valid 14 2 ⟨12,7143,2857,0,0,0,0,14921,1994952401⟩:=
 ⟨nq0D,by decide,by decide,by decide⟩
theorem nAZ6:Window 2 14 6 42000000000000000 1 1847930 2043119 132178 174164 ⟨10000,29116729492,14907,29226576164,1994952401,14921⟩:=
 (Window.joinL (k:=1946805) (buy naF8 (slim19 0x5cf164f91688c29411210775f2120cc3b231bcf07c3542213e53834ba7de0775f4178a49b427ca60adc784009f294d35fea02d89746c6a6bcd6aa9a65ad07ff603867750e50023c51b6572788d817067200532fc6ecd9d07530f68a4a34987d98ef9913e530b5b5e) Kq) (Window.joinN (k:=153171) (buy naF8 (slim19 0x5d1a55291688c29562348775f21217b42631bcf07c915e913e53834ba7de0775f4178a49b427ca60adc784009f294c8afa1f5f23f9144a6c36c02f91313ee736038679d1490023d12d382309160b6d9760052def2ad2c2522ddecca4998984828ef9913e530b5b5e) Kq) (buy naF8 (slim19 0xb1a534e1aa792eba9455562f8502561074089d5beb8dd196008459bd0e80093b9510d5e82d6de704600165d67ec4fff2981fc94475070f0e8c54dcd53cc790e5) Kq)))
theorem nrl0:BoxSix19.Tariff.Valid 14 2 ⟨12,7079,2921,0,0,0,0,14907,1998641347⟩:=
 ⟨nq0E,by decide,by decide,by decide⟩
theorem nAZ7:Window 2 14 6 42000000000000000 1 1847930 2043119 132178 173956 ⟨10000,29129649800,14878,29314617524,1998641347,14907⟩:=
 (buy naF8 (slim19 0x63f10c5130b9c3154da0c95f1e18589db849c350c0373692446e85ed4e0e91d60c2ec747508c4561712192a44ed10b60554921dbc859bd20410a07c2c3c07248298e15cccd7e4016d0abddbf01f70a854aacd50f6aec29b3a42078ec6148904f43b4090a1c2f331d05884f9f3e50e355c272ed6446f3fe13472298366a5097b84731a9a684a9c4018cffcc24ae9680659361207ad1a3194108dc24a6182f4845a44bf8bca3c22343cf45be6e10cb5fb42cbdd083e75d115c42840badce8a94ac1fc1b09c523a60f93450e27e7907a30a371359083be4f87895f1c1d59b50c488de0e60e34623115070ab94b10ede8372a12588298c1b006bb43ee160d3685aa1e3b10676c9d60e82c832958cf86f3fc18bc30083534e0c2a0cbe1964d05fe5ece0c17a82f4456485be6c174e60c02b8860b7f1858148e905ac747209ac882cd2b558488dc1625009821dbe0af26da20fb85056a474b0741682ae3bc603534c153f4cac182f60a88bfc40ae21053a27e804d6482989837021dbc14a607e00e82e0a4641c6060bd051e13ad026b2828d2ed300e82c14600c1004d660a2e0baa013594127db07e878255a6662b789ca747dde62f61f86538c06001e471fdf7822bdcef144a804891a83bc498b508d44a445492f7688380535904afc80) Kq)
theorem nrl1:BoxSix19.Tariff.Valid 14 2 ⟨12,6952,3048,0,0,0,0,14878,2005978127⟩:=
 ⟨nq0w,by decide,by decide,by decide⟩
theorem nB8S:(Start 2 14 6 42000000000000000 1847930 2043119 2 ⟨12,6952,3048,0,0,0,0,14878,2005978127⟩):=
 (((((nB8R.step (m:=175499) Kq nrk6 nAZ2).step (m:=174782) Kq nrk7 nAZ3).step (m:=174578) Kq nrk8 nAZ4).step (m:=174371) Kq nrk9 nAZ5).step (m:=174164) Kq nrl0 nAZ6).step (m:=173956) Kq nrl1 nAZ7
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nAZ8:Window 2 14 6 42000000000000000 1 1847930 2043119 132178 173545 ⟨10000,31532963080,15486,31167511100,2005978127,14878⟩:=
 (Window.joinL (k:=1946805) (Window.joinN (k:=152861) (buy naF8 (slim19 0x35a2b4d0aeb3419fe0f1453db20c9679c8282e5061794051337982f248fe092bfc16c9333c45e160b01b2582131705504e730fb9182906389076cbc13c9838437e76098a7b101a347049985fa0c3aa8237af3005ad84111be4d429eda0841159a1337903fc4c8008bc281ed3e2f03ee440eed72041bf3a073e67b40c3ab038644b6053db81b86b5c822f0c0d7caff00df9e06a300a4053db0348065401bf381a17254006fcc5eccadd50fb27954d40c8374d44d8003b7ef3a9c6b43b5fae9a000e995c0af094f14f964a784c6a2cf5eac64b5b0468a1f) Kq) (buy naF8 (slim19 0x8dcadf6148f51d3ae547c0b2a9aafc00172b4f8562f5f896008343852300034a2ed2d08c1879df2e3800b53d214583a44c80f926b5865f33794b04a47a05d2ed) Kq)) (Window.joinN (k:=142519) (buy naF8 (slim19 0x3435e0d8a94c418efff044fab60be4fd242558505aa6d2c116d882b1ff5c08176c147df2383bc0a09ba739a1b62f049d99610c72c82308831059a0c10a0a08827d5a07e703b8116d903c3cbb90778181cce6a1831cb40dd9550813eae06b4615a0778103461af5027d5819d5623009f545b7a1f49122d2ed174088369452f800397e6c3e6d7e1eaec7bd800e458be28911a7236a0a76b06a1865d67fcb341c68a1f) Kq) (Window.joinN (k:=152861) (buy naF8 (slim19 0x2437c7a85de8c97c688c4ff0caf138c00838e118900052f3073e63698df021f08011f6ed1b4f857e6253ce79e870c385d67fcbbd106b6f0) Kq) (buy naF8 (slim19 0x24d9160056d8c96e10a02dfd4e05bbc00836c1d8a800416e4879dabc9432d83c800eccbb15852d0cbb8e1272d86e09e794b04adb1463b03) Kq))))
theorem nbN4:BoxSix19.Tariff.Valid 14 2 ⟨12,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq0F,by decide,by decide,by decide⟩
theorem nAZ9:Window 2 14 6 42000000000000000 0 2043120 2235747 0 0 ⟨10000,26610044140,13413,29711885636,0,0⟩:=
 (buy naF8 (slim19 0x15ddd46a3e6f308ecee631769a838121cc07cde4156fd0ac1f37a74039680ffd3b407a202067d82bc0022bc2b82a05e2425658d1003d2d6fc9b7130382de002e688a870656225382bcafc80) Kq)
theorem nrl2:BoxSix19.Tariff.Valid 14 2 ⟨12,6587,3413,0,0,0,0,13413,2039083803⟩:=
 ⟨nq0G,by decide,by decide,by decide⟩
theorem nA0a:Window 2 14 6 42000000000000000 1 2043120 2235747 132178 175595 ⟨10000,31532963080,15486,31167511100,2039083803,13413⟩:=
 (Window.joinN (k:=153886) (buy naF8 (slim19 0x96522341678321a8543be395eb64680018add596396331c6008384dedf80045d4c64be4edc4102d39800e6a3e072e8bc2bf4e106f18691a3794b04b3c18606f8) Kq) (buy naF8 (slim19 0x24c4698856d8c91071c8ed4073b0e7400836b42888003f63c07bd40258dce6b9000e83d9ba9764d64376126f186c80b794b04adb14606f8) Kq))
theorem nA0b:Window 2 14 6 42000000000000000 0 2235748 2621003 0 0 ⟨10000,28467122100,14195,30152720804,0,0⟩:=
 (Window.joinL (k:=2428375) (buy naF8 (slim19 0x93613721a582841e4cbb8b4a5c1d1ced604b44e0cb16bca1e1b9057673920b4a582562be483c3741054cdcc0f0de23c9c933b671c031320385191af3800b817eb9a80c1e955673900136ae6b452a86bbc924025f8652e35b7d08f0dcc7e6d0) Kq) (buy naF8 (slim19 0x1db800344389a31dfd3660b8a165d120085da27ec0015324ce84c62e638b059c80174fb403755af1ddcc40219064caa5b7d090e2687e6d0) Kq))
theorem nrl3:BoxSix19.Tariff.Valid 14 2 ⟨12,5805,4195,0,0,0,0,14195,2075820067⟩:=
 ⟨nq0H,by decide,by decide,by decide⟩
theorem nA0c:Window 2 14 6 42000000000000000 1 2235748 2621003 132178 170615 ⟨10000,31532963080,15486,31167511100,2075820067,14195⟩:=
 (Window.joinL (k:=2428375) (buy naF8 (slim19 0x250295006184caaf3c716266a3f35540083ab11bb80053aafe0c4e713bc1feb480128f6d09c10dfabc619072d86d8af5de1bcc3090606f8) Kq) (buy naF8 (slim19 0x9cdbdaa1a73b2cc9d625bb48390454002bf93087029c509e0083f1a1c20006a0d06e3c10ff94221b28016025dd13e76d449ee0e72046d7c05de1bcd39d0606f8) Kq))
theorem nwi9:Done 2 14 6 42000000000000000 (131995*14) 2621003 2:=
 (Done.join ((nB8S.step (m:=173545) Kq nbN4 nAZ8).done (by decide) Kq) (Done.join (((begin_rate nrl2 nAZ9).step (m:=175595) Kq nbN4 nA0a).done (by decide) Kq) (((begin_rate nrl3 nA0b).step (m:=170615) Kq nbN4 nA0c).done (by decide) Kq)))
theorem na0S:InfoSix19 3 14 6 42000000000000000 41991809496024948 41949784405 ⟨6,24,3,1,2,88501⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,559,9454680,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nz9q:Window 3 14 6 42000000000000000 0 1847930 2025492 0 0 ⟨10000,28945751836,14937,28934993432,0,0⟩:=
 (buy na0S (slim19 0x286fa35244ad011e88b601e0bb07cd14f88ce0703534db3c55d841605872a2256808bd46120ce070341e96d044ad011d08214112b47d0dbbf526b8b35f9a040b43da52802985cc55f9477b226b18d0036b8f29a02694fd438801e8486ead8f6ec1350acafc80) Kq)
theorem nz9r:Blend.Twin 3 14 6 42000000000000000 1 1847930 2025492 132178 175499 ⟨40960000,118562076935964,61182041,118517874586220,8086908051456,61181952⟩ ⟨40960000,119698094260224,61546496,119097271009280,8135191086711,61546407⟩:=
 (Blend.purchase na0S (slim19 0x2ab5c544497e5149019742346e09e2aef090e74c4beac71c8159424602ec03dbc111658d0b1d65b884d8f520df6b83f432f4869d4a1e0d32f831f9c0e3c8dc41784986b956108b062432a41c8c5250017bf4f12263770b169eab11a37052702100815942617d2283acb6117d4f221a75207f85edf0bc248399c33985250019c3353c2346e0b62b8520eb2d04f765db05e1202239ea182346c0ea944000bc2406c7826602f0916377fa03c5493c07c71c7acb80766ba6e160c8b12de128024adb2d5d466637cb38c2003b58f5a08a41eb5cc1c628208a837ac82e531bbcafc80) Kq Kq)
theorem ndf4:BoxSix19.Tariff.Valid 14 2 ⟨12,7296,2704,0,0,0,0,15026,1986133515⟩:=
 ⟨nq0I,by decide,by decide,by decide⟩
theorem nB6O:Blend.Run 3 14 42000000000000000 1847930 2025492 ⟨12,7296,2704,0,0,0,0,15026,1986133515⟩:=
 (Blend.launch (begin_rate ncN1 nz9q)).extend (m:=175499) ncN1 ndf4 (by decide) Kq Kq nz9r
theorem nk87:Blend.Twin 3 14 6 42000000000000000 1 1847930 1937992 132178 153318 ⟨40960000,119698875743232,61546752,119097677023880,8135202877440,61546496⟩ ⟨40960000,122899048660992,62595072,120760306810880,8273755359690,62594816⟩:=
 Blend.purchase na0S (slim19 0x1ca729bc31ef80d88c773177fc065f06c60b03e42fcd8778523f21651a2c6262fa0a5e5956119fd04ca052a8813ec23279c1c3abf6100010c01a6fc07367e6c0bbfe0336ba2c8523f01694bd7c233fa09bc376e0eafd041afc6a05dff01c43d9b8233f80c41c04c0bbfe0581283002eff1464c876f3e0b6a1ba16a3d324f2ed32ff9e08878f37760008aa3a9295d3c41ab236500115649fd58c53d3468ce2de86804b9f3524d37e07cc18) Kq Kq
theorem nk88:Blend.Twin 3 14 6 42000000000000000 1 1937993 2025492 132178 142748 ⟨40960000,119698875743232,61546752,119097677023880,8135202877440,61546496⟩ ⟨40960000,122899048660992,62595072,120760306810880,8273755359690,62594816⟩:=
 Blend.purchase na0S (slim19 0x1d6a20d6338510e26bc9318bac06cc37400bd97c34289c085aacc18f7ce1a2b46d0bedafca149ba05afc15009c9ec2b4585204a30414869bca2308909b54b25107c80493ae3807ba5c226618b439b3c10179c481aca5077e3c140c5d603786d4c05aacc198ee268293740badd768128c1054a9463083e4025f72d3039b3c110b86e818bac07afd3480a4dd03774b7f041f201926963018bac0b95098c083e4057b7a92020f916f00faba65d3ac54e167a3bca2a5a90aefe0c87a1b6d70008d44070267e2375e3f2d801254d88df58babf69e8e322c69389a296c0d652c7cc18) Kq Kq
theorem nk89:Blend.Twin 3 14 6 42000000000000000 1 1937993 2025492 142749 153318 ⟨40960000,119698875743232,61546752,119097677023880,8135202877440,61546496⟩ ⟨40960000,122899048660992,62595072,120760306810880,8273755359690,62594816⟩:=
 Blend.purchase na0S (slim19 0x1a0e0ad62d41a0a9692f9121a40413ae1286c9d816ed29c824348073694ee090d21750a816cf31f86a8417b0fc5a145e6f1bee0287bc09a9800a708347c48e07cb6bc2a0012c66c932d4a510533ce3180695c7a069a0d93b07cc18) Kq Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nz9s:Blend.Twin 3 14 6 42000000000000000 1 1847930 2025492 132178 174458 ⟨40960000,119698875743232,61546752,119097677023880,8135202877440,61546496⟩ ⟨40960000,122899048660992,62595072,120760306810880,8273755359690,62594816⟩:=
 (Blend.Twin.joinN (t:=153318) (Blend.Twin.joinL (t:=1937992) nk87 (Blend.Twin.joinN (t:=142748) nk88 nk89)) (Blend.purchase na0S (slim19 0x5ffd9500a6620210ff530377600944eae40ddd8242749175f14e841b417afabb55f1609dd1e0187de9e88800c103a64eaf33f9c15b998015c7befbae24594a845237a86d7b5a812b0ddd807cc18) Kq Kq))
theorem ndf5:BoxSix19.Tariff.Valid 14 2 ⟨12,6709,3291,0,0,0,0,15282,2019968065⟩:=
 ⟨nq0J,by decide,by decide,by decide⟩
theorem nz9t:Blend.Twin 3 14 6 42000000000000000 1 1847930 2025492 132178 171536 ⟨40960000,122900202704664,62595450,120760906495124,8273789194240,62595072⟩ ⟨40960000,127626011541504,64143360,123216613474304,8478431442505,64142982⟩:=
 (Blend.purchase na0S (slim19 0xc3e802315fc985613a8a099e842519f27041f5c0fb45c321b7bc0677505f0afe48291847c841f5c0fb28f4415fc805f55a34057f21ee5269d24820c90620559d38a9be2fd71ce0406dd4f3d8006935eacc2fffa8ce13ad80124c398eb8e9e39b110c65506d8f2a5e4dcc5e186f928) Kq Kq)
theorem ndf6:BoxSix19.Tariff.Valid 14 2 ⟨12,5842,4158,0,0,0,0,15660,2069941752⟩:=
 ⟨nq0K,by decide,by decide,by decide⟩
theorem nz9u:Blend.Twin 3 14 6 42000000000000000 1 1847930 2025492 132178 167395 ⟨40960000,127627979823952,64144044,123217698493280,8478481416192,64143360⟩ ⟨40960000,135688096448512,66945024,127660851200000,8848744141752,66944340⟩:=
 (Blend.purchase na0S (slim19 0xcf4b2fe1678328099c6ed2c8e38bd8005c14282425bcf3ae008632442600067b18692ffb9f1b218c4000f7d020e55de5e2f691272d86d4de8f6338b3c1863b03) Kq Kq)
theorem nq8m:BoxSix19.Tariff.Valid 14 2 ⟨12,4502,5498,0,0,0,0,16344,2160360000⟩:=
 ⟨nq0L,by decide,by decide,by decide⟩
theorem nkZ8:Low 3 14 6 42000000000000000 1847930 2025492:=
 (((nB6O.extend (m:=174458) ndf4 ndf5 Dp Kq Kq nz9s).extend (m:=171536) ndf5 ndf6 Dp Kq Kq nz9t).extend (m:=167395) ndf6 nq8m Dp Kq Kq nz9u).finish Dp Dp Kq
theorem nz9v:Window 3 14 6 42000000000000000 0 2025493 2621003 0 0 ⟨10000,23254480000,12000,28915472000,0,0⟩:=
 (buy na0S (slim19 0x344653304f1a08e36b3478e811305d2008bd2755f00457f61e03b2c343212d818036fdd91ba1b550405080130c85d46770c913c680afc80) Kq)
theorem ndf7:BoxSix19.Tariff.Valid 14 2 ⟨12,8000,2000,0,0,0,0,12000,1972716000⟩:=
 ⟨nq0M,by decide,by decide,by decide⟩
theorem nz9w:Blend.Twin 3 14 6 42000000000000000 1 2025493 2621003 132178 186238 ⟨40960000,95251326114580,49152411,118438004965232,8080244736000,49152000⟩ ⟨40960000,99248187719680,50835456,119386624950272,8159296401420,50835045⟩:=
 (Blend.purchase na0S (slim19 0x23d68d083323217bf9b5eb26057fd6a0087df8b54800cd00cf5b3c536e4fc339000a0b430cfe3d221fe9c011a45795f8ec9bccc8cc71868) Kq Kq)
theorem ndf8:BoxSix19.Tariff.Valid 14 2 ⟨12,7589,2411,0,0,0,0,12411,1992020436⟩:=
 ⟨nq0N,by decide,by decide,by decide⟩
theorem nz9x:Blend.Twin 3 14 6 42000000000000000 1 2025493 2621003 132178 182892 ⟨40960000,99250344019920,50836364,119387136729164,8159315705856,50835456⟩ ⟨40960000,108080393502720,54554624,121482871291904,8333960252751,54553716⟩:=
 (Blend.purchase na0S (slim19 0x14c26d172328009329e718f6180402417c4697801b5cbb622bf200b566d39119400481ef6f8697801af9577423280094aff3408ca0382c1fcdae9282c10c86fe928401b9000c2e040b9021ad002ceb5744bc643fa6c665e8041a8d515e2e3f067e3d21d708c8158f6ec13c680afc80) Kq Kq)
theorem ndf9:BoxSix19.Tariff.Valid 14 2 ⟨12,6681,3319,0,0,0,0,13319,2034668677⟩:=
 ⟨nq0O,by decide,by decide,by decide⟩
theorem nz9y:Blend.Twin 3 14 6 42000000000000000 1 2025493 2621003 132178 176233 ⟨40960000,108083069879780,54555751,121483506506456,8334002900992,54554624⟩ ⟨40960000,119042833940480,59170816,124084710096896,8550769866862,59169689⟩:=
 (Blend.purchase na0S (slim19 0x104caf251c5f4878320608d010036ffe3f85e92e18f3c9f02a8ee0b341cbf12ea304f75b7608467422a7b06c38be80ecc35b417a4b062404d6097518272ac0a038be80f1be97812ea20627da4c04ba830eaacbbf2d3fd107029ea71ab1b8539e28e0608c99d91000ef7428a61bc82367bd5a801e22bac2458d45795cd62cfc75ac39ce9ccf5e48875c3) Kq Kq)
theorem ndg0:BoxSix19.Tariff.Valid 14 2 ⟨12,5554,4446,0,0,0,0,14446,2087603223⟩:=
 ⟨nq0P,by decide,by decide,by decide⟩
theorem nz9z:Blend.Twin 3 14 6 42000000000000000 1 2025493 2621003 132178 169131 ⟨40960000,119045303711680,59171856,124085583489320,8550822801408,59170816⟩ ⟨40960000,129159016775680,63430656,127662125465600,8848867966098,63429616⟩:=
 (Blend.purchase na0S (slim19 0xe13289a1873c2d2ef94a7a68a4076a08cf4bd11a3379cb6e0086d1a2b10008aa24976c4e7d8d5049b801157d684612421ed34584b9c6ab0293abc0c39e066c88) Kq Kq)
theorem nkZ9:Low 3 14 6 42000000000000000 2025493 2621003:=
 (((((Blend.launch (begin_rate ndf7 nz9v)).extend (m:=186238) ndf7 ndf8 Dp Kq Kq nz9w).extend (m:=182892) ndf8 ndf9 Dp Kq Kq nz9x).extend (m:=176233) ndf9 ndg0 Dp Kq Kq nz9y).extend (m:=169131) ndg0 nbN4 Dp Kq Kq nz9z).finish Dp Dp Kq
theorem no24:Low 0 14 6 42000000000000000 (131995*14) 2621003:=
 by
 apply pack Dp
 intro t ht
 change 3≤t∧t≤6 at ht
 obtain⟨h₁,h₂⟩:=ht
 interval_cases t
 · exact nwj0
 · exact nwj1
 · exact nwj2
 · exact nwj3
theorem no25:Low 2 14 6 42000000000000000 (131995*14) 2621003:=
 by
 apply pack Dp
 intro t ht
 change t=2 at ht
 subst t
 · exact nwi9
theorem no26:Low 3 14 6 42000000000000000 (131995*14) 2621003:=
 (Low.glue nkZ8 nkZ9)
theorem ngf5:naa5 14 6 42000:=
 by
 refine conclude (j:=2621003) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨10475,6344,10670,194,2624840,760929084854702⟩,⟨8796,5337,8967,163,2633711,380330981699351⟩,⟨3415,2075,3437,60,2660702,8678531010078⟩,⟨2730,1659,2758,48,2713497,3573359207833⟩,⟨1025,644,1045,18,2847598,77376346402⟩,⟨711,454,729,12,3085439,19183228438⟩,⟨2939,2029,3162,52,3427442,7295293896122⟩,⟨3004,2165,3205,50,3565720,8931059203564⟩],by decide+kernel⟩
 exact⟨no24,fun _=>no25,fun _=>no26⟩
end Aster71.Contact.BoxSix19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq1h:Hexa18.Net 132178 12 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x2c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nq1i:Hexa18.Net 132178 11 2627 1567 2278 1250 0 0 16345 2160449410:=Hexa18.naa4 0x5403d9f7c17003e4a03402484bc0fa0280a020012f50806041e0a02c019ba4c09c42981004001e7c8000004e2008003034c00000cc500c0045afc000013e70040011d5404a008e6008001e2a02c0411cc0040009f3800001329 Kq
theorem nq1j:Hexa18.Net 132178 11 2629 1355 2473 1070 0 0 15969 2153013789:=Hexa18.naa4 0x2041720bf454dd86ad034023a0d808e0290601800e331001c4166e02c0192ea002bc2a8f004001e4ac000004e202800f554400003e6100c00466c400001388004001111c009009a9008001d67025e413520040009c4000001388 Kq
theorem nq1k:Hexa18.Net 132178 11 2503 1292 2528 1149 0 0 16118 2160360000:=Hexa18.naa4 0x20417401786b39875b1040b4dfd03b30caf500c007260c01840b31058032fd8c0ba45431004001e7c0000004e2014007a63c00001f7b00c0046cac000013880040011164000009c4008001d300262413c00040009c4000001388 Kq
theorem nq1l:Hexa18.Net 132178 11 2393 1321 3143 0 0 0 14465 2156689681:=Hexa18.naa4 0x1c01587a800001388048031f71400003881040027e6e8000038810040024578000003e803001763ec000038810080035ac400000b4d00c00471d400001388018006b58800003881004000d73409dc0c470040009c4000001388 Kq
theorem nq1m:Hexa18.Net 132178 11 2328 1306 3183 0 0 0 14489 2160367575:=Hexa18.naa4 0x1c015989c000013880480320e0c00003899040027f928000038990040024780000003e80300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 Kq
theorem nq1n:Hexa18.Net 132178 10 3118 3250 1390 852 0 0 16344 2160360000:=Hexa18.naa4 0x1040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c Kq
theorem nq1o:Hexa18.Net 132178 9 0 5659 0 321 1340 0 17641 2331752098:=Hexa18.naa4 0x4002a9e0000003e80040022bf0000004ec00400206c0026c053c004001e82007a8053c004001b4901130053c00400175c014f0053c0040010ea02eb8053c004000e4c000000a78 Kq
theorem nq1p:Hexa18.Net 132178 13 7511 2489 0 0 0 0 14937 1974342786:=Hexa18.naa4 0x2401cfac800001388004002e5d80000027101c011fef80000138800c006bda0000009b900c006b63c000009c4004001ec04000003e8004001ec04000003e800400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 Kq
theorem nq1q:Hexa18.Net 132178 13 7296 2704 0 0 0 0 15026 1986133515:=Hexa18.naa4 0x2401d374000001388004002ec900000027101c0122e000000138800c006c9e0000009c400c006c9e0000009c4004001ef60000003e8004001ef60000003e80040019d58000004e200c003da200000138800c002d24004401c80014004a7000cc02e700040009c4000001388 Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq1r:Hexa18.Net 132178 13 6709 3291 0 0 0 0 15282 2019968065:=Hexa18.naa4 0x400301800000027100400301800000027101c012ae680000138800c00700e8000009c400c00700e8000009c4004001fd18000003e8004001d8b800000449004001a684000004e200c003f5a4000013880240091bd831704e9f014004de083170278f0040009c4000001388 Kq
theorem nq1s:Hexa18.Net 132178 13 5842 4158 0 0 0 0 15660 2069941752:=Hexa18.naa4 0x40032a24000002710040032a240000027101c013ac380000138800c0075230000009c400c0075230000009c40040021830000003e8004001ba70000004e200400198700000056a00c0041e480000138802400a0fb067a044760140052f5067a01d660040009c4000001388 Kq
theorem nq1t:Hexa18.Net 132178 13 4502 5498 0 0 0 0 16344 2160360000:=Hexa18.naa4 0x40037a800000027101c0159a600000138801c013d7100000157a00c0080e38000009c400400249d8000003e801400c62701374109d004001e450000004e202c011b2902e783f4200c004ca0817580fa402400b8890bb6034c2014005acf0bb600db2004000abd000001196 Kq
theorem nq1u:Hexa18.Net 132178 13 8000 2000 0 0 0 0 12000 1972716000:=Hexa18.naa4 0x40037aa0000001f402c023668000001770004002f4400000025800c0080e80000007d00040026d18000002ee01c00f230000001770004001e460000003e8004001a2c0000004b00040015f90000005dc0040011940000007d0004000ea60000009c40040009c4000001388 Kq
theorem nq1v:Hexa18.Net 132178 13 7589 2411 0 0 0 0 12411 1992020436:=Hexa18.naa4 0x2001b728800001029058045c1000000307b05003a2dd00000307b0080054de00000056304002639180000307b008004438c000006ed004001eacc000003e802801014dc0000307b02000adc640000307b03800f8808201c6bc5004000ea60000009c40040009c4000001388 Kq
theorem nq1w:Hexa18.Net 132178 13 6681 3319 0 0 0 0 13319 2034668677:=Hexa18.naa4 0x60050970c000034070580445f5c00003407050038fbd00000340704802ecd680000340704002572780000340703801d4d580000340700c005824800000cf7004001a6f4000004e202000a95740000340703800fdd28670c6839014004e0a83330273b0040009c4000001388 Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq1x:Hexa18.Net 132178 13 5554 4446 0 0 0 0 14446 2087603223:=Hexa18.naa4 0x3002825e000001c3701c0163d600000115e01c0140ab8000013880240174b9400001c3701400bcc400000115e0040022130000003e801800afc8000001c37004001974000cc058600c0042bc80000138801c00823685f8c31e90140054a5079a01a060040009c4000001388 Kq
theorem nq1y:Hexa18.Net 132178 13 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nq1z:Hexa18.Net 132178 13 7454 2546 0 0 0 0 14959 1977306173:=Hexa18.naa4 0x2401d0ad000001388004002e7a00000027101c0120b70000013880480287fd800003a6f00c006bb10000009c4004001ece8000003e8004001ece8000003e80040019ae0000004e200c003d2b80000138803800cee0804f48785014004983002e0304a0040009c4000001388 Kq
theorem nq1A:Hexa18.Net 132178 13 7169 2831 0 0 0 0 15082 1993508596:=Hexa18.naa4 0x140100fc800000b0f004002f0880000027101c01249c80000138800c006d5c8000009c400c006d5c8000009c4004001f15c000003e8004001f15c000003e80040019f54000004e200c003e014000013880240089a7814b05403014004b2e814b02cf30040009c4000001388 Kq
theorem nq1B:Hexa18.Net 132178 13 5740 4260 0 0 0 0 15705 2075855490:=Hexa18.naa4 0x40032eec000002710040032eec0000027101c013cdb00000138800c0076020000009c40040026a00000003540040021b60000003e8004001bda0000004e200400193200000058c00c00423100000138802400a2c606e0043440040010b60160005a40040009c4000001388 Kq
theorem nq1C:Hexa18.Net 132178 13 7373 2627 0 0 0 0 14993 1981744754:=Hexa18.naa4 0x2401d219800001388004002ea280000027101c0121d280000138804802894f800003a9100c006c2a8000009c4004001ee2c000003e8004001ee2c000003e80040019c24000004e200c003d68400001388024008611807f056670140049fc807f02f570040009c4000001388 Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq1D:Hexa18.Net 132178 13 7067 2933 0 0 0 0 15126 1999361523:=Hexa18.naa4 0x1400fa69800000b75004002f3b80000027101c01260180000138800c006df58000009c400c006df58000009c4004001f2f4000003e8004001f2f4000003e8004001a0ec000004e200c003e4dc00001388024008b7281b1052d1014004bc781b102bc10040009c4000001388 Kq
theorem nq1E:Hexa18.Net 132178 13 6633 3367 0 0 0 0 15315 2024357585:=Hexa18.naa4 0x400305100000027100400305100000027101c012bf080000138800c0070808000009c400c0070808000009c4004001ff78000003e800c00574c800000d27004001a7b4000004e200c003f9340000138800c0031068121019e9014004e528363026ab0040009c4000001388 Kq
theorem nq1F:Hexa18.Net 132178 13 6148 3852 0 0 0 0 15527 2052327806:=Hexa18.naa4 0x40031bcc000002710040031bcc0000027101c01347d00000138800c0073580000009c400c0073580000009c40040020ea0000003e8004001b0e0000004e2004001a8600000050400c0040ff000001388024009b9a05480480c01400512a0548020fc0040009c4000001388 Kq
theorem nq1G:Hexa18.Net 132178 13 7652 2348 0 0 0 0 12348 1989069026:=Hexa18.naa4 0x8006e0680000040502c022f0400000181e01400e945000000c0f004002a840000002ae01000991b800000c0f00400222f800000372004001e9d0000003e80140080fd80000181e008002b85400000c0f01c007c1100d983602004000ea60000009c40040009c4000001388 Kq
theorem nq1H:Hexa18.Net 132178 13 7026 2974 0 0 0 0 12974 2018476159:=Hexa18.naa4 0x30028944c0000195702c022581c0000195702801cb3d00000195702401781a800001957020012def80000195701c00eb6d800001957004001f398000003e8004001a190000004e201000558340000195701c007de68260c34c9014004c0501da02b460040009c4000001388 Kq
theorem nq1I:Hexa18.Net 132178 13 6055 3945 0 0 0 0 13945 2064071539:=Hexa18.naa4 0x600503afc0000367900400320280000027101000b5b1c00000ae504802e7fac0000367900c0073e38000009c403801d12a800003679030015f90000003679004001a3880000052300c004144c0000138803801017d897f465c70040010578121006610040009c4000001388 Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem na2E:InfoSix19 0 15 6 59500000000000000 59500000000000000 59454269681 ⟨6,14,4,1,1,88303⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,262,4431882,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA1l:Window 0 15 6 59500000000000000 0 1979925 2670690 0 0 ⟨10000,35017993572,15486,33788951100,0,0⟩:=
 (buy na2E (slim19 0xf89a0071bc83071633a80ca0d0333cf8685aec416e454d6286900a1535db11adf045c38550793b01d6fe2c8328340c05451c1434804ce7a0e0793b01dc0c090286900b8b9b480a1a424aa8111bfbe1732020588737222800b22c97bf2d4ae564aee38013240afe794d216c800021f863ce8caba70f273c7cc18) Kq)
theorem nrq4:BoxSix19.Tariff.Valid 15 3 ⟨12,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq1h,by decide,by decide,by decide⟩
theorem nwo0:Done 0 15 6 59500000000000000 (131995*15) 2670690 3:=
 ((begin_rate nrq4 nA1l).done Dp Kq)
theorem nA1m:Window 0 15 6 59500000000000000 0 1979925 2154675 0 0 ⟨10000,37338456222,16345,34250703510,0,0⟩:=
 (buy na2E (slim19 0x302a1f5c501228dedf91f1e8e611af2008b69dfad0040050dc08233461ff5db68038ea5a5170c4f2a8ab0016ac85ebde4202940468afc80) Kq)
theorem ndn3:BoxSix19.Tariff.Valid 15 4 ⟨11,2627,1567,2278,1250,0,0,16345,2160449410⟩:=
 ⟨nq1i,by decide,by decide,by decide⟩
theorem nA1n:Window 0 15 6 59500000000000000 0 2154676 2240678 0 0 ⟨10000,37338456222,16345,34250703510,0,0⟩:=
 (buy na2E (slim19 0x25f3968c42b800e7a0bb91905004fe549f085700162f5f90215c0963a2fd9bf999bd312020bbd3e26802f912029712132cf5a446003f6e7cfefa1d72d1ce801f18877a6f13f354d960afc80) Kq)
theorem nA1o:Window 0 15 6 59500000000000000 0 2240679 2326680 0 0 ⟨10000,36441977358,15969,34168911679,0,0⟩:=
 (buy na2E (slim19 0xe3991ba19a76061f593e0afe98290fa5c8494be10a07dd61d51906745ea00afe98259678903aa300ce4f2500ea8c1be95596e6c3d3a31a03881a42c1800aa344e8efa0d02c9a5f48013cf70d1273a6679cb8031846603fd190fcea8a87cc18) Kq)
theorem nrq5:BoxSix19.Tariff.Valid 15 4 ⟨11,2629,1355,2473,1070,0,0,15969,2153013789⟩:=
 ⟨nq1j,by decide,by decide,by decide⟩
theorem nA1p:Window 0 15 6 59500000000000000 1 2240679 2326680 132178 161511 ⟨10000,36828359156,16118,34249720000,2153013789,15969⟩:=
 (buy na2E (slim19 0xd8d42ea1806e5a476405b0ee05e3b0001e980c428072f8d6008690aa050006c98a804fbb507c60cbf0015c1af372be703c2ece46f187677f9b1c00c034c5b370) Kq)
theorem nrq6:BoxSix19.Tariff.Valid 15 4 ⟨11,2503,1292,2528,1149,0,0,16118,2160360000⟩:=
 ⟨nq1k,by decide,by decide,by decide⟩
theorem nA1q:Window 0 15 6 59500000000000000 0 2326681 2498685 0 0 ⟨10000,33013872590,14465,34209346491,0,0⟩:=
 (buy na2E (slim19 0xf26508e1a84e868d8f8e8b5d882c4166744bc4e120ca50c1e4ec06fdcc050b5d8827c882c83c9d80c36b1a40f27629f1b8ca4202cff842038898e283800be435775f8b4d1f87bd500106b64ffd426fa62604011945fa38a296c0f273c7cc18) Kq)
theorem nrq7:BoxSix19.Tariff.Valid 15 4 ⟨11,2393,1321,3143,0,0,0,14465,2156689681⟩:=
 ⟨nq1l,by decide,by decide,by decide⟩
theorem nA1r:Window 0 15 6 59500000000000000 1 2326681 2498685 132178 164307 ⟨10000,33091603230,14489,34249803325,2156689681,14465⟩:=
 (buy na2E (slim19 0x36256168601b945d046733340da8d74008690296a0006901079bcadbc93939808014b4734dab7e135f40e26b60731b197d1d4c034c583d1) Kq)
theorem ndn4:BoxSix19.Tariff.Valid 15 4 ⟨11,2328,1306,3183,0,0,0,14489,2160367575⟩:=
 ⟨nq1m,by decide,by decide,by decide⟩
theorem nA1s:Window 0 15 6 59500000000000000 0 2498686 2670690 0 0 ⟨10000,33091603230,14489,34249803325,0,0⟩:=
 (buy na2E (slim19 0x20eb771c374081935b875e91dc974ca0087d6a64a000c3821309d52554080bf98008e1cbb34608e4a434800cfc4ea807b3e8cdd00066c88) Kq)
theorem nwo1:Done 0 15 6 59500000000000000 (131995*15) 2670690 4:=
 (Done.join ((begin_rate ndn3 nA1m).done Dp Kq) (Done.join ((begin_rate ndn3 nA1n).done Dp Kq) (Done.join (((begin_rate nrq5 nA1o).step (m:=161511) Kq nrq6 nA1p).done Dp Kq) (Done.join (((begin_rate nrq7 nA1q).step (m:=164307) Kq ndn4 nA1r).done Dp Kq) ((begin_rate ndn4 nA1s).done Dp Kq)))))
theorem nA1t:Window 0 15 6 59500000000000000 0 1979925 2670690 0 0 ⟨10000,38751264720,16344,34710800000,0,0⟩:=
 (buy na2E (slim19 0x2bd0f06c493bc42f889a8349db9dd8a008a6940ef0022bf2865cea0f7b189b9d8016b9557eb6e1dc8c590011305fcf9acfb9124ecc7cc18) Kq)
theorem nrq8:BoxSix19.Tariff.Valid 15 5 ⟨10,3118,3250,1390,852,0,0,16344,2160360000⟩:=
 ⟨nq1n,by decide,by decide,by decide⟩
theorem nwo2:Done 0 15 6 59500000000000000 (131995*15) 2670690 5:=
 ((begin_rate nrq8 nA1t).done Dp Kq)
theorem nA1u:Window 0 15 6 59500000000000000 0 1979925 2670690 0 0 ⟨10000,43438551934,17641,36714408882,0,0⟩:=
 (buy na2E (slim19 0x5581c1189aa5816aabf7c26a9610cfeb6da826204e1a0107f4af4d800ac6082e7b67ba5ddd0de800f2387e7c30070b9e5c0383458f28a705d0e7f6066c88) Kq)
theorem nrq9:BoxSix19.Tariff.Valid 15 6 ⟨9,0,5659,0,321,1340,0,17641,2331752098⟩:=
 ⟨nq1o,by decide,by decide,by decide⟩
theorem nwo3:Done 0 15 6 59500000000000000 (131995*15) 2670690 6:=
 ((begin_rate nrq9 nA1u).done Dp Kq)
theorem na0l:InfoSix19 2 15 6 59500000000000000 59500000000000000 59454269681 ⟨6,28,7,2,2,88328⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,300,5065008,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nz9K:Window 2 15 6 59500000000000000 0 1979925 2157670 0 0 ⟨10000,30920094622,14937,30909336218,0,0⟩:=
 (buy na0l (slim19 0x9faab661ca9983c3fb30098ddc1535c22c263766c1c5385f68eb290da01863f15978021485264b0c6753b59bfc803b7d69ea7d6dc84e66c02fec8aa207df5ed31bbcafc80) Kq)
theorem nba2:BoxSix19.Tariff.Valid 15 2 ⟨13,7511,2489,0,0,0,0,14937,1974342786⟩:=
 ⟨nq1p,by decide,by decide,by decide⟩
theorem nz9L:Blend.Twin 2 15 6 59500000000000000 1 1979925 2157670 132178 175499 ⟨40960000,126648996751262,61182041,126604794428405,8086908051456,61181952⟩ ⟨40960000,127833187008512,61546496,127232473886720,8135191086711,61546407⟩:=
 (Blend.purchase na0l (slim19 0x89d097318a6383e86da50ac8bc1c1e196c49f2a0c8536941ecfd0584d2a30c5318269bcbc049f2c1148c79818a62082e35b2062990e159588626847c0be18f13e9459283ef6ae0404b5985b8009232c5c34c2b6b2209320012f01342c1a926d43908318c685609ce9ccddd807cc18) Kq Kq)
theorem ndg1:BoxSix19.Tariff.Valid 15 2 ⟨13,7296,2704,0,0,0,0,15026,1986133515⟩:=
 ⟨nq1q,by decide,by decide,by decide⟩
theorem nz9M:Blend.Twin 2 15 6 59500000000000000 1 1979925 2157670 132178 174458 ⟨40960000,127834002329088,61546752,127232913735870,8135202877440,61546496⟩ ⟨40960000,131172740087808,62595072,129034096005120,8273755359690,62594816⟩:=
 (Blend.Twin.joinN (t:=153318) (Blend.Twin.joinL (t:=2070170) (Blend.purchase na0l (slim19 0xeba31422d9f30628e267123fb8285c8fe86d7e410f36a10247f6075c8714091fd184eee0aa0e49a5e14158f2779dd8473804e028449ea58000806b17eaace617750c9a001431798f3297ae210fcc3ac46b5b077d398dafc47cc18) Kq Kq) (Blend.purchase na0l (slim19 0xee1c6442e3b906384e87127e3828bfaf106ef541115f30024fc607680ee6093f119bafdbb7ce3d7ade015fd19695a0916c8ce028455f761800854cda799210ce6c4c21001524fd073c45f326c18c3b906c06377d398ddea87cc18) Kq Kq)) (Blend.purchase na0l (slim19 0xa1f5a601b5f9246a2f37bffd7dfb5a1451bd08e45f28a5ce0084400c188009a8630d1d70d22af4d150016bd190098cd6841aa903f786fbd77973c0dafc47cc18) Kq Kq))
theorem nbN0:BoxSix19.Tariff.Valid 15 2 ⟨13,6709,3291,0,0,0,0,15282,2019968065⟩:=
 ⟨nq1r,by decide,by decide,by decide⟩
theorem nz9N:Blend.Twin 2 15 6 59500000000000000 1 1979925 2157670 132178 171536 ⟨40960000,131173944094764,62595450,129034745663051,8273789194240,62595072⟩ ⟨40960000,136104352579584,64143360,131695094890496,8478431442505,64142982⟩:=
 (Blend.purchase na0l (slim19 0x87ee9a615b63117e3aaec219f3e54a01393d74ce72a4df1600834e87328003d3766baba1723143c24000b7ba7dafc60497fd64a65886223f794b04adb14606f8) Kq Kq)
theorem ndg2:BoxSix19.Tariff.Valid 15 2 ⟨13,5842,4158,0,0,0,0,15660,2069941752⟩:=
 ⟨nq1s,by decide,by decide,by decide⟩
theorem nz9O:Blend.Twin 2 15 6 59500000000000000 1 1979925 2157670 132178 167395 ⟨40960000,136106411271784,64144044,131696270327720,8478481416192,64143360⟩ ⟨40960000,144536755830784,66945024,136509685760000,8848744141752,66944340⟩:=
 (Blend.purchase na0l (slim19 0x21fba69856d8ca0652d93179caf5c1400834e87328003d3766baba1723143c24000e95bccc8b60834fc9946f186ca75794b04adb14606f8) Kq Kq)
theorem ncM5:BoxSix19.Tariff.Valid 15 2 ⟨13,4502,5498,0,0,0,0,16344,2160360000⟩:=
 ⟨nq1t,by decide,by decide,by decide⟩
theorem nk0a:Low 2 15 6 59500000000000000 1979925 2157670:=
 (((((Blend.launch (begin_rate nba2 nz9K)).extend (m:=175499) nba2 ndg1 Dp Kq Kq nz9L).extend (m:=174458) ndg1 nbN0 Dp Kq Kq nz9M).extend (m:=171536) nbN0 ndg2 Dp Kq Kq nz9N).extend (m:=167395) ndg2 ncM5 Dp Kq Kq nz9O).finish Dp Dp Kq
theorem nz9P:Window 2 15 6 59500000000000000 0 2157671 2670690 0 0 ⟨10000,24840616000,12000,30888188000,0,0⟩:=
 (buy na0l (slim19 0x20b7baf03c9ce28850373b137deedc20085e2ea858012ac10e7fe5658cf4a4d38013b059fe80c7555a03401e70660f49ce9ccf273c80f6c) Kq)
theorem nbN1:BoxSix19.Tariff.Valid 15 2 ⟨13,8000,2000,0,0,0,0,12000,1972716000⟩:=
 ⟨nq1u,by decide,by decide,by decide⟩
theorem nz9Q:Blend.Twin 2 15 6 59500000000000000 1 2157671 2670690 132178 186238 ⟨40960000,101748193495738,49152411,126518269005668,8080244736000,49152000⟩ ⟨40960000,105967516622848,50835456,127545940656128,8159296401420,50835045⟩:=
 (Blend.purchase na0l (slim19 0x1fac16203c9ce27f44bd8a46c457c820085c6d37d80122d8011942ce63d48acf8013f63033e467e324a440202c6678f9ce9ccf273c80f6c) Kq Kq)
theorem ndg3:BoxSix19.Tariff.Valid 15 2 ⟨13,7589,2411,0,0,0,0,12411,1992020436⟩:=
 ⟨nq1v,by decide,by decide,by decide⟩
theorem nz9R:Blend.Twin 2 15 6 59500000000000000 1 2157671 2670690 132178 182892 ⟨40960000,105969792940712,50836364,127546495083261,8159315705856,50835456⟩ ⟨40960000,115291314593792,54554624,129816874192896,8333960252751,54553716⟩:=
 (Blend.Twin.joinL (t:=2414180) (Blend.purchase na0l (slim19 0x115ebf643282d075fe1ce14345830c927a87939c1397c9102868a07cf42720a1a318c42637e18a34224e25c3a125daa67bda1e028501b94b000c4af548c3032866ec5050019f08ba3e6b6df0bb1cc2b606f88b7973c0f273c85505) Kq Kq) (Blend.purchase na0l (slim19 0x10835dfe23237136a3ecc396807f9dc3e88a555997335866e0086500eb9801b46945c086c1e25f8758001d774c1ab45f1a5c250a1d886b6887973c1191b485505) Kq Kq))
theorem ndg4:BoxSix19.Tariff.Valid 15 2 ⟨13,6681,3319,0,0,0,0,13319,2034668677⟩:=
 ⟨nq1w,by decide,by decide,by decide⟩
theorem nz9S:Blend.Twin 2 15 6 59500000000000000 1 2157671 2670690 132178 176233 ⟨40960000,115294139935458,54555751,129817562341994,8334002900992,54554624⟩ ⟨40960000,126863914057728,59170816,132635532898304,8550769866862,59169689⟩:=
 (Blend.Twin.joinL (t:=2414180) (Blend.purchase na0l (slim19 0xaa30e521d515343f3cb0f231b37f2c1a3ab9b53ff1f7999e00848fc43e000bdbae7fbeb60ed8248f8001b53a1e0c959ab323cd43da0728647973c0ea8a87cc18) Kq Kq) (Blend.purchase na0l (slim19 0xb952c1220e1f5c33b306ab15ac5c8a215dd756a7d68c5a2e008508a16500109cd7e80c42eca0edd1980272eb2f20ff2d11ed0984428789457973c1070f87cc18) Kq Kq))
theorem ndg5:BoxSix19.Tariff.Valid 15 2 ⟨13,5554,4446,0,0,0,0,14446,2087603223⟩:=
 ⟨nq1x,by decide,by decide,by decide⟩
theorem nz9T:Blend.Twin 2 15 6 59500000000000000 1 2157671 2670690 132178 169131 ⟨40960000,126866521294048,59171856,132636479073430,8550822801408,59170816⟩ ⟨40960000,137543154024448,63430656,136511066214400,8848867966098,63429616⟩:=
 (Blend.purchase na0l (slim19 0xa0674b81ab954c3d0dd35a858e4248070070f6c837823d26008400bedd8007bafc301380388ea02bf801aacd04113bc8e89ffd8640c77bb48146e4d5ca06a400) Kq Kq)
theorem ndg6:BoxSix19.Tariff.Valid 15 2 ⟨13,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq1y,by decide,by decide,by decide⟩
theorem nk0b:Low 2 15 6 59500000000000000 2157671 2670690:=
 (((((Blend.launch (begin_rate nbN1 nz9P)).extend (m:=186238) nbN1 ndg3 Dp Kq Kq nz9Q).extend (m:=182892) ndg3 ndg4 Dp Kq Kq nz9R).extend (m:=176233) ndg4 ndg5 Dp Kq Kq nz9S).extend (m:=169131) ndg5 ndg6 Dp Kq Kq nz9T).finish Dp Dp Kq
theorem naz1:InfoSix19 3 15 6 59500000000000000 59491126954027027 59445396635 ⟨6,26,3,1,2,88560⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,648,10974182,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nz9U:Window 3 15 6 59500000000000000 0 1979925 2107670 0 0 ⟨10000,30920094622,14937,30909336218,0,0⟩:=
 (buy naz1 (slim19 0x278199a243f0d1177253b1db95879714490cbd283398cb7854ed01540236021f86085d9c4d0cbd2831210db843f0c102cf46810fc276f22f70f9c773efe2040b05719980284b3b9ae9ed29676103e00375738453158aca0bb4020d887bf7ac82e531bbcafc80) Kq)
theorem nz9V:Blend.Twin 3 15 6 59500000000000000 1 1979925 2107670 132178 175499 ⟨40960000,126648781074868,61181974,126604679672959,8086908051456,61181952⟩ ⟨40960000,126949776498688,61272064,126762435579904,8099043121221,61272042⟩:=
 (Blend.purchase naz1 (slim19 0x13ba3d1321f8688b8433d8edcac3c9dd81065e9419bec9f42a7680a991bb110fc3042b32ff065e941871d3b021f86080500e8087e11451f1b904064a6e30746098a9d407b4a186040b022f9b802839cad8b8f91ea486c94803a8e6e2bdd06fd6c8bc6241089d91ba06a931bbcafc80) Kq Kq)
theorem ndg7:BoxSix19.Tariff.Valid 15 2 ⟨13,7454,2546,0,0,0,0,14959,1977306173⟩:=
 ⟨nq1z,by decide,by decide,by decide⟩
theorem nB6S:Blend.Run 3 15 59500000000000000 1979925 2107670 ⟨13,7454,2546,0,0,0,0,14959,1977306173⟩:=
 (Blend.launch (begin_rate nba2 nz9U)).extend (m:=175499) nba2 ndg7 Dp Kq Kq nz9V
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nz9W:Blend.Twin 3 15 6 59500000000000000 1 1979925 2107670 132178 175237 ⟨40960000,126950169789178,61272187,126762646211403,8099046084608,61272064⟩ ⟨40960000,128560694345728,61775872,127625182199808,8165395006793,61775749⟩:=
 (Blend.Twin.joinN (t:=153707) (Blend.Twin.joinL (t:=2045170) (Blend.purchase naz1 (slim19 0x785bcde8d50d83b0d2f48687001cf63d94332ca0e32f2b21910a06f565f58c457c368a8790601521ab4f2002eff30d12515516f9e866517a48b3a203208294c57ba41873cdbe2ad1c0bf1c50a14e3305d4d4a30a2ec42d862c584f5f61632dde626a450ad1550a12cc785449ec60923642904b40c4704813f2361c2276e09b10c4310b5c04b4807a0818082483f72c3ea9a11b1f5261e4970890fc130e9f08424816b070cac20044f24364ec0f724e181a1c0077141c50c8850394b27c0601501b8647502df3c0d339c2415ee9065212d10a7198305333a04f5f4170b2e282598e0af6930a11c120533dbd0085ae027645e203ea9812b31e781d3e008e130a00d93b0435e9f40644281fe825e02df3c0f18ecf414e320723e13a0966303609de1042d70199641201d3e00c244b440c88405c863020538c02c4e6bd0216b8155f8f880c8840a682c54042d6051f9044010b515e2bd15fafb44a6c0164785f114ad3bcda61987a9d43d800919829a90b01d26b5c6b80132fd23fb8c7c6edc2cc35ec69f59bcc524d93b07cc18) Kq Kq) (Blend.purchase naz1 (slim19 0x3ceeaa8c6c4061e2df5a6359850ef24f851a8840766d00b0d22283aa3d4ac6801a1d088c463378f0e5f9ba219789071d76838c9a5038590bdc63c2e1be329a0315990dcceb391868e06d41ec78c1278360e51e05f8421abdcea82f3a30d3a3ec717593068ac9188b8aa033c3a8e05b45619987c762d1ad0ca796e116498064175c48b02c83179022057068187334662afb70c14efea1539c85f825298a7af02f2e834452c7c174df81228dc10b82535e142a185aed7bb09f3182ce41ed04e8901628c97e26bcb0aefbdfa131a685658e06096b402a99d96c4a4a41503ab1c249d50a5d3109120ab851c48bb88e368284fb8f0460b813dea004227df09caae3110fb084d308b9085b902605c4bc41ccc12b9a386205e8093837870feb58489ccf487d3b423bc06503d8e01194cbee1e3f208a5cfc00edba84409b2f874bdc21728a10394f4107017441c1fc08137a6c0dcbf83f7732c06c4041f296070351080f4b8e641a00607813c540cbc483ae5780863c2c1ce09fd830d1c0e273d7417e1006ef1c0f0bac983654bc205b4541a9867842c9300d03357c15c1a065d1ea20a9ce031c550a052c7c1850d30c285420bdf8f2013a2405cb5a3b098d302d37adb84a4a4160a4768241560abf01cc1182e053f5736087d8028fb7e2841ccc13ff1f481fd6a09c0d8180f63804c15ac8076dd025150ce0394f4121100bc1b97e08cc8a6a0d4420448b1e8065e20215cb2d030d1c103bd6b41759207e5c3260b24c03d75f71054e701de3fe00285400e894f94131a60711caa00905503704aee043ec01ac489f01fd680d0745ec0edba0658368806e5f031789e8032f1018217ee0175900bc8a7440a9ce05c3188204c6902d273f4021f601627afa00edb80ae4b4cc065e2055e5a8802a7302a70cd7010fb01506ddb0065e00a72a75c021f6053502220087d14bde038a5997f569a14def75c8bf8a8b3463307b02d5080092e9422f66d0e2fcbeb80014144d65a25a40d5324a3c1c6b1cfc32328daa047cc18) Kq Kq)) (Blend.purchase naz1 (slim19 0x199fb3262ca890a6776d911dd0840014bd06b2e4166e6e1423ba006e8d6c408ee815dd29bc5db7a3eeaa1750627477791ed7ce02879c64a1800a3eb13df5e6a5454a625801292c56edd3d0988d40e2e2869648b94908d65c87cc18) Kq Kq))
theorem ndg8:BoxSix19.Tariff.Valid 15 2 ⟨13,7169,2831,0,0,0,0,15082,1993508596⟩:=
 ⟨nq1A,by decide,by decide,by decide⟩
theorem nB6T:Blend.Run 3 15 59500000000000000 1979925 2107670 ⟨13,7169,2831,0,0,0,0,15082,1993508596⟩:=
 nB6S.extend (m:=175237) ndg7 ndg8 (by decide) Kq Kq nz9W
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nz9X:Blend.Twin 3 15 6 59500000000000000 1 1979925 2107670 132178 173812 ⟨40960000,128561332052208,61776072,127625526172905,8165411209216,61775872⟩ ⟨40960000,131172740087808,62595072,129034096005120,8273762734771,62594872⟩:=
 (Blend.Twin.joinN (t:=152995) (Blend.Twin.joinL (t:=2045170) (Blend.purchase naz1 (slim19 0x92d4058904700480913fc7faa6235414943e8e61151d0a41ea3c887ccc0e8f0030428571dc7573c20924cd4397310ff0f1bd1c16207cc5f438db95c3d0233906b3d41dd0b1443457c0e902a8419887871bff2f0c7288377f51646106a1b0f59442f3c80d2f831c16fad066bb0508b2bb431fd047c56d00184e49ba2a2130bcf0c2c146d305bb798b89e4e02c7b8a984c996158dae002505e0a6ed0ab11df8850b6822889e1026fb5a084262e12cdbfd01fea9090ef60a0f51e045b8ade87573c217d016c382c4100eef041acf507afb8d90cc4383ac07ab0610681c01e6582df5a0d51f66815b400652d9d50a3698303438604c99416ee625823bf00ae4899e1098b052ad19707a8f0272c97e8382c4128bab781988608c6b1880b7d604276920051b481f7e247023bf00ef4b35c0f51e0720f03e06621036a91fd028da01a6309e00f51c0cdaf980051b40654b6cc0146d347b80335ec52c4ac82f8aae193f8725f7f619895960d180145258aba9627c6d23339802c265c7b97c408a1e40c46a082e16ebcf49098b8989f7) Kq Kq) (Blend.Twin.joinN (t:=142586) (Blend.purchase naz1 (slim19 0x1223f16f204bc08d3f5900fb30c44af9a207a01c215fc7a63b3591033e32d1cb5207dbf2668de7bc3cefa3b86ba741d7fd704340840e43f57c191e786e401728c1c68353050905d4ca19a0536a2cdb00c5444271587d85ec32110a51182d72187c4ef2015c1675e25adb0a64e9a311f1304f494ae0885c425b5d2384097811e39aa81e807087636580e5a903fd597f06ba741dfd0d84323ce0e1444c617532069c155e0ac3e8318141d84ef20171b52f423e260ac16e821025e04fe9971072d48250be2b0323cc112acfe81587c07f7c2dc08f8903b705940396a01bf380201587c0d52426c072d4067744ec01cb532361995c8634a04e029ff6769cef557c76612094ffed28014733d4b9cbea6080e15b002dfde272f63eb6d8dc8a50b08486cf3c37d098b8989f7) Kq Kq) (Blend.purchase naz1 (slim19 0x16d386b828f1b0933a45c1060b0385df1786244014126d4020c16067fa394083051b4df2cfebca95a9f0068ecb1f12410022f60286d006b48006ecb36e852d9aa9d8e758011195d33e2881a36198c59fc6a405bb8950c48846f928) Kq Kq))) (Blend.purchase naz1 (slim19 0x24d46ec84182c0a0d1d2e1060b2a593e7e1b4c569dcc06c7b366c67bc0128e0106d0bf7180083a4d1bce6a2534d39e300133c6b30e49e7b38bfd259c46f46fbe14a4c48846f928) Kq Kq))
theorem nz9Y:Blend.Twin 3 15 6 59500000000000000 1 1979925 2107670 132178 171536 ⟨40960000,131174086792290,62595495,129034822541645,8273789194240,62595072⟩ ⟨40960000,136688841646080,64327680,132009989611520,8502648199615,64327257⟩:=
 (Blend.purchase naz1 (slim19 0x484ed7488244c18df7d842b6c4072da62c0adb1165340b321bb744378007d7d075dcc976cf60185fa5d0200047c6ab23b72ad96faa16800c3a66a4b1a5daa8440c6b5864d7ea1fe58adb14606f8) Kq Kq)
theorem ndg9:BoxSix19.Tariff.Valid 15 2 ⟨13,5740,4260,0,0,0,0,15705,2075855490⟩:=
 ⟨nq1B,by decide,by decide,by decide⟩
theorem nz9Z:Blend.Twin 3 15 6 59500000000000000 1 1979925 2107670 132178 166917 ⟨40960000,136690757640754,64328319,132011088170150,8502704087040,64327680⟩ ⟨40960000,144536755830784,66945024,136509685760000,8848750055490,66944385⟩:=
 (Blend.purchase naz1 (slim19 0x31befb0856d889f69f072d5048a68040085f967260005ca1572180f7f6e4cf0a000e6ab439fe83033b08946f186c1eca1fe58adb14606f8) Kq Kq)
theorem nk0c:Low 3 15 6 59500000000000000 1979925 2107670:=
 (((nB6T.extend (m:=173812) ndg8 nbN0 (by decide) Kq Kq nz9X).extend (m:=171536) nbN0 ndg9 (by decide) Kq Kq nz9Y).extend (m:=166917) ndg9 ncM5 (by decide) Kq Kq nz9Z).finish (by decide) (by decide) Kq
theorem nz90:Window 3 15 6 59500000000000000 0 2107671 2237670 0 0 ⟨10000,30920094622,14937,30909336218,0,0⟩:=
 (buy naz1 (slim19 0x28dfd4c0465001211cd0d1ec3007da2d1a8d2f00355fe2e857e4015faec8e2328008a6afec0d2f0032c8d1304650010b342041194082260a298d50ac1c7a040b673c8a802cb35dec8dad13de72ad3003ac6bd452db77b0351001fc487bc2a6e1e13c680afc80) Kq)
theorem nz91:Blend.Twin 3 15 6 59500000000000000 1 2107671 2237670 132178 175499 ⟨40960000,126648890952976,61182008,126604737374512,8086908051456,61181952⟩ ⟨40960000,127399837229056,61411328,126998781140992,8117219110416,61411272⟩:=
 (Blend.purchase naz1 (slim19 0x103531a41bf9a8779c2a70cd26c36c8229c5d40218e1977229f670b2feaec12a6704f7c1cb0828d022bf650037f340ee2bb08175000634f60809533827e4e63037f340f37ebc012a66057d9f0a04a990b16651c58b0819db22ba082d79206b4ee060608bb8149800eefa149770533d863a9d80166bd19fe7cd0d6fc8881e306b69d9ce9ccf273c875c3) Kq Kq)
theorem ndh0:BoxSix19.Tariff.Valid 15 2 ⟨13,7373,2627,0,0,0,0,14993,1981744754⟩:=
 ⟨nq1C,by decide,by decide,by decide⟩
theorem nB6U:Blend.Run 3 15 59500000000000000 2107671 2237670 ⟨13,7373,2627,0,0,0,0,14993,1981744754⟩:=
 (Blend.launch (begin_rate nba2 nz90)).extend (m:=175499) nba2 ndh0 (by decide) Kq Kq nz91
theorem nk9k:Blend.Twin 3 15 6 59500000000000000 1 2107671 2172670 132178 142844 ⟨40960000,127400261356294,61411461,126999010158989,8117226512384,61411328⟩ ⟨40960000,129137062395904,61956096,127936838856704,8189367181439,61955963⟩:=
 Blend.purchase naz1 (slim19 0x1effa97e373510ee72ef11a7fe072746210cb29c36d7b488612a41a3aa42c2e5fd0c84b7711615385f6134c8a7d482d4e70c04f7fa157632c4258a80a229fab11aa984c5164f0847f423c72d3c3dd5010b2f5521cb5307c13f050d3ff03948f310612a41a4473c02c2a60c00fa0613dfe0579b0b908d54827b86f403dd5011e827ac1a7fe080977300b0a9039a2e9e046aa019f4b9a81a7fc0bddb9b008d540595a184023551b7ae7cb88fb3ff8ac16be90be625315077e0c880c40cf800b49d8efbb50b5a3a484a8018c82113fa93d800b0ca459870b38ce6a94e5a9c80f6c) Kq Kq
theorem nk9l:Blend.Twin 3 15 6 59500000000000000 1 2172671 2237670 132178 142844 ⟨40960000,127400261356294,61411461,126999010158989,8117226512384,61411328⟩ ⟨40960000,129137062395904,61956096,127936838856704,8189367181439,61955963⟩:=
 Blend.purchase naz1 (slim19 0x7c6e25d0de4583d09c0206cf4e1dee37e0356380eabc87b1a26487303adb0ccd6838548eac643d61b93a4d03107c0d7e864b17f8706999b610bb67c339fa0b85b860193935462cac10c514e3415ca90603017c0a9f8c2eeae42452ce816dee9a8285060b242dd5139cb856c74400988a02a3693f04a1721484c6ec23f4a09f7241f116ed84d5f3978871b02582b398415fa122af3bc1f98f08ca45ca0f410043f8aad875ac420cfa40838a840fd182841b3d3079d9eb50d13203a941088643d41c1dc1f02ff0e0d78c4b616e1806715d370ae548315e521052ce8179f8054273960b496e061285c05626bd808b76829090728415f813840b801e820094477720e2a104650a81068990214db6182ff0c0fc25aa815ca80774234009ce50386a2dc045bb01ab6ef481e8200cad916c0d1320609e82c0572a02e455d4022dd81652a5880d1300adeb77c045ba0559fa980116e1a8b82b52d2fff8adc1444d613dd37d15e5e1987ec8cfe800a43110ab2a567ad7295380173126756f895367d64a47046e60bc65800e2a147cc18) Kq Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nz92:Blend.Twin 3 15 6 59500000000000000 1 2107671 2237670 132178 174844 ⟨40960000,127400261356294,61411461,126999010158989,8117226512384,61411328⟩ ⟨40960000,129137062395904,61956096,127936838856704,8189367181439,61955963⟩:=
 (Blend.Twin.joinN (t:=142844) (Blend.Twin.joinL (t:=2172670) nk9k nk9l) (Blend.Twin.joinN (t:=153511) (Blend.Twin.joinL (t:=2172670) (Blend.purchase naz1 (slim19 0xe62af3c1984a0654e8f18b2a042bc49e4c4c8de127189bc1fe5c0780ee0f0cc2502e8844104c8dc117164601984a06632ebc066121aa0427f4e6c6f9e3e1794ab3a155486815e04080dd5ad800c20a1ff6ef8270ce0544001890cc3dca537713ec8a43407069ccba748e5a9c80f6c) Kq Kq) (Blend.purchase naz1 (slim19 0xe412fd1192e5864720a48b04482b6e12c04b8b0125248a61f79f07775c1e0c97282e36c1284b8b0110305f8192e40629c9aa064b91e20b97c8e1294270818505fe9b17928073e0407fa233b800b4bd42fd6dd224293f940016284e42a61015f4350e38b06c673bd1698e2a147cc18) Kq Kq)) (Blend.purchase naz1 (slim19 0x1b0fc7b42f36e0afc262d12e2c0438bfdd87150817a6817c25c5807143f1e097162227e78567922c18e61c3c652f6b6c7db77e02880a17ce000c1187095a80de9a9e1a90015849cbbf5bb5f2fcb542bd46b34eadf0a8e2a147cc18) Kq Kq)))
theorem ndh1:BoxSix19.Tariff.Valid 15 2 ⟨13,7067,2933,0,0,0,0,15126,1999361523⟩:=
 ⟨nq1D,by decide,by decide,by decide⟩
theorem nz93:Blend.Twin 3 15 6 59500000000000000 1 2107671 2237670 132178 173304 ⟨40960000,129137664661526,61956285,127937163805510,8189384798208,61956096⟩ ⟨40960000,131603942383616,62730240,129267829166080,8291743672098,62730051⟩:=
 (Blend.Twin.joinN (t:=142459) (Blend.Twin.joinL (t:=2172670) (Blend.purchase naz1 (slim19 0xe3a27b4199b0868985fb0bbc642fafe244555a21589e0e826689099df81b11120843f2b3b0777e41da02124333600cafacf0155680551794f08890022e09170333600e17e1fc1112005d64f0e044482bb1de61a82b81e42c0a94eb55ddb25c43960607b0a70f000a2ea405774018faa7fcf001b4100faf72bb505208c64f876eaad00d5cddea87cc18) Kq Kq) (Blend.purchase naz1 (slim19 0xe72263a1a26486a25c890bfc38305d34f4572a415dbe8b82739709ca9c98116ed8455051507a0801e35d33c344c80cedfcf015ca9056a618208b7682376cb50344c80e4bd1b4116ec05e6f576045bb3068c1ab2141052ae2034cddf3c615c6e6960607cfcdfd800ad0aff34eae9cdc8303800202ed49a8af0f912e74a7f607d2a5d00d5ce2a147cc18) Kq Kq)) (Blend.Twin.joinN (t:=152741) (Blend.purchase naz1 (slim19 0x5345d890957d81c8eb41831d48084005300c7522625141c4176007d7c04a4d94d6ad9452ed60186e322c40007dab2385db78164aca1b0013f4a9de05f036dabc0e66807025abb6b9cc75246f928) Kq Kq) (Blend.purchase naz1 (slim19 0xcd820e016783212cf35ae2415be2f40264c8526d015dd0be008633624380066f35ef6577dab4dde0a000ddfd46c3f800651ca525f5067012a1fe58b3c18606f8) Kq Kq)))
theorem ndh2:BoxSix19.Tariff.Valid 15 2 ⟨13,6633,3367,0,0,0,0,15315,2024357585⟩:=
 ⟨nq1E,by decide,by decide,by decide⟩
theorem nz94:Blend.Twin 3 15 6 59500000000000000 1 2107671 2237670 132178 171164 ⟨40960000,131604616989336,62730452,129268192778953,8291768668160,62730240⟩ ⟨40960000,134367127412736,63598592,130757187493888,8406306723155,63598380⟩:=
 (Blend.purchase naz1 (slim19 0x14ae95be2572f085c95560efac83360838059e0c123b5c4c1df5805d80d9e077d614d5977d6f60023d1800326129116ed1d18602862eaf8d00048fef8f8215b0be732de000d386448bf2ecae0810a6f1865779a1fe58b3c18606f8) Kq Kq)
theorem ndh3:BoxSix19.Tariff.Valid 15 2 ⟨13,6148,3852,0,0,0,0,15527,2052327806⟩:=
 ⟨nq1F,by decide,by decide,by decide⟩
theorem nz95:Blend.Twin 3 15 6 59500000000000000 1 2107671 2237670 132178 168831 ⟨40960000,134369610232174,63599409,130758591912410,8406334693376,63598592⟩ ⟨40960000,144536755830784,66945024,136509685760000,8848726527806,66944207⟩:=
 (Blend.purchase naz1 (slim19 0xcd820e0167832237e5c138ee9dfb100029f53e861c20c08e00862eaf8d00066d5f90709ce8bbfd59a800ecb80ee233661f533506f186a48fa1fe58b3c18606f8) Kq Kq)
theorem nk0d:Low 3 15 6 59500000000000000 2107671 2237670:=
 ((((nB6U.extend (m:=174844) ndh0 ndh1 Dp Kq Kq nz92).extend (m:=173304) ndh1 ndh2 Dp Kq Kq nz93).extend (m:=171164) ndh2 ndh3 Dp Kq Kq nz94).extend (m:=168831) ndh3 ncM5 Dp Kq Kq nz95).finish Dp Dp Kq
theorem nz96:Window 3 15 6 59500000000000000 0 2237671 2670690 0 0 ⟨10000,24840616000,12000,30888188000,0,0⟩:=
 (buy naz1 (slim19 0x384d628455d34ba22b58ecf0b2b865a008cc79b6e805e1bacd5d04264391063a8042c6d20cdc0a901adac0108c89ad2833da9574d0b5b5e) Kq)
theorem nz97:Blend.Twin 3 15 6 59500000000000000 1 2237671 2670690 132178 186238 ⟨40960000,101748035557384,49152348,126518230637338,8080244736000,49152000⟩ ⟨40960000,105320601124864,50577408,127388783976448,8147210377470,50577060⟩:=
 (Blend.purchase naz1 (slim19 0x27905ad03a91826f6130cc3548cd1ca0088d9cc5e801525dc9484a0cdd400597800f7aa873c6df8b88678011305fcf99ce9ccea4647cc18) Kq Kq)
theorem ndh4:BoxSix19.Tariff.Valid 15 2 ⟨13,7652,2348,0,0,0,0,12348,1989069026⟩:=
 ⟨nq1G,by decide,by decide,by decide⟩
theorem nz98:Blend.Twin 3 15 6 59500000000000000 1 2237671 2670690 132178 183390 ⟨40960000,105322170480572,50578034,127389166269177,8147226730496,50577408⟩ ⟨40960000,111748682104832,53141504,128954654994432,8267648940131,53140878⟩:=
 (Blend.purchase naz1 (slim19 0x274db8383aa2a26e5367ab07a48e5120088d37d5e801516532020ed71a21e245800f982c1ca57b1d4a098011d05ff5b9ce9ccea8a87cc18) Kq Kq)
theorem ndh5:BoxSix19.Tariff.Valid 15 2 ⟨13,7026,2974,0,0,0,0,12974,2018476159⟩:=
 ⟨nq1H,by decide,by decide,by decide⟩
theorem nz99:Blend.Twin 3 15 6 59500000000000000 1 2237671 2670690 132178 178652 ⟨40960000,111751116361050,53142475,128955247734372,8267678347264,53141504⟩ ⟨40960000,121719395573760,57118720,131382517788672,8454391428364,57117749⟩:=
 (Blend.purchase naz1 (slim19 0xf4e7d401af0686bea29a8bc92c2eb14c7450d1413b78d8621ac8080bf6570d783031ed40a850d1411cc86cc1af06063ebbc606bc13051ada763ea43f2da21d7cbeb66e15317de04088ff05a000dd7bcb6b63f723afd619001ab496922bfcd230dfd62fe86f605adf0a8f273c7cc18) Kq Kq)
theorem ndh6:BoxSix19.Tariff.Valid 15 2 ⟨13,6055,3945,0,0,0,0,13945,2064071539⟩:=
 ⟨nq1I,by decide,by decide,by decide⟩
theorem nAa0:Blend.Twin 3 15 6 59500000000000000 1 2237671 2670690 132178 172147 ⟨40960000,121723258796038,57120261,131383769875690,8454437023744,57118720⟩ ⟨40960000,137543154024448,63430656,136511066214400,8848844434414,63429115⟩:=
 (Blend.purchase naz1 (slim19 0x17abb0b42a20d098f8df210d9f03a4da120651b8142e19a021b3e064f21d2086cf25ef3d6378b1c716520c8e08fc70c5ed6cbe02870e30140006ef03b059d05f2729ba6801006b895df80911e2fd83aec644329bc15cca37466c88) Kq Kq)
theorem nk0e:Low 3 15 6 59500000000000000 2237671 2670690:=
 (((((Blend.launch (begin_rate nbN1 nz96)).extend (m:=186238) nbN1 ndh4 Dp Kq Kq nz97).extend (m:=183390) ndh4 ndh5 Dp Kq Kq nz98).extend (m:=178652) ndh5 ndh6 Dp Kq Kq nz99).extend (m:=172147) ndh6 ndg6 Dp Kq Kq nAa0).finish Dp Dp Kq
theorem no3f:Low 0 15 6 59500000000000000 (131995*15) 2670690:=
 by
 apply pack Dp
 intro t ht
 change 3≤t∧t≤6 at ht
 obtain⟨h₁,h₂⟩:=ht
 interval_cases t
 · exact nwo0
 · exact nwo1
 · exact nwo2
 · exact nwo3
theorem no3g:Low 2 15 6 59500000000000000 (131995*15) 2670690:=
 (Low.glue nk0a nk0b)
theorem no3h:Low 3 15 6 59500000000000000 (131995*15) 2670690:=
 (Low.glue nk0c (Low.glue nk0d nk0e))
theorem ngg0:naa5 15 6 59500:=
 by
 refine conclude (j:=2670690) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨12287,7487,12420,217,2679290,1479377722915353⟩,⟨4523,2700,4565,79,2702760,26056737908266⟩,⟨1542,954,1563,27,2757133,380991068124⟩,⟨763,462,773,13,2852967,22005176557⟩,⟨565,349,571,9,3112454,7125012783⟩,⟨5217,3569,5594,91,3414290,71491428184760⟩,⟨6368,4570,6928,106,3744006,188229838276808⟩],by decide+kernel⟩
 exact⟨no3f,fun _=>no3g,fun _=>no3h⟩
end Aster71.Contact.BoxSix19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq2a:Hexa18.Net 132178 13 4704 5296 0 0 0 0 15296 2145698770:=Hexa18.naa4 0x40036de00000027102c022530000001de001c01435c0000014b000c007f1d0000009c40040025b30000003bc01400bd1400b9011cc004001de00000004e202c012be803740397000c00494600de0113800c003c5403a4012600140059a00aec01010004000a58000001260 Kq
theorem nq2b:Hexa18.Net 132178 13 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nq2c:Hexa18.Net 132178 12 2214 2148 1019 1119 827 0 16233 2145662006:=Hexa18.naa4 0xd00a5cd902c448ac40b408efdc02c44773c1040b2f3743590cbc705803295b0094c548b028016a65c03c42701004001e198000004e202800ef05c00003f6900c0044554000013f900400131dc0da00736008001fda0330c0e6c0040009fc800001317 Kq
theorem nq2d:Hexa18.Net 132178 12 1809 2041 1101 1131 939 0 16344 2160360000:=Hexa18.naa4 0x18413b0c1c58a500cc0a8086c08c2a446f971040b58db037d0cb730580334f580a3c546705002d1d4c06ec4fb5004001e7b8000004e2014007881000001fec00c00446b00000145c00c0037ef01cc017e8004000f8c018c807f8004000a2e0000012b4 Kq
theorem nq2e:Hexa18.Net 132178 12 3355 2344 1608 1085 0 0 16122 2130987316:=Hexa18.naa4 0xd00a351d0288c8b4c00c009643402b407fc03402348ec097028f101800d965001841728058031a50c06a454f1004001db80000004e20040017bf8001c06480040016fdc0094066a02400b06e89e903a290080020c8035940c900040009d6800001363 Kq
theorem nq2f:Hexa18.Net 132178 12 2978 1404 2809 0 0 0 14213 2123645859:=Hexa18.naa4 0x5804814740000378505003c15ec000037850480313ffc00003785040027580800003785004002362c000003e8030017299c0000378500c00502900000107500c0045668000013880180069e3000003785004000e0b80af80af90040009c4000001388 Kq
theorem nq2g:Hexa18.Net 132178 12 2328 1306 3183 0 0 0 14489 2160367575:=Hexa18.naa4 0x5804908a40000389901c015989c000013880480320e0c00003899040027f928000038990040024780000003e80300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 Kq
theorem nq2h:Hexa18.Net 132178 11 3118 3250 1390 852 0 0 16344 2160360000:=Hexa18.naa4 0x5403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c Kq
theorem nq2i:Hexa18.Net 132178 10 1199 3330 0 0 1649 524 16552 2187810256:=Hexa18.naa4 0xc0085b64000009c40040025e5c000003e801400ae4280000157f004001f0f0000004e200c0048038007c135300c004632008b0135300c003c3903530135300400104f81e1c0671004000abf800001191 Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq2j:Hexa18.Net 132178 14 7511 2489 0 0 0 0 14937 1974342786:=Hexa18.naa4 0x2401cfac80000138802401cfac800001388004002e5d80000027101c011fef80000138800c006bda0000009b900c006b63c000009c4004001ec04000003e8004001ec04000003e800400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 (by decide+kernel)
theorem nq2k:Hexa18.Net 132178 14 7296 2704 0 0 0 0 15026 1986133515:=Hexa18.naa4 0x2401d37400000138802401d374000001388004002ec900000027101c0122e000000138800c006c9e0000009c400c006c9e0000009c4004001ef60000003e8004001ef60000003e80040019d58000004e200c003da200000138800c002d24004401c80014004a7000cc02e700040009c4000001388 (by decide+kernel)
theorem nq2l:Hexa18.Net 132178 14 6709 3291 0 0 0 0 15282 2019968065:=Hexa18.naa4 0x2401e24840000138800400301800000027100400301800000027101c012ae680000138800c00700e8000009c400c00700e8000009c4004001fd18000003e8004001d8b800000449004001a684000004e200c003f5a4000013880240091bd831704e9f014004de083170278f0040009c4000001388 (by decide+kernel)
theorem nq2m:Hexa18.Net 132178 14 5842 4158 0 0 0 0 15660 2069941752:=Hexa18.naa4 0x2401fb820000013880040032a24000002710040032a240000027101c013ac380000138800c0075230000009c400c0075230000009c40040021830000003e8004001ba70000004e200400198700000056a00c0041e480000138802400a0fb067a044760140052f5067a01d660040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq2n:Hexa18.Net 132178 14 4502 5498 0 0 0 0 16344 2160360000:=Hexa18.naa4 0x2401ffd200000157a0040037a800000027101c0159a600000138801c013d7100000157a00c0080e38000009c400400249d8000003e801400c62701374109d004001e450000004e202c011b2902e783f4200c004ca0817580fa402400b8890bb6034c2014005acf0bb600db2004000abd000001196 (by decide+kernel)
theorem nq2o:Hexa18.Net 132178 14 8000 2000 0 0 0 0 12000 1972716000:=Hexa18.naa4 0x34030b4c0000017700040037aa0000001f402c023668000001770004002f4400000025800c0080e80000007d00040026d18000002ee01c00f230000001770004001e460000003e8004001a2c0000004b00040015f90000005dc0040011940000007d0004000ea60000009c40040009c4000001388 (by decide+kernel)
theorem nq2p:Hexa18.Net 132178 14 7589 2411 0 0 0 0 12411 1992020436:=Hexa18.naa4 0x6805fe5340000307b02001b728800001029058045c1000000307b05003a2dd00000307b0080054de00000056304002639180000307b008004438c000006ed004001eacc000003e802801014dc0000307b02000adc640000307b03800f8808201c6bc5004000ea60000009c40040009c4000001388 (by decide+kernel)
theorem nq2q:Hexa18.Net 132178 14 6681 3319 0 0 0 0 13319 2034668677:=Hexa18.naa4 0x6805e033400003407060050970c000034070580445f5c00003407050038fbd00000340704802ecd680000340704002572780000340703801d4d580000340700c005824800000cf7004001a6f4000004e202000a95740000340703800fdd28670c6839014004e0a83330273b0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq2r:Hexa18.Net 132178 14 5554 4446 0 0 0 0 14446 2087603223:=Hexa18.naa4 0x240205a200000138803002825e000001c3701c0163d600000115e01c0140ab8000013880240174b9400001c3701400bcc400000115e0040022130000003e801800afc8000001c37004001974000cc058600c0042bc80000138801c00823685f8c31e90140054a5079a01a060040009c4000001388 (by decide+kernel)
theorem nq2s:Hexa18.Net 132178 14 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x3402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
theorem nq2t:Hexa18.Net 132178 14 7440 2560 0 0 0 0 14965 1978043770:=Hexa18.naa4 0x2401d0ec00000138802401d0ec000001388004002e8100000027101c0120e8000001388048028836800003a7500c006bc60000009c4004001ed20000003e8004001ed20000003e80040019b18000004e200c003d3600000138803800cf198062c875f004000eb8000c009a00040009c4000001388 (by decide+kernel)
theorem nq2u:Hexa18.Net 132178 14 7118 2882 0 0 0 0 15104 1996420809:=Hexa18.naa4 0x2401d77f80000138801400fdb3000000b42004002f2200000027101c01254f00000138800c006da90000009c400c006da90000009c4004001f228000003e8004001f228000003e8004001a020000004e200c003e27800001388024008a8d017e0536a014004b7b017e02c5a0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq2v:Hexa18.Net 132178 14 6607 3393 0 0 0 0 15327 2025892206:=Hexa18.naa4 0x2401e4f8c0000138800400306480000027100400306480000027101c012c4b80000138800c0070a78000009c400c0070a78000009c40040020048000003e8004001cf280000046b004001a81c000004e200c003fa6c00001388024009388837d04d6d014004e79837d0265d0040009c4000001388 (by decide+kernel)
theorem nq2w:Hexa18.Net 132178 14 5587 4413 0 0 0 0 15771 2084642206:=Hexa18.naa4 0x2402047900000138800400336b00000027101c01654100000113d01c013ffe40000138800c00775a4000009c401400bd8a00000113d0040022028000003e8004001c268000004e20040018b28000005bf00c0042a3c0000138802400a576877904179014005473877901a690040009c4000001388 (by decide+kernel)
theorem nq2x:Hexa18.Net 132178 14 7373 2627 0 0 0 0 14993 1981744754:=Hexa18.naa4 0x2401d21980000138802401d219800001388004002ea280000027101c0121d280000138804802894f800003a9100c006c2a8000009c4004001ee2c000003e8004001ee2c000003e80040019c24000004e200c003d68400001388024008611807f056670140049fc807f02f570040009c4000001388 (by decide+kernel)
theorem nq2y:Hexa18.Net 132178 14 7067 2933 0 0 0 0 15126 1999361523:=Hexa18.naa4 0x2401d8d7c0000138801400fa69800000b75004002f3b80000027101c01260180000138800c006df58000009c400c006df58000009c4004001f2f4000003e8004001f2f4000003e8004001a0ec000004e200c003e4dc00001388024008b7281b1052d1014004bc781b102bc10040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq2z:Hexa18.Net 132178 14 6633 3367 0 0 0 0 15315 2024357585:=Hexa18.naa4 0x2401e44940000138800400305100000027100400305100000027101c012bf080000138800c0070808000009c400c0070808000009c4004001ff78000003e800c00574c800000d27004001a7b4000004e200c003f9340000138800c0031068121019e9014004e528363026ab0040009c4000001388 (by decide+kernel)
theorem nq2A:Hexa18.Net 132178 14 6148 3852 0 0 0 0 15527 2052327806:=Hexa18.naa4 0x2401f1130000013880040031bcc000002710040031bcc0000027101c01347d00000138800c0073580000009c400c0073580000009c40040020ea0000003e8004001b0e0000004e2004001a8600000050400c0040ff000001388024009b9a05480480c01400512a0548020fc0040009c4000001388 (by decide+kernel)
theorem nq2B:Hexa18.Net 132178 14 7652 2348 0 0 0 0 12348 1989069026:=Hexa18.naa4 0x340300c300000181e008006e0680000040502c022f0400000181e01400e945000000c0f004002a840000002ae01000991b800000c0f00400222f800000372004001e9d0000003e80140080fd80000181e008002b85400000c0f01c007c1100d983602004000ea60000009c40040009c4000001388 (by decide+kernel)
theorem nq2C:Hexa18.Net 132178 14 7026 2974 0 0 0 0 12974 2018476159:=Hexa18.naa4 0x4003a254000001f3030028944c0000195702c022581c0000195702801cb3d00000195702401781a800001957020012def80000195701c00eb6d800001957004001f398000003e8004001a190000004e201000558340000195701c007de68260c34c9014004c0501da02b460040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq2D:Hexa18.Net 132178 14 6055 3945 0 0 0 0 13945 2064071539:=Hexa18.naa4 0x6805d8338000036790600503afc0000367900400320280000027101000b5b1c00000ae504802e7fac0000367900c0073e38000009c403801d12a800003679030015f90000003679004001a3880000052300c004144c0000138803801017d897f465c70040010578121006610040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem na16:InfoSix19 0 16 6 63144000000000000 63144000000000000 63094564453 ⟨6,15,4,1,1,88328⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,300,5065008,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA2A:Window 0 16 6 63144000000000000 0 2111920 2722034 0 0 ⟨10000,36513658880,15296,35758404010,0,0⟩:=
 (Window.joinL (k:=2418441) (buy na16 (slim19 0x15d80b5d2602b89fd7ab311470c487887b47c66020833fd83749c0e659d3418304864527ac8a5dd42ac0ab8c451c211b028e21ba4e07040ad90a5dd029cfbb503749c0ea0d8a80dd269c1cbeea3f1746c8ea058bdaa7ea802b3ef8cc0425a60d62f04803c4527d669e056360880152885d0ee00d814bb88afc80) Kq) (buy na16 (slim19 0x6129a218aa9ea2ebd5d0651e5c1672fcbe273e18ac3aa2e12c4a8526edae08f52227604244443f712c49e37206af08ec96090f5b1443b736cc7405820050db4369930f1757fd1997c871627ef8bf1803505c8f458b8e18ad93ac28f2e0b6c655b12c4a85412a8c8887ec2662fd903d6c4115f99081b4c907c7c2450bf1803708a03851e5c17f226f8221fa0a376bda0da640441e881051e581d9b44c01b4c80d6b1dbc06d32b8f549812f4e52e42a0c8c9b17128030de25dfec5855bdda2b180449f364ce0017b121ec0170c86d68dceac962e18afc80) Kq))
theorem nrw0:BoxSix19.Tariff.Valid 16 3 ⟨13,4704,5296,0,0,0,0,15296,2145698770⟩:=
 ⟨nq2a,by decide,by decide,by decide⟩
theorem nA2B:Window 0 16 6 63144000000000000 1 2111920 2722034 132178 163280 ⟨10000,37064902080,15486,35949337025,2145698770,15296⟩:=
 (buy na16 (slim19 0xeff8b881aa479212ef0ca2433bb22000c4f362ae9e9b9fb6008746ab9a800a723ea31a6e6e4df39ad002344ea261b67f1896ca6788887533a30044d521463b03) Kq)
theorem nrw1:BoxSix19.Tariff.Valid 16 3 ⟨13,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq2b,by decide,by decide,by decide⟩
theorem nws7:Done 0 16 6 63144000000000000 (131995*16) 2722034 3:=
 (((begin_rate nrw0 nA2A).step (m:=163280) Kq nrw1 nA2B).done Dp Kq)
theorem nA2C:Window 0 16 6 63144000000000000 0 2111920 2266644 0 0 ⟨10000,39128611360,16233,36233704072,0,0⟩:=
 (buy na16 (slim19 0x256d5922416ae0e4de4e61888104f3fbe0882d5c16369a4820b56910ac182d197f35602020b9048dc802f1558731ce8b3f17255d803cada71a0a412380d1c01c4c86fb5f1b6e947144afc80) Kq)
theorem nrw2:BoxSix19.Tariff.Valid 16 4 ⟨12,2214,2148,1019,1119,827,0,16233,2145662006⟩:=
 ⟨nq2c,by decide,by decide,by decide⟩
theorem nA2D:Window 0 16 6 63144000000000000 1 2111920 2266644 132178 161487 ⟨10000,39495217920,16344,36410080000,2145662006,16233⟩:=
 (buy na16 (slim19 0x36227c885f7e57db67c76e750bcfb540086882f0f8007865b54e675ac05a4c91001824d05caa35c239866274787d026a8b0e8befa863b03) Kq)
theorem ndn9:BoxSix19.Tariff.Valid 16 4 ⟨12,1809,2041,1101,1131,939,0,16344,2160360000⟩:=
 ⟨nq2d,by decide,by decide,by decide⟩
theorem nA2E:Window 0 16 6 63144000000000000 0 2266645 2418441 0 0 ⟨10000,38762791232,16122,36057607792,0,0⟩:=
 (buy na16 (slim19 0xf84fd7e1c2d1871150b40cceac33013c985c36816bdbe2c28fbc0a06eb6911ee2845922a887af341d8b0984333aa0c3787d8147de04e4152f07af301e58390028fbc0bd1db300a3ee1aeec485cc4341a842058873aed3000bff766389bc2276d65e20017dd91f020a90a097ec03fdc69831d190fcf5e487cc18) Kq)
theorem nrw3:BoxSix19.Tariff.Valid 16 4 ⟨12,3355,2344,1608,1085,0,0,16122,2130987316⟩:=
 ⟨nq2e,by decide,by decide,by decide⟩
theorem nA2F:Window 0 16 6 63144000000000000 1 2266645 2418441 132178 162599 ⟨10000,39495217920,16344,36410080000,2130987316,16122⟩:=
 (buy na16 (slim19 0x38785d38641dd67057c0a2ef2607aac0086d6c85a800861b377449b8b1ed5296801888a6b4ad0b847abfde7388788c69fe510c8394606f8) Kq)
theorem nA2G:Window 0 16 6 63144000000000000 0 2418442 2722034 0 0 ⟨10000,34107935136,14213,35969510308,0,0⟩:=
 (buy na16 (slim19 0x4479a45077cdc20f1dd7a398180fd376bd1b8e0879705510d2dac3a229cd064a2a1bc692e82febe0d3dfb9a16c34064c5da60ac8482fce1a9c51776169cd2a0265650aa962d111f87850239e98862e0257eadbc3e4c411761c061cc0c0816a31d0d2da83b941f385fd7c1b3b10202b2120c57062a132b2058901930862e0273cbc2839818111f8d4417f5e07564972099590315f09903981815ddc640132b00a0471f404cac2d597c1d7091cd4cea0c88e1f6cf800c388da03b1a8e798f2bb801142d930157c2f8dd7c0113c5fe64b06c8cf92f07cc18) Kq)
theorem nrw4:BoxSix19.Tariff.Valid 16 4 ⟨12,2978,1404,2809,0,0,0,14213,2123645859⟩:=
 ⟨nq2f,by decide,by decide,by decide⟩
theorem nA2H:Window 0 16 6 63144000000000000 1 2418442 2722034 132178 167201 ⟨10000,35006730272,14489,36410170900,2123645859,14213⟩:=
 (buy na16 (slim19 0x377b437862b711dfe7e24da4e1d7ebc0086bca66c00075adcb74295497d25972001502655197679b2389dc6a947097f91f58cc56bc583d1) Kq)
theorem nrw5:BoxSix19.Tariff.Valid 16 4 ⟨12,2328,1306,3183,0,0,0,14489,2160367575⟩:=
 ⟨nq2g,by decide,by decide,by decide⟩
theorem nws8:Done 0 16 6 63144000000000000 (131995*16) 2722034 4:=
 (Done.join (((begin_rate nrw2 nA2C).step (m:=161487) Kq ndn9 nA2D).done Dp Kq) (Done.join (((begin_rate nrw3 nA2E).step (m:=162599) Kq ndn9 nA2F).done Dp Kq) (((begin_rate nrw4 nA2G).step (m:=167201) Kq nrw5 nA2H).done Dp Kq)))
theorem nA2I:Window 0 16 6 63144000000000000 0 2111920 2722034 0 0 ⟨10000,40911581952,16344,36871160000,0,0⟩:=
 (buy na16 (slim19 0x2991ba5c46eb63b1652261bcdd692fa0089faa63300201668581ba1b679858af001707cb3d2d4a256d89c015e461077acfb911bab47cc18) Kq)
theorem nrw6:BoxSix19.Tariff.Valid 16 5 ⟨11,3118,3250,1390,852,0,0,16344,2160360000⟩:=
 ⟨nq2h,by decide,by decide,by decide⟩
theorem nws9:Done 0 16 6 63144000000000000 (131995*16) 2722034 5:=
 ((begin_rate nrw6 nA2I).done Dp Kq)
theorem nA2J:Window 0 16 6 63144000000000000 0 2111920 2722034 0 0 ⟨10000,41914555648,16552,37606742560,0,0⟩:=
 (buy na16 (slim19 0x269b60c8449b02985eea1321ab268220089757940001bfdc9f21052242aa87a6001c0ec14cc6999c32c48033fc68549caba711269c7cc18) Kq)
theorem nrw7:BoxSix19.Tariff.Valid 16 6 ⟨10,1199,3330,0,0,1649,524,16552,2187810256⟩:=
 ⟨nq2i,by decide,by decide,by decide⟩
theorem nwt0:Done 0 16 6 63144000000000000 (131995*16) 2722034 6:=
 ((begin_rate nrw7 nA2J).done Dp Kq)
theorem naU7:InfoSix19 2 16 6 63144000000000000 63144000000000000 63094564453 ⟨6,30,7,2,2,88356⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,342,5788580,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAb3:Window 2 16 6 63144000000000000 0 2111920 2289848 0 0 ⟨10000,32894437408,14937,32883679004,0,0⟩:=
 (buy naU7 (slim19 0x2c470ec483d6212b10c0834bc107a8bfc213c688307468006978412c7fadc1a5e273efcb367177936b52028667f306802361d03cc8413cbda4099804166b1a7639f68329ec032548c0297df5ed3c680afc80) Kq)
theorem nba3:BoxSix19.Tariff.Valid 16 2 ⟨14,7511,2489,0,0,0,0,14937,1974342786⟩:=
 ⟨nq2j,by decide,by decide,by decide⟩
theorem nAb4:Blend.Twin 2 16 6 63144000000000000 1 2111920 2289848 132178 175499 ⟨40960000,134735916566560,61182041,134691714270590,8086908051456,61181952⟩ ⟨40960000,135968279756800,61546496,135367676764160,8135191086711,61546407⟩:=
 (Blend.Twin.joinL (t:=2202348) (Blend.purchase naU7 (slim19 0xf98e2b62f36f068f4aef12e2c82ac2d9a87150c116bc6e825c5a078c39c6097170fc0c8dcc207931954197a60e1117b5f152e028486629a000949c1ef399ab4a75d9e7001446805ca7aa7dd85d0834a0695377973c0e2a147cc18) Kq Kq) (Blend.purchase naU7 (slim19 0x849e1e4192e583bad4858b044c1a8d059c4b8b20ba775bc1f79f05090d9c0c972822d78dd04b8b40fb907dc192e60752429a064b90b6d3bf9a7c96d4d4c19c83afae14ed4a0de04048fad668009164418b8ba1e15595358013d6ffedd7050682e6463234685007973c0e2a147cc18) Kq Kq))
theorem ndh7:BoxSix19.Tariff.Valid 16 2 ⟨14,7296,2704,0,0,0,0,15026,1986133515⟩:=
 ⟨nq2k,by decide,by decide,by decide⟩
theorem nAb5:Blend.Twin 2 16 6 63144000000000000 1 2111920 2289848 132178 174458 ⟨40960000,135969128914944,61546752,135368150447860,8135202877440,61546496⟩ ⟨40960000,139446431514624,62595072,137307885199360,8273755359690,62594816⟩:=
 (Blend.Twin.joinN (t:=153318) (Blend.Twin.joinL (t:=2202348) (Blend.purchase naU7 (slim19 0xf016d2a2f36f0640982312e2c829c85f287150c118cd39825c5a079f75a8097171e48851bcaffde723a156d75df12fb2c30ae028461878580091a1b74a24650c4cebff001735fb949d0d1efa080c42d06e4557c2920e2a147cc18) Kq Kq) (Blend.purchase naU7 (slim19 0x7f00745192e5838cea098b044c191352704b8b20b0fd1341f79f04e9c0670c97282302f1984b8b40fd1370c192e6075f51e8064b91e132a2fb5d62e38e215726154ebb9c0a92e04046387100008d85a963bb74c0eb7bd400177892365bfa4983744c41706e6417b3a5ce2a147cc18) Kq Kq)) (Blend.purchase naU7 (slim19 0xabdf0261d515310035661b36f4040a12b63d086ec5913a9600846a6390800c0d8b0ce087ead0e9bec001d83ae0445e5849da00e53c475d537dd858ea8a87cc18) Kq Kq))
theorem ndh8:BoxSix19.Tariff.Valid 16 2 ⟨14,6709,3291,0,0,0,0,15282,2019968065⟩:=
 ⟨nq2l,by decide,by decide,by decide⟩
theorem nAb6:Blend.Twin 2 16 6 63144000000000000 1 2111920 2289848 132178 171536 ⟨40960000,139447685484864,62595450,137308584830978,8273789194240,62595072⟩ ⟨40960000,144582693617664,64143360,140173576306688,8478431442505,64142982⟩:=
 (Blend.purchase naU7 (slim19 0x22db7d9059e0c5454b14a52230d8b4c008368f112800456a295144844750bdad800d7aad99beaf0999c04a6f1865fe3794b04b3c18606f8) Kq Kq)
theorem ndh9:BoxSix19.Tariff.Valid 16 2 ⟨14,5842,4158,0,0,0,0,15660,2069941752⟩:=
 ⟨nq2m,by decide,by decide,by decide⟩
theorem nAb7:Blend.Twin 2 16 6 63144000000000000 1 2111920 2289848 132178 167395 ⟨40960000,144584842719616,64144044,140174842162160,8478481416192,64143360⟩ ⟨40960000,153385415213056,66945024,145358520320000,8848744141752,66944340⟩:=
 (Blend.purchase naU7 (slim19 0x22db7d9059e0cafcc82cafed46f4f2c008368f112800456a295144844750bdad801020d95259d9c6a5f1146f186df0c794b04b3c18606f8) Kq Kq)
theorem ncM6:BoxSix19.Tariff.Valid 16 2 ⟨14,4502,5498,0,0,0,0,16344,2160360000⟩:=
 ⟨nq2n,by decide,by decide,by decide⟩
theorem nk0f:Low 2 16 6 63144000000000000 2111920 2289848:=
 (((((Blend.launch (begin_rate nba3 nAb3)).extend (m:=175499) nba3 ndh7 Dp Kq Kq nAb4).extend (m:=174458) ndh7 ndh8 Dp Kq Kq nAb5).extend (m:=171536) ndh8 ndh9 Dp Kq Kq nAb6).extend (m:=167395) ndh9 ncM6 Dp Kq Kq nAb7).finish Dp Dp Kq
theorem nAb8:Window 2 16 6 63144000000000000 0 2289849 2722034 0 0 ⟨10000,26426752000,12000,32860904000,0,0⟩:=
 (buy naU7 (slim19 0x20245e4c3ea862b5a665c732926503a0085e8add98014608eec72c81e5d88d1c001555a283bfda99e7f000214466e1f9ce9ccfaa1480f6c) Kq)
theorem nbN2:BoxSix19.Tariff.Valid 16 2 ⟨14,8000,2000,0,0,0,0,12000,1972716000⟩:=
 ⟨nq2o,by decide,by decide,by decide⟩
theorem nAb9:Blend.Twin 2 16 6 63144000000000000 1 2289849 2722034 132178 186238 ⟨40960000,108245060876896,49152411,134598533046104,8080244736000,49152000⟩ ⟨40960000,112686845526016,50835456,135705256361984,8159296401420,50835045⟩:=
 (Blend.purchase naU7 (slim19 0x1e9e68ec3ea862a471f9a2d424077920085bfa64b001396208bb4a9525b190dc0015dd677b36cea965d500245c67a219ce9ccfaa1480f6c) Kq Kq)
theorem ndi0:BoxSix19.Tariff.Valid 16 2 ⟨14,7589,2411,0,0,0,0,12411,1992020436⟩:=
 ⟨nq2p,by decide,by decide,by decide⟩
theorem nB60:Blend.Run 2 16 63144000000000000 2289849 2722034 ⟨14,7589,2411,0,0,0,0,12411,1992020436⟩:=
 (Blend.launch (begin_rate nbN2 nAb8)).extend (m:=186238) nbN2 ndi0 Dp Kq Kq nAb9
theorem nk9v:Blend.Twin 2 16 6 63144000000000000 1 2289849 2505941 132178 157535 ⟨40960000,112689241861504,50836364,135705853437358,8159315705856,50835456⟩ ⟨40960000,122502235684864,54554624,138150877093888,8333960252751,54553716⟩:=
 Blend.purchase naU7 (slim19 0xb122fa61e4e72048a8572745220df81e9b478df9c281f2960084c2d2ce000e0197d8eac4e2c51159c001b6717927466375343cc3a14709d07973c0f273c80f6c) Kq Kq
theorem nk9w:Blend.Twin 2 16 6 63144000000000000 1 2289849 2397895 157536 182892 ⟨40960000,112689241861504,50836364,135705853437358,8159315705856,50835456⟩ ⟨40960000,122502235684864,54554624,138150877093888,8333960252751,54553716⟩:=
 Blend.purchase naU7 (slim19 0x8f7be871bf9a842cb2ee8cd26c1eee95a05d4020e3d5e3429f670682d0e912a6782f439d78828d4154144e837f36097738d01750104581767095338202a2f0037f340f1b846c12a660742022e04a9918a7b263c90b239f781f99d9321c697c25460604cb463d800af19c93682c2fbabc18c801a22c1b3e8478261e8ca347c6e42972e08cf273c80f6c) Kq Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nAc0:Blend.Twin 2 16 6 63144000000000000 1 2289849 2722034 132178 182892 ⟨40960000,112689241861504,50836364,135705853437358,8159315705856,50835456⟩ ⟨40960000,122502235684864,54554624,138150877093888,8333960252751,54553716⟩:=
 (Blend.Twin.joinL (t:=2505941) (Blend.Twin.joinN (t:=157535) nk9v (Blend.Twin.joinL (t:=2397895) nk9w (Blend.purchase naU7 (slim19 0xba240f61fc61268c6e83211fa5945c2492c574c09c4e0d5e0084ff96df80104b1aba821df84dc81e1801dfeea65ce906ba1b5ce3418704f06f0098fe30080f6c) Kq Kq))) (Blend.purchase naU7 (slim19 0xe6b494421fdf1fbff3c426242db05a331fae6a4977efa7060085c690438016a23f9634f53d1a85787001d9f91c100fc737146ce25386c0487973c10fef080f6c) Kq Kq))
theorem ndi1:BoxSix19.Tariff.Valid 16 2 ⟨14,6681,3319,0,0,0,0,13319,2034668677⟩:=
 ⟨nq2q,by decide,by decide,by decide⟩
theorem nAc1:Blend.Twin 2 16 6 63144000000000000 1 2289849 2722034 132178 176233 ⟨40960000,122505209991136,54555751,138151618177532,8334002900992,54554624⟩ ⟨40960000,134684994174976,59170816,141186355699712,8550769866862,59169689⟩:=
 (Blend.Twin.joinL (t:=2505941) (Blend.purchase naU7 (slim19 0xbd0b57e20e1f5797a935ea70d2023c24223499a88228331600850b6d7e801281827bad4f9fff6ebc8802b8b3763ede29ee25694498c7f52f823cf1070f8875c3) Kq Kq) (Blend.purchase naU7 (slim19 0xaa4139c1cfed21b0bd28e3e90fcee20c03a8b3a796a7aa8e008465f47b8009f15b36ec23850a357e28015d92e107c49a2dc188c4e4065ccf8146e4e7f6066c88) Kq Kq))
theorem ndi2:BoxSix19.Tariff.Valid 16 2 ⟨14,5554,4446,0,0,0,0,14446,2087603223⟩:=
 ⟨nq2r,by decide,by decide,by decide⟩
theorem nAc2:Blend.Twin 2 16 6 63144000000000000 1 2289849 2722034 132178 169131 ⟨40960000,134687738876416,59171856,141187374657540,8550822801408,59170816⟩ ⟨40960000,145927291273216,63430656,145360006963200,8848867966098,63429616⟩:=
 (Blend.purchase naU7 (slim19 0x97251541933b426a057603f6e49f58008424dae5f2db0b560083c613608006143959b30c704be13338017397780ea30d5595796720475266794b04c99d0606f8) Kq Kq)
theorem ndi3:BoxSix19.Tariff.Valid 16 2 ⟨14,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq2s,by decide,by decide,by decide⟩
theorem nk0g:Low 2 16 6 63144000000000000 2289849 2722034:=
 (((nB60.extend (m:=182892) ndi0 ndi1 (by decide) Kq Kq nAc0).extend (m:=176233) ndi1 ndi2 (by decide) Kq Kq nAc1).extend (m:=169131) ndi2 ndi3 (by decide) Kq Kq nAc2).finish (by decide) (by decide) Kq
theorem nay1:InfoSix19 3 16 6 63144000000000000 63134444412029106 63085008865 ⟨6,28,3,1,2,88625⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,745,12606240,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAc3:Window 3 16 6 63144000000000000 0 2111920 2234848 0 0 ⟨10000,32894437408,14937,32883679004,0,0⟩:=
 (buy nay1 (slim19 0x29c9ae40480a11346b6c62104a08d4688e0f0218402d0f986c0f21cdc4c983006b0cd1b2d81502f059b1a1009014026711f8c3c086100a1a461803506732d2b090140276fd358300680e469cac0c01a7c3b820db4fb381f52060b419615002aa854f6a537a8be33b5e803aab869473ea1c8e264021f88889ab12121382bcafc80) Kq)
theorem nAc4:Blend.Twin 3 16 6 63144000000000000 1 2111920 2234848 132178 175499 ⟨40960000,134735712063360,61181980,134691601014160,8086908051456,61181952⟩ ⟨40960000,135130634649600,61296640,134903778426880,8102063580936,61296612⟩:=
 (Blend.purchase nay1 (slim19 0x1021f9411bf9a877017ce8cd26c367a3f345d40218ba4fdc29f670b1c118412a6704edb2b10828d0226d7eac37f340eb8c9ce17500061f4190095338272dc7e037f340ed3ab8012a66057fe29204a990c1a9034d2c183f9ea2a97f9cc86dc46affe0608b1f17e000f3e87dd97a07147d0e7f8016f5aa8b1ff93a774ec820cc6c1689ce9ccf273c875c3) Kq Kq)
theorem ndi4:BoxSix19.Tariff.Valid 16 2 ⟨14,7440,2560,0,0,0,0,14965,1978043770⟩:=
 ⟨nq2t,by decide,by decide,by decide⟩
theorem nB61:Blend.Run 3 16 63144000000000000 2111920 2234848 ⟨14,7440,2560,0,0,0,0,14965,1978043770⟩:=
 (Blend.launch (begin_rate nba3 nAc3)).extend (m:=175499) nba3 ndi4 (by decide) Kq Kq nAc4
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nk9x:Blend.Twin 3 16 6 63144000000000000 1 2111920 2174848 132178 142926 ⟨40960000,135131097434208,61296779,134904035705426,8102067281920,61296640⟩ ⟨40960000,137026200403968,61865984,135957591351296,8177321256625,61865845⟩:=
 Blend.purchase nay1 (slim19 0x3dcadaa06e2e81eafca0636b3f0f3d13721b285079120fb8d7b543c1dc2446b1401dd93e843526b0ed1ce0a1a61b075b7e748d18043a70af8067f981d02ad3a339960e6685c5199b08725da838cb4b038c3918c64dee1c2c27b4320c20dfb436c18d4686f0398d0c516037168b9461c461b55a59c307ee0d9002d5180dc86ba97548bee0c35697bbc5ea9c1a7f1eaa2ef190d24bfdd174720684f8438b8abc33bc85505b8f419a8a48c2d6450cb9835c16808064f5a4c8b276c320f86ac5874a18d2266e2bd700c4e44ec15b9d8619bb660ac4183062a360555a217fbb6202a49c0be30d7714f3385e420068a60c82eb5cb54523fa17254b9c28bc80b77d4aa142c905ae840689fd742d08ee9c4f250164edef4272f30b0ca3881365f0578ebe8899a242b5c31644c0a81578824425a1f0aa1762c129f5054353958936d029af730448efe14a225402414a0a3648cb11d8a850dbfa208d3802802d83845d5613cbda582287609cb24a01112084d82e370870302656526842bae12f591aa20fa1096001c5104b604a29d8e880cdc24a9d3843fa04121f5e281f6cd08f4e9bc0f84c046d126e07a98c22fd81ec3c85c114939381ddf90889d4f50ebe18437891607463821513fdc396b210731cba1c524081ecd620df778402068806e2e81fa535b43650a0f9d1d041ac5007b3d0560d30d83cc8979867f981df94850333600ec72cc01937b0748db930c6a3039710dc061c441c4da374301b80df1621a17aa706ddfa570ba390361a26505b8f41aa241d82d0100d1bb23e161d2067327720adce832c3b9b0555a018f721fc29e660c47eec8148fe060bc07e0a16482f9d03f04f250176e621826cbe0b87538e1302a05abd588094fa82ca0ca8848efc15f1f8e423b140aca03e611755054da62108890029b363f842bac147d5ba82096c0a10ceb80fe8104f19ff007c26026d817403c85c13123c4c1d7c2095c9c7e0e5ac04983f8906fbb824132f003650811b311a41a61a08aebcfc0ccd8044237b3063518216a9ee0301b81062dc40174720808cb540b40403f0611e056e701ee5a69829e640f258b40142c8076ce16009b2f03a3e46504a7d01c8e21e023b140e005b701112006ddc6940825b035e30e403e1301a7026a81d7c00cf9b17c0df76065eda740698603211009031a88189aed50174700c197cb00adce05f43b76050b202eea28c0253e8171fb660111200b688e0807c2605a26038037dd02c927ea018d4016108b180adcc0aefcfa404a7c056dac5a01f0902b2be1200c6a0157d84a804a7c0ab6c6d0018d4055988be006351881951c2698df6a18137bd4285437fe82664707c6c65a0009de8ab881d13301e8a828015dda59a6328d4c00b8a44906d5bac8a550ddea87cc18) (by decide+kernel) (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nk9y:Blend.Twin 3 16 6 63144000000000000 1 2174849 2204848 132178 137552 ⟨40960000,135131097434208,61296779,134904035705426,8102067281920,61296640⟩ ⟨40960000,137026200403968,61865984,135957591351296,8177321256625,61865845⟩:=
 Blend.purchase nay1 (slim19 0x3de884d86e1fe1ea9a2143685c0f2f810c1afdc8785189e8d5c583b93867869ce61d7f2464345d00e9a42f919e96873a77d20cd224393e8360657cc1c54a488323430e0503ec18d5006efdae88c47f436e99fd0612b41b2a34b2300b70d6fc8af17c0986a53dce8bbdc03494bb4c5cd9a19ffc4a82de2a0cda962316ac3865aa5210b3390323ffad45888218d566fe2bb9e0c4564511597d06100ce98aa95c2feb3ed85436817ab0bfc299110bb03cb01483705c579e78a1f2c2d96ad844fe501680be32276840b1b179f136f0857ae8530994f82b4228d44b936155688a2253f80a85ff02125aa85305d26890ac828edc7a84741c142c5d022316b09f0ebcb1146404e5d4e78880942699a26042f041302505e20edf095be89f1031e049b54f987f66424459fa03e9ea11d856561ec5208c6ef7a0f1d78450da71876c3021f1ede03a4d210ae86921c9c608320c6a0e0918406695086e1fc1f9e7a8035fb80f84d8661a739079d3b720cf4b03bc063d0657cc1d4b7da831aa00e5b68c6184ad0708873e0be048371b05f05cd981af8f3082d5860d3236f4162200673fd1d0acbe832770f385436818a728642906e0c096bfa13f9405dfa19c09b7802dd4af284b9341665c78024b540af110d811d070557da6508a32029bb61f042f04145d0b582063c09eebfaa0fa7a04d7d073078eb825c4bb003a4d01266ee841c12208f689d00d7ee045d3ba8067a5821fd493031aa0108a50dc17c08080c1d7a0b56103ea21880565f01e76cf802906c0ed11a20136f00734ee4c092d503817cfb0451901b4b54882063c0d4944dc0f1d6067897080704803276d36033d28189e6ec817c080c0617580acbe05e15c3c04dbc02e15fce0228c8169d91a80f1d40b1f01cc067a4057b3eba02b2f02b563690114601578f340067a40aab7bc00228c05515fc4008a31b9967248b5be805f414e6b027536f80895e3307cfbaf00009f852a2b18c469dd613b8015bf6aed30f15bd8c3cc3f9c6cde2c5bdd4de68c7cc18) Kq Kq
theorem nk9z:Blend.Twin 3 16 6 63144000000000000 1 2204849 2234848 132178 137552 ⟨40960000,135131097434208,61296779,134904035705426,8102067281920,61296640⟩ ⟨40960000,137026200403968,61865984,135957591351296,8177321256625,61865845⟩:=
 Blend.purchase nay1 (slim19 0xf211f201ae7f075ce5600d144c3949f0d065a521bd655f43153e0d83db8d17ea9868e49368b95a432d51ca859afc189c05482b5940be6bc7c14ed485bfbca98a16f82c60f74c4dba81562038c255e90a49c9fa11eff04f14da888985025edb76441c52122896081f63f08ad2b2c0ef2a042309eb0719a41f7c2b2035cfe0ef0127419694071115c80bf5483551bd9059afc190da8ac29da80bb975a6136ea057c8b5508f7f8291214c841c50132872d41de5408e9265c0d73f0422509f05faa01ea1839829da80e2d0b3411efe0691de6c07795030ee29202fd5016f8c7d011efc0aeeb25805faa054d12dc017ea1b1a0619647fa4af4c13b88b7525ad65c6e61207c43a700009d5d48868cab96cf6e3b0015439d36f715dba7f84c3f446bb6cc29b74dd3a47b160) Kq Kq
theorem nk9A:Blend.Twin 3 16 6 63144000000000000 1 2174849 2234848 137553 142926 ⟨40960000,135131097434208,61296779,134904035705426,8102067281920,61296640⟩ ⟨40960000,137026200403968,61865984,135957591351296,8177321256625,61865845⟩:=
 Blend.purchase nay1 (slim19 0x1dc0f7ec34cb20e09db5518d810699a16f8ba5483172d18456f44170c6476285f20aafbf9c12a2104ecae4a888a44240c5fe43e1c21059ed021bf31075705e10c6c08340adf8056f4416b076682544209dad9e80f870043d17e00636001ced2d50254400c663c100c6c005810f50031b01b49180a4dd4a70160157aa4937720dfe9960887db93d7800a942f43f77acf847be428015fb9deb25f3fa52c4cc3d786ca04c21060df98c7cc18) Kq Kq
theorem nk9B:Blend.Twin 3 16 6 63144000000000000 1 2111920 2234848 142927 153674 ⟨40960000,135131097434208,61296779,134904035705426,8102067281920,61296640⟩ ⟨40960000,137026200403968,61865984,135957591351296,8177321256625,61865845⟩:=
 Blend.purchase nay1 (slim19 0xebad1921a26486c6cef40bfc383181dd2c572a41666d8b0273970a067d80116ed846ce0eb07a0801eb524b8344c80d0291ea15ca905625b1508b7682327b118344c80e1a26f8116ec05c86f22045bb1d18c7d3817c3b4bd416457fb6e980c5e5860607f40b67800b3e243eba36fd7fdeda58016dd32c0706eb7bc928c401c6db6fc39160e2a147cc18) Kq Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nAc5:Blend.Twin 3 16 6 63144000000000000 1 2111920 2234848 132178 175171 ⟨40960000,135131097434208,61296779,134904035705426,8102067281920,61296640⟩ ⟨40960000,137026200403968,61865984,135957591351296,8177321256625,61865845⟩:=
 (Blend.Twin.joinN (t:=142926) (Blend.Twin.joinL (t:=2174848) nk9x (Blend.Twin.joinN (t:=137552) (Blend.Twin.joinL (t:=2204848) nk9y nk9z) nk9A)) (Blend.Twin.joinN (t:=153674) nk9B (Blend.purchase nay1 (slim19 0x1b5763242fd8b0b17135c132378441bb6d072d4c17c9b2982646e07388c000991b228d787da98b99aad81c00d665ce3ba6aca6028820675a800cecfcf278ae48eb2d41d001678801a16783c53791230186bfa3b2d144e5a9c7cc18) Kq Kq)))
theorem ndi5:BoxSix19.Tariff.Valid 16 2 ⟨14,7118,2882,0,0,0,0,15104,1996420809⟩:=
 ⟨nq2u,by decide,by decide,by decide⟩
theorem nAc6:Blend.Twin 3 16 6 63144000000000000 1 2111920 2234848 132178 173559 ⟨40960000,137026939926240,61866207,135958003950854,8177339633664,61865984⟩ ⟨40960000,140055283630080,62779392,137647599140864,8298025004379,62779169⟩:=
 (Blend.Twin.joinN (t:=152868) (Blend.Twin.joinL (t:=2174848) (Blend.purchase nay1 (slim19 0x24999d7c41fc6119645fe1fac5886fdf8c0f2d4040a4e9447422a1ee56ff2376da0ebc38741a64f8702dbf30c898c353cfe205f050193197802cded0be25d77151d90595faeb09e5dc29f17aac49e78139e4876225010923579e0fd62843cad140742281f467ab834c9e0e598cfa17c14068bb04a0a8ec82f7ca81849e781568bef41fac4099c15ca0d327044ebeba0547601f0aa8581fac40e315aa40a8ec06ae1cce02a3b644c9e5cfdd53cffb8195effeb70a2d3268e0c8981aeb980174f9df245d5b29609026803ed77f622cafaf0ab48c7ad092084f40a9112808989f7) Kq Kq) (Blend.Twin.joinN (t:=142523) (Blend.purchase nay1 (slim19 0x23bb4cb840d0110d5f2131e80087e720398e4c043b1a48506ac021b8a7016319010cc53f5c16e0085e350fe0a7c042b2703f04c402139e48762250108d78b230f40003f20fdf06ac001bda6c042dc000c23834613100053a24c107a00023bbcd582dc000f5a36100f40006d4bf7403d00594fa15acba15d85d0016e2758de5c714156088972b0938017a6739d9cc9bc1f02fac004737167327f0dad2c588a384991cef40a9112808989f7) Kq Kq) (Blend.purchase nay1 (slim19 0x542285d0977dc1cf59bd8327f40860ba880c9fd2854f21c6a171008fe0005282c486a6781f60186f53fde80086ba9fc65da3916629b48016845b1c392d45a9694c79c07426fbdedd0c9fd46f928) Kq Kq))) (Blend.purchase nay1 (slim19 0xcb122c8162b321221eb5b8f46b00c000143e9cf2f7eb0e3e00861a507780065797d98b656e9a52ff9000e7e7f6b75edf0ea85d06d9c6a25ea1fe58b1598606f8) Kq Kq))
theorem ndi6:BoxSix19.Tariff.Valid 16 2 ⟨14,6607,3393,0,0,0,0,15327,2025892206⟩:=
 ⟨nq2v,by decide,by decide,by decide⟩
theorem nAc7:Blend.Twin 3 16 6 63144000000000000 1 2111920 2234848 132178 171034 ⟨40960000,140056757396352,62779836,137648421640864,8298054475776,62779392⟩ ⟨40960000,146091830280192,64598016,141016559140864,8538635725776,64597572⟩:=
 (Blend.purchase nay1 (slim19 0x336a4ad059e0c657cb3b22560c5bacc00862f151000069c0dde3c8427b7fb72a800dd5b9c3e4239cb1f58c6f1867192a1fe58b3c18606f8) Kq Kq)
theorem ndi7:BoxSix19.Tariff.Valid 16 2 ⟨14,5587,4413,0,0,0,0,15771,2084642206⟩:=
 ⟨nq2w,by decide,by decide,by decide⟩
theorem nAc8:Blend.Twin 3 16 6 63144000000000000 1 2111920 2234848 132178 166215 ⟨40960000,146093610940576,64598589,141017619189980,8538694475776,64598016⟩ ⟨40960000,153385415213056,66945024,145358520320000,8848758842206,66944451⟩:=
 (Blend.purchase nay1 (slim19 0x336a4ad059e0cc188879bf7964b3dec00862f151000069c0dde3c8427b7fb72a80107706cfc46e840f6b166f186ee88a1fe58b3c18606f8) Kq Kq)
theorem nk0h:Low 3 16 6 63144000000000000 2111920 2234848:=
 ((((nB61.extend (m:=175171) ndi4 ndi5 Dp Kq Kq nAc5).extend (m:=173559) ndi5 ndi6 Dp Kq Kq nAc6).extend (m:=171034) ndi6 ndi7 Dp Kq Kq nAc7).extend (m:=166215) ndi7 ncM6 Dp Kq Kq nAc8).finish Dp Dp Kq
theorem nAc9:Window 3 16 6 63144000000000000 0 2234849 2369848 0 0 ⟨10000,32894437408,14937,32883679004,0,0⟩:=
 (buy nay1 (slim19 0x1d6f0866325cb0d059ed11608905aa21cf097160268f45343ef3e0fe9d6ac192e5064928da09716025285358325c80c70dd5c0c972204b677aa4b22aa74a040834e650000c3fb5a97f00bd64fb0ee000fe2816c378496ee42801c3061afb9ce9cce2a147cc18) Kq)
theorem nAd0:Blend.Twin 3 16 6 63144000000000000 1 2234849 2369848 132178 175499 ⟨40960000,134735806406400,61182008,134691652827936,8086908051456,61181952⟩ ⟨40960000,135517063741440,61411328,135116007653376,8117219110416,61411272⟩:=
 (Blend.purchase nay1 (slim19 0x1f6006b0367a70f1995d51a2648741980e8c87ac37b35e4c5fe1c1aad09c02dc300cc03ddd15ca9061502340a59d02e4f7c604e72e15fb9048250b90a67c764116ed84e8f0aa082bf424f080143d040114d04dc1c542081116f00d13203bdf7c705fe1c1b9c5bb02b9520ca559f4139cb05bedaf308b768295f29203d0401268b0041a2640814d5160ae54037df90c045bb017bd26101a2640a8ef31408b7604e41b8e022dd074d9b305998193a101f293af0949890cf560c88233bdf000b19622f542120367507d801143a906c3598fa28e06201863fe99ce9cce2a147cc18) Kq Kq)
theorem ndi8:BoxSix19.Tariff.Valid 16 2 ⟨14,7373,2627,0,0,0,0,14993,1981744754⟩:=
 ⟨nq2x,by decide,by decide,by decide⟩
theorem nB62:Blend.Run 3 16 63144000000000000 2234849 2369848 ⟨14,7373,2627,0,0,0,0,14993,1981744754⟩:=
 (Blend.launch (begin_rate nba3 nAc9)).extend (m:=175499) nba3 ndi8 Dp Kq Kq nAd0
theorem nk9C:Blend.Twin 3 16 6 63144000000000000 1 2234849 2302348 132178 142844 ⟨40960000,135517505448352,61411461,135116254288142,8117226512384,61411328⟩ ⟨40960000,137326295252992,61956096,136126223654912,8189367181439,61955963⟩:=
 Blend.purchase nay1 (slim19 0x2001301a392280f6298e11b6cb87624e498d2418389a8e24648ea1b115c7e2ffe40ceabd4916da9862668ae8adb082ebbad6452462162218aa26da00a7335ac1248784eab48e0891f824dea3a43ffda1133f01c1db5c07fc5a8f0db6583af6afc8648e81b09cbb82db520c66ef2c1491805a7b23209243829017b183ffd81279bd641b6ca08493a820b6d403b5d9960492181ab43c881b6c80c3182e40924205bba59202490215ed8261cae69dff416fb706da2690edeb60c884f4cdf000d0acc89932cc0befed5d001d023d2d2e756cd0084a4b8c745bfcfae94edae482b0a) Kq Kq
theorem nk9D:Blend.Twin 3 16 6 63144000000000000 1 2234849 2302348 142845 153511 ⟨40960000,135517505448352,61411461,135116254288142,8117226512384,61411328⟩ ⟨40960000,137326295252992,61956096,136126223654912,8189367181439,61955963⟩:=
 Blend.purchase nay1 (slim19 0xed90afb1a68b06885d2e8b8dcc2d2252304f3a0130168b22102d07b954fb0d34583010c4304f3a011fd7e201a68a069153a8069a21fedd547bb2ad3667c17651719af41e22d06040850bbe2000dd8586bfd92d9e86d5c3001c0c2bc20beef786b74a490072bf6cce6f0edae480f6c) Kq Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nAd1:Blend.Twin 3 16 6 63144000000000000 1 2234849 2369848 132178 174844 ⟨40960000,135517505448352,61411461,135116254288142,8117226512384,61411328⟩ ⟨40960000,137326295252992,61956096,136126223654912,8189367181439,61955963⟩:=
 (Blend.Twin.joinN (t:=153511) (Blend.Twin.joinL (t:=2302348) (Blend.Twin.joinN (t:=142844) nk9C nk9D) (Blend.purchase nay1 (slim19 0xff1c9db1c86707c21c548dddcc3c5aa2906bc301d5233ce344bd0e3b8c93195b106e700658c481c3581dae45f15819e5dd182df510c856879162fb060bf25f0ab26c2ea98e90526801679cafc279e50acf665c130448530f7ab891cb827d1f29445ba6130e1dda214780919a6f70fd8e845622da07870820fbb148390ce0fa3388a1af0c076457640cad8837b900485f1581a4110d42c5f60c59b992149a005cae9a40982202b561ec845ba414333f4c1fb1c096328d20e4330459c0e60656c02031ccf02c5f40ee09ab81304406e2051207ec70332a242032b6017f962f8130440b63be600656c058422580195b1f1e2877076ef77dc413b68c9a90a8fdc3a612082fb039800bae7b95079e2eb66ee090019fdad385307c257260a4c0c6fb56c7c984ea8a87b160) Kq Kq)) (Blend.purchase nay1 (slim19 0x1bc0999030dcd0b3d5f15138b8844da3a107545417ed441427170076fc22209c5c21b48811c871a989121a72b3538b62006756028841d3e1800db69180f54c6b00802a48018b6231ea2f7dbe9bfce39106debebd4864ea8a87cc18) Kq Kq))
theorem ndi9:BoxSix19.Tariff.Valid 16 2 ⟨14,7067,2933,0,0,0,0,15126,1999361523⟩:=
 ⟨nq2y,by decide,by decide,by decide⟩
theorem nAd2:Blend.Twin 3 16 6 63144000000000000 1 2234849 2369848 132178 173304 ⟨40960000,137326922500256,61956285,136126573599780,8189384798208,61956096⟩ ⟨40960000,139895500046336,62730240,137559597834240,8291743672098,62730051⟩:=
 (Blend.Twin.joinN (t:=152741) (Blend.Twin.joinL (t:=2302348) (Blend.purchase nay1 (slim19 0xe322c6c19b61063ace178b3fa82b151ce04d224123368ae20239077617d00cdb082f09afe84d22411ad880819b600681d05e066d82c747f4470ae8cbb940035e9a4ccb950693e0407f76525000c4b1e92f7fcec73dc742002314398fad3491c960488a447f94bd190fce766c7cc18) Kq Kq) (Blend.purchase nay1 (slim19 0xe9281601a68b0664edfb8b8dcc2c3133004f3a012a8d9842102d07a46cde0d345830182be84f3a012027da41a68a0694ce3e069a22fee177f3839bf37200071d6da0c3a42c8e604082d97e3000d4d3ebad765e945533ba8025a8966cf9d5aa84aec88c1880e24cec2e4edae47cc18) Kq Kq)) (Blend.purchase nay1 (slim19 0xd42fe7c173a324d425ffe107fb8d6000455d5f374c59f8a60086650ea08007521065c461fb2f5f1ff8010525ec4963f69e617d06ca06b18fa1fe58b9d1c606f8) Kq Kq))
theorem ndj0:BoxSix19.Tariff.Valid 16 2 ⟨14,6633,3367,0,0,0,0,15315,2024357585⟩:=
 ⟨nq2z,by decide,by decide,by decide⟩
theorem nAd3:Blend.Twin 3 16 6 63144000000000000 1 2234849 2369848 132178 171164 ⟨40960000,139896202673792,62730452,137559989417334,8291768668160,62730240⟩ ⟨40960000,142773462106112,63598592,139163522187264,8406306723155,63598380⟩:=
 (Blend.purchase nay1 (slim19 0x4d3d1be88b5d41a85fcf82e746079a7a760b9d1165769fdd984d500aa004ac366f97d5be53e01866516710005abbb8e854370e044442000e83c65259db7c295d4a6c846603ca1fe58b9d1c606f8) Kq Kq)
theorem ndj1:BoxSix19.Tariff.Valid 16 2 ⟨14,6148,3852,0,0,0,0,15527,2052327806⟩:=
 ⟨nq2A,by decide,by decide,by decide⟩
theorem nAd4:Blend.Twin 3 16 6 63144000000000000 1 2234849 2369848 132178 168831 ⟨40960000,142776052914976,63599409,139165034637980,8406334693376,63598592⟩ ⟨40960000,153385415213056,66945024,145358520320000,8848726527806,66944207⟩:=
 (Blend.purchase nay1 (slim19 0xddc8e3c186122bed6b350fcc12be380020d02d76d5e1ef5e0086b3b5fd0008bbd4b8e1c7ad8dff4f00013421e7bc08b17ef7d1072046eed79cb530c309063b03) Kq Kq)
theorem nk0i:Low 3 16 6 63144000000000000 2234849 2369848:=
 ((((nB62.extend (m:=174844) ndi8 ndi9 Dp Kq Kq nAd1).extend (m:=173304) ndi9 ndj0 Dp Kq Kq nAd2).extend (m:=171164) ndj0 ndj1 Dp Kq Kq nAd3).extend (m:=168831) ndj1 ncM6 Dp Kq Kq nAd4).finish Dp Dp Kq
theorem nAd5:Window 3 16 6 63144000000000000 0 2369849 2722034 0 0 ⟨10000,26426752000,12000,32860904000,0,0⟩:=
 (buy nay1 (slim19 0x37ac904455d34af0a51c40f9c2c1ef2008cb51cfc005d0d2d617158132ae74b1003edde91b5fd4be226a0011c485aff833da9574d0afc80) Kq)
theorem nAd6:Blend.Twin 3 16 6 63144000000000000 1 2369849 2722034 132178 186238 ⟨40960000,108244894611328,49152348,134598491726364,8080244736000,49152000⟩ ⟨40960000,112005821759488,50577408,135536010706944,8147210377470,50577060⟩:=
 (Blend.purchase nay1 (slim19 0x2c7664b842b2c3cd8e395243864f502008a0315b700229a33a485519e03f7f2500175ebafa731c50fcdd00127467fdb9ce9cd0acb4875c3) Kq Kq)
theorem ndj2:BoxSix19.Tariff.Valid 16 2 ⟨14,7652,2348,0,0,0,0,12348,1989069026⟩:=
 ⟨nq2B,by decide,by decide,by decide⟩
theorem nAd7:Blend.Twin 3 16 6 63144000000000000 1 2369849 2722034 132178 183390 ⟨40960000,112007473858624,50578034,135536422406806,8147226730496,50577408⟩ ⟨40960000,118772819820544,53141504,137222333341696,8267648940131,53140878⟩:=
 (Blend.purchase nay1 (slim19 0x2aace78441c3e39814b1ec1b55aa9c20089bd0a0e002064dd0053cc1173208df00176dbbe97f7ff9ce8d80153c68aa79ce9cd070f8875c3) Kq Kq)
theorem ndj3:BoxSix19.Tariff.Valid 16 2 ⟨14,7026,2974,0,0,0,0,12974,2018476159⟩:=
 ⟨nq2C,by decide,by decide,by decide⟩
theorem nAd8:Blend.Twin 3 16 6 63144000000000000 1 2369849 2722034 132178 178652 ⟨40960000,118775382421600,53142475,137222971677016,8267678347264,53141504⟩ ⟨40960000,129269233745920,57118720,139836954812416,8454391428364,57117749⟩:=
 (Blend.purchase nay1 (slim19 0x1000e8371c5f4875d0daf8d010035cd88305e92e185985dc2a8ee0ae64c7212ea304d0030488467421683c8038be80e29326c17a4b05d00d3d09751825061c3838be80e970e8412ea205d48d9604ba830d3e3ec5fa97547821f5e55345b7444596e0608a3e1fe000e534e415c1f6b376d602001d2ee1a920cfbabb52523868715a0b33d50f5e487cc18) Kq Kq)
theorem ndj4:BoxSix19.Tariff.Valid 16 2 ⟨14,6055,3945,0,0,0,0,13945,2064071539⟩:=
 ⟨nq2D,by decide,by decide,by decide⟩
theorem nAd9:Blend.Twin 3 16 6 63144000000000000 1 2369849 2722034 132178 172147 ⟨40960000,129273300654496,57120261,139838303213820,8454437023744,57118720⟩ ⟨40960000,145927291273216,63430656,145360006963200,8848844434414,63429115⟩:=
 (Blend.purchase nay1 (slim19 0x27efc340474340aa8187211d0d32ea4a5dbfa6ae2748092869194e40d09316010765f513000a16e6ac14bb4bfc4b7e100158cfb3d4f449726e05452a06c138a16394d5ca066c88) Kq Kq)
theorem nk0j:Low 3 16 6 63144000000000000 2369849 2722034:=
 (((((Blend.launch (begin_rate nbN2 nAd5)).extend (m:=186238) nbN2 ndj2 Dp Kq Kq nAd6).extend (m:=183390) ndj2 ndj3 Dp Kq Kq nAd7).extend (m:=178652) ndj3 ndj4 Dp Kq Kq nAd8).extend (m:=172147) ndj4 ndi3 Dp Kq Kq nAd9).finish Dp Dp Kq
theorem no3p:Low 0 16 6 63144000000000000 (131995*16) 2722034:=
 by
 apply pack Dp
 intro t ht
 change 3≤t∧t≤6 at ht
 obtain⟨h₁,h₂⟩:=ht
 interval_cases t
 · exact nws7
 · exact nws8
 · exact nws9
 · exact nwt0
theorem no3q:Low 2 16 6 63144000000000000 (131995*16) 2722034:=
 (Low.glue nk0f nk0g)
theorem no3r:Low 3 16 6 63144000000000000 (131995*16) 2722034:=
 (Low.glue nk0h (Low.glue nk0i nk0j))
theorem ngg5:naa5 16 6 63144:=
 by
 refine conclude (j:=2722034) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨9565,5772,9703,168,2730796,539358033530556⟩,⟨3776,2275,3830,66,2748816,13067253830113⟩,⟨1850,1106,1875,32,2777353,741745105024⟩,⟨936,564,949,16,2819853,49519250324⟩,⟨968,596,979,16,2946030,60275477334⟩,⟨397,244,398,6,3209187,1726204986⟩,⟨518,346,543,8,3740199,6630282350⟩,⟨2084,1510,2228,32,3922292,2233930129067⟩],by decide+kernel⟩
 exact⟨no3p,fun _=>no3q,fun _=>no3r⟩
end Aster71.Contact.BoxSix19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq20:Hexa18.Net 132178 14 5230 4770 0 0 0 0 14770 2105227199:=Hexa18.naa4 0x240211060000013880300283a2000001cd902c022114000001cd901c014750800001388024017532c00001cd9020012b48400001cd90040022b50000003e801800afc8000001cd902c011f9401a7c3b7e00c0043af80000138802400abbd08de03d4a00400114f01c6004720040009c4000001388 Kq
theorem nq21:Hexa18.Net 132178 14 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x3402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 Kq
theorem nq22:Hexa18.Net 132178 13 3480 1989 1671 1189 0 0 16038 2119930765:=Hexa18.naa4 0x1dc1a94d488d010eb30d00a367c033ec89ac0b408cd0c833ec76241040b036c842b0c9dd00c007344002240ab9058031b3540ec453b9004001d69c000004e20140075b2800001f5300c0043ee00000138800400133c8105006b5004001044818d406870040009c4000001388 Kq
theorem nq23:Hexa18.Net 132178 13 2883 2588 1767 995 0 0 16345 2160449410:=Hexa18.naa4 0x1dc1b0c6705c81158500c0099cc4020c08140a80805cd8193c7715034023d9340610296f0040024ee4000003e80040022e140000042e004001e7c4000004e2008003034400000cc500c004353c00c414b500c003abcc2dd014b5008002029037fc0dce004000a7300000122a Kq
theorem nq24:Hexa18.Net 132178 13 2328 1306 3183 0 0 0 14489 2160367575:=Hexa18.naa4 0x60056587c0000389905804908a40000389901c015989c000013880480320e0c00003899040027f928000038990040024780000003e80300176b6c00003899028010cd840000389900c00474e000001388018006b8a00000389900c00285681b74254d0040009c4000001388 Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq25:Hexa18.Net 132178 12 3118 3250 1390 852 0 0 16344 2160360000:=Hexa18.naa4 0xb408ea6780f107b6805403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c (by decide+kernel)
theorem nq26:Hexa18.Net 132178 11 1939 3085 822 0 945 497 16344 2160360000:=Hexa18.naa4 0x1c0149e60000014e500c0082a44000009c40040024ed8000003e801400ae6a0000014e5004001e7bc000004e2014007882400001fec0040016710004006e700c003abc02dd014b500400101481bfc06e7004000a7280000122b (by decide+kernel)
theorem nq27:Hexa18.Net 132178 15 7511 2489 0 0 0 0 14937 1974342786:=Hexa18.naa4 0x400389e8000001f402401cfac80000138802401cfac800001388004002e5d80000027101c011fef80000138800c006bda0000009b900c006b63c000009c4004001ec04000003e8004001ec04000003e800400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 (by decide+kernel)
theorem nq28:Hexa18.Net 132178 15 7398 2602 0 0 0 0 14977 1980257168:=Hexa18.naa4 0x40038f08000001f402401d1a900000138802401d1a9000001388004002e9600000027101c01217b000001388048028926800003a8100c006c050000009c4004001edc8000003e8004001edc8000003e80040019bc0000004e200c003d5580000138803800cfdf809ec86db0140049d7006602fa20040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq29:Hexa18.Net 132178 15 7385 2615 0 0 0 0 14975 1981003575:=Hexa18.naa4 0x40038fa4000001f402401d1e380000138802401d1e3800001388004002e9c80000027101c0121a88000013880480289b2800003a7f00c006c188000009c4004001edfc000003e8004001edfc000003e80040019bf4000004e200c003d5f4000013880240085db80730568b004000ec880170097f0040009c4000001388 (by decide+kernel)
theorem nq3a:Hexa18.Net 132178 15 7322 2678 0 0 0 0 14960 1984657956:=Hexa18.naa4 0x40039298000001f402401d2ff00000138802401d2ff000001388004002ebc00000027101c01228500000138802401464b000001d3800c006c770000009c4004001eef8000003e8004001eef8000003e80040019cf0000004e200c003d8e80000138801c0068fa008a842bc014004a4900b202ebe0040009c4000001388 (by decide+kernel)
theorem nq3b:Hexa18.Net 132178 15 7258 2742 0 0 0 0 14946 1988333848:=Hexa18.naa4 0x40039598000001f402401d41f00000138802401d41f000001388004002edc00000027101c01236500000138800c006d3e8000009bb00c006cd70000009c4004001eff8000003e8004001eff8000003e80040019df0000004e200c003dbe80000138801c0069d980bc44227014004aa900f202dfe0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3c:Hexa18.Net 132178 15 7143 2857 0 0 0 0 14921 1994952401:=Hexa18.naa4 0x40039afc000001f402401d6d6c0000138801400ff4f800000b29004002f1580000027101c0124f78000013880480294a1800003a4900c006d838000009c4004001f1c4000003e8004001f1c4000003e80040019fbc000004e200c003e14c0000138800c002e09807701be7014004b55816502ca50040009c4000001388 (by decide+kernel)
theorem nq3d:Hexa18.Net 132178 15 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x380368a1c00001e3f03402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
theorem nq3e:Hexa18.Net 132178 15 7296 2704 0 0 0 0 15026 1986133515:=Hexa18.naa4 0x400393d0000001f402401d37400000138802401d374000001388004002ec900000027101c0122e000000138800c006c9e0000009c400c006c9e0000009c4004001ef60000003e8004001ef60000003e80040019d58000004e200c003da200000138800c002d24004401c80014004a7000cc02e700040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3f:Hexa18.Net 132178 15 6709 3291 0 0 0 0 15282 2019968065:=Hexa18.naa4 0x4003af54000001f402401e24840000138800400301800000027100400301800000027101c012ae680000138800c00700e8000009c400c00700e8000009c4004001fd18000003e8004001d8b800000449004001a684000004e200c003f5a4000013880240091bd831704e9f014004de083170278f0040009c4000001388 (by decide+kernel)
theorem nq3g:Hexa18.Net 132178 15 5842 4158 0 0 0 0 15660 2069941752:=Hexa18.naa4 0x2401fb8200000138802401fb820000013880040032a24000002710040032a240000027101c013ac380000138800c0075230000009c400c0075230000009c40040021830000003e8004001ba70000004e200400198700000056a00c0041e480000138802400a0fb067a044760140052f5067a01d660040009c4000001388 (by decide+kernel)
theorem nq3h:Hexa18.Net 132178 15 4502 5498 0 0 0 0 16344 2160360000:=Hexa18.naa4 0x24022efe80000138802401ffd200000157a0040037a800000027101c0159a600000138801c013d7100000157a00c0080e38000009c400400249d8000003e801400c62701374109d004001e450000004e202c011b2902e783f4200c004ca0817580fa402400b8890bb6034c2014005acf0bb600db2004000abd000001196 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3i:Hexa18.Net 132178 15 7347 2653 0 0 0 0 15004 1983198712:=Hexa18.naa4 0x4003916c000001f402401d28e80000138802401d28e800001388004002eaf80000027101c01222d80000138800c006c518000009c400c006c518000009c4004001ee94000003e8004001ee94000003e80040019c8c000004e200c003d7bc00001388004000ef2801100991014004a23809902f090040009c4000001388 (by decide+kernel)
theorem nq3j:Hexa18.Net 132178 15 6888 3112 0 0 0 0 15204 2009654019:=Hexa18.naa4 0x4003a6f0000001f402401dd9000000138801400eee0000000c28004002f9500000027101c01287400000138800c006f020000009c400c006f020000009c4004001f780000003e800c005bc8000000c28004001a3b8000004e200c003ed4000001388004000fd80044008f8014004cd40264029a80040009c4000001388 (by decide+kernel)
theorem nq3k:Hexa18.Net 132178 15 6352 3648 0 0 0 0 15438 2040563964:=Hexa18.naa4 0x1c0195b8000000e4002401ebb2000001388004003123c00000271004003123c0000027101c01304e00000138800c0072260000009c400c0072260000009c40040020840000003e8004001b740000004c0004001ac18000004e200c004066000001388024009804047c04a70014004ff8047c023600040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3l:Hexa18.Net 132178 15 8000 2000 0 0 0 0 12000 1972716000:=Hexa18.naa4 0x1c01c138000000bb8034030b4c0000017700040037aa0000001f402c023668000001770004002f4400000025800c0080e80000007d00040026d18000002ee01c00f230000001770004001e460000003e8004001a2c0000004b00040015f90000005dc0040011940000007d0004000ea60000009c40040009c4000001388 (by decide+kernel)
theorem nq3m:Hexa18.Net 132178 15 7527 2473 0 0 0 0 12473 1994950453:=Hexa18.naa4 0x7006e6a3c000030b906805fbd7c000030b90600522b08000030b9058045a200000030b905003a0af0000030b904802fa5a0000030b90400262b88000030b903801dc85c000030b9004001ebc4000003e80280100a34000030b902000ad78c000030b903800f8dd824f46b87004000ea60000009c40040009c4000001388 (by decide+kernel)
theorem nq3n:Hexa18.Net 132178 15 6744 3256 0 0 0 0 13256 2031709603:=Hexa18.naa4 0x1c01b19a800000cf203402f0bf0000019e400c00a16340000067902c0223710000019e401400e43e000000cf20240176ba0000019e4008004b0080000067901c00ea9a0000019e400c005940000000cb8004001a5f8000004e2004001534c0000067901c007eba03110343c014004dac02f4027f80040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3o:Hexa18.Net 132178 15 5711 4289 0 0 0 0 14289 2080231137:=Hexa18.naa4 0x7006bc598000037d106805d7878000037d102001abd600000129b00400330480000027101c013d7340000138801800f85440000129b01400c0720000010c10040021c48000003e801000753000000129b05802289c0005c7abe00c004246c000013880080025128198c0e590140053b986fd01bdd0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem na0n:InfoSix19 0 17 6 60500000000000000 60500000000000000 60446859225 ⟨6,16,4,1,1,88354⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,339,5740342,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA36:Window 0 17 6 60500000000000000 0 2243915 2514921 0 0 ⟨10000,36939854660,14770,37337500786,0,0⟩:=
 (buy na0n (slim19 0x141a0bfb2312308b32a078f07cc3accfd84643401802960c2814d095199930f07c8353d730050298115852bc140a68ad3a31a37aa6b368a038b6716bd8028e5a8650192529ede909803b7f6a6b830c390602801bf487955f1b6e940a44afc80) Kq)
theorem nrC7:BoxSix19.Tariff.Valid 17 3 ⟨14,5230,4770,0,0,0,0,14770,2105227199⟩:=
 ⟨nq20,by decide,by decide,by decide⟩
theorem nA37:Window 0 17 6 60500000000000000 1 2243915 2514921 132178 167128 ⟨10000,39111810588,15486,38109722950,2105227199,14770⟩:=
 (buy na0n (slim19 0x343c9de85c234ddb661e4714443262c00864d73de000610a6b877e7c592f2b058010e1cccf3a0c1ef8921a69146c8d8950b1cb8444583d1) Kq)
theorem ndo3:BoxSix19.Tariff.Valid 17 3 ⟨14,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq21,by decide,by decide,by decide⟩
theorem nA38:Window 0 17 6 60500000000000000 0 2514922 2782816 0 0 ⟨10000,39111810588,15486,38109722950,0,0⟩:=
 (Window.joinL (k:=2648869) (buy na0n (slim19 0x384a0f8466d701b79b5a8322a70d6740201874b0688da700bea1432f0e9345cce818cda3862d2630c117cc015f2905de1e798aa9042d9c50e452c60162409542821f0abd10a01370705341d600967f4284e182c48bd8137debce231db096a8e3410ee5048b29b20826e423092a3c3eb5010dcf3341e197081ae75a0e6c303e3cde506e5d41dd2810c34ac80e43ffa01915306cfc78c0bea1033f039105a4c418b345b42aa400bb87a9a1410f058c66b30967f029eb8078463b413be10a8209b80945b1380f0cb0457b11b06e5d020731e70322a40f1d7c3816930070661560a08703428ed80463b018330fc81e1940b3f35100c8a805406340050430279232d01e19012e248300a084092c903c028200031cd5eb1c3c43f1a1487341d230005c3192c6bde404a1c2f58012b3edc0a5ddaf8c7740703466112a4c980d2b0066c88) Kq) (buy na0n (slim19 0x5464d85898670168d8c682619c000abc7af36ec265d20107ceb1ac000ad1b5f9ef3fd0ab725e400170c913c8235262bfa80703467626a4c980e498866c88) Kq))
theorem nwx5:Done 0 17 6 60500000000000000 (131995*17) 2782816 3:=
 (Done.join (((begin_rate nrC7 nA36).step (m:=167128) Kq ndo3 nA37).done (by decide) Kq) ((begin_rate ndo3 nA38).done (by decide) Kq))
theorem nA39:Window 0 17 6 60500000000000000 0 2243915 2514921 0 0 ⟨10000,40600943596,16038,38044859945,0,0⟩:=
 (Window.joinL (k:=2380973) (buy na0n (slim19 0xe7cd14119a7606412ed28afe982a20b104494be111cf96e1d5190695ce1a0afe9825d6be103aa300d1474d40ea8c2241220ddd74bf52fa03883bba5c800b2d8e263066584499ea20011486ce529da1ea387401e286221ec3e3e4ea8a87cc18) Kq) (Window.joinL (k:=2447947) (buy na0n (slim19 0x3ee63c70727ec1da13d5035e150de7f5de1941a0681c47e0bc948307f3ddc578e21679ddf0286900a5b1b7f1285704bd5538886b3422700f243c9d80f7f7fac1af0a06e6d03a0bc9483094d3a850d201515888c21acc090607640d78503d2226d050d2019f206d01af080b65cd5406bc21521a5bb4a459303fa088851429e800b33a8b550c9a0e48a49700197c6d6bba2bb64a1f004d886caa6ca7f64f273c7cc18) Kq) (Window.joinL (k:=2481434) (buy na0n (slim19 0x3db9ec4c707ca1c251c88332160cb7e5031702385af79df8a39e02821b52c47952116ae3f61eada0767ef2b0cc858311b885051cf013bc61181eada07b529900a39e03098e4a028e78058865ae45000bf65cbe33aeaadccae238023ebe22e2470b93b83c089d07a3f4ca7f64f56ac7cc18) Kq) (buy na0n (slim19 0x1b9d68f43220b0a814a9b12cc403a40bc58644141149f084191040095e8fb10f5cfddba0208924d7e800ea299d845bdef9700bcf802595865b79434d4a2580855079a44c7c984faa147cc18) Kq))))
theorem nrC8:BoxSix19.Tariff.Valid 17 4 ⟨13,3480,1989,1671,1189,0,0,16038,2119930765⟩:=
 ⟨nq22,by decide,by decide,by decide⟩
theorem nA4a:Window 0 17 6 60500000000000000 1 2243915 2514921 132178 163448 ⟨10000,41659092898,16345,38571602330,2119930765,16038⟩:=
 (buy na0n (slim19 0xd3a65bc1757c454c4bb48621bd246a0010368e01b601ab4e008662db5a800683b05a6033ca81b5a5b80134a9527297618c09c9e6a7c71da6950b1cbabbc5b370) Kq)
theorem nrC9:BoxSix19.Tariff.Valid 17 4 ⟨13,2883,2588,1767,995,0,0,16345,2160449410⟩:=
 ⟨nq23,by decide,by decide,by decide⟩
theorem nA4b:Window 0 17 6 60500000000000000 0 2514922 2782816 0 0 ⟨10000,36921857314,14489,38570538475,0,0⟩:=
 (Window.joinL (k:=2581895) (buy na0n (slim19 0x5c2f0698a75702311369c3ec0a0c27280214eae039b34e8053ab802072743758006ffa1923737c18b225fa80122c1dc56d3ded9f5340703465528a6ef98d12a866aa9) Kq) (Window.joinL (k:=2648869) (buy na0n (slim19 0x4ffa9b68902741579e98c2409c007590c0febfad8f12010764285e80092e9ce46ffd9672ccb43001399f5d82ec5c2357480703465fb2a6ef98d838c66aa9) Kq) (buy na0n (slim19 0x6255cd60b305c2553f2dc432220cdd733c1660b03bd7f7e0598280207a374f3000824493b6061b7bec86da8014ae157e0c1619bf1f006db86438499aba8dfc5063510) Kq)))
theorem nrD0:BoxSix19.Tariff.Valid 17 4 ⟨13,2328,1306,3183,0,0,0,14489,2160367575⟩:=
 ⟨nq24,by decide,by decide,by decide⟩
theorem nwx6:Done 0 17 6 60500000000000000 (131995*17) 2782816 4:=
 (Done.join (((begin_rate nrC8 nA39).step (m:=163448) Kq nrC9 nA4a).done (by decide) Kq) ((begin_rate nrD0 nA4b).done (by decide) Kq))
theorem nA4c:Window 0 17 6 60500000000000000 0 2243915 2782816 0 0 ⟨10000,43071899184,16344,39031520000,0,0⟩:=
 (buy na0n (slim19 0x3b18d32865a56f0368b778e49179c82008e3ea2e40085a431c8ac1c4aea4cede005f7c274acbc17076434020bc895cdd1972596934afc80) Kq)
theorem nrD1:BoxSix19.Tariff.Valid 17 5 ⟨12,3118,3250,1390,852,0,0,16344,2160360000⟩:=
 ⟨nq25,by decide,by decide,by decide⟩
theorem nwx7:Done 0 17 6 60500000000000000 (131995*17) 2782816 5:=
 ((begin_rate nrD1 nA4c).done (by decide) Kq)
theorem nA4d:Window 0 17 6 60500000000000000 0 2243915 2782816 0 0 ⟨10000,43305731632,16344,39492600000,0,0⟩:=
 (buy na0n (slim19 0x26ac0c24449b027caeea1de7c7c619a0089755bd3001c4e67c85fbb04c84a34d801d37bd2fc793247297c0380c699d5c3e3e51269c7cc18) Kq)
theorem nrD2:BoxSix19.Tariff.Valid 17 6 ⟨11,1939,3085,822,0,945,497,16344,2160360000⟩:=
 ⟨nq26,by decide,by decide,by decide⟩
theorem nwx8:Done 0 17 6 60500000000000000 (131995*17) 2782816 6:=
 ((begin_rate nrD2 nA4d).done (by decide) Kq)
theorem naM1:InfoSix19 2 17 6 60500000000000000 60500000000000000 60446859225 ⟨6,32,7,2,2,88387⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,388,6560391,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA3Y:Window 2 17 6 60500000000000000 0 2243915 2514921 0 0 ⟨10000,34868780194,14937,34858021790,0,0⟩:=
 (buy naM1 (slim19 0xbf53afd234ba8551d3ca0f206c2559b4e464d82102101ba2856706d807400f20682dda74c850acc1379d0f8142b27fc6fa968435a253420386a4cab58026fcf06ad7bac0e7e886a004247f1540bec81f4aec02cbc8b6b06e9dd542b38afc80) Kq)
theorem nbt0:BoxSix19.Tariff.Valid 17 2 ⟨15,7511,2489,0,0,0,0,14937,1974342786⟩:=
 ⟨nq27,by decide,by decide,by decide⟩
theorem nA3Z:Window 2 17 6 60500000000000000 1 2243915 2514921 132178 175499 ⟨10000,35017905778,14977,34946737520,1974342786,14937⟩:=
 (buy naM1 (slim19 0x65683009342642f0240648c11615aac4563f07d09ebf2831c03784827ae30c418420862fdc540a60e872fdc23045066e72540e01b82d743248540a415281da01c0360a18aef80700d2d79748c435c8d732a7e3a4f8636f370eaa60586cd39bf802a449d389736dc9d83ad300540cd5316f8fa8a9dc063f8c92b419003ed50298afc80) Kq)
theorem nrC2:BoxSix19.Tariff.Valid 17 2 ⟨15,7398,2602,0,0,0,0,14977,1980257168⟩:=
 ⟨nq28,by decide,by decide,by decide⟩
theorem nA30:Window 2 17 6 60500000000000000 1 2243915 2514921 132178 174989 ⟨10000,35020227470,14975,34957933625,1980257168,14977⟩:=
 (buy naM1 (slim19 0x611bf1b1262442b069c9c7e0fa12c71ffe34867080be53b150298360217a07e0fc166eebf02a0520a21f74c0a8153cd8a012d6593c668e7e6922b3df7afb0dce0386c3de0c002ad15c8035d3c72e164ac8055d653cde577ce48b3083f4c939918b285d50298afc80) Kq)
theorem nrC3:BoxSix19.Tariff.Valid 17 2 ⟨15,7385,2615,0,0,0,0,14975,1981003575⟩:=
 ⟨nq29,by decide,by decide,by decide⟩
theorem nCb8:(Start 2 17 6 60500000000000000 2243915 2514921 2 ⟨15,7385,2615,0,0,0,0,14975,1981003575⟩):=
 ((begin_rate nbt0 nA3Y).step (m:=175499) Kq nrC2 nA3Z).step (m:=174989) Kq nrC3 nA30
theorem nlQ9:Window 2 17 6 60500000000000000 1 2243915 2380973 132178 174945 ⟨10000,35019552224,14960,35012749340,1981003575,14975⟩:=
 buy naM1 (slim19 0x465542c8d6fec20962ea061b9a0f029c162bf9f06de409f138b8831e6fce088d0c1677c6b03aa2a0a058a2e186e7049b746a09c5c8222f05e03aa2c10163d98138ba07bd3aac04e2f125a4ba772654a72101aeebbc70e9cfc7d2e0584b838ae800a5640697293456fedd808016aaa4de568df5633b8837886aefa7973c0ea8a87cc18) Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nA31:Window 2 17 6 60500000000000000 1 2243915 2514921 132178 174945 ⟨10000,35019552224,14960,35012749340,1981003575,14975⟩:=
 (Window.joinL (k:=2380973) nlQ9 (buy naM1 (slim19 0x46a406d8d42541f57fb7c5aeb60db4f2f025e2105e404ce0f273827b81b405aeb4116603581e4e607fb70e40793909762e5a0f7314e3ba1dd2475313b4ddf9ee0384ea73ea000bc5cb69d44fe55c361b58017116519a78478ab14c434e4693637973c0f273c7cc18) Kq))
theorem nrC4:BoxSix19.Tariff.Valid 17 2 ⟨15,7322,2678,0,0,0,0,14960,1984657956⟩:=
 ⟨nq3a,by decide,by decide,by decide⟩
theorem nA32:Window 2 17 6 60500000000000000 1 2243915 2514921 132178 174743 ⟨10000,35021648292,14946,35067887720,1984657956,14960⟩:=
 (Window.joinL (k:=2380973) (buy naM1 (slim19 0x49070670e6e042406a47c719b211c4eaec37e3108c341c61b7c384520b650d837c2213c1ec6a46e10cb95b03438d0846aea419a728413cbf38c98f420220acc62f260fd2efa8308eb07ca736817d2183d5b8ca0bae641e31ecd85b9e20edb19062ce49074ea1bd15fcf8397e1eb0ac3dc1c43bc985449e0de44026293a506d35fac1427e835a553a89d9541a57f41c4cf560ceec134259030658d1ec1252d831d26ed88eec4186f776445a120bfafdee21e6105df2e72107db82e07b0788043c1690932c3e4ce0b19b5cc1e3bd0575eb150ea8a82afab498719b415247c0c36f860a669eae1a91b051de99c0cd398284782b862f2413d1bb582fa4209c0d00e16e7904ccdf570afe7825cf03005449c129dbbb8284fe092b1e9c133d504844d41092968239d6ab845a14118ed26c20fb608a8dd640f9330445e0bc07545821c0821836f8410ac21a419a72083d9d0a0be9104136842057f382046fdb8284fc0ffce80c1252e07ecf8e6083ed03eeaf7903aa281f3ebbb819a740f87e3580afe607ba33920494b03d93d7401d5181eb337000afe40f52660403aa207a7adaa00ea914ceb99e824a7fd93618a71921cc53232dc61f84a0104b8009dc369443bb79d52df308017efba14101200dd2f483ed86cef87973c0ea8a87cc18) Kq) (buy naM1 (slim19 0x484a8398de3f42179a1fc6505a0f68ac642d75b070b7186143458332161e08d6e416fd39f43c9ce0a3d7c501941704b351380a1a2822cc06b03c9cc1057596c1434607d9809e050d10f6a9b96ca5dbe426c1c6c4668b640cd43d60584da7054800b5d2102a76395ae4a0c780186cc09c8c14b4d5a60638ec6b1c27973c0f273c7cc18) Kq))
theorem nrC5:BoxSix19.Tariff.Valid 17 2 ⟨15,7258,2742,0,0,0,0,14946,1988333848⟩:=
 ⟨nq3b,by decide,by decide,by decide⟩
theorem nA33:Window 2 17 6 60500000000000000 1 2243915 2514921 132178 174537 ⟨10000,35025765762,14921,35167166015,1988333848,14946⟩:=
 (Window.joinL (k:=2380973) (Window.joinN (k:=153357) (Window.joinL (k:=2313999) (buy naM1 (slim19 0x3e604cb8ca79c1bd54a6456c6a0c52ad7224281056cf6ec0e7668263ccf7056c6c110f6ed41cece07de0318073b32ae7235f22da62b80e01c5e5d4aeb0f4abd60384552b528009de79f929409c2a46fe90022610365fe342daefd4885047e6237b13e8e766c7cc18) Kq) (buy naM1 (slim19 0x3f02db28cd3941c17742057f3e0c6c2ea624a5b0575eb150ea8a82666fab857f3c111782f01d51607dd5ef20754524d587de82504f7732105af8a77df9b979be03846c8843000a3a12e15babb2b5d39a5001ce5d8fb4406104def8a585c7473a7973c0ea8a87cc18) Kq)) (buy naM1 (slim19 0xa8cbf961aa7933527493f3357b555c02f4cfc81046fec14e008414184b0008c0f10636e42e1c814ac001a25a18e8c69c11deace727476a0a8c54dcd53cc6f928) Kq)) (Window.joinL (k:=2447947) (buy naM1 (slim19 0x40da8ad0d42541ce140dc5aeb60cc03fea25e210597c9770f27382738b7385aeb4116603581e4e607fb70e4079391c2b29c94b3fd29d220bf2f74c73e6f95616038482f2a4000b3f8c7e5ad2a83cf50620020f2f36f39d95e4098c667d0772ca7973c0f273c7cc18) Kq) (buy naM1 (slim19 0x7c9c0211910283302ef709660c14929da032206087fd2b00c881193bf3440204e46d8e14395b1f8c3a5534f60204bb549c800ce049c45e7a645864c49801fe0b72f87077a99e9c656987320f7973c0faa147cc18) Kq)))
theorem nrC6:BoxSix19.Tariff.Valid 17 2 ⟨15,7143,2857,0,0,0,0,14921,1994952401⟩:=
 ⟨nq3c,by decide,by decide,by decide⟩
theorem nA34:Window 2 17 6 60500000000000000 1 2243915 2514921 132178 174164 ⟨10000,37673688604,15486,37648668875,1994952401,14921⟩:=
 (Window.joinL (k:=2380973) (Window.joinN (k:=153171) (buy naM1 (slim19 0xb89bb0825b89052385a3102a88244f28806bc640fee45702b1c206fc2886102a9031991d305638816c38ff0158e435e2afb3e090d62f94038335ce980002f2930a3c005db1da807800aaba01996a540de494865a85e247566c14ac7005b370) Kq) (buy naM1 (slim19 0x1fd1c7c8563846d8014f81683e8491c008335657000037e04012804df79d0341800c01d0869bb4290b8d5065a862e8b566c14ac700583d1) Kq)) (Window.joinL (k:=2447947) (buy naM1 (slim19 0x16707d2c48506092df5d81b1e103b29f60090a08186773f8242842d30b6483641a8b5fc02035971d58003822b6916afab7e1f36c000bb948cf04095a2728c665a85def8566c14b4c8c5b370) Kq) (buy naM1 (slim19 0x170225544ad6a095e21581c10703be5849095ad8186f09d0256b42f63837aa1dbd469f4020371ab190003bed9c7c100b7da749f7800c127d9e79a1bfe1ecc665a85c582539a2cbb184583d1) Kq)))
theorem ncO5:BoxSix19.Tariff.Valid 17 2 ⟨15,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq3d,by decide,by decide,by decide⟩
theorem nA35:Window 2 17 6 60500000000000000 0 2514922 2782816 0 0 ⟨10000,37673688604,15486,37648668875,0,0⟩:=
 (Window.joinL (k:=2581895) (buy naM1 (slim19 0x364fcca0b058416220f9c4221208dbcd14160b1039f26790582c802041009dc000740cf950d8d4deb9f50f8014e10290ceb181c5bd007438675ac63fcb8dc6e0682c2) Kq) (Window.joinL (k:=2648869) (buy naM1 (slim19 0x4f49c3b0dc6e800841009dc000894cd5bb996d635677758015386ecb696b09f88a8074386809663fcb8dc6e0682c2) Kq) (buy naM1 (slim19 0x53bb60b0ef2a800845d8778800aee57151d0c1bc657260801a0eb7ef50b22d84ac0074386966b60b984ef2a8682c2) Kq)))
theorem nwx4:Done 2 17 6 60500000000000000 (131995*17) 2782816 2:=
 (Done.join (((((nCb8.step (m:=174945) Kq nrC4 nA31).step (m:=174743) Kq nrC5 nA32).step (m:=174537) Kq nrC6 nA33).step (m:=174164) Kq ncO5 nA34).done (by decide) Kq) ((begin_rate ncO5 nA35).done (by decide) Kq))
theorem naM0:InfoSix19 3 17 6 60500000000000000 60489761870031185 60436621095 ⟨6,30,3,1,2,88694⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,848,14350854,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAf1:Window 3 17 6 60500000000000000 0 2243915 2422026 0 0 ⟨10000,34868780194,14937,34858021790,0,0⟩:=
 (buy naM0 (slim19 0x1f92a1ce361ff0e9252d118cea06adc86c8b46a830945498512fe15de00622415409b9828c0fc9504426eae86c3fc1d46750c2d1aa0c417d74120aa04f494fa06c3f81e9c12c0241540b53772809054247d55788c0d10b4da0608803ceb000d7ee7fc68ad5f48ea6480012904e1847fa050e1c001f1865a6a9ce9ccea8a880f6c) Kq)
theorem nB67:Blend.Run 3 17 60500000000000000 2243915 2422026 ⟨15,7511,2489,0,0,0,0,14937,1974342786⟩:=
 Blend.launch (begin_rate nbt0 nAf1)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nAf2:Blend.Twin 3 17 6 60500000000000000 1 2243915 2422026 132178 175499 ⟨40960000,142822836381858,61182041,142778634112775,8086908051456,61181952⟩ ⟨40960000,144103372505088,61546496,143502879641600,8135191086711,61546407⟩:=
 (Blend.Twin.joinN (t:=153838) (Blend.purchase naM0 (slim19 0x7d7f9480de4583d9294c86cf4e1e32b178356380ece0d3c1a264874161618ccd6838dde588643d61bd8625a3107c0da0ee8a17f8706aad4768bb67c342993005b860197e44402cac10c73e12a15ca9061451008a9f8c2f75932452ce817245bfc285060b46f52b139cb857ddf6b0988a02ac22ce04a17214cab52423f4a0a1a2d2e116ed84e781af8871b0260f760c415fa127180aa1f98f08eda3b40f4100451463e075ac4215ded4c38a841018e1f21b3d307c16e500d13203bb3a308643d41cae22cc2ff0e0dc1484a16e180695cccb0ae5483258265852ce818013b30273960b6b5c2a1285c056b26c408b76829423e08415f813a22a481e820095459740e2a1046d6dde0689902194afe82ff0c0fe7edc015ca807880aa809ce503912dd1045bb01b1032401e8200cdcb3180d1320622b3980572a02f14ee1022dd816be73780d1300b163194045ba057638860116e17050a223ed591b97a1714a8149d9967d46e1987fda064000aa802df0f1524180eba1801674625684093ac21b8a3b7c6c986b65bf8e2a147cc18) Kq Kq) (Blend.purchase naM0 (slim19 0x1be95f4230dcd0b520a9a138b8845836798754541845b60827170078b9b1c09c5c201da03a56a529fcd41b6ff24c0ea6194d8602884bed3d800dcd05c1a199d0f37864d801848003dd0ab7224108e36286d437b33d50ea8a87cc18) Kq Kq))
theorem ndj5:BoxSix19.Tariff.Valid 17 2 ⟨15,7296,2704,0,0,0,0,15026,1986133515⟩:=
 ⟨nq3e,by decide,by decide,by decide⟩
theorem nAf3:Blend.Twin 3 17 6 60500000000000000 1 2243915 2422026 132178 174458 ⟨40960000,144104255500800,61546752,143503387159850,8135202877440,61546496⟩ ⟨40960000,147720122941440,62595072,145581674393600,8273755359690,62594816⟩:=
 (Blend.Twin.joinN (t:=153318) (Blend.Twin.joinL (t:=2334526) (Blend.purchase naM0 (slim19 0x1981c31a2d6fe0c43408f15cf505e2cee80a73542d20093c4ff821594cbac262ac0a4cd18f122cc04e7a0e508a2102546cbf0416de11a85d841ee5b0856adb10e8a303ec9cfc06d0c81d6f33f432e3a0dbce41417a09066128650ae7a82f1f85984ff80159f2b502459809ed8df2105b7048873c307451820ed2df832e380ede720015cf406b025300916603017fbf03a28815baa4f815cf409f7a7680745004b41eb801d140d62c82bf90d435ff009020f870428bc39fe0c869f448f00052ddf9f47c739f239b83000b8bd37b4bf8bfae2b0a3c745c3d39dcd08bd04c66c88) Kq Kq) (Blend.purchase naM0 (slim19 0x1a4c3e8a2ef840ca439b9168ba06112d670acd942e81e8d052aaa163d41e2277460a9cc6db12c9b050d7a9388ec9c26648f9843a2e122eb9381ff08089597c10f07c0409efaf070ba41e48b29c349b20e21154c186ca068ef3fd0b45d0306b8bd052aa81647f894259360a3983bc10e8b04aa3b3b0783e021da1390349b00f447758168ba06db22460964d0313344d03c1f0162ca4e0168b80a2558b00783e04c7319801e0f0f7801d11ebd78c576094625e9eb1d38936e0c86d4036c8005b4ade1f7146b404eaf6800cd841f6490f0c3ef78a40c85dee09dcd08c365066c88) Kq Kq)) (Blend.purchase naM0 (slim19 0x24b9ccec4134a09f89454104d220fbf347531522a4a206394e5f15438758d60106cac1580007c2c5b901b9fe015dfbe0010939a45a949b439ef9052d4679cea34f30c39e066c88) Kq Kq))
theorem ndj6:BoxSix19.Tariff.Valid 17 2 ⟨15,6709,3291,0,0,0,0,15282,2019968065⟩:=
 ⟨nq3f,by decide,by decide,by decide⟩
theorem nAf4:Blend.Twin 3 17 6 60500000000000000 1 2243915 2422026 132178 171536 ⟨40960000,147721426874964,62595450,145582423998905,8273789194240,62595072⟩ ⟨40960000,153061034655744,64143360,148652057722880,8478431442505,64142982⟩:=
 (Blend.purchase naM0 (slim19 0x299e9c144a9ac0b53cb6612a6b2eb90b0c14d209520200ccd43116c5d14a9e0107b444b5800cf50527ef33e5ca8dd7d801e721a4fb863b3b7bf4a818c7a8dcaf3084dfd047355f) Kq Kq)
theorem ndj7:BoxSix19.Tariff.Valid 17 2 ⟨15,5842,4158,0,0,0,0,15660,2069941752⟩:=
 ⟨nq3g,by decide,by decide,by decide⟩
theorem nAf5:Blend.Twin 3 17 6 60500000000000000 1 2243915 2422026 132178 167395 ⟨40960000,153063274167448,64144044,148653413996600,8478481416192,64143360⟩ ⟨40960000,162234074595328,66945024,154207354880000,8848744141752,66944340⟩:=
 (Blend.purchase naM0 (slim19 0xc722a0e15b62234af7ddcf75fde458000098ac5e2c12b34e0085fc5f2580058c40e11af911452fc99800d0c6e91b532eb097bd465a865c679222e0adb14583d1) Kq Kq)
theorem ndj8:BoxSix19.Tariff.Valid 17 2 ⟨15,4502,5498,0,0,0,0,16344,2160360000⟩:=
 ⟨nq3h,by decide,by decide,by decide⟩
theorem nk0k:Low 3 17 6 60500000000000000 2243915 2422026:=
 ((((nB67.extend (m:=175499) nbt0 ndj5 Dp Kq Kq nAf2).extend (m:=174458) ndj5 ndj6 Dp Kq Kq nAf3).extend (m:=171536) ndj6 ndj7 Dp Kq Kq nAf4).extend (m:=167395) ndj7 ndj8 Dp Kq Kq nAf5).finish Dp Dp Kq
theorem nAf6:Window 3 17 6 60500000000000000 0 2422027 2507026 0 0 ⟨10000,34868780194,14937,34858021790,0,0⟩:=
 (buy naM0 (slim19 0xd5fdb3816bad84a6d7a387939c1520b1041e4e624904371bc4511ad7a0188ba9700001150812f8014607a255768012dc83879d312270388021406328798b674f273c7cc18) Kq)
theorem nAf7:Blend.Twin 3 17 6 60500000000000000 1 2422027 2507026 132178 175499 ⟨40960000,142822760208598,61182019,142778590090730,8086908051456,61181952⟩ ⟨40960000,143791366832128,61456384,143322565345280,8123173068426,61456317⟩:=
 (Blend.purchase naM0 (slim19 0xf6e7f971af0686cec46d0bc92c2f33b85050d1413f9b8b421ac8082dc4690d783033054e4850d1412620de41af06065e9f7206bc10bcd1cf9d54354633220f881c0b6b1e7602e04089fd830800e733f26a59ccd80388b70015ec45a60548702980862bac67816a296c0f273c7cc18) Kq Kq)
theorem ndj9:BoxSix19.Tariff.Valid 17 2 ⟨15,7347,2653,0,0,0,0,15004,1983198712⟩:=
 ⟨nq3i,by decide,by decide,by decide⟩
theorem nAf8:Blend.Twin 3 17 6 60500000000000000 1 2422027 2507026 132178 174716 ⟨40960000,143792056885520,61456584,143322962174885,8123181924352,61456384⟩ ⟨40960000,146617825525760,62275584,144947979407360,8231516406517,62275384⟩:=
 (Blend.Twin.joinN (t:=153447) (Blend.purchase naM0 (slim19 0xc86949d1677e85811a3109d47425f7c09c4367c0ff39ca81c15e068178ce0b3bf028f516c84367c0f594fc41677e059e1c58059df0c7e38de423018ce7006cdeb6f6bb71ad18e04070582300006c63c071435b0b48e271800ef607bea4ce35393846505860c8c9f3a90ca37466c88) Kq Kq) (Blend.purchase naM0 (slim19 0x25d41ef44367c0a3d45b210d9f1c5eceeb515e8cd7f20550fe2b2d01f37f9e0107011e4b80089050b446f0937f0f2480011c23ef07666c0c83e8c58346767a9f3a90ca37466c88) Kq Kq))
theorem ndk0:BoxSix19.Tariff.Valid 17 2 ⟨15,6888,3112,0,0,0,0,15204,2009654019⟩:=
 ⟨nq3j,by decide,by decide,by decide⟩
theorem nAf9:Blend.Twin 3 17 6 60500000000000000 1 2422027 2507026 132178 172416 ⟨40960000,146618632348212,62275818,144948443056535,8231542861824,62275584⟩ ⟨40960000,149922570289152,63234048,146847086428160,8358119086599,63233814⟩:=
 (Blend.purchase naM0 (slim19 0x542dc3f097a941ce45800328dc084ca1a60ca37170987632c7c3758ee000fbe3079449bb11e0186f7ed36000795c0d23952cebce18d0801260fbc8a627c105b3c8703468e7ba16394ca37463510) Kq Kq)
theorem ndk1:BoxSix19.Tariff.Valid 17 2 ⟨15,6352,3648,0,0,0,0,15438,2040563964⟩:=
 ⟨nq3k,by decide,by decide,by decide⟩
theorem nAg0:Blend.Twin 3 17 6 60500000000000000 1 2422027 2507026 132178 169804 ⟨40960000,149925576027508,63234954,146848883368700,8358149996544,63234048⟩ ⟨40960000,162234074595328,66945024,154207354880000,8848714763964,66944118⟩:=
 (Blend.purchase naM0 (slim19 0x1062e4b81cbe243a4dc5a1cba50fa14002ff3555e1aebbb5e0087eb1c8880104d2a7e22661022f5fce80218440c03379da4fbece7e187b609af3084e5f146f928) Kq Kq)
theorem nk0l:Low 3 17 6 60500000000000000 2422027 2507026:=
 (((((Blend.launch (begin_rate nbt0 nAf6)).extend (m:=175499) nbt0 ndj9 Dp Kq Kq nAf7).extend (m:=174716) ndj9 ndk0 Dp Kq Kq nAf8).extend (m:=172416) ndk0 ndk1 Dp Kq Kq nAf9).extend (m:=169804) ndk1 ndj8 Dp Kq Kq nAg0).finish Dp Dp Kq
theorem nAg1:Window 3 17 6 60500000000000000 0 2507027 2782816 0 0 ⟨10000,28012888000,12000,34833620000,0,0⟩:=
 (buy naM0 (slim19 0x2b6f02043f9e82f02ba3e3356fb548a0089aa7204001cac51ee0cb0015ff85e880125577e417a9c4f113801274604b19ce9ccfe7a07cc18) Kq)
theorem ndk2:BoxSix19.Tariff.Valid 17 2 ⟨15,8000,2000,0,0,0,0,12000,1972716000⟩:=
 ⟨nq3l,by decide,by decide,by decide⟩
theorem nAg2:Blend.Twin 3 17 6 60500000000000000 1 2507027 2782816 132178 186238 ⟨40960000,114742100079522,49152473,142678841036795,8080244736000,49152000⟩ ⟨40960000,120109955162112,51089408,144044592312320,8171294821035,51088935⟩:=
 (Blend.purchase naM0 (slim19 0x2a2452543f9e82df18f96605fefd8d2008984da6b001bf5b9fc7c9026b5264ef0012dd5c7cdc2c37b04600153c60fba9ce9ccfe7a07cc18) Kq Kq)
theorem ndk3:BoxSix19.Tariff.Valid 17 2 ⟨15,7527,2473,0,0,0,0,12473,1994950453⟩:=
 ⟨nq3m,by decide,by decide,by decide⟩
theorem nAg3:Blend.Twin 3 17 6 60500000000000000 1 2507027 2782816 132178 182405 ⟨40960000,120112125100974,51090191,144045143699570,8171317055488,51089408⟩ ⟨40960000,128998024740864,54296576,146303074488320,8321845774738,54295793⟩:=
 (Blend.purchase naM0 (slim19 0x31e59bdc54d340d93f90c1534d1c8d6a626cf1f1a042276321a5686c38bc06010918627d0015bd9d2f5515c2ca8522e0019c66597528e13c256ce266c698b49ce9ccfe7a07cc18) Kq Kq)
theorem ndk4:BoxSix19.Tariff.Valid 17 2 ⟨15,6744,3256,0,0,0,0,13256,2031709603⟩:=
 ⟨nq3n,by decide,by decide,by decide⟩
theorem nAg4:Blend.Twin 3 17 6 60500000000000000 1 2507027 2782816 132178 176665 ⟨40960000,129000887508226,54297609,146303802311330,8321882533888,54296576⟩ ⟨40960000,140723919855616,58527744,149284237537280,8520578215618,58526711⟩:=
 (Blend.purchase naM0 (slim19 0x289e2dd8474340ab6577011d0d1f1c18f17c1963c2f80cf353e34c55927efe01077b6a278009eb3392ae2f4f07659e50010405f525579da6ac7d239705f42b93abc0d5ca063510) Kq Kq)
theorem ndk5:BoxSix19.Tariff.Valid 17 2 ⟨15,5711,4289,0,0,0,0,14289,2080231137⟩:=
 ⟨nq3o,by decide,by decide,by decide⟩
theorem nB68:Blend.Run 3 17 60500000000000000 2507027 2782816 ⟨15,5711,4289,0,0,0,0,14289,2080231137⟩:=
 (((Blend.launch (begin_rate ndk2 nAg1)).extend (m:=186238) ndk2 ndk3 Dp Kq Kq nAg2).extend (m:=182405) ndk3 ndk4 Dp Kq Kq nAg3).extend (m:=176665) ndk4 ndk5 Dp Kq Kq nAg4
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nAg5:Blend.Twin 3 17 6 60500000000000000 1 2507027 2782816 132178 170053 ⟨40960000,140727237118474,58528941,149285439859100,8520626737152,58527744⟩ ⟨40960000,154311428521984,63430656,154208947712000,8848860594012,63429459⟩:=
 (Blend.purchase naM0 (slim19 0x3fa218987011957d9df1c0ed0b558b40087b5797f000df7685b382e151111f98002083651bb3b982b9f79479047b9ad9dfb08e023066c88) Kq Kq)
theorem nk0m:Low 3 17 6 60500000000000000 2507027 2782816:=
 (nB68.extend (m:=170053) ndk5 ncO5 Dp Kq Kq nAg5).finish Dp Dp Kq
theorem no3z:Low 0 17 6 60500000000000000 (131995*17) 2782816:=
 by
 apply pack Dp
 intro t ht
 change 3≤t∧t≤6 at ht
 obtain⟨h₁,h₂⟩:=ht
 interval_cases t
 · exact nwx5
 · exact nwx6
 · exact nwx7
 · exact nwx8
theorem no3A:Low 2 17 6 60500000000000000 (131995*17) 2782816:=
 by
 apply pack Dp
 intro t ht
 change t=2 at ht
 subst t
 · exact nwx4
theorem no3B:Low 3 17 6 60500000000000000 (131995*17) 2782816:=
 (Low.glue nk0k (Low.glue nk0l nk0m))
theorem ngh0:naa5 17 6 60500:=
 by
 refine conclude (j:=2782816) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨12387,7419,12628,217,2787192,1516286712870976⟩,⟨7718,4623,7871,135,2798469,228868466074110⟩,⟨3910,2348,3987,68,2819099,15186570009974⟩,⟨1634,985,1648,27,2876402,467929040705⟩,⟨974,592,988,16,2993191,60872434115⟩,⟨1113,699,1144,18,3237785,116411179291⟩,⟨1200,807,1274,19,3746858,200282501049⟩,⟨1508,1083,1635,23,4100578,623578790931⟩],by decide+kernel⟩
 exact⟨no3z,fun _=>no3A,fun _=>no3B⟩
end Aster71.Contact.BoxSix19.Red19
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3U:Hexa18.Net 132178 16 4514 5486 0 0 0 0 15486 2160385925:=Hexa18.naa4 0x400444a8000001f40380368a1c00001e3f03402f557c00001e3f00400379c00000027102c0226ac000001e3f0fc0b6dc781498bbb800c0080c88000009c4020012e6dc00001e3f01400c59d012fc10af004001e3f0000004e202c01305c041a438b200c004c6d816c80fbc02400b8530baa034e6014005abd0baa00dd6004000ab70000011a2 (by decide+kernel)
theorem nq3V:Hexa18.Net 132178 16 7296 2704 0 0 0 0 15026 1986133515:=Hexa18.naa4 0x2c02afba00000138800400393d0000001f402401d37400000138802401d374000001388004002ec900000027101c0122e000000138800c006c9e0000009c400c006c9e0000009c4004001ef60000003e8004001ef60000003e80040019d58000004e200c003da200000138800c002d24004401c80014004a7000cc02e700040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3W:Hexa18.Net 132178 16 6709 3291 0 0 0 0 15282 2019968065:=Hexa18.naa4 0x1c01b4fe800000cdb004003af54000001f402401e24840000138800400301800000027100400301800000027101c012ae680000138800c00700e8000009c400c00700e8000009c4004001fd18000003e8004001d8b800000449004001a684000004e200c003f5a4000013880240091bd831704e9f014004de083170278f0040009c4000001388 (by decide+kernel)
theorem nq3X:Hexa18.Net 132178 16 5842 4158 0 0 0 0 15660 2069941752:=Hexa18.naa4 0x4003e240000001f402401fb8200000138802401fb820000013880040032a24000002710040032a240000027101c013ac380000138800c0075230000009c400c0075230000009c40040021830000003e8004001ba70000004e200400198700000056a00c0041e480000138802400a0fb067a044760140052f5067a01d660040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3Y:Hexa18.Net 132178 16 4502 5498 0 0 0 0 16344 2160360000:=Hexa18.naa4 0x40044598000001f4024022efe80000138802401ffd200000157a0040037a800000027101c0159a600000138801c013d7100000157a00c0080e38000009c400400249d8000003e801400c62701374109d004001e450000004e202c011b2902e783f4200c004ca0817580fa402400b8890bb6034c2014005acf0bb600db2004000abd000001196 (by decide+kernel)
theorem nq3Z:Hexa18.Net 132178 16 7347 2653 0 0 0 0 15004 1983198712:=Hexa18.naa4 0x2c02ae15400001388004003916c000001f402401d28e80000138802401d28e800001388004002eaf80000027101c01222d80000138800c006c518000009c400c006c518000009c4004001ee94000003e8004001ee94000003e80040019c8c000004e200c003d7bc00001388004000ef2801100991014004a23809902f090040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq30:Hexa18.Net 132178 16 6888 3112 0 0 0 0 15204 2009654019:=Hexa18.naa4 0x2c02bce0000001388004003a6f0000001f402401dd9000000138801400eee0000000c28004002f9500000027101c01287400000138800c006f020000009c400c006f020000009c4004001f780000003e800c005bc8000000c28004001a3b8000004e200c003ed4000001388004000fd80044008f8014004cd40264029a80040009c4000001388 (by decide+kernel)
theorem nq31:Hexa18.Net 132178 16 6352 3648 0 0 0 0 15438 2040563964:=Hexa18.naa4 0x4003c260000001f401c0195b8000000e4002401ebb2000001388004003123c00000271004003123c0000027101c01304e00000138800c0072260000009c400c0072260000009c40040020840000003e8004001b740000004c0004001ac18000004e200c004066000001388024009804047c04a70014004ff8047c023600040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq32:Hexa18.Net 132178 16 8000 2000 0 0 0 0 12000 1972716000:=Hexa18.naa4 0x400445c00000019001c01c138000000bb8034030b4c0000017700040037aa0000001f402c023668000001770004002f4400000025800c0080e80000007d00040026d18000002ee01c00f230000001770004001e460000003e8004001a2c0000004b00040015f90000005dc0040011940000007d0004000ea60000009c40040009c4000001388 (by decide+kernel)
theorem nq33:Hexa18.Net 132178 16 7527 2473 0 0 0 0 12473 1994950453:=Hexa18.naa4 0x7807e0234000030b907006e6a3c000030b906805fbd7c000030b90600522b08000030b9058045a200000030b905003a0af0000030b904802fa5a0000030b90400262b88000030b903801dc85c000030b9004001ebc4000003e80280100a34000030b902000ad78c000030b903800f8dd824f46b87004000ea60000009c40040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq34:Hexa18.Net 132178 16 6744 3256 0 0 0 0 13256 2031709603:=Hexa18.naa4 0x3c03dea40000019e401c01b19a800000cf203402f0bf0000019e400c00a16340000067902c0223710000019e401400e43e000000cf20240176ba0000019e4008004b0080000067901c00ea9a0000019e400c005940000000cb8004001a5f8000004e2004001534c0000067901c007eba03110343c014004dac02f4027f80040009c4000001388 (by decide+kernel)
theorem nq35:Hexa18.Net 132178 16 5711 4289 0 0 0 0 14289 2080231137:=Hexa18.naa4 0x28028fb540000129b07006bc598000037d106805d7878000037d102001abd600000129b00400330480000027101c013d7340000138801800f85440000129b01400c0720000010c10040021c48000003e801000753000000129b05802289c0005c7abe00c004246c000013880080025128198c0e590140053b986fd01bdd0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3J:Hexa18.Net 132178 15 6888 3112 0 0 0 0 14864 2009654019:=Hexa18.naa4 0x4003a6f0000001f402401dd9000000138800c00900d800000742004002f9500000027101c012874000001388024015014000001d0800c006f020000009c4004001f780000003e800c005bc8000000c28004001a3b8000004e200c003ed4000001388004000fd80044008f8014004cd40264029a80040009c4000001388 (by decide+kernel)
theorem nq3K:Hexa18.Net 132178 15 3302 4272 1213 0 0 0 15486 2160360000:=Hexa18.naa4 0x38037196000001e3f03402fd1e000001e3f00400382e00000027102c022c19000001e3f02801cf91400001e3f00c0081e30000009c4020013052000001e3f0040021f1800000449004001e3e8000004e202c01304f8419038b500c004c69416bc0fbe00c003d6f83e3011a30040011298216004bd004000ab68000011a3 (by decide+kernel)
theorem nq3L:Hexa18.Net 132178 14 3238 2026 814 957 717 0 15472 2090523633:=Hexa18.naa4 0x130122c1a838749d171040dc67cc22c099ce1480f9d1182b9cdb520b4086cac81a8c79c41040a7b4e41730d035060039c438043c535e0040022b9c000003e8004001c9f4000004e200c00492ec000011a200c0042ef80000138802400a73d07de0404a00800211502e9c0bf60040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3M:Hexa18.Net 132178 14 2665 1714 2204 1213 0 0 16344 2160360000:=Hexa18.naa4 0xb40a7a5a0310066f904403f19201500268d00c00998c8020c081400c0090b5c0334089c1040b618544730c9350c40730f742310b9e70280172e24074c2643004001e7c0000004e2014007883800001fec00c00454b40000140b00c0036414128019d4008001e7402dbc1138004000a05800001305 (by decide+kernel)
theorem nq3N:Hexa18.Net 132178 13 3118 3250 1390 852 0 0 16344 2160360000:=Hexa18.naa4 0x1dc1ac6d9838c11a8c0b408ea6780f107b6805403d140803b03f701040b0fe280380d3140040024fa8000003e801400aa7a800001574004001e650000004e202c011ade02e003f5400c004b79814a8104a02400b86e0bb0034d40040010d10200c056e004000aba00000119c (by decide+kernel)
theorem nq3O:Hexa18.Net 132178 12 1914 3178 0 565 1374 221 16345 2160449410:=Hexa18.naa4 0xb408dcb1007d87c7005403e3b5801483e3c00c0082a68000009c40040024e08000003e801400ae270000014da004001e330000004e200800320f0062c0bd800c0049f880fd810e400c003c9303b2012360040010d901ef8055e004000a6d000001236 (by decide+kernel)
theorem nq3P:Hexa18.Net 132178 16 7511 2489 0 0 0 0 14937 1974342786:=Hexa18.naa4 0x2c02a8cc40000138800400389e8000001f402401cfac80000138802401cfac800001388004002e5d80000027101c011fef80000138800c006bda0000009b900c006b63c000009c4004001ec04000003e8004001ec04000003e800400199fc000004e200c003d00c00001388004000eb68000009b9004000ea60000009c40040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3Q:Hexa18.Net 132178 16 7468 2532 0 0 0 0 14954 1976589812:=Hexa18.naa4 0x2c02aa2f0000013880040038bc0000001f402401d06e00000138802401d06e000001388004002e7300000027101c0120860000013880240143dc800001d3500c006b9c0000009c4004001ecb0000003e8004001ecb0000003e80040019aa8000004e200c003d21000001388004000ec28004409b101400496e0020030740040009c4000001388 (by decide+kernel)
theorem nq3R:Hexa18.Net 132178 16 7398 2602 0 0 0 0 14977 1980257168:=Hexa18.naa4 0x2c02ac708000013880040038f08000001f402401d1a900000138802401d1a9000001388004002e9600000027101c01217b000001388048028926800003a8100c006c050000009c4004001edc8000003e8004001edc8000003e80040019bc0000004e200c003d5580000138803800cfdf809ec86db0140049d7006602fa20040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nq3S:Hexa18.Net 132178 16 7385 2615 0 0 0 0 14975 1981003575:=Hexa18.naa4 0x2c02acdbc000013880040038fa4000001f402401d1e380000138802401d1e3800001388004002e9c80000027101c0121a88000013880480289b2800003a7f00c006c188000009c4004001edfc000003e8004001edfc000003e80040019bf4000004e200c003d5f4000013880240085db80730568b004000ec880170097f0040009c4000001388 (by decide+kernel)
theorem nq3T:Hexa18.Net 132178 16 7258 2742 0 0 0 0 14946 1988333848:=Hexa18.naa4 0x2c02b0f38000013880040039598000001f402401d41f00000138802401d41f000001388004002edc00000027101c01236500000138800c006d3e8000009bb00c006cd70000009c4004001eff8000003e8004001eff8000003e80040019df0000004e200c003dbe80000138801c0069d980bc44227014004aa900f202dfe0040009c4000001388 (by decide+kernel)
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem na8z:InfoSix19 0 18 6 50000000000000000 50000000000000000 49943153997 ⟨6,17,4,1,1,88383⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,382,6457885,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA5r:Window 0 18 6 50000000000000000 0 2375910 2839275 0 0 ⟨10000,37811864640,14864,38009130285,0,0⟩:=
 (buy na8z (slim19 0xec579cd19a760665d8898afe982b49be6c494be11b451e01d51906e3d47f0afe98279320503aa300d4262940ea8c25938832df6caee1ba03885fceb5800bee8eff1ed5cac64a326001098c3054643a2b4068015cc6171c9f27b8ea8a87cc18) Kq)
theorem nrI1:BoxSix19.Tariff.Valid 18 3 ⟨15,6888,3112,0,0,0,0,14864,2009654019⟩:=
 ⟨nq3J,by decide,by decide,by decide⟩
theorem nA5s:Window 0 18 6 50000000000000000 1 2375910 2839275 132178 173336 ⟨10000,41157932664,15486,40269720000,2009654019,14864⟩:=
 (Window.joinL (k:=2609239) (buy na8z (slim19 0xbba63ef1539b0478a6bc07f5a018ef3af02a736078c5dd20a9cd1cd3cd7d60b2dc5266007bf63fa852a16d66020745e1270007f4ec3754e9fa8ab0ea2001771695c895c1478920875a470a3c98d364d43ec6a400) Kq) (buy na8z (slim19 0x1bac6c64326070bed984c1597085044c5108fef020a6de8c3992c0cacfe1e15970049d2bf9073258195481081cc946610dbc7dc020e92fc0387e08ebd8008d7149902c75dfee4a41001aec955ffb5290853c4675a46ead093abc0e649066c88) Kq))
theorem nrI2:BoxSix19.Tariff.Valid 18 3 ⟨15,3302,4272,1213,0,0,0,15486,2160360000⟩:=
 ⟨nq3K,by decide,by decide,by decide⟩
theorem nwB9:Done 0 18 6 50000000000000000 (131995*18) 2839275 3:=
 (((begin_rate nrI1 nA5r).step (m:=173336) Kq nrI2 nA5s).done (by decide) Kq)
theorem nA5t:Window 0 18 6 50000000000000000 0 2375910 2839275 0 0 ⟨10000,41013212608,15472,39753090862,0,0⟩:=
 (buy na8z (slim19 0x46cd14387bfca221001423b838105cc2fb1c84587d8c6860da3783c197fc8682621cb67a0a319840db025e8178eb86828e4d8b28a831688e5c544fa175e7bee27ad00b046fab12991852cdee488add826bcbbe8407921209984a1dc1c085aa1760da3783d85fff0633081c1d01a82ca2a0cbc8f6a13d6805b60fc108add82877c1283b83811a6a67c18cc207954ac009eb4035ba1ce03b838181d9fd813d680b2db0c404f5a2fbca4433ef13f62a20c892f47bb800e0849e182adfbe1ef0db80137ca2c93b5dc0fdc8c015446154696c29501e247cc18) Kq)
theorem nrI3:BoxSix19.Tariff.Valid 18 4 ⟨14,3238,2026,814,957,717,0,15472,2090523633⟩:=
 ⟨nq3L,by decide,by decide,by decide⟩
theorem nA5u:Window 0 18 6 50000000000000000 1 2375910 2839275 132178 166492 ⟨10000,43816638816,16344,40730800000,2090523633,15472⟩:=
 (buy na8z (slim19 0x43c513e8771022bb1b0da5e2579c3ac0088272948801129320c25acdd2db3a22802e41b24160c0da63a3d8825c89d80a37cbcee1e06f928) Kq)
theorem nrI4:BoxSix19.Tariff.Valid 18 4 ⟨14,2665,1714,2204,1213,0,0,16344,2160360000⟩:=
 ⟨nq3M,by decide,by decide,by decide⟩
theorem nwC0:Done 0 18 6 50000000000000000 (131995*18) 2839275 4:=
 (((begin_rate nrI3 nA5t).step (m:=166492) Kq nrI4 nA5u).done (by decide) Kq)
theorem nA5v:Window 0 18 6 50000000000000000 0 2375910 2839275 0 0 ⟨10000,45232216416,16344,41191880000,0,0⟩:=
 (buy na8z (slim19 0x3bbc3c7c646aedf6bec7a5a805a185a008e3c01f48083db11c2679ab399f487e0055f0327769845381c0c01dec84744c4584d91a98a9da2) Kq)
theorem nrI5:BoxSix19.Tariff.Valid 18 5 ⟨13,3118,3250,1390,852,0,0,16344,2160360000⟩:=
 ⟨nq3N,by decide,by decide,by decide⟩
theorem nwC1:Done 0 18 6 50000000000000000 (131995*18) 2839275 5:=
 ((begin_rate nrI5 nA5v).done (by decide) Kq)
theorem nA5w:Window 0 18 6 50000000000000000 0 2375910 2839275 0 0 ⟨10000,45469738788,16345,41654032920,0,0⟩:=
 (buy na8z (slim19 0x27717904449b02d387d9ea79dee1b3a00898f7942001dc7e9459eda44cb09b38801ab7fcad93be8cc2050029b06642aadf0a91269c7cc18) Kq)
theorem nrI6:BoxSix19.Tariff.Valid 18 6 ⟨12,1914,3178,0,565,1374,221,16345,2160449410⟩:=
 ⟨nq3O,by decide,by decide,by decide⟩
theorem nwC2:Done 0 18 6 50000000000000000 (131995*18) 2839275 6:=
 ((begin_rate nrI6 nA5w).done (by decide) Kq)
theorem na0o:InfoSix19 2 18 6 50000000000000000 50000000000000000 49943153997 ⟨6,34,7,2,2,88419⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,436,7380439,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nA5k:Window 2 18 6 50000000000000000 0 2375910 2609239 0 0 ⟨10000,36843122980,14937,36832364576,0,0⟩:=
 (buy na0o (slim19 0xc405c79244828572b11e0f8ca4263bb30467a9a108026e82977106ff44460f8ca82edb7cf852ee41567829014bba76007a63142aff508a0386cf1e12802bcdc62abd17e469c18cc004f63bc7f15bb498c3d4040e090a577b57514bb88afc80) Kq)
theorem nbt1:BoxSix19.Tariff.Valid 18 2 ⟨16,7511,2489,0,0,0,0,14937,1974342786⟩:=
 ⟨nq3P,by decide,by decide,by decide⟩
theorem nA5l:Window 2 18 6 50000000000000000 1 2375910 2609239 132178 175499 ⟨10000,36906113832,14954,36868316992,1974342786,14937⟩:=
 (buy na0o (slim19 0xbb6cc2a224a884bf0a9c8cdbf41d6ff624449520bae03b81125536728ed89cefb29b587b92cdaf198d308a460206fc94f080326ae9478886ad44db2d3805d554f7ac741d8f1530646c895497820e6556e90afc80) Kq)
theorem nrH7:BoxSix19.Tariff.Valid 18 2 ⟨16,7468,2532,0,0,0,0,14954,1976589812⟩:=
 ⟨nq3Q,by decide,by decide,by decide⟩
theorem nA5m:Window 2 18 6 50000000000000000 1 2375910 2609239 132178 175300 ⟨10000,36997535684,14977,36926994688,1976589812,14954⟩:=
 (buy na0o (slim19 0x67d8f8b93a55c3028fd388ee1216358306404bb0a2d254a1c93684a116968c807c216c4a6c55ba60ef3a45023b8506b03a570e49b83190b6a055ba4174ca3c01c9360b3332360724d3a2876e479f193839276f567ba3e47e77c960586f6850d802f55853d087e7644e9f40805fef93e503559b4f2d464b8c969cb88380556e90afc80) Kq)
theorem nrH8:BoxSix19.Tariff.Valid 18 2 ⟨16,7398,2602,0,0,0,0,14977,1980257168⟩:=
 ⟨nq3R,by decide,by decide,by decide⟩
theorem nA5n:Window 2 18 6 50000000000000000 1 2375910 2609239 132178 174989 ⟨10000,36999593020,14975,36938937200,1980257168,14977⟩:=
 (buy na0o (slim19 0x672992e93a55c2fcfd16c8ee12160809e6404bb0a15dd711c93684951ba48c807c2108fa5c55ba60ebfb85a23b8506b03a570e49b83190b6a055ba4174ca3c01c9360b3332360724d3c30baed212213f548746c26208f9bef45860586ebb655002f080186a0d723bbb522480615b0d3e72d428c992c64e289755488380556e90afc80) Kq)
theorem nrH9:BoxSix19.Tariff.Valid 18 2 ⟨16,7385,2615,0,0,0,0,14975,1981003575⟩:=
 ⟨nq3S,by decide,by decide,by decide⟩
theorem nA5o:Window 2 18 6 50000000000000000 1 2375910 2609239 132178 174945 ⟨10000,36997180680,14946,37056221568,1981003575,14975⟩:=
 (Window.joinL (k:=2494221) (Window.joinN (k:=153561) (Window.joinL (k:=2436712) (buy na0o (slim19 0x5f315dd133e2c2c56a3808bf2e1496070a3efa10987bfcc1bfd58466ea708c3ed4207f589853f820f0213a022fcb06f591740dfea834126d0853f8418b1f5541bfd60bf21d7606ff57711e0c98a8b6341ca1b50d04f24f246d35e05865db691002c857c69a53d3fe7da7a28084d063b8f0eac4ad6346a2bcab44f9e2afd4fe04afc80) Kq) (buy na0o (slim19 0xadd1e7c2209884815f878cc3941dae2418441320c9806cc1104d71e0a5412bf93c49562979b6c1340465d29e02066ea9548030856023d1e8ef1c0aee9008357bb2d420db5a88c0696d8a8f649c142d545f4afc80) Kq)) (buy na0o (slim19 0xaa490f41946f24686dccf255e6157800778638f48cb127de0083f8801200076bcd1b89411ed2eb0ff0014e03d44493eacbcd30c6ff86ecb48146e4ca37466c88) Kq)) (Window.joinN (k:=153561) (buy na0o (slim19 0x626534f133ecc2b5f0d8083f7e12cbdc9a36fc90844f1f015fea83a50ed2083f7c1a09db6c2bfd60c03f5620aff57140a2e0858c82825461f4869132b4ea8f460386e1bcec00337aaed947d9ca7d54a1f8076fc18631daf2441ddc867a49f3f694df7d5fea4afc80) Kq) (buy na0o (slim19 0xacb02b419d291faa150675aaaa082e00753fb23212c6787e00840b18f38007e6a6756d5f06f7065a200158b491fbe6ce72e86ca6f146dee38146e4ce94066c88) Kq)))
theorem nrI0:BoxSix19.Tariff.Valid 18 2 ⟨16,7258,2742,0,0,0,0,14946,1988333848⟩:=
 ⟨nq3T,by decide,by decide,by decide⟩
theorem nCf2:(Start 2 18 6 50000000000000000 2375910 2609239 2 ⟨16,7258,2742,0,0,0,0,14946,1988333848⟩):=
 ((((begin_rate nbt1 nA5k).step (m:=175499) Kq nrH7 nA5l).step (m:=175300) Kq nrH8 nA5m).step (m:=174989) Kq nrH9 nA5n).step (m:=174945) Kq nrI0 nA5o
theorem nlS0:Window 2 18 6 50000000000000000 1 2375910 2494221 132178 153357 ⟨10000,39720597112,15486,39809054800,1988333848,14946⟩:=
 buy na0o (slim19 0x1ad5b12c540ea0b21418a1f857049555ab0a81d81f1f72082a07472502b9f406628e2840203f8cc72800703f03669f5bbe1685e70016d5a664f7e951f744c878247081c609d58d22486bcf1) Kq
theorem nlS1:Window 2 18 6 50000000000000000 1 2375910 2494221 153358 174537 ⟨10000,39720597112,15486,39809054800,1988333848,14946⟩:=
 buy na0o (slim19 0x2861473069124d0220509cf8d178edc0083f8cc72800826077ed90f6d4ed7fa8801a1e6ec97e97079c388e782476e97609d58d22486bcf1) Kq
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nA5p:Window 2 18 6 50000000000000000 1 2375910 2609239 132178 174537 ⟨10000,39720597112,15486,39809054800,1988333848,14946⟩:=
 (Window.joinL (k:=2494221) (Window.joinN (k:=153357) nlS0 nlS1) (buy na0o (slim19 0x414a7a18d750420040ec86907e0fb1ea103333f07b11f3518f1e83c4c4f08c24ec1d88e4c05e8720e7663342df3707147ba01651b83770a8c8ad4d41b201d74540660d44b10c28b31067d0f2f13b17832c1afe0984bc18cf368c4985a0c1fc41a2372b05ec7c471111482e4d30e88349c169db5843f04e0b0badf21e3250564f2800e71182a2669a06e4841495d5403483e0a0df9d218f1f04e96e710bd0e82666f0f05946c12c578e42a032092e03f813b17047ddfdb0930b823303f4844454113e48641f826087528a00e711042724a406907820aad5302f43c101521e01501a07ee093a0930b03eaa2a203f0481f01a4481a41c0f5f2c580a80e07a2e4dc03f0503cd36990150181e58fe90054043fa3fa0edfc648ec7c148428e85000078b748888d38e23d683680186faa7c4423b1bf7b0478246eef463fcb8dc90c6bcf1) Kq))
theorem ncO9:BoxSix19.Tariff.Valid 18 2 ⟨16,4514,5486,0,0,0,0,15486,2160385925⟩:=
 ⟨nq3U,by decide,by decide,by decide⟩
theorem nA5q:Window 2 18 6 50000000000000000 0 2609240 2839275 0 0 ⟨10000,39720597112,15486,39809054800,0,0⟩:=
 (Window.joinL (k:=2724257) (buy na0o (slim19 0x39f16bf0b917417cedef84568a09a8f9ba1722f0405f8fd05c8b80204501d58000939750f75ccb8b71a33a80198f47d137b3ee747ec078246c6e25d7650e75cc6bcf1) Kq) (buy na0o (slim19 0x5b1c25d0fb0780084a451bc000dd87d795aca4ae63eb48001f3ef4417cc8b4b5c04078246da435d7650fb0746bcf1) Kq))
theorem nwB8:Done 2 18 6 50000000000000000 (131995*18) 2839275 2:=
 (Done.join ((nCf2.step (m:=174537) Kq ncO9 nA5p).done (by decide) Kq) ((begin_rate ncO9 nA5q).done (by decide) Kq))
theorem naU8:InfoSix19 3 18 6 50000000000000000 49989079328033264 49932233325 ⟨6,32,3,1,2,88767⟩:=
 by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,958,16208023,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
theorem nAh6:Window 3 18 6 50000000000000000 0 2375910 2554204 0 0 ⟨10000,36843122980,14937,36832364576,0,0⟩:=
 (buy naU8 (slim19 0x40a7d9e06ec161e92b9fa341ec0e68dea0186e686c440a08b66b832a1437c54b2017909e48271710ae88e6411ea9050491218824cc24a8ad883aa2a109797541a0f6076e49cc0b66b834909b904e2e016dfa9982093209c290ca0d07b04114c2a04e2e01afe9c181a0f40c1a1b5c0683c1fbd47d8d46f18615a0888855341000d646f33552dd584e8dcf8012bf5e36e4e3b78509c026c0648c89ce9ccea8a87cc18) Kq)
theorem nAh7:Blend.Twin 3 18 6 50000000000000000 1 2375910 2554204 132178 175499 ⟨40960000,150909756197156,61182041,150865553954960,8086908051456,61181952⟩ ⟨40960000,152238465253376,61546496,151638082519040,8135191086711,61546407⟩:=
 (Blend.Twin.joinL (t:=2466704) (Blend.purchase naU8 (slim19 0x1041f8a61cea8080539ad0e41d83f4bb9cc707381f36d3ea376c20f63e5e61b4f4079631258d74383bd37ca46a0681d7ab90a3435a0e85da6619b4007272c698ca698385b5f48639981bbeaed630ff20da7d7a61818c06b82c458bd8f834e3688c5d2c81a02b8f22dc8a0cc9df96167d8064931c38b0b58316ba15856bf81846dc242a9220bebf4c714e2405da3e438a3db82df4158450528168b1ecc275ba0b0e1aac13470056b53a30970182a7cd53049e5814cf89ae242520a30560311abc04fc747708a2782705f6e4437881314291220eea0952ad8610108048da46e87d4d8238f9b003d0b811590ecc1db8208752b0c0e754041ee8fb8707382019f1d0369e80f9e55b61a81a0797dd8e0cda003b04a7d8639981cac7350303180df1b132174b206c6e8a80b3ec034aaa52056bf81990944c29c480c66c6f81414a06031a8a09a3802e9ab1b849e5816908fcc235780aeb25be10de20547b40508084028d4d4a03d0b813b970c01cea8098622740da7a0498d525066d00237e365030318112022ec167d80843831e0a71203fd1c1904d1c01ed23c18235780ee5dd00101080735c56c073aa037ec4a10336801b2ad070167d80d3b839009a3806772c2004042032bb346019b4018fb648809a380c5bb75c033680624b11c00cda1b73708c15609145d2120dca9dfd1e36335624083cbf29800c50fd4d3ca2a92089e5c801bf53d2dd61d1f232248506c72609adf0a8ea8a87cc18) Kq Kq) (Blend.purchase naU8 (slim19 0x20cae40a3a0ed0f796f9b1b5240746bdc90cce9036863dfc5f9fe196b6de42c65b0bc9ed38147db056f202d09644827cabd74444da120e9c0e1ebc9081c24ac0da920398a94985f9fc1938513c28fb60b0757b61113604c5d09706d49020dbc56028fb40e3f93380da920666154e036a41b647fdb6a8fb4dd4c181963c5d4a14e3e8e0888a8be63800ec12210cc14c75babfec001d1df2784ac4338db8c8487870b13a843b4f5e487cc18) Kq Kq))
theorem ndk6:BoxSix19.Tariff.Valid 18 2 ⟨16,7296,2704,0,0,0,0,15026,1986133515⟩:=
 ⟨nq3V,by decide,by decide,by decide⟩
theorem nB7c:Blend.Run 3 18 50000000000000000 2375910 2554204 ⟨16,7296,2704,0,0,0,0,15026,1986133515⟩:=
 (Blend.launch (begin_rate nbt1 nAh6)).extend (m:=175499) nbt1 ndk6 (by decide) Kq Kq nAh7
end Aster71.Contact.BoxSix19.Red19
end
section
namespace Aster71.Contact.BoxSix19.Red19
open Swell MarkMove18 Disc18
theorem nAh8:Blend.Twin 3 18 6 50000000000000000 1 2375910 2554204 132178 174458 ⟨40960000,152239382086656,61546752,151638623871840,8135202877440,61546496⟩ ⟨40960000,155993814368256,62595072,153855463587840,8273755359690,62594816⟩:=
 (Blend.Twin.joinL (t:=2466704) (Blend.purchase naU8 (slim19 0x6b9a86b0bfdac34c937c05e0be19e297402e1530cb049f2169238637a4780b0cec30b922945685e17da89982a5220bac461714b0b05b5a4218a1c282ca92d844effc15d29f06268f20aa854bd12cf30533ad93092b6828997a184779a13cacf3422cc109a4723010eda84b1bf35083aa4248a31c03ff3a11c338d81f09108a0aa3f0f0c2042fdf618749e0207b5798386d80fbbdfe21b460079d0d370d2aa03ae170c8659201c6d4c1830e780db4f0641782f0699a6d40b491832cde8d05685c18787528296160bc5e53013bff05a84ba10967982b71ac804779814d32fc421db409f8443e0ffce04c45365078610246bff90386d8115f372c1a5540846d3de0c39e03f0865705a4881dfb4698296140e41610c12cf206c757680876d0339c81003c308189904081a5540bc0cd700b49005a3209c04b3c02b7c4fe01e180151af3f80b4900a5371ac03c3005194aee00f0c0de919d779e524c8ce07c4268944cb849fd61986da2c4f0005e7817b83647f3537c97000da9e54c3957b2039f4846fc5f89e8f4e08c39e066c88) Kq Kq) (Blend.purchase naU8 (slim19 0x1b3ba96c309c00d176a9217552064881798b2e20302a78d4558d81708798c28d500afddad813719853bc0d7093c5c27c4b6f845ff612d5bffa210df08e499a20f8e1842f2bf5074a981f6095e0367140ea4014c1946e06cbed0a0baa9032719c98558d8174ff94c26e320ab84dac117fd04e7594707c70823b44f5036714102c3d6c17552074d924a09b8c034c5f0f03e38017fac0b0175500b106bb407c70053eb76601f1c0fbc1266197153920a081b0ce6f5d6a5ea9e0c871222b30006a1cc0b01fcd845687ef000f16f6f0d5c78294c4484a6c6113a8f4e08ca37466c88) Kq Kq))
theorem ndk7:BoxSix19.Tariff.Valid 18 2 ⟨16,6709,3291,0,0,0,0,15282,2019968065⟩:=
 ⟨nq3W,by decide,by decide,by decide⟩
theorem nAh9:Blend.Twin 3 18 6 50000000000000000 1 2375910 2554204 132178 171536 ⟨40960000,155995168265064,62595450,153856263166832,8273789194240,62595072⟩ ⟨40960000,161539375693824,64143360,157130539139072,8478431442505,64142982⟩:=
 (Blend.purchase naU8 (slim19 0x25d571244367c0a72687010d9f1d5712fcd2ee695c920009657a8c210b341e0106fe65000008a0fb1331a3e19a286a800135430bf9c4a9121e14a70346b05693abc0ca37463510) Kq Kq)
theorem ndk8:BoxSix19.Tariff.Valid 18 2 ⟨16,5842,4158,0,0,0,0,15660,2069941752⟩:=
 ⟨nq3X,by decide,by decide,by decide⟩
theorem nAi0:Blend.Twin 3 18 6 50000000000000000 1 2375910 2554204 132178 167395 ⟨40960000,161541705615280,64144044,157131985831040,8478481416192,64143360⟩ ⟨40960000,171082733977600,66945024,163056189440000,8848744141752,66944340⟩:=
 (Blend.purchase naU8 (slim19 0x4020d1506f38573a98b94a4160abb940087aff3c2800f3b9464b94a6b6e3615b802310755d06532e8de5d47e188142fa04c60de7086f928) Kq Kq)
theorem ndk9:BoxSix19.Tariff.Valid 18 2 ⟨16,4502,5498,0,0,0,0,16344,2160360000⟩:=
 ⟨nq3Y,by decide,by decide,by decide⟩
theorem nk0n:Low 3 18 6 50000000000000000 2375910 2554204:=
 (((nB7c.extend (m:=174458) ndk6 ndk7 Dp Kq Kq nAh8).extend (m:=171536) ndk7 ndk8 Dp Kq Kq nAh9).extend (m:=167395) ndk8 ndk9 Dp Kq Kq nAi0).finish Dp Dp Kq
theorem nAi1:Window 3 18 6 50000000000000000 0 2554205 2639204 0 0 ⟨10000,36843122980,14937,36832364576,0,0⟩:=
 (buy naU8 (slim19 0xdd4a6a71789b04cead5a87d89015cc7f001f62423a15e20fa82f7c4d201890796d30013dc2e49b65b9c3a266090016613c1327bbb7e167c02b8c65f7798b674fb1207cc18) Kq)
theorem nAi2:Blend.Twin 3 18 6 50000000000000000 1 2554205 2639204 132178 175499 ⟨40960000,150909677115980,61182019,150865506998112,8086908051456,61181952⟩ ⟨40960000,151914548756480,61456384,151445747269632,8123173068426,61456317⟩:=
 (Blend.purchase naU8 (slim19 0x186eaa862b09809e4de581137003c992998674a0150e3ea0226e006cc319c089b8067e0f5520abf95c700b7d729122a5559ad60287451486000807c804b0691532655f0000d60d8e79112ab0088443a885b23e85f3f0ce94066c88) Kq Kq)
theorem ndl0:BoxSix19.Tariff.Valid 18 2 ⟨16,7347,2653,0,0,0,0,15004,1983198712⟩:=
 ⟨nq3Z,by decide,by decide,by decide⟩
theorem nAi3:Blend.Twin 3 18 6 50000000000000000 1 2554205 2639204 132178 174716 ⟨40960000,151915265245472,61456584,151446170554544,8123181924352,61456384⟩ ⟨40960000,154849287667712,62275584,153179522269184,8231516406517,62275384⟩:=
 (Blend.purchase naU8 (slim19 0xd3e98dd17c1185d201d88a647c282610004743410de65c21db1606ebdc240be0882bbe1f9847434108603a017c100624a1bc05f040b741eec95d124a7dc0574281c3f38c1f69e04076ca19f80089f44f5787107e855e8580136d4260617900e2fd445cc866ca78f4e08d5ca06a400) Kq Kq)
theorem ndl1:BoxSix19.Tariff.Valid 18 2 ⟨16,6888,3112,0,0,0,0,15204,2009654019⟩:=
 ⟨nq30,by decide,by decide,by decide⟩
theorem nAi4:Blend.Twin 3 18 6 50000000000000000 1 2554205 2639204 132178 172416 ⟨40960000,154850125419816,62275818,153180016828304,8231542861824,62275584⟩ ⟨40960000,158280720285696,63234048,155205236424704,8358119086599,63233814⟩:=
 (Blend.purchase naU8 (slim19 0x27e0716c474340aeeb1a811d0d1b73782993e651e9c000339a1d1d82b269460107637794800a84f4f4f14a9020d263600169461574dc297a8540870346cc0e8f4e08d5ca066c88) Kq Kq)
theorem ndl2:BoxSix19.Tariff.Valid 18 2 ⟨16,6352,3648,0,0,0,0,15438,2040563964⟩:=
 ⟨nq31,by decide,by decide,by decide⟩
theorem nAi5:Blend.Twin 3 18 6 50000000000000000 1 2554205 2639204 132178 169804 ⟨40960000,158283845777320,63234954,155207153161280,8358149996544,63234048⟩ ⟨40960000,171082733977600,66945024,163056189440000,8848714763964,66944118⟩:=
 (Blend.purchase naU8 (slim19 0x3d5c09e06ae50c699803b0d7adc6c940087631f5d000c7f967516851d69b16a00019488f3bd87086dca5ce711c71f7c8f4e08d5ca066c88) Kq Kq)
theorem nk0o:Low 3 18 6 50000000000000000 2554205 2639204:=
 (((((Blend.launch (begin_rate nbt1 nAi1)).extend (m:=175499) nbt1 ndl0 Dp Kq Kq nAi2).extend (m:=174716) ndl0 ndl1 Dp Kq Kq nAi3).extend (m:=172416) ndl1 ndl2 Dp Kq Kq nAi4).extend (m:=169804) ndl2 ndk9 Dp Kq Kq nAi5).finish Dp Dp Kq
theorem nAi6:Window 3 18 6 50000000000000000 0 2639205 2839275 0 0 ⟨10000,29599024000,12000,36806336000,0,0⟩:=
 (buy naU8 (slim19 0x2d6b9bdc424a0321e9a799bdafe343a008a16eaf40021ab01ce42b716659bdb18014c01396a773799c1680176861a329ce9cd092847cc18) Kq)
theorem ndl3:BoxSix19.Tariff.Valid 18 2 ⟨16,8000,2000,0,0,0,0,12000,1972716000⟩:=
 ⟨nq32,by decide,by decide,by decide⟩
theorem nAi7:Blend.Twin 3 18 6 50000000000000000 1 2639205 2839275 132178 186238 ⟨40960000,121238975655716,49152473,150759108007248,8080244736000,49152000⟩ ⟨40960000,126862850932736,51089408,152215909367808,8171294821035,51088935⟩:=
 (Blend.purchase naU8 (slim19 0x2bf369e4424a030867000b956b4fc1a0089ec325e8020c293fd445447405008280158f7b0be144b66308801b3c629af9ce9cd092847cc18) Kq Kq)
theorem ndl4:BoxSix19.Tariff.Valid 18 2 ⟨16,7527,2473,0,0,0,0,12473,1994950453⟩:=
 ⟨nq33,by decide,by decide,by decide⟩
theorem nAi8:Blend.Twin 3 18 6 50000000000000000 1 2639205 2839275 132178 182405 ⟨40960000,126865124366972,51090191,152216497514208,8171317055488,51089408⟩ ⟨40960000,136174837563392,54296576,154624957022208,8321845774738,54295793⟩:=
 (Blend.purchase naU8 (slim19 0x33f003a85862c0e1ef98a1618b2f9fb3a6344abfaf2a267c9ca7ea5a663df60109786700001977e7dfe94cbd28285118020b97478215e3c6cc3d0321c6ecc79ce9cd092847cc18) Kq Kq)
theorem ndl5:BoxSix19.Tariff.Valid 18 2 ⟨16,6744,3256,0,0,0,0,13256,2031709603⟩:=
 ⟨nq34,by decide,by decide,by decide⟩
theorem nAi9:Blend.Twin 3 18 6 50000000000000000 1 2639205 2839275 132178 176665 ⟨40960000,136177836870628,54297609,154625733366752,8321882533888,54296576⟩ ⟨40960000,148460000002048,58527744,157804864274432,8520578215618,58526711⟩:=
 (Blend.purchase naU8 (slim19 0x2977086c49aaa0b37393c126aa2b91de1fd579e83314063741649c27007aee0107ab8be2000bac795fd4daa9d19057200180f6ee8177412a6e1ce5b486c8aa8aa0fcdd00066c88) Kq Kq)
theorem ndl6:BoxSix19.Tariff.Valid 18 2 ⟨16,5711,4289,0,0,0,0,14289,2080231137⟩:=
 ⟨nq35,by decide,by decide,by decide⟩
theorem nAj0:Blend.Twin 3 18 6 50000000000000000 1 2639205 2839275 132178 170053 ⟨40960000,148463475481972,58528941,157806146751040,8520626737152,58527744⟩ ⟨40960000,162695565770752,63430656,163057888460800,8848860594012,63429459⟩:=
 (Blend.purchase naU8 (slim19 0x1089133a1cfec5b2540ddc7c1ce449c00169d0cd7a731febe0088009190001016c0fb4095f6b113ef100230df03232d48253dc9475107a9d68aa0fce7f6066c88) Kq Kq)
theorem nk0p:Low 3 18 6 50000000000000000 2639205 2839275:=
 (((((Blend.launch (begin_rate ndl3 nAi6)).extend (m:=186238) ndl3 ndl4 Dp Kq Kq nAi7).extend (m:=182405) ndl4 ndl5 Dp Kq Kq nAi8).extend (m:=176665) ndl5 ndl6 Dp Kq Kq nAi9).extend (m:=170053) ndl6 ncO9 Dp Kq Kq nAj0).finish Dp Dp Kq
theorem no3I:Low 0 18 6 50000000000000000 (131995*18) 2839275:=
 by
 apply pack Dp
 intro t ht
 change 3≤t∧t≤6 at ht
 obtain⟨h₁,h₂⟩:=ht
 interval_cases t
 · exact nwB9
 · exact nwC0
 · exact nwC1
 · exact nwC2
theorem no3J:Low 2 18 6 50000000000000000 (131995*18) 2839275:=
 by
 apply pack Dp
 intro t ht
 change t=2 at ht
 subst t
 · exact nwB8
theorem no3K:Low 3 18 6 50000000000000000 (131995*18) 2839275:=
 (Low.glue nk0n (Low.glue nk0o nk0p))
theorem ngh5:naa5 18 6 50000:=
 by
 refine conclude (j:=2839275) Dp Dp Dp ?_ ?_
 · exact⟨by decide,by decide+kernel,[⟨8203,4916,8300,137,2848400,296054754125151⟩,⟨3553,2120,3595,59,2876830,10339906618731⟩,⟨1461,875,1478,24,2925478,298347769140⟩,⟨922,553,937,15,3036420,48053759400⟩,⟨1527,970,1586,25,3298576,432187899304⟩,⟨724,479,760,11,3802941,25455500450⟩,⟨769,549,824,11,4278864,41953402935⟩],by decide+kernel⟩
 exact⟨no3I,fun _=>no3J,fun _=>no3K⟩
end Aster71.Contact.BoxSix19.Red19
end
end
