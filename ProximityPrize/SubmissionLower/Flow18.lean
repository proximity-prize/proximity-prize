import ProximityPrize.SubmissionLower.DiscMark18
import ProximityPrize.SubmissionLower.HarvestPlus18
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxSeven18
open DiscDone18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{b j q:ℕ}{μ:I→ℕ}
def four9(b:ℕ):AffineBar:=
 ⟨30,14*3*262144+44*(132145*b),44,30*4*262144+6479820*(b-4)⟩
include E in
theorem payment7(hdata:AffineData (grid ρ) (word ρ fam) 132145 178295)
  (hH:H≠0)(hu:Raw.index H=7)(hd:H.totalDegree≤9)
  (hl:altitude 132145 H≤(H.totalDegree+7)*178295)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (four9 H.totalDegree).Pays (altitude 132145 H) (∑i,μ i):=by
 by_cases hmin:∀x∈H.support,ord x=7→5≤Harvest.size (Harvest.pos x)
 · obtain⟨t,_,ht,_,_,hs⟩:=Harvest.nbn5 (Or.inr rfl) hu hH
    (grid_inj ρ) IRSProfile.card_index hm 132145 hmin
   change 2*(∑i,μ i)+262144*5+3*132145*t≤3*altitude 132145 H+2*262144*t at hs
   simp only[four9,AffineBar.Pays]
   omega
 push Not at hmin
 obtain⟨x,hx,hw,hz⟩:=hmin
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 rw[ord_eq] at hw
 simp only[Harvest.size,Harvest.pos] at hz
 have hn:3≤ν.degree∧ν.degree≤4:=by simp[ν,deg_eq];omega
 have hw':ord ν=7:=by simpa[ν,ord_eq] using hw
 have hv:=localLaw_of_precision (Or.inr rfl) (Finsupp.erase_same ..) hw' hu hf hm
 have h₁:=total_rate E (grid_inj ρ) IRSProfile.card_index profile6 hf (by omega)
  (hdata.lineCap (grid_inj ρ) IRSProfile.card_index Dp Dp _) Dp hv
 change (16+14)*(∑i,μ i)+14*((7+2)/3)*262144+44*(132145*H.totalDegree)
  ≤ 44*altitude 132145 H+(16+14)*ν.degree*262144+6479820*(H.totalDegree-ν.degree) at h₁
 have h₂:=fiber_degree hf
 simp only[four9,AffineBar.Pays]
 omega
theorem certify7(hd:b≤9)
  (hl:Reach18.High b 7 (unit18*q) j)(hj:j≤(b+7)*178295)
  (x:MeanRow)(hx:x.check b 7 (unit18*q+1) (132145*b) j (four9 b)=true):
  Bound18 b 7 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g pkt r hb hu
 subst b
 obtain⟨s,hs⟩:=hl.high
 have hq:=hl.tall
 rw[←hu] at hs hq
 have ht:=Nat.le_of_lt_succ (High18.upper r.toAtom r.full g
  (pkt.widebox r.toAtom) pkt.fits r.large hq hs)
 have he:=ht.trans hj
 choose μ hm using fun i=>precision_exists r.toAtom (grid ρ i) (word ρ fam i)
 have hz:=payment7 (E:=E) (fits_data ρ pkt.fits) r.prime.ne_zero hu hd he hm
 rw[←hu] at hx he
 have hh:=quote_weight r.toAtom r.full g (pkt.widebox r.toAtom) pkt.fits he hm hx
  (altitude_degree _ r.prime.ne_zero) ht hz
 exact(not_lt_of_ge (Nat.cast_le.mpr r.large:((unit18*q+1:ℕ):ℚ)≤_)) hh
open Reach18
private theorem npe2:High 8 7 54950000000000000 2484397:=by
 refine⟨by decide,by decide+kernel,[⟨6449,3869,6386,113,2488990,108530452333051⟩,⟨5388,3268,5350,95,2505960,54196552456681⟩,⟨5010,3000,4983,88,2540507,39718685342115⟩,⟨5191,3195,5216,93,2601490,49008684745044⟩,⟨5003,3141,4555,57,2674425,44394894086741⟩],?_⟩
 decide+kernel
theorem na7q:Bound18 8 7 54950:=
 certify7 Dp npe2 Dp ⟨3200,1120,2380,72128653124,1167907316687⟩
  (by decide+kernel)
private theorem npf0:High 9 7 54950000000000000 2533861:=by
 refine⟨by decide,by decide+kernel,[⟨6185,3689,6150,108,2535044,91934311439264⟩,⟨6118,3597,6071,106,2539351,85462030769188⟩,⟨4746,2842,4726,83,2553953,32194938766328⟩,⟨4435,2675,4433,78,2584150,25049617810392⟩,⟨5516,3355,5551,98,2631758,61625543975502⟩,⟨5309,3346,5343,92,2718330,57765866648718⟩,⟨4486,2882,4592,79,2852720,31557209687687⟩],?_⟩
 decide+kernel
theorem na7r:Bound18 9 7 54950:=
 certify7 Dp npf0 Dp ⟨3200,1216,2380,89980827546,1317121900941⟩
  (by decide+kernel)
end Aster71.Contact.FluxSeven18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.Flow18
open Contact
def prices:List (ℕ×ℕ×ℕ):=[(8,7,54950),(9,7,54950)]
theorem settled:Settled18 prices:=
 naa1 FluxSeven18.na7q (
  naa1 FluxSeven18.na7r (nae2))
end Aster71.Swell.Flow18
end
