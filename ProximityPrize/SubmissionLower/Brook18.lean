import ProximityPrize.SubmissionLower.DiscMark18
import ProximityPrize.SubmissionLower.HarvestPlus18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.DiscDone18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Koala73.Pivot7101
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{b j q:ℕ}{μ:I→ℕ}
include E in
theorem payment7(hdata:AffineData (grid ρ) (word ρ fam) 132145 178295)
  (hH:H≠0)(hu:Raw.index H=7)(hd:H.totalDegree≤8)
  (hl:altitude 132145 H≤(H.totalDegree+7)*178295)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (affine6 H.totalDegree).Pays (altitude 132145 H) (∑i,μ i):=by
 by_cases hmin:∀x∈H.support,ord x=7→5≤Harvest.size (Harvest.pos x)
 · obtain⟨t,_,ht,_,_,hs⟩:=Harvest.nbn5 (Or.inr rfl) hu hH
    (grid_inj ρ) IRSProfile.card_index hm 132145 hmin
   change 2*(∑i,μ i)+262144*5+3*132145*t≤3*altitude 132145 H+2*262144*t at hs
   simp only[affine6,AffineBar.Pays]
   omega
 push Not at hmin
 obtain⟨x,hx,hw,hz⟩:=hmin
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 rw[ord_eq] at hw
 simp only[Harvest.size,Harvest.pos] at hz
 have hn:3≤ν.degree∧ν.degree≤4:=by simp[ν,deg_eq];omega
 have hw':ord ν=7:=by simpa[ν,ord_eq] using hw
 exact punch (E:=E) hdata hf hd (Or.inr ⟨hn.1,hn.2,rfl⟩)
  (localLaw_of_precision (Or.inr rfl) (Finsupp.erase_same ..) hw' hu hf hm)
theorem certify7(hd:b≤8)
  (hl:Reach18.High b 7 (unit18*q) j)(hj:j≤(b+7)*178295)
  (x:MeanRow)(hx:x.check b 7 (unit18*q+1) (132145*b) j (affine6 b)=true):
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
end Aster71.Contact.DiscDone18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Swell.Flux18
open Contact
open Reach18 Contact.High18 Contact.DiscDone18
private theorem npc6:High 6 7 54950000000000000 2279820:=by
 refine⟨by decide,by decide+kernel,[⟨7256,4139,5381,0,2281916,148829406593818⟩,⟨5415,3208,4202,14,2317835,49869536660226⟩],?_⟩
 decide+kernel
theorem nc7N:Bound18 6 7 54950:=
 certify7 (by decide) npc6 (by decide) ⟨20000,8000,14832,158158552902632,2141629545630931⟩ (by decide+kernel)
private theorem npd4:High 7 7 54950000000000000 2433147:=by
 refine⟨by decide,by decide+kernel,[⟨6696,4034,6691,124,2438256,125562970442157⟩,⟨5731,3448,5730,106,2449590,67320048262009⟩,⟨4957,2962,4108,31,2496130,37175569794984⟩],?_⟩
 decide+kernel
theorem nc7Q:Bound18 7 7 54950:=
 certify7 (by decide) npd4 (by decide) ⟨20000,8000,14832,158158083708446,2141965723015982⟩ (by decide+kernel)
end Aster71.Swell.Flux18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.Brook18
open Contact
def prices:List (ℕ×ℕ×ℕ):=[(6,7,54950),(7,7,54950)]
theorem settled:Settled18 prices:=
 naa1 Flux18.nc7N (
  naa1 Flux18.nc7Q (nae2))
end Aster71.Swell.Brook18
end
