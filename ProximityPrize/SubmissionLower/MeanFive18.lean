import ProximityPrize.SubmissionLower.SixRate18
import ProximityPrize.SubmissionLower.HarvestFive18
import ProximityPrize.SubmissionLower.DiscMark18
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
open Disc18.Triad18
theorem profile5:Triad18.Profile 132145 5 9 7 7 44 6500000:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨44,0,92,3,by decide+kernel⟩
 · exact⟨7,0,53,1,by decide+kernel⟩
 · exact⟨44,0,425,7,by decide+kernel⟩
 · exact⟨44,0,653,9,by decide+kernel⟩
variable{ν:Shape}{n:ℕ}
include E in
theorem punch_five(hdata:AffineData (grid ρ) (word ρ fam) 132145 178295)
  (hf:fiber H ν≠0)(hd:H.totalDegree≤8)
  (hn:2≤ν.degree)(hn':ν.degree≤5)
  (hν:ν 0=0)(hw:ord ν=5)(hu:Raw.index H=5)
  (hmin:∀x∈H.support,ord x=5→min ν.degree 4≤Harvest.size (Harvest.pos x))
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (affine6 H.totalDegree).Pays (altitude 132145 H) (∑i,μ i):=by
 have hv (i:I):=Harvest.five_local hν hw hu (fiber_coeff H ν) hf (hm i)
  (show 2≤min ν.degree 4 by omega) (min_le_right ..) hmin
 by_cases h₂:ν.degree=2
 · refine punch (E:=E) hdata hf hd (u:=6) (Or.inl ⟨h₂,rfl⟩) ?_
   intro i
   have hl:=(hv i).2.1
   rw[h₂] at hl
   refine⟨(hv i).1,?_⟩
   rw[h₂]
   exact hl
 let t:=min ν.degree 4
 let v:=3*Harvest.dcut t
 have he:(v+2)/3=Harvest.dcut t:=by unfold v;omega
 have hr:LocalLaw (grid ρ) (word ρ fam) μ H ν v:=by
  intro i
  refine⟨(hv i).1,?_⟩
  rw[he]
  exact(hv i).2.1
 have h₁:=Triad18.total_rate E (grid_inj ρ) IRSProfile.card_index profile5 hf (by omega)
  (hdata.lineCap (grid_inj ρ) IRSProfile.card_index (by decide) (by decide) _)
  (by decide) hr (fun i=>(hv i).2.2)
 rw[he] at h₁
 change 30*(∑i,μ i)+(7*Harvest.dcut t+7*t)*262144+44*(132145*H.totalDegree)
  ≤ 44*altitude 132145 H+30*ν.degree*262144+6500000*(H.totalDegree-ν.degree) at h₁
 have hl:=fiber_degree hf
 have hc:(t=3∧ν.degree=3∧Harvest.dcut t=2) ∨
   (t=4∧Harvest.dcut t=3):=by unfold Harvest.dcut t;split<;>omega
 simp only[affine6,AffineBar.Pays]
 omega
include E in
theorem payment5(hdata:AffineData (grid ρ) (word ρ fam) 132145 178295)
  (hH:H≠0)(hu:Raw.index H=5)(hd:H.totalDegree≤8)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  (affine6 H.totalDegree).Pays (altitude 132145 H) (∑i,μ i):=by
 let s:=H.support.filter (fun x=>ord x=5)
 have hs:s.Nonempty:=by
  obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hH) ord
  exact⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨x,hx,hmin⟩:=s.exists_min_image (fun x=>Harvest.size (Harvest.pos x)) hs
 obtain⟨hx',hw⟩:=mem_filter.mp hx
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx'
 have hw':ord ν=5:=by simpa[ν,ord_eq] using hw
 have hn:ν.degree=Harvest.size (Harvest.pos x):=by
  simp[ν,deg_eq,Harvest.size,Harvest.pos]
 have hh:2≤ν.degree∧ν.degree≤5:=by
  rw[ord_eq] at hw
  rw[hn]
  simp only[Harvest.size,Harvest.pos]
  omega
 refine punch_five (E:=E) hdata hf hd hh.1 hh.2 (Finsupp.erase_same ..) hw' hu ?_ hm
 intro y hy hg
 exact(min_le_left ..).trans (hn.le.trans (hmin _ (mem_filter.mpr ⟨hy,hg⟩)))
theorem certify5(hd:b≤8)
  (hl:Reach18.High b 5 (unit18*q) j)(hj:j≤(b+5)*178295)
  (x:MeanRow)(hx:x.check b 5 (unit18*q+1) (132145*b) j (affine6 b)=true):
  Bound18 b 5 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g pkt r hb hu
 subst b
 obtain⟨s,hs⟩:=hl.high
 have hq:=hl.tall
 rw[←hu] at hs hq
 have ht:=Nat.le_of_lt_succ (High18.upper r.toAtom r.full g
  (pkt.widebox r.toAtom) pkt.fits r.large hq hs)
 have he:=ht.trans hj
 choose μ hm using fun i=>precision_exists r.toAtom (grid ρ i) (word ρ fam i)
 have hz:=payment5 (E:=E) (fits_data ρ pkt.fits) r.prime.ne_zero hu hd hm
 rw[←hu] at hx he
 have hh:=quote_weight r.toAtom r.full g (pkt.widebox r.toAtom) pkt.fits he hm hx
  (altitude_degree _ r.prime.ne_zero) ht hz
 exact(not_lt_of_ge (Nat.cast_le.mpr r.large:((unit18*q+1:ℕ):ℚ)≤_)) hh
end Aster71.Contact.DiscDone18
end
