import ProximityPrize.SubmissionLower.DiscMark18
import ProximityPrize.SubmissionLower.HarvestPlus18
import ProximityPrize.SubmissionLower.DiscCenter18
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65000
namespace Aster71.Contact.DiscDone18
open High18 Swell.Reach18
theorem npb2:High 4 6 54600000000000000 1756748:=by
 refine⟨by decide,by decide+kernel,[⟨13586,6554,10071,0,1782950,1055901287610940⟩],?_⟩
 decide+kernel
theorem ndq1(ha:AboveTwo):Bound18 4 6 54600:=
 certify6 ha Dp npb2 Dp ⟨3200,960,2379,47343903005,794856626410⟩ Kq
theorem npb8:High 5 6 54600000000000000 1929592:=by
 refine⟨by decide,by decide+kernel,[⟨12275,6647,9100,0,1961245,934454710815897⟩],?_⟩
 decide+kernel
theorem ndq2(ha:AboveTwo):Bound18 5 6 54600:=
 certify6 ha Dp npb8 Dp ⟨3200,960,2379,47343845850,794858654800⟩ Kq
theorem npc5:High 6 6 54600000000000000 2100134:=by
 refine⟨by decide,by decide+kernel,[⟨3555,2246,2638,0,2139540,9454596337768⟩],?_⟩
 decide+kernel
theorem ndq3(ha:AboveTwo):Bound18 6 6 54600:=
 certify6 ha Dp npc5 Dp ⟨3200,1056,2380,61616652914,918253855046⟩ Kq
theorem npd3:High 7 6 54600000000000000 2199339:=by
 refine⟨by decide,by decide+kernel,[⟨9840,6095,9890,206,2200745,550160191032219⟩,⟨8380,5169,8420,175,2205674,287134845754967⟩,⟨9757,6068,9829,205,2216878,537931047499275⟩,⟨9572,5980,9672,202,2236499,505162505893857⟩,⟨9828,6240,9996,210,2267560,584710483629925⟩,⟨9333,6184,7451,40,2317835,522695728056259⟩],?_⟩
 decide+kernel
theorem ndq4(ha:AboveTwo):Bound18 7 6 54600:=
 certify6 ha Dp npd3 Dp ⟨3200,1152,2379,77976886703,1042916973459⟩ Kq
theorem npe1:High 8 6 54600000000000000 2268783:=by
 refine⟨by decide,by decide+kernel,[⟨8695,5379,8810,182,2270467,341655552740764⟩,⟨8388,5199,8443,171,2277257,297344822455997⟩,⟨3701,2296,3698,73,2287069,11307738421510⟩,⟨8238,5140,8267,164,2316376,282549736422903⟩,⟨8112,5159,8217,164,2371647,279761958510321⟩,⟨8216,5420,8468,171,2430744,324572428179289⟩,⟨8063,5445,6835,60,2496130,318984204722876⟩],?_⟩
 decide+kernel
theorem ndq5(ha:AboveTwo):Bound18 8 6 54600:=
 certify6 ha Dp npe1 Dp ⟨3200,1280,2379,103321830367,1215395129130⟩ Kq
end Aster71.Contact.DiscDone18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.DiscDone18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Harvest
open scoped Classical Pointwise
theorem aboveTwo:AboveTwo:=by
 intro k _ _ ρ fam μ H hH hu hmin hm
 have hu':6=6∨6=7:=Or.inl rfl
 by_cases hh:∀x∈H.support,ord x=6→5≤size (pos x)
 · obtain⟨t,_,ht,_,_,h₅⟩:=nbn5 hu' hu hH (grid_inj ρ)
    IRSProfile.card_index hm 132145 hh
   exact Or.inr ⟨t,ht,h₅⟩
 push Not at hh
 obtain⟨x,hx,hw,hz⟩:=hh
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 have hν:ν.degree=size (pos x):=by simp[ν,Harvest.pos_degree,size,pos]
 have hw':ord ν=6:=by simpa[ν,ord_eq] using hw
 refine Or.inl ⟨ν,hf,(hmin x hx hw).trans hν.ge,hν.le.trans (by omega),?_⟩
 intro i
 exact nbn3 hu' (Finsupp.erase_same ..) hw' hu (fiber_coeff H ν) hf (hm i) hmin
theorem nc7I:Bound18 4 6 54600:=ndq1 aboveTwo
theorem nc7K:Bound18 5 6 54600:=ndq2 aboveTwo
theorem nc7M:Bound18 6 6 54600:=ndq3 aboveTwo
theorem nc7P:Bound18 7 6 54600:=ndq4 aboveTwo
theorem nc7S:Bound18 8 6 54600:=ndq5 aboveTwo
end Aster71.Contact.DiscDone18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.Stone18
open Contact
def prices:List (ℕ×ℕ×ℕ):=[(4,6,54600),(5,6,54600),(6,6,54600),(7,6,54600),(8,6,54600)]
theorem settled:Settled18 prices:=
 naa1 DiscDone18.nc7I (
  naa1 DiscDone18.nc7K (
  naa1 DiscDone18.nc7M (
  naa1 DiscDone18.nc7P (
  naa1 DiscDone18.nc7S (nae2)))))
end Aster71.Swell.Stone18
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
 {D d a b n c u t v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
def CenterRate(D d a b w c u t v z:ℕ):Prop:=
 0<z∧u*(d+(d-1))+t*d≤z*w ∧
 u*(D*d*(d-1))+t*(d*D)+262144*v≤z*(c*d) ∧
 ∀x∈range (d+1), ∀y∈range (d+1),x≤y→y≤2*x →
  z*(a*x+b*y)≤u*(x*(x-1)+(y-x)^2)+t*(if y=d then x else 0)+v
instance (D d a b w c u t v z:ℕ):Decidable (CenterRate D d a b w c u t v z):=by
 unfold CenterRate
 infer_instance
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
include K in
theorem center_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:Irreducible P)(hd':2≤P.natDegree)(hu:P.natDegree<2130706433)
  (hr:CenterRate D P.natDegree a b w c u t v z)(msg:ι→k):
  dues pin msg a b P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 have hd:0<P.natDegree:=by omega
 let d:=P.natDegree
 have ht:=energy_bound K hi hp hd hu D msg
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (height_floor hp.ne_zero D)
 have hh:(∑i,energy (pin i) (msg i) P)≤D*d*(d-1)+(d+(d-1))*e:=by
  rw[he] at ht
  change _≤D*P.natDegree*(P.natDegree-1)+(P.natDegree+(P.natDegree-1))*e
  rw[mul_add] at ht
  have heq:(P.natDegree+(P.natDegree-1))*(D*P.natDegree)=
    D*(P.natDegree*P.natDegree)+D*P.natDegree*(P.natDegree-1):=by ring
  rw[heq] at ht
  omega
 obtain⟨hz,h₁,h₂,h₃⟩:=hr
 have cell (i:ι):
   z*(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P) ≤
   u*energy (pin i) (msg i) P+t*centerLoad (pin i) (msg i) P+v:=by
  have hs:=level_shape hp.ne_zero (pin i) (msg i)
  have hy:=level_cap hp hd (pin i) (msg i)
  exact h₃ _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hs.1 hs.2
 have budget:=sum_le_sum (s:=univ) (fun i _=>cell i)
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at budget
 have hl:dues pin msg a b P≤w*e+c*d:=by
  apply le_of_mul_le_mul_left _ hz
  have hv:=Nat.mul_le_mul_left u hh
  rw[mul_add,←mul_assoc u (d+(d-1))] at hv
  have hh':=Nat.mul_le_mul_left t (center_bound K hi hp hd' hu he msg)
  rw[mul_add,mul_add,←mul_assoc t P.natDegree e] at hh'
  have hc':=Nat.mul_le_mul_right e h₁
  rw[add_mul] at hc'
  rw[mul_add,←mul_assoc z w]
  unfold dues d at *
  omega
 rw[he,mul_add]
 unfold d at hl
 omega
structure CenterProfile(D n a b w c:ℕ):Prop where
 char:n<2130706433
 constant:a+2*b≤w
 rate:∀d,2≤d→d≤n→ ∃u t v z,CenterRate D d a b w c u t v z
include K in
theorem center_aggregate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:CenterProfile D n a b w c)(hp:P≠0)(hdeg:P.natDegree≤n)
  (hl:LineCap pin msg D a b w c P):
  dues pin msg a b P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit G hu=>
  rw[natDegree_eq_zero_of_isUnit hu,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
  exact dues_scalar hi hp (natDegree_eq_zero_of_isUnit hu) h.constant D msg
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hdeg ⊢
  have hgp:dues pin msg a b G+w*(D*G.natDegree)≤w*height D G+c*G.natDegree:=by
   by_cases h₀:G.natDegree=0
   · rw[h₀,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
     exact dues_scalar hi hG.ne_zero h₀ h.constant D msg
   by_cases h₁:G.natDegree=1
   · rw[h₁,mul_one,mul_one]
     exact hl G (dvd_mul_right ..) hG h₁
   obtain⟨u,t,v,z,hr⟩:=h.rate G.natDegree (by omega) (by omega)
   exact center_rate K hi hc hG (by omega) (lt_of_le_of_lt (by omega) h.char) hr msg
  have ht:=ih hP (by omega) (fun Q hq=>hl Q (dvd_mul_of_dvd_right hq _))
  have hh:=Nat.mul_le_mul_left w (height_mul hG.ne_zero hP D)
  rw[mul_add] at hh
  rw[mul_add D,mul_add w,mul_add c]
  have:=dues_mul hG.ne_zero hP pin msg a b
  omega
open Aster71.Contact Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
variable{ν:Shape}{H:Form k}{μ:ι→ℕ}
include K in
theorem center_total_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:CenterProfile D n a b w c)(hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hl:LineCap pin msg D a b w c (fiber H ν))(hbc:w*D≤c)
  (hr:LocalLaw pin msg μ H ν u):
  (a+b)*(∑i,μ i)+b*((u+2)/3)*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b)*ν.degree*262144+c*(H.totalDegree-ν.degree):=by
 let P:=fiber H ν
 have hs (i:ι):(a+b)*μ i+b*((u+2)/3) ≤
   (a+b)*ν.degree+(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P):=by
  have h₁:=Nat.mul_le_mul_left a (hr i).1
  have h₂:=Nat.mul_le_mul_left b (hr i).2
  rw[mul_add] at h₁
  rw[mul_add,mul_add] at h₂
  rw[add_mul,add_mul]
  unfold P
  omega
 have hj:=sum_le_sum (s:=univ) fun i _=>hs i
 rw[sum_add_distrib,sum_const,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,
   smul_eq_mul,←mul_sum,mul_comm 262144,mul_comm 262144] at hj
 have hdeg:=fiber_degree hf
 have hag:=center_aggregate K hi hc h hf (by omega) hl
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hdeg
 have hfib:=Nat.mul_le_mul_left w (fiber_height hf D)
 rw[mul_add] at hfib
 have hb:=Nat.mul_le_mul_right e hbc
 have htot:H.totalDegree-ν.degree=(fiber H ν).natDegree+e:=by omega
 have hmul:w*(D*H.totalDegree)=w*(D*(fiber H ν).natDegree)+w*(D*ν.degree)+w*D*e:=by
  rw[he];ring
 rw[htot,hmul,mul_add c]
 unfold dues at hag
 unfold P at hj
 omega
end Aster71.Disc18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.DiscDone18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 DiscMark18 Aster71.Biv
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F H:Form k}{b u j q c:ℕ}
 {ν:Shape}{μ:I→ℕ}
theorem funded{x:Row}{L h S U:ℕ}
  (hw:x.w≤x.a)(hw':x.w-u≤x.a-b)
  (h₁:132145*x.a≤x.budget h)
  (h₂:132145*(x.a-b)+L≤x.budget h)
  (hx:262144*x.base+x.slope*S+132145*degFast x.a x.w+
   x.budget h*massFast (x.a-b) (x.w-u)<x.budget h*massFast x.a x.w +
   132145*degFast (x.a-b) (x.w-u)+x.gain*U+L*massFast (x.a-b) (x.w-u)):
  x.financed b u h L S U:=by
 have ha:=linear_exact h₁ x.w
 have hb:=linear_exact (a:=x.a-b) (n:=x.budget h-L) (d:=132145)
  (by omega) (x.w-u)
 rw[mass_fast hw,deg_fast hw] at ha
 rw[mass_fast hw',deg_fast hw'] at hb
 have hc:=congrArg (fun y=>y+L*massFast (x.a-b) (x.w-u)) hb
 rw[←Nat.add_mul,Nat.sub_add_cancel (by omega:L≤x.budget h)] at hc
 unfold Row.financed
 omega
end Aster71.Contact.DiscDone18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.DiscDone18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 DiscMark18 Aster71.Biv
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F H:Form k}{b u j q c:ℕ}
 {ν:Shape}{μ:I→ℕ}
theorem full9:CenterProfile 132145 7 1 1 3 426000:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨50,0,100,50,by decide+kernel⟩
 · exact⟨10,20,180,50,by decide+kernel⟩
 · exact⟨250,200,3600,850,by decide+kernel⟩
 · exact⟨50,0,700,150,by decide+kernel⟩
 · exact⟨150,50,3900,650,by decide+kernel⟩
 · exact⟨150,0,4200,650,by decide+kernel⟩
def mark9:DiscMark18.Row:=
 ⟨12000,4680,11010,2280,480231071665334,18672714522345,261505147971166⟩
theorem billed9:mark9.test 9 6 (unit18*54600) 1=true:=by decide+kernel
theorem treasury9{h L S U:ℕ}(h₀:1189305≤L)(h₁:L≤2316417)
  (hd:132145≤h)(hu:U≤262144)(hm:3*h+426000<2*U+3*132145)
  (hs:2*S+4092203≤3*L+4072492):
  mark9.financed 9 6 h L S U:=by
 apply funded (by decide) (by decide)
 · simp only[mark9,Row.budget];omega
 · simp only[mark9,Row.budget];omega
 · simp only[mark9,Row.budget]
   rw[show 12000-9=(11991:ℕ) by decide,show 4680-6=(4674:ℕ) by decide]
   rw[show massFast 12000 4680=28125814335751 by decide+kernel,
     show massFast 11991 4674=28000090182870 by decide+kernel,
     show degFast 12000 4680=198106227933212665 by decide+kernel,
     show degFast 11991 4674=197057744255370115 by decide+kernel]
   omega
end Aster71.Contact.DiscDone18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.DiscDone18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 DiscMark18 Aster71.Biv
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F H:Form k}{b u j q c:ℕ}
 {ν:Shape}{μ:I→ℕ}
open Scalar7109.Discs
theorem Center_weaken{D n a b w c c':ℕ}(h:CenterProfile D n a b w c)(hcc:c≤c'):
  CenterProfile D n a b w c':=by
 refine⟨h.char,h.constant,?_⟩
 intro d hd hn
 obtain⟨u,t,v,z,hz,h₁,h₂,h₃⟩:=h.rate d hd hn
 exact⟨u,t,v,z,hz,h₁,h₂.trans (Nat.mul_le_mul_left z (Nat.mul_le_mul_right _ hcc)),h₃⟩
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
def bar9a:AffineBar:=⟨2,4092203,3,4030576⟩
def bar9b:AffineBar:=⟨30,63339468,44,63856380⟩
def alt9(ρ:K →+* k)(fam:Family)(L S:ℕ):Prop:=
 bar9a.Pays L S∨bar9b.Pays L S ∨
  ∃P:Scalar7109.Discs.Biv k,Irreducible P∧P.natDegree=1 ∧
   mark9.financed 9 6 (height 132145 P) L S (∑i,agree (grid ρ) (word ρ fam) P i)
theorem agree_total_le{ι:Type} [Fintype ι]{P:Scalar7109.Discs.Biv k}
  (hc:Fintype.card ι=262144)(hp:Irreducible P)(hd:P.natDegree=1)
  (pin msg:ι→k):(∑i,agree pin msg P i)≤262144:=by
 refine(sum_le_sum (s:=univ) (fun i _=>agree_le hp hd pin msg i)).trans ?_
 rw[sum_const,card_univ,hc,smul_eq_mul,mul_one]
include E in
theorem nine_core(hd:H.totalDegree=9)(hν:ν.degree=2)(hf:fiber H ν≠0)
  (hv:LocalLaw (grid ρ) (word ρ fam) μ H ν 6)
  (hc:426000≤c)(he:LineCap (grid ρ) (word ρ fam) 132145 1 1 3 c (fiber H ν)):
  2*(∑i,μ i)+4092203≤3*altitude 132145 H+1048576+c*7:=by
 have hb:=center_total_rate E (grid_inj ρ) IRSProfile.card_index (Center_weaken full9 hc)
  hf (by omega) he (by omega) hv
 change (1+1)*(∑i,μ i)+1*2*262144+3*(132145*H.totalDegree)≤
  3*altitude 132145 H+(1+1)*ν.degree*262144+c*(H.totalDegree-ν.degree) at hb
 rw[hd,hν,add_assoc] at hb
 exact hb
include E in
theorem nine_lower(hdata:AffineData (grid ρ) (word ρ fam) 132145 178295)
  (hd:H.totalDegree=9)(hν:ν.degree=2)(hf:fiber H ν≠0)
  (hv:LocalLaw (grid ρ) (word ρ fam) μ H ν 6)
  (lo:1189305≤altitude 132145 H)(hl:altitude 132145 H≤2316417):
  alt9 ρ fam (altitude 132145 H) (∑i,μ i):=by
 by_cases h:LineCap (grid ρ) (word ρ fam) 132145 1 1 3 426000 (fiber H ν)
 · left
   have hpay:=nine_core (E:=E) hd hν hf hv (c:=426000) le_rfl h
   rw[add_assoc (3*altitude 132145 H)] at hpay
   exact hpay
 obtain⟨P,hp,h₁,he⟩:=marked_fail h
 refine Or.inr (Or.inr ⟨P,hp,h₁,treasury9 lo hl ?_ ?_ he ?_⟩)
 · have:=height_floor hp.ne_zero 132145
   simpa only[h₁,mul_one] using this
 · exact agree_total_le IRSProfile.card_index hp h₁ _ _
 · have hh:=nine_core (E:=E) hd hν hf hv (by decide:426000≤431988)
    (hdata.lineCap (grid_inj ρ) IRSProfile.card_index (by decide) (by decide) _)
   rw[add_assoc (3*altitude 132145 H)] at hh
   exact hh
include E in
theorem nine_alt(hdata:AffineData (grid ρ) (word ρ fam) 132145 178295)
  (hH:H≠0)(hu:Raw.index H=6)(hd:H.totalDegree=9)
  (hl:altitude 132145 H≤2316417)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)):
  alt9 ρ fam (altitude 132145 H) (∑i,μ i):=by
 have lo:1189305≤altitude 132145 H:=by
  have:=altitude_degree 132145 hH
  omega
 by_cases hmin:∀x∈H.support,ord x=6→3≤Harvest.size (Harvest.pos x)
 · right;left
   simp only[bar9b,AffineBar.Pays]
   rcases aboveTwo hH hu hmin hm with ⟨ν,hf,h₁,h₂,hv⟩ | ⟨t,ht,hs⟩
   · have ha:=total_rate E (grid_inj ρ) IRSProfile.card_index profile6 hf (by omega)
      (hdata.lineCap (grid_inj ρ) IRSProfile.card_index (by decide) (by decide) _) (by decide) hv
     change (16+14)*(∑i,μ i)+14*3*262144+44*(132145*H.totalDegree)
      ≤ 44*altitude 132145 H+(16+14)*ν.degree*262144+6479820*(H.totalDegree-ν.degree) at ha
     omega
   · omega
 push Not at hmin
 obtain⟨x,hx,hw,hz⟩:=hmin
 let ν:=x.erase 0
 have hf:fiber H ν≠0:=erase_ne hx
 rw[ord_eq] at hw
 simp only[Harvest.size,Harvest.pos] at hz
 have hν:ν.degree=2:=by simp[ν,deg_eq];omega
 have hw':ord ν=6:=by simpa[ν,ord_eq] using hw
 have hv:=localLaw_of_precision (Or.inl rfl) (show ν 0=0 from Finsupp.erase_same) hw' hu hf hm
 exact nine_lower (E:=E) hdata hd hν hf hv lo hl
open Swell.Reach18
theorem npe9:High 9 6 54600000000000000 2316417:=by
 refine⟨by decide,by decide+kernel,[⟨7428,4566,7442,146,2318521,182117581697235⟩,⟨6768,4093,6771,132,2329046,121532811158267⟩,⟨4782,2938,4804,94,2353485,31430178415783⟩,⟨7252,4490,7335,144,2398516,170712854578166⟩,⟨7071,4484,7241,143,2471918,165033712647890⟩,⟨6898,4529,7100,136,2555983,165246829329702⟩,⟨4454,2931,4187,60,2674425,29134201928384⟩],?_⟩
 decide+kernel
theorem paid9a:MeanRow.check 9 6 (unit18*54600+1) 1189305 2316417 bar9a
  ⟨3200,1472,2379,148838090617,1485220896577⟩=true:=by decide+kernel
theorem paid9b:MeanRow.check 9 6 (unit18*54600+1) 1189305 2316417 bar9b
  ⟨3200,1216,2379,89841239843,1131492652301⟩=true:=by decide+kernel
theorem nc7U:Bound18 9 6 54600:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g pkt r hb hu
 have hl:Reach18.High H.totalDegree (Raw.index H) (unit18*54600) 2316417:=by
  rw[hb,hu];exact npe9
 obtain⟨s,hs⟩:=hl.high
 have ht:=Nat.le_of_lt_succ (High18.upper r.toAtom r.full g
  (pkt.widebox r.toAtom) pkt.fits r.large hl.tall hs)
 have he:altitude 132145 H≤(H.totalDegree+Raw.index H)*178295:=by omega
 have lo:1189305≤altitude 132145 H:=by
  have:=altitude_degree 132145 r.prime.ne_zero
  omega
 choose μ hm using fun i=>precision_exists r.toAtom (grid ρ i) (word ρ fam i)
 have hh:=nine_alt (E:=E) (fits_data ρ pkt.fits) r.prime.ne_zero hu hb ht hm
 rcases hh with h|h|⟨P,hp,hd,hcut⟩
 · have hx:=paid9a
   rw[←hb,←hu] at hx
   have hz:=quote_weight r.toAtom r.full g (pkt.widebox r.toAtom) pkt.fits he hm hx lo ht h
   exact(not_lt_of_ge (Nat.cast_le.mpr r.large:((unit18*54600+1:ℕ):ℚ)≤_)) hz
 · have hx:=paid9b
   rw[←hb,←hu] at hx
   have hz:=quote_weight r.toAtom r.full g (pkt.widebox r.toAtom) pkt.fits he hm hx lo ht h
   exact(not_lt_of_ge (Nat.cast_le.mpr r.large:((unit18*54600+1:ℕ):ℚ)≤_)) hz
 · have hx:=billed9
   rw[←hb,←hu] at hx hcut
   have hz:=mark9.linear r.toAtom r.full g pkt.fits hm hp hd (by decide) hx hcut
   exact r.large.not_ge hz
end Aster71.Contact.DiscDone18
end
end
