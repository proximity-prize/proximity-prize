import ProximityPrize.SubmissionLower.OddSamples107
import ProximityPrize.SubmissionLower.SevenFlow0
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
theorem cut_flat7(hu:ord x=7)(hm:∀y∈H.support,ord y=7→y.degree≤x.degree)
  (hi:Raw.index H=7):topSlope (cut x H)≤0:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:ord (y+x)≤7:=(Finset.le_sup (f:=fun z:Shape=>ord z) h).trans hi.le
 have he:ord (y+x)=7:=by
  rw[ord_eq] at hu hl ⊢
  simp only[Finsupp.add_apply] at hl ⊢
  omega
 have hd:=hm _ h he
 rw[map_add Finsupp.degree,deg_eq] at hd
 rw[slope_eq,deg_eq]
 omega

theorem cut_ne7(hx:x∈H.support)(hd:x.degree≤17):cut x H≠0:=by
 have hu:x=(0:Shape)+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1) +
   Finsupp.single 2 (x 2)+Finsupp.single 3 (x 3):=by ext i;fin_cases i<;>simp
 have hn:=mem_support_iff.mp hx
 rw[hu] at hn
 rw[deg_eq] at hd
 have he:=nonzero_after 0 (by simp;omega) (nonzero_after 1 (by simp;omega)
  (nonzero_after 2 (by simp;omega) (nonzero_after 3 (by simp;omega) hn)))
 intro h
 unfold cut at h
 rw[h] at he
 exact he rfl

variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{A:ℕ}

theorem sevenBound(g:Odd.Samples pin msg (131071+h) A)
  (hu:Raw.index H=7)(hb:4≤b)(hh:1≤h)(ht:H.totalDegree≤b)
  (ht':b≤17)(hx:∀x∈H.support,ord x=7→4≤x.degree)
  (hv:∀x∈H.support,ord x=7→(∀y∈H.support,ord y=7→y.degree≤x.degree) →
   ∀i,lineX (pin i)^((min b (μ i)+5-x.degree)/2)∣tube (pin i) (msg i) (cut x H)):
  (4*262144-2116*(b-4))+2*132130*b ≤
   (∑i,(b-μ i))+2*altitude (131071+h) H+34*(1059-h):=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx₀,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=7).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx₀,he.symm.trans hu⟩⟩
 obtain⟨v,hv₀,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv₀,hq⟩:=mem_filter.mp hv₀
 have hm:∀y∈H.support,ord y=7→y.degree≤v.degree:=
  fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)
 have hn:=cut_ne7 hv₀ ((le_totalDegree hv₀).trans (ht.trans ht'))
 have hcost:=cut_cost hn (131071+h)
 have hs:=cut_flat7 hq hm hu
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let val:=fun i=>(min b (μ i)+5-v.degree)/2
 have hr:=g.roots _ val (mem_support_iff.mp hy) (fun i=>
  line_coeff.mp (to_flat_dvd hs (hv v hv₀ hq hm i)) y)
 have hvv:262144*(b+4)≤(∑i,(b-μ i))+2*(∑i,val i)+262144*v.degree:=by
  have hg (u:ℕ):262144*u= ∑_i:ι,u:=by simp[g.size]
  rw[hg,hg v.degree,mul_sum, ←sum_add_distrib, ←sum_add_distrib]
  exact sum_le_sum fun i _=>by unfold val;omega
 have he:=Raw.ceiling (131071+h) _ y hy
 have hc:=Nat.mul_le_mul_right (h-1) (hx v hv₀ hq)
 simp only[Nat.mul_sub,Nat.mul_one] at hc
 rw[Nat.mul_add] at hcost
 omega

end LineEight
end Triple
end Aster71.Contact
end
