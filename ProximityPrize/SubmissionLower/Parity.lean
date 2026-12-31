import ProximityPrize.SubmissionLower.LowRows107
import ProximityPrize.SubmissionLower.Slateord9_25
import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.Linear789
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
section SlopeRows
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
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem budget7(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤9 →
   ∀i,lineX (pin i)^(min (μ i) 7-(7-(11-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1310710≤(∑i,(7-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:10≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(11-v.degree)/2
 let val:=fun i=>min (μ i) 7-(7-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(7-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
theorem budget8(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1441781≤(∑i,(8-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:11≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
theorem budget9(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤11 →
   ∀i,lineX (pin i)^(min (μ i) 9-(9-(13-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1572852≤(∑i,(9-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:12≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(13-v.degree)/2
 let val:=fun i=>min (μ i) 9-(9-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(9-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
section
set_option Elab.async false
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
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
set_option Elab.async false
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem reserve7(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d):
  1310710≤(∑i,(7-μ i))+altitude d H:=by
 apply budget7 hi hc hp hu ht hb hd
 intro x hx h₃ hn i
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact ndA2 _ _ hu.le hz hh
   · exact ndz6 _ _ hu.le hz hh
   · exact nb30 _ _ hu.le hz hh
   · exact ndy8 _ _ hu.le hz hh
   · exact nb3W _ _ hu.le hz hh
   · exact ndy1 _ _ hu.le hz hh
   · exact nb3S _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact ndA1 _ _ hu.le hz hh
   · exact ndz5 _ _ hu.le hz hh
   · exact nb3Z _ _ hu.le hz hh
   · exact ndy7 _ _ hu.le hz hh
   · exact nb3V _ _ hu.le hz hh
   · exact ndy0 _ _ hu.le hz hh
   · exact nb3R _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact ndA0 _ _ hu.le hz hh
   · exact nb32 _ _ hu.le hz hh
   · exact ndz2 _ _ hu.le hz hh
   · exact nb3Y _ _ hu.le hz hh
   · exact ndy4 _ _ hu.le hz hh
   · exact nb3U _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact ndz9 _ _ hu.le hz hh
   · exact nb31 _ _ hu.le hz hh
   · exact ndz1 _ _ hu.le hz hh
   · exact nb3X _ _ hu.le hz hh
   · exact ndy3 _ _ hu.le hz hh
   · exact nb3T _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact ndz8 _ _ hu.le hz hh
   · exact ndz4 _ _ hu.le hz hh
   · exact ndz0 _ _ hu.le hz hh
   · exact ndy6 _ _ hu.le hz hh
   · exact ndy2 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤3:=by omega
   interval_cases x 0
   · exact ndz7 _ _ hu.le hz hh
   · exact ndz3 _ _ hu.le hz hh
   · exact ndy9 _ _ hu.le hz hh
   · exact ndy5 _ _ hu.le hz hh
theorem reserve8(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d):
  1441781≤(∑i,(8-μ i))+altitude d H:=by
 apply budget8 hi hc hp hu ht hb hd
 intro x hx h₃ hn i
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force8_222 _ _ hu.le hz hh
   · exact nb4p _ _ hu.le hz hh
   · exact nb4j _ _ hu.le hz hh
   · exact force8_000222 _ _ hu.le hz hh
   · exact nb4b _ _ hu.le hz hh
   · exact force8_00000222 _ _ hu.le hz hh
   · exact nb34 _ _ hu.le hz hh
   · exact nbk3 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact nb4u _ _ hu.le hz hh
   · exact nb4o _ _ hu.le hz hh
   · exact nb4i _ _ hu.le hz hh
   · exact nbk9 _ _ hu.le hz hh
   · exact nb4a _ _ hu.le hz hh
   · exact nbk6 _ _ hu.le hz hh
   · exact nb33 _ _ hu.le hz hh
   · exact nbk2 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact nb4t _ _ hu.le hz hh
   · exact nb4n _ _ hu.le hz hh
   · exact nbl1 _ _ hu.le hz hh
   · exact nb4f _ _ hu.le hz hh
   · exact nbk8 _ _ hu.le hz hh
   · exact nb37 _ _ hu.le hz hh
   · exact nbk5 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact nb4s _ _ hu.le hz hh
   · exact nb4m _ _ hu.le hz hh
   · exact nbl0 _ _ hu.le hz hh
   · exact nb4e _ _ hu.le hz hh
   · exact nbk7 _ _ hu.le hz hh
   · exact nb36 _ _ hu.le hz hh
   · exact nbk4 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact nb4r _ _ hu.le hz hh
   · exact nb4l _ _ hu.le hz hh
   · exact nb4h _ _ hu.le hz hh
   · exact nb4d _ _ hu.le hz hh
   · exact nb39 _ _ hu.le hz hh
   · exact nb35 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact nb4q _ _ hu.le hz hh
   · exact nb4k _ _ hu.le hz hh
   · exact nb4g _ _ hu.le hz hh
   · exact nb4c _ _ hu.le hz hh
   · exact nb38 _ _ hu.le hz hh
theorem reserve9(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d):
  1572852≤(∑i,(9-μ i))+altitude d H:=by
 apply budget9 hi hc hp hu ht hb hd
 intro x hx h₃ hn i
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact nb45 _ _ hu.le hz hh
   · exact nb4Z _ _ hu.le hz hh
   · exact nb4T _ _ hu.le hz hh
   · exact nb4N _ _ hu.le hz hh
   · exact nbm1 _ _ hu.le hz hh
   · exact nb4D _ _ hu.le hz hh
   · exact nbl7 _ _ hu.le hz hh
   · exact nb4w _ _ hu.le hz hh
   · exact nbl3 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact nb44 _ _ hu.le hz hh
   · exact nb4Y _ _ hu.le hz hh
   · exact nb4S _ _ hu.le hz hh
   · exact nb4M _ _ hu.le hz hh
   · exact nbm0 _ _ hu.le hz hh
   · exact nb4C _ _ hu.le hz hh
   · exact nbl6 _ _ hu.le hz hh
   · exact nb4v _ _ hu.le hz hh
   · exact nbl2 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact nb43 _ _ hu.le hz hh
   · exact nb4X _ _ hu.le hz hh
   · exact nb4R _ _ hu.le hz hh
   · exact nb4L _ _ hu.le hz hh
   · exact nb4H _ _ hu.le hz hh
   · exact nbl9 _ _ hu.le hz hh
   · exact nb4z _ _ hu.le hz hh
   · exact nbl5 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact nb42 _ _ hu.le hz hh
   · exact nb4W _ _ hu.le hz hh
   · exact nb4Q _ _ hu.le hz hh
   · exact nb4K _ _ hu.le hz hh
   · exact nb4G _ _ hu.le hz hh
   · exact nbl8 _ _ hu.le hz hh
   · exact nb4y _ _ hu.le hz hh
   · exact nbl4 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact nb41 _ _ hu.le hz hh
   · exact nb4V _ _ hu.le hz hh
   · exact nb4P _ _ hu.le hz hh
   · exact nb4J _ _ hu.le hz hh
   · exact nb4F _ _ hu.le hz hh
   · exact nb4B _ _ hu.le hz hh
   · exact nb4x _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact nb40 _ _ hu.le hz hh
   · exact nb4U _ _ hu.le hz hh
   · exact nb4O _ _ hu.le hz hh
   · exact nb4I _ _ hu.le hz hh
   · exact nb4E _ _ hu.le hz hh
   · exact nb4A _ _ hu.le hz hh
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
section
set_option Elab.async false
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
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
set_option Elab.async false
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def summit(H:Form k):=
 (H.support.filter fun x=>ord x=6).sup fun x=>x.degree
theorem plusBudget8(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=0)(hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1572852≤(∑i,(8-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at hpv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:11≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
theorem plusReserve8(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=0)(hd:131071≤d):
  1572852≤(∑i,(8-μ i))+altitude d H:=by
 apply plusBudget8 hi hc hp hu ht hb hpv hd
 intro x hx h₃ hn i
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force8_222 _ _ hu.le hz hh
   · exact nb4p _ _ hu.le hz hh
   · exact nb4j _ _ hu.le hz hh
   · exact force8_000222 _ _ hu.le hz hh
   · exact nb4b _ _ hu.le hz hh
   · exact force8_00000222 _ _ hu.le hz hh
   · exact nb34 _ _ hu.le hz hh
   · exact nbk3 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact nb4u _ _ hu.le hz hh
   · exact nb4o _ _ hu.le hz hh
   · exact nb4i _ _ hu.le hz hh
   · exact nbk9 _ _ hu.le hz hh
   · exact nb4a _ _ hu.le hz hh
   · exact nbk6 _ _ hu.le hz hh
   · exact nb33 _ _ hu.le hz hh
   · exact nbk2 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact nb4t _ _ hu.le hz hh
   · exact nb4n _ _ hu.le hz hh
   · exact nbl1 _ _ hu.le hz hh
   · exact nb4f _ _ hu.le hz hh
   · exact nbk8 _ _ hu.le hz hh
   · exact nb37 _ _ hu.le hz hh
   · exact nbk5 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact nb4s _ _ hu.le hz hh
   · exact nb4m _ _ hu.le hz hh
   · exact nbl0 _ _ hu.le hz hh
   · exact nb4e _ _ hu.le hz hh
   · exact nbk7 _ _ hu.le hz hh
   · exact nb36 _ _ hu.le hz hh
   · exact nbk4 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact nb4r _ _ hu.le hz hh
   · exact nb4l _ _ hu.le hz hh
   · exact nb4h _ _ hu.le hz hh
   · exact nb4d _ _ hu.le hz hh
   · exact nb39 _ _ hu.le hz hh
   · exact nb35 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact nb4q _ _ hu.le hz hh
   · exact nb4k _ _ hu.le hz hh
   · exact nb4g _ _ hu.le hz hh
   · exact nb4c _ _ hu.le hz hh
   · exact nb38 _ _ hu.le hz hh
theorem plusBudget9(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=1)(hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤11 →
   ∀i,lineX (pin i)^(min (μ i) 9-(9-(13-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1703923≤(∑i,(9-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hs₁:summit H=v.degree:=
  le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x:Shape=>x.degree) (mem_filter.mpr ⟨hv,hq⟩))
 rw[hs₁] at hpv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:12≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(13-v.degree)/2
 let val:=fun i=>min (μ i) 9-(9-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(9-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
theorem plusReserve9(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hpv:summit H%2=1)(hd:131071≤d):
  1703923≤(∑i,(9-μ i))+altitude d H:=by
 apply plusBudget9 hi hc hp hu ht hb hpv hd
 intro x hx h₃ hn i
 have hz:=two_zero ht
 have hh:=(hp i).divides
 rw[ord_eq] at hx
 rw[deg_eq] at hn ⊢
 unfold cut
 have cases:(x 1=0∧x 2=3∧x 3=0) ∨
   (x 1=1∧x 2=1∧x 3=1) ∨
   (x 1=2∧x 2=2∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1) ∨
   (x 1=4∧x 2=1∧x 3=0) ∨
   (x 1=6∧x 2=0∧x 3=0):=by omega
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact nb45 _ _ hu.le hz hh
   · exact nb4Z _ _ hu.le hz hh
   · exact nb4T _ _ hu.le hz hh
   · exact nb4N _ _ hu.le hz hh
   · exact nbm1 _ _ hu.le hz hh
   · exact nb4D _ _ hu.le hz hh
   · exact nbl7 _ _ hu.le hz hh
   · exact nb4w _ _ hu.le hz hh
   · exact nbl3 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact nb44 _ _ hu.le hz hh
   · exact nb4Y _ _ hu.le hz hh
   · exact nb4S _ _ hu.le hz hh
   · exact nb4M _ _ hu.le hz hh
   · exact nbm0 _ _ hu.le hz hh
   · exact nb4C _ _ hu.le hz hh
   · exact nbl6 _ _ hu.le hz hh
   · exact nb4v _ _ hu.le hz hh
   · exact nbl2 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact nb43 _ _ hu.le hz hh
   · exact nb4X _ _ hu.le hz hh
   · exact nb4R _ _ hu.le hz hh
   · exact nb4L _ _ hu.le hz hh
   · exact nb4H _ _ hu.le hz hh
   · exact nbl9 _ _ hu.le hz hh
   · exact nb4z _ _ hu.le hz hh
   · exact nbl5 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact nb42 _ _ hu.le hz hh
   · exact nb4W _ _ hu.le hz hh
   · exact nb4Q _ _ hu.le hz hh
   · exact nb4K _ _ hu.le hz hh
   · exact nb4G _ _ hu.le hz hh
   · exact nbl8 _ _ hu.le hz hh
   · exact nb4y _ _ hu.le hz hh
   · exact nbl4 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact nb41 _ _ hu.le hz hh
   · exact nb4V _ _ hu.le hz hh
   · exact nb4P _ _ hu.le hz hh
   · exact nb4J _ _ hu.le hz hh
   · exact nb4F _ _ hu.le hz hh
   · exact nb4B _ _ hu.le hz hh
   · exact nb4x _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact nb40 _ _ hu.le hz hh
   · exact nb4U _ _ hu.le hz hh
   · exact nb4O _ _ hu.le hz hh
   · exact nb4I _ _ hu.le hz hh
   · exact nb4E _ _ hu.le hz hh
   · exact nb4A _ _ hu.le hz hh
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
