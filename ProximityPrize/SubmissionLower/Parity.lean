import ProximityPrize.SubmissionLower.SevenFlow0
import ProximityPrize.SubmissionLower.Slateord9_25
import ProximityPrize.SubmissionLower.Arc025
import ProximityPrize.SubmissionLower.Linear789
set_option Elab.async false
set_option linter.all false
section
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
   · exact force7_222 _ _ hu.le hz hh
   · exact force7_0222 _ _ hu.le hz hh
   · exact force7_00222 _ _ hu.le hz hh
   · exact force7_000222 _ _ hu.le hz hh
   · exact force7_0000222 _ _ hu.le hz hh
   · exact force7_00000222 _ _ hu.le hz hh
   · exact force7_000000222 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force7_123 _ _ hu.le hz hh
   · exact force7_0123 _ _ hu.le hz hh
   · exact force7_00123 _ _ hu.le hz hh
   · exact force7_000123 _ _ hu.le hz hh
   · exact force7_0000123 _ _ hu.le hz hh
   · exact force7_00000123 _ _ hu.le hz hh
   · exact force7_000000123 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact force7_1122 _ _ hu.le hz hh
   · exact force7_01122 _ _ hu.le hz hh
   · exact force7_001122 _ _ hu.le hz hh
   · exact force7_0001122 _ _ hu.le hz hh
   · exact force7_00001122 _ _ hu.le hz hh
   · exact force7_000001122 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact force7_1113 _ _ hu.le hz hh
   · exact force7_01113 _ _ hu.le hz hh
   · exact force7_001113 _ _ hu.le hz hh
   · exact force7_0001113 _ _ hu.le hz hh
   · exact force7_00001113 _ _ hu.le hz hh
   · exact force7_000001113 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact force7_11112 _ _ hu.le hz hh
   · exact force7_011112 _ _ hu.le hz hh
   · exact force7_0011112 _ _ hu.le hz hh
   · exact force7_00011112 _ _ hu.le hz hh
   · exact force7_000011112 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤3:=by omega
   interval_cases x 0
   · exact force7_111111 _ _ hu.le hz hh
   · exact force7_0111111 _ _ hu.le hz hh
   · exact force7_00111111 _ _ hu.le hz hh
   · exact force7_000111111 _ _ hu.le hz hh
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
   · exact force8_0222 _ _ hu.le hz hh
   · exact force8_00222 _ _ hu.le hz hh
   · exact force8_000222 _ _ hu.le hz hh
   · exact force8_0000222 _ _ hu.le hz hh
   · exact force8_00000222 _ _ hu.le hz hh
   · exact force8_000000222 _ _ hu.le hz hh
   · exact force8_0000000222 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force8_123 _ _ hu.le hz hh
   · exact force8_0123 _ _ hu.le hz hh
   · exact force8_00123 _ _ hu.le hz hh
   · exact force8_000123 _ _ hu.le hz hh
   · exact force8_0000123 _ _ hu.le hz hh
   · exact force8_00000123 _ _ hu.le hz hh
   · exact force8_000000123 _ _ hu.le hz hh
   · exact force8_0000000123 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force8_1122 _ _ hu.le hz hh
   · exact force8_01122 _ _ hu.le hz hh
   · exact force8_001122 _ _ hu.le hz hh
   · exact force8_0001122 _ _ hu.le hz hh
   · exact force8_00001122 _ _ hu.le hz hh
   · exact force8_000001122 _ _ hu.le hz hh
   · exact force8_0000001122 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force8_1113 _ _ hu.le hz hh
   · exact force8_01113 _ _ hu.le hz hh
   · exact force8_001113 _ _ hu.le hz hh
   · exact force8_0001113 _ _ hu.le hz hh
   · exact force8_00001113 _ _ hu.le hz hh
   · exact force8_000001113 _ _ hu.le hz hh
   · exact force8_0000001113 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact force8_11112 _ _ hu.le hz hh
   · exact force8_011112 _ _ hu.le hz hh
   · exact force8_0011112 _ _ hu.le hz hh
   · exact force8_00011112 _ _ hu.le hz hh
   · exact force8_000011112 _ _ hu.le hz hh
   · exact force8_0000011112 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact force8_111111 _ _ hu.le hz hh
   · exact force8_0111111 _ _ hu.le hz hh
   · exact force8_00111111 _ _ hu.le hz hh
   · exact force8_000111111 _ _ hu.le hz hh
   · exact force8_0000111111 _ _ hu.le hz hh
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
   · exact force9_222 _ _ hu.le hz hh
   · exact force9_0222 _ _ hu.le hz hh
   · exact force9_00222 _ _ hu.le hz hh
   · exact force9_000222 _ _ hu.le hz hh
   · exact force9_0000222 _ _ hu.le hz hh
   · exact force9_00000222 _ _ hu.le hz hh
   · exact force9_000000222 _ _ hu.le hz hh
   · exact force9_0000000222 _ _ hu.le hz hh
   · exact force9_00000000222 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact force9_123 _ _ hu.le hz hh
   · exact force9_0123 _ _ hu.le hz hh
   · exact force9_00123 _ _ hu.le hz hh
   · exact force9_000123 _ _ hu.le hz hh
   · exact force9_0000123 _ _ hu.le hz hh
   · exact force9_00000123 _ _ hu.le hz hh
   · exact force9_000000123 _ _ hu.le hz hh
   · exact force9_0000000123 _ _ hu.le hz hh
   · exact force9_00000000123 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force9_1122 _ _ hu.le hz hh
   · exact force9_01122 _ _ hu.le hz hh
   · exact force9_001122 _ _ hu.le hz hh
   · exact force9_0001122 _ _ hu.le hz hh
   · exact force9_00001122 _ _ hu.le hz hh
   · exact force9_000001122 _ _ hu.le hz hh
   · exact force9_0000001122 _ _ hu.le hz hh
   · exact force9_00000001122 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force9_1113 _ _ hu.le hz hh
   · exact force9_01113 _ _ hu.le hz hh
   · exact force9_001113 _ _ hu.le hz hh
   · exact force9_0001113 _ _ hu.le hz hh
   · exact force9_00001113 _ _ hu.le hz hh
   · exact force9_000001113 _ _ hu.le hz hh
   · exact force9_0000001113 _ _ hu.le hz hh
   · exact force9_00000001113 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force9_11112 _ _ hu.le hz hh
   · exact force9_011112 _ _ hu.le hz hh
   · exact force9_0011112 _ _ hu.le hz hh
   · exact force9_00011112 _ _ hu.le hz hh
   · exact force9_000011112 _ _ hu.le hz hh
   · exact force9_0000011112 _ _ hu.le hz hh
   · exact force9_00000011112 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact force9_111111 _ _ hu.le hz hh
   · exact force9_0111111 _ _ hu.le hz hh
   · exact force9_00111111 _ _ hu.le hz hh
   · exact force9_000111111 _ _ hu.le hz hh
   · exact force9_0000111111 _ _ hu.le hz hh
   · exact force9_00000111111 _ _ hu.le hz hh
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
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
   · exact force8_0222 _ _ hu.le hz hh
   · exact force8_00222 _ _ hu.le hz hh
   · exact force8_000222 _ _ hu.le hz hh
   · exact force8_0000222 _ _ hu.le hz hh
   · exact force8_00000222 _ _ hu.le hz hh
   · exact force8_000000222 _ _ hu.le hz hh
   · exact force8_0000000222 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force8_123 _ _ hu.le hz hh
   · exact force8_0123 _ _ hu.le hz hh
   · exact force8_00123 _ _ hu.le hz hh
   · exact force8_000123 _ _ hu.le hz hh
   · exact force8_0000123 _ _ hu.le hz hh
   · exact force8_00000123 _ _ hu.le hz hh
   · exact force8_000000123 _ _ hu.le hz hh
   · exact force8_0000000123 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force8_1122 _ _ hu.le hz hh
   · exact force8_01122 _ _ hu.le hz hh
   · exact force8_001122 _ _ hu.le hz hh
   · exact force8_0001122 _ _ hu.le hz hh
   · exact force8_00001122 _ _ hu.le hz hh
   · exact force8_000001122 _ _ hu.le hz hh
   · exact force8_0000001122 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force8_1113 _ _ hu.le hz hh
   · exact force8_01113 _ _ hu.le hz hh
   · exact force8_001113 _ _ hu.le hz hh
   · exact force8_0001113 _ _ hu.le hz hh
   · exact force8_00001113 _ _ hu.le hz hh
   · exact force8_000001113 _ _ hu.le hz hh
   · exact force8_0000001113 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact force8_11112 _ _ hu.le hz hh
   · exact force8_011112 _ _ hu.le hz hh
   · exact force8_0011112 _ _ hu.le hz hh
   · exact force8_00011112 _ _ hu.le hz hh
   · exact force8_000011112 _ _ hu.le hz hh
   · exact force8_0000011112 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤4:=by omega
   interval_cases x 0
   · exact force8_111111 _ _ hu.le hz hh
   · exact force8_0111111 _ _ hu.le hz hh
   · exact force8_00111111 _ _ hu.le hz hh
   · exact force8_000111111 _ _ hu.le hz hh
   · exact force8_0000111111 _ _ hu.le hz hh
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
   · exact force9_222 _ _ hu.le hz hh
   · exact force9_0222 _ _ hu.le hz hh
   · exact force9_00222 _ _ hu.le hz hh
   · exact force9_000222 _ _ hu.le hz hh
   · exact force9_0000222 _ _ hu.le hz hh
   · exact force9_00000222 _ _ hu.le hz hh
   · exact force9_000000222 _ _ hu.le hz hh
   · exact force9_0000000222 _ _ hu.le hz hh
   · exact force9_00000000222 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤8:=by omega
   interval_cases x 0
   · exact force9_123 _ _ hu.le hz hh
   · exact force9_0123 _ _ hu.le hz hh
   · exact force9_00123 _ _ hu.le hz hh
   · exact force9_000123 _ _ hu.le hz hh
   · exact force9_0000123 _ _ hu.le hz hh
   · exact force9_00000123 _ _ hu.le hz hh
   · exact force9_000000123 _ _ hu.le hz hh
   · exact force9_0000000123 _ _ hu.le hz hh
   · exact force9_00000000123 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force9_1122 _ _ hu.le hz hh
   · exact force9_01122 _ _ hu.le hz hh
   · exact force9_001122 _ _ hu.le hz hh
   · exact force9_0001122 _ _ hu.le hz hh
   · exact force9_00001122 _ _ hu.le hz hh
   · exact force9_000001122 _ _ hu.le hz hh
   · exact force9_0000001122 _ _ hu.le hz hh
   · exact force9_00000001122 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤7:=by omega
   interval_cases x 0
   · exact force9_1113 _ _ hu.le hz hh
   · exact force9_01113 _ _ hu.le hz hh
   · exact force9_001113 _ _ hu.le hz hh
   · exact force9_0001113 _ _ hu.le hz hh
   · exact force9_00001113 _ _ hu.le hz hh
   · exact force9_000001113 _ _ hu.le hz hh
   · exact force9_0000001113 _ _ hu.le hz hh
   · exact force9_00000001113 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤6:=by omega
   interval_cases x 0
   · exact force9_11112 _ _ hu.le hz hh
   · exact force9_011112 _ _ hu.le hz hh
   · exact force9_0011112 _ _ hu.le hz hh
   · exact force9_00011112 _ _ hu.le hz hh
   · exact force9_000011112 _ _ hu.le hz hh
   · exact force9_0000011112 _ _ hu.le hz hh
   · exact force9_00000011112 _ _ hu.le hz hh
 · rw[a,b,c] at hn ⊢
   have hv:x 0≤5:=by omega
   interval_cases x 0
   · exact force9_111111 _ _ hu.le hz hh
   · exact force9_0111111 _ _ hu.le hz hh
   · exact force9_00111111 _ _ hu.le hz hh
   · exact force9_000111111 _ _ hu.le hz hh
   · exact force9_0000111111 _ _ hu.le hz hh
   · exact force9_00000111111 _ _ hu.le hz hh
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
