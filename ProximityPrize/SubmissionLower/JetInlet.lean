import ProximityPrize.SubmissionLower.EntryScale
import ProximityPrize.SubmissionLower.Plain107
import ProximityPrize.SubmissionLower.SmoothSeven107
import ProximityPrize.SubmissionLower.CoupledSeed
import ProximityPrize.SubmissionLower.BevelRetries
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false


noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Koala73.Protocol Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{fam:Family}{y:K→ Coord→E}{R H:Form k}

structure MidPrimeCase(fam:Family) (y:K→ Coord→E) (R H:Form k):Prop
  extends PrimeCase fam y R H where
 raised:mid_cost (income H.totalDegree (Raw.index H))<(hits fam y H).card
 short:ShortEq k (toE H)
 graph16:H.totalDegree=16→Raw.index H=6 →
  Clipped.endWeight (toE H)≤1→pderiv 2 (pderiv 3 (toE H))=0 →
  177812000000000000<(hits fam y H).card

theorem MidPrimeCase.mid_high(h:MidPrimeCase fam y R H):
  mid_slice H.totalDegree (Raw.index H) (251+H.totalDegree) (109+Raw.index H) <
  ((hits fam y H).card:ℚ):=by
 have hs:=h.high
 have hi:=mid_budget_lt h.raised
 have hx:=Nat.cast_nonneg (α:=ℚ) (income H.totalDegree (Raw.index H))
 unfold Layers.mid_slice Layers.slice at *
 linarith only[hs,hi,hx]

end Aster71.Contact
end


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

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}

variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}

local notation "jets" => fieldJet E ρ fam

open Swell
theorem mid_regular_section(h:MidPrimeCase fam jets R H)(g:MidSetup fam jets)
  (hb:F∈box k a w w)(hn:¬ H∣F)
  (hz:∀z∈fam.labels,eval (state ((fam.g z).map ρ)) H=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0 →
   eval (state ((fam.g z).map ρ)) F=0):
  ((hits fam jets H).card:ℚ)≤Layers.mid_slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 have hf:toE F∈flat.frame E a w:=by
  rw[flat_mem,base_degree,base_index]
  exact full_box.mp hb
 have hH:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[flat_mem,base_degree,base_index]
  exact⟨le_rfl,le_rfl⟩
 have hd:=flat.mem_frame.mp hH
 have hp:pderiv 3 (toE H)∈flat.frame E H.totalDegree (Raw.index H):=
  flat.mem_frame.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
 refine(h.full.mid_intersection g
  (flat.frame_mul hf hp) ?_ ?_)
 · intro he
   rcases h.full.prime.dvd_or_dvd he with h₁|h₂
   · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
   exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
 intro z hz'
 obtain⟨hl,he⟩:=mem_filter.mp hz'
 rw[map_mul,mul_eq_zero,pderiv_map]
 exact or_iff_not_imp_right.mpr fun ht=>
  read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))

end Aster71.Contact
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}

structure MidMeans(ρ:K →+* k) (fam:Family) (E:Type) [Field E]
  [Algebra (Polynomial k) E](H:Form k)(f:Info):Prop where
 money:mid_cost (Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H))<(hits fam (fieldJet E ρ fam) H).card
 spare:f.gap=1→twoSpare14 ρ fam E H

theorem MidMeans.standard(hh:MidPrimeCase fam jets R H)(he:f.gap=0):
  MidMeans ρ fam E H f:=by
 refine⟨?_,by omega⟩
 simpa only[Info.lane,he,show(2:ℕ)≠0 by decide,Affine.lane,Affine.budget,
  if_neg (show(0:ℕ)≠2 by decide),show(31:ℕ)%2=1 by decide,if_true,
  show(30:ℕ)≤31 by decide] using hh.raised

end Aster71.Swell
end


namespace Aster71.Swell
open Tests Layers Census
variable{b:ℕ}

theorem mid_priceSpare14(hb:14≤b)(ht:b≤15):
  569750000000000*firstCost (↑(b-1:ℕ)) 5+mid_discard b 7 ≤
   ((mid_cost 250219999999999998:ℕ):ℚ):=by
 interval_cases b<;>decide+kernel

theorem mid_priceSeven14(hb:9≤b)(ht:b≤13):
  569750000000000*firstCost (↑(b-1:ℕ)) 5+mid_discard b 7 ≤
   (mid_cost (income b 7):ℚ):=by
 interval_cases b<;>decide+kernel

theorem mid_sixth_cost(hb:2≤b)(ht:b≤15):
  569750000000000*firstCost (↑(max 4 (b-1:ℕ))) 4+mid_discard b 6 ≤
   (mid_cost (income b 6):ℚ):=by
 interval_cases b<;>decide+kernel

theorem mid_priceSixteen:
  569750000000000*firstCost 15 4+mid_discard 16 6 ≤
   ((177812000000000000:ℕ):ℚ):=by decide+kernel
end Aster71.Swell

namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Tests Swell Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP E 2130706433][Infinite E]
 {fam:Family}{y:K→ Coord→E}{R H:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

theorem MidPrimeCase.close_sixteen(hh:MidPrimeCase fam y R H)
  (table:MidConcrete k fam y)
  (hi:Raw.index H=6)(hl:2≤H.totalDegree)(hr:H.totalDegree≤16)
  (ht:Clipped.endWeight (toE H)≤1)
  (hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 let m:=max 4 (H.totalDegree-1)
 have hf:=hh.full.mid_graph_countC_five table (hh.short)
  (show Raw.index H=4+2 from hi) (show m≤17 by unfold m;omega)
  (by decide) (by decide) ht hd (by unfold m;omega) (by unfold m;omega)
  (show firstCost m 4≤firstCost m 4 from le_rfl)
 rcases le_or_gt H.totalDegree 15 with he|he
 · have hb:(hits fam y H).card≤ mid_cost (income H.totalDegree (Raw.index H)):=by
    rw[hi] at hf ⊢
    exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (mid_sixth_cost hl he))
   exact hh.raised.not_ge hb
 have hb:H.totalDegree=16:=by omega
 have hm:m=15:=by unfold m;omega
 rw[hi,hb,hm] at hf
 apply(hh.graph16 hb hi ht hd).not_ge
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using mid_priceSixteen))

end Aster71.Contact
end
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open ProximityPrize.Benchmark Koala73.Protocol

variable{k:Type} [Field k]

structure JetInlet(ρ:K →+* k) (fam:Family) (R:Form k) (E:Type)
  [Field E][Algebra (Polynomial k) E]:Prop where
 count:250970660000000000≤fam.labels.card
 table:Nonempty (MidConcrete k fam (fieldJet E ρ fam))

end Aster71.Contact
