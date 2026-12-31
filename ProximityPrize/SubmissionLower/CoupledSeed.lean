import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.TrialChoice
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.TowerReserve
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:Trial}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]

open Tests
structure First(f:Family) (y:K→ Coord→E) (R H:MvPolynomial Coord (Polynomial k))
  : Prop extends Rich f y R H (primary.price (index H)) where
 cap:possible broad H.totalDegree (index H)
 choice:Favored f y R H

end Aster71.Raw
end
end

/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

structure Source(ρ:K →+* k) (fam:Family) (R:Form k) (E:Type)
  [Field E][Algebra (Polynomial k) E]:Prop where
 seed:Seed fam (fieldJet E ρ fam) R
 fits:accepts (grid ρ) (word ρ fam) 186 R
 table:Nonempty (Concrete k fam (fieldJet E ρ fam))

end Aster71.Contact
end
end

/- AsterSectionCharge71 -/
section
/-! Combining the regular and exceptional points in a single proper section. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

theorem regular_section(h:Rich fam jets R H n)(g:Setup fam jets)
  (hb:F∈box k a w w)(hn:¬ H∣F)
  (hz:∀z∈fam.labels,eval (state ((fam.g z).map ρ)) H=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0 →
   eval (state ((fam.g z).map ρ)) F=0):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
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
 refine lt_of_lt_of_le (Nat.cast_lt.mpr h.large) (h.full.intersection g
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
end

/- AsterTallStrip71 -/
section
/-! Removing a tall fixed factor never exhausts the available contact at the grid. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

variable{ι:Type}{pin msg:ι→k}

variable[CharP k 2130706433]

theorem remove_tall(hH:Atom R H)(hh:(H.totalDegree+Raw.index H)*178305≤altitude d H)
  (hf:F≠0)(ha:altitude d F< m*178305)(hp:accepts pin msg m F)
  (hb:F∈box k a w w):
  ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178305∧accepts pin msg n G:=by
 suffices ∀q,∀F∈box k a w w,F.totalDegree<q→F≠0 →
   ∀m,altitude d F< m*178305→accepts pin msg m F →
   ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178305∧accepts pin msg n G from
  this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
 intro q
 induction q with
 | zero=>exact fun _ _ h=>False.elim (Nat.not_lt_zero _ h)
 | succ q ih=>
  intro F hb hq hf m ha hp
  by_cases he:H∣F
  · obtain⟨G,rfl⟩:=he
    have hn:=right_ne_zero_of_mul hf
    have hr:=hH.prime.ne_zero
    rw[full_box,totalDegree_mul_of_isDomain hr hn,index_mul hr hn] at hb
    rw[totalDegree_mul_of_isDomain hr hn] at hq
    rw[altitude_mul hr hn] at ha
    have hd:=hH.degree_pos
    refine ih G (full_box.mpr ⟨by omega,by omega⟩) (by omega) hn
     (m-(H.totalDegree+Raw.index H)) ?_ ?_
    · rw[Nat.sub_mul]
      omega
    intro i
    obtain⟨j,hj⟩:=precision_exists hH (pin i) (msg i)
    exact(pow_dvd_pow _ (Nat.sub_le_sub_left (contact_bound hH hj.divides) _)).trans
     (hj.cancel.mp (hp i))
  exact⟨F,hb,he,m,ha,hp⟩

end Aster71.Contact
end
end

/- AsterQuotientObstruction71 -/
section
/-! A sufficiently cheap grid quotient excludes a heavy fixed factor, including the separate high-height case. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

def Fits(fam:Family)(d:ℕ):=
 ∀z∈fam.labels,(fam.g z).natDegree≤d

theorem chosen(ρ:K →+* k)(fam:Family)(hz:z∈fam.labels):
  ∃s:Finset I,s.card=178305 ∧
   ∀i∈s,((fam.g z).map ρ).eval (grid ρ i)=word ρ fam i:=by
 obtain⟨s,hs,hc⟩:=fam.choose_hits hz
 refine⟨s,hc,fun i hi=> ?_⟩
 rw[grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
 rfl

theorem tall_cost(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hh:(H.totalDegree+Raw.index H)*178305≤altitude d H)
  (hd:d≤132051)(ht:Fits fam d):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (251+H.totalDegree) (109+Raw.index H):=by
 obtain⟨G,hb,hn,t,hg,ha⟩:=remove_tall h.toAtom hh g.seed.ne
  ((altitude_mono hd R).trans_lt g.seed.height) g.fits
  (full_box.mpr ⟨g.seed.degree,g.seed.order⟩)
 obtain⟨table⟩:=g.table
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ _
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
  hs (μ:=fun _=>t) (H:=H) _ h₁
 · rw[sum_const,smul_eq_mul,hc,mul_comm]
   exact hg
 exact fun i=>⟨0,by rw[mul_zero,sub_zero];exact ha i⟩

theorem grid_cost(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hd:Fits fam d)(hm:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hg:Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>precision_exists h.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨F,hF,hn,he⟩:=hm.pick h.toAtom hμ IRSProfile.card_index hg
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh

end Aster71.Contact
end
end

/- AsterGridRoute71 -/
section
/-! Separate the ordinary and small-degree exclusions into pure numerical statements. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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

open Tests

open Aster71.Bevel Aster71.Bevel.Flat

theorem slope_cost(h:Rich fam jets R H n)(g:Nonempty (Concrete k fam jets))
  (hd:Fits fam d)(hm:meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
  (hg:advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
    (limitAt d (altitude d H) m e) (altitude d H) δ):
  (n:ℚ)<Layers.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>precision_exists h.toAtom (grid ρ i) (word ρ fam i)
 have ha:=h.toAtom
 have ht:∀i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i):=
  fun i=>⟨(hμ i).divides,(hμ i).next⟩
 obtain⟨F,hF,hn,he⟩:=Aster71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
 change F∈physical k a w w d (limitAt d (altitude d H) m e) at hF
 obtain⟨table⟩:=g
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply regular_section h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh

def Tight(d b u n a w m:ℕ):=
 d≤132080∧a+b≤7652 ∧
 m*178305+(132080-d)*a+33172009+(a+b+(w+u))*102332<2130706433 ∧
 7709500000*mv b u (originRate b u) (a+b) (w+u)<720*n
instance:Decidable (Tight d b u n a w m):=by unfold Tight;infer_instance

theorem tight_section(h:Rich fam jets R H n)
  (g:Concrete k fam jets)(hr:Seed fam jets R)
  (hb:F∈box k a w w)(hn:¬ H∣F)
  (hz:∀z∈fam.labels,eval (state ((fam.g z).map ρ)) H=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0 →
   eval (state ((fam.g z).map ρ)) F=0)
  (hh:altitude d F< m*178305)
  (hc:Tight d H.totalDegree (Raw.index H) n a w m):False:=by
 obtain⟨hd,hdeg,hg,hnn⟩:=hc
 have hf:toE F∈flat.frame E a w:=by
  rw[flat_mem,base_degree,base_index]
  exact full_box.mp hb
 have hH:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[flat_mem,base_degree,base_index]
  exact⟨le_rfl,le_rfl⟩
 have hp:pderiv 3 (toE H)∈flat.frame E H.totalDegree (Raw.index H):=
  flat.mem_frame.mpr ⟨((flat.mem_frame.mp hH).1.pd 3).mono (Nat.sub_le ..),
   ((flat.mem_frame.mp hH).2.pd 3).mono (Nat.sub_le ..)⟩
 let G:=F*pderiv 3 H
 have hmap:toE G=toE F*pderiv 3 (toE H):=by rw[pderiv_map];exact map_mul _ _ _
 have hcap:toE G∈flat.frame E (a+H.totalDegree) (w+Raw.index H):=by
  rw[hmap];exact flat.frame_mul hf hp
 have hout:toE G∉Ideal.span {toE H}:=by
  rw[hmap]
  intro he
  rcases h.full.prime.dvd_or_dvd (Ideal.mem_span_singleton.mp he) with h₁|h₂
  · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
  exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
 have heval:∀z∈hits fam jets H,eval (jets z) (toE G)=0:=by
  intro z hz'
  obtain⟨hl,he⟩:=mem_filter.mp hz'
  rw[hmap,map_mul,mul_eq_zero,pderiv_map]
  exact or_iff_not_imp_right.mpr fun ht=>
   read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))
 have hs:ShortEq k (toE G):=by
  refine⟨G,_,_,⟨?_,?_⟩,hg,rfl⟩
  · have hG:G≠0:=by
     intro he
     exact hout (by rw[he,map_zero];exact zero_mem _)
    have hh':altitude 132080 F≤ m*178305+(132080-d)*a:=by
     apply altitude_iff.mpr
     intro i hi
     have h₀:i.degree≤a:=(le_totalDegree hi).trans (full_box.mp hb).1
     have h₁:=(ceiling d F i hi).trans hh.le
     have h₂:=Nat.mul_le_mul_left (132080-d) h₀
     rw[show 132080=d+(132080-d) by omega,add_mul,←add_assoc,Nat.add_sub_cancel_left]
     exact Nat.add_le_add h₁ h₂
    have hh'':Sheet Fin.val (H.totalDegree+Raw.index H) 33172009 H:=by
     constructor
     · intro i hi
       have h₀:=(le_totalDegree hi).trans (h.toAtom.degree hr)
       have h₁:=(ceiling 132051 H i hi).trans (h.toAtom.short_height hr).le
       omega
     · intro i hi
       exact Nat.add_le_add (le_totalDegree hi) (le_weightedTotalDegree Fin.val hi)
    apply altitude_iff.mp
    rw[show G=F*pderiv 3 H from rfl,altitude_mul (left_ne_zero_of_mul hG) (right_ne_zero_of_mul hG)]
    exact Nat.add_le_add hh' (altitude_iff.mpr (Layers.sheet_partial hh'').1)
  intro i hi
  have H₀:=hcap
  rw[flat_mem,base_degree,base_index] at H₀
  exact Nat.add_le_add ((le_totalDegree hi).trans H₀.1)
   ((le_weightedTotalDegree Fin.val hi).trans H₀.2)
 obtain⟨B,l,hB⟩:=origin_gauge h.full.low h.full.small
 have hband:=hB.band h.full.toTypeCap h.full.active
 have hj:=g.jets_at h.full.inside
 have hrate:=hband.solid g.rates g.properties hj (h.toAtom.box hr) Dp
  ⟨_,hout,(flat_mem.mp hcap).1.trans hdeg,hs,heval⟩
 have scene:=hband.scene g.rates Dp hj (w₀:=fun _=>1)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact h.full.vanishes z hz))
  (by simpa using card_pos.mpr h.full.nonempty) (by norm_num) hrate
 rw[←cap_eq hB.toStandard] at hcap
 have hh₁:=(h.full.model hB.toRoom).portion_bound scene hout hcap
 rw[filter_true_of_mem heval] at hh₁
 have he:(7709500000:ℚ)*(mv H.totalDegree (Raw.index H) (originRate H.totalDegree (Raw.index H))
   (a+H.totalDegree) (w+Raw.index H):ℚ)<720*n:=by exact_mod_cast hnn
 rw[mv_eq (show 33*vRate (Raw.index H)≤originRate H.totalDegree (Raw.index H) from le_max_left ..),←hB.mixed_eq] at he
 have heq:=renormalize hB.speed.pos B H.totalDegree (Raw.index H) (a+H.totalDegree) (w+Raw.index H) 7709500000
 have hn₁:=Nat.cast_lt (α:=ℚ) |>.mpr h.large
 linarith only[hh₁,he,heq,hn₁]

theorem tight_cost(h:Rich fam jets R H n)(hr:Seed fam jets R)
  (g:Nonempty (Concrete k fam jets))
  (hd:Fits fam d)(hm:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hg:Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ)
  (hc:Tight d H.totalDegree (Raw.index H) n a w m):False:=by
 choose μ hμ using fun i=>precision_exists h.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨F,hF,hn,he⟩:=hm.pick h.toAtom hμ IRSProfile.card_index hg
 obtain⟨table⟩:=g
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 apply tight_section h table hr hb hn _ (hh.trans_le (Nat.sub_le ..)) hc
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=chosen ρ fam hz
 exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh


def SlopeSupply(d b u n r L:ℕ):=
 ∃a w y m e δ,meter b u a w y r m e δ=true ∧
  advantage b u a w y r d (limitAt d L m e) L δ∧Below b u (a+b) (w+u) n

structure GridCertificate(d b u n:ℕ):Prop where
 tall:Below b u (251+b) (109+u) n
 supply:∀L:ℕ,d*b≤L→ L≤(b+u)*178305 →
  ∀r:ℕ,b≤r→ r≤b+u →
   (∃a w m e δ,Meter b u a w m e δ∧Gain d L b u a w m e δ∧Below b u (a+b) (w+u) n) ∨
   SlopeSupply d b u n r L ∨
   (∃a w m e δ,Meter b u a w m e δ∧Gain d L b u a w m e δ∧Tight d b u n a w m)

theorem grid_reject(g:Source ρ fam R E)(h:Rich fam jets R H n)
  (hh:GridCertificate d H.totalDegree (Raw.index H) n)
  (hd:d≤132051)(hf:Fits fam d):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178305≤altitude d H
 · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
 have hs:=Aster71.Bevel.slope_range H
 rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
  (Aster71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
 · exact hc.sound.not_ge (grid_cost h g hf hm hg).le
 · exact hc.sound.not_ge (Aster71.Contact.slope_cost h g.table hf hm hg).le
 exact tight_cost h g.seed g.table hf hm hg hc

end Aster71.Contact
end
end
end
section
section

section
/-! A finite test sufficient for the full quotient tariff at every possible contact. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}

variable{δ:ℕ}

def hot(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (costFast a w n≤n*massFast a w-degFast a w)

def meterTest(b u a w m e δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
  hot (a-b) (w-u) m &&
  Tests.check (fun j=>decide (costFast a w (m-e*j) ≤
   δ+costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)

theorem hot_sound(ha:w≤a)(h:hot a w m=true):
  ∃n,m≤n∧Contact.Balanced a w n:=by
 let n:=max m (a+2*w)
 refine⟨n,le_max_left ..,le_max_right ..,?_⟩
 have hd:1*a≤n:=by unfold n;omega
 rw[cost_fast ha,linear_fast ha hd,one_mul]
 exact of_decide_eq_true h

theorem meter_sound(h:meterTest b u a w m e δ=true):
  Contact.Meter b u a w m e δ:=by
 simp only[meterTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hw,ht⟩,hg⟩,hj⟩:=h
 refine⟨hb,hu,hot_sound ht hg,fun j h=> ?_⟩
 rw[cost_fast hw,cost_fast ht]
 exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))

end Aster71.Biv
end
end

end
/- AsterWeightedPoints71 -/
section
/-! Arithmetic of integral affine and convex interpolation along a closed interval. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}

def OnLine(p q a b c:ℕ):=(p+q)*b=p*a+q*c
def BelowLine(p q a b c:ℕ):=(p+q)*b≤p*a+q*c

theorem weights(hl:a≤b)(hh:b≤c):∃p q,0<p+q∧OnLine p q a b c:=by
 obtain⟨s,rfl⟩:=Nat.exists_eq_add_of_le hl
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le hh
 by_cases hz:0<t+s
 · exact⟨t,s,hz,by unfold OnLine;ring⟩
 exact⟨1,0,by decide,by unfold OnLine;simp;omega⟩

theorem OnLine.below(h:OnLine p q a b c):BelowLine p q a b c:=h.le

theorem OnLine.fixed(p q u:ℕ):OnLine p q u u u:=Nat.add_mul _ _ _

theorem OnLine.add(h:OnLine p q a b c)(k:OnLine p q i j l):
  OnLine p q (a+i) (b+j) (c+l):=by
 unfold OnLine at *
 rw[Nat.mul_add,h,k]
 ring

theorem OnLine.scale(h:OnLine p q a b c)(v:ℕ):
  OnLine p q (v*a) (v*b) (v*c):=by
 unfold OnLine at *
 rw[mul_left_comm,h]
 ring

theorem OnLine.sub(h:OnLine p q a b c)(k:OnLine p q i j l)
  (ha:i≤a)(hb:j≤b)(hc:l≤c):
  OnLine p q (a-i) (b-j) (c-l):=by
 unfold OnLine at *
 have hp:=Nat.mul_le_mul_left p ha
 have hq:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 omega

theorem OnLine.cut(h:OnLine p q a b c)(k:OnLine p q i j l):
  BelowLine p q (a-i) (b-j) (c-l):=by
 unfold BelowLine
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 omega

theorem BelowLine.add(h:BelowLine p q a b c)(k:BelowLine p q i j l):
  BelowLine p q (a+i) (b+j) (c+l):=by
 unfold BelowLine at *
 rw[Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
 omega

theorem BelowLine.strict(h:BelowLine p q a b c)(k:OnLine p q i j l)
  (hp:0<p+q)(ha:a< i)(hc:c<l):b<j:=by
 have h₁:=Nat.mul_le_mul_left p ha
 have h₂:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_succ] at h₁ h₂
 refine Nat.lt_of_mul_lt_mul_left (show(p+q)*b<(p+q)*j from ?_)
 unfold OnLine at k
 unfold BelowLine at h
 omega

end Aster71.Biv
end
end

/- AsterSecant71 -/
section
/-! The smaller-box column cost is convex under affine change of height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}

variable{L D P Q:ℕ}

theorem OnLine.right(h:OnLine p q a b c)(d:ℕ):
  OnLine p q (a*d) (b*d) (c*d):=by simpa only[mul_comm d] using h.scale d

theorem OnLine.columns(h:OnLine p q i j l)(a w d:ℕ):
  BelowLine p q (Contact.columns a w w d i) (Contact.columns a w w d j)
   (Contact.columns a w w d l):=by
 simp only[Contact.columns,BelowLine,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>h.cut (OnLine.fixed p q (d*x.degree))

def allowed(d L m e:ℕ):=
 d≤178305∧e*(L+178305-d)+L≤m*178305

theorem allowed.mono(h:allowed d L m e)(hi:i≤L):allowed d i m e:=by
 exact⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
  (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee(h:allowed d L m e):e*(L+178305-d)≤m*178305:=
 (Nat.le_add_right _ _).trans h.2

theorem allowed.limit(h:allowed d L m e):L≤Contact.limitAt d L m e:=by
 have:=h.2
 unfold Contact.limitAt
 omega

theorem OnLine.limits(h:OnLine p q i j l)(g:OnLine p q a b c)
  (hi:allowed a i m e)(hj:allowed b j m e)(hl:allowed c l m e):
  OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e):=by
 have he:=(h.add (OnLine.fixed p q 178305)).sub g (hi.1.trans (Nat.le_add_left _ _))
  (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
 exact(OnLine.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee

def relaxed(d L b u a w m e δ:ℕ):=
 let n:=Contact.limitAt d L m e
 262144*δ+Contact.columns (a-b) (w-u) (w-u) d (n-L)+d*degBox a w<n*sizeBox a w

theorem relaxed.sound{δ:ℕ}(h:relaxed d L b u a w m e δ):
  Contact.Gain d L b u a w m e δ:=
 Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (linear_lower a w d _))

theorem interpolate{δ:ℕ}(h₁:relaxed d i b u a w m e δ)
  (h₂:relaxed d l b u a w m e δ)(h₃:allowed d l m e)(hi:i≤j)(hl:j≤l):
  Contact.Gain d j b u a w m e δ:=by
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hb:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed p q d) ha hb h₃
 have he:=hx.sub hg ha.limit hb.limit h₃.limit
 have hr:=(((OnLine.fixed p q (262144*δ)).below.add
  (he.columns (a-b) (w-u) d)).add (OnLine.fixed p q (d*degBox a w)).below)
 exact relaxed.sound (hr.strict (hx.right _) hp h₁ h₂)

end Aster71.Biv
end
end

/- AsterGridStep71 -/
section
/-! A certificate for each interval of heights and a recursive finite covering test. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}

variable{δ L:ℕ}

def endTest(d L b u a w m e δ:ℕ):=
 let n:=Contact.limitAt d L m e
 decide (0<d∧w≤a∧w-u≤a-b∧d*(w-u)≤n-L ∧
  262144*δ+columnsFast (a-b) (w-u) d (n-L)+d*degFast a w<n*massFast a w)

theorem end_sound(h:endTest d L b u a w m e δ=true):relaxed d L b u a w m e δ:=by
 simp only[endTest,decide_eq_true_eq] at h
 obtain⟨hd,ha,ht,hw,he⟩:=h
 unfold relaxed
 dsimp only
 rw[columns_fast hd ht hw,deg_fast ha,mass_fast ha]
 exact he

structure Step where
 total:ℕ
 width:ℕ
 depth:ℕ
 step:ℕ
 high:ℕ
 toll:ℕ

def Step.passes(d b u n i:ℕ)(x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.toll
 decide (d≤178305∧e*(j+178305-d)+j≤ m*178305∧Tests.Below b u (a+b) (w+u) n) &&
  endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def usable(d b u n L:ℕ):=
 ∃a w m e δ,Contact.Meter b u a w m e δ∧Contact.Gain d L b u a w m e δ ∧
  Tests.Below b u (a+b) (w+u) n

theorem Step.sound{x:Step}(h:x.passes d b u n i=true)(hi:i≤L)(hl:L≤x.high):
  usable d b u n L:=by
 simp only[passes,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩:=h
 exact⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩

def schedule(d b u n:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178305< i)
 | i,x::xs=>x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound{xs:List Step}(h:schedule d b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178305):usable d b u n L:=by
 induction xs generalizing i with
 | nil=>
  rw[schedule,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[schedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact x.sound h.1 hi hx
  exact ih h.2 (by omega)

def gridTest(d b u n:ℕ)(xs:List Step):=
 decide (Tests.Below b u (251+b) (109+u) n) && schedule d b u n (d*b) xs

theorem grid_sound{xs:List Step}(h:gridTest d b u n xs=true):
  Contact.GridCertificate d b u n:=by
 rw[gridTest,Bool.and_eq_true] at h
 exact⟨of_decide_eq_true h.1,fun _ hi hl _ _ _=>Or.inl (schedule_sound h.2 hi hl)⟩

end Aster71.Biv
end
end

/- Shared terms of the ordinary and terminal tests. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def income(b u:ℕ):ℕ:=(
 if b=14∧u=8 then 13500 else
 if b=15∧u=8 then 14200 else
 if b=15∧u=5 then 13290 else
 if b=18∧u=6 then 16610 else
 if b=17∧u=7 then 18600 else
 if b=18∧u=7 then 19800 else
 if b=7∧u=7 then 16100 else
 if b=19∧u=7 then 15260 else
 if b=16∧u=8 then 15800 else
 if b=17∧u=8 then 16080 else
 if b=18∧u=8 then 14780 else
 if b=8∧u=7 then 23800 else
 if b=9∧u=7 then 16540 else
 if b=13∧u=6 then 22000 else
 if b=14∧u=6 then 19500 else
 if b=10∧u=7 then 22500 else
 if b=17∧u=6 then 23100 else
 if b=11∧u=7 then 19900 else
 if b=12∧u=7 then 19900 else
 if b=14∧u=7 then 20300 else
 if b=15∧u=7 then 21500 else
 if b=16∧u=7 then 19900 else

 if b=3∧u=6 then 14000 else if b=4∧u=6 then 14500 else if b=8∧u=6 then 19500 else
 if b=9∧u=6 then 19500 else if b=10∧u=6 then 19500 else
 if b=5∧u=6 then 13500 else if b=6∧u=6 then 14500 else if b=7∧u=6 then 21000 else
 if b=12∧u=6 then 22320 else if b=11∧u=6 then 19500 else if b=13∧u=7 then 20500 else if b=14∧u=7 then 16600 else if b=11∧u=7 then 16600 else if b=12∧u=7 then 16600 else if b=15∧u=7 then 16600 else if b=16∧u=7 then 16600 else 
  
 if u=5 then (if b≤6 then 5000 else if b≤7 then 7520 else if b≤8 then 8860 else if b≤9 then 8980 else if b≤10 then 10288 else if b≤11 then 11643 else if b≤12 then 12997 else if b≤13 then 14352 else if b≤14 then 15707 else if b≤15 then 11200 else if b≤16 then 11510 else if b≤17 then 11770 else if b≤18 then 11880 else 14500) else
 if u=6 then (if b≤2 then 6400 else if b≤3 then 7600 else if b≤4 then 10360 else if b≤5 then 11100 else if b≤6 then 12380 else if b≤7 then 13780 else if b≤8 then 15880 else if b≤9 then 16220 else if b≤10 then 16710 else if b≤11 then 16980 else if b≤12 then 17710 else if b≤13 then 17080 else if b≤14 then 17180 else if b≤15 then 16800 else if b=16 then 17711 else if b≤17 then 17000 else if b≤18 then 14000 else 11600) else
 if u=7 then (if b≤3 then 10930 else if b≤4 then 14660 else if b≤7 then 14970 else if b≤9 then 15120 else if b≤10 then 12900 else if b≤17 then 15500 else if b≤22 then 11620 else 17600) else
 if u=8 then (if b≤5 then 11560 else if b≤12 then 11710 else if b≤18 then 12010 else if b≤21 then 12310 else 12240) else
 if u=9 then (if b≤5 then 16600 else if b≤10 then 14700 else if b≤11 then 13800 else 12320) else
 (17500))*10000000000000
def middle(b u:ℕ):ℕ:=(
 if u=5 then (if b≤6 then 5000 else if b≤7 then 7520 else if b≤8 then 8860 else if b≤9 then 8980 else if b≤13 then 8000 else if b≤14 then 10880 else if b≤15 then 11200 else if b≤16 then 11510 else if b≤17 then 11770 else if b≤18 then 11880 else 14500) else
 if u=6 then (if b≤2 then 6400 else if b≤3 then 7600 else if b≤4 then 10360 else if b≤5 then 11100 else if b≤6 then 12380 else if b≤7 then 13780 else if b≤8 then 14100 else if b≤9 then 15100 else if b≤10 then 15400 else if b≤11 then 16100 else if b≤12 then 16400 else if b≤13 then 17080 else if b≤14 then 17180 else if b≤15 then 16800 else if b≤17 then 17000 else if b≤18 then 14000 else 11600) else
 if u=7 then (if b≤3 then 10930 else if b≤4 then 14660 else if b≤7 then 14970 else if b≤9 then 15120 else if b≤10 then 12900 else if b≤17 then 15500 else if b≤22 then 11620 else 17600) else
 if u=8 then (if b≤5 then 11560 else if b≤12 then 11710 else if b≤18 then 12010 else if b≤21 then 12310 else 12240) else
 if u=9 then (if b≤5 then 16600 else if b≤10 then 14700 else if b≤11 then 13800 else 12320) else
 (17500))*10000000000000

def narrow(b u:ℕ):=
 (u=5∧2≤b∧b≤19) ∨
 (u=6∧2≤b∧b≤21) ∨
 (u=7∧3≤b∧b≤23) ∨
 (u=8∧3≤b∧b≤24) ∨
 (u=9∧3≤b∧b≤25) ∨
 (u=10∧6≤b∧b≤23)

def core(b u:ℕ):=
 (narrow b u ∨
  (u=5∧b=20)∨(u=6∧b=22)∨(u=7∧b=24) ∨
  (u=8∧25≤b∧b≤27)∨(u=9∧26≤b∧b≤29) ∨
  (u=10∧(b=4∨b=5∨24≤b∧b≤35)) ∨
  (u=11∧4≤b∧b≤31)∨(u=12∧12≤b∧b≤26))∧(u=5→15≤b)

end Aster71.Tests
end
/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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


open Tests
local notation "jets" => fieldJet E ρ fam
structure PrimeCase(fam:Family) (y:K→ Coord→E) (R H:Form k):Prop
  extends Rich fam y R H (income H.totalDegree (Raw.index H)) where
 band:core H.totalDegree (Raw.index H)
 mixed:Raw.index H=5→mixedLead E H
 high:slice H.totalDegree (Raw.index H) (251+H.totalDegree) (109+Raw.index H) <
  income H.totalDegree (Raw.index H)
end Aster71.Contact
end
end
end
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
section
theorem LeftFee217Box0:Tilt.bill 292 128 35 55 71 367 217=856621641:=by
 have hg:Guards 292 128 35 55 71 53 217:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 292 128 35 55 71 217:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=856621641) (C:=12483651) hg hr Dp Dp Dp Dp
  (by decide+kernel) (by decide+kernel)
 rw[show 292+128-53=367 from rfl] at hbill
 exact hbill


end
section
theorem LeftVolumeBox0:Tilt.volume 292 128 35 55 71 367 132125 (217*178305-0)=224588814794225:=
 facetVolume Dp Dp Dp (by decide+kernel)


end
end Aster71.Bevel.Tilt.Stair
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Ordinary
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{F G H:Form k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{fam:Family}{ρ:K →+* k}{z:K}
abbrev left(ρ:K →+* k) (fam:Family):=
 vault (grid ρ) (word ρ fam) 217 292 128 128 132125 (217*178305)
def rankBound(ρ:K →+* k)(fam:Family):=
 30591335921≤finrank k (left ρ fam)

/-- Reserve for an auxiliary physically independent of a specified large factor. -/
theorem residual_size(h:H≠0)(hb:247≤H.totalDegree)(hu:109≤Raw.index H):
  finrank k (multiple H 292 128 132125 (217*178305))<30591335921:=by
 have hh:=altitude_degree 132125 h
 have hv:Bevel.Tilt.volume 45 19 19 19 19 90 132125 6057310=29502466175:=
  Bevel.Tilt.facetVolume Dp Dp Dp (by decide+kernel)
 apply lt_of_le_of_lt (multiple_dim ..)
 refine lt_of_le_of_lt ?_ (hv.trans_lt Dp)
 unfold columns Bevel.Tilt.volume
 refine le_trans (sum_le_sum (g:=fun x:Shape=>6057310-132125*x.degree)
  (fun x _=>Nat.sub_le_sub_right (by omega) _)) (sum_le_sum_of_subset ?_)
 intro x hx
 rw[entry,ord_eq] at hx
 rw[Bevel.Tilt.tile,ord_eq]
 omega

theorem reserveRank{ι:Type} [Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144)
  (hF:Bevel.Tilt.bill 292 128 35 55 71 367 217=856621641)
  (hV:Bevel.Tilt.volume 292 128 35 55 71 367 132125 (217*178305-0)=224588814794225):
  30591335921≤finrank k (vault pin msg 217 292 128 128 132125 (217*178305)):=
 Bevel.Tilt.facetBound pin msg hn (by decide:35≤128) hF hV (by decide+kernel)

theorem pick(h:rankBound ρ fam):
  ∃F∈left ρ fam,F≠0:=by
 by_contra! he
 have hz:left ρ fam= ⊥ :=
  eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (he F hF)
 unfold rankBound at h
 rw[hz,finrank_bot] at h
 omega

theorem auxiliary(h:rankBound ρ fam)(hh:H≠0)
  (hb:247≤H.totalDegree)(hu:109≤Raw.index H):
  ∃F∈left ρ fam, ¬ H∣F:=by
 by_contra! he
 have hle:left ρ fam≤ multiple H 292 128 132125 (217*178305):=
  fun F hF=>factor_physical (mem_vault.mp hF).1 (he F hF)
 exact(residual_size hh hb hu).not_ge (le_trans h (Submodule.finrank_mono hle))


structure RawSeed(ρ:K →+* k) (fam:Family) (F:Form k):Prop where
 ne:F≠0
 degree:F.totalDegree≤292
 order:Raw.index F≤128
 height:altitude 132125 F<217*178305
 local_contact:accepts (grid ρ) (word ρ fam) 217 F

theorem to_raw(hF:F∈left ρ fam)(hf:F≠0):RawSeed ρ fam F:=by
 obtain⟨hp,ha⟩:=mem_vault.mp hF
 obtain⟨hb,hh⟩:=(physical_iff Dp).mp hp
 exact⟨hf,(full_box.mp hb).1,(full_box.mp hb).2,hh,ha⟩

theorem RawSeed.short(h:RawSeed ρ fam F):ShortEq k (toE F):=by
 refine⟨F,420,217*178305,⟨?_,?_⟩,by decide,rfl⟩
 · exact altitude_iff.mp ((altitude_mono (by decide:132080≤132125) F).trans h.height.le)
 · intro i hi
   have hd:Finsupp.degree i≤292:=(le_totalDegree hi).trans h.degree
   have hm:=h.order
   unfold Raw.index at hm
   have hw:Finsupp.weight Fin.val i≤128:=(Finset.le_sup hi).trans hm
   omega

variable[CharP k 2130706433]
theorem RawSeed.hits(h:RawSeed ρ fam F)(fit:Fits fam 132125)(hz:z∈fam.labels):
  eval (fieldJet E ρ fam z) (toE F)=0:=by
 rw[←aeval_eq_eval,←thick_one]
 exact sample_order (j:=0) (g:=46180) hz (fit z hz) Dp
  (by rw[mul_zero,add_zero];exact h.height) h.local_contact

theorem seed(h:rankBound ρ fam):∃F,RawSeed ρ fam F:=by
 obtain⟨F,hF,hne⟩:=pick h
 exact⟨F,to_raw hF hne⟩


theorem second(h:rankBound ρ fam)(fit:Fits fam 132125)(hp:Prime H)
  (hb:247≤H.totalDegree)(hu:109≤Raw.index H):
  ∃V:MvPolynomial Coord E,V∉Ideal.span {toE H} ∧
   V.totalDegree≤292∧WeightCap Fin.val 128 V ∧
   ShortEq k V∧ ∀z∈fam.labels,eval (fieldJet E ρ fam z) V=0:=by
 obtain⟨F,hF,hout⟩:=auxiliary h hp.ne_zero hb hu
 have hf:=to_raw hF (fun he=>hout (by rw[he];exact dvd_zero _))
 refine⟨toE F,fun he=>hout ((local_dvd hp (by omega)).mp (Ideal.mem_span_singleton.mp he)),
  (base_degree F).le.trans hf.degree,?_,hf.short,fun _ hz=>hf.hits fit hz⟩
 have hw:idx (toE F)≤128:=(base_index F).le.trans hf.order
 exact fun _ hx=>(Finset.le_sup hx).trans hw

end Aster71.Contact.JointSeed.Ordinary
end
namespace Aster71.Contact.JointSeed.Ordinary
open ProximityPrize.Benchmark Koala73.Protocol
theorem ranked{k:Type} [Field k](ρ:K →+* k)(fam:Family):rankBound ρ fam:=
 reserveRank (grid ρ) (word ρ fam) IRSProfile.card_index
  Bevel.Tilt.Stair.LeftFee217Box0 Bevel.Tilt.Stair.LeftVolumeBox0
end Aster71.Contact.JointSeed.Ordinary
