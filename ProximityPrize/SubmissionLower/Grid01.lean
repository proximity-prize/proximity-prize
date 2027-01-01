-- Adapted from Mahmoud514, PR 1028, for the existing 71.19 ordinary and tight grid checks.
import ProximityPrize.SubmissionLower.TicketHigh1028
import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.EntryPocket
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.JetFacet
import ProximityPrize.SubmissionLower.PlaneCurve
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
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
theorem remove_tall(hH:Atom R H)(hh:(H.totalDegree+Raw.index H)*178286≤altitude d H)
  (hf:F≠0)(ha:altitude d F< m*178286)(hp:accepts pin msg m F)
  (hb:F∈box k a w w):
  ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178286∧accepts pin msg n G:=by
 suffices ∀q,∀F∈box k a w w,F.totalDegree<q→F≠0 →
   ∀m,altitude d F< m*178286→accepts pin msg m F →
   ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178286∧accepts pin msg n G from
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
      clear * - hh ha; omega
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
  ∃s:Finset I,s.card=178286 ∧
   ∀i∈s,((fam.g z).map ρ).eval (grid ρ i)=word ρ fam i:=by
 obtain⟨s,hs,hc⟩:=fam.choose_hits hz
 refine⟨s,hc,fun i hi=> ?_⟩
 rw[grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
 rfl
theorem tall_cost(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hh:(H.totalDegree+Raw.index H)*178286≤altitude d H)
  (hd:d≤131994)(ht:Fits fam d):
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
 m*178286+(132080-d)*a+33182782+(a+b+(w+u))*102332<2130706433 ∧
 7724500000*mv b u (originRate b u) (a+b) (w+u)<720*n
instance:Decidable (Tight d b u n a w m):=by unfold Tight;infer_instance
theorem tight_section(h:Rich fam jets R H n)
  (g:Concrete k fam jets)(hr:Seed fam jets R)
  (hb:F∈box k a w w)(hn:¬ H∣F)
  (hz:∀z∈fam.labels,eval (state ((fam.g z).map ρ)) H=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0 →
   eval (state ((fam.g z).map ρ)) F=0)
  (hh:altitude d F< m*178286)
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
    have hh':altitude 132080 F≤ m*178286+(132080-d)*a:=by
     apply altitude_iff.mpr
     intro i hi
     have h₀:i.degree≤a:=(le_totalDegree hi).trans (full_box.mp hb).1
     have h₁:=(ceiling d F i hi).trans hh.le
     have h₂:=Nat.mul_le_mul_left (132080-d) h₀
     rw[show 132080=d+(132080-d) by omega,add_mul,←add_assoc,Nat.add_sub_cancel_left]
     exact Nat.add_le_add h₁ h₂
    have hh'':Sheet Fin.val (H.totalDegree+Raw.index H) 33182782 H:=by
     constructor
     · intro i hi
       have h₀:=(le_totalDegree hi).trans (h.toAtom.degree hr)
       have h₁:=(ceiling 131994 H i hi).trans (h.toAtom.short_height hr).le
       clear * - h₁; omega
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
 have hrate:=hband.solid g.rates g.properties hj (h.toAtom.box hr) (by decide)
  ⟨_,hout,(flat_mem.mp hcap).1.trans hdeg,hs,heval⟩
 have scene:=hband.scene g.rates (by decide) hj (w₀:=fun _=>1)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact h.full.vanishes z hz))
  (by simpa using card_pos.mpr h.full.nonempty) (by norm_num) hrate
 rw[←cap_eq hB.toStandard] at hcap
 have hh₁:=(h.full.model hB.toRoom).portion_bound scene hout hcap
 rw[filter_true_of_mem heval] at hh₁
 have he:(7724500000:ℚ)*(mv H.totalDegree (Raw.index H) (originRate H.totalDegree (Raw.index H))
   (a+H.totalDegree) (w+Raw.index H):ℚ)<720*n:=by exact_mod_cast hnn
 rw[mv_eq (show 33*vRate (Raw.index H)≤originRate H.totalDegree (Raw.index H) from le_max_left ..),←hB.mixed_eq] at he
 have heq:=renormalize hB.speed.pos B H.totalDegree (Raw.index H) (a+H.totalDegree) (w+Raw.index H) 7724500000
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
 supply:∀L:ℕ,d*b≤L→ L≤(b+u)*178286 →
  ∀r:ℕ,b≤r→ r≤b+u →
   (∃a w m e δ,Meter b u a w m e δ∧Gain d L b u a w m e δ∧Below b u (a+b) (w+u) n) ∨
   SlopeSupply d b u n r L ∨
   (∃a w m e δ,Meter b u a w m e δ∧Gain d L b u a w m e δ∧Tight d b u n a w m)
theorem grid_reject(g:Source ρ fam R E)(h:Rich fam jets R H n)
  (hh:GridCertificate d H.totalDegree (Raw.index H) n)
  (hd:d≤131994)(hf:Fits fam d):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178286≤altitude d H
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
 clear * - hp hq; omega
theorem OnLine.cut(h:OnLine p q a b c)(k:OnLine p q i j l):
  BelowLine p q (a-i) (b-j) (c-l):=by
 unfold BelowLine
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 clear * -; omega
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
 d≤178286∧e*(L+178286-d)+L≤m*178286
theorem allowed.mono(h:allowed d L m e)(hi:i≤L):allowed d i m e:=by
 exact⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
  (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩
theorem allowed.fee(h:allowed d L m e):e*(L+178286-d)≤m*178286:=
 (Nat.le_add_right _ _).trans h.2
theorem allowed.limit(h:allowed d L m e):L≤Contact.limitAt d L m e:=by
 have:=h.2
 unfold Contact.limitAt
 omega
theorem OnLine.limits(h:OnLine p q i j l)(g:OnLine p q a b c)
  (hi:allowed a i m e)(hj:allowed b j m e)(hl:allowed c l m e):
  OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e):=by
 have he:=(h.add (OnLine.fixed p q 178286)).sub g (hi.1.trans (Nat.le_add_left _ _))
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
 decide (d≤178286∧e*(j+178286-d)+j≤ m*178286∧Tests.Below b u (a+b) (w+u) n) &&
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
 | i,[]=>decide ((b+u)*178286< i)
 | i,x::xs=>x.passes d b u n i && schedule d b u n (x.high+1) xs
theorem schedule_sound{xs:List Step}(h:schedule d b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178286):usable d b u n L:=by
 induction xs generalizing i with
 | nil=>
  rw[schedule,decide_eq_true_eq] at h
  clear * - hl h hi; omega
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
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def income(b u:ℕ):ℕ:=(
 if b=15∧u=5 then 13290 else
 if b=18∧u=6 then 16610 else
 if b=17∧u=7 then 18600 else
 if b=18∧u=7 then 17500 else
 if b=19∧u=7 then 15260 else
 if b=16∧u=8 then 14780 else
 if b=17∧u=8 then 16080 else
 if b=18∧u=8 then 14780 else
 if b=8∧u=7 then 22500 else
 if b=9∧u=7 then 16540 else
 if b=13∧u=6 then 22000 else
 if b=14∧u=6 then 19500 else
 if b=10∧u=7 then 22500 else
 if b=17∧u=6 then 23100 else
 if b=11∧u=7 then 19900 else
 if b=12∧u=7 then 19900 else
 if b=14∧u=7 then 19900 else
 if b=15∧u=7 then 21500 else
 if b=16∧u=7 then 19900 else
 if b=3∧u=6 then 14000 else if b=4∧u=6 then 14500 else if b=8∧u=6 then 19500 else
 if b=9∧u=6 then 19500 else if b=10∧u=6 then 19500 else
 if b=5∧u=6 then 13500 else if b=6∧u=6 then 14500 else if b=7∧u=6 then 21000 else
 if b=12∧u=6 then 22320 else if b=11∧u=6 then 19500 else if b=13∧u=7 then 20500 else if b=14∧u=7 then 16600 else if b=11∧u=7 then 16600 else if b=12∧u=7 then 16600 else if b=15∧u=7 then 16600 else if b=16∧u=7 then 16600 else
 if u=5 then (if b≤6 then 5000 else if b≤7 then 7520 else if b≤8 then 8860 else if b≤9 then 8980 else if b≤10 then 10288 else if b≤11 then 11643 else if b≤12 then 12997 else if b≤13 then 14352 else if b≤14 then 15707 else if b≤15 then 11200 else if b≤16 then 11510 else if b≤17 then 11770 else if b≤18 then 11915 else 14500) else
 if u=6 then (if b≤2 then 6400 else if b≤3 then 7600 else if b≤4 then 10360 else if b≤5 then 11100 else if b≤6 then 12380 else if b≤7 then 13780 else if b≤8 then 15880 else if b≤9 then 16220 else if b≤10 then 16710 else if b≤11 then 16980 else if b≤12 then 17710 else if b≤13 then 17080 else if b≤14 then 17180 else if b≤15 then 16800 else if b=16 then 17766 else if b≤17 then 17000 else if b≤18 then 14000 else 11600) else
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
section
/- AsterCoastSpeed71 -/
section
/-! Choose the tile and exact rates for the four terminal indices. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
def vertical(u:ℕ):=if u=5 then 3 else 2*u-5
def horizontal(b u:ℕ):=
 if u=5 then b-1 else if u=7∧(b=7∨b=8) then 2*(b-1) else max (2*(b-1)) ((33*(2*u-5)+19)/20)
def radius(u:ℕ):=if u=5 then 2 else 1
def hazard(u:ℕ):=if u=5 then 1 else 2
def rate(b u:ℕ):=if u=5 then 117717 else freshRate b (horizontal b u)
def floorCash(u:ℕ):ℕ:=if u=6 then 60000000000 else 90000000000
theorem bounds(h:core b u₁):
  2≤b∧b≤39∧5≤u₁∧u₁≤12 ∧
  0<vertical u₁∧vertical u₁<horizontal b u₁ ∧
  b-1≤horizontal b u₁∧u₁-3+1≤vertical u₁∧horizontal b u₁≤76 ∧
  (u₁≠5→2*(b-1)≤horizontal b u₁∧2*(u₁-3)+1≤vertical u₁ ∧
   7≤vertical u₁):=by
 unfold core narrow at h
 unfold horizontal vertical
 split_ifs<;>omega
structure Tile(B:Box Coord) (s t:ℕ):Prop extends Room B where
 x:B.a=6*s
 y:B.b=6*t
 speed:Speeds B 6 s t
theorem tile(ht:0<t)(hs:t<s):∃B:Box Coord,Tile B s t:=by
 have hh:6*t≤6*s:=Nat.mul_le_mul_left _ hs.le
 have h:=standard ht hh
 exact⟨scalarBox (6*s) t ht hh,⟨h,Nat.mul_lt_mul_of_pos_left hs Dp,
  dvd_mul_right ..⟩,rfl,rfl,⟨h.first,h.second,by decide,ht.trans hs,ht,le_rfl,le_rfl⟩⟩
def price(b u a w:ℕ):ℚ:=
 let s:=horizontal b u
 let t:=vertical u
 (rate b u:ℚ)^2*Census.mixed s t b u a w
theorem Tile.price_eq(hx:Tile B₁ (horizontal b u₁) (vertical u₁))(a w:ℕ):
  ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w=price b u₁ a w:=by
 unfold ticket Aster71.Layers.charge price
 rw[hx.x,hx.y]
 unfold Census.mixed
 push_cast
 ring
end Aster71.Swell
end
end
/- AsterCoastCosts71 -/
section
/-! Use integer prices rounded upwards in units of one million labels. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
def gross(b u a w:ℕ):ℕ:=
 let s:=horizontal b u
 let t:=vertical u
 rate b u^2*t*((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)
def bill(b u a w:ℕ):ℕ:=(gross b u a w+35999999)/36000000
def billRate(b u:ℕ):=bill b u (b-1) (u-2)
def cash(b u:ℕ):=income b u/1000000-(Tests.fee b u b u+719999999)/720000000-18
theorem gross_identity(ht:vertical u₁≤horizontal b u₁)(a w:ℕ):
  (gross b u₁ a w:ℚ)=36*price b u₁ a w:=by
 have he:11*u₁*w*vertical u₁ ≤
   (6*u₁*a+6*w*b)*vertical u₁+12*u₁*w*horizontal b u₁:=by
  refine(Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Dp))
 unfold gross price
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold Census.mixed
 push_cast
 ring
theorem price_le(hp:core b u₁)(a w:ℕ):
  price b u₁ a w≤1000000*(bill b u₁ a w:ℚ):=by
 have he:=gross_identity (bounds hp).2.2.2.2.2.1.le a w
 have hh:(gross b u₁ a w:ℚ)≤36000000*(bill b u₁ a w:ℚ):=by
  exact_mod_cast (show gross b u₁ a w≤36000000*bill b u₁ a w by unfold bill;omega)
 linarith only[he,hh]
theorem cash_le(hx:floorCash u₁≤cash b u₁):
  1000000*((cash b u₁:ℚ)+18)+Layers.discard b u₁≤ income b u₁:=by
 have h:720*(1000000*(cash b u₁+18))+Tests.fee b u₁ b u₁≤720*income b u₁:=by
  unfold cash at *
  unfold floorCash at hx
  split at hx<;>omega
 have h':720*(1000000*((cash b u₁:ℚ)+18))+(Tests.fee b u₁ b u₁:ℚ)≤720*(income b u₁:ℚ):=by
  exact_mod_cast h
 rw[fee_eq] at h'
 unfold Layers.discard
 linarith only[h']
end Aster71.Swell
end
end
/- AsterCoastRates71 -/
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem simple_surface(hm:Model B₁ H b 5)(g:Concrete k₀ family J)
  (hx:Tile B₁ s 3)(hb:b-1≤s)
  (ht:I₀⊆family.labels)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117717/(6:ℚ)) ∧
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117717^2/(6:ℚ)^2):=by
 have h₁:=g.rates.bounds.2.2.2.1
 have h₂:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=Coast.simple_curve (g.jets.sub ht (le_refl 3)) hm.law hx.speed hb hh he g.rates
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117717:=by exact_mod_cast g.rates.bounds.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117717:=by linarith only [hy]
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.surface (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)
theorem tile_rates(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hp:core b u₁)(hx:Tile B₁ (horizontal b u₁) (vertical u₁))
  (ht₀:1<I₀.card)(ht:13700000000000*(vertical u₁)^2*b<I₀.card)(hr:ShortEq k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  B₁.Scene H I₀ J (fun _=>1) (((rate b u₁:ℚ)^2)/(6:ℚ)^2) (117717/(6:ℚ)):=by
 obtain⟨_,hb,_,_,_,hv,hs,_,hw,hg⟩:=bounds hp
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈thick (J z) 1:=fun z hz=>by
  rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 by_cases hu:u₁=5
 · subst u₁
   obtain⟨ha,hb⟩:=simple_surface hm g hx hs h.inside h.vanishes he
   rw[rate,ite_eq_left rfl,Nat.cast_ofNat]
   exact⟨h.prime,hx.toStandard,h₁,h₂,hb,ha,by positivity,by positivity⟩
 obtain⟨h₃,h₄,h₅⟩:=hg hu
 have hB:Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6:=
  ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
 have hj:=g.jets.sub h.inside (le_refl 3)
 rw[g.base_eq] at hj
 rw[rate,ite_eq_right hu]
 exact hB.scene g.rates Dp hj h₁ h₂ (by positivity)
  (hB.poleFresh g.rates g.properties hj ht₀ ht hr h.vanishes he hb h₅ hv.le hw)
end Aster71.Swell
end
end
/- AsterCoastRegular71 -/
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem field(hp:Prime H):
  ∃(Φ:Type) (_:Field Φ) (_:Algebra E Φ) (φ:MvPolynomial Coord E →ₐ[E] Φ),
   Banner.principal φ H∧Fractions φ.toRingHom:=by
 obtain⟨L,hL,ρ,he,hf⟩:=fraction_point (Ideal.span {H})
  (Ideal.isPrime_span_singleton_of_prime hp)
 let _:Algebra E L:=(ρ.comp MvPolynomial.C).toAlgebra
 let φ:MvPolynomial Coord E →ₐ[E] L:={ ρ with commutes':=fun _=>rfl }
 refine⟨L,hL,inferInstance,φ,fun P=> ?_,hf⟩
 rw[←Ideal.mem_span_singleton,he,RingHom.mem_ker]
 rfl
def clearSet(H:MvPolynomial Coord E)(J:K→ Coord→E)(I:Finset K):=
 I.filter fun z=>eval (J z) (pderiv 3 H)≠0
theorem clear_price(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁):
  1000000*((cash b u₁:ℚ)+18)<(clearSet H J I₀).card ∧
  60000000000000000≤(clearSet H J I₀).card ∧
   (vertical u₁≤7∨90000000000000000≤(clearSet H J I₀).card):=by
 have hs:=h.singular g.toSetup
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ) +
   (clearSet H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have ht:1000000*((cash b u₁:ℚ)+18)<(clearSet H J I₀).card:=by
  linarith only[hs,hc,cash_le hx,(Nat.cast_lt.mpr hn:(income b u₁:ℚ)<I₀.card)]
 refine⟨ht,?_⟩
 have h₁:1000000*(cash b u₁+18)<(clearSet H J I₀).card:=by exact_mod_cast ht
 unfold floorCash at hx
 split at hx
 next he=>exact⟨by clear * - h₁ hx; omega,Or.inl (by rw[he];decide)⟩
 exact⟨by omega,Or.inr (by omega)⟩
private theorem wideCore_clear(hp:core b u₁):
  13700000000000*(vertical u₁)^2*b≤1000000*(cash b u₁+18):=by
 have hb₁:=(bounds hp).1
 have hb₂:=(bounds hp).2.1
 have hu₁:=(bounds hp).2.2.1
 have hu₂:=(bounds hp).2.2.2.1
 unfold core narrow at hp
 interval_cases u₁<;>interval_cases b<;>first | decide | omega
theorem regular(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117717/6):=by
 have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
 have ht':1000000*(cash b u₁+18)<(clearSet H J I₀).card:=by
  exact_mod_cast (clear_price h g hn hx).1
 have ht:=(wideCore_clear hp).trans_lt ht'
 have ht₀:1<(clearSet H J I₀).card:=by
  have h₀:=(clear_price h g hn hx).2.1
  omega
 have hh:=h.restrict hs (card_pos.mp (Nat.zero_lt_of_lt ht))
 have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=bounds hp
 obtain⟨B,hB⟩:=tile hv hs'
 have hT:=tile_rates hh g hp hB ht₀ ht hr he
 obtain⟨v,hv⟩:=has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
end Aster71.Swell
end
end
/- AsterCoastSelect71 -/
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem select(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius u₁*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  unfold radius
  split
  · subst u₁
    exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
  · exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
end Aster71.Swell
end
end
/- AsterCoastConvex71 -/
section
/-! A positive reciprocal product is convex on the positive quadrant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{α β x y x' y' z z' θ:ℚ}
def blend(θ x y:ℚ):=(1-θ)*x+θ*y
theorem blend.mono(h:0≤θ)(h':θ≤1)(hx:x≤x')(hy:y≤y'):
  blend θ x y≤blend θ x' y':=
 add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h'))
  (mul_le_mul_of_nonneg_left hy h)
@[simp] theorem blend.self (θ x:ℚ):blend θ x x=x:=by unfold blend;ring
theorem blend.add(θ x y x' y':ℚ):
  blend θ x y+blend θ x' y'=blend θ (x+x') (y+y'):=by unfold blend;ring
theorem blend.scale(z θ x y:ℚ):
  z*blend θ x y=blend θ (z*x) (z*y):=by unfold blend;ring
theorem blend.lt(h:0≤θ)(h':θ≤1)(hx:x<z)(hy:y<z):
  blend θ x y<z:=by
 have hm:=blend.mono h h' (le_max_left x y) (le_max_right x y)
 rw[blend.self] at hm
 exact hm.trans_lt (max_lt hx hy)
theorem blend.pos(h:0≤θ)(h':θ≤1)(hx:0<x)(hy:0<y):
  0<blend θ x y:=by
 have hm:=blend.mono h h' (min_le_left x y) (min_le_right x y)
 rw[blend.self] at hm
 exact(lt_min hx hy).trans_le hm
theorem plane_one(hx:0<x)(hy:0<y):3-x-y≤1/(x*y):=by
 rw[le_div_iff₀ (mul_pos hx hy)]
 rcases le_total 0 ((x-1)*(y-1)) with h|h
 · linarith only[h,mul_nonneg (sq_nonneg (x-1)) hy.le,mul_nonneg (sq_nonneg (y-1)) hx.le]
 · linarith only[mul_nonpos_of_nonneg_of_nonpos (mul_pos hx hy).le h,sq_nonneg (1-x*y)]
def support(α β x y:ℚ):=(3-x/α-y/β)/(α*β)
theorem support.le(ha:0<α)(hb:0<β)(hx:0<x)(hy:0<y):
  support α β x y≤1/(x*y):=by
 have he:=div_le_div_of_nonneg_right (plane_one (div_pos hx ha) (div_pos hy hb))
  (mul_pos ha hb).le
 refine he.trans_eq ?_
 field_simp
theorem support.blend_eq(α β x y x' y' θ:ℚ):
  support α β (blend θ x x') (blend θ y y') =
   blend θ (support α β x y) (support α β x' y'):=by
 unfold support blend
 ring
theorem reciprocal(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y'):
  1/(blend θ x x'*blend θ y y')≤blend θ (1/(x*y)) (1/(x'*y')):=by
 have ha:=blend.pos h h' hx hx'
 have hb:=blend.pos h h' hy hy'
 have hm:=blend.mono h h' (support.le ha hb hx hy) (support.le ha hb hx' hy')
 rw[←support.blend_eq,support,div_self ha.ne',div_self hb.ne',
  show(3:ℚ)-1-1=1 by norm_num] at hm
 exact hm
theorem fraction(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0≤z):
  z/(blend θ x x'*blend θ y y')≤blend θ (z/(x*y)) (z/(x'*y')):=by
 have he:=mul_le_mul_of_nonneg_left (reciprocal h h' hx hx' hy hy') hz
 rw[blend.scale z,mul_one_div,mul_one_div,mul_one_div] at he
 exact he
end Aster71.Swell
end
end
/- AsterCoastCut71 -/
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
def Cut(c m n t:ℕ)(x y z r:ℚ):=
 (m:ℚ)/(x*r)+n/r+t/(y*z)<c
variable{θ x y z x' y' z' R R':ℚ}
theorem Cut.interpolate(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0<z)(hz':0<z')
  (hR:0<R)(hR':0<R')
  (h₀:Cut c m n t x y z R)(h₁:Cut c m n t x' y' z' R'):
  Cut c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R'):=by
 have hm:=fraction h h' hx hx' hR hR' (Nat.cast_nonneg m)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[blend.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' hy hy' hz hz' (Nat.cast_nonneg t)
 have hs:=add_le_add (add_le_add hm hn) ht
 rw[blend.add,blend.add] at hs
 exact hs.trans_lt (blend.lt h h' h₀ h₁)
def cutTestSpec19(c m n t x y z r:ℕ):=
 decide (923*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def cutTest(c m n t x y z r:ℕ):=
 Nat.blt (923*(m+n*x)*(y*z)+t*(x*r)) (c*(x*r)*(y*z))
end
private theorem cutTest_eq19 : cutTest = cutTestSpec19 := by
 funext c m n t x y z r
 apply Bool.eq_iff_iff.mpr
 simp only [cutTest,cutTestSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl
theorem cut_sound(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:cutTest c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/923):=by
 simp only[cutTest_eq19,cutTestSpec19,decide_eq_true_eq] at h
 have he:923*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
def both(b u a w l:ℕ):=2*l*bill b u a w
def drift(b u l:ℕ):=l*billRate b u
structure Offer(b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:923*k<y
 cap:y≤923*l
 gain:Cut (cash b u) (923*(both b u a w l+drift b u l)) (drift b u l)
  (923*both b u a w l*47215) y (y-923*k) y (y/923)
 bend:Cut (cash b u) (923*(both b u a w l+drift b u l)) (drift b u l)
  (923*both b u a w l*hazard u) y (y-923*k) e (y/923)
theorem Offer.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:Offer b u a w l e x y)(h₁:Offer b u a w l e x' y'):
  Offer b u a w l e (blend θ x x') (blend θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/923) (y'/923)=blend θ y y'/923:=by unfold blend;ring
 have hD:blend θ (y-923*x) (y'-923*x')=blend θ y y'-923*blend θ x x':=by unfold blend;ring
 constructor
 · exact(blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hY,hD] at hr
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr
end Aster71.Swell
end
end
/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{μ τ κ y:ℚ}
def nodeTestSpec19(b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 decide (923*k<y∧y≤923*l) &&
  cutTest (cash b u) (923*(m+n)) n (923*m*47215) y (y-923*k) y y &&
  cutTest (cash b u) (923*(m+n)) n (923*m*hazard u) y (y-923*k) e y
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def nodeTest(b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 (Nat.blt (923*k) (y) && Nat.ble (y) (923*l)) &&
  cutTest (cash b u) (923*(m+n)) n (923*m*47215) y (y-923*k) y y &&
  cutTest (cash b u) (923*(m+n)) n (923*m*hazard u) y (y-923*k) e y
end
private theorem nodeTest_eq19 : nodeTest = nodeTestSpec19 := by
 funext b u a w l e k y
 apply Bool.eq_iff_iff.mpr
 simp only [nodeTest,nodeTestSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl
theorem node_sound(he:0<e)(h:nodeTest b u a w l e k j=true):
  Offer b u a w l e k j:=by
 simp only[nodeTest_eq19,nodeTestSpec19,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩:=h
 have hp:=Nat.sub_pos_of_lt ha
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
 have hy:=cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
 rw[Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
 exact⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩
def Slash(c m n k:ℕ)(μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*τ*(τ-k))<c
theorem slash(hp:0<y)(he:0<e)
  (hc:Cut c (923*(m+n)) n (923*m*47215) y (y-923*k) y (y/923))
  (hd:Cut c (923*(m+n)) n (923*m*t) y (y-923*k) e (y/923)):
  Slash c m n k (923/max 47215 ((t:ℚ)*y/e)) (y/923):=by
 unfold Cut at hc hd
 have hpay:(((923*(m+n):ℕ):ℚ))/(y*(y/923))=((m:ℚ)+n)/((y/923)*(y/923)):=by
  push_cast
  ring
 rw[hpay] at hc hd
 unfold Slash
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/923-k=(y-923*k)/923:=by ring
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-923*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-923*k=0
   · simp[hz]
   · push_cast
     field_simp
theorem Offer.slope(he:0<e)(h:Offer b u a w l e k y):
  ∃κ μ τ:ℚ,47215≤κ∧0<μ∧k<τ∧τ≤l∧923=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Slash (cash b u) (both b u a w l) (drift b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47215 ((hazard u:ℚ)*y/e)
 have hk:47215≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,923/κ,y/923,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slash hy he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
end Aster71.Swell
end
end
/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Tests
variable{μ τ:ℚ}
theorem Slash.toll(hp:core b u)(hl:l<18000000)(hμ:0<μ)(hk:k<τ)
  (hh:Slash (cash b u) (both b u a w l) (drift b u l) k μ τ):
  Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
   1000000*((cash b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*τ*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*price b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*price b u (b-1) (u-2)≤1000000*x*(drift b u l:ℚ):=by
  unfold drift billRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def Suitable(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧Offer b u a w l e k y
end Aster71.Swell
end
end
/- AsterCoastBill71 -/
section
/-! Integer radii between consecutive interpolation nodes and their total contribution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
structure Node where
 step:ℕ
 level:ℕ
def march(k i x:ℕ):List Node→ℕ
 | []=>x
 | ⟨j,y⟩ :: xs=>
  if k≤j then x+(k-i)*(y-x)/(j-i) else march k j y xs
def bdr(u q i x:ℕ)(xs:List Node)(t:ℕ):=march (q*t/(6*radius u)) i x xs
def vol(a w t:ℕ):=
 let r:=t%2
 let m:=(t+6-3*r)/6
 (w+1-t)*m*(2*a+1+r+m-w)/2
def count(a w b u q t:ℕ):=
 vol a w t-(if q≤t then vol (a-b) (w-u) (t-q) else 0)
def total(a w b u q i x:ℕ)(xs:List Node):=
 Contact.loop (fun t=>count a w b u q t*bdr u q i x xs t) (w+1)
end Aster71.Swell
end
end
/- AsterCoastMarch71 -/
section
/-! Round the ordinate down and allow any cutoff up to the first tested abscissa. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}
theorem rounded(a b:ℕ)(hb:0<b):
  (a:ℚ)/b<(a/b:ℕ)+1:=by
 rw[div_lt_iff₀ (by exact_mod_cast hb:(0:ℚ)<b)]
 exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
theorem Offer.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:Offer b u a w l e i x)(h₁:Offer b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   Offer b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:blend θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold blend θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:blend θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold blend θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _
def chain(b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && nodeTest b u a w l e j y &&
   chain b u a w l e j y xs
theorem march_sound(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:chain b u a w l e i x xs=true)(ho:Offer b u a w l e i x):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1∧Offer b u a w l e s z:=by
 induction xs generalizing i x with
 | nil=>
  rw[chain,decide_eq_true_eq] at h
  exact⟨i,x,hk.trans h,by rw[march];linarith,ho⟩
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  · rename_i hkj
    exact Offer.segment he hi hx hkj ho (node_sound he hj)
  · exact ih hh (node_sound he hj)
theorem bdr_sound(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:chain b u a w l e i x xs=true)(ho:nodeTest b u a w l e i x=true):
  Suitable b u a w l e q t (bdr u q i x xs t):=by
 obtain⟨s,z,hs,hz,hh⟩:=march_sound he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h (node_sound he ho)
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 refine⟨s,z,?_,hz,hh⟩
 rw[Nat.mul_comm (6*radius u)]
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
end Aster71.Swell
end
end
/- AsterCoastRows71 -/
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Contact Biv Koala73.Geometry.Halyard71
def tails(w t:ℕ):=(sheets w).filter (fun x=>2*x.2.1+3*x.2.2.1=t)
theorem slices(a w q t:ℕ):
  (Banner.row a w q t).card =
   if q≤t then ∑x∈tails w (t-q),(a+1-prefixDegree x) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq]
   let f (x:Shape):=if Banner.tail x+q=t then 1 else 0
   have he:(Banner.row a w q t).card= ∑x∈Contact.entries a w w,f x:=by
    simp[f,Banner.row]
   rw[he,tails,sum_filter]
   refine sheet_transfer a w _ _ fun b c d s _=> ?_
   simp_rw [f,Banner.tail_eq]
   change ∑_∈range (a+1-(b+c+d)),(if 2*c+3*d+q=t then 1 else 0) =
    (if 2*c+3*d=t-q then a+1-(b+c+d) else 0)
   simp[show(2*c+3*d+q=t)=(2*c+3*d=t-q) from propext (by clear * - hq; omega)]
 · rw[ite_eq_right hq,card_eq_zero]
   exact eq_empty_of_forall_notMem fun x hx=>
    hq (by rw[←(mem_filter.mp hx).2];exact Nat.le_add_left ..)
def num(t:ℕ):=(t+6-3*(t%2))/6
def third(t i:ℕ):=t%2+2*i
def second(t i:ℕ):=(t-3*third t i)/2
def chart(w t:ℕ)(p:ℕ×ℕ):Cell:=
 (p.2,second t p.1,third t p.1,w-t-p.2)
theorem tails_mem:(b,c,d,s)∈tails w t↔b+2*c+3*d+s=w∧2*c+3*d=t:=by
 rw[tails,mem_filter,sheet_mem]
theorem parameters(hi:i<num t):2*second t i+3*third t i=t:=by
 unfold second third
 unfold num at hi
 omega
theorem tail_sum(a w t:ℕ):
  ∑x∈tails w t,(a+1-prefixDegree x) =
   ∑i∈range (num t),∑j∈range (w+1-t),(a+1-(j+second t i+third t i)):=by
 symm
 rw[←sum_product']
 refine sum_bij' (fun x _=>chart w t x) (fun y _=>(y.2.2.1/2,y.1))
  ?_ ?_ ?_ ?_ (fun _ _=>rfl)
 · rintro ⟨i,j⟩ hij
   simp only[mem_product,mem_range] at hij
   rw[chart,tails_mem]
   have he:=parameters hij.1
   exact⟨by simp only;clear * - hij he; omega,he⟩
 · rintro ⟨b,c,d,s⟩ h
   rw[tails_mem] at h
   simp only[mem_product,mem_range,num]
   refine⟨(Nat.le_div_iff_mul_le (by decide:0<6)).mpr ?_,by clear * - h; omega⟩
   have hd:t%2=d%2:=by clear * - h; omega
   clear * - h hd; omega
 · rintro ⟨i,j⟩ _
   simp only[chart,third,Prod.mk.injEq,and_true]
   omega
 · rintro ⟨b,c,d,s⟩ h
   rw[tails_mem] at h
   simp only[chart,second,third,Prod.mk.injEq,true_and]
   clear * - h; omega
end Aster71.Swell
end
end
/- AsterCoastVolume71 -/
section
/-! Sum the affine lengths of the value-coordinate fibers in each slice. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
theorem descending{f:ℕ→ℕ}(h:∀j<n,2*f j+2*j=k+(n-1)):
  2*∑j∈range n,f j=n*k:=by
 have he: ∑j∈range n,(2*f j+2*j)= ∑_∈range n,(k+(n-1)):=
  sum_congr rfl fun j hj=>h j (mem_range.mp hj)
 rw[sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑j∈range n,j),
  sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
 exact Nat.add_right_cancel he
theorem ascending(m k:ℕ):
  ∑i∈range m,(k+1+2*i)=m*(k+m):=by
 rw[sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,
  mul_comm 2 (∑i∈range m,i),sum_range_id_mul_two]
 cases m with
 | zero=>simp
 | succ m=>rw[Nat.succ_sub_one];ring
theorem cross(ha:w≤a)(hi:i<num t):
  2*(∑j∈range (w+1-t),(a+1-(j+second t i+third t i))) =
   (w+1-t)*(2*a+1+t%2-w+1+2*i):=by
 refine descending fun j hj=> ?_
 have h:=parameters hi
 have hh:third t i=t%2+2*i:=rfl
 clear * - ha hj h hh; omega
theorem volume(ha:w≤a)(t:ℕ):
  ∑x∈tails w t,(a+1-Biv.prefixDegree x)=vol a w t:=by
 rw[tail_sum]
 have he:
   2*(∑i∈range (num t),∑j∈range (w+1-t),(a+1-(j+second t i+third t i))) =
    (w+1-t)*(num t)*(2*a+1+t%2+num t-w):=by
  rw[mul_sum,sum_congr rfl (fun i hi=>cross ha (mem_range.mp hi)),←mul_sum,ascending,
   mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
 change _=(w+1-t)*(num t)*(2*a+1+t%2+num t-w)/2
 rw[←he,Nat.mul_div_cancel_left _ Dp]
theorem count_eq(ha:w≤a)(ht:w-u≤a-b)(q t:ℕ):
  Banner.increment a w b u q t=count a w b u q t:=by
 rw[Banner.increment,slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
  volume ht,count]
theorem total_eq(ha:w≤a)(ht:w-u≤a-b)(q i x:ℕ)(xs:List Node):
  ∑t∈range (w+1),Banner.increment a w b u q t*bdr u q i x xs t =
   total a w b u q i x xs:=by
 rw[total,Contact.loop_eq]
 simp_rw [count_eq ha ht]
end Aster71.Swell
end
end
/- AsterCoastChart71 -/
section
/-! Test the pole dimension and all slanted-contact nodes for a fixed terminal pair. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
def start(u:ℕ):=if u=5 then 5 else 3
structure Page(b u a w l e c:ℕ):Prop where
 floor:floorCash u≤cash b u
 small:b*a<2130706433
 labels:a≤l
 bound:l<18000000
 positive:0<e
 large:w≤a
 residual:w-u≤a-b
 supply:∀q,start u≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),Banner.increment a w b u q t*r t)≤c ∧
   ∀t≤w,Suitable b u a w l e q t (r t)
def pageTest(b u a w l e i x:ℕ)(xs:List Node):=
 decide (floorCash u≤cash b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && nodeTest b u a w l e i x && chain b u a w l e i x xs
theorem page{x:ℕ}{xs:List Node}
  (h:pageTest b u a w l e i x xs=true)
  (hs:∀q,start u≤q→ q≤u→total a w b u q i x xs≤c):
  Page b u a w l e c:=by
 simp only[pageTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩,hc⟩:=h
 refine⟨hf,hb,hl,hh,he,ha,ht,fun q hi hq=>
  ⟨bdr u q i x xs,?_,fun t hw=>bdr_sound he hq hw hc hn⟩⟩
 exact(total_eq ha ht q i x xs).le.trans (hs q hi hq)
end Aster71.Swell
end
end
/- AsterCoastReject71 -/
section
/-! A contact triangle at all regular samples contradicts the two pole budget inequalities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
end Aster71.Swell
end
end
end
section
/- AsterCoastTrace71 -/
section
/-! Construct each regular contact triangle with its own set of designated grid hits. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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
structure Trace(ρ:K →+* k) (fam:Family) (D:Polynomial k) (S:Axis k):Prop where
 positive:0<D.natDegree
 tight:D.natDegree≤923
 fits:Contact.Fits fam (131071+D.natDegree)
 sites:∀i,IsCoprime D (localX (grid ρ i))
 clean:IsCoprime D S.determinant
 residue:∀z∈fam.labels,S.residue D (ρ z) ((fam.g z).map ρ)
namespace Trace
variable(τ:Trace ρ fam D S)
include τ
theorem short:D.natDegree≤923:=τ.tight.trans (by decide)
theorem wide:D.natDegree≤923:=τ.short.trans (by decide)
theorem nonzero:D≠0:=fun he=>τ.positive.ne' (by rw[he,Polynomial.natDegree_zero])
theorem hit(hz:z∈fam.labels)(hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hv:eval (state ((fam.g z).map ρ)) H=0)
  (hr:eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0):
  ∃J:Finset I,∃δ:ℕ,J.card=178286 ∧
   Sprig.Hit (grid ρ) (word ρ fam) J μ H ((fam.g z).map ρ) (locator (grid ρ) J*D)
    (131071+D.natDegree) (178286-(131071+D.natDegree)) δ 47215:=by
 obtain⟨J,hJ,hits⟩:=chosen ρ fam hz
 have hp:((fam.g z).map ρ).natDegree≤131071+D.natDegree:=(Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
 have hs:=regular_sum (grid_inj ρ) hp hits hμ hr
 change (∑i∈J,μ i)+(131071+D.natDegree)≤altitude (131071+D.natDegree) H+J.card at hs
 have hn:=τ.short
 have hh:(∑i∈J,μ i)≤altitude (131071+D.natDegree) H+(178286-(131071+D.natDegree)):=by
  omega
 obtain⟨δ,he⟩:=Nat.exists_eq_add_of_le hh
 refine⟨J,δ,hJ,grid_inj ρ,by omega,hp,?_,hits,?_,hμ,he.symm,hv,hr⟩
 · refine(Polynomial.natDegree_mul_le ..).trans ?_
   rw[locator_degree,hJ]
   omega
 · intro i hi
   rw[Polynomial.eval_mul,(locator_eval _ _ (grid_inj ρ) i).mpr hi,zero_mul]
theorem cost_eq(ha:Biv.allowed (131071+D.natDegree)
  (altitude (131071+D.natDegree) H) m e)(hc:J.card=178286)(a:ℕ):
  limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a +
   e*(altitude (131071+D.natDegree) H+(178286-(131071+D.natDegree))) =
   m*J.card+D.natDegree*a:=by
 rw[hc,←Nat.add_sub_assoc ha.1]
 unfold limitAt
 have h:=ha.fee
 clear * - h; omega
end Trace
end Aster71.Swell
end
end
/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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
end Aster71.Swell
end
end
/- AsterCoastCorners71 -/
section
/-! Interpolate the pole surplus on the trapezoid of allowable heights and pole degrees. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Biv Banner Contact
variable{L δ i' h' k':ℕ}
def Good(b u a w l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debit l a w b u n h δ c<credit l a w b u n L h
theorem Good.linear(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:Good b u a w l m e δ c i i')(h₁:Good b u a w l m e δ c k k'):
  Good b u a w l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (sizeBox (a-b) (w-u))).add
  (OnLine.fixed p q (131071*degBox a w))).add (hh.right (derBox a w))).add
  (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (poleBox a w))
 have hs:=(((((ht.right (sizeBox a w)).add (hj.right (sizeBox (a-b) (w-u)))).add
  (OnLine.fixed p q (131071*degBox (a-b) (w-u)))).add
  (hh.right (derBox (a-b) (w-u)))).scale (l+1)).add (hh.right (poleBox (a-b) (w-u)))
 exact hr.below.strict hs hp h₀ h₁
theorem allowed_down(ha:allowed 131071 j m e)(hl:L≤j)(hh:h≤923):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem lower_line(hh:h≤923)(hline:OnLine p q 0 h 923)(hi:i=131071*b∨131994*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (131994*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071≤131994))]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤131994 by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..
theorem allowed_page(ha:allowed 131071 j m e)(hl:L≤j)(hh:h≤923):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩
theorem page_line(hh:h≤923)(hline:OnLine p q 0 h 923)(hi:i=131071*b∨131994*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (131994*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071≤131994))]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤131994 by omega)).trans hi
   rw[max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..
end Aster71.Swell
end
end
/- AsterCoastTrapezoid71 -/
section
/-! Four verified corners imply all integer heights on each step. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Biv Banner Contact
variable{L δ:ℕ}
theorem Good.trapezoid(hs:allowed 131071 j m e)
  (hi:i=131071*b∨131994*b≤ i)(hj:max i (131994*b)≤j)
  (h₀:Good b u a w l m e δ c i 0)(h₁:Good b u a w l m e δ c (max i (131994*b)) 923)
  (h₂:Good b u a w l m e δ c j 0)(h₃:Good b u a w l m e δ c j 923)
  (hh:h≤923)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  Good b u a w l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=allowed_down hs (hh₀.trans hr) hh
 have hy:=allowed_down hs le_rfl hh
 have hA:=Good.linear hp (lower_line hh hq hi) hq
  (allowed_down hs (hl.trans hr) (by decide)) hx
  (allowed_down hs hj le_rfl) h₀ h₁
 have hB:=Good.linear hp (OnLine.fixed p q j) hq
  (allowed_down hs le_rfl (by decide)) hy
  (allowed_down hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact Good.linear hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr hh) hy hA hB
def corner(b u a w l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*massFast (a-b) (w-u)+131071*degFast a w+h*derFast a w+262144*δ+c)
  +h*poleFast a w <
  (l+1)*(n*massFast a w+L*massFast (a-b) (w-u)+131071*degFast (a-b) (w-u)+
   h*derFast (a-b) (w-u))+h*poleFast (a-b) (w-u))
theorem corner_sound(ha:w≤a)(ht:w-u≤a-b)(hc:corner b u a w l m e δ c L h=true):
  Good b u a w l m e δ c L h:=by
 unfold Good
 dsimp only[debit,credit]
 rw[mass_fast ha,mass_fast ht,deg_fast ha,deg_fast ht,der_fast ha,der_fast ht,
  pole_fast ha,pole_fast ht]
 exact of_decide_eq_true hc
end Aster71.Swell
end
end
/- AsterCoastFinance71 -/
section
/-! Check a finite list of pole interpolation intervals together with its common tail budget. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Biv Banner Contact
variable{L δ:ℕ}
structure Block where
 depth:ℕ
 scale:ℕ
 top:ℕ
 charge:ℕ
def Block.passes(b u a w l d c i:ℕ)(x:Block):=
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (d≤e∧(i=131071*b∨131994*b≤ i)∧max i (131994*b)≤j ∧
  e*(j+178286-131071)+j+131071*(a-b)≤m*178286) &&
  corner b u a w l m e δ c i 0 && corner b u a w l m e δ c (max i (131994*b)) 923 &&
  corner b u a w l m e δ c j 0 && corner b u a w l m e δ c j 923 &&
  meterTest b u a w m e δ
def Funds(b u a w l d c L h:ℕ):=
 ∃m e δ,d≤e∧allowed (131071+h) L m e∧Funding b u L h l a w m e δ c
theorem Block.sound{x:Block}(p:Page b u a w l d c)
  (hx:x.passes b u a w l d c i=true)(hh:h≤923)(hl:i≤L)(hr:L≤x.top)
  (hd:(131071+h)*b≤L):
  Funds b u a w l d c L h:=by
 rcases x with ⟨m,e,j,δ⟩
 simp only[passes,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071 by clear * - hh hr; omega)
  unfold limitAt
  clear * - hk hr hv; omega
 exact⟨m,e,δ,he,allowed_down ha hr hh,meter_sound hm,p.large,p.residual,p.labels,hw,
  Good.trapezoid ha hi hj (corner_sound p.large p.residual h₀)
   (corner_sound p.large p.residual h₁) (corner_sound p.large p.residual h₂)
   (corner_sound p.large p.residual h₃) hh hl hr hd⟩
def Plan(b u:ℕ):= ∃a w l d c,Page b u a w l d c ∧
 ∀h L,h≤923→(131071+h)*b≤L→ L≤(b+u)*178286→Funds b u a w l d c L h
end Aster71.Swell
end
end
/- AsterCoastClosure71 -/
section
/-! Fund the simultaneous interpolant and eliminate all possible tails. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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
end Aster71.Swell
end
end
/- AsterCoastChord71 -/
section
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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
open Koala73.Slices Koala73.Slices.Orbit
theorem split_factor[IsAlgClosed k](hn:n≤P.natDegree):
  ∃D:Polynomial k,D∣P∧D.natDegree=n:=by
 induction n generalizing P with
 | zero=>exact⟨1,one_dvd _,Polynomial.natDegree_one⟩
 | succ n ih=>
  have hp:P.natDegree≠0:=by omega
  obtain⟨x,hx⟩:=IsAlgClosed.exists_root P (Polynomial.degree_ne_of_natDegree_ne hp)
  have he:P≠0:=fun hz=>hp (by rw[hz,Polynomial.natDegree_zero])
  obtain⟨Q,hQ⟩:=Polynomial.dvd_iff_isRoot.mpr hx
  rw[hQ] at he hn
  rw[Polynomial.natDegree_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he),
   Polynomial.natDegree_X_sub_C] at hn
  obtain⟨D,hD,hf⟩:=ih (P:=Q) (by omega)
  have hd:D≠0:=ne_zero_of_dvd_ne_zero (right_ne_zero_of_mul he) hD
  refine⟨(Polynomial.X-Polynomial.C x)*D,?_,?_⟩
  · rw[hQ]
    exact mul_dvd_mul_left _ hD
  rw[Polynomial.natDegree_mul (left_ne_zero_of_mul he) hd,
   Polynomial.natDegree_X_sub_C,hf,add_comm]
def axis(ρ:K →+* k)(F:Decoders)(V:Polynomial K)(w:K):Axis k:=
 ⟨(F 0).map ρ,(F 1-F 0).map ρ,V.map ρ,ρ w⟩
variable{B V:Polynomial K}{F:Decoders}{w₀:K}
end Aster71.Swell
end
end
/- AsterCoastRunning71 -/
section
/-! Evaluate each secant only on its own interval of rows. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
def stop(w u q j:ℕ):=min (w+1) (((j+1)*(6*radius u)-1)/q+1)
theorem stop_iff(hq:0<q)(ht:t<w+1):
  t<stop w u q j↔q*t/(6*radius u)≤j:=by
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 have hp:=Nat.mul_pos (Nat.succ_pos j) hr
 rw[stop,lt_min_iff,and_iff_right ht,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hq,
  ←Nat.lt_succ_iff (n:=j),Nat.div_lt_iff_lt_mul hr,Nat.mul_comm t q]
 simp only[Nat.succ_eq_add_one] at hp ⊢
 clear * - hp; omega
def run(a w b u q r i x:ℕ):List Node→ℕ
 | []=>Contact.loop (fun n=>count a w b u q (r+n)*x) (w+1-r)
 | ⟨j,y⟩ :: xs=>
  let s:=stop w u q j
  Contact.loop (fun n=>
   let t:=r+n
   count a w b u q t*(x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
   run a w b u q s j y xs
variable{x:ℕ}{xs:List Node}
end Aster71.Swell
end
end
/- AsterCoastGroups71 -/
section
/-! Split lengthy lists of interpolation intervals into bounded kernel checks. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
def Coverage(b u a w l d c i j:ℕ):=
 ∀h L,h≤923→(131071+h)*b≤L→i≤L→ L<j→Funds b u a w l d c L h
def pack(b u a w l d c j:ℕ):ℕ→ List Block→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.passes b u a w l d c i && pack b u a w l d c j (x.top+1) xs
theorem agree{xs:List Block}(p:Page b u a w l d c)
  (hx:pack b u a w l d c j i xs=true):Coverage b u a w l d c i j:=by
 induction xs generalizing i with
 | nil=>
  rw[pack,decide_eq_true_eq] at hx
  intro h L hh hd hl hr
  omega
 | cons x xs ih=>
  rw[pack,Bool.and_eq_true] at hx
  intro h L hh hd hl hr
  by_cases he:L≤x.top
  · exact x.sound p hx.1 hh hl he hd
  exact ih hx.2 h L hh hd (by omega) hr
theorem Coverage.join(h₀:Coverage b u a w l d c i j)(h₁:Coverage b u a w l d c j k):
  Coverage b u a w l d c i k:=by
 intro h L hh hd hl hr
 rcases lt_or_ge L j with he|he
 · exact h₀ h L hh hd hl he
 exact h₁ h L hh hd he hr
end Aster71.Swell
end
end
end
section
-- PairContact
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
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
variable{p q:ℕ}
theorem Precision.times(h:Precision α β H i)(g:Precision α β G j):
  Precision α β (H*G) (i+j):=by
 constructor
 · rw[map_mul,pow_add]
   exact mul_dvd_mul h.divides g.divides
 · rw[h.cancel,show i+j+1-i=j+1 by omega]
   exact g.next
theorem Meter.pick_exact{μ:I→ℕ}{δ:ℕ}
  (hm:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hu:∀i,μ i≤H.totalDegree+Raw.index H)
  (hg:Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  ∃F∈physical k a w w d (limitAt d (altitude d H) m e),
   ¬H∣F∧congruent (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H F:=by
 apply quotient_pick (δ:=δ) (r₀:=fun i=>m-e*μ i)
 · intro i
   obtain⟨t,ht,hb⟩:=hm.high
   have hh:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
    hm.size hm.width (hμ i) hb (show m-e*μ i-μ i≤t by omega)
    (physical k a w w d (limitAt d (altitude d H) m e)) phys_le
   have hl:=hm.localFee (μ i) (hu i)
   rw[Nat.succ_mul,←Nat.sub_sub] at hl
   exact Nat.le_of_add_le_add_right (hh.trans hl)
 · rw[IRSProfile.card_index]
   exact hg
theorem component_forced(h:Rich fam jets R H n)(g:Setup fam jets)
  (hc:IsRelPrime H G)(hb:F∈box k a w w)
  (hs:Below H.totalDegree (Raw.index H)
   (a+G.totalDegree+H.totalDegree) (w+Raw.index G+Raw.index H) n)
  (hz:∀z∈fam.labels,eval (state ((fam.g z).map ρ)) (H*G)=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 (H*G))≠0 →
   eval (state ((fam.g z).map ρ)) F=0):H∣F:=by
 by_contra hn
 have hg:G∈box k G.totalDegree (Raw.index G) (Raw.index G):=
  full_box.mpr ⟨le_rfl,le_rfl⟩
 have hn':¬ H∣F*G:=fun hd=>hn (hc.dvd_of_dvd_mul_right hd)
 refine hs.sound.not_ge (regular_section h g (mul_box hb hg) hn' ?_).le
 intro z h1 h2 h3
 rw[map_mul,mul_eq_zero]
 by_cases h4:eval (state ((fam.g z).map ρ)) G=0
 · exact Or.inr h4
 left
 apply hz _ h1
 · rw[map_mul,h2,zero_mul]
 · rw[pderiv_mul,map_add,map_mul,map_mul,h2,zero_mul]
   simpa using mul_ne_zero h3 h4
structure JointCertificate(d b u n c v p:ℕ):Prop where
 left:Below b u (251+b) (109+u) n
 right:Below c v (251+c) (109+v) p
 supply:∀L:ℕ,d*(b+c)≤L→ L≤(b+c+(u+v))*178286 →
  ∃a w m e δ,Meter (b+c) (u+v) a w m e δ∧Gain d L (b+c) (u+v) a w m e δ ∧
   Below b u (a+c+b) (w+v+u) n∧Below c v (a+b+c) (w+u+v) p
theorem joint_reject(src:Source ρ fam R E)(h:Rich fam jets R H n)
  (g:Rich fam jets R G p)(hc:IsRelPrime (toE H) (toE G))
  (hs:JointCertificate d H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p)
  (hd:d≤131994)(hf:Fits fam d):False:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178286≤altitude d H
 · exact hs.left.sound.not_ge (tall_cost h src ht hd hf).le
 by_cases hv:(G.totalDegree+Raw.index G)*178286≤altitude d G
 · exact hs.right.sound.not_ge (tall_cost g src hv hd hf).le
 have h0:=h.prime.ne_zero
 have g0:=g.prime.ne_zero
 have hdg:=totalDegree_mul_of_isDomain h0 g0
 have hix:=index_mul h0 g0
 have he:=altitude_mul h0 g0 d
 have hge:=altitude_degree d (mul_ne_zero h0 g0)
 rw[hdg] at hge
 obtain⟨a,w,m,e,δ,hm,hg,hs₁,hs₂⟩:=hs.supply _ hge (by clear * - ht hv hdg hix he; omega)
 rw[←hdg,←hix] at hm hg
 choose μ hμ using fun i=>precision_exists h.toAtom (grid ρ i) (word ρ fam i)
 choose ν₀ hν using fun i=>precision_exists g.toAtom (grid ρ i) (word ρ fam i)
 have hu (i:I):μ i+ν₀ i≤(H*G).totalDegree+Raw.index (H*G):=by
  have:=contact_bound h.toAtom (hμ i).divides
  have:=contact_bound g.toAtom (hν i).divides
  omega
 obtain⟨F,hF,hn,hr⟩:=hm.pick_exact (μ:=fun i=>μ i+ν₀ i)
  (fun i=>(hμ i).times (hν i)) hu hg
 have h0':F≠0:=fun he=>hn (he ▸ dvd_zero (H*G))
 obtain⟨x,hx⟩:=support_nonempty.mpr h0'
 have hp:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(physical_iff hp).mp hF
 have hz:∀z∈fam.labels,eval (state ((fam.g z).map ρ)) (H*G)=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 (H*G))≠0 →
   eval (state ((fam.g z).map ρ)) F=0:=by
  intro z hz h₁ h₂
  obtain⟨s,hs,ht⟩:=chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hf z hz))
   ht hs (fun i=>(hμ i).times (hν i)) hr h₁ h₂ hh
 have hc':IsRelPrime H G:=by
  apply h.prime.irreducible.isRelPrime_iff_not_dvd.mpr
  exact fun he=>(h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc) (map_dvd _ he)
 obtain⟨q⟩:=src.table
 have ha:=component_forced h q.toSetup hc' hb hs₁ hz
 have ht:=component_forced g q.toSetup hc'.symm hb hs₂ (by rw[mul_comm G];exact hz)
 exact hn (hc'.mul_dvd ha ht)
end Aster71.Contact
end
end
section
-- PairArchive
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module MvPolynomial Raw
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
variable{π:Labels k →ₗ[k] Labels k}
variable{j:ℕ}{α β:k}
theorem local_bound[CharP k 2130706433](h:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hH:j≤H.totalDegree+Raw.index H)(hp:Precision α β H j)(d n:ℕ):
  finrank k ((physical k a w w d n).map
   (modTest H α β (a-H.totalDegree) (w-Raw.index H) (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
  h.size h.width hp hb (show m-e*j-j≤t by omega)
  (physical k a w w d n) phys_le
 have hl:=h.localFee j hH
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
variable[Fintype ι]
theorem pair_reserve[CharP k 2130706433](h:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hH:∀i,μ i≤H.totalDegree+Raw.index H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  columns a w w d n≤262144*δ+finrank k (reserve pin msg (fun i=>m-e*μ i) H a w d n):=by
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w w d n)
  (W:=reserve pin msg (fun i=>m-e*μ i) H a w d n) (P:=T) f (by
   intro F hF hh
   refine in_reserve.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
   exact⟨G,hg⟩)
 rw[physical_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>local_bound h (hH i) (hp i) d n
theorem pair_archive(hh:∀P:Labels k,LC H*P∈atPole D a↔P∈atPole D a)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (reserve pin msg μ H a w d n)+
    finrank k (poleImage D l (a-H.totalDegree) (w-Raw.index H) a) ≤
   finrank k (poleImage D l a w a)+finrank k (archive pin msg μ H D π l a w d n):=by
 have hs:= @curtail_bound k _ (Labels k) _ _ (rack k l a w) (atPole D a)
  (rack k l (a-H.totalDegree) (w-Raw.index H)) (palette l (reserve pin msg μ H a w d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (pole_finite hD l a w a) (palette_finite (l:=l) (V:=reserve pin msg μ H a w d n))
 have h₃:=h₂ (fun P hP=>hp P (palette_mono le_rfl (reserve_le.trans phys_le) hP))
 have h₄:=h₃ (fun P hP=>stretch (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩) ha hw hP)
 have h₅:=h₄ hh
 rw[←palette_dim]
 exact h₅
variable[CharP k 2130706433]
theorem pair_surplus(hh:∀i,μ i≤H.totalDegree+Raw.index H)
  (hcan:∀P:Labels k,LC H*P∈atPole D a↔P∈atPole D a)(hD:0<D.natDegree)
  (ha:w≤a)(hw:w-Raw.index H≤a-H.totalDegree)(hl:a≤l)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:Meter H.totalDegree (Raw.index H) a w m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
   credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (archive pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lower a w (131071+h) (n+h*a)
 have h₂:=residual_columns hn (w-u) h
 have h₃:=full_rank hD ha le_rfl hl
 have h₄:=full_rank hD hw (Nat.sub_le _ _) hl
 have h₅:=pair_reserve hM hh hf hc (131071+h) (n+h*a)
 have h₆:=pair_archive hcan hD hM.size hM.width hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
  (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
  (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg
theorem cancel_pair_pole(hH:Raw.Atom R H)(hG:Raw.Atom R G)(hD:D≠0)(P:Labels k):
  LC (H*G)*P∈atPole D a↔P∈atPole D a:=by
 rw[map_mul,mul_assoc,pole_cancel hH hD,pole_cancel hG hD]
theorem archive_factor(hh:H≠0)(hg:G≠0)
  (ha:H.totalDegree+G.totalDegree≤a)(hw:Raw.index H+Raw.index G≤w)
  (hP:P∈archive pin msg μ (H*G) D π l a w d n):
  P∈archive pin msg μ H D π l a w d n:=by
 obtain⟨hb,Q,hq,he⟩:=in_archive.mp hP
 refine in_archive.mpr ⟨palette_mono le_rfl ?_ hb,LC G*Q,?_,?_⟩
 · intro F hF
   obtain⟨h₁,h₂⟩:=in_reserve.mp hF
   refine in_reserve.mpr ⟨h₁,fun i=> ?_⟩
   obtain⟨W,hW⟩:=h₂ i
   exact⟨G*W,by rw[←mul_assoc];exact hW⟩
 · rw[totalDegree_mul_of_isDomain hh hg,Raw.index_mul hh hg,←Nat.sub_sub,←Nat.sub_sub] at hq
   exact stretch (H:=G) (full_box.mpr ⟨le_rfl,le_rfl⟩) (by omega) (by omega) hq
 · rwa[←mul_assoc,←map_mul]
end Aster71.Banner
end
end
section
-- PairLayer
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
variable{η:ι→ℕ}{t:ℕ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem stair_cancel(hl:Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
  (hd:D≠0)(hz:D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (hx:x.degree≤n)(h₁:g*x.degree+D.natDegree*i≤r)(h₂:ε*x.degree≤e):
  (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0:=by
 by_contra he
 have ht:=trial_height hl.depth hx
  (hl.height_all ctx.degree ctx.reach (by rw[locator_degree,ctx.count])) hhp z i he
 have hg:=label_grid hp z i
 have hv:=pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp i
 have hu (j) (hj:j∈J):localX (pin j)^(m-e*(μ j+η j)) ∣
   (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x:=by
  obtain⟨G,hG⟩:=hg j
  exact trial_grid hl.depth hx
   (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
 let ϑ:=δ+(t-∑i∈J,η i)
 have hx₀:(∑i∈J,(μ i+η i))+ϑ=altitude d H+t+γ:=by
  have hh:=ctx.mass
  rw[sum_add_distrib]
  unfold ϑ
  clear * - hm hh; omega
 have hh:=Nat.mul_le_mul_left ε (show δ≤ϑ by unfold ϑ;omega)
 have hv':=Nat.mul_le_mul_right x.degree (Nat.add_le_add_left hh g)
 exact root_credit _ _ _ _ _ _ _ _ _ _ hx₀ hb
  (sum_shortfall J (fun i=>μ i+η i) e m)
  (trial_roots hd ctx.inj hs he hu hv) (ht.trans_le (Nat.add_le_add_left hv' _)) h₁ h₂
theorem stair_here(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)):=by
 obtain⟨A,Q,hl⟩:=ctx.lift hh he j
 refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.stair_cancel hl hd hz' hs hc hr hp hhp hm hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem stair_triangle(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b)(hhp:T∈retain H l a w d b r)
  (hm:(∑i∈J,η i)≤t)
  (hb:b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e):
  project k φ T∈touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 rw[touch_iff,label_coeff,germ_iff]
 exact ctx.stair_here hz hφ hh he hd hz' hs hc hr hp hhp hm hb h₁ h₂
end Hit
end Aster71.Sprig
end
end
section
section FacetCurve
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {θ x y z x' y' z' R R':ℚ}
-- Split the discrete collision charge into two convex terms.
def Turn (c m n t:ℕ) (x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(20*923*t/((38*y+78*923*x)*z)+(923/2:ℚ)*t/(y*z))<c
theorem Turn.interpolate (h:0≤θ) (h':θ≤1)
  (hx:0<x) (hx':0<x') (hy:0<y) (hy':0<y') (hz:0<z) (hz':0<z')
  (hR:0<R) (hR':0<R')
  (h₀:Turn c m n t x y z R) (h₁:Turn c m n t x' y' z' R'):
  Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R'):=by
 have hT:blend θ (38*y+78*923*x) (38*y'+78*923*x') =
   38*blend θ y y'+78*923*blend θ x x':=by unfold blend;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[blend.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<38*y+78*923*x by positivity)
  (show 0<38*y'+78*923*x' by positivity) hz hz' (show(0:ℚ)≤20*923*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(923/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,blend.add,blend.add,blend.add] at hs
 exact hs.trans_lt (blend.lt h h' h₀ h₁)
theorem turn_sound (hi:0< i) (he:0<e) (hj:923*i<j)
  (h:cutTest c (923*(m+n)) n (39*923*t*j) j (j-923*i) ((38*j+40*923*i)*e) j=true):
  Turn c m n t i (j-923*i) e (j/923):=by
 have hs:=cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(38*j+40*923*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(923:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold Turn
 rw[show((923:ℚ)*(m+n))/(j*(j/923))=((m:ℚ)+n)/((j/923)*(j/923)) by ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(38:ℚ)*(j-923*i)+78*923*i=38*j+40*923*i by ring]
 field_simp
<;>ring
structure OfferF (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:923*k<y
 cap:y≤923*l
 gain:Cut (cash b u) (923*(both b u a w l+drift b u l)) (drift b u l)
  (39*923*both b u a w l*47215) y (y-923*k) (38*y+40*923*k) (y/923)
 bend:Turn (cash b u) (both b u a w l) (drift b u l)
  (both b u a w l*hazard u) k (y-923*k) e (y/923)
theorem OfferF.interpolate (h:0≤θ) (h':θ≤1) (he:0<e)
  (h₀:OfferF b u a w l e x y) (h₁:OfferF b u a w l e x' y'):
  OfferF b u a w l e (blend θ x x') (blend θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/923) (y'/923)=blend θ y y'/923:=by unfold blend;ring
 have hD:blend θ (y-923*x) (y'-923*x')=blend θ y y'-923*blend θ x x':=by unfold blend;ring
 constructor
 · exact blend.pos h h' hx hx'
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hZ:blend θ (38*y+40*923*x) (38*y'+40*923*x')=
     38*blend θ y y'+40*923*blend θ x x':=by unfold blend;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<38*y+40*923*x by positivity) (show 0<38*y'+40*923*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hZ,hY,hD] at hr
 · have hr:=Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr
def nodeTestFSpec19 (b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 decide (0<k∧923*k<y∧y≤923*l) &&
  cutTest (cash b u) (923*(m+n)) n (39*923*m*47215) y (y-923*k) (38*y+40*923*k) y &&
  cutTest (cash b u) (923*(m+n)) n (39*923*(m*hazard u)*y) y (y-923*k) ((38*y+40*923*k)*e) y
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def nodeTestF (b u a w l e k y:ℕ):=
 let m:=both b u a w l
 let n:=drift b u l
 (Nat.blt (0) (k) && (Nat.blt (923*k) (y) && Nat.ble (y) (923*l))) &&
  cutTest (cash b u) (923*(m+n)) n (39*923*m*47215) y (y-923*k) (38*y+40*923*k) y &&
  cutTest (cash b u) (923*(m+n)) n (39*923*(m*hazard u)*y) y (y-923*k) ((38*y+40*923*k)*e) y
end
private theorem nodeTestF_eq19 : nodeTestF = nodeTestFSpec19 := by
 funext b u a w l e k y
 apply Bool.eq_iff_iff.mpr
 simp only [nodeTestF,nodeTestFSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl
theorem node_soundF (he:0<e) (h:nodeTestF b u a w l e k j=true):
  OfferF b u a w l e k j:=by
 simp only[nodeTestF_eq19,nodeTestFSpec19,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*923*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩
def SlashF (c m n k:ℕ) (μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.shiftWidth μ τ k*(τ-k))<c
theorem slashF (hk:(0:ℚ)<k) (hp:923*k<y) (he:0<e)
  (hc:Cut c (923*(m+n)) n (39*923*m*47215) y (y-923*k) (38*y+40*923*k) (y/923))
  (hd:Turn c m n (m*t) (k:ℚ) (y-923*k) e (y/923)):
  SlashF c m n k (923/max 47215 ((t:ℚ)*y/e)) (y/923):=by
 unfold Cut at hc
 have hpay:(((923*(m+n):ℕ):ℚ))/(y*(y/923))=((m:ℚ)+n)/((y/923)*(y/923)):=by
  push_cast
  ring
 rw[hpay] at hc
 unfold Turn at hd
 unfold SlashF
 have hh:0<y:=by linarith only [hk,hp]
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/923-k=(y-923*k)/923:=by ring
 have hsmall:(923:ℚ)/max 47215 ((t:ℚ)*y/e)≤1/46:=by
  have hm:(47215:ℚ)≤ max 47215 ((t:ℚ)*y/e):=le_max_left ..
  rw[div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only[hm]
 rw[show(38:ℚ)*(y-923*k)+78*923*k=38*y+40*923*k by ring] at hd
 rw[Gauge.shiftWidth,ite_eq_left hsmall,Gauge.discreteWidth,hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   push_cast
   field_simp
  <;>ring
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   push_cast
   field_simp
  <;>ring
theorem OfferF.slope (he:0<e) (h:OfferF b u a w l e k y):
  ∃κ μ τ:ℚ,47215≤κ∧0<μ∧k<τ∧τ≤l∧923=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   SlashF (cash b u) (both b u a w l) (drift b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47215 ((hazard u:ℚ)*y/e)
 have hk:47215≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,923/κ,y/923,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
open Tests
variable {μ τ:ℚ}
theorem SlashF.toll (hp:core b u) (hl:l<18000000) (hμ:0<μ) (hk₀:0<k) (hk:k<τ)
  (hh:SlashF (cash b u) (both b u a w l) (drift b u l) k μ τ):
  Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
   1000000*((cash b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.shiftWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*price b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*price b u (b-1) (u-2)≤1000000*x*(drift b u l:ℚ):=by
  unfold drift billRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def SuitableF (b u a w l e q t r:ℕ):= ∃(k:ℕ) (y:ℚ),
 q*t<6*radius u*(k+1)∧y<r+1∧OfferF b u a w l e k y
end Aster71.Swell
end
end FacetCurve
section FacetChain
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {x y:ℕ} {xs:List Node}
theorem OfferF.segment (he:0<e) (hi:i<j) (hx:x≤y) (hk:k≤j)
  (h₀:OfferF b u a w l e i x) (h₁:OfferF b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   OfferF b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:blend θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold blend θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:blend θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold blend θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _
end Aster71.Swell
end
end FacetChain
section MixedChain
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable {x y:ℕ} {xs:List Node}
def pairTest (b u a w l e i x j y:ℕ):=
 (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
 (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)
def chainMix (b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && pairTest b u a w l e i x j y &&
   chainMix b u a w l e j y xs
theorem march_mix (he:0<e) (hk:k≤u*w/(6*radius u))
  (h:chainMix b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (Offer b u a w l e s z∨OfferF b u a w l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (node_sound he) (node_soundF he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def Mixed (b u a w l e q t r:ℕ):=
 Suitable b u a w l e q t r∨SuitableF b u a w l e q t r
theorem bdr_mix (he:0<e) (hq:q≤u) (ht:t≤w)
  (h:chainMix b u a w l e i x xs=true):
  Mixed b u a w l e q t (bdr u q i x xs t):=by
 obtain⟨s,z,hs,hz,hh⟩:=march_mix he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
 have hr:0<6*radius u:=by unfold radius;split<;>decide
 have hx:q*t<6*radius u*(s+1):=by
  rw[Nat.mul_comm (6*radius u)]
  exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)
def pageMix (b u a w l e i x:ℕ) (xs:List Node):=
 decide (floorCash u≤cash b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && chainMix b u a w l e i x xs
end Aster71.Swell
end
end MixedChain
end
section
-- PairMotion
section PairMotion
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
variable{η:ι→ℕ}{t:ℕ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
end Hit
end Aster71.Sprig
end
end PairMotion
section PairStair
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{μ bdr:ℕ→ℕ}
theorem stair[Module.Finite k V](hz:faithful H E z)(hv:V≤physically k l a w d n)
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*μ t)
  (hV:∀P∈V,z P∈cap (w+1))
  (hg: ∑t∈range (w+1),μ t*bdr t≤c)
  (hx:∀t≤w,∀y∈fleet E z (layer V H l a w d n (bdr t)),y∈cap (t+1)→y=0):
  finrank k V≤(l+1)*c+finrank k (layer V H l a w d n (bdr w)) ∧
   ∀P∈layer V H l a w d n (bdr w),LC H∣P:=by
 have hr:∀t≤w,Disjoint (fleet E z (layer V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈layer V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*μ t) bdr r≤(l+1)*c:=by
  apply(due_total ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have ht:=layer_bill (V:=V) hz (fun r (_:r<bdr w)=>fleet_limit h₀ hc hf hm hV hr r)
 rw[layer_start hv] at ht
 exact⟨ht.trans (Nat.add_le_add_right hh _),hs⟩
theorem product_stop[Module.Finite k V]{U W:Submodule k (Labels k)}
  (hv:V≤physically k l a w d n)(hu:U≤V)(hw:W≤U)
  (ht:IsRelPrime H G)
  (hx:finrank k V≤(l+1)*c+finrank k U∧ ∀P∈U,LC H∣P)
  (hy:finrank k U≤(l+1)*e+finrank k W∧ ∀P∈W,LC G∣P):
  finrank k V≤(l+1)*(c+e)+(l+1)*columns (a-(H*G).totalDegree) (w-Raw.index (H*G))
   (w-Raw.index (H*G)) d (n-Raw.altitude d (H*G)):=by
 have hz:∀P∈layer W (H*G) l a w d n 0,LC (H*G)∣P:=by
  intro P hP
  rw[Polynomial.C_dvd_iff_dvd_coeff]
  exact fun i=>ht.mul_dvd ((Polynomial.C_dvd_iff_dvd_coeff H P).mp (hx.2 P (hw hP.1)) i)
   ((Polynomial.C_dvd_iff_dvd_coeff G P).mp (hy.2 P hP.1) i)
 have he:=hw.trans (hu.trans hv)
 have hb:=layer_stop he hz
 rw[layer_start he] at hb
 rw[Nat.mul_add,add_assoc]
 exact hx.1.trans (Nat.add_le_add_left (hy.1.trans (Nat.add_le_add_left hb _)) _)
end Aster71.Banner
end
end PairStair
end
section
-- PairTrace
section PairTrace
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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
variable{G:Form k}{η:I→ℕ}{V:Submodule k (Labels k)}
def visible(H G:MvPolynomial Coord E)(J:K→ Coord→E)(Z₀:Finset K):=
 (clearSet H J Z₀).filter fun z=>eval (J z) G≠0
theorem Trace.stair(τ:Trace ρ fam D S)(hu:Raw.index H≤8)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hη:∀i,Precision (grid ρ i) (word ρ fam i) G (η i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
  (hb:b=limitAt (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
  (hV:V≤archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
   (S.swap l) l a w (131071+D.natDegree) b)
  (hy:y∈fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r))
  (hz:z∈visible (toE H) (toE G) jets (hits fam jets H))
  (h₁:47215*j+D.natDegree*i≤r)(h₂:hazard (Raw.index H)*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz₀,hg⟩:=mem_filter.mp hz
 obtain⟨hz',hr⟩:=mem_filter.mp hz₀
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hε:hazard (Raw.index H)=1∧Raw.index H≤5∨hazard (Raw.index H)=2:=by
  unfold hazard
  split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 have hm:(∑i∈J,η i)≤altitude (131071+D.natDegree) G:=by
  refine(roots_bound (grid_inj ρ) (mt read_zero.mpr hg)
   (μ:=η) (J:=J) ?_).trans (read_degree ctx.degree G)
  exact fun i hi=>read_order (ctx.hits i hi) (hη i).divides
 have he:b+e*(altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G+
   (178286-(131071+D.natDegree)))=m*J.card+D.natDegree*a:=by
  rw[hb,hc,←Nat.add_sub_assoc ha.1]
  unfold limitAt
  have:=ha.fee
  clear * - this; omega
 apply(show fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r) ≤
  Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) from ?_) hy
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 exact ctx.stair_triangle hne hzero hu hε τ.nonzero (dvd_mul_left ..)
  (fun i _=>τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂
end Aster71.Swell
end
end PairTrace
section PairSample
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{G:MvPolynomial Coord E}
def Allows(b u c v n p:ℕ):=
 720*(1000000*(p+4))+Tests.fee b u b u+Tests.fee b u c v≤720*n
instance:Decidable (Allows b u₁ c a n p):=by unfold Allows;infer_instance
theorem visible_price(hh:Full family J H b u₁ I₀)(g:Setup family J)
  (hf:G∈flat.frame E c a)(hn:¬ H∣G)
  (ha:Allows b u₁ c a n p)(hi:n<I₀.card):
  1000000*((p:ℚ)+4)<(visible H G J I₀).card:=by
 have hs:=hh.singular g
 let T:=(clearSet H J I₀).filter fun z=>eval (J z) G=0
 have ht:(T.card:ℚ)≤ slice b u₁ c a:=by
  rcases T.eq_empty_or_nonempty with h|h
  · rw[h,card_empty,Nat.cast_zero]
    exact slice_pos hh.low hh.small c a
  have sub:T⊆I₀:=(filter_subset _ _).trans (filter_subset _ _)
  exact(hh.restrict sub h).intersection g hf hn (fun z hz=>(mem_filter.mp hz).2)
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ) +
   (clearSet H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have hd:(T.card:ℚ)+(visible H G J I₀).card=(clearSet H J I₀).card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=clearSet H J I₀)
   (fun z=>eval (J z) G=0)
 have hq:720*(1000000*((p:ℚ)+4))+(Tests.fee b u₁ b u₁:ℚ)+
   Tests.fee b u₁ c a≤720*(n:ℚ):=by unfold Allows at ha;exact_mod_cast ha
 rw[fee_eq,fee_eq] at hq
 unfold Layers.discard at hs
 linarith only[hs,ht,hc,hd,hq,(Nat.cast_lt.mpr hi:(n:ℚ)<I₀.card)]
def plainHorizontal(b u:ℕ):=if u=5 then max 4 (b-1) else max (2*(b-1)) ((33*(2*u-5)+19)/20)
def admitted(_b u:ℕ):=3≤u∧u≤8
instance:Decidable (admitted b u₁):=by unfold admitted;infer_instance
theorem admitted.bounds(hp:admitted b u₁):
  3≤u₁∧0<vertical u₁∧vertical u₁<plainHorizontal b u₁ ∧
  b-1≤plainHorizontal b u₁∧u₁-3+1≤vertical u₁ ∧
   (u₁≠5→2*(b-1)≤plainHorizontal b u₁∧2*(u₁-3)+1≤vertical u₁):=by
 unfold admitted at hp
 unfold plainHorizontal vertical
 split<;>omega
def plainPrice(b u a w:ℕ):ℚ:=
 117717^2*Census.mixed (plainHorizontal b u) (vertical u) b u a w
theorem Tile.plain_eq(hx:Tile B₁ (plainHorizontal b u₁) (vertical u₁))(a w:ℕ):
  ticket B₁ 6 b u₁ (117717^2) a w=plainPrice b u₁ a w:=by
 unfold ticket Aster71.Layers.charge plainPrice
 rw[hx.x,hx.y]
 unfold Census.mixed
 push_cast
 ring
theorem ordinary_rates(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hp:admitted b u₁)(hx:Tile B₁ (plainHorizontal b u₁) (vertical u₁))
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  B₁.Scene H I₀ J (fun _=>1) ((117717:ℚ)^2/6^2) (117717/6):=by
 obtain⟨_,_,_,hs,_,hg⟩:=hp.bounds
 have hm:=h.model hx.toRoom
 by_cases hu:u₁=5
 · subst u₁
   obtain⟨ha,hb⟩:=simple_surface hm g hx hs h.inside h.vanishes he
   refine⟨h.prime,hx.toStandard,?_,?_,hb,ha,by positivity,by positivity⟩
   · intro z hz
     rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
   · simpa using card_pos.mpr h.nonempty
 obtain⟨h₃,h₄⟩:=hg hu
 have hB:Band B₁ H b u₁ (plainHorizontal b u₁) (vertical u₁) 6:=
  ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
 have hj:=g.jets.sub h.inside (le_refl 3)
 rw[g.base_eq] at hj
 exact hB.unit g.rates (by decide) hj h.vanishes h.nonempty
theorem plain_select(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:1000000*((p:ℚ)+4)<I₀.card)(hp:admitted b u₁)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*1*(k+1))
  (hslant:∀z∈I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((p:ℚ)+4)<sharpened l k μ τ (plainPrice b u₁ a w)
   (plainPrice b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨hu₀,hv₀,hs,_,_,_⟩:=hp.bounds
 obtain⟨B,hB⟩:=tile hv₀ hs
 have hT:=ordinary_rates hh g hp hB he
 obtain⟨v,hSet⟩:=has_setting (A₀:=((117717:ℚ)^2)) (l₀:=6) hφ hf
  (hh.model hB.toRoom) (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
 have hv:=Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.plain_eq,hB.plain_eq] at hsum
 exact lt_of_lt_of_le hn hsum
end Aster71.Swell
end
end PairSample
end
section
-- PairPrefix
section PairPrefix
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable{a b p q c d e i j k l m n r s t u v w x y:ℕ}
theorem volume_twice(ha:w≤a)(t:ℕ):
  2*vol a w t=(w+1-t)*(num t)*(2*a+1+t%2+num t-w):=by
 rw[←volume ha,tail_sum,mul_sum,sum_congr rfl (fun i hi=>cross ha (mem_range.mp hi)),
  ←mul_sum,ascending,mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
theorem row_balance(ha:w≤a)(hj:j+1≤w)(ht:t≤j+1):
  2*vol a w t+(w-(j+1))*(vol (a-1) j t+vol (a-(w-(j+1))) j t) =
  2*vol (a-(w-(j+1))) (j+1) t+
   (w-(j+1))*(vol a (j+1) t+vol (a-(w-(j+1))+1) (j+1) t):=by
 let d:=w-(j+1)
 let x:=a-d
 let y:=x-j
 let z:=j+1-t
 have hx:j+1≤x:=by unfold x d;clear * - ha hj ht; omega
 have hw:w=j+1+d:=by unfold d;omega
 have ha':a=x+d:=by unfold x d;clear * - ha ht hw; omega
 change 2*vol a w t+d*(vol (a-1) j t+vol x j t) =
  2*vol x (j+1) t+d*(vol a (j+1) t+vol (x+1) (j+1) t)
 apply Nat.eq_of_mul_eq_mul_left (by decide:0<2)
 rw[mul_add,←mul_assoc,mul_comm 2 2,mul_assoc,volume_twice ha,
  mul_left_comm 2 d,mul_add 2 (vol _ _ _),volume_twice (by clear * - ha hj hw ha'; omega),volume_twice (by omega),
  mul_add 2,volume_twice (by omega),mul_left_comm 2 d,
  mul_add 2 (vol _ _ _),volume_twice (by omega),volume_twice (by omega)]
 rw[show w+1-t=z+d+1 by unfold z;clear * - hj ht hw; omega,
  show j+1+1-t=z+1 by unfold z;clear * - ht; omega,
  show j+1-t=z by rfl,
  show 2*a+1+t%2+num t-w=x+y+d+t%2+num t by unfold y;clear * - hj ht hx hw ha'; omega,
  show 2*(a-1)+1+t%2+num t-j=x+y+2*d-1+t%2+num t by unfold y;clear * - ha hj ht hx hw ha'; omega,
  show 2*x+1+t%2+num t-j=x+y+1+t%2+num t by unfold y;clear * - ht hx; omega,
  show 2*x+1+t%2+num t-(j+1)=x+y+t%2+num t by unfold y;clear * - ht hx; omega,
  show 2*a+1+t%2+num t-(j+1)=x+y+2*d+t%2+num t by unfold y;clear * - hj ht hx hw ha'; omega,
  show 2*(x+1)+1+t%2+num t-(j+1)=x+y+2+t%2+num t by unfold y;clear * - ht hx; omega,
  show x+y+2*d-1=x+(y-1)+2*d by unfold y;clear * - ha hj hx hw ha'; omega]
 generalize hy:y-1=i
 have he:y=i+1:=by unfold y at *;clear * - hx hy; omega
 rw[he]
 ring
theorem volume_prefix(ha:w≤a)(j:ℕ):
  (strip a w j).card= ∑t∈range j,vol a w t:=by
 induction j with
 | zero=>simp[strip]
 | succ j ih=>
  have h:=row_split a w 0 j
  rw[slices,ite_eq_left (Nat.zero_le j),Nat.sub_zero,volume ha] at h
  rw[sum_range_succ,←ih]
  exact h
theorem strip_all(ha:w≤a):(strip a w (w+1)).card=massFast a w:=by
 rw[←mass_fast ha,sizeBox]
 refine congrArg Finset.card (filter_true_of_mem ?_)
 intro x hx
 rw[tail_eq]
 rw[entry,ord_eq] at hx
 omega
theorem strip_more(ha:w≤a)(hj:w≤j):
  (∑t∈range (j+1),vol a w t)=massFast a w:=by
 rw[←volume_prefix ha,←strip_all ha]
 congr 1
 ext x
 rw[strip_mem,strip_mem,tail_eq,ord_eq]
 omega
def prefixMass(a w j:ℕ):=
 let d:=w-j
 (2*massFast (a-d) j+d*(massFast a j+massFast (a-d+1) j)
  -d*(massFast (a-1) (j-1)+massFast (a-d) (j-1)))/2
theorem prefix_eq(ha:w≤a)(hj:j≤w)(hp:0<j):
  (strip a w (j+1)).card=prefixMass a w j:=by
 cases j with
 | zero=>omega
 | succ j=>
  have h:=sum_congr (s₁:=range (j+1+1)) rfl
   (fun t ht=>row_balance ha hj (Nat.le_of_lt_succ (mem_range.mp ht)))
  simp only[sum_add_distrib,←mul_sum] at h
  rw[strip_more (by omega:j≤a-1) (by omega),
    strip_more (by omega:j≤a-(w-(j+1))) (by omega),
    strip_more (by omega:j+1≤a-(w-(j+1))) le_rfl,
    strip_more (by omega:j+1≤a) le_rfl,
    strip_more (by omega:j+1≤a-(w-(j+1))+1) le_rfl] at h
  rw[volume_prefix ha,prefixMass,Nat.succ_sub_one, ←h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
end Aster71.Swell
end
end PairPrefix
section PairTiers
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable{a b p q c d e i j k l m n r s t u v w x y:ℕ}
variable{z:ℕ}
theorem row_sum(a w q j:ℕ):
  (∑t∈range j,(Banner.row a w q t).card)=(strip a w (j-q)).card:=by
 induction j with
 | zero=>simp[strip]
 | succ j ih=>rw[sum_range_succ,ih,row_split]
theorem inc_sum(hf:∀t,(Banner.row (a-b) (w-u) q t).card≤(Banner.row a w 0 t).card)(j:ℕ):
  (∑t∈range j,increment a w b u q t) =
   (strip a w j).card-(strip (a-b) (w-u) (j-q)).card:=by
 have he:=sum_congr (s₁:=range j) rfl (fun t _=>
  show increment a w b u q t+(Banner.row (a-b) (w-u) q t).card=(Banner.row a w 0 t).card from
   Nat.sub_add_cancel (hf t))
 rw[sum_add_distrib,row_sum,row_sum,Nat.sub_zero] at he
 omega
theorem strip_mono(a w:ℕ)(h:i≤ j):
  (strip a w i).card≤(strip a w j).card:=
 card_le_card (fun _ hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le
  (mem_filter.mp hx).2 h⟩)
theorem inc_full(hf:∀t,(Banner.row (a-b) (w-u) q t).card≤(Banner.row a w 0 t).card)
  (ha:w≤a)(hr:w-u≤a-b)(hq:q≤u)(hu:u≤w):
  (∑t∈range (w+1),increment a w b u q t)≤ massFast a w-massFast (a-b) (w-u):=by
 rw[inc_sum hf,strip_all ha,←strip_all hr]
 exact Nat.sub_le_sub_left (strip_mono _ _ (by clear * - hq hu; omega)) _
theorem piece_sum(f:ℕ→ℕ)(hi:i≤w)(c:ℕ):
  (∑t∈range (w+1),f t*(if t≤ i then c else 0)) =
   (∑t∈range (i+1),f t)*c:=by
 have he:(range (w+1)).filter (fun t=>t≤ i)=range (i+1):=by
  ext t;simp only[mem_filter,mem_range];omega
 simp_rw [mul_ite,mul_zero]
 rw[←sum_filter,he,sum_mul]
structure Tiers where
 cap:ℕ
 z:ℕ
 levels:List (ℕ×ℕ)
namespace Tiers
def cost(h:Tiers)(_a _w _b _u _i _j:ℕ):=h.cap
def stop(w u q k:ℕ):=min (w-u) ((6*k+5)/q)
def first(z:ℕ):List (ℕ×ℕ)→ℕ
 | []=>z
 | p::_=>p.2
def feeAt(w u z q t:ℕ):List (ℕ×ℕ)→ℕ
 | []=>z
 | p::ps=>if t≤ stop w u q p.1 then p.2 else feeAt w u z q t ps
def rowFee(h:Tiers)(w u q t:ℕ):=feeAt w u h.z q t h.levels
def rebate(a w b u z q:ℕ):List (ℕ×ℕ)→ℕ
 | []=>0
 | p::ps=>
  let s:=stop w u q p.1
  (if q<s then (prefixMass a w s-prefixMass (a-b) (w-u) (s-q))*(first z ps-p.2)
   else 0)+rebate a w b u z q ps
def valid(z:ℕ):List (ℕ×ℕ)→Bool
 | []=>true
 | p::ps=>decide (p.2≤first z ps) && valid z ps
theorem lowFee{ps:List (ℕ×ℕ)}(hv:valid z ps):
  first z ps≤feeAt w u z q t ps:=by
 induction ps with
 | nil=>exact le_rfl
 | cons p ps ih=>
  simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  rw[feeAt,first]
  split
  · exact le_rfl
  exact hv.1.trans (ih hv.2)
theorem savings{ps:List (ℕ×ℕ)}
  (hf:∀t,(Banner.row (a-b) (w-u) q t).card≤(Banner.row a w 0 t).card)
  (ha:w≤a)(hr:w-u≤a-b)(hq:3≤q)(hu:q≤u)(huw:u≤w)
  (hv:valid z ps):
  (∑t∈range (w+1),increment a w b u q t*feeAt w u z q t ps) +
   rebate a w b u z q ps≤(massFast a w-massFast (a-b) (w-u))*z:=by
 induction ps with
 | nil=>
  simp only[rebate,feeAt,add_zero,←sum_mul]
  exact Nat.mul_le_mul_right _ (inc_full hf ha hr hu huw)
 | cons p ps ih=>
  simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  let s:=stop w u q p.1
  have hs:s≤w-u:=min_le_left ..
  let g:=first z ps-p.2
  let f:=increment a w b u q
  have h₁:=sum_le_sum (s:=range (w+1)) (fun t _=>
   show f t*feeAt w u z q t (p::ps)+f t*(if t≤s then g else 0) ≤
    f t*feeAt w u z q t ps by
    rw[←mul_add,feeAt]
    have ht:=lowFee (w:=w) (u:=u) (t:=t) (q:=q) hv.2
    change f t*((if t≤s then p.2 else _)+_)≤_
    apply Nat.mul_le_mul_left
    unfold g
    split<;>omega)
  rw[sum_add_distrib,piece_sum f (by omega:s≤w)] at h₁
  have h₂:=ih hv.2
  rw[rebate]
  unfold f g s at h₁
  split
  · rename_i h
    have he:prefixMass a w s-prefixMass (a-b) (w-u) (s-q) =
      ∑t∈range (s+1),increment a w b u q t:=by
     change q<s at h
     rw[inc_sum hf,←prefix_eq ha (by omega) (by omega),
      ←prefix_eq hr (by omega) (by omega),show s+1-q=s-q+1 by clear * - h; omega]
    unfold s at he
    rw[he]
    clear * - h₁ h₂; omega
  · clear * - h₁ h₂; omega
end Tiers
end Aster71.Swell
end
end PairTiers
section PairBill
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
def plainGross(b u a w:ℕ):ℕ:=
 let s:=plainHorizontal b u
 let t:=vertical u
 117717^2*t*((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)
def plainBill(b u a w:ℕ):ℕ:=(plainGross b u a w+35999999)/36000000
def plainBillRate(b u:ℕ):=plainBill b u (b-1) (u-2)
theorem plainGross_identity(ht:vertical u₁≤plainHorizontal b u₁)(a w:ℕ):
  (plainGross b u₁ a w:ℚ)=36*plainPrice b u₁ a w:=by
 have he:11*u₁*w*vertical u₁ ≤
   (6*u₁*a+6*w*b)*vertical u₁+12*u₁*w*plainHorizontal b u₁:=by
  refine(Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold plainGross plainPrice
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold Census.mixed
 push_cast
 ring
theorem plainPrice_le(hp:admitted b u₁)(a w:ℕ):
  plainPrice b u₁ a w≤1000000*(plainBill b u₁ a w:ℚ):=by
 have he:=plainGross_identity hp.bounds.2.2.1.le a w
 have hh:(plainGross b u₁ a w:ℚ)≤36000000*(plainBill b u₁ a w:ℚ):=by
  exact_mod_cast (show plainGross b u₁ a w≤36000000*plainBill b u₁ a w by unfold plainBill;omega)
 linarith only[he,hh]
variable{u:ℕ}
def plainBoth(b u a w l:ℕ):=2*l*plainBill b u a w
def plainDrift(b u l:ℕ):=l*plainBillRate b u
structure plainOffer(b u a w l e p:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:923*k<y
 cap:y≤923*l
 gain:Cut p (923*(plainBoth b u a w l+plainDrift b u l)) (plainDrift b u l)
  (39*923*plainBoth b u a w l*47215) y (y-923*k) (38*y+40*923*k) (y/923)
 bend:Turn p (plainBoth b u a w l) (plainDrift b u l)
  (plainBoth b u a w l*hazard u) k (y-923*k) e (y/923)
def plainNodeTestSpec19(b u a w l e p k y:ℕ):=
 let m:=plainBoth b u a w l
 let n:=plainDrift b u l
 decide (0<k∧923*k<y∧y≤923*l) &&
  cutTest p (923*(m+n)) n (39*923*m*47215) y (y-923*k) (38*y+40*923*k) y &&
  cutTest p (923*(m+n)) n (39*923*(m*hazard u)*y) y (y-923*k) ((38*y+40*923*k)*e) y
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def plainNodeTest(b u a w l e p k y:ℕ):=
 let m:=plainBoth b u a w l
 let n:=plainDrift b u l
 (Nat.blt (0) (k) && (Nat.blt (923*k) (y) && Nat.ble (y) (923*l))) &&
  cutTest p (923*(m+n)) n (39*923*m*47215) y (y-923*k) (38*y+40*923*k) y &&
  cutTest p (923*(m+n)) n (39*923*(m*hazard u)*y) y (y-923*k) ((38*y+40*923*k)*e) y
end
private theorem plainNodeTest_eq19 : plainNodeTest = plainNodeTestSpec19 := by
 funext b u a w l e p k y
 apply Bool.eq_iff_iff.mpr
 simp only [plainNodeTest,plainNodeTestSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl
theorem plainNode_sound(he:0<e)(h:plainNodeTest b u a w l e p k j=true):
  plainOffer b u a w l e p k j:=by
 simp only[plainNodeTest_eq19,plainNodeTestSpec19,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*923*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩
theorem plainOffer.slope{y:ℚ}(he:0<e)(h:plainOffer b u a w l e p k y):
  ∃κ μ τ:ℚ,47215≤κ∧0<μ∧k<τ∧τ≤l∧923=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   SlashF p (plainBoth b u a w l) (plainDrift b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47215 ((hazard u:ℚ)*y/e)
 have hk:47215≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,923/κ,y/923,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
theorem SlashF.plainToll(hp:admitted b u)(hl:l<4000000)(hμ:0<μ)(hk₀:0<k)(hk:k<τ)
  (hh:SlashF p (plainBoth b u a w l) (plainDrift b u l) k μ τ):
  Deck.sharpened l k μ τ (plainPrice b u a w) (plainPrice b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.shiftWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*plainPrice b u a w≤1000000*(plainBoth b u a w l:ℚ):=by
  unfold plainBoth
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (plainPrice_le hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*plainPrice b u (b-1) (u-2)≤1000000*x*(plainDrift b u l:ℚ):=by
  unfold plainDrift plainBillRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (plainPrice_le hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (plainDrift b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(plainBoth b u a w l:ℚ)+1000000*(τ+1)*(plainDrift b u l:ℚ))/(τ*τ) =
   1000000*(((plainBoth b u a w l:ℚ)+plainDrift b u l)/(τ*τ)+(plainDrift b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((plainBoth b u a w l:ℚ)+plainDrift b u l)/(τ*τ)+(plainDrift b u l:ℚ)/τ+(plainBoth b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
end Aster71.Swell
end
end PairBill
end
section
-- PairReject
section PairReject
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {family:Family} {J:K→ Coord→E} {I₀:Finset K} {ξ:K →+* E}
  {B₁:Box Coord} {u₀:E} {b₀ u₁:ℕ} {r₁:Rate} {basis:family.Basis}
open Tests
variable {k₀:Type} [Field k₀] [Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable {u:ℕ}
def Tiers.test (h:Tiers) (b u a w l e p i j:ℕ):=
 decide (admitted b u∧0<e∧4≤ i∧i≤ j∧j+u≤w∧w≤a∧w-u≤a-b ∧
  b*a<2130706433∧l<4000000∧Tiers.valid h.z h.levels=true ∧
  Tests.check (fun q=>decide ((Biv.massFast a w-Biv.massFast (a-b) (w-u))*h.z ≤
   h.cap+Tiers.rebate a w b u h.z (q+3) h.levels)) (u-2)=true) &&
 plainNodeTest b u a w l e p (u*w/6) h.z &&
 h.levels.all (fun t=>plainNodeTest b u a w l e p t.1 t.2)
theorem Tiers.node {o:Tiers} (hp:o.test b u a w l e p i j=true)
  (hq:q≤u) (hq':3≤q) (hn:n≤w):
  ∃k:ℕ,q*n<6*1*(k+1)∧plainOffer b u a w l e p k (o.rowFee w u q n):=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨_,he,_⟩,hz⟩,ht⟩:=hp
 unfold rowFee
 generalize o.levels=xs at ht ⊢
 induction xs with
 | nil=>
  exact⟨_,by have:=Nat.mul_le_mul hq hn;clear * - this; omega,plainNode_sound he hz⟩
 | cons t xs ih=>
  simp only[List.all_cons,Bool.and_eq_true] at ht
  rw[feeAt]
  split
  · rename_i h
    have hx:n≤(6*t.1+5)/q:=le_trans h (min_le_right ..)
    have hy:=(Nat.le_div_iff_mul_le (by omega:0<q)).mp hx
    rw[Nat.mul_comm n] at hy
    exact⟨t.1,by omega,plainNode_sound he ht.1⟩
  exact ih ht.2
theorem Tiers.reject {o:Tiers} (hh:Full family J H b u I₀) (g:Concrete k₀ family J)
  (hp:o.test b u a w l e p i j=true)
  (hn:1000000*((p:ℚ)+4)<I₀.card)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H) (hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀) (hroof:h∈Banner.roof φ l a w (n+1)) (hn':n≤w)
  (hd:d≤923) (hm:e≤m)
  (ht:∀z∈I₀,∀i' j':ℕ,47215*j'+d*i'≤o.rowFee w u (Banner.width H) n→hazard u*j'≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)):
  h=0:=by
 by_contra h₀
 obtain⟨k,hu,ho⟩:=node hp ((Banner.width_bound H).trans hh.index.le) (Plane.partial_width hh.derivative) hn'
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨had,hpos,_,_,_,_,_,hsmall,hbound,_,_⟩,_⟩,_⟩:=hp
 obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope hpos
 have hk₀:0<k:=by exact_mod_cast ho.step
 refine(hcost.plainToll had hbound hμ hk₀ hk).not_gt
  (plain_select hh g hn had he hφ hf ρ h₀ hroof hsmall hbound hμ hk₀ hk hτ hu ?_)
 intro z hz i' j' hij
 have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
 have h₃:κ*(μ*τ)<o.rowFee w u (Banner.width H) n+1:=hb.trans_lt (by linarith)
 have h₄:hazard u*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr hm)
 obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
  h₂ hμ.le h₃ h₄ hij
 exact ht z hz i' j' h₅ h₆
end Aster71.Swell
end
end PairReject
section PairBound
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:Form k} {D:Polynomial k} {S:Axis k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {G:Form k} {η:I→ℕ} {V:Submodule k (Labels k)}
variable {o:Tiers}
theorem Trace.step [Module.Finite k V] (τ:Trace ρ fam D S)
  (h:Rich fam jets R H n) (g:Concrete k fam jets)
  (hn:¬ toE H∣toE G)
  (hm:H.totalDegree≤a) (hw:Raw.index H≤w)
  (hc:Allows H.totalDegree (Raw.index H) G.totalDegree (Raw.index G) n p)
  (ht:o.test H.totalDegree (Raw.index H) a w l e p i j=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hη:∀i,Precision (grid ρ i) (word ρ fam i) G (η i))
  (ha:Biv.allowed (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
  (hb:b=limitAt (131071+D.natDegree)
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
  (hV:V≤archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
   (S.swap l) l a w (131071+D.natDegree) b):
  ∃U:Submodule k (Labels k),U≤V∧(finrank k V ≤
   (l+1)*o.cost a w H.totalDegree (Raw.index H) i j+finrank k U ∧
   ∀P∈U,Polynomial.C H∣P):=by
 have ht':=ht
 simp only[Tiers.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
 obtain⟨⟨⟨had,he,hi,hj,hu,hA,hR,_,_,hx,hy⟩,_⟩,_⟩:=ht'
 have h8:Raw.index H≤8:=by unfold admitted at had;omega
 have hf:toE G∈flat.frame E G.totalDegree (Raw.index G):=by
  rw[flat_mem,base_degree,base_index]
  exact⟨le_rfl,le_rfl⟩
 have hv:=visible_price h.full g.toSetup hf hn hc h.large
 let I₀:=visible (toE H) (toE G) jets (hits fam jets H)
 have hh:I₀.Nonempty:=by
  apply card_pos.mp
  exact_mod_cast (show(0:ℚ)<I₀.card from lt_trans (by positivity) hv)
 have hs:I₀⊆hits fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 have hh':=h.full.restrict hs hh
 have hr:∀z∈I₀,eval (jets z) (pderiv 3 (toE H)) ≠0:=
  fun z hz=>(mem_filter.mp (mem_filter.mp hz).1).2
 obtain⟨L,hL,hEL,ψ,hψ,hf⟩:=field h.full.prime
 have h₁:(toE H).totalDegree≤a:=(base_degree _).le.trans hm
 have h₂:idx (toE H)≤w:=(base_index _).le.trans hw
 have h₃ (t:ℕ):=roof_increment hψ h.full.prime.ne_zero h₁ h₂ l t
 have h₄ (t:ℕ):=(view_increment hψ h.full.prime.ne_zero h₁ h₂ t).2
 simp_rw [base_degree,base_index] at h₃ h₄
 have hq:=Plane.partial_width h.full.derivative
 have hQ:=(width_bound (toE H)).trans h.full.index.le
 have h₅:(∑t∈range (w+1),increment a w H.totalDegree (Raw.index H) (width (toE H)) t *
   o.rowFee w (Raw.index H) (width (toE H)) t)≤o.cost a w H.totalDegree (Raw.index H) i j:=by
  have hr:=Tiers.savings h₄ hA hR hq hQ hw hx
  have hy':=of_decide_eq_true (Tests.checked hy
   (show width (toE H)-3<Raw.index H-2 by clear * - h8 hq hQ; omega))
  rw[Nat.sub_add_cancel hq] at hy'
  exact Nat.le_of_add_le_add_right (hr.trans hy')
 have h₆:=hV.trans archive_le
 refine⟨_,inf_le_left,Banner.stair (project_faithful hψ h.toAtom) h₆
  (roof_start ψ l a w) (roof_mono ψ l a w) (fun _=>roof_finite) (fun t _=>h₃ t)
  (fun P hP=>project_cap ψ (physically_le (h₆ hP))) h₅ ?_⟩
 intro t ht' y hy hy'
 refine Tiers.reject hh' g ht hv hr hψ hf ρ hy' ht' τ.wide le_rfl ?_
 exact fun z hz i' j' h1 h2=>τ.stair h8 hμ hη hψ ha hb hV hy hz h1 h2
end Aster71.Swell
end
end PairBound
section PairJoint
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:Form k} {D:Polynomial k} {S:Axis k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable {G:Form k} {η:I→ℕ} {V:Submodule k (Labels k)}
variable {o o':Tiers}
structure Twins (b u n c v p L h:ℕ):Prop where
 exists_data:∃(a w l m e δ i j x y:ℕ) (o o':Tiers),
  Allows b u c v n x∧Allows c v b u p y ∧
  o.test b u a w l e x i j=true∧o'.test c v a w l e y i j=true ∧
  Biv.allowed (131071+h) L m e∧Funding (b+c) (u+v) L h l a w m e δ
   (o.cost a w b u i j+o'.cost a w c v i j)
theorem Trace.joint (τ:Trace ρ fam D S)
  (h:Rich fam jets R H n) (g:Rich fam jets R G p) (hc:IsRelPrime (toE H) (toE G))
  (q:Concrete k fam jets)
  (hs:Twins H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p
   (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) D.natDegree):
  False:=by
 obtain⟨a,w,l,m,e,δ,i,j,x,y,o,o',hx,hy,ht,hu,ha,hM⟩:=hs.exists_data
 have h0:=h.prime.ne_zero
 have g0:=g.prime.ne_zero
 have hdg:=totalDegree_mul_of_isDomain h0 g0
 have hix:=index_mul h0 g0
 let d:=131071+D.natDegree
 have he:=altitude_mul h0 g0 d
 let L:=altitude d H+altitude d G
 let b:=limitAt d L m e+D.natDegree*a
 have hb:=hM.meter.size
 have hw:=hM.meter.width
 have hc':IsRelPrime H G:=
  h.prime.irreducible.isRelPrime_iff_not_dvd.mpr (fun h'=>
   (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc) (map_dvd _ h'))
 choose μ hμ using fun i=>precision_exists h.toAtom (grid ρ i) (word ρ fam i)
 choose η hη using fun i=>precision_exists g.toAtom (grid ρ i) (word ρ fam i)
 let V:=archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) (H*G) D (S.swap l) l a w d b
 have hV:V≤physically k l a w d b:=archive_le
 have hH:V≤archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
   (S.swap l) l a w d b:=fun _ hP=>archive_factor h0 g0 hb hw hP
 have hG:V≤archive (grid ρ) (word ρ fam) (fun i=>m-e*(η i+μ i)) G D
   (S.swap l) l a w d b:=by
  simp_rw [add_comm (η _) (μ _)]
  exact fun _ hP=>archive_factor g0 h0 (by omega) (by omega) (by rw[mul_comm G];exact hP)
 obtain⟨U,hU,hx'⟩:=τ.step h q (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc)
  (by omega:H.totalDegree≤a) (by omega:Raw.index H≤w) hx ht hμ hη ha rfl hH
 let _:Module.Finite k U:=Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) hU
 obtain⟨W,hW,hy'⟩:=τ.step g q (g.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc.symm)
  (by omega:G.totalDegree≤a) (by omega:Raw.index G≤w) hy hu hη hμ
  (by rw[add_comm (altitude _ G)];exact ha)
  (by rw[add_comm (altitude _ G)]) (hU.trans hG)
 have hz:=product_stop hV hU hW hc' hx' hy'
 have hh (i:I):μ i+η i≤(H*G).totalDegree+Raw.index (H*G):=by
  have:=contact_bound h.toAtom (hμ i).divides
  have:=contact_bound g.toAtom (hη i).divides
  omega
 change Funding _ _ L _ _ _ _ _ _ _ _ at hM
 unfold L at hM
 rw[←hdg,←hix,←he] at hM
 unfold V b L at hz
 rw[←he] at hz
 exact hz.not_gt (pair_surplus hh (cancel_pair_pole h.toAtom g.toAtom τ.nonzero)
  τ.positive hM.large hM.small hM.labels S.stable (fun i=>(hμ i).times (hη i))
  IRSProfile.card_index hM.meter hM.whole hM.extra)
end Aster71.Swell
end
end PairJoint
section PairPlan
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y:ℕ}
open Tests
variable {h L δ:ℕ}
theorem coupon {z:Block} (ht:a≤l) (hx:z.passes b u a w l 0 c i=true)
  (hh:h≤923) (hl:i≤L) (hr:L≤z.top)
  (hd:(131071+h)*b≤L):
  allowed (131071+h) L z.depth z.scale ∧
  Funding b u L h l a w z.depth z.scale z.charge c:=by
 rcases z with ⟨m,e,j,δ⟩
 simp only[Block.passes,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨_,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071 by clear * - hh hr; omega)
  unfold limitAt
  clear * - hk hr hv; omega
 have hV:=hm
 simp only[meterTest,Bool.and_eq_true,decide_eq_true_eq] at hV
 obtain⟨⟨⟨_,_,hA,hR⟩,_⟩,_⟩:=hV
 exact⟨allowed_down ha hr hh,meter_sound hm,hA,hR,ht,hw,
  Good.trapezoid ha hi hj (corner_sound hA hR h₀) (corner_sound hA hR h₁)
   (corner_sound hA hR h₂) (corner_sound hA hR h₃) hh hl hr hd⟩
theorem cheaper (hf:Funding b u L h l a w m e δ p) (hx:n≤p):
  Funding b u L h l a w m e δ n:=by
 refine { hf with extra:=lt_of_le_of_lt ?_ hf.extra }
 unfold debit
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hx _)) _
structure Coupon where
 a:ℕ
 w:ℕ
 l:ℕ
 c:ℕ
 block:Block
 fst:Tiers
 snd:Tiers
def ready (b u:ℕ):ℕ→ List Coupon→Bool
 | i,[]=>decide ((b+u)*178286≤ i)
 | i,z::zs=>decide (z.a≤z.l) && z.block.passes b u z.a z.w z.l 0 z.c i &&
   ready b u z.block.top zs
def fitsOne (b u c v x y:ℕ) (z:Coupon):=
 let i:=z.w/3
 let j:=2*z.w/3
 z.fst.test b u z.a z.w z.l z.block.scale x i j &&
  z.snd.test c v z.a z.w z.l z.block.scale y i j &&
  decide (z.fst.cost z.a z.w b u i j+z.snd.cost z.a z.w c v i j≤z.c)
theorem available {zs:List Coupon} (hr:ready (b+c) (u+v) i zs=true)
  (hf:zs.all (fitsOne b u c v x y)=true) (hx:Allows b u c v n x) (hy:Allows c v b u p y)
  (hh:h≤923) (hl:i≤L) (ht:L<(b+c+(u+v))*178286) (hd:(131071+h)*(b+c)≤L):
  Twins b u n c v p L h:=by
 induction zs generalizing i with
 | nil=>rw[ready,decide_eq_true_eq] at hr;clear * - ht hr hl; omega
 | cons z zs ih=>
  simp only[ready,Bool.and_eq_true,decide_eq_true_eq] at hr
  rw[List.all_cons,Bool.and_eq_true] at hf
  by_cases he:L≤z.block.top
  · have⟨ha,hb⟩:=coupon hr.1.1 hr.1.2 hh hl he hd
    obtain⟨hz,_⟩:=hf
    simp only[fitsOne,Bool.and_eq_true,decide_eq_true_eq] at hz
    exact⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,hy,hz.1.1,hz.1.2,ha,cheaper hb hz.2⟩
  exact ih hr.2 hf.2 (by omega)
def JointPlan (b u n c v p:ℕ):=
 Below b u (251+b) (109+u) n∧Below c v (251+c) (109+v) p ∧
  ∀L h:ℕ,h≤923→(131071+h)*(b+c)≤L→ L<(b+c+(u+v))*178286 →
   Twins b u n c v p L h
theorem planned {zs:List Coupon} (hr:ready (b+c) (u+v) (131071*(b+c)) zs=true)
  (hf:zs.all (fitsOne b u c v x y)=true)
  (hc:Allows b u c v n x∧Allows c v b u p y ∧
   Below b u (251+b) (109+u) n∧Below c v (251+c) (109+v) p):
  JointPlan b u n c v p:=by
 refine⟨hc.2.2.1,hc.2.2.2,fun L h hh hd ht=>available hr hf hc.1 hc.2.1 hh ?_ ht hd⟩
 exact(Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd
end Aster71.Swell
end
end PairPlan
end
section
noncomputable section
namespace Aster71.Swell
set_option backward.isDefEq.respectTransparency false
open Biv Banner Contact
variable{a b c e h i j l m p q u w L:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
/-- The lower endpoint varies linearly on this height interval. -/
private theorem lower_line18(hf:924≤h)(hh:h≤1107)(hline:OnLine p q 924 h 1107)
  (hi:i=(131071+924)*b∨132178*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (132178*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071+924≤132178))]
   exact((OnLine.fixed p q 131071).add hline).right b
 have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132178 by omega)).trans hi
 rw[max_eq_left hx,max_eq_left hi]
 exact OnLine.fixed ..
def Block.nbt3(b u a w l c i:ℕ)(z:Block):Bool:=
 let m:=z.depth
 let e:=z.scale
 let j:=z.top
 let δ:=z.charge
 decide ((i=(131071+924)*b∨132178*b≤ i)∧132178*b≤j ∧
  e*(j+178286-131071-924)+j+131071*(a-b)≤m*178286) &&
  corner b u a w l m e δ c i 924 &&
  corner b u a w l m e δ c (max i (132178*b)) 1107 &&
  corner b u a w l m e δ c j 924 &&
  corner b u a w l m e δ c j 1107 &&
  meterTest b u a w m e δ
/-- Interpolate both endpoint heights, then interpolate between the two pole degrees. -/
theorem coupon18{z:Block}(ht:a≤l)(hx:z.nbt3 b u a w l c i=true)
  (hf:924≤h)(hh:h≤1107)(hl:i≤L)(hr:L≤z.top)(hd:(131071+h)*b≤L):
  Biv.allowed (131071+h) L z.depth z.scale ∧
  Funding b u L h l a w z.depth z.scale z.charge c:=by
 rcases z with ⟨m,e,j,δ⟩
 simp only[Block.nbt3,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha {x y:ℕ} (hlo:924≤y) (hhi:y≤1107) (hx:x≤j):
   Biv.allowed (131071+y) x m e:=by
  have hv:=Nat.mul_le_mul_left e (show x+178286-(131071+y)≤j+178286-131071-924 by clear * - hlo hhi hx; omega)
  exact⟨by omega,(Nat.add_le_add hv hx).trans ((Nat.le_add_right ..).trans hk)⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071-924 by clear * - hf hh hr; omega)
  unfold limitAt
  clear * - hk hr hv; omega
 have hV:=hm
 simp only[meterTest,Bool.and_eq_true,decide_eq_true_eq] at hV
 obtain⟨⟨⟨_,_,hA,hR⟩,_⟩,_⟩:=hV
 refine⟨ha hf hh hr,meter_sound hm,hA,hR,ht,hw,?_⟩
 obtain⟨p,q,hp,hq⟩:=weights hf hh
 have hleft:=max_le hl hd
 have hj':=max_le (hl.trans hr) hj
 have hlow:=ha hf hh (hleft.trans hr)
 have htop:=ha hf hh le_rfl
 have hstep:924≤1107:=by decide
 have h₄:=Good.linear hp (lower_line18 hf hh hq hi) hq
  (ha le_rfl hstep (hl.trans hr)) hlow (ha hstep le_rfl hj')
  (corner_sound hA hR h₀) (corner_sound hA hR h₁)
 have h₅:=Good.linear hp (OnLine.fixed p q j) hq
  (ha le_rfl hstep le_rfl) htop (ha hstep le_rfl le_rfl)
  (corner_sound hA hR h₂) (corner_sound hA hR h₃)
 obtain⟨r,s,hrs,hline⟩:=weights hleft hr
 exact Good.linear hrs hline (OnLine.fixed r s h) hlow (ha hf hh hr) htop h₄ h₅
end Aster71.Swell
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable{a b d e i j l m n p q u w y L δ r x:ℕ}
theorem OnLine.volume_hi(h:OnLine p q i j l)(a w r d:ℕ):
  BelowLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l):=by
 simp only[volume,BelowLine,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun t _=>h.cut (OnLine.fixed p q (d*t.degree))
theorem OnLine.volume_eq(h:OnLine p q i j l)(r:ℕ)
  (hi:d*a≤ i)(hj:d*a≤j)(hl:d*a≤l):
  OnLine p q (volume a w w w r d i) (volume a w w w r d j) (volume a w w w r d l):=by
 simp only[volume,OnLine,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 have hd:=Nat.mul_le_mul_left d (tile.mp ht).1
 exact h.sub (OnLine.fixed p q _) (hd.trans hi) (hd.trans hj) (hd.trans hl)
def entryFee(d L b u a w y r m e δ:ℕ):=
 volumeTest b u a w y r d (Contact.limitAt d L m e) L δ
def interval(b u d r n i l a w y m e δ:ℕ):=
 decide ((d≤178286∧e*(l+178286-d)+l≤m*178286)∧d*a≤Contact.limitAt d l m e∧Tests.Below b u (a+b) (w+u) n) &&
 meter b u a w y r m e δ &&
 entryFee d i b u a w y r m e δ && entryFee d l b u a w y r m e δ
theorem interval_sound(h:interval b u d r n i l a w y m e δ=true)
  (hi:i≤j)(hl:j≤l):Contact.SlopeSupply d b u n r j:=by
 simp only[interval,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩:=h
 change allowed d l m e at h₃
 refine⟨_,_,_,_,_,_,hm,?_,hb⟩
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hj:=h₃.mono hl
 have hx:=hg.limits (OnLine.fixed p q d) ha hj h₃
 have he:=hx.sub hg ha.limit hj.limit h₃.limit
 have ht {k:ℕ} (hk:k≤l):d*a≤Contact.limitAt d k m e:=
  hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
   (Nat.add_le_add_right hk _) _)) _)
 have hr:=(OnLine.fixed p q (262144*δ)).below.add
  (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
 exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
  (volume_sound h₁) (volume_sound h₂)
structure SlopeStep where
 a:ℕ
 w:ℕ
 m:ℕ
 e:ℕ
 y:ℕ
 edge:ℕ
 fee:ℕ
def slopeList(d b u n r:ℕ):ℕ→ℕ→ List SlopeStep→Bool
 | i,hi,[]=>decide (hi< i)
 | i,hi,t::ts=>interval b u d r n i t.edge t.a t.w t.y t.m t.e t.fee &&
   slopeList d b u n r (t.edge+1) hi ts
theorem slopeList_sound{ts:List SlopeStep}(h:slopeList d b u n r i l ts=true)
  (hi:i≤j)(hl:j≤l):Contact.SlopeSupply d b u n r j:=by
 induction ts generalizing i with
 | nil=>
  rw[slopeList,decide_eq_true_eq] at h
  omega
 | cons t ts ih=>
  rw[slopeList,Bool.and_eq_true] at h
  by_cases hj:j≤t.edge
  · exact interval_sound h.1 hi hj
  exact ih h.2 (by omega)
theorem split_grid{ts:List Step}(tall:Tests.Below b u (251+b) (109+u) n)
  (low:∀r j,b≤r→ r≤b+u→d*b≤j→j≤l→ Contact.SlopeSupply d b u n r j)
  (hi:schedule d b u n (l+1) ts=true):Contact.GridCertificate d b u n:=by
 refine⟨tall,?_⟩
 intro j hj hj' r hr hr'
 by_cases h:j≤l
 · exact Or.inr (Or.inl (low r j hr hr' hj h))
 exact Or.inl (schedule_sound hi (by omega) hj')
end Aster71.Biv
end
end
section
set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
def Step.tight_passes(d b u n i:ℕ)(x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.toll
 decide (d≤178286∧e*(j+178286-d)+j≤ m*178286∧Contact.Tight d b u n a w m) &&
  endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ
def tight_usable(d b u n L:ℕ):=
 ∃a w m e δ,Contact.Meter b u a w m e δ∧Contact.Gain d L b u a w m e δ ∧
  Contact.Tight d b u n a w m
variable{d b u n i L:ℕ}
theorem Step.tight_sound{x:Step}(h:x.tight_passes d b u n i=true)(hi:i≤L)(hl:L≤x.high):
  tight_usable d b u n L:=by
 simp only[tight_passes,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩:=h
 exact⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩
def tight_schedule(d b u n:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178286< i)
 | i,x::xs=>x.tight_passes d b u n i && tight_schedule d b u n (x.high+1) xs
theorem tight_schedule_sound{xs:List Step}(h:tight_schedule d b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178286):tight_usable d b u n L:=by
 induction xs generalizing i with
 | nil=>
  rw[tight_schedule,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[tight_schedule,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact x.tight_sound h.1 hi hx
  exact ih h.2 (by omega)
def tight_gridTest(d b u n:ℕ)(xs:List Step):=
 decide (Tests.Below b u (251+b) (109+u) n) && tight_schedule d b u n (d*b) xs
theorem tight_grid_sound{xs:List Step}(h:tight_gridTest d b u n xs=true):
  Contact.GridCertificate d b u n:=by
 rw[tight_gridTest,Bool.and_eq_true] at h
 exact⟨of_decide_eq_true h.1,fun _ hi hl _ _ _=>Or.inr (Or.inr (tight_schedule_sound h.2 hi hl))⟩
def gridHotF18(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (TicketCost18.fastCost4 a w n≤n*massFast a w-degFast a w)
theorem gridHotF18_eq(a w m:ℕ):gridHotF18 a w m=hot a w m:=by
 simp only[gridHotF18,hot,TicketCost18.fastCost4_eq]
def gridMeterF18(b u a w m e δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
  gridHotF18 (a-b) (w-u) m &&
  Tests.check (fun j=>decide (TicketCost18.fastCost4 a w (m-e*j) ≤
   δ+TicketCost18.fastCost4 (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem gridMeterF18_eq(b u a w m e δ:ℕ):
 gridMeterF18 b u a w m e δ=meterTest b u a w m e δ:=by
 simp only[gridMeterF18,meterTest,gridHotF18_eq,TicketCost18.fastCost4_eq]
def Step.gridPassF18(d b u n i:ℕ)(x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.toll
 decide (d≤178286∧e*(j+178286-d)+j≤ m*178286∧Tests.Below b u (a+b) (w+u) n) &&
  endTest d i b u a w m e δ && endTest d j b u a w m e δ && gridMeterF18 b u a w m e δ
theorem Step.gridPassF18_eq(d b u n i:ℕ)(x:Step):
 x.gridPassF18 d b u n i=x.passes d b u n i:=by
 simp only[Step.gridPassF18,Step.passes,gridMeterF18_eq]
def gridScheduleF18(d b u n:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178286< i)
 | i,x::xs=>x.gridPassF18 d b u n i && gridScheduleF18 d b u n (x.high+1) xs
theorem gridScheduleF18_eq(d b u n i:ℕ)(xs:List Step):
 gridScheduleF18 d b u n i xs=schedule d b u n i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons x xs ih=>rw[gridScheduleF18,schedule,Step.gridPassF18_eq,ih]
def gridTestF18(d b u n:ℕ)(xs:List Step):=
 decide (Tests.Below b u (251+b) (109+u) n) && gridScheduleF18 d b u n (d*b) xs
theorem gridTestF18_eq(d b u n:ℕ)(xs:List Step):
 gridTestF18 d b u n xs=gridTest d b u n xs:=by
 simp only[gridTestF18,gridTest,gridScheduleF18_eq]
theorem grid_sound_fast18{d b u n:ℕ}{xs:List Step}(h:gridTestF18 d b u n xs=true):
 Contact.GridCertificate d b u n:=by
 rw[gridTestF18_eq] at h
 exact grid_sound h
def Step.gridTightPassF18(d b u n i:ℕ)(x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.toll
 decide (d≤178286∧e*(j+178286-d)+j≤ m*178286∧Contact.Tight d b u n a w m) &&
  endTest d i b u a w m e δ && endTest d j b u a w m e δ && gridMeterF18 b u a w m e δ
theorem Step.gridTightPassF18_eq(d b u n i:ℕ)(x:Step):
 x.gridTightPassF18 d b u n i=x.tight_passes d b u n i:=by
 simp only[Step.gridTightPassF18,Step.tight_passes,gridMeterF18_eq]
def gridTightScheduleF18(d b u n:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178286< i)
 | i,x::xs=>x.gridTightPassF18 d b u n i && gridTightScheduleF18 d b u n (x.high+1) xs
theorem gridTightScheduleF18_eq(d b u n i:ℕ)(xs:List Step):
 gridTightScheduleF18 d b u n i xs=tight_schedule d b u n i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons x xs ih=>rw[gridTightScheduleF18,tight_schedule,Step.gridTightPassF18_eq,ih]
def gridTightTestF18(d b u n:ℕ)(xs:List Step):=
 decide (Tests.Below b u (251+b) (109+u) n) && gridTightScheduleF18 d b u n (d*b) xs
theorem gridTightTestF18_eq(d b u n:ℕ)(xs:List Step):
 gridTightTestF18 d b u n xs=tight_gridTest d b u n xs:=by
 simp only[gridTightTestF18,tight_gridTest,gridTightScheduleF18_eq]
theorem tight_grid_sound_fast18{d b u n:ℕ}{xs:List Step}(h:gridTightTestF18 d b u n xs=true):
 Contact.GridCertificate d b u n:=by
 rw[gridTightTestF18_eq] at h
 exact tight_grid_sound h
theorem nc0M:Contact.GridCertificate 131994 15 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1497,956,1595,40,2084295,255080170055⟩,
  ⟨1497,956,1599,40,2187421,256704500051⟩,
  ⟨473,330,522,12,2414053,3495343328⟩,
  ⟨473,330,524,12,2640684,3528354168⟩,
  ⟨533,370,609,12,3210012,6626416827⟩]) Kq
theorem nc0N:Contact.GridCertificate 131994 16 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1819,1218,2003,47,2494901,690374615676⟩,
  ⟨196,132,213,4,3236797,105901209⟩,
  ⟨533,370,651,12,3388346,7823005300⟩]) Kq
theorem nc0O:Contact.GridCertificate 131994 17 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1415,967,1588,35,2519228,287450197414⟩,
  ⟨1415,967,1589,35,2793131,287900852388⟩,
  ⟨174,111,184,3,3566680,61188418⟩]) Kq
theorem nc0P:Contact.GridCertificate 131994 18 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨564,377,633,13,2712791,7263618603⟩,
  ⟨564,377,634,13,3048178,7292278828⟩,
  ⟨842,641,949,16,3745014,56849739661⟩]) Kq
theorem nc0Q:Contact.GridCertificate 131994 19 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨295,194,323,6,3299978,536244130⟩,
  ⟨716,431,776,12,3923348,17515556500⟩]) Kq
theorem nc0R:Contact.GridCertificate 131994 20 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨214,141,233,4,3099052,155313939⟩,
  ⟨214,141,234,4,3556544,156971237⟩,
  ⟨1672,1178,1691,21,4101682,795884521294⟩]) Kq
theorem nc0S:Contact.GridCertificate 131994 21 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨274,191,303,5,3828470,506509378⟩,
  ⟨1564,841,1819,28,4280016,351182928684⟩]) Kq
theorem nc0T:Contact.GridCertificate 131994 22 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨280,192,315,5,4055436,566169923⟩,
  ⟨1587,1200,1633,17,4458350,888627924676⟩]) Kq
theorem nc0U:Contact.GridCertificate 131994 23 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨238,159,267,4,4294413,288005395⟩,
  ⟨1396,1266,1598,22,4636684,794186851248⟩]) Kq
theorem nc0V:Contact.GridCertificate 131994 24 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨248,169,279,4,3876998,369937143⟩,
  ⟨248,169,281,4,4584124,376569906⟩,
  ⟨1509,884,1261,6,4815018,402410633006⟩]) Kq
theorem nc0W:Contact.GridCertificate 131994 25 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨262,184,295,4,4851323,517179522⟩,
  ⟨746,373,660,4,4993352,17174173004⟩]) Kq
theorem nc0X:Contact.GridCertificate 131994 26 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨217,150,238,3,4267235,234195188⟩,
  ⟨217,150,240,3,5100442,239075174⟩,
  ⟨1512,666,1727,21,5171686,225081136362⟩]) Kq
theorem nc0Y:Contact.GridCertificate 131994 27 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨223,152,247,3,5304685,265302095⟩,
  ⟨754,369,614,2,5350020,18048186734⟩]) Kq
theorem nc0Z:Contact.GridCertificate 131994 28 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨166,112,180,2,5522890,79822875⟩,
  ⟨1129,498,1308,15,5528354,75109463592⟩]) Kq
theorem nc00:Contact.GridCertificate 131994 29 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨172,116,186,2,5706688,93997154⟩]) Kq
theorem nc01:Contact.GridCertificate 131994 30 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨306,204,349,4,5885022,1006410244⟩]) Kq
theorem nc02:Contact.GridCertificate 131994 31 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨186,115,198,2,6063356,107916891⟩]) Kq
theorem nc03:Contact.GridCertificate 131994 32 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1364,1016,1690,20,6241690,606975859762⟩]) Kq
theorem nc04:Contact.GridCertificate 131994 33 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨571,400,655,7,6420024,15076748367⟩]) Kq
theorem nc05:Contact.GridCertificate 131994 34 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨279,180,308,3,6598358,686784145⟩]) Kq
theorem nc06:Contact.GridCertificate 131994 35 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨216,146,225,2,6776692,258884885⟩]) Kq
theorem nc07:Contact.GridCertificate 131994 36 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1395,1031,1669,17,6955026,699120239180⟩]) Kq
theorem nc08:Contact.GridCertificate 131994 37 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1311,1005,1582,16,7133360,607686074389⟩]) Kq
theorem nc09:Contact.GridCertificate 131994 38 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨201,144,233,2,7311694,276843604⟩]) Kq
theorem nc1a:Contact.GridCertificate 131994 39 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨409,293,458,4,7490028,4668430828⟩]) Kq
theorem nc1b:Contact.GridCertificate 131994 40 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨1114,808,1323,12,7668362,296305526895⟩]) Kq
theorem nc1c:Contact.GridCertificate 131994 41 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨357,251,377,3,7846696,2496092042⟩]) Kq
theorem nc1d:Contact.GridCertificate 131994 42 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨488,354,571,5,8025030,10677164036⟩]) Kq
theorem nc1e:Contact.GridCertificate 131994 43 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨355,250,384,3,8203364,2595834377⟩]) Kq
theorem nc1f:Contact.GridCertificate 131994 44 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨255,169,271,2,8381698,585422971⟩]) Kq
theorem nc1g:Contact.GridCertificate 131994 45 3 (Raw.primary.price 3):=
 grid_sound_fast18 (xs:=[
  ⟨465,325,526,4,8560032,8480773636⟩]) Kq
theorem nc1h:Contact.GridCertificate 131994 18 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨1649,1024,1754,36,2517431,437783174106⟩,
  ⟨1649,1024,1756,36,2657459,439044240251⟩,
  ⟨420,275,449,8,2962931,2277480065⟩,
  ⟨420,275,451,8,3268402,2302675783⟩,
  ⟨543,370,618,10,3923348,8340850126⟩]) Kq
theorem nc1i:Contact.GridCertificate 131994 19 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨1331,880,1449,28,2989874,232482152085⟩,
  ⟨199,131,207,3,3462986,124347459⟩,
  ⟨199,131,208,3,3936098,125822892⟩,
  ⟨538,417,616,8,4101682,12722985867⟩]) Kq
theorem nc1j:Contact.GridCertificate 131994 20 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨857,573,937,17,3253767,43144682326⟩,
  ⟨96,59,93,1,4280016,5690440⟩]) Kq
theorem nc1k:Contact.GridCertificate 131994 21 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨736,496,816,14,3178841,25505051099⟩,
  ⟨736,496,818,14,3584044,25661707737⟩,
  ⟨1600,1196,1835,27,4458350,860379795424⟩]) Kq
theorem nc1l:Contact.GridCertificate 131994 22 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨397,264,437,7,3808723,2153929051⟩,
  ⟨180,103,178,2,4636684,65734399⟩]) Kq
theorem nc1m:Contact.GridCertificate 131994 23 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨404,276,453,7,4063129,2609476541⟩,
  ⟨832,520,936,12,4815018,45090744730⟩]) Kq
theorem nc1n:Contact.GridCertificate 131994 24 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨419,295,474,7,4334674,3401277172⟩,
  ⟨650,377,715,9,4993352,13786566088⟩]) Kq
theorem nc1o:Contact.GridCertificate 131994 25 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨451,303,502,7,3946307,4174435089⟩,
  ⟨451,303,504,7,4590665,4216100563⟩,
  ⟨1442,783,1666,21,5171686,316439611601⟩]) Kq
theorem nc1p:Contact.GridCertificate 131994 26 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨344,229,381,5,4809862,1422100874⟩,
  ⟨700,358,744,8,5350020,14880893229⟩]) Kq
theorem nc1q:Contact.GridCertificate 131994 27 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨396,287,457,6,5047734,3286813321⟩,
  ⟨1477,817,1466,13,5528354,369547594842⟩]) Kq
theorem nc1r:Contact.GridCertificate 131994 28 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨365,245,409,5,4509556,1986008526⟩,
  ⟨365,245,410,5,5320929,1998074652⟩,
  ⟨1500,1022,1203,3,5706688,678381399375⟩]) Kq
theorem nc1s:Contact.GridCertificate 131994 29 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨305,206,343,4,5565522,1015449752⟩,
  ⟨782,383,764,6,5885022,22897931948⟩]) Kq
theorem nc1t:Contact.GridCertificate 131994 30 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨250,180,277,3,5803929,538244592⟩,
  ⟨727,346,728,6,6063356,16220524789⟩]) Kq
theorem nc1u:Contact.GridCertificate 131994 31 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨191,122,203,2,6054789,134874634⟩,
  ⟨1555,684,1664,15,6241690,301238300029⟩]) Kq
theorem nc1v:Contact.GridCertificate 131994 32 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨194,127,208,2,5281653,157304285⟩,
  ⟨194,127,210,2,6336810,161065798⟩,
  ⟨171,91,166,1,6420024,64729374⟩]) Kq
theorem nc1w:Contact.GridCertificate 131994 33 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨203,133,217,2,6571814,194433821⟩,
  ⟨833,358,920,8,6598358,25056201766⟩]) Kq
theorem nc1x:Contact.GridCertificate 131994 34 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨210,138,224,2,6776692,229305024⟩]) Kq
theorem nc1y:Contact.GridCertificate 131994 35 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨364,262,415,4,6955026,2863143375⟩]) Kq
theorem nc1z:Contact.GridCertificate 131994 36 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨381,257,429,4,7133360,2977921188⟩]) Kq
theorem nc1A:Contact.GridCertificate 131994 37 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨449,323,530,5,7311694,7268551016⟩]) Kq
theorem nc1B:Contact.GridCertificate 131994 38 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨463,322,540,5,7490028,7569312705⟩]) Kq
theorem nc1C:Contact.GridCertificate 131994 39 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨402,278,461,4,7668362,4293594610⟩]) Kq
theorem nc1D:Contact.GridCertificate 131994 40 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨617,437,697,6,7846696,25326222216⟩]) Kq
theorem nc1E:Contact.GridCertificate 131994 41 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨634,451,718,6,8025030,29395358562⟩]) Kq
theorem nc1F:Contact.GridCertificate 131994 42 4 (Raw.primary.price 4):=
 grid_sound_fast18 (xs:=[
  ⟨321,245,376,3,8203364,2401724704⟩]) Kq
theorem ngo1:Contact.GridCertificate 131994 21 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨1521,946,1616,28,2968407,379840694744⟩,
  ⟨1521,946,1620,28,3163177,382209799237⟩,
  ⟨275,180,286,4,3569692,486437284⟩,
  ⟨275,180,287,4,3976206,490616079⟩,
  ⟨538,372,614,8,4636684,10211372826⟩]) Kq
theorem ngo2:Contact.GridCertificate 131994 22 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨1860,1181,2013,33,3200350,957757712133⟩,
  ⟨1860,1181,2016,33,3494984,961334625763⟩,
  ⟨169,110,172,2,4597923,71708496⟩,
  ⟨543,421,628,7,4815018,15651673257⟩]) Kq
theorem ngo3:Contact.GridCertificate 131994 23 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨892,571,969,15,3411130,53756366219⟩,
  ⟨892,571,971,15,3784466,54034305556⟩,
  ⟨180,118,183,2,4993352,98071108⟩]) Kq
theorem ngo4:Contact.GridCertificate 131994 24 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨576,369,621,9,3612910,9606147854⟩,
  ⟨576,369,623,9,4055948,9683411530⟩,
  ⟨667,467,744,9,5171686,25508894823⟩]) Kq
theorem ngo5:Contact.GridCertificate 131994 25 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨475,303,511,7,4296837,4541167730⟩,
  ⟨637,388,696,8,5350020,15593787927⟩]) Kq
theorem ngo6:Contact.GridCertificate 131994 26 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨359,238,386,5,4021710,1661604815⟩,
  ⟨359,238,388,5,4609392,1683031164⟩,
  ⟨1222,756,1362,15,5528354,237974782249⟩]) Kq
theorem ngo7:Contact.GridCertificate 131994 27 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨308,201,328,4,4215077,884576687⟩,
  ⟨308,201,330,4,4864048,898016795⟩,
  ⟨1128,625,1264,14,5706688,135292852116⟩]) Kq
theorem ngo8:Contact.GridCertificate 131994 28 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨626,442,711,9,5092770,20314481152⟩,
  ⟨720,368,785,8,5885022,18768909495⟩]) Kq
theorem ngo9:Contact.GridCertificate 131994 29 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨862,611,982,12,5332420,76689886675⟩,
  ⟨727,387,718,6,6063356,20999837686⟩]) Kq
theorem ngp0:Contact.GridCertificate 131994 30 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨681,481,772,9,4792338,30290426801⟩,
  ⟨681,481,774,9,5622337,30485601356⟩,
  ⟨1532,831,1759,18,6241690,489046166578⟩]) Kq
theorem ngp1:Contact.GridCertificate 131994 31 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨269,174,290,3,4979708,574932677⟩,
  ⟨269,174,291,3,5864998,579877002⟩,
  ⟨539,312,561,5,6420024,7910728785⟩]) Kq
theorem ngp2:Contact.GridCertificate 131994 32 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨202,128,212,2,5166188,172076111⟩,
  ⟨202,128,213,2,6105881,174097766⟩,
  ⟨572,270,599,5,6598358,6688539049⟩]) Kq
theorem ngp3:Contact.GridCertificate 131994 33 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨280,192,308,3,6369774,837455708⟩,
  ⟨1199,764,1165,7,6776692,288214535226⟩]) Kq
theorem ngp4:Contact.GridCertificate 131994 34 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨291,189,317,3,6535084,869305039⟩,
  ⟨1139,763,1012,4,6955026,269446182931⟩]) Kq
theorem ngp5:Contact.GridCertificate 131994 35 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨298,199,327,3,6868223,1057659873⟩,
  ⟨664,397,719,6,7133360,22397236348⟩]) Kq
theorem ngp6:Contact.GridCertificate 131994 36 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨698,521,818,8,5916640,46347188602⟩,
  ⟨698,521,820,8,7078472,46625753487⟩,
  ⟨765,477,617,1,7311694,47922838652⟩]) Kq
theorem ngp7:Contact.GridCertificate 131994 37 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨230,148,245,2,6115862,345216120⟩,
  ⟨230,148,246,2,7344839,348722341⟩,
  ⟨1522,1086,1207,3,7490028,972497046093⟩]) Kq
theorem ngp8:Contact.GridCertificate 131994 38 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨237,155,252,2,7562252,412061851⟩,
  ⟨534,354,601,4,7668362,14848331076⟩]) Kq
theorem ngp9:Contact.GridCertificate 131994 39 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨244,158,259,2,7800912,461531868⟩,
  ⟨534,354,598,4,7846696,14710191463⟩]) Kq
theorem ngq0:Contact.GridCertificate 131994 40 5 (Raw.primary.price 5):=
 grid_sound_fast18 (xs:=[
  ⟨421,305,481,4,8025030,6054540872⟩]) Kq
theorem ngq1:Contact.GridCertificate 131994 23 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨1902,1145,1955,30,3174592,933683025507⟩,
  ⟨1897,1143,1958,30,3311391,933716587813⟩,
  ⟨1116,717,1191,17,3631574,142520236078⟩,
  ⟨1116,717,1193,17,3951757,143113418859⟩,
  ⟨278,184,283,3,5171686,624605129⟩]) Kq
theorem ngq2:Contact.GridCertificate 131994 24 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨1050,646,1099,16,3430118,96872579216⟩,
  ⟨1050,646,1102,16,3690364,97532257393⟩,
  ⟨261,166,264,3,4216471,417966180⟩,
  ⟨261,166,266,3,4742577,425766415⟩,
  ⟨247,139,237,2,5350020,280412856⟩]) Kq
theorem ngq3:Contact.GridCertificate 131994 25 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨822,514,868,12,3661178,39552242069⟩,
  ⟨822,514,871,12,4020406,39892855375⟩,
  ⟨267,179,280,3,5362530,571774614⟩,
  ⟨1127,758,1325,14,5528354,240796236011⟩]) Kq
theorem ngq4:Contact.GridCertificate 131994 26 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨702,455,751,10,3867309,23862280657⟩,
  ⟨702,455,753,10,4300590,24020465999⟩,
  ⟨125,77,122,1,5706688,21214406⟩]) Kq
theorem ngq5:Contact.GridCertificate 131994 27 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨966,641,1064,14,4067050,96586965740⟩,
  ⟨966,641,1066,14,4567995,97037479441⟩,
  ⟨443,307,482,5,5885022,5284553575⟩]) Kq
theorem ngq6:Contact.GridCertificate 131994 28 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨453,298,491,6,4267647,4589882283⟩,
  ⟨453,298,493,6,4837111,4636256717⟩,
  ⟨510,347,571,6,6063356,9368524657⟩]) Kq
theorem ngq7:Contact.GridCertificate 131994 29 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨401,261,433,5,4470673,2827543214⟩,
  ⟨401,261,434,5,5111084,2843812267⟩,
  ⟨165,87,148,1,6241690,45585851⟩]) Kq
theorem ngq8:Contact.GridCertificate 131994 30 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨569,395,618,7,4659489,13777172179⟩,
  ⟨569,395,620,7,5356638,13888088962⟩,
  ⟨162,81,149,1,6420024,39458853⟩]) Kq
theorem ngq9:Contact.GridCertificate 131994 31 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨426,284,464,5,4881625,4067746861⟩,
  ⟨426,284,466,5,5668833,4111357462⟩,
  ⟨368,225,371,3,6598358,1964823310⟩]) Kq
theorem ngr0:Contact.GridCertificate 131994 32 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨356,237,388,4,5073149,2022224214⟩,
  ⟨356,237,390,4,5919802,2048228069⟩,
  ⟨562,291,592,5,6776692,7943598969⟩]) Kq
theorem ngr1:Contact.GridCertificate 131994 33 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨527,358,585,6,6147103,10782736590⟩,
  ⟨381,180,387,3,6955026,1316932726⟩]) Kq
theorem ngr2:Contact.GridCertificate 131994 34 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨386,251,417,4,5445640,2761302334⟩,
  ⟨386,251,419,4,6400629,2794212391⟩,
  ⟨1000,510,1093,9,7133360,85807766920⟩]) Kq
theorem ngr3:Contact.GridCertificate 131994 35 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨310,210,332,3,6600166,1271534883⟩,
  ⟨492,327,473,3,7311694,8523631562⟩]) Kq
theorem ngr4:Contact.GridCertificate 131994 36 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨316,206,340,3,5837714,1293783217⟩,
  ⟨316,206,342,3,6920620,1312703169⟩,
  ⟨1639,772,1825,15,7490028,538873920739⟩]) Kq
theorem ngr5:Contact.GridCertificate 131994 37 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨319,209,348,3,7144815,1418457376⟩,
  ⟨1430,712,1598,13,7668362,359523548017⟩]) Kq
theorem ngr6:Contact.GridCertificate 131994 38 6 (Raw.primary.price 6):=
 grid_sound_fast18 (xs:=[
  ⟨329,214,358,3,7369913,1608103933⟩,
  ⟨755,405,823,6,7846696,33858399638⟩]) Kq
theorem ngr8:Contact.GridCertificate 131994 26 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨1454,831,1505,20,3653284,332326530706⟩,
  ⟨1454,831,1507,20,3872541,333423935054⟩,
  ⟨422,264,438,5,4339830,3073557338⟩,
  ⟨422,264,440,5,4807119,3108343113⟩,
  ⟨205,133,215,2,5885022,202061306⟩]) Kq
theorem ngr9:Contact.GridCertificate 131994 27 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨1049,634,1100,14,3898962,106606005111⟩,
  ⟨1049,634,1102,14,4231818,107091962914⟩,
  ⟨215,136,215,2,5543152,213342903⟩,
  ⟨323,168,340,3,6063356,836425883⟩]) Kq
theorem ngs0:Contact.GridCertificate 131994 28 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨1285,790,1371,17,4504671,262862181590⟩,
  ⟨218,140,223,2,5293701,249178945⟩,
  ⟨218,140,225,2,6082730,254681628⟩,
  ⟨118,68,85,0,6241690,14895996⟩]) Kq
theorem ngs1:Contact.GridCertificate 131994 29 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨649,397,687,8,4319712,17126663826⟩,
  ⟨649,397,689,8,4809162,17250601344⟩,
  ⟨400,275,428,4,6420024,3681520695⟩]) Kq
theorem ngs2:Contact.GridCertificate 131994 30 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨665,406,710,8,4509731,19554984410⟩,
  ⟨665,406,711,8,5057123,19623393188⟩,
  ⟨153,83,147,1,6598358,40941794⟩]) Kq
theorem ngs3:Contact.GridCertificate 131994 31 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨917,585,995,11,5343055,82104165191⟩,
  ⟨1035,718,1173,11,6776692,194901686095⟩]) Kq
theorem ngs4:Contact.GridCertificate 131994 32 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨677,452,744,8,5596064,27915332689⟩,
  ⟨1029,616,1131,10,6955026,136137126793⟩]) Kq
theorem ngs5:Contact.GridCertificate 131994 33 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨468,300,502,5,5875091,5778983569⟩,
  ⟨358,212,374,3,7133360,1792143913⟩]) Kq
theorem ngs6:Contact.GridCertificate 131994 34 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨716,481,794,8,6136708,37805160431⟩,
  ⟨342,191,372,3,7311694,1398090772⟩]) Kq
theorem ngs7:Contact.GridCertificate 131994 35 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨318,197,335,3,6362602,1155152633⟩,
  ⟨693,412,696,5,7490028,27070352424⟩]) Kq
theorem ngs8:Contact.GridCertificate 131994 36 7 (Raw.primary.price 7):=
 grid_sound_fast18 (xs:=[
  ⟨329,207,346,3,6624046,1400169702⟩,
  ⟨689,369,764,6,7668362,23228930959⟩]) Kq
theorem ngs9:Contact.GridCertificate 131994 28 8 (Raw.primary.price 8):=
 tight_grid_sound_fast18 (xs:=[
  ⟨1963,1137,2026,25,4055510,1242458820065⟩,
  ⟨788,457,813,9,4734625,34035652948⟩,
  ⟨713,463,742,7,5976724,32867440663⟩,
  ⟨2229,1114,2193,16,6420024,1977570236413⟩]) Kq
theorem ngt0:Contact.GridCertificate 131994 29 8 (Raw.primary.price 8):=
 grid_sound_fast18 (xs:=[
  ⟨1014,576,1040,12,4129547,86633212565⟩,
  ⟨1014,576,1043,12,4428833,87256194279⟩,
  ⟨234,141,230,2,5640830,281266698⟩,
  ⟨767,416,811,7,6598358,32557255155⟩]) Kq
theorem ngt1:Contact.GridCertificate 131994 30 8 (Raw.primary.price 8):=
 grid_sound_fast18 (xs:=[
  ⟨795,460,817,9,4350569,35010300210⟩,
  ⟨795,460,820,9,4738798,35330397331⟩,
  ⟨241,150,242,2,6284854,366053688⟩,
  ⟨305,222,271,1,6776692,1621473183⟩]) Kq
theorem ngt2:Contact.GridCertificate 131994 31 8 (Raw.primary.price 8):=
 grid_sound_fast18 (xs:=[
  ⟨634,377,658,7,4562974,15536351506⟩,
  ⟨634,377,660,7,5031530,15654166426⟩,
  ⟨251,162,255,2,5949832,495068714⟩,
  ⟨251,162,256,2,6868134,499828345⟩,
  ⟨705,560,643,3,6955026,59411069134⟩]) Kq
theorem ngt3:Contact.GridCertificate 131994 32 8 (Raw.primary.price 8):=
 grid_sound_fast18 (xs:=[
  ⟨659,391,684,7,4761331,18551186500⟩,
  ⟨659,391,686,7,5296166,18686086673⟩,
  ⟨362,242,377,3,7133360,2506423795⟩]) Kq
theorem ngt4:Contact.GridCertificate 131994 33 8 (Raw.primary.price 8):=
 grid_sound_fast18 (xs:=[
  ⟨483,302,507,5,4983563,6191051336⟩,
  ⟨483,302,508,5,5608553,6221485911⟩,
  ⟨357,253,378,3,7311694,2783087827⟩]) Kq
theorem ngt5:Contact.GridCertificate 131994 30 9 (Raw.primary.price 9):=
 tight_grid_sound_fast18 (xs:=[
  ⟨1521,831,1536,17,4176992,421414807031⟩,
  ⟨1521,831,1542,17,4391644,425508811189⟩,
  ⟨602,360,612,6,4830902,13327389330⟩,
  ⟨602,360,614,6,5270160,13435544090⟩,
  ⟨278,181,274,2,6955026,775761025⟩]) Kq
theorem ngn5:Contact.GridCertificate 131994 4 12 (Raw.primary.price 12):=
 tight_grid_sound_fast18 (xs:=[
  ⟨1869,654,1483,18,1029158,274061550952⟩,
  ⟨3100,1084,2513,29,1370831,2201789027291⟩,
  ⟨1246,436,1017,11,1545823,58726280046⟩,
  ⟨3001,1139,2491,29,1677043,2348543807432⟩,
  ⟨1809,687,1511,17,1811187,316333328749⟩,
  ⟨2412,916,2036,23,1931147,1024806953909⟩,
  ⟨3001,1139,2540,28,2033249,2490035370087⟩,
  ⟨3001,1139,2556,28,2129490,2528873225955⟩,
  ⟨3001,1139,2570,28,2208226,2563095359257⟩,
  ⟨2412,916,2069,22,2271549,1080949509097⟩,
  ⟨2336,957,2034,23,2323284,1106468511779⟩,
  ⟨2908,1191,2530,28,2388781,2677551107929⟩,
  ⟨2908,1191,2541,28,2462070,2706305756735⟩,
  ⟨2908,1191,2553,28,2538040,2737835217846⟩,
  ⟨2908,1191,2565,28,2610443,2769530433799⟩,
  ⟨2908,1191,2577,28,2678960,2801389304210⟩,
  ⟨2908,1191,2568,27,2733245,2817307972399⟩,
  ⟨2908,1191,2580,27,2824397,2849724668809⟩,
  ⟨3100,1084,2316,1,2853344,2739002867715⟩]) Kq
theorem ngn6:Contact.GridCertificate 131994 5 12 (Raw.primary.price 12):=
 tight_grid_sound_fast18 (xs:=[
  ⟨2712,954,2196,26,1295050,1292602203130⟩,
  ⟨1934,689,1586,18,1425616,353627207402⟩,
  ⟨1934,689,1590,18,1556181,355833144427⟩,
  ⟨2653,942,2194,24,1646287,1282815250259⟩,
  ⟨2653,942,2198,24,1736393,1288585542355⟩,
  ⟨2721,999,2276,25,1813048,1544398675138⟩,
  ⟨2721,999,2280,25,1889703,1551100255868⟩,
  ⟨1718,658,1452,16,1948641,269617615689⟩,
  ⟨1718,658,1454,16,2007578,270532873057⟩,
  ⟨2507,986,2141,24,2063524,1311061110439⟩,
  ⟨2507,986,2144,24,2119469,1315596707781⟩,
  ⟨2923,1116,2501,27,2173759,2334325307887⟩,
  ⟨2923,1116,2504,27,2228048,2341227963815⟩,
  ⟨2193,848,1883,20,2274495,765165579788⟩,
  ⟨2193,848,1887,20,2320942,769162701333⟩,
  ⟨2053,807,1778,19,2368630,615386954338⟩,
  ⟨2053,807,1781,19,2416318,617942189401⟩,
  ⟨2384,941,2074,22,2460396,1143553792634⟩,
  ⟨2384,941,2078,22,2504474,1148974380573⟩,
  ⟨2237,909,1963,21,2552802,950011713722⟩,
  ⟨2237,909,1966,21,2601130,953587714544⟩,
  ⟨2660,1131,2363,26,2644585,2104385339003⟩,
  ⟨2660,1131,2366,26,2688039,2110954560459⟩,
  ⟨2528,1007,2230,23,2733511,1531395295714⟩,
  ⟨2528,1007,2234,23,2778983,1538146990689⟩,
  ⟨2660,1122,2374,25,2836394,2130126786275⟩,
  ⟨2660,1122,2377,25,2893804,2136716843581⟩,
  ⟨2171,951,1962,21,2955714,1033389970201⟩,
  ⟨2171,951,1964,21,3017624,1035977377830⟩,
  ⟨1080,582,876,4,3031678,95766001443⟩]) Kq
theorem ngn7:Contact.GridCertificate 131994 6 12 (Raw.primary.price 12):=
 tight_grid_sound_fast18 (xs:=[
  ⟨1659,601,1355,16,1390759,193485547510⟩,
  ⟨2125,776,1755,20,1522533,546790616396⟩,
  ⟨2125,776,1758,20,1654307,549102959960⟩,
  ⟨2278,834,1898,21,1734727,745785816660⟩,
  ⟨2278,834,1901,21,1815146,748695172995⟩,
  ⟨2263,843,1904,21,1883278,766223423068⟩,
  ⟨2263,843,1907,21,1951409,769204185989⟩,
  ⟨1925,739,1634,18,2013310,431454968940⟩,
  ⟨1925,739,1637,18,2075210,433408299462⟩,
  ⟨2449,979,2106,24,2117100,1241605087540⟩,
  ⟨2449,979,2109,24,2158989,1245962261937⟩,
  ⟨2442,957,2100,23,2210810,1198863911708⟩,
  ⟨2442,957,2103,23,2262631,1203090366499⟩,
  ⟨2626,1058,2274,25,2309105,1712254914629⟩,
  ⟨2626,1058,2278,25,2355579,1719668832291⟩,
  ⟨1954,767,1693,18,2395535,504740928025⟩,
  ⟨1954,767,1695,18,2415513,506209410936⟩,
  ⟨1954,767,1698,18,2435491,508415935715⟩,
  ⟨2529,1030,2212,24,2478419,1542058093720⟩,
  ⟨2529,1030,2216,24,2521346,1548917865386⟩,
  ⟨2246,910,1971,21,2564770,961754909675⟩,
  ⟨2246,910,1974,21,2608193,965359921761⟩,
  ⟨2752,1137,2431,26,2654397,2282652896406⟩,
  ⟨2752,1137,2435,26,2700601,2291876961308⟩,
  ⟨2306,922,2036,21,2740438,1068765379032⟩,
  ⟨2306,922,2040,21,2780275,1073928320369⟩,
  ⟨2725,1119,2420,25,2830402,2223432903336⟩,
  ⟨2725,1119,2424,25,2880529,2232477747235⟩,
  ⟨2063,908,1863,20,2936236,847547687419⟩,
  ⟨2063,908,1866,20,2991942,850887883763⟩,
  ⟨1997,881,1810,19,3059285,760216620949⟩,
  ⟨1997,881,1812,19,3126627,762269029880⟩,
  ⟨1721,757,1544,15,3210012,421727632632⟩]) Kq
theorem ngn8:Contact.GridCertificate 131994 7 12 (Raw.primary.price 12):=
 tight_grid_sound_fast18 (xs:=[
  ⟨1811,724,1475,19,1243848,317595594288⟩,
  ⟨1873,692,1522,18,1377884,321665336052⟩,
  ⟨1873,692,1536,18,1498358,329055171301⟩,
  ⟨2450,906,2019,23,1612420,984510892248⟩,
  ⟨2450,906,2035,23,1727305,1003907243299⟩,
  ⟨2450,906,2050,23,1825981,1022290330957⟩,
  ⟨1873,692,1569,17,1905929,351986114160⟩,
  ⟨1873,692,1577,17,1976504,356421681532⟩,
  ⟨2871,1061,2425,26,2046440,1993941643258⟩,
  ⟨2871,1061,2435,26,2109866,2014235259490⟩,
  ⟨2774,1108,2385,27,2172610,2046711685659⟩,
  ⟨2774,1108,2395,27,2232163,2067941857871⟩,
  ⟨2774,1108,2404,27,2281180,2087139028030⟩,
  ⟨2774,1108,2410,27,2308273,2099984196748⟩,
  ⟨2774,1108,2398,26,2327766,2101933512467⟩,
  ⟨2774,1108,2402,26,2363185,2110585228590⟩,
  ⟨2774,1108,2409,26,2417134,2125766641680⟩,
  ⟨2774,1108,2417,26,2474250,2143180249761⟩,
  ⟨2774,1108,2424,26,2521757,2158472306550⟩,
  ⟨2774,1108,2431,26,2567159,2173815508946⟩,
  ⟨2774,1108,2438,26,2610471,2189209538382⟩,
  ⟨2774,1108,2444,26,2645225,2202444629350⟩,
  ⟨2774,1108,2449,26,2671146,2213502065725⟩,
  ⟨2683,1152,2384,26,2701317,2228831869340⟩,
  ⟨2683,1152,2390,26,2750511,2242679504292⟩,
  ⟨2683,1152,2397,26,2802995,2258883854200⟩,
  ⟨2290,984,2053,22,2866235,1213159022142⟩,
  ⟨2290,984,2061,22,2929989,1224782237377⟩,
  ⟨2683,1152,2426,26,2991863,2326567211001⟩,
  ⟨2683,1152,2417,25,3077924,2344825487277⟩,
  ⟨2290,984,2070,21,3179603,1263379859759⟩,
  ⟨1751,752,1593,16,3301925,437169397114⟩,
  ⟨2683,1152,2398,22,3388346,2435510699420⟩]) Kq
theorem ngr7:Contact.GridCertificate 131994 25 7 66000000000000000:=
 grid_sound_fast18 (xs:=[
  ⟨6430,3535,6578,92,3466350,111676230574389⟩,
  ⟨4195,2306,4194,55,3533657,20203260020039⟩,
  ⟨4195,2306,4215,55,3612964,20457681723863⟩,
  ⟨4195,2306,4219,54,3704012,20762230790216⟩,
  ⟨4195,2306,4226,53,3806629,21121034187158⟩,
  ⟨4195,2306,4236,52,3925183,21529489996450⟩,
  ⟨4195,2306,4271,52,4056937,21975746006859⟩,
  ⟨4195,2306,4260,50,4190846,22446822295800⟩,
  ⟨4195,2306,4275,49,4342290,22975700086971⟩,
  ⟨4195,2306,4268,47,4510800,23585101361205⟩,
  ⟨4195,2306,4313,47,4696844,24209835469387⟩,
  ⟨4195,2306,4363,47,4899561,24909924795601⟩,
  ⟨4195,2306,4331,44,5117471,25689553509362⟩,
  ⟨4195,2306,4357,43,5359781,26531480888515⟩,
  ⟨6430,3535,5972,40,5533235,153663943886022⟩,
  ⟨6430,3535,5994,40,5706688,154895594494814⟩]) Kq
theorem ngn9:Contact.GridCertificate 131994 8 12 145000000000000000:=
 grid_sound_fast18 (xs:=[
  ⟨5090,2035,4170,54,1310163,20173113918130⟩,
  ⟨5273,1950,4297,51,1386217,20477305893532⟩,
  ⟨5273,1950,4319,51,1461708,20738323199356⟩,
  ⟨5273,1950,4333,50,1536118,21013791260115⟩,
  ⟨5273,1950,4354,50,1610372,21267130967392⟩,
  ⟨5273,1950,4375,50,1682885,21522036082345⟩,
  ⟨5273,1950,4396,50,1753561,21778497893847⟩,
  ⟨5273,1950,4406,49,1823392,22027813216562⟩,
  ⟨5273,1950,4436,50,1881716,22271270220487⟩,
  ⟨5090,2035,4328,51,1935326,22484656332202⟩,
  ⟨6657,2662,5671,66,1985375,66402344427383⟩,
  ⟨5273,1950,4456,48,2035731,22794094029313⟩,
  ⟨5273,1950,4470,48,2086047,22970736513058⟩,
  ⟨5273,1950,4483,48,2131556,23135371142142⟩,
  ⟨5090,2035,4373,49,2177018,23378613531260⟩,
  ⟨5090,2035,4385,49,2221737,23537357688750⟩,
  ⟨5090,2035,4398,49,2269035,23709920129876⟩,
  ⟨5090,2035,4411,49,2315195,23883092600982⟩,
  ⟨5090,2035,4411,48,2360635,24064184801596⟩,
  ⟨5090,2035,4423,48,2407555,24225756844984⟩,
  ⟨5090,2035,4436,48,2456842,24401377393230⟩,
  ⟨5090,2035,4450,48,2508548,24591182793441⟩,
  ⟨5090,2035,4464,48,2558844,24781684513444⟩,
  ⟨5090,2035,4463,47,2609803,24970224787551⟩,
  ⟨5090,2035,4492,48,2654793,25164758946486⟩,
  ⟨4921,2115,4378,48,2699207,25398483129833⟩,
  ⟨4921,2115,4391,48,2751136,25584709367855⟩,
  ⟨4921,2115,4402,48,2793721,25742766399943⟩,
  ⟨5090,2035,4507,46,2835915,25803338238441⟩,
  ⟨4921,2115,4409,47,2883954,26079364466819⟩,
  ⟨4921,2115,4422,47,2937086,26268831035719⟩,
  ⟨4921,2115,4436,47,2992699,26473552697114⟩,
  ⟨4921,2115,4451,47,3050931,26693674196413⟩,
  ⟨4921,2115,4449,46,3113463,26923017078808⟩,
  ⟨4921,2115,4466,46,3183341,27175806234706⟩,
  ⟨4921,2115,4484,46,3255479,27444576722882⟩,
  ⟨4921,2115,4485,45,3335831,27742085074485⟩,
  ⟨4762,2190,4407,46,3425789,28127827932869⟩,
  ⟨4762,2190,4332,41,3534373,28517019964592⟩,
  ⟨8082,2989,6002,1,3566680,154661891998669⟩]) Kq
theorem ngo0:Contact.GridCertificate 131994 9 12 145000000000000000:=
 grid_sound_fast18 (xs:=[
  ⟨5000,2000,4137,53,1440320,19274351251999⟩,
  ⟨5183,1917,4259,50,1512199,19531109110866⟩,
  ⟨5183,1917,4280,50,1582950,19770820159830⟩,
  ⟨5183,1917,4291,49,1654137,20003396187935⟩,
  ⟨5183,1917,4311,49,1724211,20234905317555⟩,
  ⟨5183,1917,4331,49,1792412,20467781700500⟩,
  ⟨5183,1917,4339,48,1857846,20683895525986⟩,
  ⟨5183,1917,4357,48,1922366,20896223839423⟩,
  ⟨5183,1917,4375,48,1985017,21109651109128⟩,
  ⟨5183,1917,4392,48,2042107,21312225158794⟩,
  ⟨5000,2000,4284,49,2095347,21508183675101⟩,
  ⟨5183,1917,4407,47,2141309,21632922721300⟩,
  ⟨5183,1917,4419,47,2183724,21777923971567⟩,
  ⟨5000,2000,4307,48,2222997,21951536229038⟩,
  ⟨5000,2000,4318,48,2264671,22090139414327⟩,
  ⟨5000,2000,4330,48,2309047,22241827930921⟩,
  ⟨5000,2000,4342,48,2352302,22394020241979⟩,
  ⟨5000,2000,4354,48,2394434,22546713904109⟩,
  ⟨5000,2000,4352,47,2440800,22696703108434⟩,
  ⟨5000,2000,4364,47,2487621,22850943544492⟩,
  ⟨5000,2000,4377,47,2536913,23018600916580⟩,
  ⟨5000,2000,4390,47,2584901,23186841180392⟩,
  ⟨5000,2000,4388,46,2632973,23355389604304⟩,
  ⟨5000,2000,4401,46,2684753,23526151153622⟩,
  ⟨5000,2000,4414,46,2734892,23697499981918⟩,
  ⟨4830,2076,4317,47,2781635,23868308494930⟩,
  ⟨4830,2076,4330,47,2832942,24045532628658⟩,
  ⟨6317,2715,5671,61,2883791,70915446651318⟩,
  ⟨4830,2076,4357,47,2935035,24415501684295⟩,
  ⟨4830,2076,4350,46,2982288,24546768008720⟩,
  ⟨4830,2076,4363,46,3034870,24727179848100⟩,
  ⟨4830,2076,4360,45,3091512,24931084171562⟩,
  ⟨4830,2076,4374,45,3152364,25127814302769⟩,
  ⟨4830,2076,4390,45,3219700,25353477375619⟩,
  ⟨4670,2148,4289,45,3290004,25573429672040⟩,
  ⟨4830,2076,4407,44,3369042,25864282952840⟩,
  ⟨4670,2148,4327,45,3454034,26131145124860⟩,
  ⟨4670,2148,4330,44,3552396,26471120433527⟩,
  ⟨4670,2148,4314,42,3656211,26861644503331⟩,
  ⟨7403,3182,6557,52,3745014,149707773549202⟩]) Kq
theorem ngn3:Contact.GridCertificate 131994 10 12 145000000000000000:=
 grid_sound_fast18 (xs:=[
  ⟨4913,1964,4088,51,1553721,18300558036375⟩,
  ⟨5096,1885,4209,48,1622152,18606161509973⟩,
  ⟨5096,1885,4227,48,1688140,18803737602890⟩,
  ⟨5096,1885,4246,48,1756103,19013460792745⟩,
  ⟨5096,1885,4264,48,1818793,19213249986346⟩,
  ⟨5096,1885,4271,47,1882144,19410050407217⟩,
  ⟨5096,1885,4288,47,1944860,19601100078794⟩,
  ⟨5096,1885,4305,47,2005797,19793101179760⟩,
  ⟨5096,1885,4310,46,2062423,19984798781668⟩,
  ⟨4913,1964,4213,48,2112673,20089196494788⟩,
  ⟨4913,1964,4227,48,2162863,20254568803290⟩,
  ⟨4913,1964,4240,48,2207951,20408729287372⟩,
  ⟨7529,3011,6515,74,2245502,113343860567761⟩,
  ⟨4913,1964,4246,47,2282422,20631246453757⟩,
  ⟨4913,1964,4256,47,2320460,20751244093775⟩,
  ⟨4913,1964,4267,47,2361314,20883634052435⟩,
  ⟨4913,1964,4278,47,2401120,21016433571401⟩,
  ⟨4913,1964,4275,46,2442706,21147955534931⟩,
  ⟨4913,1964,4285,46,2483704,21269830076576⟩,
  ⟨4913,1964,4296,46,2527479,21404281888139⟩,
  ⟨4913,1964,4308,46,2572898,21551814968136⟩,
  ⟨4913,1964,4320,46,2616553,21699996385075⟩,
  ⟨4913,1964,4331,46,2655173,21836254783420⟩,
  ⟨4913,1964,4326,45,2696141,21963283418479⟩,
  ⟨4913,1964,4337,45,2740772,22100874161727⟩,
  ⟨4913,1964,4348,45,2783909,22238870789516⟩,
  ⟨4743,2039,4249,46,2825818,22360229289212⟩,
  ⟨4743,2039,4261,46,2874281,22515790180490⟩,
  ⟨4743,2039,4256,45,2921507,22666495607958⟩,
  ⟨4743,2039,4269,45,2979225,22836956617257⟩,
  ⟨6202,2666,5619,60,3028254,67356617249662⟩,
  ⟨4743,2039,4293,45,3079919,23153160185730⟩,
  ⟨4583,2107,4191,45,3138490,23236717030929⟩,
  ⟨4743,2039,4303,44,3198444,23523390568760⟩,
  ⟨4743,2039,4318,44,3263204,23724494785985⟩,
  ⟨4743,2039,4335,44,3332949,23954582128330⟩,
  ⟨4583,2107,4234,44,3411500,24086154765149⟩,
  ⟨4583,2107,4254,44,3498186,24364997192927⟩,
  ⟨4583,2107,4256,43,3595392,24676583102680⟩,
  ⟨4583,2107,4280,43,3700184,25019295288289⟩,
  ⟨4386,2193,4160,43,3818970,25206824224917⟩,
  ⟨7269,3124,6555,54,3923348,142450197654143⟩]) Kq
theorem ngn4:Contact.GridCertificate 131994 11 12 145000000000000000:=
 grid_sound_fast18 (xs:=[
  ⟨6314,2525,5297,65,1680133,51149404953253⟩,
  ⟨5011,1853,4170,47,1744414,17732347722205⟩,
  ⟨5011,1853,4187,47,1806072,17911510828912⟩,
  ⟨5011,1853,4194,46,1867327,18100080121636⟩,
  ⟨5011,1853,4210,46,1929321,18270799260616⟩,
  ⟨5011,1853,4226,46,1989425,18442443535142⟩,
  ⟨5011,1853,4242,46,2047138,18615186081868⟩,
  ⟨5011,1853,4257,46,2099187,18777875676231⟩,
  ⟨5011,1853,4259,45,2146955,18933339324704⟩,
  ⟨5011,1853,4271,45,2192503,19064877672015⟩,
  ⟨6314,2525,5449,61,2235096,55989025343719⟩,
  ⟨4828,1931,4171,46,2283148,19267814408146⟩,
  ⟨6314,2525,5480,61,2322362,56779083645517⟩,
  ⟨7400,2959,6427,71,2363141,107614305627579⟩,
  ⟨4828,1931,4201,46,2400607,19611008661665⟩,
  ⟨4828,1931,4211,46,2436743,19726409720763⟩,
  ⟨6314,2525,5516,60,2468907,58049344010272⟩,
  ⟨4828,1931,4215,45,2504955,19936960992155⟩,
  ⟨4828,1931,4224,45,2541588,20042071799482⟩,
  ⟨4828,1931,4233,45,2577187,20147449945784⟩,
  ⟨4828,1931,4243,45,2615532,20264849164949⟩,
  ⟨4828,1931,4252,45,2648959,20370788558188⟩,
  ⟨6314,2525,5558,58,2681681,59923713480700⟩,
  ⟨6314,2525,5569,58,2716626,60216003749551⟩,
  ⟨6314,2525,5580,58,2750744,60508971815046⟩,
  ⟨6314,2525,5592,58,2787101,60829343532770⟩,
  ⟨6314,2525,5604,58,2822561,61150515845263⟩,
  ⟨7139,3068,6399,69,2858509,115252660017027⟩,
  ⟨4658,2002,4189,45,2899976,21023502024279⟩,
  ⟨4658,2002,4200,45,2944456,21159291230120⟩,
  ⟨4658,2002,4195,44,3000476,21305528094504⟩,
  ⟨4658,2002,4209,44,3062274,21480340322703⟩,
  ⟨4658,2002,4224,44,3126047,21668352352219⟩,
  ⟨4658,2002,4240,44,3190835,21870395700998⟩,
  ⟨4498,2068,4138,44,3259921,21920247079040⟩,
  ⟨4658,2002,4252,43,3324439,22255324148196⟩,
  ⟨4498,2068,4149,43,3395278,22311274058845⟩,
  ⟨4498,2068,4167,43,3475399,22549853907677⟩,
  ⟨4498,2068,4167,42,3563494,22819129832614⟩,
  ⟨4498,2068,4188,42,3659999,23102410521569⟩,
  ⟨4303,2151,4067,42,3768060,23199647374197⟩,
  ⟨4303,2151,4071,41,3887306,23565834001061⟩,
  ⟨4081,2244,3847,37,4032818,23560769169445⟩,
  ⟨7139,3068,5992,31,4101682,135962800699603⟩]) Kq
end Aster71.Biv
end
end
