import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.TrialChoice
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt

theorem narrowFee:bill 350 154 42 66 85 440 260=2101409168:=by
 have hg:Guards 350 154 42 66 85 64 260:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 350 154 42 66 85 260:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=2101409168) (C:=33391283) hg hr
  Dp Dp Dp Dp (by decide+kernel) (by decide+kernel)
 rw[show 350+154-64=440 from rfl] at hbill
 exact hbill

theorem narrowVolume:volume 350 154 42 66 85 440 132125 (260*178305)=551464045642900:=
 facetVolume Dp Dp Dp (by decide+kernel)

end Aster71.Bevel.Tilt

namespace Aster71.Contact.JointSeed.Common
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a w b u v j:ℕ}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{H F:MvPolynomial Coord E}{fam:Family}{ρ:K →+* k}

theorem debit_order{d d' c:ℕ}(h:d≤d'):
  Layers.debit a w c d'≤Layers.debit a w c d:=by
 unfold Layers.debit
 split
 · rename_i hc
   rw[if_pos ⟨hc.1,h.trans hc.2⟩,←flat.frame_rank ℚ,←flat.frame_rank ℚ]
   exact Submodule.finrank_mono (flat.frame_mono le_rfl (Nat.sub_le_sub_left h _))
 exact Nat.zero_le _

theorem occ_le(hb:0<b)(hu:v≤u)(hp:0<v):
  occupancy a w b u 0 0 0 a≤Tests.occI a w 1 v 0 0 0:=by
 rw[Tests.occI_eq (by decide:0<1) hp (by simp) (by simp)]
 refine(occupancy_width hb ..).trans ?_
 exact sum_le_sum fun j _=>debit_order (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) hu) _)

variable[CharP E 2130706433]

theorem longer{y:K→ Coord→E}(g:MidConcrete k fam y)
  (hH:TypeCap H b u)(hd:pderiv 3 H≠0)(hu:19≤u):
  aux k fam.labels y 7619 H:=by
 have he:Tests.occI 7619 3284 1 19 0 0 0*46180<13268297451725276013:=
  by decide+kernel
 apply g.supply'.auxiliary (Prior.none _ _ _ _ 0) hH hd isRelPrime_one_left Dp
 refine lt_of_le_of_lt (Nat.cast_le.mpr (occ_le hH.degree_pos hu Dp)) ?_
 rw[midShortSum,Entry.shortSum,lt_div_iff₀ (by norm_num)]
 exact_mod_cast he

theorem pick_partial{y:K→ Coord→E}
  (h:brief k fam.labels y 350 (j+1) F)(hw:WeightCap Fin.val 154 F)(hh:Prime H)
  (hd:pderiv 3 H≠0)(hj:j<2130706433)(hf:¬H^(j+1)∣F):
  ∃P,P∉Ideal.span {H}∧P.totalDegree≤350∧WeightCap Fin.val 154 P ∧
   ShortEq k P∧ ∀z∈fam.labels,eval (y z) P=0:=by
 induction j generalizing F with
 | zero=>
  rw[zero_add,pow_one] at hf
  refine⟨F,fun he=>hf (Ideal.mem_span_singleton.mp he),h.1,hw,h.2.2.1,fun x hx=> ?_⟩
  rw[←aeval_eq_eval,←thick_one]
  exact h.2.2.2 x hx
 | succ j ih=>
  by_cases hn:H^(j+1)∣F
  · exact ih h.diff ((hw.pd 3).mono (Nat.sub_le ..)) (by omega)
     (drop_power hh hd (by omega) hj hf hn)
  exact ih h.lower hw (by omega) hn

theorem modest(ρ:K →+* k)(fam:Family):
  592240706708≤finrank k (vault (grid ρ) (word ρ fam) 260 350 154 154 132125 (260*178305)):=
 Bevel.Tilt.facetBound (grid ρ) (word ρ fam) IRSProfile.card_index (by decide:42≤154)
  Bevel.Tilt.narrowFee Bevel.Tilt.narrowVolume (by decide+kernel)

variable[CharP k 2130706433]

theorem shorter(ρ:K →+* k)(fam:Family)
  (fit:∀{z},z∈fam.labels→(fam.g z).natDegree≤132125)
  (hH:TypeCap H b u)(hd:pderiv 3 H≠0)(hu:51≤u):
  ∃P,P∉Ideal.span {H}∧P.totalDegree≤350∧WeightCap Fin.val 154 P ∧
   ShortEq k P∧ ∀z∈fam.labels,eval (fieldJet E ρ fam z) P=0:=by
 have hcount:Tests.occI 350 154 1 51 0 0 0*46180<592240706708:=
  by decide+kernel
 by_contra hn
 have h₁:(∑j∈range 350,finrank E (Entry.tier E ρ fam 260 350 154 j)) ≤
   occupancy 350 154 b u 0 0 0 350:=by
  refine sum_le_sum fun j hj=> ?_
  apply(Entry.tier_stage (E:=E) ρ fam fit 260 350 154 j).forced
   (Prior.none _ _ _ _ 0) hH isRelPrime_one_left
  have hm:Entry.tier E ρ fam 260 350 154 j ≤
    (Ideal.span {H^(j+1)}).restrictScalars E:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨R,hR,rfl⟩
   apply Ideal.mem_span_singleton.mpr
   by_contra hv
   have hcap:=flat_mem.mp (vault_cap (E:=E) hR)
   have hw:WeightCap Fin.val 154 (toE R):=Finset.sup_le_iff.mp hcap.2
   have hshort:ShortEq k (toE R):=by
    refine⟨R,504,260*178305,⟨?_,?_⟩,by decide,rfl⟩
    · intro x hx
      have hh:=(phys_mem.mp (mem_vault.mp hR).1 x hx).2
      unfold Entry.heightAt at hh
      omega
    intro x hx
    obtain⟨ha,hb,_⟩:=entry.mp (phys_mem.mp (mem_vault.mp hR).1 x hx).1
    exact Nat.add_le_add ha hb
   have hb:brief k fam.labels (fieldJet E ρ fam) 350 (j+1) (toE R):=
    ⟨hcap.1,hw.mono Dp,hshort,fun z hz=>Entry.vault_order hR fit hz⟩
   exact hn (pick_partial hb hw hH.prime hd ((mem_range.mp hj).trans Dp) hv)
  exact fun F hF=>Ideal.mem_span_singleton.mp (hm hF)
 have h₂:=h₁.trans (occ_le hH.degree_pos hu Dp)
 have h₃:=(modest ρ fam).trans (Entry.tier_bill (E:=E) ρ fam fit 260 350 154)
 rw[Nat.mul_comm] at hcount
 exact hcount.not_ge (h₃.trans (Nat.mul_le_mul_left _ h₂))

end Aster71.Contact.JointSeed.Common
end
