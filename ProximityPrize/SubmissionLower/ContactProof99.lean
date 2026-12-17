import ProximityPrize.SubmissionLower.Select99

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
noncomputable section
namespace Koala6980.Height2415
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6993Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6993.HeightContact (seed_motion filteredRows)
open Koala6993.HeightFactors
open Koala6979.Finish14
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

open K1_13_4_4 (factorProduct)
open Low6993FatQuotient (top_axes)
variable {Γ: Finset K} {s:K → Polynomial K} {w:I→K}
theorem contact99 (hw:Agree99 w Γ s) (P:PoleData Γ s)
    (hh:P.H.natDegree ≤ 2411) : Joined99 Γ s := by
  classical
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  obtain ⟨F,choose⟩:=choices99 hw P L hh
  obtain ⟨init⟩:=choose 0
  by_cases low:∀ f∈init.D.moving,f.degreeOf (some 2)=0
  · exact plain_case99 init low
  push Not at low
  obtain ⟨f,hf,top⟩:=low
  obtain ⟨irr,ha,hu⟩:=init.D.moving_kind f hf
  have forced:=init.forced f hf
  have prof:=single99 (main99 0) (mainRank99 w P L hh 0) irr ha hu forced
  obtain ⟨hj,i,r,n,c,t,ht,hrem⟩:=primary99 prof irr.ne_zero (Nat.pos_of_ne_zero top) hu
  obtain ⟨V,vn,vt,vi,ve⟩:=extra99 hw P L hh f irr ha hu hj ht
  obtain ⟨nextRow⟩:=choose i
  let D:=nextRow.D
  have ff:=nextRow.retains f (shrink99 w P L i f forced)
  obtain ⟨e,he,assoc⟩:=D.contains f irr ha hu (init.D.movBoth f hf).1 ff
  have eb:jetTotal e=jetTotal f:=(weight_eq assoc irr.ne_zero _).symm
  have ej:jetIndex e=2:=by
    rw [← hj]
    exact (weight_eq assoc irr.ne_zero _).symm
  have eu:seedDegree e=seedDegree f:=(weight_eq_axis assoc irr.ne_zero none).symm
  let A:=D.moving.erase e
  have sub:A⊆D.moving:=Finset.erase_subset _ _
  obtain ⟨bs,js,us⟩:=sums99 D.moving (fun g hg => (D.moving_kind g hg).1.ne_zero)
  have be:jetTotal (factorProduct D.moving)=jetTotal f+bSum99 A:=by
    rw [bs,← eb,add_comm]
    exact (Finset.sum_erase_add D.moving jetTotal he).symm
  have je:jetIndex (factorProduct D.moving)=2+jSum99 A:=by
    rw [js,← ej,add_comm]
    exact (Finset.sum_erase_add D.moving jetIndex he).symm
  have ue:seedDegree (factorProduct D.moving)=seedDegree f+uSum99 A:=by
    rw [us,← eu,add_comm]
    exact (Finset.sum_erase_add D.moving seedDegree he).symm
  have head:0<jSum99 A → 0<bSum99 A ∧ 0<uSum99 A:=by
    intro pos
    obtain ⟨g,hg⟩:=Finset.nonempty_of_sum_ne_zero (Nat.ne_of_gt pos)
    obtain ⟨_,hg₁,hg₂⟩:=D.moving_kind g (sub hg)
    exact ⟨hg₁.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg),
      hg₂.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg)⟩
  obtain ⟨lim,jm,tb,tj⟩:=tax99 ha hu ht hrem nextRow.hm be je ue head
  have simple:∀g∈A,g.degreeOf (some 2)=0:=by
    intro g hg
    by_contra ng
    have le:jetIndex g≤1:=(Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg).trans jm
    have gt:=(top_axes (D.moving_kind g (sub hg)).1.ne_zero (Nat.pos_of_ne_zero ng)).2
    omega
  refine conclude99 P ht.2.1 D A sub lim simple nextRow.hf tb tj V vn vt vi ?_ nextRow.hOrders
  intro γ hγ g hg hn hz
  have eq:g=e:=Classical.byContradiction fun ng => hn (Finset.mem_erase.mpr ⟨ng,hg⟩)
  subst g
  apply ve γ hγ
  have dv:=map_dvd (MvPolynomial.eval
    (atPoint (inclConst (P.z γ)) (trajectory (extend (s γ))))) assoc.symm.dvd
  rw [hz] at dv
  exact eq_zero_of_zero_dvd dv

end Koala6980.Height2415
end

