import ProximityPrize.SubmissionLower.Band78A2_RootBundle
import ProximityPrize.SubmissionLower.Band78A2_RootCert
import ProximityPrize.SubmissionLower.Band78_SuperstrikeRect

namespace Band78A2

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace C18
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A2.WideData (freeShape reserve introIndices)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6978.Band2429.ExactRank (rank)
open Koala6978.SuperstrikeCore (lamNear muNear K0n)
open Koala6978.SuperstrikeRect
  (exactMaxExcess exactMaxExcess_sound RectGD XqI YqI objQ gridFast gridFast_sound)
open K1 (I K p)
open K1_14 (Shape)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass sectionDegree)
open Far6969RescueGeometry (Model Family)
open P1_7_4 (Mass massQ running weightedBill degreeVector introWeight dotQ dotQ_mono_mass)
open Research6970.Height2313.Lower6960.Prefix6969Rates (curveMarks)
open scoped Classical BigOperators
open Koala6978.Band78A2.WideShrink
open C10
open C15

/-! ### Box-Restricted Caps and Tier Validity -/

def capABox (i1 : Fin 25) (a0 a1 a2 r1Hi r2Hi : ℕ) (k : Fin 4) : ℕ :=
  let dMax : Fin 3 → ℕ := ![degreeVector (freeShape 0) 0 - a0,
                             degreeVector (freeShape 0) 1 - a1,
                             degreeVector (freeShape 0) 2 - a2]
  match k with
  | 0 => classMass (freeShape i1) dMax 0
  | 1 => min (classMass (freeShape i1) dMax 1) r1Hi
  | 2 => min (classMass (freeShape i1) dMax 2) r2Hi
  | 3 => classMass (freeShape i1) dMax 3

def capBBox (s : Shape) (is : List (Fin 25)) (b0 b1 b2 : ℕ) (k : Fin 4) : ℕ :=
  tailCap s is ![b0, b1, b2] k

structure TierValidEBox (prof : Profile) (t : Tier) (i1 : Fin 25) (is : List (Fin 25))
    (a0 a1 a2 b0 b1 b2 r1Hi r2Hi : ℕ) : Prop where
  intro : introIndices = i1 :: is
  mono : ∀ i : Fin 25, t.aB i.val ≤ t.aA i.val
  okB : ∀ i : Fin 25, Band.near.RateOK ((t.aB i.val : ℕ) : ℚ) ((t.h i.val : ℕ) : ℚ)
  okA : ∀ i : Fin 25, Band.near.RateOK ((t.aA i.val : ℕ) : ℚ) ((t.h i.val : ℕ) : ℚ)
  specB : ∀ i : Fin 25, dotQ (cutWeightE prof 0 i.val)
    (fun k => min (prof.history i.val k) ((capBBox (prof.movingShape 0) is b0 b1 b2 k : ℕ) : ℚ)) ≤ ((t.aB i.val : ℕ) : ℚ)
  specA : ∀ i : Fin 25, dotQ (cutWeightE prof 0 i.val)
    (fun k => min (prof.history i.val k) ((capABox i1 a0 a1 a2 r1Hi r2Hi k : ℕ) : ℚ)) ≤ ((t.aA i.val : ℕ) : ℚ)

theorem tierValidEBox_of_fast (prof : Profile) (t : Tier) (i1 : Fin 25) (is : List (Fin 25))
    (a0 a1 a2 b0 b1 b2 r1Hi r2Hi : ℕ) (cA cB : Fin 4 → ℕ)
    (hint : introIndices = i1 :: is)
    (hcA : ∀ k, capABox i1 a0 a1 a2 r1Hi r2Hi k ≤ cA k)
    (hcB : ∀ k, capBBox (prof.movingShape 0) is b0 b1 b2 k ≤ cB k)
    (hmono : (List.range 25).all (fun i => Nat.ble (t.aB i) (t.aA i)) = true)
    (hrB : checkRateOKListNear t.rateB t.height 25 = true)
    (hrA : checkRateOKListNear t.rateA t.height 25 = true)
    (hdB : (List.range 25).all (fun i => decide (dot4 (cutWeightE prof 0 i)
      (fun k => min (prof.history i k) ((cB k : ℕ) : ℚ)) ≤ ((t.aB i : ℕ) : ℚ))) = true)
    (hdA : (List.range 25).all (fun i => decide (dot4 (cutWeightE prof 0 i)
      (fun k => min (prof.history i k) ((cA k : ℕ) : ℚ)) ≤ ((t.aA i : ℕ) : ℚ))) = true) :
    TierValidEBox prof t i1 is a0 a1 a2 b0 b1 b2 r1Hi r2Hi where
  intro := hint
  mono i := Nat.le_of_ble_eq_true (List.all_eq_true.mp hmono i.val (List.mem_range.mpr i.isLt))
  okB i := rateOK_of_fast _ _ hrB i
  okA i := rateOK_of_fast _ _ hrA i
  specB i := by
    have h := of_decide_eq_true (List.all_eq_true.mp hdB i.val (List.mem_range.mpr i.isLt))
    rw [← dotQ_eq_dot4] at h
    exact (dotQ_mono_mass (fun _ => Nat.cast_nonneg _)
      (fun k => min_le_min le_rfl ((Nat.cast_le (α := ℚ)).mpr (hcB k)))).trans h
  specA i := by
    have h := of_decide_eq_true (List.all_eq_true.mp hdA i.val (List.mem_range.mpr i.isLt))
    rw [← dotQ_eq_dot4] at h
    exact (dotQ_mono_mass (fun _ => Nat.cast_nonneg _)
      (fun k => min_le_min le_rfl ((Nat.cast_le (α := ℚ)).mpr (hcA k)))).trans h

/-! ### Box-Restricted Per-Parent Curve Count and Loss Bound -/

theorem parent_size_box {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (iC : InitialC R)
    {i1 : Fin 25} {is : List (Fin 25)} (hint : introIndices = i1 :: is)
    {S : Finset (Ideal Ambient)} {d rest : Fin 3 → ℕ} {cs' : List ClassCover}
    (hcs : iC.cs = (S, d) :: cs') (hsum : ∀ j, d j + rest j = iC.total j)
    (htail : Split (prof.movingShape 0) is rest cs')
    {a0 a1 a2 b0 b1 b2 r1Hi r2Hi : ℕ}
    (ha0 : a0 ≤ rest 0) (ha1 : a1 ≤ rest 1) (ha2 : a2 ≤ rest 2)
    (hb0 : rest 0 ≤ b0) (hb1 : rest 1 ≤ b1) (hb2 : rest 2 ≤ b2)
    (hr1 : classMass (freeShape i1) d 1 - mass (iC.ini.rankExit ∩ S) 1 ≤ r1Hi)
    (hr2 : classMass (freeShape i1) d 2 - mass (iC.ini.rankExit ∩ S) 2 ≤ r2Hi)
    {i : ℕ} (hi : i < 25) {J : Ideal Ambient} (mem : J ∈ iC.ini.lost i) (k : Fin 4) :
    (J ∈ headClass iC.cs → sectionDegree J k ≤ capABox i1 a0 a1 a2 r1Hi r2Hi k) ∧
    (J ∉ headClass iC.cs → sectionDegree J k ≤ capBBox (prof.movingShape 0) is b0 b1 b2 k) := by
  have live : J ∈ iC.ini.live i := (mem_sdiff.mp mem).1
  have par : J ∈ iC.ini.parents := by
    have h := live; rw [Initial.live, ite_eq_left hi] at h; exact (mem_filter.mp h).1
  have hU : J ∈ unionAll iC.cs := iC.sub (mem_union_right _ par)
  have hdMax : ∀ j : Fin 3, d j ≤ (![degreeVector (freeShape 0) 0 - a0,
      degreeVector (freeShape 0) 1 - a1, degreeVector (freeShape 0) 2 - a2] : Fin 3 → ℕ) j := by
    intro j; have hs := hsum j; have ht := iC.total_le j
    match j with
    | 0 => change d 0 ≤ degreeVector (freeShape 0) 0 - a0; omega
    | 1 => change d 1 ≤ degreeVector (freeShape 0) 1 - a1; omega
    | 2 => change d 2 ≤ degreeVector (freeShape 0) 2 - a2; omega
  have hdata : iC.data = (d, mass (iC.ini.rankExit ∩ S) 1, mass (iC.ini.rankExit ∩ S) 2) ::
      classData (iC.ini.rankExit \ S) cs' := by unfold InitialC.data; rw [hcs]; rfl
  constructor
  · intro hhd
    have hmemI : J ∈ iC.ini.live i ∩ headClass iC.cs := mem_inter.mpr ⟨live, hhd⟩
    have hq : ((sectionDegree J k : ℕ) : ℚ) ≤ ((headMass i1 iC.data k - headExit iC.data k : ℕ) : ℚ) :=
      ((Nat.cast_le (α := ℚ)).mpr (member_le_mass hmemI k)).trans
        ((head_cap iC hint hi k).trans (min_le_right _ _))
    have hnat : sectionDegree J k ≤ headMass i1 iC.data k - headExit iC.data k := by exact_mod_cast hq
    rw [hdata] at hnat
    have hcm := classMass_mono (freeShape i1) hdMax k
    fin_cases k
    · exact hnat.trans ((Nat.sub_le _ _).trans hcm)
    · exact le_min (hnat.trans ((Nat.sub_le _ _).trans hcm)) (hnat.trans hr1)
    · exact le_min (hnat.trans ((Nat.sub_le _ _).trans hcm)) (hnat.trans hr2)
    · exact hnat.trans ((Nat.sub_le _ _).trans hcm)
  · intro hnhd
    rw [hcs] at hU hnhd
    have h2 : J ∈ unionAll cs' := (mem_union.mp hU).resolve_left hnhd
    exact tail_size htail ![b0, b1, b2]
      (fun j => match j with | 0 => hb0 | 1 => hb1 | 2 => hb2)
      J h2 k

theorem loss_count_root_box {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt} (iC : InitialC R)
    (P : CutPartsE iC.ini) (t : Tier) (rc : Fin 4 → ℕ) {i1 : Fin 25} {is : List (Fin 25)}
    {a0 a1 a2 b0 b1 b2 r1Hi r2Hi : ℕ}
    (tv : TierValidEBox prof t i1 is a0 a1 a2 b0 b1 b2 r1Hi r2Hi)
    {S : Finset (Ideal Ambient)} {d rest : Fin 3 → ℕ} {cs' : List ClassCover}
    (hcs : iC.cs = (S, d) :: cs') (hsum : ∀ j, d j + rest j = iC.total j)
    (htail : Split (prof.movingShape 0) is rest cs')
    (ha0 : a0 ≤ rest 0) (ha1 : a1 ≤ rest 1) (ha2 : a2 ≤ rest 2)
    (hb0 : rest 0 ≤ b0) (hb1 : rest 1 ≤ b1) (hb2 : rest 2 ≤ b2)
    (hr1 : classMass (freeShape i1) d 1 - mass (iC.ini.rankExit ∩ S) 1 ≤ r1Hi)
    (hr2 : classMass (freeShape i1) d 2 - mass (iC.ini.rankExit ∩ S) 2 ≤ r2Hi)
    (hi : M.overhead.toNat ≤ Band.near.last) {newLoss : ℕ}
    (hcell : cellLossE prof t rc i1 iC.tot iC.data ≤ newLoss) :
    P.books.lossMarks.card + chargeE rc iC.ini.final ≤ newLoss := by
  let ini := iC.ini
  let C := P.books
  have pcnt : ∀ i < 25, ∀ J ∈ ini.lost i,
      ((curveMarks R.family (P.part i J)).card : ℚ) ≤
        (((t.aB i : ℕ) : ℚ) + (if J ∈ headClass iC.cs then ((t.aA i - t.aB i : ℕ) : ℚ) else 0)) *
          dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
        ((t.h i : ℕ) : ℚ) * dotQ (cutWeightE prof 1 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
        dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) := by
    intro i hi25 J mem
    have costJ (fee : Fin 3) : ((P.part i J).cost fee : ℚ) ≤
        dotQ (cutWeightE prof fee i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) := by
      have bound := (Nat.cast_le (α := ℚ)).mpr (P.cost i hi25 J mem fee)
      simpa only [cutWeightE, dotQ, K1_14_2_2.dot, Nat.cast_sum, Nat.cast_mul] using bound
    have wnn : ∀ k : Fin 4, (0 : ℚ) ≤ cutWeightE prof 0 i k := fun _ => Nat.cast_nonneg _
    have secle (k : Fin 4) : ((sectionDegree J k : ℕ) : ℚ) ≤ massQ (ini.lost i) k :=
      (Nat.cast_le (α := ℚ)).mpr (member_le_mass mem k)
    have global : ((P.part i J).cost 0 : ℚ) ≤ prof.seedLimit :=
      ((costJ 0).trans (dotQ_mono_mass wnn secle)).trans (seed_singleE ini hi25)
    have prime : (P.part i J).cost 0 < p := by exact_mod_cast global.trans_lt R.valid.seed_limit_small
    have live : J ∈ ini.live i := (mem_sdiff.mp mem).1
    have hist (k : Fin 4) : ((sectionDegree J k : ℕ) : ℚ) ≤ prof.history i k :=
      ((Nat.cast_le (α := ℚ)).mpr (member_le_mass live k)).trans (ini.cap_live hi25 k)
    have h0 : (0 : ℚ) ≤ ((t.h i : ℕ) : ℚ) := Nat.cast_nonneg _
    have m1 := mul_le_mul_of_nonneg_left (costJ 1) h0
    have c0 := costJ 0
    by_cases hd : J ∈ headClass iC.cs
    · rw [ite_eq_left hd]
      have size (k : Fin 4) : ((sectionDegree J k : ℕ) : ℚ) ≤
          min (prof.history i k) ((capABox i1 a0 a1 a2 r1Hi r2Hi k : ℕ) : ℚ) :=
        le_min (hist k) ((Nat.cast_le (α := ℚ)).mpr
          ((parent_size_box iC tv.intro hcs hsum htail ha0 ha1 ha2 hb0 hb1 hb2 hr1 hr2 hi25 mem k).1 hd))
      have deg : ((P.part i J).cost 0 : ℚ) ≤ ((t.aA i : ℕ) : ℚ) :=
        ((costJ 0).trans (dotQ_mono_mass wnn size)).trans (tv.specA ⟨i, hi25⟩)
      have count := Band.near.curve_count R.family hi (tv.okA ⟨i, hi25⟩) (P.part i J) global
        ((min_le_right _ _).trans deg) prime
      have e : ((t.aB i : ℕ) : ℚ) + ((t.aA i - t.aB i : ℕ) : ℚ) = ((t.aA i : ℕ) : ℚ) := by
        rw [Nat.cast_sub (tv.mono ⟨i, hi25⟩)]; ring
      rw [e]
      have m0 := mul_le_mul_of_nonneg_left (costJ 0) (Nat.cast_nonneg (t.aA i))
      linarith only [count, m0, m1, c0]
    · rw [ite_eq_right hd, add_zero]
      have size (k : Fin 4) : ((sectionDegree J k : ℕ) : ℚ) ≤
          min (prof.history i k) ((capBBox (prof.movingShape 0) is b0 b1 b2 k : ℕ) : ℚ) :=
        le_min (hist k) ((Nat.cast_le (α := ℚ)).mpr
          ((parent_size_box iC tv.intro hcs hsum htail ha0 ha1 ha2 hb0 hb1 hb2 hr1 hr2 hi25 mem k).2 hd))
      have deg : ((P.part i J).cost 0 : ℚ) ≤ ((t.aB i : ℕ) : ℚ) :=
        ((costJ 0).trans (dotQ_mono_mass wnn size)).trans (tv.specB ⟨i, hi25⟩)
      have count := Band.near.curve_count R.family hi (tv.okB ⟨i, hi25⟩) (P.part i J) global
        ((min_le_right _ _).trans deg) prime
      have m0 := mul_le_mul_of_nonneg_left (costJ 0) (Nat.cast_nonneg (t.aB i))
      linarith only [count, m0, m1, c0]
  have cbin : ∀ i < 25, ((curveMarks R.family (C.cover i)).card : ℚ) ≤
      dotQ (lossWeightE (t.base prof) i) (massQ (ini.lost i)) +
      dotQ (surchargeE prof t i) (massQ (ini.lost i ∩ headClass iC.cs)) +
      dotQ (cutWeightE prof 0 i) (massQ (ini.lost i)) := by
    intro i hi25
    have e : curveMarks R.family (C.cover i) =
        (ini.lost i).biUnion (fun J => curveMarks R.family (P.part i J)) := by
      show ((ini.lost i).biUnion fun J => (P.part i J).curves).biUnion _ = _
      exact Finset.biUnion_biUnion _ _ _
    have card : ((curveMarks R.family (C.cover i)).card : ℚ) ≤
        ∑ J ∈ ini.lost i, ((curveMarks R.family (P.part i J)).card : ℚ) := by
      rw [e]; exact_mod_cast card_biUnion_le
    refine card.trans ((sum_le_sum fun J mem => pcnt i hi25 J mem).trans_eq ?_)
    have split : ∀ J : Ideal Ambient,
        (((t.aB i : ℕ) : ℚ) + (if J ∈ headClass iC.cs then ((t.aA i - t.aB i : ℕ) : ℚ) else 0)) *
          dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
        ((t.h i : ℕ) : ℚ) * dotQ (cutWeightE prof 1 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
        dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) =
        ((t.aB i : ℕ) : ℚ) * dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
        (if J ∈ headClass iC.cs then ((t.aA i - t.aB i : ℕ) : ℚ) *
          dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) else 0) +
        ((t.h i : ℕ) : ℚ) * dotQ (cutWeightE prof 1 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) +
        dotQ (cutWeightE prof 0 i) (fun k => ((sectionDegree J k : ℕ) : ℚ)) := fun J => by split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun J _ => split J)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_dotQ, sum_dotQ, sum_dotQ]
    have e1 : dotQ (lossWeightE (t.base prof) i) (massQ (ini.lost i)) =
        ((t.aB i : ℕ) : ℚ) * dotQ (cutWeightE prof 0 i) (massQ (ini.lost i)) +
        ((t.h i : ℕ) : ℚ) * dotQ (cutWeightE prof 1 i) (massQ (ini.lost i)) := by
      rw [P1_7_4.dotQ_scale_add]; rfl
    have e2 : dotQ (surchargeE prof t i) (massQ (ini.lost i ∩ headClass iC.cs)) =
        ((t.aA i - t.aB i : ℕ) : ℚ) *
          dotQ (cutWeightE prof 0 i) (massQ (ini.lost i ∩ headClass iC.cs)) := dotQ_smul _ _ _
    rw [e1, e2]; ring
  have rank := rank_fee_split iC hi
  have cum : (C.lossMarks.card : ℚ) ≤ (ini.rankMarks.card : ℚ) +
      ∑ i ∈ range 25, ((curveMarks R.family (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ ini.rankMarks.card +
      ∑ i ∈ range 25, (curveMarks R.family (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have cuts : ∑ i ∈ range 25, ((curveMarks R.family (C.cover i)).card : ℚ) ≤
      ∑ i ∈ range 25, (dotQ (chargedWeightE (t.base prof) rc i) (massQ (ini.lost i)) +
        dotQ (surchargeE prof t i) (massQ (ini.lost i ∩ headClass iC.cs)) +
        dotQ (cutWeightE prof 0 i) (massQ (ini.lost i))) :=
    sum_le_sum (fun i mem => by
      have raw := cbin i (mem_range.mp mem)
      have mono : dotQ (lossWeightE (t.base prof) i) (massQ (ini.lost i)) ≤
          dotQ (chargedWeightE (t.base prof) rc i) (massQ (ini.lost i)) := by
        apply P1_7_4.dotQ_mono_weight (P1_7_4.massQ_nonneg _)
        intro k; unfold chargedWeightE; split
        · exact le_max_left _ _
        · exact le_rfl
      linarith only [raw, mono])
  rw [sum_add_distrib, sum_add_distrib] at cuts
  have bill := P1_7_4.bill_bound_with_final 25 (chargedWeightE (t.base prof) rc)
    (capsAfter prof iC.tot (exitX iC.data) (exitY iC.data))
    ini.live ini.lost (fun _ hi' => ini.next_sub hi') (fun _ _ => subset_rfl)
    (fun _ hi' => cap_after_split iC hi')
  have hfin : ini.live 25 = ini.final := by simp [Initial.live]
  rw [hfin] at bill
  have billS := P1_7_4.bill_bound 25 (surchargeE prof t) (capsA prof i1 iC.data)
    (fun i => ini.live i ∩ headClass iC.cs) (fun i => ini.lost i ∩ headClass iC.cs)
    (fun _ hi' => Finset.inter_subset_inter (ini.next_sub hi') subset_rfl)
    (fun i _ J hJ => by
      obtain ⟨a, b⟩ := mem_inter.mp hJ; obtain ⟨c, d⟩ := mem_sdiff.mp a
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨c, b⟩, fun h => d (mem_inter.mp h).1⟩)
    (fun _ hi' k => head_cap iC tv.intro hi' k)
  have hret : (chargeE rc ini.final : ℚ) ≤
      dotQ (running (chargedWeightE (t.base prof) rc) 25) (massQ ini.final) := by
    unfold chargeE dotQ massQ; push_cast
    exact Finset.sum_le_sum (fun k _ =>
      mul_le_mul_of_nonneg_right (retained_baseE (t.base prof) rc k) (Nat.cast_nonneg _))
  have hseed := seed_totalE ini
  have hrankQ : (ini.rankMarks.card : ℚ) ≤ (feeSum iC.data : ℚ) := by exact_mod_cast rank
  have hcard : C.lossMarks.card + chargeE rc ini.final ≤ cellLossE prof t rc i1 iC.tot iC.data := by
    apply C10.card_round; push_cast; linarith only [cum, cuts, bill, billS, hret, hseed, hrankQ]
  exact hcard.trans hcell

/-! ### Convex Tail Bound (`class_cost_cvx` and `tail_bound_cvx`) -/

def clsEllCvx (W : Fin 4 → Fin 3 → ℕ) (β : Fin 4 → ℕ) (a1 : ℕ) (j : Fin 3) : ℕ :=
  ell W (β 1 + a1) (β 2) β j

def clsKCvx (W : Fin 4 → Fin 3 → ℕ) (cap : Fin 3 → ℕ) (β : Fin 4 → ℕ) (a1 : ℕ) : ℕ :=
  (max Koala6978.SuperstrikeCore.K0n (exactMaxExcess (wmass W cap 1) (wmass W cap 2) ((β 1 + a1 : ℕ) : ℤ) ((β 2 : ℕ) : ℤ))).toNat

theorem lamNear_eq_band : Band.near.lambda = lamNear := by
  rw [lam_eq]; decide +kernel

theorem muNear_eq_band : Band.near.mu = muNear := by
  rw [mu_eq]; decide +kernel

theorem class_cost_cvx (W : Fin 4 → Fin 3 → ℕ) (cap : Fin 3 → ℕ) (β : Fin 4 → ℕ) (a1 : ℕ)
    (d : Fin 3 → ℕ) (M : Fin 4 → ℕ) (x y : ℕ)
    (hd : ∀ j, d j ≤ cap j) (hM : ∀ k, M k ≤ wmass W d k)
    (xy : x ≤ y) (hx : x ≤ M 1) (hy : y ≤ M 2) :
    costOf β M (d, x, y) ≤
      clsEllCvx W β a1 0 * d 0 + clsEllCvx W β a1 1 * d 1 + clsEllCvx W β a1 2 * d 2 +
        clsKCvx W cap β a1 := by
  have hx' : x ≤ wmass W cap 1 := (hx.trans (hM 1)).trans (wmass_mono W hd 1)
  have hy' : y ≤ wmass W cap 2 := (hy.trans (hM 2)).trans (wmass_mono W hd 2)
  have fee : ((feeOf (d, x, y) : ℕ) : ℚ) ≤ rank lamNear muNear x y := by
    rw [← lamNear_eq_band, ← muNear_eq_band]; exact fixed_le_rank_near x y xy
  have hex := exactMaxExcess_sound (Xb := (wmass W cap 1 : ℤ)) (Yb := (wmass W cap 2 : ℤ))
    (c1 := ((β 1 + a1 : ℕ) : ℤ)) (c2 := ((β 2 : ℕ) : ℤ)) (x := (x : ℚ)) (y := (y : ℚ))
    (Nat.cast_nonneg x) (by rw [Int.cast_natCast]; exact_mod_cast hx') (by exact_mod_cast xy) (by rw [Int.cast_natCast]; exact_mod_cast hy')
  have hKnn : (0 : ℤ) ≤ max Koala6978.SuperstrikeCore.K0n (exactMaxExcess (wmass W cap 1) (wmass W cap 2) ((β 1 + a1 : ℕ) : ℤ) ((β 2 : ℕ) : ℤ)) :=
    (by decide : (0 : ℤ) ≤ Koala6978.SuperstrikeCore.K0n).trans (le_max_left _ _)
  have hKeq : ((clsKCvx W cap β a1 : ℕ) : ℤ) =
      max Koala6978.SuperstrikeCore.K0n (exactMaxExcess (wmass W cap 1) (wmass W cap 2) ((β 1 + a1 : ℕ) : ℤ) ((β 2 : ℕ) : ℤ)) :=
    Int.toNat_of_nonneg hKnn
  have hKle : (exactMaxExcess (wmass W cap 1) (wmass W cap 2) ((β 1 + a1 : ℕ) : ℤ) ((β 2 : ℕ) : ℤ) : ℚ) ≤
      (clsKCvx W cap β a1 : ℚ) := by
    have : exactMaxExcess (wmass W cap 1) (wmass W cap 2) ((β 1 + a1 : ℕ) : ℤ) ((β 2 : ℕ) : ℤ) ≤
        ((clsKCvx W cap β a1 : ℕ) : ℤ) := by rw [hKeq]; exact le_max_right _ _
    exact_mod_cast this
  have hsum : clsEllCvx W β a1 0 * d 0 + clsEllCvx W β a1 1 * d 1 + clsEllCvx W β a1 2 * d 2 =
      (β 1 + a1) * wmass W d 1 + β 2 * wmass W d 2 + β 0 * wmass W d 0 + β 3 * wmass W d 3 := by
    simp only [clsEllCvx, ell, wmass]; ring
  rw [hsum]
  unfold costOf
  have m0 : (M 0 : ℚ) ≤ (wmass W d 0 : ℚ) := by exact_mod_cast hM 0
  have m1 : (M 1 : ℚ) ≤ (wmass W d 1 : ℚ) := by exact_mod_cast hM 1
  have m2 : (M 2 : ℚ) ≤ (wmass W d 2 : ℚ) := by exact_mod_cast hM 2
  have m3 : (M 3 : ℚ) ≤ (wmass W d 3 : ℚ) := by exact_mod_cast hM 3
  have xq : (x : ℚ) ≤ (M 1 : ℚ) := by exact_mod_cast hx
  have yq : (y : ℚ) ≤ (M 2 : ℚ) := by exact_mod_cast hy
  have goalQ : ((feeOf (d, x, y) + β 0 * M 0 + β 1 * (M 1 - x) + β 2 * (M 2 - y) + β 3 * M 3 : ℕ) : ℚ) ≤
      (((β 1 + a1) * wmass W d 1 + β 2 * wmass W d 2 + β 0 * wmass W d 0 + β 3 * wmass W d 3 +
        clsKCvx W cap β a1 : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub hx, Nat.cast_sub hy] at hex hKle ⊢
    have p0 := mul_nonneg (Nat.cast_nonneg (α := ℚ) (β 0)) (sub_nonneg.2 m0)
    have p1 := mul_nonneg (Nat.cast_nonneg (α := ℚ) (β 1)) (sub_nonneg.2 m1)
    have pa := mul_nonneg (Nat.cast_nonneg (α := ℚ) a1) (sub_nonneg.2 (xq.trans m1))
    have p2 := mul_nonneg (Nat.cast_nonneg (α := ℚ) (β 2)) (sub_nonneg.2 m2)
    have p3 := mul_nonneg (Nat.cast_nonneg (α := ℚ) (β 3)) (sub_nonneg.2 m3)
    linarith
  exact_mod_cast goalQ

def tailTermsCvx (t : Shape) (β : Fin 4 → ℕ) :
    List (Fin 25) → List ℕ → (Fin 3 → ℕ) → (Fin 3 → ℕ) → Fin 3 → List (ℕ × ℕ)
  | [], a1s, cap, m, j =>
      let a1 := a1s.headD 0
      [(cap j, max (m j) (clsEllCvx (termW t cap) β a1 j) - m j)]
  | i :: is, a1s, cap, m, j =>
      let a1 := a1s.headD 0
      (cap j, max (m j) (clsEllCvx (rowW i) β a1 j) - m j) ::
        tailTermsCvx t β is a1s.tail (nextCap i cap) (fun j => max (m j) (clsEllCvx (rowW i) β a1 j)) j

def tailConstCvx (t : Shape) (β : Fin 4 → ℕ) : List (Fin 25) → List ℕ → (Fin 3 → ℕ) → ℕ
  | [], a1s, cap => clsKCvx (termW t cap) cap β (a1s.headD 0)
  | i :: is, a1s, cap => clsKCvx (rowW i) cap β (a1s.headD 0) + tailConstCvx t β is a1s.tail (nextCap i cap)

theorem tail_bound_cvx {t : Shape} {β : Fin 4 → ℕ} {is : List (Fin 25)} {total : Fin 3 → ℕ}
    {cl : List ClassData} (h : Cell t is total cl) :
    ∀ (a1s : List ℕ) (cap m : Fin 3 → ℕ), (∀ j, total j ≤ cap j) →
      costSum t β is cl ≤
        m 0 * total 0 + m 1 * total 1 + m 2 * total 2 +
        C10.payN (tailTermsCvx t β is a1s cap m 0) (total 0) +
        C10.payN (tailTermsCvx t β is a1s cap m 1) (total 1) +
        C10.payN (tailTermsCvx t β is a1s cap m 2) (total 2) + tailConstCvx t β is a1s cap := by
  induction h with
  | nil total x y xy hx hy =>
    intro a1s cap m hcap
    have hc := class_cost_cvx (termW t cap) cap β (a1s.headD 0) total (terminalMass t total) x y
      hcap (terminalMass_le t cap total hcap) xy hx hy
    have c0 := coord_nil (clsEllCvx (termW t cap) β (a1s.headD 0) 0) (m 0) (total 0) (cap 0) (hcap 0)
    have c1 := coord_nil (clsEllCvx (termW t cap) β (a1s.headD 0) 1) (m 1) (total 1) (cap 1) (hcap 1)
    have c2 := coord_nil (clsEllCvx (termW t cap) β (a1s.headD 0) 2) (m 2) (total 2) (cap 2) (hcap 2)
    change costOf β (terminalMass t total) (total, x, y) ≤ _
    dsimp only [tailTermsCvx, tailConstCvx]
    omega
  | cons i is total d rest x y cl sum capr xy hx hy tail ih =>
    intro a1s cap m hcap
    have hd : ∀ j, d j ≤ cap j := fun j => by have := sum j; have := hcap j; omega
    have hr : ∀ j, rest j ≤ nextCap i cap j := fun j =>
      le_min (by have := sum j; have := hcap j; omega) (capr j)
    have hc := class_cost_cvx (rowW i) cap β (a1s.headD 0) d (classMass (freeShape i) d) x y
      hd (fun k => le_of_eq (classMass_eq (freeShape i) d k)) xy hx hy
    have hit := ih a1s.tail (nextCap i cap) (fun j => max (m j) (clsEllCvx (rowW i) β (a1s.headD 0) j)) hr
    have c0 := coord_cons (clsEllCvx (rowW i) β (a1s.headD 0) 0) (m 0) (d 0) (rest 0) (total 0) (cap 0)
      (tailTermsCvx t β is a1s.tail (nextCap i cap) (fun j => max (m j) (clsEllCvx (rowW i) β (a1s.headD 0) j)) 0) (sum 0) (hcap 0)
    have c1 := coord_cons (clsEllCvx (rowW i) β (a1s.headD 0) 1) (m 1) (d 1) (rest 1) (total 1) (cap 1)
      (tailTermsCvx t β is a1s.tail (nextCap i cap) (fun j => max (m j) (clsEllCvx (rowW i) β (a1s.headD 0) j)) 1) (sum 1) (hcap 1)
    have c2 := coord_cons (clsEllCvx (rowW i) β (a1s.headD 0) 2) (m 2) (d 2) (rest 2) (total 2) (cap 2)
      (tailTermsCvx t β is a1s.tail (nextCap i cap) (fun j => max (m j) (clsEllCvx (rowW i) β (a1s.headD 0) j)) 2) (sum 2) (hcap 2)
    show costOf β (classMass (freeShape i) d) (d, x, y) + costSum t β is cl ≤ _
    dsimp only [tailTermsCvx, tailConstCvx]
    omega

/-! ### Effective-Cap Surcharge Majorant (`billAEff` / `billBEff`) -/

def billAEff (prof : Profile) (cA : Fin 4 → ℕ) (tab : ℕ → Mass) (θ : Fin 4 → ℚ) : ℚ :=
  sumN (fun i =>
    (if θ 0 < min (prof.history i 0) (cA 0) then 0 else (tab (i + 1) 0 - tab i 0) * min (prof.history i 0) (cA 0)) +
    (if θ 1 < min (prof.history i 1) (cA 1) then 0 else (tab (i + 1) 1 - tab i 1) * min (prof.history i 1) (cA 1)) +
    (if θ 2 < min (prof.history i 2) (cA 2) then 0 else (tab (i + 1) 2 - tab i 2) * min (prof.history i 2) (cA 2)) +
    (if θ 3 < min (prof.history i 3) (cA 3) then 0 else (tab (i + 1) 3 - tab i 3) * min (prof.history i 3) (cA 3))) 25

def billBEff (prof : Profile) (cA : Fin 4 → ℕ) (tab : ℕ → Mass) (θ : Fin 4 → ℚ) (k : Fin 4) : ℚ :=
  sumN (fun i => if θ k < min (prof.history i k) (cA k) then tab (i + 1) k - tab i k else 0) 25

theorem bill_le_eff (prof : Profile) (cA : Fin 4 → ℕ) (v : ℕ → Mass) (tab : ℕ → Mass)
    (htab : ∀ i ≤ 25, ∀ k : Fin 4, running v i k = tab i k)
    (θ : Fin 4 → ℚ) (caps : ℕ → Mass) (r : Fin 4 → ℚ)
    (hcap : ∀ i k, caps i k ≤ min (prof.history i k) (cA k) ∧ caps i k ≤ r k) :
    weightedBill 25 v caps ≤
      billAEff prof cA tab θ + (billBEff prof cA tab θ 0 * r 0 + billBEff prof cA tab θ 1 * r 1 +
        billBEff prof cA tab θ 2 * r 2 + billBEff prof cA tab θ 3 * r 3) := by
  rw [weightedBill_eq_of_table 25 v caps tab htab]
  have dpos : ∀ i < 25, ∀ k : Fin 4, 0 ≤ tab (i + 1) k - tab i k := by
    intro i hi k; rw [← htab (i + 1) hi, ← htab i hi.le, running]; exact sub_nonneg.mpr (le_max_left _ _)
  unfold billAEff billBEff
  have main : ∀ n ≤ 25,
      sumN (fun i => dot4 (fun k => tab (i + 1) k - tab i k) (caps i)) n ≤
      sumN (fun i =>
        (if θ 0 < min (prof.history i 0) (cA 0) then 0 else (tab (i + 1) 0 - tab i 0) * min (prof.history i 0) (cA 0)) +
        (if θ 1 < min (prof.history i 1) (cA 1) then 0 else (tab (i + 1) 1 - tab i 1) * min (prof.history i 1) (cA 1)) +
        (if θ 2 < min (prof.history i 2) (cA 2) then 0 else (tab (i + 1) 2 - tab i 2) * min (prof.history i 2) (cA 2)) +
        (if θ 3 < min (prof.history i 3) (cA 3) then 0 else (tab (i + 1) 3 - tab i 3) * min (prof.history i 3) (cA 3))) n +
      (sumN (fun i => if θ 0 < min (prof.history i 0) (cA 0) then tab (i + 1) 0 - tab i 0 else 0) n * r 0 +
       sumN (fun i => if θ 1 < min (prof.history i 1) (cA 1) then tab (i + 1) 1 - tab i 1 else 0) n * r 1 +
       sumN (fun i => if θ 2 < min (prof.history i 2) (cA 2) then tab (i + 1) 2 - tab i 2 else 0) n * r 2 +
       sumN (fun i => if θ 3 < min (prof.history i 3) (cA 3) then tab (i + 1) 3 - tab i 3 else 0) n * r 3) := by
    intro n; induction n with
    | zero => intro _; simp [sumN]
    | succ n ih =>
      intro hn; have ih' := ih (Nat.le_of_succ_le hn)
      have t0 := term_le _ _ _ _ (θ 0) (dpos n hn 0) (hcap n 0).1 (hcap n 0).2
      have t1 := term_le _ _ _ _ (θ 1) (dpos n hn 1) (hcap n 1).1 (hcap n 1).2
      have t2 := term_le _ _ _ _ (θ 2) (dpos n hn 2) (hcap n 2).1 (hcap n 2).2
      have t3 := term_le _ _ _ _ (θ 3) (dpos n hn 3) (hcap n 3).1 (hcap n 3).2
      simp only [sumN, dot4] at ih' ⊢; linarith
  exact main 25 le_rfl

/-! ### Shifted-Box Grid Certificate -> `cellLossE <= newLoss` -/

structure TiedCvxN (t : Shape) (β βS : Fin 4 → ℕ) (i1 : Fin 25) (is : List (Fin 25))
    (cap0 cap1 cap2 : ℕ) (a1s : List ℕ) (gU gJ gB c0 c1 c2 bt0 bt1 bt2 bt3 : ℕ)
    (T0 T1 T2 : List (ℕ × ℕ)) (Kc : ℕ) : Prop where
  intro : introIndices = i1 :: is
  gB_eq : (freeShape i1).B = gB
  gJ_eq : (freeShape i1).J = gJ
  gU_eq : (freeShape i1).U = gU
  c0_eq : degreeVector (freeShape 0) 0 = c0
  c1_eq : degreeVector (freeShape 0) 1 = c1
  c2_eq : degreeVector (freeShape 0) 2 = c2
  hb0 : β 0 + βS 0 = bt0
  hb1 : β 1 + βS 1 = bt1
  hb2 : β 2 + βS 2 = bt2
  hb3 : β 3 + βS 3 = bt3
  T0_eq : tailTermsCvx t β is a1s ![cap0, cap1, cap2] (fun _ => 0) 0 = T0
  T1_eq : tailTermsCvx t β is a1s ![cap0, cap1, cap2] (fun _ => 0) 1 = T1
  T2_eq : tailTermsCvx t β is a1s ![cap0, cap1, cap2] (fun _ => 0) 2 = T2
  K_eq : tailConstCvx t β is a1s ![cap0, cap1, cap2] = Kc

private theorem payN_eq_rect (terms : List (ℕ × ℕ)) (r : ℕ) :
    C10.payN terms r = Koala6978.SuperstrikeRect.payN terms r := rfl

theorem cellLossE_le_of_gridFast (prof : Profile) (t : Tier) (rc : Fin 4 → ℕ)
    (tabB tabS : ℕ → Mass)
    (htabB : ∀ i ≤ 25, ∀ k : Fin 4, running (chargedWeightE (t.base prof) rc) i k = tabB i k)
    (htabS : ∀ i ≤ 25, ∀ k : Fin 4, running (surchargeE prof t) i k = tabS i k)
    (θ θS : Fin 4 → ℚ) (β βS cA : Fin 4 → ℕ) (αN αSN seedN newLoss L : ℕ)
    {i1 : Fin 25} {is : List (Fin 25)} {a0 b0 a1 b1 a2 b2 r1Lo r1Hi r2Lo r2Hi : ℕ}
    {a1s : List ℕ} {gU gJ gB c0 c1 c2 bt0 bt1 bt2 bt3 : ℕ}
    {T0 T1 T2 : List (ℕ × ℕ)} {Kc : ℕ} {bps0 bps2 : List ℕ}
    (hA : billA prof tabB θ ≤ αN) (hB : ∀ k, billB prof tabB θ k ≤ β k)
    (hAS : billAEff prof cA tabS θS ≤ αSN) (hBS : ∀ k, billBEff prof cA tabS θS k ≤ βS k)
    (hseed : prof.seedLimit ≤ seedN)
    (hcA : ∀ k, capABox i1 a0 a1 a2 r1Hi r2Hi k ≤ cA k)
    (tied : TiedCvxN (prof.movingShape 0) β βS i1 is b0 b1 b2 a1s gU gJ gB c0 c1 c2 bt0 bt1 bt2 bt3 T0 T1 T2 Kc)
    (hgrid : gridFast gU gJ gB c0 c1 c2 bt0 bt1 bt2 bt3 r1Lo r1Hi r2Lo r2Hi L T0 T1 T2 a0 b0 a1 b1 a2 b2 bps0 bps2 = true)
    (hfin : αN + αSN + L + Kc + seedN ≤ newLoss)
    {total d rest : Fin 3 → ℕ} {x y : ℕ} {cl' : List ClassData}
    (htot : ∀ j, total j ≤ degreeVector (freeShape 0) j)
    (hcell : Cell (prof.movingShape 0) (i1 :: is) total ((d, x, y) :: cl'))
    (hsum : ∀ j, d j + rest j = total j)
    (htail : Cell (prof.movingShape 0) is rest cl')
    (ha0 : a0 ≤ rest 0) (hb0 : rest 0 ≤ b0)
    (ha1 : a1 ≤ rest 1) (hb1 : rest 1 ≤ b1)
    (ha2 : a2 ≤ rest 2) (hb2 : rest 2 ≤ b2)
    (hr1l : r1Lo ≤ classMass (freeShape i1) d 1 - x) (hr1h : classMass (freeShape i1) d 1 - x ≤ r1Hi)
    (hr2l : r2Lo ≤ classMass (freeShape i1) d 2 - y) (hr2h : classMass (freeShape i1) d 2 - y ≤ r2Hi) :
    cellLossE prof t rc i1 (classTotal (prof.movingShape 0) introIndices ((d, x, y) :: cl')) ((d, x, y) :: cl') ≤ newLoss := by
  have ⟨xy, hx, hy⟩ : x ≤ y ∧ x ≤ classMass (freeShape i1) d 1 ∧ y ≤ classMass (freeShape i1) d 2 := by
    cases hcell with | cons _ _ _ _ _ _ _ _ _ _ xy hx hy _ => exact ⟨xy, hx, hy⟩
  unfold cellLossE
  apply round_le_nat
  set cl := (d, x, y) :: cl'
  set tot := classTotal (prof.movingShape 0) introIndices cl
  have hcell0 : Cell (prof.movingShape 0) introIndices total cl := by rw [tied.intro]; exact hcell
  have hbill := bill_le_gen prof (chargedWeightE (t.base prof) rc) tabB htabB θ
    (capsAfter prof tot (exitX cl) (exitY cl))
    (rvec tot (exitX cl) (exitY cl)) (fun i k => caps_le prof tot (exitX cl) (exitY cl) i k)
  have hdMax : ∀ j : Fin 3, d j ≤ (![degreeVector (freeShape 0) 0 - a0,
      degreeVector (freeShape 0) 1 - a1, degreeVector (freeShape 0) 2 - a2] : Fin 3 → ℕ) j := by
    intro j; have hs := hsum j; have ht := htot j
    match j with
    | 0 => change d 0 ≤ degreeVector (freeShape 0) 0 - a0; omega
    | 1 => change d 1 ≤ degreeVector (freeShape 0) 1 - a1; omega
    | 2 => change d 2 ≤ degreeVector (freeShape 0) 2 - a2; omega
  have hhead_le_cA : ∀ k : Fin 4, headMass i1 cl k - headExit cl k ≤ cA k := by
    intro k; have hcm := classMass_mono (freeShape i1) hdMax k
    have hca := hcA k
    fin_cases k
    · exact ((Nat.sub_le _ _).trans hcm).trans hca
    · exact (le_min ((Nat.sub_le _ _).trans hcm) hr1h).trans hca
    · exact (le_min ((Nat.sub_le _ _).trans hcm) hr2h).trans hca
    · exact ((Nat.sub_le _ _).trans hcm).trans hca
  have hbillS := bill_le_eff prof cA (surchargeE prof t) tabS htabS θS (capsA prof i1 cl)
    (fun k => ((headMass i1 cl k - headExit cl k : ℕ) : ℚ))
    (fun i k => ⟨min_le_min le_rfl ((Nat.cast_le (α := ℚ)).mpr (hhead_le_cA k)), min_le_right _ _⟩)
  have hg : gSum β tot cl + headSur βS i1 cl ≤ L + Kc := by
    refine (Nat.add_le_add_right (gSum_le_costSum (β := β) hcell0) _).trans ?_
    rw [tied.intro]
    have tb := tail_bound_cvx (β := β) htail a1s ![b0, b1, b2] (fun _ => 0)
      (fun j => match j with | 0 => hb0 | 1 => hb1 | 2 => hb2)
    rw [tied.T0_eq, tied.T1_eq, tied.T2_eq, tied.K_eq] at tb
    simp only [Nat.zero_mul, Nat.zero_add] at tb
    have ec : costSum (prof.movingShape 0) β (i1 :: is) cl =
        costOf β (classMass (freeShape i1) d) (d, x, y) + costSum (prof.movingShape 0) β is cl' := rfl
    have es : headSur βS i1 cl =
        βS 0 * classMass (freeShape i1) d 0 + βS 1 * (classMass (freeShape i1) d 1 - x) +
        βS 2 * (classMass (freeShape i1) d 2 - y) + βS 3 * classMass (freeShape i1) d 3 := rfl
    rw [ec, es]
    suffices hmain : costOf β (classMass (freeShape i1) d) (d, x, y) +
        (βS 0 * classMass (freeShape i1) d 0 + βS 1 * (classMass (freeShape i1) d 1 - x) +
          βS 2 * (classMass (freeShape i1) d 2 - y) + βS 3 * classMass (freeShape i1) d 3) +
        (C10.payN T0 (rest 0) + C10.payN T1 (rest 1) + C10.payN T2 (rest 2)) ≤ L by omega
    set g : RectGD := ⟨gU, gJ, gB, c0, c1, c2, bt0, bt1, bt2, bt3, r1Lo, r1Hi, r2Lo, r2Hi, L⟩
    have hJB : (freeShape i1).J ≤ (freeShape i1).B := by
      have h' := hgrid; unfold gridFast at h'; dsimp only at h'; simp only [Bool.and_eq_true] at h'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hgJB⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h'
      rw [tied.gJ_eq, tied.gB_eq]; exact Nat.le_of_ble_eq_true hgJB
    obtain ⟨w0, w1, w2, w3⟩ := introWeight_rows (freeShape i1) d
    have d0 : d 0 + rest 0 ≤ degreeVector (freeShape 0) 0 := by have := hsum 0; have := htot 0; omega
    have d1 : d 1 + rest 1 ≤ degreeVector (freeShape 0) 1 := by have := hsum 1; have := htot 1; omega
    have d2 : d 2 + rest 2 ≤ degreeVector (freeShape 0) 2 := by have := hsum 2; have := htot 2; omega
    have hcm0 : classMass (freeShape i1) d 0 = (freeShape i1).J * d 0 + ((freeShape i1).B - (freeShape i1).J) * d 1 := by
      rw [classMass_eq]; exact w0
    have hcm1 : classMass (freeShape i1) d 1 = (freeShape i1).U * d 1 + (freeShape i1).J * d 2 := by
      rw [classMass_eq]; exact w1
    have hcm2 : classMass (freeShape i1) d 2 = (freeShape i1).U * d 0 + (freeShape i1).B * d 2 := by
      rw [classMass_eq]; exact w2
    have hcm3 : classMass (freeShape i1) d 3 = (freeShape i1).U * d 2 := by
      rw [classMass_eq]; exact w3
    have hXle : (classMass (freeShape i1) d 1 : ℤ) ≤ XqI g (rest 1) (rest 2) := by
      simp only [XqI, g]; rw [hcm1, tied.gU_eq, tied.gJ_eq]
      have h1 : (d 1 : ℤ) ≤ (c1 : ℤ) - (rest 1 : ℤ) := by rw [← tied.c1_eq]; omega
      have h2 : (d 2 : ℤ) ≤ (c2 : ℤ) - (rest 2 : ℤ) := by rw [← tied.c2_eq]; omega
      push_cast; nlinarith
    have hYle : (classMass (freeShape i1) d 2 : ℤ) ≤ YqI g (rest 0) (rest 2) := by
      simp only [YqI, g]; rw [hcm2, tied.gU_eq, tied.gB_eq]
      have h0 : (d 0 : ℤ) ≤ (c0 : ℤ) - (rest 0 : ℤ) := by rw [← tied.c0_eq]; omega
      have h2 : (d 2 : ℤ) ≤ (c2 : ℤ) - (rest 2 : ℤ) := by rw [← tied.c2_eq]; omega
      push_cast; nlinarith
    have hxHi : (x : ℚ) ≤ (XqI g (rest 1) (rest 2) - g.r1Lo : ℤ) := by
      have : (x : ℤ) ≤ XqI g (rest 1) (rest 2) - (r1Lo : ℤ) := by omega
      exact_mod_cast this
    have hyHi : (y : ℚ) ≤ (YqI g (rest 0) (rest 2) - g.r2Lo : ℤ) := by
      have : (y : ℤ) ≤ YqI g (rest 0) (rest 2) - (r2Lo : ℤ) := by omega
      exact_mod_cast this
    have hGrid := gridFast_sound hgrid (rest 0) ha0 hb0 (rest 1) ha1 hb1 (rest 2) ha2 hb2
      (x : ℚ) (y : ℚ) (Nat.cast_nonneg x) hxHi (Nat.cast_nonneg y) hyHi
    have hfee : ((feeOf (d, x, y) : ℕ) : ℚ) ≤ rank lamNear muNear x y := by
      rw [← lamNear_eq_band, ← muNear_eq_band]; exact fixed_le_rank_near x y xy
    have hmin1 : ((classMass (freeShape i1) d 1 - x : ℕ) : ℚ) ≤
        min (g.r1Hi : ℚ) (Koala6978.SuperstrikeRect.XqQ g (rest 1) (rest 2) - (x : ℚ)) := by
      refine le_min (by simp only [g]; exact_mod_cast hr1h) ?_
      have hXleQ : ((classMass (freeShape i1) d 1 : ℤ) : ℚ) ≤ (XqI g (rest 1) (rest 2) : ℚ) := by exact_mod_cast hXle
      simp only [Koala6978.SuperstrikeRect.XqQ, XqI, g] at hXleQ ⊢
      push_cast [Nat.cast_sub hx] at hXleQ ⊢; linarith
    have hmin2 : ((classMass (freeShape i1) d 2 - y : ℕ) : ℚ) ≤
        min (g.r2Hi : ℚ) (Koala6978.SuperstrikeRect.YqQ g (rest 0) (rest 2) - (y : ℚ)) := by
      refine le_min (by simp only [g]; exact_mod_cast hr2h) ?_
      have hYleQ : ((classMass (freeShape i1) d 2 : ℤ) : ℚ) ≤ (YqI g (rest 0) (rest 2) : ℚ) := by exact_mod_cast hYle
      simp only [Koala6978.SuperstrikeRect.YqQ, YqI, g] at hYleQ ⊢
      push_cast [Nat.cast_sub hy] at hYleQ ⊢; linarith
    have hm0 : ((classMass (freeShape i1) d 0 : ℕ) : ℚ) ≤
        (g.gJ : ℚ) * ((g.c0 : ℚ) - (rest 0 : ℚ)) + ((g.gB : ℚ) - (g.gJ : ℚ)) * ((g.c1 : ℚ) - (rest 1 : ℚ)) := by
      simp only [g]; rw [hcm0, tied.gJ_eq, tied.gB_eq]
      have q0 : (d 0 : ℚ) ≤ (c0 : ℚ) - (rest 0 : ℚ) := by
        have := (Nat.cast_le (α := ℚ)).mpr d0; rw [tied.c0_eq] at this; push_cast at this; linarith
      have q1 : (d 1 : ℚ) ≤ (c1 : ℚ) - (rest 1 : ℚ) := by
        have := (Nat.cast_le (α := ℚ)).mpr d1; rw [tied.c1_eq] at this; push_cast at this; linarith
      have hJB' : gJ ≤ gB := by rw [← tied.gJ_eq, ← tied.gB_eq]; exact hJB
      push_cast [Nat.cast_sub hJB']
      have hJBq : (0 : ℚ) ≤ (gB : ℚ) - (gJ : ℚ) := sub_nonneg.2 (by exact_mod_cast hJB')
      nlinarith [Nat.cast_nonneg (α := ℚ) gJ]
    have hm3 : ((classMass (freeShape i1) d 3 : ℕ) : ℚ) ≤ (g.gU : ℚ) * ((g.c2 : ℚ) - (rest 2 : ℚ)) := by
      simp only [g]; rw [hcm3, tied.gU_eq]
      have q2 : (d 2 : ℚ) ≤ (c2 : ℚ) - (rest 2 : ℚ) := by
        have := (Nat.cast_le (α := ℚ)).mpr d2; rw [tied.c2_eq] at this; push_cast at this; linarith
      push_cast; nlinarith [Nat.cast_nonneg (α := ℚ) gU]
    have goalQ : ((costOf β (classMass (freeShape i1) d) (d, x, y) +
        (βS 0 * classMass (freeShape i1) d 0 + βS 1 * (classMass (freeShape i1) d 1 - x) +
          βS 2 * (classMass (freeShape i1) d 2 - y) + βS 3 * classMass (freeShape i1) d 3) +
        (C10.payN T0 (rest 0) + C10.payN T1 (rest 1) + C10.payN T2 (rest 2)) : ℕ) : ℚ) ≤ (L : ℚ) := by
      unfold costOf; dsimp only
      unfold objQ Koala6978.SuperstrikeRect.baseQ at hGrid
      change _ ≤ ((L : ℤ) : ℚ) at hGrid
      rw [show (g.b0 : ℚ) = (β 0 : ℚ) + (βS 0 : ℚ) by simp only [g]; rw [← tied.hb0]; push_cast; rfl] at hGrid
      rw [show (g.b1 : ℚ) = (β 1 : ℚ) + (βS 1 : ℚ) by simp only [g]; rw [← tied.hb1]; push_cast; rfl] at hGrid
      rw [show (g.b2 : ℚ) = (β 2 : ℚ) + (βS 2 : ℚ) by simp only [g]; rw [← tied.hb2]; push_cast; rfl] at hGrid
      rw [show (g.b3 : ℚ) = (β 3 : ℚ) + (βS 3 : ℚ) by simp only [g]; rw [← tied.hb3]; push_cast; rfl] at hGrid
      rw [payN_eq_rect, payN_eq_rect, payN_eq_rect]
      push_cast at hGrid ⊢
      have s0 : (0 : ℚ) ≤ (β 0 : ℚ) + (βS 0 : ℚ) := by positivity
      have s1 : (0 : ℚ) ≤ (β 1 : ℚ) + (βS 1 : ℚ) := by positivity
      have s2 : (0 : ℚ) ≤ (β 2 : ℚ) + (βS 2 : ℚ) := by positivity
      have s3 : (0 : ℚ) ≤ (β 3 : ℚ) + (βS 3 : ℚ) := by positivity
      have n0 := mul_le_mul_of_nonneg_left hm0 s0
      have n1 := mul_le_mul_of_nonneg_left hmin1 s1
      have n2 := mul_le_mul_of_nonneg_left hmin2 s2
      have n3 := mul_le_mul_of_nonneg_left hm3 s3
      simp only [g] at n0 n1 n2 n3; push_cast at n0 n1 n2 n3
      linarith only [hGrid, hfee, n0, n1, n2, n3]
    exact_mod_cast goalQ
  have hgq := (Nat.cast_le (α := ℚ)).mpr hg
  unfold gSum headSur at hgq; push_cast at hgq
  have r0 : rvec tot (exitX cl) (exitY cl) 0 = (tot 0 : ℚ) := rfl
  have r1 : rvec tot (exitX cl) (exitY cl) 1 = ((tot 1 - exitX cl : ℕ) : ℚ) := rfl
  have r2 : rvec tot (exitX cl) (exitY cl) 2 = ((tot 2 - exitY cl : ℕ) : ℚ) := rfl
  have r3 : rvec tot (exitX cl) (exitY cl) 3 = (tot 3 : ℚ) := rfl
  rw [r0, r1, r2, r3] at hbill
  have k0 := mul_le_mul_of_nonneg_right (hB 0) (Nat.cast_nonneg (α := ℚ) (tot 0))
  have k1 := mul_le_mul_of_nonneg_right (hB 1) (Nat.cast_nonneg (α := ℚ) (tot 1 - exitX cl))
  have k2 := mul_le_mul_of_nonneg_right (hB 2) (Nat.cast_nonneg (α := ℚ) (tot 2 - exitY cl))
  have k3 := mul_le_mul_of_nonneg_right (hB 3) (Nat.cast_nonneg (α := ℚ) (tot 3))
  have j0 := mul_le_mul_of_nonneg_right (hBS 0) (Nat.cast_nonneg (α := ℚ) (headMass i1 cl 0 - headExit cl 0))
  have j1 := mul_le_mul_of_nonneg_right (hBS 1) (Nat.cast_nonneg (α := ℚ) (headMass i1 cl 1 - headExit cl 1))
  have j2 := mul_le_mul_of_nonneg_right (hBS 2) (Nat.cast_nonneg (α := ℚ) (headMass i1 cl 2 - headExit cl 2))
  have j3 := mul_le_mul_of_nonneg_right (hBS 3) (Nat.cast_nonneg (α := ℚ) (headMass i1 cl 3 - headExit cl 3))
  have hf := (Nat.cast_le (α := ℚ)).mpr hfin; push_cast at hf
  linarith

/-! ### Exhaustive 20-Box Combinator (`BoxCert` and `rootCert_of_boxes20`) -/

def BoxCert (prof : Profile) (rc : Fin 4 → ℕ) (i1 : Fin 25) (is : List (Fin 25))
    (a0 b0 a1 b1 a2 b2 r1Lo r1Hi r2Lo r2Hi newLoss : ℕ) : Prop :=
  ∃ t : Tier,
    TierValidEBox prof t i1 is a0 a1 a2 b0 b1 b2 r1Hi r2Hi ∧
    ∀ (total d rest : Fin 3 → ℕ) (x y : ℕ) (cl' : List ClassData),
      (∀ j, total j ≤ degreeVector (freeShape 0) j) →
      Cell (prof.movingShape 0) (i1 :: is) total ((d, x, y) :: cl') →
      (∀ j, d j + rest j = total j) →
      Cell (prof.movingShape 0) is rest cl' →
      a0 ≤ rest 0 → rest 0 ≤ b0 → a1 ≤ rest 1 → rest 1 ≤ b1 → a2 ≤ rest 2 → rest 2 ≤ b2 →
      r1Lo ≤ classMass (freeShape i1) d 1 - x → classMass (freeShape i1) d 1 - x ≤ r1Hi →
      r2Lo ≤ classMass (freeShape i1) d 2 - y → classMass (freeShape i1) d 2 - y ≤ r2Hi →
      cellLossE prof t rc i1 (classTotal (prof.movingShape 0) introIndices ((d, x, y) :: cl')) ((d, x, y) :: cl') ≤ newLoss

private theorem loss_of_boxCert {prof : Profile} {rc : Fin 4 → ℕ} {i1 : Fin 25} {is : List (Fin 25)}
    {a0 b0 a1 b1 a2 b2 r1Lo r1Hi r2Lo r2Hi newLoss : ℕ}
    (bc : BoxCert prof rc i1 is a0 b0 a1 b1 a2 b2 r1Lo r1Hi r2Lo r2Hi newLoss)
    {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}
    (iC : InitialC R) (P : CutPartsE iC.ini) (hi : M.overhead.toNat ≤ Band.near.last)
    {S : Finset (Ideal Ambient)} {d rest : Fin 3 → ℕ} {cs' : List ClassCover}
    (hcs : iC.cs = (S, d) :: cs') (hsum : ∀ j, d j + rest j = iC.total j)
    (htail : Split (prof.movingShape 0) is rest cs')
    (ha0 : a0 ≤ rest 0) (hb0 : rest 0 ≤ b0)
    (ha1 : a1 ≤ rest 1) (hb1 : rest 1 ≤ b1)
    (ha2 : a2 ≤ rest 2) (hb2 : rest 2 ≤ b2)
    (hr1l : r1Lo ≤ classMass (freeShape i1) d 1 - mass (iC.ini.rankExit ∩ S) 1)
    (hr1h : classMass (freeShape i1) d 1 - mass (iC.ini.rankExit ∩ S) 1 ≤ r1Hi)
    (hr2l : r2Lo ≤ classMass (freeShape i1) d 2 - mass (iC.ini.rankExit ∩ S) 2)
    (hr2h : classMass (freeShape i1) d 2 - mass (iC.ini.rankExit ∩ S) 2 ≤ r2Hi) :
    P.books.lossMarks.card + chargeE rc iC.ini.final ≤ newLoss := by
  obtain ⟨t, tv, hpw⟩ := bc
  have hcell0 : Cell (prof.movingShape 0) (i1 :: is) iC.total iC.data := by
    have h := cell_of_split iC.split iC.ini.rankExit (fun J hJ => (iC.ini.rank_geom J hJ).1)
    rw [tv.intro] at h; exact h
  have hdata : iC.data = (d, mass (iC.ini.rankExit ∩ S) 1, mass (iC.ini.rankExit ∩ S) 2) ::
      classData (iC.ini.rankExit \ S) cs' := by unfold InitialC.data; rw [hcs]; rfl
  have htailCell : Cell (prof.movingShape 0) is rest (classData (iC.ini.rankExit \ S) cs') :=
    cell_of_split htail (iC.ini.rankExit \ S) (fun J hJ => (iC.ini.rank_geom J (mem_sdiff.mp hJ).1).1)
  have hcellE : cellLossE prof t rc i1 iC.tot iC.data ≤ newLoss := by
    show cellLossE prof t rc i1 (classTotal (prof.movingShape 0) introIndices iC.data) iC.data ≤ newLoss
    rw [hdata] at hcell0 ⊢
    exact hpw iC.total d rest _ _ _ iC.total_le hcell0 hsum htailCell ha0 hb0 ha1 hb1 ha2 hb2 hr1l hr1h hr2l hr2h
  exact loss_count_root_box iC P t rc tv hcs hsum htail ha0 ha1 ha2 hb0 hb1 hb2 hr1h hr2h hi hcellE

theorem rootCert_of_boxes20 {prof : Profile} {rc : Fin 4 → ℕ} {i1 : Fin 25} {is : List (Fin 25)}
    {p0 p1 p2 top0 top1 top2 q1 q2 r1 r2 M1 M2 newLoss : ℕ}
    (hint : introIndices = i1 :: is)
    (htop0 : nextCap i1 (degreeVector (freeShape 0)) 0 ≤ top0)
    (htop1 : nextCap i1 (degreeVector (freeShape 0)) 1 ≤ top1)
    (htop2 : nextCap i1 (degreeVector (freeShape 0)) 2 ≤ top2)
    (hM1 : classMass (freeShape i1) (degreeVector (freeShape 0)) 1 ≤ M1)
    (hM2 : classMass (freeShape i1) (degreeVector (freeShape 0)) 2 ≤ M2)
    (b00 : BoxCert prof rc i1 is 0 p0 0 p1 0 p2 0 q1 0 q2 newLoss)
    (b01 : BoxCert prof rc i1 is 0 p0 0 p1 0 p2 (q1 + 1) r1 0 r2 newLoss)
    (b02 : BoxCert prof rc i1 is 0 p0 0 p1 0 p2 0 r1 (q2 + 1) r2 newLoss)
    (b03 : BoxCert prof rc i1 is 0 p0 0 p1 0 p2 (r1 + 1) M1 0 M2 newLoss)
    (b04 : BoxCert prof rc i1 is 0 p0 0 p1 0 p2 0 M1 (r2 + 1) M2 newLoss)
    (b10 : BoxCert prof rc i1 is (p0 + 1) top0 0 top1 0 top2 0 q1 0 q2 newLoss)
    (b11 : BoxCert prof rc i1 is (p0 + 1) top0 0 top1 0 top2 (q1 + 1) r1 0 r2 newLoss)
    (b12 : BoxCert prof rc i1 is (p0 + 1) top0 0 top1 0 top2 0 r1 (q2 + 1) r2 newLoss)
    (b13 : BoxCert prof rc i1 is (p0 + 1) top0 0 top1 0 top2 (r1 + 1) M1 0 M2 newLoss)
    (b14 : BoxCert prof rc i1 is (p0 + 1) top0 0 top1 0 top2 0 M1 (r2 + 1) M2 newLoss)
    (b20 : BoxCert prof rc i1 is 0 top0 (p1 + 1) top1 0 top2 0 q1 0 q2 newLoss)
    (b21 : BoxCert prof rc i1 is 0 top0 (p1 + 1) top1 0 top2 (q1 + 1) r1 0 r2 newLoss)
    (b22 : BoxCert prof rc i1 is 0 top0 (p1 + 1) top1 0 top2 0 r1 (q2 + 1) r2 newLoss)
    (b23 : BoxCert prof rc i1 is 0 top0 (p1 + 1) top1 0 top2 (r1 + 1) M1 0 M2 newLoss)
    (b24 : BoxCert prof rc i1 is 0 top0 (p1 + 1) top1 0 top2 0 M1 (r2 + 1) M2 newLoss)
    (b30 : BoxCert prof rc i1 is 0 top0 0 top1 (p2 + 1) top2 0 q1 0 q2 newLoss)
    (b31 : BoxCert prof rc i1 is 0 top0 0 top1 (p2 + 1) top2 (q1 + 1) r1 0 r2 newLoss)
    (b32 : BoxCert prof rc i1 is 0 top0 0 top1 (p2 + 1) top2 0 r1 (q2 + 1) r2 newLoss)
    (b33 : BoxCert prof rc i1 is 0 top0 0 top1 (p2 + 1) top2 (r1 + 1) M1 0 M2 newLoss)
    (b34 : BoxCert prof rc i1 is 0 top0 0 top1 (p2 + 1) top2 0 M1 (r2 + 1) M2 newLoss) :
    RootCert prof rc newLoss := by
  intro u deleted M Γ F D Crt R iC P hi
  have sp := iC.split
  rw [hint] at sp
  obtain ⟨S, d, rest, cs', hcs, -, hsum, hcap, htail⟩ := split_head sp
  have hr0_top : rest 0 ≤ top0 := (le_min (by have := hsum 0; have := iC.total_le 0; omega) (hcap 0)).trans htop0
  have hr1_top : rest 1 ≤ top1 := (le_min (by have := hsum 1; have := iC.total_le 1; omega) (hcap 1)).trans htop1
  have hr2_top : rest 2 ≤ top2 := (le_min (by have := hsum 2; have := iC.total_le 2; omega) (hcap 2)).trans htop2
  have hdle : ∀ j, d j ≤ degreeVector (freeShape 0) j := fun j => by have := hsum j; have := iC.total_le j; omega
  set u1 := classMass (freeShape i1) d 1 - mass (iC.ini.rankExit ∩ S) 1
  set u2 := classMass (freeShape i1) d 2 - mass (iC.ini.rankExit ∩ S) 2
  have hu1_M : u1 ≤ M1 := ((Nat.sub_le _ _).trans (classMass_mono (freeShape i1) hdle 1)).trans hM1
  have hu2_M : u2 ≤ M2 := ((Nat.sub_le _ _).trans (classMass_mono (freeShape i1) hdle 2)).trans hM2
  have dispatchA : ∀ a0 b0 a1 b1 a2 b2,
      a0 ≤ rest 0 → rest 0 ≤ b0 → a1 ≤ rest 1 → rest 1 ≤ b1 → a2 ≤ rest 2 → rest 2 ≤ b2 →
      BoxCert prof rc i1 is a0 b0 a1 b1 a2 b2 0 q1 0 q2 newLoss →
      BoxCert prof rc i1 is a0 b0 a1 b1 a2 b2 (q1 + 1) r1 0 r2 newLoss →
      BoxCert prof rc i1 is a0 b0 a1 b1 a2 b2 0 r1 (q2 + 1) r2 newLoss →
      BoxCert prof rc i1 is a0 b0 a1 b1 a2 b2 (r1 + 1) M1 0 M2 newLoss →
      BoxCert prof rc i1 is a0 b0 a1 b1 a2 b2 0 M1 (r2 + 1) M2 newLoss →
      P.books.lossMarks.card + chargeE rc iC.ini.final ≤ newLoss := by
    intro a0 b0 a1 b1 a2 b2 ha0 hb0 ha1 hb1 ha2 hb2 c0 c1 c2 c3 c4
    by_cases h0 : u1 ≤ q1 ∧ u2 ≤ q2
    · exact loss_of_boxCert c0 iC P hi hcs hsum htail ha0 hb0 ha1 hb1 ha2 hb2 (Nat.zero_le _) h0.1 (Nat.zero_le _) h0.2
    · by_cases h1 : u1 ≤ r1 ∧ u2 ≤ r2
      · by_cases h1a : q1 + 1 ≤ u1
        · exact loss_of_boxCert c1 iC P hi hcs hsum htail ha0 hb0 ha1 hb1 ha2 hb2 h1a h1.1 (Nat.zero_le _) h1.2
        · exact loss_of_boxCert c2 iC P hi hcs hsum htail ha0 hb0 ha1 hb1 ha2 hb2 (Nat.zero_le _) h1.1 (by omega) h1.2
      · by_cases h2a : r1 + 1 ≤ u1
        · exact loss_of_boxCert c3 iC P hi hcs hsum htail ha0 hb0 ha1 hb1 ha2 hb2 h2a hu1_M (Nat.zero_le _) hu2_M
        · exact loss_of_boxCert c4 iC P hi hcs hsum htail ha0 hb0 ha1 hb1 ha2 hb2 (Nat.zero_le _) hu1_M (by omega) hu2_M
  by_cases hr0 : rest 0 ≤ p0 ∧ rest 1 ≤ p1 ∧ rest 2 ≤ p2
  · exact dispatchA 0 p0 0 p1 0 p2 (Nat.zero_le _) hr0.1 (Nat.zero_le _) hr0.2.1 (Nat.zero_le _) hr0.2.2 b00 b01 b02 b03 b04
  · by_cases h1 : p0 + 1 ≤ rest 0
    · exact dispatchA (p0 + 1) top0 0 top1 0 top2 h1 hr0_top (Nat.zero_le _) hr1_top (Nat.zero_le _) hr2_top b10 b11 b12 b13 b14
    · by_cases h2 : p1 + 1 ≤ rest 1
      · exact dispatchA 0 top0 (p1 + 1) top1 0 top2 (Nat.zero_le _) hr0_top h2 hr1_top (Nat.zero_le _) hr2_top b20 b21 b22 b23 b24
      · exact dispatchA 0 top0 0 top1 (p2 + 1) top2 (Nat.zero_le _) hr0_top (Nat.zero_le _) hr1_top (by omega) hr2_top b30 b31 b32 b33 b34

end
end C18
end Band78A2
