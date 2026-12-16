import ProximityPrize.SubmissionLower.MiddleEarly6990
import ProximityPrize.SubmissionLower.MiddleTickets6990
import ProximityPrize.SubmissionLower.MiddleRankPay6990
import ProximityPrize.SubmissionLower.MiddleOverhead6990
import ProximityPrize.SubmissionLower.MiddlePacket6990

/-!
Invoice for the actual second-window parent packet. The class recurrence,
rank debits and terminal mark cover are adapted from the Apache-2.0
gunjoh001 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
-/
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddleAssembly6990
noncomputable section

open Finset
open K1 (I K)
open K1_14 (Shape jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (Fits mass mass_mono dot sectionDegree sum_dot)
open K1_14_2_2_2 (length_le_mass)
open K1_14_2_2_2_1 (jetDegree)
open Lower6960.Far6978RescueGeometry (Model Family word OnMark)
open _root_.Band78A1.C10 (ClassCover unionAll)
open _root_.Band78A1.Early80 (Trip Vec add dom dom_dot dot_dom add_dot)
open WideRows6990 (Rows Initial history)
open MiddleTickets6990
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

private theorem split_len {s : Shape} {is : List (Fin 5)} {d : Trip} {cs : List ClassCover}
    (h : Class6990.Split s is d cs) : cs.length = is.length+1 := by
  induction h with
  | last => rfl
  | next _ _ _ _ _ _ _ _ _ _ _ _ ih => simp [ih,Nat.add_assoc]

private theorem six_cases (cs : List ClassCover) (h : cs.length = 6) :
    ∃ a b c d e f, cs = [a,b,c,d,e,f] := by
  match cs with
  | [a,b,c,d,e,f] => exact ⟨a,b,c,d,e,f,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ =>
    simp at h

def cls (ini : Initial R) (c : Fin 6) : Finset (Ideal Ambient) :=
  (ini.opening.classes[c.val]?).elim ∅ Prod.fst

theorem cls_fits (ini : Initial R) (c : Fin 6) : Fits (cls ini c) (sectionCap c) := by
  obtain ⟨a,b,d,e,f,g,eq⟩ := six_cases _ (split_len ini.opening.split)
  have fit := ini.opening.limits
  change Opening6990.Limits [0,1,2,3,4] ini.opening.classes at fit
  rw [eq] at fit
  change Fits a.1 (Opening6990.sectionCap (some 0)) ∧ Fits b.1 (Opening6990.sectionCap (some 1)) ∧
    Fits d.1 (Opening6990.sectionCap (some 2)) ∧ Fits e.1 (Opening6990.sectionCap (some 3)) ∧
    Fits f.1 (Opening6990.sectionCap (some 4)) ∧ Fits g.1 (Opening6990.sectionCap none) at fit
  unfold cls
  rw [eq]
  fin_cases c
  · exact fit.1
  · exact fit.2.1
  · exact fit.2.2.1
  · exact fit.2.2.2.1
  · exact fit.2.2.2.2.1
  · exact fit.2.2.2.2.2

private theorem cls_trace (ini : Initial R) (c : Fin 2) {J : Ideal Ambient}
    (mem : J ∈ cls ini ⟨c.val,c.isLt.trans (by decide)⟩) :
    Trace6990.Through ini.factors (MiddleEarly6990.Aux Crt) J := by
  obtain ⟨a,b,d,e,f,g,eq⟩ := six_cases _ (split_len ini.opening.split)
  have trace := ini.opening.trace
  change Class6990.Traces (Retain6990.Rows Crt (word M)) ini.factors
    [0,1,2,3,4] ini.opening.classes at trace
  rw [eq] at trace
  unfold cls at mem
  rw [eq] at mem
  fin_cases c
  · obtain ⟨P,hP,on,Q,memQ,nd⟩ := trace.1 J mem
    exact ⟨P,hP,on,Q,Or.inl memQ,nd⟩
  · obtain ⟨P,hP,on,Q,memQ,nd⟩ := trace.2.1 J mem
    exact ⟨P,hP,on,Q,Or.inr memQ,nd⟩

private theorem class_pays (ini : Initial R) (expense : Ideal Ambient → ℕ)
    (pay : ∀ c J, J ∈ cls ini c → expense J ≤ dot (menu c) (sectionDegree J)) :
    Class6990.Pays expense Opening6990.menu [0,1,2,3,4] ini.opening.classes := by
  obtain ⟨a,b,d,e,f,g,eq⟩ := six_cases _ (split_len ini.opening.split)
  unfold cls at pay
  rw [eq] at pay ⊢
  exact ⟨pay 0,pay 1,pay 2,pay 3,pay 4,pay 5⟩

private def tagged (S : Finset (Ideal Ambient)) (J : Ideal Ambient) (v : Vec) : Vec :=
  if J ∈ S then v else fun _ => 0

private def extras (ini : Initial R) (J : Ideal Ambient) : Vec :=
  add (stageFund ini J) (add (tagged (MiddleEarly6990.rankBatch ini) J rankCredit)
    (add (tagged (MiddleEarly6990.dualBatch ini) J dualCredit) (tagged (cls ini 2) J class2Credit)))

private def due (ini : Initial R) (J : Ideal Ambient) :=
  if J ∈ ini.final then dot retainedCredit (sectionDegree J) else (R.atParent J).card

private def expense (ini : Initial R) (J : Ideal Ambient) :=
  if J ∈ MiddleEarly6990.rootSet ini then due ini J - dot (extras ini J) (sectionDegree J) else 0

private theorem retained_base (c : Fin 6) : dom retainedCredit (add (menu c) (accrued 24)) := by
  fin_cases c <;> intro k <;> fin_cases k <;> decide +kernel

private theorem settle (ini : Initial R) (c : Fin 6) (J : Ideal Ambient)
    (mem : J ∈ MiddleEarly6990.rootSet ini)
    (pay : due ini J ≤ dot (add (menu c) (extras ini J)) (sectionDegree J)) :
    expense ini J ≤ dot (menu c) (sectionDegree J) := by
  rw [expense,if_pos mem]
  apply Nat.sub_le_iff_le_add.mpr
  simpa only [add_dot] using pay

private theorem credit_widen (ini : Initial R) {J : Ideal Ambient} (c : Fin 6)
    (mem : J ∈ cls ini c) (n : Fin 25) (keep : J ∈ ini.kept n.val)
    (du : c.val < 2 → J ∈ MiddleEarly6990.dualBatch ini) :
    dom (creditFor c n) (add (menu c) (extras ini J)) := by
  intro k
  have acc := accrued_available ini n keep k
  by_cases e : c.val < 2
  · simp only [creditFor,if_pos e,extras,add,tagged,if_pos (du e)]
    omega
  · by_cases c2 : c = 2
    · have h : J ∈ cls ini 2 := c2 ▸ mem
      simp only [creditFor,if_neg e,if_pos c2,extras,add,tagged,if_pos h]
      omega
    · simp only [creditFor,if_neg e,if_neg c2,extras,add]
      omega

private theorem rank_widen (ini : Initial R) {J : Ideal Ambient} (c : Fin 6)
    (rank : c.val < 2 → J ∈ MiddleEarly6990.rankBatch ini) :
    dom (rankMenu c) (add (menu c) (extras ini J)) := by
  intro k
  by_cases e : c.val < 2
  · simp only [rankMenu,if_pos e,extras,add,tagged,if_pos (rank e)]
    omega
  · simp only [rankMenu,if_neg e,extras,add]
    omega

private theorem pay_class (ini : Initial R) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (c : Fin 6) (J : Ideal Ambient) (clsMem : J ∈ cls ini c) :
    expense ini J ≤ dot (menu c) (sectionDegree J) := by
  by_cases root : J ∈ MiddleEarly6990.rootSet ini
  swap
  · simp [expense,root]
  apply settle ini c J root
  by_cases final : J ∈ ini.final
  · rw [due,if_pos final]
    apply dom_dot
    intro k
    have h := retained_base c k
    have a := accrued_available ini (24 : Fin 25) (mem_filter.mp final).1 k
    unfold add at h ⊢
    simp only [extras,add]
    omega
  rw [due,if_neg final]
  have fit : dom (sectionDegree J) (sectionCap c) := fun k =>
    (length_le_mass clsMem k).trans (cls_fits ini c k)
  have possible : c.val < 2 →
      (R.atParent J).card ≤ dot (menu c) (sectionDegree J) ∨
        J ∈ MiddleEarly6990.rankBatch ini ∨ J ∈ MiddleEarly6990.dualBatch ini := by
    intro early
    let e : Fin 2 := ⟨c.val,early⟩
    have eq : MiddleEarly6990.earlyIndex e = c := Fin.ext rfl
    rw [← eq] at clsMem fit ⊢
    exact MiddleEarly6990.decide_early ini e lo hi safe res root
      (cls_trace ini e clsMem) fit
  by_cases small : (R.atParent J).card ≤ dot (menu c) (sectionDegree J)
  · exact small.trans (dom_dot (fun k => Nat.le_add_right _ _) _)
  have qual (early : c.val < 2) :
      J ∈ MiddleEarly6990.rankBatch ini ∨ J ∈ MiddleEarly6990.dualBatch ini :=
    (possible early).resolve_left small
  rcases mem_union.mp root with rank | parent
  · have good (early : c.val < 2) : J ∈ MiddleEarly6990.rankBatch ini := by
      apply (qual early).resolve_right
      intro d
      have parMem : J ∈ ini.parents := (mem_filter.mp (mem_filter.mp d).1).2.1
      exact (ini.rank_geom J rank).2.1 (ini.parent_geom J parMem).2.1
    have limits : dom (sectionDegree J) (rankLimit c) := by
      intro k
      unfold rankLimit
      split
      next h =>
        obtain ⟨early,one | two⟩ := h
        · subst k
          exact le_min (fit 1) ((length_le_mass (good early) 1).trans (MiddleEarly6990.rank_bound ini lo hi).1)
        · subst k
          exact le_min (fit 2) ((length_le_mass (good early) 2).trans (MiddleEarly6990.rank_bound ini lo hi).2)
      next => exact fit k
    exact (rank_pay ini hi rank c limits).trans (dom_dot (rank_widen ini c good) _)
  · have good (early : c.val < 2) : J ∈ MiddleEarly6990.dualBatch ini := by
      apply (qual early).resolve_left
      intro r
      have rankMem : J ∈ ini.rank := (mem_filter.mp r).2.1
      exact (ini.rank_geom J rankMem).2.1 (ini.parent_geom J parent).2.1
    have limit : dom (sectionDegree J) (smallDual c) := by
      intro k
      unfold smallDual
      split
      next early => exact (length_le_mass (good early) k).trans (MiddleEarly6990.dual_bound ini k)
      next => exact fit k
    obtain ⟨n,hn,lost⟩ := (ini.retained_or_lost parent).resolve_left final
    have keep : J ∈ ini.kept n := by
      simpa only [Initial.live,if_pos hn] using (mem_sdiff.mp lost).1
    exact (pay_lost ini c ⟨n,hn⟩ lo hi safe res lost fit limit).trans
      (dom_dot (credit_widen ini c clsMem ⟨n,hn⟩ keep good) _)

private theorem tag_total (T S : Finset (Ideal Ambient)) (v : Vec) :
    (∑ J ∈ T, dot (tagged S J v) (sectionDegree J)) = dot v (mass (T ∩ S)) := by
  have h (J : Ideal Ambient) :
      dot (tagged S J v) (sectionDegree J) = if J ∈ S then dot v (sectionDegree J) else 0 := by
    by_cases mem : J ∈ S <;> simp [tagged,mem,dot]
  simp only [h,← sum_filter,filter_mem_eq_inter,sum_dot]

private theorem aggregate (ini : Initial R) (T : Finset (Ideal Ambient))
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619) (cap : Fin 25 → Vec)
    (bound : ∀ i k, mass (ini.kept i.val) k ≤ cap i k) :
    (∑ J ∈ T, dot (extras ini J) (sectionDegree J)) ≤
      (∑ i : Fin 25, dot (extraCredit i) (cap i)) +
        7579730656845750 + 12259828873358356 + 467811579182788 := by
  simp only [extras,add_dot,sum_add_distrib,tag_total]
  have rank := MiddleEarly6990.rank_bound ini lo hi
  have rb : dot rankCredit (mass (T ∩ MiddleEarly6990.rankBatch ini)) ≤ 7579730656845750 := by
    have a := (mass_mono (S := T ∩ MiddleEarly6990.rankBatch ini) inter_subset_right 1).trans rank.1
    have b := (mass_mono (S := T ∩ MiddleEarly6990.rankBatch ini) inter_subset_right 2).trans rank.2
    rw [← bill_rank]
    simp only [dot,Fin.sum_univ_four]
    change 0 * _ + 1 * _ + 24577357084 * _ + 0 * _ ≤
      0 * _ + 1 * (rankCap 1) + 24577357084 * (rankCap 2) + 0 * _
    omega
  have db : dot dualCredit (mass (T ∩ MiddleEarly6990.dualBatch ini)) ≤ 12259828873358356 := by
    rw [← bill_dual]
    exact dot_dom (fun k => (mass_mono inter_subset_right k).trans (MiddleEarly6990.dual_bound ini k)) _
  have cb : dot class2Credit (mass (T ∩ cls ini 2)) ≤ 467811579182788 := by
    rw [← bill_class2]
    exact dot_dom (fun k => (mass_mono inter_subset_right k).trans (cls_fits ini 2 k)) _
  have st := stage_total_of ini T cap bound
  omega

def lostMarks (ini : Initial R) : Finset K :=
  (MiddleEarly6990.rootSet ini \ ini.final).biUnion (R.atParent)

theorem loss_invoice_of (ini : Initial R) (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (cap : Fin 25 → Vec) (bound : ∀ i k, mass (ini.kept i.val) k ≤ cap i k) :
    (lostMarks ini).card + dot retainedCredit (mass ini.final) ≤
      72200627089226061 + ∑ i : Fin 25, dot (extraCredit i) (cap i) := by
  let T := MiddleEarly6990.rootSet ini
  have fs : ini.final ⊆ T := by
    intro J mem
    exact mem_union_right _ (mem_filter.mp (mem_filter.mp mem).1).1
  have led := Opening6990.charge ini.opening (expense ini)
    (class_pays ini _ (pay_class ini lo hi safe res))
  have rootSub : T ⊆ unionAll ini.opening.classes := ini.sub
  have rootPay := (sum_le_sum_of_subset rootSub).trans led
  have extra := aggregate ini T lo hi cap bound
  have split : (∑ J ∈ T, due ini J) =
      dot retainedCredit (mass ini.final) + ∑ J ∈ T \ ini.final, (R.atParent J).card := by
    have keptPay : (∑ J ∈ ini.final, due ini J) = dot retainedCredit (mass ini.final) := by
      rw [← sum_dot]
      exact sum_congr rfl (fun J mem => if_pos mem)
    have lostPay : (∑ J ∈ T \ ini.final, due ini J) = ∑ J ∈ T \ ini.final, (R.atParent J).card :=
      sum_congr rfl (fun J mem => if_neg (mem_sdiff.mp mem).2)
    rw [← sum_sdiff fs,lostPay,keptPay,add_comm]
  have bills : (∑ J ∈ T, due ini J) ≤ (∑ J ∈ T, expense ini J) +
      ∑ J ∈ T, dot (extras ini J) (sectionDegree J) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro J mem
    rw [expense,if_pos mem]
    omega
  have lost : (lostMarks ini).card ≤ ∑ J ∈ T \ ini.final, (R.atParent J).card := card_biUnion_le
  rw [split] at bills
  omega

theorem loss_invoice (ini : Initial R) (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    (lostMarks ini).card + dot retainedCredit (mass ini.final) ≤
      72200627089226061 + historyBill := by
  have h := loss_invoice_of ini lo hi safe res history (fun i k => ini.history_bound lo hi i.val i.isLt k)
  rw [bill_history] at h
  exact h

def exceptionalMarks (R : Rows F Crt) : Finset K := Γ \ R.marks

theorem exceptional_paid (R : Rows F Crt) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619)
    (affine : ∀ k, R.exception k = 1 ∨ jetDegree (R.exception k) = 1) :
    (exceptionalMarks R).card ≤ 12658765108047689 := by
  let T (k : Fin 5) := Γ.filter (fun z => jetAt (R.exception k) (M.label z) (F.scalar z) = 0)
  have subset : exceptionalMarks R ⊆ (univ : Finset (Fin 5)).biUnion T := by
    intro z hz
    obtain ⟨inG,out⟩ := mem_sdiff.mp hz
    have no : ¬ ∀ k, jetAt (R.exception k) (M.label z) (F.scalar z) ≠ 0 := fun h =>
      out (mem_filter.mpr ⟨inG,h⟩)
    push Not at no
    obtain ⟨k,zero⟩ := no
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨inG,zero⟩⟩
  have pay (k : Fin 5) : (T k).card ≤ MiddleOverhead6990.affineFee k := by
    rcases affine k with unit | lin
    · simp [T,unit,K1_14.jetAt]
    · exact MiddleOverhead6990.affine_count k R lo hi lin
  exact (card_le_card subset).trans (card_biUnion_le.trans
    ((sum_le_sum (fun k _ => pay k)).trans_eq MiddleOverhead6990.affine_total))

def paid (ini : Initial R) : Finset K :=
  exceptionalMarks R ∪ (R.fixedMarks ∪ (MiddleOverhead6990.contentMarks ini ∪
    (MiddleOverhead6990.seedMarks ini ∪ (MiddleOverhead6990.ordinateMarks ini ∪ lostMarks ini))))

theorem cover (ini : Initial R) : ∀ z ∈ Γ, z ∈ paid ini ∨ ∃ J ∈ ini.final, OnMark F J z := by
  intro z hz
  by_cases good : z ∈ R.marks
  swap
  · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hz,good⟩))
  rcases ini.covers z good with fix | content | seed | ordinate | ⟨J,rank,on⟩ | ⟨J,parent,on⟩
  · exact Or.inl (mem_union_right _ (mem_union_left _ fix))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨good,content⟩))))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_left _ (mem_filter.mpr ⟨good,seed⟩)))))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨good,ordinate⟩))))))
  · have no : J ∉ ini.final := fun final =>
      (ini.rank_geom J rank).2.1 (MiddlePacket6990.final_geometry ini final).2.1
    exact Or.inl (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_right _ (mem_biUnion.mpr ⟨J,mem_sdiff.mpr ⟨mem_union_left _ rank,no⟩,
        mem_filter.mpr ⟨good,on⟩⟩))))))
  · by_cases final : J ∈ ini.final
    · exact Or.inr ⟨J,final,on⟩
    · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
        (mem_union_right _ (mem_biUnion.mpr ⟨J,mem_sdiff.mpr ⟨mem_union_right _ parent,final⟩,
          mem_filter.mpr ⟨good,on⟩⟩))))))

#print axioms loss_invoice
end
end Koala6978.Band78A1.MiddleAssembly6990
