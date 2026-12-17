/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixEarly93
import ProximityPrize.SubmissionLower.SuffixRank93
import ProximityPrize.SubmissionLower.SuffixDebit93

/-!
Invoice for the actual second-window parent packet. The class recurrence,
rank debits and terminal mark cover are adapted from the Apache-2.0
gunjoh001 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
-/
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixSettlement93
noncomputable section

open Finset
open K1 (I K)
open K1_14 (Shape jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (Fits mass mass_mono dot sectionDegree sum_dot)
open K1_14_2_2_2 (length_le_mass)
open K1_14_2_2_2_1 (jetDegree)
open Koala6993.MidRescue (Model Family word OnMark)
open _root_.Band78A1.C10 (ClassCover unionAll)
open _root_.Band78A1.Early80 (Trip Vec add dom dom_dot dot_dom add_dot)
open SuffixRows93 (Rows Initial)
open SuffixEarly93 (rankCap dualCap earlyExtra narrowBatch narrowCap bridgeCredit)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}
def index (i : Fin 6) : Option (Fin 5) := if h : i.val < 5 then some ⟨i.val,h⟩ else none
def menu (i : Fin 6) : Vec := SuffixOpening93.menu (index i)
def sectionCap (i : Fin 6) : Vec := SuffixOpening93.sectionCap (index i)

def rankCredit : Vec := ![0,127944790694,0,0]
def dualCredit : Vec := ![1848937013889,64279603518,414163550,68459336]
def class2Credit : Vec := fun _ => 0
theorem bill_class2 : dot class2Credit (sectionCap 2) = 0 := by decide +kernel

theorem bill_rank : dot rankCredit rankCap = 8832156846397514 := by decide +kernel
theorem bill_bridge : dot bridgeCredit dualCap = 5724090254364788 := by decide +kernel
theorem bill_dual : dot dualCredit narrowCap = 6448446008829651 := by decide +kernel
private theorem split_len {s : Shape} {is : List (Fin 5)} {d : Trip} {cs : List ClassCover}
    (h : SuffixClasses93.Split s is d cs) : cs.length = is.length+1 := by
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
  change SuffixOpening93.Limits [0,1,2,3,4] ini.opening.classes at fit
  rw [eq] at fit
  change Fits a.1 (SuffixOpening93.sectionCap (some 0)) ∧ Fits b.1 (SuffixOpening93.sectionCap (some 1)) ∧
    Fits d.1 (SuffixOpening93.sectionCap (some 2)) ∧ Fits e.1 (SuffixOpening93.sectionCap (some 3)) ∧
    Fits f.1 (SuffixOpening93.sectionCap (some 4)) ∧ Fits g.1 (SuffixOpening93.sectionCap none) at fit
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
    SuffixTrace93.Through ini.factors (SuffixEarly93.Aux Crt) J := by
  obtain ⟨a,b,d,e,f,g,eq⟩ := six_cases _ (split_len ini.opening.split)
  have trace := ini.opening.trace
  change SuffixClasses93.Traces (SuffixOpenRows93.Rows Crt (word M)) ini.factors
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
    SuffixClasses93.Pays expense SuffixOpening93.menu [0,1,2,3,4] ini.opening.classes := by
  obtain ⟨a,b,d,e,f,g,eq⟩ := six_cases _ (split_len ini.opening.split)
  unfold cls at pay
  rw [eq] at pay ⊢
  exact ⟨pay 0,pay 1,pay 2,pay 3,pay 4,pay 5⟩

private def tagged (S : Finset (Ideal Ambient)) (J : Ideal Ambient) (v : Vec) : Vec :=
  if J ∈ S then v else fun _ => 0

def stageFund (ini : Initial R) (J : Ideal Ambient) : Vec :=
  fun k => ∑ i : Fin 25, if J ∈ ini.kept i.val then SuffixTickets93.extra i k else 0

theorem accrued_available (ini : Initial R) {J : Ideal Ambient} (n : Fin 25)
    (keep : J ∈ ini.kept n.val) : dom (SuffixTickets93.carry n) (stageFund ini J) := by
  intro k
  rw [SuffixTickets93.carry_eq]
  unfold stageFund
  apply sum_le_sum
  intro i _
  split
  next le => exact le_of_eq (if_pos (ini.kept_anti le keep)).symm
  next => exact Nat.zero_le _

theorem stage_total_of (ini : Initial R) (T : Finset (Ideal Ambient)) (cap : Fin 25 → Vec)
    (bound : ∀ i k, mass (ini.kept i.val) k ≤ cap i k) :
    (∑ J ∈ T, dot (stageFund ini J) (sectionDegree J)) ≤ ∑ i : Fin 25, dot (SuffixTickets93.extra i) (cap i) := by
  have distribute (J : Ideal Ambient) :
      dot (stageFund ini J) (sectionDegree J) =
        ∑ i : Fin 25, if J ∈ ini.kept i.val then dot (SuffixTickets93.extra i) (sectionDegree J) else 0 := by
    unfold dot stageFund
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  simp only [distribute]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,filter_mem_eq_inter,sum_dot]
  exact _root_.Band78A1.Early80.dot_dom
    (fun k => (K1_14_2_2.mass_mono inter_subset_right k).trans (bound i k)) _

private def extras (ini : Initial R) (J : Ideal Ambient) : Vec :=
  add earlyExtra (add SuffixRank93.extra (add (stageFund ini J)
    (add (tagged (SuffixEarly93.rankBatch ini) J rankCredit)
      (add (tagged (SuffixEarly93.dualBatch ini) J bridgeCredit)
        (add (tagged (narrowBatch ini) J dualCredit) (tagged (cls ini 2) J class2Credit))))))

def leftSet (ini : Initial R) := SuffixEarly93.rootSet ini \ ini.final

private def expense (ini : Initial R) (J : Ideal Ambient) :=
  if J ∈ leftSet ini then (R.atParent J).card - dot (extras ini J) (sectionDegree J) else 0

private theorem dual_quote : ∀ c : Fin 6, ∀ k : Fin 4,
    SuffixTickets93.menu c k ≤ menu c k +
      (if c.val < 2 then dualCredit k + bridgeCredit k else if c = 2 then class2Credit k else 0) := by
  decide +kernel

private theorem rank_quote : ∀ c : Fin 6, ∀ k : Fin 4,
    SuffixRank93.prior c k ≤ menu c k + (if c.val < 2 then rankCredit k else 0) := by
  decide +kernel

private theorem credit_widen (ini : Initial R) {J : Ideal Ambient} (c : Fin 6)
    (mem : J ∈ cls ini c) (n : Fin 25) (keep : J ∈ ini.kept n.val)
    (du : c.val < 2 → J ∈ narrowBatch ini) :
    dom (SuffixTickets93.available n c) (add (menu c) (extras ini J)) := by
  intro k
  have acc := accrued_available ini n keep k
  have hq := dual_quote c k
  by_cases e : c.val < 2
  · have prior : J ∈ SuffixEarly93.dualBatch ini := (mem_filter.mp (du e)).1
    simp only [SuffixTickets93.available,if_pos e,extras,add,tagged,if_pos (du e),if_pos prior] at hq ⊢
    omega
  · by_cases c2 : c = 2
    · have h : J ∈ cls ini 2 := c2 ▸ mem
      simp only [SuffixTickets93.available,if_neg e,if_pos c2,extras,add,tagged,if_pos h] at hq ⊢
      omega
    · simp only [SuffixTickets93.available,if_neg e,if_neg c2,extras,add] at hq ⊢
      omega

private theorem rank_widen (ini : Initial R) {J : Ideal Ambient} (c : Fin 6)
    (rank : c.val < 2 → J ∈ SuffixEarly93.rankBatch ini) :
    dom (SuffixRank93.menu c) (add (menu c) (extras ini J)) := by
  intro k
  have hq := rank_quote c k
  by_cases e : c.val < 2
  · simp only [SuffixRank93.menu,if_pos e,extras,add,tagged,if_pos (rank e)] at hq ⊢
    omega
  · simp only [SuffixRank93.menu,if_neg e,extras,add] at hq ⊢
    omega

private theorem pay_class (ini : Initial R) (lo : 2412 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2669) (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (c : Fin 6) (J : Ideal Ambient) (clsMem : J ∈ cls ini c) :
    expense ini J ≤ dot (menu c) (sectionDegree J) := by
  by_cases left : J ∈ leftSet ini
  swap
  · simp [expense,left]
  obtain ⟨root,final⟩ := mem_sdiff.mp left
  rw [expense,if_pos left,Nat.sub_le_iff_le_add,← add_dot]
  have fit : dom (sectionDegree J) (sectionCap c) := fun k =>
    (length_le_mass clsMem k).trans (cls_fits ini c k)
  have possible : c.val < 2 →
      (R.atParent J).card ≤ dot (add (menu c) earlyExtra) (sectionDegree J) ∨
        J ∈ SuffixEarly93.rankBatch ini ∨ J ∈ SuffixEarly93.dualBatch ini := by
    intro early
    let e : Fin 2 := ⟨c.val,early⟩
    have eq : SuffixEarly93.earlyIndex e = c := Fin.ext rfl
    rw [← eq] at clsMem fit ⊢
    have me : add (menu (SuffixEarly93.earlyIndex e)) earlyExtra = SuffixEarly93.earlyMenu e :=
      (show ∀ a, add (menu (SuffixEarly93.earlyIndex a)) earlyExtra = SuffixEarly93.earlyMenu a
        from by intro a; fin_cases a <;> rfl) e
    have se : sectionCap (SuffixEarly93.earlyIndex e) =
        SuffixOpening93.sectionCap (some ⟨e.val,by omega⟩) :=
      (show ∀ a, sectionCap (SuffixEarly93.earlyIndex a) =
        SuffixOpening93.sectionCap (some ⟨a.val,by omega⟩) from by intro a; fin_cases a <;> rfl) e
    rw [me]
    rw [se] at fit
    exact SuffixEarly93.decide_early ini e lo hi safe res root (cls_trace ini e clsMem) fit
  by_cases small : (R.atParent J).card ≤ dot (add (menu c) earlyExtra) (sectionDegree J)
  · exact small.trans (dom_dot (fun k => Nat.add_le_add_left (Nat.le_add_right _ _) _) _)
  have qual (early : c.val < 2) :
      J ∈ SuffixEarly93.rankBatch ini ∨ J ∈ SuffixEarly93.dualBatch ini :=
    (possible early).resolve_left small
  rcases mem_union.mp root with rank | parent
  · have good (early : c.val < 2) : J ∈ SuffixEarly93.rankBatch ini := by
      apply (qual early).resolve_right
      intro d
      have parMem : J ∈ ini.parents := (mem_filter.mp (mem_filter.mp d).1).2.1
      exact (ini.rank_geom J rank).2.1 (ini.parent_geom J parMem).2.1
    have limits : sectionDegree J 1 ≤ (SuffixRank93.limit c).1 ∧
        sectionDegree J 2 ≤ (SuffixRank93.limit c).2 := by
      by_cases e : c.val < 2
      · have rb := SuffixEarly93.rank_bound ini lo hi
        have h : SuffixRank93.limit c = (rankCap 1,rankCap 2) := by
          exact (show ∀ a : Fin 6, a.val < 2 → SuffixRank93.limit a = (rankCap 1,rankCap 2) from by decide +kernel) c e
        rw [h]
        exact ⟨(length_le_mass (good e) 1).trans rb.1,(length_le_mass (good e) 2).trans rb.2⟩
      · have h : ∀ a : Fin 6, ¬ a.val < 2 → sectionCap a 1 ≤ (SuffixRank93.limit a).1 ∧
            sectionCap a 2 ≤ (SuffixRank93.limit a).2 := by decide +kernel
        exact ⟨(fit 1).trans (h c e).1,(fit 2).trans (h c e).2⟩
    obtain ⟨act,nd,_⟩ := ini.rank_geom J rank
    have sub : R.atParent J ⊆ Γ := (filter_subset _ _).trans (filter_subset _ _)
    exact (SuffixRank93.pay F hi sub act nd (fun _ m => (mem_filter.mp m).2) c limits.1 limits.2).trans
      (dom_dot (rank_widen ini c good) _)
  · have good (early : c.val < 2) : J ∈ SuffixEarly93.dualBatch ini := by
      apply (qual early).resolve_left
      intro r
      have rankMem : J ∈ ini.rank := (mem_filter.mp r).2.1
      exact (ini.rank_geom J rankMem).2.1 (ini.parent_geom J parent).2.1
    by_cases passed : c.val < 2 → J ∈ narrowBatch ini
    swap
    · push Not at passed
      obtain ⟨hc,fail⟩ := passed
      let i : Fin 2 := ⟨c.val,hc⟩
      have old := good hc
      have pay := SuffixEarly93.bridge_pay ini i hi (ini.parent_geom J parent).1 old fail
      have eq : SuffixOpening93.menu (some ⟨i.val,by omega⟩) = menu c := by
        unfold menu index
        rw [dif_pos (show c.val < 5 by omega)]
      rw [eq] at pay
      refine pay.trans (dom_dot ?_ _)
      intro k
      simp only [extras,add,tagged,if_pos old]
      omega
    have limit : dom (sectionDegree J) (SuffixTickets93.cap 0 c 2) := by
      intro k
      have test : ∀ (a : Fin 6) (l : Fin 4),
          (if a.val < 2 then narrowCap l else sectionCap a l) ≤ SuffixTickets93.cap 0 a 2 l := by
        decide +kernel
      apply le_trans _ (test c k)
      split
      next early => exact (length_le_mass (passed early) k).trans (SuffixEarly93.narrow_bound ini k)
      next => exact fit k
    obtain ⟨n,hn,lost⟩ := (ini.retained_or_lost parent).resolve_left final
    have keep : J ∈ ini.kept n := by
      simpa only [Initial.live,if_pos hn] using (mem_sdiff.mp lost).1
    obtain ⟨act,du,_,clean⟩ := ini.parent_geom J parent
    let i : Fin 25 := ⟨n,hn⟩
    have pay := R.pay_exit c i lo hi safe res act du clean limit
      (fun k => (length_le_mass keep k).trans (ini.history_bound lo hi i k))
      (fun pos => ini.kept_pass keep i pos le_rfl) (ini.lost_cut hn lo hi safe res lost)
    exact pay.trans (dom_dot (credit_widen ini c clsMem i keep passed) _)


private theorem tag_total (T S : Finset (Ideal Ambient)) (v : Vec) :
    (∑ J ∈ T, dot (tagged S J v) (sectionDegree J)) = dot v (mass (T ∩ S)) := by
  have h (J : Ideal Ambient) :
      dot (tagged S J v) (sectionDegree J) = if J ∈ S then dot v (sectionDegree J) else 0 := by
    by_cases mem : J ∈ S <;> simp [tagged,mem,dot]
  simp only [h,← sum_filter,filter_mem_eq_inter,sum_dot]

private theorem aggregate (ini : Initial R) (T : Finset (Ideal Ambient))
    (fit : Fits T SuffixRows93.initialCap)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669) :
    (∑ J ∈ T, dot (extras ini J) (sectionDegree J)) ≤
      Koala6993.Middle93.Suffix.bill ini.survivors +
        8832156846397514 + 5724090254364788 + 6448446008829651 + 0 + 2505007451835 + 33192879565724 := by
  simp only [extras,add_dot,sum_add_distrib,tag_total,sum_dot]
  have et := SuffixEarly93.surcharge fit
  have rt := SuffixRank93.surcharge fit
  have rank := SuffixEarly93.rank_bound ini lo hi
  have rb : dot rankCredit (mass (T ∩ SuffixEarly93.rankBatch ini)) ≤ 8832156846397514 := by
    have a := (mass_mono (S := T ∩ SuffixEarly93.rankBatch ini) inter_subset_right 1).trans rank.1
    have b := (mass_mono (S := T ∩ SuffixEarly93.rankBatch ini) inter_subset_right 2).trans rank.2
    rw [← bill_rank]
    simp only [dot,Fin.sum_univ_four]
    change 0 * _ + 127944790694 * _ + 0 * _ + 0 * _ ≤
      0 * _ + 127944790694 * (rankCap 1) + 0 * (rankCap 2) + 0 * _
    omega
  have bb : dot bridgeCredit (mass (T ∩ SuffixEarly93.dualBatch ini)) ≤ 5724090254364788 := by
    rw [← bill_bridge]
    exact dot_dom (fun k => (mass_mono inter_subset_right k).trans (SuffixEarly93.dual_bound ini k)) _
  have db : dot dualCredit (mass (T ∩ narrowBatch ini)) ≤ 6448446008829651 := by
    rw [← bill_dual]
    exact dot_dom (fun k => (mass_mono inter_subset_right k).trans (SuffixEarly93.narrow_bound ini k)) _
  have cb : dot class2Credit (mass (T ∩ cls ini 2)) ≤ 0 := by
    rw [← bill_class2]
    exact dot_dom (fun k => (mass_mono inter_subset_right k).trans (cls_fits ini 2 k)) _
  have st : (∑ J ∈ T, dot (stageFund ini J) (sectionDegree J)) ≤
      Koala6993.Middle93.Suffix.bill ini.survivors :=
    stage_total_of ini T (fun i => mass (ini.kept i.val)) (fun _ _ => le_rfl)
  omega

def lostMarks (ini : Initial R) : Finset K := (leftSet ini).biUnion R.atParent

theorem loss_invoice (ini : Initial R) (lo : 2412 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2669) (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    (lostMarks ini).card ≤ (76487228105105214 + 2505007451835) + 33192879565724 +
      Koala6993.Middle93.Suffix.bill ini.survivors := by
  let T := leftSet ini
  have led := SuffixOpening93.charge ini.opening (expense ini)
    (class_pays ini _ (pay_class ini lo hi safe res))
  have sub : T ⊆ ini.rank ∪ ini.parents := sdiff_subset
  have rootPay := (sum_le_sum_of_subset (sub.trans ini.sub)).trans led
  have extra := aggregate ini T (K1_14_2_2.fits_mono sub ini.fits) lo hi
  have bills : (∑ J ∈ T, (R.atParent J).card) ≤ (∑ J ∈ T, expense ini J) +
      ∑ J ∈ T, dot (extras ini J) (sectionDegree J) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro J mem
    rw [expense,if_pos mem]
    omega
  have lost : (lostMarks ini).card ≤ ∑ J ∈ T, (R.atParent J).card := card_biUnion_le
  omega

#print axioms pay_class
#print axioms loss_invoice
end
end Koala6978.Band78A1.SuffixSettlement93
