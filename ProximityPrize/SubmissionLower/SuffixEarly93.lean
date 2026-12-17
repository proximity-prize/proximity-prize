/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixSurvival93
import ProximityPrize.SubmissionLower.MiddleRates93
import ProximityPrize.SubmissionLower.SuffixRankAggregate93
import ProximityPrize.SubmissionLower.WideFreeSuffix93

/-!
Early marked cuts and shared rank and dual batches at A = 179506.
Adapted from Initial80, Point87 and Two80 in gunjoh001's Apache-2.0
submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e, with the math_6_cert and
math_6_rank receipts. The second point test and order-ten rank proof use
the 2412 construction by Codex GPT-6, receipts798/test788.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.SuffixRows93
noncomputable section
open Finset
open K1 (I K)
open K1_14 (Jet Shape jetAt)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active RowCaps dot sectionDegree)
open Koala6993.MidRescue (Model Family OnMark)
open _root_.Band78A1.Early80 (Vec dom)
open scoped Classical
variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}

theorem Rows.rate_pay (R : Rows F Crt) {J : Ideal Ambient} {s : Shape} {cap W : Vec} {a h : ℕ}
    (valid : Koala6993.MiddleRates93.RatedAt s cap W a h) (hi : M.overhead.toNat ≤ 2669)
    (active : Active J) (fit : dom (sectionDegree J) cap)
    (jb : s.J ≤ s.B) (cut : R.Cut J s) :
    (R.atParent J).card ≤ dot W (sectionDegree J) := by
  obtain ⟨C,pc,proper,zero⟩ := cut
  exact Koala6993.MiddleRates93.rate_pay (F := F)
    ((filter_subset _ _).trans (filter_subset _ _)) valid hi active fit jb
    (fun z mem => (mem_filter.mp mem).2)
    ⟨C,pc,proper,fun z mem => zero z (mem_filter.mp mem).1 (mem_filter.mp mem).2⟩

end
end Koala6978.Band78A1.SuffixRows93

namespace Koala6978.Band78A1.SuffixEarly93
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet Shape Seeds Equation jetAt)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_2 (Ambient UsesSeed toJet)
open K1_14_2_2 (Active FixedPart RowCaps Fits dual sectionDegree dot mass fixedOn orderOn)
open K1_14_2_2_2 (length_le_mass)
open K1_14_2_2_4 (pairCap)
open Lower6960.DifferentialContact (Native)
open Koala6993.MidRescue (Model Family word contact_at_mark)
open Lower6960.HelperSource (WidthGuard cutoffCount width_at_height)
open _root_.Band78A1.Early80 (System Included enlarge Vec dom)
open WideData (Ext)
open SuffixRows93 (Rows Initial shape order helperIndex)
open Koala6993.MiddleRates93 (RatedAt rated_sound)
open SuffixOpening93 (menu sectionCap)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

def rankCap : Vec := ![0,69031,308996,0]
def dualCap : Vec := ![3428,44472,200572,1152990]

abbrev E (i : Fin 25) : Ext := .inl i
abbrev earlyShape := SuffixRankAggregate93.earlyShape

abbrev Aux (Crt : CRTLift D) (Q : Jet) : Prop :=
  SuffixOpenRows93.Rows Crt (word M) 0 Q ∨ SuffixOpenRows93.Rows Crt (word M) 1 Q

def rootSet (ini : Initial R) : Finset (Ideal Ambient) := ini.rank ∪ ini.parents

theorem root_geometry (ini : Initial R) {J : Ideal Ambient} (mem : J ∈ rootSet ini) :
    Active J ∧ R.Clean J := by
  rcases mem_union.mp mem with rank | par
  · exact ⟨(ini.rank_geom J rank).1,(ini.rank_geom J rank).2.2⟩
  · exact ⟨(ini.parent_geom J par).1,(ini.parent_geom J par).2.2.2⟩

abbrev native (R : Rows F Crt) (i : Fin 25) (J : Ideal Ambient) :=
  Native J (order (E i)) (R.free (E i))

def First (R : Rows F Crt) (J : Ideal Ambient) : Prop :=
  (∀ i ∈ ([1,3,4] : List (Fin 25)), native R i J) ∧
    ∀ Q, Aux Crt Q → toJet Q ∈ J

def Second (R : Rows F Crt) (J : Ideal Ambient) : Prop :=
  native R 14 J ∧ ∀ Q, SuffixRankAggregate93.Rows Crt (word M) Q → Native J 10 Q

def firstBatch (ini : Initial R) : Finset (Ideal Ambient) :=
  (rootSet ini).filter (fun J => SuffixTrace93.Through ini.factors (Aux Crt) J ∧ First R J)

def rankBatch (ini : Initial R) : Finset (Ideal Ambient) :=
  (firstBatch ini).filter (fun J => J ∈ ini.rank ∧ Second R J)

def dualBefore (ini : Initial R) : Finset (Ideal Ambient) :=
  (firstBatch ini).filter (fun J => J ∈ ini.parents ∧ Second R J)

def dualBatch (ini : Initial R) : Finset (Ideal Ambient) :=
  (dualBefore ini).filter (native R 19)

/- Reuse the order-25 free row before the stage ledger opens. Its
exceptional parents spend a smaller credit on the original dual batch.
Only the intersection needs the full stage credit. -/
def narrowBatch (ini : Initial R) : Finset (Ideal Ambient) :=
  (dualBatch ini).filter (native R 8)

def narrowCap : Vec := fun k => min (dualCap k) (pairCap (shape (E 8)) earlyShape k / 33)
def bridgeCredit : Vec := ![534913666948, 48442311066, 6815664471, 320079352]

private theorem free_ne (R : Rows F Crt) (i : Fin 25) : R.free (E i) ≠ 0 :=
  (R.slot (helperIndex (E i))).free_ne (E i)

private theorem free_caps (R : Rows F Crt) (i : Fin 25) : RowCaps (R.free (E i)) (shape (E i)) :=
  (R.slot (helperIndex (E i))).free_caps (E i)

private theorem auxiliary_caps {Q : Jet} (h : Aux Crt Q) : RowCaps Q earlyShape := by
  rcases h with first | second
  · exact enlarge (show Included (SuffixClassData93.bank 0).shape earlyShape by
      intro j; fin_cases j <;> decide +kernel) (SuffixOpenRows93.auxiliary_caps Crt (word M) first)
  · exact enlarge (show Included (SuffixClassData93.bank 1).shape earlyShape by
      intro j; fin_cases j <;> decide +kernel) (SuffixOpenRows93.auxiliary_caps Crt (word M) second)

private theorem cut_mono {J : Ideal Ambient} {s t : Shape}
    (le : Included s t) (cut : R.Cut J s) : R.Cut J t := by
  obtain ⟨C,fit,out,zero⟩ := cut
  exact ⟨C,enlarge le fit,out,zero⟩

theorem free_cut (R : Rows F Crt) (i : Fin 25) {J : Ideal Ambient}
    (fail : ¬ native R i J) : R.Cut J (shape (E i)) := by
  obtain ⟨C,c,out,zero⟩ := Lower6960.PrefixStage.failed_contact (free_caps R i) fail
  exact ⟨C,c,out,fun z hz _ => zero _ _ (R.contact (E i) hz).1⟩

theorem first_cut (R : Rows F Crt) {J : Ideal Ambient}
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (fail : ¬ First R J) : R.Cut J earlyShape := by
  by_cases free : ∀ i ∈ ([1,3,4] : List (Fin 25)), native R i J
  · have no : ¬ ∀ Q, Aux Crt Q → toJet Q ∈ J := fun yes => fail ⟨free,yes⟩
    push Not at no
    obtain ⟨Q,aux,out⟩ := no
    refine ⟨Q,auxiliary_caps aux,out,?_⟩
    intro z hz _
    rcases aux with h | h
    · exact SuffixOpenRows93.auxiliary_at_mark F lo hi Crt safe res h z (mem_filter.mp hz).1
    · exact SuffixOpenRows93.auxiliary_at_mark F lo hi Crt safe res h z (mem_filter.mp hz).1
  · push Not at free
    obtain ⟨i,hi,fail⟩ := free
    apply cut_mono _ (free_cut R i fail)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> intro j <;> fin_cases j <;> decide +kernel

theorem second_cut (R : Rows F Crt) {J : Ideal Ambient}
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (fail : ¬ Second R J) : R.Cut J SuffixRankAggregate93.rankShape := by
  by_cases n : native R 14 J
  · have no : ¬ ∀ Q, SuffixRankAggregate93.Rows Crt (word M) Q → Native J 10 Q :=
      fun yes => fail ⟨n,yes⟩
    push Not at no
    obtain ⟨Q,row,fails⟩ := no
    obtain ⟨C,c,out,zero⟩ := Lower6960.PrefixStage.failed_contact (r := 9)
      (SuffixRankAggregate93.row_caps Crt (word M) row) fails
    have w0 : WidthGuard SuffixRankAggregate93.rankBank 179506 2412 9 := by
      unfold WidthGuard
      decide +kernel
    have w := width_at_height SuffixRankAggregate93.rankBank 179506 2412 M.overhead.toNat 9
      lo (by omega) (by decide) w0
    have fit := Lower6960.FreeSource.buffered_fit SuffixRankAggregate93.rankBank 179506 _ 9 w
    exact ⟨C,c,out,fun z hz _ => zero _ _ (contact_at_mark F Crt safe res
      (KoalaRect.rectEvaluated_le Crt (word M) _ _ _ row) fit z (mem_filter.mp hz).1)⟩
  · exact free_cut R 14 n

theorem system (ini : Initial R) {S : Finset (Ideal Ambient)} (sub : S ⊆ firstBatch ini) :
    System S earlyShape :=
  SuffixTrace93.system (free_ne R 0) ini.good
    (enlarge (show Included (shape (E 0)) earlyShape by intro j; fin_cases j <;> decide +kernel)
      (free_caps R 0))
    (Aux Crt) (fun _ h => auxiliary_caps h)
    (fun J mem => (mem_filter.mp (sub mem)).2.1)
    (fun J mem => (mem_filter.mp (sub mem)).2.2.2)

def pointCap : Vec := ![11355,140225,628531,3424500]
def preDualCap : Vec := fun k => pairCap (shape (E 14)) earlyShape k / 10

theorem point_bound (ini : Initial R) {J : Ideal Ambient} (mem : J ∈ firstBatch ini) :
    dom (sectionDegree J) pointCap := by
  have live := root_geometry ini (mem_filter.mp mem).1
  have pass := (mem_filter.mp mem).2.2.1
  have h := (system ini (fun _ mem => mem)).point (r := 1) (e := 2) (by decide) mem live.1
    (free_ne R 1) (free_caps R 1) (by decide) (by decide)
    (R.fixedFree (E 1)) (live.2.1 (E 1))
    (free_ne R 4) (free_caps R 4) (by decide) (by decide) (by decide)
    (pass 1 (by decide)) (pass 4 (by decide)) ⟨0,85,19,1014⟩
    (by decide) (by intro k; fin_cases k <;> decide +kernel)
  intro k
  exact (h k).trans (by fin_cases k <;> decide +kernel)

def refinedCap : Vec := ![8017,100580,460659,2598730]

/-- A surviving order-seven row pairs with both earlier witnesses.
Each section takes the best of the three bounds separately. -/
theorem refined_bound (ini : Initial R) {J : Ideal Ambient} (mem : J ∈ firstBatch ini)
    (extra : native R 7 J) : dom (sectionDegree J) refinedCap := by
  have live := root_geometry ini (mem_filter.mp mem).1
  have pass := (mem_filter.mp mem).2.2.1
  have p4 := (system ini (fun _ mem => mem)).point (r := 3) (e := 3) (by decide) mem live.1
    (free_ne R 4) (free_caps R 4) (by decide) (by decide)
    (R.fixedFree (E 4)) (live.2.1 (E 4))
    (free_ne R 7) (free_caps R 7) (by decide) (by decide) (by decide)
    (pass 4 (by decide)) extra ⟨0,79,17,830⟩
    (by decide) (by intro k; fin_cases k <;> decide +kernel)
  have p1 := (system ini (fun _ mem => mem)).point (r := 1) (e := 5) (by decide) mem live.1
    (free_ne R 1) (free_caps R 1) (by decide) (by decide)
    (R.fixedFree (E 1)) (live.2.1 (E 1))
    (free_ne R 7) (free_caps R 7) (by decide) (by decide) (by decide)
    (pass 1 (by decide)) extra ⟨0,52,11,553⟩
    (by decide) (by intro k; fin_cases k <;> decide +kernel)
  intro k
  exact (le_min (point_bound ini mem k) (le_min (p4 k) (p1 k))).trans
    (by fin_cases k <;> decide +kernel)

private theorem dual_rate (ini : Initial R) {S : Finset (Ideal Ambient)} (sub : S ⊆ firstBatch ini)
    (i : Fin 25) (jb : (shape (E i)).J ≤ (shape (E i)).B) (sm : (shape (E i)).U < p)
    (res : WideFreeSuffix93.reserve (E i) < p)
    (live : ∀ J ∈ S, Active J ∧ dual J ∧ native R i J) (k : Fin 4) :
    order (E i) * mass S k ≤ pairCap (shape (E i)) earlyShape k :=
  (system ini sub).dual_bound (by decide) (free_ne R i) (free_caps R i) jb
    (Nat.succ_pos _) (fun J m => let h := live J m
      ⟨h.1,h.2.1,Rank80.order_all h.1 (free_caps R i) sm res h.2.2⟩) k

theorem before_bound (ini : Initial R) : Fits (dualBefore ini) preDualCap := by
  have live (J : Ideal Ambient) (mem : J ∈ dualBefore ini) :
      Active J ∧ dual J ∧ native R 14 J := by
    have h : J ∈ ini.parents ∧ Second R J := (mem_filter.mp mem).2
    exact ⟨(ini.parent_geom J h.1).1,(ini.parent_geom J h.1).2.1,h.2.1⟩
  have h := dual_rate ini (S := dualBefore ini) (filter_subset _ _) 14
    (by decide) (by decide) (by decide) live
  intro k
  have b : mass (dualBefore ini) k ≤ pairCap (shape (E 14)) earlyShape k / 10 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
    rw [Nat.mul_comm]
    exact h k
  exact b

theorem dual_bound (ini : Initial R) : Fits (dualBatch ini) dualCap := by
  have live (J : Ideal Ambient) (mem : J ∈ dualBatch ini) :
      Active J ∧ dual J ∧ native R 19 J := by
    obtain ⟨before,last⟩ := mem_filter.mp mem
    have h : J ∈ ini.parents ∧ Second R J := (mem_filter.mp before).2
    exact ⟨(ini.parent_geom J h.1).1,(ini.parent_geom J h.1).2.1,last⟩
  have h := dual_rate ini (S := dualBatch ini) ((filter_subset _ _).trans (filter_subset _ _)) 19
    (by decide) (by decide) (by decide) live
  intro k
  have b : mass (dualBatch ini) k ≤ pairCap (shape (E 19)) earlyShape k / 12 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
    rw [Nat.mul_comm]
    exact h k
  exact b.trans (by fin_cases k <;> decide +kernel)

theorem narrow_bound (ini : Initial R) : Fits (narrowBatch ini) narrowCap := by
  have sub : narrowBatch ini ⊆ dualBatch ini := filter_subset _ _
  have smaller : dualBatch ini ⊆ dualBefore ini := filter_subset _ _
  have live (J : Ideal Ambient) (mem : J ∈ narrowBatch ini) :
      Active J ∧ dual J ∧ native R 8 J := by
    have h : J ∈ ini.parents ∧ Second R J := (mem_filter.mp (smaller (sub mem))).2
    exact ⟨(ini.parent_geom J h.1).1,(ini.parent_geom J h.1).2.1,(mem_filter.mp mem).2⟩
  have h := dual_rate ini (S := narrowBatch ini)
    ((sub.trans smaller).trans (filter_subset _ _)) 8 (by decide) (by decide) (by decide) live
  intro k
  refine le_min ((K1_14_2_2.mass_mono sub k).trans (dual_bound ini k)) ?_
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 33)).mpr
  rw [Nat.mul_comm]
  exact h k

private theorem uses_seed (R : Rows F Crt) {J : Ideal Ambient}
    (clean : R.Clean J) (i : Fin 25) (f : Jet) (irr : Irreducible f)
    (dvd : f ∣ R.free (E i)) (onF : toJet f ∈ J) : UsesSeed f := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  by_contra no
  obtain ⟨g,eq⟩ := K1_14_3R.fixed_of_no_seed f no
  let A := R.fixedFree (E i)
  rw [A.factorization] at dvd
  rcases irr.prime.dvd_or_dvd dvd with left | right
  · exact clean.1 (E i) (J.mem_of_dvd (map_dvd toJet left) onF)
  · rw [← eq] at irr right
    exact A.stripped g irr right

theorem rank_bound (ini : Initial R) (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669) :
    mass (rankBatch ini) 1 ≤ rankCap 1 ∧ mass (rankBatch ini) 2 ≤ rankCap 2 := by
  exact SuffixRankAggregate93.batch lo hi Crt (word M)
    (fun J mem => let h := ini.rank_geom J (mem_filter.mp mem).2.1; ⟨h.1,h.2.1⟩)
    (system ini (filter_subset _ _))
    (fun Q row J mem => (mem_filter.mp mem).2.2.2 Q row)
    (free_ne R 14) (free_caps R 14)
    (fun f ir dv J mem onF => let h := ini.rank_geom J (mem_filter.mp mem).2.1
      uses_seed R h.2.2 14 f ir dv onF)
    (fun _ mem => (mem_filter.mp mem).2.2.1)

def earlyIndex (c : Fin 2) : Fin 6 := ⟨c.val,c.isLt.trans (by decide)⟩

def earlyExtra : Vec := ![0, 5240934, 0, 106789]
abbrev earlyMenu (c : Fin 2) : Vec := _root_.Band78A1.Early80.add (menu (some ⟨c.val,by omega⟩)) earlyExtra

theorem surcharge {S : Finset (Ideal Ambient)} (fit : Fits S SuffixRows93.initialCap) :
    dot earlyExtra (mass S) ≤ 2505007451835 := by
  have h1 : mass S 1 ≤ 299417 := fit 1
  have h3 : mass S 3 ≤ 8762913 := fit 3
  simp only [dot,Fin.sum_univ_four]
  change 0 * mass S 0 + 5240934 * mass S 1 + 0 * mass S 2 + 106789 * mass S 3 ≤ 2505007451835
  omega

private def lowerCap (c : Vec) (v : Vec) : Vec := fun k => min (c k) (v k)

private def firstRate (c : Fin 2) : ℕ × ℕ := ![⟨147663894,2614603⟩,⟨60761130,6653979⟩] c
private def secondRate (c : Fin 2) : ℕ × ℕ := ![⟨101006569,3925508⟩,⟨88323782,4515199⟩] c
private def thirdRate (c : Fin 2) : ℕ × ℕ := ![⟨94272794,4214185⟩,⟨94272794,4214185⟩] c

private theorem first_ticket (c : Fin 2) :
    RatedAt earlyShape (sectionCap (some ⟨c.val,by omega⟩)) (earlyMenu c)
      (firstRate c).1 (firstRate c).2 := by
  fin_cases c <;> apply rated_sound <;> decide +kernel

private def pointRate (c : Fin 2) : ℕ × ℕ := ![⟨116331345,3377536⟩,⟨74105331,5418240⟩] c

private theorem point_ticket (c : Fin 2) :
    RatedAt (shape (E 7)) (lowerCap (sectionCap (some ⟨c.val,by omega⟩)) pointCap)
      (earlyMenu c) (pointRate c).1 (pointRate c).2 := by
  fin_cases c <;> apply rated_sound <;> decide +kernel

private theorem second_ticket (c : Fin 2) :
    RatedAt SuffixRankAggregate93.rankShape (lowerCap (sectionCap (some ⟨c.val,by omega⟩)) refinedCap)
      (earlyMenu c) (secondRate c).1 (secondRate c).2 := by
  fin_cases c <;> apply rated_sound <;> decide +kernel

private theorem third_ticket (c : Fin 2) :
    RatedAt (shape (E 19)) (lowerCap (sectionCap (some ⟨c.val,by omega⟩)) preDualCap)
      (earlyMenu c) (thirdRate c).1 (thirdRate c).2 := by
  fin_cases c <;> apply rated_sound <;> decide +kernel

private def bridgeRate (c : Fin 2) : ℕ × ℕ := ![⟨93293964,4263713⟩,⟨93293964,4263713⟩] c

private theorem bridge_ticket (c : Fin 2) :
    RatedAt (shape (E 8)) dualCap
      (_root_.Band78A1.Early80.add (menu (some ⟨c.val,by omega⟩)) bridgeCredit)
      (bridgeRate c).1 (bridgeRate c).2 := by
  fin_cases c <;> apply rated_sound <;> decide +kernel

theorem bridge_pay (ini : Initial R) (c : Fin 2) (hi : M.overhead.toNat ≤ 2669)
    {J : Ideal Ambient} (act : Active J)
    (mem : J ∈ dualBatch ini) (out : J ∉ narrowBatch ini) :
    (R.atParent J).card ≤ dot
      (_root_.Band78A1.Early80.add (menu (some ⟨c.val,by omega⟩)) bridgeCredit)
      (sectionDegree J) := by
  exact R.rate_pay (bridge_ticket c) hi act
    (fun k => (length_le_mass mem k).trans (dual_bound ini k)) (by decide)
    (free_cut R 8 (fun h => out (mem_filter.mpr ⟨mem,h⟩)))

theorem decide_early (ini : Initial R) (c : Fin 2)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (safe : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {J : Ideal Ambient} (mem : J ∈ rootSet ini)
    (hit : SuffixTrace93.Through ini.factors (Aux Crt) J)
    (cap : dom (sectionDegree J) (sectionCap (some ⟨c.val,by omega⟩))) :
    (R.atParent J).card ≤ dot (earlyMenu c) (sectionDegree J) ∨
      J ∈ rankBatch ini ∨ J ∈ dualBatch ini := by
  have act := (root_geometry ini mem).1
  by_cases first : First R J
  · have pre : J ∈ firstBatch ini := mem_filter.mpr ⟨mem,hit,first⟩
    by_cases extra : native R 7 J
    swap
    · exact Or.inl (R.rate_pay (point_ticket c) hi act
        (fun k => le_min (cap k) (point_bound ini pre k)) (by decide) (free_cut R 7 extra))
    by_cases second : Second R J
    · rcases mem_union.mp mem with rank | parent
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨pre,rank,second⟩))
      · have next : J ∈ dualBefore ini := mem_filter.mpr ⟨pre,parent,second⟩
        by_cases third : native R 19 J
        · exact Or.inr (Or.inr (mem_filter.mpr ⟨next,third⟩))
        · exact Or.inl (R.rate_pay (third_ticket c) hi act
            (fun k => le_min (cap k) ((length_le_mass next k).trans (before_bound ini k)))
            (by decide) (free_cut R 19 third))
    · exact Or.inl (R.rate_pay (second_ticket c) hi act
        (fun k => le_min (cap k) (refined_bound ini pre extra k)) (by decide)
        (second_cut R lo hi safe res second))
  · exact Or.inl (R.rate_pay (first_ticket c) hi act cap (by decide) (first_cut R lo hi safe res first))

#print axioms system
#print axioms first_cut
#print axioms second_cut
#print axioms point_bound
#print axioms refined_bound
#print axioms before_bound
#print axioms dual_bound
#print axioms narrow_bound
#print axioms bridge_pay
#print axioms rank_bound
#print axioms decide_early

end
end Koala6978.Band78A1.SuffixEarly93
