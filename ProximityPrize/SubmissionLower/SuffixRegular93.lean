/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.SuffixSurvival93
import ProximityPrize.SubmissionLower.SuffixDebit93

/- Realize the regular piece, charging each fixed equation separately.
   Codex GPT-6 based on private q280 and gunjoh001 8991a39f (Apache-2.0). -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978.Band78A1.SuffixRegular93
noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (atX graphEval)
open K1_14_1 (CRTLift PoleData)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass mass_mono Active dual)
open K1_14_3 (SeedCover Surface)
open Koala6993.MidRescue (Model Family word OnMark label_injective)
open WideData (Ext)
open SuffixRows93 (Rows Initial shape movingShape)
open Koala6993.MiddleRates93 (fixedPrice fixed_count93)
open Koala6993.Middle93 (Piece AxisWitness axis_of_project)
open Research6969.JointProjection (exists_product)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

def contentMarks (ini : Initial R) : Finset K :=
  R.marks.filter (fun z => graphEval (M.label z) ini.content = 0)

def seedMarks (ini : Initial R) : Finset K :=
  R.marks.filter (fun z => ini.seed.Covers (M.label z))

def ordinateMarks (ini : Initial R) : Finset K :=
  R.marks.filter (fun z => atX (F.scalar z) ∈ ini.ordinates)

theorem content_count (ini : Initial R) : (contentMarks ini).card ≤ 4683292741932 := by
  let C : SeedCover := ⟨ini.content,ini.content_ne,∅⟩
  have bound := K1_14_3.seed_count (T := contentMarks ini) (label_injective M).injOn C
    (ini.content_cap.trans_lt (by decide)) (fun _ hz => Or.inl (mem_filter.mp hz).2)
  exact (by simpa only [C,card_empty,Nat.add_zero] using bound :
    (contentMarks ini).card ≤ (p+1)*ini.content.totalDegree).trans
      (Nat.mul_le_mul_left _ ini.content_cap)

theorem seed_count (ini : Initial R) : (seedMarks ini).card ≤ 2130706434 * 1349844 + 8762913 := by
  have bound := K1_14_3.seed_count (T := seedMarks ini) (label_injective M).injOn ini.seed
    (ini.seed_cap.trans_lt (by decide +kernel)) (fun _ h => (mem_filter.mp h).2)
  exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ini.seed_cap) ini.seed_points)

theorem ordinate_count (ini : Initial R) : (ordinateMarks ini).card ≤ 20797 := by
  apply (card_le_card_of_injOn (fun z => atX (F.scalar z)) (fun _ hz => (mem_filter.mp hz).2) ?_).trans
    ini.ordinate_cap
  intro z hz w hw eq
  exact R.family.distinct (mem_filter.mp hz).1 (mem_filter.mp hw).1 (K1_14_3.scalar_atX_injective eq)

private theorem guard_free (i : Ext) : P1_7_4.ODEGuard (shape i).B (shape i).J := by
  rcases i with i | i <;> fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩

private theorem guard_moving (i : Fin 25) :
    P1_7_4.ODEGuard (movingShape (.inl i)).B (movingShape (.inl i)).J := by
  fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩

theorem fixed_count (R : Rows F Crt) (hi : M.overhead.toNat ≤ 2669) :
    R.fixedMarks.card ≤ 500000000000000 := by
  have free (i : Ext) : (R.fixedMarksOf (R.fixedFree i).equation).card ≤
      fixedPrice (shape i).B (shape i).J :=
    fixed_count93 R.family hi (guard_free i) _ (R.fixedFree i).equation_caps
      (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have move (i : Fin 25) : (R.fixedMarksOf (R.fixedMoving i).equation).card ≤
      fixedPrice (movingShape (.inl i)).B (movingShape (.inl i)).J :=
    fixed_count93 R.family hi (guard_moving i) _ (R.fixedMoving i).equation_caps
      (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have a := card_biUnion_le.trans (sum_le_sum (fun i (_ : i ∈ (univ : Finset Ext)) => free i))
  have b := card_biUnion_le.trans
    (sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin 25))) => move i))
  exact (card_union_le _ _).trans ((Nat.add_le_add a b).trans (by decide +kernel))

theorem final_geometry (ini : Initial R) {J : Ideal Ambient} (mem : J ∈ ini.final) :
    Active J ∧ dual J ∧ J.height = 2 ∧ R.Clean J :=
  ini.parent_geom J (mem_filter.mp (mem_filter.mp mem).1).1

theorem final_axis_pass (ini : Initial R) {J : Ideal Ambient} (mem : J ∈ ini.final) (k : Fin 2) :
    R.AxPass k J := by
  have tests := (mem_filter.mp (mem_filter.mp mem).1).2
  exact (tests 24 (by decide) (by decide)).2.2 rfl k

def lostMarks (ini : Initial R) := ((ini.rank ∪ ini.parents) \ ini.final).biUnion R.atParent
def regularPaid (ini : Initial R) : Finset K :=
  R.fixedMarks ∪ (contentMarks ini ∪ (seedMarks ini ∪ (ordinateMarks ini ∪ lostMarks ini)))

theorem covered (ini : Initial R) (z : K) (good : z ∈ R.marks) :
    z ∈ regularPaid ini ∨ ∃ J ∈ ini.final, OnMark F J z := by
  have fromParent (J : Ideal Ambient) (mem : J ∈ ini.rank ∪ ini.parents) (on : OnMark F J z) :
      z ∈ regularPaid ini ∨ ∃ J ∈ ini.final, OnMark F J z := by
    by_cases final : J ∈ ini.final
    · exact Or.inr ⟨J,final,on⟩
    · have lost : z ∈ lostMarks ini :=
        mem_biUnion.mpr ⟨J,mem_sdiff.mpr ⟨mem,final⟩,mem_filter.mpr ⟨good,on⟩⟩
      exact Or.inl (mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _ lost))))
  rcases ini.covers z good with fix | content | seed | ordinate | ⟨J,rank,on⟩ | ⟨J,parent,on⟩
  · exact Or.inl (mem_union_left _ fix)
  · exact Or.inl (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨good,content⟩)))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨good,seed⟩))))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_union_left _ (mem_filter.mpr ⟨good,ordinate⟩)))))
  · exact fromParent J (mem_union_left _ rank) on
  · exact fromParent J (mem_union_right _ parent) on

abbrev overhead : ℕ := 500000000000000
abbrev cash (ini : Initial R) := SuffixTickets93.baseline + Koala6993.Middle93.Suffix.bill ini.survivors + overhead

theorem regular (ini : Initial R) (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2669)
    (invoice : (lostMarks ini).card ≤ (76487228105105214 + 2505007451835) + 33192879565724 +
      Koala6993.Middle93.Suffix.bill ini.survivors) :
    Nonempty (Piece F Crt (word M) R.marks (cash ini) 314 10610) := by
  obtain ⟨S,geom,src,cover⟩ := ini.terminal_surfaces
  have geo (q : Surface) (mem : q ∈ S) := (geom q mem).1
  have act (J : Ideal Ambient) (mem : J ∈ ini.final) := (final_geometry ini mem).1
  have pay : (regularPaid ini).card ≤ cash ini := by
    unfold cash overhead SuffixTickets93.baseline
    have first := fixed_count R hi
    have second := content_count ini
    have third := seed_count ini
    have fourth := ordinate_count ini
    unfold regularPaid
    have w1 := card_union_le R.fixedMarks (contentMarks ini ∪
      (seedMarks ini ∪ (ordinateMarks ini ∪ lostMarks ini)))
    have w2 := card_union_le (contentMarks ini)
      (seedMarks ini ∪ (ordinateMarks ini ∪ lostMarks ini))
    have w3 := card_union_le (seedMarks ini)
      (ordinateMarks ini ∪ lostMarks ini)
    have w4 := card_union_le (ordinateMarks ini) (lostMarks ini)
    omega
  have axes : ∀ q ∈ S, AxisWitness q := by
    obtain ⟨H,h⟩ := exists_product S geo
    rcases h with project | ⟨rfl,rfl⟩
    · apply axis_of_project (Or.inl project)
      refine (Koala6978.ShaveS2Core.projected_axisDegree_le 1 project ini.final
        (R.axis_finite ini.final (fun _ mem => final_geometry ini mem)
          (fun _ mem => final_axis_pass ini mem 1)) src).trans ?_
      apply le_trans _ (show 4191 ≤ 4193 by decide)
      exact R.axis_limit lo hi (fun J mem => (final_axis_pass ini mem 1).2.2.2)
        (R.fixedFree (.inr 1))
        (fun J mem => let h := final_geometry ini mem; ⟨h.1,h.2.1⟩)
        (fun J mem => (final_geometry ini mem).2.2.2.1 (.inr 1))
        (fun J mem => (final_axis_pass ini mem 1).2.2.1)
        (fun J mem => (final_axis_pass ini mem 1).1.1)
        (fun J mem => (final_axis_pass ini mem 1).2.1)
    · simp
  have hx : mass ini.final 0 ≤ 314 :=
    (mass_mono (filter_subset _ _) 0).trans ((ini.history_bound lo hi 24 0).trans (by decide +kernel))
  have hy : mass ini.final 1 ≤ 10610 :=
    (mass_mono (filter_subset _ _) 1).trans ((ini.history_bound lo hi 24 1).trans (by decide +kernel))
  refine ⟨⟨regularPaid ini,S,ini.final,pay,act,hx,hy,geo,
    fun q mem => (geom q mem).2,src,axes,?_⟩⟩
  intro z hz
  exact (covered ini z hz).imp_right (cover z)

#print axioms fixed_count
#print axioms regular
end
end Koala6978.Band78A1.SuffixRegular93
