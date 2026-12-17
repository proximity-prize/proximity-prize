import ProximityPrize.SubmissionLower.Fee115
import ProximityPrize.SubmissionLower.Early106
import ProximityPrize.SubmissionLower.RankBig92
import ProximityPrize.SubmissionLower.DualBig92
import ProximityPrize.SubmissionLower.Dual88
import ProximityPrize.SubmissionLower.Rank88
import ProximityPrize.SubmissionLower.Late132
import ProximityPrize.SubmissionLower.Point87
import ProximityPrize.SubmissionLower.Price80
import ProximityPrize.SubmissionLower.PolarBill90
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false


noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.Helper5
  (helperBank helperReserve helperCutoff helper_rect_nonzero helper_rect_not_two helper_cutoff_fit
   helper_rect_common_caps)
open Koala6978.Band78A1.WideData
  (count bank freeShape reserve copies helperIdx free_checked cutoff cutoff_fit copies_fit
   terminalShape reserve_small introIndices free_ode_guard free_seed_small reserve_pos contentLimit)
open Koala6978.Band78A1.Wide (TerminalPass SurfacePass terminal_failure)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6978.Band2429.ExactRank
open K1 (I K p)
open K1_14 (L Shape Jet Seeds FX jetAt seedHasse atX graphEval)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL poleProduct)
open K1_14_2 (Ambient toJet jetMarkHom OnJet ODE fixedAt)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn Fits mass mass_mono sectionDegree
  sum_union_le ordinateIncl ODECaps CutCover weight dot emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points
  Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P0_10R_1 (seed_projection)
open HelperPrefix (timesShape)
open MainPrefixSource (hasse_at_mark)
open Far6969RescueGeometry (Model Family word OnMark OnSurface contact_at_mark zero_of_contact
  label_injective proper_cut)
open HighCore82258_3 (envelope_caps)
open DifferentialContact (Native)
open PrefixRows (Common Prepared)
open P1_7_4 (ODEGuard Mass massQ massQ_mono dotQ dotQ_mono_mass dotQ_mono_weight dotQ_scale_add
  pairedCap running weightedBill bill_bound bill_bound_with_final final_credit_nonneg
  degreeVector introJump introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree tariff_step ordinary_charge residual_tariff collect proper_cover own_J_le_B
  own_caps retained_mass Stripped initial_factors strip irreducible_cut terminal_piece)
open P1_7_4_3 (mix)
open Research6970.Height2313.Lower6960.Prefix6969Rates (curveMarks mem_curveMarks)
open scoped Classical BigOperators
open Koala6978.Band78A1.WideShrink


open Band78A1.C10
open K1_14_3_2 (ProperPair)
open K1_14_2_2_2 (residualBudget)
open P0_10R_1 (section_bound component_height)

open K1_14_2_2_4 (pairCap)
open P1_7_4_1 (caps_iff)
open K1_14_2_2_2_1 (divisor_caps)
open Band78A1.C18 (cutShapeE cutShapeE_fit marked_cutter_root chargeE)
open K1_14_2_2_2 (length_le_mass)
variable {prof : Profile} {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows prof F Crt}

def least (x y : Vec) : Vec := fun k => min (x k) (y k)
theorem lower {x y z : Vec} (h : dom x y) (g : dom x z) : dom x (least y z) :=
  fun k => le_min (h k) (g k)

def hist (prof : Profile) (i : ℕ) : Vec := fun k => ⌊prof.history i k⌋₊

structure Ledger where
  rc : Vec
  agg : Vec
  fees : ℕ → Vec
def Ledger.cum (L : Ledger) (n : ℕ) : Vec := fun k => ∑ i ∈ range (n+1), L.fees i k
def Ledger.bill (L : Ledger) (prof : Profile) :=
  dot L.agg dualCap + ∑ i ∈ range 25, dot (L.fees i) (hist prof i)

variable (Xr : Root R)
def due (L : Ledger) (I : Ideal Ambient) : ℕ :=
  if I ∈ Xr.ini.final then dot L.rc (sectionDegree I) else (atParent R I).card
def credit (L : Ledger) (I : Ideal Ambient) : ℕ :=
  (if I ∈ dualBatch Xr then dot L.agg (sectionDegree I) else 0) +
  ∑ i ∈ range 25, if I ∈ Xr.ini.live i then dot (L.fees i) (sectionDegree I) else 0
def excess (L : Ledger) (I : Ideal Ambient) : ℕ := due Xr L I - credit Xr L I

theorem hist_bound (i : ℕ) (hi : i < 25) :
    dom (mass (Xr.ini.live i)) (hist prof i) := by
  intro k
  exact Nat.le_floor (Xr.ini.cap_live hi k)

theorem credit_sum (L : Ledger) :
    ∑ I ∈ rootSet Xr.ini, credit Xr L I ≤ L.bill prof := by
  have mono (S : Finset (Ideal Ambient)) (W : Vec) :
      ∑ I ∈ rootSet Xr.ini, (if I ∈ S then dot W (sectionDegree I) else 0) ≤ dot W (mass S) := by
    rw [← Finset.sum_filter, sum_dot]
    exact dot_dom (fun k => mass_mono (fun _ h => (mem_filter.mp h).2) k) _
  unfold credit Ledger.bill
  rw [sum_add_distrib, Finset.sum_comm (s:=rootSet Xr.ini) (t:=range 25)]
  exact Nat.add_le_add ((mono _ _).trans (dot_dom (batch_bound Xr) _))
    (sum_le_sum fun i m => (mono _ _).trans (dot_dom (hist_bound Xr i (mem_range.mp m)) _))

theorem credit_pay (L : Ledger) (I : Ideal Ambient) (n : ℕ) (hn : n < 25)
    (live : I ∈ Xr.ini.live n) :
    dot (L.cum n) (sectionDegree I) ≤
      ∑ i ∈ range 25, if I ∈ Xr.ini.live i then dot (L.fees i) (sectionDegree I) else 0 := by
  have mem (i) (mi : i ∈ range (n+1)) : I ∈ Xr.ini.live i := by
    have l : i ≤ n := Nat.le_of_lt_succ (mem_range.mp mi)
    rw [Initial.live,ite_eq_left (l.trans_lt hn)]
    rw [Initial.live,ite_eq_left hn] at live
    exact Xr.ini.kept_anti l live
  unfold Ledger.cum dot
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.range_mono (show n+1 ≤ 25 from hn)))
  exact sum_le_sum fun i h => by rw [if_pos (mem i h)]

theorem rank_pay {I} (m : I ∈ Xr.ini.rankExit) {cap W : Vec} {z a h}
    (ok : Tangent (cut90 cap) W z a h) (polar : Valid90 prof cap W) (fit : dom (sectionDegree I) cap) (small : cap 2 + 2 < p)
    (hi : M.overhead.toNat ≤ Band.near.last) :
    (atParent R I).card ≤ dot W (sectionDegree I) := by
  have g := Xr.ini.rank_geom I m
  have geo : ∀ J ∈ ({I} : Finset (Ideal Ambient)), Active J ∧ ¬dual J := by simpa using g
  have sm : mass {I} 2 + 2 < p := by
    simpa [mass] using (Nat.add_le_add_right (fit 2) 2).trans_lt small
  have xy : sectionDegree I 1 ≤ sectionDegree I 2 := by
    simpa [mass] using _root_.Research6969.MixedSectionCredit.mass_le {I} (fun J h => (geo J h).1)
  by_cases bound : sectionDegree I 1 ≤ cross90
  case neg => exact large90 Xr m fit polar xy (Nat.lt_of_not_ge bound) hi
  have count := rank_one R.family hi {I} geo sm (atParent R I) (filter_subset ..)
    (fun _ h => ⟨I,mem_singleton_self _,(mem_filter.mp h).2⟩)
  simp only [exitFee,mass,sum_singleton] at count
  apply le_trans (count.trans (tangent_pay ok (x:=sectionDegree I 1) (y:=sectionDegree I 2) (le_min (fit 1) bound) (fit 2) xy))
  have h0 : 0 < sectionDegree I 0 := g.1.seed_size.1
  have u0 := ok.1.trans (Nat.le_mul_of_pos_right (W 0) h0)
  simp only [dot,Fin.sum_univ_four]
  omega

open Gate88
def nominal92 (prof : Profile) : Bool :=
  Nat.ble (prof.movingShape 0).B 733 && Nat.ble (prof.movingShape 0).J 161 && Nat.ble (prof.movingShape 0).U 22308
theorem nominal_ok92 {prof:Profile} (h:nominal92 prof=true) : BaseFit88 prof := by
  simp only [nominal92,Bool.and_eq_true,Nat.ble_eq] at h
  intro j
  fin_cases j
  · exact h.1.1
  · exact h.1.2
  · exact h.2
def gateCap (prof:Profile) (pre : Bool) (cap : Vec) := if pre then cap else if nominal92 prof then ![cap 0, min (cap 1) 83894, min (cap 2) 376445, cap 3] else ![cap 0, min (cap 1) 88526, min (cap 2) 376445, cap 3]
def parCap (prof:Profile) (pre : Bool) (idx:Fin 25) (cap : Vec) := if pre then least cap (thirdCap106 idx) else if nominal92 prof then ![min (cap 0) 2758,min (cap 1) 57174,min (cap 2) 232609,cap 3] else ![min (cap 0) 2688,min (cap 1) 62340,min (cap 2) 252810,cap 3]
def bonus (L : Ledger) (pre : Bool) (W : Vec) := if pre then add W L.agg else W


def clipped (i:ℕ) (v:Vec) : Vec := ![min (v 0) (lateN i),v 1,v 2,v 3]

def stage89 (prof : Profile) (idx:Fin 25) (i:ℕ) (cap W:Vec) (a h b n:ℕ) : Prop :=
  if hi : i < 23 then
    let j:Fin 25:=⟨i+1,by omega⟩
    Quotes115.Certified prof idx i (freeShape j) cap W a h ∧ Quotes115.Certified prof idx i (prof.helperShape (Koala6978.Band78A1.WideData.helperIdx j)) cap W b n
  else Quotes115.Certified prof idx i (cutShapeE prof i) cap W a h

def low132 (v:Vec) : Vec := ![min (v 0) 185,v 1,v 2,v 3]
def Tier88 (prof : Profile) (idx:Fin 25) (i:ℕ) (cap W:Vec) (a h b n:ℕ) : Prop :=
  if late prof i then (stage89 prof idx i (clipped i cap) W a h b n ∧
    Rated (lateBank i).shape cap W a h) ∨ (stage89 prof idx i (low132 cap) W a h b n ∧
    Rated step132.shape cap W a h)
  else stage89 prof idx i cap W a h b n

theorem stage89_pay (ctx:Context M F D) {I : Ideal Ambient} {cap W:Vec} {a h b n i:ℕ}
    (act:Active I) (hi:i<25) (lost:I∈Xr.ini.lost i) (fit:dom (sectionDegree I) cap)
    {idx:Fin 25} (win:Quotes115.Scene Xr I idx i)
    (rate:stage89 prof idx i cap W a h b n):
    (atParent R I).card ≤ dot W (sectionDegree I) := by
  unfold stage89 at rate
  split at rate
  next small =>
    let j:Fin 25:=⟨i+1,by omega⟩
    obtain ⟨C,c,pr,ze⟩:=Band78A1.C18.marked_cutter_early Xr.ini small lost
    rcases c with cf|ct
    · exact Quotes115.receive win rate.1 fit (Koala6978.Band78A1.WideData.free_ode_guard j).jb ⟨C,cf,pr,ze⟩
    · exact Quotes115.receive win rate.2 fit
        (Nat.le_of_mul_le_mul_left (R.valid.moving_ode_guard j).jb (Koala6978.Band78A1.WideData.copies_pos j)) ⟨C,ct,pr,ze⟩
  next =>
    exact Quotes115.receive win rate fit (cutShapeE_fit _ _)
      (marked_cutter_root Xr.ini ctx.noPole ctx.residues hi lost)

theorem tier88_pay (ctx:Context M F D) {I : Ideal Ambient} {cap W:Vec} {a h b n i:ℕ}
    (act:Active I) (hi:i<25) (lost:I∈Xr.ini.lost i) (fit:dom (sectionDegree I) cap)
    {idx:Fin 25} (win:Quotes115.Scene Xr I idx i)
    (rate:Tier88 prof idx i cap W a h b n) :
    (atParent R I).card ≤ dot W (sectionDegree I) := by
  unfold Tier88 at rate
  split at rate
  next he =>
    rcases rate with rate|rate
    · rcases Gate88.holds ctx Xr.ini he (mem_sdiff.mp lost).1 with bound|c
      · refine stage89_pay Xr ctx act hi lost ?_ win rate.1
        intro k
        fin_cases k
        · exact le_min (fit 0) bound
        · exact fit 1
        · exact fit 2
        · exact fit 3
      · refine rate_pay rate.2 ctx.hi act fit ?_ c
        change 332 ≤ 1500; decide
    · rcases Gate88.holds132 ctx Xr.ini he (mem_sdiff.mp lost).1 with bound|c
      · refine stage89_pay Xr ctx act hi lost ?_ win rate.1
        intro k
        fin_cases k
        · exact le_min (fit 0) bound
        · exact fit 1
        · exact fit 2
        · exact fit 3
      · refine rate_pay rate.2 ctx.hi act fit ?_ c
        change 618 ≤ 2760; decide
  · exact stage89_pay Xr ctx act hi lost fit win rate

def stage115Cap (idx src:Fin 25) : Vec := fun k=>pairCap (freeShape src) (freeShape idx) k / (reserve src+1)
def flags115 (idx:Fin 25) (cap W:Vec) : Prop :=
  (∃a h, Rated (freeShape idx) cap W a h) ∧
  (∃a h, Rated (freeShape 4) (least cap (stage115Cap idx idx)) W a h) ∧
  (∃a h, Rated (freeShape 14) (least cap (stage115Cap idx 4)) W a h) ∧
  (∃a h, Rated (freeShape 19) (least cap (stage115Cap idx 14)) W a h)

structure Permit (prof : Profile) (L : Ledger) (pre : Bool) (idx:Fin 25) (cap W : Vec) : Prop where
  base : BaseFitBig92 prof
  probe : pre = false → ∃ a h, Rated test88 cap W a h
  quick : pre = true → flags115 idx cap W
  polar : Valid90 prof (gateCap prof pre cap) W
  rank : ∃ z a h, Tangent (cut90 (gateCap prof pre cap)) W z a h
  small : (gateCap prof pre cap) 2 + 2 < p
  rescue : dom L.rc (add (bonus L pre W) (L.cum 24))
  final_only : dom L.rc (add W (L.cum 24))
  cuts : ∀ i < 25, ∃ a h b n, Tier88 prof idx i (least (parCap prof pre idx cap) (hist prof i))
    (add (bonus L pre W) (L.cum i)) a h b n

theorem permit_pay (ctx : Context M F D) {L : Ledger} {pre : Bool} {idx:Fin 25} {cap W : Vec}
    (valid : Permit prof L pre idx cap W) {I} (m : I ∈ rootSet Xr.ini)
    (fit : dom (sectionDegree I) cap) (staged : pre = true → Staged106 Xr I idx)
    (trace:idx≠0→Through (free R) Xr.factors idx I) :
    excess Xr L I ≤ dot W (sectionDegree I) := by
  have earlyHit : pre = true → touched Xr I := fun p=>⟨idx,(staged p).1,(staged p).2⟩
  apply Nat.sub_le_iff_le_add.mpr
  by_cases pay:pre=false ∧ Cut88 R I test88
  · by_cases hf:I∈Xr.ini.final
    · rw [due,if_pos hf]
      have cp := credit_pay Xr L I 24 (by decide) (mem_filter.mp hf).1
      apply le_trans (dom_dot valid.final_only _); rw [add_dot]; apply Nat.add_le_add_left
      exact cp.trans (Nat.le_add_left _ _)
    rw [due,if_neg hf]
    obtain ⟨a,h,rate⟩:=valid.probe pay.1
    exact (rate_pay rate ctx.hi (Xr.live m).1 fit (by decide) pay.2).trans (Nat.le_add_right ..)
  by_cases test : pre = true → Pre R I
  · have b : pre = true → I ∈ batch Xr :=
      fun p => mem_filter.mpr ⟨m,earlyHit p,test p⟩
    rcases mem_union.mp m with rank|parent
    · have nf : I ∉ Xr.ini.final := fun h =>
        disjoint_left.mp Xr.ini.disjoint rank (mem_filter.mp (mem_filter.mp h).1).1
      rw [due,if_neg nf]
      obtain ⟨z,a,h,ok⟩ := valid.rank
      apply le_trans _ (Nat.le_add_right _ _)
      apply rank_pay Xr rank ok valid.polar _ valid.small ctx.hi
      cases pre
      · by_cases basis : nominal92 prof=true
        · simp only [gateCap,basis,Bool.false_eq_true,if_false,if_true]
          obtain ⟨x,y⟩:=Gate88.rank_bound ctx (nominal_ok92 basis) (fun c=>pay ⟨rfl,c⟩)
            (Xr.live m).1 (Xr.live m).2 (Xr.ini.rank_geom I rank).2 (Xr.lift I m)
          intro k
          fin_cases k
          · exact fit 0
          · exact le_min (fit 1) x
          · exact le_min (fit 2) y
          · exact fit 3
        · simp only [gateCap,basis,Bool.false_eq_true,if_false,if_true]
          obtain ⟨x,y⟩:=GateBig92.rank_bound ctx valid.base (fun c=>pay ⟨rfl,c⟩)
            (Xr.live m).1 (Xr.live m).2 (Xr.ini.rank_geom I rank).2 (Xr.lift I m)
          intro k
          fin_cases k
          · exact fit 0
          · exact le_min (fit 1) x
          · exact le_min (fit 2) y
          · exact fit 3
      · exact fit
    have d : pre = true → I ∈ dualBatch Xr := fun p =>
      mem_filter.mpr ⟨b p,(Xr.ini.parent_geom _ parent).2.1⟩
    have price (n : ℕ) (hn : n < 25) (live : I ∈ Xr.ini.live n) :
        dot (add (bonus L pre W) (L.cum n)) (sectionDegree I) ≤ dot W (sectionDegree I) + credit Xr L I := by
      have cp := credit_pay Xr L I n hn live
      rw [add_dot,credit,← Nat.add_assoc]
      apply Nat.add_le_add _ cp
      cases pre
      · exact Nat.le_add_right _ _
      · rw [if_pos (d rfl)];exact (add_dot ..).le
    rcases Xr.ini.retained_or_lost parent with hf | ⟨i,hi,lost⟩
    · rw [due,if_pos hf]
      exact (dom_dot valid.rescue _).trans (price 24 (by decide) (mem_filter.mp hf).1)
    · have l := (mem_sdiff.mp lost).1
      by_cases hf : I ∈ Xr.ini.final
      · rw [due,if_pos hf]
        exact (dom_dot valid.rescue _).trans (price 24 (by decide) (mem_filter.mp hf).1)
      rw [due,if_neg hf]
      obtain ⟨a,h,b,n,rate⟩ := valid.cuts i hi
      apply le_trans _ (price i hi l)
      have tilt:Quotes115.Scene Xr I idx i :=
        ⟨ctx,m,(Xr.ini.parent_geom _ parent).2.1,trace,l,hi,fun ni =>
          GateBig92.dual132 ctx valid.base (fun c=>pay ⟨by
            cases pre
            · rfl
            · exact False.elim (ni (staged rfl).1),c⟩)
          (Xr.live m).1 (Xr.live m).2 (Xr.ini.parent_geom _ parent).2.1 (Xr.lift I m)⟩
      refine tier88_pay Xr ctx (Xr.ini.parent_geom _ parent).1 hi lost ?_ tilt rate
      apply lower _ (fun k => (length_le_mass l k).trans (hist_bound Xr i hi k))
      cases pre
      · by_cases basis : nominal92 prof=true
        · simp only [parCap,basis,Bool.false_eq_true,if_false,if_true]
          obtain ⟨x,y,z⟩:=Gate88.dual_bound ctx (nominal_ok92 basis) (fun c=>pay ⟨rfl,c⟩)
            (Xr.live m).1 (Xr.live m).2 (Xr.ini.parent_geom _ parent).2.1 (Xr.lift I m)
          intro k
          fin_cases k
          · exact le_min (fit 0) x
          · exact le_min (fit 1) y
          · exact le_min (fit 2) z
          · exact fit 3
        · simp only [parCap,basis,Bool.false_eq_true,if_false,if_true]
          obtain ⟨x,y,z⟩:=GateBig92.dual_bound ctx valid.base (fun c=>pay ⟨rfl,c⟩)
            (Xr.live m).1 (Xr.live m).2 (Xr.ini.parent_geom _ parent).2.1 (Xr.lift I m)
          intro k
          fin_cases k
          · exact le_min (fit 0) x
          · exact le_min (fit 1) y
          · exact le_min (fit 2) z
          · exact fit 3
      · exact lower fit (third106_bound Xr (staged rfl) m (test rfl) (Xr.ini.parent_geom _ parent).2.1)
  · push Not at test
    obtain ⟨yes,fail⟩ := test
    by_cases hf : I ∈ Xr.ini.final
    · -- The final component did not pass the optional test. Charge it only to the final layer.
      rw [due,if_pos hf]
      have cp := credit_pay Xr L I 24 (by decide) (mem_filter.mp hf).1
      apply le_trans (dom_dot valid.final_only _); rw [add_dot]; apply Nat.add_le_add_left
      exact cp.trans (Nat.le_add_left _ _)
    rw [due,if_neg hf]
    rcases mem_union.mp m with rank|parent
    · obtain ⟨z,a,h,ok⟩:=valid.rank
      apply le_trans _ (Nat.le_add_right _ _)
      apply rank_pay Xr rank ok valid.polar _ valid.small ctx.hi
      simpa only [gateCap,yes,ite_true] using fit
    have du:=(Xr.ini.parent_geom _ parent).2.1
    have act:=(Xr.live m).1
    obtain ⟨beginner,after,mini,full⟩:=valid.quick yes
    by_cases start:Native I (reserve idx+1) (free R idx)
    case neg =>
      obtain ⟨a,h,rate⟩:=beginner
      have cut:Cut88 R I (freeShape idx):=by
        by_contra nc
        exact start (Quotes115.native idx nc)
      exact (rate_pay rate ctx.hi act fit (free_ode_guard idx).jb cut).trans (Nat.le_add_right ..)
    have earlyIdx:=(staged yes).1
    have zero:Included (freeShape 0) (freeShape idx):=by
      simp only [early,List.mem_cons,List.not_mem_nil,or_false] at earlyIdx
      rcases earlyIdx with rfl|rfl|rfl <;> intro k <;> fin_cases k <;> decide +kernel
    have focus:=Quotes115.focused Xr m (staged yes).2 zero start
    by_cases ok : MiniPre R I
    · obtain ⟨a,h,rate⟩ := full
      have good:=Quotes115.coupon act du focus 14 (ok 14 (by decide))
      exact (rate_pay rate ctx.hi act (lower fit good) (by decide) (pre_cut fail)).trans (Nat.le_add_right ..)
    by_cases first:first106 R I
    · obtain ⟨a,h,rate⟩:=mini
      have good:=Quotes115.coupon act du focus 4 (first 4 (by decide))
      exact (rate_pay rate ctx.hi act (lower fit good) (by decide) (mini_cut ok)).trans (Nat.le_add_right ..)
    obtain ⟨a,h,rate⟩:=after
    have good:=Quotes115.coupon act du focus idx start
    exact (rate_pay rate ctx.hi act (lower fit good) (by decide) (firstCut106 first)).trans (Nat.le_add_right ..)

end
end Band78A1.Early80

