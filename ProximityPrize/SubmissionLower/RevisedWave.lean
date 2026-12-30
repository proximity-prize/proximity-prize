import ProximityPrize.SubmissionLower.QuinticSpectrum
import ProximityPrize.SubmissionLower.RevisedCeiling
import ProximityPrize.SubmissionLower.RevisedBoundary

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Iris71.Motion Finset
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry

/-- A strip uses a clock width directly, or a supporting plane. The clock is
    tested after the proposed exit time only. -/
structure Ray72 where
  x : ℕ
  g : ℕ
  y : ℕ
  v : ℕ
  «X» : ℕ
  U : ℕ
  m : ℕ
  k : ℕ
  α : ℕ
  β : ℕ
  u : ℕ

def Ray72.test (r : Ray72) (d : ℕ) (i : Bin) (a T z j cap : ℕ) : Bool :=
  if cap ≤ r.x then true else
    Tangent.boundaryLine d 1024 j 100000000 215000 i.gap (i.stop-215000) 170000 i.lo 200
      a T z r.x r.g r.y r.v r.«X» r.U r.m r.k r.α r.β r.u

def pass72 (r : ℕ → Ray72) (d M : ℕ) (i : Bin) (a T z : ℕ) («X» : ℕ → ℕ) : Bool :=
  decide (sumN 1024 (fun j => (r j).x) < 1024*M) &&
  allN 1024 (fun j => (r j).test d i a T z j (cell «X» j))

def Witnesses (r : Sequence72) (d M limit : ℕ) (i : Bin) («X» : ℕ → ℕ) : Prop :=
  ∀ j ≤ r.last, r.w j ≤ limit → ∃ f : ℕ → Ray72,
    pass72 f d M i (r.a j) (r.T j) (r.z (j+1)) «X» = true

variable {M G C k : ℕ} {E : ℚ} {D : Interval.Terms E} {L : Layers (value M)} {i j : Bin}
variable {F : Motion} {mode d limit : ℕ} {«X» : ℕ → ℕ} {cut : ℚ} {r : Sequence72} {cfg : DualRate}
variable {ι : Type} {I : Finset ι} {w t N' : ι → ℚ}

theorem Witnesses.ready
    (H : F.Timed cut mode L I w t N' (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo))
    (hD : d = if mode = 3 then 2 else 3)
    (hX : PayTable L 1024 100000000 «X»)
    (hi : i.check = true) (hC : cfg.Valid F 100000000 cut)
    (ok : r.checked i cfg = true) (cap : (∑ l ∈ I, w l) ≤ value limit)
    (paths : Witnesses r d M limit i «X») : r.toRows.Ready 100000000 215000 i.stop I w t := by
  have hs₀ : 0 < 100000000 := by decide
  apply Rows.ready hs₀ ok
  intro b hb hrate
  by_cases hh : r.w b ≤ limit
  · obtain ⟨f,hf⟩ := paths b hb hh
    simp only [pass72,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at hf
    have rate := DualRate.check.sound hs₀ hC hrate
    obtain ⟨hs,hδ,ht,hu⟩ := clock_range hi
    have hδ' : 0 < i.stop - 215000 := by
      by_contra! h
      rw [show i.stop - 215000 = 0 by omega] at hδ
      norm_num [value,rat] at hδ
    have hs' : 0 < i.gap := by
      by_contra! h
      rw [show i.gap = 0 by omega] at hs
      norm_num [value,rat] at hs
    intro J hJ hp hw
    by_contra! hz
    have hl : (1024:ℚ)*value M ≤ ∑ u ∈ range 1024, value (f u).x := by
      have main (u : ℕ) (hu' : u < 1024) :
          L.RelaxedWidth 1024 (strip 1024 u) (value (f u).x) := by
        have hit := hf.2 u hu'
        unfold Ray72.test at hit
        by_cases hu₀ : cell «X» u ≤ (f u).x
        · have v := hX.width.bound u hu'
          have he : value (cell «X» u) ≤ value (f u).x := (rat_le hs₀).mpr hu₀
          exact ⟨rat_nonneg _ _,v.2.imp (fun z => z.trans he) (fun z => Layers.Width.mono L z he)⟩
        rw [if_neg hu₀] at hit
        have hd : d=2 ∨ d=3 := by rw [hD];split <;> simp
        obtain ⟨hv,g,x,y,m,v,α,β,hg,hc,hface⟩ := Tangent.boundaryLine.sound hd (by decide) rfl
          hs' hδ' (Dual.val_le.mp (ht.trans hu)) (by decide) (by decide) le_rfl hit
        exact (H.width rate hJ hw hz.le (strip_nonneg _ _) hD hg hv hc hface).relax
      exact_mod_cast L.integrate_relaxed (by decide : 0<1024) main
    have hsum := rat_lt hs₀ hf.1
    rw [rat_sum] at hsum
    apply hsum.not_ge
    refine le_trans ?_ hl
    unfold value rat
    push_cast
    exact le_of_eq (by ring)
  intro J hJ _ hw
  have hu : (∑ l ∈ J, w l) ≤ ∑ l ∈ I, w l :=
    sum_le_sum_of_subset_of_nonneg hJ (fun l hl _ => H.nonneg l hl)
  exact (hh ((rat_le hs₀).mp (hw.trans (hu.trans cap)))).elim
end Iris71.Certificate.Corridor.Auction
end
section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Iris71.Motion Finset
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
variable {N : Net Ω (Fin 5)} {M G C k : ℕ} {E : ℚ} {D : Interval.Terms E} {L : Layers (value M)} {i j : Bin}
variable {pool : Finset (Ideal R)} {row : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {cost : ℕ → ℕ → Prop} {l : List Bin} {d : Docket}

theorem first_half (A : Ideal R) (axis : Bool) (he : 0 < E) (hp : Parent A axis) :
    (multiplier axis E * degreeG A) / 2 ≤ firstProjection.actual E axis A := by
  change multiplier axis E * degreeG A / 2 ≤
    multiplier axis E * (degreeG A / 2 + firstProjection.I A / (4*firstProjection.β))
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (mult_pos he _).le
  have hi : 0 ≤ firstProjection.I A := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good firstProjection.gu).cons jet_good) hp.size.le) (by norm_num)
  exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) firstProjection.β_pos).le)

theorem total_gh (cert : Limits M k D) (hi : i ∈ Settlement.lane k)
    (sv : WindowSurvey N G C E L) (src : FourSources D N C L i pool row)
    (reg : Register N C E i pool b row) :
    (∑ P ∈ pool, (row P).g) ≤ value 292000000000 ∧
    (∑ P ∈ pool, (row P).h) ≤ value 146000000000 := by
  have base := cert.bound hi src.B reg.stop
  constructor
  · have hg : ∀ P ∈ pool, (row P).g ≤ 2 * (row P).H := by
      intro P hp
      have h₀ : 0 ≤ (row P).H := src.B.nonneg P hp
      unfold Dual.Entry.g
      split
      · rename_i h
        by_cases he : P = ⊥
        · rw [(reg.idle P hp he).1] at h
          contradiction
        have hhalf := first_half P _ sv.scale.large (reg.parent P hp he)
        rw [reg.jet P hp he,reg.first P hp he]
        linarith only [hhalf]
      exact mul_nonneg (by norm_num) h₀
    apply le_trans (sum_le_sum hg)
    rw [← mul_sum]
    norm_num [value,rat]
    linarith only [base]
  have hh : ∀ P ∈ pool, (row P).h ≤ (row P).H := by
    intro P hp
    unfold Dual.Entry.h
    split
    · exact le_rfl
    exact src.B.nonneg P hp
  exact (sum_le_sum hh).trans (base.trans_eq (by norm_num [value,rat]))

def Docket.Complete (d : Docket) (k M : ℕ) (i : Bin) : Prop :=
  (Docket.needed k i 0 = true → Witnesses d.jet 2 M 292000000000 i (d.parcel.cap i)) ∧
  (Docket.needed k i 1 = true → Witnesses d.front 3 M 146000000000 i (d.parcel.cap i))

theorem Docket.Complete.receipt (h : d.Complete k M i) (ok : d.ok k M i D = true)
    (cert : Limits M k D) (hi : i ∈ Settlement.lane k)
    (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (src : FourSources D N C L i pool row) (reg : Register N C E i pool b row)
    (a : Lot) (ha : a ∈ (fees k i).lots) (hs : WindowRows.serves k i a.slot = false) :
    GridBound pool row a := by
  simp only [Docket.ok,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hc,hg⟩,hh⟩,hfees⟩ := ok
  have cap := total_gh cert hi sv src reg
  have paid := WindowRows.pay (p:=d.parcel) sv loc hc
  have good : a.affords (d.get a.slot).toRows = true := by
    have he := List.all_eq_true.mp hfees a ha
    simpa only [hs,Bool.false_eq_true,if_false] using he
  have need : Docket.needed k i a.slot = true := by
    unfold Docket.needed
    rw [hs,Bool.and_eq_true,List.any_eq_true]
    exact ⟨rfl,a,ha,by simp⟩
  refine ⟨(d.get a.slot).last,fun j => value ((d.get a.slot).w j),
    fun j => value ((d.get a.slot).z j),value 215000,value i.stop,?_,?_,Lot.cost good⟩
  · match he : a.slot with
    | 0 =>
      rw [he] at need
      rw [ite_eq_left need] at hg
      exact Witnesses.ready src.jet rfl paid loc.valid D.gv hg cap.1 (h.1 need)
    | 1 =>
      rw [he] at need
      rw [ite_eq_left need] at hh
      exact Witnesses.ready src.plane rfl paid loc.valid D.hv hh cap.2 (h.2 need)
    | s+2 =>
      rw [he] at hs
      contradiction
  refine ⟨?_,reg.time,reg.stop⟩
  match a.slot with
  | 0 => exact src.jet.nonneg
  | 1 => exact src.plane.nonneg
  | 2 => exact src.B.nonneg
  | _+3 => exact src.J.nonneg
end Iris71.Certificate.Corridor.Auction
end
