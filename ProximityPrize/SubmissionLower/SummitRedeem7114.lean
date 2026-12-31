import ProximityPrize.SubmissionLower.SummitSchedule7114
import ProximityPrize.SubmissionLower.RibbonParents
import ProximityPrize.SubmissionLower.SummitCeiling7114
import ProximityPrize.SubmissionLower.SummitLedger7114
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Geo Iris71.Motion Finset Iris71.Certificate.Data Interval
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
open Ribbon.Store (Cards)
variable {G C k : ℕ} {E : ℚ} {L : Layers (value 11372577)} {i j : Bin}
variable {F : MotionB} {mode d factor : ℕ} {rt pt : ℕ → ℕ} {cut : ℚ} {cfg : DualRateB}
variable {ι : Type} {I : Finset ι} {w t N' u : ι → ℚ} {m : ManifestB} {a : Times} {c : Cards} {p : Sheet}
variable {W z h : ℕ}
theorem expandedPeak {N : Net Ω (Fin 5)} {cost : ℕ → ℕ → Prop} {l : List Bin}
    (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (hc : m.clock i = true) : PayTable L 8192 100000000 (maxClock i m.widths) := by
  have hq : ClockPressure L (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo) :=
    fun a ha hr hz => EitherPane.row loc.lower sv.left sv.right a ha hr hz
  obtain ⟨hs,hδ,hδs⟩ := span_limits loc.valid
  unfold ManifestB.clock at hc
  unfold maxClock
  by_cases hlo : i.lo = 0
  · rw [ite_eq_left hlo] at hc ⊢
    have ha : 11372577 ≤ 100000000 := by decide
    apply PayTable.free (by decide) (by decide)
    exact (Dual.val_le.mpr ha).trans (by norm_num [Dual.val,Dual.unit,rat])
  simp only [hlo,if_false] at hc ⊢
  apply Ribbon.Store.stretch_table
  · exact clockTable.mono hc
  intro a ha
  have e := clockTable.sound fourthRoots twoThirdsValid hs hδ hδs
    (by decide) (by decide) hc ha
  have w := hq.width (rat_nonneg _ _) (rat_pos (by decide) hs)
    (rat_pos (by decide) hδ) ((rat_le (by decide)).mpr hδs) (rat_pos (by decide) (by decide))
    (rat_pos (by decide) (Nat.pos_of_ne_zero hlo)) le_rfl (strip_nonneg _ _) e
  rw [add_sub_cancel] at w
  exact w

theorem reduce_coarse {s v : ℚ} (hc : CoarseSource L (value 215000) s v I u t)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ u x) :
    CoarseSource L (value 215000) s v I w t := by
  refine ⟨hn,hc.start,hc.gap,?_⟩
  intro J sub pos i hi hr ht
  obtain ⟨q,hq⟩ := hc.layer J sub (pos.trans_le (sum_le_sum fun x hx => hu x (sub hx))) i hi hr ht
  refine ⟨q,le_trans ?_ hq⟩
  unfold parentDebit
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hu x (sub hx))
    (mul_nonneg (le_max_left ..) (le_max_left ..))

theorem scaled_limit (hf : 0 < factor) (ha : factor*h ≤ W)
    (mc : AtMass I (fun x => w x/factor) t (value h) (value z)) :
    AtMass I w t (value W) (value z) := by
  intro J sub hp hw
  have hf' : 0 < (factor:ℚ) := by exact_mod_cast hf
  have ht : 0 < ∑ x ∈ J,w x/factor := by rw [← sum_div]; exact div_pos hp hf'
  have hv : value h ≤ ∑ x ∈ J,w x/factor := by
    rw [← sum_div,le_div_iff₀ hf']
    apply le_trans _ hw
    convert (Dual.val_le.mpr ha) using 1 <;> try rfl
    unfold value Dual.val Dual.unit rat
    push_cast
    ring
  have goal := mc J sub ht hv
  have eq : mean J (fun x => w x/factor) t = mean J w t := by
    unfold mean
    simp only [div_mul_eq_mul_div,←sum_div]
    field_simp
  rwa [eq] at goal

def OuterSource (L : Layers (value 11372577)) (i : Bin) (I : Finset ι) (w t : ι → ℚ) :=
  CoarseSource L (value 215000) (value i.gap) ((15058/1000)*Dual.V) I w t

theorem StampedB.boundary (ok : StampedB m i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSource L i I w t) (hs : m.outer.has z W 1 h = true) :
    AtMass I w t (value W) (value z) := by
  obtain ⟨hl,hz,hw⟩ := of_decide_eq_true hs
  rw [one_mul] at hw
  unfold OuterSource at hc
  rw [←billPeak.hc.heavy,←billPeak.hc.volume] at hc
  have pay := Ribbon.Store.payOuter (F:=mgPeak) hc Ribbon.Store.average hx okgPeak
    (Supply.check_sound ok.outer hl)
  exact pay.mono (Dual.val_le.mpr hw) (Dual.val_le.mpr hz)

theorem StampedB.wide (ok : StampedB m i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSource L i I u t) (hf : 0 < factor)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ factor*u x)
    (hs : m.outer.has z W factor h = true) :
    AtMass I w t (value W) (value z) := by
  obtain ⟨hl,hz,hw⟩ := of_decide_eq_true hs
  have hf' : 0 < (factor:ℚ) := by exact_mod_cast hf
  apply scaled_limit hf hw
  refine ok.boundary hx (reduce_coarse hc (fun x tx => div_nonneg (hn x tx) hf'.le)
    (fun x tx => (div_le_iff₀ hf').mpr (by rw [mul_comm]; exact hu x tx))) (h:=h) ?_
  exact decide_eq_true ⟨hl,hz,by simp⟩

def ChargesB (c : Cards) (d : DualRateB) (I : Finset ι) (w t : ι → ℚ) :=
  ∀ {z W h}, c.supportsB d z W h = true → AtMass I w t (value W) (value z)

theorem issuedB (H : F.TimedB cut mode L I w t N' (value 215000) (value i.gap)
    (value (i.stop-215000)) (value 170000) (rat 200 i.lo))
    (hd : d = if mode = 3 then 2 else 3)
    (hR : Roots 8192 100000000 (d+1) rt pt)
    (hX : PayTable L 8192 100000000 (maxClock i m.widths))
    (hi : i.check = true) (hC : cfg.Valid F 100000000 cut)
    (audit : c.okB (config i d) 11372577 rt pt (maxClock i m.widths) = true) :
    ChargesB c cfg I w t := by
  obtain ⟨hs,hδ,hδs⟩ := span_limits hi
  intro z W h hit
  exact Ribbon.Store.payB (m:=config i d) H hd hs hδ hδs hR hX hC audit hit

theorem StampedB.ranges (ok : StampedB m i p)
    (hx : PayTable L 8192 100000000 (maxClock i m.widths))
    (hc : OuterSource L i I u t) (hf : 0 < factor)
    (hn : ∀ x ∈ I, 0 ≤ w x) (hu : ∀ x ∈ I, w x ≤ factor*u x)
    (cap : (∑ x ∈ I,u x) ≤ 1460)
    (made : ChargesB c cfg I w t) (go : a.goalB i m.outer factor c cfg = true) :
    a.ranges.Ready 100000000 215000 i.stop I w t := by
  apply Rows.ready (by decide) go
  intro j hj hg
  dsimp only at hg
  split at hg
  · rename_i big
    intro J sub _ hw
    have ub : (∑ x ∈ J,w x) ≤ factor*1460 := by
      apply le_trans (sum_le_sum fun x tx => hu x (sub tx))
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg sub (fun x tx _ => hc.nonneg x tx)).trans cap)
        (Nat.cast_nonneg _)
    have lt := rat_lt (by decide : 0 < 100000000) big
    have eq : rat 100000000 (factor*146000000000) = (factor:ℚ)*1460 := by
      norm_num [rat]; ring
    exact (lt.not_ge ((hw.trans ub).trans eq.ge)).elim
  split at hg
  · exact ok.wide hx hc hf hn hu hg
  exact made hg
end Iris71.Certificate.Corridor.Auction.Peak
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Geo Iris71.Motion Finset Iris71.Certificate.Data Interval
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
open Ribbon.Store (Cards)
variable {G C : ℕ} {L : Layers (value 11372577)} {i j : Bin} {N : Net Ω (Fin 5)}
variable {pool : Finset (Ideal R)} {r : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {m : ManifestB} {p : Sheet} {z : Ideal R → ℚ}

def FifthB (L : Layers (value 11372577)) (i : Bin) (pool : Finset (Ideal R))
    (r : Ideal R → Dual.Entry) (z : Ideal R → ℚ) :=
  mZPeakB.TimedB (baseProjection.cutoff mZPeakB.toMotion) 3 L pool z
    (fun P => (r P).t) (fun P => (r P).N)
    (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)

theorem StampedB.receipt (ok : StampedB m i p)
    (s : Selection N G C (15058/1000) L 5135242 (bp0::peakLane) i j)
    (src : FourSourcesB billPeakB N C L i pool r) (reg : Register N C (15058/1000) i pool b r)
    (fifth : FifthB L i pool r z) (hz : ∀ P ∈ pool, z P ≤ 2*(r P).H)
    (a : Lot) (ha : a ∈ p.rate.lots) :
    GridBound pool (fun P => row (r P) (z P) a.slot) a := by
  have sv := s.survey
  have hx := expandedPeak sv s.located ok.clock
  have base := peak_limits.bound s.located.row src.B reg.stop
  have capJ := peak_limits.bound s.located.row src.J reg.stop
  have hg : ∀ P ∈ pool, (r P).g ≤ 2 * (r P).H := by
      intro P hp
      have h₀ : 0 ≤ (r P).H := src.B.nonneg P hp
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
  have hh : ∀ P ∈ pool, (r P).h ≤ (r P).H := by
    intro P hp
    unfold Dual.Entry.h
    split
    · exact le_rfl
    exact src.B.nonneg P hp

  have cg : ChargesB m.g_cards dgPeakB pool (fun P => (r P).g) (fun P => (r P).t) :=
    issuedB src.jet rfl Ribbon.Store.cubic hx s.located.valid billPeakB.gv ok.baseCards
  have ch : ChargesB m.h.cards dhPeakB pool (fun P => (r P).h) (fun P => (r P).t) :=
    issuedB src.plane rfl Ribbon.Store.quartic hx s.located.valid billPeakB.hv
      (Bool.and_eq_true_iff.mp ok.front).1
  have cz : ChargesB m.z dZPeakB pool z (fun P => (r P).t) :=
    issuedB fifth rfl Ribbon.Store.cubic hx s.located.valid okZPeakB ok.fifth
  have rg := ok.ranges hx src.B (by decide : 0 < 2) src.jet.nonneg
    (by simpa only [Nat.cast_ofNat] using hg) base cg ok.g
  have rh := ok.ranges hx src.B (by decide : 0 < 1) src.plane.nonneg
    (by simpa only [Nat.cast_one,one_mul] using hh) base ch ok.h
  have rz := ok.ranges hx src.B (by decide : 0 < 2) fifth.nonneg
    (by simpa only [Nat.cast_ofNat] using hz) base cz ok.z
  have rb := ok.ranges hx src.B (by decide : 0 < 1) src.B.nonneg
    (by simp) base (c:=[]) (cfg:=dgPeakB) (by intro _ _ _ h; simp [Ribbon.Store.Cards.supportsB] at h) ok.side
  have rj := ok.ranges hx src.J (by decide : 0 < 1) src.J.nonneg
    (by simp) capJ (c:=[]) (cfg:=dgPeakB) (by intro _ _ _ h; simp [Ribbon.Store.Cards.supportsB] at h) ok.side
  obtain ⟨hs,good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.fees a ha)
  have lim : a.slot ≤ 4 := of_decide_eq_true hs
  let u := (m.choose a.slot).ranges
  refine ⟨u.last,fun j => value (u.w j), fun j => value (u.z j),
    value 215000,value i.stop,?_,⟨?_,reg.time,reg.stop⟩,Lot.cost good⟩
  · unfold u
    match he : a.slot with
    | 0 => exact rg
    | 1 => exact rh
    | 2 => exact rb
    | 3 => exact rj
    | 4 => exact rz
    | _+5 => omega
  match he : a.slot with
  | 0 => exact src.jet.nonneg
  | 1 => exact src.plane.nonneg
  | 2 => exact src.B.nonneg
  | 3 => exact src.J.nonneg
  | 4 => exact fifth.nonneg
  | _+5 => omega
end Iris71.Certificate.Corridor.Auction.Peak
end
end
