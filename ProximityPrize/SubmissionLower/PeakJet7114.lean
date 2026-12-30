import ProximityPrize.SubmissionLower.QuinticKinetics
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
def mgPeak : Motion :=
  ⟨3,(15480/1000),(179983597752/1332089297027),(95307986/24914673),(69653652330024/33302232425675),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1061/1000)⟩
def dgPeak : DualRate := ⟨1000000000000000000000,3825375753476676173915,2091561053316148558141,2236005877440191966852,24554984,9709959878970549,22587668,5981749139843208,1069060773480662983426,190141913937831687104,387494359063028600089,1061⟩
theorem okgPeak : dgPeak.Valid mgPeak 100000000 (1002473/866200) := by
  constructor <;> norm_num [dgPeak,mgPeak,rat]

def mhPeak : Motion :=
  ⟨4,(15480/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(92871536440032/33302232425675),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dhPeak : DualRate := ⟨1000000000000000000000,2948533260194212332748,2091561053316148558141,2236005877440191966852,31857209,7484268606103768,30116891,4486311854882406,1069060773480662983426,253522551917108916139,909411037038277609301,1000⟩
theorem okhPeak : dhPeak.Valid mhPeak 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dhPeak,mhPeak,rat]

def billPeak : Terms (15480/1000) where
  g := mgPeak
  h := mhPeak
  gl := dgPeak
  hl := dhPeak
  gc := by constructor <;> norm_num [mgPeak,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mhPeak,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mgPeak]
  hm := by norm_num [Projection.lens,mhPeak]
  limits := rfl
  amount := rfl
  gv := by
    convert okgPeak using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mgPeak]
  hv := by
    convert okhPeak using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mhPeak]

end Iris71.Certificate.Interval
end
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Finset Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Geo
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

def peakRates : DualRate := Iris71.Certificate.Interval.dgPeak

structure PeakRecord where
  A : ℕ
  T : ℕ
  witnesses : ℕ → Witness

def PeakRecord.checked (o : PeakRecord) (r : Range) (M W z : ℕ) (root : ℕ → ℕ) : Bool :=
  peakRates.check S W o.A o.T &&
  decide (sumN r.n (fun i => (o.witnesses i).x) < r.n*M) &&
  allN r.n (fun i => (o.witnesses i).test r z o.A o.T (root i) i)

variable {M G C : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {E s d Q z : ℚ} {F : Motion} {ι : Type} {I : Finset ι} {w t v : ι → ℚ}
variable {r : Range} {root : ℕ → ℕ} {o : PeakRecord} {W y : ℕ}

structure PeakSource (N : Net Ω (Fin 5)) (C : ℕ) {M : ℕ} (L : Layers (value M))
    (I : Finset ι) (w t v : ι → ℚ) (s d Q z : ℚ) (F : Motion) : Prop where
  origin : baseProjection.TightSource N C F L I w t v
  lower : EitherPane N C L (value 215000) s d (value 170000) Q
  tag : TagShadow N C z (304/100)
  rate : peakRates.Valid F S (baseProjection.cutoff F)

theorem PeakRecord.bound (sv : WindowSurvey N G C E L) (h : Valid r s d Q z)
    (src : PeakSource N C L I w t v s d Q z F) (hZ : rankTest r.n S root = true)
    (hk : o.checked r M W y root = true) : AtMass I w t (value W) (value y) := by
  intro J hJ hp hW
  by_contra! hy
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at hk
  obtain ⟨⟨hs,hc⟩,hd⟩ := hk
  have hs₀ : 0 < S := by decide
  have hr := DualRate.check.sound hs₀ src.rate hs
  have together := sv.tightBase src.lower src.origin
  have hw := fun i hi => together.nonneg i (hJ hi)
  have hprice := fun i hi => together.price i (hJ hi)
  have bound (j : ℕ) (hj : j < r.n) :
      L.Width (strip r.n j) (value (o.witnesses j).x) := by
    refine ⟨rat_nonneg _ _,?_⟩
    intro i hi hh
    have hR := (strip_nonneg _ _).trans_lt hh
    obtain ⟨P,U,hP,ha,hf⟩ := together.layer J hJ hp i hi hR
    obtain ⟨D,V,hD,hb,hg⟩ := sv.tightTag src.tag src.origin hJ hp hi hR
    refine Witness.sound h hZ hj hh hP ha ?_ hD hb ?_ (hd j hj)
    · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hf.moving hr hw hW hprice)
    · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hg.moving hr hw hW hprice)
  have hl := L.integrate h.count bound
  have hl' := rat_lt hs₀ hc
  rw [rat_sum] at hl'
  apply hl'.not_ge
  refine le_trans ?_ hl
  unfold value rat S
  push_cast
  exact le_of_eq (by ring)
end Iris71.Certificate.Corridor.ExtraJet
end
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Finset Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Geo
open Auction
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

structure PeakComplete (r : Range) (M : ℕ) (root : ℕ → ℕ) (J : Rows) : Prop where
  rank : rankTest r.n S root = true
  ends : J.z 0 ≤ 215000 ∧ r.top < J.z (J.last+1)
  lines : Every (fun j => ∃ o : PeakRecord, o.checked r M (J.w j) (J.z (j+1)) root = true) (J.last+1)

variable {M G C : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {E s d Q z : ℚ} {F : Motion} {ι : Type} {I : Finset ι} {w t v : ι → ℚ}
variable {r : Range} {root : ℕ → ℕ} {J : Rows} {U B : ℕ}

theorem PeakComplete.ready (hc : PeakComplete r M root J) (sv : WindowSurvey N G C E L)
    (h : Valid r s d Q z) (src : PeakSource N C L I w t v s d Q z F) :
    J.Ready S 215000 r.top I w t := by
  refine ⟨Dual.val_le.mpr hc.ends.1,rat_lt (by decide : 0 < S) hc.ends.2,?_⟩
  intro j hj
  obtain ⟨o,ho⟩ := hc.lines.get j (Nat.lt_succ_of_le hj)
  exact PeakRecord.bound sv h src hc.rank ho

theorem PeakComplete.moment (hc : PeakComplete r M root J) (sv : WindowSurvey N G C E L)
    (h : Valid r s d Q z) (src : PeakSource N C L I w t v s d Q z F)
    (hm : Mass I w t (value 215000) (value r.top)) (hB : pulse J U B = true) :
    (∑ a ∈ I, w a * max 0 (value U - t a)) ≤ Auction.budget B := by
  have hb : 0 ≤ Auction.budget B := by unfold Auction.budget; positivity
  apply Grid.moment (hc.ready sv h src) hm hb
  intro j hj
  have hx : J.w j * (U-J.z j) ≤ B :=
    of_decide_eq_true (allN_eq.mp hB j (Nat.lt_succ_of_le hj))
  change value (J.w j) * max 0 (value U - value (J.z j)) ≤ Auction.budget B
  unfold value
  rcases le_total U (J.z j) with hle|hle
  · rw [max_eq_left (sub_nonpos.mpr ((rat_le (by decide : 0 < 100000000)).mpr hle)),mul_zero]
    exact hb
  · rw [max_eq_right (sub_nonneg.mpr ((rat_le (by decide : 0 < 100000000)).mpr hle)), ← rat_sub hle]
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hx
    unfold rat Auction.budget
    push_cast at hc' ⊢
    linarith only [hc']

end Iris71.Certificate.Corridor.ExtraJet
end
