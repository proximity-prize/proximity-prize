import ProximityPrize.SubmissionLower.CornerEcho7117
import ProximityPrize.SubmissionLower.CornerFence16
import ProximityPrize.SubmissionLower.CornerReceipt7117
import ProximityPrize.SubmissionLower.CornerExit7117
import ProximityPrize.SubmissionLower.CornerLines16
import ProximityPrize.SubmissionLower.PeakSupport7114
import ProximityPrize.SubmissionLower.PeakLegacy7114
import ProximityPrize.SubmissionLower.MassThree
import ProximityPrize.SubmissionLower.LinearLots7117
import ProximityPrize.SubmissionLower.TierMeter7117

set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Sheets
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ E r : ℚ} {g : Decoders} {w : K} {t Γ : Finset K}

variable {ls : List Bin}
theorem cornerSurfacePay (s : Selection N G C E L f ls i j) (c : Children N C i j)
    (hj : J ∈ c.nodes) (hd : c.dim J = 1) (hm : i.hi ≤ 9000)
    (hM : 5411000 ≤ M) {e : Dual.Entry} (hr : OpenAt e r) (hh : c.hours J = e.t-value 215000)
    (pk : Packet72 g w t h) (tune : Tuning72 p.sheet.law.phase h)
    (hf : Frame p.sheet.law.phase E) (hg : Γ ⊆ t) (hon : On g w J Γ) :
    p.sheet.law.phase.cart r * max 0 (((Γ.card:ℚ)-surfaceLoss J)/Lines.scale)
      ≤ firstProjection.payment E (value 170000) (c.hours J) J (c.dim J) := by
  have q := c.valid J hj
  rw [hd] at q
  have hp : Surface J := (q.resolve_left (by simp)).2
  have hcart := cornerCartesian s c hj hd hp hm hM hr.1 hh pk tune hf hg hon
  have hbound := hcart.bound hf hr
  unfold Card.q at hbound
  rw [hd,hh]
  change _ ≤ (e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/norm E)
  rw [← mul_div_assoc]
  exact hbound
end Iris71.Certificate.Corridor.Auction.Sheets
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (degreeOf)
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}

/-- The admissible plane widths leave a gap above the full threshold. -/
theorem PlaneLaw.full_margin17 (q : PlaneLaw P F d) (ha : topRate ≤ intrinsic F) (hx6 : planeY F = 1 → planeX F ≠ 6) :
    (1052:ℚ)/1000 * topRate ≤ intrinsic F := by
  rw [q.intrinsic_eq,topRate,Dual.V] at ha ⊢
  have hx : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast q.xy
  by_cases hy : 2 ≤ planeY F
  · have hu : (2:ℚ) ≤ planeY F := by exact_mod_cast hy
    linarith only [hu,hx]
  rcases (show planeY F = 0 ∨ planeY F = 1 by omega) with he | he
  · rw [he,Nat.cast_zero] at ha ⊢
    by_cases hn : planeX F ≤ 10
    · have hv : (planeX F:ℚ) ≤ 10 := by exact_mod_cast hn
      linarith only [ha,hv]
    have hv : (11:ℚ) ≤ planeX F := by exact_mod_cast (show 11 ≤ planeX F by omega)
    linarith only [hv]
  rw [he,Nat.cast_one] at ha ⊢
  by_cases hn : planeX F ≤ 5
  · have hv : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hn
    linarith only [ha,hv]
  have hv : (7:ℚ) ≤ planeX F := by exact_mod_cast (show 7 ≤ planeX F by have := hx6 he; omega)
  linarith only [hv]

def EscapeThin (P : Ideal R) :=
  ∃ F : R, F ∈ P ∧ degreeOf 2 F = 0 ∧ F ≠ 0 ∧ firstProjection.lens.magnitude F < 16/5 ∧ degreeOf 4 F = 0
theorem EscapeThin.out (h : EscapeThin P) : PlaneEscape P := by
  obtain ⟨F,a,b,c,d,_⟩ := h
  exact ⟨F,a,b,c,d⟩
theorem nonescape {F : R} (p : PlaneLaw P F d) (hb : 1 ≤ planeB F) : ¬ EscapeThin P := by
  rintro ⟨f,hp,h₂,hf,_,h₄⟩
  obtain ⟨g,rfl⟩ := (p.test f h₂).mp hp
  rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)] at h₄
  unfold planeB at hb
  omega

theorem full_magnitude17 (safe : ¬ EscapeThin P) (h : Classified .full P) (hf : F ≠ 0)
    (hmem : F ∈ P) (h₂ : degreeOf 2 F = 0) :
    (1052:ℚ)/1000 * halfTop ≤ firstProjection.lens.magnitude F := by
  rcases h with he|⟨f,d,q,hq⟩
  · contradiction
  have h₀ := q.full_margin17 hq
  by_cases sp : planeY f = 1 ∧ planeX f = 6
  · obtain ⟨hy,hx⟩ := sp
    have hd := (q.test F h₂).mp hmem
    have hl := intrinsic_dvd hd hf
    have he := q.intrinsic_eq
    rw [hx,hy,Dual.V] at he
    have hp : 1 ≤ degreeOf 4 F := by
      by_contra! hc
      have hz : degreeOf 4 F = 0 := by omega
      have hy' : degreeOf 4 f = 0 := by
        obtain ⟨g,rfl⟩ := hd
        rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)] at hz
        omega
      apply safe
      refine ⟨f,q.mem,q.free,q.prime.ne_zero,?_,hy'⟩
      change 3/4 * intrinsic f + (wt (seedF slots 1) f:ℚ)*88024/(4*((276799:ℕ)+1:ℚ)) < 16/5
      rw [seed_wt]
      rw [show seedSlot slots 1 = 4 from rfl]
      norm_num [hy',he]
    change 1052/1000 * halfTop ≤ 3/4 * intrinsic F + (wt (seedF slots 1) F:ℚ)*88024/(4*((276799:ℕ)+1:ℚ))
    rw [seed_wt,halfTop, show seedSlot slots 1 = 4 from rfl]
    have hb : (1:ℚ) ≤ degreeOf 4 F := by exact_mod_cast hp
    push_cast at he ⊢
    linarith only [hl,he,hb]
  specialize h₀ (fun hy hx => sp ⟨hy,hx⟩)
  have hl := h₀.trans (intrinsic_dvd ((q.test F h₂).mp hmem) hf)
  have hh := firstProjection.lens.rel F
  change 3/4 * intrinsic F ≤ _ at hh
  have hc : halfTop = 3/4 * topRate := by norm_num [halfTop,topRate]
  rw [hc]
  linarith only [hl,hh]
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable {N : Net Ω (Fin 5)} {C h : ℕ} {g : Decoders} {w : K}
variable {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin} {F : R} {Q : Motion}

private theorem linear_shape16 (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1052/1000)
    (h₂ : degreeOf 2 F ≠ 0) (hs : firstProjection.lens.magnitude F / Q.Y < Q.gain) :
    wt (jetF slots) F ≤ 1 ∧ wt (idxF slots) F = 2 ∧ wt (seedF slots 1) F ≤ 1 := by
  have h := (div_lt_iff₀ Q.degree).mp (hs.trans_le hg)
  rw [hy] at h
  change 3/4 * intrinsic F +
    (wt (seedF slots 1) F:ℚ)*88024/(4*((276799:ℕ)+1:ℚ)) < 1052/1000 * halfTop at h
  norm_num [halfTop] at h
  have ht := (mul_le_mul_of_nonneg_left
    (show (1:ℚ) ≤ degreeOf 2 F by exact_mod_cast Nat.pos_of_ne_zero h₂)
    (show (0:ℚ) ≤ topRate by norm_num [topRate])).trans (high_factor F)
  unfold topRate at ht
  have hb : (0:ℚ) ≤ wt (seedF slots 1) F := Nat.cast_nonneg _
  have hx := Lens.linear_jet h₂ (show intrinsic F < 109/100 * topRate by
    unfold topRate
    linarith only [hb,h])
  refine ⟨hx, le_antisymm ?_ ?_, ?_⟩
  · apply Finset.sup_le
    intro d hd
    have hu := (Finset.le_sup (f:=jetF slots) hd).trans hx
    change d 0 + d 1 + d 2 ≤ 1 at hu
    change d 1 + 2*d 2 ≤ 2
    omega
  · have ha := Nat.pos_of_ne_zero h₂
    obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup F.support
      (show F.support.Nonempty from by
        by_contra hz
        rw [Finset.not_nonempty_iff_eq_empty] at hz
        simp [MvPolynomial.degreeOf_eq_sup,hz] at h₂) (fun d => d 2)
    rw [MvPolynomial.degreeOf_eq_sup,he] at ha
    refine le_trans ?_ (Finset.le_sup (f:=idxF slots) hd)
    change 2 ≤ d 1 + 2*d 2
    omega
  · by_contra! hc
    have hf : (2:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast Nat.succ_le_of_lt hc
    linarith only [ht,hf,h]

private theorem linear_size16 (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hm : ¬ Fixed F) (hf : SmallFactor F)
    (hx : wt (jetF slots) F ≤ 1) (hy : wt (idxF slots) F = 2)
    (hb : wt (seedF slots 1) F ≤ 1) (hsub : Δ ⊆ Γ)
    (hz : ∀ z ∈ Δ, MvPolynomial.aeval (point g w z) F = 0) :
    Δ.card ≤ 1002000000000000 := by
  obtain ⟨r,U,V,F₀,a,hc,hw,hd⟩ := p
  have ha := ((box_mem slots).mp hf).2.2 0
  change wt (seedF slots 0) F ≤ 3611999 at ha
  have he : 0 < wt (seedF slots 0) F + 2130706433 * wt (seedF slots 1) F := by
    rw [seed_wt,seed_wt]
    change 0 < degreeOf 3 F + 2130706433*degreeOf 4 F
    unfold Iris71.Geo.Fixed at hm
    omega
  have hg : ∀ z ∈ Δ, (g z).natDegree ≤ 132300 := by
    intro z h
    have := hc.degree z (hsub h)
    omega
  have hs := Iris71.Geo.linear_card Δ r g w F (wt (seedF slots 0) F)
    (wt (seedF slots 1) F) le_rfl le_rfl (by omega) he hx hy hz
    (hc.inj.mono (show (Δ : Set K) ⊆ Γ from fun _ h => hsub h))
    hg (fun z h => by have := hw z (hsub h); omega)
  omega

theorem Regular.linear_rebate16 (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1052/1000)
    (he : 14500/1000 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    (U : Finset (Ideal R)) (hU : U ⊆ sponsors N C i Δ cut)
    (cost : ∀ P ∈ U, 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N) :
    ∀ F : R, Prime F → ¬Fixed F → SmallFactor F → degreeOf 2 F ≠ 0 →
      Q.Y ≤ firstProjection.lens.magnitude F →
      firstProjection.lens.magnitude F / Q.Y < Q.gain →
      firstProjection.lens.magnitude F / Q.Y < firstProjection.lens.cutoff Q →
      ∀ I ⊆ U, (∀ P ∈ I, F ∈ id P ∧ weights P ≠ 0) →
      (∑ P ∈ I, weights P) ≤ 2 * Q.E * Q.V * Q.Y ^ 2 := by
  intro F _ hm hf h₂ _ hq _ I hI hi
  obtain ⟨hx,ho,ht⟩ := linear_shape16 hy hg h₂ hq
  let map₀ := home N C i cut
  let B := I.biUnion (fiber Δ map₀)
  have hb : B ⊆ Γ := by
    intro x hx
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    exact q.sub (fiber_mem.mp he).1
  have hz : ∀ x ∈ B, MvPolynomial.aeval (point g w x) F = 0 := by
    intro x hx
    obtain ⟨P,hP,he⟩ := mem_biUnion.mp hx
    exact q.sponsors_on (P:=P) x he F (hi P hP).1
  have hsize := linear_size16 p hu hm hf hx ho ht hb hz
  have size : (∑ P ∈ I, (registerRow N C i E Δ cut pick P).N) ≤ (B.card:ℚ)/Settlement.scale := by
    unfold B map₀
    rw [card_biUnion (fiber_disjoint _ _ _),Nat.cast_sum,Finset.sum_div]
    exact sum_le_sum fun _ _ => netSamples_le _ _
  have lower : (303/10000:ℚ)*(∑ P ∈ I, weights P) ≤ (B.card:ℚ)/Settlement.scale := by
    rw [Finset.mul_sum]
    exact le_trans (sum_le_sum fun P hp => cost P (hI hp)) size
  have upper : (B.card:ℚ) ≤ 1002000000000000 := by exact_mod_cast hsize
  rw [hv,hy]
  unfold Dual.V halfTop
  unfold Settlement.scale at lower
  linarith only [he,lower,upper]

theorem Regular.full_rebate16 (q : Regular N C i j g w Γ Δ cut)
    (p : Agreement g w Γ h) (hu : h ≤ 1229)
    (hy : Q.Y = halfTop) (hg : Q.gain ≤ 1052/1000)
    (he : 14500/1000 ≤ Q.E) (hv : Q.V = Dual.V)
    (E : ℚ) (pick : Ideal R → Dual.Family) (weights : Ideal R → ℚ)
    {P : Ideal R} (hp : P ∈ sponsors N C i Δ cut)
    (cost : 303/10000 * weights P ≤ (registerRow N C i E Δ cut pick P).N)
    (cls : Iris71.Geo.Classified .full P) (safe : ¬ EscapeThin P) :
    firstProjection.lens.Rebates Q {P} id weights := by
  intro F prime hm hb hlo hq hc I hI hi
  by_cases h₂ : degreeOf 2 F = 0
  · rcases I.eq_empty_or_nonempty with h | ⟨A,ha⟩
    · rw [h,sum_empty]
      have h₁ := zero_lt_one.trans Q.heavy
      have h₂ := Q.volume
      positivity
    have ha' : A = P := mem_singleton.mp (hI ha)
    subst A
    have lower := full_magnitude17 safe cls prime.ne_zero (hi P ha).1 h₂
    exact (((div_lt_iff₀ Q.degree).mp (hq.trans_le hg)).not_ge (by rw [hy];exact lower)).elim
  exact q.linear_rebate16 p hu hy hg he hv E pick weights {P}
    (singleton_subset_iff.mpr hp) (by intro P' hp'; rw [Finset.mem_singleton] at hp'; subst P'; exact cost)
    F prime hm hb h₂ hlo hq hc I hI hi

end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual Iris71.Certificate Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open scoped Classical
variable {M C G k f : ℕ} {E : ℚ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {i j : Iris71.Certificate.Corridor.Bin} {p : QuotePanel} {a b : Iris71.Certificate.Interval.Terms E} {xx : ℕ → ℕ} {P : Ideal R}
variable {I : Finset (Ideal R)} {row : Ideal R → Entry} {ax : Ideal R → Bool}
variable {v : Family}

theorem Register.cornerTickG {lanes : List Iris71.Certificate.Corridor.Bin} (reg : Register N C E i I ax row) (hp : P ∈ I) (hn : P ≠ ⊥)
    (s : Selection N G C E L f lanes i j)
    (hc : CornerTickBook M L i p.sheet a b xx) (hx : PayTable L 8192 100000000 (maxClock i xx))
    (inv : Lens.Invoices a.g I id (fun J => (row J).N))
    (hg : Gates72 a) (fg : a.g.f = 3/100) (fh : a.h.f = 303/10000)
    (hv : Eligible72 v P) (o : Section.OpenGroup p (row P))
    (low : (row P).G/2 ≤ (row P).H)
    (sG : v.strongG → baseProjection.Rebates b.g {P} id (fun J => (row J).G))
    : ∀ j ≤ p.sheet.n, (row P).t ≤ value (p.sheet.tick j) →
      (Section.WithGrade (row P) v).sG ≤ value (p.sheet.row j).G := by
  have nn : 0 ≤ (row P).H := by
    rw [reg.first P hp hn]
    exact firstProjection.actual_nn s.survey.scale.large (reg.parent P hp hn)
  have cost : (3:ℚ)/100*(row P).G ≤ (row P).N ∧
      303/10000*(row P).H ≤ (row P).N ∧ 303/10000*(row P).J ≤ (row P).N := by
    have hi := o.2.2.1
    have hj := o.2.2.2
    norm_num [Dual.val,Dual.unit,rat] at hi hj
    exact ⟨by linarith only [low,hi],by linarith only [nn,hi],hj.le⟩
  have single := reg.single hp
  have sub : ({P} : Finset (Ideal R)) ⊆ I := singleton_subset_iff.mpr hp
  have hz {F : Motion} (hl : F.L = a.g.L) (ha : F.A = a.g.A) :
      Lens.Invoices F {P} id (fun J => (row J).N) := by
    intro U hu hq hsmall hcost J hJ hmem
    rw [ha]
    rw [hl] at hcost
    exact inv U hu hq hsmall hcost J (hJ.trans sub) hmem
  have mv := hv.1.directions hg
  have sv := hv.screens (D:=b) hc.highG hc.highH
  have right : secondProjection.lens.Compatible (backMotion b.h) E :=
    ⟨b.hc.size,b.hc.heavy,b.hc.volume,b.hc.threshold,b.hc.staticCost⟩
  have sho := s.survey
  have outerH := reg.outer sho s.located.valid firstProjection Entry.H sho.left reg.first
    (fun J hJ he => (reg.idle J hJ he).2.1)
  have outerJ := reg.outer sho s.located.valid secondProjection Entry.J sho.right reg.second
    (fun J hJ he => (reg.idle J hJ he).2.2)
  intro j hj ht
  change (row P).t ≤ value (p.sheet.tick j) at ht
  have hH : (row P).H ≤ value (p.sheet.row j).C := takeTick (hc.outer hx outerH j hj) hp ht
  have hJ : (row P).J ≤ value (p.sheet.row j).C := takeTick (hc.outer hx outerJ j hj) hp ht
  have hG : (row P).G ≤ (↑(2:ℕ):ℚ) * value (p.sheet.row j).C := by
    norm_num;linarith only [low,hH]
  have hH' := hH.trans_eq (one_mul _).symm
  have hJ' := hJ.trans_eq (one_mul _).symm
  have here : P ∈ ({P} : Finset (Ideal R)) := mem_singleton_self _
  · change (if v.strongG then (row P).G else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho Lens.flight_thin b.gm b.gc
          (hz (F:=b.g) hc.limit hc.budget) Entry.G (sG hu) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.jet _ hp hn,sv.1 hu,?_⟩
            rw [hc.fg];exact cost.1)
        exact CornerAtTick.single (p:=p.sheet) (j:=j) hc.full hx (sho.tightBase s.located.lower src) here hj ht hG
    exact val_nn _
end Iris71.Geo
end


noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual Iris71.Certificate.Corridor.Section
open Ribbon.Store (MultiBand MultiTable)
open scoped Classical

theorem capZero_eq {c : Concert} (h : ∀ j, (c.core.sheet.row j).start = 0) :
    capConcert c 0 = c := by
  rcases c with ⟨⟨⟨law,rate,n,tick,row,book⟩,flags,screened⟩,stop,scripts⟩
  simp only [capConcert, ite_true]
  congr 1; congr 1; congr 1
  funext j
  rcases hr : row j with ⟨st,a,b,c,d,e,f,g⟩
  have hst : st = 0 := by simpa [hr] using h j
  subst hst
  rfl

structure TermsCheckedCorner (b : QuotePanel) : Prop where
  ok : b.well = true
  lines : CornerLines.Ready b.sheet.law (14977/1000)
  frame : Sheets.GoodFrame b.sheet.law.phase (14977/1000)
  upper : b.sheet.law.hi ≤ 9000
  initial : 11075 ≤ b.sheet.law.phase.L₀
  side : 30932 ≤ b.sheet.law.phase.L
  base : 2*(59868+11075) ≤ b.sheet.law.phase.L₂
  ceiling : b.sheet.law.phase.L₂ ≤ 267816

theorem TermsCheckedCorner.tuning {p : QuotePanel} {h : ℕ} (u : TermsCheckedCorner p)
    (lo : 1032 ≤ h) (hi : h ≤ 1081) : Tuning72 p.sheet.law.phase h := by
  have hi' : h ≤ 1208 := by omega
  have hj : jetCeiling71 h = 11075 := by simp [jetCeiling71,hi']
  have := u.base
  refine ⟨by omega,by omega,?_,?_,by omega⟩
  · rw [hj];exact u.initial
  simpa only [jetFrame72,if_pos hi'] using u.side

def earlyTick (i : Bin) : ℕ :=
  if i.stop = 4918000 then
    if i.hi = 2200 then 4275000 else if i.hi = 3800 then 4660000 else
    if i.hi = 4600 then 4782500 else i.stop
  else i.stop

def earlyPrice (c : Concert) (i : Bin) : Price :=
  ⟨c.stop,c.core.sheet.law.pay (earlyTick i-215000) 0,0,0,0,0,0,0,265*unit,0,0⟩

def EarlyTest (c : Concert) (i : Bin) (j : ℕ) :=
  let s := c.core.sheet
  900000 < earlyTick i ∧
  10000000000000000 ≤ score (Program.extend ((earlyPrice c i).quote s.law.hi) 0 0) s.rate ∧
  j ≤ s.n ∧ earlyTick i ≤ s.tick j ∧ (s.row j).C ≤ 800*unit ∧
  ((s.row j).G ≤ 910*unit ∧ (s.row j).H ≤ 595*unit ∧ (s.row j).J ≤ 595*unit)

instance (c : Concert) (i : Bin) (j : ℕ) : Decidable (EarlyTest c i j) := by
  unfold EarlyTest
  dsimp only
  infer_instance

def EarlyCorner (c : Concert) (i : Bin) := ∃ j, EarlyTest c i j

structure CornerVariant (i : Bin) (c : Concert) (hcap : ℕ) : Prop where
  good : WideCertified (capConcert c hcap)
  sale_ok : ∃ cost, legal c.core.sheet.rate i.hi cost = true ∧ cost ≤ Settlement.cornerCost i
  main_ok : 100000000 ≤ c.core.sheet.rate.main
  high : c.core.sheet.law.hi = i.hi
  stop : c.stop = i.stop
  terms : TermsCheckedCorner c.panel
  specs : Numbers72 c.core.sheet.law
  early : EarlyCorner c i
  layout : CornerLayout c
  phys : c.panel.sheet.law.phase.L ≤ 72936 ∧ 8399 ≤ c.panel.sheet.law.phase.proper ∧ 157 ≤ c.panel.sheet.law.phase.curve
  checks : Edge72.Checks c.panel.sheet.law.tax

theorem CornerVariant.service {N : Net Ω (Fin 5)} {G C h : ℕ} {L : Layers (value 11130545)}
    {g : Decoders} {w : K} {t : Finset K} {i j : Bin} {c : Concert} {hcap : ℕ}
    (v : CornerVariant i c hcap) (pk : Packet72 g w t h) (lo : 1032 ≤ h) (hi : h ≤ 1081)
    (s : Selection N G C (14977/1000) L 3000000 (cb0::cornerLane) i j) :
    Service g w t N C i j (14977/1000) c.panel := by
  have tune := v.terms.tuning lo hi
  refine ⟨CornerLines.pricedList pk (by omega) (by omega) s v.high v.terms.lines,?_⟩
  intro ch J hj hd Γ hg hon e r hr he
  unfold Children.samples Children.loss
  rw [if_pos hd]
  exact Sheets.cornerSurfacePay s ch hj hd (v.high.symm.trans_le v.terms.upper) (by decide) hr he pk tune
    (Sheets.frame v.terms.frame) hg hon

structure CornerPlain (i : Bin) (tab : Layers (value 11130545)) (hcap : ℕ) where
  D : MultiBand
  mass : D.Covers tab
  m : MManifest
  g0 : MTrail
  c : Concert
  var : CornerVariant i c hcap
  ok : StampedCorner D m g0 i c.core.sheet

structure CornerPooled (i : Bin) (tab : Layers (value 11130545)) (hcap g : ℕ) where
  D : MultiBand
  mass : D.Covers tab
  m : MManifest
  g0 : MTrail
  c : Concert
  extra : MultiTable
  late : Times
  var : CornerVariant i c hcap
  ok : PooledStamp D m g0 i c.core.sheet extra late g

inductive CornerDispatch (i : Bin) (tab : Layers (value 11130545)) : Prop where
  | plain (p : CornerPlain i tab 0)
  | splitAB (a : CornerPlain i tab 35) (b : CornerPooled i tab 0 1085)
      (sameLaw : a.c.core.sheet.law = b.c.core.sheet.law)
      (start : ℕ) (below : b.m.outer.has (i.stop+1) 44600000000 1 start = true)
  | splitP {L R : ℕ} (cut : ℕ) (hcut : cut ≤ 11130545)
      (cov : (MultiBand.slice 11130545 2048 L R).Covers tab)
      (left : (MultiBand.slice 11130545 2048 L cut).Covers tab → CornerDispatch i tab)
      (right : (MultiBand.slice 11130545 2048 cut R).Covers tab → CornerDispatch i tab)

end Iris71.Certificate.Corridor.Auction.Peak
end

noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Atlas71.Last Settlement Auction
open Iris71.Certificate.Interval Iris71.Dual Live72
open Ribbon.Store (MultiBand MultiTable)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {P : Ideal R} {i j : Bin} {h m : ℕ}


structure CornerReport (N : Net Ω (Fin 5)) (C : ℕ) (L : Layers (value 11130545))
    (i : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  sub : kept ⊆ keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  active : Ideal R → Bool
  z : Ideal R → ℚ
  sale : Auction.Scheme
  sale_ok : ∃ cost, Peak.legal sale i.hi cost = true ∧ cost ≤ cornerCost i
  main_ok : 100000000 ≤ sale.main
  debit : remain (940/1000) N C i Γ cut (∑ P ∈ sponsors N C i kept cut, (registerRow N C i (14977/1000) kept cut pick P).N)
  reg : Register N C (14977/1000) i (sponsors N C i kept cut) active (registerRow N C i (14977/1000) kept cut pick)
  src : FourSources Interval.billCorner N C L i (sponsors N C i kept cut) (registerRow N C i (14977/1000) kept cut pick)
  grid : ∀ a ∈ sale.lots, a.Full (sponsors N C i kept cut)
    (fun P => Peak.row (registerRow N C i (14977/1000) kept cut pick P) (z P) a.slot)
  quotes : ∀ P ∈ sponsors N C i kept cut, ∃ x : Quote,
    Peak.Applies x (registerRow N C i (14977/1000) kept cut pick P) (z P) ∧
    10000000000000000 ≤ Peak.score x sale

structure EarnedAt (c : Peak.Concert) (P : Ideal R) (r : Entry) (z : ℚ) : Prop where
  grade : AdmitGrade billCorner P r
  site : r.g ≠ 0 → Weak.Site baseProjection billCorner.g P
  extra : CornerFifthUse P r z
  bounded : z ≤ 2*r.H
  route : Peak.Award c.core r z

private theorem earnAt {c : Peak.Concert} {r : Entry} {z : ℚ}
    (h : Peak.WideCertified c) (v : CornerValueAt c P r z) : EarnedAt c P r z :=
  ⟨v.grade,v.site,v.extra,v.bounded,h.award v.route⟩

private theorem earnSome {c : Peak.Concert} {r : Entry}
    (h : Peak.WideCertified c) (v : ∃ z, CornerValueAt c P r z) : ∃ z, EarnedAt c P r z := by
  obtain ⟨z,hz⟩ := v
  exact ⟨z,earnAt h hz⟩

private theorem earlyClose {c : Peak.Concert} {hcap : ℕ} {r : Entry}
    (v : Peak.CornerVariant i c hcap) (h : Measured c.panel r)
    (late : val (Peak.earlyTick i) ≤ r.t) :
    EarnedAt (Peak.capConcert c hcap) P (WithGrade r .base) 0 := by
  obtain ⟨j,ht,hcost,_⟩ := v.early
  refine ⟨?_,fun h => (h rfl).elim,fun h => (h rfl).elim,mul_nonneg (by norm_num) h.height,Peak.Program.extend ((Peak.earlyPrice c i).quote c.core.sheet.law.hi) 0 0,?_,hcost⟩
  · simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH]
  let w : Span := ⟨Peak.earlyTick i,Peak.earlyTick i,0,0,0,0,0,0⟩
  obtain ⟨_,_,_,hc⟩ := QuotePanel.setup v.terms.ok
  have hv := h.plain.local (w:=w) (q:=0) hc h.count h.debit late (fun _ => val_zero.le)
  rw [show w.r=Peak.earlyTick i-215000 from if_neg (not_le.mpr ht)] at hv
  have hN : r.N ≤ Dual.val (265*Dual.unit) := by rw [val_whole]; norm_num; exact h.ceiling
  have hz : val 0*r.N=0 := by simp
  have hh' : val 0*r.N ≤ val 0 := hz.le.trans val_zero.ge
  have okf : (Peak.earlyPrice c i).Covers (WithGrade r .base) :=
    ⟨h.count,h.stop,by simpa only [WithGrade,Peak.earlyPrice, Peak.Concert.panel,value,Dual.val,Dual.unit,rat] using hv,hz.le,hz.le,hz.le.trans h.height,hz.le.trans h.other,
    val_zero.le,val_zero.le,hN,hh',hh'⟩
  exact Peak.apply_extended (okf.applies h.pay) (by simp [value,rat]) (by simp [value,rat])

structure CornerAllocFor (c : Peak.Concert) (hcap : ℕ) (N : Net Ω (Fin 5)) (C : ℕ)
    (L : Layers (value 11130545)) (i : Bin) (Γ : Finset K) (cut : K → Ideal R) where
  kept : Finset K
  full : kept = keepOnly N C i Γ cut
  pick : Ideal R → Dual.Family
  z : Ideal R → ℚ
  dirs : ActiveDirections Interval.billCorner (sponsors N C i kept cut) (registerRow N C i (14977/1000) kept cut pick)
  sites : ∀ P ∈ sponsors N C i kept cut,
    (registerRow N C i (14977/1000) kept cut pick P).g ≠ 0 →
      Weak.Site baseProjection Interval.billCorner.g P
  fifth : Peak.FifthCorner L i (sponsors N C i kept cut) (registerRow N C i (14977/1000) kept cut pick) z
  zbound : ∀ P ∈ sponsors N C i kept cut, z P ≤ 2*(registerRow N C i (14977/1000) kept cut pick P).H
  classified : ∀ P ∈ sponsors N C i kept cut, Peak.Award (Peak.capConcert c hcap).core
    (registerRow N C i (14977/1000) kept cut pick P) (z P)

private theorem alloc_base_sources {c : Peak.Concert} {hcap : ℕ} {tab : Layers (value 11130545)}
    (r : CornerAllocFor c hcap N C tab i Γ cut)
    (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14977/1000) tab 3000000 (cb0::cornerLane) i j)
    (hs : (mkFrame 11130545 14977 i j).safe 0)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : 1032 ≤ h ∧ h ≤ 1081) (hn : 264940000000000000 = Γ.card) :
    let kept := r.kept
    let pool := sponsors N C i kept cut
    let row := registerRow N C i (14977/1000) kept cut r.pick
    ∃ (active : Ideal R → Bool)
      (hreg : Register N C (14977/1000) i pool active row)
      (hscr : Screening Interval.billCorner pool row)
      (hsrc : FourSources Interval.billCorner N C tab i pool row)
      (hdeb : remain (940/1000) N C i Γ cut (∑ P ∈ pool, (row P).N)), True := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) hs.2.2.1
  have keep := sel.keep ht
  have sub := r.full.subset
  have q : Regular N C i j g w₀ Γ r.kept cut :=
    ⟨sel,ht,sub.trans keep.sub,fun z hz => keep.ok z (sub hz)⟩
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) Interval.mgCorner
    (by norm_num [Interval.mgCorner])
    (by norm_num [Ruling.Tuned.trimRate,Dual.V,Interval.mgCorner,Settlement.scale])
    (14977/1000) r.pick
  have reg := q.register (14977/1000) r.pick s.located.gap
  have scr : Screening Interval.billCorner (sponsors N C i r.kept cut)
      (registerRow N C i (14977/1000) r.kept cut r.pick) := ⟨inv,r.dirs.base,r.dirs.projected⟩
  have sg : baseProjection.Rebates Interval.billCorner.g (sponsors N C i r.kept cut) id
      (fun P => (registerRow N C i (14977/1000) r.kept cut r.pick P).g) := by
    apply Weak.rebates_g (ax:=isAxis)
      (by norm_num [Interval.billCorner,Interval.mgCorner,topRate]) rfl
      (by norm_num [Interval.billCorner,Interval.mgCorner,Dual.V])
    intro P hp hw
    have hne : P ≠ ⊥ := by
      intro he; apply hw; rw [Dual.Entry.g,(reg.idle P hp he).1]; rfl
    refine ⟨reg.parent P hp hne,?_,r.sites P hp hw⟩
    unfold Dual.Entry.g at hw ⊢
    split_ifs at hw ⊢
    · exact reg.jet P hp hne
    contradiction
  have src := reg.sources s.survey s.located scr sg
    (firstProjection.lens.rebate_free (by norm_num [Interval.billCorner,Interval.mhCorner]))
  have paid := q.corner_net_total s Auction.corner_limits hs.2.1 r.pick
  have debit : remain (940/1000) N C i Γ cut (∑ P ∈ sponsors N C i r.kept cut,
      (registerRow N C i (14977/1000) r.kept cut r.pick P).N) := by
    unfold remain jobs
    rw [r.full] at paid ⊢
    exact paid
  exact ⟨_, reg, scr, src, debit, trivial⟩

theorem CornerAllocFor.reportPlain {c : Peak.Concert} {hcap : ℕ} {tab : Layers (value 11130545)}
    (r : CornerAllocFor c hcap N C tab i Γ cut)
    (v : Peak.CornerVariant i c hcap)
    {D : MultiBand} {m0 : Peak.MManifest} {g0 : Peak.MTrail}
    (mass : D.Covers tab) (ok : Peak.StampedCorner D m0 g0 i c.core.sheet)
    (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14977/1000) tab 3000000 (cb0::cornerLane) i j)
    (hs : (mkFrame 11130545 14977 i j).safe 0)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : 1032 ≤ h ∧ h ≤ 1081) (hn : 264940000000000000 = Γ.card) :
    Nonempty (CornerReport N C tab i Γ cut) := by
  obtain ⟨active, reg, _, src, debit, _⟩ := alloc_base_sources r sel s hs u hh hn
  refine ⟨⟨r.kept, r.full.subset, r.pick, active, r.z, c.core.sheet.rate, v.sale_ok, v.main_ok,
    debit, reg, src, fun a ha => ok.full mass s src reg r.fifth r.zbound a ha,
    fun P hp => r.classified P hp⟩⟩

theorem CornerAllocFor.reportPooled {c : Peak.Concert} {hcap gm : ℕ} {tab : Layers (value 11130545)}
    (r : CornerAllocFor c hcap N C tab i Γ cut)
    (v : Peak.CornerVariant i c hcap)
    {D : MultiBand} {m0 : Peak.MManifest} {g0 : Peak.MTrail} {extra : MultiTable} {late : Peak.Times}
    (mass : D.Covers tab) (ok : Peak.PooledStamp D m0 g0 i c.core.sheet extra late gm)
    (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14977/1000) tab 3000000 (cb0::cornerLane) i j)
    (hs : (mkFrame 11130545 14977 i j).safe 0)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : 1032 ≤ h ∧ h ≤ 1081) (hn : 264940000000000000 = Γ.card)
    (rebate : firstProjection.lens.PoolRebates (Peak.poolMotion gm)
      (sponsors N C i r.kept cut) id
      (fun P => (registerRow N C i (14977/1000) r.kept cut r.pick P).h)) :
    Nonempty (CornerReport N C tab i Γ cut) := by
  obtain ⟨active, reg, scr, src, debit, _⟩ := alloc_base_sources r sel s hs u hh hn
  refine ⟨⟨r.kept, r.full.subset, r.pick, active, r.z, c.core.sheet.rate, v.sale_ok, v.main_ok,
    debit, reg, src, fun a ha => ok.full mass s src reg r.fifth r.zbound scr rebate a ha,
    fun P hp => r.classified P hp⟩⟩

private def LeanCaps (b : QuotePanel) (P : Ideal R) (r : Entry) : Prop :=
  (∀ v, Admissible72 v P → (v = .back → Iris71.Geo.Classified .back P) →
    (v = .full → EscapeThin P → r.H ≤ 35) → CapsAt b (WithGrade r v)) ∧
  (Iris71.Geo.Classified .full P → ∀ j ≤ b.sheet.n, r.t ≤ value (b.sheet.tick j) →
    r.G ≤ value (b.sheet.row j).G)
private theorem buildCaps {tab : Layers (value 11130545)} {c : Peak.Concert} {hcap : ℕ}
    {D : MultiBand} {m0 : Peak.MManifest} {g0 : Peak.MTrail} {sh : Auction.Sheet}
    (q : Regular N C i j g w₀ Γ (keepOnly N C i Γ cut) cut)
    (s : Selection N G C (14977/1000) tab 3000000 (cb0::cornerLane) i j)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hl : 1032 ≤ h) (hu : h ≤ 1081)
    (hn : 264940000000000000 = Γ.card)
    (mass : D.Covers tab) (ok : Peak.StampedCorner D m0 g0 i sh)
    (hsh_n : sh.n = c.core.sheet.n) (hsh_row : sh.row = c.core.sheet.row)
    (hsh_tick : sh.tick = c.core.sheet.tick)
    (hp : P ∈ sponsors N C i (keepOnly N C i Γ cut) cut) (hne : P ≠ ⊥)
    (o : OpenGroup c.panel (postedRow N C i billCorner (keepOnly N C i Γ cut) cut P))
    (meas : Measured c.panel (postedRow N C i billCorner (keepOnly N C i Γ cut) cut P)) :
    LeanCaps c.panel P (postedRow N C i billCorner (keepOnly N C i Γ cut) cut P) := by
  let Δ := keepOnly N C i Γ cut
  let pick := choose N C i billCorner Δ cut
  let r := postedRow N C i billCorner Δ cut P
  have reg := q.register (14977/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) mgCorner
    (by norm_num [mgCorner])
    (by norm_num [Ruling.Tuned.trimRate,Dual.V,mgCorner,Settlement.scale])
    (14977/1000) pick
  have tc0 := corner_book ok mass s.located.valid
  have tc : CornerTickBook 11130545 tab i c.core.sheet billCorner0 strongCorner m0.widths := by
    refine ⟨tc0.highG, tc0.highH, tc0.fg, tc0.fh, tc0.budget, tc0.limit, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro I w' t' n' hpay htim j' hj' ha'; rw [← hsh_n] at hj'; rw [← hsh_row] at ha' ⊢; rw [← hsh_tick]; exact tc0.full hpay htim j' hj' ha'
    · intro I w' t' n' hpay htim j' hj' ha'; rw [← hsh_n] at hj'; rw [← hsh_row] at ha' ⊢; rw [← hsh_tick]; exact tc0.strong hpay htim j' hj' ha'
    · intro I w' t' n' hpay htim j' hj' ha'; rw [← hsh_n] at hj'; rw [← hsh_row] at ha' ⊢; rw [← hsh_tick]; exact tc0.reverse hpay htim j' hj' ha'
    · intro I w' t' n' hpay htim j' hj' ha'; rw [← hsh_n] at hj'; rw [← hsh_row] at ha' ⊢; rw [← hsh_tick]; exact tc0.weak hpay htim j' hj' ha'
    · intro I w' t' n' hpay htim j' hj' ha'; rw [← hsh_n] at hj'; rw [← hsh_row] at ha' ⊢; rw [← hsh_tick]; exact tc0.half hpay htim j' hj' ha'
    · intro tab' pool' w' t' hx source n' hn'; rw [← hsh_n] at hn'; rw [← hsh_row, ← hsh_tick]; exact tc0.outer hx source n' hn'
  have coins := Peak.expandedCorner s.survey s.located ok.clock
  refine And.intro ?_ ?_
  case refine_2 =>
    intro hfull
    exact reg.cornerTickG (p:=c.panel) (v:=.full) hp hne s tc coins inv corner_gates0 rfl rfl
      ⟨hfull,by simp⟩ o meas.low (fun _ => baseProjection.rebate_free (by norm_num [strongCorner,mGCorner]))
  intro fam hv hb cost35
  have sH : fam = .full → firstProjection.lens.Rebates strongCorner.h {P} id
      (fun J => (registerRow N C i (14977/1000) Δ cut pick J).H) := by
    intro heq
    have hhigh := o.2.2.1
    norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat] at hhigh
    by_cases esc : EscapeThin P
    · have h35 := cost35 heq esc
      intro F _ _ _ _ _ _ I hi _
      have hsum : (∑ J ∈ I, (registerRow N C i (14977/1000) Δ cut pick J).H) ≤ 35 := by
        rcases I.eq_empty_or_nonempty with hI | ⟨J,hJ⟩
        · rw [hI,sum_empty];norm_num
        have he : J = P := mem_singleton.mp (hi hJ)
        subst J
        rw [show I = {P} from Subset.antisymm hi (singleton_subset_iff.mpr hJ),sum_singleton]
        exact h35
      exact hsum.trans (by norm_num [strongCorner,mHCorner])
    apply q.full_rebate16 u (by omega) (by norm_num [strongCorner,mHCorner,halfTop])
      (by norm_num [strongCorner,mHCorner]) (by norm_num [strongCorner,mHCorner])
      strongCorner.hc.volume (14977/1000) pick _ hp
    · change 303/10000 * r.H ≤ r.N
      linarith only [hhigh,meas.height]
    · subst fam; exact hv
    · exact esc
  exact reg.cornerTick hp hne s tc coins inv corner_gates0 rfl rfl ⟨hv,hb⟩ o meas.low
    (fun _ => baseProjection.rebate_free (by norm_num [strongCorner,mGCorner])) sH
    (fun _ => .inl (baseProjection.rebate_free (by norm_num [billCorner0,mgCorner0])))
    (fun _ => firstProjection.lens.rebate_free (by norm_num [billCorner0,mhCorner]))

private theorem openGroup_iff_law {c1 c2 : Peak.Concert} {r : Entry}
    (hlaw : c1.core.sheet.law = c2.core.sheet.law) (hstop : c1.stop = c2.stop) :
    OpenGroup c1.panel r ↔ OpenGroup c2.panel r := by
  simp only [OpenGroup, QuotePanel.free, Peak.Concert.panel, Peak.cornerPanelOf, hlaw, hstop]

private theorem parentCase_transport {c1 c2 : Peak.Concert} {e : Entry}
    (hlaw : c1.core.sheet.law = c2.core.sheet.law)
    (hb1 : c1.core.sheet.book = Peak.boundsCorner) (hb2 : c2.core.sheet.book = Peak.boundsCorner)
    (h : ParentCase (ordinaryPanelCorner c1) e P) :
    ParentCase (ordinaryPanelCorner c2) e P := by
  have heq_law : (ordinaryPanelCorner c1).sheet.law = (ordinaryPanelCorner c2).sheet.law := hlaw
  have heq_book : (ordinaryPanelCorner c1).sheet.book = (ordinaryPanelCorner c2).sheet.book := by
    change (fun x => {c1.core.sheet.book x with fee := 0}) = (fun x => {c2.core.sheet.book x with fee := 0})
    rw [hb1, hb2]
  cases h with
  | small hs => exact .small (heq_law ▸ hs)
  | curve hp => exact .curve (heq_law ▸ hp)
  | axis hk hu route bound => exact .axis hk hu (heq_book ▸ route) (heq_law ▸ heq_book ▸ bound)

private theorem closedVal {c : Peak.Concert} {hcap : ℕ} {r : Entry}
    (h : Measured c.panel r) (ok : c.panel.well = true)
    (side : r.t < val c.stop → val c.core.sheet.law.tax.s * r.Q ≤ r.H)
    (hnot : ¬ OpenGroup c.panel r) :
    CornerValueAt (Peak.capConcert c hcap) P (WithGrade r .base) 0 := by
  let b := Peak.capConcert c hcap
  have hm : Measured (Peak.cornerPanelOf b) r := Measured.capConcert (c:=c) h hcap
  have okb : (Peak.cornerPanelOf b).well = true := ok
  have base (hk : Peak.WideClassified b (WithGrade r .base) 0) :
      CornerValueAt b P (WithGrade r .base) 0 := by
    refine ⟨?_,fun h => (h rfl).elim,fun h => (h rfl).elim,mul_nonneg (by norm_num) h.height,hk⟩
    simp [AdmitGrade,WithGrade,Entry.g,Entry.h,Family.useG,Family.useH]
  have free (hh : val (Peak.cornerPanelOf b).free.q * r.N ≤ r.Q) :
      CornerValueAt b P (WithGrade r .base) 0 := by
    have hv : r.N ≤ Dual.val (265*Dual.unit) := by rw [val_whole];norm_num;exact h.ceiling
    have hz : val 0*r.N=0 := by simp
    have hh' : val 0*r.N ≤ val 0 := hz.le.trans val_zero.ge
    have okf : (Peak.cornerPanelOf b).free.Covers (WithGrade r .base) :=
      ⟨h.count,h.stop,hh,hz.le,hz.le,hz.le.trans h.height,hz.le.trans h.other,
       val_zero.le,val_zero.le,hv,hh',hh'⟩
    apply base; left
    exact Peak.apply_extended (okf.applies h.pay) (by simp [value,rat]) (by simp [value,rat])
  rcases le_or_gt (val (Peak.cornerPanelOf b).free.q * r.N) r.Q with cost|cost
  · exact free cost
  rcases h.stop.eq_or_lt with he|he
  · let z : Span := ⟨(Peak.cornerPanelOf b).stop,(Peak.cornerPanelOf b).stop,0,0,0,0,0,0⟩
    obtain ⟨_,_,hu,hc⟩ := QuotePanel.setup okb
    have hv := h.plain.local (w:=z) (q:=0) hc h.count h.debit he.ge (fun _ => val_zero.le)
    rw [show z.r=(Peak.cornerPanelOf b).stop-215000 from if_neg (not_le.mpr hu)] at hv
    refine free ?_; simp only [QuotePanel.free]; exact hv
  have hmb : Measured (Peak.cornerPanelOf b) (WithGrade r .base) :=
    ⟨hm.start,hm.stop,hm.count,hm.ceiling,hm.debit,hm.pay,hm.degree,hm.height,hm.other,hm.low,hm.half,hm.plain⟩
  rcases le_or_gt r.N (val 6000000*r.H) with hf|hf
  · exact base (hmb.minorCorner (c:=b) okb (side he) (kind:=1) (.inl rfl) (fun _ => hf) (by intro;omega))
  rcases le_or_gt r.N (val 3030000*r.J) with hb|hb
  · exact base (hmb.minorCorner (c:=b) okb (side he) (kind:=2) (.inr rfl) (by intro;omega) (fun _ => hb))
  exact (hnot ⟨cost,he,hf,hb⟩).elim

/-- Universal grade selector for a single sponsor P across all variants sharing the same Tariff. -/
private theorem sponsorRoute {tab : Layers (value 11130545)} {c0 : Peak.Concert} {hcap0 : ℕ}
    {D0 : MultiBand} {m0 : Peak.MManifest} {g0 : Peak.MTrail} {sh0 : Auction.Sheet}
    (q : Regular N C i j g w₀ Γ (keepOnly N C i Γ cut) cut)
    (s : Selection N G C (14977/1000) tab 3000000 (cb0::cornerLane) i j)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hn : 264940000000000000 = Γ.card)
    (hl : 1032 ≤ h) (hu : h ≤ 1081)
    (hs : (if h ≤ 1042 then 951 else 978) ≤ m) (hm : m ≤ h)
    (h5 : Iris71.Geo.Radial.Quintic.Catalog.Tight5 g w₀ Γ h m)
    (h6 : Iris71.Geo.Radial.Sextic.Catalog.Price6 g w₀ Γ h m)
    (lift : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → (if h ≤ 1042 then 47236 else 47275)+h ≤ τ+2*m →
      Atlas71.Lift.HasMixedLift g w₀ Γ h τ C)
    (var0 : Peak.CornerVariant i c0 hcap0)
    (mass0 : D0.Covers tab) (ok0 : Peak.StampedCorner D0 m0 g0 i sh0)
    (hsh_n : sh0.n = c0.core.sheet.n) (hsh_row : sh0.row = c0.core.sheet.row)
    (hsh_tick : sh0.tick = c0.core.sheet.tick)
    (P : Ideal R) :
    ∃ v : Family,
      (P = ⊥ → v = .base) ∧
      ∀ {c : Peak.Concert} {hcap : ℕ} {D : MultiBand} {m1 : Peak.MManifest} {g1 : Peak.MTrail} {sh : Auction.Sheet},
        Peak.CornerVariant i c hcap →
        c.core.sheet.law = c0.core.sheet.law →
        D.Covers tab → Peak.StampedCorner D m1 g1 i sh →
        sh.n = c.core.sheet.n → sh.row = c.core.sheet.row → sh.tick = c.core.sheet.tick →
        P ∈ sponsors N C i (keepOnly N C i Γ cut) cut →
        (v.useH = true → CapPermit hcap P (postedRow N C i billCorner (keepOnly N C i Γ cut) cut P).H) →
        ∃ z, EarnedAt (Peak.capConcert c hcap) P
          (WithGrade (postedRow N C i billCorner (keepOnly N C i Γ cut) cut P) v) z := by
  let Δ := keepOnly N C i Γ cut
  let pool := sponsors N C i Δ cut
  let r := postedRow N C i billCorner Δ cut P
  by_cases hp : P ∈ pool
  case neg =>
    exact ⟨.base, fun _ => rfl, fun _ _ _ _ _ _ _ hmem => (hp hmem).elim⟩
  have pay0 := var0.service u hl hu s
  have meas0 : Measured c0.panel r := q.measured (D:=billCorner) s hn var0.stop
    var0.high hp pay0
  have real : r.t < val c0.stop → P ≠ ⊥ := by
    intro ht he
    change closeTime i N C P < value c0.stop at ht
    rw [closeTime,if_pos he,var0.stop] at ht
    exact (lt_irrefl _ ht).elim
  by_cases ho0 : OpenGroup c0.panel r
  case neg =>
    refine ⟨.base, fun _ => rfl, ?_⟩
    intro c hcap D m1 g1 sh var hlaw mass ok hn' hr' ht' _ _
    have pay := var.service u hl hu s
    have meas : Measured c.panel r := q.measured (D:=billCorner) s hn var.stop
      var.high hp pay
    have hnot : ¬ OpenGroup c.panel r := by
      rwa [openGroup_iff_law hlaw (var.stop.trans var0.stop.symm)]
    have side : r.t < val c.stop → val c.core.sheet.law.tax.s * r.Q ≤ r.H := by
      intro ht
      have hne : P ≠ ⊥ := real (by rwa [var.stop, ← var0.stop] at ht)
      exact q.control (D:=billCorner) s hp hne var.terms.frame.2.2.1
    exact ⟨0, earnAt var.good (closedVal meas var.terms.ok side hnot)⟩
  have hne : P ≠ ⊥ := real ho0.2.1
  have caps0 := buildCaps (hcap:=0) q s u hl hu hn mass0 ok0 hsh_n hsh_row hsh_tick hp hne ho0 meas0
  rcases le_or_gt (val (Peak.earlyTick i)) r.t with late|early
  · refine ⟨.base, fun _ => rfl, ?_⟩
    intro c hcap D m1 g1 sh var hlaw mass ok hn' hr' ht' _ _
    have pay := var.service u hl hu s
    have meas : Measured c.panel r := q.measured (D:=billCorner) s hn var.stop var.high hp pay
    exact ⟨0, earlyClose var meas late⟩
  obtain ⟨j₀,_,_,hj₀,hte,hC,hG,hH,hJ⟩ := var0.early
  have ht₀ := early.le.trans (Dual.val_le.mpr hte)
  have capBase := caps0.1 .base trivial (by simp) (by simp) j₀ hj₀ ht₀
  have bdC := (Dual.val_le.mpr hC).trans
    (show Dual.val (800*Dual.unit) ≤ 800 by norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat])
  have l800 : r.H ≤ 800 := capBase.2.2.2.2.2.1.trans bdC
  have r800 : r.J ≤ 800 := capBase.2.2.2.2.2.2.trans bdC
  have lastCap : r.H ≤ 1460 ∧ r.J ≤ 1460 :=
    ⟨l800.trans (by norm_num),r800.trans (by norm_num)⟩
  have limG : Iris71.Geo.Classified .full P → r.G ≤ 910 := fun h =>
    (caps0.2 h j₀ hj₀ ht₀).trans
      ((Dual.val_le.mpr hG).trans (by norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat]))
  have limF : Iris71.Geo.Classified .front P → r.H ≤ 595 := fun h =>
    (caps0.1 .front h (by simp) (by simp) j₀ hj₀ ht₀).2.1.trans
      ((Dual.val_le.mpr hJ).trans (by norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat]))
  have limB : Iris71.Geo.Classified .back P → r.J ≤ 595 := fun h =>
    (caps0.1 .back trivial (fun _ => h) (by simp) j₀ hj₀ ht₀).2.2.1.trans
      ((Dual.val_le.mpr hJ).trans (by norm_num [Dual.val,Dual.unit,Iris71.Certificate.rat]))
  have live := q.liveCorner s Auction.corner_limits u ⟨by omega,by omega⟩ (by norm_num) hp hne ho0 lastCap
  cases he : isAxis P with
  | false =>
    let panel0 := ordinaryPanelCorner c0
    have tune0 := var0.terms.tuning hl hu
    obtain ⟨v,hv,hb,cert,limit⟩ := live.poolRoute910 (b:=panel0) he hn ⟨limG,limF,limB⟩ var0.specs tune0 r800 var0.terms.ceiling meas0.ceiling
    refine ⟨ordinaryOutGrade v, fun h => (hne h).elim, ?_⟩
    intro c hcap D m1 g1 sh var hlaw mass ok hn' hr' ht' _ permit
    have pay := var.service u hl hu s
    have meas : Measured c.panel r := q.measured (D:=billCorner) s hn var.stop
      var.high hp pay
    have ho : OpenGroup c.panel r := (openGroup_iff_law hlaw (var.stop.trans var0.stop.symm)).mpr ho0
    have caps := buildCaps (hcap:=0) q s u hl hu hn mass ok hn' hr' ht' hp hne ho meas
    have paid : Service g w₀ Γ N C i j (14977/1000) (ordinaryPanelCorner c) := ⟨pay.lines,pay.face⟩
    have hi := var.high.symm.trans_le var.terms.upper
    have cert' : ParentCase (ordinaryPanelCorner c) (WithGrade r v) P :=
      parentCase_transport hlaw.symm var0.layout.forest var.layout.forest cert
    have it := q.cornerItem (p:=ordinaryPanelCorner c) (D:=billCorner) (v:=v) s hp hne
      (Sheets.frame var.terms.frame) (var.terms.tuning hl hu) u hi (by decide) paid Auction.corner_limits lastCap.2 cert'
    have ctr := q.control (D:=billCorner) s hp hne var.terms.frame.2.2.1
    have obs : Observed (Peak.cornerPanelOf (Peak.capConcert c hcap)) (WithGrade r v) :=
      Peak.capObserved (c:=c) (hcap:=hcap) ⟨meas.start,meas.stop,meas.count,meas.ceiling,meas.debit,meas.pay,ctr,meas.degree,meas.height,meas.other,meas.low,meas.half,meas.plain,caps.1 v hv hb (fun hf es => (limit (.inr es.out)).2 hf)⟩
        (fun hnz hf => (permit (by change v = .full at hf; rw [ordinaryOutGrade_useH, hf]; rfl)).bound (v:=v) (fun h => (limit h).2) hnz hf)
    apply earnSome var.good
    exact noAxisCaseCornerVal (c:=c) (hcap:=hcap) hne ho meas hv var.terms.ok obs
      (fun hlo hhi hf => by
        have hp' := permit (by rw [ordinaryOutGrade_useH, hf]; rfl)
        rcases hp'.resolve_left (Nat.ne_of_gt hlo) with p|⟨_,he'⟩
        · exact p.trans (by exact_mod_cast hhi)
        exact (limit (.inr he')).1 hf) it
  | true =>
    have left : r.H ≤ 1200 := l800.trans (by norm_num)
    have right : r.J ≤ 1200 := r800.trans (by norm_num)
    have f : CornerFence r P (14977/1000) := by
      refine ⟨?_,by norm_num,?_,?_,?_,left,right,le_rfl,limG,limF,limB⟩
      · simpa only [he] using live.parent
      · simp only [r,postedRow,registerRow,ite_eq_right hne,he]; rfl
      · simp only [r,postedRow,registerRow,ite_eq_right hne,he]
        change 14977/1000*degreeI P = 4*Lines.B*(14977/1000*(degreeG P/2+degreeI P/(4*Lines.B))-14977/1000*degreeG P/2)
        norm_num [Lines.B]; ring
      simp only [r,postedRow,registerRow,ite_eq_right hne,he]
      change 14977/1000*degreeJ P = 4*Lines.A*(14977/1000*(degreeG P/2+degreeJ P/(4*Lines.A))-14977/1000*degreeG P/2)
      norm_num [Lines.A]; ring
    obtain ⟨hv,F,d,p⟩ := live.plane
    have hc := live.cuts hv p
    obtain ⟨hy,hx⟩ := hc.2.2.2.2.2.1 he
    have hx₀ : planeX F < p7000 := by
      exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left live.degrees.2.1 (by norm_num))).trans_lt
        (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
    rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hpr|⟨H,vg⟩
    · obtain ⟨v,hv',small,ne⟩ := f.byProbe live hv p hy hx hpr var0.phys (var0.terms.tuning hl hu)
      have hnw : v ≠ .weak := by
        intro heq; subst v
        cases small with
        | front hf _ => contradiction
        | back hf _ => contradiction
        | proper hf _ => rcases hf with hf|hf <;> contradiction
      refine ⟨v, fun h => (hne h).elim, ?_⟩
      intro c hcap D m1 g1 sh var hlaw mass ok hn' hr' ht' _ permit
      have pay := var.service u hl hu s
      have meas : Measured c.panel r := q.measured (D:=billCorner) s hn var.stop
        var.high hp pay
      have ho : OpenGroup c.panel r := (openGroup_iff_law hlaw (var.stop.trans var0.stop.symm)).mpr ho0
      have caps := buildCaps (hcap:=0) q s u hl hu hn mass ok hn' hr' ht' hp hne ho meas
      have ctr := q.control (D:=billCorner) s hp hne var.terms.frame.2.2.1
      have obs : Observed (Peak.cornerPanelOf (Peak.capConcert c hcap)) (WithGrade r v) :=
        Peak.capObserved (c:=c) (hcap:=hcap) ⟨meas.start,meas.stop,meas.count,meas.ceiling,meas.debit,meas.pay,ctr,meas.degree,meas.height,meas.other,meas.low,meas.half,meas.plain,caps.1 v hv'.1 hv'.2 (fun hf es => (ne hf es.out).elim)⟩
          (fun hnz hf => (permit (by change v = .full at hf; rw [hf]; rfl)).bound (v:=v) (fun hc hf' => hc.resolve_right (ne hf')) hnz hf)
      have small' : Small (Peak.cornerPanelOf (Peak.capConcert c hcap)).sheet.law.phase (WithGrade r v) := by
        change Small c.core.sheet.law.phase (WithGrade r v)
        rw [hlaw]; exact small
      refine ⟨0, earnAt var.good ?_⟩
      exact chooseFromCornerVal (c:=Peak.capConcert c hcap) hne ho
        (Measured.capConcert (c:=c) meas hcap) hv'.1 (fun h => (hnw h).elim) (z:=0)
        (fun h => (h rfl).elim) (Peak.cornerSmall (c:=Peak.capConcert c hcap) obs var.terms.ok small')
    · have hed := p.degree_one f.par.prime f.par.size ((vg.lift.fits p.free).polar p.xy hy) vg.graph.law vg.graph.live
      subst d
      have route := live.cornerGraphRoute f hl hu hs hm hn h5 h6 lift hv p hy hx vg
      refine ⟨Radial.family (planeX F) (planeY F) (planeB F), fun h => (hne h).elim, ?_⟩
      intro c hcap D m1 g1 sh var hlaw mass ok hn' hr' ht' _ permit
      have pay := var.service u hl hu s
      have meas : Measured c.panel r := q.measured (D:=billCorner) s hn var.stop
        var.high hp pay
      have ho : OpenGroup c.panel r := (openGroup_iff_law hlaw (var.stop.trans var0.stop.symm)).mpr ho0
      have caps := buildCaps (hcap:=0) q s u hl hu hn mass ok hn' hr' ht' hp hne ho meas
      have ctr := q.control (D:=billCorner) s hp hne var.terms.frame.2.2.1
      have fullCaps : AllGrades72 c.panel P r := by
        have clean := nonescape p (Radial.seed_positive p vg f.par.light hy).2
        exact fun v hv hb => caps.1 v hv hb (fun _ e => (clean e).elim)
      have physPay : Physical72 c.panel P r := by
        intro F' d' p' hy' b' hx' hz'
        have hi₀ := (live.budgetCorner hn).1
        have high := var.high.symm.trans_le var.terms.upper
        apply (q.batch (D:=billCorner) s hp).payCorner s (Sheets.frame var.terms.frame)
          (var.terms.tuning hl hu) u high (by decide) pay var.checks hi₀ _ p' hy' hx' hz'
        intro J hj
        exact ((Finset.mem_filter.mp hj).2 : seating N C i J = P) ▸ (seated N C i J).cover
      apply earnSome var.good
      exact cornerClosedVal var.layout var.terms.ok live f hne ho meas ctr fullCaps physPay hv p hy hx vg hcap permit route

private noncomputable def buildAlloc {tab : Layers (value 11130545)} {c : Peak.Concert} {hcap : ℕ}
    (q : Regular N C i j g w₀ Γ (keepOnly N C i Γ cut) cut)
    (s : Selection N G C (14977/1000) tab 3000000 (cb0::cornerLane) i j)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hl : 1032 ≤ h) (hu : h ≤ 1081)
    (hn : 264940000000000000 = Γ.card)
    (pick : Ideal R → Family)
    (hpbot : ∀ P, P = ⊥ → pick P = .base)
    (each : ∀ P ∈ sponsors N C i (keepOnly N C i Γ cut) cut,
      ∃ z, EarnedAt (Peak.capConcert c hcap) P
        (WithGrade (postedRow N C i billCorner (keepOnly N C i Γ cut) cut P) (pick P)) z) :
    CornerAllocFor c hcap N C tab i Γ cut := by
  let keepers := keepOnly N C i Γ cut
  let pool := sponsors N C i keepers cut
  have step (P : Ideal R) : ∃ z, P ∈ pool →
      EarnedAt (Peak.capConcert c hcap) P
        (registerRow N C i (14977/1000) keepers cut pick P) z := by
    by_cases hp : P ∈ pool
    · obtain ⟨z, hz⟩ := each P hp
      refine ⟨z, fun _ => ?_⟩
      have eq : registerRow N C i (14977/1000) keepers cut pick P =
          WithGrade (postedRow N C i billCorner keepers cut P) (pick P) := by
        by_cases he : P = ⊥
        · simp [WithGrade,postedRow,registerRow,he,hpbot ⊥ rfl]
        simp only [WithGrade,postedRow,registerRow,ite_eq_right he]
      rw [eq]; exact hz
    exact ⟨0, fun h => (hp h).elim⟩
  choose weights spec using step
  have got (P) (hp : P ∈ pool) := spec P hp
  have reg := q.register (14977/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) mgCorner
    (by norm_num [mgCorner])
    (by norm_num [Ruling.Tuned.trimRate,Dual.V,mgCorner,Settlement.scale])
    (14977/1000) pick
  exact ⟨keepers, rfl, pick, weights,
    ⟨fun P hp => (got P hp).grade.1, fun P hp => (got P hp).grade.2⟩,
    fun P hp => (got P hp).site,
    accumulatedCorner s reg inv (fun P hp => (got P hp).extra),
    fun P hp => (got P hp).bounded,
    fun P hp => (got P hp).route⟩

private theorem poolH_below {tab : Layers (value 11130545)} {c : Peak.Concert} {hcap : ℕ}
    {D : MultiBand} {m0 : Peak.MManifest} {g0 : Peak.MTrail} {sh : Auction.Sheet}
    (r : CornerAllocFor c hcap N C tab i Γ cut)
    (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14977/1000) tab 3000000 (cb0::cornerLane) i j)
    (hs : (mkFrame 11130545 14977 i j).safe 0)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : 1032 ≤ h ∧ h ≤ 1081) (hn : 264940000000000000 = Γ.card)
    (ok : Peak.StampedCorner D m0 g0 i sh)
    {W start : ℕ} (hW : 0 < W) (go : m0.outer.has (i.stop+1) W 1 start = true) :
    (∑ P ∈ sponsors N C i r.kept cut,
      (registerRow N C i (14977/1000) r.kept cut r.pick P).h) < value W := by
  obtain ⟨_, reg, _, src, _, _⟩ := alloc_base_sources r sel s hs u hh hn
  have hx := Peak.expandedCorner s.survey s.located ok.clock
  have hh' : ∀ P ∈ sponsors N C i r.kept cut,
      (registerRow N C i (14977/1000) r.kept cut r.pick P).h ≤
      (registerRow N C i (14977/1000) r.kept cut r.pick P).H := by
    intro P hp
    unfold Dual.Entry.h
    split
    · exact le_rfl
    exact src.B.nonneg P hp
  have hm : Mass (sponsors N C i r.kept cut)
      (fun P => (registerRow N C i (14977/1000) r.kept cut r.pick P).h)
      (fun P => (registerRow N C i (14977/1000) r.kept cut r.pick P).t)
      (value 215000) (value i.stop) :=
    ⟨src.plane.nonneg, reg.time, reg.stop⟩
  have houter : ∀ {v A idx}, m0.outer.has v A 1 idx = true →
      AtMass (sponsors N C i r.kept cut)
        (fun P => (registerRow N C i (14977/1000) r.kept cut r.pick P).h)
        (fun P => (registerRow N C i (14977/1000) r.kept cut r.pick P).t)
        (value A) (value v) :=
    fun hit => ok.boundary hx (Peak.reduce_coarseCorner src.B src.plane.nonneg hh') hit
  exact Peak.totalBelow hm hW houter go

private theorem poolH_cost {tab : Layers (value 11130545)} {c : Peak.Concert} {hcap : ℕ}
    (r : CornerAllocFor c hcap N C tab i Γ cut)
    (sel : Assignment N C (gateTime j) g w₀ Γ cut)
    (s : Selection N G C (14977/1000) tab 3000000 (cb0::cornerLane) i j)
    (hs : (mkFrame 11130545 14977 i j).safe 0)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hh : 1032 ≤ h ∧ h ≤ 1081) (hn : 264940000000000000 = Γ.card) :
    (∀ P ∈ sponsors N C i r.kept cut,
      0 ≤ (registerRow N C i (14977/1000) r.kept cut r.pick P).h) ∧
    (∀ P ∈ sponsors N C i r.kept cut,
      303/10000 * (registerRow N C i (14977/1000) r.kept cut r.pick P).h ≤
      (registerRow N C i (14977/1000) r.kept cut r.pick P).N) := by
  obtain ⟨_, reg, _, src, _, _⟩ := alloc_base_sources r sel s hs u hh hn
  refine ⟨src.plane.nonneg, fun P hp => ?_⟩
  by_cases hw : (registerRow N C i (14977/1000) r.kept cut r.pick P).h = 0
  · rw [hw, mul_zero]; exact reg.samples P hp
  have hpr := (r.dirs.projected P hp hw).2
  exact hpr

set_option maxHeartbeats 720000 in
theorem CornerDispatch.run {tab : Layers (value 11130545)}
    (d : Peak.CornerDispatch i tab)
    (u : Ruling.Tuned.Agreement g w₀ Γ h) (hn : 264940000000000000 = Γ.card)
    (hl : 1032 ≤ h) (hu : h ≤ 1081)
    (hs : (if h ≤ 1042 then 951 else 978) ≤ m) (hm : m ≤ h)
    (h5 : Iris71.Geo.Radial.Quintic.Catalog.Tight5 g w₀ Γ h m)
    (h6 : Iris71.Geo.Radial.Sextic.Catalog.Price6 g w₀ Γ h m)
    (lift : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → (if h ≤ 1042 then 47236 else 47275)+h ≤ τ+2*m →
      Atlas71.Lift.HasMixedLift g w₀ Γ h τ C)
    (s : Selection N G C (14977/1000) tab 3000000 (cb0::cornerLane) i j)
    (safe : (mkFrame 11130545 14977 i j).safe 0)
    (chosen : Assignment N C (gateTime j) g w₀ Γ cut) :
    Nonempty (CornerReport N C tab i Γ cut) := by
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=mid by norm_num [median,mid,value,rat]) safe.2.2.1
  have keep := chosen.keep ht
  let Δ := keepOnly N C i Γ cut
  have q : Regular N C i j g w₀ Γ Δ cut := ⟨chosen,ht,keep.sub,keep.ok⟩
  induction d with
  | plain p =>
    have each (P : Ideal R) := sponsorRoute q s u hn hl hu hs hm h5 h6 lift p.var p.mass p.ok rfl rfl rfl P
    choose pick hpbot hstep using each
    have alloc := buildAlloc (c:=p.c) (hcap:=0) q s u hl hu hn pick hpbot
      (fun P hp => hstep P p.var rfl p.mass p.ok rfl rfl rfl hp (fun _ => CapPermit.free))
    exact alloc.reportPlain p.var p.mass p.ok chosen s safe u ⟨by omega,by omega⟩ hn
  | splitAB a b sameLaw start below =>
    have each (P : Ideal R) := sponsorRoute q s u hn hl hu hs hm h5 h6 lift b.var b.mass b.ok.plain rfl rfl rfl P
    choose pick hpbot hstep using each
    let allocB := buildAlloc (c:=b.c) (hcap:=0) q s u hl hu hn pick hpbot
      (fun P hp => hstep P b.var rfl b.mass b.ok.plain rfl rfl rfl hp (fun _ => CapPermit.free))
    obtain ⟨hnn, hcost⟩ := poolH_cost allocB chosen s safe u ⟨by omega,by omega⟩ hn
    have hlt := poolH_below allocB chosen s safe u ⟨by omega,by omega⟩ hn b.ok.plain (by decide : 0 < 44600000000) below
    have hspl := q.poolSplit (Q:=Peak.poolMotion 1085) u (by omega)
      (by norm_num [Peak.poolMotion, mhCorner1085]) (by norm_num [Peak.poolMotion, mhCorner1085])
      (by norm_num [Peak.poolMotion, mhCorner1085]) (by norm_num [Peak.poolMotion, mhCorner1085, Dual.V])
      (14977/1000) pick (fun P => (registerRow N C i (14977/1000) Δ cut pick P).h)
      (sponsors N C i Δ cut) (Finset.Subset.refl _) hnn hcost
    rcases hspl with hreb | hbig | hcap
    · exact allocB.reportPooled b.var b.mass b.ok chosen s safe u ⟨by omega,by omega⟩ hn hreb
    · exact (hlt.not_ge hbig).elim
    · have allocA := buildAlloc (c:=a.c) (hcap:=35) q s u hl hu hn pick hpbot fun P hp => by
        refine hstep P a.var sameLaw a.mass a.ok rfl rfl rfl hp fun huse => ?_
        have hpc := hcap P hp
        have hne : P ≠ ⊥ := by
          intro he; rw [hpbot P he] at huse; cases huse
        have heq : (registerRow N C i (14977/1000) Δ cut pick P).h =
            (postedRow N C i billCorner Δ cut P).H := by
          simp only [Dual.Entry.h, registerRow, postedRow, ite_eq_right hne, huse, ite_true]
        rw [heq] at hpc
        exact CapPermit.small hpc
      exact allocA.reportPlain a.var a.mass a.ok chosen s safe u ⟨by omega,by omega⟩ hn
  | splitP cut hcut cov left right ihL ihR =>
    rcases MultiBand.splitSlice cov hcut with hL | hR
    · exact ihL hL
    · exact ihR hR

end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

def CornerReported : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1032 ≤ h → h ≤ 1081 → (if h ≤ 1042 then 951 else 978) ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → (if h ≤ 1042 then 47236 else 47275)+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {c : ℕ} {N : Net Ω (Fin 5)} {tab : Layers (value 11130545)} {i j : Bin},
    Selection N (c*14977) (c*1000) (14977/1000) tab 3000000 (cb0::cornerLane) i j →
    (Settlement.mkFrame 11130545 14977 i j).safe 0 → CornerBands i tab →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (c*1000) (gateTime j) g w t cut → Nonempty (CornerReport N (c*1000) tab i t cut)

theorem corner_report_of_dispatch
    (disp : ∀ {tab : Layers (value 11130545)} {i : Bin},
      i ∈ cb0 :: cornerLane → CornerBands i tab → Peak.CornerDispatch i tab) :
    CornerReported := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift c N tab i j s safe bands hits cut chosen
  exact Iris71.Certificate.Corridor.Section.CornerDispatch.run (disp s.located.row bands) u hn hl hu hs hm h5 h6 lift s safe chosen

end Atlas71.Physical.Mixed.Numeric
end
