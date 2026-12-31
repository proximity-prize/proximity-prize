import ProximityPrize.SubmissionLower.RibbonJoint
import ProximityPrize.SubmissionLower.CornerRedeem16
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical

def CornerAtTick (M : ℕ) (L : Layers (value M)) (i : Bin) (p : Sheet) (F : Motion) (cut : ℚ) (mode : ℕ)
    (a : Span → ℕ) (factor : ℕ) (xx : ℕ → ℕ) : Prop :=
  ∀ {I : Finset (Ideal R)} {w t n : Ideal R → ℚ},
    PayTable L 8192 100000000 (maxClock i xx) →
    F.Timed cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo) →
    ∀ j ≤ p.n, a (p.row j) < factor * (p.row j).C →
      AtMass I w t (value (a (p.row j))) (value (p.tick j + 1))

structure CornerTickBook {E : ℚ} (M : ℕ) (L : Layers (value M)) (i : Bin) (p : Sheet)
    (a b : Iris71.Certificate.Interval.Terms E) (xx : ℕ → ℕ) : Prop where
  highG : b.g.Y = topRate
  highH : b.h.Y = halfTop
  fg : b.g.f = 3/100
  fh : b.h.f = 303/10000
  budget : b.g.A = a.g.A
  limit : b.g.L = a.g.L
  full : CornerAtTick M L i p b.g (baseProjection.cutoff b.g) 3 Span.G 2 xx
  strong : CornerAtTick M L i p b.h (firstProjection.lens.cutoff b.h) 5 Span.H 1 xx
  reverse : CornerAtTick M L i p (backMotion b.h) (secondProjection.lens.cutoff (backMotion b.h))
    5 Span.J 1 xx
  weak : CornerAtTick M L i p a.g (baseProjection.cutoff a.g) 3 Span.g 2 xx
  half : CornerAtTick M L i p a.h (firstProjection.lens.cutoff a.h) 5 Span.h 1 xx
  outer : OuterTick M i p E xx

theorem Peak.MTrail.atTick {M d h : ℕ} {L : Layers (value M)} {D : Ribbon.Store.MultiBand} (mass : D.Covers L) {i : Bin} {p : Sheet}
    {v : Peak.MTrail} {rt pt xx : ℕ → ℕ} {u : Span → ℕ}
    {F : Motion} {cut : ℚ} {cfg : DualRate} {mode : ℕ}
    (hi : i.check = true) (hD : d = if mode = 3 then 2 else 3)
    (hR : Roots 8192 100000000 (d+1) rt pt)
    (hC : cfg.Valid F 100000000 cut) (audit : v.test D i M d u h cfg rt pt xx p = true) :
    CornerAtTick M L i p F cut mode u h xx := by
  intro I w t N hx H j hj hcap
  simp only [Peak.MTrail.test,Bool.and_eq_true] at audit
  obtain ⟨hc,hx₀⟩ := audit
  have hit := allN_eq.mp hx₀ j (Nat.lt_succ_of_le hj)
  rw [ite_eq_left hcap] at hit
  obtain ⟨hs,hδ,hδs⟩ := span_limits hi
  exact Ribbon.Store.MultiTable.pay (m:=config i d) H hD hs hδ hδs hR hx hC mass hc hit

variable {M C G k f : ℕ} {E : ℚ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {i j : Iris71.Certificate.Corridor.Bin} {p : Sheet} {a b : Iris71.Certificate.Interval.Terms E} {xx : ℕ → ℕ} {P : Ideal R}
variable {I : Finset (Ideal R)} {t w : Ideal R → ℚ}

theorem CornerAtTick.single {F : Motion} {cut : ℚ} {mode factor j : ℕ} {u : Span → ℕ}
    {n : Ideal R → ℚ} (c : CornerAtTick M L i p F cut mode u factor xx)
    (hx : PayTable L 8192 100000000 (maxClock i xx))
    (s : F.Timed cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo))
    (hp : P ∈ I) (hj : j ≤ p.n) (ht : t P ≤ value (p.tick j))
    (h : w P ≤ factor * value (p.row j).C) : w P ≤ value (u (p.row j)) := by
  rcases lt_or_ge (u (p.row j)) (factor * (p.row j).C) with he|he
  · exact takeTick (c hx s j hj he) hp ht
  apply h.trans
  rw [← show value (factor * (p.row j).C) = factor * value (p.row j).C by
    unfold value rat; rw [Nat.cast_mul,mul_div_assoc]]
  exact val_le.mpr he

end Iris71.Certificate.Corridor.Auction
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

theorem Register.cornerTick {lanes : List Iris71.Certificate.Corridor.Bin} (reg : Register N C E i I ax row) (hp : P ∈ I) (hn : P ≠ ⊥)
    (s : Selection N G C E L f lanes i j)
    (hc : CornerTickBook M L i p.sheet a b xx) (hx : PayTable L 8192 100000000 (maxClock i xx))
    (inv : Lens.Invoices a.g I id (fun J => (row J).N))
    (hg : Gates72 a) (fg : a.g.f = 3/100) (fh : a.h.f = 303/10000)
    (hv : Eligible72 v P) (o : Section.OpenGroup p (row P))
    (low : (row P).G/2 ≤ (row P).H)
    (sG : v.strongG → baseProjection.Rebates b.g {P} id (fun J => (row J).G))
    (sH : v = .full → firstProjection.lens.Rebates b.h {P} id (fun J => (row J).H))
    (wG : v.useG → baseProjection.Rebates a.g {P} id (fun J => (row J).G) ∨
      ∀ j ≤ p.sheet.n, 2*(p.sheet.row j).C ≤ (p.sheet.row j).g)
    (wH : v.useH → firstProjection.lens.Rebates a.h {P} id (fun J => (row J).H)) :
    Section.CapsAt p (Section.WithGrade (row P) v) := by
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
  refine ⟨?_,?_,?_,?_,?_,hH,hJ⟩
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
  · change (if v.strongH then (row P).H else 0) ≤
      value (if v = .front then (p.sheet.row j).J else (p.sheet.row j).H)
    split
    · next hu =>
        by_cases hfull : v = .full
        · rw [if_neg (show v ≠ .front by simp [hfull])]
          have src := single.tight sho (Lens.project_thin firstProjection) b.hm b.hc
            (hz (F:=b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.H (sH hfull) (by
              intro J hJ _
              have eJ : J = P := mem_singleton.mp hJ
              subst J
              refine ⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
              rw [hc.fh];exact cost.2.1)
          exact CornerAtTick.single (p:=p.sheet) (j:=j) hc.strong hx (sho.tightLeft s.located.lower src) here hj ht hH'
        have hf : v = .front := by
          cases v <;> simp [Family.strongH] at hu hfull ⊢
        rw [if_pos hf]
        have cp : firstProjection.lens.Compatible (backMotion b.h) E :=
          ⟨b.hc.size,b.hc.heavy,b.hc.volume,b.hc.threshold,b.hc.staticCost⟩
        have src := single.tight (F:=backMotion b.h) sho (Lens.project_thin firstProjection) b.hm cp
          (hz (F:=backMotion b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.H (firstProjection.lens.rebate_free (by norm_num [backMotion])) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
            simpa only [backMotion,hc.fh] using cost.2.1)
        exact CornerAtTick.single (p:=p.sheet) (j:=j) hc.reverse hx (sho.tightLeft s.located.lower src) here hj ht hH'
    exact val_nn _
  · change (if v.strongJ then (row P).J else 0) ≤ _
    split
    · next hu =>
        have src := single.tight (F:=backMotion b.h) sho (Lens.project_thin secondProjection) b.hm right
          (hz (F:=backMotion b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.J (secondProjection.lens.rebate_free (by norm_num [backMotion])) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.second _ hp hn,sv.2.2 hu,?_⟩
            simpa only [backMotion,hc.fh] using cost.2.2)
        exact CornerAtTick.single (p:=p.sheet) (j:=j) hc.reverse hx (sho.tightRight s.located.lower src) here hj ht hJ'
    exact val_nn _
  · change (if v.useG then (row P).G else 0) ≤ _
    split
    · next hu =>
        by_cases safe : 2*(p.sheet.row j).C ≤ (p.sheet.row j).g
        · have hl := val_le.mpr safe
          rw [val_scale] at hl
          exact hG.trans hl
        have rebate := (wG hu).resolve_right (fun h => safe (h j hj))
        have src := single.tight sho Lens.flight_thin a.gm a.gc
          (hz (F:=a.g) rfl rfl) Entry.G rebate (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.jet _ hp hn,mv.1 hu,?_⟩
            rw [fg];exact cost.1)
        exact CornerAtTick.single (p:=p.sheet) (j:=j) hc.weak hx (sho.tightBase s.located.lower src) here hj ht hG
    exact val_nn _
  · change (if v.useH then (row P).H else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho (Lens.project_thin firstProjection) a.hm a.hc
          (hz (F:=a.h) (a.limits.trans rfl) (a.amount.trans rfl)) Entry.H (wH hu) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.first _ hp hn,mv.2 hu,?_⟩
            rw [fh];exact cost.2.1)
        exact CornerAtTick.single (p:=p.sheet) (j:=j) hc.half hx (sho.tightLeft s.located.lower src) here hj ht hH'
    exact val_nn _
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Atlas71.Last Settlement Auction
open Iris71.Certificate.Interval Iris71.Dual Iris71.Geo.Radial Live72
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M f h d : ℕ} {E z : ℚ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {t Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}
variable {P : Ideal R} {F : R} {H : Raw} {r R₀ : Entry} {v : Family} {c : Peak.Concert}
variable {p b : QuotePanel} {D : Interval.Terms E}

theorem corner_book {m : Peak.MManifest} {g0 : Peak.MTrail} {sh : Auction.Sheet}
    {tab : Layers (value 11130545)} {D : Iris71.Certificate.Ribbon.Store.MultiBand}
    (ok : Peak.StampedCorner D m g0 i sh) (mass : D.Covers tab) (hi : i.check = true) :
    CornerTickBook 11130545 tab i sh billCorner0 strongCorner m.widths := by
  have hz : dJCorner.Valid (backMotion strongCorner.h) 100000000
      (secondProjection.lens.cutoff (backMotion strongCorner.h)) := by
    have eq : backMotion strongCorner.h = mJCorner := rfl
    rw [eq]
    have hc : secondProjection.lens.cutoff mJCorner = 109/100 := by
      norm_num [Lens.cutoff,Projection.lens,topRate,mJCorner]
    rw [hc]
    exact okJCorner
  refine ⟨by norm_num [strongCorner, mGCorner, topRate],by norm_num [strongCorner, mHCorner, halfTop],rfl,rfl,rfl,rfl,
    Peak.MTrail.atTick mass (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic strongCorner.gv ok.strong,
    Peak.MTrail.atTick mass (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic strongCorner.hv ok.high,
    Peak.MTrail.atTick mass (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic hz ok.reverse,
    Peak.MTrail.atTick mass (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic billCorner0.gv ok.base0,
    Peak.MTrail.atTick mass (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic billCorner0.hv ok.front,?_⟩
  intro tab pool w' t' hx source n hn
  exact ok.boundary hx source (Iris71.Certificate.allN_eq.mp ok.ticks n (Nat.lt_succ_of_le hn))

end Iris71.Certificate.Corridor.Section
end
