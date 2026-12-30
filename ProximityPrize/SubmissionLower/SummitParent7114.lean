import ProximityPrize.SubmissionLower.SummitSupport7114
import ProximityPrize.SubmissionLower.SummitAllocation7114
set_option Elab.async false
set_option linter.all false
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual Iris71.Certificate Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open scoped Classical
variable {M C G k f : ℕ} {E : ℚ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {i j : Iris71.Certificate.Corridor.Bin} {p : QuotePanel} {a b : Iris71.Certificate.Interval.Terms E} {xx : ℕ → ℕ} {P : Ideal R}
variable {I : Finset (Ideal R)} {row : Ideal R → Entry} {ax : Ideal R → Bool}
variable {v : Family}

theorem Register.tickPeak {ls : List Iris71.Certificate.Corridor.Bin} (reg : Register N C E i I ax row) (hp : P ∈ I) (hn : P ≠ ⊥)
    (s : Selection N G C E L f ls i j)
    (hc : TickBook M i p.sheet a b xx) (hx : PayTable L 8192 100000000 (maxClock i xx))
    (inv : Lens.Invoices a.g I id (fun J => (row J).N))
    (hg : Gates72 a) (fg : a.g.f = 3/100) (fh : a.h.f = 303/10000)
    (hv : Eligible72 v P) (o : Section.OpenGroup p (row P))
    (low : (row P).G/2 ≤ (row P).H) :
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
  have right : secondProjection.lens.Compatible b.h E :=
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
          (hz (F:=b.g) hc.limit hc.budget) Entry.G (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.jet _ hp hn,sv.1 hu,?_⟩
            rw [hc.fg];exact cost.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.full hx (sho.tightBase s.located.lower src) here hj ht hG
    exact val_nn _
  · change (if v.strongH then (row P).H else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho (Lens.project_thin firstProjection) b.hm b.hc
          (hz (F:=b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.H (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
            rw [hc.fh];exact cost.2.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.strong hx (sho.tightLeft s.located.lower src) here hj ht hH'
    exact val_nn _
  · change (if v.strongJ then (row P).J else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho (Lens.project_thin secondProjection) b.hm right
          (hz (F:=b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.J (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.second _ hp hn,sv.2.2 hu,?_⟩
            rw [hc.fh];exact cost.2.2)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.strong hx (sho.tightRight s.located.lower src) here hj ht hJ'
    exact val_nn _
  · change (if v.useG then (row P).G else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho Lens.flight_thin a.gm a.gc
          (hz (F:=a.g) rfl rfl) Entry.G (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.jet _ hp hn,mv.1 hu,?_⟩
            rw [fg];exact cost.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.weak hx (sho.tightBase s.located.lower src) here hj ht hG
    exact val_nn _
  · change (if v.useH then (row P).H else 0) ≤ _
    split
    · next hu =>
        have src := single.tight sho (Lens.project_thin firstProjection) a.hm a.hc
          (hz (F:=a.h) (a.limits.trans rfl) (a.amount.trans rfl)) Entry.H (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.first _ hp hn,mv.2 hu,?_⟩
            rw [fh];exact cost.2.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.half hx (sho.tightLeft s.located.lower src) here hj ht hH'
    exact val_nn _
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}



open Iris71.Certificate.Interval Iris71.Dual Live72
variable {R₀ : Entry} {v : Family} {c : Peak.Concert}
theorem peak_gates : Gates72 billPeak := ⟨rfl,rfl⟩

theorem peak_book {m : Peak.Manifest} {p : Auction.Sheet}
    (ok : Peak.Stamped m i p) (hi : i.check = true) :
    TickBook 11673472 i p billPeak strongPeak m.widths := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic strongPeak.gv ok.strong,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic strongPeak.hv ok.high,
    Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic billPeak.gv ok.base,
    Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic billPeak.hv ok.front,?_⟩
  intro tab pool w t hx source n hn
  exact ok.boundary hx source (allN_eq.mp ok.ticks n (Nat.lt_succ_of_le hn))

theorem admitPeak (hv : Admissible72 v P) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) : AdmitGrade billPeak P (WithGrade R₀ v) := by
  have hf := o.2.2.1
  norm_num [Dual.val,Dual.unit,rat] at hf
  obtain ⟨hg,hh⟩ := hv.directions peak_gates
  constructor
  · unfold Entry.g
    split
    · next h₀ =>
        intro _
        refine ⟨hg h₀,?_⟩
        change 3/100*R₀.G ≤ R₀.N
        linarith only [hf,h.low]
    exact fun h₀ => (h₀ rfl).elim
  unfold Entry.h
  split
  · next h₀ =>
      intro _
      refine ⟨hh h₀,?_⟩
      change 303/10000*R₀.H ≤ R₀.N
      linarith only [hf,h.height]
  exact fun h₀ => (h₀ rfl).elim

theorem fifthScreen (hv : Admissible72 v P) (h : v.useG = true) :
    baseProjection.Screen mZPeak P := by
  obtain ⟨F,d,p,y⟩ := (hv.directions peak_gates).1 h
  exact ⟨F,d,p,le_trans (show mZPeak.Y ≤ billPeak.g.Y by norm_num [mZPeak,billPeak,mgPeak]) y⟩

theorem chooseFrom (hp : P ≠ ⊥) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) (hv : Admissible72 v P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZPeak P)
    (u : Peak.Classified c (WithGrade R₀ v) z) : ChoiceAt c P R₀ := by
  refine ⟨v,z,fun he => (hp he).elim,admitPeak hv o h,?_,?_,u⟩
  · intro hz
    obtain ⟨he,hs⟩ := values hz
    refine ⟨hp,he,hs,?_⟩
    change 3/100*z ≤ R₀.N
    have hf := o.2.2.1
    norm_num [Dual.val,Dual.unit,rat] at hf
    linarith only [he,hf,h.low]
  change z ≤ 2*R₀.H
  by_cases hz : z = 0
  · rw [hz];exact mul_nonneg (by norm_num) h.height
  linarith only [h.low,(values hz).1]

def ordinaryPanel (c : Peak.Concert) : QuotePanel :=
  {c.panel with sheet := {c.core.sheet with book := fun x => {c.core.sheet.book x with fee := 0}}}

theorem noAxisCase (hp : P ≠ ⊥) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) (hv : Admissible72 v P) (ok : c.panel.well = true)
    (obs : Observed c.panel (WithGrade R₀ v))
    (it : Item (ordinaryPanel c) (WithGrade R₀ v)) :
    ChoiceAt c P R₀ := by
  cases it with
  | free ht => exact (o.2.1.ne ht).elim
  | small hs => exact chooseFrom hp o h hv (fun h => (h rfl).elim) (Peak.small obs ok hs)
  | @curve k hk =>
    apply chooseFrom hp o h hv _ (Peak.profile obs ok hk)
    intro hz
    split at hz
    · next hu =>
        rw [if_pos hu]
        refine ⟨rfl,fifthScreen hv ?_⟩
        change (WithGrade R₀ v).family.useG = true
        rw [hk.kind]
        unfold Peak.Uses at hu
        unfold face
        split_ifs <;> first | rfl | omega
    contradiction
  | axis hk hu path charge =>
      have hn : R₀.N ≤ Dual.val 0 := charge.limit
      have hp := (mul_nonneg (Dual.val_nn _) h.height).trans_lt o.2.2.1
      exact (hp.not_ge (hn.trans val_zero.le)).elim
end Iris71.Certificate.Corridor.Section
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
open Settlement Auction
variable {i j : Bin} {h e f k : ℕ} {L : Layers (value M)}



open Iris71.Certificate.Interval Iris71.Dual

open Live72
theorem fullObservation {c : Peak.Concert} {v : Family} {u : Entry}
    (meas : Measured c.panel u) (side : val c.core.sheet.law.tax.s*u.Q ≤ u.H)
    (caps : AllGrades72 c.panel P u) (hv : Eligible72 v P) :
    Observed c.panel (WithGrade u v) :=
  ⟨meas.start,meas.stop,meas.count,meas.ceiling,meas.debit,meas.pay,side,meas.degree,
    meas.height,meas.other,meas.low,meas.half,meas.plain,caps v hv.1 hv.2⟩

theorem ordinaryPeak {tab : Layers (value 11673472)}
    (s : Selection N G C (15386/1000) tab 6199157 (bp0::peakLane) i j)
    (q : Regular N C i j g w₀ Γ Δ cut) (u : Ruling.Tuned.Agreement g w₀ Γ h)
    (hl : 1049 ≤ h) (hu : h ≤ 1124) (hn : 250220000000000000 = Γ.card)
    (hp : P ∈ sponsors N C i Δ cut) (hne : P ≠ ⊥) (axis : isAxis P = false)
    (o : OpenGroup (Peak.venue i).panel (postedRow N C i billPeak Δ cut P))
    (meas : Measured (Peak.venue i).panel (postedRow N C i billPeak Δ cut P))
    (live : Live72 g w₀ Γ (fiber Δ (home N C i cut) P) h P (postedRow N C i billPeak Δ cut P))
    (caps : AllGrades72 (Peak.venue i).panel P (postedRow N C i billPeak Δ cut P)) :
    ChoiceAt (Peak.venue i) P (postedRow N C i billPeak Δ cut P) := by
  let panel := ordinaryPanel (Peak.venue i)
  have terms := Peak.all_terms i s.located.row
  have prices := Peak.specs i s.located.row
  have tune := terms.tuning hl hu
  obtain ⟨v,hv,hb,cert⟩ := live.ordinaryRoute (b:=panel) axis hn (lids prices.2 o caps) prices.1 tune
  have pay := Peak.service (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
  have paid : Service g w₀ Γ N C i j (15386/1000) panel := ⟨pay.lines,pay.face⟩
  have hi := (Peak.all_ready i s.located.row).high.symm.trans_le terms.upper
  have it := q.peakItem (p:=panel) (D:=billPeak) (v:=v) s hp hne
    (Sheets.frame terms.frame) tune u hi (by decide) paid peak_limits cert
  have ctr := q.controlPeak (D:=billPeak) s hp hne terms.frame.2.2.1
  exact noAxisCase hne o meas hv terms.ok (fullObservation meas ctr caps ⟨hv,hb⟩) it

end Iris71.Certificate.Corridor.Section
end

noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
def PeakAxes : Prop :=
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 250220000000000000 = t.card →
    1049 ≤ h → h ≤ 1124 → 883 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {N : Net Ω (Fin 5)} {tab : Layers (value 11673472)} {i j : Bin},
    Selection N (3*h*15386) (3*h*1000) (15386/1000) tab 6199157 (bp0::peakLane) i j →
    (Settlement.mkFrame 11673472 15386 i j).safe (Settlement.peakCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    ∀ cut, Assignment N (3*h*1000) (gateTime j) g w t cut → ∀ P ∈ sponsors N (3*h*1000) i (keepOnly N (3*h*1000) i t cut) cut, P ≠ ⊥ →
      let a := postedRow N (3*h*1000) i Iris71.Certificate.Interval.billPeak (keepOnly N (3*h*1000) i t cut) cut P
      OpenGroup (Peak.venue i).panel a → isAxis P = true →
      Measured (Peak.venue i).panel a →
      Live72 g w t (fiber (keepOnly N (3*h*1000) i t cut) (home N (3*h*1000) i cut) P) h P a →
      AllGrades72 (Peak.venue i).panel P a → ChoiceAt (Peak.venue i) P a




open Iris71.Certificate.Interval
theorem groups_of_axes (f : PeakAxes) : PeakGroups := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe hits cut chosen P hp hne r o
  let C := 3*h*1000
  let Δ := keepOnly N C i t cut
  let pick := choose N C i billPeak Δ cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
  have keep := chosen.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨chosen,ht,keep.sub,keep.ok⟩
  have ready := Peak.all_ready i s.located.row
  have reg := q.register (15386/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76133) (.inl ⟨by omega,rfl⟩) mgPeak
    (by norm_num [mgPeak])
    (by norm_num [Ruling.Tuned.trimRate,Iris71.Dual.V,mgPeak,Settlement.scale])
    (15386/1000) pick
  have pay := Peak.service (g:=g) (w:=w) (t:=t) (h:=h) u hl hu s
  have meas : Measured (Peak.venue i).panel r := q.measuredPeak (D:=billPeak) s hn ready.stop ready.high hp pay
  have live := q.livePeak hl s peak_limits u ⟨by omega,by omega⟩ (by norm_num) hp hne o
  obtain ⟨d,ok⟩ := Peak.enrolled i s.located.row
  have tc := peak_book ok s.located.valid
  have coins := Peak.expandedPeak s.survey s.located ok.clock
  have caps : AllGrades72 (Peak.venue i).panel P r := by
    intro v hv hb
    exact reg.tickPeak hp hne s tc coins inv peak_gates rfl rfl ⟨hv,hb⟩ o meas.low
  cases he : isAxis P with
  | false => exact ordinaryPeak s q u hl hu hn hp hne he o meas live caps
  | true => exact f u hn hl hu hs hm h5 h6 lift s safe hits cut chosen P hp hne o he meas live caps
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}

structure PeakFence (r : Entry) (P : Ideal R) (E : ℚ) : Prop where
  par : Parent P true
  size : 11 ≤ E
  degree : r.G = E*degreeG P
  front : E*degreeI P = 4*Lines.B*(r.H-r.G/2)
  back : E*degreeJ P = 4*Lines.A*(r.J-r.G/2)
  left : r.H ≤ 1200
  right : r.J ≤ 1200
  wide : 15386/1000 ≤ E
  full : Iris71.Geo.Classified .full P → r.G ≤ 350
  first : Iris71.Geo.Classified .front P → r.H ≤ 640
  second : Iris71.Geo.Classified .back P → r.J ≤ 640

namespace PeakFence
variable (a : PeakFence r P E)
include a

theorem bound (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) :
    AxisBounds P F ∧ planeA F ≤ 11000 ∧ planeB F ≤ 2000 ∧ degreeG P ≤ 185 := by
  have ha := height_axis p.pos (p.lowerJ a.par.prime a.par.size hv)
  have hb := height_axis p.pos (p.lowerI a.par.prime a.par.size hv)
  have hi : 0 ≤ degreeI P := by linarith only [hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
  have hj : 0 ≤ degreeJ P := by linarith only [ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
  have hg := p.one_le a.par.size hy
  have h₀ : 0 ≤ degreeG P := by linarith only [hg]
  have hd := a.degree
  have h₁ := a.front
  have h₂ := a.back
  norm_num [Lines.A,Lines.B] at h₁ h₂
  have hl : degreeG P ≤ 185 ∧ degreeI P ≤ 1270 ∧ degreeJ P ≤ 16480 := by
    have he := a.wide
    have hs := mul_le_mul_of_nonneg_right he h₀
    have ht := mul_le_mul_of_nonneg_right he hi
    have hu := mul_le_mul_of_nonneg_right he hj
    constructor
    · linarith only [ht,h₁,a.left,hd,hs,hi]
    constructor
    · linarith only [ht,h₁,a.left,hd,hs,h₀]
    linarith only [hu,h₂,a.right,hd,hs,h₀]
  have hm : (planeA F:ℚ) ≤ 11000 ∧ (planeA F:ℚ)*degreeG P ≤ 11800*93 := by
    by_cases h : 500 ≤ planeA F
    · have hx : (planeA F:ℚ) ≤ 11000 ∧ degreeG P ≤ 93 := by
        have he := a.wide
        have hs := mul_le_mul_of_nonneg_right he h₀
        have hu := mul_le_mul_of_nonneg_right he hj
        constructor <;> linarith only [hu,h₂,a.second (p.back h),hd,hs,h₀,hj,ha]
      exact ⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
    have hz : (planeA F:ℚ) ≤ 500 := by exact_mod_cast (show planeA F ≤ 500 by omega)
    exact ⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
  refine ⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
    by exact_mod_cast hm.1,?_,hl.1⟩
  by_cases h : 18 ≤ planeB F
  · have hs := mul_le_mul_of_nonneg_right a.size h₀
    have ht := mul_le_mul_of_nonneg_right a.size hi
    have hf := a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
    have hu : (planeB F:ℚ) ≤ 2000 := by linarith only [hb,hf,h₁,ht,hd,hs,h₀]
    exact_mod_cast hu
  omega

end PeakFence
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section.PeakFence
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {φ : Phase}

theorem proper (a : PeakFence r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (hn : ParentProbe P F)
    (pk : Packet72 g w t h) (tc : Tuning72 φ h) (pr : φ.L ≤ 72936)
    (sub : Γ ⊆ t) (hon : On g w P Γ) (cnt : r.N*Census.scale ≤ Γ.card)
    (high : val 6000000*r.H < r.N) :
    (r.N ≤ val 8400*(r.H+35)*r.H) ∨
    ((Iris71.Geo.Classified .full P ∨ Iris71.Geo.Classified .front P) ∧
      ∀ x ≥ r.H, r.N ≤ val 157*(x+38)^2*r.H) := by
  obtain ⟨b,_,_,ht⟩ := a.bound hv p hy
  have hf := a.front
  norm_num [Lines.B] at hf
  have hg := a.degree
  have h₀ : 0 ≤ degreeG P := by linarith only [b.one]
  have h₁ := mul_le_mul_of_nonneg_right a.size h₀
  have h₂ := mul_le_mul_of_nonneg_right a.size b.front
  have hm : 11/2*degreeG P ≤ r.H := by linarith only [hf,hg,h₁,h₂,b.front]
  have he : degreeI P ≤ 115/100*(r.H-11/2*degreeG P) := by
    linarith only [hf,hg,h₁,h₂,b.front]
  have room' (h : 15386/1000 ≤ E) : AxisRoom (degreeG P) (degreeI P) r.H := by
    have hs := mul_le_mul_of_nonneg_right h h₀
    have hu := mul_le_mul_of_nonneg_right h b.front
    refine ⟨b.one,b.front,?_,?_⟩ <;> linarith only [hf,hg,hs,hu,h₀,b.front]
  have rd := axis_read_high a.par p hy (by by_cases hf : planeY F = 1 <;> [exact .inr (hx hf);omega])

  by_cases h : 2 ≤ planeY F ∨ 6 ≤ planeX F
  · have hc := p.full (h.imp_right fun u => Or.inl ⟨hy,u⟩)
    have hv' : degreeG P ≤ 23 := by
      linarith only [mul_le_mul_of_nonneg_right a.wide h₀,a.full hc,hg]
    have hfc := p.fee_le a.par.size
    have hy' := (Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hfc
    have hx' : θ*(planeX F:ℚ) ≤ degreeG P+1 := by
      unfold Plane.fee at hfc
      linarith only [hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
    have hk : (degreeG P+1)/θ ≤ 90 := by rw [θ];linarith only [hv']
    have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) hk)
    exact .inr ⟨.inl hc,fun _ h => (room' a.wide).large b.seedB hs h⟩
  have hx' : θ*(planeX F:ℚ) ≤ 2 := by
    unfold θ
    linarith only [show (planeX F:ℚ) ≤ 5 by exact_mod_cast (show planeX F ≤ 5 by omega)]
  have hy' : (planeY F:ℚ)+1 ≤ 2 := by rw [show planeY F = 1 by omega];norm_num
  have hk : 2/θ ≤ 90 := by norm_num [θ]
  by_cases hb : planeB F ≤ 18
  · exact .inl (axis_base b.one hm he (by exact_mod_cast hb)
      (cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_tall b.one ht) hx' hy' hk)))
  have hc := p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
  have hv' : degreeG P ≤ 82 := by
    have li : (18:ℚ) ≤ planeB F := by exact_mod_cast (show 18 ≤ planeB F by omega)
    linarith only [a.first hc,mul_le_mul_of_nonneg_right a.wide h₀,
      mul_le_mul_of_nonneg_right a.wide b.front,hg,hf,b.seedB,li]
  have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one hv') hx' hy' hk)
  exact .inr ⟨.inr hc,fun _ h => (room' a.wide).medium b.seedB hs h⟩
end Iris71.Certificate.Corridor.Section.PeakFence
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : QuotePanel}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

theorem PeakFence.floors (a : PeakFence r P E) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) :
    floorG E (planeX F) (planeY F) ≤ r.G ∧
    Port.height E (planeX F) (planeY F) (planeB F) Lines.B ≤ r.H ∧
    Port.height E (planeX F) (planeY F) (planeA F) Lines.A ≤ r.J := by
  have he : 0 ≤ E := by linarith only [a.size]
  have hg : floorG E (planeX F) (planeY F) ≤ r.G :=
    (mul_le_mul_of_nonneg_left (p.fee_le a.par.size) he).trans a.degree.ge
  have h₁ : 2*Plane.a θ*(planeB F:ℚ) ≤ degreeI P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerI a.par.prime a.par.size hv)
  have h₂ : 2*Plane.a θ*(planeA F:ℚ) ≤ degreeJ P := by
    rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a;ring]
    exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
      (by norm_num [θ])).trans (p.lowerJ a.par.prime a.par.size hv)
  refine ⟨hg,?_,?_⟩
  · have hh := (mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
    norm_num [Port.height,Lines.B] at hh ⊢
    linarith only [hg,hh]
  have hh := (mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
  norm_num [Port.height,Lines.A] at hh ⊢
  linarith only [hg,hh]

end Iris71.Certificate.Corridor.Section
end

namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
def Last (i : Bin) : Prop :=
  let b := (venue i).core.sheet
  (b.row b.n).C ≤ 1200*unit ∧ (b.row b.n).G ≤ 350*unit

private theorem added {i : Bin} {l : List Bin}
    (h : Last i) (t : ∀ j ∈ l, Last j) : ∀ j ∈ i::l, Last j := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

theorem last : ∀ i ∈ bp0 :: peakLane, Last i := by
  exact
    added (i:=bp0) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp1) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp2) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp3) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp4) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp5) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp6) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp7) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp8) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp9) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp10) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp11) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp12) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp13) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp14) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp15) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp16) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp17) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp18) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp19) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp20) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp21) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp22) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp23) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp24) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp25) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp26) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp27) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp28) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp29) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp30) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp31) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp32) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp33) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp34) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp35) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp36) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp37) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp38) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp39) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp40) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp41) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp42) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp43) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp44) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp45) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp46) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp47) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp48) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp49) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp50) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp51) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp52) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp53) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp54) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp55) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp56) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp57) (by unfold Last;dsimp only;decide +kernel) <|
    added (i:=bp58) (by unfold Last;dsimp only;decide +kernel) <|
    fun _ h => by simp at h
end Iris71.Certificate.Corridor.Auction.Peak
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {P : Ideal R} {F : R} {d : ℕ} {E : ℚ} {g : Decoders} {w : K} {t : Finset K}
variable {e : Entry} {c : Children N C i j} {a : Bounds}

theorem Batch.payPeak (u : Batch c g w t E e) (s : Selection N G C E L f (bp0::peakLane) i j)
    (frame : Sheets.Frame p.sheet.law.phase E) (tune : Tuning72 p.sheet.law.phase h)
    (pk : Packet72 g w t h) (ht : i.hi ≤ 8420) (hM : 5411000 ≤ M)
    (srv : Service g w t N C i j E p)
    (hc : Edge72.Checks p.sheet.law.tax) (he : 0 ≤ e.N)
    (through : ∀ J ∈ u.nodes, P ≤ J) (pl : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hq : Plane.fee θ (planeX F) (planeY F)/θ+1 ≤ a.tick)
    (hx : val a.z*e.N ≤ Lines.B*Plane.fee θ (planeX F) (planeY F)) :
    p.sheet.law.AxisPaid a e := by
  apply u.axisPay srv he
  intro J hj hd r hr m hm hm' z hz
  have π := u.peakPanel s frame tune pk ht hM hj hd hr.1
  have hvalid := c.valid J (u.some hj)
  rw [hd] at hvalid
  have hp : Surface J := (hvalid.resolve_left (by simp)).2
  have cart := Sheets.cartesianPeak (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk tune frame
    (u.subset J hj) (u.onCurve J hj)
  have h₀ := π.reads pl.prime (through J hj pl.mem) pl.free hy
  let B := surfaceSheet J π.size.le (u.fibre J).card
  have hq' := Edge72.sheet (z:=min e.N B.N) h₀ frame cart hr (by exact_mod_cast pl.xy)
    (by exact_mod_cast hy) (surfaceN_nn (projected_dimension π.prime π.size π.seeds true).le)
    (projected_N π.prime π.size π.seeds true) rfl hq (min_le_right _ _) (le_min he B.samples)
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (val_nn a.z)).trans hx) hc hm hm' hz
  unfold Sheets.Card.q at hq'
  unfold Children.samples Children.loss Children.pay
  rw [hd,if_pos rfl,u.time J hj]
  change _ ≤ (e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
  rw [←mul_div_assoc]
  exact hq'

namespace Peak
private theorem more {i : Bin} {l : List Bin}
    (h : Edge72.Pass 0 (venue i).panel) (t : ∀ j ∈ l, Edge72.Pass 0 (venue j).panel) :
    ∀ j ∈ i::l, Edge72.Pass 0 (venue j).panel := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

set_option maxHeartbeats 36000000 in
theorem physical : ∀ i ∈ bp0 :: peakLane, Edge72.Pass 0 (venue i).panel := by
  exact
    more (i:=bp0) (by decide +kernel) <|
    more (i:=bp1) (by decide +kernel) <|
    more (i:=bp2) (by decide +kernel) <|
    more (i:=bp3) (by decide +kernel) <|
    more (i:=bp4) (by decide +kernel) <|
    more (i:=bp5) (by decide +kernel) <|
    more (i:=bp6) (by decide +kernel) <|
    more (i:=bp7) (by decide +kernel) <|
    more (i:=bp8) (by decide +kernel) <|
    more (i:=bp9) (by decide +kernel) <|
    more (i:=bp10) (by decide +kernel) <|
    more (i:=bp11) (by decide +kernel) <|
    more (i:=bp12) (by decide +kernel) <|
    more (i:=bp13) (by decide +kernel) <|
    more (i:=bp14) (by decide +kernel) <|
    more (i:=bp15) (by decide +kernel) <|
    more (i:=bp16) (by decide +kernel) <|
    more (i:=bp17) (by decide +kernel) <|
    more (i:=bp18) (by decide +kernel) <|
    more (i:=bp19) (by decide +kernel) <|
    more (i:=bp20) (by decide +kernel) <|
    more (i:=bp21) (by decide +kernel) <|
    more (i:=bp22) (by decide +kernel) <|
    more (i:=bp23) (by decide +kernel) <|
    more (i:=bp24) (by decide +kernel) <|
    more (i:=bp25) (by decide +kernel) <|
    more (i:=bp26) (by decide +kernel) <|
    more (i:=bp27) (by decide +kernel) <|
    more (i:=bp28) (by decide +kernel) <|
    more (i:=bp29) (by decide +kernel) <|
    more (i:=bp30) (by decide +kernel) <|
    more (i:=bp31) (by decide +kernel) <|
    more (i:=bp32) (by decide +kernel) <|
    more (i:=bp33) (by decide +kernel) <|
    more (i:=bp34) (by decide +kernel) <|
    more (i:=bp35) (by decide +kernel) <|
    more (i:=bp36) (by decide +kernel) <|
    more (i:=bp37) (by decide +kernel) <|
    more (i:=bp38) (by decide +kernel) <|
    more (i:=bp39) (by decide +kernel) <|
    more (i:=bp40) (by decide +kernel) <|
    more (i:=bp41) (by decide +kernel) <|
    more (i:=bp42) (by decide +kernel) <|
    more (i:=bp43) (by decide +kernel) <|
    more (i:=bp44) (by decide +kernel) <|
    more (i:=bp45) (by decide +kernel) <|
    more (i:=bp46) (by decide +kernel) <|
    more (i:=bp47) (by decide +kernel) <|
    more (i:=bp48) (by decide +kernel) <|
    more (i:=bp49) (by decide +kernel) <|
    more (i:=bp50) (by decide +kernel) <|
    more (i:=bp51) (by decide +kernel) <|
    more (i:=bp52) (by decide +kernel) <|
    more (i:=bp53) (by decide +kernel) <|
    more (i:=bp54) (by decide +kernel) <|
    more (i:=bp55) (by decide +kernel) <|
    more (i:=bp56) (by decide +kernel) <|
    more (i:=bp57) (by decide +kernel) <|
    more (i:=bp58) (by decide +kernel) <|
    fun _ h => by simp at h
end Peak
end Iris71.Certificate.Corridor.Auction
end
end
