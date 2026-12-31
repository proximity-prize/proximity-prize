import ProximityPrize.SubmissionLower.SummitSupport7114
import ProximityPrize.SubmissionLower.SummitAllocation7114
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
variable {i j : Iris71.Certificate.Corridor.Bin} {p : QuotePanel}
variable {a b : Iris71.Certificate.Interval.TermsB E} {a₀ b₀ : Iris71.Certificate.Interval.Terms E}
variable {xx : ℕ → ℕ} {P : Ideal R}
variable {I : Finset (Ideal R)} {row : Ideal R → Entry} {ax : Ideal R → Bool}
variable {v : Family}

theorem Register.tickPeak {ls : List Iris71.Certificate.Corridor.Bin} (reg : Register N C E i I ax row) (hp : P ∈ I) (hn : P ≠ ⊥)
    (s : Selection N G C E L f ls i j)
    (hc : TickBookB M i p.sheet a b xx) (hx : PayTable L 8192 100000000 (maxClock i xx))
    (inv : Lens.Invoices a.g.toMotion I id (fun J => (row J).N))
    (hga : a.g.toMotion = a₀.g) (hha : a.h.toMotion = a₀.h)
    (hgb : b.g.toMotion = b₀.g) (hhb : b.h.toMotion = b₀.h)
    (ra : a.g.gain ≤ 1) (rah : a.h.gain ≤ 1) (rb : b.g.gain ≤ 1) (rbh : b.h.gain ≤ 1)
    (hg : Gates72 a₀) (fg : a.g.f = 3/100) (fh : a.h.f = 303/10000)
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
  have sv := hv.screens (D:=b₀) (by rw [←hgb]; exact hc.highG) (by rw [←hhb]; exact hc.highH)
  have right : secondProjection.lens.Compatible b.h.toMotion E :=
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
        have src := single.tightB sho Lens.flight_thin b.gm b.gc
          (hz (F:=b.g.toMotion) hc.limit hc.budget) Entry.G (baseProjection.rebate_freeB rb) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.jet _ hp hn,by rw [hgb]; exact sv.1 hu,?_⟩
            rw [hc.fg];exact cost.1)
        exact AtTickB.singleB (p:=p.sheet) (j:=j) hc.full hx (sho.tightBaseB s.located.lower src) here hj ht hG
    exact val_nn _
  · change (if v.strongH then (row P).H else 0) ≤ _
    split
    · next hu =>
        have src := single.tightB sho (Lens.project_thin firstProjection) b.hm b.hc
          (hz (F:=b.h.toMotion) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.H
          (firstProjection.lens.rebate_freeB rbh) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.first _ hp hn,by rw [hhb]; exact sv.2.1 hu,?_⟩
            rw [hc.fh];exact cost.2.1)
        exact AtTickB.singleB (p:=p.sheet) (j:=j) hc.strong hx (sho.tightLeftB s.located.lower src) here hj ht hH'
    exact val_nn _
  · change (if v.strongJ then (row P).J else 0) ≤ _
    split
    · next hu =>
        have src := single.tightB sho (Lens.project_thin secondProjection) b.hm right
          (hz (F:=b.h.toMotion) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.J
          (secondProjection.lens.rebate_freeB rbh) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.second _ hp hn,by rw [hhb]; exact sv.2.2 hu,?_⟩
            rw [hc.fh];exact cost.2.2)
        exact AtTickB.singleB (p:=p.sheet) (j:=j) hc.strong hx (sho.tightRightB s.located.lower src) here hj ht hJ'
    exact val_nn _
  · change (if v.useG then (row P).G else 0) ≤ _
    split
    · next hu =>
        have src := single.tightB sho Lens.flight_thin a.gm a.gc
          (hz (F:=a.g.toMotion) rfl rfl) Entry.G (baseProjection.rebate_freeB ra) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.jet _ hp hn,by rw [hga]; exact mv.1 hu,?_⟩
            rw [fg];exact cost.1)
        exact AtTickB.singleB (p:=p.sheet) (j:=j) hc.weak hx (sho.tightBaseB s.located.lower src) here hj ht hG
    exact val_nn _
  · change (if v.useH then (row P).H else 0) ≤ _
    split
    · next hu =>
        have src := single.tightB sho (Lens.project_thin firstProjection) a.hm a.hc
          (hz (F:=a.h.toMotion) (a.limits.trans rfl) (a.amount.trans rfl)) Entry.H
          (firstProjection.lens.rebate_freeB rah) (by
            intro J hJ _
            have eJ : J = P := mem_singleton.mp hJ
            subst J
            refine ⟨hn,reg.first _ hp hn,by rw [hha]; exact mv.2 hu,?_⟩
            rw [fh];exact cost.2.1)
        exact AtTickB.singleB (p:=p.sheet) (j:=j) hc.half hx (sho.tightLeftB s.located.lower src) here hj ht hH'
    exact val_nn _
end Iris71.Geo
end

section EchoPeakLift
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial Module Submodule Finset
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}

theorem cross_totalPeak {C : Finset (Ideal R)}
    (has : ∀ J ∈ C, J.IsPrime ∧ P ≤ J ∧ image twist P ≤ J ∧ dim J = 1)
    (hN : (∑ J ∈ C, lineN J) ≤ degreeG P * degreeJ P / Link.c θ)
    (hR : (∑ J ∈ C, lineR J) ≤ degreeG P * degreeJ P / Link.c θ)
    (hY : (∑ J ∈ C, mixed J [«Y»]) ≤ 88024*degreeJ P*degreeJ P / Link.c θ)
    (hg : degreeG P ≤ 425) (hj : degreeJ P ≤ 247000) (hr : 0 ≤ degreeJ P)
    (g : Decoders) (s : K) (Γ : Finset K) :
    (∑ J ∈ C, ((taken g s Γ J).card:ℚ)) ≤
      (Census.p+1)*degreeG P * degreeJ P / Link.c θ + 7*degreeJ P^2 / Link.c θ := by
  have h₀ : degreeG P * degreeJ P / Link.c θ < Census.p := by
    have hu := mul_le_mul hg hj hr (by norm_num : (0:ℚ) ≤ 425)
    norm_num [Link.c,θ,Census.p]
    linarith only [hu]
  have h (J : Ideal R) (h : J ∈ C) : ((taken g s Γ J).card:ℚ) ≤
      Census.p*lineN J+lineR J + 7*lineH J := by
    obtain ⟨hp,_,_,hd⟩ := has J h
    exact cross hp hd ((single_le_sum (f:=lineR)
      (fun j h' => opposite_nn (has j h').2.2.2) h).trans_lt (hR.trans_lt h₀))
      (taken_on g s Γ J)
  apply (sum_le_sum h).trans
  simp only [sum_add_distrib,←mul_sum,lineH,←sum_div]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hN
    (show 0 ≤ Census.p by norm_num [Census.p])) hR)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY
      (show (0:ℚ) ≤ 88024 by norm_num)) (show (0:ℚ) ≤ 7 by norm_num))).trans
  exact le_of_eq (by ring)

theorem Data.incidencePeak (e : Data P F) (hi : degreeI P = 0)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a)
    (hg : degreeG P ≤ 425) (hj : degreeJ P ≤ 247000) (hr : 0 ≤ degreeJ P)
    (hz : On g s P Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * ((Γ.card:ℚ) -
      ((Census.p+1)*degreeG P * degreeJ P / Link.c θ + 7*degreeJ P^2 / Link.c θ)) ≤
      (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a / Plane.a θ := by
  have hp := e.host
  obtain ⟨U,hU⟩ := ledger hp e.base hi j
  have hq := parent hp
  obtain ⟨C,hC,covers,hN,hR,hY⟩ := Pairing.incidence hp hq hi ((degree_j hp.size).trans hi)
  rw [degree_i hp.size] at hN hY
  rw [degree_g hp.size] at hR
  have hd := cross_totalPeak hC hN hR hY hg hj hr g s Γ
  apply le_trans _ (e.sheet_total hU pk ht hΓ hw h₀)
  apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
  have hs := samples hp e.base pk ht hΓ hz
  have hu : Γ ⊆ C.biUnion (taken g s Γ) ∪ U.biUnion (taken g s Γ) := by
    intro z hzg
    rcases covers (point g s z) (mem_zeroLocus_iff.mpr (hz z hzg))
      (mem_zeroLocus_iff.mpr (hs z hzg)) with ⟨J,hj,hj'⟩|⟨M,h₁,h₂,h₃,h₄,h₅⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨J,hj,mem_filter.mpr
        ⟨hzg,mem_zeroLocus_iff.mp hj'⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨M,hU.all M ⟨h₁,sup_le h₂ h₃,h₄⟩,
      mem_filter.mpr ⟨hzg,mem_zeroLocus_iff.mp h₅⟩⟩)
  have hcard : (Γ.card:ℚ) ≤ (∑ J ∈ C, ((taken g s Γ J).card:ℚ)) +
      (∑ M ∈ U, ((taken g s Γ M).card:ℚ)) := by
    exact_mod_cast (card_le_card hu).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  linarith only [hd,hcard]

theorem Data.chargePeak (e : Data P F) (hi : degreeI P = 0)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a)
    (hg : degreeG P ≤ 425) (hj : degreeJ P ≤ 247000) (hr : 0 ≤ degreeJ P)
    (hz : On g s P Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ) :
    reciprocal (c.L₂ * degreeG P) * ((Γ.card:ℚ) - (planeX F:ℚ)^2 -
      ((Census.p+1)*degreeG P * degreeJ P / Link.c θ + 7*degreeJ P^2 / Link.c θ)) ≤
      (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a / Plane.a θ := by
  let Λ := Echo.excluded P g s Γ
  have hs : Γ \ Λ ⊆ Γ := sdiff_subset
  apply le_trans _ (e.incidencePeak hi j hg hj hr (fun z hx => hz z (hs hx)) pk ht (hs.trans hΓ) hw ?_)
  · apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
    refine sub_le_sub ?_ le_rfl
    have hh : (Γ.card:ℚ) ≤ ((Γ \ Λ).card:ℚ)+Λ.card := by
      exact_mod_cast (card_le_card (show Γ ⊆ (Γ \ Λ) ∪ Λ by
        intro z hz; by_cases hu : z ∈ Λ <;> simp [hu,hz])).trans (card_union_le _ _)
    exact sub_le_iff_le_add.mpr (hh.trans (add_le_add_right (e.excluded pk ht hΓ) _))
  intro z hz J hj hd hl he hn hu hst
  exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,J,hj,hd,hl,he,hn,hst,hu⟩)

end Iris71.Geo.Echo
end
end EchoPeakLift

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Echo Iris71.Height
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel} {H : Raw}

structure LidsPeak72 (r : Entry) (P : Ideal R) : Prop where
  full : Iris71.Geo.Classified .full P → r.G ≤ 425 ∧ r.H ≤ 640 ∧ r.J ≤ 640
  front : Iris71.Geo.Classified .front P → r.H ≤ 640
  back : Iris71.Geo.Classified .back P → r.J ≤ 640

theorem lidsPeak (he : Peak.EndsPeak72 b) (o : OpenGroup b r) (caps : Live72.AllGrades72 b P r) :
    LidsPeak72 r P := by
  have ht := o.2.1.le.trans (val_le.mpr he.1)
  have hg : Dual.val (b.sheet.row b.sheet.n).G ≤ 425 :=
    (val_le.mpr he.2.1).trans (by norm_num [Dual.val,Dual.unit,rat])
  have hh : Dual.val (b.sheet.row b.sheet.n).H ≤ 640 :=
    (val_le.mpr he.2.2).trans (by norm_num [Dual.val,Dual.unit,rat])
  constructor
  · intro h
    have u := caps .full h (by simp) _ le_rfl ht
    exact ⟨u.1.trans hg,u.2.1.trans hh,u.2.2.1.trans hh⟩
  · intro h
    exact (caps .front h (by simp) _ le_rfl ht).2.1.trans hh
  · intro h
    exact (caps .back trivial (fun _ => h) _ le_rfl ht).2.2.1.trans hh

namespace Live72
variable (q : Live72 g w t Γ h P r)
include q

theorem narrowGraphPeak (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (v : InGraph P F H) (lid : LidsPeak72 r P) (hy : planeY F = 1)
    (hx : planeX F ≤ 5) : False := by
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hu : (planeB F:ℚ) ≤ 15907 := by
    by_cases hh : 18 ≤ planeB F
    · have hl := lid.front (p.front hy.ge (.inl ⟨hy.ge.trans p.xy,hh⟩))
      have hc := (plane_base hp hv p).trans q.first
      norm_num [Plane.a,θ,Lines.B] at hc
      linarith only [hc,hl,q.degrees.1]
    exact_mod_cast (show planeB F ≤ 15907 by omega)
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  have hl : 2*planeX F*(planeB F:ℚ) < p7000 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hu
      (Nat.cast_nonneg _) (by norm_num)).trans_lt (by norm_num [p7000])
  have hh := Pin.slice_price72 hp hv p v hy.ge hb hl q.data q.span q.subset q.cover
  have hm := Pin.pin_cap72 hp hv p v hy hx hu
  have hi := q.first
  have h₀ := q.high
  have hc := q.reserve
  norm_num [Dual.val,Dual.unit,rat] at h₀
  norm_num [Lines.B] at hi
  unfold Settlement.scale at hc
  linarith only [q.degrees.2.2.1,q.degrees.2.2.2,(p.one_le hp.size hy.ge).trans q.base,
    h₀,hi,hm,hc,hh,pow_le_pow_left₀ (Nat.cast_nonneg _) hx' 2]

theorem graphRoutePeak (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (v : InGraph P F H) (lid : LidsPeak72 r P)
    (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h)
    (hy : 1 ≤ planeY F) : Outlet72 b P r := by
  by_cases hx : planeX F ≤ 5 ∧ planeY F = 1
  · exact (q.narrowGraphPeak axis hv p hb v lid hx.2 hx.1).elim
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hg := (q.cuts hv p).2.2.2.2.2.2
  have fg : FixedGraph P :=
    ⟨F,_,_,_,d,_,_,p,(v.lift.fits p.free).polar p.xy hy,v.graph.law,v.graph.live⟩
  refine ⟨.full,p.full (by omega),by simp,ParentCase.curve (k:=13)
    ⟨axis,hv,by decide,by decide,rfl,hg,fun h => by omega,fun h => by omega,
      fun h => by omega,?_,fun h => by omega,fun h => by omega,fun h => by omega,fun _ => fg⟩⟩
  intro _
  have hg' : 0 < r.G := lt_of_lt_of_le (by norm_num [Dual.val,Dual.unit,rat]) hg
  have hy' : 0 < b.sheet.law.tax.g₁ := by rcases cfg.tier with ⟨_,e⟩|e <;> omega
  refine ⟨hy',graphPay (r:=r) cfg hg' q.front ?_⟩
  have hl : ∃ κ₀, Accurate72 κ₀ b.sheet.law.tax.g₁ ∧ (κ₀ = 65853 ∨ κ₀ = 65000 ∧ h ≤ 1643) := by
    rcases cfg.tier with ⟨hu,hq⟩|hq
    · exact ⟨65000,.inr ⟨rfl,hq⟩,.inr ⟨rfl,by have := ht.value;omega⟩⟩
    exact ⟨65853,.inl ⟨rfl,hq⟩,.inl rfl⟩
  obtain ⟨κ₀,t₀,hf⟩ := hl
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast ((q.cuts hv p).1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  obtain ⟨hi,hu,_,_,he⟩ := q.headroom axis hv p hb
  have hh := graph_count72 t₀ hf hx₀ hp hv p hy hb v.graph v.lift hi hu q.data q.span q.subset q.cover
  rw [(q.ordinary axis).1] at hh
  rw [←(q.ordinary axis).2.1]
  linarith only [hh,he]

theorem echoDuesPeak (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (e : Echo.Data P F) (v : InGraph P F H) (hg : r.G ≤ 425)
    {c : Tariff} (ht : Tuning72 c.phase h) (cfg : Numbers72 c)
    {κ₀ : ℕ} (hf : κ₀ = 65853 ∨ κ₀ = 65000 ∧ h ≤ 1643) :
    ∃ i j, Echo.Dues κ₀ c.phase r i j (Plane.fee θ (planeX F) (planeY F)) := by
  have hi : degreeI P = 0 := by
    have h₀ := e.law.linked_ratio e.host
    rw [e.second,Nat.cast_zero,zero_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt e.first))
  have hr : 0 < degreeJ P := (mul_pos (show 0 < 2*θ-θ^2 by norm_num [θ])
    (mul_pos (show (0:ℚ) < (↑(1:ℕ):ℚ) by norm_num)
      (show (0:ℚ) < planeA F by exact_mod_cast e.first))).trans_le (e.law.lowerJ e.host.prime e.host.size e.plane)
  have hu := q.second
  norm_num [Lines.A] at hu
  have hm : degreeJ P ≤ 142*r.J := by linarith only [hu,q.degrees.1,q.degrees.2.2.2]
  have hj : degreeJ P ≤ 247000 := by linarith only [hm,q.right]
  obtain ⟨f,i,j,A,k,he⟩ := graph_jet_exists e.host v.graph
  have hs : 0 ≤ staticFee slots (fromJet f) := area_pos ..
  have h₁ : 1 ≤ j := by
    by_contra! h'
    rw [k.degreeJ_eq,show j = 0 by omega,Nat.cast_zero,zero_mul] at hr
    exact lt_irrefl _ hr
  have h₂ : staticFee slots (fromJet f) ≤ 247000 := by
    rw [k.degreeJ_eq] at hj
    exact (le_mul_of_one_le_left hs (show 1 ≤ (j:ℚ) by exact_mod_cast h₁)).trans hj
  have hl : degreeJ P = r.reverse72 := (q.ordinary axis).2.2
  refine ⟨j,_,e.price.trans (q.ordinary axis).1.le,hs,Nat.cast_nonneg _,hl.symm.trans k.degreeJ_eq,?_,?_,?_⟩
  · exact q.count.trans (Tuned.large_static72 hf e.host k he (last_second k e.law e.first) h₂
      q.data q.span.high q.subset q.cover)
  · intro hsmall
    have h₀ := Tuned.static_tuned q.data total q.span k.prime (fixed_jet _) hsmall q.subset
      (fun z hz => q.cover z hz _ k.mem)
    have hb : Tuned.trimRate 84024 ≤ 16/10000 * Census.scale := by
      norm_num [Tuned.trimRate,V,Census.scale]
    have h₁ := (q.count.trans h₀).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hs 3))
    apply le_of_mul_le_mul_right _ Census.scale_pos
    rw [mul_right_comm (16/10000:ℚ)]
    exact h₁
  have ha := e.chargePeak hi k ((q.ordinary axis).1.le.trans hg) hj hr.le q.cover q.data ht q.subset cfg.weight
  rw [(q.ordinary axis).1,hl] at ha
  apply le_trans _ ha
  apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
  have hx := (q.cuts e.plane e.law).1
  have hx' := mul_le_mul hx (hx.trans (mul_le_mul_of_nonneg_left hg (by norm_num)))
    (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.1)
  have hj' := mul_le_mul hm hj hr.le (hr.le.trans hm)
  rw [hl] at hj'
  have hres := q.reserve
  norm_num [Link.c,θ,Settlement.scale,Census.scale] at hres ⊢
  linarith only [hx',hj',hres,q.front,q.degrees.2.2.1,q.degrees.2.2.2]

theorem echoRoutePeak (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (ha : 1 ≤ planeA F)
    (hb : planeB F = 0) (hy : 1 ≤ planeY F) (v : InGraph P F H) (lid : LidsPeak72 r P)
    (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h) :
    Outlet72 b P r := by
  have hp : Parent P false := by simpa only [axis] using q.parent
  obtain rfl := Pin.graph_one hp p v hy
  have hl : ∃ κ₀, SleepFee72 κ₀ b.sheet.law.tax.d₂ ∧ (κ₀ = 65853 ∨ κ₀ = 65000 ∧ h ≤ 1643) := by
    rcases cfg.quiet with ⟨hu,hq⟩|hq
    · exact ⟨65000,.inr ⟨rfl,hq⟩,.inr ⟨rfl,by have := ht.value;omega⟩⟩
    exact ⟨65853,.inl ⟨rfl,hq⟩,.inl rfl⟩
  obtain ⟨κ₀,t₀,hf⟩ := hl
  have sn (hn : ¬ Iris71.Geo.Classified .full P) : planeY F = 1 ∧ planeX F ≤ 5 := by
    by_contra hx
    exact hn (p.full (by omega))
  have small (hn : ¬ Iris71.Geo.Classified .full P) : r.G ≤ 3 :=
    (q.ordinary axis).1.symm.le.trans (Pin.G_cap hp p v (sn hn).1 (sn hn).2)
  have hg : r.G ≤ 425 := by
    by_cases hh : Iris71.Geo.Classified .full P
    · exact (lid.full hh).1
    exact (small hh).trans (by norm_num)
  have hx : (planeX F:ℚ) ≤ 2000 := by linarith only [hg,(q.cuts hv p).1]
  have hu := q.second
  norm_num [Lines.A] at hu
  have hj : degreeJ P ≤ 247000 := by linarith only [hu,q.degrees.1,q.right]
  have e : Echo.Data P F := ⟨hp,Echo.base_dim hp p v hb,hv,p,ha,hb,hy,by exact_mod_cast hx,
    (mul_le_mul hx hj (by rw [(q.ordinary axis).2.2];exact mul_nonneg (by norm_num [Lines.A]) (sub_nonneg.mpr q.back)) (by norm_num)).trans (by norm_num)⟩
  obtain ⟨i,j,hh⟩ := q.echoDuesPeak axis total e v hg ht cfg hf
  have loose : Loose72 r := ⟨q.degrees.1,(mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le,q.back⟩
  by_cases hf' : Iris71.Geo.Classified .full P
  · have fg : FixedGraph P :=
      ⟨F,_,_,_,1,_,_,p,(v.lift.fits p.free).polar p.xy hy,v.graph.law,v.graph.live⟩
    exact ⟨.full,hf',by simp,ParentCase.curve (k:=14)
      ⟨axis,hv,by decide,by decide,rfl,(q.cuts hv p).2.2.2.2.2.2,fun h => by omega,fun h => by omega,
        fun h => by omega,fun h => by omega,fun _ => (hh.bill loose).price loose t₀ cfg.linear,
        fun h => by omega,fun h => by omega,fun _ => fg⟩⟩
  exfalso
  refine (not_lt_of_ge (hh.low loose cfg.limit (e.one.trans (q.ordinary axis).1.le) (small hf') ?_)) q.wide
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast (sn hf').2
  norm_num [Plane.fee,θ,(sn hf').1]
  linarith only [hx']

theorem ordinaryRoutePeak (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (lid : LidsPeak72 r P) (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h) :
    Outlet72 b P r := by
  obtain ⟨hv,F,d,p⟩ := q.plane
  have hc := q.cuts hv p
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  have br := p.branch hp.prime (p.xy.trans_lt hx₀)
  by_cases hb : 1 ≤ planeB F
  · by_cases hy : 0 < planeY F
    · rcases br with hn|⟨H,v⟩
      · exact q.generalRoute axis hv p hb hn cfg ht
      exact q.graphRoutePeak axis hv p hb v lid cfg ht hy
    exact q.generalRoute axis hv p hb (fun hn => (hy hn).elim) cfg ht
  have hz : planeB F = 0 := by omega
  obtain ⟨ha,hy⟩ := hc.2.2.2.1.resolve_left hb
  rcases br with hn|⟨H,v⟩
  · exfalso
    by_cases hg : r.G ≤ 900
    · exact q.reverseSmall axis hv p ha hz hy hn cfg ht hg
    have hw : planeY F = 1 ∧ planeX F ≤ 5 := by
      by_contra h'
      exact hg ((lid.full (p.full (by omega))).1.trans (by norm_num))
    exact q.narrowDormant hv p ha hz hw.1 hw.2 (le_of_not_ge hg)
  exact q.echoRoutePeak axis total hv p ha hz hy v lid cfg ht

end Live72
end Iris71.Certificate.Corridor.Section
end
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

theorem peak_book {m : Peak.ManifestB} {p : Auction.Sheet}
    (ok : Peak.StampedB m i p) (hi : i.check = true) :
    TickBookB 11372577 i p billPeak0B strongPeakB m.widths := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,
    Trail.atTickB (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic strongPeakB.gv ok.strong,
    Trail.atTickB (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic strongPeakB.hv ok.high,
    Trail.atTickB (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic billPeak0B.gv ok.baseTick,
    Trail.atTickB (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic billPeak0B.hv ok.front,?_⟩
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
    baseProjection.Screen mZPeak P ∧ Weak.ZSite baseProjection mZPeakB P := by
  obtain ⟨F,d,p,y⟩ := (hv.directions peak_gates).1 h
  exact ⟨⟨F,d,p,le_trans (show mZPeak.Y ≤ billPeak.g.Y by norm_num [mZPeak,billPeak,mgPeak]) y⟩,
    Weak.ZSite.of_screen ⟨F,d,p,le_trans (show mZPeakB.gain*mZPeakB.Y ≤ billPeak.g.Y by
      norm_num [mZPeakB,mZPeak,billPeak,mgPeak]) y⟩⟩

theorem baseSite (hv : Admissible72 v P)
    (hg : v = .weak → Weak.Site baseProjection billPeakB.g P)
    (hr : (WithGrade R₀ v).g ≠ 0) : Weak.Site baseProjection billPeakB.g P := by
  have h : v.useG = true := by
    by_contra hn
    exact hr (by simp [WithGrade,Entry.g,hn])
  cases v with
  | full =>
    change Iris71.Geo.Classified .full P at hv
    rcases hv with h|⟨F,d,p,hy⟩
    · contradiction
    exact Weak.Site.of_screen ⟨F,d,p,le_trans (show billPeakB.g.gain*billPeakB.g.Y ≤ topRate by
      norm_num [billPeakB,mgPeakB,mgPeak,topRate]) hy⟩
  | weak => exact hg rfl
  | _ => contradiction

theorem chooseRaw (hp : P ≠ ⊥) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) (ha : AdmitGrade billPeak P (WithGrade R₀ v))
    (hg : (WithGrade R₀ v).g ≠ 0 → Weak.Site baseProjection billPeakB.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZPeak P ∧ Weak.ZSite baseProjection mZPeakB P)
    (u : Peak.Classified c (WithGrade R₀ v) z) : ChoiceAt c P R₀ := by
  refine ⟨v,z,fun he => (hp he).elim,ha,hg,?_,?_,u⟩
  · intro hz
    obtain ⟨he,hs,hzsite⟩ := values hz
    refine ⟨hp,he,hs,?_,hzsite⟩
    change 3/100*z ≤ R₀.N
    have hf := o.2.2.1
    norm_num [Dual.val,Dual.unit,rat] at hf
    linarith only [he,hf,h.low]
  change z ≤ 2*R₀.H
  by_cases hz : z = 0
  · rw [hz];exact mul_nonneg (by norm_num) h.height
  linarith only [h.low,(values hz).1]

theorem chooseFrom (hp : P ≠ ⊥) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) (hv : Admissible72 v P)
    (hg : v = .weak → Weak.Site baseProjection billPeakB.g P) {z : ℚ}
    (values : z ≠ 0 → z = R₀.G ∧ baseProjection.Screen mZPeak P ∧ Weak.ZSite baseProjection mZPeakB P)
    (u : Peak.Classified c (WithGrade R₀ v) z) : ChoiceAt c P R₀ :=
  chooseRaw hp o h (admitPeak hv o h) (baseSite hv hg) values u

def ordinaryPanel (c : Peak.Concert) : QuotePanel :=
  {c.panel with sheet := {c.core.sheet with book := fun x => {c.core.sheet.book x with fee := 0}}}

theorem noAxisCase (hp : P ≠ ⊥) (o : OpenGroup c.panel R₀)
    (h : Measured c.panel R₀) (hv : Admissible72 v P) (ok : c.panel.well = true)
    (obs : Observed c.panel (WithGrade R₀ v))
    (it : Item (ordinaryPanel c) (WithGrade R₀ v)) :
    ChoiceAt c P R₀ := by
  cases it with
  | free ht => exact (o.2.1.ne ht).elim
  | small hs =>
    have hn : v ≠ .weak := by
      intro he
      subst v
      cases hs with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    exact chooseFrom hp o h hv (fun he => (hn he).elim) (fun h => (h rfl).elim) (Peak.small obs ok hs)
  | @curve k hk =>
    have route := Peak.profile obs ok hk
    by_cases he : k = 10
    · subst k
      have hv' : v = .weak := hk.kind.trans (show face 10 = .weak from rfl)
      subst v
      have hg : AdmitGrade billPeak P (WithGrade R₀ .front) :=
        ⟨fun h => (h rfl).elim,(admitPeak hv o h).2⟩
      change Peak.Classified c (WithGrade R₀ .front) R₀.G at route
      exact chooseRaw hp o h hg (fun h => (h rfl).elim)
        (fun _ => ⟨rfl,fifthScreen hv rfl⟩) route
    rw [Peak.ordinaryGrade.other he] at route
    have hn : v ≠ .weak := by
      have hk' : v = face k := hk.kind
      rw [hk']
      simp [face,he]
      split_ifs <;> simp
    apply chooseFrom hp o h hv (fun h => (hn h).elim) _ route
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

open Iris71.Certificate.Interval Iris71.Dual Live72
theorem fullObservation {c : Peak.Concert} {v : Family} {u : Entry}
    (meas : Measured c.panel u) (side : val c.core.sheet.law.tax.s*u.Q ≤ u.H)
    (caps : AllGrades72 c.panel P u) (hv : Eligible72 v P) :
    Observed c.panel (WithGrade u v) :=
  ⟨meas.start,meas.stop,meas.count,meas.ceiling,meas.debit,meas.pay,side,meas.degree,
    meas.height,meas.other,meas.low,meas.half,meas.plain,caps v hv.1 hv.2⟩

theorem ordinaryPeak {tab : Layers (value 11372577)}
    (s : Selection N G C (15058/1000) tab 5135242 (bp0::peakLane) i j)
    (q : Regular N C i j g w₀ Γ Δ cut) (u : Ruling.Tuned.Agreement g w₀ Γ h)
    (hl : 1033 ≤ h) (hu : h ≤ 1165) (hn : 264940000000000000 = Γ.card)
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
  obtain ⟨v,hv,hb,cert⟩ := live.ordinaryRoutePeak (b:=panel) axis hn (lidsPeak prices.2 o caps) prices.1 tune
  have pay := Peak.service (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
  have paid : Service g w₀ Γ N C i j (15058/1000) panel := ⟨pay.lines,pay.face⟩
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
  ∀ {g w t h m}, Ruling.Tuned.Agreement g w t h → 264940000000000000 = t.card →
    1033 ≤ h → h ≤ 1165 → 827 ≤ m → m ≤ h →
    Catalog.Tight5 g w t h m → Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m →
    (∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) →
    ∀ {N : Net Ω (Fin 5)} {tab : Layers (value 11372577)} {i j : Bin},
    Selection N (3*h*15058) (3*h*1000) (15058/1000) tab 5135242 (bp0::peakLane) i j →
    (Settlement.mkFrame 11372577 15058 i j).safe (Settlement.peakCost i) →
    (∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0) →
    (∀ {F : R}, DivisorBox.Force N (gateTime j*Atlas71.Physical.factor (3*h*1000)) (3*h*1000) F → ¬ DivisorBox.Heavy F 4 1 0 6) →
    ∀ cut, Assignment N (3*h*1000) (gateTime j) g w t cut → ∀ P ∈ sponsors N (3*h*1000) i (keepOnly N (3*h*1000) i t cut) cut, P ≠ ⊥ →
      let a := postedRow N (3*h*1000) i Iris71.Certificate.Interval.billPeak (keepOnly N (3*h*1000) i t cut) cut P
      OpenGroup (Peak.venue i).panel a → isAxis P = true →
      Measured (Peak.venue i).panel a →
      Live72 g w t (fiber (keepOnly N (3*h*1000) i t cut) (home N (3*h*1000) i cut) P) h P a →
      AllGrades72 (Peak.venue i).panel P a → ChoiceAt (Peak.venue i) P a

open Iris71.Certificate.Interval
theorem groups_of_axes (f : PeakAxes) : PeakGroups := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe hits narrow cut chosen P hp hne r o
  let C := 3*h*1000
  let Δ := keepOnly N C i t cut
  let pick := choose N C i billPeak Δ cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
  have keep := chosen.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨chosen,ht,keep.sub,keep.ok⟩
  have ready := Peak.all_ready i s.located.row
  have reg := q.register (15058/1000) pick s.located.gap
  have inv := q.invoices u hn ⟨by omega,by omega⟩ (d:=76133) (.inl ⟨by omega,rfl⟩) mgPeak
    (by norm_num [mgPeak])
    (by norm_num [Ruling.Tuned.trimRate,Iris71.Dual.V,mgPeak,Settlement.scale])
    (15058/1000) pick
  have pay := Peak.service (g:=g) (w:=w) (t:=t) (h:=h) u hl hu s
  have meas : Measured (Peak.venue i).panel r := q.measuredPeak (D:=billPeak) s hn ready.stop ready.high hp pay
  have live := q.livePeak hl s peak_limits u ⟨by omega,by omega⟩ (by norm_num) hp hne o
  obtain ⟨d,ok⟩ := Peak.enrolled i s.located.row
  have tc := peak_book ok s.located.valid
  have coins := Peak.expandedPeak s.survey s.located ok.clock
  have caps : AllGrades72 (Peak.venue i).panel P r := by
    intro v hv hb
    exact reg.tickPeak (a₀ := billPeak) (b₀ := strongPeak) hp hne s tc coins inv rfl rfl rfl rfl
      (by norm_num [billPeak0B,mg0PeakB]) (by norm_num [billPeak0B,mhPeakB])
      (by norm_num [strongPeakB,mGPeakB]) (by norm_num [strongPeakB,mHPeakB])
      peak_gates rfl rfl ⟨hv,hb⟩ o meas.low
  cases he : isAxis P with
  | false => exact ordinaryPeak s q u hl hu hn hp hne he o meas live caps
  | true => exact f u hn hl hu hs hm h5 h6 lift s safe hits narrow cut chosen P hp hne o he meas live caps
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
  wide : 15058/1000 ≤ E
  full : Iris71.Geo.Classified .full P → r.G ≤ 425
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
        constructor <;> linarith only [hu,h₂,a.second (p.back h),hd,hs,h₀,hg,hj,ha]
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

private theorem axis_rate_full84 {v : ℚ} (hv : 1 ≤ v) (ha : v ≤ 84) :
    AxisRate (v/Plane.a θ) (34*v) := by
  rw [show v/Plane.a θ = 1/Plane.a θ*v by ring]
  apply axis_rate hv ha <;> norm_num [Plane.a,θ,reciprocal,max_def,min_def]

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
  have room' (h : 15058/1000 ≤ E) : AxisRoom (degreeG P) (degreeI P) r.H := by
    have hs := mul_le_mul_of_nonneg_right h h₀
    have hu := mul_le_mul_of_nonneg_right h b.front
    refine ⟨b.one,b.front,?_,?_⟩ <;> linarith only [hf,hg,hs,hu,h₀,b.front]
  have rd := axis_read_high a.par p hy (by by_cases hf : planeY F = 1 <;> [exact .inr (hx hf);omega])

  by_cases h : 2 ≤ planeY F ∨ 6 ≤ planeX F
  · have hc := p.full (h.imp_right fun u => Or.inl ⟨hy,u⟩)
    have hv' : degreeG P ≤ 283/10 := by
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
  have hv' : degreeG P ≤ 84 := by
    have li : (18:ℚ) ≤ planeB F := by exact_mod_cast (show 18 ≤ planeB F by omega)
    linarith only [a.first hc,mul_le_mul_of_nonneg_right a.wide h₀,
      mul_le_mul_of_nonneg_right a.wide b.front,hg,hf,b.seedB,li]
  have hs := cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full84 b.one hv') hx' hy' hk)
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
  (b.row b.n).C ≤ 1200*unit ∧ (b.row b.n).G ≤ 425*unit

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
    fun _ h => by simp at h
end Peak
end Iris71.Certificate.Corridor.Auction
end
end
