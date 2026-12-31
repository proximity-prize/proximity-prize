import ProximityPrize.SubmissionLower.MassCap
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel} {H : Raw}
variable (q : Live72 g w t Γ h P r)
include q

private theorem zeroSecond (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (ha : 1 ≤ planeA F) (hb : planeB F = 0)
    (hy : planeY F = 1) (hx : planeX F ≤ 6) (v : InGraph P F H) : r.H ≤ 35 := by
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hi : degreeI P = 0 := by
    have h₀ := p.linked_ratio hp
    rw [hb,Nat.cast_zero,zero_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha))
  have hg : degreeG P ≤ 4 := by
    have h₁ := p.invariant_price hp.prime hp.size hp.seeds
      ((v.lift.fits p.free).polar p.xy hy.ge) v.graph.law v.graph.live
    have hd := p.degree_one hp.prime hp.size ((v.lift.fits p.free).polar p.xy hy.ge) v.graph.law v.graph.live
    have hx' : (planeX F:ℚ) ≤ 6 := by exact_mod_cast hx
    rw [p.exactG hp.size]
    norm_num [Plane.curveFee,Plane.fee,Plane.area,θ,hy,hd] at h₁ ⊢
    linarith only [h₁,hx']
  have hf := (q.ordinary axis).2.1
  norm_num [Lines.B] at hf
  linarith only [hi,hg,hf,(q.ordinary axis).1]

/-- Keep the fifth-degree probe on the weak route. On the other routes
    expose the height cap before the change of grade. -/
theorem poolRoute (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (lid : Lids72 r P) (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h) :
    ∃ v : Family, Admissible72 v P ∧ (v = .back → Iris71.Geo.Classified .back P) ∧
      ParentCase b (WithGrade r v) P ∧
      (PoolCap P r.H → (v = .front → r.H ≤ 98) ∧ (v = .full → r.H ≤ 35)) := by
  obtain ⟨v,hv,hb,cert⟩ := q.ordinaryRoute axis total lid cfg ht
  by_cases ok : PoolCap P r.H → (v = .front → r.H ≤ 98) ∧ (v = .full → r.H ≤ 35)
  · exact ⟨v,hv,hb,cert,ok⟩
  have high : 35 < r.H := lt_of_not_ge (fun hz => ok (fun _ => ⟨fun _ => by linarith,fun _ => hz⟩))
  have cap : PoolCap P r.H := by by_contra h₀; exact ok (fun h₁ => (h₀ h₁).elim)
  obtain ⟨hd,F,d,p⟩ := q.plane
  obtain ⟨hy,hx,_,_,pos⟩ := q.escapeShape hd p (cap.resolve_left high.not_ge)
  have hp : Parent P false := by simpa only [axis] using q.parent
  have br := p.branch hp.prime (p.xy.trans_lt (hx.trans_lt (by decide)))
  have hc := q.cuts hd p
  by_cases hbp : 1 ≤ planeB F
  · have hn : ParentProbe P F := br.resolve_right (by
      rintro ⟨_,j⟩
      exact q.narrowGraph axis hd p hbp j lid hy (pos hbp))
    by_cases hx' : planeX F ≤ 4
    · exfalso
      apply ok
      refine fun _ => ⟨fun _ => q.smallPlane hd p hx' hbp cap,?_⟩
      intro he
      subst v
      rcases (show Iris71.Geo.Classified .full P from hv) with he|⟨f,e,pe,hf⟩
      · contradiction
      have h₀ : topRate ≤ intrinsic f := hf
      have h₁ := h₀.trans (intrinsic_dvd ((pe.test F p.free).mp p.mem) p.prime.ne_zero)
      have h₂ : (planeX F:ℚ) ≤ 4 := by exact_mod_cast hx'
      rw [p.intrinsic_eq,hy,topRate,Dual.V] at h₁
      linarith only [h₁,h₂]
    obtain ⟨_,c⟩ := q.trial axis hd p hbp hn cfg ht
    have h₀ := (mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le
    refine ⟨.weak,⟨F,d,p,hy.ge,by omega,hbp⟩,by simp,ParentCase.curve (k:=10)
      ⟨axis,hd,by decide,by decide,rfl,hc.2.2.2.2.2.2,?_,fun h => by omega,
        fun h => by omega,fun h => by omega,fun h => by omega,
        fun _ => ⟨F,d,p,hn,hy,hx⟩,fun h => by omega,fun h => by omega⟩,by simp⟩
    exact fun _ _ hl => cfg.low_bound_5 h₀ q.front (c.cut_5 (pos hbp) hy) hl
  have hb' : planeB F = 0 := by omega
  obtain ⟨ha,_⟩ := hc.2.2.2.1.resolve_left hbp
  exfalso
  rcases br with hn|⟨H,j⟩
  · by_cases hg : r.G ≤ 900
    · exact q.reverseSmall axis hd p ha hb' hy.ge hn cfg ht hg
    have hw : planeX F ≤ 5 := by
      by_contra h'
      exact hg ((lid.full (p.full (by omega))).1.trans (by norm_num))
    exact q.narrowDormant hd p ha hb' hy hw (le_of_not_ge hg)
  exact high.not_ge (q.zeroSecond axis hd p ha hb' hy hx j)
end Iris71.Certificate.Corridor.Section.Live72
end
