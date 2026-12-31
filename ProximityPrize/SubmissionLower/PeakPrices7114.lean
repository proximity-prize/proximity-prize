import ProximityPrize.SubmissionLower.RidgeUnit7117
import ProximityPrize.SubmissionLower.QuinticUnit
import ProximityPrize.SubmissionLower.Axis52
import ProximityPrize.SubmissionLower.PeakShift0
import ProximityPrize.SubmissionLower.PeakShift1
import ProximityPrize.SubmissionLower.PeakShift2
import ProximityPrize.SubmissionLower.PeakShift3
import ProximityPrize.SubmissionLower.PeakShift4
import ProximityPrize.SubmissionLower.PeakShift5
import ProximityPrize.SubmissionLower.PeakShift6
import ProximityPrize.SubmissionLower.PeakCoupons7114
import ProximityPrize.SubmissionLower.PeakSorted7114
import ProximityPrize.SubmissionLower.PeakRule7114
import ProximityPrize.SubmissionLower.RibbonParents
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (Family)
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ}

theorem PlaneLaw.peak_z (p : PlaneLaw P F d)
    (ok : 2 ≤ planeY F ∨ 1 ≤ planeY F ∧ 4 ≤ planeX F ∨ 11 ≤ planeX F) :
    34265/10000 ≤ intrinsic F := by
  rw [p.intrinsic_eq,Dual.V]
  have ax : (0:ℚ) ≤ planeX F := by positivity
  have ay : (0:ℚ) ≤ planeY F := by positivity
  rcases ok with hy | ⟨hy,hx⟩ | hx
  · have y : (2:ℚ) ≤ planeY F := by exact_mod_cast hy
    linarith only [ax,y]
  · have y : (1:ℚ) ≤ planeY F := by exact_mod_cast hy
    have x : (4:ℚ) ≤ planeX F := by exact_mod_cast hx
    linarith only [x,y]
  have x : (11:ℚ) ≤ planeX F := by exact_mod_cast hx
  linarith only [x,ay]

theorem PlaneLaw.peak_pair (p : PlaneLaw P F d) (x : planeX F = 4) (y : planeY F = 2) :
    52579/10000 ≤ intrinsic F := by
  rw [p.intrinsic_eq,Dual.V,x,y]
  norm_num

theorem PlaneLaw.peak_back (p : PlaneLaw P F d) (ha : 500 ≤ planeA F) :
    halfTop ≤ secondProjection.rate F := by
  rw [Projection.rate,seed_wt]
  change halfTop ≤ 3/4 * intrinsic F + (planeA F:ℚ)*88024 / (4*((3119999:ℕ)+1:ℚ))
  have a : (500:ℚ) ≤ planeA F := by exact_mod_cast ha
  unfold halfTop
  linarith only [a,intrinsic_nn F]

theorem PlaneLaw.peak_front (p : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (ok : 1 ≤ planeX F ∧ 18 ≤ planeB F ∨ 2 ≤ planeX F ∧ 14 ≤ planeB F ∨
      3 ≤ planeX F ∧ 10 ≤ planeB F ∨ 4 ≤ planeX F ∧ 6 ≤ planeB F) :
    halfTop ≤ firstProjection.rate F := by
  rw [first_new,p.intrinsic_eq,Dual.V,halfTop]
  have y : (1:ℚ) ≤ planeY F := by exact_mod_cast hy
  rcases ok with ⟨hx,hb⟩ | ⟨hx,hb⟩ | ⟨hx,hb⟩ | ⟨hx,hb⟩
  · have x : (1:ℚ) ≤ planeX F := by exact_mod_cast hx
    have b : (18:ℚ) ≤ planeB F := by exact_mod_cast hb
    linarith only [x,y,b]
  · have x : (2:ℚ) ≤ planeX F := by exact_mod_cast hx
    have b : (14:ℚ) ≤ planeB F := by exact_mod_cast hb
    linarith only [x,y,b]
  · have x : (3:ℚ) ≤ planeX F := by exact_mod_cast hx
    have b : (10:ℚ) ≤ planeB F := by exact_mod_cast hb
    linarith only [x,y,b]
  · have x : (4:ℚ) ≤ planeX F := by exact_mod_cast hx
    have b : (6:ℚ) ≤ planeB F := by exact_mod_cast hb
    linarith only [x,y,b]

end Iris71.Geo

namespace Iris71.Certificate.Corridor.Auction.Port.Peak
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {N : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}

theorem coverage {x y a b : ℕ} (ok : Radial.Site x y a b) :
    ∃ i < desk0.book.size, (ridgeOffer i).covers x y a b := by
  have h := voted0
  simp only [Panel.ok,Bool.and_eq_true] at h
  obtain ⟨i,hi,hc⟩ := Book.cover h.1.1 ok
  exact ⟨i,hi,hc⟩

def Located (g : Decoders) (w : K) (t : Finset K) (h : ℕ) : Prop :=
  @Sea.Site Range0.mode g w t (h-56) ∨
  @Sea.Site Range1.mode g w t (h-34) ∨
  @Sea.Site Range4.mode g w t (h-27) ∨
  @Sea.Site Range6.mode g w t (h-26) ∨
  @Sea.Site Range5.mode g w t (h-22) ∨
  @Sea.Site Range2.mode g w t (h-17) ∨
  @Sea.Site Range3.mode g w t (h-0)

theorem site (pk : Packet72 g w t h) (lo : 1032 ≤ h) (hi : h ≤ 1208)
    (hs : 704 ≤ m) (hm : m ≤ h) (region : 1062 ≤ h ∨ (1043 ≤ h ∧ m + 51 ≤ h) ∨ (766 ≤ m ∧ ((m + 81 ≤ h ∨ (1033 ≤ h ∧ m + 78 ≤ h)) ∨ (1035 ≤ h ∧ m + 66 ≤ h))))
    (lf : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C) :
    Located g w t h := by
  by_cases u0 : m ≤ 864
  · refine Or.inl ?_
    change Packet72 g w t (h-56+56) ∧ 1004 ≤ h-56+56 ∧ h-56+56 ≤ 5526 ∧
      976 ≤ h-56 ∧ 2*(h-56+56) ≤ 3*(h-56) ∧
      Atlas71.Lift.HasMixedLift g w t (h-56+56) (45884+(h-56)) (3*(h-56))
    rw [show h-56+56=h by omega]
    exact ⟨pk,by omega,by omega,by omega,by omega,lf _ _ (by omega) (by omega) (by omega)⟩
  by_cases u1 : m ≤ 930
  · refine Or.inr (Or.inl ?_)
    change Packet72 g w t (h-34+34) ∧ 1004 ≤ h-34+34 ∧ h-34+34 ≤ 5526 ∧
      998 ≤ h-34 ∧ 2*(h-34+34) ≤ 3*(h-34) ∧
      Atlas71.Lift.HasMixedLift g w t (h-34+34) (45540+(h-34)) (3*(h-34))
    rw [show h-34+34=h by omega]
    exact ⟨pk,by omega,by omega,by omega,by omega,lf _ _ (by omega) (by omega) (by omega)⟩
  by_cases u4 : m + 81 ≤ h
  · refine Or.inr (Or.inr (Or.inl ?_))
    change Packet72 g w t (h-27+27) ∧ 1004 ≤ h-27+27 ∧ h-27+27 ≤ 5526 ∧
      1005 ≤ h-27 ∧ 2*(h-27+27) ≤ 3*(h-27) ∧
      Atlas71.Lift.HasMixedLift g w t (h-27+27) (45401+(h-27)) (3*(h-27))
    rw [show h-27+27=h by omega]
    exact ⟨pk,by omega,by omega,by omega,by omega,lf _ _ (by omega) (by omega) (by omega)⟩
  by_cases u6 : 1033 ≤ h ∧ m + 78 ≤ h
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    change Packet72 g w t (h-26+26) ∧ 1004 ≤ h-26+26 ∧ h-26+26 ≤ 5526 ∧
      1007 ≤ h-26 ∧ 2*(h-26+26) ≤ 3*(h-26) ∧
      Atlas71.Lift.HasMixedLift g w t (h-26+26) (45356+(h-26)) (3*(h-26))
    rw [show h-26+26=h by omega]
    exact ⟨pk,by omega,by omega,by omega,by omega,lf _ _ (by omega) (by omega) (by omega)⟩
  by_cases u5 : 1035 ≤ h ∧ m + 66 ≤ h
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    change Packet72 g w t (h-22+22) ∧ 1004 ≤ h-22+22 ∧ h-22+22 ≤ 5526 ∧
      1013 ≤ h-22 ∧ 2*(h-22+22) ≤ 3*(h-22) ∧
      Atlas71.Lift.HasMixedLift g w t (h-22+22) (45348+(h-22)) (3*(h-22))
    rw [show h-22+22=h by omega]
    exact ⟨pk,by omega,by omega,by omega,by omega,lf _ _ (by omega) (by omega) (by omega)⟩
  by_cases u2 : m + 51 ≤ h
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    change Packet72 g w t (h-17+17) ∧ 1004 ≤ h-17+17 ∧ h-17+17 ≤ 5526 ∧
      1026 ≤ h-17 ∧ 2*(h-17+17) ≤ 3*(h-17) ∧
      Atlas71.Lift.HasMixedLift g w t (h-17+17) (45434+(h-17)) (3*(h-17))
    rw [show h-17+17=h by omega]
    exact ⟨pk,by omega,by omega,by omega,by omega,lf _ _ (by omega) (by omega) (by omega)⟩
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))
  change Packet72 g w t (h-0+0) ∧ 1004 ≤ h-0+0 ∧ h-0+0 ≤ 5526 ∧
    1062 ≤ h-0 ∧ 2*(h-0+0) ≤ 3*(h-0) ∧
    Atlas71.Lift.HasMixedLift g w t (h-0+0) (45251+(h-0)) (3*(h-0))
  rw [show h-0+0=h by omega]
  exact ⟨pk,by omega,by omega,by omega,by omega,lf _ _ (by omega) (by omega) (by omega)⟩


theorem cornerPrice (st : Located g w t h) (hi : h ≤ 1208)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (hx : planeX F = 6) (hy : planeY F = 6) (hb : planeB F ≤ 60) :
    N ≤ val (cornerRate (planeB F)) := by
  obtain ⟨j,hj,ha,ha'⟩ := corner_slot ha0 ha1 (planeB F)
  have nx : ¬ 0 < tinyFee (planeX F) (planeY F) := by rw [hx,hy]; decide
  rcases st with st|st|st|st|st|st|st
  · letI : Sea.Mode := Range0.mode
    have pay := Range0.cornerPaid hb0 hb hj
    have use (c : (cornerOffer (planeB F) j).validSea Range0.mode.start 1152) :
        N ≤ val (cornerRate (planeB F)) :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (le_refl _) (le_refl _) hn hu hc
        (fun a _ _ => False.elim (by omega)) (fun _ b => False.elim (nx b))
    simp only [Range0.cornerTest] at pay
    split at pay
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
  · letI : Sea.Mode := Range1.mode
    have pay := Range1.cornerPaid hb0 hb hj
    have use (c : (cornerOffer (planeB F) j).validSea Range1.mode.start 1174) :
        N ≤ val (cornerRate (planeB F)) :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (le_refl _) (le_refl _) hn hu hc
        (fun a _ _ => False.elim (by omega)) (fun _ b => False.elim (nx b))
    simp only [Range1.cornerTest] at pay
    split at pay
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
  · letI : Sea.Mode := Range4.mode
    have pay := Range4.cornerPaid hb0 hb hj
    have use (c : (cornerOffer (planeB F) j).validSea Range4.mode.start 1181) :
        N ≤ val (cornerRate (planeB F)) :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (le_refl _) (le_refl _) hn hu hc
        (fun a _ _ => False.elim (by omega)) (fun _ b => False.elim (nx b))
    simp only [Range4.cornerTest] at pay
    split at pay
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
  · letI : Sea.Mode := Range6.mode
    have pay := Range6.cornerPaid hb0 hb hj
    have use (c : (cornerOffer (planeB F) j).validSea Range6.mode.start 1182) :
        N ≤ val (cornerRate (planeB F)) :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (le_refl _) (le_refl _) hn hu hc
        (fun a _ _ => False.elim (by omega)) (fun _ b => False.elim (nx b))
    simp only [Range6.cornerTest] at pay
    split at pay
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
  · letI : Sea.Mode := Range5.mode
    have pay := Range5.cornerPaid hb0 hb hj
    have use (c : (cornerOffer (planeB F) j).validSea Range5.mode.start 1186) :
        N ≤ val (cornerRate (planeB F)) :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (le_refl _) (le_refl _) hn hu hc
        (fun a _ _ => False.elim (by omega)) (fun _ b => False.elim (nx b))
    simp only [Range5.cornerTest] at pay
    split at pay
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
  · letI : Sea.Mode := Range2.mode
    have pay := Range2.cornerPaid hb0 hb hj
    have use (c : (cornerOffer (planeB F) j).validSea Range2.mode.start 1191) :
        N ≤ val (cornerRate (planeB F)) :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (le_refl _) (le_refl _) hn hu hc
        (fun a _ _ => False.elim (by omega)) (fun _ b => False.elim (nx b))
    simp only [Range2.cornerTest] at pay
    split at pay
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
  · letI : Sea.Mode := Range3.mode
    have pay := Range3.cornerPaid hb0 hb hj
    have use (c : (cornerOffer (planeB F) j).validSea Range3.mode.start 1208) :
        N ≤ val (cornerRate (planeB F)) :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (le_refl _) (le_refl _) hn hu hc
        (fun a _ _ => False.elim (by omega)) (fun _ b => False.elim (nx b))
    simp only [Range3.cornerTest] at pay
    split at pay
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price pay)

namespace Range0
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t (h-56)) (hi : h ≤ 1208)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (ridgeOffer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (ridgeOffer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (ridgeOffer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (ridgeOffer j).bl
      have hk : k < (ridgeOffer j).bh+1-(ridgeOffer j).bl := by unfold k; omega
      have eq : (ridgeOffer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1152) : N ≤ val (ridgeOffer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (ridgeOffer j).validSea mode.start 1152) : N ≤ val (ridgeOffer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (ridgeOffer j).ah (ridgeOffer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Range0

namespace Range1
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t (h-34)) (hi : h ≤ 1208)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (ridgeOffer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (ridgeOffer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (ridgeOffer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (ridgeOffer j).bl
      have hk : k < (ridgeOffer j).bh+1-(ridgeOffer j).bl := by unfold k; omega
      have eq : (ridgeOffer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1174) : N ≤ val (ridgeOffer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (ridgeOffer j).validSea mode.start 1174) : N ≤ val (ridgeOffer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (ridgeOffer j).ah (ridgeOffer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Range1

namespace Range4
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t (h-27)) (hi : h ≤ 1208)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (ridgeOffer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (ridgeOffer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (ridgeOffer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (ridgeOffer j).bl
      have hk : k < (ridgeOffer j).bh+1-(ridgeOffer j).bl := by unfold k; omega
      have eq : (ridgeOffer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1181) : N ≤ val (ridgeOffer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (ridgeOffer j).validSea mode.start 1181) : N ≤ val (ridgeOffer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (ridgeOffer j).ah (ridgeOffer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Range4

namespace Range6
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t (h-26)) (hi : h ≤ 1208)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (ridgeOffer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (ridgeOffer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (ridgeOffer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (ridgeOffer j).bl
      have hk : k < (ridgeOffer j).bh+1-(ridgeOffer j).bl := by unfold k; omega
      have eq : (ridgeOffer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1182) : N ≤ val (ridgeOffer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (ridgeOffer j).validSea mode.start 1182) : N ≤ val (ridgeOffer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (ridgeOffer j).ah (ridgeOffer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Range6

namespace Range5
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t (h-22)) (hi : h ≤ 1208)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (ridgeOffer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (ridgeOffer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (ridgeOffer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (ridgeOffer j).bl
      have hk : k < (ridgeOffer j).bh+1-(ridgeOffer j).bl := by unfold k; omega
      have eq : (ridgeOffer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1186) : N ≤ val (ridgeOffer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (ridgeOffer j).validSea mode.start 1186) : N ≤ val (ridgeOffer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (ridgeOffer j).ah (ridgeOffer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Range5

namespace Range2
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t (h-17)) (hi : h ≤ 1208)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (ridgeOffer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (ridgeOffer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (ridgeOffer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (ridgeOffer j).bl
      have hk : k < (ridgeOffer j).bh+1-(ridgeOffer j).bl := by unfold k; omega
      have eq : (ridgeOffer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1191) : N ≤ val (ridgeOffer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (ridgeOffer j).validSea mode.start 1191) : N ≤ val (ridgeOffer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (ridgeOffer j).ah (ridgeOffer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Range2

namespace Range3
theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : @Sea.Site mode g w t (h-0)) (hi : h ≤ 1208)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (ridgeOffer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (ridgeOffer j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (ridgeOffer j).rate := by
    have ok := allN_eq.mp paid j hj
    rw [inspect,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [splitCheck] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := planeB F - (ridgeOffer j).bl
      have hk : k < (ridgeOffer j).bh+1-(ridgeOffer j).bl := by unfold k; omega
      have eq : (ridgeOffer j).bl + k = planeB F := Nat.add_sub_of_le hb
      have payment := allN_eq.mp complete k hk
      have use (c : (sliceOffer j k).validSea mode.start 1208) : N ≤ val (ridgeOffer j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [segmentCheck] at payment
      split at payment
      · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
          (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
      exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price payment)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (ridgeOffer j).validSea mode.start 1208) : N ≤ val (ridgeOffer j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.easy_scale hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.easy_valid ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤
          Quintic.Catalog.charge true (ridgeOffer j).ah (ridgeOffer j).bh := by
        unfold Quintic.Catalog.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.easy_scale hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
        (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
    exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact byRow
end Range3

theorem price {j : ℕ} (hj : j < desk0.book.size)
    (st : Located g w t h) (hi : h ≤ 1208)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (ridgeOffer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    N ≤ Dual.val (ridgeOffer j).rate := by
  rcases st with s0 | s1 | s4 | s6 | s5 | s2 | s3
  · exact Range0.price hj s0 hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  · exact Range1.price hj s1 hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  · exact Range4.price hj s4 hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  · exact Range6.price hj s6 hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  · exact Range5.price hj s5 hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  · exact Range2.price hj s2 hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  · exact Range3.price hj s3 hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃

end Iris71.Certificate.Corridor.Auction.Port.Peak
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {N : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}


theorem round_bound (m : ℕ) : m ≤ (m+9999999)/10000000 * 10000000 := by
  have a := Nat.div_add_mod (m+9999999) 10000000
  have b := Nat.mod_lt (m+9999999) (by decide : 0 < 10000000)
  rw [Nat.mul_comm]
  omega

theorem cash {n k : ℕ} (h : N*Census.scale ≤ k) (hu : k ≤ n*10000000) :
    N ≤ Dual.val n := by
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hu
  norm_num [Census.scale,Dual.val,Dual.unit,rat] at h ht ⊢
  linarith only [h,ht]

theorem cap_price {r : Ticket} (hi : h ≤ 1208) (hs : 0 ≤ m)
    (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : r.covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hc : N*Census.scale ≤ Γ.card)
    (q₅₁ : planeX F = 5 → planeY F = 1 → planeA F ≤ 900 → planeB F ≤ 2 →
       Γ.card ≤ 60000000000000000)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₄₂ : planeX F = 4 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 100000*(2130706433*b+4011010)+826400000000000)
    (q₅₂ : planeX F = 5 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 1800000*(2130706433*b+4011010)+826400000000000)
    (base : N ≤ Dual.val r.rate) : N ≤ Dual.val (discount r) := by
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have cheap (n : ℕ) (q : Γ.card ≤ n*10000000) : N ≤ Dual.val (min r.rate n) := by
    rcases le_total r.rate n with l|l
    · rwa [min_eq_left l]
    rw [min_eq_right l]
    exact cash hc q
  unfold discount
  split
  · rename_i u
    obtain ⟨px,py,pa,pb⟩ := u
    exact cheap 6000000000 (q₅₁ (hx.trans px) (hy.trans py) (ha'.trans pa) (hb'.trans pb))
  split
  · rename_i h
    refine cheap _ ?_
    have cost := q₄ (hx.trans h.1) (hy.trans h.2)
    exact cost.trans ((Nat.mul_le_mul_left 392000
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2130706433 hb') 30100)).trans (round_bound _))
  split
  · rename_i u
    obtain ⟨px,py,pb⟩ := u
    have cap := p5 sub (hx.trans px) (hy.trans py) ha0 ha1 hb0 (by omega) hon p v lt
    rw [show Quintic.Catalog.tightBand h m = true by
        unfold Quintic.Catalog.tightBand; exact decide_eq_true ⟨by omega,hs⟩] at cap
    have mono : Quintic.Catalog.charge true (planeA F) (planeB F) ≤ Quintic.Catalog.charge true r.ah r.bh := by
      unfold Quintic.Catalog.charge
      split_ifs <;> omega
    apply cheap
    rw [mul_assoc]
    exact cap.le.trans (Nat.mul_le_mul_right _ mono)
  split
  · rename_i u
    obtain ⟨px,py,pb⟩ := u
    have cap := p6 sub (hx.trans px) (hy.trans py) ha0 ha1 hb0 (hb'.trans pb) hon p v lt
    have mono : Sextic.Catalog.charge (planeA F) ≤ Sextic.Catalog.charge r.ah := by
      unfold Sextic.Catalog.charge
      split_ifs <;> omega
    apply cheap
    rw [mul_assoc]
    exact cap.le.trans (Nat.mul_le_mul_right _ mono)
  split
  · rename_i u
    exact cheap _ ((q₄₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (round_bound _))
  split
  · rename_i u
    exact cheap _ ((q₅₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (round_bound _))
  exact base

theorem to_forest {j : ℕ} (hj : j < desk0.book.size)
    (st : Located g w t h) (hi : h ≤ 1208)
    (hs : 0 ≤ m) (p5 : Quintic.Catalog.Tight5 g w t h m) (p6 : Sextic.Catalog.Price6 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : (ridgeOffer j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (ha0 : 0 < planeA F) (ha1 : planeA F ≤ 11000) (hb0 : 0 < planeB F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₅₁ : planeX F = 5 → planeY F = 1 → planeA F ≤ 900 → planeB F ≤ 2 →
       Γ.card ≤ 60000000000000000)
    (q₄ : planeX F = 4 → planeY F = 1 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₄₂ : planeX F = 4 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 100000*(2130706433*b+4011010)+826400000000000)
    (q₅₂ : planeX F = 5 → planeY F = 2 → ∀ b : ℕ, planeB F ≤ b → Γ.card ≤ 1800000*(2130706433*b+4011010)+826400000000000)
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost 1004 (planeX F) (planeY F) (planeB F)) :
    CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) N := by
  have paid := price hj st hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
  apply transport hj cov
  intro r hr he
  exact cap_price hi hs p5 p6 sub hon p v lt hr ha0 ha1 hb0 hc q₅₁ q₄ q₄₂ q₅₂ (he.symm ▸ paid)
end Iris71.Certificate.Corridor.Auction.Port.Peak
end

noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}

theorem Live72.unit51Bound (q : Live72 g w t Γ h P r) {m : ℕ}
    (hl : 1043 ≤ h) (hu : h ≤ 1208) (hm : m ≤ h)
    (lf : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m →
      Atlas71.Lift.HasMixedLift g w t h τ C)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (ha : 0 < planeA F) (hb : 0 < planeB F)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha' : planeA F ≤ 900) (hb' : planeB F ≤ 2) :
    Γ.card ≤ 60000000000000000 := by
  obtain ⟨r₀,B,V,f,a,ch,hits,he⟩ := q.data
  exact (Quintic.Unit.price hl hu hm hx hy ha ha' hb hb' q.cover
    (samples72 ch hits he (by omega) (by omega) q.subset)
    (weight_nn72 h) (Quintic.Catalog.weight_ceiling (by omega))
    q.subset ch hits he (fun C τ lc uc late => lf C τ lc uc (by omega))
    p v lt (Quintic.Catalog.weight_rate h).le).le


theorem Live72.unit51Ridge (q : Live72 g w t Γ h P r) {m : ℕ}
    (hl : 1032 ≤ h) (hu : h ≤ 1208) (hm : m ≤ h)
    (region : 1062 ≤ h ∨ (1043 ≤ h ∧ m + 51 ≤ h) ∨ (766 ≤ m ∧ ((m + 81 ≤ h ∨ (1033 ≤ h ∧ m + 78 ≤ h)) ∨ (1035 ≤ h ∧ m + 66 ≤ h))))
    (lf : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m →
      Atlas71.Lift.HasMixedLift g w t h τ C)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (ha : 0 < planeA F) (hb : 0 < planeB F)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha' : planeA F ≤ 900) (hb' : planeB F ≤ 2) :
    Γ.card ≤ 60000000000000000 := by
  by_cases top : 1043 ≤ h
  · exact q.unit51Bound top hu hm (fun C τ a b c => lf C τ a b (by omega)) p v lt ha hb hx hy ha' hb'
  obtain ⟨r₀,B,V,f,a,ch,hits,he⟩ := q.data
  exact (Quintic.Unit.ridgePrice hl (by omega) hm (by omega) (by omega) hx hy ha ha' hb hb' q.cover
    (samples72 ch hits he (by omega) (by omega) q.subset)
    (weight_nn72 h) (Quintic.Catalog.weight_ceiling (by omega))
    q.subset ch hits he (fun C τ lc uc late => lf C τ lc uc (by omega))
    p v lt (Quintic.Catalog.weight_rate h).le).le


theorem Live72.pair42Bound (q : Live72 g w t Γ h P r) (p : PlaneLaw P F d) (v : InGraph P F H)
    (ha : planeA F ≤ 11000) (hx : planeX F = 4) (hy : planeY F = 2)
    (b : ℕ) (hb : planeB F ≤ b) : Γ.card ≤ 100000*(2130706433*b+4011010)+826400000000000 := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  exact Quartz72.Pressure.Tiny.price42_all u q.subset l.irred (l.width.trans hx) (l.slope.trans hy)
    (l.first.trans_le ha) (l.second.trans_le hb) l.samples

theorem Live72.pair52Bound (q : Live72 g w t Γ h P r) (p : PlaneLaw P F d) (v : InGraph P F H)
    (ha : planeA F ≤ 11000) (hx : planeX F = 5) (hy : planeY F = 2)
    (b : ℕ) (hb : planeB F ≤ b) : Γ.card ≤ 1800000*(2130706433*b+4011010)+826400000000000 := by
  obtain ⟨G,l⟩ := Slope.represent v.lift v.proportional p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.input72
  exact Quartz72.Pressure.Tiny.price52_all u q.subset l.irred (l.width.trans hx) (l.slope.trans hy)
    (l.first.trans_le ha) (l.second.trans_le hb) l.samples
end Iris71.Certificate.Corridor.Section
end
end
