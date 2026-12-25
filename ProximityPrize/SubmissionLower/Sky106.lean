-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky105

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisAxisRegular -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem Cue.ceiling (u : Cue) (lo hi h i j τ a b : ℕ) (hj : j ≤ τ)
    (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (3*h:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ ≤
      load (u.pitch r lo hi) h i τ := by
  rw [load,div_mul_eq_mul_div]
  apply (le_div_iff₀ denRoof_pos).mpr
  rw [mul_assoc,mul_comm _ (denRoof:ℚ)]
  exact mul_le_mul_of_nonneg_left (u.rise lo hi a b i j τ hj hy hxy) (by positivity)
theorem Cue.regular (op : OrderPrice) (sp : SupplyPrice7101) (pk : Packet g s t h)
    (ht : Γ ⊆ t) (hl : lo ≤ h) (hh : h ≤ hi)
    (l : PlaneLaw P F 1) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = r.x) (hy : planeY F = r.y)
    (hc : Covered r (planeA F) (planeB F)) (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (ok : u.test r lo hi = true) (he : Coherent u r lo hi) :
    (Γ.card:ℚ) ≤ (u.tangent lo hi).μ*p7000*planeB F := by
  by_contra! hbig
  obtain ⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩ := he
  obtain ⟨fit,ha',_⟩ := coh _ _ _ hc hl hh
  simp only [test,Bool.and_eq_true] at ok
  obtain ⟨⟨_,hgood⟩,hcost⟩ := ok
  let q := tray F u.A u.B
  let d := u.pitch r lo hi
  have ha := h₂.trans_le hc.1
  have hb := h₃.trans_le hc.2.2.1
  have eq : q = u.box r (planeA F) (planeB F) := by simp only [q,box,tray,hx,hy]
  have hg : d.good q u.step u.num = true := eq.symm ▸
    (show d.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood)
  have hv : costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q) = true := by
    rw [eq];exact hcost
  have hl' := h₀.trans hl
  have hh' := hh.trans h₁
  have hr := d.deficit hg (mass_grid l ha hb) (by omega : 0 < lo)
    (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB) hv hl
    (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
  have hw := layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
  have ht' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr
    (show 0 < (planeA F:ℚ) by exact_mod_cast ha)) (show 0 < (planeB F:ℚ) by exact_mod_cast hb)
  refine ht'.not_ge (hw.trans (p.layer_upper l ha hb hA hB hg ?_))
  intro n i Q hQ hd
  have fit' : Fits (u.tangent lo hi) (tray F u.A u.B) h := by change Fits _ q _;rw [eq];exact fit
  have hx' := op pk hl' hh' ht l gr p fit' hs hbig hQ hd
  change (n+1:ℚ) ≤ (3*h:ℚ)*envelope (u.tangent lo hi) q i _ _ at hx'
  rw [eq] at hx'
  exact hx'.trans (u.ceiling lo hi h i _ _ _ _ (p.root_degree hd) hy₀ hxy)
end Iris71.Geo.Radial
end
end

/- AtlasCueBounds71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem scale_pos : 0 < (scale12:ℚ) := by norm_num [scale12]
theorem capL_pos (hi : ℕ) : 0 < rat scale12 (capL hi) :=
  div_pos (by unfold capL; positivity) scale_pos
theorem capL_bound (hh : h ≤ hi) :
    (36393+h:ℚ) ≤ rat scale12 (capL hi) * ((129/1000)*p7000) := by
  have hp : 0 < 129*p7000 := by decide
  have hn : (36393+h)*1000*scale12 ≤ (129*p7000)*capL hi :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hh _))).trans
      (Nat.lt_mul_div_succ _ hp).le
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hn
  push_cast at ht
  unfold rat
  have hs := scale_pos
  field_simp
  norm_num [p7000]
  linarith only [ht]
theorem cap134_bound (hh : h ≤ hi) :
    (36393+h:ℚ) ≤ rat scale12 (cap134 hi) * ((134/1000)*p7000) := by
  have hp : 0 < 134*p7000 := by decide
  have hn : (36393+h)*1000*scale12 ≤ (134*p7000)*cap134 hi :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hh _))).trans
      (Nat.lt_mul_div_succ _ hp).le
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hn
  push_cast at ht
  unfold rat
  have hs := scale_pos
  field_simp
  norm_num [p7000]
  linarith only [ht]
theorem capE_bound (hl : 936 ≤ lo) (hm : lo ≤ h) :
    (47342+h:ℚ) ≤ rat scale12 (capE lo) * (3*h) := by
  have hp : 0 < 3*lo := by omega
  have hn : (47342+lo)*scale12 ≤ (3*lo)*capE lo := (Nat.lt_mul_div_succ _ hp).le
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hn
  push_cast at ht
  have hs := scale_pos
  have he : (lo:ℚ) ≤ h := by exact_mod_cast hm
  have hl₀ : (0:ℚ) < lo := by exact_mod_cast (show 0 < lo by omega)
  unfold rat
  field_simp
  apply le_of_mul_le_mul_left _ hl₀
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℚ) h),
    mul_le_mul_of_nonneg_right he hs.le]
end Iris71.Geo.Radial
end
end

/- AtlasCueFit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem Cue.as_fit (hb : u.basic r lo hi = true) (hc : u.cubic hi = true)
    (hx : Covered r a b) (hl : lo ≤ h) (hh : h ≤ hi) :
    Fits (u.tangent lo hi) (u.box r a b) h := by
  obtain ⟨hlo,_,_,_,ha,hb,hA,hB,hu,_,hf,hs⟩ := of_decide_eq_true hb
  obtain ⟨hp,hsq,hline,hbase,hdisc,hpole,halt⟩ := of_decide_eq_true hc
  obtain ⟨ha',ha'',hb',hb''⟩ := hx
  have hd := scale_pos
  have hm := Nat.cast_le (α:=ℚ) |>.mpr hp
  have h₂ := Nat.cast_le (α:=ℚ) |>.mpr hsq
  have h₁ := Nat.cast_le (α:=ℚ) |>.mpr hline
  have h₀ := Nat.cast_le (α:=ℚ) |>.mpr hbase
  have hdisc' := Nat.cast_le (α:=ℚ) |>.mpr hdisc
  have hpole' := Nat.cast_le (α:=ℚ) |>.mpr hpole
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hp] at hm h₂ h₁ h₀ hdisc' hpole'
  have hpos : 0 < rat scale12 (u.slope hi) := by
    unfold Cue.slope
    split
    · exact div_pos (by unfold cap134; positivity) hd
    · exact capL_pos hi
  refine ⟨ha.trans_le ha',hb.trans_le hb',hA,hB,
    (Nat.mul_le_mul_right _ ha'').trans_lt hf,(Nat.mul_le_mul_right _ hb'').trans_lt hs,
    hpos,?_,capE_bound hlo hl,rat_nonneg ..,?_,rat_nonneg ..,rat_nonneg ..,
    ?_,?_,?_,?_,?_,?_⟩
  · by_cases ht : u.alt = true
    · obtain ⟨ha,hc⟩ := halt ht
      have hs := Nat.cast_le (α:=ℚ) |>.mpr hc
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hp] at hs
      refine Or.inr ⟨?_,div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) hd.le,?_⟩
      · simpa only [Cue.tangent,Cue.slope,ht,if_true] using cap134_bound hh
      · dsimp only [Cue.tangent,rat]
        field_simp
        linarith only [hs]
    apply Or.inl
    simpa only [Cue.tangent,Cue.slope,if_neg ht] using capL_bound hh
  · exact div_pos (by exact_mod_cast hu : (0:ℚ) < u.β) hd
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [hm]
  · dsimp only [Cue.tangent,rat]
    have hpp : 0 < (p7000:ℚ) := by norm_num [p7000]
    field_simp
    rw [show (p7000:ℚ) = 2130706433 by norm_num [p7000]]
    linarith only [h₂]
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [h₁]
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [h₀]
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [hdisc']
  · dsimp only [Cue.tangent,rat]
    have hpp : 0 < (p7000:ℚ) := by norm_num [p7000]
    field_simp
    rw [show (p7000:ℚ) = 2130706433 by norm_num [p7000]]
    linarith only [hpole']
end Iris71.Geo.Radial
end
end

/- AtlasCueFee71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem scaled_fee {S L d k m n : ℕ} (h : L*d < S)
    (ht : ((4*S^2+5*S*(S-L*d))*d+(S-L*d)^2)*k + (d+m)*(S-L*d)^2 ≤
      n*10000000*(S-L*d)^2) :
    rat S L*d < 1 ∧
    (m:ℚ)+((cost (rat S L*d)*d+1)*k+d) ≤ Dual.val n*Census.scale := by
  have hs : 0 < (S:ℚ) := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have hl : (L:ℚ)*d < S := by exact_mod_cast h
  have hv := sub_pos.mpr hl
  have hr : 1-rat S L*d = (S-L*(d:ℚ))/S := by unfold rat;field_simp
  have hc : cost (rat S L*d)*(S-L*(d:ℚ))^2 ≤ 4*(S:ℚ)^2+5*S*(S-L*(d:ℚ)) := by
    have hi : 0 ≤ rat S L*d := mul_nonneg (rat_nonneg ..) (Nat.cast_nonneg _)
    have hj : rat S L*d < 1 := sub_pos.mp (hr.symm ▸ (div_pos hv hs))
    have hk := cost_legacy hi hj
    rw [hr] at hk
    field_simp at hk
    linarith only [hk]
  have ht' := Nat.cast_le (α:=ℚ) |>.mpr ht
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h.le,Nat.cast_ofNat] at ht'
  have hn : Dual.val n*Census.scale = (n:ℚ)*10000000 := by
    unfold Dual.val Dual.unit rat Census.scale
    push_cast
    ring
  refine ⟨sub_pos.mp (hr.symm ▸ (div_pos hv hs)),?_⟩
  rw [hn]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
  linarith only [ht',mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) d)) (Nat.cast_nonneg (α:=ℚ) k)]
end Iris71.Geo.Radial
end
end

/- AtlasCueCoherent71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem coherent (h : u.pre r lo hi = true) : Coherent u r lo hi := by
  simp only [Cue.pre,Bool.and_eq_true] at h
  obtain ⟨⟨hd,hc⟩,hf⟩ := h
  obtain ⟨hl,hh,hy,hxy,ha,hb,hA,hB,_,hs,_,_⟩ := of_decide_eq_true hd
  refine ⟨hl,hh,hy,hxy,ha,hb,hA,hB,?_⟩
  intro a b h h₁ h₂ h₃
  have fit := Cue.as_fit hd hc h₁ h₂ h₃
  obtain ⟨_,ha',_,hb'⟩ := h₁
  have hU : u.A ≤ r.y*u.A+28892+(2*r.y-1)*14446 :=
    (Nat.le_mul_of_pos_left _ hy).trans (by omega)
  refine ⟨fit,(Nat.mul_le_mul_left a hU).trans_lt fit.first,
    (Nat.mul_le_mul_left _ ha').trans_lt hs,?_⟩
  obtain ⟨hc₀,hcost⟩ := of_decide_eq_true hf
  obtain ⟨hr,ht⟩ := scaled_fee hc₀ hcost
  have hm : (u.μ:ℚ)*p7000*b ≤ ↑(u.μ*p7000*r.bh) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb') (by positivity)
  have hk : (badHeight r.y a b:ℚ) ≤ badHeight r.y r.ah r.bh :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add ha' (Nat.mul_le_mul_left _ hb')))
  have hu := cost_pos hr
  refine ⟨hr,le_trans (add_le_add hm (add_le_add (mul_le_mul_of_nonneg_left hk ?_) le_rfl)) ht⟩
  exact add_nonneg (mul_nonneg hu.le (Nat.cast_nonneg _)) zero_le_one
end Iris71.Geo.Radial
end
end

/- IrisAxisTicketProof -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem Cue.valid (op : OrderPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : u.test r lo hi = true) : r.Valid lo hi := by
  intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
  have hpre := ok
  simp only [Cue.test,Bool.and_eq_true] at hpre
  have he := coherent hpre.1.1
  have hc : Covered r (planeA F) (planeB F) := ⟨ha,ha',hb,hb'⟩
  obtain ⟨G,p⟩ := make_law l gr (he.2.2.1.trans_eq hy.symm)
  let test (z : K) : Prop := Regular F (jetH H) (botH H) (point g s z)
  let reg := Γ.filter test
  let bad := Γ.filter fun z => ¬test z
  have hr : reg ⊆ Γ := Finset.filter_subset ..
  have hb₁ : bad ⊆ Γ := Finset.filter_subset ..
  have hh₀ := regular op sp pk (hr.trans ht) hl hh l gr p hx hy hc
    (fun z h => (mem_filter.mp h).2) ok he
  obtain ⟨lo₀,hi₀,_,_,_,_,_,_,he'⟩ := he
  obtain ⟨fit,_,hsa,hd,hpay⟩ := he' _ _ _ hc hl hh
  rw [← hy] at hsa
  rw [← hx,← hy] at hd hpay
  have hh₁ := bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p light
    (fun z h => hz z (hb₁ h)) (fun z h => (mem_filter.mp h).2) hsa (capL_bound hh) hd
  have hm : (reg.card:ℚ)+bad.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not test
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < Census.scale by norm_num [Census.scale])
  exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))
theorem easy_scale {N : ℚ} {k : ℕ} (h : N*Census.scale ≤ k) (hr : k ≤ r.rate*10000000) :
    N ≤ Dual.val r.rate := by
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hr
  norm_num [Census.scale,Dual.val,Dual.unit,rat] at h ht ⊢
  linarith only [h,ht]
theorem easy_valid (h : easyCheck r = true) : r.Valid lo hi := by
  intro P F H g s t Γ h₁ N _ _ _ _ _ _ _ _ hx hy _ _ _ hb _ hn hm h₄ h₃
  simp only [easyCheck,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|⟨h₁,h₂,h₃',hc⟩)|⟨h₁,h₂,hc⟩
  · apply hn.trans
    unfold Dual.val Dual.unit rat
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast h
  · exact easy_scale hm ((h₄ (hx.trans h₁) (hy.trans h₂) (hb.trans h₃')).trans
      ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _)).trans hc))
  exact easy_scale hm ((h₃ (h₁.trans_eq hy.symm) (by rwa [hx,hy])).trans
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _)).trans hc))
theorem check_book_valid {v : Book} {w : ℕ → Cue}
    (op : OrderPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : allN v.size (checkBook v w lo hi) = true) : v.Valid lo hi := by
  intro i hi'
  have ht := allN_eq.mp ok i hi'
  simp only [checkBook,Bool.or_eq_true] at ht
  rcases ht with he|he
  · exact @easy_valid (v.row i) lo hi he
  exact @Cue.valid (v.row i) (w i) lo hi op bp sp he
end Iris71.Geo.Radial
end
end

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open Iris71.Certificate
namespace Rebate
variable {d e : Pitch} {i j k l a b p n : ℕ} {q : Tray} {m W V : Form}
def floor0 (d : Pitch) (i j : ℕ) : ℚ :=
  d.c + ((denRoof:ℚ)-d.u)*i + d.v*j
def floor1 (d : Pitch) (i j : ℕ) : ℚ :=
  floor0 d i j + (d.t*(j:ℚ)-d.z*(28892-d.y*(i:ℚ)))
theorem roof_eq (d : Pitch) (i j : ℕ) :
    d.roof.value i j = max (floor0 d i j) (floor1 d i j) := by
  simp only [Roof.value,Roof.tail,Pitch.roof,floor1,floor0,add_max,add_zero]
def slopes (d e : Pitch) : Bool :=
  decide (d.u ≤ e.u ∧ e.v ≤ d.v ∧
    d.u+e.z*e.y ≤ e.u+d.z*d.y ∧ e.v+e.t ≤ d.v+d.t)
def gain (d e : Pitch) (i j : ℕ) : ℕ :=
  let x := d.c + e.u*i + d.v*j
  let y := e.c + d.u*i + e.v*j
  min (x-y) (x + d.t*j + d.z*d.y*i + e.z*28892 - (y + e.t*j + e.z*e.y*i + d.z*28892))
def lower (d e : Pitch) : Form := fun i j => min (d.roof.value i j) (e.roof.value i j)
theorem gain_corner (d e : Pitch) (a b : ℕ) (hg : 0 < gain d e a b) :
    (gain d e a b:ℚ) ≤ floor0 d a b - floor0 e a b ∧
    (gain d e a b:ℚ) ≤ floor1 d a b - floor1 e a b := by
  let x := d.c + e.u*a + d.v*b
  let y := e.c + d.u*a + e.v*b
  have h₀ : gain d e a b ≤ x-y := min_le_left ..
  have h₁ : gain d e a b ≤ x + d.t*b + d.z*d.y*a + e.z*28892 -
      (y + e.t*b + e.z*e.y*a + d.z*28892) := min_le_right ..
  have h₂ := Nat.cast_le (α:=ℚ) |>.mpr (Nat.add_le_of_le_sub (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp (hg.trans_le h₀))) h₀)
  have h₃ := Nat.cast_le (α:=ℚ) |>.mpr (Nat.add_le_of_le_sub (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp (hg.trans_le h₁))) h₁)
  simp only [x,y,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h₂ h₃
  unfold floor1 floor0
  constructor <;> linarith only [h₂,h₃]
theorem gain_le (hs : slopes d e = true) (ha : a ≤ i) (hb : b ≤ j) :
    (gain d e a b:ℚ) ≤ d.roof.value i j - lower d e i j := by
  rcases Nat.eq_zero_or_pos (gain d e a b) with h|h
  · rw [h,Nat.cast_zero];exact sub_nonneg.mpr (min_le_left ..)
  obtain ⟨hx,hy⟩ := gain_corner d e a b h
  obtain ⟨h₀,h₁,h₂,h₃⟩ := of_decide_eq_true hs
  have hi := sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr ha)
  have hj := sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr hb)
  have p₀ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr h₀) hi
  have p₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr h₁) hj
  have p₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr h₂) hi
  have p₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr h₃) hj
  push_cast at p₂ p₃
  have vx : (gain d e a b:ℚ) + floor0 e i j ≤ floor0 d i j := by
    unfold floor0 at hx ⊢
    linarith only [hx,p₀,p₁]
  have vy : (gain d e a b:ℚ) + floor1 e i j ≤ floor1 d i j := by
    unfold floor1 floor0 at hy ⊢
    linarith only [hy,p₂,p₃]
  apply le_sub_iff_add_le.mpr
  apply le_trans (add_le_add_right (min_le_right _ _) _)
  rw [roof_eq,roof_eq,add_max]
  exact max_le_max vx vy
def burden (d e : Pitch) : Form := fun i j => d.roof.value i j - lower d e i j
def tile (q : Tray) (x y a b : ℕ) : ℕ :=
  ink q x y + ink q (x+a) (y+b) - (ink q (x+a) y + ink q x (y+b))
def value (q : Tray) (d e : Pitch) (a b k l : ℕ) :=
  sumN k fun i => sumN l fun j => gain d e (i*a) (j*b) * tile q (i*a) (j*b) a b
theorem tile_mass (hg : Grid (mass q)) (x y a b : ℕ) :
    (tile q x y a b:ℚ) =
      ∑ i ∈ range a, ∑ j ∈ range b, cellMass (mass q) (x+i) (y+j) := by
  have he : ∑ i ∈ range a, ∑ j ∈ range b, cellMass (mass q) (x+i) (y+j) =
      (mass q x y + mass q (x+a) (y+b)) - (mass q (x+a) y + mass q x (y+b)) := by
    simp only [cellMass,sum_backward]
    rw [sum_sub_distrib]
    unfold first
    rw [sum_backward (fun i => mass q i y),sum_backward (fun i => mass q i (y+b))]
    ring
  have hn : 0 ≤ ∑ i ∈ range a, ∑ j ∈ range b, cellMass (mass q) (x+i) (y+j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hg.cell_nonneg ..
  rw [he] at hn ⊢
  have ht : ink q (x+a) y + ink q x (y+b) ≤ ink q x y + ink q (x+a) (y+b) := by
    apply Nat.cast_le (α:=ℚ) |>.mp
    rw [Nat.cast_add,Nat.cast_add]
    exact sub_nonneg.mp hn
  rw [tile,Nat.cast_sub ht,Nat.cast_add,Nat.cast_add]
  rfl
theorem strands (f : ℕ → ℚ) (hn : ∀ i, 0 ≤ f i) (hk : k*a ≤ n) :
    ∑ i ∈ range k, ∑ s ∈ range a, f (i*a+s) ≤ ∑ i ∈ range n, f i := by
  have he (k : ℕ) : ∑ i ∈ range k, ∑ s ∈ range a, f (i*a+s) = ∑ i ∈ range (k*a), f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => hn i)
theorem grid_mean (hg : Grid (mass q)) (hs : slopes d e = true)
    (hk : k*a ≤ n) (hl : l*b ≤ 14447) :
    (value q d e a b k l : ℚ) ≤ mean (mass q) (burden d e) n := by
  let f := fun i j => burden d e i j * cellMass (mass q) i j
  have hn (i j : ℕ) : 0 ≤ f i j :=
    mul_nonneg (sub_nonneg.mpr (min_le_left ..)) (hg.cell_nonneg ..)
  unfold value mean
  rw [sumN_eq,Nat.cast_sum]
  refine le_trans ?_ (strands (fun i => ∑ j ∈ range 14447, f i j)
    (fun i => sum_nonneg fun j _ => hn i j) hk)
  apply sum_le_sum
  intro i _
  rw [sumN_eq,Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum (s:=range a) (fun x _ => strands (f (i*a+x)) (hn _) hl))
  rw [sum_comm (s:=range a) (t:=range l)]
  apply sum_le_sum
  intro j _
  rw [Nat.cast_mul,tile_mass hg,Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro y _
  dsimp only [f,burden]
  exact mul_le_mul_of_nonneg_right (gain_le hs (Nat.le_add_right ..) (Nat.le_add_right ..))
    (hg.cell_nonneg ..)
theorem rebate_le (he : d.good q p n = true) (hg : Grid (mass q))
    (hs : slopes d e = true) (hk : k*a ≤ p*n) (hl : l*b ≤ 14447) :
    4*mean (mass q) (lower d e) (p*n) ≤
      ((d.units q p n - 4*value q d e a b k l : ℕ):ℚ) := by
  have hv := grid_mean hg hs hk hl
  have hm := d.mean_bound he hg
  have heq : mean (mass q) (burden d e) (p*n) =
      mean (mass q) d.roof.value (p*n) - mean (mass q) (lower d e) (p*n) := by
    simp only [burden,mean,sub_mul,sum_sub_distrib]
  apply le_trans _ (nat_sub_up _ _)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hv,hm,heq]
end Rebate
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
namespace Iris71.Geo.Radial
open Iris71.Certificate
structure Extra where
  α : ℕ
  β : ℕ
  c : ℕ
  t : ℕ
  alt : Bool
  k : ℕ
  l : ℕ
  a : ℕ
  b : ℕ
def Cue.switch (u : Cue) (v : Extra) : Cue :=
  {u with α := v.α, β := v.β, c := v.c, t := v.t, alt := v.alt}
def Cue.pairTest (u : Cue) (v : Extra) (r : Ticket) (lo hi : ℕ) : Bool :=
  let q := u.box r r.al r.bl
  let d := u.pitch r lo hi
  let e := (u.switch v).pitch r lo hi
  u.pre r lo hi && d.good q u.step u.num &&
  (u.switch v).pre r lo hi && e.good q u.step u.num && Rebate.slopes d e &&
  decide (v.k*v.a ≤ u.step*u.num ∧ v.l*v.b ≤ 14447) &&
  costCheck lo (r.al*u.A) (r.bl*u.B)
    (d.units q u.step u.num - 4*Rebate.value q d e v.a v.b v.k v.l) (wall q)
noncomputable def jointLoad (d e : Pitch) (h : ℕ) : Form :=
  fun i j => (3*h:ℚ)/denRoof * Rebate.lower d e i j
end Iris71.Geo.Radial
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem Pitch.both_deficit {a b : ℕ} {e : Pitch} {v : Extra}
    (hs : Rebate.slopes d e = true) (hi : v.k*v.a ≤ p*n) (hj : v.l*v.b ≤ 14447)
    (he : d.good q p n = true) (hg : Grid (mass q))
    (hl : 0 < lo) (ha : 0 < a) (hb : 0 < b)
    (hc : costCheck lo a b (d.units q p n - 4*Rebate.value q d e v.a v.b v.k v.l) (wall q) = true)
    (htt : lo ≤ h) (ha' : a ≤ q.a*q.A) (hb' : b ≤ q.b*q.B) :
    mean (mass q) (fun i j => (3*h:ℚ)/denRoof*(Rebate.lower d e) i j) (p*n) <
      density h (q.a*q.A) (q.b*q.B)*h*88021*wall q := by
  have hh := density_compare hl ha hb hc
  have hm := Rebate.rebate_le he hg hs hi hj
  have ht := density_mono hl ha hb htt ha' hb'
  have hw := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (4:ℚ)*denRoof*88021*wall q by positivity)
  have hf : 3*mean (mass q) (Rebate.lower d e) (p*n) <
      (denRoof:ℚ)*88021*wall q*density h (q.a*q.A) (q.b*q.B) := by
    linarith only [hh,hm,hw]
  rw [mean_mul,div_mul_eq_mul_div]
  apply (div_lt_iff₀ denRoof_pos).mpr
  linarith only [mul_lt_mul_of_pos_left hf (show 0 < (h:ℚ) by exact_mod_cast hl.trans_le htt)]
end Iris71.Geo.Radial
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem Law.both_upper {e : Pitch} (p : Law F J N D G) (l : PlaneLaw P F 1)
    (ha : 0 < planeA F) (hb : 0 < planeB F) (hA : 0 < A) (hB : 0 < B)
    (hd : d.good (tray F A B) u.step u.num = true)
    (hd₂ : e.good (tray F A B) u.step u.num = true)
    (hu : ∀ n i, ∀ Q ∈ successive (layers g s t h (planeA F*A) (planeB F*B) n) F i,
       ¬ F ∣ Q → (n+1:ℚ) ≤ jointLoad d e h i ((vertical F Q).natDegree)) :
    6*layerRank g s t h (tray F A B) ≤
      mean (mass (tray F A B)) (jointLoad d e h) (u.step*u.num) * planeA F * planeB F := by
  have he := Pitch.stable hd
  have he₂ := Pitch.stable hd₂
  have hh := Pitch.placed hd (mass_grid l ha hb)
  have hn : (0:ℚ) ≤ (3*h:ℚ)/denRoof := div_nonneg (by positivity) denRoof_pos.le
  exact p.integrate l ha hb (layer_bin (q:=tray F A B) (Nat.mul_pos ha hA) (Nat.mul_pos hb hB))
    (fun i _ j k hj => mul_le_mul_of_nonneg_left (min_le_min (he.mono i hj) (he₂.mono i hj)) hn)
    (fun i hi j => mul_nonneg hn (le_min (he.nonneg hi.le j) (he₂.nonneg hi.le j)))
    (hh.right _ 0 le_rfl) (fun n i _ => hu n i) (horizon h)
end Iris71.Geo.Radial
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem Cue.pair_regular {v : Extra} (op : OrderPrice) (sp : SupplyPrice7101) (pk : Packet g s t h)
    (ht : Γ ⊆ t) (hl : lo ≤ h) (hh : h ≤ hi)
    (l : PlaneLaw P F 1) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = r.x) (hy : planeY F = r.y)
    (hc : Covered r (planeA F) (planeB F)) (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (ok : u.pairTest v r lo hi = true) (he : Coherent u r lo hi) :
    (Γ.card:ℚ) ≤ (u.tangent lo hi).μ*p7000*planeB F := by
  by_contra! hbig
  obtain ⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩ := he
  obtain ⟨fit,ha',_⟩ := coh _ _ _ hc hl hh
  simp only [pairTest,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,hgood⟩,hpre₂⟩,hgood₂⟩,hslope⟩,hshape⟩,hcost⟩ := ok
  obtain ⟨hsx,hsy⟩ := of_decide_eq_true hshape
  have he₂ := coherent hpre₂
  obtain ⟨fit₂,_,_⟩ := he₂.2.2.2.2.2.2.2.2 _ _ _ hc hl hh
  let e := (u.switch v).pitch r lo hi
  let q := tray F u.A u.B
  let d := u.pitch r lo hi
  have ha := h₂.trans_le hc.1
  have hb := h₃.trans_le hc.2.2.1
  have eq : q = u.box r (planeA F) (planeB F) := by simp only [q,box,tray,hx,hy]
  have hg : d.good q u.step u.num = true := eq.symm ▸
    (show d.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood)
  have hg₂ : e.good q u.step u.num = true := eq.symm ▸
    (show e.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood₂)
  have hv : costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num - 4*Rebate.value q d e v.a v.b v.k v.l) (wall q) = true := by
    rw [eq];exact hcost
  have hl' := h₀.trans hl
  have hh' := hh.trans h₁
  have hr := d.both_deficit (v:=v) hslope hsx hsy hg (mass_grid l ha hb) (by omega : 0 < lo)
    (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB) hv hl
    (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
  have hw := layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
  have ht' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr
    (show 0 < (planeA F:ℚ) by exact_mod_cast ha)) (show 0 < (planeB F:ℚ) by exact_mod_cast hb)
  refine ht'.not_ge (hw.trans (p.both_upper l ha hb hA hB hg hg₂ ?_))
  intro n i Q hQ hd
  have fit' : Fits (u.tangent lo hi) (tray F u.A u.B) h := by change Fits _ q _;rw [eq];exact fit
  have hx' := op pk hl' hh' ht l gr p fit' hs hbig hQ hd
  change (n+1:ℚ) ≤ (3*h:ℚ)*envelope (u.tangent lo hi) q i _ _ at hx'
  rw [eq] at hx'
  have fit₂' : Fits ((u.switch v).tangent lo hi) (tray F u.A u.B) h := by
    change Fits _ q _
    rw [eq]
    exact fit₂
  have hx₂ := op pk hl' hh' ht l gr p fit₂' hs hbig hQ hd
  change (n+1:ℚ) ≤ (3*h:ℚ)*envelope ((u.switch v).tangent lo hi) q i _ _ at hx₂
  rw [eq] at hx₂
  unfold jointLoad Rebate.lower
  rw [mul_min_of_nonneg _ _ (show 0 ≤ (3*h:ℚ)/denRoof from div_nonneg (by positivity) denRoof_pos.le)]
  exact le_min (hx'.trans (u.ceiling lo hi h i _ _ _ _ (p.root_degree hd) hy₀ hxy))
    (hx₂.trans ((u.switch v).ceiling lo hi h i _ _ _ _ (p.root_degree hd) hy₀ hxy))
end Iris71.Geo.Radial
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem Cue.pair_valid {v : Extra} (op : OrderPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : u.pairTest v r lo hi = true) : r.Valid lo hi := by
  intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
  have hpre := ok
  simp only [Cue.pairTest,Bool.and_eq_true] at hpre
  have he := coherent hpre.1.1.1.1.1.1
  have hc : Covered r (planeA F) (planeB F) := ⟨ha,ha',hb,hb'⟩
  obtain ⟨G,p⟩ := make_law l gr (he.2.2.1.trans_eq hy.symm)
  let test (z : K) : Prop := Regular F (jetH H) (botH H) (point g s z)
  let reg := Γ.filter test
  let bad := Γ.filter fun z => ¬test z
  have hr : reg ⊆ Γ := Finset.filter_subset ..
  have hb₁ : bad ⊆ Γ := Finset.filter_subset ..
  have hh₀ := pair_regular op sp pk (hr.trans ht) hl hh l gr p hx hy hc
    (fun z h => (mem_filter.mp h).2) ok he
  obtain ⟨lo₀,hi₀,_,_,_,_,_,_,he'⟩ := he
  obtain ⟨fit,_,hsa,hd,hpay⟩ := he' _ _ _ hc hl hh
  rw [← hy] at hsa
  rw [← hx,← hy] at hd hpay
  have hh₁ := bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p light
    (fun z h => hz z (hb₁ h)) (fun z h => (mem_filter.mp h).2) hsa (capL_bound hh) hd
  have hm : (reg.card:ℚ)+bad.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not test
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < Census.scale by norm_num [Census.scale])
  exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))
end Iris71.Geo.Radial
end
end

namespace Iris71.Geo.Radial
open Iris71.Certificate

def verifyChoice (v : Book) (w : ℕ → Cue) (p : ℕ → Option Extra) (lo hi i : ℕ) : Bool :=
  let r := v.row i
  easyCheck r || match p i with
  | none => (w i).test r lo hi
  | some e => (w i).pairTest e r lo hi

theorem choice_valid {lo hi : ℕ} {v : Book} {w : ℕ → Cue} {p : ℕ → Option Extra}
    (op : OrderPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : allN v.size (verifyChoice v w p lo hi) = true) : v.Valid lo hi := by
  intro i hi'
  have ht := allN_eq.mp ok i hi'
  simp only [verifyChoice,Bool.or_eq_true] at ht
  rcases ht with he|he
  · exact @easy_valid (v.row i) lo hi he
  cases h : p i with
  | none =>
    rw [h] at he
    exact @Cue.valid (v.row i) (w i) lo hi op bp sp he
  | some e =>
    rw [h] at he
    exact @Cue.pair_valid (v.row i) (w i) lo hi e op bp sp he
end Iris71.Geo.Radial
