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
theorem Cue.ceiling (u : Cue) (lo hi h i j a b : ℕ)
    (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (3*h:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j ≤
      load (u.pitch r lo hi) h i j := by
  rw [load,div_mul_eq_mul_div]
  apply (le_div_iff₀ denRoof_pos).mpr
  rw [mul_assoc,mul_comm _ (denRoof:ℚ)]
  exact mul_le_mul_of_nonneg_left (u.rise lo hi a b i j hy hxy) (by positivity)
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
  change (n+1:ℚ) ≤ (3*h:ℚ)*envelope (u.tangent lo hi) q i _ at hx'
  rw [eq] at hx'
  exact hx'.trans (u.ceiling lo hi h i _ _ _ hy₀ hxy)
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
    (36373+h:ℚ) ≤ rat scale12 (capL hi) * ((129/1000)*p7000) := by
  have hp : 0 < 129*p7000 := by decide
  have hn : (36373+h)*1000*scale12 ≤ (129*p7000)*capL hi :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hh _))).trans
      (Nat.lt_mul_div_succ _ hp).le
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hn
  push_cast at ht
  unfold rat
  have hs := scale_pos
  field_simp
  norm_num [p7000]
  linarith only [ht]
theorem capE_bound (hl : 935 ≤ lo) (hm : lo ≤ h) :
    (47352+h:ℚ) ≤ rat scale12 (capE lo) * (3*h) := by
  have hp : 0 < 3*lo := by omega
  have hn : (47352+lo)*scale12 ≤ (3*lo)*capE lo := (Nat.lt_mul_div_succ _ hp).le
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
  obtain ⟨hp,hsq,hline,hbase,hdisc,hpole⟩ := of_decide_eq_true hc
  obtain ⟨ha',ha'',hb',hb''⟩ := hx
  have hd := scale_pos
  have hm := Nat.cast_le (α:=ℚ) |>.mpr hp
  have h₂ := Nat.cast_le (α:=ℚ) |>.mpr hsq
  have h₁ := Nat.cast_le (α:=ℚ) |>.mpr hline
  have h₀ := Nat.cast_le (α:=ℚ) |>.mpr hbase
  have hdisc' := Nat.cast_le (α:=ℚ) |>.mpr hdisc
  have hpole' := Nat.cast_le (α:=ℚ) |>.mpr hpole
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hp] at hm h₂ h₁ h₀ hdisc' hpole'
  refine ⟨ha.trans_le ha',hb.trans_le hb',hA,hB,
    (Nat.mul_le_mul_right _ ha'').trans_lt hf,(Nat.mul_le_mul_right _ hb'').trans_lt hs,
    capL_pos hi,capL_bound hh,capE_bound hlo hl,rat_nonneg ..,?_,rat_nonneg ..,rat_nonneg ..,
    ?_,?_,?_,?_,?_,?_⟩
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
    (fun z h => hz z (hb₁ h)) (fun z h => (mem_filter.mp h).2) hsa fit.Lbound hd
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
