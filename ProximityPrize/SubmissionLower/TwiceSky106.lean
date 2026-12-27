-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky105
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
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
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Flow Ruling Module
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
    (9920+h:ℚ) ≤ rat scale12 (capL hi) * ((129/1000)*p7000) := by
  have hp : 0 < 129*p7000 := by decide
  have hn : (9920+h)*1000*scale12 ≤ (129*p7000)*capL hi :=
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
    (9920+h:ℚ) ≤ rat scale12 (cap134 hi) * ((134/1000)*p7000) := by
  have hp : 0 < 134*p7000 := by decide
  have hn : (9920+h)*1000*scale12 ≤ (134*p7000)*cap134 hi :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hh _))).trans
      (Nat.lt_mul_div_succ _ hp).le
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hn
  push_cast at ht
  unfold rat
  have hs := scale_pos
  field_simp
  norm_num [p7000]
  linarith only [ht]
theorem capE_bound (hl : 980 ≤ lo) (hm : lo ≤ h) :
    (47294+h:ℚ) ≤ rat scale12 (capE lo) * (3*h) := by
  have hp : 0 < 3*lo := by omega
  have hn : (47294+lo)*scale12 ≤ (3*lo)*capE lo := (Nat.lt_mul_div_succ _ hp).le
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
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Flow Ruling Module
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


/- Filter the two final coordinate degrees jointly.  In the normal coefficient
of order j only vertical coefficients numbered j and above can contribute. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a b u w : K} {f g : K[X]} {i j n : ℕ}

theorem trim_high (hf : ∀ k, j ≤ k → ((Polynomial.X-C u)^j*g).coeff k ∈ V)
    (hn : g.natDegree ≤ n) (hb : b ∈ V) (hb' : b*u ∈ V) :
    b^n*g.eval u ∈ V := by
  let p := (Polynomial.X-C u)^j*g
  have hh : Within V ((Polynomial.X-C u)^0*hasseDeriv j p) := by
    rw [pow_zero,one_mul]
    intro k
    rw [hasseDeriv_coeff]
    exact mul_mem (natCast_mem V _) (hf _ (Nat.le_add_left _ _))
  have hd : (hasseDeriv j p).natDegree ≤ 0+n := by
    refine (natDegree_hasseDeriv_le p j).trans ?_
    have hz : p.natDegree ≤ j+n := by
      exact (natDegree_mul_le).trans (Nat.add_le_add (by rw [natDegree_pow,natDegree_X_sub_C,mul_one]) hn)
    omega
  have hv := trim hh hd hb hb'
  have he : (hasseDeriv j p).eval u = g.eval u := by
    rw [← taylor_coeff]
    unfold p
    rw [taylor_mul,taylor_pow,taylor_X_sub_C,show j = 0+j by omega]
    simpa only [zero_add,coeff_zero_eq_eval_zero,taylor_eval,zero_add] using
      coeff_X_pow_mul (taylor u g) j 0
  rwa [he] at hv

theorem shrink_high (ha : a ≠ 0)
    (hf : ∀ k, j ≤ k → (C w*shrink a ((Polynomial.X-C u)^j*g)).coeff k ∈ V)
    (hn : g.natDegree ≤ n) (hb : b ∈ V) (hb' : b*(a*u) ∈ V) :
    b^n*(w*a⁻¹^j*g.eval u) ∈ V := by
  let r := C (w*a⁻¹^j)*shrink a g
  have hr : r.natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans ((shrink_natDegree a g).trans hn)
  have he : ∀ k, j ≤ k → ((Polynomial.X-C (a*u))^j*r).coeff k ∈ V := by
    rw [map_mul,map_pow,shrink_linear ha,mul_pow,←C_pow] at hf
    unfold r
    rw [map_mul C w (a⁻¹^j),show (Polynomial.X-C (a*u))^j*
      (C w * C (a⁻¹^j) * shrink a g) = C w *
      (C (a⁻¹^j)*(Polynomial.X-C (a*u))^j*shrink a g) from by ring]
    exact hf
  have hx := trim_high he hr hb hb'
  unfold r at hx
  rwa [eval_mul,eval_C,shrink_eval ha] at hx
end Iris71.Gauss
end

noncomputable section
namespace Iris71.Geo.Radial
open Atlas71.Multi Gauss
open Polynomial (C)
open scoped Classical
variable {F Q : R} {d w a b i j : ℕ}
def Higher (F : R) (d w a b j : ℕ) : Prop :=
  ∀ e ∈ F.support, j ≤ e 2 → e 0 + e 1 + e 2 ≤ d ∧ e 1 + 2*e 2 ≤ w ∧ e 3 ≤ a ∧ e 4 ≤ b
theorem Higher.unpackW (h : Higher F d w a b j) (hi : j ≤ i) :
    Dims ((unpack 2 F).coeff i) (d-i) (w-2*i) a b := by
  intro e he
  obtain ⟨g,hg,rfl,rfl⟩ := unpack_support he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h g hg hi
  simp only [Finsupp.erase_same,Finsupp.erase_ne (by decide : (0 : Fin 5) ≠ 2),
    Finsupp.erase_ne (by decide : (1 : Fin 5) ≠ 2),Finsupp.erase_ne (by decide : (3 : Fin 5) ≠ 2),
    Finsupp.erase_ne (by decide : (4 : Fin 5) ≠ 2)]
  exact ⟨by omega,by omega,h₃,h₄⟩

variable {L : Type} [Field L] [Algebra Ω L] {χ : Scalar →ₐ[Ω] L} {V : ValuationSubring L}
variable {α : Fin 3 → L} {q : L} {τ : Root F →ₐ[Ω] L}
theorem Higher.scale (h : Higher Q d w a b j) (hc : Scale χ V α)
    (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c)
    (hq : Normal V (α 0*τ (AdjoinRoot.root (plane F))) q) :
    ∀ i, j ≤ i → (C (Gauss.cost α a b d * q^w) *
      shrink (α 0*q^2) ((vertical F Q).map τ.toRingHom)).coeff i ∈ V := by
  intro i hi
  rw [Polynomial.coeff_C_mul,shrink_coeff,Polynomial.coeff_map,vertical_coeff]
  by_cases he : (unpack 2 Q).coeff i = 0
  · rw [he,map_zero,map_zero,zero_mul,mul_zero];exact V.zero_mem
  obtain ⟨e,he'⟩ := MvPolynomial.support_nonempty.mpr he
  obtain ⟨g,hg,hgi,_⟩ := unpack_support he'
  obtain ⟨h₀,h₁,_⟩ := h g hg (by omega)
  rw [mul_comm (τ.toRingHom _),←mul_assoc,
    rescale_cost (hc.nonzero 0) hq.nonzero (by omega) (by omega)]
  exact (h.unpackW hi).atRoot hc ht hq

variable {G : Root F} {Q' : Polynomial (Root F)} {D N : R} {x y r A B : ℕ}
theorem Balance.cap_high (p : Balance F N D x y a b G) (h : Higher Q d w A B j)
    (hf : vertical F Q = (Polynomial.X-C G)^j*Q') (hi : j ≤ d) (hj : 2*j ≤ w)
    (hn : Q'.natDegree ≤ r) :
    RootCap (plane F) (residue F D ^ r * Q'.eval G)
      (A+a*r) (B+b*r) (d-j+(x-1)*r) (w-2*j+(y-1)*r) := by
  intro L _ _ χ V α hc τ ht q hq
  have hb := p.bottom.atRoot hc ht hq
  have hb' : (Gauss.cost α a b (x-1)*q^(y-1)*τ (residue F D)) *
      ((α 0*q^2)*τ G) ∈ V := by
    rw [scale_shift (p.positive.trans_le p.ordered) p.positive,←map_mul,p.equation,
      map_neg,mul_neg]
    exact neg_mem (p.top.atRoot hc ht hq)
  have he := h.scale hc ht hq
  rw [hf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C] at he
  have hu := shrink_high (mul_ne_zero (hc.nonzero 0) (pow_ne_zero _ hq.nonzero))
    he (Polynomial.natDegree_map_le.trans hn) hb hb'
  rw [rescale_cost (hc.nonzero 0) hq.nonzero hi hj,
    Polynomial.eval_map_apply,scale_balance] at hu
  rw [map_mul,map_pow]
  exact hu

open MvPolynomial Koala73.Geometry _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical
variable {J : R} {k m n s u : ℕ}
theorem Law.high_sweep (p : Law F J N D G) (h : Dims Q d w A B)
    {Q₀ : R} {b : ℕ} (hh : Higher Q₀ d w A b j) (heq : vertical F Q₀ = vertical F Q) (hn : ¬F ∣ Q)
    (hsmall : w / 2 < p7000)
    (hj : (vertical F Q).rootMultiplicity G = j) (hu : s ≤ u)
    (hm : s*(i+j)+u*(m-1) < n) :
    ∃ f : MvPolynomial (Fin 3) Ω, f ≠ 0 ∧
      (∀ l, degreeOf l f ≤ verticalLimits (planeX F) (planeY F) (planeA F) (planeB F) d w A b j (vertical F Q).natDegree l) ∧
      ∀ z, Regular F J D z → WOrd (loadWeights u s) z (F^i*Q) n →
        f ∈ thick (basePoint z) m := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hv : vertical F Q ≠ 0 := fun h => hn (vertical_dvd p.prime p.free p.balance.positive h)
  have hd : degreeOf 2 Q ≤ d := MvPolynomial.degreeOf_le_iff.mpr fun e he => by
    have := (h e he).1
    omega
  have hk : (vertical F Q).natDegree ≤ min (w/2) d :=
    Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
  obtain ⟨q,hq,he,hq'⟩ := normal_coeff hv (le_refl _) hj
  have hr := p.balance.cap_high hh (heq.trans hq) (by omega) (by omega)
    (show q.natDegree ≤ ((vertical F Q).natDegree-j) by omega)
  have hc := sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
  obtain ⟨f,hf,hd,ho⟩ := hc.eliminate (sweep_ne _ p.irred
    (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
  refine ⟨f,hf,hd,?_⟩
  intro z hz hl
  exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
    (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
      (hz.order p.prime.ne_zero hu hl hm _) _))

end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise

/-- Linear filtration in the vertical and final variables. -/
structure Tilt where
  v : ℕ
  s : ℕ
  c : ℚ
  h : ℚ
  scale : ℚ

namespace Tilt
variable {P : Ideal R} {d A B i j n k : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}

def key (w : Tilt) (e : Vector5) := w.v*e 2 + w.s*e 4
def pay (w : Tilt) (i : ℕ) (e : Vector5) := w.c+w.h*i+w.scale*w.key e
def sublevel (w : Tilt) (q : Tray) (i : ℕ) (r : ℚ) : System :=
  restrictSupport Ω {e | allowed q i 0 e ∧ w.pay i e < r}

theorem mem_sublevel {r : ℚ} :
    Q ∈ w.sublevel q i r ↔ Q ∈ bin q i 0 ∧ ∀ e ∈ Q.support, w.pay i e < r := by
  rw [sublevel,mem_restrictSupport_iff,mem_bin]
  exact ⟨fun h => ⟨fun _ he => (h he).1, fun _ he => (h he).2⟩,fun h _ he => ⟨h.1 _ he,h.2 _ he⟩⟩
theorem sublevel_le (w : Tilt) (q : Tray) (i : ℕ) (r : ℚ) :
    w.sublevel q i r ≤ bin q i 0 := fun _ h => (mem_sublevel.mp h).1
instance (w : Tilt) (q : Tray) (i : ℕ) (r : ℚ) : Module.Finite Ω (w.sublevel q i r) :=
  Submodule.finiteDimensional_of_le (w.sublevel_le q i r)
theorem key_add (w : Tilt) (a b : Vector5) : w.key (a+b) = w.key a + w.key b := by
  simp only [key,Finsupp.add_apply];ring

theorem mul_sublevel (l : PlaneLaw P F d) (sc : 0 ≤ w.scale)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x) {r : ℚ} :
    F*Q ∈ w.sublevel (tray F A B) i r →
      Q ∈ w.sublevel (tray F A B) (i+1) (r+x) := by
  intro h
  rw [mem_sublevel] at h ⊢
  refine ⟨(mul_bin l).mp h.1,?_⟩
  intro e he
  have hQ := support_nonempty.mp (show Q.support.Nonempty from ⟨e,he⟩)
  have hu : w.s*planeB F ≤ F.support.sup w.key := by
    obtain ⟨a,ha,heq⟩ := exists_mem_eq_sup _ (support_nonempty.mpr l.prime.ne_zero) (fun e : Vector5 => e 4)
    unfold planeB
    rw [degreeOf_eq_sup,heq]
    exact (Nat.le_add_left _ _).trans (le_sup (f:=w.key) ha)
  obtain ⟨a,ha,heq⟩ := exists_mem_eq_sup _ (support_nonempty.mpr (mul_ne_zero l.prime.ne_zero hQ)) w.key
  rw [sup_weight_mul_field _ w.key_add l.prime.ne_zero hQ] at heq
  have h₂ : w.s*planeB F+w.key e ≤ w.key a :=
    (Nat.add_le_add hu (le_sup he)).trans_eq heq
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr h₂) sc
  have hx := h.2 a ha
  unfold pay at hx ⊢
  rw [Nat.cast_add] at h₃
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hs,hx,h₃]

def excludes (w : Tilt) (F : R) (U : System) (q : Tray) (i n : ℕ) :=
  ∀ Q ∈ successive U F i, ¬ F ∣ Q →
    ∀ Q₀ ∈ bin q i 0, vertical F Q₀ = vertical F Q →
      ∃ e ∈ Q₀.support, (n+1:ℚ) ≤ w.pay i e

theorem rank_step (l : PlaneLaw P F d) (sc : 0 ≤ w.scale)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x)
    (hu : U ≤ bin (tray F A B) 0 0)
    (ho : w.excludes F U (tray F A B) i n) :
    finrank Ω (successive U F i) + finrank Ω (w.sublevel (tray F A B) i (n+1)) +
        finrank Ω (bin (tray F A B) (i+1) 0) ≤
      finrank Ω (successive U F (i+1)) + finrank Ω (bin (tray F A B) i 0) +
        finrank Ω (w.sublevel (tray F A B) (i+1) (n+1+x)) := by
  let q := tray F A B
  let T := w.sublevel q i (n+1)
  let V := bin q (i+1) 0
  let L := T ⊔ times F V
  have hu₀ := Submodule.finiteDimensional_of_le (success_le l hu i)
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have a : L ⊔ successive U F i ≤ bin q i 0 := by
    refine sup_le (sup_le (sublevel_le ..) ?_) (success_le l hu i)
    rintro _ ⟨Q,hQ,rfl⟩
    exact (mul_bin l).mpr hQ
  have b : L ⊓ successive U F i ≤ times F (successive U F (i+1)) := by
    rintro Q ⟨h,hQ⟩
    by_cases hd : F ∣ Q
    · obtain ⟨Z₀,rfl⟩ := hd
      exact ⟨_,success_step.mpr hQ,rfl⟩
    obtain ⟨Z₀,hZ,_,⟨Y₀,_,rfl⟩,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨hz,hh⟩ := mem_sublevel.mp hZ
    have hf : vertical F F = 0 := by
      have hr : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
      rw [vertical_free F l.free,hr,map_zero]
    have heq : vertical F Z₀ = vertical F Q := by
      change Z₀+F*Y₀=Q at he
      rw [←he,map_add,map_mul,hf,zero_mul,add_zero]
    obtain ⟨e,he',hv⟩ := ho _ hQ hd _ hz heq
    exact ((hh e he').not_ge hv).elim
  have c : T ⊓ times F V ≤ times F (w.sublevel q (i+1) (n+1+x)) := by
    rintro _ ⟨h,R',_,rfl⟩
    exact ⟨_,mul_sublevel l sc hs h,rfl⟩
  have ha := Submodule.finrank_mono a
  have hb := Submodule.finrank_mono b
  have hc := Submodule.finrank_mono c
  have hd := Submodule.finrank_sup_add_finrank_inf_eq L (successive U F i)
  have he := Submodule.finrank_sup_add_finrank_inf_eq T (times F V)
  rw [rank_times l.prime.ne_zero] at hb hc he
  dsimp only [L,T,V,q] at *
  omega
end Tilt
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}

abbrev Slice (q : Tray) (i : ℕ) := ↥({e | allowed q i 0 e} : Set Vector5)
instance sliceFintype (q : Tray) (i : ℕ) : Fintype (Slice q i) :=
  Fintype.ofEquiv _ (shelfEquiv q i 0).symm

theorem slice_card (q : Tray) (i : ℕ) :
    Fintype.card (Slice q i) = finrank Ω (bin q i 0) := by
  rw [bin,finrank_eq_card_basis (basisRestrictSupport Ω _)]

def hits (w : Tilt) (q : Tray) (i : ℕ) (s : ℚ) :=
  ∑ a : Slice q i, if s ≤ w.pay i a.val then (1:ℚ) else 0

theorem hits_eq (w : Tilt) (q : Tray) (i : ℕ) (s : ℚ) :
    w.hits q i s = (finrank Ω (bin q i 0):ℚ) - finrank Ω (w.sublevel q i s) := by
  let u := fun e : Vector5 => allowed q i 0 e
  let v := fun e : Vector5 => w.pay i e < s
  let e : {a : Slice q i // v a.val} ≃ {a // u a ∧ v a} := Equiv.subtypeSubtypeEquivSubtypeInter u v
  let inst : Fintype {a // u a ∧ v a} := Fintype.ofEquiv {a : Slice q i // v a.val} e
  have hc : finrank Ω (w.sublevel q i s) = Fintype.card {a : Slice q i // v a.val} := by
    rw [sublevel,finrank_eq_card_basis (basisRestrictSupport Ω _)]
    exact Fintype.card_congr e.symm
  rw [hits,←slice_card,hc,Fintype.card_subtype (fun a : Slice q i => v a.val)]
  rw [eq_sub_iff_add_eq]
  have he : ((univ.filter fun a : Slice q i => v a.val).card:ℚ) =
      ∑ a : Slice q i, if v a.val then (1:ℚ) else 0 := by rw [sum_boole]
  rw [he,←sum_add_distrib]
  have h : ∀ a : Slice q i, (if s ≤ w.pay i a.val then (1:ℚ) else 0) +
      (if v a.val then 1 else 0) = 1 := by
    intro a
    dsimp only [v]
    split <;> split <;> linarith
  simp_rw [h]
  simp

theorem integer_steps (t : ℕ) (s : ℚ) :
    (∑ n ∈ range t, if (n+1:ℚ) ≤ s then (1:ℚ) else 0) = (min t ⌊s⌋₊:ℕ) := by
  have h : (range t).filter (fun n : ℕ => (n+1:ℚ) ≤ s) = range (min t ⌊s⌋₊) := by
    ext n
    simp only [mem_filter,mem_range,lt_min_iff]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hn;exact Nat.le_floor (by push_cast;exact hn)
    intro hn
    have hs : 0 ≤ s := by
      by_contra! he
      rw [Nat.floor_of_nonpos he.le] at hn
      omega
    have hn' : n+1 ≤ ⌊s⌋₊ := hn
    exact le_trans (by exact_mod_cast hn' : (n+1:ℚ) ≤ ⌊s⌋₊) (Nat.floor_le hs)
  rw [sum_boole,h,card_range]

theorem rise (r x : ℚ) (t : ℕ) (hx : 0 ≤ x) :
    ((min t ⌊r⌋₊:ℕ):ℚ) - (min t ⌊r-x⌋₊:ℕ) ≤ x+1 := by
  by_cases hr : r ≤ 0
  · rw [Nat.floor_of_nonpos hr,_root_.min_zero,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α:=ℚ) (min t ⌊r-x⌋₊)]
  have ha := Nat.floor_le (lt_of_not_ge hr).le
  have hb := Nat.lt_floor_add_one (r-x)
  simp only [Nat.cast_min]
  rw [sub_le_iff_le_add]
  by_cases h : (t:ℚ) ≤ ⌊r-x⌋₊
  · rw [min_eq_left h]
    linarith [min_le_left (t:ℚ) (⌊r⌋₊:ℚ)]
  rw [min_eq_right (le_of_not_ge h)]
  linarith [min_le_right (t:ℚ) (⌊r⌋₊:ℚ)]

theorem hits_diff (w : Tilt) (q : Tray) (i t : ℕ) (hx : 0 ≤ x) :
    (∑ n ∈ range t, (w.hits q i (n+1)-w.hits q i (n+1+x))) ≤
      (x+1)*finrank Ω (bin q i 0) := by
  have hh := sum_le_sum (s:=univ) (fun a (_:a ∈ (@univ (Slice q i) _)) => rise (w.pay i a.val) x t hx)
  rw [sum_const,card_univ,nsmul_eq_mul,slice_card,mul_comm] at hh
  have hm (a b : ℚ) : a+x ≤ b ↔ a ≤ b-x := by constructor <;> intro <;> linarith
  simp only [hits,←sum_sub_distrib,hm]
  rw [sum_comm]
  simp_rw [sum_sub_distrib,integer_steps]
  rwa [sum_sub_distrib] at hh

theorem hits_first (w : Tilt) (q : Tray) (t : ℕ) (hc : 0 ≤ w.c) (hs : 0 ≤ w.scale) :
    (∑ n ∈ range t, w.hits q 0 (n+1)) ≤ ∑ a : Slice q 0, w.pay 0 a.val := by
  unfold hits
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [integer_steps,Nat.cast_min]
  exact min_le_of_right_le (Nat.floor_le (by unfold pay;rw [Nat.cast_zero,mul_zero,add_zero];positivity))
theorem one_layer (l : PlaneLaw P F d) (sc : 0 ≤ w.scale)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x)
    (hu : U ≤ bin (tray F A B) 0 0)
    (ho : ∀ i < k, w.excludes F U (tray F A B) i n)
    (hk : mass (tray F A B) k 0 = 0) :
    (finrank Ω U:ℚ) ≤ w.hits (tray F A B) 0 (n+1) +
    ∑ i ∈ range k, (w.hits (tray F A B) (i+1) (n+1)-w.hits (tray F A B) (i+1) (n+1+x)) := by
  let q := tray F A B
  let f (i : ℕ) := (finrank Ω (successive U F i):ℚ) - w.hits q i (n+1)
  have hstep (i : ℕ) (hi : i ∈ range k) :
      f i - f (i+1) ≤ w.hits q (i+1) (n+1) - w.hits q (i+1) (n+1+x) := by
    have h := Nat.cast_le (α:=ℚ) |>.mpr (rank_step l sc hs hu (ho i (mem_range.mp hi)))
    simp only [Nat.cast_add] at h
    simp only [f,hits_eq,q]
    linarith only [h]
  have he := sum_le_sum hstep
  have hb := sum_backward f 0 k
  simp only [zero_add] at hb
  rw [hb] at he
  have hz := mass_six q k 0
  have hk' : mass q k 0 = 0 := hk
  rw [hk',zero_mul,zero_mul] at hz
  have hl : f k ≤ 0 := by
    have h₀ := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
    have h₁ : 0 ≤ w.hits q k (n+1) := by
      unfold hits
      apply sum_nonneg; intro a _;split <;> norm_num
    unfold f
    dsimp only [q] at *
    linarith only [hz,h₀,h₁]
  have h0 : f 0 = (finrank Ω U:ℚ) - w.hits q 0 (n+1) := by unfold f;rw [success_zero]
  rw [h0] at he
  dsimp only [q] at *
  linarith only [he,hl]

theorem tally (l : PlaneLaw P F d) (sc : 0 ≤ w.scale) (hc : 0 ≤ w.c)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x) (hx : 0 ≤ x) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < k, w.excludes F (V n) (tray F A B) i n)
    (hk : mass (tray F A B) k 0 = 0) (t : ℕ) :
    (∑ n ∈ range t, (finrank Ω (V n):ℚ)) ≤
      (∑ a : Slice (tray F A B) 0, w.pay 0 a.val) +
      (x+1)*series k (fun j => (finrank Ω (bin (tray F A B) j 0):ℚ)) := by
  have hf := sum_le_sum (s:=range t) fun n _ => one_layer l sc hs (hu n) (ho n) hk
  rw [sum_add_distrib] at hf
  refine hf.trans (add_le_add (hits_first w _ t hc sc) ?_)
  rw [sum_comm,series,mul_sum]
  exact sum_le_sum fun i _ => hits_diff w _ (i+1) t hx
end Tilt
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}

private def bar : Tilt := ⟨1,0,0,0,1⟩

theorem high_card (q : Tray) (j : ℕ) :
    (∑ a : Slice q 0, if j ≤ a.val 2 then (1:ℚ) else 0) = (finrank Ω (bin q 0 j):ℚ) := by
  have he : bar.sublevel q 0 j = fringe q 0 j := by
    apply Submodule.ext
    intro Q
    rw [mem_sublevel,fringe,Submodule.mem_inf,mem_restrictSupport_iff]
    simp only [pay,bar,key,zero_mul,one_mul,add_zero,zero_add,Nat.cast_lt]
    exact ⟨fun h => ⟨h.1,fun _ he => h.2 _ he⟩,fun h => ⟨h.1,fun _ he => h.2 he⟩⟩
  have hh := hits_eq bar q 0 j
  rw [he] at hh
  simp only [hits,pay,key,bar,zero_mul,one_mul,add_zero,zero_add,Nat.cast_le] at hh
  rw [hh]
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (fringe q 0 j)
    (times (MvPolynomial.X 2 ^ j) (bin q 0 j))
  have hx : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [split_jet,cut_disjoint,finrank_bot,add_zero,rank_times hx] at hr
  rw [hr,Nat.cast_add]
  ring

theorem vertical_sum (q : Tray) :
    6*(∑ a : Slice q 0, (a.val 2:ℚ)) = (column q.A q.B 0:ℚ)*q.a*q.b := by
  rw [←first_full,series,Finset.sum_mul,Finset.sum_mul]
  simp_rw [←mass_six,←high_card]
  rw [←Finset.mul_sum,sum_comm (s:=range 14447)]
  refine congrArg (fun z : ℚ => 6*z) ?_
  apply sum_congr rfl
  intro a _
  have hu : allowed q 0 0 a.val := a.property
  have hl : a.val 2 ≤ 14447 := by unfold allowed at hu; omega
  have he : (range 14447).filter (fun j : ℕ => j+1 ≤ a.val 2) = range (a.val 2) := by
    ext j; simp only [mem_filter,mem_range];omega
  rw [sum_boole,he,card_range]

theorem side_sum (q : Tray) :
    2*(∑ a : Slice q 0, (a.val 4:ℚ)) ≤ (q.b:ℚ)*q.B*finrank Ω (bin q 0 0) := by
  let f (z : ShelfBox q 0 0) := (z.2.2.val:ℚ)
  have he : (∑ a : Slice q 0, (a.val 4:ℚ)) = ∑ z, f z :=
    Fintype.sum_equiv (shelfEquiv q 0 0) _ f (fun _ => rfl)
  let flip : ShelfBox q 0 0 ≃ ShelfBox q 0 0 :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) Fin.revPerm)
  have hh : (∑ z, f z) = ∑ z, f (flip z) := (Fintype.sum_equiv flip _ f (fun _ => rfl)).symm
  have hl (z : ShelfBox q 0 0) : f z+f (flip z) ≤ (q.b:ℚ)*q.B := by
    change (z.2.2.val:ℚ) + (z.2.2.rev.val:ℚ) ≤ _
    exact_mod_cast (show z.2.2.val + z.2.2.rev.val ≤ q.b*q.B by
      have := z.2.2.isLt
      simp only [Fin.val_rev,Nat.sub_zero] at *
      omega)
  rw [he,two_mul,←slice_card,Fintype.card_congr (shelfEquiv q 0 0)]
  nth_rw 2 [hh]
  rw [←sum_add_distrib]
  refine (sum_le_sum (s:=univ) fun z _ => hl z).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

end Tilt
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}
variable {p : Pitch} {m : ℚ} {r : ℕ}

theorem intercept (w : Tilt) (q : Tray) (sc : 0 ≤ w.scale)
    (hc : w.c+w.scale*w.s*((q.b:ℚ)*q.B)/2 ≤ m*p.c)
    (hv : w.scale*w.v ≤ m*p.v) :
    6*(∑ a : Slice q 0, w.pay 0 a.val) ≤
      m*(p.c*(wall q:ℚ)+p.v*(column q.A q.B 0:ℚ))*q.a*q.b := by
  have h : ∀ a : Slice q 0, w.pay 0 a.val =
      w.c+w.scale*w.v*(a.val 2)+w.scale*w.s*(a.val 4) := by
    intro a
    unfold pay key
    push_cast
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_const,
    card_univ,nsmul_eq_mul,slice_card]
  have hh := mul_le_mul_of_nonneg_left (side_sum q) (show 0 ≤ w.scale*w.s by positivity)
  have ha := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) (finrank Ω (bin q 0 0)))
  have hb := mul_le_mul_of_nonneg_right hv
    (show (0:ℚ) ≤ ∑ a : Slice q 0, (a.val 2:ℚ) by positivity)
  have h0 : 6*(finrank Ω (bin q 0 0):ℚ) = (wall q:ℚ)*q.a*q.b := by
    rw [mass_six,first_mass,wall]
    push_cast;ring
  linarith only [hh,ha,hb,congrArg (fun z : ℚ => m*p.c*z) h0,
    congrArg (fun z : ℚ => m*p.v*z) (vertical_sum q)]

theorem raw (p : Pitch) (q : Tray) (r k : ℕ) (g : Grid (mass q))
    (hg : p.good q r k = true) :
    4*(p.c*(wall q:ℚ)+p.v*(column q.A q.B 0:ℚ)+
      ((denRoof:ℚ)-p.u)*series (r*k) (fun i => mass q i 0)) ≤ (p.units q r k:ℚ) := by
  have h := p.flat_sum hg g
  simp only [Pitch.roof] at h
  unfold Pitch.units
  apply le_trans _ (nat_sub_up _ _)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,show 0 ≤ (4:ℚ)*p.t*column q.A q.B (p.stop 0) by positivity,
    show 0 ≤ (p.z:ℚ)*p.y*p.diag q r k by positivity]

theorem bound (l : PlaneLaw P F d) (ha : 0 < planeA F) (hb : 0 < planeB F)
    (sc : 0 ≤ w.scale) (hc : 0 ≤ w.c)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x) (hx : 0 ≤ x) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, w.excludes F (V n) (tray F A B) i n)
    (hm : 0 ≤ m) (h₀ : w.c+w.scale*w.s*((planeB F:ℚ)*B)/2 ≤ m*p.c)
    (h₁ : w.scale*w.v ≤ m*p.v) (h₂ : x+1 ≤ m*((denRoof:ℚ)-p.u))
    (hg : p.good (tray F A B) r k = true) (t : ℕ) :
    4*(6*(∑ n ∈ range t, (finrank Ω (V n):ℚ))) ≤
      m*(p.units (tray F A B) r k:ℚ)*planeA F*planeB F := by
  let q := tray F A B
  have g := mass_grid (A:=A) (B:=B) l ha hb
  have hz : mass q (r*k) 0 = 0 := by
    obtain ⟨_,_,_,_,hh⟩ := of_decide_eq_true hg
    exact grid_zero_at _ (by simpa [q] using hh)
  have he := tally l sc hc hs hx hu ho hz t
  have hi := intercept w q sc h₀ h₁
  have hj := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ series (r*k) (fun i => (finrank Ω (bin q i 0):ℚ)) by unfold series;positivity)
  have hs' : 6*series (r*k) (fun i => (finrank Ω (bin q i 0):ℚ)) =
      series (r*k) (fun i => mass q i 0)*q.a*q.b := by
    simp only [series,Finset.mul_sum,Finset.sum_mul,mass_six]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (raw p q r k g hg) hm) (Nat.cast_nonneg q.a)) (Nat.cast_nonneg q.b)
  have hs'' := congrArg (fun z : ℚ => m*((denRoof:ℚ)-p.u)*z) hs'
  dsimp only [q,tray] at *
  linarith only [he,hi,hj,hs'',ht]
end Tilt
end Iris71.Geo.Radial
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}

def clipped (r : Tangent) (q : Tray) (i j τ B : ℕ) :=
  envelope r q i j τ-r.e*r.β*q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)
theorem LayerCaps.height_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    (sizesAt q d w A B j τ 2:ℚ)+1 ≤ q.b*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
  have hw : (w:ℚ)+q.y*i = 28892 := by exact_mod_cast a.index
  have hb : (q.b:ℚ) ≠ 0 := by exact_mod_cast p.b.ne'
  have hy : 1 ≤ q.y := a.pos
  have h₁ : 1 ≤ (q.b:ℚ) := by exact_mod_cast p.b
  have h₂ : 1 ≤ (q.y:ℚ) := by exact_mod_cast hy
  have h₃ : 0 ≤ (q.b:ℚ)*(2*q.y-1) := mul_nonneg (by positivity) (by linarith)
  change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1 ≤ _
  have heq : (q.b:ℚ)*((B:ℚ)/q.b) = B := mul_div_cancel₀ _ hb
  dsimp only [boundV]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub a.jw,Nat.cast_sub hy]
  have he := mul_le_mul_of_nonneg_left a.k h₃
  linarith only [he,h₁,congrArg (fun z : ℚ => q.b*z) hw,
    congrArg (fun z : ℚ => q.y*z) heq]
theorem LayerCaps.combined_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    ((sizesAt q d w A B j τ 1 + p7000*sizesAt q d w A B j τ 2:ℕ):ℚ) ≤ p7000*q.b*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
  have hp : 0 < (p7000:ℚ) := by norm_num [p7000]
  have ht : (sizesAt q d w A B j τ 1:ℚ) ≤ p7000 := by exact_mod_cast (a.first_bound p).le
  rw [Nat.cast_add,Nat.cast_mul]
  calc
    _ ≤ (p7000:ℚ) + p7000*sizesAt q d w A B j τ 2 := add_le_add ht le_rfl
    _ = (p7000:ℚ)*((sizesAt q d w A B j τ 2:ℚ)+1) := by ring
    _ ≤ _ := by
      rw [mul_assoc (p7000:ℚ) (q.b:ℚ)]
      exact mul_le_mul_of_nonneg_left (a.height_clip p) hp.le
theorem LayerCaps.vpos_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    0 ≤ (boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
  have hp : 0 < (q.b:ℚ) := by exact_mod_cast p.b
  exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height_clip p)) hp
theorem LayerCaps.finish_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h)
    (hc : n+1 ≤ 3*h*(i+j)+(47294+h)*m)
    (hm : 0 < m → (m:ℚ) ≤ (r.L+r.α)*sizesAt q d w A B j τ 0 + r.β*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b))) :
    (n+1:ℚ) ≤ (3*h:ℚ)*clipped r q i j τ B := by
  have h₀ : (n+1:ℚ) ≤ (3*h:ℚ)*(i+j)+(47294+h:ℚ)*m := by exact_mod_cast hc
  have hp := a.vpos_clip p
  have hs : 0 ≤ r.L+r.α := add_nonneg p.Lpos.le p.α
  have h₁ : (m:ℚ) ≤ (r.L+r.α)*boundX q i j τ+r.β*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
    rcases Nat.eq_zero_or_pos m with h|h
    · rw [h,Nat.cast_zero]
      exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
    exact hm h
  have h₂ := mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ r.e*(3*h) by exact (le_trans (by positivity) p.ebound))

  dsimp only [clipped,envelope,boundX,boundK,boundV] at h₃ ⊢
  linarith only [h₀,h₂,h₃]
def TrimPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h n i A B d : ℕ}
    {P : Ideal R} {F Q : R} {G : Root F} {H : Raw} {r : Tangent},
    Packet g s t h → 980 ≤ h → h ≤ 5433 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    Fits r (tray F A B) h →
    (∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z)) →
    r.μ*p7000*planeB F < (Γ.card:ℚ) →
    Q ∈ successive (layers g s t h (planeA F*A) (planeB F*B) n) F i →
    ¬F ∣ Q → ∀ Q₀ ∈ bin (tray F A B) i 0, vertical F Q₀ = vertical F Q →
    ∃ e ∈ Q₀.support, (vertical F Q).rootMultiplicity G ≤ e 2 ∧
      (n+1:ℚ) ≤ (3*h:ℚ)*clipped r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree) (e 4)
theorem trim_price (v : ValuePrice) (v₁ : NarrowValue) : TrimPrice := by
  intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn Q₀ h₀ heq
  let j := (vertical F Q).rootMultiplicity G
  obtain ⟨d',w,A',B',c₀,hD⟩ := l.sizes hn (show (vertical F Q).rootMultiplicity G = j from rfl)
    (success_le p u.layers_le i hq)
  have hne : ¬F ∣ Q₀ := by
    rintro ⟨a,rfl⟩
    apply hn
    apply vertical_dvd l.prime l.free l.balance.positive
    have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [←heq,map_mul,vertical_free F l.free,hv,map_zero,zero_mul]
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup _ (support_nonempty.mpr
    (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))) (fun e : Vector5 => e 2)
  have ha' : j ≤ a 2 := by
    have hx := l.root_le (G:=G) hne
    rw [heq,degreeOf_eq_sup,ea] at hx
    exact hx
  let top := Q₀.support.filter (fun e => j ≤ e 2)
  obtain ⟨e,he,ee⟩ := exists_mem_eq_sup _ (show top.Nonempty from
    ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩) (fun u : Vector5 => u 4)
  obtain ⟨he₀,hj⟩ := mem_filter.mp he
  refine ⟨e,he₀,hj,?_⟩
  have hB := (mem_bin.mp h₀ e he₀).2.2.2
  let big := planeA F*A-planeA F*i-1
  have hleft : A' ≤ big := by
    have hl' := c₀.left
    dsimp only [tray] at hl'
    unfold big
    omega
  have hD' : Dims Q d' w big B' := by
    intro a ha
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hD a ha
    exact ⟨h₁,h₂,h₃.trans hleft,h₄⟩
  have c : LayerCaps (tray F A B) i j d' w big (e 4) (vertical F Q).natDegree :=
    { c₀ with
      right := hB
      left := by
        have hl' := c₀.left
        dsimp only [tray,big] at *
        omega }
  have hh' : Higher Q₀ d' w big (e 4) j := by
    intro u hu hv
    have ⟨hd,hw,ha,_⟩ := mem_bin.mp h₀ u hu
    have hd' := c.total
    have hw' := c.index
    have left := c₀.left
    refine ⟨by omega,by omega,?_,(le_sup (s:=top) (f:=fun u : Vector5 => u 4)
      (mem_filter.mpr ⟨hu,hv⟩)).trans_eq ee⟩
    dsimp only [tray,big] at left ha ⊢
    omega
  obtain ⟨m,hm,hstep⟩ := cover_steps h n i j
  apply c.finish_clip u hm
  intro hpos
  have hw : w/2 < p7000 := by have := c.index;unfold p7000;omega
  obtain ⟨f,hf,hb,hV⟩ := l.high_sweep hD' hh' heq hn hw (show (vertical F Q).rootMultiplicity G = j from rfl)
    (show 3*h ≤ 47294+h by omega) (hstep hpos)
  have h₀ : ∀ k, degreeOf k f ≤ sizesAt (tray F A B) d' w big (e 4) j (vertical F Q).natDegree k := hb
  obtain ⟨hc,he,hd⟩ := collapse_bounds hf ((h₀ 1).trans_lt (c.first_bound u))
  refine u.measure v v₁ pk hl hh hs hpos hc
    (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
    (hd.trans (h₀ 0)) ?_ u.b ht (c.combined_clip u)
  intro z he'
  apply collapse_order (seeds_eq g s z)
  apply hV _ (hz z he')
  change F^i*Q ∈ layers g s t h (planeA F*A) (planeB F*B) n at hq
  exact hq.2 _ ⟨z,hs he',rfl⟩
end Iris71.Geo.Radial
end
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Iris71.Certificate

structure Beam where
  c : ℕ
  u : ℕ
  v : ℕ
  z : ℕ
  s : ℕ
  g : ℕ
def Cue.beam (u : Cue) (r : Ticket) (lo hi : ℕ) : Beam :=
  let v := denRoof-u.vert r lo hi
  let z := 2*u.bend r lo hi
  let s := 2*capE lo*u.β*r.y
  ⟨u.origin r lo hi,u.horiz r lo hi,v,z,s+(s*z+(v-z)-1)/(v-z),s⟩
namespace Beam
def pad : ℕ := 740740740740740740741
def mulAt (h : ℕ) := (3*h:ℚ)/denRoof
def slope (p : Beam) (h : ℕ) := mulAt h*((denRoof:ℚ)-↑(p.u+(p.s-p.g):ℕ))
def tilt (p : Beam) (h b B : ℕ) : Tilt :=
  ⟨p.v*b,p.s,mulAt h*((p.c:ℚ)-p.g*B),mulAt h*((denRoof:ℚ)-p.u+p.g),mulAt h/b⟩
def pitch (p : Beam) (B : ℕ) : Pitch :=
  ⟨p.c-(2*p.g-p.s)*B/2,p.u+(p.s-p.g)-pad,p.v,1,0,1⟩
def check (p : Beam) (B : ℕ) := decide (pad ≤ p.u+(p.s-p.g) ∧ p.u+(p.s-p.g) ≤ denRoof ∧
  0 < p.v ∧ p.z ≤ p.v ∧ p.g*p.v ≤ (p.v-p.z)*p.s ∧ p.g ≤ p.s ∧
  p.s ≤ 2*p.g ∧ p.g*B ≤ p.c)
variable {p : Beam} {B b h i j τ : ℕ} {e : Vector5} {u : Cue} {r : Ticket}
theorem mul_pos (h : ℕ) : 0 ≤ mulAt h :=
  div_nonneg (by positivity) denRoof_pos.le
theorem tilt_eq (p : Beam) (h B i : ℕ) (hb : 0 < b) (e : Vector5) :
    (p.tilt h b B).pay i e = mulAt h*((p.c:ℚ)+((denRoof:ℚ)-p.u)*i+
      (p.v*e 2+p.s*((e 4:ℚ)/b))-p.g*((B:ℚ)-i)) := by
  have hb' : (b:ℚ) ≠ 0 := by positivity
  simp only [tilt,Tilt.pay,Tilt.key,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

theorem splice (v z s g j τ m B a : ℚ)
    (hv : 0 < v) (hz : 0 ≤ z) (h₀ : z ≤ v)
    (hg : g*v ≤ (v-z)*s) (hb : 0 ≤ a)
    (ht : v*τ ≤ m) (hj : v*j+s*a ≤ m) :
    v*j+z*(τ-j)-g*(B-a) ≤ m-g*B := by
  apply le_of_mul_le_mul_left _ hv
  linarith only [mul_le_mul_of_nonneg_left ht hz,
    mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr h₀),
    mul_le_mul_of_nonneg_right hg hb]
theorem cut (ok : p.check B = true) (hb : 0 < b) (_he : e 4+b*i < b*B)
    (hj : j ≤ e 2) {f : Vector5}
    (ht : p.v*b*τ ≤ p.v*b*f 2+p.s*f 4)
    (hm : p.v*b*e 2+p.s*e 4 ≤ p.v*b*f 2+p.s*f 4) :
    mulAt h*((p.c:ℚ)+((denRoof:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-
      p.g*((B:ℚ)-i-(e 4:ℚ)/b)) ≤ (p.tilt h b B).pay i f := by
  obtain ⟨_,_,hv,hz,hg,_,_,_⟩ := of_decide_eq_true ok
  have h₀ : (p.g:ℚ)*p.v ≤ ((p.v:ℚ)-p.z)*p.s := by
    rw [← Nat.cast_sub hz]
    exact_mod_cast hg
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  let m : ℚ := p.v*f 2+p.s*((f 4:ℚ)/b)
  have ht' : (p.v:ℚ)*τ ≤ m := by
    have h₁ := Nat.cast_le (α:=ℚ) |>.mpr ht
    push_cast at h₁
    unfold m
    field_simp
    linarith only [h₁]
  have hj' : (p.v:ℚ)*j+p.s*((e 4:ℚ)/b) ≤ m := by
    have h₁ := Nat.cast_le (α:=ℚ) |>.mpr ((Nat.add_le_add_right (Nat.mul_le_mul_left (p.v*b) hj) (p.s*e 4)).trans hm)
    push_cast at h₁
    unfold m
    field_simp
    linarith only [h₁]
  have hcut := splice _ _ _ _ _ _ _ ((B:ℚ)-i) _ (by exact_mod_cast hv) (by positivity)
    (by exact_mod_cast hz) h₀ (by positivity) ht' hj'
  rw [tilt_eq p _ _ _ hb]
  apply mul_le_mul_of_nonneg_left _ (mul_pos h)
  dsimp only [m] at hcut
  linarith only [hcut]
end Beam
open Beam Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : Ticket} {u : Cue} {lo hi h i j τ a b : ℕ}
theorem Cue.short (hy : 0 < r.y) (hx : r.y ≤ r.x)
    (ok : (u.beam r lo hi).check u.B = true) (a b i j τ B : ℕ) :
    let p := u.beam r lo hi
    (denRoof:ℚ)*clipped (u.tangent lo hi) (u.box r a b) i j τ B =
      (p.c:ℚ)+((denRoof:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-p.g*((u.B:ℚ)-i-(B:ℚ)/b) := by
  obtain ⟨_,_,hv,_⟩ := of_decide_eq_true ok
  change 0 < denRoof-u.vert r lo hi at hv
  have he : u.vert r lo hi ≤ denRoof := by omega
  dsimp only [clipped]
  rw [mul_sub,u.line lo hi a b i j τ hy hx]
  simp only [beam,Nat.cast_sub he,Nat.cast_mul,Nat.cast_ofNat]
  simp only [tangent,box,rat,denRoof,scale12]
  norm_num
  ring

theorem Cue.beam_excludes {P : Ideal R} {F : R} {G : Root F} {H : Raw}
    {g : Decoders} {s : K} {t Γ : Finset K} {d n : ℕ}
    (tp : TrimPrice) (pk : Packet g s t h) (hl : 980 ≤ h) (hh : h ≤ 5433)
    (ht : Γ ⊆ t) (l : PlaneLaw P F d) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (fit : Fits (u.tangent lo hi) (tray F u.A u.B) h)
    (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (hbig : (u.tangent lo hi).μ*p7000*planeB F < (Γ.card:ℚ))
    (eq : tray F u.A u.B = u.box r (planeA F) (planeB F))
    (hy : 0 < r.y) (hx : r.y ≤ r.x) (ok : (u.beam r lo hi).check u.B = true) (i : ℕ) :
    ((u.beam r lo hi).tilt h (planeB F) u.B).excludes F
      (layers g s t h (planeA F*u.A) (planeB F*u.B) n) (tray F u.A u.B) i n := by
  intro Q hQ hd Q₀ h₀ he
  have hne : ¬F ∣ Q₀ := by
    rintro ⟨a,rfl⟩
    apply hd
    apply vertical_dvd p.prime p.free p.balance.positive
    have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [←he,map_mul,vertical_free F p.free,hv,map_zero,zero_mul]
  obtain ⟨e,he',hj,ht'⟩ := tp pk hl hh ht l gr p fit hs hbig hQ hd Q₀ h₀ he
  let q := u.beam r lo hi
  let key := fun e : Vector5 => q.v*planeB F*e 2+q.s*e 4
  have hQ₀ := support_nonempty.mpr (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))
  obtain ⟨f,hf,ef⟩ := exists_mem_eq_sup _ hQ₀ key
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup _ hQ₀ (fun e : Vector5 => e 2)
  have hd' : (vertical F Q).natDegree ≤ a 2 := by
    rw [←he,←ea,←degreeOf_eq_sup]
    exact Polynomial.natDegree_map_le.trans (unpack_degree 2 Q₀)
  have hm : q.v*planeB F*(vertical F Q).natDegree ≤ key f :=
    (Nat.mul_le_mul_left _ hd').trans ((Nat.le_add_right _ _).trans ((le_sup (f:=key) ha).trans_eq ef))
  refine ⟨f,hf,ht'.trans (le_trans (le_of_eq ?_) (Beam.cut (h:=h) ok fit.b
    ((mem_bin.mp h₀ e he').2.2.2) hj hm ((le_sup (f:=key) he').trans_eq ef)))⟩
  rw [eq,← Cue.short hy hx ok (planeA F)]
  unfold mulAt
  field_simp [denRoof_pos.ne']
  rfl
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Beam
variable {p : Beam} {h b B : ℕ} {F : R}

theorem prop (ok : p.check B = true) (hb : 0 < b) (hh : 901 ≤ h) :
    let w := p.tilt h b B
    let d := p.pitch B
    0 ≤ w.scale ∧ 0 ≤ w.c ∧ w.h ≤ w.scale*(w.s*b:ℕ)+p.slope h ∧ 0 ≤ p.slope h ∧
    w.c+w.scale*w.s*((b:ℚ)*B)/2 ≤ mulAt h*d.c ∧ w.scale*w.v ≤ mulAt h*d.v ∧
    p.slope h+1 ≤ mulAt h*((denRoof:ℚ)-d.u) := by
  obtain ⟨hl,hu,_,_,_,hs,hd,hc⟩ := of_decide_eq_true ok
  have hb' : (b:ℚ) ≠ 0 := by positivity
  have hm := mul_pos h
  have h₀ : (p.g:ℚ)*B ≤ p.c := by exact_mod_cast hc
  have h₂ : (↑(p.u+(p.s-p.g):ℕ):ℚ) ≤ denRoof := by exact_mod_cast hu
  dsimp only [tilt,pitch,slope]
  refine ⟨by positivity,mul_nonneg hm (sub_nonneg.mpr h₀),?_,
    mul_nonneg hm (sub_nonneg.mpr h₂),?_,?_,?_⟩
  · rw [Nat.cast_mul,show mulAt h/(b:ℚ)*((p.s:ℚ)*b) = mulAt h*p.s by field_simp]
    rw [Nat.cast_add,Nat.cast_sub hs]
    exact le_of_eq (by ring)
  · have hl' : ((2*p.g-p.s)*B/2:ℕ)*2 ≤ (2*p.g-p.s)*B := Nat.div_mul_le_self _ _
    have hl'' := Nat.cast_le (α:=ℚ) |>.mpr hl'
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat] at hl''
    have hl₀ := nat_sub_up p.c ((2*p.g-p.s)*B/2)
    have he : (p.c:ℚ)-p.g*B+p.s*B/2 ≤ (↑(p.c-(2*p.g-p.s)*B/2:ℕ):ℚ) := by
      linarith only [hl'',hl₀]
    rw [show mulAt h/b*p.s*((b:ℚ)*B)/2 = mulAt h*(p.s*B/2) by field_simp,
      ←mul_add]
    exact mul_le_mul_of_nonneg_left he hm
  · rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)
  · rw [Nat.cast_sub hl]
    have hmin : 1 ≤ mulAt h*pad := by
      have hh' : (901:ℚ) ≤ h := by exact_mod_cast hh
      norm_num [mulAt,pad,denRoof,scale12]
      linarith
    linarith only [hmin]

theorem under {a b lo h : ℕ} {V : ℕ → System} {P : Ideal R}
    {r k A : ℕ} (l : PlaneLaw P F 1)
    (hl : 0 < lo) (ht : lo ≤ h) (hh : 901 ≤ h)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ planeA F*A) (hb' : b ≤ planeB F*B)
    (pa : 0 < planeA F) (pb : 0 < planeB F)
    (ok : p.check B = true) (hg : (p.pitch B).good (tray F A B) r k = true)
    (hc : costCheck lo a b ((p.pitch B).units (tray F A B) r k) (wall (tray F A B)) = true)
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, (p.tilt h (planeB F) B).excludes F (V n) (tray F A B) i n)
    (t : ℕ) :
    6*(∑ n ∈ range t, (finrank Ω (V n):ℚ)) <
      density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)*planeA F*planeB F := by
  obtain ⟨sc,hcp,hs,hx,h₀,h₁,h₂⟩ := prop ok pb hh
  have ht' := Tilt.bound l pa pb sc hcp hs hx hu ho (mul_pos h) h₀ h₁ h₂ hg t
  have hd := density_compare hl ha hb hc
  have hw := mul_le_mul_of_nonneg_left (density_mono hl ha hb ht ha' hb')
    (show 0 ≤ (4:ℚ)*denRoof*88021*wall (tray F A B) by positivity)
  have hp : 0 < (h:ℚ) := by exact_mod_cast hl.trans_le ht
  have he : mulAt h*((p.pitch B).units (tray F A B) r k:ℚ) <
      4*(density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)) := by
    rw [mulAt,div_mul_eq_mul_div]
    apply (div_lt_iff₀ denRoof_pos).mpr
    linarith only [mul_lt_mul_of_pos_left hd hp,mul_le_mul_of_nonneg_left hw hp.le]
  have hu' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
    (show (0:ℚ) < planeA F by exact_mod_cast pa)) (show (0:ℚ) < planeB F by exact_mod_cast pb)
  linarith only [hu',ht']
end Beam
end Iris71.Geo.Radial
end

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
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}

def Cue.tiltTest (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  let q := u.box r r.al r.bl
  let t := u.beam r lo hi
  let d := t.pitch u.B
  u.pre r lo hi && t.check u.B && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
theorem Cue.tilt_regular (tp : TrimPrice) (sp : SupplyPrice7101) (pk : Packet g s t h)
    (ht : Γ ⊆ t) (hl : lo ≤ h) (hh : h ≤ hi)
    (l : PlaneLaw P F 1) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = r.x) (hy : planeY F = r.y)
    (hc : Covered r (planeA F) (planeB F)) (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (ok : u.tiltTest r lo hi = true) (he : Coherent u r lo hi) :
    (Γ.card:ℚ) ≤ (u.tangent lo hi).μ*p7000*planeB F := by
  by_contra! hbig
  obtain ⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩ := he
  obtain ⟨fit,ha',_⟩ := coh _ _ _ hc hl hh
  simp only [tiltTest,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,hok⟩,hgood⟩,hcost⟩ := ok
  let q := tray F u.A u.B
  let d := (u.beam r lo hi).pitch u.B
  have ha := h₂.trans_le hc.1
  have hb := h₃.trans_le hc.2.2.1
  have eq : q = u.box r (planeA F) (planeB F) := by simp only [q,box,tray,hx,hy]
  have hg : d.good q u.step u.num = true := eq.symm ▸
    (show d.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood)
  have hv : costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q) = true := by
    rw [eq];exact hcost
  have hl' := h₀.trans hl
  have hh' := hh.trans h₁

  have fit' : Fits (u.tangent lo hi) (tray F u.A u.B) h := by change Fits _ q _;rw [eq];exact fit
  have hw := layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
  have he := Beam.under (V:=layers g s t h (planeA F*u.A) (planeB F*u.B)) l
    (by omega : 0 < lo) hl (by omega) (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB)
    (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
    ha hb hok hg hv (fun _ => fit'.layers_le)
    (fun _ i _ => beam_excludes tp pk hl' hh' ht l gr p fit' hs hbig eq hy₀ hxy hok i)
    (horizon h)
  exact he.not_ge hw
theorem Cue.tilt_valid (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : u.tiltTest r lo hi = true) : r.Valid lo hi := by
  intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
  have hpre := ok
  simp only [Cue.tiltTest,Bool.and_eq_true] at hpre
  have he := coherent hpre.1.1.1
  have hc : Covered r (planeA F) (planeB F) := ⟨ha,ha',hb,hb'⟩
  obtain ⟨G,p⟩ := make_law l gr (he.2.2.1.trans_eq hy.symm)
  let test (z : K) : Prop := Regular F (jetH H) (botH H) (point g s z)
  let reg := Γ.filter test
  let bad := Γ.filter fun z => ¬test z
  have hr : reg ⊆ Γ := Finset.filter_subset ..
  have hb₁ : bad ⊆ Γ := Finset.filter_subset ..
  have hh₀ := tilt_regular tp sp pk (hr.trans ht) hl hh l gr p hx hy hc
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

/- Two tangent rates on disjoint ranges of the translated final exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Mosaic
open Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}

/-- A payment depending on the sum of the layer and vertical indices,
    and on the final exponent translated by the layer. -/
abbrev Meter := ℕ → ℕ → ℚ
variable {w : Meter}
def fee (w : Meter) (q : Tray) (i j : ℕ) (e : Vector5) := w (e 2+j) (e 4+q.b*i)
def part (q : Tray) (i : ℕ) (v : Vector5 → Prop) : System :=
  restrictSupport Ω {e | allowed q i 0 e ∧ v e}
theorem mem_part {v : Vector5 → Prop} :
    Q ∈ part q i v ↔ Q ∈ bin q i 0 ∧ ∀ e ∈ Q.support, v e := by
  rw [part,mem_restrictSupport_iff,mem_bin]
  exact ⟨fun h => ⟨fun _ he => (h he).1, fun _ he => (h he).2⟩,fun h _ he => ⟨h.1 _ he,h.2 _ he⟩⟩
theorem part_le (q : Tray) (i : ℕ) (v : Vector5 → Prop) :
    part q i v ≤ bin q i 0 := fun _ h => (mem_part.mp h).1
instance (q : Tray) (i : ℕ) (v : Vector5 → Prop) : Module.Finite Ω (part q i v) :=
  Submodule.finiteDimensional_of_le (part_le ..)

theorem count (q : Tray) (i : ℕ) (v : Vector5 → Prop) [DecidablePred v] :
    (finrank Ω (part q i v):ℚ) = ∑ a : Slice q i, if v a.val then (1:ℚ) else 0 := by
  let u := fun e : Vector5 => allowed q i 0 e
  let e : {a : Slice q i // v a.val} ≃ {a // u a ∧ v a} := Equiv.subtypeSubtypeEquivSubtypeInter u v
  let inst : Fintype {a // u a ∧ v a} := Fintype.ofEquiv {a : Slice q i // v a.val} e
  have hc : finrank Ω (part q i v) = Fintype.card {a : Slice q i // v a.val} := by
    rw [part,finrank_eq_card_basis (basisRestrictSupport Ω _)]
    exact Fintype.card_congr e.symm
  rw [hc,Fintype.card_subtype (fun a : Slice q i => v a.val),sum_boole]

def paid (w : Meter) (q : Tray) (i j n : ℕ) :=
  ∑ a : Slice q i, if (n+1:ℚ) ≤ fee w q i j a.val then (1:ℚ) else 0

theorem remainder (w : Meter) (q : Tray) (i n : ℕ) :
    (finrank Ω (part q i fun e => fee w q i i e < n+1):ℚ) + paid w q i i n =
    finrank Ω (bin q i 0) := by
  rw [count,paid,←sum_add_distrib,←slice_card]
  rw [←card_univ,←mul_one ((#(univ : Finset (Slice q i))):ℚ),←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro e _
  simp only [←not_le]
  split <;> simp_all

/-- The highest final degree of a nonzero product is attained by a pair
    of terms of highest final degree in both factors. -/
theorem high (l : PlaneLaw P F d) (hn : Q ≠ 0) :
    ∃ e ∈ Q.support, ∃ f ∈ (F*Q).support, f 2 = e 2 ∧ f 4 = e 4+planeB F := by
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup _
    (support_nonempty.mpr (mul_ne_zero l.prime.ne_zero hn)) (fun e : Vector5 => e 4)
  have hh : degreeOf 4 F + degreeOf 4 Q = a 4 := by
    rw [←degreeOf_mul_eq l.prime.ne_zero hn,degreeOf_eq_sup,he]
  obtain ⟨b,hb,e,he',rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul F Q ha)
  have hf := monomial_le_degreeOf 2 hb
  rw [l.free] at hf
  refine ⟨e,he',b+e,ha,?_,?_⟩
  · rw [Finsupp.add_apply];omega
  simp only [Finsupp.add_apply,planeB] at hh ⊢
  have := monomial_le_degreeOf 4 he'
  have := monomial_le_degreeOf 4 hb
  omega

def excludes (w : Meter) (F : R) (U : System) (q : Tray) (i n : ℕ) :=
  ∀ Q ∈ successive U F i, ¬ F ∣ Q →
    ∀ Q₀ ∈ bin q i 0, vertical F Q₀ = vertical F Q →
      ∃ e ∈ Q₀.support, (n+1:ℚ) ≤ fee w q i i e

theorem step (l : PlaneLaw P F d) (hu : U ≤ bin (tray F A B) 0 0)
    (ho : excludes w F U (tray F A B) i n) :
    (finrank Ω (successive U F i):ℚ) + paid w (tray F A B) (i+1) i n ≤
      (finrank Ω (successive U F (i+1)):ℚ) + paid w (tray F A B) i i n := by
  let q := tray F A B
  let T := part q i (fun e => fee w q i i e < n+1)
  let V := part q (i+1) (fun e => (n+1:ℚ) ≤ fee w q (i+1) i e)
  let L := T ⊔ times F V
  have hu₀ := Submodule.finiteDimensional_of_le (success_le l hu i)
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have a : L ⊔ successive U F i ≤ bin q i 0 := by
    refine sup_le (sup_le (part_le ..) ?_) (success_le l hu i)
    rintro _ ⟨Q,hQ,rfl⟩
    exact (mul_bin l).mpr (mem_part.mp hQ).1
  have b : L ⊓ successive U F i ≤ times F (successive U F (i+1)) := by
    rintro Q ⟨h,hQ⟩
    by_cases hd : F ∣ Q
    · obtain ⟨Z₀,rfl⟩ := hd
      exact ⟨_,success_step.mpr hQ,rfl⟩
    obtain ⟨Z₀,hZ,_,⟨Y₀,_,rfl⟩,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨hz,hh⟩ := mem_part.mp hZ
    have hf : vertical F F = 0 := by
      have hr : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
      rw [vertical_free F l.free,hr,map_zero]
    have heq : vertical F Z₀ = vertical F Q := by
      change Z₀+F*Y₀=Q at he
      rw [←he,map_add,map_mul,hf,zero_mul,add_zero]
    obtain ⟨e,he',hv⟩ := ho _ hQ hd _ hz heq
    exact ((hh e he').not_ge hv).elim
  have c : T ⊓ times F V = ⊥ := by
    refine bot_unique ?_
    rintro _ ⟨hQ,zz,hZ,rfl⟩
    by_cases hz : zz = 0
    · simp [hz]
    obtain ⟨e,he,f,hf,h₂,h₄⟩ := high l hz
    have h₁ := (mem_part.mp hQ).2 f hf
    have h₀ := (mem_part.mp hZ).2 e he
    have hj : fee w q i i f = fee w q (i+1) i e := by
      unfold fee
      rw [h₂,h₄, Nat.mul_succ,add_assoc,add_comm (planeB F)]
      rfl
    rw [hj] at h₁
    exact (h₀.not_gt h₁).elim
  have ha := Submodule.finrank_mono a
  have hb := Submodule.finrank_mono b
  have hd := Submodule.finrank_sup_add_finrank_inf_eq L (successive U F i)
  have he := Submodule.finrank_sup_add_finrank_inf_eq T (times F V)
  rw [rank_times l.prime.ne_zero] at hb
  rw [c,finrank_bot,add_zero,rank_times l.prime.ne_zero] at he
  have hh : finrank Ω (successive U F i) + finrank Ω T + finrank Ω V ≤
      finrank Ω (successive U F (i+1)) + finrank Ω (bin q i 0) := by
    change finrank Ω L = _ at he
    omega
  have hr := Nat.cast_le (α:=ℚ) |>.mpr hh
  have ht := remainder w q i n
  have hv : (finrank Ω V:ℚ) = paid w q (i+1) i n := count ..
  simp only [Nat.cast_add,hv] at hr
  dsimp only [T,q] at *
  linarith only [hr,ht]
end Mosaic
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Mosaic
open Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}

variable {w : Meter}
theorem layer_step (l : PlaneLaw P F d) (hu : U ≤ bin (tray F A B) 0 0)
    (ho : ∀ i < k, excludes w F U (tray F A B) i n)
    (hk : mass (tray F A B) k 0 = 0) :
    (finrank Ω U:ℚ) ≤ paid w (tray F A B) 0 0 n +
    ∑ i ∈ range k, (paid w (tray F A B) (i+1) (i+1) n-paid w (tray F A B) (i+1) i n) := by
  let q := tray F A B
  let f (i : ℕ) := (finrank Ω (successive U F i):ℚ) - paid w q i i n
  have hstep (i : ℕ) (hi : i ∈ range k) :
      f i - f (i+1) ≤ paid w q (i+1) (i+1) n - paid w q (i+1) i n := by
    have h := step l hu (ho i (mem_range.mp hi))
    dsimp only [f,q]
    linarith only [h]
  have he := sum_le_sum hstep
  have hb := sum_backward f 0 k
  simp only [zero_add] at hb
  rw [hb] at he
  have hz := mass_six q k 0
  have hk' : mass q k 0 = 0 := hk
  rw [hk',zero_mul,zero_mul] at hz
  have hl : f k ≤ 0 := by
    have h₀ := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
    have h₁ : 0 ≤ paid w q k k n := by
      unfold paid
      apply sum_nonneg; intro a _;split <;> norm_num
    dsimp only [f,q] at *
    linarith only [hz,h₀,h₁]
  have h0 : f 0 = (finrank Ω U:ℚ) - paid w q 0 0 n := by unfold f;rw [success_zero]
  rw [h0] at he
  dsimp only [q] at *
  linarith only [he,hl]

/-- Sum an estimate on the final coordinate separately in every fibre. -/
theorem sum_on_shelf (q : Tray) (i : ℕ) (f g : ℕ → ℕ → ℚ)
    (h : ∀ j, (∑ e ∈ range (q.b*(q.B-i)), f j e) ≤
      ∑ e ∈ range (q.b*(q.B-i)), g j e) :
    (∑ a : Slice q i, f (a.val 2) (a.val 4)) ≤ ∑ a : Slice q i, g (a.val 2) (a.val 4) := by
  have hc (r : ℕ → ℕ → ℚ) : (∑ a : Slice q i, r (a.val 2) (a.val 4)) =
      ∑ z : ShelfBox q i 0, r z.1.1.val z.2.2.val :=
    Fintype.sum_equiv (shelfEquiv q i 0) _ _ (fun _ => rfl)
  rw [hc f,hc g]
  unfold ShelfBox
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_le_sum fun z _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => ?_
  rw [Fin.sum_univ_eq_sum_range (f z.1.val),Fin.sum_univ_eq_sum_range (g z.1.val)]
  exact h _

structure Costs (q : Tray) (w : Meter) (c v x : ℚ) : Prop where
  nn : ∀ j e, 0 ≤ w j e
  start : ∀ j, (∑ e ∈ range (q.b*q.B), w j e) ≤ (q.b*q.B:ℕ)*(c+v*j:ℚ)
  inc : ∀ i j, (∑ e ∈ range (q.b*(q.B-i)), (w (j+1) (e+q.b*i)-w j (e+q.b*i))) ≤
    (q.b*(q.B-i):ℕ)*(x:ℚ)
  mono : ∀ j e, w j e ≤ w (j+1) e

variable {c v x : ℚ}
theorem start_sum (h : Costs q w c v x) (t : ℕ) :
    (∑ n ∈ range t, paid w q 0 0 n) ≤
      c*finrank Ω (bin q 0 0)+v*(∑ a : Slice q 0, (a.val 2:ℚ)) := by
  have hs := sum_on_shelf q 0 w (fun j _ => c+v*j) (fun j => by
    rw [Nat.sub_zero,sum_const,card_range,nsmul_eq_mul]
    exact h.start j)
  simp only [sum_add_distrib,←Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,slice_card] at hs
  rw [mul_comm c]
  refine le_trans ?_ hs
  unfold paid
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [integer_steps,Nat.cast_min]
  exact min_le_of_right_le (Nat.floor_le (by
    simp only [fee,Nat.mul_zero,Nat.add_zero]
    exact h.nn _ _))

theorem inc_sum (h : Costs q w c v x) (i t : ℕ) :
    (∑ n ∈ range t, (paid w q (i+1) (i+1) n-paid w q (i+1) i n)) ≤
      (x+1)*finrank Ω (bin q (i+1) 0) := by
  let f := fun j e => w (j+i+1) (e+q.b*(i+1))-w (j+i) (e+q.b*(i+1))
  have hs := sum_on_shelf q (i+1) (fun j e => f j e+1) (fun _ _ => x+1)
    (fun j => by
      rw [sum_add_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,mul_add]
      exact add_le_add (h.inc _ (j+i)) le_rfl)
  rw [sum_const,card_univ,nsmul_eq_mul,slice_card,mul_comm _ (x+1)] at hs
  refine le_trans ?_ hs
  simp only [paid,←sum_sub_distrib]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_sub_distrib,integer_steps,integer_steps]
  simp only [f,fee,←Nat.add_assoc]
  have he := Tilt.rise (w (a.val 2+i+1) (a.val 4+q.b*(i+1))) (f (a.val 2) (a.val 4)) t
    (sub_nonneg.mpr (h.mono _ _))
  simp only [f,sub_sub_cancel] at he
  exact he

theorem total (l : PlaneLaw P F d) (h : Costs (tray F A B) w c v x) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < k, excludes w F (V n) (tray F A B) i n)
    (hk : mass (tray F A B) k 0 = 0) (t : ℕ) :
    (∑ n ∈ range t, (finrank Ω (V n):ℚ)) ≤
      c*finrank Ω (bin (tray F A B) 0 0)+v*(∑ a : Slice (tray F A B) 0, (a.val 2:ℚ)) +
      (x+1)*series k (fun j => (finrank Ω (bin (tray F A B) j 0):ℚ)) := by
  have hf := sum_le_sum (s:=range t) fun n _ => layer_step l (hu n) (ho n) hk
  rw [sum_add_distrib] at hf
  refine hf.trans (add_le_add (start_sum h t) ?_)
  rw [sum_comm,series,mul_sum]
  exact sum_le_sum fun i _ => inc_sum h i t
end Mosaic
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Mosaic
open Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}

structure Piece where
  d : ℕ
  v : ℕ
  s : ℕ

def Piece.pay (p : Piece) (j : ℕ) (u : ℚ) := (p.d:ℚ)+p.v*j+p.s*u

structure Duo where
  K : ℕ
  front : Piece
  back : Piece

def Duo.read (z : Duo) (b : ℕ) : Meter :=
  fun j e => (if e < b*z.K then z.front else z.back).pay j ((e:ℚ)/b)

def Duo.center (z : Duo) (B : ℕ) :=
  z.K*(2*z.front.d+z.front.s*z.K)+(B-z.K)*(2*z.back.d+z.back.s*(B+z.K))
def Duo.speed (z : Duo) (B : ℕ) := z.K*z.front.v+(B-z.K)*z.back.v

theorem stair (m : ℕ) :
    2*(∑ e ∈ range m, (e:ℚ)) ≤ (m:ℚ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith

theorem half_range (p : Piece) {b : ℕ} (hb : 0 < b) (k a j : ℕ) :
    2*(∑ e ∈ range (b*k), p.pay j (((b*a+e:ℕ):ℚ)/b)) ≤
      (b:ℚ)*k*(2*p.d+2*p.v*j+p.s*(2*(a:ℚ)+k)) := by
  have hbr : 0 < (b:ℚ) := by positivity
  simp only [Piece.pay,Nat.cast_add,Nat.cast_mul,←Finset.mul_sum,←Finset.sum_div,
    sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
  apply le_of_mul_le_mul_right _ hbr
  have h := mul_le_mul_of_nonneg_left (stair (b*k)) (Nat.cast_nonneg (α:=ℚ) p.s)
  rw [Nat.cast_mul] at h
  field_simp
  linarith only [h]

theorem Duo.begin_sum (z : Duo) {b B : ℕ} (hb : 0 < b) (hk : z.K ≤ B) (j : ℕ) :
    2*(∑ e ∈ range (b*B), z.read b j e) ≤
      b*((z.center B:ℚ)+2*z.speed B*j) := by
  have he : b*B = b*z.K+b*(B-z.K) := by rw [←Nat.left_distrib,Nat.add_sub_of_le hk]
  rw [he,sum_range_add]
  have left : (∑ i ∈ range (b*z.K), z.read b j i) =
      ∑ i ∈ range (b*z.K), z.front.pay j (((b*0+i:ℕ):ℚ)/b) := by
    refine sum_congr rfl fun e h => ?_
    simp only [read,if_pos (mem_range.mp h),Nat.mul_zero,Nat.zero_add]
  have right : (∑ i ∈ range (b*(B-z.K)), z.read b j (b*z.K+i)) =
      ∑ i ∈ range (b*(B-z.K)), z.back.pay j (((b*z.K+i:ℕ):ℚ)/b) := by
    refine sum_congr rfl fun e _ => ?_
    simp only [read,if_neg (not_lt.mpr (Nat.le_add_right (b*z.K) e))]
  rw [left,right,mul_add]
  refine le_trans (add_le_add (half_range _ hb _ 0 j) (half_range _ hb _ z.K j)) ?_
  simp only [center,speed,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_sub hk]
  exact le_of_eq (by ring)

theorem Duo.change (z : Duo) (b j e : ℕ) :
    z.read b (j+1) e-z.read b j e =
      if e < b*z.K then (z.front.v:ℚ) else (z.back.v:ℚ) := by
  unfold read Piece.pay
  split <;> push_cast <;> ring

theorem Duo.increment (z : Duo) {B : ℕ} (hk : z.K ≤ B) (hv : z.back.v ≤ z.front.v)
    (b i j : ℕ) :
    (B:ℚ)*(∑ e ∈ range (b*(B-i)), (z.read b (j+1) (e+b*i)-z.read b j (e+b*i))) ≤
      (b*(B-i):ℕ)*(z.speed B:ℚ) := by
  let n := b*(B-i)
  let k := b*(z.K-i)
  have hki : k ≤ n := Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hk _)
  have hl : (range n).filter (fun e => e+b*i < b*z.K) = range k := by
    ext e
    simp only [mem_filter,mem_range]
    unfold k n at *
    simp only [Nat.mul_sub] at hki ⊢
    omega
  have hs : (∑ e ∈ range (b*(B-i)), (z.read b (j+1) (e+b*i)-z.read b j (e+b*i))) =
      (n:ℚ)*z.back.v+k*((z.front.v:ℚ)-z.back.v) := by
    simp_rw [change]
    have ha (e : ℕ) :
        (if e+b*i < b*z.K then (z.front.v:ℚ) else (z.back.v:ℚ)) =
        z.back.v+(if e+b*i < b*z.K then (z.front.v:ℚ)-z.back.v else 0) := by
      split <;> ring
    simp_rw [ha]
    rw [sum_add_distrib,←sum_filter,hl,sum_const,sum_const,card_range,card_range,
      nsmul_eq_mul,nsmul_eq_mul]
  have hm : (B:ℚ)*k ≤ (n:ℚ)*z.K := by
    have h' : B*(z.K-i) ≤ (B-i)*z.K := by
      by_cases hi : i ≤ z.K
      · rw [Nat.mul_sub,Nat.sub_mul,Nat.mul_comm i]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hk) _
      simp [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]
    exact_mod_cast (show B*k ≤ n*z.K by
      unfold k n
      rw [mul_left_comm, mul_assoc b]
      exact Nat.mul_le_mul_left _ h')
  rw [hs]
  change _ ≤ (n:ℚ)*_
  have h := mul_le_mul_of_nonneg_right hm
    (sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr hv))
  simp only [speed,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hk]
  linarith only [h]

theorem Duo.cost (z : Duo) (hb : 0 < q.b) (hB : 0 < q.B)
    (hk : z.K ≤ q.B) (hv : z.back.v ≤ z.front.v) {C V : ℕ}
    (hc : z.center q.B ≤ 2*q.B*C) (hs : z.speed q.B ≤ q.B*V) :
    Costs q (z.read q.b) C V V := by
  have h₀ : (z.center q.B:ℚ) ≤ 2*q.B*C := by exact_mod_cast hc
  have h₁ : (z.speed q.B:ℚ) ≤ q.B*V := by exact_mod_cast hs
  refine ⟨fun j e => ?_,fun j => ?_,fun i j => ?_,fun j e => ?_⟩
  · unfold read Piece.pay
    positivity
  · have h := z.begin_sum hb hk j
    rw [Nat.cast_mul]
    have h₂ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) q.b)
    have h₃ := mul_le_mul_of_nonneg_right h₁
      (show (0:ℚ) ≤ q.b*(j:ℚ) by positivity)
    linarith only [h,h₂,h₃]
  · apply le_of_mul_le_mul_left _ (show (0:ℚ) < q.B by positivity)
    have h := z.increment hk hv q.b i j
    have he := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) (q.b*(q.B-i)))
    linarith only [h,he]
  · rw [←sub_nonneg,change]
    split <;> positivity

theorem scaled {w : Meter} {c v x m : ℚ} (h : Costs q w c v x) (hm : 0 ≤ m) :
    Costs q (fun j e => m*w j e) (m*c) (m*v) (m*x) := by
  refine ⟨fun j e => mul_nonneg hm (h.nn _ _),fun j => ?_,fun i j => ?_,
    fun j e => mul_le_mul_of_nonneg_left (h.mono j e) hm⟩
  · rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (h.start j) hm).trans_eq (by ring)
  · simp only [←mul_sub,←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (h.inc i j) hm).trans_eq (by ring)
end Mosaic
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Mosaic
open Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Beam Flow Ruling
open Iris71.Certificate
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : Ticket} {u : Cue} {lo hi h τ a b : ℕ}

def linked (p : Beam) (B : ℕ) (f a : Piece) :=
  p.check B = true ∧ p.u+p.v=denRoof ∧ p.z ≤ f.v ∧
  f.v*(p.c-p.g*B) ≤ p.z*f.d+(f.v-p.z)*a.d ∧
  f.v*p.v ≤ p.z*f.v+(f.v-p.z)*a.v ∧
  f.v*p.g ≤ (f.v-p.z)*a.s

def Duo.sound (z : Duo) (B : ℕ) :=
  0 < z.front.v ∧ z.K ≤ B ∧ z.back.v ≤ z.front.v ∧
  z.front.d+z.front.v*28892 ≤ z.back.d+z.back.v*28892+z.back.s*z.K

theorem Duo.floor {z : Duo} (hz : z.sound B) (hb : 0 < b) {j e : ℕ} (hj : j ≤ 28892) :
    (z.front.d:ℚ)+z.front.v*j ≤ z.read b j e := by
  obtain ⟨_,_,hv,h⟩ := hz
  unfold read
  split
  · exact le_add_of_nonneg_right (by positivity)
  next he =>
    have hk : (z.K:ℚ) ≤ (e:ℚ)/b := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact_mod_cast (le_of_not_gt he)
    have h₀ := Nat.cast_le (α:=ℚ) |>.mpr h
    push_cast at h₀
    have h₁ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℚ) z.back.s)
    have h₂ := mul_nonneg (sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr hv))
      (show (0:ℚ) ≤ 28892-j by exact sub_nonneg.mpr (by exact_mod_cast hj))
    unfold Piece.pay
    linarith only [h₀,h₁,h₂]

theorem combine {p : Beam} {f a : Piece} (hs : linked p B f a) (hv : 0 < f.v)
    {x m : ℚ} (hx : 0 ≤ x)
    (hh : (f.d:ℚ)+f.v*((τ:ℚ)+i) ≤ m)
    (ha : a.pay (j+i) x ≤ m) :
    (p.c:ℚ)-p.g*B+p.v*((j:ℚ)+i)+p.z*((τ:ℚ)-j)+p.g*x ≤ m := by
  obtain ⟨hok,_,hz,hd,hw,hg⟩ := hs
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := of_decide_eq_true hok
  have h₀ := Nat.cast_le (α:=ℚ) |>.mpr hd
  have h₁ := Nat.cast_le (α:=ℚ) |>.mpr hw
  have h₂ := Nat.cast_le (α:=ℚ) |>.mpr hg
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hb,Nat.cast_sub hz] at h₀ h₁ h₂
  rw [Piece.pay,Nat.cast_add] at ha
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < f.v by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℚ) p.z)
  have h₄ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr hz))
  linarith only [h₀,mul_le_mul_of_nonneg_right h₁
    (show (0:ℚ) ≤ j+(i:ℚ) by positivity),mul_le_mul_of_nonneg_right h₂ hx,h₃,h₄]

theorem link_pay {z : Duo} (hz : z.sound B) {p : Beam} {k : ℕ}
    (hb : 0 < b) (hs : linked p B z.front (if k+b*i < b*z.K then z.front else z.back))
    {r e : ℕ} (hr : r ≤ k) (hj : j ≤ e) {m : ℚ}
    (hh : (z.front.d:ℚ)+z.front.v*((τ:ℚ)+i) ≤ m)
    (ha : z.read b (e+i) (k+b*i) ≤ m) :
    (p.c:ℚ)+((denRoof:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-p.g*((B:ℚ)-i-(r:ℚ)/b) ≤ m := by
  let a₀ := if k+b*i < b*z.K then z.front else z.back
  let x := ((k+b*i:ℕ):ℚ)/b
  have h₁ : a₀.pay (j+i) x ≤ m := by
    apply le_trans _ ha
    change a₀.pay (j+i) x ≤ a₀.pay (e+i) x
    unfold Piece.pay
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.add_le_add_right hj _)) (by positivity))) le_rfl
  have hc := combine hs hz.1 (show 0 ≤ x by unfold x;positivity) hh h₁
  have hi : x = (k:ℚ)/b+i := by
    unfold x
    push_cast
    field_simp
  rw [hi] at hc
  have h₂ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le (α:=ℚ) |>.mpr hr) (Nat.cast_nonneg b)) (Nat.cast_nonneg (α:=ℚ) p.g)
  have h₃ : (p.u:ℚ)+p.v=denRoof := by exact_mod_cast hs.2.1
  linarith only [hc,h₂,congrArg (fun w : ℚ => w*i) h₃]
end Mosaic
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Mosaic
open Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Beam Flow Ruling
open Iris71.Certificate
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : Ticket} {u : Cue} {lo hi h τ a b : ℕ}

variable {g : Decoders} {s : K} {t Γ : Finset K} {H : Raw}
variable {z : Duo}

def Arm (r : Ticket) (z : Duo) (A B lo hi h : ℕ) (F : R) (Γ : Finset K) (a : Piece) : Prop :=
  ∃ u : Cue, Fits (u.tangent lo hi) (tray F A B) h ∧
    (u.tangent lo hi).μ*p7000*planeB F < (Γ.card:ℚ) ∧
    tray F A B = u.box r (planeA F) (planeB F) ∧ u.B = B ∧
    linked (u.beam r lo hi) B z.front a

theorem exclude_pair (tp : TrimPrice) (pk : Packet g s t h) (hl : 980 ≤ h) (hh : h ≤ 5433)
    (ht : Γ ⊆ t) (l : PlaneLaw P F d) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (hy : 0 < r.y) (hx : r.y ≤ r.x) (hz : z.sound B)
    (one : Arm r z A B lo hi h F Γ z.front) (two : Arm r z A B lo hi h F Γ z.back)
    (n i : ℕ) :
    excludes (fun j e => mulAt h*z.read (planeB F) j e) F
      (layers g s t h (planeA F*A) (planeB F*B) n) (tray F A B) i n := by
  intro Q hQ hd Q₀ h₀ he
  let j := (vertical F Q).rootMultiplicity G
  let τ := (vertical F Q).natDegree
  have hne : ¬F ∣ Q₀ := by
    rintro ⟨a,rfl⟩
    apply hd
    apply vertical_dvd p.prime p.free p.balance.positive
    have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [←he,map_mul,vertical_free F p.free,hv,map_zero,zero_mul]
  have hQ₀ := support_nonempty.mpr (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup _ hQ₀ (fun e : Vector5 => e 2)
  have hd' : τ ≤ a 2 := by
    unfold τ
    rw [←he,←ea,←degreeOf_eq_sup]
    exact Polynomial.natDegree_map_le.trans (unpack_degree 2 Q₀)
  have hj : j ≤ a 2 := by
    have hu := p.root_le (G:=G) hne
    rw [he,degreeOf_eq_sup,ea] at hu
    exact hu
  let S := Q₀.support.filter (fun e => j ≤ e 2)
  obtain ⟨e,he',ee⟩ := exists_mem_eq_sup _ (show S.Nonempty from
    ⟨a,mem_filter.mpr ⟨ha,hj⟩⟩) (fun u : Vector5 => u 4)
  obtain ⟨hmem,hj'⟩ := mem_filter.mp he'
  let b := planeB F
  have hgate : Arm r z A B lo hi h F Γ
      (if e 4+b*i < b*z.K then z.front else z.back) := by
    split
    · exact one
    exact two
  obtain ⟨u,fit,hbig,eq,hB,link⟩ := hgate
  obtain ⟨e₀,he₀,hj₀,hr⟩ := tp pk hl hh ht l gr p fit hs hbig hQ hd Q₀ h₀ he
  have hr' : e₀ 4 ≤ e 4 :=
    (le_sup (s:=S) (f:=fun y : Vector5 => y 4) (mem_filter.mpr ⟨he₀,hj₀⟩)).trans_eq ee
  have hai : a 2+i ≤ 28892 := by
    have h := (mem_bin.mp h₀ a ha).2.1
    rw [eq] at h
    simp only [Cue.box] at h
    have : i ≤ r.y*i := Nat.le_mul_of_pos_left i hy
    omega
  let m := max (z.read b (a 2+i) (a 4+b*i)) (z.read b (e 2+i) (e 4+b*i))
  have hf : (z.front.d:ℚ)+z.front.v*((τ:ℚ)+i) ≤ m := by
    have ha₀ := z.floor hz fit.b (e:=a 4+b*i) hai
    rw [Nat.cast_add] at ha₀
    refine le_trans ?_ (ha₀.trans (le_max_left ..))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (by exact_mod_cast hd') le_rfl) (by positivity))
  have ht' := link_pay hz fit.b link hr' hj' hf (show z.read b (e 2+i) (e 4+b*i) ≤ m from le_max_right ..)
  have hprice : (n+1:ℚ) ≤ mulAt h*m := by
    refine hr.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht' (mul_pos h)))
    have hok : (u.beam r lo hi).check u.B = true := by rw [hB];exact link.1
    rw [eq,←hB,← Cue.short hy hx hok (planeA F)]
    unfold mulAt
    field_simp [denRoof_pos.ne']
    rfl
  rcases le_total (z.read b (a 2+i) (a 4+b*i)) (z.read b (e 2+i) (e 4+b*i)) with hp|hp
  · unfold m at hprice
    rw [max_eq_right hp] at hprice
    exact ⟨e,hmem,hprice⟩
  unfold m at hprice
  rw [max_eq_left hp] at hprice
  exact ⟨a,ha,hprice⟩
end Mosaic
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Mosaic
open Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Beam Flow Ruling
open Iris71.Certificate
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : Ticket} {u : Cue} {lo hi h τ a b : ℕ}

def Duo.pitch (z : Duo) (B : ℕ) : Pitch :=
  let v := (z.speed B+B-1)/B
  ⟨(z.center B+2*B-1)/(2*B),denRoof-(v+pad),v,1,0,1⟩

def Duo.paidFor (z : Duo) (B : ℕ) :=
  let p := z.pitch B
  z.sound B ∧ z.center B ≤ 2*B*p.c ∧ z.speed B ≤ B*p.v ∧ p.v+pad ≤ denRoof

theorem bound {w : Meter} {p : Pitch} {r : ℕ}
    (l : PlaneLaw P F d) (ha : 0 < planeA F) (hb : 0 < planeB F)
    {V : ℕ → System} {m : ℚ} (hm : 0 ≤ m)
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, excludes w F (V n) (tray F A B) i n)
    (hc : Costs (tray F A B) w (m*p.c) (m*p.v) (m*p.v))
    (h₂ : m*p.v+1 ≤ m*((denRoof:ℚ)-p.u))
    (hg : p.good (tray F A B) r k = true) (t : ℕ) :
    4*(6*(∑ n ∈ range t, (finrank Ω (V n):ℚ))) ≤
      m*(p.units (tray F A B) r k:ℚ)*planeA F*planeB F := by
  let q := tray F A B
  have g := mass_grid (A:=A) (B:=B) l ha hb
  have hz : mass q (r*k) 0 = 0 := by
    obtain ⟨_,_,_,_,hh⟩ := of_decide_eq_true hg
    exact grid_zero_at _ (by simpa [q] using hh)
  have he := total l hc hu ho hz t
  have h0 : 6*(finrank Ω (bin q 0 0):ℚ) = (wall q:ℚ)*q.a*q.b := by
    rw [mass_six,first_mass,wall]
    push_cast;ring
  have hi : 6*(m*p.c*finrank Ω (bin q 0 0)+m*p.v*(∑ a : Slice q 0, (a.val 2:ℚ))) =
      m*(p.c*(wall q:ℚ)+p.v*(column q.A q.B 0:ℚ))*q.a*q.b := by
    linarith only [congrArg (fun x : ℚ => m*p.c*x) h0,congrArg (fun x : ℚ => m*p.v*x) (vertical_sum q)]
  have hj := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ series (r*k) (fun i => (finrank Ω (bin q i 0):ℚ)) by unfold series;positivity)
  have hs' : 6*series (r*k) (fun i => (finrank Ω (bin q i 0):ℚ)) =
      series (r*k) (fun i => mass q i 0)*q.a*q.b := by
    simp only [series,Finset.mul_sum,Finset.sum_mul,mass_six]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Tilt.raw p q r k g hg) hm) (Nat.cast_nonneg q.a)) (Nat.cast_nonneg q.b)
  have hs'' := congrArg (fun z : ℚ => m*((denRoof:ℚ)-p.u)*z) hs'
  dsimp only [q,tray] at *
  linarith only [he,hi,hj,hs'',ht]

theorem under {V : ℕ → System} {z : Duo} {r : ℕ} (l : PlaneLaw P F 1)
    (hl : 0 < lo) (ht : lo ≤ h) (hh : 901 ≤ h)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ planeA F*A) (hb' : b ≤ planeB F*B)
    (pa : 0 < planeA F) (pb : 0 < planeB F) (hB : 0 < B)
    (ok : z.paidFor B) (hg : (z.pitch B).good (tray F A B) r k = true)
    (hc : costCheck lo a b ((z.pitch B).units (tray F A B) r k) (wall (tray F A B)) = true)
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, excludes (fun j e => mulAt h*z.read (planeB F) j e)
      F (V n) (tray F A B) i n) (t : ℕ) :
    6*(∑ n ∈ range t, (finrank Ω (V n):ℚ)) <
      density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)*planeA F*planeB F := by
  obtain ⟨⟨_,hk,hv,_⟩,hc',hs',hp'⟩ := ok
  have hf := z.cost (q:=tray F A B) pb hB hk hv hc' hs'
  have hmin : 1 ≤ mulAt h*pad := by
    have hh' : (901:ℚ) ≤ h := by exact_mod_cast hh
    norm_num [mulAt,pad,denRoof,scale12]
    linarith
  have h₂ : mulAt h*(z.pitch B).v+1 ≤ mulAt h*((denRoof:ℚ)-(z.pitch B).u) := by
    change _ ≤ mulAt h*((denRoof:ℚ)-(↑(denRoof-((z.pitch B).v+pad):ℕ):ℚ))
    rw [Nat.cast_sub hp',Nat.cast_add]
    linarith only [hmin]
  have ht' := bound l pa pb (mul_pos h) hu ho (scaled hf (mul_pos h)) h₂ hg t
  have hd := density_compare hl ha hb hc
  have hw := mul_le_mul_of_nonneg_left (density_mono hl ha hb ht ha' hb')
    (show 0 ≤ (4:ℚ)*denRoof*88021*wall (tray F A B) by positivity)
  have hp : 0 < (h:ℚ) := by exact_mod_cast hl.trans_le ht
  have he : mulAt h*((z.pitch B).units (tray F A B) r k:ℚ) <
      4*(density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)) := by
    rw [mulAt,div_mul_eq_mul_div]
    apply (div_lt_iff₀ denRoof_pos).mpr
    linarith only [mul_lt_mul_of_pos_left hd hp,mul_le_mul_of_nonneg_left hw hp.le]
  have hu' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
    (show (0:ℚ) < planeA F by exact_mod_cast pa)) (show (0:ℚ) < planeB F by exact_mod_cast pb)
  linarith only [hu',ht']
end Mosaic
end Iris71.Geo.Radial
end

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Mosaic
open Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Beam Flow Ruling
open Iris71.Certificate
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : Ticket} {u : Cue} {lo hi h τ a b : ℕ}
open _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical
variable {g : Decoders} {s : K} {t Γ : Finset K} {H : Raw}
variable {v : Cue} {z : Duo}

def connect (p q : Beam) (B K : ℕ) : Duo :=
  let d := p.c-p.g*B
  let e := q.c-q.g*B
  let f := p.v-q.z
  ⟨K,⟨d,p.v,p.s⟩,⟨e+((e-d)*q.z+f-1)/f,q.v-(p.v-q.v)*q.z/f,(p.v*q.g+f-1)/f⟩⟩

instance (z : Duo) (B : ℕ) : Decidable (z.paidFor B) := by
  unfold Duo.paidFor Duo.sound
  dsimp only
  infer_instance
instance (p : Beam) (B : ℕ) (f a : Piece) : Decidable (linked p B f a) := by
  unfold linked
  infer_instance

def agreement (u v : Cue) (r : Ticket) (lo hi : ℕ) (z : Duo) :=
  v.A = u.A ∧ v.B = u.B ∧ v.μ = u.μ ∧ z.paidFor u.B ∧
  linked (u.beam r lo hi) u.B z.front z.front ∧ linked (v.beam r lo hi) u.B z.front z.back
instance (u v : Cue) (r : Ticket) (lo hi : ℕ) (z : Duo) : Decidable (agreement u v r lo hi z) := by
  unfold agreement
  infer_instance
def pass (u v : Cue) (r : Ticket) (lo hi : ℕ) (z : Duo) :=
  let q := u.box r r.al r.bl
  let d := z.pitch u.B
  u.pre r lo hi && v.pre r lo hi && decide (agreement u v r lo hi z) && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
def test (u v : Cue) (r : Ticket) (lo hi cut : ℕ) :=
  pass u v r lo hi (connect (u.beam r lo hi) (v.beam r lo hi) u.B cut)

theorem regular (tp : TrimPrice) (sp : SupplyPrice7101) (pk : Packet g s t h)
    (ht : Γ ⊆ t) (hl : lo ≤ h) (hh : h ≤ hi)
    (l : PlaneLaw P F 1) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = r.x) (hy : planeY F = r.y)
    (hc : Covered r (planeA F) (planeB F)) (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (ok : pass u v r lo hi z = true) (he : Coherent u r lo hi) :
    (Γ.card:ℚ) ≤ (u.tangent lo hi).μ*p7000*planeB F := by
  by_contra! hbig
  obtain ⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩ := he
  obtain ⟨fit,ha',_⟩ := coh _ _ _ hc hl hh
  simp only [pass,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,pre⟩,hok⟩,hgood⟩,hcost⟩ := ok
  obtain ⟨ha₀,hb₀,hμ,pd,one,two⟩ := of_decide_eq_true hok
  obtain ⟨_,_,_,_,_,_,_,_,coh₂⟩ := coherent pre
  obtain ⟨fit₂,_⟩ := coh₂ _ _ _ hc hl hh
  let q := tray F u.A u.B
  let d := z.pitch u.B
  have ha := h₂.trans_le hc.1
  have hb := h₃.trans_le hc.2.2.1
  have eq : q = u.box r (planeA F) (planeB F) := by simp only [q,Cue.box,tray,hx,hy]
  have eq' : q = v.box r (planeA F) (planeB F) := by simp only [q,Cue.box,tray,hx,hy,ha₀,hb₀]
  have hg : d.good q u.step u.num = true := eq.symm ▸
    (show d.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood)
  have hv : costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q) = true := by
    rw [eq];exact hcost
  have hl' := h₀.trans hl
  have hh' := hh.trans h₁
  have fit' : Fits (u.tangent lo hi) q h := by rw [eq];exact fit
  have fit₂' : Fits (v.tangent lo hi) q h := by rw [eq'];exact fit₂
  have hw := layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
  have hbig₂ : (v.tangent lo hi).μ*p7000*planeB F < (Γ.card:ℚ) := by
    simp only [Cue.tangent,hμ]
    exact hbig
  have h1 : Arm r z u.A u.B lo hi h F Γ z.front := ⟨u,fit',hbig,eq,rfl,one⟩
  have h2 : Arm r z u.A u.B lo hi h F Γ z.back := ⟨v,fit₂',hbig₂,eq',hb₀,two⟩
  have he := under (V:=layers g s t h (planeA F*u.A) (planeB F*u.B)) l
    (by omega : 0 < lo) hl (by omega) (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB)
    (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
    ha hb hB pd hg hv (fun _ => fit'.layers_le)
    (fun n i _ => exclude_pair tp pk hl' hh' ht l gr p hs hy₀ hxy pd.1 h1 h2 n i)
    (horizon h)
  exact he.not_ge hw
theorem valid (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : pass u v r lo hi z = true) : r.Valid lo hi := by
  intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
  have hpre := ok
  simp only [pass,Bool.and_eq_true] at hpre
  have he := coherent hpre.1.1.1.1
  have hc : Covered r (planeA F) (planeB F) := ⟨ha,ha',hb,hb'⟩
  obtain ⟨G,p⟩ := make_law l gr (he.2.2.1.trans_eq hy.symm)
  let test (z : K) : Prop := Regular F (jetH H) (botH H) (point g s z)
  let reg := Γ.filter test
  let bad := Γ.filter fun z => ¬test z
  have hr : reg ⊆ Γ := Finset.filter_subset ..
  have hb₁ : bad ⊆ Γ := Finset.filter_subset ..
  have hh₀ := regular tp sp pk (hr.trans ht) hl hh l gr p hx hy hc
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
end Mosaic
end Iris71.Geo.Radial
end

section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Certificate
variable {lo hi : ℕ}
def tiltRow (v : Book) (w : ℕ → Cue) (pick : ℕ → Bool) (other : ℕ → ℕ × Cue) (lo hi i : ℕ) :=
  let r := v.row i
  if 0 < (other i).1 then Mosaic.test (w i) (other i).2 r lo hi (other i).1
  else easyCheck r || if pick i then (w i).tiltTest r lo hi else (w i).test r lo hi
/- Each row can either share one certificate across all heights or have a
separate witness on each side of the short initial interval. -/
def shared (v : Book) (w z : ℕ → Cue) (pick second : ℕ → Bool) (u₁ u₂ : ℕ → ℕ × Cue)
    (l m h cut i : ℕ) :=
  if i < cut then
    tiltRow v w pick u₁ l m i && tiltRow v z second u₂ (m+1) h i
  else tiltRow v w pick u₁ l h i

theorem tilt_single {v : Book} {w : ℕ → Cue} {pick : ℕ → Bool} {other : ℕ → ℕ × Cue} {i : ℕ}
    (op : OrderPrice) (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (he : tiltRow v w pick other lo hi i = true) : (v.row i).Valid lo hi := by
  unfold tiltRow at he
  dsimp only at he
  split at he
  · exact @Mosaic.valid _ _ _ _ _ _ tp bp sp he
  simp only [Bool.or_eq_true] at he
  rcases he with he|he
  · exact @easy_valid (v.row i) lo hi he
  split at he
  · exact @Cue.tilt_valid (v.row i) (w i) lo hi tp bp sp he
  exact @Cue.valid (v.row i) (w i) lo hi op bp sp he

theorem shared_valid {v : Book} {w z : ℕ → Cue} {pick second : ℕ → Bool} {u₁ u₂ : ℕ → ℕ × Cue} {cut m : ℕ}
    (op : OrderPrice) (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : allN v.size (shared v w z pick second u₁ u₂ lo m hi cut) = true) : v.Valid lo hi := by
  intro i hi'
  have ht := allN_eq.mp ok i hi'
  unfold shared at ht
  split at ht
  · have h₀ : (v.row i).Valid lo m := tilt_single op tp bp sp (Bool.and_eq_true_iff.mp ht).1
    have h₁ : (v.row i).Valid (m+1) hi := tilt_single op tp bp sp (Bool.and_eq_true_iff.mp ht).2
    intro P F H g s t Γ h N pk hl hu
    by_cases hm : h ≤ m
    · exact h₀ pk hl hm
    exact h₁ pk (by omega) hu
  exact @tilt_single lo hi v w pick u₁ i op tp bp sp ht
end Iris71.Geo.Radial
end
end
end Twice
