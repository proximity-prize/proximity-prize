-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky097
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisHollowStatic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling _root_.Twice.Atlas71 Atlas71.Multi Atlas71.Last
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {axis : Bool} {F : R} {d : ℕ}
variable {f : JetRing} {i j : ℕ}
def lastW : Fin 5 → Fin 5 := ![0,1,3,4,2]
def lastJet : Fin 3 → Fin 5 := ![0,1,4]
def firstPair : Fin 2 → Fin 4 := ![0,1]
theorem end_base (P : Ideal R) : base (n:=4) (view lastW P) = planeIdeal P := by
  have he : lastW ∘ (Fin.castSucc : Fin 4 → Fin 5) = planeVar := by
    funext i;fin_cases i <;> rfl
  rw [base,incl,nested,he]
  rfl
theorem end_dim (hp : P.IsPrime) : dim (view lastW P) = dim P :=
  full_dim hp _ (fun i => ⟨(![0,1,4,2,3] : Fin 5 → Fin 5) i,by fin_cases i <;> rfl⟩)
theorem last_roll (f : JetRing) :
    roll Ω 4 (rename lastJet f) =
      Polynomial.map (rename firstPair : PairRing →ₐ[Ω] Ring4).toRingHom (roll Ω 2 f) := by
  let h := (roll Ω 4).toAlgHom.comp (rename lastJet)
  let h' := (Polynomial.mapAlgHom (rename firstPair)).comp (roll Ω 2).toAlgHom
  have he : h = h' := by
    ext i : 1
    change roll Ω 4 (rename lastJet (v i)) =
      Polynomial.map (rename firstPair : PairRing →ₐ[Ω] Ring4).toRingHom (roll Ω 2 (v i))
    induction i using Fin.lastCases with
    | last =>
      rw [rename_X,roll_X,Polynomial.map_X]
      exact roll_X (n:=4)
    | cast i =>
      rw [rename_X]
      have hv : lastJet i.castSucc = (firstPair i).castSucc := by fin_cases i <;> rfl
      rw [hv,←rename_X Fin.castSucc (firstPair i),roll_rename,←rename_X Fin.castSucc i,
        roll_rename,Polynomial.map_C]
      exact (congrArg Polynomial.C (rename_X firstPair i).symm)
  exact AlgHom.congr_fun he f
theorem jet_free (hp : Parent P false) (hv : dim (planeIdeal P) = 2)
    (q : JetLaw P f i j) : degreeOf 2 (fromJet f) = 0 := by
  have hP : (view lastW P).IsPrime := hp.prime.comap _
  have hd : dim (base (n:=4) (view lastW P)) < dim (view lastW P) := by
    rw [end_base,hv,end_dim hp.prime,hp.size]
    decide
  have hm : rename lastJet f ∈ view lastW P := by
    have he : lastW ∘ lastJet = xSlot slots := by funext k;fin_cases k <;> rfl
    rw [view,Ideal.mem_comap,rename_rename,he];exact q.mem
  rw [←cylinder_of_dim hP hd,end_base,cylinder_mem,last_roll] at hm
  have hn : roll Ω 2 f ≠ 0 := fun h => q.prime.ne_zero (by
    rw [(map_eq_zero_iff _ (roll Ω 2).injective).mp h,map_zero])
  let M := (roll Ω 2 f).natDegree
  let a := (roll Ω 2 f).coeff M
  have hu : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hn
  have hh : fromPair a ∈ P := by
    have he : planeVar ∘ firstPair = pairVar := by funext k;fin_cases k <;> rfl
    have h := hm M
    rw [Polynomial.coeff_map,planeIdeal,Ideal.mem_comap] at h
    change rename planeVar (rename firstPair a) ∈ P at h
    rw [rename_rename,he] at h
    exact h
  have ht : fromPair a ≠ 0 := (map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hu
  have hi : Fixed (fromPair a) :=
    ⟨pair_excludes a 3 (by decide),pair_excludes a 4 (by decide)⟩
  exact Nat.eq_zero_of_le_zero ((var_dvd 2 ((q.test hp hi).mp hh) ht).trans
    (pair_excludes a 2 le_rfl).le)
end Iris71.Geo.Hollow
end
end

/- IrisHollowLinked -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
open Hollow
theorem Host.hollow_static (q : Host c E P false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal P) = 2) (hi : 0 < degreeI P) : Outcome c A₀ P z := by
  obtain ⟨f,i,j,b⟩ := jet_law q.parent
  have hw := jet_free q.parent hv b
  have hu := jet_size b hi
  rw [← jet_width,q.linkedI] at hu
  have hx : (planeX (fromJet f):ℚ) ≤ 234*z.H := by
    norm_num [Dual.B,Link.c,θ] at hu
    linarith only [hu,q.charged.degree,q.charged.height]
  have hl : planeX (fromJet f) < p7000 := by
    exact_mod_cast ((hx.trans (mul_le_mul_of_nonneg_left q.grades.H (by norm_num))).trans_lt
      (show (234:ℚ)*1500 < p7000 by norm_num [p7000]))
  have hn := static_plane_count q.packet q.tuning q.sample b.prime.ne_zero hw
    (fixed_jet f) hl (fun _ hm => q.labels _ hm _ b.mem)
  have h₁ := mul_le_mul hx
    (hx.trans (mul_le_mul_of_nonneg_left q.grades.H (by norm_num)))
    (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.charged.height)
  apply q.small_front
  have hn' := q.number.trans hn
  norm_num [val,unit,Certificate.rat]
  unfold Census.scale at hn'
  linarith only [hn',h₁,q.charged.height]
theorem Host.hollow_dormant (q : Host c E P false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal P) = 2)
    (p : PlaneLaw (swapped P) F d) (hy : planeY F = 0) (hb : planeB F = 0)
    (hf : F ∈ P) : Outcome c A₀ P z := by
  have hu := scalar_degree q.parent p
  rw [q.linkedG] at hu
  have hj := (scalar_heights q.parent hv p).2
  rw [q.linkedJ] at hj
  norm_num [θ,Dual.A] at hu hj
  have hx : (planeX F:ℚ) ≤ 22000 := by linarith only [hu,q.linked_limit]
  have ha : (planeA F:ℚ) ≤ 1000*z.J := by
    linarith only [hj,q.charged.degree,q.charged.reverse]
  have hl : planeX F < p7000 := by
    exact_mod_cast hx.trans_lt (show (22000:ℚ) < p7000 by norm_num [p7000])
  have hn := scalar_price q.parent p.prime hf p.free hy hb hl q.packet q.tuning.high
    q.sample q.labels
  have h₁ := mul_le_mul ha hx (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) q.charged.reverse)
  apply q.small_back
  have hn' := q.number.trans hn
  norm_num [val,unit,Certificate.rat]
  unfold Census.scale at hn'
  linarith only [hn',h₁,q.charged.reverse]
theorem Host.hollow (q : Host c E P false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal P) = 2) : Outcome c A₀ P z := by
  obtain ⟨F,d,p,hy,hf⟩ := swapped_law q.parent hv
  by_cases hb : planeB F = 0
  · exact q.hollow_dormant hv p hy hb hf
  have hi := (scalar_heights q.parent hv p).1
  exact q.hollow_static hv ((mul_pos (show 0 < θ/2 by norm_num [θ])
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))).trans_le hi)
end Iris71.Geo
end
end

/- IrisHollowAxis -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem Host.axisG (q : Host c E P true z g s t Γ h I D sh cv) :
    z.G = E * degreeG P := q.degree
theorem Host.axisI (q : Host c E P true z g s t Γ h I D sh cv) :
    z.I = E * degreeI P := by
  unfold Entry.I
  rw [q.height,q.axisG]
  change 4*Dual.B*(E*(degreeG P/2+degreeI P/(4*Dual.B))-E*degreeG P/2) = _
  have := Dual.B_pos
  field_simp
  ring
theorem Host.axisJ (q : Host c E P true z g s t Γ h I D sh cv) :
    z.R = E * degreeJ P := by
  unfold Entry.R
  rw [q.reverse,q.axisG]
  change 4*Dual.A*(E*(degreeG P/2+degreeJ P/(4*Dual.A))-E*degreeG P/2) = _
  have := Dual.A_pos
  field_simp
  ring
theorem Host.axis_height (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 14 ≤ E) {y : ℚ} (hy : 0 ≤ y) (hi : θ/2*y ≤ degreeI P) :
    y ≤ (11/2)*(z.H-z.G/2) := by
  have h₁ := (mul_le_mul he hi
    (mul_nonneg (by norm_num [θ]) hy) q.frame.positive.le).trans_eq q.axisI.symm
  norm_num [θ,Entry.I,Dual.B] at h₁
  linarith only [h₁,hy]
theorem Host.axis_reverse (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 14 ≤ E) {y : ℚ} (hy : 0 ≤ y) (hi : θ/2*y ≤ degreeJ P) :
    y ≤ 72*z.J := by
  have h₁ := (mul_le_mul he hi
    (mul_nonneg (by norm_num [θ]) hy) q.frame.positive.le).trans_eq q.axisJ.symm
  norm_num [θ,Entry.R,Dual.A] at h₁
  linarith only [h₁,hy,q.charged.degree]
theorem Host.axis_width (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 14 ≤ E) {y : ℚ} (hy : 0 ≤ y) (hi : θ/2*y ≤ degreeG P) :
    y ≤ z.G/2 ∧ y ≤ 1500 := by
  have h₁ := (mul_le_mul he hi
    (mul_nonneg (by norm_num [θ]) hy) q.frame.positive.le).trans_eq q.axisG.symm
  norm_num [θ] at h₁
  exact ⟨by linarith only [h₁,hy],by linarith only [h₁,q.charged.front,q.grades.H]⟩
theorem Host.hollow_widths (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 14 ≤ E) (hv : dim (planeIdeal P) = 2) (p : PlaneLaw (Hollow.swapped P) F d) :
    ((planeX F:ℚ) ≤ z.G/2 ∧ (planeX F:ℚ) ≤ 1500) ∧
    (planeA F:ℚ) ≤ 72*z.J ∧ (planeB F:ℚ) ≤ (11/2)*(z.H-z.G/2) := by
  obtain ⟨h₁,h₂⟩ := Hollow.scalar_heights q.parent hv p
  exact ⟨q.axis_width he (Nat.cast_nonneg _) (Hollow.scalar_degree q.parent p),
    q.axis_reverse he (Nat.cast_nonneg _) h₂,q.axis_height he (Nat.cast_nonneg _) h₁⟩
end Iris71.Geo
end
end

/- IrisHollowOutcome -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem Host.small_flexible (q : Host c E P true z g s t Γ h I D sh cv)
    {n : ℕ} (hn : n ≤ c.proper) (hu : z.N ≤ val n * (z.H+35)*z.H) :
    Outcome c A₀ P z := by
  refine ⟨.base,.inl rfl,.small (.front rfl ?_) (q.refresh .base).plain⟩
  intro x hx
  apply hu.trans
  have h₀ := q.charged.height
  apply mul_le_mul_of_nonneg_right _ h₀
  exact le_trans (mul_le_mul (val_le.mpr hn) (add_le_add_left hx 35)
    (by positivity) (val_nn c.proper)) (le_max_right _ _)
theorem Host.hollow_axis (q : Host c E P true z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card) (he : 14 ≤ E) (hr : 8000 ≤ c.proper)
    (hv : dim (planeIdeal P) = 2) (r : Radial.ValuePrice) : Outcome c A₀ P z := by
  obtain ⟨F,d,p,hy,hf⟩ := Hollow.swapped_law q.parent hv
  obtain ⟨⟨hx,hx'⟩,ha,hb⟩ := q.hollow_widths he hv p
  have h₀ : planeA F < p7000 := by
    exact_mod_cast (show (planeA F:ℚ) < (p7000:ℚ) by
      rw [show p7000 = 2130706433 by rfl,Nat.cast_ofNat]
      linarith only [ha,q.grades.J])
  have hx₀ : planeX F ≤ 1500 := by exact_mod_cast hx'
  have hu := Radial.value_one r q.packet q.tuning.low q.tuning.high q.sample
    (Radial.cost_long q.tuning.high (show planeX F ≤ 1500*1 by omega) zero_lt_one)
    p.prime.ne_zero p.free hy h₀ le_rfl le_rfl (fun _ hm => q.labels _ hm _ hf)
  have h₁ : (14*(planeX F:ℚ)+1)*planeA F ≤ 21001*(72*z.J) := by
    exact mul_le_mul (by linarith only [hx']) ha (Nat.cast_nonneg _) (by norm_num)
  have h₂ : (14*(planeX F:ℚ)+1)*planeB F ≤ (7*z.G+1)*((11/2)*(z.H-z.G/2)) := by
    have := q.charged.degree
    exact mul_le_mul (by linarith only [hx]) hb (Nat.cast_nonneg _) (by positivity)
  apply q.small_flexible hr
  norm_num [Census.scale] at hd
  norm_num [p7000] at hu
  norm_num [val,unit,Certificate.rat]
  linarith only [q.charged.height,q.charged.degree,q.charged.reverse,hd,hu,hx,h₁,h₂,
    debit_linear q.charged,sq_nonneg (z.H-z.G),sq_nonneg z.H]
end Iris71.Geo
end
end

/- IrisDrowsyClear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {Z₀ J J' : Ideal R} {f : JetRing} {a b : ℕ}
variable {G : Decoders} {s x y : K} {Γ t : Finset K} {h : ℕ} {P : Phase}
variable {d : ℕ} {F : R}
theorem drowsy_full (q : PlaneLaw Z₀ F d) (hb : 1 ≤ planeA F) : PairFull Z₀ := by
  apply bot_unique
  intro f hf
  rw [Ideal.mem_bot]
  by_contra hn
  have h₁ := (q.test (fromPair f) (pair_excludes f 2 le_rfl)).mp hf
  have h₂ := var_dvd 3 h₁ ((map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hn)
  rw [pair_excludes f 3 (by decide)] at h₂
  exact (not_le_of_gt hb) h₂
theorem jet_size_second (hf : JetLaw Z₀ f b a) (hi : 0 < degreeJ Z₀) :
    (f.totalDegree:ℚ) ≤ degreeJ Z₀ / Link.c θ := by
  have hp : 0 < a := by
    by_contra! hb
    rw [hf.degreeJ_eq,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
    exact lt_irrefl _ hi
  apply (le_div_iff₀ (Link.c_pos Dual.slope)).mpr
  rw [mul_comm,hf.degreeJ_eq]
  exact (static_width_bound f).trans (le_mul_of_one_le_left (area_pos ..) (by exact_mod_cast hp))
theorem last_second (hf : JetLaw Z₀ f b a) (q : PlaneLaw Z₀ F d) (hb : 1 ≤ planeA F) :
    0 < degreeOf 2 f := by
  by_contra! h₀
  have hw : degreeOf 2 (fromJet f) = 0 := by
    change degreeOf (xSlot slots 2) (rename (xSlot slots) f) = 0
    rw [degreeOf_rename_of_injective jet_inj]
    exact Nat.eq_zero_of_le_zero h₀
  have hh := var_dvd 3 ((q.test _ hw).mp hf.mem) hf.prime.ne_zero
  rw [(fixed_jet f).1] at hh
  exact (not_le_of_gt hb) hh
theorem clear_second (hp : Parent Z₀ false) (hf : JetLaw Z₀ f b a)
    (hw : 0 < degreeOf 2 f) (hi : 0 < degreeJ Z₀) (hu : degreeJ Z₀ ≤ 247000)
    (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t) :
    ∃ Γ' ⊆ Γ, Clear Z₀ G s Γ' ∧
      (Γ.card:ℚ) ≤ (Γ':Finset K).card + (degreeJ Z₀ / Link.c θ)^2 := by
  have hj := jet_size_second hf hi
  have hd : f.totalDegree < p7000 := by
    have he := hj.trans (div_le_div_of_nonneg_right hu (Link.c_pos Dual.slope).le)
    exact_mod_cast he.trans_lt (show (247000:ℚ)/Link.c θ < p7000 by norm_num [Link.c,θ,p7000])
  have hh := (ridge_bound hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
  refine ⟨_,Finset.sdiff_subset,clear_rest Z₀ G s Γ,?_⟩
  have ha : ridgeSamples Z₀ G s Γ ⊆ Γ := Finset.filter_subset _ _
  have he := congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
  rw [Nat.cast_add] at he
  exact he.symm.le.trans (add_le_add (le_refl _) hh)
end Iris71.Geo.Flow
end
end

/- IrisDrowsyFare -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C Z₀ J : Ideal R} {P : Phase} {s : K} {F : R}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {k u l g η : ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem drowsy_paid (q : PlaneLaw Z₀ F d) (hp : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3)
    (hx : 1 ≤ planeX F) (ha : planeA F < p7000) (hb : 1 ≤ planeA F)
    (hg : degreeG Z₀ = g) (h₁ : g ≤ 3400) (hj : degreeJ Z₀ ≤ 300000)
    (h₂ : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000) (hp' : ParentProbe Z₀ F)
    (pk : Packet G s t h) (ht : Tuning P h) (hc : Frame P η) (hΓ : Γ ⊆ t)
    (hz : On G s Z₀ Γ) (hr : Clear Z₀ G s Γ)
    (hf : Fare P (depthM Z₀) (depthN Z₀) g (planeX F) (planeY F) k u l) :
    reciprocal k*Γ.card ≤
      row (planeX F) (planeY F) (planeHeight F) k u l (curveRate (depthM Z₀)) (graphArea Z₀) := by
  obtain ⟨L,hL⟩ := proper_cut hp.prime (graph_proper hp.seeds) (show dim Z₀ = 2+1 from hp.size)
  have hfee := ((graph_fee hp.size).trans hg).le
  have hd := depth_order hp.size
  have h₀ := (Nat.cast_nonneg _).trans (depth_height q)
  have hpos := hf.prices hd (h₀.trans ((Dual.slope.le_fee hd).trans hfee))
  have hpos' := (reciprocal_eighth k).trans hpos.2.2
  have hpos'' := (reciprocal_nn k).trans hpos'
  have hw : 0 ≤ curveRate (depthM Z₀) := mul_nonneg (by norm_num) (h₀.trans hd)
  have hm := (depth_global q hp.size (hg.le.trans h₁)).trans (show (3400:ℚ)/θ ≤ 20000 by norm_num [θ])
  have hx' : (1:ℚ) ≤ planeX F := by exact_mod_cast hx
  have ha' : 0 ≤ planeHeight F := by unfold planeHeight;positivity
  apply graph_charge hL hp.prime hp.size hp.seeds hz hx' (Nat.cast_nonneg _) ha'
    hpos.2.1 hpos'' hw
  intro C hC Γ' hsub h'
  obtain ⟨hc',hl,he,hs⟩ := hL.has C hC
  have hvac := row_vacant (k:=k) (y:=planeY F) hs.le hx' (Nat.cast_nonneg _) ha'
    hpos.2.1 hpos'' hw
  by_cases hs' : Nonconstant C 3
  · have hb' := graph_span hL hp.prime hp.size hp.seeds hC hs'
      (le_refl _) (show mixed Z₀ [B₂,S,T] ≤ 2*depthM Z₀ by unfold depthM;linarith) hd
    have hr' := hr.weaken hl hsub
    by_cases hi : PairFull C
    · have hu := regular_choice q hp hv hj h₂ hc' hs hs' hl hi he hp'
      obtain ⟨H,Q,b,hX,hY,hA⟩ := law_choice q hp hl hb' (hg.le.trans h₁) ha hi hu
      exact b.charge h' pk ht (hsub.trans hΓ) hr' hc hfee hX hY hf hA hw
    have hu := static_paid hb' hp (drowsy_full q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
    exact ((mul_le_mul_of_nonneg_left hu (reciprocal_nn k)).trans
      (le_add_of_nonneg_left (mul_nonneg hpos'' (positive2 hs.le (frame_good ..) (frame_good ..))))).trans hvac
  have hu := graph_vertical hp (drowsy_full q hb) hc' hs hl he hs' h'
  exact ((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
    (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn k)
      (mul_nonneg hw (positive2 hs.le (frame_good ..) S_good))))).trans hvac
end Iris71.Geo.Flow
end
end

/- IrisDrowsyTrial -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ J : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F Q N D₀ : R} {d : ℕ}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {family : Family} {top ρ : ℕ}
theorem Host.drowsy_height (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal Z₀) = 3) (p : PlaneLaw Z₀ F d) (hb : 1 ≤ planeA F) :
    0 < degreeJ Z₀ := by
  have h₁ : 0 < (2*θ-θ^2) := by norm_num [θ]
  have h₂ : (0:ℚ) < d := by exact_mod_cast p.pos
  have h₃ : (0:ℚ) < planeA F := by exact_mod_cast hb
  exact (mul_pos h₁ (mul_pos h₂ h₃)).trans_le (p.lowerJ q.parent.prime q.parent.size hv)
theorem Host.drowsy_free (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (p : PlaneLaw Z₀ F d) (ha : 1 ≤ planeA F) (hb : planeB F = 0) : degreeI Z₀ = 0 := by
  have hu := p.linked_ratio q.parent
  rw [hb,Nat.cast_zero,zero_mul] at hu
  exact (mul_eq_zero.mp hu).resolve_left (Nat.cast_ne_zero.mpr (by omega))
theorem debit_drowsy (hz : Charged c z) :
    Flow.curveLoss z.G + (z.R/Link.c θ)^2 ≤ debit z := by
  have h₀ := Census.p_pos
  have hi := hz.I_nn
  have hj := hz.R_nn
  have ha := Dual.slope.ap
  have h₁ := hz.degree
  have h₂ := hz.height
  have h₃ := hz.reverse
  unfold debit
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  unfold Flow.curveLoss
  linarith only [sq_nonneg (z.R/Link.c θ),sq_nonneg (z.I/Link.c θ)]
namespace Flow
variable {P : Phase} {k u l v : ℚ}
structure DrowsyTrial (P : Phase) (z : Entry) (Z₀ : Ideal R) (F : R) (d : ℕ) (Γ : Finset K) : Prop where
  parent : Parent Z₀ false
  view : dim (planeIdeal Z₀) = 3
  law : PlaneLaw Z₀ F d
  total : 1 ≤ planeX F
  inactive : planeB F = 0
  size : degreeG Z₀ = z.G
  left : degreeI Z₀ = 0
  right : degreeJ Z₀ = z.R
  cap : z.R ≤ 300000
  usable : z.N = 0 ∨ z.N*Census.scale + curveLoss z.G ≤ Γ.card
  paid : ∀ k u l : ℚ, Fare P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l →
    reciprocal k*Γ.card ≤
      row (planeX F) (planeY F) (planeHeight F) k u l (curveRate (depthM Z₀)) (graphArea Z₀)
theorem DrowsyTrial.factor (q : DrowsyTrial P z Z₀ F d Γ) :
    Link.jet θ (indexS Z₀) (indexX Z₀) ≤ z.R := by
  have hh := graph_price q.parent.size
  rwa [q.left,q.right,mul_zero,zero_add] at hh
theorem DrowsyTrial.loss (q : DrowsyTrial P z Z₀ F d Γ) :
    extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀)
      (curveRate (depthM Z₀)) ≤ curveLoss z.G := by
  have hx := depth_width q.parent.size q.law
  have hy := depth_height q.law
  have ho := depth_order q.parent.size
  have hm := (show (1:ℚ) ≤ planeX F by exact_mod_cast q.total).trans hx
  have hm' := le_trans (by norm_num : (0:ℚ) ≤ 1) hm
  apply (extra_bound ho hx (hy.trans ho) ((Nat.cast_nonneg _).trans hy)).trans
  have hh := pow_le_pow_left₀ hm' (depth_global q.law q.parent.size q.size.le) 2
  unfold curveRate curveLoss
  linarith only [hh,mul_le_mul_of_nonneg_left hm hm',hm']
theorem DrowsyTrial.bill (q : DrowsyTrial P z Z₀ F d Γ)
    (hf : Fare P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l) (hv : 0 ≤ v)
    (hr : u*((planeY F+1/2:ℚ)*indexX Z₀)+l*(indexS Z₀+planeX F*indexX Z₀) ≤
      v*Link.jet θ (indexS Z₀) (indexX Z₀)) :
    reciprocal k*z.N*Census.scale ≤ z.R*v := by
  have ho := depth_order q.parent.size
  have hg := (graph_fee q.parent.size).trans q.size
  have hn := (Nat.cast_nonneg _).trans (depth_height q.law)
  have h₀ := hf.prices ho (hn.trans ((Dual.slope.le_fee ho).trans hg.le))
  have hh := (q.paid k u l hf).trans (row_plane q.law q.parent.prime q.parent.size
    q.parent.seeds q.view q.total h₀.2.1 (by linarith only [h₀.2.2]))
  have hi := (graph_index q.parent.size).jet_nn Dual.slope
  have ht := mul_le_mul_of_nonneg_left q.factor hv
  rcases q.usable with he|he
  · rw [he,mul_zero,zero_mul]
    exact mul_nonneg (hi.trans q.factor) hv
  linarith only [hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.loss
    (z.N*Census.scale) |>.trans he) (reciprocal_nn k)]
end Flow
theorem Host.drowsy_trial (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal Z₀) = 3) (p : PlaneLaw Z₀ F d)
    (hx : 1 ≤ planeX F) (hb : 1 ≤ planeA F) (hz : planeB F = 0) (hn : ParentProbe Z₀ F) :
    ∃ Γ', DrowsyTrial c z Z₀ F d Γ' := by
  obtain ⟨f,a,b,hf⟩ := jet_law q.parent
  obtain ⟨Γ',hs,hr,he⟩ := clear_second q.parent hf (last_second hf p hb)
    (q.drowsy_height hv p hb) q.direct_limit.2 q.packet q.tuning q.sample
  have hh := debit_drowsy q.charged
  have hi : degreeI Z₀ = 0 := q.drowsy_free p hb hz
  have hj : degreeJ Z₀ = z.R := q.linkedJ
  rw [hj] at he
  have hJ : degreeJ Z₀ ≤ 300000 := q.direct_limit.2.trans (by norm_num)
  have ha : planeA F < p7000 := by
    exact_mod_cast (((q.budget hv).narrow p).1.trans_lt
      (show (1000000:ℚ) < p7000 by norm_num [p7000]))
  refine ⟨Γ',q.parent,hv,p,hx,hz,q.linkedG,hi,hj,hj.ge.trans hJ,.inr ?_,?_⟩
  · linarith only [hd,he,hh]
  intro k u l fare
  exact drowsy_paid p q.parent hv hx ha hb q.linkedG q.linked_limit hJ (q.reverse_limit p) hn
    q.packet q.tuning q.frame (hs.trans q.sample) (fun _ hm => q.labels _ (hs hm)) hr fare
end Iris71.Geo
end
end

/- IrisDrowsyRate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ J : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F Q N D₀ : R} {d : ℕ}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {family : Family} {top ρ : ℕ}
theorem Host.drowsy_proper (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card) (hl : c.L₂ ≤ 276546)
    (hv : dim (planeIdeal Z₀) = 3) (p : PlaneLaw Z₀ F d)
    (hy : 1 ≤ planeY F) (ha : 1 ≤ planeA F) (hb : planeB F = 0)
    (hg : z.G ≤ 530) (hn : ParentProbe Z₀ F) : Outcome c A₀ Z₀ z := by
  obtain ⟨Γ',b⟩ := q.drowsy_trial hd hv p (hy.trans p.xy) ha hb hn
  have hm := depth_width q.parent.size p
  have hh := depth_height p
  have he := (graph_fee q.parent.size).trans q.linkedG
  have hi := graph_index q.parent.size
  have hv₀ : 1 ≤ depthN Z₀ := le_trans (by exact_mod_cast hy) hh
  obtain ⟨M,hM⟩ := depth_nat q.parent.size
  obtain ⟨N,hN⟩ := depth_nat' p
  have hu := b.bill (.high hv₀ M N hM hN) (Link.high_pos Dual.slope _).le
    (high_direct hi hm hh (depth_order q.parent.size) hv₀ he.le)
  have hk : (1:ℚ)/100 ≤ reciprocal (c.L₂*z.G) := by
    apply le_trans _ (reciprocal_anti
      (mul_le_mul (show (c.L₂:ℚ) ≤ 276546 by exact_mod_cast hl) hg q.charged.degree (by norm_num)))
    norm_num [reciprocal,max_def,min_def]
  have hu' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk q.charged.samples)
    Census.scale_pos.le).trans (hu.trans (mul_le_mul_of_nonneg_left
      (high_cost q.charged.degree hg) q.charged.R_nn))
  apply q.small_back
  norm_num [Census.scale,areaCost,max_def,val,unit,Certificate.rat,Entry.R,Dual.A] at hu' ⊢
  linarith only [q.charged.degree,q.charged.reverse,hu']
end Iris71.Geo
end
end

/- IrisEchoCycle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {g : Decoders} {s z : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
def rotateB : BaseField ≃+* BaseField :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (frobeniusEquiv L K1.p))
def rotate : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω rotateB
theorem rotate_poly (u : Polynomial L) :
    rotate (algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField u)) =
      algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField (u.map (frobenius L K1.p))) := by
  rw [rotate,IsAlgClosure.equivOfEquiv_algebraMap,rotateB,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl
theorem rotate_label (z : K) : rotate (label z) = label (Soft.Twist.σ z) := by
  simp only [label,RingHom.comp_apply,rotate_poly,Polynomial.map_C]
  change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
    (Polynomial.C ((algebraMap K L z)^K1.p))) =
    algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
    (Polynomial.C (algebraMap K L (z^K1.p))))
  rw [map_pow (algebraMap K L)]
def rev : Equiv.Perm (Fin 5) := Equiv.swap 3 4
theorem coordinates (p : Packet g s t h) (q : Tuning c h) (hz : z ∈ t)
    (i : Fin 5) (hi : i ≠ 4) : point g s z (rev i) = rotate (point g s z i) := by
  obtain ⟨r,B,V,F,a,b,_⟩ := p.input q.low q.high
  have h₀ := b.fixedL hz
  have h₁ := congrArg Polynomial.derivative h₀
  have h₂ := congrArg (Polynomial.hasseDeriv 2) h₀
  rw [Polynomial.derivative_map] at h₁
  rw [Polynomial.hasseDeriv_map] at h₂
  let f := (algebraMap BaseField Ω).comp (algebraMap (Polynomial L) BaseField)
  have hu (u : Polynomial L) (hu : u.map (frobenius L K1.p) = u) : f u = rotate (f u) := by
    rw [show f u = algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField u) from rfl,
      rotate_poly,hu]
  fin_cases i
  · exact hu _ h₀
  · exact hu _ h₁
  · exact hu _ h₂
  · rw [show rev (Fin.mk 3 (by decide)) = 4 by decide]
    change point g s z 4 = rotate (point g s z 3)
    rw [third,fourth,map_sub,rotate_label,rotate_label]
  exact (hi rfl).elim
end Iris71.Geo.Echo
end
end

/- IrisEchoLaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {g : Decoders} {s z : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
def twist : R ≃+* R :=
  (MvPolynomial.mapEquiv (Fin 5) rotate).trans (renameEquiv Ω rev).toRingEquiv
theorem twist_apply (F : R) : twist F = rename rev (MvPolynomial.map rotate.toRingHom F) := rfl
theorem twist_const (a : Ω) : twist (C a) = C (rotate a) := by
  rw [twist_apply,map_C,rename_C]
  rfl
theorem twist_var (i : Fin 5) : twist (MvPolynomial.X i) = MvPolynomial.X (rev i) := by
  rw [twist_apply,map_X,rename_X]
theorem twist_deg (F : R) (i : Fin 5) : degreeOf (rev i) (twist F) = degreeOf i F := by
  rw [twist_apply,degreeOf_rename_of_injective rev.injective,degreeOf_eq_sup,
    support_map_of_injective _ rotate.toRingHom.injective,←degreeOf_eq_sup]
theorem twist_width (F : R) : planeX (twist F) = planeX F := by
  unfold planeX wt
  rw [twist_apply,support_rename_of_injective rev.injective,
    support_map_of_injective _ rotate.toRingHom.injective,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro m _
  change Finsupp.mapDomain rev m (rev 0) + Finsupp.mapDomain rev m (rev 1) +
      Finsupp.mapDomain rev m (rev 2) = m 0+m 1+m 2
  simp only [Finsupp.mapDomain_apply_of_injective rev.injective]
theorem evaluated (p : Packet g s t h) (q : Tuning c h) (hz : z ∈ t) (F : R)
    (hb : planeB F = 0) :
    aeval (point g s z) (twist F) = rotate (aeval (point g s z) F) := by
  let a := (aeval (R:=Ω) (point g s z)).toRingHom
  change ((a.comp twist.toRingHom) F = (rotate.toRingHom.comp a) F)
  apply hom_congr_vars _ _ rfl
  · ext u
    simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
      twist_const,a,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,
      Algebra.algebraMap_self_apply]
  intro i hi _
  have he : i ≠ 4 := by rintro rfl;exact (mem_vars_iff_degreeOf_ne_zero.mp hi) hb
  change aeval (point g s z) (twist (MvPolynomial.X i)) = rotate (aeval (point g s z) (MvPolynomial.X i))
  rw [twist_var,aeval_X,aeval_X]
  exact coordinates p q hz i he
end Iris71.Geo.Echo
end
end

/- IrisEchoPair -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
open Echo
theorem Host.echo_pair (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0) (hy : planeY F = 1)
    (hx : planeX F ≤ 5) (hg : 530 ≤ z.G) (r : Radial.ValuePrice) :
    Outcome c A₀ P z := by
  have hw : MvPolynomial.degreeOf 2 (twist F) = 0 := (twist_deg F 2).trans p.free
  have hu : planeY (twist F) = 1 := (twist_deg F 1).trans hy
  have ht : planeA (twist F) = 0 := (twist_deg F 4).trans hb
  have hs : planeB (twist F) = planeA F := twist_deg F 3
  have hn : ¬ F ∣ twist F := by
    intro e
    have hh := var_dvd 3 e ((map_ne_zero_iff _ twist.injective).mpr p.prime.ne_zero)
    exact (not_le_of_gt ha) ((show planeA F ≤ planeA (twist F) from hh).trans_eq ht)
  have hc := Slope.pair r q.packet q.tuning q.sample p hy hw hu.le hn hx
    ((twist_width F).le.trans hx) (by decide)
    (show planeA F+planeA (twist F) ≤ planeA F by rw [ht,add_zero])
    (show planeB F+planeB (twist F) ≤ planeA F by rw [hb,hs,zero_add])
    (q.scalar_limit le_rfl hv p) q.labels
    (fun v hm => by rw [evaluated q.packet q.tuning (q.sample hm) _ hb,
      q.labels v hm _ p.mem,map_zero])
  have he := (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (planeA F))
        (show (1:ℚ) ≤ d by exact_mod_cast p.pos))
    (show 0 ≤ 2*θ-θ^2 by norm_num [θ])).trans
      (p.lowerJ q.parent.prime q.parent.size hv)
  rw [q.linkedJ] at he
  apply q.small_back
  norm_num [Census.scale] at hd
  norm_num [p7000] at hc
  norm_num [θ,Entry.R,Dual.A] at he
  norm_num [val,unit,Certificate.rat]
  by_cases hl : 500 ≤ planeA F
  · linarith only [he,hg,hd,hc,debit_linear q.charged,q.charged.height,q.charged.reverse,
      q.grades.back (p.back hl)]
  have hh : (planeA F:ℚ) ≤ 500 := by exact_mod_cast le_of_not_ge hl
  linarith only [he,hg,hd,hc,debit_linear q.charged,q.charged.height,q.charged.reverseHalf,hh]
end Iris71.Geo
end
end

/- IrisEchoRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {A B : Type} [CommRing A] [CommRing B] [Algebra Ω A] [Algebra Ω B]
variable {e : A ≃+* B} {D : Submodule Ω A} {E : Submodule Ω B}
def Linear (e : A ≃+* B) : Prop :=
  ∀ a : Ω, e (algebraMap Ω A a) = algebraMap Ω B (rotate a)
def Carries (e : A ≃+* B) (D : Submodule Ω A) (E : Submodule Ω B) : Prop :=
  ∀ f, e f ∈ E ↔ f ∈ D
theorem Linear.rank (h : Linear e) (t : Carries e D E) :
    Module.finrank Ω D = Module.finrank Ω E := by
  let g : D ≃+ E :=
    { toFun := fun x => ⟨e x,(t _).mpr x.property⟩
      invFun := fun y => ⟨e.symm y,(t _).mp (by rw [e.apply_symm_apply];exact y.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
      map_add' := fun x y => Subtype.ext (map_add e _ _) }
  unfold Module.finrank
  congr 1
  refine rank_eq_of_equiv_equiv rotate g rotate.bijective ?_
  intro r m
  apply Subtype.ext
  change e (r • (m:A)) = rotate r • e (m:A)
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,h]
def image (e : A ≃+* B) (I : Ideal A) := I.comap e.symm
theorem mem_image (e : A ≃+* B) (I : Ideal A) (x : A) :
    e x ∈ image e I ↔ x ∈ I := by rw [image,Ideal.mem_comap,e.symm_apply_apply]
theorem Linear.col (h : Linear e) (t : Carries e D E) (I : Ideal A) :
    Multi.col I D = Multi.col (image e I) E := by
  let J := image e I
  have he : J = Ideal.map e I := Ideal.comap_symm e
  let u := Ideal.quotientEquiv I J e he
  have hu (f : A) : u (Ideal.Quotient.mk I f) = Ideal.Quotient.mk J (e f) :=
    Ideal.quotientEquiv_mk I J e he f
  have hl : Linear u := by
    intro a
    change u (Ideal.Quotient.mk I (algebraMap Ω A a)) = Ideal.Quotient.mk J (algebraMap Ω B (rotate a))
    rw [hu,h]
  unfold Multi.col
  congr 1
  apply hl.rank
  intro z
  constructor
  · rintro ⟨x,hx,hz⟩
    refine ⟨e.symm x,(t _).mp (by rw [e.apply_symm_apply];exact hx),u.injective ?_⟩
    change u (Ideal.Quotient.mk I (e.symm x)) = u z
    rw [hu,e.apply_symm_apply]
    exact hz
  rintro ⟨x,hx,rfl⟩
  exact ⟨e x,(t _).mpr hx,(hu x).symm⟩
end Iris71.Geo.Echo
end
end

/- IrisEchoDimension -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
open Filter
variable {σ : Type} [Finite σ]
local notation "W" => MvPolynomial σ Ω
theorem dimension {e : W ≃+* W} (h : Linear e)
    (ht : ∀ f, (e f).totalDegree = f.totalDegree) (P : Ideal W) :
    dim P = dim (image e P) := by
  have hd : ∀ᶠ m : ℕ in atTop, (affineHilbertPolynomial P).eval (m:ℚ) =
      (affineHilbertPolynomial (image e P)).eval (m:ℚ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial P,
      eventually_eval_affineHilbertPolynomial (image e P)] with m hm hn
    rw [hm,hn]
    have hu : Carries e (restrictTotalDegree σ Ω m) (restrictTotalDegree σ Ω m) := by
      intro f
      rw [mem_restrictTotalDegree,ht,mem_restrictTotalDegree]
    have hh := congrArg (Int.cast (R:=ℚ)) (h.col hu P)
    unfold Multi.col at hh
    rw [Int.cast_natCast,Int.cast_natCast] at hh
    exact hh
  exact le_antisymm (Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg P) (hd.mono (fun _ h => h.le))).1
    (Polynomial.natDegree_le_of_eventually_eval_natCast_le
      (eventually_eval_affineHilbertPolynomial_nonneg _) (hd.mono (fun _ h => h.ge))).1
theorem linear_twist : Linear twist := twist_const
theorem total_map (f : W) : (MvPolynomial.map rotate.toRingHom f).totalDegree = f.totalDegree := by
  rw [totalDegree,support_map_of_injective _ rotate.toRingHom.injective,←totalDegree]
theorem total_twist (F : R) : (twist F).totalDegree = F.totalDegree :=
  (totalDegree_renameEquiv rev (MvPolynomial.map rotate.toRingHom F)).trans (total_map F)
theorem dimension_twist (P : Ideal R) : dim P = dim (image twist P) :=
  dimension linear_twist total_twist P
abbrev part (σ : Type) := MvPolynomial.mapEquiv σ rotate
theorem dimension_part (P : Ideal W) : dim P = dim (image (part σ) P) :=
  dimension (e:=part σ) (fun _ => map_C ..) total_map P
end Iris71.Geo.Echo
end
end

/- IrisEchoMultiply -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {A B C D : System} {P : Ideal R}
theorem one : Carries twist 1 1 := by
  intro f
  rw [Submodule.mem_one,Submodule.mem_one]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨rotate.symm a,twist.injective (by rw [linear_twist,rotate.apply_symm_apply,ha])⟩
  rintro ⟨a,rfl⟩
  exact ⟨rotate a,(linear_twist a).symm⟩
theorem Carries.back (h : Carries twist A B) (f : R) (hf : f ∈ B) : twist.symm f ∈ A :=
  (h _).mp (by rw [twist.apply_symm_apply];exact hf)
theorem Carries.mul (h : Carries twist A B) (g : Carries twist C D) : Carries twist (A*C) (B*D) := by
  intro f
  constructor
  · intro hf
    rw [← twist.symm_apply_apply f]
    apply Submodule.mul_induction_on (M:=B) (N:=D) (C:=fun x => twist.symm x ∈ A*C) hf
    · intro x hx y hy
      rw [map_mul]
      exact Submodule.mul_mem_mul (h.back x hx) (g.back y hy)
    intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  intro hf
  apply Submodule.mul_induction_on (M:=A) (N:=C) (C:=fun x => twist x ∈ B*D) hf
  · intro x hx y hy
    rw [map_mul]
    exact Submodule.mul_mem_mul ((h _).mpr hx) ((g _).mpr hy)
  intro x y hx hy
  rw [map_add]
  exact Submodule.add_mem _ hx hy
theorem Carries.pow (h : Carries twist A B) (n : ℕ) : Carries twist (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h
theorem power_product {ι : Type} [Fintype ι] {U V : ι → System}
    (h : ∀ i, Carries twist (U i) (V i)) (d : G ι) :
    Carries twist (piece U d) (piece V d) := by
  classical
  unfold Multi.piece
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty];exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact ((h i).pow (d i)).mul ih
def Same (f g : System → ℤ) := ∀ A B, Carries twist A B → f A = g B
theorem Same.shift {f g : System → ℤ} (h : Same f g) (t : Carries twist A B) :
    Same (Multi.move A f) (Multi.move B g) := fun _ _ s =>
  congrArg₂ (· - ·) (h _ _ (s.mul t)) (h _ _ s)
theorem base (P : Ideal R) : Same (Multi.col P) (Multi.col (image twist P)) :=
  fun _ _ t => linear_twist.col t P
end Iris71.Geo.Echo
end
end

/- IrisEchoMixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {A B C D E H : System} {P : Ideal R}
theorem standard_turn : Carries twist (standard (Fin 5) Ω) (standard (Fin 5) Ω) := by
  intro f
  rw [standard,mem_restrictTotalDegree,total_twist,mem_restrictTotalDegree]
theorem mixed_three (hd : dim P = 3) (h : Carries twist A D) (g : Carries twist B E)
    (t : Carries twist C H) (hl : ProperList [A,B,C]) (hr : ProperList [D,E,H]) :
    mixed P [A,B,C] = mixed (image twist P) [D,E,H] := by
  have he : ∀ i, Carries twist (canon [A,B,C] i) (canon [D,E,H] i) := by
    rintro (_|i)
    · exact standard_turn
    change Fin 3 at i
    fin_cases i
    · exact h
    · exact g
    exact t
  obtain ⟨u,hu⟩ := symbol_fixed (I:=P) (canon_valid hl)
    (fun _ hm => canon_mem hm) hd.le
  obtain ⟨v,hv⟩ := symbol_fixed (I:=image twist P) (canon_valid hr)
    (fun _ hm => canon_mem hm) ((dimension_twist P).symm.trans hd).le
  have hw := (((base P).shift h).shift g).shift t _ _ (power_product he (u ⊔ v))
  unfold mixed
  exact_mod_cast ((hu _ le_sup_left).symm.trans (hw.trans (hv _ le_sup_right)))
theorem twist_index (F : R) : wt (idxF slots) (twist F) = wt (idxF slots) F := by
  unfold wt
  rw [twist_apply,support_rename_of_injective rev.injective,
    support_map_of_injective _ rotate.toRingHom.injective,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro m _
  change Finsupp.mapDomain rev m (rev 1) + 2*Finsupp.mapDomain rev m (rev 2) = m 1+2*m 2
  simp only [Finsupp.mapDomain_apply_of_injective rev.injective]
theorem box_turn (d w a b : ℕ) :
    Carries twist (boxSpace slots Ω d w ![a,b]) (boxSpace slots Ω d w ![b,a]) := by
  intro f
  simp only [box_mem,Fin.forall_fin_two,seed_wt,twist_index]
  change planeX (twist f) ≤ d ∧ _ ∧ planeA (twist f) ≤ b ∧ planeB (twist f) ≤ a ↔
    planeX f ≤ d ∧ _ ∧ planeA f ≤ a ∧ planeB f ≤ b
  rw [twist_width,show planeA (twist f) = planeB f from twist_deg f 4,
    show planeB (twist f) = planeA f from twist_deg f 3]
  tauto
theorem jets : Carries twist «Y» «Y» := box_turn _ _ _ _
theorem first : Carries twist S T := box_turn _ _ _ _
theorem second : Carries twist T S := box_turn _ _ _ _
theorem degree_g (hd : dim P = 3) : degreeG (image twist P) = degreeG P := by
  have h₁ : ProperList [«Y»,S,T] := ((proper1 T_good).cons S_good).cons jet_good
  have h₂ : ProperList [«Y»,T,S] := ((proper1 S_good).cons T_good).cons jet_good
  unfold degreeG
  rw [mixed_three hd jets first second h₁ h₂,
    mixed_perm h₁ ((dimension_twist P).symm.trans hd).le
      ((List.Perm.swap _ _ []).cons «Y»)]
theorem degree_i (hd : dim P = 3) : degreeI (image twist P) = degreeJ P := by
  unfold degreeI degreeJ
  rw [mixed_three hd jets jets second (((proper1 T_good).cons jet_good).cons jet_good)
    (((proper1 S_good).cons jet_good).cons jet_good)]
theorem degree_j (hd : dim P = 3) : degreeJ (image twist P) = degreeI P := by
  unfold degreeI degreeJ
  rw [mixed_three hd jets jets first (((proper1 S_good).cons jet_good).cons jet_good)
    (((proper1 T_good).cons jet_good).cons jet_good)]
end Iris71.Geo.Echo
end
end

/- IrisEchoParent -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R}
theorem jet_compat (f : JetRing) : fromJet (part _ f) = twist (fromJet f) := by
  change rename _ (MvPolynomial.map rotate.toRingHom f) =
    twist (rename _ f)
  rw [twist_apply,map_rename,rename_rename]
  congr 2
  funext i
  fin_cases i <;> rfl
theorem jet_image (P : Ideal R) : jetIdeal (image twist P) = image (part (Fin 3)) (jetIdeal P) := by
  ext f
  obtain ⟨f,rfl⟩ := (part (Fin 3)).surjective f
  rw [mem_image]
  change fromJet (part _ f) ∈ image twist P ↔ fromJet f ∈ P
  rw [jet_compat,mem_image]
abbrev flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1
theorem seed_compat (f : MvPolynomial (Fin 2) Ω) :
    rename (seedSlot slots) (rename flip (part _ f)) =
      twist (rename (seedSlot slots) f) := by
  change rename _ (rename _ (MvPolynomial.map rotate.toRingHom f)) =
    twist (rename _ f)
  rw [twist_apply,map_rename,rename_rename,rename_rename]
  congr 2
  funext i
  fin_cases i <;> rfl
theorem seed_image (hp : seedIdeal P = ⊥) : seedIdeal (image twist P) = ⊥ := by
  apply bot_unique
  intro f hf
  obtain ⟨u,rfl⟩ := (renameEquiv Ω flip).surjective f
  obtain ⟨f,rfl⟩ := (part (Fin 2)).surjective u
  change rename _ (rename flip (part _ f)) ∈ image twist P at hf
  rw [seed_compat,mem_image] at hf
  have hz : f ∈ seedIdeal P := hf
  rw [hp,Ideal.mem_bot] at hz
  rw [Ideal.mem_bot,hz,map_zero,map_zero]
theorem twist_derivative (i : Fin 5) (f : R) :
    pderiv (rev i) (twist f) = twist (pderiv i f) := by
  rw [twist_apply,twist_apply,pderiv_rename rev.injective,pderiv_map]
theorem parent (hp : Parent P false) : Parent (image twist P) false := by
  refine ⟨hp.prime.comap _,(dimension_twist P).symm.trans hp.size,seed_image hp.seeds,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,rfl⟩ := rotate.surjective a
    apply hp.value b
    rw [← mem_image twist P,map_sub,twist_const,twist_var]
    exact ha
  · rw [jet_image,←dimension_part]
    exact hp.jets
  obtain ⟨f,hf,hh⟩ : OneLight P := hp.light
  change OneLight _
  refine ⟨twist f,(mem_image _ _ _).mpr hf,?_⟩
  rw [← mem_image twist P,← mem_image twist P,← twist_derivative,← twist_derivative] at hh
  exact hh.symm
end Iris71.Geo.Echo
end
end

/- IrisEchoCyl -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
theorem to_base (hf : planeB F = 0) : ∃ f, Last.incl Ω 4 f = F := by
  apply exists_rename_eq_of_vars_subset_range F Fin.castSucc (Fin.castSucc_injective 4)
  intro i hi
  have h : i ≠ 4 := by rintro rfl;exact (mem_vars_iff_degreeOf_ne_zero.mp hi) hf
  exact ⟨i.castPred (by exact h),by simp⟩
theorem via_base {P : Ideal R} (hf : planeB F = 0) :
    F ∈ RingHom.ker (Last.atZero (Last.base P)) ↔ F ∈ P := by
  obtain ⟨f,rfl⟩ := to_base hf
  change f ∈ Last.base (RingHom.ker (Last.atZero (Last.base P))) ↔ f ∈ Last.base P
  rw [Last.atZero_comap]
theorem raw_free (u : Fits H x y a 0) :
    planeB (includeRaw H) = 0 ∧ planeB (includeRaw (Flow.slope H)) = 0 ∧
      planeB (includeRaw (Flow.move H)) = 0 := by
  have hv {G : Raw} {m n : ℕ} (w : Fits G m n a 0) : degreeOf 4 G = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun i hi => (w i hi).2.2.2.2)
  have hD : degreeOf 4 (Flow.slope H) = 0 := by
    rw [Flow.slope,two_mul]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans
      (max_le (hv u.vertical).le (hv u.vertical).le))
  simp only [planeB,raw_var]
  refine ⟨hv u,hD,?_⟩
  rw [Flow.move]
  apply Nat.eq_zero_of_le_zero
  exact (degreeOf_add_le ..).trans (max_le (hv u.drift).le
    ((degreeOf_mul_le ..).trans (by rw [hD,degreeOf_X_of_ne (by decide : (4:Fin 5) ≠ 2)])))
theorem vertical_head (p : PlaneLaw P F d) (b : InGraph P F H) (hb : planeB F = 0) :
    P ≤ RingHom.ker (Last.atZero (Last.base P)) := by
  let J := RingHom.ker (Last.atZero (Last.base P))
  have hp : (Last.base P).IsPrime := b.graph.prime.comap _
  have hj : J.IsPrime := RingHom.ker_isPrime _
  obtain ⟨hu,hd,hm⟩ := raw_free (show Fits H _ _ _ 0 by simpa only [hb] using b.lift.fits p.free)
  intro f hf
  obtain ⟨n,A,B,he⟩ := b.graph.eliminate hf
  have hh : f*(includeRaw (Flow.slope H))^n ∈ J := by
    rw [← map_pow,he]
    exact J.add_mem (J.mul_mem_left A ((via_base hm).mpr b.graph.law))
      (J.mul_mem_left B ((via_base hu).mpr b.graph.main))
  exact (hj.mem_or_mem hh).resolve_right
    (fun h => b.graph.live ((via_base hd).mp (hj.mem_of_pow_mem n h)))
theorem base_dim (h : Parent P false) (p : PlaneLaw P F d) (b : InGraph P F H)
    (hb : planeB F = 0) : dim (Last.base P) = 2 := by
  have hp : (Last.base P).IsPrime := h.prime.comap _
  have hj := RingHom.ker_isPrime (Last.atZero (Last.base P))
  have hd := Last.base_step h.prime
  have he := h.size
  by_contra hn
  have hu := prime_eq_of_dim h.prime hj.ne_top (vertical_head p b hb)
    (by rw [Last.atZero_dim hp];omega)
  have ht : v 4 ∈ P := by
    rw [hu,RingHom.mem_ker,Last.atZero_eq]
    change Polynomial.eval 0 (Last.axes _ (v (Fin.last 4))) = 0
    rw [Last.axes_t,Polynomial.eval_X]
  have h₀ : v 1 ∈ seedIdeal P := by rw [seedIdeal,Ideal.mem_comap,rename_X];exact ht
  rw [h.seeds,Ideal.mem_bot] at h₀
  exact MvPolynomial.X_ne_zero _ h₀
end Iris71.Geo.Echo
end
end

/- IrisEchoSamples -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
abbrev Four := MvPolynomial (Fin 4) Ω
abbrev jetsToFour := Last.incl Ω 3
abbrev fourToFive := Last.incl Ω 4
theorem compose : fourToFive.comp jetsToFour = fromJet := by
  ext i
  simp only [AlgHom.comp_apply,fourToFive,jetsToFour,Last.incl,fromJet,rename_X]
  fin_cases i <;> rfl
theorem twice (P : Ideal R) : Last.base (Last.base P) = jetIdeal P := by
  ext f
  change fourToFive.comp jetsToFour f ∈ P ↔ fromJet f ∈ P
  rw [compose]
theorem expand (u : R) :
    u = ∑ i ∈ (Last.roll Ω 4 u).support, fourToFive ((Last.roll Ω 4 u).coeff i) * v 4^i := by
  apply (Last.roll Ω 4).injective
  rw [map_sum]
  have ht : Last.roll Ω 4 (v 4) = Polynomial.X := Last.roll_X
  simp only [map_mul,map_pow,ht,fourToFive,Last.incl,Last.roll_rename]
  exact Polynomial.as_sum_support_C_mul_X_pow _
theorem omits (u : Four) : planeB (fourToFive u) = 0 := by
  by_contra hn
  obtain ⟨i,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  fin_cases i <;> revert he <;> decide
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem samples (hp : Parent P false) (hd : dim (Last.base P) = 2)
    (p : Packet g s t h) (q : Tuning c h) (hs : Γ ⊆ t) (hΓ : On g s P Γ) :
    On g s (image twist P) Γ := by
  intro z hz u hu
  obtain ⟨u,rfl⟩ := twist.surjective u
  rw [mem_image] at hu
  have hc := Last.cylinder_of_dim hp.prime (by rw [hp.size,hd];decide)
  have hv := (Last.cylinder_mem u).mp (show u ∈ Last.cyl (Last.base P) by rw [hc];exact hu)
  rw [expand u,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_mul,map_mul,evaluated p q (hs hz) _ (omits _),hΓ z hz _ (hv i),map_zero,zero_mul]
end Iris71.Geo.Echo
end
end

/- IrisEchoFloor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
theorem twice_carry (A : Submodule Ω JetRing) :
    carry fourToFive (carry jetsToFour A) = jetCarry A := by
  rw [carry,carry,← Submodule.map_comp,jetCarry,carry,← compose]
  rfl
theorem floor (hp : Parent P false) (hd : dim (Last.base P) = 2)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a) :
    ¬ PowersFree jetsToFour (Last.base P) (a+1) 3 := by
  intro h
  have hc : (Last.base P).IsPrime := hp.prime.comap _
  have he : dim (Last.base P) = dim ((Last.base P).comap jetsToFour) := by
    change _ = dim (Last.base (Last.base P))
    rw [twice,hd]
    exact (show dim (jetIdeal P) = 2 from hp.jets).symm
  obtain ⟨d,hu,hq⟩ := projection_floor hc jetsToFour he h
  let A := standard (Fin 3) Ω
  let B := carry jetsToFour A
  let D := jetCarry A
  have ha : Good A := standard_good ..
  have hb : Good B := carry_good _ ha
  have hD : Good D := carry_good _ ha
  have ht := hq [A,A] (((show ProperList [] by simp [ProperList]).cons ha).cons ha) (by rw [← he,hd];exact le_rfl)
  change mixed (Last.base P) [B,B] = (d:ℚ)*mixed (Last.base (Last.base P)) [A,A] at ht
  rw [twice] at ht
  have hm := Last.cylinder_bound hp.prime (by rw [hd,hp.size])
    (((show ProperList [] by simp [ProperList]).cons hb).cons hb) (show dim (Last.base P) ≤ 2 from hd.le)
  change mixed (Last.base P) [B,B] ≤ mixed P [Last.ray Ω 4,
    carry fourToFive (carry jetsToFour A),carry fourToFive (carry jetsToFour A)] at hm
  have hr : Last.ray Ω 4 = T := T_varied.symm
  rw [ht,hr,twice_carry,
    mixed_perm (I:=P) ((repeat_pair hD hD).cons T_good) hp.size.le
      ((List.Perm.swap _ _ [D]).trans ((List.Perm.swap _ _ []).cons D)),
    j.second _ _ ha ha] at hm
  have hh := deg_positive (hp.prime.comap fromJet).ne_top ha (standard_ample _ _)
  change 0 < deg (jetIdeal P) A at hh
  rw [deg,show dim (jetIdeal P) = 2 from hp.jets] at hh
  have hl : a < d := hu
  exact (mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℚ) |>.mpr hl) hh).not_ge hm
end Iris71.Geo.Echo
end
end

/- IrisEchoRelation -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Finset
variable {r : Fin (a+1) → JetRing}
def test (r : Fin (a+1) → JetRing) (j : Fin 5) :=
  ∑ i, fromJet (r i) * v j ^ i.val
theorem exists_test (hp : Parent P false) (hd : dim (Last.base P) = 2)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a) :
    ∃ r : Fin (a+1) → JetRing, test r 3 ∈ P ∧ ∃ i, r i ∉ jetIdeal P := by
  have h := floor hp hd j
  unfold PowersFree at h
  push Not at h
  obtain ⟨r,hr,i,hi⟩ := h
  refine ⟨r,?_,i,?_⟩
  · change fourToFive _ ∈ P at hr
    rw [map_sum] at hr
    simpa only [test,map_mul,map_pow,←AlgHom.comp_apply,compose,
      show fourToFive (v 3) = v 3 from rename_X ..] using hr
  change r i ∉ Last.base (Last.base P) at hi
  rwa [twice] at hi
theorem lifted_coeff (r : Fin (a+1) → JetRing) (i : Fin (a+1)) :
    (Last.roll Ω 4 (test r 4)).coeff i.val = jetsToFour (r i) := by
  have hx : Last.roll Ω 4 (v 4) = Polynomial.X := Last.roll_X
  have hh (u : JetRing) : Last.roll Ω 4 (fromJet u) = Polynomial.C (jetsToFour u) := by
    rw [← compose,AlgHom.comp_apply,fourToFive,Last.incl,Last.roll_rename]
  simp only [test,map_sum,map_mul,map_pow,hx,hh,Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [sum_eq_single i]
  · simp
  · intro j _ he
    simp [Fin.val_ne_of_ne he,Fin.val_ne_of_ne he.symm]
  simp
theorem independent (hp : Parent P false) (hd : dim (Last.base P) = 2)
    (h : ∃ i, r i ∉ jetIdeal P) : test r 4 ∉ P := by
  intro hu
  rw [← Last.cylinder_of_dim hp.prime (by rw [hp.size,hd];decide),Last.cylinder_mem] at hu
  obtain ⟨i,hi⟩ := h
  rw [← twice] at hi
  exact hi (by change jetsToFour (r i) ∈ Last.base P;simpa only [lifted_coeff] using hu i.val)
theorem test_flip (r : Fin (a+1) → JetRing) (j : Fin 5) :
    twist (test r j) = test (part _ ∘ r) (rev j) := by
  simp only [test,map_sum,map_mul,map_pow,twist_var,Function.comp_apply,jet_compat]
end Iris71.Geo.Echo
end
end
end Twice
