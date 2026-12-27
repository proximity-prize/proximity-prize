-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky026
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoDirectFare -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h x y M N : ℕ} {m n g η D k u l : ℚ}
inductive Fare (P : Phase) (m n g : ℚ) (x y : ℕ) : ℚ → ℚ → ℚ → Prop
  | high (hn : 1 ≤ n) (M N : ℕ) (hm : (M:ℚ) = 2*m) (hv : (N:ℚ) = 2*n) :
    Fare P m n g x y (P.L₂*g) (2*m-2*n) (2*n-1)
  | scalar (hn : n = 0) (hm : 2 ≤ m) :
    Fare P m n g x y (P.L₂*g) m (1/8)
  | low (hx : x ≤ 6) (hy : y ≤ 1) :
    Fare P m n g x y (P.L₀*lowDegree g) (lowDegree g-1) (1/8)
theorem Fare.prices (q : Fare P m n g x y k u l) (hm : n ≤ m) (hg : 0 ≤ g) :
    0 ≤ k ∧ 0 ≤ u ∧ 1/8 ≤ l := by
  cases q with
  | high hn _ _ _ _ =>
    exact ⟨by positivity,by linarith only [hm],by linarith only [hn]⟩
  | scalar _ h => exact ⟨by positivity,by linarith only [h],le_rfl⟩
  | low _ _ =>
    have hh : 10 ≤ lowDegree g := le_max_left _ _
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (by linarith only [hh]),by linarith only [hh],le_rfl⟩
theorem LawBudget.value_bill (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hc : Frame P η) (hg : Plane.fee θ m n ≤ g) (hy : planeY F = 0) :
    reciprocal (P.L₂*g) * Γ.card ≤ m*mixed J [axisU] := by
  have hs₁ : 0 ≤ m := le_trans (by norm_num) b.min
  have hs₂ := (Nat.cast_nonneg _).trans b.height
  have hh := direct_weight (l:=planeX F) (w:=0) ht hc b.order hs₂ hg
    (by linarith only [b.width,hs₁]) (by push_cast;linarith only [hs₂])
  rw [Nat.cast_zero,mul_zero,add_zero] at hh
  exact b.branch.scalar_bill b.prime b.seed hy hl hj hd hs hu (b.small hj hd hl hq)
    hz pk ht hΓ hh b.width
theorem LawBudget.horizontal (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hc : Frame P η) (hg : Plane.fee θ m n ≤ g)
    (hx : planeX F ≤ x) (hy : planeY F ≤ y) (q : Fare P m n g x y k u l) :
    reciprocal k * Γ.card ≤ u*mixed J [axisU]+l*mixed J [frame 1 1] := by
  have h₀ := mixed_nonneg (proper1 axisU_good) hd.le
  have h₁ := h₀.trans (line_pair_le hd.le)
  cases q with
  | low hx' hy' =>
    exact (b.low_bill hj hd hl hq hs hu hz pk ht hΓ hg (hx.trans hx') (hy.trans hy')).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
  | scalar hn _ =>
    have hv : planeY F = 0 := Nat.eq_zero_of_le_zero
      (by exact_mod_cast b.height.trans_eq hn)
    exact (b.value_bill hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
  | high hn M N hM hN =>
    rcases b.cut.kind with ⟨hv,_,_⟩ | ⟨a,d,hp⟩
    · apply (b.value_bill hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
      linarith only [mul_nonneg (sub_nonneg.mpr b.min) h₀,mul_le_mul_of_nonneg_left
        (line_pair_le hd.le) (show 0 ≤ 2*n-1 by linarith only [hn])]
    exact b.branch.line_bill b.prime b.seed hl hj hd (hl b.graph) hs hu (b.small hj hd hl hq)
      hz pk ht hΓ hc hg hM hN (b.direct hp b.width b.height b.cut.proper hj hd hl hq)
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectSum -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval)
variable {J C Z₀ : Ideal R} {L : List (Ideal R)} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h x y : ℕ} {m n g η k u l : ℚ}
def Clear (Z₀ : Ideal R) (G : Decoders) (s : K) (Γ : Finset K) : Prop :=
  ∀ J : Ideal R, J.IsPrime → dim J = 1 → Z₀ ≤ J → ¬ Nonconstant J 3 → pEquation ∈ J →
    ∀ z ∈ Γ, atPrime G s J z → Nonconstant J 0 ∨ Nonconstant J 1
theorem Clear.weaken (q : Clear Z₀ G s Γ) (hl : Z₀ ≤ C) {Γ' : Finset K} (hs : Γ' ⊆ Γ) :
    Clear C G s Γ' :=
  fun J hp hd hj hn h z hz => q J hp hd (hl.trans hj) hn h z (hs hz)
theorem Clear.vertical (q : Clear C G s Γ) (hj : J.IsPrime) (hd : dim J = 1) (hl : C ≤ J)
    (he : pEquation ∈ J) (hs : ¬ Nonconstant J 3) (hz : On G s J Γ) :
    (Γ.card:ℚ) ≤ mixed J [frame 1 1] := by
  rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    exact mixed_nonneg (proper1 (frame_good ..)) hd.le
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  have eq (a : K) (ha : a ∈ Γ) : point G s a 3 = c := by
    have hh := hz a ha _ hc
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hh
  have hi : ∃ i, Nonconstant J i ∧ MvPolynomial.X i ∈ frame 1 1 := by
    rcases q J hj hd hl hs he z hz' (hz z hz') with hu|hv
    · exact ⟨0,hu,by simpa only [pow_one,pow_zero,mul_one] using!
        (frame_mem (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) (by decide) (by decide))⟩
    exact ⟨1,hv,by simpa only [pow_one,pow_zero,mul_one,one_mul] using!
        (frame_mem (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) (by decide) (by decide))⟩
  obtain ⟨i,hi,hm⟩ := hi
  apply point_cut hj hd.le (frame_good ..) (hi (point G s z i)) _ (point_injective G s) hz
  · intro a ha
    have hh : a = z := seed_injective G s ((eq a ha).trans (eq z hz').symm)
    simp [hh]
  apply sub_mem hm
  rw [show MvPolynomial.C _ = algebraMap Ω R _ from rfl,Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ _ (frame_good 1 1).1
theorem split_cost (h : Divisor C Q 1 L) (hd : dim C = 2)
    (hu : 0 ≤ u) (hl : 0 ≤ l) (hk : 0 ≤ k) :
    (L.map (fun J => u*mixed J [axisU]+l*mixed J [frame 1 1]+k*lineN J)).sum ≤
      u*mixed C [varied Ω Q,axisU]+l*mixed C [varied Ω Q,frame 1 1]+k*mixed C [varied Ω Q,S] := by
  have he (s : List (Ideal R)) :
      (s.map (fun J => u*mixed J [axisU]+l*mixed J [frame 1 1]+k*lineN J)).sum =
        u*(s.map (fun J => mixed J [axisU])).sum+l*(s.map (fun J => mixed J [frame 1 1])).sum+
          k*(s.map (fun J => mixed J [S])).sum := by
    induction s with
    | nil => simp
    | cons a s ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold lineN
      ring
  rw [he]
  have hm {A : System} (ha : Good A) :=
    h.globals [A] (varied Ω Q) (proper1 ha) rfl (varied_good _) (varied_var _)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hm axisU_good) hu)
    (mul_le_mul_of_nonneg_left (hm (frame_good ..)) hl)) (mul_le_mul_of_nonneg_left (hm S_good) hk)
theorem reciprocal_eighth (k : ℚ) : reciprocal k ≤ 1/8 :=
  (show reciprocal k ≤ 10/89 from min_le_left _ _).trans (by norm_num)
theorem LawBudget.sum (b : LawBudget C F Q m n) (hz : On G s C Γ) (pk : Packet G s t h)
    (ht : Tuning P h) (hΓ : Γ ⊆ t) (hr : Clear C G s Γ) (hc : Frame P η)
    (hg : Plane.fee θ m n ≤ g) (hx : planeX F ≤ x) (hy : planeY F ≤ y)
    (q : Fare P m n g x y k u l) :
    reciprocal k * Γ.card ≤ u*mixed C [varied Ω Q,axisU]+l*mixed C [varied Ω Q,frame 1 1]+
      reciprocal k*mixed C [varied Ω Q,S] := by
  obtain ⟨L,hL⟩ := proper_cut b.prime b.cut.proper (show dim C = 1+1 from b.size)
  have h₀ := q.prices b.order ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg))
  have hl₀ := (reciprocal_eighth k).trans h₀.2.2
  have hl₁ := (reciprocal_nn k).trans hl₀
  apply le_trans _ (split_cost hL b.size h₀.2.1 hl₁ (reciprocal_nn k))
  apply div_sum hL b.prime b.size b.cut.proper hz
    (fun z hz' => b.cut.zeros _ _ _ (hz z hz' _ b.branch.mem)) (reciprocal_nn k)
  intro J hj Γ' hsub h'
  obtain ⟨hJ,hl,hf,hj'⟩ := hL.has J hj
  have hu := mixed_nonneg (proper1 axisU_good) hj'.le
  have hv := hu.trans (line_pair_le hj'.le)
  have hs := mul_nonneg (reciprocal_nn k) (lineN_nn hj'.le)
  by_cases h₃ : Nonconstant J 3
  · by_cases h₁ : Nonconstant J 0
    · exact (b.horizontal hJ hj' hl hf h₃ h₁ h' pk ht (hsub.trans hΓ) hc hg hx hy q).trans
        (le_add_of_nonneg_right hs)
    have hh := constant_value h' h₁ pk ht (hsub.trans hΓ)
    exact (mul_le_mul_of_nonneg_left (hh.trans (lineN_pos hJ hj' h₃)) (reciprocal_nn k)).trans
      (le_add_of_nonneg_left (add_nonneg (mul_nonneg h₀.2.1 hu) (mul_nonneg hl₁ hv)))
  have hh := (hr.weaken le_rfl hsub).vertical hJ hj' hl (hl b.graph) h₃ h'
  exact (mul_le_mul hl₀ hh (Nat.cast_nonneg _) hl₁).trans
    ((le_add_of_nonneg_left (mul_nonneg h₀.2.1 hu)).trans (le_add_of_nonneg_right hs))
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectCharge -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h x y : ℕ} {m n g η k u l a w : ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
abbrev Measure := System → System → ℚ
def row (x y a k u l w : ℚ) (μ : Measure) :=
  u*(((y+1)/2)*μ B₂ U + a*μ U S) +
    l*(μ B₂ B₁ + (x-1)*μ B₁ B₁ + a*μ B₁ S) +
    reciprocal k*(x*μ U S + ((y+1)/2)*μ B₂ S + w*μ B₂ S)
def area (C : Ideal R) : Measure := fun A B => mixed C [A,B]
theorem row_mono {x y : ℚ} {μ ν : Measure} (hx : 1 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hl : 0 ≤ l) (hw : 0 ≤ w)
    (hle : ∀ A B : System, Good A → Good B → μ A B ≤ ν A B) :
    row x y a k u l w μ ≤ row x y a k u l w ν := by
  have hx' : 0 ≤ x := le_trans (by norm_num) hx
  have hy' : 0 ≤ (y+1)/2 := by positivity
  have hk := reciprocal_nn k
  have hz := sub_nonneg.mpr hx
  unfold row
  gcongr <;> apply hle <;> first | exact axisU_good | exact S_good | exact frame_good ..
theorem row_add {x y : ℚ} (μ ν : Measure) :
    row x y a k u l w (fun A B => μ A B+ν A B) = row x y a k u l w μ + row x y a k u l w ν := by
  unfold row;ring
theorem row_list {x y : ℚ} (L : List (Ideal R)) :
    (L.map (fun C => row x y a k u l w (area C))).sum =
      row x y a k u l w (fun A B => (L.map (fun C => mixed C [A,B])).sum) := by
  induction L with
  | nil => simp [row]
  | cons C L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (row_add (area C) (fun A B => (L.map (fun J => mixed J [A,B])).sum)).symm
theorem row_vacant {x y : ℚ} (hd : dim C ≤ 2) (hx : 1 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hl : 0 ≤ l) (hw : 0 ≤ w) :
    l*mixed C [B₂,B₁] + reciprocal k*(w*mixed C [B₂,S]) ≤ row x y a k u l w (area C) := by
  have hx' : 0 ≤ x := le_trans (by norm_num) hx
  have hy' : 0 ≤ (y+1)/2 := by positivity
  have hh := positive2 hd (frame_good 2 2) axisU_good
  have hz := positive2 hd axisU_good S_good
  have ht := positive2 hd (frame_good 1 1) (frame_good 1 1)
  have hs := positive2 hd (frame_good 1 1) S_good
  have hm := positive2 hd (frame_good 2 2) S_good
  have hn := sub_nonneg.mpr hx
  unfold row area
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (mul_nonneg hn ht)).trans (le_add_of_nonneg_right
        (mul_nonneg ha hs))) hl).trans (le_add_of_nonneg_left (by positivity))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (reciprocal_nn _)
theorem LawBudget.charge (b : LawBudget C F Q m n) (hz : On G s C Γ) (pk : Packet G s t h)
    (ht : Tuning P h) (hΓ : Γ ⊆ t) (hr : Clear C G s Γ) (hc : Frame P η)
    (hg : Plane.fee θ m n ≤ g) (hx : planeX F ≤ x) (hy : planeY F ≤ y)
    (q : Fare P m n g x y k u l) (ha : (planeA F:ℚ) ≤ a) (hw : 0 ≤ w) :
    reciprocal k * Γ.card ≤ row x y a k u l w (area C) := by
  have h₀ := q.prices b.order ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg))
  apply (b.sum hz pk ht hΓ hr hc hg hx hy q).trans
  apply add_le_add
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (b.cut.upper b.prime b.size.le ha (Nat.cast_le.mpr hy)) h₀.2.1)
      (mul_le_mul_of_nonneg_left (b.cut.second b.size.le ha (Nat.cast_le.mpr hx))
        (le_trans (by norm_num) h₀.2.2))
  exact mul_le_mul_of_nonneg_left ((b.cut.seed b.prime b.size b.seed
    (Nat.cast_le.mpr hx) (Nat.cast_le.mpr hy)).trans (le_add_of_nonneg_right
      (mul_nonneg hw (positive2 b.size.le (frame_good ..) S_good)))) (reciprocal_nn k)
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectGraph -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C Z₀ : Ideal R} {L : List (Ideal R)} {A B D : System} {s : K} {G : Decoders}
variable {Γ : Finset K} {x y m n g η k u l a w : ℚ}
def graphArea (Z₀ : Ideal R) : Measure := fun A B =>
  p7000*mixed Z₀ [A,B,S]+mixed Z₀ [A,B,T]
theorem rotate3 (hd : dim Z₀ ≤ 3) (ha : Good A) (hb : Good B) (hc : Good D) :
    mixed Z₀ [A,B,D] = mixed Z₀ [B,D,A] :=
  mixed_perm (((proper1 hc).cons hb).cons ha) hd ((List.Perm.swap B A [D]).trans
    ((List.Perm.swap D A []).cons B))
theorem graph_seed (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hs : Nonconstant Z₀ 3) (ha : Good A) :
    graphArea Z₀ A S = mixed Z₀ [A,S,T] := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hm := generic_dimension slotsS hp (independent_slotsS hp hs)
  rw [hd,Fintype.card_fin] at hm
  have hj : dim (Z₀.map (generic slotsS Ω)) ≤ 2 := by omega
  have h₁ := ha.change_system (Generic 1) (generic slotsS Ω)
  have he := mixed_pow (l:=[liftSystem (Generic 1) (generic slotsS Ω) A])
    (by simpa [ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [graphArea,rotate3 hd.le ha S_good S_good,mixed_slotsS hp hs ((proper1 ha).cons S_good)
    (by simp [hd]),List.map_cons,List.map_cons,List.map_nil,S_image,he,mul_zero,zero_add]
theorem graph_bound_aux (N : ℕ) (h : Divisor Z₀ (MvPolynomial.X 3 ^ N - MvPolynomial.X 4) 2 L)
    (hd : dim Z₀ = 3) (ha : Good A) (hb : Good B) :
    (L.map (fun C => mixed C [A,B])).sum ≤ N*mixed Z₀ [A,B,S]+mixed Z₀ [A,B,T] := by
  have hl := (proper1 hb).cons ha
  have hh := h.globals [A,B] _ hl rfl ((S_good.pow N).mul T_good) (graph_member N)
  rw [mixed_mul hl hd.le (S_good.pow N) T_good,mixed_pow hl hd.le S_good,
    rotate3 hd.le S_good ha hb,rotate3 hd.le T_good ha hb] at hh
  exact hh
theorem graph_bound (h : Divisor Z₀ pEquation 2 L) (hd : dim Z₀ = 3) (ha : Good A) (hb : Good B) :
    (L.map (fun C => mixed C [A,B])).sum ≤ graphArea Z₀ A B :=
  graph_bound_aux p7000 h hd ha hb
theorem graph_span (h : Divisor Z₀ pEquation 2 L) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) (hC : C ∈ L) (hs : Nonconstant C 3)
    (hn : mixed Z₀ [axisU,S,T] ≤ n) (hm : mixed Z₀ [frame 2 2,S,T] ≤ 2*m) (ho : n ≤ m) :
    SpanBudget C m n := by
  obtain ⟨hc,_,he,hd'⟩ := h.has C hC
  have hu {A : System} (ha : Good A) : mixed C [A,S] ≤ mixed Z₀ [A,S,T] := by
    rw [← graph_seed hp hd (seed_first hi) ha]
    exact (list_bound (f:=fun J => mixed J [A,S]) hC (fun J hj =>
      positive2 (h.has J hj).2.2.2.le ha S_good)).trans (graph_bound h hd ha S_good)
  exact ⟨hc,hd',hs,he,(hu axisU_good).trans hn,(hu (frame_good ..)).trans hm,ho⟩
theorem graph_charge (h : Divisor Z₀ pEquation 2 L) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) (hz : On G s Z₀ Γ)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hu : 0 ≤ u) (hl : 0 ≤ l) (hw : 0 ≤ w)
    (hr : ∀ C ∈ L, ∀ Γ' ⊆ Γ, On G s C Γ' →
      reciprocal k*(Γ':Finset K).card ≤ row x y a k u l w (area C)) :
    reciprocal k*Γ.card ≤ row x y a k u l w (graphArea Z₀) := by
  have hh := div_sum h hp hd (graph_proper hi) hz (fun z _ => pEquation_zero G s z)
    (reciprocal_nn k) (price:=fun C => row x y a k u l w (area C)) hr
  rw [row_list] at hh
  exact hh.trans (row_mono hx hy ha hu hl hw (fun _ _ ha hb => graph_bound h hd ha hb))
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectIndex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
variable {Z₀ : Ideal R} {A B : System} {F : R} {d : ℕ} {m n g : ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
def indexX (Z₀ : Ideal R) := graphArea Z₀ B₂ U
def indexS (Z₀ : Ideal R) := (graphArea Z₀ B₂ B₂-indexX Z₀)/2
def depthM (Z₀ : Ideal R) := mixed Z₀ [B₂,S,T]/2
def depthN (Z₀ : Ideal R) := mixed Z₀ [U,S,T]
def planeHeight (F : R) : ℚ := planeA F+(p7000:ℚ)*planeB F
theorem graph_nn (hd : dim Z₀ = 3) (ha : Good A) (hb : Good B) :
    0 ≤ graphArea Z₀ A B := add_nonneg
  (mul_nonneg (Nat.cast_nonneg _) (mixed_nonneg (((proper1 S_good).cons hb).cons ha) hd.le))
  (mixed_nonneg (((proper1 T_good).cons hb).cons ha) hd.le)
theorem graph_swap (hd : dim Z₀ = 3) (ha : Good A) (hb : Good B) :
    graphArea Z₀ A B = graphArea Z₀ B A := by
  rw [graphArea,three_swap hd ha hb S_good,three_swap hd ha hb T_good];rfl
theorem graph_double (hd : dim Z₀ = 3) (ha : Good A) :
    2*graphArea Z₀ B₁ A ≤ graphArea Z₀ B₂ A := by
  unfold graphArea
  rw [mul_add,mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (jet_index ((proper1 S_good).cons ha) hd.le)
    (Nat.cast_nonneg _)) (jet_index ((proper1 T_good).cons ha) hd.le)
theorem graph_incl (hd : dim Z₀ = 3) (ha : Good A) :
    graphArea Z₀ U A ≤ graphArea Z₀ B₁ A := by
  have hu : U ≤ B₁ := axisU_in.trans (frame_order le_rfl (by decide))
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mixed_mono ((proper1 S_good).cons ha) hd.le axisU_good (frame_good ..) hu)
    (Nat.cast_nonneg _)) (mixed_mono ((proper1 T_good).cons ha) hd.le axisU_good (frame_good ..) hu)
theorem graph_jet (hd : dim Z₀ = 3) (ha : Good A) :
    graphArea Z₀ «Y» A = 59128*graphArea Z₀ U A+14448*graphArea Z₀ B₂ A := by
  unfold graphArea
  rw [jet_mixed ((proper1 S_good).cons ha) hd.le,jet_mixed ((proper1 T_good).cons ha) hd.le]
  ring
theorem graph_pair (hd : dim Z₀ = 3) : graphArea Z₀ B₂ B₁ ≤ indexS Z₀+indexX Z₀/2 := by
  have hh := graph_double hd (frame_good 2 2)
  rw [graph_swap hd (frame_good 1 1) (frame_good 2 2)] at hh
  unfold indexS
  linarith only [hh]
theorem graph_index (hd : dim Z₀ = 3) : Link.Index (indexS Z₀) (indexX Z₀) := by
  have hx := graph_incl hd (frame_good 2 2)
  rw [graph_swap hd axisU_good (frame_good 2 2)] at hx
  refine ⟨graph_nn hd (frame_good ..) axisU_good,?_⟩
  unfold indexS indexX
  linarith only [hx,graph_double hd (frame_good 2 2)]
theorem graph_price (hd : dim Z₀ = 3) :
    Link.jet θ (indexS Z₀) (indexX Z₀) ≤ p7000*degreeI Z₀+degreeJ Z₀ := by
  have hh := graph_jet hd jet_good
  rw [graph_swap hd axisU_good jet_good,graph_swap hd (frame_good 2 2) jet_good,
    graph_jet hd axisU_good,graph_jet hd (frame_good 2 2),graph_swap hd axisU_good (frame_good 2 2)] at hh
  have he : graphArea Z₀ «Y» «Y» / 88024^2 = p7000*degreeI Z₀+degreeJ Z₀ := by
    unfold graphArea degreeI degreeJ;ring
  rw [← he,hh]
  unfold Link.jet Link.c Plane.a θ indexS indexX
  linarith only [graph_nn hd axisU_good axisU_good]
theorem graph_width (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hv : dim (planeIdeal Z₀) = 3) :
    2*graphArea Z₀ B₁ B₁ ≤ indexX Z₀ := by
  have hh := graph_double hd axisU_good
  rw [graph_swap hd (frame_good 1 1) axisU_good,graphArea,
    (plane_widths hp hd hv).1,(plane_widths hp hd hv).2] at hh
  exact hh
theorem graph_height (q : PlaneLaw Z₀ F d) :
    graphArea Z₀ B₁ B₁ = (d:ℚ)*planeHeight F := by
  rw [graphArea,q.first,q.second,planeHeight]
  ring
theorem graph_fee (hd : dim Z₀ = 3) :
    Plane.fee θ (depthM Z₀) (depthN Z₀) = degreeG Z₀ := by
  unfold Plane.fee θ depthM depthN degreeG
  rw [jet_mixed seeds_proper hd.le]
  ring
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
variable {Z₀ : Ideal R} {F : R} {d : ℕ} {k u l w : ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem depth_total (hd : dim Z₀ = 3) (q : PlaneLaw Z₀ F d) :
    (d:ℚ)*planeX F ≤ depthM Z₀ := by
  unfold depthM
  rw [← q.total]
  linarith only [jet_index seeds_proper hd.le]
theorem depth_value (q : PlaneLaw Z₀ F d) : depthN Z₀ = (d:ℚ)*planeY F := q.value
theorem depth_order (hd : dim Z₀ = 3) :
    depthN Z₀ ≤ depthM Z₀ := by
  have ht : U ≤ B₁ := axisU_in.trans (frame_order le_rfl (by decide))
  have hh := mixed_mono seeds_proper hd.le axisU_good (frame_good ..) ht
  unfold depthN depthM
  linarith only [hh,jet_index seeds_proper hd.le]
theorem depth_width (hd : dim Z₀ = 3) (q : PlaneLaw Z₀ F d) :
    (planeX F:ℚ) ≤ depthM Z₀ :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (show (1:ℚ) ≤ d by exact_mod_cast q.pos)).trans
    (depth_total hd q)
theorem depth_height (q : PlaneLaw Z₀ F d) : (planeY F:ℚ) ≤ depthN Z₀ := by
  rw [depth_value q]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (show (1:ℚ) ≤ d by exact_mod_cast q.pos)
theorem depth_nat (hd : dim Z₀ = 3) : ∃ M : ℕ, (M:ℚ) = 2*depthM Z₀ := by
  have hh := mixed_nonneg (seeds_proper.cons (frame_good 2 2)) hd.le
  unfold mixed at hh
  have ht : 0 ≤ symbol Z₀ [B₂,S,T] := by exact_mod_cast hh
  refine ⟨(symbol Z₀ [B₂,S,T]).toNat,?_⟩
  unfold depthM mixed
  rw [← Int.cast_natCast,Int.toNat_of_nonneg ht]
  ring
theorem depth_nat' (q : PlaneLaw Z₀ F d) : ∃ N : ℕ, (N:ℚ) = 2*depthN Z₀ := by
  refine ⟨2*d*planeY F,?_⟩
  rw [depth_value q];push_cast;ring
def extra (x y m n w : ℚ) := x*n+(y+1)*m+2*m*w
theorem row_plane (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime) (hd : dim Z₀ = 3)
    (hi : seedIdeal Z₀ = ⊥) (hv : dim (planeIdeal Z₀) = 3) (hx : 1 ≤ planeX F)
    (hu : 0 ≤ u) (hl : 0 ≤ l) :
    row (planeX F) (planeY F) (planeHeight F) k u l w (graphArea Z₀) ≤
      u*((planeY F+1/2:ℚ)*indexX Z₀)+l*(indexS Z₀+planeX F*indexX Z₀)+
      reciprocal k*extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀) w := by
  have hs := seed_first hi
  have hw := graph_width hp hd hv
  rw [graph_height q] at hw
  have hₓ : (1:ℚ) ≤ planeX F := by exact_mod_cast hx
  have hU : graphArea Z₀ U S = (d:ℚ)*planeY F := (graph_seed hp hd hs axisU_good).trans q.value
  have hL : graphArea Z₀ B₁ S = (d:ℚ)*planeX F := (graph_seed hp hd hs (frame_good ..)).trans q.total
  have hM : graphArea Z₀ B₂ S = 2*depthM Z₀ := by
    rw [graph_seed hp hd hs (frame_good ..),depthM];ring
  have hv' : graphArea Z₀ B₂ U = indexX Z₀ := rfl
  rw [row,hU,hL,hM,hv',graph_height q]
  apply add_le_add
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hu
      linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℚ) (planeY F))]
    apply mul_le_mul_of_nonneg_left _ hl
    linarith only [graph_pair hd,mul_le_mul_of_nonneg_left hw
      (show 0 ≤ (planeX F:ℚ)-1/2 by linarith only [hₓ])]
  rw [extra,depth_value q]
  exact le_of_eq (by ring)
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectArithmetic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo.Flow
open Iris71.Dual Plane Link
variable {qx b x y m n g D : ℚ}
theorem high_direct (hi : Index b qx) (hx : x ≤ m) (hy : y ≤ n)
    (ho : n ≤ m) (hn : 1 ≤ n) (hg : fee θ m n ≤ g) :
    (2*m-2*n)*((y+1/2)*qx)+(2*n-1)*(b+x*qx) ≤ high θ g * Link.jet θ b qx := by
  apply le_trans _ (high_bound hi Dual.slope hn ho hg)
  have h₁ := mul_le_mul_of_nonneg_right hx hi.pos
  have h₂ := mul_le_mul_of_nonneg_right hy hi.pos
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*n-1 by linarith only [hn]),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*m-2*n by linarith only [ho]),hi.pos]
theorem scalar_direct (hi : Index b qx) (hx : x ≤ m) (hy : y ≤ 0)
    (hm : 2 ≤ m) (hg : fee θ m 0 ≤ g) :
    m*((y+1/2)*qx)+(1/8)*(b+x*qx) ≤ high θ g * Link.jet θ b qx := by
  have h₁ : (1/8)/c θ ≤ high θ g := by
    apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
    apply div_le_div_of_nonneg_right _ (c_pos Dual.slope).le
    norm_num [fee,θ] at hg
    linarith only [hg,hm]
  have h₂ : (5*m/8+1/16)/a θ ≤ high θ g := by
    apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
    have h₃ := pow_le_pow_left₀ (by unfold fee θ;norm_num;linarith only [hm]) hg 2
    norm_num [fee,θ,a] at h₃ ⊢
    linarith only [h₃,hm,sq_nonneg (m-1)]
  apply le_trans _ (hi.factor Dual.slope h₁ h₂)
  linarith only [mul_le_mul_of_nonneg_right hx hi.pos,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hy hi.pos) (show 0 ≤ m by linarith only [hm])]
theorem low_direct (hi : Index b qx) (hx : x ≤ 6) (hy : y ≤ 1) (hd : 10 ≤ D) :
    (D-1)*((y+1/2)*qx)+(1/8)*(b+x*qx) ≤ ((3*D/2)/a θ) * Link.jet θ b qx := by
  have h₁ : (1/8)/c θ ≤ (3*D/2)/a θ := by
    norm_num [θ,a,c];linarith only [hd]
  apply le_trans _ (hi.factor Dual.slope h₁ (le_refl _))
  linarith only [hi.pos,mul_le_mul_of_nonneg_right hx hi.pos,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hy hi.pos) (show 0 ≤ D-1 by linarith only [hd])]
theorem extra_bound {w : ℚ} (ho : n ≤ m) (hx : x ≤ m) (hy : y ≤ m)
    (hn : 0 ≤ n) : extra x y m n w ≤ m*(2*m+1+2*w) := by
  have hh := hn.trans ho
  unfold extra
  linarith only [mul_le_mul_of_nonneg_right hx hn,mul_le_mul_of_nonneg_right hy hh,
    mul_le_mul_of_nonneg_left ho hh]
end Iris71.Geo.Flow
end

/- IrisLinkRate -/
section
namespace Iris71.Dual
open Link Plane Census
def Entry.I (z : Entry) := 4*B*(z.H-z.G/2)
def Entry.R (z : Entry) := 4*A*(z.J-z.G/2)
def inflate : ℚ := 10003/10000
def ProperBill (P : Phase) (z : Entry) :=
  reciprocal (P.L₂*z.G)*z.N*scale ≤ inflate*p*z.I*high θ z.G
def LowBill (P : Phase) (z : Entry) :=
  reciprocal (P.L₀*lowDegree z.G)*z.N*scale ≤ inflate*p*z.I*((3*lowDegree z.G/2)/a θ)
variable {P : Phase} {z : Entry} {x : ℚ}
theorem Charged.I_nn (hc : Charged P z) : 0 ≤ z.I :=
  mul_nonneg (mul_nonneg (by norm_num) B_pos.le) (sub_nonneg.mpr hc.front)
theorem Charged.R_nn (hc : Charged P z) : 0 ≤ z.R :=
  mul_nonneg (mul_nonneg (by norm_num) A_pos.le) (sub_nonneg.mpr hc.reverseHalf)
theorem inflate_pos : 0 < inflate := by norm_num [inflate]
theorem high_cost {g : ℚ} (hg : 0 ≤ g) (hx : g ≤ x) : high θ g ≤ areaCost x := by
  have h₀ := hg.trans hx
  have h₁ := pow_le_pow_left₀ hg hx 2
  unfold high areaCost
  apply max_le
  · apply max_le
    · apply le_max_of_le_left
      norm_num [θ,c,val,unit,Certificate.rat]
      linarith only [hg,hx]
    · apply le_max_of_le_right
      norm_num [θ,a,val,unit,Certificate.rat]
      linarith only [h₁,sq_nonneg g]
  · apply le_max_of_le_left
    norm_num [θ,a,val,unit,Certificate.rat]
    linarith only [hg,hx]
theorem high_rate (hc : Charged P z) (hh : ProperBill P z) (hx : z.G ≤ x) :
    P.properRate x*z.N ≤ z.H-z.G/2 := by
  have h₀ := reciprocal_anti (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg P.L₂))
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hc.samples)
    scale_pos.le).trans hh
  have h₂ := (high_pos slope _).trans_le (high_cost hc.degree hx)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (high_cost hc.degree hx)
    (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hc.I_nn))
  have h₄ : 37247*inflate*p*(4*B) ≤ scale := by norm_num [inflate,p,B,scale]
  unfold Phase.properRate
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ h₂).mpr
  apply le_of_mul_le_mul_right _ scale_pos
  unfold Entry.I at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_right h₄
    (mul_nonneg (sub_nonneg.mpr hc.front) h₂.le)]
theorem low_rate (hc : Charged P z) (hh : LowBill P z) (hx : z.G ≤ x) :
    P.lowRate x*z.N ≤ z.H-z.G/2 := by
  have hd : lowDegree z.G ≤ lowDegree x :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left hx (val_nn _))
  have h₀ := reciprocal_anti (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P.L₀))
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hc.samples)
    scale_pos.le).trans hh
  have hd' : (3*lowDegree z.G/2)/a θ ≤ (3*lowDegree x/2)/a θ := by
    apply div_le_div_of_nonneg_right _ slope.ap.le
    linarith only [hd]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hd'
    (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hc.I_nn))
  have h₃ : 6813*inflate*p*(4*B)*(3/2) ≤ scale*a θ := by
    norm_num [inflate,p,B,a,θ,scale]
  unfold Phase.lowRate
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (lowDegree_pos _)).mpr
  apply le_of_mul_le_mul_right _ (mul_pos scale_pos slope.ap)
  unfold Entry.I at h₂
  rw [← mul_div_assoc] at h₂
  have h₄ := (le_div_iff₀ slope.ap).mp h₂
  linarith only [h₄,mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (sub_nonneg.mpr hc.front) (lowDegree_pos x).le)]
end Iris71.Dual
end

/- IrisLinkGraph -/
section
namespace Iris71.Dual
open Link Plane Census
def GraphBill (z : Entry) : Prop :=
  z.N*scale ≤ inflate * (681/1000*(89/10)*p*z.I*(z.G/a θ)^2 +
    400520*(z.I^3/V^2+z.I^2*z.G*(1/(θ*V)+1/(2*a θ*c θ))))
variable {P : Phase} {z : Entry} {g h x y : ℚ}
theorem graph_cost (hg : 0 ≤ g) (hh : 0 ≤ h) :
    inflate * (681/1000*(89/10)*p*(4*B*h)*(g/a θ)^2 +
      400520*((4*B*h)^3/V^2+(4*B*h)^2*g*(1/(θ*V)+1/(2*a θ*c θ))))
    ≤ graphCost g h*h*scale := by
  have h₀ : inflate*(681/1000*(89/10)*p*(4*B)/(a θ)^2) ≤ val 216123*scale := by
    norm_num [inflate,B,p,a,θ,val,unit,Certificate.rat,scale]
  have h₁ : inflate*400520*(4*B)^3/V^2 ≤ val 4387*scale := by
    norm_num [inflate,B,V,val,unit,Certificate.rat,scale]
  have h₂ : inflate*400520*(4*B)^2*(1/(θ*V)+1/(2*a θ*c θ)) ≤ val 359*scale := by
    norm_num [inflate,B,V,θ,c,a,val,unit,Certificate.rat,scale]
  unfold graphCost
  rw [div_pow]
  simp only [div_eq_mul_inv] at h₀ h₁ h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg (sq_nonneg g) hh),
    mul_le_mul_of_nonneg_right h₁ (pow_nonneg hh 3),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hg (sq_nonneg h))]
theorem graph_mono (hg : 0 ≤ g) (hh : 0 ≤ h) (hx : g ≤ x) (hy : h ≤ y) :
    graphCost g h ≤ graphCost x y := by
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hx 2) (val_nn _)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hy 2) (val_nn _)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hx (val_nn _)) hy hh
      (mul_nonneg (val_nn _) (hg.trans hx))
theorem GraphBill.price (h : GraphBill z) (hc : Charged P z) (hz : 0 < z.G)
    (hx : z.G ≤ x) (hy : z.H-z.G/2 ≤ y) : Price z (1/graphCost x y) 0 251 := by
  have hh := sub_nonneg.mpr hc.front
  have h₀ := h.trans (graph_cost hc.degree hh)
  have h₁ := graph_mono hc.degree hh hx hy
  have h₂ : 0 < graphCost x y := by
    apply lt_of_lt_of_le _ h₁
    unfold graphCost
    have h₃ := val_pos (show 0 < 216123 by decide)
    have h₄ := val_nn 4387
    have h₅ := val_nn 359
    positivity
  refine ⟨?_,by simpa using hc.reverseHalf,hc.limit⟩
  rw [← le_sub_iff_add_le',div_mul_eq_mul_div]
  apply (div_le_iff₀ h₂).mpr
  apply le_of_mul_le_mul_right _ scale_pos
  linarith only [h₀,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hh scale_pos.le)]
end Iris71.Dual
end

/- IrisLinkSleep -/
section
namespace Iris71.Dual
open Link Plane Census
def staticCoefficient := (4*131222^2+400520)/V^2
def DormantBill (P : Phase) (z : Entry) : Prop :=
  ∃ M : ℚ, 0 ≤ M ∧ z.N*scale ≤ (p+1)*z.R*z.G/c θ+M ∧
    M^4 * reciprocal (P.L₂*z.G)^3 ≤
      staticCoefficient * ((p+1)*z.G^2*z.R/a θ)^3
variable {P : Phase} {z : Entry} {g h x y : ℚ}
theorem dormant_linear (hg : 0 ≤ g) (hh : 0 ≤ h) :
    (p+1)*(4*A*h)*g/c θ ≤ val 649064*g*h*scale := by
  have h₀ : (p+1)*(4*A)/c θ ≤ val 649064*scale := by
    norm_num [p,A,c,θ,val,unit,Certificate.rat,scale]
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg hg hh)]
theorem dormant_quartic (g : ℚ) (hh : 0 ≤ h) :
    staticCoefficient * ((p+1)*g^2*(4*A*h)/a θ)^3 ≤
      (val 167182*scale)^4 * (g^2*h)^3 := by
  have h₀ : staticCoefficient * ((p+1)*(4*A)/a θ)^3 ≤ (val 167182*scale)^4 := by
    norm_num [staticCoefficient,V,p,A,a,θ,val,unit,Certificate.rat,scale]
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₀ (pow_nonneg (mul_nonneg (sq_nonneg g) hh) 3)]
theorem DormantBill.price (h : DormantBill P z) (hc : Charged P z) :
    P.Sleeping z := by
  obtain ⟨M,hm,hN,hM⟩ := h
  intro x hx y hy hu v hv hv'
  have h₀ := sub_nonneg.mpr hc.reverseHalf
  have hx' := hc.degree.trans hx
  have hy' := h₀.trans hy
  have h₁ := mul_le_mul hx hy h₀ hx'
  have h₂ := mul_le_mul (pow_le_pow_left₀ hc.degree hx 2) hy h₀ (sq_nonneg x)
  have h₃ := hM.trans (dormant_quartic z.G h₀)
  have h₄ := reciprocal_anti (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg P.L₂))
  have h₅ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h₄ 3) (pow_nonneg hm 4)).trans h₃
  have h₆ := h₅.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) h₀) h₂ 3) (by positivity))
  rw [div_pow] at hv'
  have h₇ := (div_le_iff₀ (pow_pos hu 3)).mp hv'
  have hv₀ := val_nn 167182
  have hs := scale_pos
  have h₈ : M ≤ val 167182*v*scale := by
    by_contra! hlt
    have h₉ := pow_lt_pow_left₀ hlt (by positivity) (show 4 ≠ (0:ℕ) by decide)
    linarith only [h₆,mul_le_mul_of_nonneg_left h₇ (show 0 ≤ (val 167182*scale)^4 by positivity),
      mul_lt_mul_of_pos_right h₉ (pow_pos hu 3)]
  apply le_of_mul_le_mul_right _ hs
  unfold Entry.R at hN
  linarith only [hN,dormant_linear hc.degree h₀,h₈,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (val_nn 649064) hs.le)]
end Iris71.Dual
end

/- IrisSheetAxis -/
section
namespace Iris71.Dual
open Plane
def width (j f : ℚ) := j/f+f/a θ+1
variable {P : Phase} {C : Sheet} {G x y j d t r v E f : ℚ} {z : Entry}
theorem width_room (hxy : y ≤ x) (hy : 1 ≤ y) (hj : 0 ≤ j) (hf : f = fee θ x y) :
    Room θ x y j (width j f) := by
  have hy' : 0 ≤ y := by linarith only [hy]
  have hx := hy'.trans hxy
  have hp : 0 < f := by linarith only [hy,hf,slope.le_fee hxy]
  have h₀ := div_nonneg hj hp.le
  have h₁ : f ≤ f/a θ*a θ := (div_mul_cancel₀ _ slope.ap.ne').ge
  have h₂ : f ≤ width j f*a θ := by
    unfold width
    linarith only [h₁,mul_nonneg h₀ slope.ap.le,slope.ap]
  refine ⟨slope.horizontal hx hy' (hf.ge.trans h₂),slope.vertical hxy hy' (hf.ge.trans h₂),?_,?_⟩
  · have h₃ : area x y ≤ f/a θ*f := by
      apply le_of_mul_le_mul_right _ slope.ap
      rw [hf]
      have h₄ := area_le hxy hy
      have h₅ : 0 ≤ area x y := hx.trans h₄
      linarith only [area_square θ x y,mul_nonneg h₅ slope.ap.le,
        congrArg (· * fee θ x y) (div_mul_cancel₀ (fee θ x y) slope.ap.ne')]
    rw [← hf]
    unfold width
    linarith only [h₃,hx,hy',hp,div_mul_cancel₀ j hp.ne']
  · intro _
    have h₃ := slope.horizontal hx hy' (hf.ge.trans h₁)
    have h₄ := hf.le.trans (slope.fee_le hxy)
    unfold width
    linarith only [hx,div_mul_cancel₀ j hp.ne',mul_le_mul_of_nonneg_left h₄ h₀,
      mul_le_mul_of_nonneg_right h₃ hx]
theorem Sheet.Reads.axis {tick : ℕ} (h : C.Reads P x y j) (hf : Frame P E)
    (hc : C.Cartesian P E z.t) (ha : Active z r)
    (hxy : y ≤ x) (hy : 1 ≤ y) (hj : 0 ≤ j) (hn : j ≤ C.n)
    (he : f = fee θ x y) (h₆ : f/a θ+1 ≤ tick) : C.Axis P tick r f := by
  let D := (E+2)/(z.t-val 250000)
  let d := min D (width j f)
  have hd : 0 < D := div_pos (by linarith only [hf.positive]) ha.available
  have hp : 0 < f := by linarith only [hy,he,slope.le_fee hxy]
  have hw := width_room hxy hy hj he
  have hv : 0 < width j f := by linarith only [hw.horizontal,hxy,hy]
  have ht : d*r ≤ val P.C := by
    have h₁ : d*r ≤ D*(z.t-val 250000) := mul_le_mul (min_le_left _ _) ha.2.2 ha.2.1.le hd.le
    unfold D at h₁
    rw [div_mul_cancel₀ _ ha.available.ne'] at h₁
    have h₂ : 1 ≤ val 101000000 := by norm_num [val,unit,Certificate.rat]
    exact h₁.trans ((le_mul_of_one_le_left (by linarith only [hf.positive]) h₂).trans hf.cart)
  have hn' : f*max 0 (d-tick) ≤ C.n := by
    have h₁ := h₆
    have h₂ : d ≤ width j f := min_le_right _ _
    unfold width at h₂
    have h₃ : d-tick ≤ j/f := by linarith only [h₁,h₂]
    rw [mul_max_of_nonneg _ _ hp.le,mul_zero]
    exact max_le C.degree ((mul_le_mul_of_nonneg_left h₃ hp.le).trans
      ((mul_div_cancel₀ j hp.ne').le.trans hn))
  refine ⟨d,lt_min hd hv,ht,hn',?_⟩
  rcases min_choice D (width j f) with h₁|h₁
  · change d = D at h₁
    rw [h₁]
    exact hc.1
  · change d = width j f at h₁
    rw [h₁]
    exact h _ hw
end Iris71.Dual
end

/- IrisLinked -/
section
namespace Iris71.Dual
variable {P : Phase} {z : Entry} {E : ℚ} {ι κ : Type*}
variable {I : Finset ι} {J : Finset κ} {s : ι → Sheet} {l : κ → Curve}
variable {top ρ : ℕ}
theorem ProperBill.price (h : ProperBill P z) (hc : Charged P z) :
    ∀ x ≥ z.G, Price z (P.properRate x) 0 251 := by
  intro x hx
  exact ⟨by linarith only [high_rate hc h hx],by simpa using hc.reverseHalf,hc.limit⟩
theorem LowBill.price (h : LowBill P z) (hc : Charged P z)
    (ht : z.N ≤ val top) (hr : val ρ*A*z.I ≤ B*z.R) :
    ∀ x ≥ z.G, Price z (P.lowRate x) (val ρ) (val top) := by
  have h₀ : val ρ*(z.H-z.G/2) ≤ z.J-z.G/2 := by
    apply le_of_mul_le_mul_right _ (mul_pos A_pos B_pos)
    unfold Entry.I Entry.R at hr
    linarith only [hr]
  intro x hx
  have h₁ := low_rate hc h hx
  exact ⟨by linarith only [h₁],by
    linarith only [h₀,mul_le_mul_of_nonneg_left h₁ (val_nn ρ)],ht⟩
theorem Allocation.link_proper (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G) (he : z.family = .full)
    (hb : ProperBill P z) (hs : ∀ i ∈ I, val 900000 < z.t → (s i).High P z) :
    Linked P z :=
  .proper he (hb.price hc) (h.high hf hc hz hs)
theorem Allocation.link_graph (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G) (he : z.family = .full)
    (hb : GraphBill z) (hs : ∀ i ∈ I, val 900000 < z.t → (s i).Large P z) :
    Linked P z :=
  .graph he (fun _ hx _ hy => hb.price hc hz hx hy) (h.large hf hc hz hs)
theorem Allocation.link_dormant (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G) (he : z.family = .full)
    (hb : DormantBill P z) (hs : ∀ i ∈ I, val 900000 < z.t → (s i).Large P z) :
    Linked P z :=
  .dormant he (hb.price hc) (h.large hf hc hz hs)
theorem Allocation.link_low (h : Allocation P E z I J s l) (hf : Frame P E)
    (hc : Charged P z) (hz : 0 < z.G) (he : LowCase z.family top ρ)
    (hb : LowBill P z) (ht : z.N ≤ val top) (hr : val ρ*A*z.I ≤ B*z.R)
    (hs : ∀ i ∈ I, val 900000 < z.t → (s i).Low P z) :
    Linked P z :=
  .low he (hb.price hc ht hr) (h.low hf hc hz hs)
end Iris71.Dual
end

/- IrisGeoDirectTrial -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ : Ideal R} {F : R} {d : ℕ} {P : Phase} {z : Entry} {Γ : Finset K}
variable {k u l v : ℚ}
def curveLoss (g : ℚ) : ℚ := 550000*(g/θ)^2
def curveRate (m : ℚ) : ℚ := 273250*m
structure Trial (P : Phase) (z : Entry) (Z₀ : Ideal R) (F : R) (d : ℕ) (Γ : Finset K) : Prop where
  parent : Parent Z₀ false
  view : dim (planeIdeal Z₀) = 3
  law : PlaneLaw Z₀ F d
  total : 1 ≤ planeX F
  active : 1 ≤ planeB F
  size : degreeG Z₀ = z.G
  left : degreeI Z₀ = z.I
  right : degreeJ Z₀ = z.R
  cap : z.R ≤ 300000
  usable : z.N = 0 ∨ z.N*Census.scale + curveLoss z.G ≤ Γ.card
  paid : ∀ k u l : ℚ, Fare P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l →
    reciprocal k*Γ.card ≤
      row (planeX F) (planeY F) (planeHeight F) k u l (curveRate (depthM Z₀)) (graphArea Z₀)
theorem Trial.factor (q : Trial P z Z₀ F d Γ) :
    Link.jet θ (indexS Z₀) (indexX Z₀) ≤ inflate*Census.p*z.I := by
  have hh := graph_price q.parent.size
  rw [q.left,q.right] at hh
  have hi := q.law.lowerI q.parent.prime q.parent.size q.view
  rw [q.left] at hi
  have hb : (1:ℚ) ≤ (d:ℚ)*planeB F := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast q.law.pos) (by exact_mod_cast q.active)
  apply hh.trans
  norm_num [p7000,θ,inflate,Census.p] at hi ⊢
  linarith only [q.cap,hi,hb]
theorem depth_global (q : PlaneLaw Z₀ F d) (hd : dim Z₀ = 3) {g : ℚ}
    (hg : degreeG Z₀ ≤ g) : depthM Z₀ ≤ g/θ := by
  apply (le_div_iff₀ Dual.slope.pos).mpr
  have hh := (graph_fee hd).le.trans hg
  have hn := (Nat.cast_nonneg _).trans (depth_height q)
  unfold Plane.fee at hh
  linarith only [hh,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) hn]
theorem Trial.loss (q : Trial P z Z₀ F d Γ) :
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
theorem Trial.bill (q : Trial P z Z₀ F d Γ)
    (hf : Fare P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l) (hv : 0 ≤ v)
    (hr : u*((planeY F+1/2:ℚ)*indexX Z₀)+l*(indexS Z₀+planeX F*indexX Z₀) ≤
      v*Link.jet θ (indexS Z₀) (indexX Z₀)) :
    reciprocal k*z.N*Census.scale ≤ inflate*Census.p*z.I*v := by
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
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectBill -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ C : Ideal R} {F : R} {d : ℕ} {P : Phase} {z : Entry} {Γ : Finset K}
theorem Trial.proper (q : Trial P z Z₀ F d Γ) (h : 1 ≤ planeY F ∨ 2 ≤ planeX F) :
    ProperBill P z := by
  have hm := depth_width q.parent.size q.law
  have hn := depth_height q.law
  have hg := (graph_fee q.parent.size).trans q.size
  have hi := graph_index q.parent.size
  by_cases hy : 1 ≤ planeY F
  · have hv : 1 ≤ depthN Z₀ := le_trans (by exact_mod_cast hy) hn
    obtain ⟨M,hM⟩ := depth_nat q.parent.size
    obtain ⟨N,hN⟩ := depth_nat' q.law
    exact q.bill (.high hv M N hM hN) (Link.high_pos Dual.slope _).le
      (high_direct hi hm hn (depth_order q.parent.size) hv hg.le)
  have hx := h.resolve_left hy
  have hy' : planeY F = 0 := by omega
  have he : depthN Z₀ = 0 := by rw [depth_value q.law,hy',Nat.cast_zero,mul_zero]
  have hv : 2 ≤ depthM Z₀ := le_trans (by exact_mod_cast hx) hm
  rw [he] at hg hn
  exact q.bill (.scalar he hv) (Link.high_pos Dual.slope _).le (scalar_direct hi hm hn hv hg.le)
theorem Trial.low (q : Trial P z Z₀ F d Γ) (hx : planeX F ≤ 6) (hy : planeY F ≤ 1) :
    LowBill P z := by
  have hD : 10 ≤ lowDegree z.G := le_max_left _ _
  have hp : 0 ≤ lowDegree z.G := le_trans (by norm_num) hD
  exact q.bill (.low hx hy) (div_nonneg (by positivity) Dual.slope.ap.le)
    (low_direct (graph_index q.parent.size) (by exact_mod_cast hx) (by exact_mod_cast hy) hD)
def PairFull (C : Ideal R) :=
  C.comap (MvPolynomial.rename pairVar :
    MvPolynomial (Fin 2) Ω →ₐ[Ω] R) = ⊥
def Adequate (Z₀ C : Ideal R) (F : R) :=
  0 < planeY F → ∃ Q N D, Probe Z₀ F Q N D ∧ Q ∉ C
theorem law_choice (q : PlaneLaw Z₀ F d) (hp : Parent Z₀ false) (hL : Z₀ ≤ C)
    (hb : SpanBudget C (depthM Z₀) (depthN Z₀)) (hg : degreeG Z₀ ≤ 3400)
    (ha : planeA F < p7000) (hi : PairFull C) (he : Adequate Z₀ C F) :
    ∃ H Q, LawBudget C H Q (depthM Z₀) (depthN Z₀) ∧ planeX H ≤ planeX F ∧
      planeY H ≤ planeY F ∧ (planeA H:ℚ) ≤ planeHeight F := by
  obtain ⟨H,b⟩ := branch hb.prime hb.size hi
  have hgraph : (MvPolynomial.X 3 : R)^p7000 - MvPolynomial.X 4 ∈ C := hb.graph
  obtain ⟨h₁,h₂⟩ := b.widths hgraph q hL ha
  have h₃ := b.seed_bound hgraph q hL ha
  have hm := (depth_global q hp.size hg).trans (show (3400:ℚ)/θ ≤ 20000 by norm_num [θ])
  have hx := (Nat.cast_le (α:=ℚ) |>.mpr h₁).trans (depth_width hp.size q)
  have hy := (Nat.cast_le (α:=ℚ) |>.mpr h₂).trans (depth_height q)
  have hx' : planeX H < p7000 := by
    exact_mod_cast (hx.trans hm).trans_lt (show (20000:ℚ) < p7000 by norm_num [p7000])
  obtain ⟨Q,hQ⟩ := b.choice hb.prime hb.seed hgraph q hL hx' ha he
  refine ⟨H,Q,⟨hb,b,hQ,hx,hy,hm⟩,h₁,h₂,?_⟩
  unfold planeHeight
  exact_mod_cast h₃
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectPencil -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {C : Ideal R} {F : R} {i j : Fin 5}
local notation "v" => MvPolynomial.X
local notation "axis" => fun i : Fin 5 => varied Ω (v i : R)
theorem pencil_pos (hp : C.IsPrime) (hd : dim C = 2)
    (e : (Fin 3 ⊕ Fin 2) ≃ Fin 5) (hi : independent e C) :
    1 ≤ mixed C [varied Ω (seedPoly e Ω 0),varied Ω (seedPoly e Ω 1)] := by
  let : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
  rw [← mixed_perm (directions_proper (K:=Ω) (seedPoly e Ω))
    (by rw [directions_length,Fintype.card_fin,hd]) (directions_pair (K:=Ω) (seedPoly e Ω))]
  have he := generic_mixed e (l:=[]) hp hi (by simp [ProperList]) (by simp [hd])
  rw [List.append_nil,List.map_nil] at he
  rw [he]
  exact zero_positive (generic_prime e hp hi).1 (generic_zero e hp hi (by simpa using hd))
theorem pair_positive (hp : C.IsPrime) (hd : dim C = 2) (h : PairFull C) :
    1 ≤ mixed C [varied Ω (v 0 : R),varied Ω (v 1 : R)] := by
  let e := slots.trans ((Equiv.swap 3 0).trans (Equiv.swap 4 1))
  have he : independent e C := by
    rw [independent,seed_eq]
    have hf : (fun j => e (.inr j)) = pairVar := by funext j;fin_cases j <;> rfl
    rw [hf];exact h
  exact pencil_pos hp hd e he
theorem seed_pencil (hp : C.IsPrime) (hd : dim C = 2) (hi : i ≤ 1)
    (h : C.comap (rename ![i,3] : MvPolynomial (Fin 2) Ω →ₐ[Ω] R) = ⊥) :
    1 ≤ mixed C [varied Ω (v i : R),S] := by
  rw [S_varied]
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · let e := slots.trans ((Equiv.swap 3 0).trans (Equiv.swap 4 3))
    have he : independent e C := by
      rw [independent,seed_eq]
      have hf : (fun j => e (.inr j)) = ![0,3] := by funext j;fin_cases j <;> rfl
      rw [hf];exact h
    exact pencil_pos hp hd e he
  let e := slots.trans ((Equiv.swap 3 1).trans (Equiv.swap 4 3))
  have he : independent e C := by
    rw [independent,seed_eq]
    have hf : (fun j => e (.inr j)) = ![1,3] := by funext j;fin_cases j <;> rfl
    rw [hf];exact h
  exact pencil_pos hp hd e he
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectPower -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {C : Ideal R} {i j : Fin 5} {n : ℕ}
local notation "v" => MvPolynomial.X
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
theorem pencil_power_aux (hp : C.IsPrime) (hd : dim C = 2) (hu : Nonconstant C i)
    (he : v 3^n-v 4 ∈ C) (hn : 0 < n) (e : (Fin 4 ⊕ Fin 1) ≃ Fin 5)
    (hi : e (.inr 0) = i) (j k : Fin 4) (hj : e (.inl j) = 3) (hk : e (.inl k) = 4) :
    (n:ℚ)*mixed C [varied Ω (v i : R),S] ≤ mixed C [varied Ω (v i : R),T] := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  let J := C.map (generic e Ω)
  have h₀ : seedPoly e Ω 0 = v i := congrArg v hi
  have h₁ : independent e C := single_independent e hp (by rw [h₀];exact hu)
  have h₂ := generic_dimension e hp h₁
  rw [hd,Fintype.card_fin] at h₂
  have h₃ : dim J ≤ 1 := by unfold J;omega
  letI : J.IsPrime := (generic_prime e hp h₁).1
  let f := geomPoint J
  have hf (x : Quad) : x ∈ J ↔ f x = 0 := by
    rw [← RingHom.mem_ker]
    exact Iff.of_eq (congrArg (fun I => x ∈ I) (ker_geomPoint J).symm)
  have h₄ : v j^n-v k ∈ J := by
    have hh := Ideal.mem_map_of_mem (generic e Ω) he
    rw [map_sub,map_pow,← hj,← hk,generic_left,generic_left] at hh
    exact hh
  rw [hf,map_sub,map_pow,sub_eq_zero] at h₄
  have hh (a : Fin 4) :
      mixed C [varied Ω (v i : R),varied Ω (v (e (.inl a)) : R)] =
        mixed J [varied (Generic 1) (v a : Quad)] := by
    have hm := generic_mixed e hp h₁ (proper1 (varied_good (K:=Ω) (v (e (.inl a)) : R)))
      (by simp [hd])
    rw [directions_single,h₀,List.cons_append,List.nil_append,List.map_cons,List.map_nil] at hm
    refine hm.trans ?_
    rw [varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one,generic_left]
    rfl
  rw [S_varied,T_varied,← hj,← hk,hh,hh]
  exact power_degree h₃ hf hn h₄
theorem pencil_power (hp : C.IsPrime) (hd : dim C = 2) (hu : Nonconstant C i)
    (he : v 3^n-v 4 ∈ C) (hn : 0 < n) (hi : i ≤ 1) :
    (n:ℚ)*mixed C [varied Ω (v i : R),S] ≤ mixed C [varied Ω (v i : R),T] := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · exact pencil_power_aux hp hd hu he hn (slotsT.trans (Equiv.swap 4 0)) rfl 3 0 rfl rfl
  exact pencil_power_aux hp hd hu he hn (slotsT.trans (Equiv.swap 4 1)) rfl 3 1 rfl rfl
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectPencilPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {C : Ideal R} {F : R} {i j : Fin 5} {n : ℕ}
local notation "v" => MvPolynomial.X
local notation "lens" => (rename ![i,3] : MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
theorem jet_pencil (hi : i ≤ 1) : varied Ω (v i : R) ≤ frame 1 1 := by
  apply Submodule.span_le.mpr
  rintro _ (rfl|hh)
  · exact (frame_good ..).1
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl
  · simpa only [pow_one,pow_zero,mul_one] using!
      (frame_mem (d:=1) (w:=1) (a:=1) (b:=0) (c:=0) (by decide) (by decide))
  simpa only [pow_one,pow_zero,mul_one,one_mul] using!
      (frame_mem (d:=1) (w:=1) (a:=0) (b:=1) (c:=0) (by decide) (by decide))
theorem PairFull.width (h : PairFull C) (hp : C.IsPrime) (hd : dim C = 2) :
    1 ≤ mixed C [frame 1 1,frame 1 1] := by
  let V := varied Ω (v 1 : R)
  have hv : Good V := varied_good _
  have ht := mixed_mono (proper1 hv) hd.le axisU_good (frame_good ..) (jet_pencil (by decide : (0:Fin 5) ≤ 1))
  apply (pair_positive hp hd h).trans
  apply ht.trans
  rw [swap2 hd.le (frame_good ..) hv]
  exact mixed_mono (proper1 (frame_good ..)) hd.le hv (frame_good ..) (jet_pencil (by decide : (1:Fin 5) ≤ 1))
theorem Branch.independent (b : Branch C F) (hi : i ≤ 1) (hj : j ≤ 1) (hne : i ≠ j)
    (h : 0 < degreeOf j F) :
    C.comap (rename ![i,3] : MvPolynomial (Fin 2) Ω →ₐ[Ω] R) = ⊥ := by
  have hinj : Function.Injective (![i,3] : Fin 2 → Fin 5) := by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp at he ⊢ <;> omega
  apply bot_unique
  intro g hg
  rw [Ideal.mem_bot]
  by_contra hn
  have hz (k : Fin 5) (h₀ : k ≠ i) (h₁ : k ≠ 3) : degreeOf k (lens g) = 0 := by
    by_contra h₂
    obtain ⟨l,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h₂)
    fin_cases l <;> simp at he <;> exact (by first | exact h₀ he.symm | exact h₁ he.symm)
  have hh := (b.test (lens g) (hz 2 (by omega) (by decide)) (hz 4 (by omega) (by decide))).mp hg
  have hu := var_dvd j hh ((map_ne_zero_iff _ (rename_injective _ hinj)).mpr hn)
  rw [hz j hne.symm (by omega)] at hu
  exact (not_le_of_gt h) hu
theorem Branch.lower (b : Branch C F) (hp : C.IsPrime) (hd : dim C = 2)
    (hs : Nonconstant C 3) (he : v 3^n-v 4 ∈ C) (hn : 0 < n) :
    (n:ℚ) ≤ mixed C [frame 1 1,T] := by
  have hh (i j : Fin 5) (hi : i ≤ 1) (hj : j ≤ 1) (hne : i ≠ j)
      (h : 0 < degreeOf j F) : (n:ℚ) ≤ mixed C [frame 1 1,T] := by
    have h₀ := b.independent hi hj hne h
    have h₁ : Nonconstant C i := by
      intro a ha
      have hu : (v 0-MvPolynomial.C a : MvPolynomial (Fin 2) Ω) ∈ C.comap
          (rename ![i,3] : MvPolynomial (Fin 2) Ω →ₐ[Ω] R) := by
        rw [Ideal.mem_comap,map_sub,rename_X,rename_C];exact ha
      rw [h₀,Ideal.mem_bot] at hu
      have hv := congrArg (aeval (R:=Ω) (![a+1,0] : Fin 2 → Ω)) hu
      simp at hv
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (seed_pencil hp hd hi h₀)).trans
      ((pencil_power hp hd h₁ he hn hi).trans (mixed_mono (proper1 T_good) hd.le
        (varied_good _) (frame_good ..) (jet_pencil hi)))
  by_cases hv : planeY F = 0
  · exact hh 1 0 (by decide) (by decide) (by decide) (b.value_pos hp hs hv)
  exact hh 0 1 (by decide) (by decide) (by decide) (Nat.pos_of_ne_zero hv)
end Iris71.Geo.Flow
end
end
end Twice
