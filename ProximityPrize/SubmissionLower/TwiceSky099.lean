-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky098
import ProximityPrize.SubmissionLower.TwiceSky093
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisEchoSeparate -/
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
variable {Q : Ideal R}
theorem separate (hp : Parent P false) (hq : Parent Q false)
    (he : jetIdeal P ≠ jetIdeal Q) (i : Fin 5) (a : ℕ) :
    ∃ r : Fin (a+1) → JetRing, test r i ∈ P ∧ test r i ∉ Q := by
  have hn : ¬ jetIdeal P ≤ jetIdeal Q := fun h => he (prime_eq_of_dim
    (hp.prime.comap fromJet) (hq.prime.comap fromJet).ne_top h
    ((show dim (jetIdeal P) = 2 from hp.jets).trans
      (show dim (jetIdeal Q) = 2 from hq.jets).symm).le)
  obtain ⟨f,hf,hh⟩ := Set.not_subset.mp (show ¬ (jetIdeal P : Set JetRing) ⊆ jetIdeal Q from hn)
  refine ⟨fun k => if k = 0 then f else 0,?_⟩
  have ht : test (a:=a) (fun k => if k = 0 then f else 0) i = fromJet f := by
    unfold test
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [hj]
    simp
  rw [ht]
  exact ⟨hf,hh⟩
theorem opposites (hp : Parent P false) (hd : dim (Last.base P) = 2)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a) :
    (∃ r : Fin (a+1) → JetRing, test r 3 ∈ P ∧ test r 3 ∉ image twist P) ∧
    (∃ r : Fin (a+1) → JetRing, test r 4 ∈ image twist P ∧ test r 4 ∉ P) := by
  by_cases he : jetIdeal P = jetIdeal (image twist P)
  · obtain ⟨r,hr,i,hi⟩ := exists_test hp hd j
    constructor
    · let w := (part (Fin 3)).symm ∘ r
      have hw : test r 3 = twist (test w 4) := by
        rw [test_flip,show part _ ∘ w = r by funext k;exact (part _).apply_symm_apply _]
        rfl
      refine ⟨r,hr,?_⟩
      rw [hw,mem_image]
      apply independent hp hd
      refine ⟨i,fun h => hi ?_⟩
      rw [he,jet_image]
      exact h
    refine ⟨part _ ∘ r,?_,independent hp hd ⟨i,?_⟩⟩
    · rw [show (4:Fin 5) = rev 3 by decide,← test_flip,mem_image]
      exact hr
    rw [he,jet_image,Function.comp_apply,mem_image]
    exact hi
  exact ⟨separate hp (parent hp) he _ _,separate (parent hp) hp (Ne.symm he) _ _⟩
end Iris71.Geo.Echo
end
end

/- IrisEchoCharge -/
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
variable {A : System} {i : Fin 5}
theorem jet_cap (f : JetRing) {n : ℕ}
    (hn : wt (jetF slots) (fromJet f)+wt (idxF slots) (fromJet f) ≤ n) :
    fromJet f ∈ «Y»^n := by
  rw [«Y»,show 28896=2*14448 from rfl,box_power_eq slots (by decide : 2*14448 ≤ 88024),
    box_mem slots]
  refine ⟨by omega,by omega,fun i => ?_⟩
  rw [seed_wt]
  fin_cases i
  · exact (fixed_jet f).1.le.trans (Nat.zero_le _)
  exact (fixed_jet f).2.le.trans (Nat.zero_le _)
theorem test_cost (r : Fin (a+1) → JetRing) (h : Good A) (hi : v i ∈ A) :
    ∃ n : ℕ, test r i ∈ «Y»^n * A^a := by
  let u (j : Fin (a+1)) := wt (jetF slots) (fromJet (r j))+wt (idxF slots) (fromJet (r j))
  refine ⟨Finset.univ.sup u,Submodule.sum_mem _ (fun j hj => ?_)⟩
  exact Submodule.mul_mem_mul (jet_cap _ (Finset.le_sup (f:=u) hj))
    (power_inc h.1 (show j.val ≤ a from Nat.le_of_lt_succ j.isLt) (A.pow_mem_pow hi _))
theorem fee_left (hp : Parent P false) (hz : degreeI P = 0) (n a : ℕ) :
    mixed P [«Y»^n*T^a,«Y»,S] = a*(degreeG P*88024) := by
  have h := repeat_pair jet_good S_good
  rw [mixed_mul h hp.size.le (jet_good.pow n) (T_good.pow a),
    mixed_pow h hp.size.le jet_good,mixed_pow h hp.size.le T_good,
    mixed_perm (h.cons T_good) hp.size.le
      ((List.Perm.swap _ _ [S]).trans ((List.Perm.swap _ _ []).cons «Y»))]
  unfold degreeG
  unfold degreeI at hz
  exact by rw [(div_eq_zero_iff.mp hz).resolve_right (by norm_num)];ring
theorem fee_right (hp : Parent P false) (hz : degreeJ P = 0) (n a : ℕ) :
    mixed P [«Y»^n*S^a,«Y»,T] = a*(degreeG P*88024) := by
  have h := repeat_pair jet_good T_good
  rw [mixed_mul h hp.size.le (jet_good.pow n) (S_good.pow a),
    mixed_pow h hp.size.le jet_good,mixed_pow h hp.size.le S_good,
    mixed_perm (h.cons S_good) hp.size.le (List.Perm.swap _ _ [T])]
  unfold degreeG
  unfold degreeJ at hz
  exact by rw [(div_eq_zero_iff.mp hz).resolve_right (by norm_num)];ring
end Iris71.Geo.Echo
end
end

/- IrisEchoList -/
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
open scoped Classical
variable {L : List (Ideal R)} {U : Finset (Ideal R)} {A B : System} {y : ℚ}
theorem subsum {ι : Type} {s : List ι} {t : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ t, i ∈ s) (hn : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ t, f i ≤ (s.map f).sum := by
  induction s generalizing t with
  | nil =>
    have : t = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by simpa using h i hi)
    simp [this]
  | cons i s ih =>
    have ht : ∀ j ∈ s, 0 ≤ f j := fun j hj => hn _ (List.mem_cons_of_mem i hj)
    rw [List.map_cons,List.sum_cons]
    by_cases hi : i ∈ t
    · rw [←add_sum_erase t _ hi]
      apply add_le_add (le_refl _) (ih _ ht)
      intro j hj
      have hh := mem_erase.mp hj
      exact (List.mem_cons.mp (h _ hh.2)).resolve_left hh.1
    refine le_trans (ih ?_ ht) (le_add_of_nonneg_left (hn i (by simp)))
    intro j hj
    exact (List.mem_cons.mp (h _ hj)).resolve_left (by rintro rfl;exact hi hj)
theorem list_fee (q : Divisor P F 2 L) (ht : ∀ C ∈ U, C ∈ L)
    (ha : Good A) (hb : Good B) (hf : F ∈ B)
    (he : mixed P [B,«Y»,A] = y*(degreeG P*88024)) :
    (∑ C ∈ U, mixed C [«Y»,A]/88024) ≤ y*degreeG P := by
  have h := (subsum ht (f:=fun C => mixed C [«Y»,A]) (fun C h =>
    mixed_nonneg (repeat_pair jet_good ha) (q.has C h).2.2.2.le)).trans
      (q.globals _ _ (repeat_pair jet_good ha) rfl hb hf)
  rw [he] at h
  rw [←Finset.sum_div]
  linarith only [h]
def Joint (P Q M : Ideal R) : Prop := M.IsPrime ∧ P ⊔ Q ≤ M ∧ 2 ≤ dim M
theorem captured {Q M : Ideal R} (hp : Parent P false) (q : Divisor P F 2 L)
    (he : F ∈ Q) (hn : F ∉ P) (hh : Joint P Q M) :
    M ∈ L := by
  obtain ⟨hm,hl,hd⟩ := hh
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hl
  apply q.full M hm h₁ (h₂ he)
  have hu : ¬ 3 ≤ dim M := fun h =>
    hn ((prime_eq_of_dim hp.prime hm.ne_top h₁ (hp.size.le.trans h)) ▸ h₂ he)
  omega
end Iris71.Geo.Echo
end
end

/- IrisEchoLedger -/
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
open scoped Classical
structure Ledger (P Q : Ideal R) (u : ℕ) (U : Finset (Ideal R)) : Prop where
  has : ∀ M ∈ U, M.IsPrime ∧ P ⊔ Q ≤ M ∧ dim M = 2
  all : ∀ M, Joint P Q M → M ∈ U
  left : ∑ M ∈ U, surfaceH M ≤ u*degreeG P
  right : ∑ M ∈ U, surfaceJ M ≤ u*degreeG P
theorem ledger (hp : Parent P false) (hd : dim (Last.base P) = 2)
    (hi : degreeI P = 0) {f : JetRing} {b : ℕ} (j : JetLaw P f b a) :
    ∃ U, Ledger P (image twist P) a U := by
  obtain ⟨⟨u,hu,hu'⟩,w,hw,hw'⟩ := opposites hp hd j
  have hq := parent hp
  obtain ⟨L,hL⟩ := proper_cut hp.prime hw' (show dim P = 2+1 from hp.size)
  obtain ⟨K,hK⟩ := proper_cut hq.prime hu' (show dim (image twist P) = 2+1 from hq.size)
  let U := L.toFinset ∩ K.toFinset
  have h₀ (M : Ideal R) : M ∈ U ↔ M ∈ L ∧ M ∈ K := by simp [U]
  refine ⟨U,?_,?_,?_,?_⟩
  · intro M hm
    obtain ⟨h,h'⟩ := (h₀ _).mp hm
    obtain ⟨h₁,h₂,_,h₄⟩ := hL.has _ h
    exact ⟨h₁,sup_le h₂ (hK.has _ h').2.1,h₄⟩
  · intro M hm
    have hn : Joint (image twist P) P M := by rwa [Joint,sup_comm]
    exact (h₀ _).mpr ⟨captured hp hL hw hw' hm,captured hq hK hu hu' hn⟩
  · obtain ⟨n,hn⟩ := test_cost w T_good
      (show v 4 ∈ T by rw [T_varied];exact varied_var _)
    exact list_fee hL (fun M hm => ((h₀ M).mp hm).1) S_good
      ((jet_good.pow n).mul (T_good.pow a)) hn (fee_left hp hi n a)
  obtain ⟨n,hn⟩ := test_cost u S_good
    (show v 3 ∈ S by rw [S_varied];exact varied_var _)
  have ht := list_fee hK (fun M (hm : M ∈ U) => ((h₀ M).mp hm).2) T_good
    ((jet_good.pow n).mul (S_good.pow a)) hn (fee_right hq ((degree_j hp.size).trans hi) n a)
  rw [degree_g hp.size] at ht
  exact ht
end Iris71.Geo.Echo
end
end

/- IrisEchoBranch -/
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
variable {M : Ideal R}
theorem cylinder_not_graph (J : Ideal Four) (h : J.IsPrime) (n : ℕ) :
    v 3 ^ n-v 4 ∉ Last.cyl J := by
  intro hn
  have hh : Last.axes J (v 3 ^ n-v 4) = 0 := hn
  have h₀ : (v 3 : R) = fourToFive (v 3) := by rw [fourToFive,Last.incl,rename_X];rfl
  have h₁ : Last.axes J (v 4) = Polynomial.X := Last.axes_t _
  rw [map_sub,map_pow,h₀,Last.axes_incl,h₁,sub_eq_zero,←map_pow] at hh
  exact Polynomial.X_ne_C _ hh.symm
theorem fixed_test (hp : Parent P false) (hd : dim (Last.base P) = 2) (hm : M.IsPrime)
    (hl : P ≤ M) (hs : dim M = 2) (hg : pEquation ∈ M)
    (f : R) (hf : planeB f = 0) : f ∈ M ↔ f ∈ P := by
  have hh : (Last.base M).IsPrime := hm.comap _
  have hu : dim M ≤ dim (Last.base M) := by
    by_contra! he
    exact cylinder_not_graph _ hh p7000 ((Last.cylinder_of_dim hm he).symm ▸ hg)
  obtain ⟨g,rfl⟩ := to_base hf
  change g ∈ Last.base M ↔ g ∈ Last.base P
  rw [prime_eq_of_dim (I:=Last.base P) (hp.prime.comap _) hh.ne_top
    (show Last.base P ≤ Last.base M from fun _ h => hl h) (by omega)]
theorem read_branch (hp : Parent P false) (hd : dim (Last.base P) = 2) (hm : M.IsPrime)
    (hl : P ≤ M) (hs : dim M = 2) (hg : pEquation ∈ M)
    (p : PlaneLaw P F d) (hb : planeB F = 0) : Branch M F ∧ Nonconstant M 3 := by
  have hw := fixed_test hp hd hm hl hs hg
  refine ⟨⟨p.prime,p.free,hb,fun f h h' => (hw f h').trans (p.test f h)⟩,?_⟩
  intro c hc
  apply seed_first hp.seeds c
  exact (hw _ (by
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne (by decide)).le
      (degreeOf_C ..).le))).mp hc
end Iris71.Geo.Echo
end
end

/- IrisEchoNotGraph -/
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
variable {M : Ideal R}
theorem different (p : PlaneLaw P F d) (ha : 1 ≤ planeA F) (hb : planeB F = 0) :
    twist F ∉ P := by
  intro hm
  have hw : MvPolynomial.degreeOf 2 (twist F) = 0 := (twist_deg F 2).trans p.free
  have ht : planeA (twist F) = 0 := (twist_deg F 4).trans hb
  have e := (p.test _ hw).mp hm
  have hh := var_dvd 3 e ((map_ne_zero_iff _ twist.injective).mpr p.prime.ne_zero)
  exact (not_le_of_gt ha) ((show planeA F ≤ planeA (twist F) from hh).trans_eq ht)
theorem echo_upper (hp : Parent P false) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0)
    (hm : M.IsPrime) (hl : P ≤ M) (hz : twist F ∈ M) (hs : dim M = 2) :
    mixed M [frame 1 1,T] ≤ planeX F*((d:ℚ)*planeA F) := by
  have hw : MvPolynomial.degreeOf 2 (twist F) = 0 := (twist_deg F 2).trans p.free
  have ht : planeA (twist F) = 0 := (twist_deg F 4).trans hb
  have hu : planeY (twist F) = planeY F := twist_deg F 1
  have hh := slab_mem (twist_width F).le (hu.le.trans p.xy) hw ht.le
    (show planeB (twist F) ≤ planeA F from (twist_deg F 3).le)
  have he := repeat_pair (frame_good 1 1) T_good
  apply (component_cut hp.prime hp.size (different p ha hb) hm hs
    hl hz
    he rfl (slab_good ..) hh).trans
  rw [slab_mixed he hp.size.le le_rfl,reverse_zero hp (frame_good ..),p.second]
  simp
theorem avoids (hp : Parent P false) (hd : dim (Last.base P) = 2)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0) (hx : (planeX F:ℚ)*degreeJ P ≤ 570000000)
    (hm : M.IsPrime) (hl : P ≤ M) (hz : twist F ∈ M) (hs : dim M = 2) :
    pEquation ∉ M := by
  intro hg
  obtain ⟨b,h₀⟩ := read_branch hp hd hm hl hs hg p hb
  have hu := (b.lower hm hs h₀ (show v 3 ^ p7000 - v 4 ∈ M from hg)
    (by decide)).trans (echo_upper hp p ha hb hm hl hz hs)
  have hh := (mul_le_mul_of_nonneg_left (p.lowerJ hp.prime hp.size hv)
    (Nat.cast_nonneg (planeX F))).trans hx
  norm_num [p7000,θ] at hh hu
  linarith only [hu,hh]
end Iris71.Geo.Echo
end
end

/- IrisEchoSeed -/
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
variable {M J : Ideal R} {L : List (Ideal R)}
theorem graph_jet_bound (hp : Parent P false) (k : Divisor P pEquation 2 L)
    (hm : M ∈ L) {A : System} (ha : Good A) : mixed M [A,S] ≤ mixed P [A,S,T] := by
  rw [←graph_seed hp.prime hp.size (seed_first hp.seeds) ha]
  exact (Geo.list_bound (f:=fun J => mixed J [A,S]) hm (fun J hj =>
    positive2 (k.has J hj).2.2.2.le ha S_good)).trans (graph_bound k hp.size ha S_good)
theorem graph_law (p : PlaneLaw P F 1) :
    put Ω p7000 (twist F) ∈ slab (planeX F) (planeY F)
      (planeA (put Ω p7000 (twist F))) 0 := by
  apply slab_mem ((put_width _ _).trans (twist_width F).le)
    ((put_degree (by decide : (1:Fin 5) < 3) _ _).trans (twist_deg F 1).le)
    _ le_rfl (put_free ..).le
  exact Nat.eq_zero_of_le_zero ((put_degree (by decide : (2:Fin 5) < 3) _ _).trans
    ((twist_deg F 2).trans p.free).le)
theorem line_budget (hp : Parent P false) (p : PlaneLaw P F 1) (k : Divisor P pEquation 2 L)
    (hm : M ∈ L) (hj : J.IsPrime) (hd : dim J = 1) (hl : M ≤ J) (hz : twist F ∈ J)
    (hs : Nonconstant M 3) (hu : twist F ∉ M) :
    lineN J ≤ Plane.area (planeX F) (planeY F) := by
  obtain ⟨hi,_,he,h₂⟩ := k.has M hm
  have he' : v 3 ^ p7000 - v 4 ∈ M := he
  have hh := component_cut hi h₂ (show put Ω p7000 (twist F) ∉ M from
    fun h => hu ((put_mem he' _).mp h)) hj hd hl ((put_mem (hl he') _).mpr hz)
    (proper1 S_good) rfl (slab_good ..) (graph_law p)
  rw [slab_mixed (proper1 S_good) h₂.le p.xy,first_square hi h₂ hs,Nat.cast_zero] at hh
  have hx := (graph_jet_bound hp k hm (frame_good 1 1)).trans_eq p.total
  have hy := (graph_jet_bound hp k hm axisU_good).trans_eq p.value
  have h₀ : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast p.xy
  unfold lineN Plane.area
  norm_num at hx hy
  linarith only [hh,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (planeY F)),
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h₀)]
end Iris71.Geo.Echo
end
end

/- IrisEchoData -/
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
structure Data (P : Ideal R) (F : R) : Prop where
  host : Parent P false
  base : dim (Last.base P) = 2
  plane : dim (planeIdeal P) = 3
  law : PlaneLaw P F 1
  first : 1 ≤ planeA F
  second : planeB F = 0
  slope : 1 ≤ planeY F
  small : planeX F ≤ 2000
  budget : (planeX F:ℚ)*degreeJ P ≤ 570000000
variable {J M : Ideal R}
theorem Data.proper (e : Data P F) (hm : M.IsPrime) (hl : P ⊔ image twist P ≤ M)
    (hs : dim M = 2) : pEquation ∉ M :=
  avoids e.host e.base e.plane e.law e.first e.second e.budget hm (sup_le_iff.mp hl).1
    ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) hs
theorem Data.horizontal (e : Data P F) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : P ⊔ image twist P ≤ J) (he : pEquation ∈ J) :
    (∃ M, M.IsPrime ∧ Nonconstant M 3 ∧ Branch M F ∧ M ≤ J) ∧
      lineN J ≤ Plane.area (planeX F) (planeY F) ∧ lineN J < p7000 := by
  obtain ⟨L,hL⟩ := proper_cut e.host.prime (graph_proper e.host.seeds)
    (show dim P = 2+1 from e.host.size)
  obtain ⟨M,hm,h₀⟩ := div_hit hL e.host.prime e.host.size (graph_proper e.host.seeds) hj
    (sup_le_iff.mp hl).1 he
  obtain ⟨hp,hu,hg,hs⟩ := hL.has M hm
  obtain ⟨b,h⟩ := read_branch e.host e.base hp hu hs hg e.law e.second
  have hn : twist F ∉ M := fun hz =>
    avoids e.host e.base e.plane e.law e.first e.second e.budget hp hu hz hs hg
  have hh := line_budget e.host e.law hL hm hj hd h₀
    ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) h hn
  refine ⟨⟨M,hp,h,b,h₀⟩,hh,hh.trans_lt ?_⟩
  have hx : (planeX F:ℚ) ≤ 2000 := by exact_mod_cast e.small
  have hy : (planeY F:ℚ) ≤ 2000 := by exact_mod_cast e.law.xy.trans e.small
  norm_num [p7000,Plane.area]
  linarith only [sq_nonneg (planeY F:ℚ),mul_le_mul hx hy (Nat.cast_nonneg _) (by norm_num)]
theorem Data.price (e : Data P F) : Plane.fee θ (planeX F) (planeY F) ≤ degreeG P := by
  simpa only [Plane.fee,Nat.cast_one,one_mul] using e.law.lowerG e.host.size
end Iris71.Geo.Echo
end
end

/- IrisEchoRoom -/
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
theorem Data.one (e : Data P F) : 1 ≤ degreeG P := e.law.one_le e.host.size e.slope
theorem Data.room (e : Data P F) {n : ℚ} (hn : n ≤ Plane.area (planeX F) (planeY F)) :
    Plane.Room θ (planeX F) (planeY F) n ((Plane.fee θ (planeX F) (planeY F)) / Plane.a θ) := by
  have hx := Nat.cast_nonneg (α:=ℚ) (planeX F)
  have hy := Nat.cast_nonneg (α:=ℚ) (planeY F)
  have hv : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast e.law.xy
  have hf := hy.trans (Dual.slope.le_fee hv)
  have hp := Dual.slope.ap
  have hd : (Plane.fee θ (planeX F) (planeY F)) ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * Plane.a θ := le_of_eq (div_mul_cancel₀ _ hp.ne').symm
  refine ⟨Dual.slope.horizontal hx hy hd,Dual.slope.vertical hv hy hd,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    linarith only [Plane.area_square θ (planeX F) (planeY F),
      mul_le_mul_of_nonneg_right hd hf,mul_le_mul_of_nonneg_right hn hp.le,
      mul_nonneg hx hp.le,mul_nonneg hy hp.le]
  intro _
  apply le_of_mul_le_mul_right _ hp
  linarith only [Dual.slope.area_gap hx hy,mul_le_mul_of_nonneg_right hd hx,
    mul_le_mul_of_nonneg_right hn hp.le,mul_nonneg hx hp.le]
theorem Data.allowed (e : Data P F) : 1 ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ := by
  rw [le_div_iff₀ Dual.slope.ap,one_mul]
  have hh : (1:ℚ) ≤ planeY F := by exact_mod_cast e.slope
  have hx : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast e.law.xy
  exact Dual.slope.a_le.trans (Dual.slope.lt.le.trans (hh.trans (Dual.slope.le_fee hx)))
theorem Data.rate (e : Data P F) {c : Phase} (hl : (c.L:ℚ) ≤ c.L₂ * Plane.a θ) :
    reciprocal (c.L₂ * degreeG P) ≤ reciprocal (c.L * ((Plane.fee θ (planeX F) (planeY F)) / Plane.a θ)) := by
  apply reciprocal_anti
  rw [←mul_div_assoc,div_le_iff₀ Dual.slope.ap]
  have ht := mul_le_mul_of_nonneg_left e.price (Nat.cast_nonneg (α:=ℚ) c.L)
  linarith only [ht,mul_le_mul_of_nonneg_right hl ((by norm_num : (0:ℚ) ≤ 1).trans e.one)]
end Iris71.Geo.Echo
end
end

/- IrisEchoPrice -/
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
open Module
variable {J : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem Data.line (e : Data P F) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : P ⊔ image twist P ≤ J) (he : pEquation ∈ J)
    (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On g s J Γ) (pk : Packet g s t h) (ht : Tuning c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ) :
    reciprocal (c.L₂ * degreeG P) * Γ.card ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J := by
  obtain ⟨⟨M,hm,h₀,b,h₁⟩,hn,hp⟩ := e.horizontal hj hd hl he
  obtain ⟨A,hA,hy,hx,ha⟩ := b.over hm h₀
  apply via_line hj hd hs
  intro E _ _ _ _ _ f hf
  apply via_line (show (projected true J).IsPrime from hj.comap _)
    (projected_line hj hd hs true) (projected_varies hs true)
  intro E' _ _ _ _ _ f' hf'
  have hr : Plane.Room θ (Plane.total A) A.natDegree (finrank (Generic 1) E')
      ((Plane.fee θ (planeX F) (planeY F)) / Plane.a θ) := by
    rw [hx,hy,←hf'.degree]
    exact e.room ((line_projection_le hj hd hs true).trans hn)
  obtain ⟨l,w,hL,hW,hfit⟩ := hr.span hA (hf'.plane_zero (h₁ b.mem) b.free ha)
    (by rw [hy];exact e.slope) (hf'.adjoin_pair he)
  have htop : lifted f' (max 1 l) w = ⊤ :=
    top_unique (hfit.ge.trans ((lift_plane f').trans (lifted_order (le_max_right _ _) le_rfl)))
  refine (mul_le_mul_of_nonneg_right (e.rate hw) (Nat.cast_nonneg _)).trans
    (hf.flat_price hd.le hu hz pk ht hΓ hp (le_max_left _ _) ?_ ?_ hf' htop)
  · rw [Nat.cast_max,Nat.cast_one]
    exact max_le e.allowed hL
  norm_num [θ] at hW ⊢
  linarith only [hW]
end Iris71.Geo.Echo
end
end

/- IrisEchoSpot -/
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
theorem from_width (f : Four) (a : Fin 4 →₀ ℕ) (ha : a ∈ f.support) :
    a 0+a 1+a 2 ≤ planeX (fourToFive f) := by
  have he : Finsupp.mapDomain Fin.castSucc a ∈ (fourToFive f).support := by
    rw [fourToFive,Last.incl,support_rename_of_injective (Fin.castSucc_injective 4)]
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
  have hh := Finset.le_sup (f:=jetF slots) he
  change Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 0) +
    Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 1) +
    Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 2) ≤ _ at hh
  simp only [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4)] at hh
  exact hh
theorem anchor_zero (f : Four) (i : ℕ) (hw : degreeOf 2 (fourToFive f) = 0) :
    degreeOf 2 (fromJet ((Last.roll Ω 3 f).coeff i)) = 0 ∧
    planeX (fromJet ((Last.roll Ω 3 f).coeff i)) ≤ planeX (fourToFive f) := by
  have he : degreeOf (Fin.castSucc (2:Fin 4)) (fourToFive f) = degreeOf 2 f :=
    degreeOf_rename_of_injective (Fin.castSucc_injective 4) _
  have hn : degreeOf 2 f = 0 := he.symm.trans hw
  let g := (Last.roll Ω 3 f).coeff i
  constructor
  · change degreeOf (xSlot slots 2) (rename (xSlot slots) g) = 0
    rw [degreeOf_rename_of_injective jet_inj]
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    intro m hm
    obtain ⟨u,hu,h₀⟩ := Last.roll_support hm
    rw [h₀]
    exact degreeOf_le_iff.mp hn.le _ hu
  rw [jet_width,totalDegree]
  apply Finset.sup_le
  intro m hm
  obtain ⟨u,hu,h₀⟩ := Last.roll_support hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_three,h₀,h₀,h₀]
  exact from_width f _ hu
theorem anchor (e : Data P F) : ∃ f : JetRing, fromJet f ∉ P ∧
    fromJet f ∈ slab (planeX F) (planeX F) 0 0 ∧
    ∀ J : Ideal R, F ∈ J → Last.cyl (jetIdeal J) = Last.base J → f ∈ jetIdeal J := by
  obtain ⟨w,rfl⟩ := to_base e.second
  have hn : w ≠ 0 := fun h => e.law.prime.ne_zero (by rw [h,map_zero])
  have hh : Last.roll Ω 3 w ≠ 0 :=
    (map_ne_zero_iff _ (Last.roll Ω 3).injective).mpr hn
  let i := (Last.roll Ω 3 w).natDegree
  let f := (Last.roll Ω 3 w).coeff i
  have hf : f ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh
  have h₀ : fromJet f ≠ 0 := (map_ne_zero_iff _ (rename_injective _ jet_inj)).mpr hf
  obtain ⟨hu,hx⟩ := anchor_zero w i e.law.free
  refine ⟨f,?_,?_,?_⟩
  · intro h
    have ht := var_dvd 3 ((e.law.test _ hu).mp h) h₀
    rw [(fixed_jet f).1] at ht
    exact (not_le_of_gt e.first) ht
  · have hv : planeY (fromJet f) ≤ planeX (fromJet f) := by
      apply degreeOf_le_iff.mpr
      intro m hm
      exact (show m 1 ≤ m 0+m 1+m 2 by omega).trans (Finset.le_sup (f:=jetF slots) hm)
    exact slab_mem hx (hv.trans hx) hu (fixed_jet f).1.le (fixed_jet f).2.le
  intro J hj hJ
  have he : w ∈ Last.base J := hj
  rw [← hJ,Last.cylinder_mem] at he
  exact he i
end Iris71.Geo.Echo
end
end

/- IrisEchoAnchor -/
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
variable {J M : Ideal R}
def Stationary (J : Ideal R) := ∀ i : Fin 5, i ≤ 2 → ¬ Nonconstant J i
open Algebra in
theorem fixed_jets {J : Ideal JetRing} (hj : J.IsPrime) (hh : ∀ i, ¬ (∀ t : Ω, MvPolynomial.X i - C t ∉ J)) : dim J = 0 := by
  by_contra! hn
  have hd : 0 < dim J := Nat.pos_of_ne_zero hn
  choose c hc using fun i => not_forall_not.mp (hh i)
  let e := aeval (R:=Ω) c
  let q := Ideal.Quotient.mkₐ Ω J
  have he : (ofId Ω (JetRing ⧸ J)).comp e = q := by
    ext i : 1
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    have hh : q (MvPolynomial.X i-MvPolynomial.C (c i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hc i)
    rw [map_sub,sub_eq_zero] at hh
    exact hh.symm
  have he' (x : JetRing) : e x = 0 ↔ x ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change e x = 0 ↔ q x = 0
    rw [← he,AlgHom.comp_apply]
    exact (map_eq_zero_iff _ (ofId Ω (JetRing ⧸ J)).injective).symm
  let g := Ideal.Quotient.liftₐ J e (fun x hx => (he' x).mpr hx)
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he' _).mp hy)
  have ht := trdeg_le_of_injective g hi
  rw [quotient_dimension hj,show trdeg Ω Ω = 0 from trdeg_eq_zero] at ht
  exact (not_le.mpr hd) (by exact_mod_cast ht)
theorem fixed_cyl (hj : J.IsPrime) (hd : dim J = 1) (hg : pEquation ∈ J)
    (hs : Stationary J) :
    Last.cyl (jetIdeal J) = Last.base J ∧ dim (Last.base J) = 1 := by
  have h₁ : (Last.base J).IsPrime := hj.comap _
  have ht : dim J ≤ dim (Last.base J) := by
    by_contra! he
    exact cylinder_not_graph _ h₁ p7000 ((Last.cylinder_of_dim hj he).symm ▸ hg)
  have h₂ := dim_pullback fourToFive hj
  have he : dim (Last.base J) = 1 := (ht.antisymm h₂).symm.trans hd
  have hz : dim (jetIdeal J) = 0 := by
    apply fixed_jets (hj.comap fromJet)
    intro i hi
    apply hs (xSlot slots i) (by fin_cases i <;> decide)
    intro t ht
    apply hi t
    rw [Ideal.mem_comap,fromJet,map_sub,rename_X,rename_C]
    exact ht
  exact ⟨by rw [← twice];exact Last.cylinder_of_dim h₁ (by rw [twice,hz,he];decide),he⟩
theorem cyl_mono {K L : Ideal Four} (h : K ≤ L) : Last.cyl K ≤ Last.cyl L := by
  intro f hf
  rw [Last.cylinder_mem] at hf ⊢
  exact fun i => h (hf i)
theorem to_anchor (hp : Parent P false) (he : dim (Last.base P) = 2)
    (hj : J.IsPrime) (hl : P ≤ J) (hd : dim J = 1)
    (hg : pEquation ∈ J) (hs : Stationary J) (hv : Nonconstant J 3) :
    let M := Last.cyl (Last.base J)
    M.IsPrime ∧ P ≤ M ∧ M ≤ J ∧ dim M = 2 ∧ ¬ Nonconstant M 0 ∧
    1 ≤ mixed M [S,T] := by
  let M := Last.cyl (Last.base J)
  have h₁ : (Last.base J).IsPrime := hj.comap _
  have hm : M.IsPrime := Last.cylinder_prime h₁
  have hM : dim M = 2 := by rw [show M = _ from rfl,Last.cylinder_dim h₁,(fixed_cyl hj hd hg hs).2]
  have h₀ : M ≤ J := Last.cyl_le _
  refine ⟨hm,?_,h₀,hM,?_,?_⟩
  · have hh : Last.base P ≤ Last.base J := fun _ h => hl h
    exact (Last.cylinder_of_dim hp.prime (by rw [he,hp.size];decide)).ge.trans (cyl_mono hh)
  · obtain ⟨c,hc⟩ := not_forall_not.mp (hs 0 (by decide))
    intro hn
    apply hn c
    have hw : planeB (v 0-MvPolynomial.C c) = 0 := Nat.eq_zero_of_le_zero
      ((degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne (by decide)).le (degreeOf_C ..).le))
    obtain ⟨u,hu⟩ := to_base hw
    rw [← hu] at hc ⊢
    change u ∈ Last.base M
    rw [show M = _ from rfl,Last.cyl_comap]
    exact hc
  have hx : Nonconstant M 3 := fun t h => hv t (h₀ h)
  obtain ⟨L,hL⟩ := proper_cut hm (show pEquation ∉ M from cylinder_not_graph _ h₁ p7000)
    (show dim M = 1+1 from hM)
  have hu := graph_mixed hL hM S_good
  rw [first_square hm hM hx,mul_zero,zero_add] at hu
  exact (lineN_pos hj hd hv).trans ((Geo.list_bound (f:=lineN) (hL.full J hj h₀ hg hd)
    (fun _ h => lineN_nn (hL.has _ h).2.2.2.le)).trans hu)
end Iris71.Geo.Echo
end
end

/- IrisEchoSpotCost -/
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
open scoped Classical
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
def excluded (P : Ideal R) (g : Decoders) (s : K) (Γ : Finset K) :=
  Γ.filter (fun z => ∃ J : Ideal R, J.IsPrime ∧ dim J = 1 ∧ P ≤ J ∧ pEquation ∈ J ∧
    Nonconstant J 3 ∧ Stationary J ∧ atPrime g s J z)
def marked (g : Decoders) (s : K) (Γ : Finset K) (M : Ideal R) :=
  if ¬ Nonconstant M 0 ∧ 1 ≤ mixed M [S,T] then taken g s Γ M else ∅
theorem single_payment (hm : dim M = 2) (pk : Packet g s t h) (ht : Tuning c h) (hΓ : Γ ⊆ t) :
    (marked g s Γ M).card ≤ mixed M [S,T] := by
  rw [marked]
  split
  · rename_i h₀
    exact (constant_value (taken_on g s Γ M) h₀.1 pk ht ((taken_sub g s Γ M).trans hΓ)).trans h₀.2
  rw [card_empty,Nat.cast_zero]
  exact positive2 hm.le S_good T_good
theorem Data.excluded (e : Data P F) (pk : Packet g s t h) (ht : Tuning c h) (hΓ : Γ ⊆ t) :
    ((Echo.excluded P g s Γ).card:ℚ) ≤ (planeX F:ℚ)^2 := by
  obtain ⟨f,hf,hc,hu⟩ := anchor e
  obtain ⟨L,hL⟩ := proper_cut e.host.prime hf (show dim P = 2+1 from e.host.size)
  have hh := hL.globals [S,T] _ (repeat_pair S_good T_good) rfl (slab_good ..) hc
  rw [slab_mixed (repeat_pair S_good T_good) e.host.size.le le_rfl,e.law.total] at hh
  have hm : ((Echo.excluded P g s Γ).card:ℚ) ≤ (L.map (fun M => mixed M [S,T])).sum := by
    rw [←one_mul (((Echo.excluded P g s Γ).card:ℚ))]
    refine list_count (f:=marked g s Γ) ?_ zero_le_one ?_
    · intro z hz
      obtain ⟨hz,J,hj,hd,hl,hg,hs,hv,ha⟩ := mem_filter.mp hz
      obtain ⟨hp,hn,hr,he,h₀,h₁⟩ := to_anchor e.host e.base hj hl hd hg hv hs
      have hw : fromJet f ∈ Last.cyl (Last.base J) := by
        change f ∈ jetIdeal (Last.cyl (Last.base J))
        rw [←twice,Last.cyl_comap,twice]
        exact hu J (hl e.law.mem) (fixed_cyl hj hd hg hv).1
      refine ⟨_,hL.full _ hp hn hw he,?_⟩
      rw [marked,ite_eq_left ⟨h₀,h₁⟩]
      exact mem_filter.mpr ⟨hz,fun _ h => ha _ (hr h)⟩
    intro M hm
    rw [one_mul]
    exact single_payment (hL.has _ hm).2.2.2 pk ht hΓ
  norm_num at hh
  linarith only [hh,hm]
end Iris71.Geo.Echo
end
end

/- IrisEchoVertical -/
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
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem vertical_jet (hj : J.IsPrime) (hd : dim J = 1) (hz : On g s J Γ)
    (h₀ : (Γ.card:ℚ) ≤ 1) (hn : ¬Stationary J) :
    (Γ.card:ℚ) ≤ 7*lineH J := by
  rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (lineH_nn hd.le)
  unfold Stationary at hn
  push Not at hn
  obtain ⟨i,hi',hi⟩ := hn
  have hm : MvPolynomial.X i ∈ frame 1 2 := by
    fin_cases i
    · simpa only [pow_one,pow_zero,mul_one] using!
        (frame_mem (d:=1) (w:=2) (a:=1) (b:=0) (c:=0) (by decide) (by decide))
    · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
        (frame_mem (d:=1) (w:=2) (a:=0) (b:=1) (c:=0) (by decide) (by decide))
    · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
        (frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) (by decide) (by decide))
    · exact (by decide : ¬ (3:Fin 5) ≤ 2) hi' |>.elim
    · exact (by decide : ¬ (4:Fin 5) ≤ 2) hi' |>.elim
  apply le_trans _ (mixed_frame_line (d:=1) (w:=2) hd.le (D:=7) (by norm_num) (by norm_num))
  apply point_cut hj hd.le (frame_good ..) (hi (point g s z i)) _ (point_injective g s) hz
  · intro x hx'
    have he : x = z := Finset.card_le_one.mp (by exact_mod_cast h₀) x hx' z hz'
    simp [he]
  apply sub_mem hm
  rw [show MvPolynomial.C _ = algebraMap Ω R _ from rfl,Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ _ (frame_good 1 2).1
theorem Data.curve (e : Data P F) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : P ⊔ image twist P ≤ J) (he : pEquation ∈ J)
    (hz : On g s J Γ) (pk : Packet g s t h) (ht : Tuning c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * Γ.card ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J := by
  have hh (hx : (Γ.card:ℚ) ≤ 7*lineH J) :
      reciprocal (c.L₂ * degreeG P) * Γ.card ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J := by
    have hu := lineH_nn hd.le
    linarith only [hx,hu,mul_le_mul_of_nonneg_right e.allowed hu,
      mul_le_mul_of_nonneg_right (reciprocal_eighth (c.L₂*degreeG P)) (Nat.cast_nonneg (α:=ℚ) Γ.card)]
  by_cases hs : Nonconstant J 3
  · by_cases hu : Nonconstant J 0
    · exact e.line hj hd hl he hs hu hz pk ht hΓ hw
    apply hh
    rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
    · rw [h,Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (lineH_nn hd.le)
    exact vertical_jet hj hd hz (constant_value hz hu pk ht hΓ)
      (h₀ z hz' J hj hd (sup_le_iff.mp hl).1 he hs (hz z hz'))
  exact hh (vertical hj hd he hs hz)
end Iris71.Geo.Echo
end
end

/- IrisEchoSurface -/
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
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem Data.surface (e : Data P F) (hm : M.IsPrime) (hd : dim M = 2)
    (hl : P ⊔ image twist P ≤ M)
    (hz : On g s M Γ) (pk : Packet g s t h) (ht : Tuning c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * Γ.card ≤
      (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * (Census.p * surfaceH M + surfaceJ M) := by
  have hp := e.proper hm hl hd
  obtain ⟨L,hL⟩ := proper_cut hm hp (show dim M = 1+1 from hd)
  have he (l : List (Ideal R)) :
      (l.map (fun J => (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J)).sum =
        (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * ((l.map (fun J => mixed J [«Y»])).sum/88024) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold lineH
      ring
  apply le_trans (div_sum hL hm hd hp hz (fun z _ => pEquation_zero g s z)
    (reciprocal_nn _) (price:=fun J => (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J) ?_)
  · rw [he]
    apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one e.allowed)
    unfold surfaceH surfaceJ
    rw [←p_eq,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (graph_mixed hL hd jet_good) (by norm_num)
  intro J hj Γ' hsub h'
  obtain ⟨hJ,hj₁,hj₂,hj₃⟩ := hL.has J hj
  exact e.curve hJ hj₃ (hl.trans hj₁) hj₂ h' pk ht (hsub.trans hΓ) hw
    (fun z hz => h₀ z (hsub hz))
end Iris71.Geo.Echo
end
end

/- IrisEchoCross -/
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
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem cross_aux (hj : J.IsPrime) (hd : dim J = 1)
    (m : ℕ) (hu : v 3 ^ m - v 4 ∉ J) (hz : On g s J Γ)
    (he : ∀ z ∈ Γ, aeval (R:=Ω) (point g s z) (v 3 ^ m - v 4) = 0) :
    (Γ.card:ℚ) ≤ m*lineN J+lineR J := by
  have hh := point_cut hj hd.le ((S_good.pow m).mul T_good) hu (graph_member m)
    (point_injective g s) hz he
  have hl : ProperList (K:=Ω) (L:=R) [] := by simp [ProperList]
  rw [mixed_mul hl hd.le (S_good.pow m) T_good,mixed_pow hl hd.le S_good] at hh
  exact hh
theorem opposite_nn (hd : dim J = 1) : 0 ≤ lineR J :=
  mixed_nonneg (proper1 T_good) hd.le
theorem cross (hj : J.IsPrime) (hd : dim J = 1) (h₀ : lineR J < Census.p)
    (hz : On g s J Γ) :
    (Γ.card:ℚ) ≤ Census.p*lineN J+lineR J + 7*lineH J := by
  have hn := lineN_nn hd.le
  have hr := opposite_nn hd
  have hh := lineH_nn hd.le
  by_cases he : pEquation ∈ J
  · have hs : ¬Nonconstant J 3 := by
      intro hs
      have h := (graph_cost hj hd hs he).1
      rw [h] at h₀
      linarith only [h₀,mul_le_mul_of_nonneg_left (lineN_pos hj hd hs)
        (show 0 ≤ Census.p by norm_num [Census.p])]
    exact (vertical hj hd he hs hz).trans (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg (by norm_num [Census.p]) hn) hr))
  have h := cross_aux hj hd p7000 he hz (fun z _ => pEquation_zero g s z)
  rw [p_eq] at h
  exact h.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hh))
end Iris71.Geo.Echo
end
end

/- IrisEchoTally -/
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
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
open Finset
theorem cross_total {C : Finset (Ideal R)}
    (has : ∀ J ∈ C, J.IsPrime ∧ P ≤ J ∧ image twist P ≤ J ∧ dim J = 1)
    (hN : (∑ J ∈ C, lineN J) ≤ degreeG P * degreeJ P / Link.c θ)
    (hR : (∑ J ∈ C, lineR J) ≤ degreeG P * degreeJ P / Link.c θ)
    (hY : (∑ J ∈ C, mixed J [«Y»]) ≤ 88024*degreeJ P*degreeJ P / Link.c θ)
    (hg : degreeG P ≤ 413) (hj : degreeJ P ≤ 247000) (hr : 0 ≤ degreeJ P)
    (g : Decoders) (s : K) (Γ : Finset K) :
    (∑ J ∈ C, ((taken g s Γ J).card:ℚ)) ≤
      (Census.p+1)*degreeG P * degreeJ P / Link.c θ + 7*degreeJ P^2 / Link.c θ := by
  have h₀ : degreeG P * degreeJ P / Link.c θ < Census.p := by
    have hu := mul_le_mul hg hj hr (by norm_num : (0:ℚ) ≤ 413)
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
theorem Data.sheet_total {U : Finset (Ideal R)} (e : Data P F)
    (b : Ledger P (image twist P) a U)
    (pk : Packet g s t h) (ht : Tuning c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * (∑ M ∈ U, ((taken g s Γ M).card:ℚ)) ≤
      (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a / Plane.a θ := by
  rw [mul_sum]
  have h (M : Ideal R) (hm : M ∈ U) :
      reciprocal (c.L₂ * degreeG P) * (taken g s Γ M).card ≤
        (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * (Census.p * surfaceH M + surfaceJ M) := by
    obtain ⟨hM,h₁,h₂⟩ := b.has M hm
    exact e.surface hM h₂ h₁ (taken_on g s Γ M) pk ht ((taken_sub ..).trans hΓ) hw
      (fun z hz => h₀ z (taken_sub _ _ _ _ hz))
  apply (sum_le_sum h).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum]
  have h' := add_le_add (mul_le_mul_of_nonneg_left b.left
    (show 0 ≤ Census.p by norm_num [Census.p])) b.right
  apply (mul_le_mul_of_nonneg_left h' (zero_le_one.trans e.allowed)).trans
  exact le_of_eq (by ring)
end Iris71.Geo.Echo
end
end

/- IrisEchoIncidence -/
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
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
open Finset
open scoped Classical
theorem Data.incidence (e : Data P F) (hi : degreeI P = 0)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a)
    (hg : degreeG P ≤ 413) (hj : degreeJ P ≤ 247000) (hr : 0 ≤ degreeJ P)
    (hz : On g s P Γ) (pk : Packet g s t h) (ht : Tuning c h) (hΓ : Γ ⊆ t)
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
  have hd := cross_total hC hN hR hY hg hj hr g s Γ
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
theorem Data.charge (e : Data P F) (hi : degreeI P = 0)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a)
    (hg : degreeG P ≤ 413) (hj : degreeJ P ≤ 247000) (hr : 0 ≤ degreeJ P)
    (hz : On g s P Γ) (pk : Packet g s t h) (ht : Tuning c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ) :
    reciprocal (c.L₂ * degreeG P) * ((Γ.card:ℚ) - (planeX F:ℚ)^2 -
      ((Census.p+1)*degreeG P * degreeJ P / Link.c θ + 7*degreeJ P^2 / Link.c θ)) ≤
      (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a / Plane.a θ := by
  let Λ := Echo.excluded P g s Γ
  have hs : Γ \ Λ ⊆ Γ := sdiff_subset
  apply le_trans _ (e.incidence hi j hg hj hr (fun z hx => hz z (hs hx)) pk ht (hs.trans hΓ) hw ?_)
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
end

/- IrisEchoDues -/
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
open Module Submodule
structure Dues (c : Phase) (z : Entry) (u v r : ℚ) : Prop where
  rate : r ≤ z.G
  static : 0 ≤ v
  order : 0 ≤ u
  product : z.R = u*v
  cubic : z.N*Census.scale ≤ staticCoefficient*v^3
  trimmed : v < 11 → z.N ≤ 16/10000*v^3
  incidence : reciprocal (c.L₂*z.G) *
    (z.N*Census.scale - (Census.p+1)*z.G*z.R/Link.c θ) ≤ (Census.p+1)*z.G*r*u/Plane.a θ
theorem Dues.bill {r : ℚ} {c : Phase} {z : Entry} {u v : ℚ} (q : Dues c z u v r)
    (hc : Charged c z) : DormantBill c z := by
  let L := (Census.p+1)*z.G*z.R/Link.c θ
  let M := max 0 (z.N*Census.scale - L)
  have hm : 0 ≤ M := le_max_left _ _
  have hr := hc.R_nn
  have hg := hc.degree
  have hh := Census.p_pos
  have ha := Link.c_pos Dual.slope
  have h₀ : 0 ≤ L := by unfold L; positivity
  have hv := q.static
  have hu := q.order
  have hc' : 0 ≤ staticCoefficient := by norm_num [staticCoefficient,V]
  have h₁ : M ≤ staticCoefficient*v^3 := max_le (by positivity)
    ((sub_le_self _ h₀).trans q.cubic)
  have h₂ : M*reciprocal (c.L₂*z.G) ≤ (Census.p+1)*z.G^2*u/Plane.a θ := by
    have hp := Dual.slope.ap
    rw [mul_comm]
    rcases le_total (z.N*Census.scale-L) 0 with he|he
    · rw [show M = 0 from max_eq_left he,mul_zero]
      positivity
    rw [show M = _ from max_eq_right he]
    apply q.incidence.trans
    rw [sq,←mul_assoc (Census.p+1)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q.rate (by positivity)) hu) hp.le
  refine ⟨M,hm,?_,?_⟩
  · rw [show (Census.p+1)*z.R*z.G/Link.c θ = L from by unfold L;ring]
    exact (sub_le_iff_le_add'.mp (le_max_right _ _))
  have h₃ := mul_le_mul h₁
    (pow_le_pow_left₀ (mul_nonneg hm (reciprocal_nn _)) h₂ 3)
    (pow_nonneg (mul_nonneg hm (reciprocal_nn _)) 3) (by positivity)
  rw [q.product]
  convert h₃ using 1 <;> ring
end Iris71.Geo.Echo
end
end

/- IrisEchoPolynomial -/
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
def cap (t v : ℚ) := (65/10000)*t*v+(264/10000)*t
theorem cap_pos {t : ℚ} (ht : 0 < t) (v : ℚ) (hv : 0 ≤ v) : 0 < cap t v := by
  unfold cap
  positivity
theorem cap_mono {t t' v : ℚ} (hv : 0 ≤ v) (ht : 0 ≤ t) (h : t ≤ t') :
    cap t v ≤ cap t' v := by
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hv)
    (mul_le_mul_of_nonneg_left h (by norm_num))
def Balance (l t : ℚ) := ∀ v : ℚ, 0 ≤ v →
  16/10000*v^3*(cap t v - 303/10000*v) ≤ 303/10000*l/2*cap t v
theorem balance_small : Balance (1) (5/2) := by
  intro v hv
  unfold cap
  apply sub_nonneg.mp
  rw [show 303/10000*(1:ℚ)/2*(65/10000*(5/2)*v+264/10000*(5/2)) -
      16/10000*v^3*(65/10000*(5/2)*v+264/10000*(5/2)-303/10000*v) =
      (v-327/100)^2*(281/12500000*v^2+25887/625000000*v+3813147/125000000000)+
      17499921/6250000000000*v+842139004437/1250000000000000 by ring]
  positivity
theorem balance_big : Balance (5/2) (3) := by
  intro v hv
  unfold cap
  apply sub_nonneg.mp
  rw [show 303/10000*(5/2:ℚ)/2*(65/10000*(3)*v+264/10000*(3)) -
      16/10000*v^3*(65/10000*(3)*v+264/10000*(3)-303/10000*v) =
      (v-509/100)^2*(27/1562500*v^2+3843/78125000*v+829161/15625000000)+
      27172953/6250000000000*v+253883263959/156250000000000 by ring]
  positivity
theorem Balance.tally {l t v N h G : ℚ} (b : Balance l t)
    (hl : 0 < l) (hl' : l ≤ G) (ht : G ≤ t)
    (hv : 0 ≤ v) (hn : 0 ≤ N) (hh : 0 ≤ h)
    (hc : N ≤ 16/10000*v^3) (hu : N*v ≤ cap G v*h) :
    N ≤ 303/10000 * (h+G/2) := by
  have h₁ := hu.trans (mul_le_mul_of_nonneg_right (cap_mono hv (hl.le.trans hl') ht) hh)
  have h₂ := cap_pos (hl.trans_le (hl'.trans ht)) v hv
  by_contra! h₃
  have h₄ : 303/10000*l/2*cap t v < N*(cap t v-303/10000*v) := by
    linarith only [h₁,mul_lt_mul_of_pos_right h₃ h₂,mul_le_mul_of_nonneg_right hl' h₂.le]
  have h₅ : 0 ≤ cap t v-303/10000*v := by
    by_contra! h₆
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn h₆.le))
      ((show 0 < 303/10000*l/2*cap t v by positivity).trans h₄)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hc h₅).trans (b v hv))) h₄
end Iris71.Geo.Echo
end
end

/- IrisEchoSmall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {c : Phase} {z : Entry} {u v : ℚ}
variable {r : ℚ}
theorem Dues.compressed (b : Dues c z u v r) (hc : Charged c z) (hl : c.L₂ ≤ 276546)
    (hg : z.G ≤ 3) (hr : r ≤ 232/100) : z.N * v ≤ cap z.G v * (z.J-z.G/2) := by
  have h₁ : reciprocal (c.L₂*z.G) = 10/89 := by
    apply le_antisymm (min_le_left _ _)
    apply le_trans _ (reciprocal_anti (mul_le_mul
      (show (c.L₂:ℚ) ≤ 276546 by exact_mod_cast hl) hg hc.degree (by norm_num)))
    norm_num [reciprocal,min_def,max_def]
  have h₂ := mul_le_mul_of_nonneg_right b.incidence b.static
  rw [div_mul_eq_mul_div,mul_assoc _ u v,←b.product,h₁] at h₂
  let h := z.J-z.G/2
  have h₃ : 0 ≤ h := sub_nonneg.mpr hc.reverseHalf
  have h₄ : z.R = 4*Dual.A*h := rfl
  rw [h₄] at h₂
  change z.N*v ≤ cap z.G v*h
  norm_num [Census.scale,Census.p,Dual.A,θ,Link.c,Plane.a,cap] at h₂ ⊢
  linarith only [h₂,mul_nonneg hc.degree h₃,
    mul_le_mul_of_nonneg_right hr (mul_nonneg hc.degree h₃),
    mul_nonneg (mul_nonneg hc.degree b.static) h₃]
theorem Dues.low (b : Dues c z u v r) (hc : Charged c z) (hl : c.L₂ ≤ 276546)
    (h₁ : 1 ≤ z.G) (hg : z.G ≤ 3) (hr : r ≤ 232/100) : z.N ≤ val 3030000*z.J := by
  have hn := b.compressed hc hl hg hr
  have h₂ := sub_nonneg.mpr hc.reverseHalf
  by_cases hv : 11 ≤ v
  · have hcap : cap 3 v ≤ 303/10000*v := by
      unfold cap
      linarith only [hv]
    have ht := (cap_mono b.static hc.degree hg).trans hcap
    have hu := hn.trans (mul_le_mul_of_nonneg_right ht h₂)
    have hv' : 0 < v := by linarith only [hv]
    apply le_of_mul_le_mul_right _ hv'
    norm_num [val,unit,Certificate.rat]
    linarith only [hu,mul_nonneg hc.degree b.static]
  have h₃ := b.trimmed (lt_of_not_ge hv)
  rw [show val 3030000 = 303/10000 by norm_num [val,unit,Certificate.rat],
    show z.J = z.J-z.G/2+z.G/2 by ring]
  rcases le_total z.G (5/2) with h|h
  · exact balance_small.tally (by norm_num) h₁ h b.static hc.samples h₂ h₃ hn
  exact balance_big.tally (by norm_num) h hg b.static hc.samples h₂ h₃ hn
end Iris71.Geo.Echo
end
end

/- IrisEchoInvoice -/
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
theorem Host.echo_fees (q : Host c E P false z g s t Γ h I D sh cv)
    (p : PlaneLaw P F d) :
    (planeX F:ℚ)^2 + 7*z.R^2 / Link.c θ ≤ debit z := by
  have hx := (Ruling.plane_caps q.parent.size p).1
  rw [q.linkedG] at hx
  apply le_trans _ (debit_drowsy q.charged)
  apply add_le_add
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  norm_num [Link.c,θ]
  linarith only [sq_nonneg z.R]
theorem Host.echo_dues (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (e : Echo.Data P F) (b : InGraph P F H) (hg : z.G ≤ 413)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ) : ∃ u v, Dues c z u v (Plane.fee θ (planeX F) (planeY F)) := by
  have hr := q.drowsy_height e.plane e.law e.first
  have hi := q.drowsy_free e.law e.first e.second
  have hj : degreeJ P ≤ 247000 := by
    rw [q.linkedJ]
    norm_num [Dual.A]
    linarith only [q.grades.J,q.charged.degree]
  obtain ⟨f,i,j,A,k,he⟩ := graph_jet_exists e.host b.graph
  have hs : 0 ≤ staticFee slots (fromJet f) := area_pos ..
  have h₁ : 1 ≤ j := by
    by_contra! h'
    rw [k.degreeJ_eq,show j = 0 by omega,Nat.cast_zero,zero_mul] at hr
    exact lt_irrefl _ hr
  have h₂ : staticFee slots (fromJet f) ≤ 247000 := by
    rw [k.degreeJ_eq] at hj
    exact (le_mul_of_one_le_left hs (show 1 ≤ (j:ℚ) by exact_mod_cast h₁)).trans hj
  have hl : degreeJ P = z.R := q.linkedJ
  refine ⟨j,_,e.price.trans q.linkedG.le,hs,Nat.cast_nonneg _,hl.symm.trans k.degreeJ_eq,?_,?_,?_⟩
  · exact q.number.trans (large_static e.host k he (last_second k e.law e.first) h₂
      q.packet q.tuning.high q.sample q.labels)
  · intro hsmall
    obtain ⟨D,hD,rfl,hw'⟩ := static_choice (a:=83868) q.packet (.inr ⟨q.tuning.high,rfl⟩)
    have h₀ := static_jet hD q.sample hw' hsmall k.prime q.packet q.tuning
      (fun z hz => q.labels z hz _ k.mem)
    have hb : trimRate 83868 ≤ 16/10000 * Census.scale := by
      norm_num [trimRate,V,Census.scale]
    have h₁ := (q.number.trans h₀).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hs 3))
    apply le_of_mul_le_mul_right _ Census.scale_pos
    rw [mul_right_comm (16/10000:ℚ)]
    exact h₁
  have h := e.charge hi k (q.linkedG.le.trans hg) hj hr.le q.labels q.packet q.tuning q.sample hw
  rw [q.linkedG,hl] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
  linarith only [hd,q.echo_fees e.law]
end Iris71.Geo
end
end
end Twice
