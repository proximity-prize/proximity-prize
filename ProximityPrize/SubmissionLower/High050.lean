-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.High049

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPinLift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {g : Decoders} {s : K} {c : Dual.Phase}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
theorem constants_aux (p : ℕ) [CharP BaseField p] [ExpChar BaseField p] (bad : Finset Ω) :
    ∃ u : BaseField, dX u = 0 ∧ j u ∉ bad := by
  let : Infinite BaseField := Infinite.of_injective (algebraMap (Polynomial L) BaseField)
    (IsFractionRing.injective _ _)
  let f : BaseField → Ω := fun b => j (b^p)
  have hi : Function.Injective f := (j).injective.comp (frobenius_inj BaseField p)
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (bad.preimage f hi.injOn)
  exact ⟨b^p,by rw [dX_pow,CharP.cast_eq_zero BaseField p,zero_mul,zero_mul],
    fun h => hb (mem_preimage.mpr h)⟩
theorem constants (bad : Finset Ω) :
    ∃ u : BaseField, dX u = 0 ∧ j u ∉ bad := constants_aux p7000 bad
private theorem lifted_generic (g : Decoders) (s z : K) (u : BaseField) (b : Ω) (n : ℕ) :
    let y : Fin 5 → Ω := fun i => j (coords (liftPoly (g z)) (algebraMap K L (z-s)) n i)
    lifted g s z u b = ![y 0,y 1,y 2,j u,b] := rfl
theorem lifted_point (g : Decoders) (s z : K) (u : BaseField) (b : Ω) :
    lifted g s z u b = ![point g s z 0,point g s z 1,point g s z 2,j u,b] :=
    lifted_generic g s z u b p7000
theorem pin_above (hp : Parent P false) (q : PlaneLaw P F i)
    (hx : planeX F < p7000) (hb : 1 ≤ planeB F) (hg : Geo.Packet g s t h)
    (ht : Tuning c h) (hs : Γ ⊆ t) (hz : On g s P Γ) (bad : Finset Ω) :
    ∃ u : BaseField, dX u = 0 ∧ j u ∉ bad ∧ ∃ Λ : Finset K, Λ ⊆ Γ ∧
      Γ.card ≤ Λ.card + 546000*(planeX F)^2 ∧
      ∀ z ∈ Λ, ∃ b : Ω, lifted g s z u b ∈ zeroLocus Ω P := by
  let ok : K → Prop := fun z => aeval (point g s z) (fromJet (topS F)) ≠ 0
  let Λ := Γ.filter ok
  let holes := Λ.biUnion fun z => (topPoly F (point g s z)).roots.toFinset
  obtain ⟨u,hu,ha⟩ := constants (bad ∪ holes)
  refine ⟨u,hu,fun h => ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
  · obtain ⟨hn,hw,hx'⟩ := topS_clean q
    have hc := static_plane_count hg ht
      (show Γ.filter (fun z => ¬ok z) ⊆ t from (filter_subset ..).trans hs)
      hn hw (fixed_jet _) (hx'.trans_lt hx) (fun z h => not_ne_iff.mp (mem_filter.mp h).2)
    have hl : (Γ.filter fun z => ¬ok z).card ≤ 546000*(planeX F)^2 := by
      exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx') _) (by norm_num))
    exact (card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
  intro z h
  obtain ⟨h',hm⟩ := mem_filter.mp h
  simp only [lifted_point]
  refine q.free_choice hp hb (hz z h') ?_
  intro he
  have ht' := (Polynomial.mem_roots (topPoly_ne (F:=F) (ξ:=point g s z) hm)).mpr he
  exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
end Iris71.Geo.Pin
end
end

/- IrisPinCurve -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
theorem pair_match (hx : Agrees x g s Γ) {z : K} (hz : z ∈ Γ) (f : PairRing) :
    aeval (point g s z) (fromPair f) = aeval (x z) (fromPair f) := by
  have he : x z ∘ pairVar = point g s z ∘ pairVar := by
    ext i
    fin_cases i
    · exact congrFun (hx z hz) 0
    exact congrFun (hx z hz) 1
  rw [fromPair,aeval_rename,aeval_rename,he]
theorem one_price (hp : P.IsPrime) (hd : dim P = 1) (hD : Good D) (ha : Ample D) :
    1 ≤ mixed P [D] := by
  have hh : 0 < deg P D := deg_positive hp.ne_top hD ha
  rw [deg,hd,List.replicate_succ,List.replicate_zero,mixed] at hh
  have hcast : (0:ℤ) < symbol P [D] := by exact_mod_cast hh
  unfold mixed
  exact_mod_cast (show (1:ℤ) ≤ symbol P [D] by omega)
theorem curve_bound (hp : P.IsPrime) (hd : dim P = 1) (hD : Good D) (ha : Ample D)
    (hg : Geo.Packet g s t h) (ht : Tuning c h) (hs : Γ ⊆ t)
    (hx : Agrees x g s Γ) (hz : ∀ z ∈ Γ, x z ∈ zeroLocus Ω P)
    (hm : mixed P [B₁] ≤ M) (hM : M < p7000) :
    (Γ.card:ℚ) ≤ (546000*M)*mixed P [B₁] + mixed P [D] := by
  have h₀ := one_price hp hd hD ha
  have h₁ := mixed_nonneg (proper1 (frame_good 1 1)) hd.le
  by_cases hu : Nonconstant P 0
  · obtain ⟨f,hf,he,hl⟩ := pair_equation hp hd (Or.inl hu)
    have h₂ : planeX (fromPair f) < p7000 := Nat.cast_lt (α:=ℚ) |>.mp (hl.trans_lt (hm.trans_lt hM))
    have hh := static_plane_count hg ht hs hf (pair_excludes f 2 le_rfl)
      ⟨pair_excludes f 3 (by decide),pair_excludes f 4 (by decide)⟩ h₂ (fun z h => by
        rw [pair_match hx h];exact hz z h _ he)
    apply hh.trans
    rw [mul_assoc 546000 M,sq]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (mul_le_mul (hl.trans hm) hl (Nat.cast_nonneg _) (h₁.trans hm)) (by norm_num))
      ((by norm_num : (0:ℚ) ≤ 1).trans h₀)
  obtain ⟨a,hv⟩ := not_forall_not.mp hu
  have he (z) (h : z ∈ Γ) : point g s z 0 = a := by
    have hh := hz z h _ hv
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] at hh
    exact (show x z 0 = point g s z 0 from congrFun (hx z h) 0).symm.trans hh
  obtain ⟨r,B,V,Y₀,b,q,_⟩ := hg
  have hc : Γ.card ≤ 1 := Finset.card_le_one.mpr fun z h y hy =>
    q.inj (hs h) (hs hy) (embed_injective ((he z h).trans (he y hy).symm))
  exact (show (Γ.card:ℚ) ≤ 1 by exact_mod_cast hc).trans
    (le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by norm_num) (h₁.trans hm)) h₁) h₀)
end Iris71.Geo.Pin
end
end

/- IrisPinCuts -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
theorem exceptional (hp : Parent P false) (hF : F ∉ P) (hL : Divisor P F 2 L)
    (hA : Good A) (hf : F ∈ A) (hD : Good D) (ha : Ample D) (hM : M < p7000)
    (hm : mixed P [A,S,B₁] ≤ M)
    (hk : ∀ J ∈ L, J.IsPrime → MvPolynomial.X 3-C u ∉ J)
    (hg : Geo.Packet g s t h) (ht : Tuning c h) (hs : Γ ⊆ t)
    (hx : Agrees x g s Γ) (hz : ∀ z ∈ Γ, x z ∈ zeroLocus Ω P)
    (hu : ∀ z ∈ Γ, x z 3 = u) (he : ∀ z ∈ Γ, aeval (x z) F = 0) :
    (Γ.card:ℚ) ≤ 546000*M^2 + mixed P [A,S,D] := by
  have hl := (proper1 (frame_good 1 1)).cons S_good
  have hr := (proper1 hD).cons S_good
  have hn := (mixed_nonneg (hl.cons hA) hp.size.le).trans hm
  have hb : 0 ≤ 546000 * M := mul_nonneg (by norm_num) hn
  refine le_trans ?_ (add_le_add (show 546000*M*mixed P [A,S,B₁] ≤ 546000*M^2 by
    rw [sq,←mul_assoc];exact mul_le_mul_of_nonneg_left hm hb) (le_refl _))
  apply slice_list hp.prime hp.size hF hL hA hf hl rfl hr rfl hb hm hz he
  intro J hj hJ hd hm' Λ hs' hz'
  obtain ⟨K',hk'⟩ := proper_cut (n:=1) hJ (hk J hj hJ) hd
  have hv (z) (h : z ∈ Λ) : aeval (x z) (MvPolynomial.X 3-C u) = 0 := by
    rw [map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply,hu z (hs' h),sub_self]
  apply slice_list hJ hd (hk J hj hJ) hk' S_good (slicing_mem u)
    (proper1 (frame_good 1 1)) rfl (proper1 hD) rfl hb hm' hz' hv
  intro W _ hw hd' hh Λ' hΛ' he'
  exact curve_bound hw hd' hD ha hg ht (hΛ'.trans (hs'.trans hs))
    (fun _ h => hx _ (hs' (hΛ' h))) he' hh hM
end Iris71.Geo.Pin
end
end

/- IrisPinWeights -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
variable {d : ℕ} {H : Raw}
def testBox (F : R) := slab (planeX F) (planeY F) (planeA F) (planeB F)
def screen (F : R) := tile slots (planeX F) (planeY F) (pins F) 2
theorem test_good (F : R) : Good (testBox F) := slab_good ..
theorem screen_good (F : R) : Good (screen F) := box_good ..
theorem screen_ample (q : PlaneLaw P F d) (hy : 1 ≤ planeY F) (hb : 1 ≤ planeB F) :
    Ample (screen F) := by
  have hx := hy.trans q.xy
  have hh : ∀ i, 0 < 2 * pins F i := by
    intro i
    fin_cases i
    · change 0 < 2 * (planeA F+1)
      omega
    change 0 < 2 * planeB F
    omega
  exact ample_coords (box_one slots) (box_X slots hh (by omega) (by omega))
theorem test_le (q : PlaneLaw P F d) : testBox F ≤ screen F := by
  have he := slab_budget q.xy (le_refl _) (planeA F) (planeB F)
  apply he.trans
  rw [screen,tile_box,budget,←mul_assoc]
  apply mul_le_mul' _ _
  · apply mul_le_mul' (frame_order (by omega) (by omega))
    exact pow_le_pow_right' (Submodule.one_le.mpr S_good.1) (show planeA F ≤ 2*pins F 0 by change _ ≤ 2*(planeA F+1);omega)
  exact pow_le_pow_right' (Submodule.one_le.mpr T_good.1) (show planeB F ≤ 2*pins F 1 by change _ ≤ 2*planeB F;omega)
theorem test_weight (hp : Parent P false) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (hd : d = 1) :
    mixed P [testBox F,S,B₁] = 2*planeX F*(planeB F:ℚ) := by
  have hh : mixed P [S,B₁,S] = 0 := pair_seed hp (frame_good ..)
  have hu : mixed P [testBox F,S,B₁] = mixed P [testBox F,B₁,S] :=
    (rotate3 hp.size.le (test_good F) S_good (frame_good ..)).trans
      (three_swap hp.size S_good (frame_good ..) (test_good F) |>.trans
        (rotate3 hp.size.le (test_good F) (frame_good ..) S_good).symm)
  rw [hu,testBox,slab_mixed ((proper1 S_good).cons (frame_good 1 1)) hp.size.le q.xy,
    (plane_widths hp.prime hp.size hv).1,q.first,hh,
    rotate3 hp.size.le T_good (frame_good 1 1) S_good,q.total,hd,Nat.cast_one]
  ring
end Iris71.Geo.Pin
end
end

/- IrisPinPartial -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
variable {d : ℕ} {H : Raw}
theorem test_partial (q : PlaneLaw P F d) (l : Lift F H) (i : Fin 5) :
    includeRaw (pderiv i H) ∈ testBox F := by
  refine Fits.occurs ?_
  intro m hm
  have hu := l.fits q.free _ (support_partial hm)
  simp only [Finsupp.add_apply] at hu
  omega
theorem test_slope (q : PlaneLaw P F d) (l : Lift F H) :
    includeRaw (Flow.slope H) ∈ testBox F := by
  rw [Flow.slope,two_mul,map_add]
  exact (testBox F).add_mem (test_partial q l 1) (test_partial q l 1)
theorem pure_last (q : PlaneLaw P F d) (v : InGraph P F H)
    (hb : 0 < planeB F) (hl : planeB F < p7000) : includeRaw (pderiv 4 H) ∉ P := by
  obtain ⟨a,ha,he⟩ := v.lift.proportional v.proportional
  have h₁ : degreeOf 4 (includeRaw H) = planeB F := by
    rw [he,degreeOf_mul_eq (by simpa using ha) q.prime.ne_zero,degreeOf_C,zero_add];rfl
  have h₀ : pderiv 4 (includeRaw H) ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw [h₁];exact nat_ne hb hl)
  have hw : degreeOf 2 (pderiv 4 (includeRaw H)) = 0 :=
    Nat.eq_zero_of_le_zero ((deriv_degree _ _ _).trans ((raw_var 2 H).trans v.graph.free).le)
  rw [show includeRaw (pderiv 4 H) = pderiv 4 (includeRaw H) by rw [includeRaw,pderiv_map]]
  intro h
  have ht := (var_dvd 4 ((q.test _ hw).mp h) h₀).trans (degreeOf_pderiv_le_sub_one _ _)
  rw [h₁] at ht
  exact (Nat.sub_lt hb (by decide : 0 < 1)).not_ge ht
theorem graph_one (hp : Parent P false) (q : PlaneLaw P F d)
    (v : InGraph P F H) (hy : 0 < planeY F) : d = 1 :=
  q.degree_one hp.prime hp.size ((v.lift.fits q.free).polar q.xy hy) v.graph.law v.graph.live
end Iris71.Geo.Pin
end
end

/- IrisPinRates -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
variable {d : ℕ} {H : Raw}
variable {r : BaseField} {b : K → Ω} {Q : R}
local notation "j" => algebraMap BaseField Ω
theorem agrees (g : Decoders) (s : K) (r : BaseField) (b : K → Ω) (Γ : Finset K) :
    Agrees (fun z => lifted g s z r (b z)) g s Γ := by
  intro z hz
  simp only [lifted_point]
  ext i;fin_cases i <;> rfl
theorem main_rate (hp : Parent P false) (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : 0 < planeY F) (hb : 0 < planeB F) (hr : dX r = 0)
    (hg : Geo.Packet g s t h) (ht : Tuning c h) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, lifted g s z r (b z) ∈ zeroLocus Ω P)
    (h₀ : ∀ z ∈ Γ, read (lifted g s z r (b z)) (pderiv 4 H) ≠ 0)
    (h₁ : ∀ z ∈ Γ, read (lifted g s z r (b z)) (Flow.slope H) ≠ 0) :
    (Γ.card:ℚ) ≤ 65305^2*mixed P [S,screen F,screen F] := by
  have ha (i : Fin 2) : 0 < pins F i := by
    fin_cases i
    · exact Nat.succ_pos _
    exact hb
  apply slice_main hp (screen_good F) (c:=j r) (fun _ _ => rfl) hz
  intro J hJ hd
  exact (graph_speed q v.lift hy).mass (fun i => .inl (ha i)) hJ hd hg ht.high hs
    ((agrees g s r b Γ).inj hg hs) (fun z h i hi => lift_sample v.graph hr (hz z h) (h₀ z h) hi) h₁
theorem exception_rate (hp : Parent P false) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H) (hy : 0 < planeY F) (hb : 0 < planeB F)
    (hM : 2*planeX F*(planeB F:ℚ) < p7000)
    (hQ : Q ∉ P) (hL : Divisor P Q 2 L) (hf : Q ∈ testBox F)
    (hk : ∀ J ∈ L, J.IsPrime → MvPolynomial.X 3-C (j r) ∉ J)
    (hg : Geo.Packet g s t h) (ht : Tuning c h) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, lifted g s z r (b z) ∈ zeroLocus Ω P)
    (he : ∀ z ∈ Γ, aeval (lifted g s z r (b z)) Q = 0) :
    (Γ.card:ℚ) ≤ 546000*(2*planeX F*(planeB F:ℚ))^2 + mixed P [S,screen F,screen F] := by
  have hD := screen_good F
  apply (exceptional hp hQ hL (test_good F) hf hD (screen_ample q hy hb) hM
    (test_weight hp hv q (graph_one hp q v hy)).le hk hg ht hs (agrees g s r b Γ) hz
    (fun _ _ => rfl) he).trans
  rw [three_swap hp.size S_good hD hD]
  exact add_le_add le_rfl (mixed_mono ((proper1 hD).cons S_good) hp.size.le (test_good F) hD (test_le q))
end Iris71.Geo.Pin
end
end

/- IrisPinPartition -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
variable {d : ℕ} {H : Raw}
variable {r : BaseField} {b : K → Ω} {Q : R}
local notation "j" => algebraMap BaseField Ω
def pinPrice (F : R) (P : Ideal R) :=
  (65305^2+2)*mixed P [S,screen F,screen F] + 2*546000*(2*planeX F*(planeB F:ℚ))^2
theorem slice_price (hp : Parent P false) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H) (hy : 0 < planeY F) (hb : 0 < planeB F)
    (hM : 2*planeX F*(planeB F:ℚ) < p7000)
    (hg : Geo.Packet g s t h) (ht : Tuning c h) (hs : Γ ⊆ t) (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ pinPrice F P + 546000*(planeX F:ℚ)^2 := by
  have hx := hy.trans_le q.xy
  have h' : 2*planeX F*planeB F < p7000 := by exact_mod_cast hM
  have hl := (Nat.le_mul_of_pos_left (planeB F) (show 0 < 2*planeX F by omega)).trans_lt h'
  have hl' := (Nat.le_mul_of_pos_right _ hb).trans_lt h'
  have hQ := pure_last q v hb hl
  obtain ⟨L₁,hL₁⟩ := proper_cut (n:=2) hp.prime hQ hp.size
  obtain ⟨L₂,hL₂⟩ := proper_cut (n:=2) hp.prime v.graph.live hp.size
  obtain ⟨bad,hbad⟩ := choose_slice (L₁++L₂)
  obtain ⟨u,hu,hu',Λ,hl₀,hc,hζ⟩ := pin_above hp q (by omega) hb hg ht hs hz bad
  choose! b hb' using hζ
  let p z := read (lifted g s z u (b z)) (pderiv 4 H) = 0
  let e z := read (lifted g s z u (b z)) (Flow.slope H) = 0
  let Λ' := Λ.filter fun z => ¬p z
  let E₁ := Λ.filter p
  let E₂ := Λ'.filter e
  let U := Λ'.filter fun z => ¬e z
  have ha : E₁ ⊆ Λ := filter_subset _ _
  have hk : Λ' ⊆ Λ := filter_subset _ _
  have ha' : E₂ ⊆ Λ' := filter_subset _ _
  have he : U ⊆ Λ' := filter_subset _ _
  have hs' := hl₀.trans hs
  have hh₁ := exception_rate hp hv q v hy hb hM hQ hL₁ (test_partial q v.lift 4)
    (fun J hj => hbad (j u) hu' J (List.mem_append_left L₂ hj))
    hg ht (ha.trans hs') (b:=b) (fun z h => hb' z (ha h)) (by
      intro z h;rw [aeval_eq_eval];exact (mem_filter.mp h).2)
  have hh₂ := exception_rate hp hv q v hy hb hM v.graph.live hL₂ (test_slope q v.lift)
    (fun J hj => hbad (j u) hu' J (List.mem_append_right L₁ hj))
    hg ht (ha'.trans (hk.trans hs')) (b:=b) (fun z h => hb' z (hk (ha' h))) (by
      intro z h;rw [aeval_eq_eval];exact (mem_filter.mp h).2)
  have hm := main_rate hp q v hy hb hu hg ht (he.trans (hk.trans hs')) (b:=b)
    (fun z h => hb' z (hk (he h))) (fun _ h => (mem_filter.mp (he h)).2) (fun _ h => (mem_filter.mp h).2)
  have h₁ : (Λ.card:ℚ) = E₁.card + (Λ'.card:ℚ) := by
    exact_mod_cast (card_filter_add_card_filter_not p).symm
  have h₂ : (Λ'.card:ℚ) = E₂.card + (U.card:ℚ) := by
    exact_mod_cast (card_filter_add_card_filter_not e).symm
  have h₃ : (Γ.card:ℚ) ≤ Λ.card + 546000*(planeX F:ℚ)^2 := by exact_mod_cast hc
  unfold pinPrice
  linarith only [h₁,h₂,h₃,hh₁,hh₂,hm]
end Iris71.Geo.Pin
end
end

/- IrisPinClear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem Host.small_front (q : Host c E P axis z g s t Γ h I D sh cv)
    (hu : z.N ≤ val 3420000*z.H) : Outcome c A₀ P z := by
  refine ⟨.base,.inl rfl,.small (.front rfl ?_) (q.refresh .base).plain⟩
  intro x _
  exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) q.charged.height)
theorem Host.small_back (q : Host c E P axis z g s t Γ h I D sh cv)
    (hu : z.N ≤ val 3030000*z.J) : Outcome c A₀ P z :=
  ⟨.base,.inl rfl,.small (.back rfl hu) (q.refresh .base).plain⟩
theorem Host.zero_charge (q : Host c E P axis z g s t Γ h I D sh cv)
    (hu : z.N ≤ 0) : Outcome c A₀ P z :=
  q.small_front (hu.trans (mul_nonneg (val_nn _) q.charged.height))
theorem Host.middle_B (q : Host c E P false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) :
    (planeB F:ℚ) ≤ 9100 := by
  by_cases hb : 14 ≤ planeB F
  · have hl := q.grades.front (p.front hy (.inl ⟨hy.trans p.xy,hb⟩))
    have hu := plane_base q.parent hv p
    rw [q.linkedI] at hu
    norm_num [Plane.a,θ,Dual.B] at hu
    linarith only [hu,hl,q.charged.degree]
  exact_mod_cast (show planeB F ≤ 9100 by omega)
namespace Pin
theorem G_cap (hp : Parent P false) (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F ≤ 5) : degreeG P ≤ 3 := by
  have h₁ := q.invariant_price hp.prime hp.size hp.seeds
    ((v.lift.fits q.free).polar q.xy hy.ge) v.graph.law v.graph.live
  have hd := graph_one hp q v hy.ge
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  rw [q.exactG hp.size]
  norm_num [Plane.curveFee,Plane.fee,Plane.area,θ,hy,hd] at h₁ ⊢
  linarith only [h₁,hx']
theorem pin_cap (hp : Parent P false) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F ≤ 5) (hb : (planeB F:ℚ) ≤ 9100) :
    pinPrice F P ≤ 3500000000000*degreeI P := by
  have hG := G_cap hp q v hy hx
  have h₁ := plane_base hp hv q
  have h₂ := diagonal hp hv q
  have hi := (mul_nonneg (mul_nonneg (by norm_num) Dual.slope.ap.le)
    (Nat.cast_nonneg _)).trans h₁
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    ((by norm_num : (0:ℚ) ≤ 1).trans (q.one_le hp.size hy.ge)) hG 2) hi
  have h₃ : (2*planeX F*(planeB F:ℚ))^2 ≤ 100*(9100*planeB F) := by
    have hu : 2*planeX F*(planeB F:ℚ) ≤ 10*planeB F := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (show 2*planeX F ≤ 10 by omega)
    linarith only [pow_le_pow_left₀ (by positivity) hu 2,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (planeB F))]
  unfold pinPrice screen
  norm_num [Plane.a,θ] at h₁ h₂
  linarith only [h₁,h₂,h₃,hh,hi]
end Pin
end Iris71.Geo
end
end

/- IrisPinHost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem Host.low_graph (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (hx : planeX F ≤ 5) (hy : planeY F = 1)
    (hb : 1 ≤ planeB F) (v : InGraph P F H) : Outcome c A₀ P z := by
  have hu := q.middle_B hv p hy.ge
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  have hl : 2*planeX F*(planeB F:ℚ) < p7000 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hu
      (Nat.cast_nonneg _) (by norm_num)).trans_lt (by norm_num [p7000])
  have hh := Pin.slice_price q.parent hv p v hy.ge hb hl q.packet q.tuning q.sample q.labels
  have hm := Pin.pin_cap q.parent hv p v hy hx hu
  rw [q.linkedI] at hm
  have h₁ := (plane_caps q.parent.size p).1
  rw [q.linkedG] at h₁
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
  have h₃ := (le_add_of_nonneg_right (sq_nonneg _)).trans (debit_le q.charged)
  unfold Flow.curveLoss at h₃
  apply q.small_front
  norm_num [Dual.B] at hm
  norm_num [val,unit,Certificate.rat]
  unfold Census.scale at hd
  linarith only [q.charged.height,q.charged.degree,hd,hm,h₂,h₃,hh,sq_nonneg (planeX F:ℚ)]
theorem Host.active_graph (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) (hb : 1 ≤ planeB F) (v : InGraph P F H) :
    Outcome c A₀ P z := by
  by_cases hx : planeX F ≤ 5 ∧ planeY F = 1
  · exact q.low_graph hd hv p hx.1 hx.2 hb v
  exact q.graph_high hd hv p hb hy (p.full (by omega)) v
end Iris71.Geo
end
end

/- IrisRadialAPI -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def layers (g : Decoders) (w : K) (t : Finset K) (h A B i : ℕ) : System :=
  sections slots ![A-1,B-1] (marks5 g w t) (loadWeights (47400+h) (3*h)) (i+1)
def SupplyPrice : Prop :=
  ∀ {g : Decoders} {w : K} {t : Finset K} {h A B : ℕ},
  Packet g w t h → 880 ≤ h → h ≤ 5209 → 0 < A → A < p7000 → 0 < B → B < p7000 →
  ((57931629/100000000:ℚ) - 95705696/(1000000*h) -
    (12961862/100000000)*(11000/A+11000/B)) * (h*11000) * (A*B*29964055925) ≤
   ∑ i ∈ Finset.range (horizon h), (Module.finrank Ω (layers g w t h A B i) : ℚ)
def radius (h d m : ℕ) : ℚ := (36277+h)*d / ((129/1000)*p7000*m:ℚ)
def cost (x : ℚ) : ℚ := 4/(1-x)^2 + 5/(1-x)
def ValuePrice : Prop :=
  ∀ {g : Decoders} {w : K} {t Γ : Finset K} {h d e m : ℕ}
    {f : MvPolynomial (Fin 2) Ω},
  Packet g w t h → 880 ≤ h → h ≤ 5209 → Γ ⊆ t →
  0 < m → radius h d m < 1 → f ≠ 0 → degreeOf 0 f ≤ e → degreeOf 1 f ≤ d →
  (∀ z ∈ Γ, f ∈ thick ![point g w z 3,point g w z 0] m) →
  (Γ.card:ℚ)*m^2 ≤ cost (radius h d m)*d*e + (e+(d:ℚ))*m
end Iris71.Geo.Radial
end
end

/- IrisScalarFold -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {F : R} {n : ℕ}
def scalarSlots : Fin 2 → Fin 5 := ![3,0]
theorem scalar_inj : Function.Injective scalarSlots := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
theorem scalar_pre (hw : degreeOf 2 F = 0) (hy : planeY F = 0) (hb : planeB F = 0) :
    ∃ f : MvPolynomial (Fin 2) Ω, rename scalarSlots f = F := by
  apply exists_rename_eq_of_vars_subset_range _ _ scalar_inj
  intro i hi
  have hn := mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact ⟨1,rfl⟩
  · exact (hn hy).elim
  · exact (hn hw).elim
  · exact ⟨0,rfl⟩
  · exact (hn hb).elim
theorem scalar_fold (hf : F ≠ 0) (hw : degreeOf 2 F = 0) (hy : planeY F = 0)
    (ha : planeA F < n) :
    ∃ f : MvPolynomial (Fin 2) Ω, f ≠ 0 ∧ degreeOf 0 f ≤ planeA F+n*planeB F ∧
      degreeOf 1 f ≤ planeX F ∧ ∀ y : Fin 5 → Ω, y 4 = y 3^n → aeval y F = 0 →
        f ∈ thick ![y 3,y 0] 1 := by
  obtain ⟨f,he⟩ := scalar_pre
    (Nat.eq_zero_of_le_zero ((put_degree (by decide : (2:Fin 5)<3) F n).trans hw.le))
    (Nat.eq_zero_of_le_zero ((put_degree (by decide : (1:Fin 5)<3) F n).trans hy.le))
    (put_free F n)
  refine ⟨f,fun hh => put_ne hf ha (he.symm.trans (by rw [hh,map_zero])),?_,?_,?_⟩
  · rw [← degreeOf_rename_of_injective scalar_inj,he]
    exact put_height _ _
  · rw [← degreeOf_rename_of_injective scalar_inj,he]
    apply le_trans (put_degree (by decide : scalarSlots 1 < 3) F n)
    apply degreeOf_le_iff.mpr
    intro m hm
    exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (show m 0+m 1+m 2 ≤ planeX F from Finset.le_sup (f:=jetF slots) hm)
  intro y hv hz
  have hm : (MvPolynomial.X 3:R)^n-MvPolynomial.X 4 ∈ RingHom.ker (aeval y) := by
    rw [RingHom.mem_ker,map_sub,map_pow,aeval_X,aeval_X,hv,sub_self]
  have hu := (put_mem hm F).mpr hz
  rw [RingHom.mem_ker,← he,aeval_rename] at hu
  have hδ : y ∘ scalarSlots = ![y 3,y 0] := by
    funext i;fin_cases i <;> rfl
  rw [thick_one,← hδ]
  exact hu
end Iris71.Geo.Radial
end
end

/- IrisScalarCost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {F : R} {n h d m e : ℕ} {x y : ℚ} {g : Decoders} {s : K} {Γ t : Finset K}
theorem cost_mono (h : x ≤ y) (hy : y < 1) : cost x ≤ cost y := by
  have h₁ := sub_le_sub_left h (1:ℚ)
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num)
    (pow_pos (sub_pos.mpr hy) _) (pow_le_pow_left₀ (sub_nonneg.mpr hy.le) h₁ 2))
    (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hy) h₁)
theorem radius_le (hh : h ≤ 5209) (hd : d ≤ n*m) (hm : 0 < m) :
    radius h d m ≤ radius 5209 n 1 := by
  have h₁ : (36277+h:ℚ) ≤ 36277+5209 := by exact_mod_cast Nat.add_le_add_left hh 36277
  have h₂ : (d:ℚ) ≤ n*m := by exact_mod_cast hd
  have hp : (0:ℚ) < p7000 := by norm_num [p7000]
  have h₃ : (36277+h:ℚ) * d ≤ (36277+5209)*(n*m:ℚ) :=
    mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by norm_num)
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  unfold radius
  norm_num [p7000]
  field_simp
  linarith only [h₃]
theorem cost_short (hh : h ≤ 5209) (hd : d ≤ 451*m) (hm : 0 < m) :
    radius h d m < 1 ∧ cost (radius h d m) ≤ 10 := by
  have hx := radius_le hh hd hm
  have hy : radius 5209 451 1 < 1 := by norm_num [radius,p7000]
  exact ⟨hx.trans_lt hy,(cost_mono hx hy).trans (by norm_num [cost,radius,p7000])⟩
theorem cost_long (hh : h ≤ 5209) (hd : d ≤ 1500*m) (hm : 0 < m) :
    radius h d m < 1 ∧ cost (radius h d m) ≤ 14 := by
  have hx := radius_le hh hd hm
  have hy : radius 5209 1500 1 < 1 := by norm_num [radius,p7000]
  exact ⟨hx.trans_lt hy,(cost_mono hx hy).trans (by norm_num [cost,radius,p7000])⟩
theorem value_one (r : ValuePrice) (p : Packet g s t h) (hl : 880 ≤ h)
    (hh : h ≤ 5209) (ht : Γ ⊆ t)
    (hr : radius h d 1 < 1 ∧ cost (radius h d 1) ≤ x)
    (hf : F ≠ 0) (hw : degreeOf 2 F = 0) (hy : planeY F = 0)
    (ha : planeA F < p7000) (hd : planeX F ≤ d)
    (he : planeA F+p7000*planeB F ≤ e)
    (hz : ∀ z ∈ Γ, aeval (point g s z) F = 0) :
    (Γ.card:ℚ) ≤ (x*d+1)*e+d := by
  obtain ⟨f,hf',h₁,h₂,h₃⟩ := scalar_fold hf hw hy ha
  have hc := r p hl hh ht zero_lt_one hr.1 hf' (h₁.trans he) (h₂.trans hd)
    (fun z hΓ => h₃ (point g s z) (seeds_eq g s z) (hz z hΓ))
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2
    (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
  norm_num at hc
  linarith only [hu,hc]
end Iris71.Geo.Radial
end
end

/- IrisScalarSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem debit_linear (hz : Charged c z) :
    100000000*(z.G+z.H+z.J) ≤ debit z := by
  have h₀ := Census.p_pos
  have hi := hz.I_nn
  have hj := hz.R_nn
  have ha := Dual.slope.ap
  unfold debit
  exact le_add_of_nonneg_left (by positivity)
theorem Host.scalar_support (q : Host c E P axis z g s t Γ h I D sh cv)
    (he : 1 ≤ multiplier axis E)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) :
    (planeX F:ℚ) ≤ 4*z.G ∧ (planeA F:ℚ) ≤ 235*z.J ∧ (planeB F:ℚ) ≤ 17*z.H := by
  have h₁ := plane_base q.parent hv p
  have h₂ := (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (planeA F))
        (show (1:ℚ) ≤ d by exact_mod_cast p.pos))
    (show 0 ≤ 2*θ-θ^2 by norm_num [θ])).trans
      (p.lowerJ q.parent.prime q.parent.size hv)
  have h₃ := (plane_caps q.parent.size p).1
  have hg : 0 ≤ degreeG P := by simpa using (le_div_iff₀ θ_pos).mp ((Nat.cast_nonneg _).trans h₃)
  have hi : 0 ≤ degreeI P :=
    (mul_nonneg (mul_nonneg (by norm_num) Dual.slope.ap.le) (Nat.cast_nonneg _)).trans h₁
  have hj : 0 ≤ degreeJ P :=
    (mul_nonneg (by norm_num [θ]) (Nat.cast_nonneg _)).trans h₂
  have h₄ : degreeG P ≤ z.G := (le_mul_of_one_le_left hg he).trans_eq q.degree.symm
  have h₅ : degreeG P/2+degreeI P/(4*Dual.B) ≤ z.H :=
    (le_mul_of_one_le_left (by have := Dual.B_pos; positivity) he).trans_eq q.height.symm
  have h₆ : degreeG P/2+degreeJ P/(4*Dual.A) ≤ z.J :=
    (le_mul_of_one_le_left (by have := Dual.A_pos; positivity) he).trans_eq q.reverse.symm
  norm_num [Dual.A,Dual.B,θ,Plane.a] at h₁ h₂ h₃ h₅ h₆
  exact ⟨by linarith only [h₃,h₄,hg],by linarith only [h₂,h₆,hg,hj],
    by linarith only [h₁,h₅,hg,hi]⟩
theorem Host.scalar_limit (q : Host c E P axis z g s t Γ h I D sh cv)
    (he : 1 ≤ multiplier axis E)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) : planeA F < p7000 := by
  have h₁ := (q.scalar_support he hv p).2.1
  have h₂ := q.grades.J
  exact_mod_cast ((h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans_lt
    (show (235:ℚ)*1700 < p7000 by norm_num [p7000]))
end Iris71.Geo
end
end

/- IrisScalarPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem Host.scalar_width (q : Host c E P axis z g s t Γ h I D sh cv)
    (p : PlaneLaw P F d) {r : ℚ} (he : r ≤ multiplier axis E) (hr : 0 ≤ r)
    (hx : 11 ≤ planeX F) : r*(planeX F:ℚ) ≤ 1222 := by
  have h₁ := (plane_caps q.parent.size p).1
  have h₂ := (q.grades.full (p.full (.inr (.inr hx)))).1
  rw [q.degree] at h₂
  have h₃ := (le_div_iff₀ θ_pos).mp h₁
  have h₄ := (mul_le_mul he h₃ (by have := θ_pos; positivity) (hr.trans he)).trans h₂
  norm_num [θ] at h₄
  linarith only [h₄]
theorem Host.scalar_short (q : Host c E P axis z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (he : 1 ≤ multiplier axis E)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : planeY F = 0)
    (hx : planeX F ≤ 90) (r : Radial.ValuePrice) : Outcome c A₀ P z := by
  obtain ⟨hh,ha,hb⟩ := q.scalar_support he hv p
  have hu := Radial.value_one r q.packet q.tuning.low q.tuning.high q.sample
    (Radial.cost_short q.tuning.high (show planeX F ≤ 451*1 by omega) zero_lt_one)
    p.prime.ne_zero p.free hy (q.scalar_limit he hv p) le_rfl le_rfl
    (fun _ hm => q.labels _ hm _ p.mem)
  have h₁ : 10*(planeX F:ℚ)+1 ≤ 901 := by exact_mod_cast (show 10*planeX F+1 ≤ 901 by omega)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (planeA F+p7000*planeB F))
  apply q.small_front
  norm_num [Census.scale] at hd
  norm_num [p7000] at hu h₂
  norm_num [val,unit,Certificate.rat]
  linarith only [q.charged.height,q.charged.degree,q.charged.reverse,hd,hu,hh,ha,hb,h₂,
    debit_linear q.charged]
theorem Host.scalar_single (q : Host c E P axis z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (he : 1 ≤ multiplier axis E)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : planeY F = 0)
    (hb : planeB F = 0) (r : Radial.ValuePrice) : Outcome c A₀ P z := by
  obtain ⟨hh,ha,_⟩ := q.scalar_support he hv p
  have hx : planeX F ≤ 1500 := by
    by_cases hl : 11 ≤ planeX F
    · have hu := q.scalar_width p he zero_le_one hl
      rw [one_mul] at hu
      exact_mod_cast hu.trans (show (1222:ℚ) ≤ 1500 by norm_num)
    omega
  have hu := Radial.value_one r q.packet q.tuning.low q.tuning.high q.sample
    (Radial.cost_long q.tuning.high (show planeX F ≤ 1500*1 by omega) zero_lt_one)
    p.prime.ne_zero p.free hy (q.scalar_limit he hv p) le_rfl
      (show planeA F+p7000*planeB F ≤ planeA F by rw [hb,mul_zero,add_zero])
    (fun _ hm => q.labels _ hm _ p.mem)
  have h₁ : 14*(planeX F:ℚ)+1 ≤ 21001 := by
    exact_mod_cast (show 14*planeX F+1 ≤ 21001 by omega)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (planeA F))
  apply q.zero_charge
  norm_num [Census.scale] at hd
  linarith only [q.charged.height,q.charged.degree,q.charged.reverse,hd,hu,hh,ha,h₂,
    debit_linear q.charged]
theorem Host.scalar_axis (q : Host c E P true z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card) (he : 14 ≤ E)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hy : planeY F = 0)
    (r : Radial.ValuePrice) : Outcome c A₀ P z := by
  apply q.scalar_short hd (by change 1 ≤ E;linarith only [he]) hv p hy _ r
  by_cases hl : 11 ≤ planeX F
  · have hu := q.scalar_width p (r:=14) he (by norm_num) hl
    exact_mod_cast (show (planeX F:ℚ) ≤ 90 by linarith only [hu])
  omega
end Iris71.Geo
end
end

/- IrisSlopeLinear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Slope
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {F Q : R} {n h d m e : ℕ} {g : Decoders} {s : K} {Γ t : Finset K}
def det (F Q : R) := (pderiv 1 F) * Q - F * pderiv 1 Q
theorem det_ne (hf : Prime F) (hy : planeY F = 1) (hq : ¬ F ∣ Q) :
    det F Q ≠ 0 := by
  have hn : pderiv 1 F ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (by change (planeY F:Ω) ≠ 0; rw [hy];simp)
  intro he
  have hh := (hf.dvd_or_dvd (show F ∣ pderiv 1 F * Q by
    rw [sub_eq_zero.mp he];exact dvd_mul_right ..)).resolve_right hq
  have h : degreeOf 1 F ≤ degreeOf 1 F - 1 :=
    (var_dvd 1 hh hn).trans (degreeOf_pderiv_le_sub_one _ _)
  change degreeOf 1 F = 1 at hy
  omega
theorem linear_slope (hy : planeY F ≤ 1) : degreeOf 1 (pderiv 1 F) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_eq_zero_of_le hy).le)
theorem det_free (hy : planeY F ≤ 1) (hq : planeY Q ≤ 1) :
    planeY (det F Q) = 0 := by
  have h₁ (f : R) (h : degreeOf 1 f = 0) : pderiv 1 f = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm h)
  have he : pderiv 1 (det F Q) = 0 := by
    rw [det,map_sub,pderiv_mul,pderiv_mul,h₁ _ (linear_slope hy),h₁ _ (linear_slope hq)]
    simp
  have h₂ : degreeOf 1 (det F Q) ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
      ((degreeOf_mul_le ..).trans ?_))
    · rw [linear_slope hy,zero_add];exact hq
    rw [linear_slope hq,add_zero];exact hy
  by_contra hn
  change degreeOf 1 (det F Q) ≠ 0 at hn
  exact pderiv_ne_zero_of_natCast_ne_zero _ _ (by
    rw [show degreeOf 1 (det F Q) = 1 by omega];simp) he
theorem det_degree (i : Fin 5) :
    degreeOf i (det F Q) ≤ degreeOf i F + degreeOf i Q :=
  (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans
    (Nat.add_le_add_right (deriv_degree ..) _)) ((degreeOf_mul_le ..).trans
    (Nat.add_le_add_left (deriv_degree ..) _)))
theorem slope_width :
    planeX (pderiv 1 F) ≤ planeX F - 1 := by
  apply Finset.sup_le
  intro a ha
  rw [mem_support_iff,coeff_pderiv] at ha
  have hh := Finset.le_sup (f:=jetF slots) (mem_support_iff.mpr (left_ne_zero_of_mul ha))
  rw [jetF_add] at hh
  have hi : jetF slots (Finsupp.single 1 1) = 1 := by
    change Finsupp.single 1 1 (0:Fin 5) + Finsupp.single 1 1 (1:Fin 5) +
      Finsupp.single 1 1 (2:Fin 5) = 1
    simp
  rw [hi] at hh
  exact Nat.le_sub_one_of_lt hh
theorem det_width {x : ℕ}
    (hf : planeX F ≤ x) (hg : planeX Q ≤ x) :
    planeX (det F Q) ≤ 2*x-1 := by
  have h₁ {A : R} (hb : planeX A ≤ x) : planeX (pderiv 1 A) ≤ x-1 :=
    slope_width.trans (Nat.sub_le_sub_right hb _)
  apply Finset.sup_le
  intro m hm
  rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h|h
  · exact (Finset.le_sup (f:=jetF slots) h).trans
      ((wt_product (jetF_add slots) (h₁ hf) hg).trans (by omega))
  exact (Finset.le_sup (f:=jetF slots) h).trans
    ((wt_product (jetF_add slots) hf (h₁ hg)).trans (by omega))
end Iris71.Geo.Slope
end
end

/- IrisSlopePrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Slope
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {F Q : R} {n h d m e : ℕ} {g : Decoders} {s : K} {Γ t : Finset K}
variable {P : Ideal R} {c : Dual.Phase} {H : Raw} {x a b : ℕ}
theorem pair (r : Radial.ValuePrice) (p : Packet g s t h) (hh : Tuning c h) (ht : Γ ⊆ t)
    (q : PlaneLaw P F d) (hy : planeY F = 1) (hw : degreeOf 2 Q = 0)
    (hv : planeY Q ≤ 1) (hq : ¬ F ∣ Q)
    (hx : planeX F ≤ x) (hu : planeX Q ≤ x) (hk : x ≤ 226)
    (ha : planeA F+planeA Q ≤ a) (hb : planeB F+planeB Q ≤ b) (hl : a < p7000)
    (hf : On g s P Γ) (hz : ∀ z ∈ Γ, aeval (point g s z) Q = 0) :
    (Γ.card:ℚ) ≤ (10*((2*x-1:ℕ):ℚ)+1)*(a+(p7000:ℚ)*b)+((2*x-1:ℕ):ℚ) := by
  have hA : planeA (det F Q) ≤ a := (det_degree 3).trans ha
  have hB : planeB (det F Q) ≤ b := (det_degree 4).trans hb
  have hW : degreeOf 2 (det F Q) = 0 :=
    Nat.eq_zero_of_le_zero ((det_degree 2).trans (by rw [q.free,hw]))
  have hY := det_free hy.le hv
  have hX := det_width hx hu
  have hn := det_ne q.prime hy hq
  have he := Nat.add_le_add hA (Nat.mul_le_mul_left p7000 hB)
  have hh' := Radial.value_one r p hh.low hh.high ht
    (Radial.cost_short hh.high (show 2*x-1 ≤ 451*1 by omega) zero_lt_one)
    hn hW hY (hA.trans_lt hl) hX he (fun z hΓ => by
      rw [det,map_sub,map_mul,map_mul,hz z hΓ,hf z hΓ _ q.mem,mul_zero,zero_mul,sub_self])
  push_cast at hh'
  exact hh'
theorem lost (r : Radial.ValuePrice) (p : Packet g s t h) (hh : Tuning c h) (ht : Γ ⊆ t)
    (q : PlaneLaw P F d) (hy : planeY F = 1) (hx : planeX F ≤ 6)
    (ha : planeA F ≤ 400000) (hb : planeB F ≤ 30)
    (hf : On g s P Γ) (l : Lift F H) (h₀ : ¬ F ∣ includeRaw H) :
    Γ.card ≤ 15000000000000 := by
  have hi (i : Fin 5) : degreeOf i (includeRaw H) ≤ degreeOf i F :=
    degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp le_rfl m (l.small hm)
  have hu : planeX (includeRaw H) ≤ planeX F := Finset.sup_mono l.small
  have hp := pair r p hh ht q hy (Nat.eq_zero_of_le_zero ((hi 2).trans q.free.le))
    ((hi 1).trans hy.le) h₀ hx (hu.trans hx) (by decide)
    ((Nat.add_le_add ha ((hi 3).trans ha)).trans (show 400000+400000 ≤ 800000 by decide))
    ((Nat.add_le_add hb ((hi 4).trans hb)).trans (show 30+30 ≤ 60 by decide)) (by decide)
    hf (fun z hz => by rw [raw_eval,l.zeros _ _ _ (hf z hz _ q.mem),map_zero])
  exact_mod_cast hp.trans (show (10*((2*6-1:ℕ):ℚ)+1)*(800000+(p7000:ℚ)*60)+
    ((2*6-1:ℕ):ℚ) ≤ 15000000000000 by norm_num [p7000])
end Iris71.Geo.Slope
end
end

/- QuartzCompress -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
abbrev Exp4 := Fin 4 →₀ ℕ
def reindex (H : Law) (S : Finset Exp4) (f : Exp4 → Exp4) : Law :=
  ∑ d ∈ S, monomial (f d) (H.coeff d)
variable {H : Law} {S : Finset Exp4} {f : Exp4 → Exp4} {d : Exp4} {i : Fin 4} {k : ℕ}
theorem reindex_coeff (hf : Set.InjOn f S) (hd : d ∈ S) :
    (reindex H S f).coeff (f d) = H.coeff d := by
  rw [reindex,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
  intro u hu hne
  rw [coeff_monomial,ite_eq_right (fun he => hne (hf hu hd he))]
theorem reindex_ne (hf : Set.InjOn f S) (hd : d ∈ S) (hh : d ∈ H.support) :
    reindex H S f ≠ 0 := by
  have hc := reindex_coeff (H := H) hf hd
  intro hz
  simp only [hz,AddMonoidAlgebra.coeff_zero] at hc
  exact (mem_support_iff.mp hh) hc.symm
theorem reindex_degree (hc : ∀ d ∈ S, f d i ≤ k) : degreeOf i (reindex H S f) ≤ k := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le_iff.mpr
  intro u hu
  unfold reindex at hu
  obtain ⟨d,hd,he⟩ := mem_biUnion.mp (support_sum hu)
  rw [support_monomial] at he
  split at he
  · exact (notMem_empty _ he).elim
  · rw [mem_singleton] at he
    exact he ▸ hc d hd
theorem reindex_eval (H : Law) (S : Finset Exp4) (f : Exp4 → Exp4) (P : Fin 4 → XField) :
    eval P (reindex H S f) =
      ∑ d ∈ S, H.coeff d * (P 0 ^ f d 0 * P 1 ^ f d 1 * P 2 ^ f d 2 * P 3 ^ f d 3) := by
  rw [reindex,map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
def packExp (d : Exp4) : Exp4 :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 3 (tag d)
@[simp] theorem packExp0 (d : Exp4) : packExp d 0 = d 0 := by simp [packExp]
@[simp] theorem packExp1 (d : Exp4) : packExp d 1 = d 1 := by simp [packExp]
@[simp] theorem packExp2 (d : Exp4) : packExp d 2 = 0 := by simp [packExp]
@[simp] theorem packExp3 (d : Exp4) : packExp d 3 = tag d := by simp [packExp]
def pack (H : Law) : Law := reindex H H.support packExp
theorem pack_ne (hm : degreeOf 2 H < p) (hn : H ≠ 0) : pack H ≠ 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  refine reindex_ne ?_ hd hd
  intro u hu v hv he
  have hs (j : Fin 4) := DFunLike.congr_fun he j
  have h₀ := hs 0
  have h₁ := hs 1
  have h₃ := hs 3
  simp only [packExp0,packExp1,packExp3] at h₀ h₁ h₃
  exact tag_inj (i := v 0) (j := v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
    (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem pack_degree0 (H : Law) : degreeOf 0 (pack H) ≤ degreeOf 0 H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp0]
  exact le_degreeOf_of_mem_support 0 hd
theorem pack_degree1 (H : Law) : degreeOf 1 (pack H) ≤ degreeOf 1 H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp1]
  exact le_degreeOf_of_mem_support 1 hd
theorem pack_degree2 (H : Law) : degreeOf 2 (pack H) = 0 := by
  exact Nat.eq_zero_of_le_zero (reindex_degree fun d _ => (packExp2 d).le)
theorem pack_degree3 (H : Law) : degreeOf 3 (pack H) ≤ seedDegree H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp3]
  exact Nat.add_le_add (le_degreeOf_of_mem_support 2 hd)
    (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hd))
theorem pack_eval (H : Law) (u v : XField) (z : K) :
    eval ![u,v,0,seed z] (pack H) = eval ![u,v,seed z,seed (σ z)] H := by
  rw [pack,reindex_eval,eval_eq' _ H]
  refine sum_congr rfl fun d hd => ?_
  rw [Fin.prod_univ_four,packExp0,packExp1,packExp2,packExp3,pow_zero,mul_one]
  change H.coeff d * (u ^ d 0 * v ^ d 1 * seed z ^ tag d) =
    H.coeff d * (u ^ d 0 * v ^ d 1 * seed z ^ d 2 * seed (σ z) ^ d 3)
  rw [seed_frob,tag,pow_add,pow_mul,mul_assoc (u ^ d 0 * v ^ d 1)]
theorem pack_scalar (hv : degreeOf 1 H = 0) (g : Decoders) (z : K) :
    eval (Curve.scalarPoint g z) (pack H) = eval (point g z) H := by
  rw [Curve.scalarPoint,pack_eval,eval_eq',eval_eq']
  refine sum_congr rfl fun d hd => ?_
  have h := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
  rw [Fin.prod_univ_four,Fin.prod_univ_four,h,pow_zero,pow_zero]
  rfl
theorem Input.value_small (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) (hn : H ≠ 0)
    {D E : ℕ} (hd : degreeOf 0 H ≤ D) (hv : degreeOf 1 H = 0)
    (hm : degreeOf 2 H < p) (he : seedDegree H ≤ E) (hlo : 2 ≤ D) (hhi : D ≤ 451)
    (hh : Counts g Γ H) :
    10000 * Γ.card ≤ 10000 * D + 10000 * E + 89000 * (D-1) * E := by
  refine h.scalar_small hΓ (pack_ne hm hn)
    (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le)) (pack_degree2 H)
    ((pack_degree0 H).trans hd) ((pack_degree3 H).trans he) hlo hhi ?_
  intro z hz
  rw [pack_scalar hv]
  exact hh z hz
end Quartz71
end
end

/- QuartzTwist -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {d : Fin 4 →₀ ℕ} {z : K}
theorem jet_index (hd : d ∈ H.support) : d 0 + d 1 ≤ jetDegree H := by
  have h : Finsupp.weight ![1,1,0,0] d ≤ jetDegree H := Finset.le_sup hd
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at h
  simpa using h
def atom (H : Law) (i j : ℕ) (z : K) : XField := (slice H i j).eval (seed z)
theorem atom_sum (H : Law) (i j : ℕ) (z : K) :
    atom H i j z = ∑ d ∈ sliceSupport H i j, H.coeff d *
      (seed z ^ d 2 * seed (σ z) ^ d 3) := by
  simp only [atom,slice,Polynomial.eval_finsetSum,Polynomial.eval_monomial,tag,pow_add,
    pow_mul,seed_frob]
end Quartz71
end
end
