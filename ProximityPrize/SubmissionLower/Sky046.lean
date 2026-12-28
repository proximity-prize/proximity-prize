import ProximityPrize.SubmissionLower.Sky043
import ProximityPrize.SubmissionLower.North046
set_option linter.all false
set_option Elab.async false

section AgMerge_Sky044
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticPlane71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7014.Bezout4Cap (HasCap4 Support4Cap)
open MvPolynomial (aeval eval support_rename_of_injective degreeOf_le_iff)
open Atlas71.Static
variable {Q : Poly4} {H₀ : Flow.Raw}
theorem static_plane_count (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hs : Γ' ⊆ Γ)
    (hn : F ≠ 0) (hw : degreeOf 2 F = 0) (hf : Fixed F) (hd : planeX F < p7000)
    (hz : ∀ z ∈ Γ', aeval (point g w₀ z) F = 0) :
    (Γ'.card:ℚ) ≤ 546500*(planeX F:ℚ)^2 := by
  obtain ⟨H,q⟩ := Flow.choose_lift hn
  obtain ⟨Q,hQ⟩ := q.four hf.2
  have he : Q ≠ 0 := by intro hh;rw [hh,map_zero] at hQ;exact q.live hQ.symm
  have hc := q.fourCap hQ le_rfl hw hf.1
  obtain ⟨M,D,hm,hD⟩ := pk.presentation
  apply static_lower_count M D (hm.symm ▸ ht.low) (hm.symm ▸ ht.high) hd he hc hs
  intro z h'
  rw [eval_static M D hD w₀ z (Koala7000.StaticDiff.isZFree_of_hasCap4 hc),hQ]
  exact q.zeros _ _ _ (hz z h')
end Iris71.Geo
end
end

/- IrisGeoStaticSlice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C Z₀ J : Ideal R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h : ℕ} {m n : ℚ}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem fixed_cut (c : Ω) : v 3-MvPolynomial.C c ∈ S := by
  rw [S_varied]
  apply sub_mem (varied_var _)
  rw [show MvPolynomial.C c = algebraMap Ω R c from rfl,Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (varied_good _).1
theorem static_width (hb : SpanBudget C m n) (h : Parent Z₀ false) (hf : PairFull Z₀)
    (hl : Z₀ ≤ C) (hi : ¬ PairFull C) (hz : On G s C Γ) (hr : Clear C G s Γ)
    (hn : Γ.Nonempty) :
    ∃ f : PairRing, fromPair f ≠ 0 ∧ fromPair f ∈ C ∧
      (planeX (fromPair f):ℚ) ≤ mixed C [B₁,S] := by
  obtain ⟨z,hz'⟩ := hn
  let u : R := v 3-MvPolynomial.C (point G s z 3)
  have hu : u ∉ C := hb.seed _
  obtain ⟨L,hL⟩ := proper_cut hb.prime hu (show dim C = 1+1 from hb.size)
  let e := aeval (R:=Ω) (point G s z)
  obtain ⟨J,hJ,hj⟩ := div_hit hL hb.prime hb.size hu (RingHom.ker_isPrime e)
    (fun _ hm => hz z hz' _ hm) (by rw [RingHom.mem_ker];simp [e,u])
  obtain ⟨hp,hc,he,hd⟩ := hL.has J hJ
  have hg := hc hb.graph
  have hs : ¬ Nonconstant J 3 := fun hh => hh _ he
  have hv := hr J hp hd hc hs hg z hz' (fun _ hm => hj hm)
  obtain ⟨f,hn,hf',hw⟩ := pair_equation hp hd hv
  have ha := component_cut hb.prime hb.size hu hp hd hc he
    (proper1 (frame_good 1 1)) rfl S_good (fixed_cut _)
  rw [swap2 hb.size.le S_good (frame_good ..)] at ha
  rw [← static_slice h hf hb.prime hl hi hp hd hc hg hs] at hf'
  exact ⟨f,hn,hf',hw.trans ha⟩
theorem static_paid {h₀ : ℕ} (hb : SpanBudget C m n) (h : Parent Z₀ false) (hf : PairFull Z₀)
    (hl : Z₀ ≤ C) (hi : ¬ PairFull C) (hz : On G s C Γ) (hr : Clear C G s Γ)
    (pk : Packet G s t h₀) (ht : Tuning P h₀) (hΓ : Γ ⊆ t) (hm : m ≤ 20000) :
    (Γ.card:ℚ) ≤ curveRate m * mixed C [B₂,S] := by
  have hs := positive2 hb.size.le (frame_good 2 2) S_good
  have hm₀ := (hb.lower.trans hb.value).trans hb.order
  rcases Γ.eq_empty_or_nonempty with he|he
  · rw [he,Finset.card_empty,Nat.cast_zero,curveRate];positivity
  obtain ⟨f,hn,he',hw⟩ := static_width hb h hf hl hi hz hr he
  have h₁ := hw.trans hb.jet
  have h₂ : 2*(planeX (fromPair f):ℚ) ≤ mixed C [B₂,S] :=
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℚ) ≤ 2)).trans
      (jet_index (proper1 S_good) hb.size.le)
  have hd : planeX (fromPair f) < p7000 := by
    exact_mod_cast ((h₁.trans hm).trans_lt (show (20000:ℚ) < p7000 by norm_num [p7000]))
  apply (static_plane_count pk ht hΓ hn (pair_excludes f 2 le_rfl)
    ⟨pair_excludes f 3 (by decide),pair_excludes f 4 (by decide)⟩ hd
    (fun z h' => hz z h' _ he')).trans
  unfold curveRate
  linarith only [mul_le_mul h₁ h₂ (by positivity) hm₀]
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectPayment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C Z₀ J : Ideal R} {P : Phase} {s : K} {F : R}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {k u l g η : ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem graph_vertical (h : Parent Z₀ false) (hf : PairFull Z₀)
    (hp : C.IsPrime) (hd : dim C = 2) (hl : Z₀ ≤ C) (he : pEquation ∈ C)
    (hs : ¬ Nonconstant C 3) (hz : On G s C Γ) :
    (Γ.card:ℚ) ≤ mixed C [B₂,B₁] := by
  have hi : PairFull C := by
    by_contra hi
    have hh := static_drop h hf hp hl hi
    rw [fixed_dimension hp he hs,hd] at hh
    norm_num at hh
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  have hv (z : K) (hx : z ∈ Γ) : point G s z 3 = c := by
    have hh := hz z hx _ hc
    simpa only [map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] using hh
  have ht : Γ.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy =>
    seed_injective G s ((hv x hx).trans (hv y hy).symm))
  have ht' : (Γ.card:ℚ) ≤ 1 := by exact_mod_cast ht
  linarith only [ht',hi.width hp hd,jet_index (proper1 (frame_good 1 1)) hd.le]
def ParentProbe (Z₀ : Ideal R) (F : R) :=
  0 < planeY F → ∃ Q N D, Probe Z₀ F Q N D ∧ Q ∉ Z₀
theorem graph_paid (q : PlaneLaw Z₀ F d) (hp : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3)
    (hx : 1 ≤ planeX F) (ha : planeA F < p7000) (hb : 1 ≤ planeB F)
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
    have hu := static_paid hb' hp (moving_full q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
    exact ((mul_le_mul_of_nonneg_left hu (reciprocal_nn k)).trans
      (le_add_of_nonneg_left (mul_nonneg hpos'' (positive2 hs.le (frame_good ..) (frame_good ..))))).trans hvac
  have hu := graph_vertical hp (moving_full q hb) hc' hs hl he hs' h'
  exact ((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
    (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn k)
      (mul_nonneg hw (positive2 hs.le (frame_good ..) S_good))))).trans hvac
end Iris71.Geo.Flow
end
end

/- IrisGeoRidge -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ J : Ideal R} {f : JetRing} {a b : ℕ}
local notation "v" => MvPolynomial.X
structure Ridge (Z₀ J : Ideal R) : Prop where
  prime : J.IsPrime
  dim_one : dim J = 1
  parent : Z₀ ≤ J
  graph : pEquation ∈ J
  seed : ¬ Nonconstant J 3
  value : ¬ Nonconstant J 0
  slope : ¬ Nonconstant J 1
def ridgeEval (a b : Ω) : JetRing →ₐ[Ω] Polynomial Ω :=
  aeval ![Polynomial.C a,Polynomial.C b,Polynomial.X]
theorem ridge_deriv (a b : Ω) (f : JetRing) :
    ridgeEval a b (pderiv 2 f) = (ridgeEval a b f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [pderiv_C,map_zero,ridgeEval,aeval_C]
    exact (Polynomial.derivative_C).symm
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f i hf =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hf,
      map_mul,Polynomial.derivative_mul]
    have hh : ridgeEval a b (pderiv 2 (v i)) = (ridgeEval a b (v i)).derivative := by
      fin_cases i <;> simp [pderiv_X,ridgeEval]
    rw [hh];ring
theorem Ridge.third (q : Ridge Z₀ J) : Nonconstant J 2 := by
  obtain ⟨i,hi⟩ := some_varies q.prime (by rw [q.dim_one];decide)
  fin_cases i
  · exact (q.value hi).elim
  · exact (q.slope hi).elim
  · exact hi
  · exact (q.seed hi).elim
  exact (graph_fourth q.graph q.seed hi).elim
theorem Ridge.cut (q : Ridge Z₀ J) (hf : JetLaw Z₀ f b a) :
    pderiv 2 f ∈ jetIdeal J := by
  let : J.IsPrime := q.prime
  let φ := geomPoint J
  have hφ (x : R) : x ∈ J ↔ φ x = 0 := by
    rw [← RingHom.mem_ker]
    exact Iff.of_eq (congrArg (fun I => x ∈ I) (ker_geomPoint J).symm)
  obtain ⟨u,hu⟩ := not_forall_not.mp q.value
  obtain ⟨w,hw⟩ := not_forall_not.mp q.slope
  rw [hφ,map_sub,sub_eq_zero] at hu hw
  let ψ := Polynomial.aeval (R:=Ω) (φ (v 2))
  have hh : φ.comp fromJet = ψ.comp (ridgeEval u w) := by
    ext i
    unfold ψ
    rw [AlgHom.comp_apply,fromJet,rename_X,AlgHom.comp_apply,ridgeEval,aeval_X]
    fin_cases i
    · change φ (v 0) = Polynomial.aeval _ (Polynomial.C u)
      rw [Polynomial.aeval_C]
      exact hu.trans (φ.commutes u)
    · change φ (v 1) = Polynomial.aeval _ (Polynomial.C w)
      rw [Polynomial.aeval_C]
      exact hw.trans (φ.commutes w)
    change φ (v 2) = Polynomial.aeval _ Polynomial.X
    rw [Polynomial.aeval_X]
  have he (g : JetRing) : g ∈ jetIdeal J ↔ ridgeEval u w g = 0 := by
    change fromJet g ∈ J ↔ _
    rw [hφ,show φ (fromJet g) = ψ (ridgeEval u w g) from DFunLike.congr_fun hh g]
    exact ⟨transcendental_iff.mp (coordinate_trans hφ q.third) _,fun h => by rw [h,map_zero]⟩
  rw [he,ridge_deriv,(he _).mp (q.parent hf.mem),map_zero]
end Iris71.Geo.Flow
end
end

/- IrisGeoRidgeArea -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
variable {Z₀ J : Ideal R} {f : JetRing} {a b d : ℕ} {F : R} {W : Ideal JetRing}
local notation "std" => standard (Fin 3) Ω
theorem jet_width (f : JetRing) : planeX (fromJet f) = f.totalDegree := by
  rw [planeX,jet_weight,wt,totalDegree]
  apply Finset.sup_congr rfl
  intro m hm
  change m 0+m 1+m 2 = m.degree
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_succ,Fin.sum_univ_two]
  exact add_assoc _ _ _
theorem static_width_bound (f : JetRing) :
    Link.c θ*f.totalDegree ≤ staticFee slots (fromJet f) := by
  rw [staticFee,area_formula,← jet_width,planeX]
  apply le_add_of_le_of_nonneg
  · exact le_of_eq (by norm_num [Link.c,θ])
  positivity
theorem jet_size (hf : JetLaw Z₀ f b a) (hi : 0 < degreeI Z₀) :
    (f.totalDegree:ℚ) ≤ degreeI Z₀ / Link.c θ := by
  have hp : 0 < b := by
    by_contra! hb
    rw [hf.degreeI_eq,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
    exact lt_irrefl _ hi
  apply (le_div_iff₀ (Link.c_pos Dual.slope)).mpr
  rw [mul_comm,hf.degreeI_eq]
  exact (static_width_bound f).trans (le_mul_of_one_le_left (area_pos ..) (by exact_mod_cast hp))
theorem last_positive (hf : JetLaw Z₀ f b a) (q : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F) :
    0 < degreeOf 2 f := by
  by_contra! h₀
  have hw : degreeOf 2 (fromJet f) = 0 := by
    change degreeOf (xSlot slots 2) (rename (xSlot slots) f) = 0
    rw [degreeOf_rename_of_injective jet_inj]
    exact Nat.eq_zero_of_le_zero h₀
  have hh := var_dvd 4 ((q.test _ hw).mp hf.mem) hf.prime.ne_zero
  rw [(fixed_jet f).2] at hh
  exact (not_le_of_gt hb) hh
theorem static_partial (hf : JetLaw Z₀ f b a) (hw : 0 < degreeOf 2 f)
    (hd : f.totalDegree < p7000) : pderiv 2 f ∉ jetIdeal Z₀ ∧ (pderiv 2 f).totalDegree ≤ f.totalDegree := by
  have hn : pderiv 2 f ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (nat_ne hw ((degreeOf_le_totalDegree _ _).trans_lt hd))
  have ht := partial_smaller hn
  rw [hf.equation,Ideal.mem_span_singleton]
  exact ⟨fun h => ht.not_ge (totalDegree_le_of_dvd_of_isDomain h hn),ht.le⟩
theorem jet_line_pos (hp : W.IsPrime) (hd : dim W = 1) : 1 ≤ mixed W [std] := by
  have hh := deg_positive hp.ne_top (standard_good (Fin 3) Ω) (standard_ample _ _)
  rw [deg,hd,List.replicate_succ,List.replicate_zero,mixed] at hh
  have ht : 0 < symbol W [std] := by exact_mod_cast hh
  unfold mixed
  exact_mod_cast (show 1 ≤ symbol W [std] by omega)
theorem static_area (h : Parent Z₀ false) (hf : JetLaw Z₀ f b a) :
    mixed (jetIdeal Z₀) [std,std] = f.totalDegree := by
  have ht := ordinary_deg (jetIdeal Z₀)
  have hd : dim (jetIdeal Z₀) = 2 := h.jets
  have hn : f ≠ 0 := fun e => hf.prime.ne_zero (by rw [e,map_zero])
  rw [deg,hd,List.replicate_succ,List.replicate_succ,List.replicate_zero,hf.equation,
    affineDegree_span_singleton hn] at ht
  rw [hf.equation];exact ht
theorem static_lines {L : List (Ideal JetRing)} (h : Parent Z₀ false) (hf : JetLaw Z₀ f b a)
    (hL : Divisor (jetIdeal Z₀) (pderiv 2 f) 1 L) (ht : (pderiv 2 f).totalDegree ≤ f.totalDegree) :
    (L.map (fun W => mixed W [std])).sum ≤ (f.totalDegree:ℚ)^2 := by
  have hd : dim (jetIdeal Z₀) = 2 := h.jets
  have hv := standard_good (Fin 3) Ω
  have hl : ProperList [std] := by simpa [ProperList] using hv
  have hm : pderiv 2 f ∈ std^f.totalDegree := by
    rw [standard_pow,mem_restrictTotalDegree];exact ht
  have hh := hL.globals [std] _ hl rfl (hv.pow _) hm
  rw [mixed_pow hl hd.le hv,static_area h hf,← sq] at hh
  exact hh
end Iris71.Geo.Flow
end
end

/- IrisGeoRidgeCost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {Z₀ J J' : Ideal R} {f : JetRing} {a b : ℕ}
variable {G : Decoders} {s x y : K} {Γ t : Finset K} {h : ℕ} {P : Phase}
local notation "std" => standard (Fin 3) Ω
local notation "v" => MvPolynomial.X
def ridgeSamples (Z₀ : Ideal R) (G : Decoders) (s : K) (Γ : Finset K) : Finset K :=
  Γ.filter (fun z => ∃ J, Ridge Z₀ J ∧ atPrime G s J z)
def ridgeOn (Z₀ : Ideal R) (G : Decoders) (s : K) (Γ : Finset K) (W : Ideal JetRing) : Finset K :=
  Γ.filter (fun z => ∃ J, Ridge Z₀ J ∧ atPrime G s J z ∧ jetIdeal J = W)
theorem clear_rest (Z₀ : Ideal R) (G : Decoders) (s : K) (Γ : Finset K) :
    Clear Z₀ G s (Γ \ ridgeSamples Z₀ G s Γ) := by
  intro J hj hd hl hs he z hz ha
  by_contra! hn
  exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,J,
    ⟨hj,hd,hl,he,hs,hn.1,hn.2⟩,ha⟩)
theorem Ridge.common (q : Ridge Z₀ J) (hx : atPrime G s J x) (hy : atPrime G s J' y)
    (he : jetIdeal J = jetIdeal J') : point G s x 0 = point G s y 0 := by
  obtain ⟨c,hc⟩ := not_forall_not.mp q.value
  have hh : v 0 - MvPolynomial.C c ∈ jetIdeal J := by
    rw [jetIdeal,Ideal.mem_comap,map_sub,rename_X,rename_C];exact hc
  rw [he,jetIdeal,Ideal.mem_comap,map_sub,rename_X,rename_C] at hh
  have hv := hx _ hc
  have hw := hy _ hh
  simp only [map_sub,aeval_X,aeval_C,sub_eq_zero] at hv hw
  exact hv.trans hw.symm
theorem ridge_single (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (Z₀ : Ideal R) (W : Ideal JetRing) : (ridgeOn Z₀ G s Γ W).card ≤ 1 := by
  obtain ⟨r,B,V,F,a,hp,_⟩ := pk.input ht.low ht.high
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx₀,J,q,hx₁,hx₂⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy₀,J',_,hy₁,hy₂⟩ := Finset.mem_filter.mp hy
  have hh := q.common hx₁ hy₁ (hx₂.trans hy₂.symm)
  exact Quartz71.Curve.decoder_inj hp Quartz71.Curve.value (hΓ hx₀) (hΓ hy₀)
    ((algebraMap BaseField Ω).injective hh)
theorem ridge_bound (hp : Parent Z₀ false) (hf : JetLaw Z₀ f b a)
    (hw : 0 < degreeOf 2 f) (hd : f.totalDegree < p7000)
    (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t) :
    ((ridgeSamples Z₀ G s Γ).card:ℚ) ≤ (f.totalDegree:ℚ)^2 := by
  obtain ⟨hn,hm⟩ := static_partial hf hw hd
  have hd₀ : dim (jetIdeal Z₀) = 1+1 := hp.jets
  obtain ⟨L,hL⟩ := proper_cut (hp.prime.comap fromJet) hn hd₀
  apply le_trans _ (static_lines hp hf hL hm)
  rw [← one_mul ((ridgeSamples Z₀ G s Γ).card:ℚ)]
  apply list_count (f:=ridgeOn Z₀ G s Γ) _ zero_le_one
  · intro W hW
    obtain ⟨hw,_,_,hd'⟩ := hL.has W hW
    rw [one_mul]
    exact le_trans (by exact_mod_cast ridge_single pk ht hΓ Z₀ W) (jet_line_pos hw hd')
  intro z hz
  obtain ⟨hz',J,q,hj⟩ := Finset.mem_filter.mp hz
  have hi := (fixed_dimension q.prime q.graph q.seed).trans q.dim_one
  exact ⟨jetIdeal J,hL.full _ (q.prime.comap fromJet) (fun _ h => q.parent h)
    (q.cut hf) hi,Finset.mem_filter.mpr ⟨hz',J,q,hj,rfl⟩⟩
theorem clear_samples (hp : Parent Z₀ false) (hf : JetLaw Z₀ f b a)
    (hw : 0 < degreeOf 2 f) (hi : 0 < degreeI Z₀) (hu : degreeI Z₀ ≤ 19000)
    (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t) :
    ∃ Γ' ⊆ Γ, Clear Z₀ G s Γ' ∧
      (Γ.card:ℚ) ≤ (Γ':Finset K).card + (degreeI Z₀ / Link.c θ)^2 := by
  have hj := jet_size hf hi
  have hd : f.totalDegree < p7000 := by
    have he := hj.trans (div_le_div_of_nonneg_right hu (Link.c_pos Dual.slope).le)
    exact_mod_cast he.trans_lt (show (19000:ℚ)/Link.c θ < p7000 by norm_num [Link.c,θ,p7000])
  have hh := (ridge_bound hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
  refine ⟨_,Finset.sdiff_subset,clear_rest Z₀ G s Γ,?_⟩
  have ha : ridgeSamples Z₀ G s Γ ⊆ Γ := Finset.filter_subset _ _
  have he := congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
  rw [Nat.cast_add] at he
  exact he.symm.le.trans (add_le_add (le_refl _) hh)
end Iris71.Geo.Flow
end
end

/- IrisGeoDebit -/
section
namespace Iris71.Geo
open Iris71.Dual
def debit (ρ : Entry) : ℚ :=
  550000*(ρ.G/θ)^2 + (ρ.I/Link.c θ)^2 + 4*(ρ.R/Link.c θ)^2 +
    12*(Census.p*ρ.I+ρ.R)/(2*Plane.a θ) + 100000000*(ρ.G+ρ.H+ρ.J)
end Iris71.Geo
end

/- AtlasInside71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable [Infinite F]
variable {g : ℚ}
omit [Fintype σ] [Fintype τ] [Infinite F] in
theorem height_anti (hu : 0 < Λ) (N : Net K σ) (π : A →ₐ[K] B) (h : J ≤ P) :
    height N π Λ P ≤ height N π Λ J :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (N.anti (Ideal.comap_mono h))) hu.le
theorem Clocked.inside (H : Clocked N π D Λ) (hW : 0 < W) (hD : Good D)
    (hp : P.IsPrime) (hd : dim P = j) (hj : j ≤ n) (hdim : Fintype.card τ = n)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ W n (L i) (z i) (q i) (k i) (low i))
    (hc : ∀ i ∈ U, ∃ m : ℕ, ∃ Q : Probe N π (L i) n m,
      q i * W / Λ^(n-k i) * m ≤ deg (L i) D ∧ g ≤ Q.T.mass j P)
    (hh' : ∀ i ∈ U, ∀ u < n, k i ≤ u → z i ≤ low i (u+1))
    (hy : ∀ i ∈ U, low i n ≤ height N π Λ P) (ha : ∀ i ∈ U, z i ≤ a) :
    (∑ i ∈ U, rise a (z i) (low i) (q i) (k i) j) * W / Λ^(n-j) * g ≤ deg P D := by
  choose m Q hm using fun i : U => hc i i.property
  have hr := make_route (U:=U.attach) (z:=fun i => z i) (low:=fun i => low i) Q H.unit hW hD H.cap
    (fun i _ k _ h => Subtype.ext (hn i i.property k k.property h))
    (fun i _ => (hh i i.property).ceiling)
    (by
      intro i _ J hJ hlt hs
      rcases hs.lt_or_eq with hs|hs
      · exact (hh i i.property).depth J hJ hlt hs
      have he := prime_eq_of_dim (show (⊥ : Ideal B).IsPrime from inferInstance) hJ.ne_top bot_le
        (by rw [dim_zero_ideal,hdim,hs])
      rw [hs,←he]
      exact (hy i i.property).trans (height_anti H.unit N π bot_le))
  have hu : BaseRates U.attach (fun i => (Q i).T) D Λ W n
      (fun i => z i) (fun i => low i) (fun i => q i) (fun i => k i) := by
    refine ⟨fun i _ => (hh i i.property).nonneg,?_,?_,fun i _ => hh' i i.property⟩
    · intro i _;rw [(Q i).center];exact (hh i i.property).size
    intro i _
    rw [(Q i).center]
    have ht := (Q i).bound
    rw [(hh i i.property).size] at ht
    refine le_trans (mul_le_mul_of_nonneg_left ht ?_) (hm i).1
    exact div_nonneg (mul_nonneg (hh i i.property).nonneg hW.le) (pow_pos H.unit _).le
  rw [← Finset.sum_attach,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul]
  refine le_trans ?_ (hr.cut hp hd hj (hu.rates (fun i _ => ha i i.property)))
  apply sum_le_sum
  intro i hi
  rw [← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hm i).2 (div_nonneg (mul_nonneg
    (hu.gain_nonneg hi (ha i i.property) hj) hW.le) (pow_pos H.unit _).le)
end Atlas71.Multi
end
end

/- AtlasSingle71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable [Infinite F]
variable {g : ℚ}
theorem Clocked.single (H : Clocked N π D Λ) (hD : Good D) (hE : Good E)
    (hp : P.IsPrime) (hd : dim P = j+1) (hm : (0:ℚ) < m)
    (hg : 0 ≤ g) (hy : 0 ≤ x) (ha : a+x ≤ height N π Λ P)
    (hn : Set.InjOn L U) (hh : ∀ i ∈ U, dim (L i) = j)
    (hc : ∀ i ∈ U, ∃ Q : Probe N π (L i) n m, g ≤ Q.T.mass (j+1) P)
    (ht : ∀ i ∈ U, height N π Λ (L i) ≤ a)
    (he : ∀ i ∈ U, q i = deg (L i) E) :
    (∑ i ∈ U, q i) * x * Λ * g ≤ mixed P (D :: List.replicate j E) * m := by
  choose Q hQ using fun i : U => hc i i.property
  let t := N.top (P.comap π)
  have hbound := N.top_le (P.comap π)
  obtain ⟨f,hf,h₀⟩ := N.witness hp le_rfl
  have hfi : π f ∈ panel N π t := change_enlarged F hf
  obtain ⟨S,hS⟩ := proper_cut hp h₀ hd
  have hsz := fun I hI => (hS.has I hI).2.2.2
  have htot : fee E S ≤ mixed P (D :: List.replicate j E) := by
    rw [fee_eq hsz]
    exact hS.globals _ D (ProperList.replicate hE j) (List.length_replicate ..) hD (H.cap t hbound hfi)
  rw [← div_le_iff₀ hm,← Finset.sum_attach,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,
    div_eq_mul_inv,Finset.sum_mul]
  refine le_trans (collect (T:=fun i : U => (Q i).T) (v:=fun i => q i/(m:ℚ)) hE
    (fun I hI => ⟨(hS.has I hI).1,hsz I hI⟩) ?_ ?_ ?_ ?_) htot
  · intro i _
    rw [(Q i).center]
    exact hh i i.property
  · intro i _ k _ h
    dsimp only at h
    rw [(Q i).center,(Q k).center] at h
    exact Subtype.ext (hn i.property k.property h)
  · intro i _
    rw [(Q i).center]
    have hb := (Q i).bound
    rw [hh i i.property] at hb
    rw [he i i.property]
    exact (mul_le_mul_of_nonneg_left hb (div_nonneg (deg_nonneg hE _) hm.le)).trans
      (div_mul_cancel₀ _ hm.ne').le
  intro i _
  have hn' : 0 ≤ q i := by rw [he i i.property];exact deg_nonneg hE _
  have hg' : x*Λ ≤ ((t-N.top ((L i).comap π):ℕ):ℚ) := by
    rw [← le_div_iff₀ H.unit]
    have hu := division_gap H.unit ha (ht i i.property)
    rw [add_sub_cancel_left] at hu
    exact hu
  have hb := hS.germs (Q i).T _ ((Q i).level _ hbound _ hfi)
  rw [show q i*x*Λ*g*(m:ℚ)⁻¹ = q i/m * (x*Λ*g) by ring]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul hg' (hQ i) hg (Nat.cast_nonneg _)).trans hb)
    (div_nonneg hn' hm.le)
end Atlas71.Multi
end
end

/- AtlasFamily71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Pane
variable (p : Pane)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem cash_eq (hr : 0 ≤ r) (hk : k ≤ 1) :
    rise (z+r) (baseTime z b k) (childFloor (z+r) z s r) x k 2 = share b k r x := by
  interval_cases k <;> simp [rise,baseTime,childFloor,min_eq_right (show z ≤ z+r by linarith),share]
    <;> ring
theorem W_positive : (0:ℚ) < p.W := by
  rw [p.W_expr]
  have := p.β_pos
  have := Dual.V_pos
  positivity
theorem mass_positive (hs : ScaleEq G C E) (axis : Bool) :
    (0:ℚ) < normal2 axis G C := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have hg := hs.large
  cases axis <;> simp only [normal2,Bool.false_eq_true,if_false,if_true,Nat.cast_mul,hs.ratio] <;> positivity
theorem inside (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 ≤ s) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hF : Clocked N p.π p.D (unitC C))
    (hP : Parent P axis) (ha : z+r ≤ age N C P)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b r)
    (hh : ∀ i ∈ U₀, P ≤ M i) :
    (∑ i ∈ U₀, p.payment E b r (M i) (d₀ i)) ≤ p.actual E axis P / (E*Dual.V) := by
  have hi := p.ind hP.prime hP.seeds
  have hd : dim (p.image P) = 2 := Nat.succ.inj ((p.dimension hP.prime hi).trans hP.size)
  have hz (i : ι) : baseTime z b (d₀ i) ≤ z := by unfold baseTime;split <;> linarith
  have he := hF.inside (W:=p.W) (a:=z+r) (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀)
    (z:=fun i => baseTime z b (d₀ i)) (low:=fun _ => childFloor (z+r) z s r)
    (g:=normal2 axis G C) p.W_positive (padded_good ..) (p.prime hP.prime hi) hd
    (by decide) (Fintype.card_fin _) (p.child_compare hn hp)
    (fun i h => p.site_child q hs (hp i h) (ht i h) (z+r))
    (by
      intro i h
      obtain ⟨Q,hQ⟩ := p.child_probe q (hp i h)
      exact ⟨_,Q,(p.weight_child hs (hp i h)).le,p.parent_mass q hP (hp i h) (hh i h) hQ⟩)
    (by
      intro i h j hj _
      apply (hz i).trans
      interval_cases j <;> simp [childFloor] <;> linarith)
    (by
      intro i h
      rw [p.height_eq hP.prime hi]
      exact ha) (fun i _ => (hz i).trans (by linarith))
  have hfix : (∑ i ∈ U₀, rise (z+r) (baseTime z b (d₀ i)) (childFloor (z+r) z s r)
      (p.cost E (M i) (d₀ i)) (d₀ i) 2) = ∑ i ∈ U₀, p.payment E b r (M i) (d₀ i) :=
    sum_congr rfl (fun i h => cash_eq hr (hp i h).small)
  rw [hfix,←p.weight_parent hs hP] at he
  exact (le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right (pow_pos hs.fac 2)).mp
    (le_of_mul_le_mul_right he (mass_positive hs axis))) p.W_positive)
end Pane
end Iris71.Geo
end
end

/- AtlasStated71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
def live (I : Finset κ) (M : κ → Ideal R) := I.filter fun i => M i ≠ ⊥
structure Stated (N : Net Ω (Fin 5)) (C : ℕ) (E s : ℚ)
    (P : Ideal R) (axis : Bool) (ρ : Entry) : Prop where
  basic : ρ.Basic
  zero : P = ⊥ → ρ.family = .base ∧ ρ.G = 0 ∧ ρ.H = 0 ∧ ρ.J = 0
  parent : P ≠ ⊥ → Parent P axis
  early : P ≠ ⊥ → Early N C P (val 250000) s ρ.t
  degree : P ≠ ⊥ → ρ.G = baseLens.bill E axis P
  height : P ≠ ⊥ → ρ.H = firstPane.actual E axis P
  reverse : P ≠ ⊥ → ρ.J = secondPane.actual E axis P
  front : ρ.G/2 ≤ ρ.H
  required : ρ.family ≠ .base → smallFront*ρ.H ≤ ρ.N ∧ smallBack*ρ.J ≤ ρ.N
  kind : Classified ρ.family P
structure Board (N : Net Ω (Fin 5)) (C : ℕ) (E s : ℚ)
    (U₀ : Finset κ) (M : κ → Ideal R) (ax : κ → Bool) (u : κ → Entry) : Prop where
  has : ∀ i ∈ U₀, Stated N C E s (M i) (ax i) (u i)
  inj : Set.InjOn M (live U₀ M)
theorem extend_coarse {S₀ : ℚ} (h : CoarseSource rows z s S₀ B₀ w t)
    (he : ∀ i ∈ B₀, w i = count i) (hz : ∀ i ∈ U₀, i ∉ B₀ → count i = 0)
    (hn : ∀ i ∈ U₀, 0 ≤ count i) : CoarseSource rows z s S₀ U₀ count t := by
  refine ⟨hn,h.start,h.gap,?_⟩
  intro I hI hm i hi hr ht
  have hsum (g : κ → ℚ) : (∑ j ∈ I ∩ B₀, w j*g j) = ∑ j ∈ I, count j*g j := by
    refine Eq.trans (sum_congr rfl (g:=fun j => count j*g j) (fun j hj => ?_)) ?_
    · rw [he j (mem_inter.mp hj).2]
    exact sum_subset inter_subset_left (by
      intro j hj hn'
      rw [hz j (hI hj) (fun h => hn' (mem_inter.mpr ⟨hj,h⟩)),zero_mul])
  have hw : 0 < ∑ j ∈ I ∩ B₀, w j := by
    have he' := hsum (fun _ => 1)
    simp only [mul_one] at he'
    rwa [he']
  obtain ⟨P,hP⟩ := h.layer _ inter_subset_right hw i hi hr ht
  refine ⟨P,?_⟩
  unfold parentDebit at *
  rw [hsum] at hP
  exact hP
theorem Board.coarse (h : Board N C E (val p.gap) U₀ M ax u)
    (ss : Survey N G C E p tab) (l : Pane)
    (hF : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hw : ∀ i ∈ U₀, 0 ≤ w i)
    (ha : ∀ i ∈ U₀, M i ≠ ⊥ → w i = l.actual E (ax i) (M i))
    (hz : ∀ i ∈ U₀, M i = ⊥ → w i = 0) :
    CoarseSource tab (val 250000) (val p.gap) (p.G.E*p.G.V) U₀ w (fun i => (u i).t) := by
  rw [ss.recipe.G.heavy,ss.recipe.G.volume]
  have hp (i) (hi : i ∈ live U₀ M) := h.has i (mem_filter.mp hi).1
  have hn (i) (hi : i ∈ live U₀ M) : M i ≠ ⊥ := (mem_filter.mp hi).2
  have hc := l.coarse (f:=ax) (t:=fun i => (u i).t) ss.weights ss.scale (Dual.val_nn _)
    ss.recipe.gap hF h.inj (fun i hi => (hp i hi).parent (hn i hi))
    (fun i hi => (hp i hi).early (hn i hi)) (fun i hi => (hp i hi).basic.time)
  refine extend_coarse hc (fun i hi => (ha i (mem_filter.mp hi).1 (hn i hi)).symm) ?_ hw
  exact fun i hi h' => hz i hi (by by_contra hn;exact h' (mem_filter.mpr ⟨hi,hn⟩))
end Iris71.Geo
end
end

/- AtlasSurfaceN71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
local instance : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
theorem Surface.degree_base (hj : Surface J) :
    deg (J.map (generic slots Ω)) baseBox = surfaceN J := by
  have hd := generic_dimension slots hj.prime (independent_slots hj.seeds)
  rw [hj.size,Fintype.card_fin] at hd
  rw [deg,show dim (J.map (generic slots Ω)) = 0 by omega,List.replicate_zero]
  exact (mixed_slots hj.prime hj.seeds (l:=[]) (by simp [ProperList]) hj.size.le).symm
theorem count_cancel (hs : ScaleEq G C E) (h :
    x*r*unitC C*normal2 axis G C ≤ 88024*degreeG P * ((C*C*G:ℕ):ℚ)) :
    x*r ≤ multiplier axis E * degreeG P := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have hm := Pane.mass_positive hs axis
  apply le_of_mul_le_mul_right _ (show 0 < unitC C*normal2 axis G C from mul_pos hs.fac hm)
  rw [←mul_assoc]
  refine h.trans_eq ?_
  push_cast
  rw [hs.ratio,Atlas71.Physical.factor]
  linear_combination -(88024*C*degreeG P)*hs.mass axis
theorem Survey.surfaceN_bound (ss : Survey N G C E p tab)
    (hp : Parent P axis) (hj : Surface J) (h₀ : 0 ≤ r) (ht : z+r ≤ age N C P)
    (hu : age N C J ≤ z) (he : P ≤ J) :
    surfaceN J * r ≤ multiplier axis E * degreeG P := by
  let π := generic slots Ω
  have hP := baseLens.prime hp
  have hdim : dim (P.map π) = 0+1 := baseLens.dim_eq hp
  have hp' := baseLens.center hp
  have hJ := generic_prime slots hj.prime (independent_slots hj.seeds)
  have hd := generic_dimension slots hj.prime (independent_slots hj.seeds)
  rw [hj.size,Fintype.card_fin] at hd
  have hc : dim (J.map π) = 0 := by unfold π;omega
  have ht' : z+r ≤ height N π (unitC C) (P.map π) := by
    change z+r ≤ height N baseLens.π _ (baseLens.image P)
    rw [height,hp'];exact ht
  have hu' : height N π (unitC C) (J.map π) ≤ z := by
    rw [height,show (J.map π).comap π = J from hJ.2]; exact hu
  have q := ss.weights
  have hx := q.two (restricted slots Ω) hJ.1 (by rw [hJ.2];exact hj.light)
    (by rw [hJ.2,hj.size];decide) (r:=2) (n:=3) (by rw [hJ.2,hj.size];exact congrArg (·+2) hc) rfl
  rw [hJ.2,hj.size,show 3-2=1 by decide,pow_one] at hx
  obtain ⟨Q,hQ⟩ := hx
  have hr := hQ (P.map π) hP (Ideal.map_mono he)
    (by change dim ((baseLens.image P).comap baseLens.π) = _;rw [hp',hp.size,hdim]) (by omega)
  change ∀ a, NormalFloor ((baseLens.image P).comap baseLens.π) N.w
    (dim (P.map π)+2) a → (a:ℚ) ≤ Q.T.mass (dim (P.map π)) (P.map π) at hr
  rw [hp',hdim] at hr
  have hm := hr _ (q.floor hp)
  have hG : (0:ℚ) < G := ss.scale.ratio.symm ▸ mul_pos ss.scale.large (Nat.cast_pos.mpr ss.scale.pos)
  have hC := q.pos
  have h := ss.base.clock.single (U:=univ (α:=Unit)) (L:=fun _ => J.map π) (q:=fun _ => surfaceN J)
    (m:=C*C*G) (E:=baseBox) (n:=3) (padded_good ..) (padded_good ..)
    hP hdim (by push_cast;positivity) (Pane.mass_positive ss.scale axis).le h₀ ht'
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hc) (fun _ _ => ⟨Q,hm⟩)
    (fun _ _ => hu') (fun _ _ => hj.degree_base.symm)
  have h' := degree_base hp
  rw [deg,show dim (P.map (generic slots Ω)) = 0+1 from hdim] at h'
  apply count_cancel ss.scale
  simpa only [sum_const,card_univ,Fintype.card_unit,one_smul,List.replicate_zero] using
    h.trans_eq (congrArg (fun x : ℚ => x * ((C*C*G:ℕ):ℚ)) h')
end Iris71.Geo
end
end

/- AtlasAmplify71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "Gm" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable {J H : Ideal (MvPolynomial σ K)} {α β : (σ →₀ ℕ) → ℕ} {D W k m R r D' W' : ℕ}
variable {τ F : Type} [Field F] [Algebra K F]
local notation "B" => MvPolynomial τ F
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {P Q : Ideal (MvPolynomial τ F)}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable {y z : MvPolynomial τ F}
variable {α' β' : (τ →₀ ℕ) → ℕ}
theorem amplify_num (h : R*D < r*(D'+1)) (hq : r*(D+m) < q) :
    (q*R/r+1)*D+m < q*(D'+1) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=r)
  calc
    _ = (r*(q*R/r))*D + r*(D+m) := by ring
    _ < (q*R)*D + q := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)) hq
    _ = q*(R*D+1) := by ring
    _ ≤ q*(r*(D'+1)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
theorem amplify_choose (hp : 1 < p) (ha : R*D < r*(D'+1)) (hb : R*W < r*(W'+1))
    (m : ℕ) : ∃ n k : ℕ, (p^n-1)*R < k*r ∧ k*D+m < p^n*(D'+1) ∧ k*W+m < p^n*(W'+1) := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at ha;omega
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max (r*(D+m)) (r*(W+m))) hp
  refine ⟨n,p^n*R/r+1,?_,amplify_num ha ((le_max_left _ _).trans_lt hn),
    amplify_num hb ((le_max_right _ _).trans_lt hn)⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_right R (Nat.sub_le _ _))
  exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
theorem wt_unit_mul (hz : IsUnit g) (α : (σ →₀ ℕ) → ℕ) (f : A) : wt α (f*g) ≤ wt α f := by
  obtain ⟨c,_,rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hz
  apply Finset.sup_le
  intro a ha
  rw [mem_support_iff,mul_comm,coeff_C_mul] at ha
  exact le_sup (f:=α) (mem_support_iff.mpr (right_ne_zero_of_mul ha))
theorem Restriction.clear_pow (hπ : Restriction π) (hq : 0 < q) (x : B) :
    ∃ a b : A, π a = x * (π b)^q ∧ IsUnit (π b) := by
  obtain ⟨a,b,he,hu⟩ := hπ.2 x
  refine ⟨a*b^(q-1),b,?_,hu⟩
  rw [map_mul,he,map_pow,mul_assoc,← pow_succ',Nat.sub_add_cancel hq]
variable [Fintype σ] [IsAlgClosed K] [Fact p.Prime] [CharP K p]
variable {ι : Type} [Fintype ι] [Fintype τ]
variable {e : (τ ⊕ ι) ≃ σ}
local notation "π₀" => generic e K
local notation "F₀" => Param K ι
theorem Solves.bound (hw : ∀ i, 0 < w i) (h : Solves δ w u)
    (hd : u.card = dim (RingHom.ker δ))
    (ha : ∀ a b, α' (a+b) = α' a + α' b) (hb : ∀ a b, β' (a+b) = β' a + β' b)
    {P : Ideal (MvPolynomial τ (Param K ι))}
    (hc : ChartAt (generic e K).toRingHom (branch δ w) P)
    (hl : (p^n-1)*∑ i ∈ uᶜ, w i < t)
    (hf : covered α' β' D W (orderIdeal (generic e K).toRingHom (branch δ w) hc t) (π₀ (f^(p^n))))
    (hα : D < p^n*(D'+1)) (hβ : W < p^n*(W'+1)) :
    ∃ z b : A, f*b-z ∈ RingHom.ker δ ∧ IsUnit (π₀ b) ∧
      wt α' (π₀ z) ≤ D' ∧ wt β' (π₀ z) ≤ W' := by
  obtain ⟨x,hx,hu,hv⟩ := hf
  obtain ⟨a,b,he,hh⟩ := (restricted e K).clear_pow (pow_pos (Fact.out : Nat.Prime p).pos n) x
  have ho : WOrd w (atImage δ) (original L ((f*b)^(p^n)-a)) t := by
    apply order_back (restricted e K) hw hc
    rw [map_sub,mul_pow,map_mul,map_pow (generic e K) b,he,← sub_mul]
    exact Ideal.mul_mem_right _ _ hx
  have hd₁ := (wt_unit_mul (hh.pow (p^n)) α' x).trans hu
  have hd₂ := (wt_unit_mul (hh.pow (p^n)) β' x).trans hv
  rw [← he,wt_generic] at hd₁ hd₂
  have ke : ∀ d a, keep e (d+a) = keep e d + keep e a := by intros;ext;simp
  obtain ⟨z,hz,h₁,h₂⟩ := h.extract hw hd
    (α:=fun d => α' (keep e d)) (β:=fun d => β' (keep e d))
    (fun a b => by rw [ke,ha]) (fun a b => by rw [ke,hb]) ho hl
    (hd₁.trans_lt hα) (hd₂.trans_lt hβ)
  exact ⟨z,b,hz,hh,by rwa [wt_generic],by rwa [wt_generic]⟩
end Atlas71.Multi
end
end

/- AtlasCartier71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "Gm" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable {J H : Ideal (MvPolynomial σ K)} {α β : (σ →₀ ℕ) → ℕ} {D W k m R r D' W' : ℕ}
variable {τ F : Type} [Field F] [Algebra K F]
local notation "B" => MvPolynomial τ F
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {P Q : Ideal (MvPolynomial τ F)}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable {y z : MvPolynomial τ F}
variable {α' β' : (τ →₀ ℕ) → ℕ}
variable [Fintype σ] [IsAlgClosed K] [Fact p.Prime] [CharP K p]
variable {ι : Type} [Fintype ι] [Fintype τ]
variable {e : (τ ⊕ ι) ≃ σ}
local notation "π₀" => generic e K
local notation "F₀" => Param K ι
variable {N : Net K σ}
omit [Fintype σ] [Fintype τ] [Fintype ι] [Fact p.Prime] [IsAlgClosed K] [CharP K p] in
theorem Restriction.covered (hπ : Restriction π)
    (h : ∀ f : A, ∃ z b : A, f*b-z ∈ P.comap π ∧ IsUnit (π b) ∧
      wt α' (π z) ≤ D' ∧ wt β' (π z) ≤ W') (x : B) : covered α' β' D' W' P x := by
  obtain ⟨f,b,he,hb⟩ := hπ.2 x
  obtain ⟨z,c,hz,hc,h₁,h₂⟩ := h f
  obtain ⟨a,ha⟩ : ∃ a : B, (π b * π c) * a = 1 := isUnit_iff_exists_inv.mp (hb.mul hc)
  have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans ha⟩
  refine ⟨π z * a,?_,(wt_unit_mul hu _ _).trans h₁,(wt_unit_mul hu _ _).trans h₂⟩
  have hh := P.mul_mem_right a (show π (f*c-z) ∈ P from hz)
  rw [map_sub,map_mul,he,sub_mul,mul_assoc x, mul_assoc x,ha,mul_one] at hh
  exact hh
theorem Net.cartier (N : Net K σ) (hv : N.Valid p) (ht : t ≤ N.T)
    (ha : ∀ a b, α' (a+b) = α' a + α' b) (hb : ∀ a b, β' (a+b) = β' a + β' b)
    (hs : ∀ f ∈ N.V t, wt α' (π₀ f) ≤ D ∧ wt β' (π₀ f) ≤ W)
    {P : Ideal (MvPolynomial τ (Param K ι))} (hp : P.IsPrime) (h₀ : dim P = 0)
    (he : RingHom.ker δ = P.comap π₀)
    (h : Solves δ N.w u) (hd : u.card = dim (RingHom.ker δ))
    (hi : ∀ M : Ideal A, M.IsPrime → M < RingHom.ker δ → t ≤ N.top M)
    (hα : (∑ i ∈ uᶜ, N.w i)*D < (t-N.top (RingHom.ker δ))*(D'+1))
    (hβ : (∑ i ∈ uᶜ, N.w i)*W < (t-N.top (RingHom.ker δ))*(W'+1))
    (x : MvPolynomial τ F₀) : covered α' β' D' W' P x := by
  let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hπ := restricted e K
  have hc := hπ.chart N.bound hp he
  have hh := N.pinned hπ (P:=P) (t:=t) (by rwa [← he])
  obtain ⟨m,hm⟩ := lift_pin ha hb (D:=D) (W:=W) (by rintro _ ⟨f,hf,rfl⟩;exact hs f hf) hp h₀ hh
  obtain ⟨n,k,hk,hu,hw⟩ := amplify_choose (Fact.out : Nat.Prime p).one_lt hα hβ m
  let l := k*(t-N.top (RingHom.ker δ))
  have hl := sup_le (order_power hc (N.order_image hc hv ht) k) (order_depth hc l)
  apply hπ.covered _ x
  rw [← he]
  intro f
  apply h.bound N.bound hd ha hb hc hk _ hu hw
  obtain ⟨z,hz,h₁,h₂⟩ := hm k l (π₀ (f^(p^n)))
  exact ⟨z,hl hz,h₁,h₂⟩
end Atlas71.Multi
end
end

/- AtlasCartFrame71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {J : Ideal R} {N : Net Ω (Fin 5)} {G C d w j : ℕ}
variable {g : Decoders} {b : K} {Γ : Finset K} {h a e : ℕ}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 2) E] [IsScalarTower Ω (Generic 2) E]
variable {f : R →ₐ[Ω] E}
abbrev Jet3 := MvPolynomial (Fin 3) (Generic 2)
abbrev cartEval (f : R →ₐ[Ω] E) := aeval (R:=Generic 2)
    ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)]
theorem Fibre2.jet_map (hf : Fibre2 J f) (x : R) : cartEval f (generic slots Ω x) = f x := by
  have he : ((cartEval f).restrictScalars Ω).comp (generic slots Ω) = f := by
    ext i : 1
    rw [AlgHom.comp_apply,AlgHom.restrictScalars_apply]
    obtain ⟨i,rfl⟩ := slots.surjective i
    cases i with
    | inl i =>
      rw [generic_left,cartEval,MvPolynomial.aeval_X]
      fin_cases i <;> rfl
    | inr i =>
      change cartEval f (generic slots Ω (seedPoly slots Ω i)) = f (seedPoly slots Ω i)
      rw [generic_right,AlgHom.commutes,hf.seed]
  exact DFunLike.congr_fun he x
theorem Fibre2.frame_span (hf : Fibre2 J f)
    (hc : ∀ x : Jet3, covered (jetF threeSlots) (idxF threeSlots) d w
       (J.map (generic slots Ω)) x) :
    Submodule.span (Generic 2) (f '' (frame d w : Set R)) = ⊤ := by
  let U := Submodule.span (Generic 2) (f '' (frame d w : Set R))
  have hl : liftSystem (Generic 2) (generic slots Ω) (frame d w) ≤
      U.comap (cartEval f).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change cartEval f (generic slots Ω y) ∈ U
    rw [hf.jet_map]
    exact Submodule.subset_span ⟨y,hy,rfl⟩
  rw [frame,alignBoth.box_eq] at hl
  refine top_unique (fun y _ => ?_)
  obtain ⟨x,rfl⟩ := hf.full y
  obtain ⟨z,hz,h₁,h₂⟩ := hc x
  have hk : cartEval f x = cartEval f z := by
    rw [Height.generic_kernel slots hf.vanish hf.jet_map,RingHom.mem_ker,map_sub,sub_eq_zero] at hz
    exact hz
  change cartEval f x ∈ U
  rw [hk]
  exact hl ((box_mem threeSlots).mpr ⟨h₁,h₂,fun i => Fin.elim0 i⟩)
theorem cart_prune {σ K L : Type} [Field K] [Field L] [Algebra K L]
    [Fintype σ] [dec : DecidableEq σ] {δ : MvPolynomial σ K →ₐ[K] L} {u : Finset σ} {w : σ → ℕ}
    {i : σ} {f : MvPolynomial σ K} (S : Solves δ w u) (hw : ∀ j, 0 < w j)
    (hf : f ∈ RingHom.ker δ) (h₁ : MvPolynomial.pderiv i f ∉ RingHom.ker δ)
    (h₂ : ∀ j ∉ u, MvPolynomial.pderiv j f = 0) : Solves δ w (u.erase i) := by
  have he : dec = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  rw [he]; exact S.remove hw hf h₁ h₂
theorem Surface.normal_cost (hJ : Surface J) (q : Weigh N G C) :
    letI := hJ.prime
    ∃ u, Solves (geomPoint J) N.w u ∧ u.card = dim (RingHom.ker (geomPoint J)) ∧
      ∑ i ∈ uᶜ, N.w i ≤ G+2*C := by
  let := hJ.prime
  have hc : jetPlaces.card = 3 := by simp [jetPlaces]
  have hd : dim (RingHom.ker (geomPoint J)) = 2 := by rw [ker_geomPoint,hJ.size]
  obtain ⟨f,hf,i,hi,h₁,h₂⟩ := next_coord p7000 (RingHom.ker_isPrime (geomPoint J)) jetPlaces
    (by rw [hd,hc];decide)
  refine ⟨_,cart_prune (q.solves hJ.prime hJ.light) N.bound hf h₁ h₂,?_,?_⟩
  · rw [hd,card_erase_of_mem hi,hc]
  have hs : (jetPlaces.erase i)ᶜ = insert i ({3,4} : Finset (Fin 5)) := by
    ext k
    simp [jetPlaces]
    grind
  rw [hs,sum_insert (by simp [jetPlaces] at hi; simp;grind),sum_pair (by decide),q.first,q.second]
  have := q.high i
  omega
end Iris71.Geo
end
end

/- AtlasCartReading71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {J : Ideal R} {N : Net Ω (Fin 5)} {G C d w j : ℕ}
variable {g : Decoders} {b : K} {Γ : Finset K} {h a e : ℕ}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 2) E] [IsScalarTower Ω (Generic 2) E]
variable {f : R →ₐ[Ω] E}
variable {D : ℚ}
theorem cart_floors {r B : ℕ} (hB : 0 < B) (hD : 1 ≤ D)
    (hc : (B:ℚ)*88024 ≤ (r:ℚ)*D) :
    ∃ d w : ℕ, 1 ≤ d ∧ (d:ℚ) ≤ D ∧ 88024*(w:ℚ) ≤ 28896*D ∧
    B*88021 < r*(d+1) ∧ B*28892 < r*(w+1) := by
  have hr : 0 < (r:ℚ) := by
    by_contra! hn
    have : 0 < (B:ℚ) := by exact_mod_cast hB
    linarith only [hc,this,mul_nonpos_of_nonpos_of_nonneg hn (by linarith : 0 ≤ D)]
  refine ⟨⌊D⌋₊,⌊28896*D/88024⌋₊,Nat.le_floor (by simpa using hD),
    Nat.floor_le (by linarith),?_,?_,?_⟩
  · have h := Nat.floor_le (show 0 ≤ 28896*D/88024 by linarith)
    linarith only [h]
  · have h := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one D) hr
    have hu : (B:ℚ)*88021 < (r:ℚ)*(⌊D⌋₊+1:ℚ) := by linarith only [h,hc,Nat.cast_nonneg (α:=ℚ) B]
    exact_mod_cast hu
  · have h := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (28896*D/88024)) hr
    have hu : (B:ℚ)*28892 < (r:ℚ)*(⌊28896*D/88024⌋₊+1:ℚ) := by
      linarith only [h,hc,Nat.cast_nonneg (α:=ℚ) B]
    exact_mod_cast hu
theorem Surface.represent (hJ : Surface J) (q : Weigh N G C) (ht : j ≤ N.T)
    (hs : N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hi : ∀ M : Ideal R, M.IsPrime → M < J → j ≤ N.top M)
    (hα : (G+2*C)*88021 < (j-N.top J)*(d+1))
    (hβ : (G+2*C)*28892 < (j-N.top J)*(w+1)) :
    ∀ x : Jet3, covered (jetF threeSlots) (idxF threeSlots) d w (J.map (generic slots Ω)) x := by
  let := hJ.prime
  obtain ⟨u,hu,hd,hc⟩ := hJ.normal_cost q
  have de : (instDecidableEqFin 5) = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  rw [de] at hc
  obtain ⟨hp,he⟩ := generic_prime slots hJ.prime (independent_slots hJ.seeds)
  have h₀ := Height.generic_zero slots hJ.prime (independent_slots hJ.seeds) (by simp [hJ.size])
  have hδ : RingHom.ker (geomPoint J) = (J.map (generic slots Ω)).comap (generic slots Ω) := by
    rw [ker_geomPoint,he]
  refine N.cartier q.valid ht (jetF_add threeSlots) (idxF_add threeSlots) (D:=88021) (W:=28892)
    ?_ hp h₀ hδ hu hd ?_ ?_ ?_
  · intro f hf
    have hz := (box_mem threeSlots).mp (alignBoth.box_le hs (change_mem (Generic 2) (generic slots Ω) hf))
    exact ⟨hz.1,hz.2.1⟩
  · rwa [ker_geomPoint]
  · rw [ker_geomPoint]
    exact (Nat.mul_le_mul_right _ hc).trans_lt hα
  · rw [ker_geomPoint]
    exact (Nat.mul_le_mul_right _ hc).trans_lt hβ
theorem Surface.reading (hJ : Surface J) (q : Weigh N G C) (ht : j ≤ N.T)
    (hs : N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hi : ∀ M : Ideal R, M.IsPrime → M < J → j ≤ N.top M)
    (hD : 1 ≤ D) (hc : ((G+2*C:ℕ):ℚ)*88024 ≤ ((j-N.top J:ℕ):ℚ)*D) :
    Reading J D := by
  have hB : 0 < G+2*C := by have := q.pos;omega
  obtain ⟨d,w,h₁,hd,hw,hα,hβ⟩ := cart_floors hB hD hc
  exact ⟨fun _ _ _ _ _ _ _ hf =>
    ⟨d,w,h₁,hd,hw,hf.frame_span (hJ.represent q ht hs hi hα hβ)⟩⟩
end Iris71.Geo
end
end
end AgMerge_Sky044

section AgMerge_Sky045
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasClock71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
def start : ℚ := val 250000
def middle : ℚ := val 820000
def stopAt : ℚ := val 5310000
structure Schedule (p : Parameters) (c : Phase) (E : ℚ) : Prop where
  minimum : val 12238600 ≤ val p.mass
  first : val 5698460 ≤ val p.gap
  high : E ≤ Dual.E₁
  price : c.L ≤ 72936
  frame : Dual.Frame c E
  cap : ∀ {x : ℚ} {rows : Layers (val p.mass)}, Pressure rows start (val p.gap) Dual.gap x → x ≤ (8477/200)
theorem sched880 : Schedule params880 Dual.first Dual.E₁ :=
  by
  refine ⟨le_rfl,Dual.val_le.mpr (by decide),le_rfl,by decide,Dual.frame_first,?_⟩
  intro x rows hx
  rw [show Dual.gap = val 205000 by norm_num [Dual.gap,Dual.val,Dual.unit,Certificate.rat]] at hx
  exact (cap880 hx).le.trans (by norm_num [Certificate.rat])
theorem schedBase : Schedule paramsBase Dual.first Dual.E₁ :=
  by
  refine ⟨le_rfl,Dual.val_le.mpr (by decide),le_rfl,by decide,Dual.frame_first,?_⟩
  intro x rows hx
  rw [show Dual.gap = val 205000 by norm_num [Dual.gap,Dual.val,Dual.unit,Certificate.rat]] at hx
  exact (capBase hx).le.trans (by norm_num [Certificate.rat])
theorem sched1080 : Schedule params1080 Dual.second Dual.E₂ :=
  by
  refine ⟨Dual.val_le.mpr (by decide),Dual.val_le.mpr (by decide),by norm_num [Dual.E₁,Dual.E₂],
    by decide,Dual.frame_second,?_⟩
  intro x rows hx
  rw [show Dual.gap = val 205000 by norm_num [Dual.gap,Dual.val,Dual.unit,Certificate.rat]] at hx
  exact (cap1080 hx).le.trans (by norm_num [Certificate.rat])
theorem Survey.bottom (ss : Survey N G C E p tab) : val p.mass ≤ age N C ⊥ := by
  have hh : tab.Width (strip 1 0) (age N C ⊥) := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) ss.scale.fac.le
    intro i hi hr
    rw [strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,q⟩ := ss.five.layer i hi hr
    rw [← he,age]
    apply div_le_div_of_nonneg_right _ ss.scale.fac.le
    apply Nat.cast_le.mpr
    by_contra! hn
    have hzero : N.V t = ⊥ :=
      bot_unique fun _ hf => by have hv := N.vanish ht hn hf; rw [Submodule.mem_bot] at hv ⊢;exact hv
    apply q.pos
    rw [hzero,show liftSystem Ω (AlgHom.id Ω R) ⊥ = ⊥ by simp [liftSystem]]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  simpa using tab.integrate (N:=1) (by decide) (x:=fun _ => age N C ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem low_dim (hp : P.IsPrime) (hn : P ≠ ⊥) : dim P ≤ 4 := by
  have ht := dim_strict (inferInstance : (⊥ : Ideal R).IsPrime) (bot_lt_iff_ne_bot.mpr hn) hp.ne_top
  rw [dim_zero_ideal,Fintype.card_fin] at ht
  omega
theorem under_top (hp : P.IsPrime) (hd : dim P ≤ 4) :
    ∃ j, j ≤ N.T ∧ (∀ J : Ideal R, J.IsPrime → J < P → j ≤ N.top J) ∧
    ∃ J : Ideal R, J.IsPrime ∧ J < P ∧ j = N.top J := by
  have hb : ⊥ < P := bot_lt_iff_ne_bot.mpr (by
    intro he;rw [he,dim_zero_ideal,Fintype.card_fin] at hd;omega)
  have hs : ∃ j, ∃ J : Ideal R, J.IsPrime ∧ J < P ∧ j = N.top J :=
    ⟨_,⊥,inferInstance,hb,rfl⟩
  obtain ⟨J,hj,hj',he⟩ := Nat.find_spec hs
  exact ⟨Nat.find hs,he.trans_le (N.top_le _),fun M hm hl => Nat.find_min' hs ⟨M,hm,hl,rfl⟩,
    J,hj,hj',he⟩
theorem Survey.deep (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hu : P.IsPrime) (hj : P < J) : τ ≤ age N C P := by
  by_cases hb : P = ⊥
  · rw [hb]
    exact hm.trans ((Dual.val_le.mpr (by decide : 5310000 ≤ 12238600)).trans (sd.minimum.trans ss.bottom))
  have h₀ := low_dim hu hb
  have h₁ := dim_strict hu hj hp.prime.ne_top
  rw [hp.size] at h₁
  rcases (show dim P = 3 ∨ dim P = 4 by omega) with he|he
  · exact le_trans (by linarith : τ ≤ start+(τ-start)) (hl.2.2.1 P hu hj he)
  apply le_trans _ (hl.2.1 P hu hj he)
  exact hm.trans (le_trans (show stopAt ≤ start+val 5698460 by
    norm_num [stopAt,start,Dual.val,Dual.unit,Certificate.rat]) (add_le_add_right sd.first _))
theorem Survey.reading (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle < τ) : Reading J (cartDegree E τ) := by
  obtain ⟨j,hj,hi,M,hM,hlt,he⟩ := under_top (N:=N) hp.prime (by rw [hp.size];decide)
  have ha : τ ≤ (j:ℚ)/unitC C := he.symm ▸ ss.deep sd hp hl hm hM hlt
  have hb : τ-start ≤ ((j-N.top J:ℕ):ℚ)/unitC C :=
    division_gap ss.scale.fac ha (show age N C J ≤ start from hl.1)
  have hu : 0 < τ-start := sub_pos.mpr (lt_trans (show start < middle by norm_num [start,middle,Dual.val,Dual.unit,Certificate.rat]) hn)
  have hd : 1 ≤ cartDegree E τ := by
    apply (le_div_iff₀ hu).mpr
    have hh : stopAt < 1 := by norm_num [stopAt,Dual.val,Dual.unit,Certificate.rat]
    have hz : 0 ≤ start := Dual.val_nn _
    linarith only [hm,hh,hz,ss.scale.large]
  apply hp.reading ss.weights hj (ss.box _) hi hd
  have heq : ((G+2*C:ℕ):ℚ)*88024 = (E+2)*unitC C := by
    push_cast
    rw [ss.scale.ratio,Atlas71.Physical.factor]
    ring
  rw [heq,cartDegree,← mul_div_assoc]
  apply (le_div_iff₀ hu).mpr
  have hx := (le_div_iff₀ ss.scale.fac).mp hb
  have he := ss.scale.large
  change (E+2)*unitC C*(τ-start) ≤ _
  convert mul_le_mul_of_nonneg_right hx (show 0 ≤ E+2 by linarith) using 1
  ring
end Iris71.Geo
end
end

/- IrisCurveGrid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Rect
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable {D E : Type} [Field D] [Field E] [Algebra D E]
variable {d w : ℕ} {F : D[X][Y]}
def columns (α β : E) (d w : ℕ) (i : ↥(shape d w)) : E := α^i.val.2 * β^i.val.1
theorem eval_columns (α β : E) (c : ↥(shape d w) → D) :
    evalGrid D α β d w c = ∑ j, c j • columns α β d w j := by
  change aevalAeval α β (∑ j, monomial j.val.1 (monomial j.val.2 (c j))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]
  simp [columns,Algebra.smul_def,mul_assoc]
theorem span_columns (D : Type) [Field D] [Algebra D E] (α β : E) (d w : ℕ) :
    span D (Set.range (columns α β d w)) = (evalGrid D α β d w).range := by
  classical
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.single i 1,by rw [eval_columns];simp [Pi.single_apply]⟩
  · rintro _ ⟨c,rfl⟩
    rw [eval_columns]
    exact Submodule.sum_mem _ (fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self _)))
theorem Grid.has_coeff (h : Iris71.Rect.Grid F d w) (hF : F ≠ 0) :
    ∃ i, sample d w 0 0 F i ≠ 0 := by
  by_contra! ht
  exact hF (h.read_zero (funext ht))
theorem Grid.relation (h : Iris71.Rect.Grid F d w) (α β : E) :
    ∑ j, sample d w 0 0 F j • columns α β d w j = aevalAeval α β F := by
  rw [← eval_columns]
  exact congrArg (aevalAeval α β) h.rebuild
end Iris71.Rect
end
end

/- IrisCurveRows -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial
variable {D E L ι : Type} [Field D] [Field E] [Field L] [Fintype ι]
variable [Algebra D E] [Algebra D L] [Module.Finite D E] [Algebra.IsSeparable D E]
variable {v : ι → E}
theorem span_rows (L : Type) [Field L] [Algebra D L] [Module.Finite D L]
    [IsNormalClosure D E L] (hv : LinearIndependent D v) :
    span L (Set.range (fun f : E →ₐ[D] L => fun i => f (v i))) = ⊤ := by
  classical
  have ht : span L (Set.range (AlgHom.toLinearMap : (E →ₐ[D] L) → E →ₗ[D] L)) = ⊤ := by
    apply (linearIndependent_algHom_toLinearMap D E L).span_eq_top_of_card_eq_finrank'
    rw [Module.finrank_linearMap_self,AlgHom.card_of_splits D E L (fun x => IsNormalClosure.splits x)]
  let p : (E →ₗ[D] L) →ₗ[L] (ι → L) :=
    { toFun := fun f i => f (v i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : Function.Surjective p := by
    intro w
    let b := Basis.span hv
    obtain ⟨g,hg⟩ := (b.constr D w).exists_extend
    refine ⟨g,?_⟩
    funext i
    have hh := DFunLike.congr_fun hg (b i)
    rw [Basis.constr_basis,LinearMap.comp_apply] at hh
    change g (v i) = w i
    simpa only [Submodule.subtype_apply,b,Basis.coe_span_apply] using hh
  have hmap := congrArg (Submodule.map p) ht
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,LinearMap.range_eq_top.mpr hs] at hmap
  exact hmap
theorem conjugate_rows (L : Type) [Field L] [Algebra D L] [Module.Finite D L]
    [IsNormalClosure D E L] [DecidableEq ι] (hv : LinearIndependent D v) :
    ∃ f : ι → E →ₐ[D] L, (Matrix.of fun i j => f i (v j)).det ≠ 0 := by
  classical
  let U := Set.range (fun f : E →ₐ[D] L => fun i => f (v i))
  have hU : finrank L (span L U) = Fintype.card ι := by
    rw [show span L U = ⊤ from span_rows L hv,finrank_top,Module.finrank_pi]
  obtain ⟨u,hu,_,hi⟩ := exists_fun_fin_finrank_span_eq L U
  choose f hf using hu
  let e := Fintype.equivFinOfCardEq hU.symm
  refine ⟨f ∘ e,?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
  have he : (Matrix.of fun i j => (f ∘ e) i (v j)).row = u ∘ e :=
    funext fun i => hf (e i)
  rw [he]
  exact hi.comp e e.injective
theorem with_normal (D E : Type) [Field D] [Field E] [Algebra D E] [Module.Finite D E]
    {Q : Prop} (h : ∀ (L : Type) [Field L] [Algebra D L] [Module.Finite D L]
        [IsNormalClosure D E L], Q) : Q := by
  let L := AlgebraicClosure D
  let : Nonempty (E →ₐ[D] L) := ⟨IsAlgClosed.lift⟩
  exact h (IntermediateField.normalClosure D E L)
end Iris71.Height
end
end

/- IrisCurveMinors -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Matrix
variable {k D E L ι : Type} [Field k] [Field D] [Field E] [Field L]
variable [Fintype ι] [DecidableEq ι] [Algebra k E] [Algebra k L]
variable [Algebra D E] [Algebra D L]
variable {v : ι → E} {c : ι → D} {i : ι}
theorem delete_independent (hi : c i ≠ 0) (hz : ∑ j, c j • v j = 0)
    (hr : finrank D (span D (Set.range v)) = Fintype.card ι - 1) :
    LinearIndependent D (fun j : {j // j ≠ i} => v j.val) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,add_eq_zero_iff_eq_neg] at hz
  let W := span D (Set.range (fun j : {j // j ≠ i} => v j.val))
  have hm : ∀ j, v j ∈ W := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [← inv_smul_smul₀ hi (v i),hz]
      exact W.smul_mem _ (W.neg_mem (W.sum_mem fun l _ => W.smul_mem _
        (subset_span (Set.mem_range_self l))))
    exact subset_span ⟨⟨j,hj⟩,rfl⟩
  have he : W = span D (Set.range v) := by
    refine le_antisymm (span_mono ?_) (span_le.mpr fun _ ⟨j,h⟩ => h ▸ hm j)
    rintro _ ⟨j,rfl⟩
    exact ⟨j.val,rfl⟩
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card {j // j ≠ i} = finrank D W
  rw [he,hr]
  exact (Fintype.card_subtype_compl (fun j => j = i)).trans
    (congrArg _ (Fintype.card_subtype_eq i))
theorem cramer_mem {W : ι → Submodule k L} {M : Matrix ι ι L} {u y : ι → L}
    (hm : ∀ i j, M i j ∈ W i) (hy : ∀ i, y i ∈ W i) (hu : M *ᵥ u = y) (j : ι) :
    M.det * u j ∈ ∏ i, W i := by
  have hh : M.cramer y = M.det • u := by
    rw [← hu,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  change (M.det • u) j ∈ _
  rw [← hh,cramer_apply]
  apply det_mem
  intro i l
  by_cases hl : l = j
  · rw [hl,updateCol_self];exact hy i
  · rw [updateCol_ne hl];exact hm i l
variable [Algebra k D] [IsScalarTower k D E] [IsScalarTower k D L]
variable [Module.Finite D E] [Module.Finite D L] [Algebra.IsSeparable D E] [IsNormalClosure D E L]
variable {A : Submodule k E} {d : ℕ}
theorem Growth.minors (L : Type) [Field L] [Algebra k L] [Algebra D L] [IsScalarTower k D L]
    [Module.Finite D L] [IsNormalClosure D E L]
    (g : Growth A d) (hi : c i ≠ 0) (hz : ∑ j, c j • v j = 0)
    (hr : finrank D (span D (Set.range v)) = Fintype.card ι - 1) (hv : ∀ j, v j ∈ A) :
    ∃ (B : Submodule k L) (t : L), t ≠ 0 ∧
      Growth B ((Fintype.card ι - 1)*(d*(finrank D L / finrank D E))) ∧
      ∀ j, t*algebraMap D L (c j) ∈ B := by
  obtain ⟨f,hf⟩ := conjugate_rows L (delete_independent hi hz hr)
  let M := Matrix.of (fun u (j : {j // j ≠ i}) => f u (v j.val))
  let W := fun u => A.map ((f u).restrictScalars k).toLinearMap
  let y := fun u => -f u (v i)
  let e := algebraMap D L (c i)
  have he : e ≠ 0 := (map_ne_zero _).mpr hi
  have hw (u : {j // j ≠ i}) (j : ι) : f u (v j) ∈ W u := ⟨_,hv j,rfl⟩
  have hm (u j : {j // j ≠ i}) : M u j ∈ W u := hw u _
  have hu : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 :=
    (Fintype.card_subtype_compl (fun j => j = i)).trans
      (congrArg _ (Fintype.card_subtype_eq i))
  refine ⟨∏ u, W u, M.det*e⁻¹,mul_ne_zero hf (inv_ne_zero he),?_,?_⟩
  · rw [← hu];exact g.conjugate_product f
  intro j
  by_cases hj : j = i
  · rw [hj,mul_assoc,show algebraMap D L (c i) = e from rfl,inv_mul_cancel₀ he,mul_one]
    exact det_mem hm
  let z := fun j : {j // j ≠ i} => e⁻¹ * algebraMap D L (c j.val)
  have hz' : M *ᵥ z = y := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i,add_comm,add_eq_zero_iff_eq_neg] at hz
    funext u
    have hh := DFunLike.congr_arg (f u) hz
    rw [map_sum,map_neg,map_smul,Algebra.smul_def] at hh
    simp only [Algebra.smul_def,map_mul,AlgHom.commutes] at hh
    rw [mulVec,dotProduct]
    calc
      _ = e⁻¹*∑ l : {j // j ≠ i}, algebraMap D L (c l.val)*f u (v l.val) := by
        rw [Finset.mul_sum];exact Finset.sum_congr rfl fun l _ =>
          show f u (v l.val)*(e⁻¹*algebraMap D L (c l.val)) = _ by ring
      _ = y u := by unfold e;rw [hh,mul_neg,inv_mul_cancel_left₀ he]
  rw [mul_assoc]
  exact cramer_mem hm (fun u => (W u).neg_mem (hw _ _)) hz' ⟨j,hj⟩
end Iris71.Height
end
end

/- IrisCurveEstimate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D L ι : Type} [Field k] [Field D] [Field L] [Fintype ι]
variable [Algebra k D] [Algebra k L] [Algebra D L] [IsScalarTower k D L]
variable [Module.Finite D L] {x : D} {a : L} {A : Submodule k L} {d e : ℕ} {P : ι → k[X]}
theorem slope_bound (C n m : ℕ) (h : ∀ u : ℕ, (u+1)*n ≤ u*m+C) : n ≤ m := by
  by_contra! hn
  have hh := h (C+1)
  rw [Nat.succ_mul (C+1)] at hh
  have hm := Nat.mul_le_mul_left (C+1) hn
  rw [Nat.mul_succ] at hm
  omega
theorem Growth.lower (g : Growth A e) (hx : Transcendental k x)
    (h : Ideal.span (Set.range P) = ⊤) (i : ι) (hd : d = (P i).natDegree)
    (hb : ∀ j, (P j).natDegree ≤ d) (ha : a ≠ 0)
    (hm : ∀ j, a*aeval (algebraMap D L x) (P j) ∈ A) :
    d*finrank D L ≤ e := by
  by_cases hp : d = 0
  · simp [hp]
  let s := algebraMap D L x
  let b := Module.finBasis D L
  let V := span k (Set.range b)
  have hv : V.FG := fg_span (Set.finite_range b)
  have hh : Free k s V (finrank D L) := free_basis hx b.linearIndependent
    (fun i => subset_span (Set.mem_range_self _))
  have hw := (seg_fg k s d).mul hv
  obtain ⟨C,hC⟩ := g.bound _ hw
  apply slope_bound C
  intro m
  let q := (m+1)*d
  obtain ⟨v,hv',hv₀⟩ := hh q
  have hl : span k (Set.range v) ≤ V*seg k s q := span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ hv₀ i
  have hm' : span k {a^m} * (V*seg k s q) ≤ A^m*(seg k s d*V) := by
    rw [mul_comm V,← mul_assoc,← mul_assoc]
    exact mul_le.mpr fun _ hy _ hz =>
      mul_mem_mul (tuple_span h i hd (Nat.pos_of_ne_zero hp) hb hm m hy) hz
  let := Module.Finite.iff_fg.mpr (hv.mul (seg_fg k s q))
  let := Module.Finite.iff_fg.mpr ((g.finite.pow m).mul hw)
  have hu := (finrank_mono hm').trans (hC m)
  rw [translate_rank (pow_ne_zero m ha)] at hu
  have hs := (finrank_mono hl).trans hu
  rw [finrank_span_eq_card hv',Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hs
  rw [← Nat.mul_assoc,Nat.mul_comm _ (finrank D L)]
  exact hs
end Iris71.Height
end
end

/- IrisCurveDelta -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D E ι : Type} [Field k] [Field D] [Field E] [Fintype ι]
variable [Algebra k D] [Algebra k E] [Algebra D E] [IsScalarTower k D E]
variable [Module.Finite D E] [Algebra.IsSeparable D E]
variable {x : D} {d : ℕ} {A : Submodule k E} {c : ι → D} {v : ι → E} {i : ι}
theorem clear_ratio {δ m n d r : ℕ} (hp : 0 < m) (h : δ*m ≤ r*(d*(m/n))) :
    δ*n ≤ r*d := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = δ*m*n := by ring
    _ ≤ r*(d*(m/n))*n := Nat.mul_le_mul_right _ h
    _ = r*d*(m/n*n) := by ring
    _ ≤ r*d*m := Nat.mul_le_mul_left _ (Nat.div_mul_le_self m n)
theorem Growth.delta (g : Growth A d) (hx : Transcendental k x) (hf : Fractions k D x)
    (hi : c i ≠ 0) (hz : ∑ j, c j • v j = 0)
    (hr : finrank D (span D (Set.range v)) = Fintype.card ι - 1) (hv : ∀ j, v j ∈ A) :
    ∃ (a : D) (Q : ι → k[X]) (δ : ℕ), a ≠ 0 ∧
      (∀ j, aeval x (Q j) = a*c j) ∧ (∀ j, (Q j).natDegree ≤ δ) ∧
      δ*finrank D E ≤ (Fintype.card ι - 1)*d := by
  classical
  obtain ⟨a,Q,ha,hp,hQ⟩ := primitive_tuple hx hf hi
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => (Q j).natDegree)
    ⟨i,Finset.mem_univ _⟩
  have hb (l : ι) : (Q l).natDegree ≤ (Q j).natDegree := hj l (Finset.mem_univ _)
  refine ⟨a,Q,_,ha,hQ,hb,?_⟩
  apply with_normal D E
  intro L _ _ _ _
  let : Algebra k L := ((algebraMap D L).comp (algebraMap k D)).toAlgebra
  let : IsScalarTower k D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨B,t,ht,g',hB⟩ := g.minors L hi hz hr hv
  apply clear_ratio (m:=finrank D L) finrank_pos
  apply g'.lower hx hp j rfl hb (a:=t*(algebraMap D L a)⁻¹)
    (mul_ne_zero ht (inv_ne_zero ((map_ne_zero (algebraMap D L)).mpr ha)))
  intro l
  let e := IsScalarTower.toAlgHom k D L
  change t * (e a)⁻¹ * aeval (e x) (Q l) ∈ B
  rw [aeval_algHom_apply,hQ,map_mul,mul_assoc,inv_mul_cancel_left₀ ((map_ne_zero e).mpr ha)]
  exact hB l
end Iris71.Height
end
end

/- IrisCurveSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent Iris71.Rect
open scoped Polynomial.Bivariate
variable {k D E : Type} [Field k] [Field D] [Field E] [Algebra D E] [Module.Finite D E]
theorem finite_separable {p : ℕ} [CharP D p] (hp : finrank D E < p) : Algebra.IsSeparable D E := by
  constructor
  intro y
  have hi := IsIntegral.of_finite D y
  apply (separable_iff_derivative_ne_zero (minpoly.irreducible hi)).mpr
  intro hz
  let f := minpoly D y
  have hn : 0 < f.natDegree := minpoly.natDegree_pos hi
  have h₀ := congrArg (fun g : D[X] => g.coeff (f.natDegree-1)) hz
  change (derivative f).coeff _ = (0:D[X]).coeff _ at h₀
  rw [coeff_derivative,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn,← leadingCoeff,
    (show f.Monic from minpoly.monic hi),one_mul,coeff_zero] at h₀
  exact ((minpoly.natDegree_le y).trans_lt hp).not_ge
    (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff D p _).mp h₀))
variable [Algebra k D] [Algebra k E] [IsScalarTower k D E]
variable {x : D} {d w m : ℕ} {A : Submodule k E} {α β : E} {F : D[X][Y]}
theorem Growth.equation [Algebra.IsSeparable D E]
    (g : Growth A m) (hx : Transcendental k x) (hf : Fractions k D x)
    (hF : F ≠ 0) (hg : Iris71.Rect.Grid F d w) (hz : aevalAeval α β F = 0)
    (hr : finrank D (evalGrid D α β d w).range = d*w+d+w)
    (hv : ∀ j, columns α β d w j ∈ A) :
    ∃ (a : D) (Q : ↥(shape d w) → k[X]) (δ : ℕ), a ≠ 0 ∧
      (∀ j, aeval x (Q j) = a*sample d w 0 0 F j) ∧ (∀ j, (Q j).natDegree ≤ δ) ∧
      δ*finrank D E ≤ (d*w+d+w)*m := by
  obtain ⟨i,hi⟩ := hg.has_coeff hF
  have h₁ : Fintype.card ↥(shape d w) - 1 = d*w+d+w := by
    rw [Fintype.card_coe,shape_card,show (w+1)*(d+1)=d*w+d+w+1 by ring,Nat.add_sub_cancel]
  rw [← span_columns,← h₁] at hr
  rw [← h₁]
  exact g.delta hx hf hi ((hg.relation α β).trans hz) hr hv
end Iris71.Height
end
end

/- IrisPair -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Pair
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
variable {α β : E} {x y : F} {e : F →ₐ[k] E}
theorem via (k : Type) [Field k] [Algebra k E] [Module.Finite k E] (α β : E) {Q : Prop}
    (h : ∀ (F : Type) [Field F] [Algebra k F] [Module.Finite k F] (e : F →ₐ[k] E) (x y : F),
      e x = α → e y = β → Algebra.adjoin k ({x,y} : Set F) = ⊤ → Q) : Q := by
  let F := IntermediateField.adjoin k ({α,β} : Set E)
  let x : F := ⟨α,IntermediateField.subset_adjoin k _ (by simp)⟩
  let y : F := ⟨β,IntermediateField.subset_adjoin k _ (by simp)⟩
  let e := F.val
  apply h F e x y rfl rfl
  apply top_unique
  intro z _
  have hz : e z ∈ Algebra.adjoin k ({α,β} : Set E) := by
    rw [← IntermediateField.adjoin_toSubalgebra]
    exact z.property
  have hmap : (Algebra.adjoin k ({x,y} : Set F)).map e = Algebra.adjoin k ({α,β} : Set E) := by
    rw [AlgHom.map_adjoin,Set.image_insert_eq,Set.image_singleton]
    rfl
  rw [← hmap] at hz
  obtain ⟨z',hz',he⟩ := hz
  exact (e.injective he) ▸ hz'
theorem eval_pair (e : F →ₐ[k] E) (x y : F) (p : k[X][Y]) :
    e (aevalAeval x y p) = aevalAeval (e x) (e y) p := by
  have hh : e.comp (aevalAeval x y) = aevalAeval (e x) (e y) := by
    ext <;> simp
  exact DFunLike.congr_fun hh p
theorem rect_spans (e : F →ₐ[k] E) {a j : ℕ} (h : Rect.support k x y a j = ⊤) :
    ∀ z ∈ Algebra.adjoin k ({e x,e y} : Set E), z ∈ Rect.support k (e x) (e y) a j := by
  have hle : Rect.support k x y a j ≤ (Rect.support k (e x) (e y) a j).comap e.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i,r,hi,hr,rfl⟩
    exact subset_span ⟨i,r,hi,hr,by simp⟩
  have ht : Algebra.adjoin k ({e x,e y} : Set E) ≤ e.range :=
    Algebra.adjoin_le (by simp [Set.insert_subset_iff,Set.singleton_subset_iff])
  intro z hz
  obtain ⟨w,rfl⟩ := ht hz
  exact hle (show w ∈ Rect.support k x y a j by rw [h];trivial)
theorem plane_spans (e : F →ₐ[k] E) {a j : ℕ} (h : Plane.support k x y a j = ⊤) :
    ∀ z ∈ Algebra.adjoin k ({e x,e y} : Set E), z ∈ Plane.support k (e x) (e y) a j := by
  have hle : Plane.support k x y a j ≤ (Plane.support k (e x) (e y) a j).comap e.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i,r,hi,hr,rfl⟩
    exact subset_span ⟨i,r,hi,hr,by simp⟩
  have ht : Algebra.adjoin k ({e x,e y} : Set E) ≤ e.range :=
    Algebra.adjoin_le (by simp [Set.insert_subset_iff,Set.singleton_subset_iff])
  intro z hz
  obtain ⟨w,rfl⟩ := ht hz
  exact hle (show w ∈ Plane.support k x y a j by rw [h];trivial)
theorem seed_degree {P : k[X][Y]} (hp : P ≠ 0) (h : aevalAeval x y P = 0)
    (hz : P.natDegree = 0) :
    (minpoly k x).natDegree ≤ Rect.horizontal P := by
  have he := eq_C_of_natDegree_eq_zero hz
  have hn : P.coeff 0 ≠ 0 := by
    intro ha
    exact hp (he.trans (by rw [ha,map_zero]))
  have ht : aeval x (P.coeff 0) = 0 := by
    rw [he] at h
    simpa using h
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ ht) hn).trans (Rect.horizontal_coeff _ _)
theorem value_degree {P : k[X][Y]} (hp : P ≠ 0) (h : aevalAeval x y P = 0)
    (hz : Rect.horizontal P = 0) :
    (minpoly k y).natDegree ≤ P.natDegree := by
  have h' : aevalAeval y x (Bivariate.swap P) = 0 := by
    rw [Bivariate.aevalAeval_swap,h]
  simpa [Rect.horizontal,Bivariate.swap_swap_apply] using seed_degree (by simpa using hp) h' hz
end Iris71.Pair
end
end

/- IrisGeoTest -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Census (Rectangle)
open MvPolynomial (aeval)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
structure Marked (J : Ideal R) (G : Decoders) (w : K) (Γ : Finset K) : Prop where
  prime : J.IsPrime
  size : dim J = 1
  seed : Nonconstant J 3
  value : Nonconstant J 0
  reverse : Nonconstant J 4
  small : lineN J < p7000
  samples : On G w J Γ
  input : ∃ t h, Packet G w t h ∧ 980 ≤ h ∧ h ≤ 5433 ∧ Γ ⊆ t
theorem Marked.nonnegative (h : Marked J G w Γ) :
    0 ≤ lineH J ∧ 0 ≤ lineR J := by
  constructor
  · exact div_nonneg (mixed_nonneg (l:=[«Y»])
      (by simpa [ProperList] using (show Good «Y» from box_good ..)) h.size.le) (by norm_num)
  · exact mixed_nonneg (l:=[T]) (by simpa [ProperList] using (show Good T from box_good ..)) h.size.le
section Pair
variable {D F : Type} [Field D] [Field F] [Algebra D E] [Algebra D F] {x y : F} {b : ℕ}
theorem rectangle_span (e : F →ₐ[D] E) (h : Rect.support D x y b 1000 = ⊤) :
    ∀ p, aeval (R:=D) ![e y,e x,0] p ∈ space D ![e y,e x,0] (Rectangle 1000 b) := by
  have hl : Rect.support D (e x) (e y) b 1000 ≤ space D ![e y,e x,0] (Rectangle 1000 b) := by
    apply span_le.mpr
    rintro z ⟨i,j,hi,hj,rfl⟩
    apply subset_span
    exact ⟨Finsupp.single 0 j+Finsupp.single 1 i,by simp [Rectangle,hj,hi],
      by simp [Physical.value,mul_comm]⟩
  intro p
  apply hl
  apply Pair.rect_spans e h
  have hn : aeval ![e y,e x,0] p ∈ Algebra.adjoin D (Set.range ![e y,e x,0]) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩
  refine Algebra.adjoin_le (s:=Set.range ![e y,e x,0]) ?_ hn
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
  · exact zero_mem _
end Pair
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked.scalar_price (h : Marked J G w Γ) (hf : Fibre J f)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ 1001) :
    (Γ.card : ℚ) ≤ 8900*lineH J := by
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  exact hf.scalar_price h.size.le h.value h.samples p hl hh hΓ h.small hs
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
theorem Marked.small_price (h : Marked J G w Γ) (hf : Fibre J f)
    (hy : e y = f (MvPolynomial.X 0)) (hs : finrank (Generic 1) F ≤ 1000) :
    (Γ.card : ℚ) ≤ 8900*lineH J := by
  apply h.scalar_price hf
  rw [← hy,minpoly.algHom_eq _ e.injective]
  exact (minpoly.natDegree_le y).trans (hs.trans (by decide))
theorem Marked.rect_price (h : Marked J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hs : Rect.support (Generic 1) x y (Rect.breadth 9 (finrank (Generic 1) F) 1000) 1000 = ⊤) :
    let b := Rect.breadth 9 (finrank (Generic 1) F) 1000
    (Γ.card : ℚ) ≤ 8900/1000 * (b*lineR J+1000*lineH J) := by
  intro b
  obtain ⟨h₀,h₁⟩ := h.nonnegative
  have hb : 0 ≤ (b:ℚ)*lineR J := mul_nonneg (Nat.cast_nonneg _) h₁
  by_cases he : b = 0
  · have hn := Census.test.cap (J:=1000) (by decide) (finrank (Generic 1) F)
    change _ ≤ ((b:ℚ)+2)*_ at hn
    rw [he] at hn
    have hh : (finrank (Generic 1) F : ℚ) ≤ 1000 := by norm_num at hn;linarith only [hn]
    linarith only [h.small_price hf hy (by exact_mod_cast hh),hb]
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  have hh' := rectangle_span e hs
  rw [hx,hy] at hh'
  have hh'' := hf.rectangle_price h.size.le h.value h.reverse h.samples p hl hh hΓ h.small
    (Nat.pos_of_ne_zero he) hh'
  linarith only [hh'',value_le h.size.le,hb,h₀]
end Iris71.Geo
end
end

/- IrisGeoDelta -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
theorem generic_char (n : ℕ) : CharP (Generic n) p7000 := by
  let g := (algebraMap Ω (Generic n)).comp (algebraMap BaseField Ω)
  constructor
  intro m
  rw [← CharP.cast_eq_zero_iff BaseField p7000 m,← map_eq_zero_iff g g.injective,map_natCast]
theorem rectangular_mem (f : R →ₐ[Ω] E) (w : K) (a j : ℕ) (i : ↥(shape a j)) :
    columns (conjugate f w) (f (MvPolynomial.X 0)) a j i ∈
      (T^a*U^j).map f.toLinearMap := by
  obtain ⟨ha,hj⟩ := mem_shape.mp i.property
  rw [Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
  apply mul_mem_mul
  · have ht : (1:E) ∈ T.map f.toLinearMap := ⟨_,(box_good ..).1,map_one f⟩
    exact Atlas71.pow_inc ht ha ((T.map f.toLinearMap).pow_mem_pow (conjugate_mem f w) _)
  · have hu : (1:E) ∈ U.map f.toLinearMap := ⟨_,(varied_good _).1,map_one f⟩
    exact Atlas71.pow_inc hu hj ((U.map f.toLinearMap).pow_mem_pow (value_mem f) _)
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.rect_growth (hf : Fibre J f) (hd : dim J ≤ 1) (a j : ℕ) :
    ∃ m : ℕ, Growth ((T^a*U^j).map f.toLinearMap) m ∧
      (m:ℚ) ≤ a*lineR J+j*lineH J := by
  let W := T^a*U^j
  have ht : Good T := box_good ..
  have hu : Good U := varied_good _
  have hw : Good W := (ht.pow a).mul (hu.pow j)
  have hh : mixed J [W] = ((symbol J [W]).toNat : ℚ) := by
    have hh := symbol_lower (l:=[W]) (I:=J) (by simpa [ProperList] using hw) hd
    unfold mixed
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hh]
  refine ⟨_,degree_growth hf.vanish hd hf.cover hw hh,?_⟩
  have hl : ProperList ([] : List System) := by simp [ProperList]
  rw [← hh,mixed_mul hl hd (ht.pow _) (hu.pow _),mixed_pow hl hd ht,mixed_pow hl hd hu]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (value_le hd) (Nat.cast_nonneg _))
theorem Marked.delta (h : Marked J G w Γ) (hf : Fibre J f)
    {P : Polynomial (Polynomial (Generic 1))} {a j : ℕ} (hP : P ≠ 0)
    (hg : Iris71.Rect.Grid P a j) (hz : Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P = 0)
    (hr : finrank (Generic 1) (evalGrid (Generic 1) (conjugate f w) (f (MvPolynomial.X 0)) a j).range =
      a*j+a+j) :
    ∃ (t : Generic 1) (Q : ↥(shape a j) → Polynomial Ω) (δ : ℕ), t ≠ 0 ∧
      (∀ i, Polynomial.aeval (parameter (label w)) (Q i) = t*sample a j 0 0 P i) ∧
      (∀ i, (Q i).natDegree ≤ δ) ∧
      (δ:ℚ)*finrank (Generic 1) E ≤ ((a:ℚ)*j+a+j)*((a:ℚ)*lineR J+j*lineH J) := by
  let : CharP (Generic 1) p7000 := generic_char 1
  have hn := h.small
  rw [hf.degree] at hn
  let : Algebra.IsSeparable (Generic 1) E := finite_separable (p:=p7000) (by exact_mod_cast hn)
  have hfrac : Descent.Fractions Ω (Generic 1) (parameter (label w)) := by
    exact fractions (E:=Generic 1) (label w)
  obtain ⟨m,hm,hm'⟩ := hf.rect_growth h.size.le a j
  obtain ⟨t,Q,δ,ht,hQ,hb,hh⟩ := hm.equation (trans (label w)) hfrac hP hg hz hr
    (rectangular_mem f w a j)
  refine ⟨t,Q,δ,ht,hQ,hb,?_⟩
  exact le_trans (by exact_mod_cast hh)
    (mul_le_mul_of_nonneg_left hm' (show 0 ≤ (a:ℚ)*j+a+j by positivity))
end Iris71.Geo
end
end

/- IrisCurveGraph -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Rect
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable {k D E : Type} [Field k] [Field D] [Field E] [Algebra k D] [Algebra k E]
variable {d w δ : ℕ} {F : D[X][Y]} {Q : ↥(shape d w) → k[X]}
theorem specialize_ne (h : Prime F) (hw : 0 < F.natDegree) (a : D) :
    F.map (evalRingHom a) ≠ 0 := by
  intro h₀
  have h₁ : C (Polynomial.X-C a) ∣ F := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    apply dvd_iff_isRoot.mpr
    have hh := congrArg (fun P : D[X] => P.coeff j) h₀
    simpa only [IsRoot.def,coeff_map,coe_evalRingHom,coeff_zero] using hh
  have hn := h.irreducible.dvd_iff.mp h₁
  rcases hn with hu|ha
  · exact not_isUnit_X_sub_C a (isUnit_C.mp hu)
  have hh := natDegree_le_of_dvd ha.dvd (show C (Polynomial.X-C a) ≠ 0 by exact fun h => X_sub_C_ne_zero a (C_eq_zero.mp h))
  rw [natDegree_C] at hh
  exact hw.not_ge hh
def specialize (p : ℕ) (Q : ↥(shape d w) → k[X]) : k[X][Y] :=
  ∑ i, monomial i.val.1 (Q i * (Polynomial.X^p)^i.val.2)
theorem specialize_grid (p : ℕ) (hb : ∀ i, (Q i).natDegree ≤ δ) :
    Grid (specialize p Q) (p*d+δ) w := by
  apply Grid.of_coeff
  intro i j hij
  unfold specialize
  rw [finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_eq_zero
  rintro ⟨⟨b,a⟩,h⟩ _
  obtain ⟨ha,hb'⟩ := mem_shape.mp h
  by_cases hj : j = b
  · subst b
    rw [coeff_monomial_same]
    apply coeff_eq_zero_of_natDegree_lt
    apply natDegree_mul_le.trans_lt
    rw [← pow_mul,natDegree_X_pow]
    have h₀ := hb ⟨⟨j,a⟩,h⟩
    have h₁ := Nat.mul_le_mul_left p ha
    change (Q ⟨⟨j,a⟩,h⟩).natDegree+p*a < i
    omega
  rw [coeff_monomial_of_ne _ hj,coeff_zero]
theorem specialize_ne_zero (p : ℕ) {a x : D} (hg : Iris71.Rect.Grid F d w) (hF : Prime F)
    (hw : 0 < F.natDegree) (ha : a ≠ 0) (hQ : ∀ j, aeval x (Q j) = a*sample d w 0 0 F j) :
    specialize p Q ≠ 0 := by
  have he : (specialize p Q).map (aeval x).toRingHom =
      C a * F.map (evalRingHom (x^p)) := by
    conv_rhs => rw [← hg.rebuild]
    unfold specialize
    change _ = C a * (∑ j : ↥(shape d w),
      monomial j.val.1 (monomial j.val.2 (sample d w 0 0 F j))).map _
    rw [Polynomial.map_sum,Polynomial.map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_monomial,map_monomial,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      map_mul,hQ,map_pow,map_pow,aeval_X,coe_evalRingHom,eval_monomial,C_mul_monomial,mul_assoc]
  intro hz
  rw [hz,Polynomial.map_zero] at he
  exact mul_ne_zero (by simpa using ha) (specialize_ne hF hw _) he.symm
theorem specialize_eval (p : ℕ) (Q : ↥(shape d w) → k[X]) (s y : E) :
    aevalAeval s y (specialize p Q) =
      ∑ i, aeval s (Q i) * ((s^p)^i.val.2 * y^i.val.1) := by
  unfold specialize
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial]
  simp [mul_assoc]
end Iris71.Rect
end
end

/- IrisGeoGraph -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Parameter
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Soft.Twist (σ)
open Rect MvPolynomial
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable {d u : ℕ}
def genericLaw (w : K) (Q : ↥(shape d u) → Polynomial Ω) : R :=
  ∑ i, Polynomial.aeval (MvPolynomial.X 3 + C (label w)) (Q i) *
    ((MvPolynomial.X 4 + C (label (σ w)))^i.val.2 * MvPolynomial.X 0 ^ i.val.1)
theorem mappedLaw (f : R →ₐ[Ω] E) (w : K) (Q : ↥(shape d u) → Polynomial Ω) :
    f (genericLaw w Q) =
      ∑ i, Polynomial.aeval (f (MvPolynomial.X 3)+algebraMap Ω E (label w)) (Q i) *
        columns (conjugate f w) (f (MvPolynomial.X 0)) d u i := by
  rw [genericLaw,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,map_pow,map_pow,map_add,← Polynomial.aeval_algHom_apply,map_add]
  simp only [columns,conjugate,show ∀ c, f (C c) = algebraMap Ω E c from fun _ => f.commutes _]
theorem sampleLaw (w z : K) (Q : ↥(shape d u) → Polynomial Ω) (G : Decoders) :
    aeval (point G w z) (genericLaw w Q) =
      Polynomial.aevalAeval (label z) (point G w z 0) (specialize p7000 Q) := by
  rw [mappedLaw,specialize_eval]
  have hh : label (σ z) = label z ^ p7000 := map_pow label z p7000
  simp only [aeval_X,columns,conjugate,third,fourth,Algebra.algebraMap_self_apply,
    sub_add_cancel,hh]
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
theorem Fibre.member (hf : Fibre J f) (P : Polynomial (Polynomial (Generic 1)))
    (hg : Iris71.Rect.Grid P d u) (hz : Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P = 0)
    {t : Generic 1} {Q : ↥(shape d u) → Polynomial Ω}
    (hQ : ∀ i, Polynomial.aeval (parameter (label w)) (Q i) = t*sample d u 0 0 P i) :
    genericLaw w Q ∈ J := by
  let e := IsScalarTower.toAlgHom Ω (Generic 1) E
  have hx : f (MvPolynomial.X 3)+algebraMap Ω E (label w) = e (parameter (label w)) := by
    rw [hf.seed]
    exact (src_eq (label w)).symm
  rw [hf.vanish,mappedLaw,hx]
  have hh := hg.relation (conjugate f w) (f (MvPolynomial.X 0))
  rw [hz] at hh
  conv_rhs => rw [← smul_zero t,← hh,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.aeval_algHom_apply,hQ,← mul_smul,Algebra.smul_def]
  rfl
end Iris71.Geo
end
end

/- IrisCurveTransfer -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Rect
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k E]
variable {d w : ℕ} {F : E[X][Y]}
theorem Grid.transfer (e : k ≃+* L) (h : Iris71.Rect.Grid F d w) (hF : F ≠ 0) :
    ∃ c : ↥(shape d w) → L, (∃ i, c i ≠ 0) ∧
      ∀ s y : k, aevalAeval (algebraMap k E s) (algebraMap k E y) F = 0 →
        ∑ j, c j * ((e s)^j.val.2 * (e y)^j.val.1) = 0 := by
  obtain ⟨i,hi⟩ := h.has_coeff hF
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k hi
  refine ⟨fun j => e (f (sample d w 0 0 F j)),⟨i,(_root_.map_ne_zero _).mpr hf⟩,?_⟩
  intro s y hz
  have he : ∑ j, (s^j.val.2*y^j.val.1) • sample d w 0 0 F j = 0 := by
    rw [← hz,← h.relation]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def,map_mul,map_pow,map_pow,columns,smul_eq_mul,mul_comm]
  have hh := DFunLike.congr_arg e (DFunLike.congr_arg f he)
  simp only [map_sum,map_smul,smul_eq_mul,map_mul,map_pow,map_zero] at hh
  rw [← hh]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem linear_eval {c : ↥(shape d 1) → L} (s y : L) :
    y * ((build d 1 c).coeff 1).eval s + ((build d 1 c).coeff 0).eval s =
      ∑ j, c j * (s^j.val.2 * y^j.val.1) := by
  change y * ((∑ j : ↥(shape d 1), monomial j.val.1 (monomial j.val.2 (c j))).coeff 1).eval s +
    ((∑ j : ↥(shape d 1), monomial j.val.1 (monomial j.val.2 (c j))).coeff 0).eval s = _
  rw [finsetSum_coeff,finsetSum_coeff,eval_finsetSum,eval_finsetSum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨⟨j,i⟩,hi⟩ _
  have h := (mem_shape.mp hi).2
  rcases show j=0 ∨ j=1 by omega with rfl | rfl <;>
    simp [coeff_monomial,eval_monomial]
  ring
theorem linear_ne {c : ↥(shape d 1) → L} (hc : ∃ i, c i ≠ 0) :
    (build d 1 c).coeff 1 ≠ 0 ∨ (build d 1 c).coeff 0 ≠ 0 := by
  obtain ⟨⟨⟨j,i⟩,hi⟩,hn⟩ := hc
  rw [← build_coeff c hi] at hn
  have h := (mem_shape.mp hi).2
  rcases show j=1 ∨ j=0 by omega with rfl | rfl
  · exact .inl (fun hz => hn (by rw [hz,coeff_zero]))
  · exact .inr (fun hz => hn (by rw [hz,coeff_zero]))
end Iris71.Rect
end
end

/- IrisCurvePack -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Rect
open MvPolynomial
variable {L : Type} [Field L] {d w : ℕ}
def indices (i : ↥(shape d w)) : Fin 4 →₀ ℕ := Finsupp.single 3 i.val.2 + Finsupp.single 0 i.val.1
theorem inject_indices (d w : ℕ) : Function.Injective (indices (d:=d) (w:=w)) := by
  rintro ⟨⟨u,v⟩,_⟩ ⟨⟨u',v'⟩,_⟩ he
  have hu := DFunLike.congr_fun he 0
  have hv := DFunLike.congr_fun he 3
  simp [indices] at hu hv
  subst u'
  subst v'
  rfl
def pack (c : ↥(shape d w) → L) : MvPolynomial (Fin 4) L :=
  ∑ i, monomial (indices i) (c i)
variable {c : ↥(shape d w) → L}
theorem pack_ne (hc : ∃ i, c i ≠ 0) : pack c ≠ 0 := by
  obtain ⟨i,hi⟩ := hc
  intro hz
  have hh := congrArg (fun P : MvPolynomial (Fin 4) L => P.coeff (indices i)) hz
  simp only [pack,coeff_sum,coeff_monomial,(inject_indices d w).eq_iff,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at hh
  exact hi hh
theorem pack_support {m : Fin 4 →₀ ℕ} (h : m ∈ (pack c).support) :
    ∃ i : ↥(shape d w), indices i = m := by
  by_contra! hn
  apply mem_support_iff.mp h
  simp only [pack,coeff_sum,coeff_monomial,hn,ite_false,Finset.sum_const_zero]
theorem pack_degree (c : ↥(shape d w) → L) :
    (pack c).degreeOf 0 ≤ w ∧ (pack c).degreeOf 1 = 0 ∧
    (pack c).degreeOf 2 = 0 ∧ (pack c).degreeOf 3 ≤ d := by
  rw [← Nat.le_zero,← Nat.le_zero]
  refine ⟨degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_⟩
  all_goals
    intro m hm
    obtain ⟨⟨⟨j,i⟩,hi⟩,rfl⟩ := pack_support hm
    obtain ⟨h₀,h₁⟩ := mem_shape.mp hi
    simp [indices,h₀,h₁]
theorem pack_eval (c : ↥(shape d w) → L) (v : Fin 4 → L) :
    eval v (pack c) = ∑ j, c j * ((v 3)^j.val.2 * (v 0)^j.val.1) := by
  rw [pack,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [indices,monomial_add_single,← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,
    map_pow,eval_C,eval_X,eval_X,mul_assoc]
end Iris71.Rect
end
end
end AgMerge_Sky045

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoValue -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open Quartz71 (physical seed XField)
open Quartz71.Curve (toBase_point scalarPoint point4 value)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc)
open scoped Polynomial.Bivariate
variable {w : K} {G : Decoders} {Γ t : Finset K} {h d u : ℕ}
theorem to_labels {P : Polynomial (Polynomial Ω)} (hP : P ≠ 0) (hg : Iris71.Rect.Grid P d u)
    (hv : ∀ z ∈ Γ, Polynomial.aevalAeval (label z) (point G w z 0) P = 0) :
    ∃ c : ↥(shape d u) → XField, (∃ i, c i ≠ 0) ∧ ∀ z ∈ Γ,
      ∑ j, c j * ((seed z)^j.val.2 * (physical (G z))^j.val.1) = 0 := by
  obtain ⟨c,hc,h⟩ := hg.transfer baseFieldEquivRatFunc.toRingEquiv hP
  refine ⟨c,hc,?_⟩
  intro z hz
  have hh := h (point4 value G z 3) (point4 value G z 0) (hv z hz)
  have ht (i : Fin 4) : baseFieldEquivRatFunc.toRingEquiv (point4 value G z i) =
      scalarPoint G z i := by
    rw [← toBase_point];exact baseFieldEquivRatFunc.apply_symm_apply _
  simp only [ht] at hh
  exact hh
theorem law_le {n u d : ℕ} (hu : 2 ≤ u)
    (hn : 10000 * n ≤ 10000 * u + 10000 * d + 89000 * (u-1) * d) :
    (n:ℚ) ≤ 89/10*u*d+u := by
  have hh : (10000:ℚ)*n ≤ 10000*u+10000*d+89000*((u:ℚ)-1)*d := by
    have hh : (10000:ℚ)*n ≤ 10000*u+10000*d+89000*((u-1:ℕ):ℚ)*d := by exact_mod_cast hn
    rwa [Nat.cast_sub (show 1 ≤ u by omega),Nat.cast_one] at hh
  linarith only [hh,show (0:ℚ) ≤ d from Nat.cast_nonneg _]
theorem Packet.value_price (p : Packet G w t h) (hl : 980 ≤ h) (hh : h ≤ 5433)
    (hΓ : Γ ⊆ t) {P : Polynomial (Polynomial Ω)} (hP : P ≠ 0) (hg : Iris71.Rect.Grid P d u)
    (hd : 1 ≤ d) (hu : 1 ≤ u) (ht : u ≤ 448)
    (hv : ∀ z ∈ Γ, Polynomial.aevalAeval (label z) (point G w z 0) P = 0) :
    (Γ.card:ℚ) ≤ 89/10*u*d+u := by
  obtain ⟨r,B,V,F,a,hI,_⟩ := p.input hl hh
  obtain ⟨c,hc,h⟩ := to_labels hP hg hv
  rcases eq_or_lt_of_le hu with he|he
  · subst u
    have hd' := (build_grid c).1
    have hn := hI.linear_value hΓ hd ((horizontal_coeff _ 1).trans hd')
      ((horizontal_coeff _ 0).trans hd') (linear_ne hc)
      (fun z hz => (linear_eval (c:=c) _ _).trans (h z hz))
    have h₁ : (Γ.card:ℚ) < 7*d := by exact_mod_cast hn
    rw [Nat.cast_one]
    linarith only [h₁,show (0:ℚ) ≤ d from Nat.cast_nonneg _]
  · obtain ⟨h₀,h₁,h₂,h₃⟩ := pack_degree c
    apply law_le he
    apply hI.scalar_small hΓ (pack_ne hc) h₁ h₂ h₀ h₃ he ht
    intro z hz
    rw [pack_eval]
    exact h z hz
end Iris71.Geo
end
end

/- IrisPairRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Pair
open Module Submodule Polynomial
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
theorem rank_grid (e : F →ₐ[k] E) (x y : F) (a b : ℕ) :
    finrank k (Rect.evalGrid k (e x) (e y) a b).range = finrank k (Rect.evalGrid k x y a b).range := by
  have he : Rect.evalGrid k (e x) (e y) a b = e.toLinearMap.comp (Rect.evalGrid k x y a b) := by
    apply LinearMap.ext
    intro p
    exact (eval_pair e x y _).symm
  rw [he,LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
theorem minpoly_shift [Module.Finite k E] (x : E) (c : k) :
    (minpoly k (x+algebraMap k E c)).natDegree = (minpoly k x).natDegree := by
  have h : IntermediateField.adjoin k ({x+algebraMap k E c} : Set E) =
      IntermediateField.adjoin k ({x} : Set E) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      exact add_mem (IntermediateField.subset_adjoin k _ (by simp)) (IntermediateField.algebraMap_mem _ _)
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      let A := IntermediateField.adjoin k ({x+algebraMap k E c} : Set E)
      have hx : x + algebraMap k E c ∈ A := IntermediateField.subset_adjoin k _ (by simp)
      change x ∈ A
      simpa using A.sub_mem hx (A.algebraMap_mem c)
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite k (x+algebraMap k E c)),
    ← IntermediateField.adjoin.finrank (IsIntegral.of_finite k x),h]
end Iris71.Pair
namespace Iris71.Census
variable {n m u n' H : ℚ}
theorem bill_mono (h : m ≤ n) : bill u m n' H ≤ bill u n n' H := by
  have hm : 0 ≤ μ u := (μ_pos _).le
  unfold bill error
  linarith only [h,mul_le_mul_of_nonneg_left h (mul_nonneg hm p_pos.le)]
end Iris71.Census
end
end

/- IrisGeoBilling -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Polynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
def RelationPrice (k : Type) [Field k] [Algebra k E] (x y : E) (n' H N : ℚ) : Prop :=
  ∀ P : (Polynomial (Polynomial k)), Prime P → aevalAeval x y P = 0 →
    0 < P.natDegree → P.natDegree ≤ 111 → 0 < horizontal P →
    finrank k (evalGrid k x y (horizontal P) P.natDegree).range =
      horizontal P*P.natDegree+horizontal P+P.natDegree →
    ∃ δ : ℚ, 0 ≤ δ ∧ δ*finrank k E ≤
      ((horizontal P : ℚ)*P.natDegree+horizontal P+P.natDegree)*
        ((horizontal P : ℚ)*n'+(P.natDegree : ℚ)*H) ∧
      N ≤ 89/10*P.natDegree*(Census.p*horizontal P+δ)+P.natDegree
theorem conjugate_degree (f : R →ₐ[Ω] E) (w : K) :
    (minpoly (Generic 1) (conjugate f w)).natDegree =
      (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree := by
  rw [conjugate,IsScalarTower.algebraMap_apply Ω (Generic 1) E]
  exact Pair.minpoly_shift ..
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
variable {u : ℚ}
theorem Marked.receipt (h : Marked J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hg : Algebra.adjoin (Generic 1) ({x,y} : Set F) = ⊤)
    (hd : lineR J < (p7000:ℚ)*lineN J)
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    Census.Receipt (Generic 1) x y (lineR J) (lineH J) Γ.card := by
  refine ⟨hg,h.small_price hf hy,?_,h.rect_price hf hx hy,?_,?_⟩
  · intro P hp he hz _ hle
    apply h.scalar_price hf
    rw [← hy,minpoly.algHom_eq _ e.injective]
    exact (Pair.value_degree hp.ne_zero he hz).trans (hle.trans (by decide))
  · intro P hp he hz
    left
    have hl := (hf.seed_price h.size.le h.samples).resolve_right (not_le.mpr hd)
    have ha : (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree ≤ horizontal P := by
      rw [← conjugate_degree f w,← hx,minpoly.algHom_eq _ e.injective]
      exact Pair.seed_degree hp.ne_zero he hz
    have ha' : ((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree : ℚ) ≤ horizontal P :=
      Nat.cast_le.mpr ha
    change (Γ.card : ℚ) ≤ lineR J + Census.p*_ at hl
    linarith only [hl,mul_le_mul_of_nonneg_left ha' Census.p_pos.le]
  · intro P hp he hj ha hn hg
    have hj' : P.natDegree ≤ 111 := by
      have ht := hn.vertical
      have hu : (P.natDegree : ℚ) < 112 := by linarith only [ht]
      exact Nat.le_of_lt_succ (by exact_mod_cast hu)
    rw [← hx,← hy] at hr
    obtain ⟨δ,hδ,h₁,h₂⟩ := hr P hp (by rw [← Pair.eval_pair e,he,map_zero]) hj hj' ha
      (by rw [Pair.rank_grid e];exact hg)
    have hm : finrank (Generic 1) F ≤ finrank (Generic 1) E :=
      LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
    exact ⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem Marked.bound (h : Marked J G w Γ) (hf : Fibre J f)
    (hc : Census.Caps u (lineN J) (lineR J) (lineH J))
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    (Γ.card : ℚ) ≤ Census.bill u (lineN J) (lineR J) (lineH J) := by
  rcases lt_or_ge (lineR J) ((p7000:ℚ)*lineN J) with hd|hd
  · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
    intro F _ _ _ e x y hx hy hg
    have hm : (finrank (Generic 1) F : ℚ) ≤ lineN J := by
      rw [hf.degree]
      exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
        (f:=e.toLinearMap) e.injective)
    apply le_trans _ (Census.bill_mono hm)
    apply (h.receipt hf hx hy hg hd hr).bound
    exact ⟨hc.time,Nat.cast_pos.mpr finrank_pos,hc.reverse,hc.height,hc.cap⟩
  · have hn : (finrank (Generic 1) E : ℚ) ≤ 1000 := by
      have hh := (mul_le_mul_of_nonneg_right hc.time hc.reverse).trans hc.cap
      rw [hf.degree] at hd
      unfold Census.p at hh
      norm_num [p7000] at hd
      linarith only [hd,hh]
    exact (h.small_price hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
      (by exact_mod_cast hn)).trans hc.value
end Iris71.Geo
end
end

/- IrisGeoCensus -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked.relation (h : Marked J G w Γ) (hf : Fibre J f) :
    RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card := by
  intro P hP hz hj hj' ha hr
  have hg : Iris71.Rect.Grid P (horizontal P) P.natDegree := ⟨le_rfl,le_rfl⟩
  obtain ⟨t,Q,δ,ht,hQ,hb,hh⟩ := h.delta hf hP.ne_zero hg hz hr
  refine ⟨δ,Nat.cast_nonneg _,hh,?_⟩
  have hn := specialize_ne_zero p7000 hg hP hj ht hQ
  have hm := hf.member P hg hz hQ
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  have he : 1 ≤ p7000 * horizontal P + δ :=
    le_trans (Nat.mul_pos (by decide) ha) (Nat.le_add_right _ _)
  have hv := p.value_price hl hh hΓ hn (specialize_grid _ hb) he hj (hj'.trans (by decide))
    (fun z hz => (sampleLaw w z Q G).symm.trans (h.samples z hz _ hm))
  rw [Nat.cast_add,Nat.cast_mul,show (p7000:ℚ) = Census.p by norm_num [p7000,Census.p]] at hv
  exact hv
theorem Marked.census (h : Marked J G w Γ) {u : ℚ}
    (hc : Census.Caps u (lineN J) (lineR J) (lineH J)) :
    (Γ.card : ℚ) ≤ Census.bill u (lineN J) (lineR J) (lineH J) := by
  apply via_line h.prime h.size h.seed
  intro E _ _ _ _ _ f hf
  exact h.bound hf hc (h.relation hf)
end Iris71.Geo
end
end

/- AtlasPanel71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
theorem step_size (hn : middle ≤ τ) : 57/10000 ≤ τ-start := by
  unfold middle start at *
  norm_num [Dual.val,Dual.unit,Certificate.rat] at hn ⊢
  linarith
theorem Schedule.upper (sd : Schedule p c E) (hm : τ ≤ stopAt) : τ-start ≤ childCap (val p.gap) := by
  refine le_min ?_ ((sub_le_sub hm (le_refl start)).trans (by norm_num [start,stopAt,Dual.val,Dual.unit,Certificate.rat]))
  refine (sub_le_sub hm (le_refl start)).trans (le_trans ?_ sd.first)
  norm_num [start,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem Survey.individual (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Child J k) (hl : Later N C J k start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    l.payment E Dual.gap (τ-start) J k ≤ (8477/200) := by
  have hh := l.pressure (U₀:=univ (α:=Unit)) (M:=fun _ => J) (d₀:=fun _ => k)
    (t:=fun _ => τ-start) ss.weights ss.scale ss.recipe.gap Dual.gap_pos.le hf
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp) (fun _ _ => hl)
    (fun _ _ => le_trans (by norm_num) (step_size hn)) (fun _ _ => sd.upper hm)
  apply sd.cap (rows:=tab)
  simpa only [sum_const,card_univ,Fintype.card_unit,one_smul] using hh
theorem Survey.sizes (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    surfaceJ J ≤ 3490000 ∧ surfaceN J < p7000 := by
  have h := ss.individual sd secondPane ss.right (.inr ⟨rfl,hp⟩) hl hm hn
  change (τ-start)*((surfaceJ J+Dual.A*surfaceN J)/(4*Dual.A*Dual.V*E)) ≤ (8477/200) at h
  rw [← mul_div_assoc,div_le_iff₀ (show 0 < 4*Dual.A*Dual.V*E by
    have := Dual.A_pos;have := Dual.V_pos;have := ss.scale.large;positivity)] at h
  have hj : 0 ≤ surfaceJ J := secondPane.surf_nn hp
  have hz : 0 ≤ surfaceN J := mixed_nonneg seeds_proper hp.size.le
  have h' := (mul_le_mul_of_nonneg_right (step_size hn)
    (add_nonneg hj (mul_nonneg Dual.A_pos.le hz))).trans h
  have he := sd.high
  norm_num [Dual.A,Dual.V,Dual.E₁,p7000] at h' he ⊢
  constructor <;> linarith only [hj,hz,h',he]
theorem Survey.panel (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle < τ)
    (hg : On g w₀ J Γ') (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hΓ : Γ' ⊆ Γ) :
    Panel J c g w₀ Γ' := by
  obtain ⟨hj,hz⟩ := ss.sizes sd hp hl hm hn.le
  exact hp.panel (ss.reading sd hp hl hm hn) hj hz hg pk ht hΓ sd.price sd.high hn
end Iris71.Geo
end
end

/- AtlasLine71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
def lastAt : ℚ := 9/20000
def timeL (τ : ℚ) := τ-lastAt
theorem timeL_eq (τ : ℚ) : timeL τ = τ-start+Dual.gap := by
  norm_num [timeL,lastAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.gap]
  ring
theorem timeL_lo (hn : middle ≤ τ) : 155/20000 ≤ timeL τ := by
  rw [timeL_eq,Dual.gap]
  linarith only [step_size hn]
theorem line_capacity (l : Pane) (he : 0 < E)
    (hc : l.payment E Dual.gap (τ-start) P 0 ≤ (8477/200)) :
    timeL τ * l.count P * Dual.gap ≤ (8477/200)*(4*l.β*Dual.V*E)*E := by
  have hh := l.β_pos
  have hv := Dual.V_pos
  change (τ-start+Dual.gap)*Dual.gap*(l.count P/(4*l.β*Dual.V*E^2)) ≤ (8477/200) at hc
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hc
  rw [timeL_eq]
  linarith only [hc]
theorem Survey.line_caps (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Line J) (hl : Later N C J 0 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    lineN J < p7000 ∧ Census.Caps (timeL τ) (lineN J) (lineR J) (lineH J) := by
  have q : Child J 0 := .inl ⟨rfl,hp⟩
  have h₁ := line_capacity firstPane ss.scale.large (ss.individual sd firstPane ss.left q hl hm hn)
  have h₂ := line_capacity secondPane ss.scale.large (ss.individual sd secondPane ss.right q hl hm hn)
  have hleft : timeL τ*lineN J ≤ 15/2000*Census.p :=
    le_of_mul_le_mul_right (h₁.trans sd.frame.forward) Dual.gap_pos
  have hright : timeL τ*lineR J ≤ 551/10000*Census.p :=
    le_of_mul_le_mul_right (h₂.trans sd.frame.cap) Dual.gap_pos
  have he : 0 < lineN J := lt_of_lt_of_le (by norm_num) (lineN_pos hp.prime hp.size hp.seed)
  have hr : 0 ≤ lineR J := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hp.size.le
  refine ⟨?_,timeL_lo hn,he,hr,lineH_nn hp.size.le,hright⟩
  have hh := (mul_le_mul_of_nonneg_right (timeL_lo hn) he.le).trans hleft
  norm_num [Census.p,p7000] at hh ⊢
  linarith only [hh]
def curveSheet (J : Ideal R) (hd : dim J ≤ 1) (τ N : ℚ) : Dual.Curve :=
  ⟨Dual.main (timeL τ) (lineN J) (lineR J) (lineH J) N, lineN J, le_max_left _ _, lineN_nn hd⟩
def curveLoss (J : Ideal R) (τ : ℚ) :=
  Census.error (timeL τ) (lineN J) (lineR J) (lineH J)
theorem curve_count (J : Ideal R) (hd : dim J ≤ 1) (τ N : ℚ) :
    N ≤ (curveSheet J hd τ N).N*Census.scale + curveLoss J τ := by
  rw [← sub_le_iff_le_add]
  exact (div_le_iff₀ Census.scale_pos).mp (le_max_right (0:ℚ) ((N-curveLoss J τ)/Census.scale))
theorem Survey.curve (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Line J) (hl : Later N C J 0 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ)
    (hg : On g w₀ J Γ') (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hΓ : Γ' ⊆ Γ) :
    (curveSheet J hp.size.le τ Γ'.card).Main τ := by
  obtain ⟨hj,hz⟩ := ss.line_caps sd hp hl hm hn
  have ht' : Marked J g w₀ Γ' := ⟨hp.prime,hp.size,hp.seed,hp.value,hp.other,hj,hg,
    Γ,h,pk,ht.low,ht.high,hΓ⟩
  apply max_le
  · exact div_nonneg (mul_nonneg (mul_nonneg (Census.μ_pos _).le Census.p_pos.le) hz.degree.le)
      Census.scale_pos.le
  apply div_le_div_of_nonneg_right _ Census.scale_pos.le
  exact sub_le_iff_le_add.mpr (ht'.census hz)
end Iris71.Geo
end
end

/- AtlasSpace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
theorem Focus.bottom (h : Focus N π e lim Λ n rows) :
    μ ≤ height N π Λ ⊥ := by
  have hh : rows.Width (Iris71.strip 1 0) (height N π Λ ⊥) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) h.clock.unit.le,?_⟩
    intro i hi hr
    rw [Iris71.strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,hq⟩ := h.layer _ hi hr
    rw [←he]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Stage.high hq.stage ht)) h.clock.unit.le
  simpa using rows.integrate (N:=1) (by decide) (x:=fun _ => height N π Λ ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem Focus.full (h : Focus N π e lim Λ n rows) (hm : 0 < μ) :
    (0:ℚ) < spaceMass n lim ∧ Fintype.card τ = n ∧
    deg ⊥ (paddedBox e F lim) = (spaceMass n lim:ℚ) := by
  have hr := (mul_pos hm rows.pos).trans_le rows.total
  have he : ∃ i ∈ range rows.n, 0 < rows.R i := by
    by_contra! hn
    exact hr.not_ge (sum_nonpos hn)
  obtain ⟨i,hi,hp⟩ := he
  obtain ⟨t,d,ht,he,hq⟩ := h.layer _ (mem_range.mp hi) hp
  have hs : d 0 = spaceMass n lim := hq.volume
  rw [← hs]
  exact ⟨Nat.cast_pos.mpr (hq.stage.positive 0 (Nat.zero_le _)),hq.size,hq.stage.dim_deg.2⟩
theorem Focus.total (h : Focus N π e lim Λ n rows) (hm : 0 < μ)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass n lim) n (L i) (z i) (q i) (k i) (low i))
    (hd : ∀ i ∈ U, ∀ j < n, k i ≤ j → z i ≤ low i (j+1))
    (hy : ∀ i ∈ U, low i n ≤ μ)
    (ha : ∀ i ∈ U, z i ≤ a) :
    ∑ i ∈ U, rise a (z i) (low i) (q i) (k i) n ≤ 1 := by
  obtain ⟨hW,hcard,hdeg⟩ := h.full hm
  have ht := h.clock.inside (g:=1) hW (padded_good ..) (show (⊥ : Ideal B).IsPrime from inferInstance)
    (by rw [dim_zero_ideal,hcard]) (le_refl n) hcard hn hh
    (by
      intro i hi
      obtain ⟨m,⟨Q⟩,hb⟩ := (hh i hi).probe
      exact ⟨m,Q,hb,Q.initial.ge⟩)
    hd (fun i hi => (hy i hi).trans h.bottom) ha
  rw [tsub_self,pow_zero,div_one,mul_one,hdeg] at ht
  exact le_of_mul_le_mul_right (ht.trans_eq (one_mul _).symm) hW
end Atlas71.Multi
end
end

/- AtlasCeiling71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
def minCut : ℚ := start + val 5698460
def minTime : ℚ := val 12238600
theorem minCut_le : minCut ≤ minTime := by
  norm_num [minCut,minTime,start,Dual.val,Dual.unit,Certificate.rat]
theorem stop_lt : stopAt < minCut := by
  norm_num [minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat]
theorem minTime_pos : 0 < minTime := Dual.val_pos (by decide)
theorem middle_lt : middle < stopAt := by
  norm_num [middle,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem start_lt : start < middle := by
  norm_num [middle,start,Dual.val,Dual.unit,Certificate.rat]
theorem Early.minCut (ht : Early N C P start (val p.gap) τ) (sd : Schedule p c E) :
    Early N C P start (val 5698460) τ :=
  ⟨ht.1,fun J hj hl hd => (add_le_add_right sd.first _).trans (ht.2 J hj hl hd)⟩
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem Survey.parents (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (ax i))
    (ht : ∀ i ∈ U₀, Early N C (M i) start (val p.gap) τ) (hm : τ ≤ stopAt) :
    (∑ i ∈ U₀, l.actual E (ax i) (M i))*((minTime-τ)*(minCut-τ)) ≤ E*Dual.V := by
  have hs : τ ≤ minCut := hm.trans stop_lt.le
  have ha := hs.trans minCut_le
  have he := hf.total (L:=fun i => l.image (M i)) (z:=fun _ => τ) (k:=fun _ => 2)
    (q:=fun i => l.actual E (ax i) (M i)/(E*Dual.V)) (a:=minTime)
    (low:=fun _ => parentFloor minTime start (val 5698460))
    (minTime_pos.trans_le sd.minimum)
    (U:=U₀)
    (by
      intro i hi j hj h
      have h₁ := hp i hi
      have h₂ := hp j hj
      have h₃ := l.compare h₁.prime (l.ind h₁.prime h₁.seeds) h₂.prime (l.ind h₂.prime h₂.seeds) h
      exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw [h₁.size,h₂.size])))
    (fun i hi => l.site_parent ss.weights ss.scale (hp i hi) ((ht i hi).minCut sd) _)
    (fun _ _ j hj hk => by interval_cases j;exact hs;exact ha)
    (fun _ _ => sd.minimum) (fun _ _ => ha)
  simp only [parent_rise,show min minTime (start+val 5698460) = minCut from min_eq_right minCut_le,
    ← sum_mul,← sum_div,div_mul_eq_mul_div] at he
  exact (div_le_one (mul_pos ss.scale.large Dual.V_pos)).mp he
theorem Survey.ceiling (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Parent P axis) (ht : Early N C P start (val p.gap) τ) (hm : τ ≤ stopAt) :
    l.actual E axis P ≤ 6150 := by
  have hh := ss.parents sd l hf (U₀:=univ (α:=Unit)) (M:=fun _ => P) (ax:=fun _ => axis)
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp)
    (fun _ _ => ⟨ht.1.trans hm,ht.2⟩) (le_refl stopAt)
  have he := sd.high
  norm_num [minTime,minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.V,Dual.E₁] at hh he
  linarith only [hh,he]
end Iris71.Geo
end
end

/- AtlasBoardSource71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
theorem invoice_equal {Q Q' : Motion} (h : Lens.Invoices Q U₀ M count)
    (hL : Q'.L = Q.L) (hA : Q'.A = Q.A) : Lens.Invoices Q' U₀ M count := by
  intro F hf hx hb
  rw [hL,hA]
  exact h _ hf hx hb
theorem Stated.priceG {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : 2*f ≤ smallFront) (he : ρ.family ≠ .base) : f*ρ.G ≤ ρ.N := by
  have hv := mul_le_mul_of_nonneg_right hf h.basic.degree
  have ha := mul_le_mul_of_nonneg_left h.front (show 0 ≤ smallFront from Dual.val_nn _)
  linarith only [hv,ha,(h.required he).1]
theorem Stated.priceH {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : f ≤ smallBack) (he : ρ.family ≠ .base) : f*ρ.H ≤ ρ.N :=
  (mul_le_mul_of_nonneg_right (hf.trans (by norm_num [smallBack,smallFront,Dual.val,
    Dual.unit,Certificate.rat])) h.basic.height).trans (h.required he).1
theorem Stated.priceJ {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : f ≤ smallBack) (he : ρ.family ≠ .base) : f*ρ.J ≤ ρ.N :=
  (mul_le_mul_of_nonneg_right hf h.basic.reverse).trans (h.required he).2
theorem Board.moment {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
    (h : Board N C E (val p.gap) U₀ M ax u) (ss : Survey N G C E p tab) (l₀ : Lens τ ι ν)
    {Q : Motion} (hc : l₀.Compatible Q E)
    (hF : Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) tab)
    (hz : Lens.Invoices Q U₀ M (fun i => (u i).N))
    (filter : Family → Bool) (f : Entry → ℚ) (hb : filter .base = false)
    (hn : ∀ i ∈ U₀, 0 ≤ f (u i))
    (ha : ∀ i ∈ U₀, M i ≠ ⊥ → f (u i) = l₀.bill E (ax i) (M i))
    (hp : ∀ i ∈ U₀, (u i).family ≠ .base → Q.f * f (u i) ≤ (u i).N)
    (hg : ∀ i ∈ U₀, filter (u i).family → l₀.Screen Q (M i)) :
    Q.Source ℕ tab U₀ (fun i => if filter (u i).family then f (u i) else 0)
      (fun i => (u i).t) (fun i => (u i).N) := by
  have hne (i : κ) (hi : i ∈ U₀) (he : filter (u i).family) : M i ≠ ⊥ := by
    intro h₀
    rw [((h.has i hi).zero h₀).1,hb] at he
    contradiction
  apply l₀.source (M:=M) (ax:=ax) ss.weights ss.scale hc hF ss.box _ _ _ _ _ hz
  · intro i hi; split;exact hn i hi;exact le_rfl
  · exact fun i hi => (Dual.val_nn _).trans (h.has i hi).basic.time
  · intro i hi
    split
    next he => exact hp i hi (by intro he';rw [he',hb] at he;contradiction)
    rw [mul_zero]
    exact (h.has i hi).basic.samples
  · intro i hi hn' j hj hm
    split at hn' <;> [skip;contradiction]
    split at hm <;> [skip;contradiction]
    exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
      (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
  intro i hi hn'
  split at hn' <;> [skip;contradiction]
  have he : filter (u i).family := by assumption
  have hm := hne i hi he
  rw [ite_eq_left he]
  exact ⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).early hm).1⟩
end Iris71.Geo
end
end

/- AtlasBoard71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
theorem Board.sources (h : Board N C E (val p.gap) U₀ M ax u)
    (ss : Survey N G C E p tab)
    (hs : Lens.Invoices p.G U₀ M (fun i => (u i).N))
    (hL : ∀ i ∈ U₀, Dual.Local c D₁ (u i))
    (htot : (∑ i ∈ U₀, (u i).Q) ≤ x)
    (hr : Pressure tab (val 250000) (val p.gap) (val 205000) x) :
    Dual.Sources ℕ p c D₁ U₀ u tab x := by
  have r := ss.recipe
  have hH := invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
  have hg := invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
  have hh := invoice_equal (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
  refine ⟨fun i hi => (h.has i hi).basic,hL,htot,hr,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.moment ss baseLens r.G ss.base hs Family.strongG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg) (fun i hi => (h.has i hi).kind.sG r)
  · exact h.moment ss firstPane.lens (r.H firstPane) ss.left hH Family.strongH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh) (fun i hi => (h.has i hi).kind.sH r)
  · exact h.moment ss secondPane.lens (r.H secondPane) ss.right hH Family.strongJ Entry.J rfl
      (fun i hi => (h.has i hi).basic.reverse) (fun i hi => (h.has i hi).reverse)
      (fun i hi => (h.has i hi).priceJ r.fh) (fun i hi => (h.has i hi).kind.sJ r)
  · exact h.moment ss baseLens r.g ss.base hg Family.useG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg') (fun i hi => (h.has i hi).kind.g r)
  · exact h.moment ss firstPane.lens r.h ss.left hh Family.useH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh') (fun i hi => (h.has i hi).kind.h r)
  · exact h.coarse ss firstPane ss.left (fun i hi => (h.has i hi).basic.height)
      (fun i hi => (h.has i hi).height) (fun i hi he => ((h.has i hi).zero he).2.2.1)
  exact h.coarse ss secondPane ss.right (fun i hi => (h.has i hi).basic.reverse)
    (fun i hi => (h.has i hi).reverse) (fun i hi he => ((h.has i hi).zero he).2.2.2)
end Iris71.Geo
end
end

/- AtlasDesk71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Certificate (Bin Table PayTable Prefix)
variable {b₀ : Bin}
def Designed (p : Parameters) := ∃ b₀ : Bin,
  Bin.Valid.{0,0,0,0,0,0,0,0,0} b₀ p ∧ b₀.table.H (b₀.table.size-1) ≤ 525*100000000 ∧ b₀.table.B (b₀.table.size-1) ≤ 1496*100000000 ∧ ∀ L : Layers (val p.mass), PayTable L 1024 100000000 b₀.X
theorem designed880 : Designed params880 := ⟨bin880 0,validBin880_0,by decide +kernel,by decide +kernel,fun _ => X880_0pay⟩
theorem designedBase : Designed paramsBase := ⟨binBase 0,validBinBase_0,by decide +kernel,by decide +kernel,fun _ => XBase_0pay⟩
theorem designed1080 : Designed params1080 := ⟨bin1080 0,validBin1080_0,by decide +kernel,by decide +kernel,fun _ => X1080_0pay⟩
theorem end_sum {T : Certificate.Table} {f : ℕ → ℕ} (hT : T.Valid)
    (hw : Prefix U₀ w t 100000000 T.size T.right f)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) (hf : ∀ i < T.size, f i ≤ n*100000000) :
    (∑ i ∈ U₀, w i) ≤ (n:ℚ) := by
  have hn := Nat.sub_lt hT.pos (show 0 < 1 by decide)
  have hh := hw _ hn
  change (∑ j ∈ U₀ with t j ≤ val (T.right (T.size-1)), w j) ≤ val (f (T.size-1)) at hh
  rw [filter_true_of_mem (fun i hi => (ht i hi).trans (Dual.val_le.mpr hT.last))] at hh
  exact hh.trans ((Dual.val_le.mpr (hf _ hn)).trans_eq (Dual.val_whole n))
theorem Designed.coarse (h : Designed p) (hm : Mass U₀ w t start stopAt)
    (hh : CoarseSource tab start (val p.gap) (p.G.E*p.G.V) U₀ w t) :
    (∑ i ∈ U₀, w i) ≤ 1496 := by
  obtain ⟨b,hv,_,hb,hx⟩ := h
  have q := hv.coarse (hx tab) hh hm
  have hn := Nat.sub_lt hv.grid.pos (show 0 < 1 by decide)
  have hs := q.pref _ hn
  change (∑ j ∈ U₀ with t j ≤ val (b.table.right (b.table.size-1)), w j) ≤
    val (b.table.B (b.table.size-1)) at hs
  rw [filter_true_of_mem (fun i hi => (hm.hi i hi).trans (Dual.val_le.mpr hv.grid.last))] at hs
  exact_mod_cast hs.trans ((Dual.val_le.mpr hb).trans_eq (Dual.val_whole 1496))
theorem Designed.strongG (h : Designed p) (hh : p.G.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, w i) ≤ 413 := by
  obtain ⟨b,hv,_,_,hx⟩ := h
  have q := hv.strongG (hx tab) hh
  exact_mod_cast end_sum (n:=413) hv.grid q ht (fun i hi => (hv.grid.row i hi).2.2.2.2.1)
theorem Designed.strongH (h : Designed p) (hh : p.H.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, w i) ≤ 525 := by
  obtain ⟨b,hv,hc,_,hx⟩ := h
  have q := hv.strongH (hx tab) hh
  have hn := Nat.sub_lt hv.grid.pos (show 0 < 1 by decide)
  have hm := q _ hn
  change (∑ j ∈ U₀ with t j ≤ val (b.table.right (b.table.size-1)), w j) ≤
    val (b.table.H (b.table.size-1)) at hm
  rw [filter_true_of_mem (fun i hi => (ht i hi).trans (Dual.val_le.mpr hv.grid.last))] at hm
  exact_mod_cast hm.trans ((Dual.val_le.mpr hc).trans_eq (Dual.val_whole 525))
theorem Designed.weakG (h : Designed p) (hh : p.g.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) (hl : ∀ i ∈ U₀, start ≤ t i) :
    (∑ i ∈ U₀, w i) ≤ 831 := by
  obtain ⟨b,hv,_,_,hx⟩ := h
  have q := hv.weakG (hx tab) hh ⟨hh.nonneg,hl,ht⟩
  exact_mod_cast end_sum (n:=831) hv.grid q.pref ht (fun i hi => (hv.grid.row i hi).2.2.2.2.2.2.1)
theorem Survey.aggregate (ss : Survey N G C E p tab) (hd : Designed p)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (ax i))
    (ht : ∀ i ∈ U₀, Early N C (M i) start (val p.gap) (t i))
    (hz : ∀ i ∈ U₀, start ≤ t i) (hm : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, l.actual E (ax i) (M i)) ≤ 1496 := by
  apply hd.coarse (tab:=tab) ⟨fun i hi => l.actual_nn ss.scale.large (hp i hi),hz,hm⟩
  rw [ss.recipe.G.heavy,ss.recipe.G.volume]
  exact l.coarse ss.weights ss.scale (Dual.val_nn _) ss.recipe.gap hf hn hp ht hz
theorem Survey.peak (ss : Survey N G C E p tab) (hd : Designed p)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Parent P axis) (ht : Early N C P start (val p.gap) τ) (hz : start ≤ τ)
    (hm : τ ≤ stopAt) : l.actual E axis P ≤ 1500 := by
  apply le_trans (b:=(1496:ℚ)) _ (by norm_num)
  simpa using ss.aggregate hd l hf (U₀:=univ (α:=Unit)) (M:=fun _ => P) (ax:=fun _ => axis)
    (t:=fun _ => τ) (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp)
    (fun _ _ => ht) (fun _ _ => hz) (fun _ _ => hm)
end Iris71.Geo
end
end
