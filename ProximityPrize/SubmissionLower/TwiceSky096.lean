-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky095
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialMeet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Koala73.Geometry Gauss
open scoped Classical
variable {F E : R} {z : Fin 5 → Ω} {m d a b : ℕ}
theorem meet_order (hf : F ≠ 0) (hw : degreeOf 2 F = 0) (he : degreeOf 2 E = 0)
    (hz : aeval z F = 0) (hz' : aeval z E = 0)
    (hm : 0 < m) (hE : planeY E ≤ m) (hy : 0 < planeY F) :
    Order (sweep (plane F) (residue F E) m) (basePoint z) 1 := by
  intro L _ _ _ χ V hc t ht hn
  have h : Chart χ V t (basePoint z) := ⟨hc,ht,hn⟩
  have hs : Scale χ V (1 : Fin 3 → L) := by
    refine ⟨hc,fun _ => one_ne_zero,fun _ => V.one_mem,?_⟩
    intro i
    rw [Pi.one_apply,one_mul]
    exact (h.near i).bound ht (hc _)
  let u := algebraMap Ω L (z 1)
  let w := algebraMap Ω L (z 2)
  have hp : Approx V t (row χ u w) z := approx_row h
    (by rw [show u = _ from rfl];exact (show Near V t u u by rw [Near,sub_self];exact .zero _ _))
    (show Near V t w w by rw [Near,sub_self];exact .zero _ _)
  have hw₀ (Q : R) (hq : degreeOf 2 Q = 0) : Within V ((plane Q).map χ.toRingHom) := by
    have hh := plane_cap hq L χ V 1 hs
    rwa [cost_one,Pi.one_apply,shrink_one,map_one,one_mul] at hh
  have hm₀ (Q : R) (hq : degreeOf 2 Q = 0) (hu : aeval z Q = 0) :
      Multiple V t (((plane Q).map χ.toRingHom).eval u) := by
    rw [plane_eval,row_free _ _ _ w hq];exact hp.low hu
  have hnz : plane F ≠ 0 := by
    intro he'
    rw [←plane_degree hw,he',Polynomial.natDegree_zero] at hy
    exact Nat.lt_irrefl 0 hy
  obtain ⟨τ,hτ,h₁,h₂⟩ := normOf_factor hnz χ
  have h₃ (i : Fin (plane F).natDegree) : τ i (residue F E) =
      ((plane E).map χ.toRingHom).eval (τ i (AdjoinRoot.root (plane F))) :=
    (residue_eval χ _ (hτ i) E).trans (plane_eval ..).symm
  rw [sweep,map_mul,map_pow,h₂,pow_one]
  simp only [h₃]
  exact norm_meet h₁ (hw₀ F hw) (hw₀ E he) (Polynomial.natDegree_map_le.trans
    ((plane_degree he).le.trans hE)) hm (hc _) (hm₀ F hw hz) (hm₀ E he hz')
theorem meet_polynomial (hp : Prime F) (hw : degreeOf 2 F = 0) (hy : 0 < planeY F)
    (hx : planeY F ≤ planeX F) (he : degreeOf 2 E = 0) (hn : ¬F ∣ E)
    (h : Dims E d m a b) (hm : 0 < m) :
    ∃ f : MvPolynomial (Fin 3) Ω, f ≠ 0 ∧
      (∀ l, degreeOf l f ≤ widths (planeX F) (planeY F) (planeA F) (planeB F) d m a b l) ∧
      ∀ z, aeval z F = 0 → aeval z E = 0 → f ∈ thick (basePoint z) 1 := by
  have hi := (plane_prime hp hw hy).irreducible
  have hr : residue F E ≠ 0 := fun h => hn (residue_dvd hp hw hy he h)
  have hu : RootCap (plane F) (residue F E) a b d m :=
    fun _ _ _ _ _ _ hc _ ht _ hq => h.atRoot hc ht hq
  have hc := sweep_bound hi.ne_zero (plane_degree hw) hx (plane_cap hw) hu
  obtain ⟨f,hf,hd,ho⟩ := hc.eliminate (sweep_ne _ hi hr)
  refine ⟨f,hf,hd,fun _ hz hz' => ho _ _ (meet_order hp.ne_zero hw he hz hz' hm ?_ hy)⟩
  exact degreeOf_le_iff.mpr fun e he => (Nat.le_add_right _ _).trans (h e he).2.1
end Iris71.Geo.Radial
end
end

/- IrisRadialDet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Flow Ruling
open scoped Classical
variable {P : Ideal R} {F g b : R} {H : Raw}
theorem tangent_swap (h : tangent b g ∈ P) : tangent g b ∈ P := by
  rw [tangent_apply] at h ⊢
  rw [mul_comm (pderiv 3 g),mul_comm (pderiv 4 g),←neg_sub]
  exact P.neg_mem h
theorem stable (p : InGraph P F H) (hg : g ∈ P) (hf : tangent b F ∈ P)
    (hj : tangent b (includeRaw (move H)) ∈ P) : tangent b g ∈ P := by
  obtain ⟨n,A,B,he⟩ := p.graph.eliminate hg
  have h₀ : tangent b (includeRaw H) ∈ P := by
    obtain ⟨c,_,hc⟩ := p.lift.proportional p.proportional
    rw [hc,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show tangent b (C c) = 0 by rw [tangent_apply,pderiv_C,pderiv_C,mul_zero,mul_zero,sub_zero],
      mul_zero,add_zero]
    exact P.mul_mem_left _ hf
  have hm : tangent b (g * includeRaw (Flow.slope H ^ n)) ∈ P := by
    rw [he,map_add,Derivation.leibniz,Derivation.leibniz]
    simp only [smul_eq_mul]
    exact P.add_mem (P.add_mem (P.mul_mem_left _ hj) (P.mul_mem_right _ p.graph.law))
      (P.add_mem (P.mul_mem_left _ h₀) (P.mul_mem_right _ p.graph.main))
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_pow] at hm
  have h₁ := (P.add_mem_iff_right (P.mul_mem_right _ hg)).mp hm
  exact (p.graph.prime.mem_or_mem h₁).resolve_left fun h =>
    p.graph.live (p.graph.prime.mem_of_pow_mem n h)
theorem axis_det (h : TwoLight P) (p : InGraph P F H) :
    tangent F (includeRaw (move H)) ∉ P := by
  intro he
  obtain ⟨g,hg,b,hb,hne⟩ := h
  apply hne
  rw [←tangent_apply]
  apply stable p hb
  · apply tangent_swap
    exact stable p hg (by rw [tangent_self];exact P.zero_mem) he
  apply tangent_swap
  exact stable p hg (tangent_swap he) (by rw [tangent_self];exact P.zero_mem)
end Iris71.Geo.Radial
end
end

/- IrisRadialLaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Flow Ruling
open scoped Classical
variable {P : Ideal R} {F J N D : R} {H : Raw} {d : ℕ} {z : Fin 5 → Ω}
def topH (H : Raw) := includeRaw (drift H)
def botH (H : Raw) := includeRaw (Flow.slope H)
def jetH (H : Raw) := includeRaw (move H)
theorem graph_shift (H : Raw) : jetH H = botH H * MvPolynomial.X 2 + topH H := by
  rw [jetH,move,map_add,map_mul,show includeRaw (MvPolynomial.X 2) = MvPolynomial.X 2 from map_X ..,
    add_comm,mul_comm];rfl
theorem graph_bottom (p : InGraph P F H) (hw : degreeOf 2 F = 0) :
    Dims (botH H) (planeX F-1) (planeY F-1) (planeA F) (planeB F) := by
  have h := dims_raw (p.lift.fits hw).vertical
  intro e he
  rw [botH,Flow.slope,two_mul,map_add] at he
  exact h e ((Finset.mem_union.mp (support_add he)).elim id id)
theorem active_slope (p : InGraph P F H) (h : aeval z (botH H) ≠ 0) :
    aeval z (pderiv 1 F) ≠ 0 := by
  obtain ⟨c,_,hc⟩ := p.lift.proportional p.proportional
  have he : botH H = 2*pderiv 1 (includeRaw H) := by
    rw [botH,Flow.slope,map_mul,map_ofNat,includeRaw,pderiv_map]
  intro hz
  apply h
  rw [he,hc,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,map_mul,hz,mul_zero,mul_zero]
theorem make_law (q : PlaneLaw P F d) (p : InGraph P F H) (hy : 0 < planeY F) :
    ∃ G, Law F (jetH H) (topH H) (botH H) G := by
  let _ : Fact (Irreducible (plane F)) := ⟨(plane_prime q.prime q.free hy).irreducible⟩
  have h := p.lift.fits q.free
  have ht : degreeOf 2 (topH H) = 0 := (raw_var ..).trans h.drift.free
  have hb : degreeOf 2 (botH H) = 0 := by
    rw [botH,Flow.slope,two_mul,map_add]
    exact freeW_add ((raw_var ..).trans h.vertical.free) ((raw_var ..).trans h.vertical.free)
  have hn : residue F (botH H) ≠ 0 := fun he => p.graph.live ((q.test _ hb).mpr
    (residue_dvd q.prime q.free hy hb he))
  refine ⟨-residue F (topH H) / residue F (botH H),
    q.prime,q.free,graph_shift H,ht,hb,hn,hy,q.xy,?_,graph_bottom p q.free,?_⟩
  · intro e he
    obtain ⟨h₁,h₂,h₃⟩ := dims_raw h.drift e he
    exact ⟨h₁,h₂.trans (min_le_right ..),h₃⟩
  rw [mul_comm,div_mul_cancel₀ _ hn]
end Iris71.Geo.Radial
end
end

/- IrisRadialShape -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Atlas71.Multi
open scoped Classical
variable {D N J F Q : R} {x y a b d w c e : ℕ} {G : Root F}
theorem Dims.relax (h : Dims F x y a b) (hx : x ≤ d) (hy : y ≤ w)
    (ha : a ≤ c) (hb : b ≤ e) : Dims F d w c e := by
  intro m hm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h m hm
  exact ⟨h₁.trans hx,h₂.trans hy,h₃.trans ha,h₄.trans hb⟩
theorem Dims.sub (h : Dims F x y a b) (g : Dims Q x y a b) : Dims (F-Q) x y a b := by
  intro m hm
  exact (Finset.mem_union.mp (support_sub _ _ _ hm)).elim (h m) (g m)
theorem Dims.mul (h : Dims F x y a b) (g : Dims Q d w c e) :
    Dims (F*Q) (x+d) (y+w) (a+c) (b+e) := by
  intro m hm
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h i hi
  obtain ⟨g₁,g₂,g₃,g₄⟩ := g j hj
  simp only [Finsupp.add_apply]
  omega
theorem Dims.partial (h : Dims F x y a b) (i : Fin 5) :
    Dims (pderiv i F) x y a b := by
  intro m hm
  have hh := h _ (support_partial hm)
  simp only [Finsupp.add_apply] at hh
  omega
theorem Dims.det (h : Dims F x y a b) (g : Dims Q d w c e) :
    Dims (tangent F Q) (x+d) (y+w) (a+c) (b+e) := by
  rw [tangent_apply]
  exact ((h.partial 3).mul (g.partial 4)).sub ((h.partial 4).mul (g.partial 3))
theorem Dims.first (h : Dims F x y a b) : degreeOf 3 F ≤ a :=
  degreeOf_le_iff.mpr fun m hm => (h m hm).2.2.1
theorem Dims.second (h : Dims F x y a b) : degreeOf 4 F ≤ b :=
  degreeOf_le_iff.mpr fun m hm => (h m hm).2.2.2
theorem Law.seed (p : Law F J N D G) (h : tangent F J ≠ 0) :
    0 < planeA F ∧ 0 < planeB F := by
  have he (i : Fin 5) (hf : degreeOf i F = 0) (h₁ : degreeOf i D ≤ degreeOf i F)
      (h₂ : degreeOf i N ≤ degreeOf i F) (hi : i ≠ 2) :
      pderiv i F = 0 ∧ pderiv i J = 0 := by
    have hu (Q : R) (hQ : degreeOf i Q ≤ degreeOf i F) : pderiv i Q = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hl => mem_vars_iff_degreeOf_ne_zero.mp hl
        (Nat.eq_zero_of_le_zero (hQ.trans hf.le)))
    refine ⟨hu _ le_rfl,?_⟩
    rw [p.shift,map_add,pderiv_mul,hu _ h₁,hu _ h₂,pderiv_X_of_ne (Ne.symm hi),
      zero_mul,mul_zero,add_zero,add_zero]
  rw [tangent_apply] at h
  constructor
  · by_contra! hz
    obtain ⟨h₁,h₂⟩ := he 3 (Nat.eq_zero_of_le_zero hz) p.balance.bottom.first
      p.balance.top.first (by decide)
    rw [h₁,h₂,zero_mul,mul_zero,sub_zero] at h;exact h rfl
  by_contra! hz
  obtain ⟨h₁,h₂⟩ := he 4 (Nat.eq_zero_of_le_zero hz) p.balance.bottom.second
    p.balance.top.second (by decide)
  rw [h₁,h₂,zero_mul,mul_zero,sub_zero] at h;exact h rfl
def exceptionEq (F N D : R) := D*tangent F N - N*tangent F D
theorem Law.exception_dims (p : Law F J N D G) :
    Dims (exceptionEq F N D) (3*planeX F-1) (3*planeY F) (3*planeA F) (3*planeB F) := by
  have h := dims_plane p.free
  have hy := p.balance.positive
  have hx := p.balance.ordered
  exact ((p.balance.bottom.mul (h.det p.balance.top)).relax (by omega) (by omega)
    (by omega) (by omega)).sub ((p.balance.top.mul (h.det p.balance.bottom)).relax
      (by omega) (by omega) (by omega) (by omega))
end Iris71.Geo.Radial
end
end

/- IrisRadialBad -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Flow Ruling Koala73.Geometry
open scoped Classical
variable {P : Ideal R} {D N J F Q : R} {G : Root F} {H : Raw}
variable {z : Fin 5 → Ω} {d : ℕ}
theorem tangent_free (hw : degreeOf 2 F = 0) (hq : degreeOf 2 Q = 0) :
    degreeOf 2 (tangent F Q) = 0 := by
  rw [tangent_apply]
  exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le
    (freeW_mul (deriv_free hw 3) (deriv_free hq 4)).le
    (freeW_mul (deriv_free hw 4) (deriv_free hq 3)).le))
theorem Law.exception_free (p : Law F J N D G) : degreeOf 2 (exceptionEq F N D) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans (max_le
    (freeW_mul p.bottom_free (tangent_free p.free p.top_free)).le
    (freeW_mul p.top_free (tangent_free p.free p.bottom_free)).le))
theorem Law.exception_eq (p : Law F J N D G) :
    exceptionEq F N D = D*tangent F J - J*tangent F D := by
  have ht : tangent F (MvPolynomial.X 2) = 0 := by
    rw [tangent_apply,pderiv_X_of_ne (by decide : (2:Fin 5) ≠ 4),
      pderiv_X_of_ne (by decide : (2:Fin 5) ≠ 3),mul_zero,mul_zero,sub_zero]
  rw [p.shift,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ht,exceptionEq]
  ring
theorem exception_proper (q : PlaneLaw P F d) (p : InGraph P F H) (h : TwoLight P)
    (l : Law F (jetH H) (topH H) (botH H) G) :
    ¬F ∣ exceptionEq F (topH H) (botH H) := by
  intro hd
  have hm := (q.test _ l.exception_free).mpr hd
  rw [l.exception_eq] at hm
  have he := P.add_mem hm (P.mul_mem_right (tangent F (botH H)) (show jetH H ∈ P from p.graph.law))
  rw [sub_add_cancel] at he
  exact axis_det h p ((p.graph.prime.mem_or_mem he).resolve_left p.graph.live)
theorem exception_zero (p : InGraph P F H) (l : Law F (jetH H) (topH H) (botH H) G)
    (hf : aeval z F = 0) (hj : aeval z (jetH H) = 0)
    (hz : ¬Regular F (jetH H) (botH H) z) : aeval z (exceptionEq F (topH H) (botH H)) = 0 := by
  rw [l.exception_eq,map_sub,map_mul,map_mul,hj,zero_mul,sub_zero]
  by_contra he
  exact hz ⟨hf,hj,left_ne_zero_of_mul he,active_slope p (left_ne_zero_of_mul he),
    right_ne_zero_of_mul he⟩
def badDegree (x y : ℕ) := y*(3*x-1)+(x-y)*(3*y)
def badHeight (y a b : ℕ) := 6*y*(a+p7000*b)
theorem exception_bound (q : PlaneLaw P F d) (p : InGraph P F H) (h : TwoLight P)
    (l : Law F (jetH H) (topH H) (botH H) G)
    (ha : 6 * planeY F * planeA F < p7000) :
    ∃ f : MvPolynomial (Fin 2) Ω, f ≠ 0 ∧
      degreeOf 0 f ≤ badHeight (planeY F) (planeA F) (planeB F) ∧
      degreeOf 1 f ≤ badDegree (planeX F) (planeY F) ∧
      ∀ z : Fin 5 → Ω, z 4 = z 3 ^ p7000 → aeval z F = 0 → aeval z (jetH H) = 0 →
        ¬Regular F (jetH H) (botH H) z → f ∈ thick ![z 3,z 0] 1 := by
  obtain ⟨f,hf,hd,ho⟩ := meet_polynomial l.prime l.free l.balance.positive l.balance.ordered
    l.exception_free (exception_proper q p h l) l.exception_dims
    (Nat.mul_pos (by decide) l.balance.positive)
  have h₁ : degreeOf 1 f ≤ 6 * planeY F * planeA F := (hd 1).trans_eq (by
    simp only [Gauss.widths,Matrix.cons_val_one,Matrix.cons_val_zero];ring)
  have h₂ : degreeOf 2 f ≤ 6 * planeY F * planeB F := (hd 2).trans_eq (by
    simp [Gauss.widths];ring)
  obtain ⟨hn,hh,hy⟩ := collapse_bounds hf (h₁.trans_lt ha)
  refine ⟨_,hn,hh.trans ?_,hy.trans (hd 0),?_⟩
  · exact (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by rw [badHeight];ring)
  intro z hz hx hj he
  exact collapse_order hz (ho z hx (exception_zero p l hx hj he))
end Iris71.Geo.Radial
end
end

/- AtlasOuter71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K ι τ σ κ : Type} [Field K]
variable {A A' D : Submodule K (ι → K)} {B B' E : Submodule K (τ → K)}
variable {n m k j : ℕ}
def along (K : Type) [Field K] (p : σ → ι) : (ι → K) →ₐ[K] (σ → K) :=
  AlgHom.pi (fun z => Pi.evalAlgHom K _ (p z))
def rect (A : Submodule K (ι → K)) (B : Submodule K (τ → K)) : Submodule K (ι × τ → K) :=
  A.map (along K Prod.fst).toLinearMap * B.map (along K Prod.snd).toLinearMap
theorem rect_mono (ha : A ≤ A') (hb : B ≤ B') : rect A B ≤ rect A' B' :=
  mul_le_mul' (Submodule.map_mono ha) (Submodule.map_mono hb)
theorem independent [Fintype σ] [Fintype κ] {a : σ → ι → K} {b : κ → τ → K}
    (ha : LinearIndependent K a) (hb : LinearIndependent K b) :
    LinearIndependent K (fun i : σ × κ => fun x : ι × τ => a i.1 x.1 * b i.2 x.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g h u
  rw [Fintype.sum_prod_type] at h
  refine Fintype.linearIndependent_iff.mp hb (fun j => g (u.1,j)) ?_ u.2
  ext y
  have hh : ∑ i, (∑ j, g (i,j) * b j y) • a i = 0 := by
    ext x
    have hy := congrFun h (x,y)
    simpa only [Finset.sum_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using hy
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
    Fintype.linearIndependent_iff.mp ha _ hh u.1
theorem rect_span (a : σ → ι → K) (b : κ → τ → K) :
    rect (Submodule.span K (Set.range a)) (Submodule.span K (Set.range b)) =
      Submodule.span K (Set.range (fun i : σ × κ => fun x : ι × τ => a i.1 x.1 * b i.2 x.2)) := by
  rw [rect,Submodule.map_span,Submodule.map_span,Submodule.span_mul_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
theorem own_basis (A : Submodule K (ι → K)) [Module.Finite K A] :
    ∃ a : Fin (finrank K A) → ι → K, LinearIndependent K a ∧ Submodule.span K (Set.range a) = A := by
  let b := finBasis K A
  refine ⟨A.subtype ∘ b,b.linearIndependent.map' _ A.ker_subtype,?_⟩
  rw [Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,A.range_subtype]
theorem rect_rank (A : Submodule K (ι → K)) (B : Submodule K (τ → K))
    [Module.Finite K A] [Module.Finite K B] : finrank K (rect A B) = finrank K A * finrank K B := by
  obtain ⟨a,ha,h⟩ := own_basis A
  obtain ⟨b,hb,h'⟩ := own_basis B
  have he := rect_span a b
  rw [h,h'] at he
  rw [he,finrank_span_eq_card (independent ha hb),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
instance finite_rect (A : Submodule K (ι → K)) (B : Submodule K (τ → K))
    [Module.Finite K A] [Module.Finite K B] : Module.Finite K (rect A B) := by
  unfold rect
  exact Module.Finite.iff_fg.mpr (Submodule.FG.of_finite.mul Submodule.FG.of_finite)
theorem rect_slice {f : ι × τ → K} (h : f ∈ rect A B) (y : τ) :
    (fun x => f (x,y)) ∈ A := by
  apply Submodule.mul_induction_on (M:=A.map (along K (Prod.fst : ι × τ → ι)).toLinearMap)
    (N:=B.map (along K Prod.snd).toLinearMap) (C:=fun f => (fun x => f (x,y)) ∈ A) h
  · intro x hx z hz
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hz
    change (fun x => a x * b y) ∈ A
    simpa only [Pi.smul_def,smul_eq_mul,mul_comm] using A.smul_mem (b y) ha
  · intro x z hx hz; exact A.add_mem hx hz
theorem rect_disjoint (h : Disjoint A A') : Disjoint (rect A B) (rect A' B') := by
  rw [Submodule.disjoint_def]
  intro f hf hg
  ext ⟨x,y⟩
  exact congrFun (Submodule.disjoint_def.mp h _ (rect_slice hf y) (rect_slice hg y)) x
theorem rect_left (A A' : Submodule K (ι → K)) (B : Submodule K (τ → K)) :
    rect (A ⊔ A') B = rect A B ⊔ rect A' B := by rw [rect,Submodule.map_sup,Submodule.sup_mul];rfl
theorem part (h : A ≤ A') : ∃ U, Disjoint A U ∧ A' = A ⊔ U := by
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl A
  refine ⟨U ⊓ A',hU.disjoint.mono_right inf_le_left,?_⟩
  rw [←sup_inf_assoc_of_le U h,hU.sup_eq_top,top_inf_eq]
theorem corner {T : Submodule K (ι × τ → K)} (h : A ≤ A') (h₁ : rect A B ≤ T)
    (h₂ : T ≤ rect A B') :
    rect A' B ⊓ T = rect A B := by
  obtain ⟨U,hu,rfl⟩ := part h
  have hh := (rect_disjoint (B:=B') (B':=B) hu).mono_left h₂
  rw [rect_left,sup_inf_assoc_of_le _ h₁,inf_comm (rect U B),hh.eq_bot,sup_bot_eq]
theorem appended {T : Submodule K (ι × τ → K)}
    [Module.Finite K A] [Module.Finite K A'] [Module.Finite K B] [Module.Finite K T]
    (h : A ≤ A') (h₁ : rect A B ≤ T) (h₂ : T ≤ rect A B') :
    (finrank K ↥(rect A' B ⊔ T):ℤ) = (finrank K A' - (finrank K A:ℤ))*finrank K B + finrank K T := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (rect A' B) T
  rw [corner h h₁ h₂,rect_rank,rect_rank] at he
  have hs := congrArg (fun x : ℕ => (x:ℤ)) he
  push_cast at hs
  rw [sub_mul]
  omega
end Atlas71.Multi.External
end
end

/- AtlasSplice71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K ι τ σ κ : Type} [Field K]
variable {A A' D : Submodule K (ι → K)} {B B' E : Submodule K (τ → K)}
variable {n m k j : ℕ}
abbrev Seq := ℕ → ℤ
def tail (g : Seq) : Seq := fun n => g (n+1)
def fuse (f g : Seq) : Seq
 | 0 => f 0 * g 0
 | n+1 => diff f n * g 0 + fuse f (tail g) n
theorem fuse_const (c : ℤ) (g : Seq) (n : ℕ) : fuse (fun _ => c) g n = c*g n := by
  induction n generalizing g with
  | zero => rw [fuse]
  | succ n ih => rw [fuse,ih];simp [diff,tail]
theorem fuse_sub_left (f g u : Seq) :
    fuse (fun i => f i-g i) u = fun i => fuse f u i - fuse g u i := by
  ext n
  induction n generalizing u with
  | zero => simp [fuse,sub_mul]
  | succ n ih => rw [fuse,fuse,fuse,ih];unfold diff;ring
theorem fuse_sub_right (f g u : Seq) :
    fuse u (fun i => f i-g i) = fun i => fuse u f i - fuse u g i := by
  ext n
  induction n generalizing f g with
  | zero => simp [fuse,mul_sub]
  | succ n ih =>
    rw [fuse,fuse,fuse,show tail (fun i => f i-g i) =
      fun i => tail f i-tail g i from rfl,ih];ring
theorem fuse_diff (f g : Seq) :
    diff (fuse f g) = fun n => fuse (diff f) g n + f 0*diff g n := by
  ext n
  induction n generalizing g with
  | zero =>
    simp only [diff,fuse,tail]
    ring
  | succ n ih =>
    have he : fuse f (tail g) (n+1)-fuse f (tail g) n =
        fuse (diff f) (tail g) n + f 0*diff g (n+1) := ih (tail g)
    change fuse f g (n+1+1) - fuse f g (n+1) = _
    have aux (t : Seq) (k : ℕ) : fuse t g (k+1) = diff t k * g 0 + fuse t (tail g) k := rfl
    rw [aux f,aux f,aux (diff f)]
    unfold diff at he ⊢
    linear_combination he
theorem diff_add (f g : Seq) (m : ℕ) (c : ℤ) :
    diff^[m] (fun i => f i+c*g i) = fun i => diff^[m] f i+c*diff^[m] g i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply',ih]
    ext i
    unfold diff;ring
theorem diff_more {g : Seq} {c : ℤ} (hg : diff^[m] g = fun _ => c) (k : ℕ) :
    diff^[k+m] (diff g) = fun _ => 0 := by
  rw [←Function.iterate_succ_apply, ←Nat.add_succ, Function.iterate_add_apply,
    Function.iterate_succ_apply', hg]
  have hz : diff (fun _ => c) = (fun _ => 0) := by ext;simp [diff]
  simp only [hz]
  exact Function.iterate_fixed (show diff (fun _ => 0) = (fun _ => 0) from by ext;simp [diff]) _
theorem fuse_degree {f g : Seq} {a b : ℤ} (hf : diff^[n] f = fun _ => a)
    (hg : diff^[m] g = fun _ => b) :
    diff^[n+m] (fuse f g) = fun _ => a*b := by
  induction n generalizing f with
  | zero =>
    rw [Function.iterate_zero_apply] at hf
    rw [zero_add,hf,show fuse (fun _ => a) g = _ from funext (fuse_const a g)]
    have ht := diff_add (fun _ => 0) g m a
    rw [hg,Function.iterate_fixed (show diff (fun _ => 0) = (fun _ => 0)
      from by ext;simp [diff])] at ht
    simpa using ht
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hf
    rw [Nat.succ_add,Function.iterate_succ_apply,fuse_diff,diff_add,ih hf,diff_more hg]
    simp
end Atlas71.Multi.External
end
end

/- AtlasStair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K ι τ σ κ : Type} [Field K]
variable {A A' D : Submodule K (ι → K)} {B B' E : Submodule K (τ → K)}
variable {n m k j : ℕ}
variable {U : Submodule K (ι × τ → K)}
def left (τ : Type) (A : Submodule K (ι → K)) :=
  A.map (along K (Prod.fst : ι × τ → ι)).toLinearMap
def right (ι : Type) (B : Submodule K (τ → K)) :=
  B.map (along K (Prod.snd : ι × τ → τ)).toLinearMap
def stair (D : Submodule K (ι → K)) (E : Submodule K (τ → K))
    (A : Submodule K (ι → K)) (B : Submodule K (τ → K)) (n : ℕ) :=
  (left τ D ⊔ right ι E)^n * rect A B
theorem stair_right (D : Submodule K (ι → K)) (E : Submodule K (τ → K))
    (A : Submodule K (ι → K)) (B : Submodule K (τ → K)) (n : ℕ) :
    right ι E * stair D E A B n = stair D E A (E*B) n := by
  rw [stair,mul_left_comm,stair,rect,rect,right,Submodule.map_mul,mul_left_comm _ (A.map _)]
theorem stair_low (n : ℕ) :
    rect (D^n*A) B ≤ stair D E A B n := by
  rw [stair,rect,rect,Submodule.map_mul,Submodule.map_pow,mul_assoc]
  exact mul_le_mul' (pow_le_pow_left' (show left τ D ≤ _ from le_sup_left) n) le_rfl
theorem stair_top (hD : Good D) (hE : Good E) (n : ℕ) :
    stair D E A B n ≤ rect (D^n*A) (E^n*B) := by
  rw [stair,rect,rect,Submodule.map_mul,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow,
    mul_mul_mul_comm]
  have h₁ : (1:ι × τ → K) ∈ left τ D := ⟨1,hD.1,rfl⟩
  have h₂ : (1:ι × τ → K) ∈ right ι E := ⟨1,hE.1,rfl⟩
  rw [←mul_pow]
  refine mul_le_mul' (pow_le_pow_left' ?_ n) le_rfl
  refine sup_le (fun x hx => ?_) (fun x hx => ?_)
  · simpa [left,right] using Submodule.mul_mem_mul hx h₂
  · simpa [left,right] using Submodule.mul_mem_mul h₁ hx
theorem join_succ {R : Type} [CommRing R] [Algebra K R] (C F : Submodule K R) (n : ℕ) :
    (C ⊔ F)^(n+1) = C^(n+1) ⊔ F*(C ⊔ F)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply le_antisymm
    · rw [pow_succ',Submodule.sup_mul]
      apply sup_le _ le_sup_right
      rw [ih,Submodule.mul_sup,←pow_succ',mul_left_comm C F]
      exact sup_le_sup le_rfl (mul_le_mul' le_rfl (by
        rw [← ih,pow_succ']
        exact mul_le_mul' le_sup_left le_rfl))
    apply sup_le (pow_le_pow_left' le_sup_left _)
    rw [pow_succ' _ (n+1)]
    exact mul_le_mul' le_sup_right le_rfl
theorem stair_succ (n : ℕ) : stair D E A B (n+1) =
    rect (D^(n+1)*A) B ⊔ stair D E A (E*B) n := by
  rw [←stair_right,stair,join_succ,Submodule.sup_mul,mul_assoc (right ι E),stair]
  rw [rect,rect,Submodule.map_mul,Submodule.map_pow,mul_assoc]
  rfl
theorem stair_good (hD : Good D) (hE : Good E) (ha : Good A) (hb : Good B) (n : ℕ) :
    Good (stair D E A B n) := by
  have := hD.2
  have := hE.2
  have := ha.2
  have := hb.2
  have hu : Good (left τ D ⊔ right ι E) :=
    ⟨Submodule.mem_sup_left ⟨1,hD.1,rfl⟩,by unfold left right; infer_instance⟩
  exact (hu.pow _).mul ⟨by
    simpa [rect,left,right] using Submodule.mul_mem_mul (show (1:ι × τ → K) ∈ left τ A from ⟨1,ha.1,rfl⟩)
      (show (1:ι × τ → K) ∈ right ι B from ⟨1,hb.1,rfl⟩),inferInstance⟩
def counts (D A : Submodule K (ι → K)) (n : ℕ) : ℤ := finrank K ↥(D^n*A)
theorem stair_rank (hD : Good D) (hE : Good E) (ha : Good A) (hb : Good B) (n : ℕ) :
    (finrank K (stair D E A B n) : ℤ) = fuse (counts D A) (counts E B) n := by
  induction n generalizing B with
  | zero =>
    have := ha.2
    have := hb.2
    rw [stair,fuse,counts,counts,pow_zero,pow_zero,pow_zero,one_mul,one_mul,one_mul,rect_rank,Nat.cast_mul]
  | succ n ih =>
    have h₁ : D^n*A ≤ D^(n+1)*A := by
      rw [pow_succ']
      exact mul_le_mul' (by simpa using mul_le_mul' (Submodule.one_le.mpr hD.1) (le_refl (D^n))) le_rfl
    have h₂ : rect (D^n*A) B ≤ stair D E A (E*B) n :=
      le_trans (rect_mono le_rfl (by simpa using mul_le_mul' (Submodule.one_le.mpr hE.1) (le_refl B))) (stair_low _)
    have hm : counts E (E*B) = tail (counts E B) := by
      ext i; rw [tail,counts,counts,pow_succ,mul_assoc]
    have := ((hD.pow n).mul ha).2
    have := ((hD.pow (n+1)).mul ha).2
    have := hb.2
    have := (stair_good hD hE ha (hE.mul hb) n).2
    rw [stair_succ,appended h₁ h₂ (stair_top hD hE n),ih (hE.mul hb),hm,fuse]
    have hz : counts E B 0 = finrank K B := by rw [counts,pow_zero,one_mul]
    rw [hz];rfl
end Atlas71.Multi.External
end
end

/- AtlasProductSet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
abbrev pts (P : Ideal L) := ↥(zeroLocus K P)
def actual (P : Ideal L) : L →ₐ[K] (pts P → K) :=
  AlgHom.pi (fun x => aeval x.val)
def paired (P : Ideal L) (Q : Ideal R) : Z →ₐ[K] (pts P × pts Q → K) :=
  AlgHom.pi (fun x => aeval (Sum.elim x.1.val x.2.val))
def outer (P : Ideal L) (Q : Ideal R) := RingHom.ker (paired P Q)
variable (K ι τ) in
def lmap : L →ₐ[K] Z := rename Sum.inl
variable (K ι τ) in
def rmap : R →ₐ[K] Z := rename Sum.inr
def west (τ : Type) (A : Submodule K L) := carry (lmap K ι τ) A
def east (ι : Type) (B : Submodule K R) := carry (rmap K ι τ) B
def both (D : Submodule K L) (E : Submodule K R) := west τ D ⊔ east ι E
def dual (A : Submodule K L) (B : Submodule K R) := west τ A * east ι B
theorem paired_west (P : Ideal L) (Q : Ideal R) (f : L) :
    paired P Q (lmap K ι τ f) = along K Prod.fst (actual P f) := by
  ext ⟨x,y⟩
  change aeval (Sum.elim x.val y.val) (rename Sum.inl f) = aeval x.val f
  rw [aeval_rename];rfl
theorem paired_east (P : Ideal L) (Q : Ideal R) (f : R) :
    paired P Q (rmap K ι τ f) = along K Prod.snd (actual Q f) := by
  ext ⟨x,y⟩
  change aeval (Sum.elim x.val y.val) (rename Sum.inr f) = aeval y.val f
  rw [aeval_rename];rfl
variable [Finite ι] [Finite τ] [IsAlgClosed K]
theorem actual_ker (hp : P.IsPrime) : RingHom.ker (actual P) = P := by
  ext f
  rw [RingHom.mem_ker]
  constructor
  · intro h
    rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) P]
    exact fun x hx => congrFun h ⟨x,hx⟩
  intro h
  ext x
  exact x.property f h
theorem vanish (hp : P.IsPrime) {f : L} :
    (∀ x : pts P, aeval x.val f = 0) ↔ f ∈ P := by
  conv => rhs; rw [←actual_ker hp]
  rw [RingHom.mem_ker]
  exact ⟨fun h => funext h,fun h x => congrFun h x⟩
theorem find (hp : P.IsPrime) {f : L} (hf : f ∉ P) :
    ∃ x : pts P, aeval x.val f ≠ 0 := not_forall.mp (mt (vanish hp).mp hf)
end Atlas71.Multi.External
end
end

/- AtlasOuterPrime71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
theorem slice_west (x : ι → K) (f : Z) :
    ∃ g : R, ∀ y : τ → K, aeval y g = aeval (Sum.elim x y) f := by
  refine ⟨aeval (Sum.elim (C ∘ x) MvPolynomial.X) f,?_⟩
  intro y
  have he : (aeval y).comp (aeval (Sum.elim (C ∘ x) MvPolynomial.X)) = aeval (Sum.elim x y) := by
    ext i
    cases i <;> simp
  exact DFunLike.congr_fun he f
theorem slice_east (y : τ → K) (f : Z) :
    ∃ g : L, ∀ x : ι → K, aeval x g = aeval (Sum.elim x y) f := by
  refine ⟨aeval (Sum.elim MvPolynomial.X (C ∘ y)) f,?_⟩
  intro x
  have he : (aeval x).comp (aeval (Sum.elim MvPolynomial.X (C ∘ y))) = aeval (Sum.elim x y) := by
    ext i
    cases i <;> simp
  exact DFunLike.congr_fun he f
theorem outer_mem {f : Z} : f ∈ outer P Q ↔
    ∀ x : pts P, ∀ y : pts Q, aeval (Sum.elim x.val y.val) f = 0 := by
  rw [outer,RingHom.mem_ker]
  exact ⟨fun h x y => congrFun h (x,y),fun h => funext (fun x => h x.1 x.2)⟩
variable [Finite ι] [Finite τ] [IsAlgClosed K]
theorem outer_prime (hp : P.IsPrime) (hq : Q.IsPrime) : (outer P Q).IsPrime := by
  constructor
  · intro he
    obtain ⟨x,hx⟩ := find hp hp.one_notMem
    obtain ⟨y,hy⟩ := find hq hq.one_notMem
    have ht : (1:Z) ∈ outer P Q := by rw [he];trivial
    exact one_ne_zero (by simpa only [map_one] using (outer_mem.mp ht x y))
  intro f g h
  rw [outer_mem] at h ⊢
  rw [outer_mem]
  by_contra! hh
  obtain ⟨⟨x,y,hf⟩,⟨x',y',hg⟩⟩ := hh
  obtain ⟨q,h₁⟩ := slice_west x.val f
  obtain ⟨r,h₂⟩ := slice_west x'.val g
  have hq₁ : q ∉ Q := fun ht => hf ((h₁ y.val).symm.trans (y.property _ ht))
  have hq₂ : r ∉ Q := fun ht => hg ((h₂ y'.val).symm.trans (y'.property _ ht))
  obtain ⟨z,hz⟩ := find hq (fun h : q*r ∈ Q => (hq.mem_or_mem h).elim hq₁ hq₂)
  rw [map_mul,h₁,h₂] at hz
  obtain ⟨a,ha⟩ := slice_east z.val f
  obtain ⟨b,hb⟩ := slice_east z.val g
  have ht : a*b ∈ P := by
    rw [←vanish hp]
    intro t
    rw [map_mul,ha,hb,←map_mul]
    exact h t z
  rcases hp.mem_or_mem ht with h|h
  · exact left_ne_zero_of_mul hz ((ha x.val).symm.trans (x.property _ h))
  · exact right_ne_zero_of_mul hz ((hb x'.val).symm.trans (x'.property _ h))
end Atlas71.Multi.External
end
end

/- AtlasOuterCol71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
section
variable {M N : Type} [CommRing M] [CommRing N] [Algebra K M] [Algebra K N]
    {W : Submodule K M}
theorem valid_map (h : Good W) (φ : M →ₐ[K] N) : Good (W.map φ.toLinearMap) := by
  have := h.2
  exact ⟨⟨1,h.1,map_one φ⟩,inferInstance⟩
theorem col_map (h : Good W) (φ : M →ₐ[K] N) :
    col (RingHom.ker φ) W = finrank K (W.map φ.toLinearMap) := by
  have := h.2
  have he : LinearMap.ker φ.toLinearMap = (RingHom.ker φ).restrictScalars K := by ext; rfl
  have hi := image_rank W φ.toLinearMap
  rw [he] at hi
  rw [col_eq];omega
end
theorem west_good (τ : Type) (ha : Good A) : Good (west τ A) := valid_map ha _
theorem east_good (ι : Type) (hb : Good B) : Good (east ι B) := valid_map hb _
theorem dual_good (ha : Good A) (hb : Good B) : Good (dual A B) :=
  (west_good τ ha).mul (east_good ι hb)
theorem both_good (hD : Good D) (hE : Good E) : Good (both D E) := by
  have := (west_good τ hD).2
  have := (east_good ι hE).2
  exact ⟨Submodule.mem_sup_left (west_good τ hD).1,by unfold both;infer_instance⟩
theorem map_west (P : Ideal L) (Q : Ideal R) (A : Submodule K L) :
    (west τ A).map (paired P Q).toLinearMap =
      left (pts Q) (A.map (actual P).toLinearMap) := by
  rw [west,carry,left,←Submodule.map_comp,←Submodule.map_comp]
  exact congrArg (fun g => A.map g) (LinearMap.ext (paired_west P Q))
theorem map_east (P : Ideal L) (Q : Ideal R) (B : Submodule K R) :
    (east ι B).map (paired P Q).toLinearMap =
      right (pts P) (B.map (actual Q).toLinearMap) := by
  rw [east,carry,right,←Submodule.map_comp,←Submodule.map_comp]
  exact congrArg (fun g => B.map g) (LinearMap.ext (paired_east P Q))
def columns (P : Ideal L) (D A : Submodule K L) : Seq := fun i => col P (D^i*A)
variable [Finite ι] [Finite τ] [IsAlgClosed K]
theorem actual_rank (hp : P.IsPrime) (hD : Good D) (ha : Good A) :
    columns P D A = counts (D.map (actual P).toLinearMap) (A.map (actual P).toLinearMap) := by
  ext i
  rw [columns,counts,← Submodule.map_pow,←Submodule.map_mul,
    ←col_map ((hD.pow i).mul ha), actual_ker hp]
theorem outer_rank (hp : P.IsPrime) (hq : Q.IsPrime) (hD : Good D) (hE : Good E)
    (ha : Good A) (hb : Good B) :
    columns (outer P Q) (both D E) (dual A B) = fuse (columns P D A) (columns Q E B) := by
  ext i
  rw [actual_rank hp hD ha,actual_rank hq hE hb,←stair_rank
    (valid_map hD _) (valid_map hE _) (valid_map ha _) (valid_map hb _)]
  rw [columns,outer,col_map (((both_good hD hE).pow _).mul (dual_good ha hb)),
    Submodule.map_mul,Submodule.map_pow,both,dual,Submodule.map_mul,Submodule.map_sup,
    map_east,map_west,map_east,map_west]
  rfl
end Atlas71.Multi.External
end
end

/- AtlasOuterChanges71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
def changes (P : Ideal L) (D A : Submodule K L) (l : List (Submodule K L)) : Seq :=
  fun i => moves l (col P) (D^i*A)
def separate (l : List (Submodule K L)) (r : List (Submodule K R)) :=
  l.map (west τ) ++ r.map (east ι)
theorem changes_cons (P : Ideal L) (D A F : Submodule K L) (l : List (Submodule K L)) :
    changes P D A (F::l) = fun i => changes P D (A*F) l i - changes P D A l i := by
  ext i
  rw [changes,changes,changes,moves_cons,mul_assoc]
theorem changes_pow (P : Ideal L) (D A : Submodule K L) (l : List (Submodule K L)) (n t : ℕ) :
    diff^[n] (changes P D A l) t = changes P D A (List.replicate n D ++ l) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',diff,ih,ih,List.replicate_succ,List.cons_append]
    unfold changes
    rw [moves_cons,pow_succ,mul_right_comm _ D A]
theorem west_mul (τ : Type) (A D : Submodule K L) :
    west τ (A*D) = west τ A * west τ D := Submodule.map_mul _ _ _
theorem east_mul (ι : Type) (B E : Submodule K R) :
    east ι (B*E) = east ι B * east ι E := Submodule.map_mul _ _ _
theorem dual_west (A D : Submodule K L) (B : Submodule K R) :
    dual A B * west τ D = dual (A*D) B := by rw [dual,dual,west_mul,mul_right_comm]
theorem dual_east (A : Submodule K L) (B E : Submodule K R) :
    dual A B * east ι E = dual A (B*E) := by rw [dual,dual,east_mul,mul_assoc]
variable [Finite ι] [Finite τ] [IsAlgClosed K]
theorem outer_changes (hp : P.IsPrime) (hq : Q.IsPrime) (hD : Good D) (hE : Good E)
    (ha : Good A) (hb : Good B) (hl : ProperList l) (hr : ProperList r) :
    changes (outer P Q) (both D E) (dual A B) (separate l r) =
      fuse (changes P D A l) (changes Q E B r) := by
  induction l generalizing A with
  | nil =>
    induction r generalizing B with
    | nil => exact outer_rank hp hq hD hE ha hb
    | cons a r ih =>
      have hg := hr _ (List.mem_cons_self ..)
      rw [show separate ([] : List (Submodule K L)) (a::r) =
        east ι a :: separate ([] : List (Submodule K L)) r from rfl,changes_cons,dual_east,
        ih (hb.mul hg) hr.tail,ih hb hr.tail,changes_cons Q,fuse_sub_right]
  | cons a l ih =>
    have hg := hl _ (List.mem_cons_self ..)
    rw [show separate (a::l) r = west τ a :: separate l r from rfl,changes_cons,
      dual_west,ih (ha.mul hg) hl.tail,ih ha hl.tail,changes_cons P,fuse_sub_left]
end Atlas71.Multi.External
end
end

/- AtlasAxisTrace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
variable {α β : Type} [Fintype α] [Fintype β]
variable {U : α → Submodule K (MvPolynomial ι K)} {W : β → Submodule K (MvPolynomial τ K)}
def sets (D : Submodule K L) (l : List (Submodule K L)) := canon (D::l)
theorem sets_valid [Finite ι] (hD : Good D) (hl : ProperList l) : Valid (sets D l) :=
  canon_valid (hl.cons hD)
theorem sets_D (D : Submodule K L) (l : List (Submodule K L)) :
    ∃ i, sets D l i = D := canon_mem (List.mem_cons_self ..)
theorem sets_l {A : Submodule K L} (D : Submodule K L) (ha : A ∈ l) :
    ∃ i, sets D l i = A := canon_mem (List.mem_cons_of_mem D ha)
theorem axis_high [Finite ι] [Infinite K] (hD : Good D) (hl : ProperList l)
    (hd : dim P ≤ n + l.length) :
    ∃ t, ∀ j ≥ t, diff^[n] (changes P D (product (sets D l)^j) l) =
      fun _ => symbol P (List.replicate n D ++ l) := by
  let u := sets D l
  have hm : ∀ y ∈ List.replicate n D ++ l, ∃ i,u i = y := by
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · rw [(List.mem_replicate.mp h).2]
      exact sets_D _ _
    exact sets_l _ h
  obtain ⟨a,ha⟩ := (symbol_fixed (sets_valid hD hl) hm (I:=P) (by simpa)).uniform
  obtain ⟨k,hk⟩ := sets_D D l
  refine ⟨a,fun j hj => funext fun i => ?_⟩
  have hx := ha (i • unitAt k + fun _ => j) (by intro r;exact hj.trans (Nat.le_add_left ..))
  rw [changes_pow,changes]
  rw [piece_add,← product_pow] at hx
  have ht : piece u (i • unitAt k) = D^i := by
    rw [piece,prod_eq_single k]
    · simp [u,hk,unitAt]
    · intro r _ hr; simp [unitAt,hr]
    · simp
  change piece (sets D l) (i • unitAt k) = D^i at ht
  rwa [ht] at hx
def combine (U : α → Submodule K L) (W : β → Submodule K R) :=
  Sum.elim (west τ ∘ U) (east ι ∘ W)
theorem map_prod_aux {M N : Type} [CommRing M] [CommRing N] [Algebra K M] [Algebra K N]
    (φ : M →ₐ[K] N) (f : α → Submodule K M) (s : Finset α) :
    (∏ i ∈ s, f i).map φ.toLinearMap = ∏ i ∈ s, (f i).map φ.toLinearMap := by
  induction s using Finset.induction_on with
  | empty => simp [Submodule.map_one]
  | @insert i s hi ih => rw [prod_insert hi,Submodule.map_mul,prod_insert hi,ih]
theorem combine_prod (U : α → Submodule K L) (W : β → Submodule K R) :
    product (combine U W) = dual (product U) (product W) := by
  simp only [product,piece,pow_one,Fintype.prod_sum_type,combine,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply,dual,west,east,carry,map_prod_aux]
def linked (D : Submodule K L) (E : Submodule K R)
    (l : List (Submodule K L)) (r : List (Submodule K R)) :=
  extend (combine (sets D l) (sets E r)) (both D E)
theorem linked_valid [Finite ι] [Finite τ] (hD : Good D) (hE : Good E)
    (hl : ProperList l) (hr : ProperList r) : Valid (linked D E l r) := by
  have hg : ∀ i, Good (linked D E l r i) := by
    rintro (_|(_|_))
    · exact both_good hD hE
    · exact west_good _ ((sets_valid hD hl).1 _)
    · exact east_good _ ((sets_valid hE hr).1 _)
  have hu := fun i => (hg i).1
  refine ⟨hg,ample_coords (product_unit hu) ?_⟩
  rintro (i|i)
  · apply product_le hu (some (.inl none))
    exact ⟨MvPolynomial.X i, show MvPolynomial.X i ∈ restrictTotalDegree ι K 1 from by simp [mem_restrictTotalDegree],
      rename_X _ _⟩
  · apply product_le hu (some (.inr none))
    exact ⟨MvPolynomial.X i, show MvPolynomial.X i ∈ restrictTotalDegree τ K 1 from by simp [mem_restrictTotalDegree],
      rename_X _ _⟩
theorem linked_mem (D : Submodule K L) (E : Submodule K R)
    (l : List (Submodule K L)) (r : List (Submodule K R)) (n : ℕ) :
    ∀ y ∈ List.replicate n (both D E) ++ separate l r, ∃ i, linked D E l r i = y := by
  intro y hy
  rcases List.mem_append.mp hy with h|h
  · exact ⟨none,(List.mem_replicate.mp h).2.symm⟩
  rcases List.mem_append.mp h with h|h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi⟩ := sets_l D ha
    exact ⟨some (.inl i),congrArg (west τ) hi⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi⟩ := sets_l E ha
  exact ⟨some (.inr i),congrArg (east ι) hi⟩
end Atlas71.Multi.External
end
end

/- AtlasOuterSymbol71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
theorem linked_pow (D : Submodule K L) (E : Submodule K R)
    (l : List (Submodule K L)) (r : List (Submodule K R)) (n : ℕ) :
    product (linked D E l r)^n = (both D E)^n *
      dual (product (sets D l)^n) (product (sets E r)^n) := by
  have he : product (linked D E l r) =
      product (combine (sets D l) (sets E r)) * both D E := by
    rw [linked,product,piece_extend,pow_one]; rfl
  rw [he,combine_prod,mul_pow,mul_comm,dual,dual,mul_pow]
  simp only [west,east,carry,Submodule.map_pow]
variable [Finite ι] [Finite τ] [IsAlgClosed K] [Infinite K]
theorem outer_symbol (hp : P.IsPrime) (hq : Q.IsPrime) (hD : Good D) (hE : Good E)
    (hl : ProperList l) (hr : ProperList r) (hP : dim P ≤ n + l.length)
    (hQ : dim Q ≤ m + r.length) (hd : dim (outer P Q) ≤ n+m+l.length+r.length) :
    symbol (outer P Q) (List.replicate (n+m) (both D E) ++ separate l r) =
      symbol P (List.replicate n D ++ l)*symbol Q (List.replicate m E ++ r) := by
  have ht : dim (outer P Q) ≤ (List.replicate (n+m) (both D E) ++ separate l r).length := by
    simpa only [separate,List.length_append,List.length_replicate,List.length_map,add_assoc] using hd
  obtain ⟨a,ha⟩ := (symbol_fixed (linked_valid hD hE hl hr)
    (linked_mem D E l r (n+m)) ht).uniform
  obtain ⟨b,hb⟩ := axis_high hD hl hP
  obtain ⟨c,hc⟩ := axis_high hE hr hQ
  let t := a+b+c
  have he := ha (fun _ => t) (fun _ => show a ≤ t from by unfold t;omega)
  rw [←product_pow,linked_pow] at he
  have hx := fuse_degree (hb t (by unfold t;omega)) (hc t (by unfold t;omega))
  rw [←outer_changes hp hq hD hE ((sets_valid hD hl).product_good.pow t)
    ((sets_valid hE hr).product_good.pow t) hl hr] at hx
  have hi := congrFun hx t
  rw [changes_pow,changes] at hi
  exact he.symm.trans hi
theorem outer_price (hp : P.IsPrime) (hq : Q.IsPrime) (hD : Good D) (hE : Good E)
    (hl : ProperList l) (hr : ProperList r) (hP : dim P ≤ n + l.length)
    (hQ : dim Q ≤ m + r.length) (hd : dim (outer P Q) ≤ n+m+l.length+r.length) :
    mixed (outer P Q) (List.replicate (n+m) (both D E) ++ separate l r) =
      mixed P (List.replicate n D ++ l)*mixed Q (List.replicate m E ++ r) := by
  rw [mixed,outer_symbol hp hq hD hE hl hr hP hQ hd,Int.cast_mul];rfl
end Atlas71.Multi.External
end
end

/- AtlasOuterDim71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
variable [Finite ι] [Finite τ] [IsAlgClosed K] [Infinite K]
theorem price0 (hp : P.IsPrime) (hq : Q.IsPrime) (hD : Good D) (hE : Good E)
    (hP : dim P ≤ n) (hQ : dim Q ≤ m) (hd : dim (outer P Q) ≤ n+m) :
    mixed (outer P Q) (List.replicate (n+m) (both D E)) =
      mixed P (List.replicate n D)*mixed Q (List.replicate m E) := by
  have hh := outer_price (l:=[]) (r:=[]) hp hq hD hE
    (by simp [ProperList]) (by simp [ProperList]) hP hQ hd
  simpa only [separate,List.map_nil,List.nil_append,List.append_nil] using hh
theorem outer_dim (hp : P.IsPrime) (hq : Q.IsPrime) :
    dim (outer P Q) = dim P + dim Q := by
  have ha := standard_good ι K
  have hb := standard_good τ K
  have hh := both_good ha hb
  let D := both (standard ι K) (standard τ K)
  have hm : Ample D := by
    apply ample_coords hh.1
    rintro (i|i)
    · exact Submodule.mem_sup_left ⟨MvPolynomial.X i,by simp [standard,mem_restrictTotalDegree],rename_X _ _⟩
    · exact Submodule.mem_sup_right ⟨MvPolynomial.X i,by simp [standard,mem_restrictTotalDegree],rename_X _ _⟩
  rcases lt_trichotomy (dim (outer P Q)) (dim P + dim Q) with hl|he|hl
  · have ht := price0 hp hq ha hb le_rfl le_rfl hl.le
    rw [mixed_drop (ProperList.replicate hh _) (by simpa using hl)] at ht
    exact ((mul_pos (deg_positive hp.ne_top ha (standard_ample _ _))
      (deg_positive hq.ne_top hb (standard_ample _ _))).ne ht).elim
  · exact he
  let a := dim (outer P Q) - dim Q
  have e : dim (outer P Q) = a + dim Q := by unfold a; omega
  have ht := deg_positive (outer_prime hp hq).ne_top hh hm
  rw [deg,e,price0 hp hq ha hb (by omega) le_rfl e.le,
    mixed_drop (ProperList.replicate ha _) (by simp;omega),zero_mul] at ht
  exact (lt_irrefl _ ht).elim
end Atlas71.Multi.External
end
end

/- AtlasJoinPower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
section
variable {M : Type} [CommRing M] [Algebra K M]
  {U V W : Submodule K M}
theorem join_induct (h : ∀ i j : ℕ, i + j = n → U^i * V^j ≤ W) :
    (U ⊔ V)^n ≤ W := by
  induction n generalizing W with
  | zero => simpa using h 0 0 rfl
  | succ n ih =>
    rw [join_succ]
    refine sup_le (by simpa using h (n+1) 0 rfl) ?_
    have hq : ∀ i j : ℕ, i+j=n → U^i*V^j ≤
        ⨆ k ∈ range (n+1), U^k*V^(n-k) := by
      intro i j e
      rw [show j=n-i by omega]
      exact le_iSup₂_of_le i (mem_range.mpr (by omega)) le_rfl
    refine le_trans (mul_le_mul' (le_refl V) (ih hq)) ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun i => ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun hi => ?_
    rw [mul_left_comm,← pow_succ']
    have := mem_range.mp hi
    exact h _ _ (by omega)
theorem join_double (hu : U^n ≤ W) (hv : V^n ≤ W) :
    (U ⊔ V)^(n+n) ≤ W*(U ⊔ V)^n := by
  apply join_induct
  intro i j h
  rcases le_total n i with he|he
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [pow_add,mul_assoc]
    refine mul_le_mul' hu ?_
    rw [show n = k+j by omega]
    rw [pow_add]
    exact mul_le_mul' (pow_le_pow_left' le_sup_left _) (pow_le_pow_left' le_sup_right _)
  have hj : n ≤ j := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [mul_comm,pow_add,mul_assoc]
  refine mul_le_mul' hv ?_
  rw [show n = k+i by omega,pow_add]
  exact mul_le_mul' (pow_le_pow_left' le_sup_right _) (pow_le_pow_left' le_sup_left _)
theorem pow_into (hu : Good U) (hv : Good V) (hw : Good W) (h : U^n ≤ W) (h' : V^n ≤ W)
    (k : ℕ) : (U ⊔ V)^(k*n) ≤ W^(k+1) := by
  induction k with
  | zero => simpa using Submodule.one_le.mpr hw.1
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add,one_mul,pow_succ W,pow_one]
      apply join_induct
      intro i j hij
      exact mul_le_mul' ((power_inc hu.1 (show i ≤ n by omega)).trans h)
        ((power_inc hv.1 (show j ≤ n by omega)).trans h')
    | succ k =>
      rw [show (k+1+1)*n = n+n+k*n by ring,pow_add]
      refine le_trans (mul_le_mul' (join_double h h') le_rfl) ?_
      rw [mul_assoc,←pow_add,show n+k*n = (k+1)*n by ring,pow_succ' W]
      exact mul_le_mul' le_rfl ih
end
variable [Finite ι] [Infinite K]
theorem strip (hl : ProperList l) (hd : dim P ≤ l.length+1)
    (ha : Good A) (hb : Good D) (h : ∀ i : ℕ, A^(i*n) ≤ D^(i+1)) :
    n*mixed P (A::l) ≤ mixed P (D::l) := by
  by_contra! h₀
  obtain ⟨i,hi⟩ := exists_nat_gt (mixed P (D::l)/(n*mixed P (A::l)-mixed P (D::l)))
  rw [div_lt_iff₀ (sub_pos.mpr h₀)] at hi
  have ht := mixed_mono hl hd (ha.pow _) (hb.pow _) (h i)
  rw [mixed_pow hl hd ha,mixed_pow hl hd hb] at ht
  push_cast at ht
  linarith only [ht,hi]
theorem diff_price {x y : L} {U V : Submodule K L}
    (hl : ProperList l) (hd : dim P ≤ l.length+1)
    (ha : Good U) (hb : Good V) (hw : Good D) (hx : x ∈ U) (hy : y ∈ V)
    (h : U^n ≤ D) (h' : V^n ≤ D) :
    n*mixed P (varied K (x-y)::l) ≤ mixed P (D::l) := by
  have hg : varied K (x-y) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ (rfl|hr)
    · exact Submodule.mem_sup_left ha.1
    rw [Set.mem_singleton_iff] at hr
    rw [hr];exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
  exact strip hl hd (varied_good _) hw fun k =>
    (pow_le_pow_left' hg _).trans (pow_into ha hb hw h h' k)
end Atlas71.Multi.External
end
end

/- AtlasThrough71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
theorem through (hp : P.IsPrime) (hd : dim P = n+1) (h : Divisor P f n S)
    (hx : x ∈ zeroLocus K P) (hz : aeval x f = 0) :
    ∃ J ∈ S, x ∈ zeroLocus K J := by
  have hh := h.germs _ _ (probe_order (thick_one.mpr hz))
  by_contra! hn
  have he : (S.map ((probe x).mass n)).sum = 0 := by
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨J,hj,rfl⟩ := List.mem_map.mp ht
    exact probe_away (hn J hj)
  rw [he,Nat.cast_one,one_mul] at hh
  exact not_le.mpr zero_lt_one ((probe_lower hp hd hx).trans hh)
structure Sliced (P : Ideal L) (n : ℕ) (l₀ : List L) (S : List (Ideal L)) : Prop where
  has : ∀ J ∈ S, J.IsPrime ∧ P ≤ J ∧ dim J = n ∧ ∀ f ∈ l₀, f ∈ J
  covers : ∀ x ∈ zeroLocus K P, (∀ f ∈ l₀, aeval x f = 0) →
    (∃ J ∈ S, x ∈ zeroLocus K J) ∨
    ∃ J : Ideal L, J.IsPrime ∧ P ≤ J ∧ n < dim J ∧ (∀ f ∈ l₀, f ∈ J) ∧ x ∈ zeroLocus K J
  bound : ∀ r : List (Submodule K L), ProperList r → r.length = n →
    (S.map (fun J => mixed J r)).sum ≤ mixed P (l₀.map (varied K) ++ r)
theorem proper_varied (l : List L) : ProperList (l.map (varied K)) := by
  intro D h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact varied_good _
theorem proper_append {l r : List (Submodule K L)} (hl : ProperList l) (hr : ProperList r) :
    ProperList (l++r) := fun _ h => (List.mem_append.mp h).elim (hl _) (hr _)
theorem flat_sum {T : Type} (S : List T) (f : T → List T) (g : T → ℚ) :
    ((S.flatMap f).map g).sum = (S.map (fun i => ((f i).map g).sum)).sum := by
  induction S with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]
end Atlas71.Multi.External
end
end
end Twice
