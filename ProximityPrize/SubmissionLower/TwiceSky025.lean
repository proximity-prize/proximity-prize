-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky024
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoScalar -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Chamber4 Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Polynomial
variable {E D : Type} [Field E] [Field D] [Algebra D E] [Module.Finite D E]
variable {α : E} {d : ℕ}
theorem scalar_caps (h : (minpoly D α).natDegree ≤ d+1) (f : MvPolynomial (Fin 3) D) :
    MvPolynomial.aeval ![α,0,0] f ∈ space D ![α,0,0] (Quartz71.Census.Slice (d,0,0,0)) := by
  have hi := IsIntegral.of_finite D α
  have hu : minpoly D α ≠ 1 := by
    intro he
    have := minpoly.natDegree_pos hi
    simp [he] at this
  have hmem : MvPolynomial.aeval ![α,0,0] f ∈ Algebra.adjoin D ({α} : Set E) := by
    have hn : MvPolynomial.aeval ![α,0,0] f ∈ Algebra.adjoin D (Set.range ![α,0,0]) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨f,rfl⟩
    refine Algebra.adjoin_le (s:=Set.range ![α,0,0]) ?_ hn
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Algebra.self_mem_adjoin_singleton D α
    · exact zero_mem _
    · exact zero_mem _
  obtain ⟨p,hp⟩ := Algebra.adjoin_mem_exists_aeval D α hmem
  let q := p %ₘ minpoly D α
  have hq : q.natDegree ≤ d :=
    Nat.le_of_lt_succ ((natDegree_modByMonic_lt p (minpoly.monic hi) hu).trans_le h)
  have he : Polynomial.aeval α q = MvPolynomial.aeval ![α,0,0] f :=
    (minpoly.aeval_modByMonic_minpoly p α).trans hp
  rw [← he,← Polynomial.sum_monomial_eq q]
  unfold Polynomial.sum
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [Polynomial.aeval_monomial,← Algebra.smul_def]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have hd := (Polynomial.le_natDegree_of_mem_supp i hi).trans hq
  exact ⟨Finsupp.single 0 i,by simp [Quartz71.Census.Slice,Support4Cap3,hd],
    by simp [Physical.value]⟩
variable {J : Ideal R} [Algebra Ω E] [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
variable [Module.Finite (Generic 1) E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
theorem Fibre.scalar_price (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G w J Γ) (p : Packet G w t h) (hl : 980 ≤ h) (hh : h ≤ 5433) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ 1001) :
    (Γ.card : ℚ) ≤ 8900*lineH J := by
  obtain ⟨he,hK⟩ := Quartz71.Curve.cost_rectangle
    ((Quartz71.Curve.lam_mono (T:=178363) (L0:=(1000,0,0,0))
      (show 131071 + h ≤ 136504 by omega)).trans (by decide))
  have hspan : ∀ q, MvPolynomial.aeval (R:=Generic 1) (jet f (pick (1000,0,0,0))) q ∈
      space (Generic 1) (jet f (pick (1000,0,0,0))) (Quartz71.Census.Slice (1000,0,0,0)) := by
    have hy : jet f (pick (1000,0,0,0)) = ![f (MvPolynomial.X 0),0,0] := by simp [jet,pick]
    rw [hy]
    exact scalar_caps (d:=1000) hs
  have h₀ : 0 ≤ lineH J := div_nonneg
    (mixed_nonneg (l:=[«Y»]) (by simpa [ProperList] using (show Good «Y» from box_good ..)) hd)
    (by norm_num)
  have h₁ := hf.direct hd hu hz p hl hh hΓ hn (by unfold Chamber4;decide) (by decide)
    he (q:=1000) le_rfl (by decide) hspan
  have hk : (Kcost1 178363 (131071 + h) (1000,0,0,0) : ℚ) ≤ 89000 := by exact_mod_cast hK
  norm_num at h₁
  linarith only [h₁,h₀,mul_le_mul_of_nonneg_right hk h₀]
end Iris71.Geo
end
end

/- IrisGeoFlatPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open MvPolynomial (aeval)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {s : K} {G : Decoders} {Γ t : Finset K} {h d w : ℕ}
variable {P : Phase} {D x : ℚ}
theorem slab_value_mem (f : R →ₐ[Ω] E) (d w : ℕ) (m : Fin 3 →₀ ℕ)
    (hm : m ∈ Quartz71.Census.Slice (d,w,0,w)) :
    Physical.value (jet f (pick (d,w,0,w))) m ∈ (slab d w 0 0).map f.toLinearMap := by
  obtain ⟨h₂,h₁,hi,hd⟩ := hm
  dsimp only at h₂ h₁ hi hd
  have hh := plane_term (i:=m 0) (j:=m 1) (x:=d) (y:=w) (by omega) (by omega)
  have hv : jet f (pick (d,w,0,w)) 1 ^ m 1 = f (MvPolynomial.X 1) ^ m 1 := by
    by_cases h : 1 ≤ w
    · simp [jet,pick,h]
    rw [show m 1 = 0 by omega,pow_zero,pow_zero]
  rw [slab,pow_zero,pow_zero,mul_one,mul_one]
  refine ⟨_,hh,?_⟩
  rw [AlgHom.toLinearMap_apply,map_mul,map_pow,map_pow,Physical.value,hv,
    show m 2 = 0 by omega,pow_zero,mul_one]
  rfl
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.slab_weighted (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (p : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hw : w ≤ d) (hp : 1 ≤ d)
    (hx : ((9920+h:ℕ):ℚ)*d+122920*w ≤ x)
    (hspan : ∀ q, aeval (R:=Generic 1) (jet f (pick (d,w,0,w))) q ∈
      space (Generic 1) (jet f (pick (d,w,0,w))) (Quartz71.Census.Slice (d,w,0,w))) :
    reciprocal x * Γ.card ≤ ((d:ℚ)-w)*mixed J [axisU]+w*mixed J [frame 1 1] := by
  have hh : Chamber4 (d,w,0,w) := flat_chamber true hw
  have hx' : (lamMode1 178363 (131071+h) (d,w,0,w):ℚ) ≤ max 18720360 x := by
    apply (Koala7014.IsolatedJet22J.lam_scale (s:=(d,w,0,w)) hw ht.low ht.high).trans
    apply max_le_max le_rfl
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hx
  have h₁ := hf.weighted hd hu hz p ht hΓ hn hh hp hx' (slab_good d w 0 0) (slab_value_mem f d w) hspan
  rw [slab_mixed (l:=[]) (by simp [ProperList]) hd hw] at h₁
  simpa only [Nat.cast_zero,zero_mul,add_zero] using h₁
theorem Fibre.value_weighted (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (p : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hd' : 1 ≤ d)
    (hx : ((9920+h:ℕ):ℚ)*d ≤ x)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ d+1) :
    reciprocal x * Γ.card ≤ d*mixed J [axisU] := by
  have hy : jet f (pick (d,0,0,0)) = ![f (MvPolynomial.X 0),0,0] := by simp [jet,pick]
  have hh := hf.slab_weighted hd hu hz p ht hΓ hn (Nat.zero_le _) hd'
    (x:=x) (by simpa using hx) (by rw [hy];exact scalar_caps hs)
  simpa only [Nat.cast_zero,zero_mul,add_zero,sub_zero] using hh
theorem scalar_line (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (hu : Nonconstant J 0) (hz : On G s J Γ) (p : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hD : lineN J ≤ D) :
    reciprocal (P.L*D)*Γ.card ≤ D*lineH J := by
  have h₀ := (lineN_pos hp hd hs).trans hD
  have h₁ : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by simpa using h₀)
  have h₂ := Nat.floor_le (by linarith only [h₀] : 0 ≤ D)
  apply via_line hp hd hs
  intro E _ _ _ _ _ f hf
  have hx : ((9920+h:ℕ):ℚ)*⌊D⌋₊ ≤ P.L*D := by
    have h₃ : 9920+h ≤ P.L := by have := ht.jet;omega
    exact mul_le_mul (Nat.cast_le.mpr h₃) h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hf.degree] at hD
  have h₄ := Nat.le_floor hD
  have hh := hf.value_weighted hd.le hu hz p ht hΓ hn h₁ hx
    ((minpoly.natDegree_le _).trans (h₄.trans (Nat.le_succ _)))
  exact hh.trans (mul_le_mul h₂ (value_le hd.le)
    (mixed_nonneg (l:=[axisU]) (by simpa [ProperList] using axisU_good) hd.le)
    (by linarith only [h₀]))
end Iris71.Geo
end
end

/- IrisGeoOnCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ C : Ideal R} {F Q N D : R} {d a b : ℕ} {P : Phase}
variable {s : K} {G : Decoders} {Γ : Finset K} {z : Entry}
theorem Panel.on_high (c : Panel C P G s Γ) (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) (hle : Z₀ ≤ C)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hn : Q ∉ Z₀) (hm : Q ∈ C)
    (hg : degreeG Z₀ ≤ z.G) (hb : 2 ≤ planeY F ∨ 4 ≤ planeX F) :
    (surfaceSheet C c.size.le Γ.card).High P z := by
  have hj := projected_N c.prime c.size c.seeds true
  exact Sheet.High.plane (q.proper hp hd hi u hn c.prime c.size hle hm hj)
    (by exact_mod_cast hb) ((q.exactG hd).ge.trans hg)
    (c.reads q.prime (hle q.mem) q.free u.vertical)
theorem Panel.on_low (c : Panel C P G s Γ) (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) (hle : Z₀ ≤ C)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hn : Q ∉ Z₀) (hm : Q ∈ C)
    (hg : degreeG Z₀ ≤ z.G) (hy : planeY F = 1) (hx : planeX F ≤ 6) :
    (surfaceSheet C c.size.le Γ.card).Low P z := by
  have hj := projected_N c.prime c.size c.seeds false
  have hh := q.proper hp hd hi u hn c.prime c.size hle hm hj
  have hG := (q.exactG hd).ge.trans hg
  rw [hy,Nat.cast_one] at hh hG
  have h₁ : 1 ≤ surfaceN (projected false C) := by
    apply via_surface (show (projected false C).IsPrime from c.prime.comap _)
      (projected_dimension c.prime c.size c.seeds false) (projected_seed c.seeds false)
    intro E _ _ _ _ _ f hf
    rw [hf.degree]
    exact_mod_cast (finrank_pos (R:=Generic 2) (M:=E))
  exact Sheet.Low.value hh (by exact_mod_cast hx) hG (c.scalar h₁ (le_add_of_nonneg_right zero_le_one))
theorem Panel.on_value (c : Panel C P G s Γ) (q : PlaneLaw Z₀ F d)
    (hd : dim Z₀ = 3) (hle : Z₀ ≤ C)
    (hg : degreeG Z₀ ≤ z.G) (hy : planeY F = 0) (h₁ : 1 ≤ z.G) :
    (surfaceSheet C c.size.le Γ.card).High P z := by
  have hx := (q.fee_le hd).trans hg
  rw [Plane.fee,hy,Nat.cast_zero,mul_zero,add_zero] at hx
  exact Sheet.High.scalar (c.scalar_charge q.prime (hle q.mem) q.free hy h₁ hx)
end Iris71.Geo
end
end

/- IrisGeoInvariant -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {Z₀ C : Ideal R} {A B : System} {F Q N D : R} {x y d a b : ℕ}
theorem mixed_clear (hp : Z₀.IsPrime) (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (ha : Good A) (hb : Good B) (hn : D ∉ Z₀) (hc : Clear Z₀ D A B) :
    mixed Z₀ [A,S,T] ≤ mixed Z₀ [B,S,T] := by
  let : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
  rw [mixed_seed hp hd hi ha,mixed_seed hp hd hi hb]
  obtain ⟨hj,he⟩ := generic_prime slots hp (independent_slots hi)
  have hJ := generic_dimension slots hp (independent_slots hi)
  rw [Fintype.card_fin,hd] at hJ
  have hn' : generic slots Ω D ∉ Z₀.map (generic slots Ω) := by
    intro hv
    apply hn
    rw [← he]
    exact hv
  exact (hc.lift (E:=Generic 2) (generic slots Ω)).degree hj (by omega) hn'
    (ha.change_system _ _) (hb.change_system _ _)
theorem PolarData.resolve (h : PolarData Q N D x y a b) (hz : Q ∈ Z₀) :
    Clear Z₀ D (frame 2 2) (slab (x-1) (y-1) a b * (frame 1 1)^2) := by
  let M := slab (x-1) (y-1) a b * (frame 1 1)^2
  let H := M ⊔ Z₀.restrictScalars Ω
  suffices hl : frame 2 2 ≤ H.comap (LinearMap.mulLeft Ω D) by
    intro f hf
    obtain ⟨g,hg,t,ht,he⟩ := Submodule.mem_sup.mp (show D*f ∈ H from hl hf)
    exact ⟨g,hg,by rw [← he,add_sub_cancel_left];exact ht⟩
  rw [pair_eq]
  refine sup_le ?_ ?_
  · intro f hf
    exact Submodule.mem_sup_left (mul_mem_mul h.bottom hf)
  apply Submodule.mul_le.mpr
  intro f hf
  suffices hl : varied Ω w₂ ≤ H.comap (LinearMap.mulLeft Ω (D*f)) by
    intro g hg
    change D*(f*g) ∈ H
    rw [← mul_assoc]
    exact hl hg
  apply span_le.mpr
  rintro _ (rfl|hh)
  · change D*f*1 ∈ H
    rw [mul_one]
    have hi : axisU ≤ (frame 1 1)^2 := by
      rw [sq]
      exact (axisU_in.trans (box_incl slots le_rfl (by decide : 0 ≤ 1) (fun _ => le_rfl))).trans
        (le_prod (frame_good 1 1).1)
    exact Submodule.mem_sup_left (mul_mem_mul h.bottom (hi hf))
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  change D*f*w₂ ∈ H
  apply Submodule.mem_sup.mpr
  refine ⟨-(f*N),neg_mem (h.numerator hf),f*Q,Z₀.mul_mem_left _ hz,?_⟩
  rw [h.law]
  ring
theorem PlaneLaw.invariant_price (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hz : Q ∈ Z₀) (hn : D ∉ Z₀) :
    jetExcess Z₀ ≤ d * (Plane.area (planeX F) (planeY F) - planeX F) := by
  have hh := mixed_clear hp hd hi (frame_good 2 2)
    ((slab_good _ _ _ _).mul ((frame_good _ _).pow _)) hn (u.resolve hz)
  have h₁ := u.vertical
  have h₂ := u.xy
  rw [mixed_mul seeds_proper hd.le (slab_good ..) ((frame_good _ _).pow _),
    mixed_pow seeds_proper hd.le (frame_good _ _),slab_mixed seeds_proper hd.le (by omega),
    axisU,q.value,q.total,seeds_left hp hd hi,seeds_right hp hd hi,Nat.cast_ofNat,
    Nat.cast_sub (by omega : 1 ≤ planeY F),Nat.cast_sub (by omega : 1 ≤ planeX F),
    Nat.cast_one] at hh
  rw [jetExcess,q.total]
  unfold Plane.area
  linarith only [hh]
end Iris71.Geo
end
end

/- IrisGeoBirational -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry
variable {K E σ ι : Type} [Field K] [Field E] [Algebra K E]
variable {f : (MvPolynomial σ K) →ₐ[K] E} {g₁ : (MvPolynomial ι K) →ₐ[K] E} {φ : (MvPolynomial ι K) →ₐ[K] (MvPolynomial σ K)}
def Ratio (g₁ : (MvPolynomial ι K) →ₐ[K] E) (x : E) := ∃ a b, g₁ b ≠ 0 ∧ g₁ a / g₁ b = x
theorem Ratio.eval (g₁ : (MvPolynomial ι K) →ₐ[K] E) (p : (MvPolynomial ι K)) : Ratio g₁ (g₁ p) :=
  ⟨p,1,by simp,by simp⟩
variable {x y : E}
theorem Ratio.add (h : Ratio g₁ x) (h' : Ratio g₁ y) : Ratio g₁ (x+y) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  obtain ⟨c,d,hd,rfl⟩ := h'
  exact ⟨a*d+b*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,
    by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hb hd]⟩
theorem Ratio.mul (h : Ratio g₁ x) (h' : Ratio g₁ y) : Ratio g₁ (x*y) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  obtain ⟨c,d,hd,rfl⟩ := h'
  exact ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,
    by rw [map_mul,map_mul,div_mul_div_comm]⟩
theorem Ratio.div (h : Ratio g₁ x) (h' : Ratio g₁ y) (hy : y ≠ 0) : Ratio g₁ (x/y) := by
  obtain ⟨a,b,hb,rfl⟩ := h
  obtain ⟨c,d,hd,rfl⟩ := h'
  have hc : g₁ c ≠ 0 := fun h => hy (by rw [h,zero_div])
  exact ⟨a*d,b*c,by rw [map_mul];exact mul_ne_zero hb hc,
    by rw [map_mul,map_mul,div_div_div_eq]⟩
theorem ratios_from_coords (hf : Ratios f)
    (h : ∀ i, Ratio g₁ (f (MvPolynomial.X i))) : Ratios g₁ := by
  have he (p : (MvPolynomial σ K)) : Ratio g₁ (f p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show MvPolynomial.C c = algebraMap K (MvPolynomial σ K) c from rfl,AlgHom.commutes,← g₁.commutes]
      exact Ratio.eval _ _
    | add p q hp hq => rw [map_add];exact hp.add hq
    | mul_X p i hp => rw [map_mul];exact hp.mul (h i)
  intro x
  obtain ⟨p,q,hq,rfl⟩ := hf x
  exact (he p).div (he q) hq
variable [Fintype ι] [Fintype σ] [Infinite K] {l : List (Submodule K (MvPolynomial ι K))}
theorem ratio_mixed (h : Ratios (f.comp φ)) (hl : ProperList l)
    (hd : dim (RingHom.ker f) ≤ l.length) (he : dim (RingHom.ker (f.comp φ)) ≤ l.length) :
    mixed (RingHom.ker f) (l.map (carry φ)) = mixed (RingHom.ker (f.comp φ)) l := by
  have hh : f.comp φ = castTo (f.comp φ) E := by ext p : 1; rfl
  obtain ⟨k,hk⟩ := horizontal h hh hl hd he
  have hk' : extensionSize E f k = 1 := by
    have hi := extension_pos E f k
    have hu := Submodule.finrank_le
      («over» E (((standard σ K)^k : Submodule K (MvPolynomial σ K)).map f.toLinearMap))
    rw [Module.finrank_self] at hu
    unfold extensionSize at *
    omega
  rw [hk _ le_rfl,hk',Nat.cast_one,one_mul]
end Iris71.Height
end
end

/- IrisGeoPlaneGraph -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (degreeOf rename)
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
local notation "w₂" => (MvPolynomial.X 2 : R)
variable {Z₀ : Ideal R} {A B : System} {F Q N D : R} {x y d a b : ℕ}
theorem pre_mul (ha : A ≤ (π).range.toSubmodule) (hb : B ≤ (π).range.toSubmodule) :
    A*B ≤ (π).range.toSubmodule := Submodule.mul_le.mpr (fun _ hx _ hy =>
  (π).range.mul_mem (ha hx) (hb hy))
theorem pre_pow (ha : A ≤ (π).range.toSubmodule) (n : ℕ) : A^n ≤ (π).range.toSubmodule := by
  induction n with
  | zero => rw [pow_zero];exact Submodule.one_le.mpr (π).range.one_mem
  | succ n ih => rw [pow_succ];exact pre_mul ih ha
theorem pre_var {i : Fin 5} (h : i ≠ 2) :
    varied Ω (MvPolynomial.X i:R) ≤ (π).range.toSubmodule := by
  apply span_le.mpr
  rintro _ (rfl|hh)
  · exact (π).range.one_mem
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  exact plane_pre (F:=MvPolynomial.X i) (by simp [MvPolynomial.degreeOf_X,Ne.symm h,h])
theorem slab_pre (h : F ∈ slab x y a b) : ∃ f, π f = F := by
  have h₀ : axisU ≤ (π).range.toSubmodule := pre_var (by decide)
  have h₁ : frame 1 1 ≤ (π).range.toSubmodule := fun f hf =>
    plane_pre ((plane_uv_mem f).mp hf).2.2.1
  have h₂ : S ≤ (π).range.toSubmodule := by rw [S_varied];exact pre_var (by decide)
  have h₃ : T ≤ (π).range.toSubmodule := by rw [T_varied];exact pre_var (by decide)
  exact pre_mul (pre_mul (pre_pow h₀ _) (pre_pow h₁ _)) (pre_mul (pre_pow h₂ _) (pre_pow h₃ _)) h
theorem PolarData.ratios (h : PolarData Q N D x y a b) [Z₀.IsPrime]
    (hz : Q ∈ Z₀) (hn : D ∉ Z₀) : Ratios ((geomPoint Z₀).comp π) := by
  let f := geomPoint Z₀
  let g₀ := f.comp π
  apply ratios_from_coords (geom_ratios Z₀)
  intro i
  by_cases hi : i = 2
  · subst i
    obtain ⟨n,hn'⟩ := slab_pre h.top
    obtain ⟨d,hd⟩ := slab_pre h.bottom
    have hq : f Q = 0 := by rw [← RingHom.mem_ker,ker_geomPoint];exact hz
    have hd' : f D ≠ 0 := fun he => hn (by rw [← ker_geomPoint Z₀];exact he)
    have hg : g₀ d ≠ 0 := by rw [show g₀ = f.comp π from rfl,AlgHom.comp_apply,hd];exact hd'
    refine ⟨-n,d,hg,?_⟩
    apply (div_eq_iff hg).mpr
    change g₀ (-n) = f w₂ * g₀ d
    rw [show g₀ = f.comp π from rfl,map_neg,AlgHom.comp_apply,AlgHom.comp_apply,hn',hd]
    rw [h.law,map_add,map_mul] at hq
    exact neg_eq_of_add_eq_zero_right hq
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hi
  have hh : (π (MvPolynomial.X j)) = MvPolynomial.X i := by
    rw [MvPolynomial.rename_X];exact congrArg MvPolynomial.X hj
  rw [← hh]
  exact Ratio.eval _ _
end Iris71.Geo
end
end

/- IrisGeoDegreeOne -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open MvPolynomial (degreeOf rename)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "π" => (rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
variable {Z₀ C : Ideal R} {F Q N D : R} {x y d a b : ℕ}
theorem PlaneLaw.eq_span (q : PlaneLaw Z₀ F d) {f : MvPolynomial (Fin 4) Ω} (he : π f = F) :
    planeIdeal Z₀ = Ideal.span {f} := by
  ext g
  change π g ∈ Z₀ ↔ _
  rw [q.test (π g) (plane_free g),← he,← pull_span planeVar_inj f,
    Ideal.mem_comap,Ideal.mem_span_singleton]
theorem PlaneLaw.degree_one (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (u : PolarData Q N D (planeX F) (planeY F) a b)
    (hz : Q ∈ Z₀) (hn : D ∉ Z₀) : d = 1 := by
  obtain ⟨f,hf⟩ := plane_pre q.free
  have hf₀ : f ≠ 0 := fun h => q.prime.ne_zero (by rw [← hf,h,map_zero])
  have he : RingHom.ker ((geomPoint Z₀).comp π) = planeIdeal Z₀ :=
    congrArg (fun I : Ideal R => I.comap π) (ker_geomPoint Z₀)
  have hw := q.eq_span hf
  have hl : ProperList ([0,2,3].map (trapDirs Ω)) := by
    intro A hA
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
    exact (trap_valid Ω).1 i
  have he' : dim (planeIdeal Z₀) ≤ 3 := by
    have ht := (NZ.bot hf₀).cut_dim (n:=3) (by rw [dim_zero_ideal,Fintype.card_fin])
    rwa [bot_sup_eq,← hw] at ht
  have hh := ratio_mixed (u.ratios hz hn) hl (by rw [ker_geomPoint,hd];exact le_rfl)
    (by rw [he];exact he')
  rw [List.map_map,ker_geomPoint,he,hw,trap_symbol _ hf₀ rfl _ (trap_step1 _)] at hh
  have hu : (carry π ∘ trapDirs Ω) 0 = axisU := trap_carry 0 (by decide)
  have hs : (carry π ∘ trapDirs Ω) 2 = S := (trap_carry 2 (by decide)).trans S_varied.symm
  have ht : (carry π ∘ trapDirs Ω) 3 = T := (trap_carry 3 (by decide)).trans T_varied.symm
  simp only [List.map_cons,List.map_nil,hu,hs,ht,top_var 1 (by decide),hf] at hh
  change mixed Z₀ [axisU,S,T] = (planeY F:ℚ) at hh
  rw [axisU,q.value] at hh
  have hv : (planeY F:ℚ) ≠ 0 := by exact_mod_cast u.vertical.ne'
  have hh' := mul_right_cancel₀ hv (hh.trans (one_mul _).symm)
  exact_mod_cast hh'
variable {P : Phase} {s : K} {G : Decoders} {Γ : Finset K} {z : Entry}
theorem Panel.invariant (c : Panel C P G s Γ) (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime)
    (hd : dim Z₀ = 3) (hi : seedIdeal Z₀ = ⊥) (hle : Z₀ ≤ C)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hz : Q ∈ Z₀) (hn : D ∉ Z₀)
    (hg : degreeG Z₀ = z.G) (hn' : ∀ r, Active z r → surfaceN C*r ≤ z.G) :
    (surfaceSheet C c.size.le Γ.card).Large P z := by
  have ht := q.invariant_price hp hd hi u hz hn
  have hG := hg.symm.trans (q.exactG hd)
  rw [q.degree_one hp hd u hz hn,Nat.cast_one,one_mul] at ht
  rw [Plane.curveFee,q.degree_one hp hd u hz hn,Nat.cast_one,one_mul] at hG
  apply Sheet.Large.invariant (by exact_mod_cast q.xy) (by exact_mod_cast u.vertical)
    (jetExcess_nn hd) (by linarith only [ht]) hG _ (c.reads q.prime (hle q.mem) q.free u.vertical)
  intro r hr
  exact (mul_le_mul_of_nonneg_right (projected_N c.prime c.size c.seeds true) hr.2.1.le).trans
    (hn' _ hr)
end Iris71.Geo
end
end

/- IrisGeoAway -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Census
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ C : Ideal R} {F Q N D : R} {d a b : ℕ} {P : Phase}
variable {s : K} {G : Decoders} {Γ : Finset K} {z : Entry} {x : ℚ}
theorem Panel.away (c : Panel C P G s Γ) (q : PlaneLaw Z₀ F d)
    (hd : dim Z₀ = 3) (hg : degreeG Z₀ ≤ z.G) (hh : z.G/2 ≤ z.H)
    (u : PolarData Q N D (planeX F) (planeY F) a b) (hn : Q ∉ C)
    (hQ : ∀ v ∈ Γ, MvPolynomial.aeval (point G s v) Q = 0)
    (ha : (a:ℚ) ≤ 1000000) (hb : 2*Plane.a θ*b ≤ 4*B*z.H)
    (hc : 13/2000*surfaceN C ≤ z.G) :
    (surfaceSheet C c.size.le Γ.card).PlaneCharge P (val 101000000*(z.G/θ)) z.H := by
  have h₁ := (q.one_le hd u.vertical).trans hg
  rcases le_total (awayDegree z.G) 3252 with hD|hD
  · obtain ⟨t,h,pk,ht,hΓ⟩ := c.packet
    intro x hx h₀ h₂
    have hy := away_low (P:=P) h₁ hx h₀
    have hz := mul_nonneg p_pos.le B_pos.le
    have hu := graph_aggregate c.prime c.size c.seeds c.small c.samples pk ht hΓ hx hy
      (show x ≤ p*B+x from le_add_of_nonneg_left hz)
    have ht' : x*Γ.card ≤ awayRate x*(p7000*surfaceH C+surfaceJ C)+(p*B+x)*surfaceN C := by
      apply hu
      intro J hj hdJ hl he hs hv hn' Γ' hsub hg'
      by_cases hm : Q ∈ J
      · have ha₀ := q.accident hd hg u c.prime c.size hn hj hdJ hl hs he hm
        have hcost := scalar_line hj hdJ hs hv hg' pk ht (hsub.trans hΓ) hn'
          (away_accident h₁ ha (surfaceN_nn c.size.le) hc c.reverse ha₀)
        exact (away_scalar h₁ hD c.weight (lineH_nn hdJ.le) (Nat.cast_nonneg _) hx h₀ hcost).trans
          (le_add_of_nonneg_right (mul_nonneg (add_nonneg hz hx) (lineN_nn hdJ.le)))
      exact away_cost h₁ hD hh ha hb (lineH_nn hdJ.le) (lineN_nn hdJ.le) hx h₀ h₂
        (q.away hd hg u hj hdJ hs he hm hg' (fun v hv => hQ v (hsub hv)))
    apply sheet_after c.size.le hx (mul_nonneg p_pos.le (surfaceSheet C c.size.le Γ.card).mass_nn)
    rw [p_eq] at ht'
    change _ ≤ p*(surfaceH C+B*surfaceN C)+x*(surfaceN C+800000*surfaceJ C)
    have h₃ : awayRate x ≤ 1 := min_le_left _ _
    have h₄ : awayRate x ≤ 800000*x := min_le_right _ _
    linarith only [ht',mul_le_mul_of_nonneg_right h₃ (mul_nonneg p_pos.le (surfaceH_nn c.size.le)),
      mul_le_mul_of_nonneg_right h₄ (surfaceJ_nn c.size.le)]
  exact (c.baseline.mono hD).charge (lt_of_lt_of_le (by norm_num) (away_one h₁))
end Iris71.Geo
end
end

/- IrisGeoPanel -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ C : Ideal R} {F Q N D : R} {d h : ℕ} {P : Phase}
variable {s : K} {G : Decoders} {Γ t : Finset K} {z : Entry} {η τ : ℚ}
theorem Surface.panel (sC : Surface C) (q : Reading C (cartDegree η τ))
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G s C Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hη : η ≤ E₁) (hτ : val 900000 < τ) :
    Panel C P G s Γ := by
  refine ⟨sC.prime,sC.size,sC.seeds,hH,hn,hg,⟨t,h,pk,ht,hΓ⟩,hL,?_⟩
  apply (q.payment sC.prime sC.size sC.seeds hH hn hg pk ht hΓ hL
    (cartesian_size hη hτ)).mono
  rw [show val 101000000 = 101/100 by norm_num [val,unit,Certificate.rat]]
  exact cartesian_size hη hτ
structure LinkedBudget (Z₀ : Ideal R) (z : Entry) : Prop where
  prime : Z₀.IsPrime
  size : dim Z₀ = 3
  seeds : seedIdeal Z₀ = ⊥
  view : dim (planeIdeal Z₀) = 3
  priceG : degreeG Z₀ = z.G
  priceI : degreeI Z₀ ≤ 4*B*z.H
  priceJ : degreeJ Z₀ ≤ 4*Dual.A*z.J
  reverse : z.J ≤ 1500
  front : z.G/2 ≤ z.H
theorem LinkedBudget.narrow (b : LinkedBudget Z₀ z) (q : PlaneLaw Z₀ F d) :
    (planeA F : ℚ) ≤ 1000000 ∧ 2*Plane.a θ*planeB F ≤ 4*B*z.H := by
  have hd : (1:ℚ) ≤ d := by exact_mod_cast q.pos
  have hp : 0 < 2*θ-θ^2 := by norm_num [θ]
  constructor
  · have ht := (q.lowerJ b.prime b.size b.view).trans b.priceJ
    have h₂ := mul_le_mul_of_nonneg_left b.reverse (show 0 ≤ 4*Dual.A by norm_num [Dual.A])
    have h₃ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg (planeA F)) hd) hp.le
    have h₄ := (h₃.trans ht).trans h₂
    norm_num [θ,Dual.A] at h₄
    linarith only [h₄]
  rw [show 2*Plane.a θ = 2*θ-θ^2 by unfold Plane.a; ring]
  exact (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg (planeB F)) hd) hp.le).trans
    ((q.lowerI b.prime b.size b.view).trans b.priceI)
structure LinkedPanel (Z₀ C : Ideal R) (P : Phase) (G : Decoders) (s : K)
    (Γ : Finset K) (z : Entry) : Prop where
  budget : LinkedBudget Z₀ z
  panel : Panel C P G s Γ
  incident : Z₀ ≤ C
  active : val 900000 < z.t
  count : ∀ r, Active z r → surfaceN C*r ≤ z.G
theorem LinkedPanel.outside (b : LinkedPanel Z₀ C P G s Γ z) (q : PlaneLaw Z₀ F d)
    (u : PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : Q ∉ C) (hv : ∀ v ∈ Γ, MvPolynomial.aeval (point G s v) Q = 0) :
    (surfaceSheet C b.panel.size.le Γ.card).PlaneCharge P (val 101000000*(z.G/θ)) z.H := by
  obtain ⟨ha,hb⟩ := b.budget.narrow q
  apply b.panel.away q b.budget.size b.budget.priceG.le b.budget.front u hn hv ha hb
  rw [mul_comm]
  apply b.count
  refine ⟨b.active,by norm_num,?_⟩
  have h₀ := b.active
  norm_num [val,unit,Certificate.rat] at h₀ ⊢
  linarith only [h₀]
theorem LinkedPanel.high (b : LinkedPanel Z₀ C P G s Γ z) (q : PlaneLaw Z₀ F d)
    (u : PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : Q ∉ Z₀) (hv : ∀ v ∈ Γ, MvPolynomial.aeval (point G s v) Q = 0)
    (hb : 2 ≤ planeY F ∨ 4 ≤ planeX F) :
    (surfaceSheet C b.panel.size.le Γ.card).High P z := by
  by_cases hm : Q ∈ C
  · exact b.panel.on_high q b.budget.prime b.budget.size b.budget.seeds b.incident u hn hm
      b.budget.priceG.le hb
  exact .scalar (b.outside q u hm hv)
theorem LinkedPanel.low (b : LinkedPanel Z₀ C P G s Γ z) (q : PlaneLaw Z₀ F d)
    (u : PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : Q ∉ Z₀) (hv : ∀ v ∈ Γ, MvPolynomial.aeval (point G s v) Q = 0)
    (hy : planeY F = 1) (hx : planeX F ≤ 6) :
    (surfaceSheet C b.panel.size.le Γ.card).Low P z := by
  by_cases hm : Q ∈ C
  · exact b.panel.on_low q b.budget.prime b.budget.size b.budget.seeds b.incident u hn hm
      b.budget.priceG.le hy hx
  exact .scalar (b.outside q u hm hv)
theorem LinkedPanel.invariant (b : LinkedPanel Z₀ C P G s Γ z) (q : PlaneLaw Z₀ F d)
    (u : PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F))
    (hz : Q ∈ Z₀) (hn : D ∉ Z₀) :
    (surfaceSheet C b.panel.size.le Γ.card).Large P z :=
  b.panel.invariant q b.budget.prime b.budget.size b.budget.seeds b.incident u hz hn
    b.budget.priceG b.count
theorem LinkedPanel.value (b : LinkedPanel Z₀ C P G s Γ z) (q : PlaneLaw Z₀ F d)
    (hy : planeY F = 0) (h₁ : 1 ≤ z.G) :
    (surfaceSheet C b.panel.size.le Γ.card).High P z :=
  b.panel.on_value q b.budget.size b.incident b.budget.priceG.le hy h₁
end Iris71.Geo
end
end

/- IrisGeoDerivative -/
section
/-! Rational-function derivation and the five-coordinate chain rule.
Adapted from the StaticDiff7000 four-coordinate computation. -/
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Polynomial MvPolynomial Finset
open scoped Polynomial BigOperators TensorProduct Pointwise
abbrev Raw := MvPolynomial (Fin 5) BaseField
local notation "hasse2" => Polynomial.hasseDeriv 2
section
variable {L : Type} [Field L]
local notation "fieldX" => FractionRing (Polynomial L)
def dX (x : fieldX) : fieldX :=
  Localization.liftOn x (fun (a : Polynomial L) (b : nonZeroDivisors (Polynomial L)) =>
    (algebraMap (Polynomial L) fieldX a.derivative * algebraMap (Polynomial L) fieldX b.1 -
     algebraMap (Polynomial L) fieldX a * algebraMap (Polynomial L) fieldX b.1.derivative) /
    (algebraMap (Polynomial L) fieldX b.1) ^ 2) <| by
    intro a1 a2 b1 b2 heq
    have hb1 : algebraMap (Polynomial L) fieldX b1.1 ≠ 0 := by
      exact fun h => nonZeroDivisors.ne_zero b1.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
    have hb2 : algebraMap (Polynomial L) fieldX b2.1 ≠ 0 := by
      exact fun h => nonZeroDivisors.ne_zero b2.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
    have hcross : a1 * b2.1 = a2 * b1.1 := by
      have h1 := Localization.r_iff_exists.mp heq
      obtain ⟨c, hc⟩ := h1
      have hc0 : (c : Polynomial L) ≠ 0 := nonZeroDivisors.ne_zero c.2
      exact mul_left_cancel₀ hc0 (by linear_combination hc)
    have hder := congrArg Polynomial.derivative hcross
    simp only [Polynomial.derivative_mul] at hder
    have hderF := congrArg (algebraMap (Polynomial L) fieldX) hder
    have hcrossF := congrArg (algebraMap (Polynomial L) fieldX) hcross
    simp only [map_add, map_mul] at hderF hcrossF
    rw [div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
    linear_combination
      algebraMap (Polynomial L) fieldX b1.1 * algebraMap (Polynomial L) fieldX b2.1 * hderF -
      (algebraMap (Polynomial L) fieldX b1.1 * algebraMap (Polynomial L) fieldX b2.1.derivative +
       algebraMap (Polynomial L) fieldX b2.1 * algebraMap (Polynomial L) fieldX b1.1.derivative) * hcrossF
lemma dX_mk (a : Polynomial L) (b : nonZeroDivisors (Polynomial L)) :
    dX (Localization.mk a b) =
      (algebraMap (Polynomial L) fieldX a.derivative * algebraMap (Polynomial L) fieldX b.1 -
       algebraMap (Polynomial L) fieldX a * algebraMap (Polynomial L) fieldX b.1.derivative) /
      (algebraMap (Polynomial L) fieldX b.1) ^ 2 :=
  Localization.liftOn_mk _ _ a b
lemma dX_algebraMap (a : Polynomial L) :
    dX (algebraMap (Polynomial L) fieldX a) = algebraMap (Polynomial L) fieldX a.derivative := by
  have hmk : algebraMap (Polynomial L) fieldX a = Localization.mk a 1 :=
    (Localization.mk_one_eq_algebraMap a).symm
  rw [hmk, dX_mk]
  simp
lemma dX_zero : dX (0 : fieldX) = 0 := by
  simpa using dX_algebraMap (0 : Polynomial L)
lemma dX_one : dX (1 : fieldX) = 0 := by
  simpa using dX_algebraMap (1 : Polynomial L)
lemma dX_C (c : L) : dX (algebraMap (Polynomial L) fieldX (Polynomial.C c)) = 0 := by
  rw [dX_algebraMap, Polynomial.derivative_C, map_zero]
lemma dX_add (x y : fieldX) : dX (x + y) = dX x + dX y := by
  refine Localization.induction_on₂ x y (fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_)
  rw [Localization.add_mk, dX_mk, dX_mk, dX_mk]
  have hb1 : algebraMap (Polynomial L) fieldX b1.1 ≠ 0 := by
    exact fun h => nonZeroDivisors.ne_zero b1.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
  have hb2 : algebraMap (Polynomial L) fieldX b2.1 ≠ 0 := by
    exact fun h => nonZeroDivisors.ne_zero b2.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
  simp only [Submonoid.coe_mul, Polynomial.derivative_mul,
    map_add, map_mul]
  field_simp [hb1, hb2]
  ring
lemma dX_mul (x y : fieldX) : dX (x * y) = dX x * y + x * dX y := by
  refine Localization.induction_on₂ x y (fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_)
  rw [Localization.mk_mul, dX_mk, dX_mk, dX_mk]
  have hb1 : algebraMap (Polynomial L) fieldX b1.1 ≠ 0 := by
    exact fun h => nonZeroDivisors.ne_zero b1.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
  have hb2 : algebraMap (Polynomial L) fieldX b2.1 ≠ 0 := by
    exact fun h => nonZeroDivisors.ne_zero b2.2 ((IsFractionRing.injective (Polynomial L) fieldX) (h.trans (map_zero _).symm))
  have hmk1 : Localization.mk a1 b1 = algebraMap (Polynomial L) fieldX a1 / algebraMap (Polynomial L) fieldX b1.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  have hmk2 : Localization.mk a2 b2 = algebraMap (Polynomial L) fieldX a2 / algebraMap (Polynomial L) fieldX b2.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk1, hmk2]
  simp only [Submonoid.coe_mul, Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hb1, hb2]
  ring
lemma dX_neg (x : fieldX) : dX (-x) = -dX x := by
  have h := dX_add x (-x)
  rw [add_neg_cancel, dX_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm
lemma dX_sub (x y : fieldX) : dX (x - y) = dX x - dX y := by
  rw [sub_eq_add_neg, dX_add, dX_neg, ← sub_eq_add_neg]
lemma dX_pow (x : fieldX) (n : ℕ) : dX (x ^ n) = (n : fieldX) * x ^ (n - 1) * dX x := by
  induction n with
  | zero => simp [dX_one]
  | succ n ih =>
    rw [pow_succ, dX_mul, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ x m]
      ring
end
open K1_14 (L liftPoly)
def pderivX (f : Raw) : Raw :=
  ∑ m ∈ f.support, MvPolynomial.monomial m (dX (f.coeff m))
lemma coeff_pderivX (f : Raw) (m : Fin 5 →₀ ℕ) :
    (pderivX f).coeff m = dX (f.coeff m) := by
  classical
  unfold pderivX
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, dX_zero]
    · intro b hb; simp [show b ≠ m from fun h => hm (h ▸ hb)]
lemma support_pderivX_subset (f : Raw) : (pderivX f).support ⊆ f.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderivX] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h0; exact hm (by rw [h0, dX_zero])
lemma pderivX_zero : pderivX 0 = 0 := by ext m; simp [coeff_pderivX, dX_zero]
lemma pderivX_C (c : BaseField) : pderivX (MvPolynomial.C c) = MvPolynomial.C (dX c) := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp [dX_zero]
lemma pderivX_X (i : Fin 5) : pderivX (MvPolynomial.X i) = 0 := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero]
  split_ifs <;> simp [dX_one, dX_zero]
lemma pderivX_add (f g : Raw) : pderivX (f + g) = pderivX f + pderivX g := by
  ext m; simp [coeff_pderivX, dX_add]
lemma pderivX_neg (f : Raw) : pderivX (-f) = -pderivX f := by
  ext m; simp [coeff_pderivX, dX_neg]
lemma pderivX_sub (f g : Raw) : pderivX (f - g) = pderivX f - pderivX g := by
  ext m; simp [coeff_pderivX, dX_sub]
lemma pderivX_mul (f g : Raw) : pderivX (f * g) = pderivX f * g + f * pderivX g := by
  ext m
  rw [coeff_pderivX]
  change dX ((f * g).coeff m) = (pderivX f * g).coeff m + (f * pderivX g).coeff m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have hdSum : ∀ (s : Finset ((Fin 5 →₀ ℕ) × (Fin 5 →₀ ℕ))) (h : (Fin 5 →₀ ℕ) × (Fin 5 →₀ ℕ) → BaseField),
      dX (∑ x ∈ s, h x) = ∑ x ∈ s, dX (h x) := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp [dX_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, dX_add, ih, Finset.sum_insert ha]
  rw [hdSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dX_mul, coeff_pderivX, coeff_pderivX]
lemma dX_eval (x : Fin 5 → BaseField) (f : Raw) :
    dX (MvPolynomial.eval x f) =
      MvPolynomial.eval x (pderivX f) +
        ∑ i : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv i f) * dX (x i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pderivX_C]
  | add p q hp hq =>
    rw [map_add, dX_add, hp, hq, pderivX_add, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_X, dX_mul, hp, pderivX_mul, pderivX_X, mul_zero, add_zero,
      map_mul, MvPolynomial.eval_X]
    have hpi : ∑ j : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
        MvPolynomial.eval x p * dX (x i) +
        (∑ j : Fin 5, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j)) * x i := by
      rw [Finset.sum_mul]
      have hsplit : ∀ j : Fin 5,
          MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
          MvPolynomial.eval x p * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i)) * dX (x j) +
            MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j) * x i := fun j => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.pderiv_X]
      · intro j _ hji
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), map_zero, mul_zero, zero_mul]
      · simp
    rw [hpi]; ring
lemma two_mul_hasse2 (g : Polynomial L) :
    (2 : Polynomial L) * hasse2 g = g.derivative.derivative := by
  ext m
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  have h2 : ((2 : Polynomial L) * hasse2 g).coeff m = (2 : L) * (hasse2 g).coeff m := by
    rw [show (2 : Polynomial L) = Polynomial.C (2 : L) from (Polynomial.C_ofNat 2).symm, Polynomial.coeff_C_mul]
  rw [h2]
  have hhasse : (hasse2 g).coeff m = (((m + 2).choose 2 : ℕ) : L) * g.coeff (m + 2) := by
    rw [Polynomial.hasseDeriv_coeff]
  rw [hhasse]
  have hch : 2 * (m + 2).choose 2 = (m + 1) * (m + 2) := by
    have h1 := Nat.choose_two_right (m + 2)
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub] at h1
    have h2dvd : 2 ∣ (m + 2) * (m + 1) := by
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (m + 1)).two_dvd
    rw [h1, Nat.mul_div_cancel' h2dvd, Nat.mul_comm]
  have hchL : (2 : L) * (((m + 2).choose 2 : ℕ) : L) = ((m + 1 : ℕ) : L) * ((m + 2 : ℕ) : L) := by
    have := congrArg (Nat.cast (R := L)) hch
    simpa [Nat.cast_mul, Nat.cast_ofNat] using this
  calc (2 : L) * ((((m + 2).choose 2 : ℕ) : L) * g.coeff (m + 2))
      = ((2 : L) * (((m + 2).choose 2 : ℕ) : L)) * g.coeff (m + 2) := by ring
    _ = ((m + 1 : ℕ) : L) * ((m + 2 : ℕ) : L) * g.coeff (m + 2) := by rw [hchL]
    _ = g.coeff (m + 1 + 1) * (↑(m + 1) + 1) * (↑m + 1) := by
        rw [show m + 1 + 1 = m + 2 by omega]; push_cast; ring
end Iris71.Geo.Flow
end
end

/- IrisGeoRaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def includeRaw : Raw →+* R := MvPolynomial.map (algebraMap BaseField Ω)
theorem raw_injective : Function.Injective includeRaw :=
  map_injective _ (algebraMap BaseField Ω).injective
theorem raw_support (H : Raw) : (includeRaw H).support = H.support :=
  support_map_of_injective H (algebraMap BaseField Ω).injective
theorem raw_eval (H : Raw) (g : Decoders) (s z : K) :
    aeval (point g s z) (includeRaw H) =
      algebraMap BaseField Ω (eval (physicalPoint g s z) H) := by
  rw [aeval_eq_eval,includeRaw,eval_map,eval₂_comp]; rfl
def extract (l : Ω →ₗ[BaseField] BaseField) (F : R) : Raw :=
  ∑ m ∈ F.support, monomial m (l (F.coeff m))
theorem extract_support (l : Ω →ₗ[BaseField] BaseField) (F : R) (m : Fin 5 →₀ ℕ) :
    (extract l F).coeff m = l (F.coeff m) := by
  classical
  rw [extract,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
  · intro n _ h
    simp [coeff_monomial,h]
  · intro h
    simp [notMem_support_iff.mp h]
theorem extract_eval (l : Ω →ₗ[BaseField] BaseField) (F : R) (G : Decoders) (s z : K) :
    eval (physicalPoint G s z) (extract l F) = l (aeval (point G s z) F) := by
  rw [extract,map_sum,aeval_eq_eval,eval_eq,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hh := map_smul l
    (∏ i ∈ m.support, physicalPoint G s z i ^ m i) (F.coeff m)
  rw [Algebra.smul_def,smul_eq_mul,map_prod] at hh
  simp only [map_pow] at hh
  rw [eval_monomial,mul_comm (F.coeff m),mul_comm (l (F.coeff m))]
  exact hh.symm
structure Lift (F : R) (H : Raw) : Prop where
  source : ∃ l, H = extract l F
  live : H ≠ 0
  small : (includeRaw H).support ⊆ F.support
  zeros : ∀ (G : Decoders) (s z : K), aeval (point G s z) F = 0 →
    eval (physicalPoint G s z) H = 0
variable {F Q : R} {H : Raw}
theorem choose_lift (h : F ≠ 0) : ∃ H : Raw, Lift F H := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr h
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero BaseField (mem_support_iff.mp hm)
  refine ⟨extract l F,⟨l,rfl⟩,?_,?_,?_⟩
  · intro hz
    exact hl (by rw [← extract_support,hz];rfl)
  · rw [raw_support]
    intro n hn
    rw [mem_support_iff,extract_support] at hn
    exact mem_support_iff.mpr fun h => hn (by rw [h,map_zero])
  · intro G s z hz
    rw [extract_eval,hz,map_zero]
theorem Lift.ne (h : Lift F H) : includeRaw H ≠ 0 :=
  fun he => h.live (raw_injective (he.trans (map_zero _).symm))
theorem Lift.proportional (h : Lift F H) (hd : F ∣ includeRaw H) :
    ∃ a : Ω, a ≠ 0 ∧ includeRaw H = C a * F := by
  obtain ⟨k,hk⟩ := hd
  have hn := h.ne
  rw [hk] at hn
  have ht : (includeRaw H).totalDegree ≤ F.totalDegree := Finset.sup_mono h.small
  rw [hk,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ht
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show k.totalDegree = 0 by omega)
  refine ⟨k.coeff 0,?_,hk.trans (by rw [mul_comm];exact congrArg (· * F) hc)⟩
  intro hz
  exact right_ne_zero_of_mul hn (hc.trans (by rw [hz,map_zero]))
end Iris71.Geo.Flow
end
end

/- IrisGeoOperator -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
def slope (H : Raw) : Raw := 2 * pderiv 1 H
def drift (H : Raw) : Raw := pderivX H + MvPolynomial.X 1 * pderiv 0 H
def move (H : Raw) : Raw := drift H + MvPolynomial.X 2 * slope H
theorem move_mul (H K : Raw) : move (H*K) = move H*K + H*move K := by
  simp only [move,drift,slope,pderivX_mul,Derivation.leibniz,smul_eq_mul]
  ring
def coords (g : Polynomial L) (c : L) (n : ℕ) : Fin 5 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let y := ι (Polynomial.C c)
  ![ι g, ι g.derivative, ι (Polynomial.hasseDeriv 2 g), y, y^n]
variable {g : Polynomial L} {c : L} {n : ℕ}
theorem phys0 : dX (coords g c n 0) = coords g c n 1 :=
  dX_algebraMap g
theorem phys1 : dX (coords g c n 1) = 2*coords g c n 2 := by
  let ι := algebraMap (Polynomial L) BaseField
  change dX (ι g.derivative) = 2 * ι (Polynomial.hasseDeriv 2 g)
  rw [dX_algebraMap,← two_mul_hasse2,map_mul,map_ofNat]
theorem phys3 : dX (coords g c n 3) = 0 := dX_C c
theorem phys4 : dX (coords g c n 4) = 0 := by
  change dX (coords g c n 3 ^ n) = 0
  rw [dX_pow,phys3,mul_zero]
theorem coords_eval (H : Raw) (hw : degreeOf 2 H = 0) :
    eval (coords g c n) (move H) = dX (eval (coords g c n) H) := by
  have hw' : pderiv 2 H = 0 := pderiv_eq_zero_of_notMem_vars
    (fun h => mem_vars_iff_degreeOf_ne_zero.mp h hw)
  rw [dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
  change _ = _ + (eval (coords g c n) (pderiv 0 H)* dX (coords g c n 0)+
    (eval (coords g c n) (pderiv 1 H)* dX (coords g c n 1) +
      eval (coords g c n) (pderiv 2 H)* dX (coords g c n 2) +
      eval (coords g c n) (pderiv 3 H)* dX (coords g c n 3) +
      eval (coords g c n) (pderiv 4 H)* dX (coords g c n 4)))
  rw [phys0,phys1,phys3,phys4,hw']
  simp only [move,slope,drift,map_add,map_mul,map_ofNat,eval_X,map_zero]
  ring
theorem move_eval (G : Decoders) (s z : K) (H : Raw) (hw : degreeOf 2 H = 0) :
    eval (physicalPoint G s z) (move H) = dX (eval (physicalPoint G s z) H) :=
  coords_eval (g:=liftPoly (G z)) (c:=algebraMap K L (z-s)) (n:=p7000) H hw
end Iris71.Geo.Flow
end
end

/- IrisGeoMoveBox -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial _root_.Twice.Atlas71 Atlas71.Multi Submodule
variable {F : R} {H : Raw} {x y a b : ℕ} {m : Fin 5 →₀ ℕ}
def Fits (H : Raw) (x y a b : ℕ) : Prop :=
  ∀ m ∈ H.support, m 0+m 1 ≤ x ∧ m 1 ≤ y ∧ m 2 = 0 ∧ m 3 ≤ a ∧ m 4 ≤ b
theorem Lift.fits (h : Lift F H) (hw : degreeOf 2 F = 0) :
    Fits H (planeX F) (planeY F) (planeA F) (planeB F) := by
  intro m hm
  have hf := h.small ((raw_support H).symm ▸ hm)
  have hx : m 0 + m 1 + m 2 ≤ planeX F := Finset.le_sup (f:=jetF slots) hf
  exact ⟨(Nat.le_add_right _ _).trans hx,degreeOf_le_iff.mp le_rfl m hf,
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le m hf),
    degreeOf_le_iff.mp le_rfl m hf,degreeOf_le_iff.mp le_rfl m hf⟩
theorem Fits.free (h : Fits H x y a b) : degreeOf 2 H = 0 :=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun m hm => (h m hm).2.2.1.le)
theorem Fits.occurs (h : Fits H x y a b) : includeRaw H ∈ slab x y a b := by
  have hx : restrictSupport Ω (H.support : Set (Fin 5 →₀ ℕ)) ≤ slab x y a b := by
    rw [restrictSupport_eq_span]
    apply span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h m hm
    exact slab_term m h₁ h₂ h₃ h₄ h₅
  apply hx
  rw [mem_restrictSupport_iff,raw_support]
theorem Fits.widen (h : Fits H x y a b) : Fits H x (min x (y+1)) a b := by
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := h m hm
  exact ⟨h₁,by omega,h₃⟩
theorem Fits.vertical (h : Fits H x y a b) : Fits (pderiv 1 H) (x-1) (y-1) a b := by
  intro m hm
  have hu := h _ (support_partial hm)
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (by decide : (0:Fin 5) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (2:Fin 5) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (3:Fin 5) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (4:Fin 5) ≠ 1),add_zero] at hu
  omega
theorem Fits.shift (h : Fits H x y a b) : Fits (MvPolynomial.X 1 * pderiv 0 H) x (y+1) a b := by
  intro m hm
  rw [support_X_mul] at hm
  obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hm
  have hu := h _ (support_partial hn)
  change (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 0 + (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 1 ≤ x ∧
    (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 1 ≤ y+1 ∧ (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 2 = 0 ∧
    (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 3 ≤ a ∧ (Finsupp.single (1 : Fin 5) (1:ℕ)+n) 4 ≤ b
  simp at hu ⊢
  omega
theorem Fits.drift (h : Fits H x y a b) : Fits (Flow.drift H) x (min x (y+1)) a b := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hh|hh
  · exact h.widen m (support_pderivX_subset H hh)
  obtain ⟨h₁,h₂,h₃⟩ := h.shift _ hh
  exact ⟨h₁,by omega,h₃⟩
theorem Fits.slope (h : Fits H x y a b) :
    includeRaw (Flow.slope H) ∈ slab (x-1) (y-1) a b := by
  rw [Flow.slope,map_mul,map_ofNat,two_mul]
  exact add_mem h.vertical.occurs h.vertical.occurs
theorem Fits.polar (h : Fits H x y a b) (hxy : y ≤ x) (hy : 0 < y) :
    PolarData (includeRaw (move H)) (includeRaw (Flow.drift H))
      (includeRaw (Flow.slope H)) x y a b := by
  refine ⟨hxy,hy,?_,h.drift.occurs,h.slope⟩
  rw [move,map_add,map_mul,show includeRaw (MvPolynomial.X 2) = MvPolynomial.X 2 from map_X ..]
theorem Fits.direct (h : Fits H x y a b) (hxy : y ≤ x) (hy : 0 < y) :
    PolarData (includeRaw H) (includeRaw H) 0 x y a b :=
  ⟨hxy,hy,by rw [mul_zero,add_zero],h.widen.occurs,zero_mem _⟩
end Iris71.Geo.Flow
end
end

/- IrisGeoProbe -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ : Ideal R} {F Q N D : R} {H : Raw} {d : ℕ}
theorem nat_ne {n : ℕ} (hn : 0 < n) (hp : n < p7000) : (n:Ω) ≠ 0 := by
  let : CharP Ω K1.p := charP_of_injective_ringHom label.injective K1.p
  rw [Ne,CharP.cast_eq_zero_iff Ω K1.p]
  exact fun h => hp.not_ge (Nat.le_of_dvd hn h)
theorem raw_var (i : Fin 5) (H : Raw) : degreeOf i (includeRaw H) = degreeOf i H := by
  rw [degreeOf_eq_sup,degreeOf_eq_sup,raw_support]
theorem Lift.regular (l : Lift F H) (hy : 0 < planeY F) (hp : planeY F < p7000)
    (hw : degreeOf 2 F = 0) (hd : F ∣ includeRaw H) :
    degreeOf 2 (includeRaw (slope H)) = 0 ∧ ¬ F ∣ includeRaw (slope H) := by
  obtain ⟨a,ha,he⟩ := l.proportional hd
  have h₁ : degreeOf 1 (includeRaw H) = planeY F := by
    rw [he,degreeOf_mul_eq (by simpa using ha) (ne_zero_of_dvd_ne_zero l.ne hd),
      degreeOf_C,zero_add];rfl
  have h₀ : pderiv 1 (includeRaw H) ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw [h₁]; exact nat_ne hy hp)
  have h₂ : (2:R) ≠ 0 := by
    have hn : (2:Ω) ≠ 0 := by simpa using nat_ne (n:=2) (by decide) (by decide)
    rw [show (2 : R) = C (2:Ω) by rw [map_ofNat]]
    exact fun h => hn (C_injective _ _ (h.trans (map_zero _).symm))
  have hs : includeRaw (slope H) = 2 * pderiv 1 (includeRaw H) := by
    rw [slope,map_mul,map_ofNat,includeRaw,pderiv_map]
  have hx (i : Fin 5) : degreeOf i (includeRaw (slope H)) = degreeOf i (pderiv 1 (includeRaw H)) := by
    rw [hs,degreeOf_mul_eq h₂ h₀,show (2:R) = C (2:Ω) by rw [map_ofNat],degreeOf_C,zero_add]
  constructor
  · rw [hx]
    apply Nat.eq_zero_of_le_zero
    apply (deriv_degree 2 1 _).trans
    rw [raw_var,(l.fits hw).free]
  intro h
  have hr := var_dvd 1 h (by rw [hs];exact mul_ne_zero h₂ h₀)
  rw [hx] at hr
  have ht := hr.trans (degreeOf_pderiv_le_sub_one _ _)
  rw [h₁] at ht
  exact (Nat.sub_lt hy (by decide : 0 < 1)).not_ge ht
structure Probe (Z₀ : Ideal R) (F Q N D : R) : Prop where
  polar : PolarData Q N D (planeX F) (planeY F) (planeA F) (planeB F)
  regular : Q ∈ Z₀ → D ∉ Z₀
  rule : ∃ H : Raw, Lift F H ∧ (Q = includeRaw H ∨ Q = includeRaw (move H))
theorem Probe.eval (a : Probe Z₀ F Q N D) (hw : degreeOf 2 F = 0) (G : Decoders) (s z : K)
    (hf : aeval (point G s z) F = 0) : aeval (point G s z) Q = 0 := by
  obtain ⟨H,l,rfl|rfl⟩ := a.rule
  · rw [raw_eval,l.zeros G s z hf,map_zero]
  rw [raw_eval,move_eval _ _ _ _ (l.fits hw).free,l.zeros G s z hf,dX_zero,map_zero]
theorem probe (q : PlaneLaw Z₀ F d) (hy : 0 < planeY F) (hp : planeY F < p7000) :
    ∃ Q N D, Probe Z₀ F Q N D := by
  obtain ⟨H,l⟩ := choose_lift q.prime.ne_zero
  have hb := l.fits q.free
  by_cases hd : F ∣ includeRaw H
  · obtain ⟨hw,hn⟩ := l.regular hy hp q.free hd
    exact ⟨_,_,_,hb.polar q.xy hy,fun _ hm => hn ((q.test _ hw).mp hm),H,l,.inr rfl⟩
  · have hw := (raw_var 2 H).trans hb.free
    exact ⟨_,_,_,hb.direct q.xy hy,fun hm => (hd ((q.test _ hw).mp hm)).elim,H,l,.inl rfl⟩
end Iris71.Geo.Flow
end
end

/- IrisGeoFold -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial
local notation "v" => MvPolynomial.X
variable {J₀ : Ideal R} {F : R} {H : Raw} {n : ℕ}
variable {A : Type} [Field A]
def put (A : Type) [Field A] (n : ℕ) :
    MvPolynomial (Fin 5) A →ₐ[A] MvPolynomial (Fin 5) A :=
  aeval (fun i => if i = (4:Fin 5) then v 3 ^ n else v i)
theorem put_X (i : Fin 5) : put A n (v i) = if i = 4 then v 3 ^ n else v i :=
  aeval_X _ i
theorem put_C (c : A) : put A n (C c) = C c := aeval_C _ _
theorem put_mem (h : v 3 ^ n - v 4 ∈ J₀) (F : R) : put Ω n F ∈ J₀ ↔ F ∈ J₀ := by
  let π : R →ₐ[Ω] R ⧸ J₀ := Ideal.Quotient.mkₐ Ω J₀
  have h₀ : π (v 3 ^ n) = π (v 4) := Ideal.Quotient.eq.mpr h
  have he : π.comp (put Ω n) = π := by
    ext i
    rw [AlgHom.comp_apply,put_X]
    split
    · subst i;exact h₀
    exact rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem]
  exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun he F))
theorem raw_put (n : ℕ) (H : Raw) :
    includeRaw (put BaseField n H) = put Ω n (includeRaw H) := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [put_C,includeRaw,map_C,put_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,map_mul,map_mul,put_X,includeRaw,map_X,put_X]
    split <;> simp only [map_pow,map_X]
theorem extract_add (l : Ω →ₗ[BaseField] BaseField) (F G : R) :
    extract l (F+G) = extract l F + extract l G := by
  ext m
  simp [extract_support]
theorem extract_mul (l : Ω →ₗ[BaseField] BaseField) (F : R) (H : Raw) :
    extract l (F*includeRaw H) = extract l F * H := by
  ext m
  rw [extract_support,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [includeRaw,coeff_map,extract_support,mul_comm,mul_comm _ (H.coeff z.2),← Algebra.smul_def,
    map_smul,smul_eq_mul]
theorem extract_C (l : Ω →ₗ[BaseField] BaseField) (c : Ω) :
    extract l (C c) = C (l c) := by
  ext m
  rw [extract_support,coeff_C,coeff_C]
  split <;> simp
theorem extract_put (l : Ω →ₗ[BaseField] BaseField) (n : ℕ) (F : R) :
    extract l (put Ω n F) = put BaseField n (extract l F) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [put_C,extract_C,put_C]
  | add f g hf hg => rw [map_add,extract_add,hf,hg,extract_add,map_add]
  | mul_X f i hf =>
    rw [show (v i:R) = includeRaw (v i) from (map_X ..).symm,
      map_mul,← raw_put,extract_mul,hf,extract_mul,map_mul]
theorem Lift.inherit (h : Lift F H) (n : ℕ) (J : Raw)
    (hd : includeRaw J ∣ put Ω n F) : J ∣ put BaseField n H := by
  obtain ⟨l,rfl⟩ := h.source
  obtain ⟨q,hq⟩ := hd
  rw [← extract_put,hq,mul_comm,extract_mul]
  exact dvd_mul_left ..
end Iris71.Geo.Flow
end
end
end Twice
