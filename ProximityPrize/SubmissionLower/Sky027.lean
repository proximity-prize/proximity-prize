import ProximityPrize.SubmissionLower.Sky024

set_option Elab.async true

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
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
    (hz : On G w J Γ) (p : Packet G w t h) (hl : 931 ≤ h) (hh : h ≤ 5349) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ 1001) :
    (Γ.card : ℚ) ≤ 10279*lineH J := by
  obtain ⟨he,hK⟩ := Quartz71.Curve.cost_rectangle
    ((Quartz71.Curve.lam_mono (T:=178402) (L0:=(1000,0,0,0))
      (show 131071 + h ≤ 136420 by omega)).trans (by decide))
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
  have hk : (Kcost1 178402 (131071 + h) (1000,0,0,0) : ℚ) ≤ 102790 := by exact_mod_cast hK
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
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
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
    (hx : ((36411+h:ℕ):ℚ)*d+94660*w ≤ x)
    (hspan : ∀ q, aeval (R:=Generic 1) (jet f (pick (d,w,0,w))) q ∈
      space (Generic 1) (jet f (pick (d,w,0,w))) (Quartz71.Census.Slice (d,w,0,w))) :
    reciprocal x * Γ.card ≤ ((d:ℚ)-w)*mixed J [axisU]+w*mixed J [frame 1 1] := by
  have hh : Chamber4 (d,w,0,w) := flat_chamber true hw
  have hx' : (lamMode1 178402 (131071+h) (d,w,0,w):ℚ) ≤ x := by
    rw [lam_formula (show (d,w,0,w).2.1 ≤ (d,w,0,w).1 from hw),Nat.cast_add,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_ofNat]
    exact hx
  have h₁ := hf.weighted hd hu hz p ht hΓ hn hh hp hx' (slab_good d w 0 0) (slab_value_mem f d w) hspan
  rw [slab_mixed (l:=[]) (by simp [ProperList]) hd hw] at h₁
  simpa only [Nat.cast_zero,zero_mul,add_zero] using h₁
theorem Fibre.value_weighted (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (p : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hd' : 1 ≤ d)
    (hx : ((36411+h:ℕ):ℚ)*d ≤ x)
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
  have hx : ((36411+h:ℕ):ℚ)*⌊D⌋₊ ≤ P.L*D := by
    have h₃ : 36411+h ≤ P.L := by have := ht.jet;omega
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
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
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
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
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
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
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
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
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
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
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
    (hL : P.L ≤ 72835) (hη : η ≤ E₁) (hτ : val 900000 < τ) :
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
open MvPolynomial Atlas71 Atlas71.Multi Submodule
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
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoSuccession -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F F' Q N D : R} {H : Raw} {n : ℕ}
theorem move_add (H K : Raw) : move (H+K) = move H + move K := by
  simp only [move,drift,slope,pderivX_add,map_add]
  ring
theorem move_C (c : BaseField) : move (C c) = C (dX c) := by
  simp [move,slope,drift,pderivX_C]
theorem move_X (i : Fin 5) : move (v i) =
    if i = 0 then v 1 else if i = 1 then 2*v 2 else 0 := by
  fin_cases i <;> simp [move,slope,drift,pderivX_X,pderiv_X]; ring
theorem move_power (n : ℕ) : move (v 3 ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero,← map_one C,move_C,dX_one,map_zero]
  | succ n ih => rw [pow_succ,move_mul,ih,move_X];norm_num
theorem move_put (n : ℕ) (H : Raw) :
    put BaseField n (move H) = move (put BaseField n H) := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [move_C,put_C,put_C,move_C]
  | add f g hf hg => rw [move_add,map_add,hf,hg,map_add,move_add]
  | mul_X f i hf =>
    rw [move_mul,map_add,map_mul,map_mul,hf,map_mul,move_mul]
    have hv : put BaseField n (move (v i)) = move (put BaseField n (v i)) := by
      fin_cases i <;> simp [put_X,move_X,move_power,map_ofNat]
    rw [hv]
theorem Lift.carries (l : Lift F' H) (hd : F' ∣ includeRaw H) (hf : F' ∣ put Ω n F) :
    includeRaw H ∣ put Ω n F := by
  obtain ⟨a,ha,he⟩ := l.proportional hd
  obtain ⟨k,hk⟩ := hf
  refine ⟨C a⁻¹*k,?_⟩
  rw [hk,he,mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
theorem Lift.passes (l : Lift F' H) (a : Probe Z₀ F Q N D)
    (hp : v 3 ^ n - v 4 ∈ J) (hf : F' ∣ put Ω n F) (hd : F' ∣ includeRaw H)
    (hh : includeRaw H ∈ J) (hq : Q ∉ J) : includeRaw (move H) ∉ J := by
  intro hv
  obtain ⟨W,t,hW⟩ := a.rule
  obtain ⟨k,hk⟩ := t.inherit n H (l.carries hd hf)
  apply hq
  rw [← put_mem hp]
  rcases hW with rfl|rfl
  · rw [← raw_put,hk,map_mul]
    exact J.mul_mem_right _ hh
  rw [← raw_put,move_put,hk,move_mul,map_add,map_mul,map_mul]
  exact J.add_mem (J.mul_mem_right _ hv) (J.mul_mem_right _ hh)
end Iris71.Geo.Flow
end
end

/- IrisGeoFoldSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Submodule
local notation "v" => MvPolynomial.X
local notation "Mon" => Fin 5 →₀ ℕ
variable {F J : R} {n : ℕ}
theorem put_ne (hf : F ≠ 0) (ha : planeA F < n) : put Ω n F ≠ 0 := by
  let q : R := v 3 ^ n - v 4
  have he : degreeOf 3 q = n := by
    have hx : degreeOf 3 (-(v 4 : R)) = 0 := by simp; exact degreeOf_X_of_ne (by decide)
    rw [show q = _ + _ from sub_eq_add_neg ..,
      degreeOf_add_eq_of_degreeOf_lt,degreeOf_X_self_pow]
    rw [hx,degreeOf_X_self_pow]
    exact (Nat.zero_le _).trans_lt ha
  intro h
  let I := Ideal.span {q}
  have hq : q ∈ I := Ideal.subset_span (Set.mem_singleton q)
  have hm : F ∈ I := (put_mem hq F).mp (by rw [h];exact I.zero_mem)
  have hd := var_dvd 3 (Ideal.mem_span_singleton.mp hm) hf
  exact ha.not_ge (he ▸ hd)
def relocate (n : ℕ) (m : Mon) : Mon :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) +
  Finsupp.single 3 (m 3+n*m 4)
theorem put_term (n : ℕ) (m : Mon) :
    put Ω n (monomial m 1) = monomial (relocate n m) 1 := by
  rw [five_term,five_term]
  simp only [map_mul,map_pow,put_X]
  simp [relocate,pow_add,pow_mul]
theorem put_support (n : ℕ) (F : R) {m : Mon} (hm : m ∈ (put Ω n F).support) :
    ∃ a ∈ F.support, relocate n a = m := by
  let T := restrictSupport Ω (relocate n '' (F.support : Set Mon))
  have he : restrictSupport Ω (F.support : Set Mon) ≤ T.comap (put Ω n).toLinearMap := by
    rw [restrictSupport_eq_span]
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change put Ω n (monomial a 1) ∈ T
    rw [put_term]
    apply (mem_restrictSupport_iff Ω).mpr
    intro b hb
    exact ⟨a,ha,by simpa using hb⟩
  have hx : put Ω n F ∈ T := he ((mem_restrictSupport_iff Ω).mpr (fun _ hx => hx))
  exact (mem_restrictSupport_iff Ω).mp hx hm
theorem put_free (F : R) (n : ℕ) : degreeOf 4 (put Ω n F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨a,_,rfl⟩ := put_support _ _ hm
  simp [relocate]
theorem put_degree {i : Fin 5} (hi : i < 3) (F : R) (n : ℕ) :
    degreeOf i (put Ω n F) ≤ degreeOf i F := by
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨a,ha,rfl⟩ := put_support _ _ hm
  have he : relocate n a i = a i := by fin_cases i <;> simp_all [relocate]
  rw [he]
  exact degreeOf_le_iff.mp le_rfl _ ha
theorem put_width (F : R) (n : ℕ) : planeX (put Ω n F) ≤ planeX F := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨a,ha,rfl⟩ := put_support _ _ hm
  have he : jetF slots (relocate n a) = jetF slots a := by
    change relocate n a 0 + relocate n a 1 + relocate n a 2 = a 0+a 1+a 2
    simp [relocate]
  rw [he]
  exact Finset.le_sup (f:=jetF slots) ha
theorem width_dvd (hh : F ∣ J) (hj : J ≠ 0) : planeX F ≤ planeX J := by
  obtain ⟨q,rfl⟩ := hh
  rw [planeX,planeX,wt,wt,sup_weight_mul_field _ (jetF_add slots)
    (left_ne_zero_of_mul hj) (right_ne_zero_of_mul hj)]
  exact Nat.le_add_right _ _
end Iris71.Geo.Flow
end
end

/- IrisGeoBranch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F Q F' : R} {n d : ℕ}
def branchVar : Fin 3 → Fin 5 := ![0,1,3]
def pairVar : Fin 2 → Fin 5 := ![0,1]
local notation "π" => (rename branchVar : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
local notation "ι" => (rename pairVar : MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
structure Branch (J : Ideal R) (Q : R) : Prop where
  prime : Prime Q
  free : degreeOf 2 Q = 0
  omitted : degreeOf 4 Q = 0
  test : ∀ P : R, degreeOf 2 P = 0 → degreeOf 4 P = 0 → (P ∈ J ↔ Q ∣ P)
theorem Branch.mem (b : Branch J Q) : Q ∈ J := (b.test Q b.free b.omitted).mpr dvd_rfl
theorem Branch.xy (b : Branch J Q) : planeY Q ≤ planeX Q := by
  rw [← local_vertical b.free,← local_total b.free]
  exact Plane.vertical_le_total _
theorem branch_injective : Function.Injective branchVar := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
theorem branch_pre (hw : degreeOf 2 Q = 0) (ht : degreeOf 4 Q = 0) : ∃ f, π f = Q := by
  apply exists_rename_eq_of_vars_subset_range _ _ branch_injective
  intro i hi
  have hn := mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact (hn hw).elim
  · exact ⟨2,rfl⟩
  · exact (hn ht).elim
theorem branch_dim (hp : J.IsPrime) (hd : dim J = 2) (hi : J.comap ι = ⊥) :
    dim (J.comap π) = 2 := by
  let τ : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 3) Ω := rename Fin.castSucc
  have he : (π).comp τ = ι := by
    ext i
    rw [AlgHom.comp_apply,show τ (v i) = v (Fin.castSucc i) from rename_X ..,rename_X,rename_X]
    fin_cases i <;> rfl
  have hl := dim_pullback τ (hp.comap π)
  have hi' : (J.comap π).comap τ = ⊥ := by
    change J.comap ((π).comp τ) = ⊥
    exact (congrArg (fun q : MvPolynomial (Fin 2) Ω →ₐ[Ω] R => J.comap q) he).trans hi
  rw [hi',dim_zero_ideal,Fintype.card_fin] at hl
  exact ((dim_pullback π hp).trans hd.le).antisymm hl
theorem branch (hp : J.IsPrime) (hd : dim J = 2) (hi : J.comap ι = ⊥) :
    ∃ Q, Branch J Q := by
  obtain ⟨q,hq,he⟩ := prime_view hp branch_injective
    (show dim (J.comap π)+1 = Fintype.card (Fin 3) by rw [branch_dim hp hd hi,Fintype.card_fin])
  have hh (i : Fin 5) (hn : ∀ j, branchVar j ≠ i) : degreeOf i (π q) = 0 := by
    by_contra hu
    obtain ⟨j,_,hv⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hu)
    exact hn j hv
  refine ⟨π q,hq,hh 2 (by intro j;fin_cases j <;> decide),
    hh 4 (by intro j;fin_cases j <;> decide),?_⟩
  intro P hw ht
  obtain ⟨f,rfl⟩ := branch_pre hw ht
  change f ∈ J.comap π ↔ _
  rw [he,← pull_span branch_injective q,Ideal.mem_comap,Ideal.mem_span_singleton]
theorem Branch.specializes (b : Branch J Q) (h : v 3 ^ n - v 4 ∈ J)
    (hf : F ∈ J) (hw : degreeOf 2 F = 0) : Q ∣ put Ω n F :=
  (b.test _ (Nat.eq_zero_of_le_zero ((put_degree (by decide : (2 : Fin 5) < 3) F n).trans hw.le))
    (put_free _ _)).mp ((put_mem h F).mpr hf)
theorem Branch.widths (b : Branch J Q) (h : v 3 ^ n - v 4 ∈ J) (q : PlaneLaw Z₀ F d)
    (hl : Z₀ ≤ J) (ha : planeA F < n) : planeX Q ≤ planeX F ∧ planeY Q ≤ planeY F := by
  have hh := b.specializes h (hl q.mem) q.free
  have hn := put_ne q.prime.ne_zero ha
  exact ⟨(width_dvd hh hn).trans (put_width ..),
    (var_dvd 1 hh hn).trans (put_degree (by decide) _ _)⟩
end Iris71.Geo.Flow
end
end

/- IrisGeoSuccessor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F Q N D F' : R} {n d : ℕ}
theorem Branch.successor (b : Branch J F') (h : v 3 ^ n - v 4 ∈ J)
    (q : PlaneLaw Z₀ F d) (hl : Z₀ ≤ J) (a : Probe Z₀ F Q N D)
    (hq : Q ∉ J) (hy : 0 < planeY F') :
    ∃ Q' N' D', Q' ∉ J ∧
      PolarData Q' N' D' (planeX F') (planeY F') (planeA F') 0 ∧
      ∀ (G : Decoders) (s z : K), aeval (point G s z) F' = 0 → aeval (point G s z) Q' = 0 := by
  obtain ⟨H,l⟩ := choose_lift b.prime.ne_zero
  have hb : Fits H (planeX F') (planeY F') (planeA F') 0 := by
    have hh := l.fits b.free
    rw [planeB,b.omitted] at hh
    exact hh
  by_cases hh : includeRaw H ∈ J
  · have he : degreeOf 4 H = 0 :=
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun _ hm => (hb _ hm).2.2.2.2))
    have hd := (b.test _ ((raw_var 2 H).trans hb.free) ((raw_var 4 H).trans he)).mp hh
    exact ⟨_,_,_,l.passes a h (b.specializes h (hl q.mem) q.free) hd hh hq,
      hb.polar b.xy hy,fun G s z hf => by rw [raw_eval,move_eval _ _ _ _ hb.free,
        l.zeros G s z hf,dX_zero,map_zero]⟩
  exact ⟨_,_,_,hh,hb.direct b.xy hy,fun G s z hf => by rw [raw_eval,l.zeros G s z hf,map_zero]⟩
end Iris71.Geo.Flow
end
end

/- IrisGeoOneSeed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable {J : Ideal R} {F : R} {A : Triple (Generic 1)}
theorem putS_degree (i : Fin 4) (F : R) :
    degreeOf i (generic slotsS Ω F) = degreeOf (slotsS (.inl i)) F := by
  rw [degreeOf_eq_sup,degreeOf_eq_sup]
  exact wt_generic slotsS (fun m => m i) F
theorem Branch.remove (q : Branch J F) : ∃ A : Triple (Generic 1), toFour A = generic slotsS Ω F := by
  apply exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 3)
  intro i hi
  have hh := mem_vars_iff_degreeOf_ne_zero.mp hi
  rw [putS_degree] at hh
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  exact (hh q.omitted).elim
theorem from_four (h : toFour A = generic slotsS Ω F) (i : Fin 3) :
    degreeOf i A = degreeOf (slotsS (.inl i.castSucc)) F := by
  rw [← putS_degree,← h,degreeOf_rename_of_injective (Fin.castSucc_injective 3)]
theorem from_four_width (h : toFour A = generic slotsS Ω F) :
    wt (fun m => m 0+m 1+m 2) A = planeX F := by
  have he : wt (fun m => m 0+m 1+m 2) (generic slotsS Ω F) = planeX F :=
    wt_generic slotsS _ _
  rw [← he,← h,wt,wt,support_rename_of_injective (Fin.castSucc_injective 3),Finset.sup_image]
  symm
  apply Finset.sup_congr rfl
  intro a _
  change Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 0)+
    Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 1)+
    Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 2) = _
  rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3),
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3),
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3)]
theorem from_four_prime (h : Prime (toFour A)) : Prime A := by
  have hr (B C : Triple (Generic 1)) (hd : toFour B ∣ toFour C) : B ∣ C := by
    have he := pull_span (K:=Generic 1) (Fin.castSucc_injective 3) B
    rw [← Ideal.mem_span_singleton,← he]
    exact Ideal.mem_span_singleton.mpr hd
  refine ⟨fun hz => h.ne_zero (by rw [hz,map_zero]),fun hu => h.not_isUnit (hu.map _),?_⟩
  intro a b hab
  have ht := map_dvd (toFour) hab
  rw [map_mul] at ht
  exact (h.dvd_or_dvd ht).imp (hr _ _) (hr _ _)
theorem Branch.over (q : Branch J F) (hp : J.IsPrime) (hs : Nonconstant J 3) :
    ∃ P : Biv, Prime P ∧ P.natDegree = planeY F ∧ Plane.total P = planeX F ∧
      toFour (insertUV (Generic 1) P) = generic slotsS Ω F := by
  obtain ⟨A,ha⟩ := q.remove
  have hw : degreeOf 2 A = 0 := (from_four ha 2).trans q.free
  have hh : Ideal.span {F} ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr q.mem)
  have hi : independent slotsS (Ideal.span {F}) := by
    apply bot_unique
    exact (Ideal.comap_mono hh).trans (show _ = ⊥ from independent_slotsS hp hs).le
  have hm := (generic_prime slotsS ((Ideal.span_singleton_prime q.prime.ne_zero).mpr q.prime) hi).1
  rw [Ideal.map_span,Set.image_singleton,← ha] at hm
  have hn := (map_ne_zero_iff _ (generic_injective slotsS Ω)).mpr q.prime.ne_zero
  rw [← ha] at hn
  refine ⟨takeUV (Generic 1) A,Plane.take_prime hw (from_four_prime
    ((Ideal.span_singleton_prime hn).mp hm)),?_,?_,?_⟩
  · rw [Plane.uv_vert hw];exact from_four ha 1
  · rw [Plane.uv_total hw];exact from_four_width ha
  · rw [Plane.insert_take hw,ha]
end Iris71.Geo.Flow
end
end

/- IrisGeoBranchRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable {J : Ideal R} {F : R} {P : Biv} {k : Bool} {n d w : ℕ}
theorem line_projection_le (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (k : Bool) : lineN (projected k J) ≤ lineN J := by
  have hd' := projected_line hp hd hs k
  have hl : ProperList [S] := by simpa [ProperList] using S_good
  obtain ⟨e,he,hu⟩ := projection_degree hp (mask k) (hd.trans hd'.symm)
  have hh := hu [S] hl hd'.le
  rw [List.map_cons,List.map_nil,mask_carry_S] at hh
  exact (le_mul_of_one_le_left (lineN_nn hd'.le) (show (1:ℚ) ≤ e by exact_mod_cast he)).trans_eq hh.symm
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E}
theorem Fibre.adjoin_pair (hf : Fibre (projected k J) f) (he : pEquation ∈ J) :
    Algebra.adjoin (Generic 1) ({f (v 0),f (v 1)} : Set E) = ⊤ := by
  have hz : f (v 2) = 0 := by
    rw [← hf.vanish,projected,Ideal.mem_comap,mask,aeval_X]
    exact J.zero_mem
  have ht (n : ℕ) (h : v 3 ^ n - v 4 ∈ projected k J) :
      f (v 4) ∈ Algebra.adjoin (Generic 1) ({f (v 0),f (v 1)} : Set E) := by
    rw [hf.vanish,map_sub,map_pow,sub_eq_zero,hf.seed] at h
    rw [← h,← map_pow]
    exact Subalgebra.algebraMap_mem _ _
  apply top_unique
  intro x _
  obtain ⟨q,rfl⟩ := hf.full x
  have hm : aeval ![f (v 0),f (v 1),f (v 2),f (v 4)] q ∈
      Algebra.adjoin (Generic 1) (Set.range ![f (v 0),f (v 1),f (v 2),f (v 4)]) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨q,rfl⟩
  refine Algebra.adjoin_le (s:=Set.range ![f (v 0),f (v 1),f (v 2),f (v 4)]) ?_ hm
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
  · rw [hz];exact zero_mem _
  exact ht p7000 (projected_graph he k)
def fibrePoint (f : R →ₐ[Ω] E) : Quad →ₐ[Generic 1] E :=
  aeval ![f (v 0),f (v 1),f (v 2),f (v 4)]
theorem Fibre.read (hf : Fibre J f) (F : R) : fibrePoint f (generic slotsS Ω F) = f F := by
  have he : ((fibrePoint f).restrictScalars Ω).comp (generic slotsS Ω) = f := by
    ext i
    rw [AlgHom.comp_apply]
    obtain ⟨j,rfl⟩ := slotsS.surjective i
    cases j with
    | inl j =>
      change fibrePoint f (generic slotsS Ω _) = _
      rw [generic_left,fibrePoint,aeval_X]
      fin_cases j <;> rfl
    | inr j =>
      change fibrePoint f (generic slotsS Ω (seedPoly slotsS Ω j)) = _
      rw [generic_right,AlgHom.commutes]
      rw [Subsingleton.elim j (0:Fin 1)]
      exact hf.seed.symm
  exact DFunLike.congr_fun he F
theorem Fibre.plane_zero (hf : Fibre (projected true J) f) (hF : F ∈ J)
    (hw : degreeOf 2 F = 0)
    (ha : toFour (insertUV (Generic 1) P) = generic slotsS Ω F) :
    Polynomial.aevalAeval (f (v 0)) (f (v 1)) P = 0 := by
  have he : ((fibrePoint f).comp (toFour)).comp (insertUV (Generic 1)) =
      Polynomial.aevalAeval (f (v 0)) (f (v 1)) := by
    apply (Polynomial.aevalAevalEquiv (Generic 1) E).symm.injective
    simp only [Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,insertUV,
      Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,rename_X,fibrePoint,aeval_X]
    rfl
  rw [← he,AlgHom.comp_apply,AlgHom.comp_apply,ha,hf.read,← hf.vanish,
    projected,Ideal.mem_comap,free_mask hw]
  exact hF
theorem lift_plane (f : R →ₐ[Ω] E) :
    Plane.support (Generic 1) (f (v 0)) (f (v 1)) d w ≤ lifted f d w := by
  apply span_le.mpr
  rintro _ ⟨i,j,hd,hw,rfl⟩
  apply subset_span
  refine ⟨v 0^i*v 1^j,?_,by simp⟩
  simpa only [pow_zero,mul_one] using! frame_mem (d:=d) (w:=w) (a:=i) (b:=j)
    (c:=0) (by omega) (by omega)
end Iris71.Geo
end
end

/- IrisLinkPolar -/
section
namespace Iris71.Link
open Plane
def c (θ : ℚ) := θ^2/2
def jet (θ S «X» : ℚ) := c θ*(S-«X»/2)+a θ*«X»
def high (θ G : ℚ) := max (max ((2*G-1)/c θ) (G^2/(a θ)^2+1/(2*a θ))) (G/(2*θ*a θ))
def low (θ x : ℚ) := max (θ/c θ) ((fee θ x 1+(1-θ)/2)/a θ)
structure Index (S «X» : ℚ) : Prop where
  pos : 0 ≤ «X»
  cap : «X» ≤ 2*S
variable {S «X» θ G m n W u v x y U L l w D : ℚ}
theorem c_pos (h : Slope θ) : 0 < c θ := by
  have := h.pos
  unfold c
  positivity
theorem Index.base (h : Index S «X») : 0 ≤ S-«X»/2 := by linarith only [h.cap]
theorem Index.nonneg (h : Index S «X») : 0 ≤ S := by linarith only [h.cap,h.pos]
theorem Index.jet_ge (h : Index S «X») (hθ : Slope θ) : a θ*«X» ≤ jet θ S «X» :=
  le_add_of_nonneg_left (mul_nonneg (c_pos hθ).le h.base)
theorem Index.jet_nn (h : Index S «X») (hθ : Slope θ) : 0 ≤ jet θ S «X» :=
  (mul_nonneg hθ.ap.le h.pos).trans (h.jet_ge hθ)
theorem Index.factor (h : Index S «X») (hθ : Slope θ)
    (hu : u/c θ ≤ W) (hv : v/a θ ≤ W) :
    u*(S-«X»/2)+v*«X» ≤ W * jet θ S «X» := by
  have hu' := (div_le_iff₀ (c_pos hθ)).mp hu
  have hv' := (div_le_iff₀ hθ.ap).mp hv
  unfold jet
  linarith only [mul_le_mul_of_nonneg_right hu' h.base,mul_le_mul_of_nonneg_right hv' h.pos]
theorem high_pos (hθ : Slope θ) (G : ℚ) : 0 < high θ G := by
  have hh := hθ.ap
  exact lt_of_lt_of_le (show 0 < G^2/(a θ)^2+1/(2*a θ) by positivity)
    ((le_max_right _ _).trans (le_max_left _ _))
theorem high_bound (h : Index S «X») (hθ : Slope θ) (hn : 1 ≤ n) (hm : n ≤ m)
    (hg : fee θ m n ≤ G) :
    «X»*(4*m*n-2*n^2-n+1)+(2*n-1)*S ≤ high θ G * jet θ S «X» := by
  have hf := hθ.le_fee hm
  have h₁ : (2*n-1)/c θ ≤ high θ G := by
    apply le_trans _ ((le_max_left _ _).trans (le_max_left _ _))
    exact div_le_div_of_nonneg_right (by linarith only [hf,hg]) (c_pos hθ).le
  have hs : (fee θ m n)^2 ≤ G^2 := by
    have hp : 0 ≤ fee θ m n := by linarith only [hn,hf]
    gcongr
  have hq := (area_square θ m n).trans hs
  have h₂ : (4*m*n-2*n^2+1/2)/a θ ≤ high θ G := by
    apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
    have ha := hθ.ap
    field_simp
    unfold area at hq
    linarith only [hq]
  linarith only [h.factor hθ h₁ h₂]
theorem scalar_bound (h : Index S «X») (hθ : Slope θ)
    (hg : θ*m ≤ G) :
    «X»*m/2 ≤ high θ G * jet θ S «X» := by
  have hp := high_pos hθ G
  have h₁ : 0 / c θ ≤ high θ G := by simpa using hp.le
  have h₂ : (m/2)/a θ ≤ high θ G := by
    apply le_trans _ (le_max_right _ _)
    have ha := hθ.ap
    have ht := hθ.pos
    field_simp
    linarith only [hg]
  linarith only [h.factor hθ h₁ h₂]
theorem height_bound (h : Index S «X») (hθ : Slope θ) (hn : 1 ≤ n) (hm : n ≤ m)
    (hg : fee θ m n ≤ G) (hx : x ≤ m) (hy : y ≤ n)
    (hu : U ≤ «X»*(y+1+n)/2) (hl : L ≤ S+«X»*(x-1+m)/2) :
    (2*m-2*n)*U+(2*n-1)*L ≤ high θ G * jet θ S «X» := by
  have hu' : U ≤ «X»*(2*n+1)/2 :=
    hu.trans (by linarith only [mul_le_mul_of_nonneg_left hy h.pos])
  have hl' : L ≤ S+«X»*(2*m-1)/2 :=
    hl.trans (by linarith only [mul_le_mul_of_nonneg_left hx h.pos])
  apply le_trans _ (high_bound h hθ hn hm hg)
  linarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ 2*m-2*n by linarith only [hm]),
    mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2*n-1 by linarith only [hn]),
    mul_nonneg h.pos (show 0 ≤ n+1/2 by linarith only [hn])]
theorem low_bound (h : Index S «X») (hθ : Slope θ) (hu : U ≤ 3*«X»/2)
    (hl : L ≤ S+«X»*(2*x-1)/2) :
    (1-θ)*U+θ*L ≤ low θ x * jet θ S «X» := by
  have h₁ : θ/c θ ≤ low θ x := le_max_left _ _
  have h₂ : (fee θ x 1+(1-θ)/2)/a θ ≤ low θ x := le_max_right _ _
  have hh := h.factor hθ h₁ h₂
  unfold fee at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hθ.lt.le),
    mul_le_mul_of_nonneg_left hl hθ.pos.le]
theorem plane_bound (hU : 0 ≤ U) (hL : U ≤ L)
    (hl : l ≤ D) (hw : w ≤ θ*D) :
    (l-w)*U+w*L ≤ D*((1-θ)*U+θ*L) := by
  linarith only [mul_le_mul_of_nonneg_right hl hU,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hL)]
end Iris71.Link
end

/- IrisLinkCut -/
section
namespace Iris71.Link
open Plane
structure Mixed (S «X» α x y U L : ℚ) : Prop where
  positive : 0 ≤ α
  lower : 0 ≤ U
  upper : U ≤ L
  static : Index S «X»
  u : U ≤ α*«X»*(2*y+1)/2
  line : L ≤ α*(S+«X»*(2*x-1)/2)
variable {S «X» α d e k θ G m n x y U L l w D : ℚ}
theorem mixed_of_seed (ha : 0 ≤ α) (hi : Index S «X») (hk : 2*k ≤ «X»)
    (he : d*e = α*k) (hy : 0 ≤ y) (hx : 0 ≤ x) (hu : 0 ≤ U) (hl : U ≤ L)
    (hu' : U ≤ α*«X»*(y+1)/2 + e*d*y)
    (hl' : L ≤ α*(S+«X»*(x-1)/2) + e*d*x) :
    Mixed S «X» α x y U L := by
  have h₁ : 2*e*d ≤ α*«X» := by linarith only [he,mul_le_mul_of_nonneg_left hk ha]
  exact ⟨ha,hu,hl,hi,by linarith only [hu',mul_le_mul_of_nonneg_right h₁ hy],
    by linarith only [hl',mul_le_mul_of_nonneg_right h₁ hx]⟩
theorem Mixed.high_charge (h : Mixed S «X» α x y U L) (hθ : Slope θ)
    (hn : 1 ≤ n) (hm : n ≤ m) (hx : x ≤ m) (hy : y ≤ n) (hg : fee θ m n ≤ G) :
    (2*m-2*n)*U+(2*n-1)*L ≤ α*(high θ G * jet θ S «X») := by
  have hx₀ := h.static.pos
  have hu : «X»*(2*y+1)/2 ≤ «X»*(y+1+n)/2 := by
    linarith only [mul_le_mul_of_nonneg_left hy hx₀]
  have hl : S+«X»*(2*x-1)/2 ≤ S+«X»*(x-1+m)/2 := by
    linarith only [mul_le_mul_of_nonneg_left hx hx₀]
  have hh := height_bound h.static hθ hn hm hg hx hy hu hl
  linarith only [mul_le_mul_of_nonneg_left hh h.positive,
    mul_le_mul_of_nonneg_left h.u (show 0 ≤ 2*m-2*n by linarith only [hm]),
    mul_le_mul_of_nonneg_left h.line (show 0 ≤ 2*n-1 by linarith only [hn])]
theorem Mixed.low_charge (h : Mixed S «X» α x 1 U L) (hθ : Slope θ)
    (hl : l ≤ D) (hw : w ≤ θ*D) (hd : 0 ≤ D) :
    (l-w)*U+w*L ≤ D*(α*(low θ x * jet θ S «X»)) := by
  apply le_trans (plane_bound h.lower h.upper hl hw)
  apply mul_le_mul_of_nonneg_left _ hd
  have hh := low_bound h.static hθ (le_refl (3*«X»/2)) (le_refl (S+«X»*(2*x-1)/2))
  linarith only [mul_le_mul_of_nonneg_left hh h.positive,
    mul_le_mul_of_nonneg_left h.u (sub_nonneg.mpr hθ.lt.le),
    mul_le_mul_of_nonneg_left h.line hθ.pos.le]
theorem Mixed.value_charge (h : Mixed S «X» α x 1 U L) (hθ : Slope θ) (hd : 0 ≤ D) :
    D*U ≤ α*((3*D/2)/a θ * jet θ S «X») := by
  have hh := (div_le_iff₀ hθ.ap).mpr (show 3*D/2 ≤ (3*D/2)/a θ * a θ by
    rw [div_mul_cancel₀ _ hθ.ap.ne'])
  have hh' := mul_le_mul_of_nonneg_left (h.static.jet_ge hθ)
    (show 0 ≤ (3*D/2)/a θ by have := hθ.ap; positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ hθ.ap.ne'] at hh'
  linarith only [mul_le_mul_of_nonneg_left hh' h.positive,mul_le_mul_of_nonneg_left h.u hd]
def weight (B R l w : ℚ) := l*B+w*(R-B)
def factor (θ B R : ℚ) := max R (B/θ)
theorem high_weight {B R : ℚ} (hθ : Slope θ) (hb : 0 ≤ B) (hr : B ≤ R)
    (hl : l ≤ 2*m) (hw : w ≤ 2*n) (hm : n ≤ m) (hn : 0 ≤ n)
    (hg : fee θ m n ≤ G) :
    weight B R l w ≤ 2*G*factor θ B R := by
  have h₁ : R ≤ factor θ B R := le_max_left _ _
  have h₂ : B ≤ factor θ B R * θ :=
    (div_le_iff₀ hθ.pos).mp (le_max_right _ _)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hm)
  have h₄ := mul_le_mul_of_nonneg_right h₁ hn
  have h₅ := mul_le_mul_of_nonneg_right hg ((hb.trans hr).trans h₁)
  unfold weight
  unfold fee at h₅
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_right hl hb,
    mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hr)]
theorem low_weight {B R : ℚ} (hb : 0 ≤ B) (hr : B ≤ R)
    (hl : l ≤ D) (hw : w ≤ θ*D) :
    weight B R l w ≤ D*(B+θ*(R-B)) := by
  unfold weight
  linarith only [mul_le_mul_of_nonneg_right hl hb,
    mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hr)]
end Iris71.Link
end

/- IrisPlaneDirectBox -/
section
set_option maxHeartbeats 1250000
namespace Iris71.Plane
structure DirectBox (x y j m n : ℚ) : Prop where
  one : 1 ≤ y
  order : y ≤ x
  horizontal : x ≤ m
  vertical : y ≤ n
  more : n ≤ m
  size : j ≤ (x-y)*n + (y+1)*m
variable {x y j m n l w : ℚ}
theorem DirectBox.fill (q : DirectBox x y j m n) (hl : l+1 = 2*m) (hw : w+1 = 2*n) :
    j+2*x*y < l*y+w*(x-y)+y^2+2*x+y := by
  linarith only [q.size,q.one,mul_nonneg (sub_nonneg.mpr q.horizontal) (sub_nonneg.mpr q.one),
    mul_nonneg (sub_nonneg.mpr q.vertical) (sub_nonneg.mpr q.order),
    congrArg (· *y) hl,congrArg (· *(x-y)) hw]
theorem DirectBox.narrow (q : DirectBox x y j m n) (hl : l+1 = 2*m) (hw : w+x = l+1+y) :
    j+2*x*y < l*y+w*(x-y)+y^2+2*x+y := by
  have hx := q.one.trans q.order
  linarith only [q.size,hx,mul_nonneg (sub_nonneg.mpr q.horizontal) (sub_nonneg.mpr hx),
    mul_nonneg (sub_nonneg.mpr q.more) (sub_nonneg.mpr q.order),
    congrArg (· *x) hl,congrArg (· *(x-y)) hw]
theorem DirectBox.caps {x y j M N : ℕ} (q : DirectBox x y j m n)
    (hM : (M:ℚ) = 2*m) (hN : (N:ℚ) = 2*n) :
    ∃ l w : ℕ, 1 ≤ l ∧ w ≤ l ∧ (l:ℚ)+1 = 2*m ∧ (w:ℚ)+1 ≤ 2*n ∧ Fits x y j l w := by
  have hxy : y ≤ x := by exact_mod_cast q.order
  have hx : 2*x ≤ M := by exact_mod_cast (show 2*(x:ℚ) ≤ M by linarith only [q.horizontal,hM])
  have hy : 2*y ≤ N := by exact_mod_cast (show 2*(y:ℚ) ≤ N by linarith only [q.vertical,hN])
  have hp : 1 ≤ y := by exact_mod_cast q.one
  have hn : N ≤ M := by exact_mod_cast (show (N:ℚ) ≤ M by linarith only [q.more,hM,hN])
  let l := M-1
  let w := min (N-1) (l+1+y-x)
  have hl : (l:ℚ)+1 = 2*m := by rw [← hM];exact_mod_cast (show l+1=M by omega)
  have hw : (w:ℚ)+1 ≤ 2*n := by rw [← hN];exact_mod_cast (show w+1≤N by omega)
  refine ⟨l,w,by omega,by omega,hl,hw,by omega,by omega,?_⟩
  apply (Nat.cast_lt (α := ℚ)).mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,
    Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hxy,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat]
  by_cases he : w+1 = N
  · apply q.fill hl
    rw [← hN];exact_mod_cast he
  apply q.narrow hl
  exact_mod_cast (show w+x = l+1+y by omega)
end Iris71.Plane
end

/- IrisGeoDirectLine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h l w M N : ℕ} {x m n g η : ℚ}
theorem direct_weight (ht : Tuning P h) (hc : Frame P η)
    (hm : n ≤ m) (hn : 0 ≤ n) (hg : Plane.fee θ m n ≤ g)
    (hl : (l:ℚ) ≤ 2*m) (hw : (w:ℚ) ≤ 2*n) :
    ((36411+h:ℕ):ℚ)*l+94660*w ≤ P.L₂*g := by
  have hu := Link.high_weight (R:=94660+P.L₀) Dual.slope (Nat.cast_nonneg P.L₀)
    (by linarith) hl hw hm hn hg
  have hg' := hn.trans ((Dual.slope.le_fee hm).trans hg)
  have hy := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℚ)).mpr ht.value) (Nat.cast_nonneg l)
  unfold Link.weight Link.factor at hu
  linarith only [hu,hy,mul_le_mul_of_nonneg_right hc.high hg']
theorem line_pair_le (hd : dim J ≤ 1) : mixed J [axisU] ≤ mixed J [frame 1 1] :=
  mixed_mono (l:=[]) (by simp [ProperList]) hd axisU_good (frame_good ..)
    (axisU_in.trans (frame_order le_rfl (by decide)))
theorem direct_caps (hd : dim J ≤ 1) (hl : (l:ℚ)+1 = 2*m) (hw : (w:ℚ)+1 ≤ 2*n) :
    ((l:ℚ)-w)*mixed J [axisU]+w*mixed J [frame 1 1] ≤
      (2*m-2*n)*mixed J [axisU]+(2*n-1)*mixed J [frame 1 1] := by
  linarith only [congrArg (· *mixed J [axisU]) hl,mul_nonneg (sub_nonneg.mpr hw)
    (sub_nonneg.mpr (line_pair_le hd))]
theorem Flow.Branch.line_bill (q : Flow.Branch C F) (hp : C.IsPrime)
    (hs : Nonconstant C 3) (hl : C ≤ J) (hj : J.IsPrime) (hd : dim J = 1)
    (he : pEquation ∈ J) (hs' : Nonconstant J 3) (hu : Nonconstant J 0) (hn : lineN J < p7000)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hc : Frame P η) (hg : Plane.fee θ m n ≤ g) (hM : (M:ℚ) = 2*m) (hN : (N:ℚ) = 2*n)
    (hb : Plane.DirectBox (planeX F) (planeY F) (lineN J) m n) :
    reciprocal (P.L₂*g) * Γ.card ≤
      (2*m-2*n)*mixed J [axisU]+(2*n-1)*mixed J [frame 1 1] := by
  obtain ⟨A,hA,hy,hx,ha⟩ := q.over hp hs
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  apply via_line (show (projected true J).IsPrime from hj.comap _)
    (projected_line hj hd hs' true) (projected_varies hs' true)
  intro E' _ _ _ _ _ f' hf'
  have b : Plane.DirectBox (Plane.total A) A.natDegree (finrank (Generic 1) E') m n := by
    rw [hx,hy,← hf'.degree]
    exact ⟨hb.one,hb.order,hb.horizontal,hb.vertical,hb.more,(line_projection_le hj hd hs' true).trans hb.size⟩
  obtain ⟨l,w,hl₀,hw₀,hl₁,hw₁,hfit⟩ := b.caps hM hN
  have hv : 0 < A.natDegree := by exact_mod_cast (show (0:ℚ) < A.natDegree from lt_of_lt_of_le (by norm_num) b.one)
  have hr := hfit.span hA (hf'.plane_zero (hl q.mem) q.free ha) hv (hf'.adjoin_pair he)
  have htop : lifted f' l w = ⊤ := top_unique (hr.ge.trans (lift_plane f'))
  have hn₀ : 0 ≤ n := (Nat.cast_nonneg _).trans hb.vertical
  have hx := direct_weight (l:=l) (w:=w) ht hc hb.more hn₀ hg
    (by linarith only [hl₁]) (by linarith only [hw₁])
  have hs₀ := hf.flat_span (d:=l) (w:=w) hf' htop
  simp only [flatCaps,ite_true] at hs₀
  have hbill := hf.slab_weighted (w:=w) (d:=l) (x:=P.L₂*g) hd.le hu hz pk ht hΓ hn hw₀ hl₀ hx hs₀
  exact hbill.trans (direct_caps hd.le hl₁ hw₁)
end Iris71.Geo
end
end

/- IrisGeoDirectCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F Q N D : R} {P : Phase} {s : K}
variable {a b x y : ℕ} {m n g η u l : ℚ}
theorem first_square (hp : C.IsPrime) (hd : dim C = 2) (hs : Nonconstant C 3) :
    mixed C [S,S] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  let J := C.map (generic slotsS Ω)
  have hm := generic_dimension slotsS hp (independent_slotsS hp hs)
  have hj : dim J ≤ 1 := by
    rw [hd,Fintype.card_fin] at hm
    unfold J
    omega
  have he := mixed_pow (l:=[]) (by simp [ProperList]) hj
    (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [mixed_slotsS hp hs (l:=[S]) (by simpa [ProperList] using S_good) (by simp [hd]),
    List.map_cons,List.map_nil,S_image]
  exact he
structure SpanBudget (C : Ideal R) (m n : ℚ) : Prop where
  prime : C.IsPrime
  size : dim C = 2
  seed : Nonconstant C 3
  graph : pEquation ∈ C
  value : mixed C [axisU,S] ≤ n
  jets : mixed C [frame 2 2,S] ≤ 2*m
  order : n ≤ m
theorem SpanBudget.lower (b : SpanBudget C m n) : 0 ≤ mixed C [axisU,S] :=
  mixed_nonneg ((show ProperList [S] by simpa [ProperList] using S_good).cons axisU_good) b.size.le
theorem SpanBudget.jet (b : SpanBudget C m n) : mixed C [frame 1 1,S] ≤ m := by
  have hl : ProperList [S] := by simpa [ProperList] using S_good
  linarith only [b.jets,jet_index (Z₀:=C) hl b.size.le]
theorem SpanBudget.bound (b : SpanBudget C m n) (p : PolarData Q N D x y a 0) :
    mixed C [varied Ω Q,S] ≤ ((x:ℚ)-y-1)*mixed C [axisU,S] + (y+1)*m := by
  have hs : ProperList [S] := by simpa [ProperList] using S_good
  have hh := p.estimate (Z₀:=C) hs b.size.le
  rw [first_square b.prime b.size b.seed,Nat.cast_zero] at hh
  have hy : (1:ℚ) ≤ y := by exact_mod_cast p.vertical
  linarith only [hh,b.jets,mul_le_mul_of_nonneg_left b.jet (sub_nonneg.mpr hy)]
theorem SpanBudget.price (b : SpanBudget C m n) (p : PolarData Q N D x y a 0) :
    mixed C [varied Ω Q,S] ≤ ((x:ℚ)-y)*n + (y+1)*m := by
  have hxy : (y:ℚ) ≤ x := by exact_mod_cast p.xy
  linarith only [b.bound p,b.lower,mul_le_mul_of_nonneg_left b.value (sub_nonneg.mpr hxy)]
theorem SpanBudget.direct (b : SpanBudget C m n) (p : PolarData Q N D x y a 0)
    (hx : (x:ℚ) ≤ m) (hy : (y:ℚ) ≤ n)
    (hn : Q ∉ C) (hj : J.IsPrime) (hd : dim J = 1) (hl : C ≤ J) (hQ : Q ∈ J) :
    Plane.DirectBox x y (lineN J) m n := by
  have hs : ProperList [S] := by simpa [ProperList] using S_good
  exact ⟨by exact_mod_cast p.vertical,by exact_mod_cast p.xy,hx,hy,b.order,
    (component_cut b.prime b.size hn hj hd hl hQ hs rfl (varied_good _) (varied_var _)).trans (b.price p)⟩
theorem SpanBudget.low (b : SpanBudget C m n) (p : PolarData Q N D x 1 a 0)
    (hx : x ≤ 6) (hg : Plane.fee θ m n ≤ g) :
    mixed C [varied Ω Q,S] ≤ lowDegree g := by
  have ht := b.bound p
  rw [Nat.cast_one] at ht
  have h₁ := (low_charge ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg)))
  have h₂ : (x:ℚ) ≤ 6 := by exact_mod_cast hx
  have h₃ := mul_le_mul_of_nonneg_right h₂ b.lower
  norm_num [Plane.fee,θ] at hg h₁
  linarith only [ht,h₁,h₂,h₃,hg,b.lower,b.value]
end Iris71.Geo
end
end

/- IrisGeoDrop -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Iris71.Geo.Flow
open Module Finset MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi
open scoped Classical
variable {K ι σ : Type} [Field K] [Fintype ι] [Fintype σ]
local notation "A" => MvPolynomial ι K
local notation "B" => MvPolynomial σ K
variable {J : Ideal (MvPolynomial σ K)}
theorem projection_drop [Infinite K] (hj : J.IsPrime) (π : A →ₐ[K] B)
    (l : List (Submodule K A)) (hl : ProperList l) (hd : dim J ≤ l.length)
    (hq : dim (J.comap π) < l.length) : mixed J (l.map (carry π)) = 0 := by
  let I := J.comap π
  let : I.IsPrime := hj.comap π
  let L := FractionRing (B ⧸ J)
  let E := FractionRing (A ⧸ I)
  let ψ := (geomPoint J).comp π
  have he : RingHom.ker ψ = I := congrArg (fun Q : Ideal B => Q.comap π) (ker_geomPoint J)
  let g := Ideal.Quotient.liftₐ I ψ (fun x hx => show x ∈ RingHom.ker ψ by rw [he];exact hx)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← he];exact hx)
  let u : E →ₐ[K] L := IsFractionRing.liftAlgHom hg
  let : Algebra E L := u.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  have h : (geomPoint J).comp π = castTo (geomPoint I) L := by
    apply AlgHom.ext
    intro x
    change ψ x = u (algebraMap (A ⧸ I) E (Ideal.Quotient.mk I x))
    rw [show u = IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  obtain ⟨k,hk⟩ := horizontal (geom_ratios I) h hl
    (by rw [ker_geomPoint];exact hd) (by rw [ker_geomPoint];exact hq.le)
  have hh := hk k le_rfl
  rw [ker_geomPoint,ker_geomPoint,mixed_drop hl hq,mul_zero] at hh
  exact hh
theorem square_null {J : Ideal (MvPolynomial σ K)} [Infinite K] (hj : J.IsPrime)
    (hd : dim J ≤ 2) (Q : MvPolynomial σ K) : mixed J [varied K Q,varied K Q] = 0 := by
  let π : MvPolynomial (Fin 1) K →ₐ[K] B := aeval (fun _ => Q)
  let V : Submodule K (MvPolynomial (Fin 1) K) := varied K (MvPolynomial.X 0)
  have hV : Good V := varied_good _
  have hv : carry π V = varied K Q := by
    unfold carry V varied
    rw [Submodule.map_span]
    simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
    rw [show π (MvPolynomial.X 0) = Q from aeval_X ..]
  have ht : dim (J.comap π) ≤ 1 := by
    apply (dim_anti (bot_le : ⊥ ≤ J.comap π)).trans
    rw [dim_zero_ideal,Fintype.card_fin]
  have he := projection_drop hj π [V,V]
    ((show ProperList [V] by simpa [ProperList] using hV).cons hV) hd (by simp;omega)
  simpa only [List.map_cons,List.map_nil,hv] using he
end Iris71.Geo.Flow
end
end

/- IrisGeoValueLaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {J : Ideal R} {F Q : R} {H : Raw} {x a : ℕ}
theorem Branch.value_degree (q : Branch J F) (hy : planeY F = 0) :
    planeX F = degreeOf 0 F := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    change m 0 + m 1 + m 2 ≤ degreeOf 0 F
    rw [Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hy.le m hm),
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp q.free.le m hm),add_zero,add_zero]
    exact degreeOf_le_iff.mp le_rfl m hm
  apply degreeOf_le_iff.mpr
  intro m hm
  exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (show m 0+m 1+m 2 ≤ planeX F from Finset.le_sup (f:=jetF slots) hm)
theorem Branch.value_pos (q : Branch J F) (hp : J.IsPrime) (hs : Nonconstant J 3)
    (hy : planeY F = 0) : 0 < degreeOf 0 F := by
  obtain ⟨P,hP,hv,hx,_⟩ := q.over hp hs
  have he := Polynomial.eq_C_of_natDegree_eq_zero (hv.trans hy)
  have hn : P.coeff 0 ≠ 0 := fun h => hP.ne_zero (he.trans (by rw [h,map_zero]))
  have ht := Plane.coeff_total_le hx.le hn
  have hh : (P.coeff 0).natDegree ≠ 0 := by
    intro h₀
    have hu := Polynomial.eq_C_of_natDegree_eq_zero h₀
    have hz : (P.coeff 0).coeff 0 ≠ 0 := fun h => hn (hu.trans (by rw [h,map_zero]))
    apply hP.not_isUnit
    rw [he,hu]
    exact ((isUnit_iff_ne_zero.mpr hz).map Polynomial.C).map Polynomial.C
  rw [← q.value_degree hy]
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hh) (by simpa using ht)
theorem Fits.value_derivative (h : Fits H x 0 a 0) :
    pderiv 1 (includeRaw (Flow.drift H)) = pderiv 0 (includeRaw H) := by
  have hv : degreeOf 1 H = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm => (h _ hm).2.1)
  have hv' : degreeOf 1 (pderivX H) = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm => (h _ (support_pderivX_subset H hm)).2.1)
  have hh : degreeOf 1 (pderiv 0 H) = 0 :=
    Nat.eq_zero_of_le_zero ((deriv_degree _ _ _).trans hv.le)
  have ht {P : Raw} (ha : degreeOf 1 P = 0) : pderiv 1 P = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm ha)
  rw [includeRaw,pderiv_map,Flow.drift,map_add,ht hv',pderiv_mul,ht hh,pderiv_X,pderiv_map]
  simp
theorem Fits.cut_shape (h : Fits H x 0 a 0) (hx : 0 < x) :
    Fits H x 1 a 0 ∧ Fits (Flow.drift H) x 1 a 0 := by
  rw [← show min x (0+1) = 1 from min_eq_right hx]
  exact ⟨h.widen,h.drift⟩
theorem Lift.no_value (l : Lift F H) (q : Branch J F)
    (h : Fits H (planeX F) 0 a 0) (hy : planeY F = 0)
    (hx : 0 < degreeOf 0 F) (hp : planeX F < p7000) (hd : F ∣ includeRaw H) :
    includeRaw (Flow.drift H) ∉ J := by
  have hx' : 0 < planeX F := by rwa [q.value_degree hy]
  have hb := (h.cut_shape hx').2
  have ht : degreeOf 4 (Flow.drift H) = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun _ hm => (hb _ hm).2.2.2.2)
  intro hm
  have hh := (q.test _ ((raw_var 2 _).trans hb.free) ((raw_var 4 _).trans ht)).mp hm
  have hv : F ∣ pderiv 0 (includeRaw H) := by
    rw [← h.value_derivative]
    obtain ⟨r,hr⟩ := hh
    have he : pderiv 1 F = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hx => mem_vars_iff_degreeOf_ne_zero.mp hx hy)
    rw [hr,pderiv_mul,he,zero_mul,zero_add]
    exact dvd_mul_right ..
  obtain ⟨c,hc,he⟩ := l.proportional hd
  have h₁ : degreeOf 0 (includeRaw H) = degreeOf 0 F := by
    rw [he,degreeOf_mul_eq (by simpa using hc) q.prime.ne_zero,degreeOf_C,zero_add]
  have h₀ : pderiv 0 (includeRaw H) ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw [h₁]; exact nat_ne hx ((q.value_degree hy).symm.trans_lt hp))
  have hu := (var_dvd 0 hv h₀).trans (degreeOf_pderiv_le_sub_one _ _)
  rw [h₁] at hu
  omega
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectChoice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {J Z₀ : Ideal R} {F Q U N D F' : R} {H : Raw} {x y a n d : ℕ}
structure DirectCut (J : Ideal R) (F Q : R) : Prop where
  proper : Q ∉ J
  zeros : ∀ (G : Decoders) (s z : K), aeval (point G s z) F = 0 → aeval (point G s z) Q = 0
  kind : (planeY F = 0 ∧ 0 < planeX F ∧ Q ∈ slab (planeX F) 1 (planeA F) 0) ∨
    ∃ N D, PolarData Q N D (planeX F) (planeY F) (planeA F) 0
theorem Branch.value_cut (q : Branch J F) (hp : J.IsPrime) (hs : Nonconstant J 3)
    (hy : planeY F = 0) (hx : planeX F < p7000) : ∃ Q, DirectCut J F Q := by
  have hu := q.value_pos hp hs hy
  have h₁ : 0 < planeX F := by rwa [q.value_degree hy]
  obtain ⟨H,l⟩ := choose_lift q.prime.ne_zero
  have hb : Fits H (planeX F) 0 (planeA F) 0 := by
    have hh := l.fits q.free
    rw [hy,planeB,q.omitted] at hh
    exact hh
  by_cases hh : includeRaw H ∈ J
  · have he : degreeOf 4 H = 0 :=
      Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr (fun _ hm => (hb _ hm).2.2.2.2))
    have hd := (q.test _ ((raw_var 2 H).trans hb.free) ((raw_var 4 H).trans he)).mp hh
    refine ⟨_,l.no_value q hb hy hu hx hd,?_,.inl ⟨hy,h₁,(hb.cut_shape h₁).2.occurs⟩⟩
    intro G s z hf
    have hv : pderiv 1 H = 0 := pderiv_eq_zero_of_notMem_vars fun hi =>
      mem_vars_iff_degreeOf_ne_zero.mp hi (Nat.eq_zero_of_le_zero
        (degreeOf_le_iff.mpr fun _ hm => (hb _ hm).2.1))
    have hd' : drift H = move H := by rw [move,slope,hv,mul_zero,mul_zero,add_zero]
    rw [hd',raw_eval,move_eval _ _ _ _ hb.free,l.zeros G s z hf,dX_zero,map_zero]
  exact ⟨_,hh,fun G s z hf => by rw [raw_eval,l.zeros G s z hf,map_zero],
    .inl ⟨hy,h₁,(hb.cut_shape h₁).1.occurs⟩⟩
theorem Branch.choice (b : Branch J F') (hp : J.IsPrime) (hs : Nonconstant J 3)
    (h : v 3 ^ n - v 4 ∈ J) (q : PlaneLaw Z₀ F d) (hl : Z₀ ≤ J)
    (hx : planeX F' < p7000) (hre : planeA F < n)
    (ha : 0 < planeY F → ∃ Q N D, Probe Z₀ F Q N D ∧ Q ∉ J) :
    ∃ U, DirectCut J F' U := by
  by_cases hy : planeY F' = 0
  · exact b.value_cut hp hs hy hx
  have hh : 0 < planeY F :=
    (Nat.pos_of_ne_zero hy).trans_le (b.widths h q hl hre).2
  obtain ⟨Q,N,D,hq,hn⟩ := ha hh
  obtain ⟨U,N',D',hu,hu',he⟩ := b.successor h q hl hq hn (Nat.pos_of_ne_zero hy)
  exact ⟨U,hu,he,.inr ⟨N',D',hu'⟩⟩
theorem put_height (F : R) (n : ℕ) : planeA (put Ω n F) ≤ planeA F+n*planeB F := by
  apply degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨a,ha,rfl⟩ := put_support _ _ hm
  have hs : a 3 ≤ planeA F := degreeOf_le_iff.mp le_rfl _ ha
  have ht : a 4 ≤ planeB F := degreeOf_le_iff.mp le_rfl _ ha
  simpa [relocate] using Nat.add_le_add hs (Nat.mul_le_mul_left n ht)
theorem Branch.seed_bound (b : Branch J F') (h : v 3 ^ n - v 4 ∈ J)
    (q : PlaneLaw Z₀ F d) (hl : Z₀ ≤ J) (ha : planeA F < n) :
    planeA F' ≤ planeA F+n*planeB F :=
  (var_dvd 3 (b.specializes h (hl q.mem) q.free) (put_ne q.prime.ne_zero ha)).trans (put_height ..)
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectWidth -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
variable {A B : System} {C : Ideal R} {F Q : R} {a x y : ℚ}
theorem proper1 (ha : Good A) : ProperList [A] := by simpa [ProperList] using ha
theorem swap2 (hd : dim C ≤ 2) (ha : Good A) (hb : Good B) : mixed C [A,B] = mixed C [B,A] :=
  mixed_perm ((proper1 hb).cons ha) hd (List.Perm.swap _ _ _)
theorem positive2 (hd : dim C ≤ 2) (ha : Good A) (hb : Good B) : 0 ≤ mixed C [A,B] :=
  mixed_nonneg ((proper1 hb).cons ha) hd
theorem plane_house (hd : dim C ≤ 2) (ha : Good A) :
    mixed C [axisU,A] ≤ mixed C [frame 1 1,A] :=
  mixed_mono (proper1 ha) hd axisU_good (frame_good ..)
    (axisU_in.trans (frame_order le_rfl (by decide)))
theorem slab_house {x y a b : ℕ} (hd : dim C ≤ 2) (ha : Good A) (hxy : y ≤ x)
    (hq : Q ∈ slab x y a b) :
    mixed C [varied Ω Q,A] ≤
      ((x:ℚ)-y)*mixed C [axisU,A] + y*mixed C [frame 1 1,A] +
        (a*mixed C [S,A] + b*mixed C [T,A]) := by
  have h : varied Ω Q ≤ slab x y a b := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact (slab_good ..).1
    rw [Set.mem_singleton_iff] at hz
    exact hz.symm ▸ hq
  rw [← slab_mixed (proper1 ha) hd hxy]
  exact mixed_mono (proper1 ha) hd (varied_good _) (slab_good ..) h
theorem DirectCut.upper (q : DirectCut C F Q) (hp : C.IsPrime) (hd : dim C ≤ 2)
    (ha : (planeA F : ℚ) ≤ a) (hy : (planeY F : ℚ) ≤ y) :
    mixed C [varied Ω Q,axisU] ≤
      ((y+1)/2)*mixed C [frame 2 2,axisU] + a*mixed C [axisU,S] := by
  have hz : mixed C [axisU,axisU] = 0 := square_null hp hd (MvPolynomial.X 0)
  have hs := mul_le_mul_of_nonneg_right ha (positive2 hd S_good axisU_good)
  have hh := jet_index (Z₀:=C) (proper1 axisU_good) hd
  have hx := mul_le_mul_of_nonneg_right hy (positive2 hd (frame_good 2 2) axisU_good)
  rw [swap2 hd axisU_good S_good]
  rcases q.kind with ⟨hy',hx',hc⟩ | ⟨N,D,hc⟩
  · have he := slab_house hd axisU_good hx' hc
    rw [hz,Nat.cast_one,Nat.cast_zero] at he
    rw [hy',Nat.cast_zero] at hx
    linarith only [hs,hh,hx,he]
  have he := hc.estimate (proper1 axisU_good) hd
  have h₁ : (1:ℚ) ≤ planeY F := by exact_mod_cast hc.vertical
  rw [hz,Nat.cast_zero] at he
  linarith only [hs,hx,he,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₁)]
theorem DirectCut.second (q : DirectCut C F Q) (hd : dim C ≤ 2)
    (ha : (planeA F : ℚ) ≤ a) (hx : (planeX F : ℚ) ≤ x) :
    mixed C [varied Ω Q,frame 1 1] ≤ mixed C [frame 2 2,frame 1 1] +
      (x-1)*mixed C [frame 1 1,frame 1 1] + a*mixed C [frame 1 1,S] := by
  have hs := mul_le_mul_of_nonneg_right ha (positive2 hd S_good (frame_good 1 1))
  have hh := jet_index (Z₀:=C) (proper1 (frame_good 1 1)) hd
  have hz := positive2 hd axisU_good (frame_good 1 1)
  have hv := plane_house hd (frame_good 1 1)
  have hx' := mul_le_mul_of_nonneg_right hx (hz.trans hv)
  rw [swap2 hd (frame_good ..) S_good]
  rcases q.kind with ⟨_,hu,hc⟩ | ⟨N,D,hc⟩
  · have he := slab_house hd (frame_good 1 1) hu hc
    rw [Nat.cast_one,Nat.cast_zero] at he
    have h₁ : (1:ℚ) ≤ planeX F := by exact_mod_cast hu
    linarith only [he,hs,hh,hx',hz,hv,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₁)]
  have he := hc.estimate (proper1 (frame_good 1 1)) hd
  have h₁ : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast hc.xy
  rw [Nat.cast_zero] at he
  linarith only [he,hs,hx',hz,mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h₁)]
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectScalar -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable {J C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {x m n g η D : ℚ}
theorem Branch.scalar_poly {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
    [IsScalarTower Ω (Generic 1) E] {f : R →ₐ[Ω] E} (q : Branch C F)
    (hp : C.IsPrime) (hs : Nonconstant C 3) (hy : planeY F = 0) (hl : C ≤ J) (hf : Fibre J f) :
    (minpoly (Generic 1) (f (v 0))).natDegree ≤ planeX F := by
  obtain ⟨A,hA,hv,hu,ha⟩ := q.over hp hs
  have he : ((fibrePoint f).comp (toFour)).comp (insertUV (Generic 1)) =
      Polynomial.aevalAeval (f (v 0)) (f (v 1)) := by
    apply (Polynomial.aevalAevalEquiv (Generic 1) E).symm.injective
    simp only [Polynomial.aevalAevalEquiv_symm_apply,AlgHom.comp_apply,insertUV,
      Polynomial.aevalAeval_X,Polynomial.aevalAeval_Y,rename_X,fibrePoint,aeval_X]
    rfl
  have hv₀ : Polynomial.aevalAeval (f (v 0)) (f (v 1)) A = 0 := by
    rw [← he,AlgHom.comp_apply,AlgHom.comp_apply,ha,hf.read,← hf.vanish]
    exact hl q.mem
  have hz := Polynomial.eq_C_of_natDegree_eq_zero (hv.trans hy)
  have hn : A.coeff 0 ≠ 0 := fun h₀ => hA.ne_zero (hz.trans (by rw [h₀,map_zero]))
  rw [hz,Polynomial.aevalAeval_C] at hv₀
  have ht := Plane.coeff_total_le hu.le hn
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hv₀) hn).trans (by simpa using ht)
theorem Branch.scalar_bill (q : Branch C F) (hp : C.IsPrime)
    (hs : Nonconstant C 3) (hy : planeY F = 0) (hl : C ≤ J) (hj : J.IsPrime) (hd : dim J = 1)
    (hs' : Nonconstant J 3) (hu : Nonconstant J 0) (hn : lineN J < p7000)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hx : ((36411+h:ℕ):ℚ) * planeX F ≤ x) (hm : (planeX F:ℚ) ≤ D) :
    reciprocal x * Γ.card ≤ D*mixed J [axisU] := by
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  have hv : 1 ≤ planeX F := by rw [q.value_degree hy];exact q.value_pos hp hs hy
  exact (hf.value_weighted hd.le hu hz pk ht hΓ hn hv hx
    ((q.scalar_poly hp hs hy hl hf).trans (Nat.le_succ _))).trans
    (mul_le_mul_of_nonneg_right hm (mixed_nonneg (proper1 axisU_good) hd.le))
theorem degree_bill (hj : J.IsPrime) (hd : dim J = 1) (hs' : Nonconstant J 3)
    (hu : Nonconstant J 0) (hn : lineN J < p7000) (hz : On G s J Γ)
    (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hD : 2 ≤ D) (hj' : lineN J ≤ D) :
    reciprocal (P.L₀ * D) * Γ.card ≤ (D-1)*mixed J [axisU] := by
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  have h₁ : 1 ≤ ⌊D-1⌋₊ := Nat.le_floor (by push_cast;linarith only [hD])
  have h₂ := Nat.floor_le (by linarith only [hD] : 0 ≤ D-1)
  have hx : ((36411+h:ℕ):ℚ)*⌊D-1⌋₊ ≤ P.L₀*D :=
    mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only [h₂]) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hf.degree] at hj'
  have h₃ : finrank (Generic 1) E ≤ ⌊D-1⌋₊+1 := by
    apply Nat.sub_le_iff_le_add.mp
    apply Nat.le_floor
    rw [Nat.cast_sub (Module.finrank_pos (R:=Generic 1) (M:=E)),Nat.cast_one]
    linarith only [hj']
  exact (hf.value_weighted hd.le hu hz pk ht hΓ hn h₁ hx ((minpoly.natDegree_le _).trans h₃)).trans
    (mul_le_mul_of_nonneg_right h₂ (mixed_nonneg (proper1 axisU_good) hd.le))
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectSpan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {x y m n g η D : ℚ}
structure LawBudget (C : Ideal R) (F Q : R) (m n : ℚ) : Prop extends SpanBudget C m n where
  branch : Branch C F
  cut : DirectCut C F Q
  width : (planeX F:ℚ) ≤ m
  height : (planeY F:ℚ) ≤ n
  limit : m ≤ 20000
theorem DirectCut.seed (q : DirectCut C F Q) (hp : C.IsPrime) (hd : dim C = 2)
    (hs : Nonconstant C 3) (hx : (planeX F:ℚ) ≤ x) (hy : (planeY F:ℚ) ≤ y) :
    mixed C [varied Ω Q,S] ≤
      x*mixed C [axisU,S] + ((y+1)/2)*mixed C [frame 2 2,S] := by
  have hs' := positive2 hd.le axisU_good S_good
  have hm := positive2 hd.le (frame_good 2 2) S_good
  have hh := jet_index (Z₀:=C) (proper1 S_good) hd.le
  have hu := mul_le_mul_of_nonneg_right hx hs'
  have hv := mul_le_mul_of_nonneg_right hy hm
  rcases q.kind with ⟨hy',hx',hc⟩ | ⟨N,D,hc⟩
  · have he := slab_house hd.le S_good hx' hc
    rw [first_square hp hd hs,Nat.cast_one,Nat.cast_zero] at he
    rw [hy',Nat.cast_zero] at hv
    linarith only [he,hh,hu,hv,hs']
  have he := hc.estimate (proper1 S_good) hd.le
  have h₁ : (1:ℚ) ≤ planeY F := by exact_mod_cast hc.vertical
  rw [first_square hp hd hs,Nat.cast_zero] at he
  linarith only [he,hu,hv,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₁),
    mul_nonneg (show 0 ≤ (planeY F:ℚ)+1 by positivity) hs']
theorem LawBudget.at_most (b : LawBudget C F Q m n) :
    mixed C [varied Ω Q,S] ≤ m*(2*m+1) := by
  have hp := (Nat.cast_nonneg _).trans b.width
  have hh := b.cut.seed b.prime b.size b.seed b.width (b.height.trans b.order)
  linarith only [hh,mul_le_mul_of_nonneg_left (b.value.trans b.order) hp,
    mul_le_mul_of_nonneg_left b.jets (show 0 ≤ m+1 by linarith only [hp])]
theorem LawBudget.small (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) : lineN J < p7000 := by
  have hh := component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
    (varied_good _) (varied_var _)
  refine (hh.trans b.at_most).trans_lt ?_
  have hm := b.limit
  have hp := (Nat.cast_nonneg _).trans b.width
  have hz : (20000:ℚ)*(2*20000+1) < p7000 := by norm_num [p7000]
  exact lt_of_le_of_lt (mul_le_mul hm (by linarith only [hm])
    (by linarith only [hp]) (by norm_num)) hz
theorem LawBudget.min (b : LawBudget C F Q m n) : 1 ≤ m := by
  apply le_trans _ b.width
  rcases b.cut.kind with ⟨_,hx,_⟩ | ⟨_,_,h⟩
  · exact_mod_cast hx
  exact_mod_cast h.vertical.trans_le h.xy
theorem LawBudget.low_bill (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (hg : Plane.fee θ m n ≤ g) (hx : planeX F ≤ 6) (hy : planeY F ≤ 1) :
    reciprocal (P.L₀ * lowDegree g) * Γ.card ≤ (lowDegree g-1)*mixed J [axisU] := by
  have hD : 10 ≤ lowDegree g := le_max_left _ _
  have hn := b.small hj hd hl hq
  rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,D,hc⟩
  · have hx' : (planeX F:ℚ) ≤ 6 := by exact_mod_cast hx
    exact b.branch.scalar_bill b.prime b.seed hy' hl hj hd hs hu hn hz pk ht hΓ
      (mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only [hx',hD])
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only [hx',hD])
  have h₁ : planeY F = 1 := le_antisymm hy hc.vertical
  rw [h₁] at hc
  exact degree_bill hj hd hs hu hn hz pk ht hΓ (by linarith only [hD])
    ((component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
      (varied_good _) (varied_var _)).trans (b.low hc hx hg))
end Iris71.Geo.Flow
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoDirectFare -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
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
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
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
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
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
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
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
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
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
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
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
  have h₄ : 39354*inflate*p*(4*B) ≤ scale := by norm_num [inflate,p,B,scale]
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
  have h₃ : 7198*inflate*p*(4*B)*(3/2) ≤ scale*a θ := by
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
  z.N*scale ≤ inflate * (679/1000*(89/10)*p*z.I*(z.G/a θ)^2 +
    400520*(z.I^3/V^2+z.I^2*z.G*(1/(θ*V)+1/(2*a θ*c θ))))
variable {P : Phase} {z : Entry} {g h x y : ℚ}
theorem graph_cost (hg : 0 ≤ g) (hh : 0 ≤ h) :
    inflate * (679/1000*(89/10)*p*(4*B*h)*(g/a θ)^2 +
      400520*((4*B*h)^3/V^2+(4*B*h)^2*g*(1/(θ*V)+1/(2*a θ*c θ))))
    ≤ graphCost g h*h*scale := by
  have h₀ : inflate*(679/1000*(89/10)*p*(4*B)/(a θ)^2) ≤ val 203952*scale := by
    norm_num [inflate,B,p,a,θ,val,unit,Certificate.rat,scale]
  have h₁ : inflate*400520*(4*B)^3/V^2 ≤ val 3719*scale := by
    norm_num [inflate,B,V,val,unit,Certificate.rat,scale]
  have h₂ : inflate*400520*(4*B)^2*(1/(θ*V)+1/(2*a θ*c θ)) ≤ val 321*scale := by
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
    (hx : z.G ≤ x) (hy : z.H-z.G/2 ≤ y) : Price z (1/graphCost x y) 0 246 := by
  have hh := sub_nonneg.mpr hc.front
  have h₀ := h.trans (graph_cost hc.degree hh)
  have h₁ := graph_mono hc.degree hh hx hy
  have h₂ : 0 < graphCost x y := by
    apply lt_of_lt_of_le _ h₁
    unfold graphCost
    have h₃ := val_pos (show 0 < 203952 by decide)
    have h₄ := val_nn 3719
    have h₅ := val_nn 321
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
def staticCoefficient := (4*131000^2+400520)/V^2
def DormantBill (P : Phase) (z : Entry) : Prop :=
  ∃ M : ℚ, 0 ≤ M ∧ z.N*scale ≤ (p+1)*z.R*z.G/c θ+M ∧
    M^4 * reciprocal (P.L₂*z.G)^3 ≤
      staticCoefficient * ((p+1)*z.G^2*z.R/a θ)^3
variable {P : Phase} {z : Entry} {g h x y : ℚ}
theorem dormant_linear (hg : 0 ≤ g) (hh : 0 ≤ h) :
    (p+1)*(4*A*h)*g/c θ ≤ val 546709*g*h*scale := by
  have h₀ : (p+1)*(4*A)/c θ ≤ val 546709*scale := by
    norm_num [p,A,c,θ,val,unit,Certificate.rat,scale]
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg hg hh)]
theorem dormant_quartic (g : ℚ) (hh : 0 ≤ h) :
    staticCoefficient * ((p+1)*g^2*(4*A*h)/a θ)^3 ≤
      (val 146867*scale)^4 * (g^2*h)^3 := by
  have h₀ : staticCoefficient * ((p+1)*(4*A)/a θ)^3 ≤ (val 146867*scale)^4 := by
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
  have hv₀ := val_nn 146867
  have hs := scale_pos
  have h₈ : M ≤ val 146867*v*scale := by
    by_contra! hlt
    have h₉ := pow_lt_pow_left₀ hlt (by positivity) (show 4 ≠ (0:ℕ) by decide)
    linarith only [h₆,mul_le_mul_of_nonneg_left h₇ (show 0 ≤ (val 146867*scale)^4 by positivity),
      mul_lt_mul_of_pos_right h₉ (pow_pos hu 3)]
  apply le_of_mul_le_mul_right _ hs
  unfold Entry.R at hN
  linarith only [hN,dormant_linear hc.degree h₀,h₈,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (val_nn 546709) hs.le)]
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
theorem Sheet.Reads.axis (h : C.Reads P x y j) (hf : Frame P E)
    (hc : C.Cartesian P E z.t) (ha : Active z r)
    (hxy : y ≤ x) (hy : 1 ≤ y) (hj : 0 ≤ j) (hn : j ≤ C.n)
    (he : f = fee θ x y) (h₆ : f ≤ 6) : C.Axis P r f := by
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
  have hn' : f*max 0 (d-23) ≤ C.n := by
    have h₁ : f/a θ+1 ≤ 23 := by
      norm_num [a,θ]
      linarith only [h₆]
    have h₂ : d ≤ width j f := min_le_right _ _
    unfold width at h₂
    have h₃ : d-23 ≤ j/f := by linarith only [h₁,h₂]
    rw [mul_max_of_nonneg _ _ hp.le,mul_zero]
    exact max_le C.degree ((mul_le_mul_of_nonneg_left h₃ hp.le).trans
      ((mul_div_cancel₀ j hp.ne').le.trans hn))
  refine ⟨d,lt_min hd hv,ht,hn',?_⟩
  rcases min_choice D (width j f) with h₁|h₁
  · change d = D at h₁
    rw [h₁]
    exact hc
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
    ∀ x ≥ z.G, Price z (P.properRate x) 0 246 := by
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
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ : Ideal R} {F : R} {d : ℕ} {P : Phase} {z : Entry} {Γ : Finset K}
variable {k u l v : ℚ}
def curveLoss (g : ℚ) : ℚ := 550000*(g/θ)^2
def curveRate (m : ℚ) : ℚ := 273000*m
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
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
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
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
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
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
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
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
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
end
