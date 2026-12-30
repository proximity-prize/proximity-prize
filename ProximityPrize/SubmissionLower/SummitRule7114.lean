import ProximityPrize.SubmissionLower.RibbonTiny
set_option Elab.async false
set_option linter.all false
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Rule
def p4200 : Rule := ⟨4,2,0,150544,183,41,135,410,0,334175,⟨4737340000,3697360000,0⟩,⟨4455060000,3706400000,0⟩⟩
theorem p4200_ok : p4200.Checked 3500000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4201 : Rule := ⟨4,2,0,150544,183,41,135,410,334176,786434,⟨8483780000,1824140000,0⟩,⟨8210660000,1828600000,0⟩⟩
theorem p4201_ok : p4201.Checked 3500000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4210 : Rule := ⟨4,2,1,150544,183,41,135,410,0,338402,⟨6626920000,3664640000,0⟩,⟨6349260000,3673600000,0⟩⟩
theorem p4210_ok : p4210.Checked 3500000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4211 : Rule := ⟨4,2,1,150544,183,41,135,410,338403,655361,⟨8451060000,1840500000,1824140000⟩,⟨8177860000,1845000000,1828600000⟩⟩
theorem p4211_ok : p4211.Checked 3500000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4220 : Rule := ⟨4,2,2,150544,183,41,135,410,0,338768,⟨8500140000,3631920000,0⟩,⟨8227060000,3640800000,0⟩⟩
theorem p4220_ok : p4220.Checked 3500000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def p4221 : Rule := ⟨4,2,2,150544,183,41,135,410,338769,524288,⟨12115700000,16360000,1807780000⟩,⟨11851460000,16400000,1812200000⟩⟩
theorem p4221_ok : p4221.Checked 3500000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
theorem choose42 (ha : a+2 ≤ 4) (hx : x ≤ limit 4 2 a) :
    ∃ R : Rule, R.Checked 3500000 ∧ R.d = 4 ∧ R.y = 2 ∧ R.a = a ∧ R.cap = 150544 ∧ R.lo ≤ x ∧ x ≤ R.hi := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
  · by_cases h : x ≤ 334175
    · exact ⟨_,Rule.p4200_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
    exact ⟨_,Rule.p4201_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge h,hx⟩
  · by_cases h : x ≤ 338402
    · exact ⟨_,Rule.p4210_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
    exact ⟨_,Rule.p4211_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge h,hx⟩
  · by_cases h : x ≤ 338768
    · exact ⟨_,Rule.p4220_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,h⟩
    exact ⟨_,Rule.p4221_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge h,hx⟩
end Tiny
end Pressure
end Quartz72
end
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}

theorem pair42 (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = 4)
    (hv : degreeOf 1 P = 2) (he : degreeOf 3 P + 4 ≤ E) (hE : 2000000 ≤ E)
    (hz : Solves f Γ P) : Γ.card ≤ 3500000*E := by
  by_cases hs : Γ.card ≤ 10*E+30
  · omega
  obtain ⟨q,hq,hh⟩ := exact_profile A hi hu.le (by omega)
  rw [hv] at hq
  rcases le_total 150544 (∑ i, rho 4 2 (q i)) with hr|hr
  · let D i := rho 4 2 (q i)
    let T : ∀ i, Chip f Γ (A i) E (D i) := fun i =>
      Classical.choice (make_chip hi hu.le hv (by decide) he hz (hh.vanish i))
    have hD (i : I) : D i ≤ 2 := by unfold D rho; have := hq i; omega
    exact (pure_109 T hg hD hE hr).trans (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨a,ha,hk⟩ := total_cost hg hh hi.ne_zero hv (Nat.le_of_add_right_le he) (not_le.mp hs)
  rw [hu] at ha
  obtain ⟨x,hx,hd,hc⟩ := cost_level ha hq hk hu
  obtain ⟨R,hR,hd',hy',ha',hc',hlo,hhi⟩ := choose42 ha hx
  refine hR.apply hg hi (hu.trans hd'.symm) (hv.trans hy'.symm)
    (by omega) hh hz ?_ ?_ ?_ hlo hhi ?_ (Nat.le_of_add_right_le he) hE
  · rw [hd',hy']; exact hq
  · rw [hd',hy',hc']; exact hr
  · rw [ha',hy',hd']; exact hc
  · rw [hd']; exact hd

theorem pair_count (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = 2) (hu : jdeg P ≤ 4) :
    Γ.card ≤ 3500000*weight P+826400000000000 := by
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show 0 < degreeOf 1 P by omega)
  have hR := right_ne_zero_of_mul hn
  have hm := degree1 Q
  have hk := degree1 R
  rw [degreeOf_mul_eq hi.ne_zero hR] at hv
  rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
  obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
  rw [weight_mul hi.ne_zero hR,mul_add]
  by_cases hz : degreeOf 1 Q = 2
  · have hc : Δ.card ≤ 3500000 * weight Q := by
      by_cases h : jdeg Q = 4
      · exact pair42 (hg.mono hΔ).grid hi h hz (by unfold weight;omega) (by unfold weight;omega) h₁
      exact strong (hg.mono hΔ) hi h₁ (by unfold Small;omega) (by decide) (by omega) (by omega)
    have hd := scalar (hg.mono hΩ) hR h₂ (by omega) (by omega) (show 14356 ≤ 3500000 by decide)
    omega
  have hc := near_pair (hg.mono hΔ) hi.ne_zero h₁ (by omega) (by omega)
  have hd := near_pair (hg.mono hΩ) hR h₂ (by omega) (by omega)
  split at hc <;> split at hd <;> omega
end Tiny
end Pressure
end Quartz72
end

noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Sheet
variable {P Q : Panel} {H : Law} {J : Switch}
variable {r : I → K} {g F f : Decoders} {t Γ Δ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E z d y n b e : ℕ}
theorem convert42 (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hx : jetDegree H = 4) (hy : degreeOf 1 H = 2)
    (ha : degreeOf 2 H ≤ 11000) (hc : Counts g Γ H) :
    ∃ Q : Panel, Q ≠ 0 ∧ Solves (raw f) Γ Q ∧ degreeOf 1 Q = degreeOf 1 H ∧
      jdeg Q ≤ jetDegree H ∧ degreeOf 3 Q ≤ seedDegree H+10 := by
  have hm : degreeOf 2 H < p := ha.trans_lt (by decide)
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hi.ne_zero) h₀.symm
  have hv := Line.lifted_slope hb h₀ hm hi.ne_zero h₂
  have hu := h₁.trans (pack_jdeg H)
  have hx : jdeg P+degreeOf 1 P ≤ 10 := by omega
  have hr := ht.toBase.revBase
  let Q := J.rev.map2.lift 10 P
  have he : degreeOf 3 Q ≤ degreeOf 3 P+10 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,hr.lift_ne hp hx,?_,(exact_slope hr hp hx).trans hv,
    (hr.base_linear.jet _ _).trans hu,
    he.trans (Nat.add_le_add_right (h₃.trans (pack_degree3 H)) _)⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  apply (hr.fit_spec hh).zero hx
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem price42 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hx : jetDegree H = 4) (hy : degreeOf 1 H = 2)
    (ha : degreeOf 2 H ≤ 11000) (he : degreeOf 3 H ≤ 9)
    (hc : Counts g Γ H) : Γ.card ≤ 68000000000000000 := by
  obtain ⟨f,ho⟩ := output_exists h
  obtain ⟨Q,hq,hf,hv,hu,hd⟩ := convert42 (bank_transfer h ho) hΓ hi hx hy ha hc
  have hg := (field_data ho h).mono hΓ
  have hw := pair_count hg hq hf (hv.trans hy) (hu.trans hx.le)
  unfold seedDegree Soft.Twist.p at hd
  unfold weight at hw
  omega
end Tiny
end Pressure
end Quartz72
end
end
