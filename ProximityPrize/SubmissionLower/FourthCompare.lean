import ProximityPrize.SubmissionLower.FourthMotion
import ProximityPrize.SubmissionLower.Slateord7_19
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
  {φ : MvPolynomial Coord E →+* F} {M N : Motion E Coord}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {s v l n y : ℕ} {a : ℚ} {P Q : Ideal (MvPolynomial Coord E)}

def Normal (d : Derivation ℤ E E) (M : Motion E Coord) :=
  M.differential d M.D = M.D * M.R

open Contact.JointSeed.Fourth in
theorem Contact.JointSeed.Fourth.engine_rate (d : Derivation ℤ E E)
    (U V : MvPolynomial Coord E) : Normal d (engine d U V) := by
  have he (P : MvPolynomial Coord E) :
      (engine d U V).differential d P = V * dr d V (dir U V) P := by
    unfold Motion.differential
    rw [dr_apply,dr_apply]
    simp only [engine,mul_add,mul_sum,mul_assoc]
  unfold Normal
  rw [he]
  simp only [engine,Derivation.leibniz,smul_eq_mul]
  ring

theorem Orbit.flow_eq (h : Orbit φ M d δ) (g : Orbit φ N d δ) (hv : M.value = N.value)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) :
    unwind φ M.D (M.flow d) n = unwind φ N.D (N.flow d) n := by
  ext i
  by_cases hi : i < n
  · have hm := Horizontal.recurrence.mp (h.horizontal hc)
    have hn := Horizontal.recurrence.mp (g.horizontal hc)
    induction i with
    | zero =>
      rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_eq_eval_zero]
      rw [unwind_value _ _ _ hi,unwind_value _ _ _ hi,Motion.flow,Motion.flow,hv]
    | succ i ih =>
      have hh : (i+1:F) ≠ 0 := by
        simpa using (map_ne_zero_iff (φ.comp MvPolynomial.C) (RingHom.injective _)).mpr (hc i hi)
      apply mul_left_cancel₀ hh
      rw [← hm i (by omega),← hn i (by omega),ih (by omega)]
  simp only [unwind,Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]

open Polynomial in
theorem Orbit.check_iff (h : Orbit φ M d δ) (g : Orbit φ N d δ) (hv : M.value = N.value)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) (b : f.Basis) (ι : K →+* E) (u : E)
    (hy : b.d ≤ y) (hn : 2*y ≤ n) :
    φ (M.check d b ι u n y) = 0 ↔ φ (N.check d b ι u n y) = 0 := by
  have hh (L₁ : Motion E Coord) (hz : Orbit φ L₁ d δ) :
      Presents φ L₁.D (b.sourceL ι u L₁.D (L₁.flow d) n) (b.sourceR ι u L₁.D (L₁.flow d) n)
        ((translate ι u b.P).map (baseMap φ) -
          (translate ι u b.Q).map (baseMap φ) * unwind φ L₁.D (L₁.flow d) n)
        ((translate ι u b.R).map (baseMap φ) -
          (translate ι u b.S).map (baseMap φ) * unwind φ L₁.D (L₁.flow d) n) n :=
    ⟨hz.denom,defect_eval (fun _ => rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _,
      defect_eval (fun _ => rfl) (unwind_coeff hz.denom (L₁.flow d)) _ _⟩
  have he : y+b.d+(y-b.d) ≤ n := by omega
  unfold Motion.check
  rw [(hh M h).square_zero he,(hh N g).square_zero he,h.flow_eq g hv hc]

def Parallel (d : Derivation ℤ E E) (P : Ideal (MvPolynomial Coord E)) (M N : Motion E Coord) :=
  ∀ A, N.D * M.differential d A - M.D * N.differential d A ∈ P

theorem Parallel.tangent (h : Parallel d P M N) (hp : Q.IsPrime) (hle : P ≤ Q)
    (hm : M.D ∉ Q) (ht : Tangent (M.differential d) Q) : Tangent (N.differential d) Q := by
  intro A hA
  have hh : M.D * N.differential d A ∈ Q := by
    have := Q.sub_mem (Q.mul_mem_left N.D (ht A hA)) (hle (h A))
    simpa only [sub_sub_cancel] using this
  exact (hp.mem_or_mem hh).resolve_left hm

theorem Parallel.check (h : Parallel d P M N) (hp : Q.IsPrime) (hle : P ≤ Q)
    (hm : M.D ∉ Q) (hn : N.D ∉ Q) (ht : Tangent (M.differential d) Q)
    (hM : Normal d M) (hN : Normal d N) (hv : M.value = N.value)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) (b : f.Basis) (ι : K →+* E) (u : E)
    (hy : b.d ≤ y) (hlen : 2*y ≤ n) :
    M.check d b ι u n y ∈ Q ↔ N.check d b ι u n y ∈ Q := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point Q hp
  have hm' : φ M.D ≠ 0 := hm
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh ht hm' (by rw [show M.differential d M.D = M.D * M.R from hM,map_mul])
  have he (A : MvPolynomial Coord E) : φ (N.differential d A) = φ N.D * δ (φ A) := by
    have h₀ := RingHom.mem_ker.mp (hle (h A))
    rw [map_sub,map_mul,map_mul,hδ.coeff,sub_eq_zero,mul_left_comm] at h₀
    exact mul_left_cancel₀ hm' h₀.symm
  have hn' : φ N.D ≠ 0 := hn
  have hg : Orbit φ N d δ := by
    refine ⟨he,hn',mul_left_cancel₀ hn' ?_⟩
    rw [← he, show N.differential d N.D = N.D * N.R from hN, map_mul]
  exact hδ.check_iff hg hv hc b ι u hy hlen

theorem Heavy.parallel (h : Heavy B P T j s v l a 49000) (hs : Speeds B l s v)
    (hu : s ≤ 456) (hM : M.Small B.S s) (hN : N.Small B.S 456)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (hn : ∀ z ∈ T, N.Regular d (j z)) :
    Parallel d P M N := by
  rw [hs.first] at hM hN
  have hh (i : Coord) : N.D * M.v i - M.D * N.v i ∈ P := by
    refine h.contains (hs.ordinary_charge _) (t:=1) (by decide) ?_ ?_
    · have h₀ := total_of_cap (hN.denom.mul (hM.velocity i))
      have h₁ := total_of_cap (hM.denom.mul (hN.velocity i))
      have h₂ := (totalDegree_sub ..).trans (max_le_max h₀ h₁)
      omega
    intro z hz
    rw [thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
      mul_left_comm,sub_self]
  intro A
  unfold Motion.differential
  rw [dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
    add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  rw [← mul_assoc,← mul_assoc,← sub_mul]
  exact Ideal.mul_mem_right _ _ (hh i)

end Aster71
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {n p : ℕ}
  {P : Ideal (MvPolynomial Coord E)} {H F Q : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {B : Box Coord} {s v l r : ℕ} {c : ℚ} {J : Type}
  {T : Finset J} {u : J → Coord → E}
theorem Heavy.fast_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T u s v l c r) (hs : Speeds B l s v) (hc : Controlled B D T u s v)
    (hp : 17000 < p) (hr : 49000 ≤ r)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 229)
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7652 ∧ ∀ z ∈ T, eval (u z) F = 0) :
    Tangent D P := by
  have ht := h.impose hs hc (F:=H) (n:=17000)
    (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz H hH) (by omega)
  obtain ⟨Q,hq,hq',hd,hq₁,hq₂⟩ := regular_factor h.prime hH hH' ht
  have h₀ : H ≠ 0 := by rintro rfl; exact hH' (by simp)
  have hb' := (totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
  by_cases he : affineDegree P ≤ 106
  · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
    intro F hf hf'
    have hl : F.totalDegree ≤ 106 := by exact_mod_cast hf'.trans he
    exact h.impose hs hc (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz F hf) (by omega)
  obtain ⟨F,hf,hf',hfv⟩ := haux Q hq hq' hd hq₁
  have t := h.impose hs hc hfv (n:=17000) (by omega)
  apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
  have h₁ : (Q.totalDegree:ℚ) ≤ 229 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 7652 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]

end Aster71
end

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {M : Motion E Coord} {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}

theorem Heavy.fast_implies_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 17000 < p)
    (hr : 49000 ≤ m)
    {M : Motion E Coord} (hQ : Law Q 3 b w)
    (h₁ : M.Small B.S s) (h₂ : M.Small B.T v) (hx : ∀ z ∈ T, M.Regular d (j z))
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 229)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 229)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧
      ∀ z ∈ T, eval (j z) F = 0) :
    Tangent (M.differential d) P := by
  refine h.fast_tangent hs (Motion.controlled h₁ h₂ hx) hp hr hH hH'
    (hQ.ordinary.trans bmax) ?_
  intro F _ hF _ _
  by_cases hd : F ∣ R
  · obtain ⟨L,hL,hL',hs⟩ := haux
    have hd' : R ∣ F := (hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
    exact ⟨L,fun he => hL (Ideal.mem_span_singleton.mpr (hd'.trans
      (Ideal.mem_span_singleton.mp he))),hL',hs⟩
  exact ⟨R,fun he => hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
    fun z hz => by rw [←aeval_eq_eval];exact h.sites z hz R hR⟩

end Aster71
end

