import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false
/- AsterSprigSolve71 -/
section
/-! Solve the scaled equation to arbitrary finite order at the full linear or quadratic rate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}


variable {P₃ : Form k}

theorem correct_three (hf : constantCoeff F=0) (hg : constantCoeff G=1)
    (hF : Slope g (-L) F) (hG : Slope g 0 G) (hH : Slope g L H) (hZ : Slope g (L+L) P₃) (n : ℕ) :
    ∃ Q : Form k,constantCoeff Q=0 ∧ Slope g (-L) Q ∧ Deep (n+1) (F+G*Q+H*Q^2+P₃*Q^3) := by
  induction n with
  | zero =>
    refine ⟨0,map_zero _,Slope.zero _ _,deep_one.mpr ?_⟩
    simp [hf]
  | succ n ih =>
    obtain ⟨Q,hq,hQ,h⟩ := ih
    let V := F+G*Q+H*Q^2+P₃*Q^3
    have hv : constantCoeff V=0 := h.cc (Nat.succ_pos _)
    have hVs : Slope g (-L) V := by
      refine (hF.quad hG hH hQ).add ?_
      rw [show P₃*Q^3=P₃*Q*Q*Q by ring]
      exact (((hZ.mul hQ).mul hQ).mul hQ).mono (by omega)
    refine ⟨Q-V,by rw [map_sub,hq,hv,sub_zero],hQ.sub hVs,?_⟩
    have hx : Deep 1 (1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)) := by
      rw [deep_one]
      simp [hq,hg,hv]
    have he : F+G*(Q-V)+H*(Q-V)^2+P₃*(Q-V)^3 =
        V*(1-G-2*H*Q+H*V-P₃*(3*Q^2-3*Q*V+V^2)) := by unfold V;ring
    rw [he]
    exact h.mul hx

theorem solve_three (hF : Slope g ((δ:ℤ)-γ) F) (hf : constantCoeff F=0)
    (hG : Slope g δ G) (hH : Slope g ((γ:ℤ)+δ) H)
    (hZ : Slope g ((γ:ℤ)+γ+δ) P₃) (hA : A=constantCoeff G) (n : ℕ) :
    ∃ Q : Form k,constantCoeff Q=0 ∧ Slope (g+2*δ) (-(γ:ℤ)) Q ∧
      Deep (n+1) (dial (A^2) F+dial (A^2) G*Q+dial (A^2) H*Q^2+dial (A^2) P₃*Q^3) := by
  have ha : A.natDegree≤δ := hA.symm ▸ origin_bound hG
  let L' : ℤ := γ+δ
  let U := shave A 2 2 F
  have hu : constantCoeff U=0 := (shave_origin ..).trans hf
  have hU : Slope (g+2*δ) (-L') U := by
    have hx := shave_rate ha hF (le_rfl : 2≤2) (Or.inr hf)
    apply hx.mono
    unfold L'
    push_cast
    linarith
  obtain ⟨V,hv,hV,hy⟩ := normalize_linear hG (show 1≤2 by decide)
  rw [←hA] at hy
  have hz := slope_nat.mpr (TiltBound.const ha (g+2*δ))
  have hZ' : Slope (g+2*δ) (L'+L') (cc A*dial (A^2) P₃) :=
    (hz.mul (dial_rate ha hZ 2)).mono (by unfold L';omega)
  obtain ⟨Q,hq,hQ,h⟩ := correct_three hu hv hU hV (dial_rate ha hH 2) hZ' n
  refine ⟨cc A*Q,by rw [map_mul,hq,mul_zero],(hz.mul hQ).mono (by unfold L';omega),?_⟩
  rw [shave_eq A (le_rfl : 2≤2) (Or.inr hf),hy]
  convert h.left (cc (A^2)) using 1
  unfold U
  rw [map_pow]
  ring

theorem Slope.triple (h : Slope g L F) : Slope g L (3*F) := by
  rw [show (3:Form k)*F = F+F+F by ring]
  exact (h.add h).add h
theorem top_three (hF : pderiv 3 F=0)
    (v : Coord → Form k) (Q : Form k) (hf : aeval (raise v Q) F=aeval v F)
    (hi : i≤3) :
    6*aeval (raise v Q) (F*xx 3^i)=6*aeval v (F*xx 3^i)+
      (6*aeval v (pderiv 3 (F*xx 3^i)))*Q+
      3*aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2+
      aeval v (pderiv 3 (pderiv 3 (pderiv 3 (F*xx 3^i))))*Q^3 := by
  simp [raise] at hf
  interval_cases i <;> simp [show xx 3^3=xx 3^2*xx 3 by ring,sq,hF,raise,hf] <;> ring

theorem mono_three (x : Shape) (P : Polynomial k) (v : Coord → Form k) (Q : Form k)
    (hi : x 3≤3) :
    6*aeval (raise v Q) (monomial x P)=6*aeval v (monomial x P)+
      (6*aeval v (pderiv 3 (monomial x P)))*Q+
      3*aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2+
      aeval v (pderiv 3 (pderiv 3 (pderiv 3 (monomial x P))))*Q^3 := by
  rw [mono_eq]
  exact top_three (bottom_der x P) v Q (bottom_fix x P v Q) hi

theorem cubic (hh : Raw.index H ≤ 10) (v : Coord → Form k) (Q : Form k) :
    6*aeval (raise v Q) H=6*aeval v H+
      (6*aeval v (pderiv 3 H))*Q+
      3*aeval v (pderiv 3 (pderiv 3 H))*Q^2+
      aeval v (pderiv 3 (pderiv 3 (pderiv 3 H)))*Q^3 := by
  rw [H.as_sum]
  simp only [map_sum,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun x hx => mono_three x _ v Q ?_
  have h₀ : ord x ≤ 10 := (Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
  rw [ord_eq] at h₀
  omega

theorem cleared_three (hh : Raw.index H ≤ 10)
    {Z₀ : Polynomial k}
    (hf : cc B*F=2*aeval (perturb P Z₀) H)
    (hg : cc B*G=2*(cc W*aeval (perturb P Z₀) (pderiv 3 H)))
    (hr : cc B*R=cc (W^2)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H)))
    (hz : cc B*P₃=cc (W^3)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))))
    (A : Polynomial k) (Q : Form k) :
    6*aeval (corrected P Z₀ A W Q) H =
      cc B*(dial A (3*F)+dial A (3*G)*Q+dial A (3*R)*Q^2+dial A P₃*Q^3) := by
  have h₁ := congrArg (dial A) hf
  have h₂ := congrArg (dial A) hg
  have h₃ := congrArg (dial A) hr
  have h₄ := congrArg (dial A) hz
  simp only [map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃ h₄
  rw [corrected,cubic hh]
  simp only [motion_eval,map_mul,map_ofNat]
  linear_combination -3*h₁ - 3*Q*h₂ - 3*Q^2*h₃ - Q^3*h₄

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem third : ∃ P₃ : Form k,cc (bundle pin J μ)*P₃=
    cc ((locator pin J)^3)*aeval (perturb P Z₀) (pderiv 3 (pderiv 3 (pderiv 3 H))) ∧
    Slope g ((γ:ℤ)+γ+δ) P₃ := by
  have hp (i : ι) : lineX (pin i)^(μ i-3) ∣ tube (pin i) (msg i) (pderiv 3 (pderiv 3 (pderiv 3 H))) := by
    have hx := partial_drop (partial_drop (partial_drop (ctx.contact i).divides))
    rw [Nat.sub_sub,Nat.sub_sub] at hx
    exact hx
  obtain ⟨P₃,hz,hZ,_⟩ := ctx.cut hp (fun hh => by
    have h₁ := partial_height 3 hh d
    have h₂ := second_cost (F:=H) (fun he => hh (by rw [he,map_zero])) d
    omega)
  exact ⟨P₃,hz,hZ.mono (by push_cast;omega)⟩

theorem lift_three (hh : Raw.index H ≤ 10) (n : ℕ) :
    ∃ A Q,Lift P Z₀ (locator pin J) H γ g (2*δ) n A Q := by
  obtain ⟨F,hf,hF,hf₀⟩ := ctx.low
  obtain ⟨G,hg,hG,hg₀⟩ := ctx.middle
  obtain ⟨R,hr,hR,_⟩ := ctx.high
  obtain ⟨P₃,hz,hZ⟩ := ctx.third
  obtain ⟨Q,hq,hQ,h⟩ := solve_three hF.triple (by rw [map_mul,hf₀,mul_zero]) hG.triple hR.triple hZ rfl n
  have h₃ : (3:Polynomial k)≠0 :=
    (isUnit_of_dvd_unit (show (3:Polynomial k) ∣ 6 from ⟨2,by norm_num⟩)
       (six_unit (RingHom.id (Polynomial k)))).ne_zero
  have hn : constantCoeff (3*G) ≠ 0 := by rw [map_mul,map_ofNat];exact mul_ne_zero h₃ hg₀
  refine ⟨constantCoeff (3*G)^2,Q,pow_ne_zero _ hn,?_,hq,hQ,?_⟩
  · rw [Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_left _ (origin_bound hG.triple)
  obtain ⟨u,hu⟩ := (six_unit (cc)).exists_left_inv
  have hv := h.left (cc (bundle pin J μ))
  rw [←cleared_three hh hf hg hr hz] at hv
  have hx := hv.left u
  rwa [←mul_assoc,hu,one_mul] at hx

end Hit
end Aster71.Sprig
end
end
/- AsterSprigAt71 -/
section
/-! Weighted contact in the label chart and the jet chart at a regular sample. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {U V : Polynomial Φ} {y₀ : Coord → E} {ζ : Φ}

namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem here_three (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H ≤ 10)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ layer (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
    (hb : b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : 2*j≤e) :
    Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)) := by
  obtain ⟨A,Q,hl⟩ := ctx.lift_three hh j
  refine hl.local_order hz ctx.regular hφ (deep_iff.mpr fun x hx => ?_)
  have hu := Nat.le_of_lt_succ hx
  exact ctx.cancel hl hd hz' hs hc hr hp hb hu
    ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
    ((Nat.mul_le_mul_left 2 hu).trans h₂)

theorem triangle_three (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H ≤ 10)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hb : b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : 2*j≤e) :
    towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b r ≤
      touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  rw [SetLike.mem_coe,touch_iff,label_coeff,germ_iff]
  exact ctx.here_three hz hφ hh hd hz' hs hc hr hT hb h₁ h₂

end Hit
end Aster71.Sprig
end
end
