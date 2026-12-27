import ProximityPrize.SubmissionLower.SurfaceTrace
set_option linter.all false
set_option Elab.async false

-- The point-product argument follows Dew71.curve_section_bound.
/- AtlasDewExpand71 -/
section SurfaceSectionProof
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open Module Submodule
open scoped Classical Pointwise
variable {E L : Type} [Field E] [CommRing L] [IsDomain L] [Algebra E L]
variable {A B D : Submodule E L} {f : L →ₐ[E] E}
theorem stable_constants (f : L →ₐ[E] E) [Module.Finite E A] [Module.Finite E B]
    (ha : 1 ∈ A) (h : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ A) :
    finrank E B ≤ 1 := by
  have hg : Function.Injective (f.toLinearMap.domRestrict B) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,hx⟩ hx₀
    change f x = 0 at hx₀
    apply Subtype.ext
    change x = 0
    by_contra hn
    let g := LinearMap.mulLeft E x
    have hi : Function.Injective g := fun _ _ he => mul_left_cancel₀ hn he
    have hl : A.map g ≤ A := by
      rintro _ ⟨z,hz,rfl⟩
      change x*z ∈ A
      rw [mul_comm];exact h z hz x hx
    have he := Submodule.eq_of_le_of_finrank_le hl
      (Submodule.equivMapOfInjective g hi A).finrank_eq.le
    obtain ⟨u,_,hu⟩ := show (1:L) ∈ A.map g from he.symm ▸ ha
    change x*u = 1 at hu
    have hh := congrArg f hu
    rw [map_mul,hx₀,zero_mul,map_one] at hh
    exact zero_ne_one hh
  simpa using LinearMap.finrank_le_finrank_of_injective hg
theorem rank_exchange (z : L) (hz : z ≠ 0) [Module.Finite E A] [Module.Finite E B] :
    finrank E ↥(A ⊔ B.map (LinearMap.mulLeft E z)) +
        finrank E ↥(B ⊓ A.comap (LinearMap.mulLeft E z)) = finrank E A + finrank E B := by
  let g := LinearMap.mulLeft E z
  have hi : Function.Injective g := fun _ _ he => mul_left_cancel₀ hz he
  have he : (B ⊓ A.comap g).map g = A ⊓ B.map g := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
      exact ⟨hy',_,hy,rfl⟩
    rintro ⟨hx,y,hy,rfl⟩
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  rw [(Submodule.equivMapOfInjective g hi (B ⊓ A.comap g)).finrank_eq,he,
    Submodule.finrank_sup_add_finrank_inf_eq,(Submodule.equivMapOfInjective g hi B).finrank_eq]
end Aster71.Trace
end
end SurfaceSectionProof

/- AtlasDewKemperman71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open Module Submodule
open scoped Classical Pointwise
variable {E L : Type} [Field E] [CommRing L] [IsDomain L] [Algebra E L]
variable {A B D : Submodule E L} {f : L →ₐ[E] E}
theorem point_product (f : L →ₐ[E] E) [Module.Finite E D]
    [Module.Finite E A] [Module.Finite E B] (ha : (1:L) ∈ A) (hb : (1:L) ∈ B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ D) :
    finrank E A + finrank E B ≤ finrank E D + 1 := by
  generalize hn : finrank E B = n
  induction n using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    have ht : A ≤ D := fun x hx => by simpa only [mul_one] using h x hx 1 hb
    by_cases he : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ A
    · rw [←hn]
      exact Nat.add_le_add (Submodule.finrank_mono ht) (stable_constants f ha he)
    push Not at he
    obtain ⟨z,hz,b,hb',hzb⟩ := he
    have hz' : z ≠ 0 := by rintro rfl; simp at hzb
    let g := LinearMap.mulLeft E z
    let U := A ⊔ B.map g
    let V := B ⊓ A.comap g
    have hv : V ≤ B := inf_le_left
    have hs : finrank E V < n := by
      rw [←hn]
      by_contra! hh
      have hx : b ∈ V := (Submodule.eq_of_le_of_finrank_le hv hh).symm ▸ hb'
      exact hzb hx.2
    have hw : (1:L) ∈ U := (show A ≤ U from le_sup_left) ha
    have hw' : (1:L) ∈ V := ⟨hb,by change z*1 ∈ A;simpa using hz⟩
    have hh (x) (hx : x ∈ U) (y) (hy : y ∈ V) : x*y ∈ D := by
      obtain ⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
      change (p+z*q)*y ∈ D
      rw [add_mul,mul_right_comm z q y]
      exact D.add_mem (h p hp y hy.1) (h (z*y) hy.2 q hq)
    have h₁ := ih _ hs hw hw' hh rfl
    have h₂ : finrank E U + finrank E V = finrank E A + finrank E B := rank_exchange z hz'
    omega
open MvPolynomial Koala73.Geometry Filter
variable {σ : Type} [Finite σ] {P : Ideal (MvPolynomial σ E)} {x : σ → E}
theorem curve_section (hp : P.IsPrime) (hx : x ∈ zeroLocus E P) (n m : ℕ) :
    affineHilbertFunction P n + affineHilbertFunction P m ≤ affineHilbertFunction P (n+m)+1 := by
  let f := Ideal.Quotient.liftₐ P (aeval x) (fun _ h => hx _ h)
  have hu (q : ℕ) : (1 : MvPolynomial σ E ⧸ P) ∈ quotientDegreeLE P q :=
    mem_quotientDegreeLE.mpr ⟨1,by simp,map_one _⟩
  change finrank E (quotientDegreeLE P n) + finrank E (quotientDegreeLE P m) ≤
    finrank E (quotientDegreeLE P (n+m)) + 1
  apply point_product f (hu n) (hu m)
  intro a ha b hb
  obtain ⟨a,ha',rfl⟩ := mem_quotientDegreeLE.mp ha
  obtain ⟨b,hb',rfl⟩ := mem_quotientDegreeLE.mp hb
  rw [←map_mul]
  exact mk_mem_quotientDegreeLE ((totalDegree_mul ..).trans (Nat.add_le_add ha' hb'))
theorem curve_section_bound (hp : P.IsPrime) (hd : dim P = 1) (hx : x ∈ zeroLocus E P) (n : ℕ) :
    (affineHilbertFunction P n:ℚ) ≤ n*(affineHilbertPolynomial P).leadingCoeff+1 := by
  obtain ⟨q,hq⟩ := eventually_atTop.mp (eventually_eval_affineHilbertPolynomial P)
  have h : (affineHilbertFunction P n:ℚ) + affineHilbertFunction P q ≤
      affineHilbertFunction P (n+q)+1 := by exact_mod_cast curve_section hp hx n q
  have hd' : (affineHilbertPolynomial P).natDegree = 1 := hd
  have he (m : ℕ) (hm : q ≤ m) :
      (affineHilbertFunction P m:ℚ) =
        (affineHilbertPolynomial P).leadingCoeff*m+(affineHilbertPolynomial P).coeff 0 := by
    rw [←hq m hm,Polynomial.leadingCoeff,hd']
    conv_lhs => rhs; rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd'.le]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  rw [he q le_rfl,he (n+q) (by omega),Nat.cast_add] at h
  linarith only [h]
end Aster71.Trace
end
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

open Module
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial (Fin 3) E)}
  {n m c : ℕ} {x : Fin 3 → E} {R : MvPolynomial (Fin 3) E}
theorem shrink_section (h : I ≤ P)
    (hc : affineHilbertFunction P n < affineHilbertFunction I n) :
    ∃ g : MvPolynomial (Fin 3) E, g ∈ P ∧ g ∉ I ∧ g.totalDegree ≤ n := by
  let f := ((Ideal.Quotient.factorₐ E h).toLinearMap.domRestrict
    (quotientDegreeLE I n)).codRestrict (quotientDegreeLE P n) (fun x => by
      obtain ⟨p,hp,hpx⟩ := mem_quotientDegreeLE.mp x.property
      rw [LinearMap.domRestrict_apply,←hpx]
      exact mk_mem_quotientDegreeLE hp)
  have hn : ¬ Function.Injective f :=
    fun hi => (not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨x,hx⟩,he,hn⟩ := hn
  obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp hx
  refine ⟨g,Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he),?_,hg⟩
  exact fun hm => hn (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
theorem choose3 (m : ℕ) :
    (((m+3).choose 3 : ℕ) : ℚ) = ((m:ℚ)+1)*(m+2)*(m+3)/6 := by
  have h := congrArg (fun n : ℕ => (n:ℚ)) (Nat.descFactorial_eq_factorial_mul_choose (m+3) 3)
  norm_num [Nat.descFactorial,Nat.factorial] at h
  linarith only [h]
theorem section_full (_hr : R ≠ 0) (hb : n < R.totalDegree) :
    (n+3).choose 3 ≤ affineHilbertFunction (Ideal.span {R}) n := by
  have he := affineHilbertFunction_bot (σ:=Fin 3) (k:=E) n
  rw [Nat.card_fin] at he
  rw [←he]
  by_contra! hc
  let f := ((Ideal.Quotient.factorₐ E (show ⊥ ≤ Ideal.span {R} from bot_le)).toLinearMap.domRestrict
    (quotientDegreeLE ⊥ n)).codRestrict (quotientDegreeLE (Ideal.span {R}) n) (fun x => by
      obtain ⟨p,hp,hpx⟩ := mem_quotientDegreeLE.mp x.property
      rw [LinearMap.domRestrict_apply,←hpx]
      exact mk_mem_quotientDegreeLE hp)
  have hn : ¬ Function.Injective f :=
    fun hi => (not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨x,hx⟩,he',hn⟩ := hn
  obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp hx
  have hg₀ : g ≠ 0 := by rintro rfl; apply hn;exact Subtype.ext (map_zero _)
  have hgr : g ∈ Ideal.span {R} := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he')
  exact hb.not_ge ((totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp hgr) hg₀).trans hg)

theorem section_deep (hr : R ≠ 0) (hc : (c:ℚ) ≤ R.totalDegree) (hc' : c ≤ n/20) :
    19*c*(n:ℚ)^2/40 ≤ (affineHilbertFunction (Ideal.span {R}) n:ℚ) := by
  have h₁ : (20:ℚ)*c ≤ n := by exact_mod_cast (show 20*c ≤ n by omega)
  have h₀ := Nat.cast_nonneg (α:=ℚ) c
  by_cases hh : n < R.totalDegree
  · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
    rw [choose3]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ), Nat.cast_nonneg (α:=ℚ) n, pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
  rw [affineHilbertFunction_span_singleton hr (by omega : R.totalDegree ≤ n),
    Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega : R.totalDegree ≤ n)]
  have h₂ : (R.totalDegree:ℚ) ≤ n := by exact_mod_cast le_of_not_gt hh
  have he : ((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
      ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3) := by
    gcongr <;> first | apply mul_nonneg <;> linarith | linarith
  have ha : 0 ≤ (n:ℚ)-20*c := by linarith
  have hn := Nat.cast_nonneg (α:=ℚ) n
  linarith only [he, mul_nonneg (mul_nonneg h₀ hn) ha, mul_nonneg h₀ ha,
    sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]

theorem section_min (hr : R ≠ 0) (hc : (c:ℚ) ≤ R.totalDegree) (hc' : c ≤ n/4) :
    c*(n:ℚ)^2/3 ≤ (affineHilbertFunction (Ideal.span {R}) n:ℚ) := by
  have h₁ : (4:ℚ)*c ≤ n := by exact_mod_cast (show 4*c ≤ n by omega)
  have h₀ := Nat.cast_nonneg (α:=ℚ) c
  by_cases hh : n < R.totalDegree
  · refine le_trans ?_ (Nat.cast_le.mpr (section_full hr hh))
    rw [choose3]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n:ℚ)),sq_nonneg (n:ℚ), Nat.cast_nonneg (α:=ℚ) n, pow_nonneg (Nat.cast_nonneg (α:=ℚ) n) 3]
  rw [affineHilbertFunction_span_singleton hr (by omega : R.totalDegree ≤ n),
    Nat.card_fin,choose3,choose3,Nat.cast_sub (by omega : R.totalDegree ≤ n)]
  have h₂ : (R.totalDegree:ℚ) ≤ n := by exact_mod_cast le_of_not_gt hh
  have he : ((n:ℚ)-R.totalDegree+1)*(n-R.totalDegree+2)*(n-R.totalDegree+3)
      ≤ ((n:ℚ)-c+1)*(n-c+2)*(n-c+3) := by
    gcongr <;> first | apply mul_nonneg <;> linarith | linarith
  have ha : 0 ≤ (n:ℚ)-4*c := by linarith
  linarith only [he, mul_nonneg h₀ (sq_nonneg ((n:ℚ)-4*c)),
    mul_nonneg (sq_nonneg (c:ℚ)) ha,mul_nonneg h₀ ha,
    sq_nonneg (c:ℚ),pow_nonneg h₀ 3,h₀]
end Aster71.Trace
end
