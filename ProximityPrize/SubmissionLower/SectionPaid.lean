import ProximityPrize.SubmissionLower.LegacyPart181
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Atlas71.Multi
open MvPolynomial
variable {σ K τ F : Type} [Field K] [Field F] [Algebra K F]
variable {V W : Submodule K (MvPolynomial σ K)} {g : MvPolynomial σ K}
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F} {x : MvPolynomial τ F}

/-- Multiplication by π g carries the enlarged restricted system back into
the enlarged original system. Consequently one can also remove x. -/
theorem section_discount_le (hsub : V ≤ discount W g) :
    discount (enlarge (liftSystem F π V)) x ≤
      discount (enlarge (liftSystem F π W)) (π g*x) := by
  have hl : liftSystem F π V ≤ discount (liftSystem F π W) (π g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    change π g * π u ∈ liftSystem F π W
    rw [←_root_.map_mul]
    exact change_mem F π (show g*u ∈ W from hsub hu)
  have hwide : enlarge (liftSystem F π V) ≤ discount (enlarge (liftSystem F π W)) (π g) := by
    apply enlarge_le
    intro u hu e he
    change π g * (u * monomial e 1) ∈ enlarge (liftSystem F π W)
    rw [←mul_assoc]
    exact enlarged (show π g * u ∈ liftSystem F π W from hl hu) he
  intro z hz
  change π g*x*z ∈ enlarge (liftSystem F π W)
  rw [mul_assoc]
  exact hwide (show x*z ∈ enlarge (liftSystem F π V) from hz)

end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable [Finite τ] {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable {D : Submodule F (MvPolynomial τ F)} {S : List (Ideal (MvPolynomial τ F))} [Infinite F]
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)} {m : ι → ℕ} {v : ι → ℚ}
variable {V : Submodule K (MvPolynomial σ K)}
theorem Probe.section_squared (P : Probe N π J (n+2) b) (hd : dim J = n)
    (hS : Removed (discount (enlarge (liftSystem F π V)) x) n S)
    (ht : t ≤ N.T) (hf : f ≠ 0) (he : π f = x*y)
    (hg : g ≠ 0) (hsub : V ≤ discount (N.V t) g)
    (hout : g ∉ J.comap π) :
    ((t - N.top (J.comap π) - van N (J.comap π) f : ℕ) : ℚ)^2 ≤
      (S.map (P.T.mass n)).sum := by
  let l := t - N.top (J.comap π) - van N (J.comap π) f
  have hv : van N (J.comap π) g = 0 :=
    Nat.eq_zero_of_not_pos (mt (van_pos N (P.prime.comap π) hg).mp hout)
  have hprod : π (g*f) = (π g*x)*y := by rw [_root_.map_mul,he,mul_assoc]
  have ho' := P.removed t ht (π g*x) y (g*f) hprod (mul_ne_zero hg hf)
  rw [van_mul N _ hg hf,hv,zero_add] at ho'
  have ho : ∀ z ∈ discount (enlarge (liftSystem F π V)) x, P.T.order z l :=
    fun z hz => ho' z (section_discount_le (π:=π) (x:=x) hsub hz)
  by_cases hl : 0 < l
  · have h := hS.localTest P.T (by rw [P.center,hd])
      (by rw [P.center]; exact Ideal.span_le.mpr fun g hg => P.vanish _ _ (ho g hg) hl) l ho
    rwa [P.initial,mul_one] at h
  · change ((l : ℚ)^2) ≤ _
    rw [Nat.eq_zero_of_not_pos hl,Nat.cast_zero,zero_pow (by decide)]
    apply List.sum_nonneg
    intro q hq
    obtain ⟨Q,hh,rfl⟩ := List.mem_map.mp hq
    exact P.T.nonneg (hS.has Q hh).2.2.le
theorem section_paid_squares
    (hD : Good D) (hd : ∀ i ∈ U, dim (J' i) = n)
    (hj : Set.InjOn J' U)
    (P : ∀ i, Probe N π (J' i) (n+2) (m i))
    (hw : ∀ i ∈ U, 0 ≤ v i) (hm : ∀ i ∈ U, v i * m i ≤ deg (J' i) D)
    (hS : Removed (discount (enlarge (liftSystem F π V)) x) n S)
    (ht : t ≤ N.T) (hf : f ≠ 0) (he : π f = x*y)
    (hg : g ≠ 0) (hsub : V ≤ discount (N.V t) g)
    (hout : ∀ i ∈ U, g ∉ (J' i).comap π) :
    (∑ i ∈ U, v i * ((t - N.top ((J' i).comap π) - van N ((J' i).comap π) f : ℕ) : ℚ)^2) ≤
      fee D S := by
  refine collect (T:=fun i => (P i).T) (v:=v) (n:=n) hD
    (fun Q hQ => ⟨(hS.has Q hQ).1,(hS.has Q hQ).2.2⟩) ?_ ?_ ?_ ?_
  · intro i hi;rw [(P i).center,hd i hi]
  · intro i hi j hk he
    change (P i).T.center = (P j).T.center at he
    rw [(P i).center,(P j).center] at he
    exact hj hi hk he
  · intro i hi
    rw [(P i).center]
    have hb := (P i).bound
    rw [hd i hi] at hb
    exact (mul_le_mul_of_nonneg_left hb (hw i hi)).trans (hm i hi)
  · exact fun i hi => mul_le_mul_of_nonneg_left
      ((P i).section_squared (hd i hi) hS ht hf he hg hsub (hout i hi)) (hw i hi)
end Atlas71.Multi
end
end
