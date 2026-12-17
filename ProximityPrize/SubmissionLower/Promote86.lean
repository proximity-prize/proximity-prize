import ProximityPrize.SubmissionLower.Shift84

section MergedLift86

/-! Each extra order of divisibility by the moving linear denominator
costs at most one scalar equation, even for the constant denominator. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Koala6986.Lift
open Polynomial Koala6984.Fractional
open scoped Polynomial
noncomputable section
variable {F:Type*} [Field F]

private theorem single (D:F[X]) (hd:D ≠ 0) (hD:D.natDegree ≤ 1) (w:ℕ) :
    ∃ a : F[X] →ₗ[F] F, ∀ P:F[X], P.natDegree ≤ w+1 → a P=0 →
      ∃ s:F[X], P=s*D ∧ s.natDegree ≤ w := by
  by_cases dc:D.natDegree=0
  · obtain ⟨c,rfl⟩:=natDegree_eq_zero.mp dc
    refine ⟨lcoeff F (w+1),?_⟩
    intro P hP e
    have hc:c ≠ 0:=by simpa using hd
    refine ⟨P*C c⁻¹,by rw [mul_assoc, ← map_mul,inv_mul_cancel₀ hc,map_one,mul_one],?_⟩
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases h:n=w+1
    · subst n;exact e
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have he:D.degree=1:=by rw [degree_eq_natDegree hd,show D.natDegree=1 by omega];rfl
  obtain ⟨x,hx⟩:=exists_root_of_degree_eq_one he
  have ha:=associated_of_dvd_of_degree_eq (dvd_iff_isRoot.mpr hx) (by rw [degree_X_sub_C,he])
  refine ⟨(aeval x).toLinearMap,?_⟩
  intro P hP hz
  have hp:P.IsRoot x:=by simpa [IsRoot] using hz
  have hdiv:D ∣ P:=dvd_trans ha.symm.dvd (dvd_iff_isRoot.mpr hp)
  obtain ⟨s,rfl⟩:=hdiv
  refine ⟨s,mul_comm _ _,?_⟩
  by_cases hs:s=0
  · simp [hs]
  rw [natDegree_mul hd hs] at hP
  omega

theorem equations (D:F[X]) (hd:D ≠ 0) (hD:D.natDegree ≤ 1) (w:ℕ) :
    ∃ a : ℕ → F[X] →ₗ[F] F, ∀ (P:F[X]) (l u:ℕ), l≤u → u≤w →
      Bundle D l (w-l) P → (∀ k,l≤k → k<u → a k P=0) → Bundle D u (w-u) P := by
  have lift (k:ℕ) : ∃ g:F[X] →ₗ[F] F[X], ∀ x, g (x*D^k)=x:=by
    let m:=LinearMap.mulLeft F (D^k)
    have h:Function.Injective m:=fun x y e => mul_left_cancel₀ (pow_ne_zero _ hd) e
    obtain ⟨g,hg⟩:=LinearMap.exists_leftInverse_of_injective m (LinearMap.ker_eq_bot.mpr h)
    exact ⟨g,fun x => by rw [mul_comm];exact DFunLike.congr_fun hg x⟩
  choose g hg using lift
  choose a ha using single D hd hD
  refine ⟨fun k => (a (w-(k+1))).comp (g k),?_⟩
  intro P l u hu
  induction u,hu using Nat.le_induction with
  | base => exact fun _ hp _ => hp
  | succ k hk ih =>
    intro hw hp tests
    obtain ⟨s,es,ds⟩:=ih (by omega) hp (fun i hi hi' => tests i hi (by omega))
    have ht:=tests k hk (by omega)
    rw [LinearMap.comp_apply,es,hg] at ht
    obtain ⟨r,er,dr⟩:=ha (w-(k+1)) s (by omega) ht
    exact ⟨r,by rw [es,er,pow_succ',mul_assoc],dr⟩

theorem lower {D P:F[X]} (hD:D.natDegree ≤ 1) {l u w:ℕ} (h:l≤u) (hw:u≤w)
    (hp:Bundle D u (w-u) P) : Bundle D l (w-l) P := by
  obtain ⟨s,hs,ds⟩:=hp
  refine ⟨s*D^(u-l),by rw [hs,mul_assoc,← pow_add,Nat.sub_add_cancel h],?_⟩
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow]
  nlinarith [Nat.sub_add_cancel h,Nat.sub_add_cancel hw,Nat.sub_add_cancel (h.trans hw)]

end
end Koala6986.Lift

end MergedLift86

section MergedPromote86

/-! Promotion of translated coefficients at the pole. Additional equations
are concentrated close to the weight boundary, so each low surplus row
has a uniform denominator factor after the layer transformation. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Koala6986.Promote
open K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open K1_13_4_2_3_2 (seedMap cleared map_cleared)
open Koala6984 Koala6984.Shift
open scoped Polynomial BigOperators
noncomputable section

def offset90 (q:ℕ) : ℕ := if q≤1300 then 0 else if q≤1840 then 200 else 400
theorem offset90_mono : Monotone offset90 := by
  intro i j h
  unfold offset90
  split_ifs <;> omega
def credit (_J q a:ℕ) := a-offset90 q
def gain (v q J s:ℕ) := credit J q (q+v-(J+s))
def delta (J T q:ℕ) := min J (T-q)-offset90 q
def surplus {a:Shape} (T:ℕ) {q:ℕ} (x:JetCoeff a q) :=
  x.1.val - (weight (exponent a q x.2)+count a T q)
def initial (a:Shape) (_T q:ℕ) (x:JetCoeff a q) :=
  q-x.2.1.val-x.2.2.val
def Req (a:Shape) (T q z:ℕ) (x:JetCoeff a q) :=
  if z=0 ∧ weight (exponent a q x.2)+count a T q ≤ x.1.val
    then (delta a.j T q-surplus T x) - (a.j-(x.2.1.val+x.2.2.val))
    else 0
abbrev More (a:Shape) (T q z:ℕ) := Σ x:JetCoeff a q, Fin (Req a T q z x)

def Entitled (a:Shape) (T q z l:ℕ) (x:JetCoeff a q) : Prop :=
  l ≤ q ∧ (l = 0 ∨ (z = 0 ∧
    l ≤ credit a.j q (T+weight (exponent a q x.2)-(a.j+x.1.val))))

private theorem expense {l T q J w ix f j:ℕ}
    (ht:w+(T-q-J) ≤ ix) (hf:f+j≤J)
    (hg:l≤credit J q (T+w-(J+ix))) :
    l≤q-f-j+(delta J T q-(ix-(w+(T-q-J)))-(J-(f+j))) := by
  let a:=T+w-(J+ix)
  have ha:a ≤ q := by unfold a;omega
  change l ≤ credit J q a at hg
  unfold credit at hg
  unfold delta
  unfold a at *
  omega

def Rule (D:Polynomial Geom) (w:ℕ) (e:ℕ → Polynomial Geom →ₗ[Geom] Geom) : Prop :=
  ∀ (P:Polynomial Geom) (l u:ℕ), l≤u → u≤w →
    Fractional.Bundle D l (w-l) P → (∀ k,l≤k → k<u → e k P=0) →
    Fractional.Bundle D u (w-u) P

theorem residual {a : Shape} {α : Geom} {N D : Polynomial Geom} {T C z l : ℕ}
    (ht : T ≤ a.b+a.j) {F : PhysicalRow}
    (hN : Polynomial.X ∣ N) (hnz : N ≠ 0) (hD : D.eval 0 ≠ 0)
    (hN1 : N.natDegree ≤ 1) (hD1 : D.natDegree ≤ 1)
    (hF : Caps a F) (hs : seedDegree F ≤ C)
    (hf : ∀ q : Fin (a.b+1), ∀ x : Stored a T q.val C, test a α N D T ht q C x F = 0)
    (hfree : ∀ q:Fin (a.b+1),∀ x:JetCoeff a q.val,
      x.1.val < weight (exponent a q.val x.2) - z →
      localCoeff a α q.val x (centered (seedMap N / seedMap D) F) = 0)
    {e:ℕ → Polynomial Geom →ₗ[Geom] Geom} (heq:Rule D (C+a.b) e)
    (hxt:∀ q:Fin (a.b+1),∀ x:JetCoeff a q.val,∀ k:Fin (Req a T q.val z x),
      e (initial a T q.val x + k.val) (N^q.val * cleared a α N D q F x) = 0)
    (q : Fin (a.b+1)) (x : JetCoeff a q.val) (he : Entitled a T q.val z l x) :
    Fractional.Bundle D l (C+a.b-l) (N^q.val * cleared a α N D q F x) := by
  rcases he.2 with h|⟨hz,hg⟩
  · exact Shift.residual ht hN hnz hD hN1 hD1 hF hs hf q x (hfree q x) ⟨he.1,Or.inl h⟩
  clear he
  induction q using WellFounded.induction (measure (fun i:Fin (a.b+1) => i.val)).wf with
  | h q ih =>
  have hq := q.isLt
  by_cases hu : x.1.val < weight (exponent a q.val x.2) + count a T q.val
  · have hm : localCoeff a α q.val x (centered (seedMap N / seedMap D) F) = 0 := by
      by_cases hw : x.1.val < weight (exponent a q.val x.2)
      · exact hfree q x (by omega)
      have hr := transport ht hN hnz hD hN1 hD1 hF hs hf q x.2
        (x.1.val - weight (exponent a q.val x.2)) (by omega) (by have := x.1.isLt; omega)
      have ex : (⟨weight (exponent a q.val x.2) + (x.1.val - weight (exponent a q.val x.2)),
          by have := x.1.isLt; omega⟩ : Fin (a.b+a.j)) = x.1 := Fin.ext (by simp; omega)
      rw [ex] at hr
      exact hr
    have hd : seedMap D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2
      (by intro h; simp [h] at hD)
    have h := map_cleared (α:=α) (N:=N) hd hF q x
    rw [hm,mul_zero] at h
    have h' : cleared a α N D q F x = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).mp h
    rw [h',mul_zero]
    exact Fractional.Bundle.zero ..
  have h₁:=x.2.1.isLt
  have h₂:=x.2.2.isLt
  simp only [Nat.lt_succ_iff,le_min_iff] at h₁ h₂
  have hl : l ≤ q.val := by
    have h0 : T+weight (exponent a q.val x.2)-(a.j+x.1.val) ≤ q.val := by
      unfold count at hu
      omega
    unfold credit at hg
    have hle:=min_le_left a.j (T+weight (exponent a q.val x.2)-(a.j+x.1.val))
    omega
  have hle : l ≤ initial a T q.val x + Req a T q.val z x := by
    rw [Req, if_pos ⟨hz,le_of_not_gt hu⟩]
    exact expense (le_of_not_gt hu) (by omega) hg
  apply heq _ (min l (initial a T q.val x)) _ (min_le_left ..) (by omega)
  · obtain ⟨ix,s⟩:=x
    simp only at h₁ h₂ hg
    let d:=s.1.val+s.2.val
    let n:=q.val-s.1.val-s.2.val
    have pe : d+n=q.val := by unfold d n; omega
    rw [Shift.as_eqn]
    have hn : n ≤ a.b-s.1.val-s.2.val:=by unfold n;omega
    have pack : Fractional.Bundle D (min l n) (C+(a.b-s.1.val-s.2.val)+d-min l n)
        (N^(d+n) * eqn a α N D F s.2.val s.1.val ix.val n):=by
      unfold eqn
      apply Fractional.step hN1 hD1 _ _ hn (min_le_right ..)
      · intro k hk
        let q' : Fin (a.b+1) := ⟨d+k, by omega⟩
        let s' : Slot a q'.val := ⟨⟨s.1.val, by simp only [Nat.lt_succ_iff,le_min_iff,q',d]; omega⟩,
          ⟨s.2.val,by simp only [Nat.lt_succ_iff,le_min_iff,q',d]; omega⟩⟩
        have hw' : weight (exponent a q'.val s') = weight (exponent a q.val s) := by
          simp [weight,exponent,s']
        have hk' : q'.val-s'.1.val-s'.2.val = k := by
          change d+k-s.1.val-s.2.val = k
          unfold d
          omega
        have hprev:=ih q' (show q'.val < q.val from by simp [q'];omega) (ix,s')
          (by
            simp only [hw']
            unfold credit at hg ⊢
            have := offset90_mono (show q'.val≤q.val by simp only [q'];omega)
            omega)
        rw [Shift.as_eqn,hk'] at hprev
        rw [show C+(a.b-s.1.val-s.2.val)+d=C+a.b by unfold d;omega]
        exact Koala6986.Lift.lower hD1 (min_le_left ..) (by omega) hprev
      · intro m hm
        obtain ⟨hm,hx,hy⟩ := Finset.mem_filter.mp hm
        have hb := (K1_13_4_2_3_2.support_bounds hF hm).1
        unfold zeroth
        unfold K1_13_4_2_3_2.grade at hb
        omega
      · intro m hm
        obtain ⟨hm,_,_⟩ := Finset.mem_filter.mp hm
        unfold Shift.coeff
        exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
          ((MvPolynomial.monomial_le_degreeOf _ hm).trans hs))
    rw [pe,show C+(a.b-s.1.val-s.2.val)+d=C+a.b by unfold d;omega] at pack
    exact pack
  · intro k hk hk'
    have h:=hxt q x ⟨k-initial a T q.val x,by omega⟩
    simp only [Nat.add_sub_of_le (show initial a T q.val x ≤ k by omega)] at h
    exact h

end
end Koala6986.Promote

end MergedPromote86
