import ProximityPrize.SubmissionBinaryLower.PDCInvBounds47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (s y : Coeff F) (u : F) (d : Hasse F)

private theorem y45q47 :
    y4 s u=q4 s u+u/u^4 ∧ y5 s u=q5 s u+1/u^4 := by
  unfold q4 q5 y4 y5 lower45 plusOne g g1 c0 c1 c2 c3
  simp only [add_assoc _ (1:F) 1,CharTwo.add_self_eq_zero,add_zero,
    show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3,
    zero_pow (by decide : 8≠0),mul_zero,add_zero]
  constructor <;> ring

theorem inverseC47 (du : d.d1 u≠0) (inv : g s u*g y u=1)
    (hu : u≠0) (hs : g s u≠0) (hy : g y u≠0)
    (p : Place F) (A : F) (an : A≠0)
    {k : ℤ} (uo : p.ord u=0) (aa : 0≤ p.ord A) (hk : 0≤ k) (go : p.ord (g s u)= -k)
    (h1 : p.lb (t1 y u A) (-k))
    (h2 : p.lb (t2 y u A) (-k))
    (h3 : p.lb (t3 y u A) (-k))
    (h4 : p.lb (A^7*q4 y u/g y u) (-k))
    (h5 : p.lb (A^8*q5 y u/g y u) (-k))
    (h6 : p.lb (A^10*q6 y u/g y u) (-k))
    (h7 : p.lb (A^11*q7 y u/g y u) (-k)) :
    Bound47 p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
      (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (-9*k) := by
  obtain ⟨a,b,c,e⟩ := inv_normal s y u d du inv hs hy
  obtain ⟨v,w⟩ := inverse_high45 s y u d du inv hu
  have z := q7_inv s u d y du inv hu
  have h4' : q4 s u/g s u=(g1 y u/g y u)^4+(g1 y u/g y u)^2*(g2 y u/g y u)+
      (g2 y u/g y u)^2+q4 y u/g y u := by
    rw [q4_eq _ _ hu,q4_eq _ _ hu]
    rw [add_div,add_div,div_right_comm (g s u),div_right_comm (g y u),div_self hs,div_self hy]
    linear_combination e
  have mid := inverseMid47 u _ _ _ _ _ _ hu a b c
  have high := lowerInv47 _ _ _ _ (q5 s u/g s u) (q6 s u/g s u) (q7 s u/g s u)
      _ _ _ _ (q5 y u/g y u) (q6 y u/g y u) (q7 y u/g y u)
      (u/u^4/g s u) (1/u^4/g s u) a b c h4'
      (by field_simp; linear_combination v)
      (by field_simp; linear_combination w)
      (by field_simp; linear_combination z)
  have f6 : y6 s u=q6 s u := rfl
  have f7 : y7 s u=q7 s u := rfl
  have xy : p.lb (u/u^4/g s u) k := by
    right
    rw [p.div (div_ne_zero hu (pow_ne_zero 4 hu)) hs, p.div hu (pow_ne_zero 4 hu),p.pow hu,uo,go]
    omega
  have yy : p.lb (1/u^4/g s u) k := by
    right
    rw [p.div (div_ne_zero one_ne_zero (pow_ne_zero 4 hu)) hs,p.div one_ne_zero (pow_ne_zero 4 hu),
      one_zero,p.pow hu,uo,go]
    omega
  unfold Bound47
  rw [mid.1,mid.2.1,mid.2.2,(y45q47 s u).1,(y45q47 s u).2,add_div,add_div,f6,f7,high.1,high.2.1,high.2.2]
  unfold t1 at h1
  unfold t2 at h2
  unfold t3 at h3
  exact inverseBounds47 p u _ _ _ _ _ _ _ _ _ A hu uo aa hk
    (unscaleOne47 p an h1 (by omega)) (unscale47 p an h2 (by omega))
    (unscale47 p an h3 (by omega)) (unscale47 p an h4 (by omega))
    (unscale47 p an h5 (by omega)) (unscale47 p an h6 (by omega))
    (unscale47 p an h7 (by omega)) xy yy

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
