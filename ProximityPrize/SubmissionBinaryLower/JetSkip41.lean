import ProximityPrize.SubmissionBinaryLower.Jet39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F) (s : Coeff F) (u : F)

/-- A second derivative still has a useful price when the two older
higher-order tests vanish. -/
def Skip41 (m b ν T : ℤ) : Prop :=
  -2 ≤ T ∧ (m=0 → b=0 → 0≤T) ∧
  (m=1 → (b=4 → -1≤T) ∧ (b=5 → 1≤T) ∧
    (b=0 → (2≤ν → 0≤T) ∧ (4≤ν → 3≤T)))

theorem simple_two41 {A f : F} (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0)
    (hn : A≠0) (az : p.ord A=0) (fn : f≠0) (fp : f+1≠0)
    (hf : g s u=u/f) (alt0 : alt s u=0) (tw : t2 s u A ≠ 0) :
    Skip41 1 (p.ord f) (p.ord (f+1)) (p.ord (t2 s u A)) := by
  have go : p.ord (g s u)=1-p.ord f := by rw [hf,p.div hu fn,us]
  have pay {n : ℤ} (ha : p.lb (g2 s u) n) :
      n-(1-p.ord f)≤p.ord (t2 s u A) := by
    have z := (((p.power_lb hn 3).mul ha).div hg).resolve_left tw
    unfold t2
    omega
  have z1 : p.lb u 1 := Or.inr us.ge
  have z2 := p.power_lb hu 2
  have z3 := p.power_lb hu 3
  have z4 := p.power_lb hu 4
  have simple {n : ℤ} (lo : -4≤n) (glo : p.lb (g s u) n) :
      p.lb (c1 s u) (-4) ∧ p.lb (c2 s u) (-4) ∧ p.lb (c3 s u) (-4) := by
    obtain ⟨_,b,c,d,_,t,i,j⟩ := p.weight_lower s u hu (Or.inl us) n glo
    have b0 := improve p (b:=0) b (by omega)
    have c0' := improve p (b:=0) c (by omega)
    have d0 := improve p (b:=0) d (by omega)
    have t0 := improve p (b:= -8) t (by omega)
    have i0 := improve p (b:= -8) i (by omega)
    have j0 := improve p (b:= -8) j (by omega)
    exact ⟨(b0.weaken (by omega)).add ((z4.mul t0).weaken (by omega)),
      (c0'.weaken (by omega)).add ((z4.mul i0).weaken (by omega)),
      (d0.weaken (by omega)).add ((z4.mul j0).weaken (by omega))⟩
  refine ⟨?_,fun h => by omega,fun _ => ⟨?_,?_,?_⟩⟩
  · obtain ⟨_,_,c,d,_,_,i,j⟩ := p.weight_lower s u hu (Or.inl us) (1-p.ord f) (Or.inr go.ge)
    have ch : p.lb (c2 s u) (1-p.ord f-2) := (c.weaken (by omega)).add ((z4.mul i).weaken (by omega))
    have dh : p.lb (c3 s u) (1-p.ord f-3) := (d.weaken (by omega)).add ((z4.mul j).weaken (by omega))
    have := pay (ch.add ((z1.mul dh).weaken (by omega)))
    omega
  · intro h
    obtain ⟨_,c,d⟩ := simple (n:=-4) (by omega) (Or.inr (by omega))
    have := pay (c.add ((z1.mul d).weaken (by omega)))
    omega
  · intro h
    obtain ⟨b,c,d⟩ := simple (n:=-4) (by omega) (Or.inr (by omega))
    have eq : g s u*c2 s u = u^4*(c3 s u)^2+
        (u*c1 s u+u^2*c2 s u+u^3*c3 s u)*c2 s u := by
      unfold g
      unfold alt at alt0
      linear_combination alt0-CharTwo.two_eq_zero (R:=F)*(u^4*(c3 s u)^2)
    have hi : p.lb (g s u*c2 s u) (-7) := by
      rw [eq]
      have tt := ((z1.mul b).add ((z2.mul c).weaken (by omega))).add
        ((z3.mul d).weaken (by omega))
      exact ((z4.mul (d.power 2 (by decide))).weaken (by omega)).add
        ((tt.mul c).weaken (by omega))
    have ch : p.lb (c2 s u) (-3) := by
      have hh := hi.div hg
      rw [mul_div_cancel_left₀ _ hg] at hh
      exact hh.weaken (by omega)
    have := pay (ch.add ((z1.mul d).weaken (by omega)))
    omega
  · intro h
    have hν : p.lb (g (plusOne s) u) (1+p.ord (f+1)) := by
      rw [shift_g,show g s u+u=u*(f+1)/f by rw [hf]; field_simp; ring]
      right
      rw [p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,h]; omega
    obtain ⟨_,_,c,d,_,_,i,j⟩ := p.weight_lower (plusOne s) u hu (Or.inl us) _ hν
    simp only [plusOne] at c d i j
    constructor
    · intro nr
      have ch : p.lb (c2 s u) 4 := ((improve p (b:=8) c (by omega)).weaken (by omega)).add
        ((z4.mul (improve p (b:=0) i (by omega))).weaken (by omega))
      have dh : p.lb (c3 s u) 0 := (improve p (b:=0) d (by omega)).add
        ((z4.mul (improve p (b:=0) j (by omega))).weaken (by omega))
      have := pay ((ch.weaken (m:=1) (by omega)).add ((z1.mul dh).weaken (by omega)))
      omega
    · intro nr
      have ch : p.lb (c2 s u) 4 := ((improve p (b:=8) c (by omega)).weaken (by omega)).add
        ((z4.mul (improve p (b:=0) i (by omega))).weaken (by omega))
      have dh : p.lb (c3 s u) 4 := ((improve p (b:=8) d (by omega)).weaken (by omega)).add
        ((z4.mul (improve p (b:=0) j (by omega))).weaken (by omega))
      have := pay (ch.add ((z1.mul dh).weaken (by omega)))
      omega

end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
