import ProximityPrize.SubmissionBinaryLower.GroupOfJPNative45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F)
private theorem subseven {x y : F} {n : ℤ} (a : p.lb (x+y) n) (b : p.lb y n) : p.lb x n := by
  simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b


private theorem sumseven (x0 x1 x2 x3 x4 x5 x6 x7 u : F) (hu : p.lb u 1)
    (h0 : p.lb x0 0) (h1 : p.lb x1 1) (h2 : p.lb x2 (-6)) (h3 : p.lb x3 (-5))
    (h4 : p.lb x4 (-4)) (h5 : p.lb x5 (-3)) (h6 : p.lb x6 (-2)) (h7 : p.lb x7 (-1))
    (tot : ¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-5))
    (G : Gpoly x0 x1 x2 x3 x6 x7=0) :
    p.lb (x6+x7) 4 := by
  have n2 : ¬p.lb x2 (-5) := by
    intro hy
    exact tot ((((((h1.weaken (by decide)).add h3).add (h5.weaken (by decide))).add
      (h7.weaken (by decide))).add (hu.weaken (by decide))).add ((((h0.weaken
      (by decide)).add hy).add (h4.weaken (by decide))).add (h6.weaken (by decide))))
  have xn : x2≠0 := fun h => n2 (Or.inl h)
  have xc : p.ord x2< -5 := lt_of_not_ge (fun h => n2 (Or.inr h))
  rw [show Gpoly x0 x1 x2 x3 x6 x7=x2^2*(x6+x7)+(x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x7*x7+x3*x7*x7) by unfold Gpoly;ring] at G
  have prod := subseven p (n:=-8) (Or.inl G) (((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=-8) (by decide)).add
    (((h0.mul h0).mul h1).weaken (m:=-8) (by decide))).add
    (((h0.mul h0).mul h2).weaken (m:=-8) (by decide))).add
    (((h0.mul h0).mul h3).weaken (m:=-8) (by decide))).add
    (((h0.mul h1).mul h1).weaken (m:=-8) (by decide))).add
    (((h0.mul h2).mul h6).weaken (m:=-8) (by decide))).add
    (((h0.mul h2).mul h7).weaken (m:=-8) (by decide))).add
    (((h0.mul h3).mul h6).weaken (m:=-8) (by decide))).add
    (((h0.mul h3).mul h7).weaken (m:=-8) (by decide))).add
    (((h1.mul h1).mul h1).weaken (m:=-8) (by decide))).add
    (((h1.mul h1).mul h6).weaken (m:=-8) (by decide))).add
    (((h1.mul h1).mul h7).weaken (m:=-8) (by decide))).add
    (((h1.mul h2).mul h6).weaken (m:=-8) (by decide))).add
    (((h1.mul h2).mul h7).weaken (m:=-8) (by decide))).add
    (((h1.mul h3).mul h6).weaken (m:=-8) (by decide))).add
    (((h1.mul h3).mul h7).weaken (m:=-8) (by decide))).add
    (((h2.mul h7).mul h7).weaken (m:=-8) (by decide))).add
    (((h3.mul h7).mul h7).weaken (m:=-8) (by decide))))

  by_cases zn : x6+x7=0
  · exact Or.inl zn
  right
  have ll := prod.resolve_left (mul_ne_zero (pow_ne_zero 2 xn) zn)
  rw [p.mul (pow_ne_zero 2 xn) zn,p.pow xn] at ll
  omega

variable (s : Coeff F) (u : F)
def sevenK : F := pK45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) 0 0
    (u^6*s.i^8) (u^7*s.j^8)

theorem klower47 {f : F} (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0)
    (fn : f≠0) (hf : g s u=u/f) (unit : p.ord f=7)
    (hG : tri45 s u=0) : p.lb (sevenK s u) (-5) := by
  have gp : p.ord (g s u)= -6 := by rw [hf,p.div hu fn,us,unit]; omega
  have u1 : p.lb u 1 := Or.inr us.ge
  have xx : p.lb (g (plusOne s) u) (-6) := by
    rw [shift_g]
    have gg : p.lb (g s u) (-6) := Or.inr gp.ge
    exact gg.add (u1.weaken (by decide))
  obtain ⟨a,b,c,d,e,t,i,j⟩ := p.weight_lower (plusOne s) u hu (Or.inl us) (-6) xx
  simp only [plusOne] at a b c d e t i j
  have tot : ¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
      (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-5) := by
    have id : (u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
        (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8) = g s u := by
      unfold g c0 c1 c2 c3
      rw [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
      linear_combination u * CharTwo.two_eq_zero (R:=F)
    rw [id]; intro h; have := h.resolve_left hg; omega

  have h0 := improve p (b:=0) a (by omega)
  have h1 : p.lb (u*(s.b+1)^8) 1 :=
      (u1.mul (improve p (b:=0) b (by omega))).weaken (by decide)
  have h2 : p.lb (u^2*s.c^8) (-6) :=
      ((p.power_lb hu 2).mul (improve p (b:=-8) c (by omega))).weaken (by omega)
  have h3 : p.lb (u^3*s.d^8) (-5) :=
      ((p.power_lb hu 3).mul (improve p (b:=-8) d (by omega))).weaken (by omega)
  have h7 : p.lb (u^7*s.j^8) (-1) :=
      ((p.power_lb hu 7).mul (improve p (b:=-8) j (by omega))).weaken (by omega)
  have eq := gpoly_expansion s u hu
  rw [hG,mul_zero] at eq
  have sm := sumseven p _ _ _ _ _ _ _ _ u u1 h0 h1 h2 h3
    (((p.power_lb hu 4).mul (improve p (b:=-8) e (by omega))).weaken (by omega))
    (((p.power_lb hu 5).mul (improve p (b:=-8) t (by omega))).weaken (by omega))
    (((p.power_lb hu 6).mul (improve p (b:=-8) i (by omega))).weaken (by omega))
    h7 tot eq.symm
  have lo := (subseven p (sm.weaken (by decide)) h7).div (pow_ne_zero 6 hu)
  rw [mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 6 hu),p.pow hu,us] at lo
  have h6 : p.lb (u^6*s.i^8) 6 :=
    ((p.power_lb hu 6).mul (improve p (b:=0) lo (by omega))).weaken (by omega)
  rw [add_comm] at sm
  have h7b := subseven p sm (h6.weaken (by decide))
  exact ((((((h0.mul h3).weaken (m:=-5) (by decide)).add
    ((h0.mul h7b).weaken (by decide))).add ((h1.mul h2).weaken (by decide))).add
    ((h1.mul h6).weaken (by decide))).add ((h2.mul h7b).weaken (by decide))).add
    ((h3.mul h6).weaken (by decide))

private theorem kexp47 (x0 x1 x2 x3 x6 x7 : F) :
    pK45 x0 x1 x2 x3 0 0 x6 x7 =
      (x3+x7)*(x0+x1+x2+x3)+(x2+x3+x6+x7)*(x1+x3) := by
  unfold pK45
  linear_combination -CharTwo.two_eq_zero (R:=F)*(x1*x3+x1*x7+x2*x3+x3*x3+x3*x7)

theorem psi_dx47 (d : Rules F) {A e : F} (hu : u ≠ 0) (hg : g s u≠0) (he : e≠0) :
    d.dx (psiV s u A/e^6) = A^10*d.dx u*sevenK s u/(u^7*g s u^2*e^6) := by
  have raw' : u^3*d.dx (raw s u)=d.dx u*sevenK s u := by
    unfold sevenK
    rw [kexp47]
    unfold raw g2 g3 c2 c3 lowPart
    simp only [d.add,d.mul,d.three,d.sq,d.four,d.eight]
    rw [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
    ring
  have e6 : d.dx (e^6)=0 := by rw [show (6:ℕ)=3*2 by decide,pow_mul,d.sq]
  have A10 : d.dx (A^10)=0 := by rw [show (10:ℕ)=5*2 by decide,pow_mul,d.sq]
  unfold psiV
  rw [d.div _ _ (pow_ne_zero 6 he),d.div _ _ (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg)),
      d.mul (A^10) (raw s u), d.mul (u^4) (g s u^2),d.four,d.sq,e6,A10, mul_assoc (A^10) (d.dx u),←raw']
  field_simp
  ring

theorem seven47 (d : Rules F) {A e f : F} (hu : u ≠ 0) (us : p.ord u=1) (hg : g s u≠0)
    (he : e≠0) (az : p.ord A=0) (ez : p.ord e=0) (du : p.lb (d.dx u) 0)
    (fn : f≠0) (hf : g s u=u/f) (unit : p.ord f=7)
    (hG : tri45 s u=0) : p.lb (d.dx (psiV s u A/e^6)) 0 := by
  rw [psi_dx47 s u d hu hg he]
  have gp : p.ord (g s u)= -6 := by rw [hf,p.div hu fn,us,unit]; omega
  have ko := klower47 p s u hu us hg fn hf unit hG
  have alo : p.lb A 0 := Or.inr az.ge
  have z := (((alo.power 10 (by decide)).mul du).mul ko).div
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 7 hu) (pow_ne_zero 2 hg)) (pow_ne_zero 6 he))
  rw [p.mul (mul_ne_zero (pow_ne_zero 7 hu) (pow_ne_zero 2 hg)) (pow_ne_zero 6 he),
    p.mul (pow_ne_zero 7 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,p.pow he,us,gp,ez] at z
  exact z.weaken (by decide)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
