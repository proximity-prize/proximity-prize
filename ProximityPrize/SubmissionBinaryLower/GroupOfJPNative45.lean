import ProximityPrize.SubmissionBinaryLower.GroupOfJINative45
import ProximityPrize.SubmissionBinaryLower.GroupOfJVPAdapter45

-- Source unit JImprove45.lean
section UnitOfJImprove45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F) (s : Coeff F) (u : F)

/-- Near the shifted unit, the higher two coordinates raise both margins. -/
theorem improved_near45 (hu : u≠0) (us : p.ord u=1) (ν : ℤ)
    (h : p.lb (g s u+u) (1+ν)) (v : 1≤ν) :
    (2≤ν → p.lb (raw s u) 7) ∧ (3≤ν → p.lb (raw s u) 12 ∧ p.lb (alt s u) 8) := by
  rw [← shift_g] at h
  obtain ⟨a,b,c,d,e,_,i,j⟩ := p.weight_lower (plusOne s) u hu (Or.inl us) (1+ν) h
  simp only [plusOne] at a b c d e i j
  have u1 : p.lb u 1 := Or.inr us.ge
  have u2 := p.power_lb hu 2
  have u3 := p.power_lb hu 3
  have u4 := p.power_lb hu 4
  have a8 := improve p (b:=8) a (by omega)
  have b8 := improve p (b:=8) b (by omega)
  have c0' := improve p (b:=0) c (by omega)
  have d0 := improve p (b:=0) d (by omega)
  have i0 := improve p (b:=0) i (by omega)
  have j0 := improve p (b:=0) j (by omega)
  have C : p.lb (c2 s u) 0 := c0'.add ((u4.mul i0).weaken (by omega))
  have D : p.lb (c3 s u) 0 := d0.add ((u4.mul j0).weaken (by omega))
  have lp : lowPart s u+u=s.a^8+u*(s.b+1)^8 +u^2*s.c^8+u^3*s.d^8 := by
    unfold lowPart
    rw [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
    ring
  have base : p.lb (s.a^8+u*(s.b+1)^8) 8 := a8.add ((u1.mul b8).weaken (by omega))
  constructor
  · intro hn
    have c8 := improve p (b:=8) c (by omega)
    have C4 : p.lb (c2 s u) 4 := (c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
    have L := ((base.weaken (m:=3) (by omega)).add ((u2.mul c8).weaken (by omega))).add
      ((u3.mul d0).weaken (by omega))
    have M : p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 8 := by
      rw [add_right_comm _ (u^2*s.c^8) u,add_assoc _ (u*s.b^8) u,
        show u*s.b^8+u=u*(s.b+1)^8 by
          rw [show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
          ring]
      exact base.add ((u2.mul c8).weaken (by omega))
    have L3 : p.lb (lowPart s u+u) 3 := by rw [lp]; exact L
    have id : raw s u = c2 s u*(lowPart s u+u) +
        u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u) + u^8*c3 s u*s.j^8 := by
      unfold raw g3 g2 lowPart c3
      linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
    rw [id]
    exact (((C4.mul L3).weaken (by omega)).add (((u1.mul D).mul M).weaken (by omega))).add
      ((((p.power_lb hu 8).mul D).mul j0).weaken (by omega))
  · intro hn
    have c8 := improve p (b:=8) c (by omega)
    have d8 := improve p (b:=8) d (by omega)
    have e0 := improve p (b:=0) e (by omega)
    have C4 : p.lb (c2 s u) 4 := (c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
    have D4 : p.lb (c3 s u) 4 := (d8.weaken (by omega)).add ((u4.mul j0).weaken (by omega))
    have L := (base.add ((u2.mul c8).weaken (by omega))).add ((u3.mul d8).weaken (by omega))
    refine ⟨?_,?_⟩
    · unfold raw g2 g3
      rw [lp]
      exact ((u4.mul (D4.power 2 (by decide))).weaken (by omega)).add
        (((C4.add ((u1.mul D4).weaken (by omega))).mul L).weaken (by omega))
    have C0 : p.lb (c0 s u) 4 := (a8.weaken (by omega)).add ((u4.mul e0).weaken (by omega))
    exact (C0.mul C4).add ((u4.mul (D4.power 2 (by decide))).weaken (by omega))

theorem improved_simple45 {A f : F} (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0)
    (hn : A≠0) (az : p.ord A=0) (fn : f≠0) (fp : f+1≠0)
    (hf : g s u=u/f) (unit : p.ord f=0) :
    (psiV s u A≠0 →
       (2≤p.ord (f+1) → 1≤p.ord (psiV s u A)) ∧ (3≤p.ord (f+1) → 6≤p.ord (psiV s u A))) ∧
    (auxV s u A≠0 → 3≤p.ord (f+1) → 4≤p.ord (auxV s u A)) := by
  have gp : p.ord (g s u)=1 := by rw [hf,p.div hu fn,us,unit]; omega
  have lb : p.lb (g s u+u) (1+p.ord (f+1)) := by
    right
    rw [show g s u +u=u*(f+1)/f by rw [hf]; field_simp; ring,
      p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,unit]
    omega
  have bound := improved_near45 p s u hu us (p.ord (f+1)) lb
  have pay {n : ℤ} (h : p.lb (raw s u) n) (nz : psiV s u A≠0) : n-6≤p.ord (psiV s u A) := by
    have d := (((p.power_lb hn 10).mul h).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))).resolve_left nz
    rw [p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d
    unfold psiV
    omega
  refine ⟨fun nz => ⟨?_,?_⟩,?_⟩
  · intro h
    exact pay ((bound (by omega)).1 h) nz
  · intro h
    exact pay ((bound (by omega)).2 h).1 nz
  · intro nz h
    have v := ((bound (by omega)).2 h).2
    have d := (((p.power_lb hn 6).mul v).div (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hg))).resolve_left nz
    rw [p.mul (pow_ne_zero 2 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d
    unfold auxV
    omega
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJImprove45

-- Source unit JRaise45.lean
section UnitOfJRaise45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F)
private theorem remove45 {x y : F} {n : ℤ} (a : p.lb (x+y) n) (b : p.lb y n) : p.lb x n := by
  simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b

omit [CharP F 2] in
private theorem peel45 {x y : F} {n : ℤ} (a : p.lb (x^2*y) n)
    (b : ¬ p.lb x (-4)) : p.lb y (n+10) := by
  have xn : x ≠ 0 := fun h => b (Or.inl h)
  have xc : p.ord x < -4 := lt_of_not_ge (fun h => b (Or.inr h))
  by_cases z : y=0
  · exact Or.inl z
  have hh := a.resolve_left (mul_ne_zero (pow_ne_zero 2 xn) z)
  rw [p.mul (pow_ne_zero 2 xn) z,p.pow xn] at hh
  right
  omega

def pH45 (x0 x1 x2 x3 x6 x7 : F) : F :=
  x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7+x3*x7*x7

def pM45 (x0 x1 x2 x3 x6 x7 : F) : F :=
  x0*x2+x0*x3+x0*x6+x0*x7+x1*x2+x1*x3+x1*x6+x1*x7+x2*x2+x2*x6+x2*x7+x3*x6+x3*x7+x7*x7

private theorem raise45 (x0 x1 x2 x3 x4 x5 x6 x7 u : F) (hu : p.lb u 1)
    (h0 : p.lb x0 0) (h1 : p.lb x1 1) (h2 : p.lb x2 2) (h3 : p.lb x3 (-5))
    (h4 : p.lb x4 (-4)) (h5 : p.lb x5 (-3)) (h6 : p.lb x6 (-2)) (h7 : p.lb x7 (-1))
    (six : p.lb x6 0 → p.lb x6 2) (sev : p.lb x7 0 → p.lb x7 1)
    (tot : ¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-4))
    (vp : VP45 x0 x1 x2 x3 x4 x5 x6 x7 u = 0)
    (gz : pH45 x0 x1 x2 x3 x6 x7=0) :
    p.lb (pM45 x0 x1 x2 x3 x6 x7) (-4) := by
  have U : p.lb (x0+x2+x4+x6) (-4) :=
    (((h0.add (h2.weaken (by decide))).weaken (by decide)).add h4).add (h6.weaken (by decide))
  have N : ¬ p.lb (x1+x3+x5+x7+u) (-4) := fun h => tot (h.add U)
  have no3 : ¬ p.lb x3 (-4) := fun h => N (((((h1.weaken (by decide)).add h).add
    (h5.weaken (by decide))).add (h7.weaken (by decide))).add (hu.weaken (by decide)))
  have hp : p.lb (pW45 x0 x1 x2 x3 x4 x5 x6 x7) (-10) := by
    exact ((((((((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-10)) (by decide)).add
      (((h0.mul h0).mul h2).weaken (m:=(-10)) (by decide))).add
      (((h0.mul h0).mul h4).weaken (m:=(-10)) (by decide))).add
      (((h0.mul h0).mul h6).weaken (m:=(-10)) (by decide))).add
      (((h0.mul h1).mul h1).weaken (m:=(-10)) (by decide))).add
      (((h0.mul h3).mul h5).weaken (m:=(-10)) (by decide))).add
      (((h0.mul h3).mul h7).weaken (m:=(-10)) (by decide))).add
      (((h0.mul h5).mul h7).weaken (m:=(-10)) (by decide))).add
      (((h0.mul h6).mul h6).weaken (m:=(-10)) (by decide))).add
      (((h1.mul h1).mul h4).weaken (m:=(-10)) (by decide))).add
      (((h1.mul h2).mul h5).weaken (m:=(-10)) (by decide))).add
      (((h1.mul h2).mul h7).weaken (m:=(-10)) (by decide))).add
      (((h1.mul h3).mul h4).weaken (m:=(-10)) (by decide))).add
      (((h1.mul h3).mul h6).weaken (m:=(-10)) (by decide))).add
      (((h1.mul h4).mul h7).weaken (m:=(-10)) (by decide))).add
      (((h1.mul h5).mul h6).weaken (m:=(-10)) (by decide))).add
      (((h2.mul h2).mul h4).weaken (m:=(-10)) (by decide))).add
      (((h2.mul h2).mul h6).weaken (m:=(-10)) (by decide))).add
      (((h2.mul h5).mul h7).weaken (m:=(-10)) (by decide))).add
      (((h2.mul h6).mul h6).weaken (m:=(-10)) (by decide))).add
      (((h2.mul h7).mul h7).weaken (m:=(-10)) (by decide))).add
      (((h3.mul h4).mul h7).weaken (m:=(-10)) (by decide))).add
      (((h3.mul h5).mul h6).weaken (m:=(-10)) (by decide))).add
      (((h6.mul h7).mul h7).weaken (m:=(-10)) (by decide)))
  have hk : p.lb (pK45 x0 x1 x2 x3 x4 x5 x6 x7) (-7) := by
    exact (((((((h0.mul h3).weaken (m:=(-7)) (by decide)).add
      ((h0.mul h7).weaken (m:=(-7)) (by decide))).add
      ((h1.mul h2).weaken (m:=(-7)) (by decide))).add
      ((h1.mul h6).weaken (m:=(-7)) (by decide))).add
      ((h2.mul h7).weaken (m:=(-7)) (by decide))).add
      ((h3.mul h6).weaken (m:=(-7)) (by decide)))
  rw [VP45_split] at vp
  have ht : p.lb (pT45 x0 x1 x2 x3 x4 x5 x6 x7) (-8) := by
    have d := remove45 p (n:=-18) (Or.inl vp)
      (((U.power 2 (by decide)).mul (hp.add ((hu.mul hk).weaken (by decide)))).weaken (by decide))
    exact (peel45 p d N).weaken (by decide)
  have hs : p.lb (x0+x6) 2 := by
    rw [show pT45 x0 x1 x2 x3 x4 x5 x6 x7 = x3^2*(x0+x6)+(x0*x0*x0+x0*x0*x4+x0*x1*x1+x0*x2*x4+x0*x2*x6+x0*x4*x6+x1*x1*x2+x1*x1*x4+x1*x1*x6+x2*x2*x2+x2*x2*x6+x2*x4*x6+x2*x7*x7+x4*x7*x7) by unfold pT45; ring] at ht
    have r := remove45 p ht ((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-8)) (by decide)).add
      (((h0.mul h0).mul h4).weaken (m:=(-8)) (by decide))).add
      (((h0.mul h1).mul h1).weaken (m:=(-8)) (by decide))).add
      (((h0.mul h2).mul h4).weaken (m:=(-8)) (by decide))).add
      (((h0.mul h2).mul h6).weaken (m:=(-8)) (by decide))).add
      (((h0.mul h4).mul h6).weaken (m:=(-8)) (by decide))).add
      (((h1.mul h1).mul h2).weaken (m:=(-8)) (by decide))).add
      (((h1.mul h1).mul h4).weaken (m:=(-8)) (by decide))).add
      (((h1.mul h1).mul h6).weaken (m:=(-8)) (by decide))).add
      (((h2.mul h2).mul h2).weaken (m:=(-8)) (by decide))).add
      (((h2.mul h2).mul h6).weaken (m:=(-8)) (by decide))).add
      (((h2.mul h4).mul h6).weaken (m:=(-8)) (by decide))).add
      (((h2.mul h7).mul h7).weaken (m:=(-8)) (by decide))).add
      (((h4.mul h7).mul h7).weaken (m:=(-8)) (by decide)))
    exact (peel45 p r no3).weaken (by decide)
  have h6 : p.lb x6 2 := by
    rw [add_comm] at hs
    exact six (remove45 p (hs.weaken (by decide)) h0)
  have h0 := remove45 p hs h6
  have h7 : p.lb x7 1 := by
    rw [show pH45 x0 x1 x2 x3 x6 x7 = x3*x7^2+(x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7) by unfold pH45; ring] at gz
    have d := remove45 p (n:=-5) (Or.inl gz) (((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-5)) (by decide)).add
      (((h0.mul h0).mul h1).weaken (m:=(-5)) (by decide))).add
      (((h0.mul h0).mul h2).weaken (m:=(-5)) (by decide))).add
      (((h0.mul h0).mul h3).weaken (m:=(-5)) (by decide))).add
      (((h0.mul h1).mul h1).weaken (m:=(-5)) (by decide))).add
      (((h0.mul h2).mul h6).weaken (m:=(-5)) (by decide))).add
      (((h0.mul h2).mul h7).weaken (m:=(-5)) (by decide))).add
      (((h0.mul h3).mul h6).weaken (m:=(-5)) (by decide))).add
      (((h0.mul h3).mul h7).weaken (m:=(-5)) (by decide))).add
      (((h1.mul h1).mul h1).weaken (m:=(-5)) (by decide))).add
      (((h1.mul h1).mul h6).weaken (m:=(-5)) (by decide))).add
      (((h1.mul h1).mul h7).weaken (m:=(-5)) (by decide))).add
      (((h1.mul h2).mul h6).weaken (m:=(-5)) (by decide))).add
      (((h1.mul h2).mul h7).weaken (m:=(-5)) (by decide))).add
      (((h1.mul h3).mul h6).weaken (m:=(-5)) (by decide))).add
      (((h1.mul h3).mul h7).weaken (m:=(-5)) (by decide))).add
      (((h2.mul h2).mul h6).weaken (m:=(-5)) (by decide))).add
      (((h2.mul h2).mul h7).weaken (m:=(-5)) (by decide))).add
      (((h2.mul h7).mul h7).weaken (m:=(-5)) (by decide)))
    apply sev
    by_cases hn : x7=0
    · exact Or.inl hn
    have hn3 : x3 ≠ 0 := fun h => no3 (Or.inl h)
    have h3' : p.ord x3 < -4 := lt_of_not_ge (fun h => no3 (Or.inr h))
    have hh := d.resolve_left (mul_ne_zero hn3 (pow_ne_zero 2 hn))
    rw [p.mul hn3 (pow_ne_zero 2 hn),p.pow hn] at hh
    right
    omega
  exact (((((((((((((((h0.mul h2).weaken (m:=(-4)) (by decide)).add
      ((h0.mul h3).weaken (m:=(-4)) (by decide))).add
      ((h0.mul h6).weaken (m:=(-4)) (by decide))).add
      ((h0.mul h7).weaken (m:=(-4)) (by decide))).add
      ((h1.mul h2).weaken (m:=(-4)) (by decide))).add
      ((h1.mul h3).weaken (m:=(-4)) (by decide))).add
      ((h1.mul h6).weaken (m:=(-4)) (by decide))).add
      ((h1.mul h7).weaken (m:=(-4)) (by decide))).add
      ((h2.mul h2).weaken (m:=(-4)) (by decide))).add
      ((h2.mul h6).weaken (m:=(-4)) (by decide))).add
      ((h2.mul h7).weaken (m:=(-4)) (by decide))).add
      ((h3.mul h6).weaken (m:=(-4)) (by decide))).add
      ((h3.mul h7).weaken (m:=(-4)) (by decide))).add
      ((h7.mul h7).weaken (m:=(-4)) (by decide)))


private theorem Hexp45 (x0 x1 x2 x3 x6 x7 : F) :
    (x2+x3+x6+x7)*(x0+x1+x2+x3)*(x2+x3)+(x2+x3+x6+x7)*(x1+x3)^2+
      (x3+x7)^2*(x2+x3)+(x0+x1+x2+x3)^3 = pH45 x0 x1 x2 x3 x6 x7 := by
  unfold pH45
  linear_combination CharTwo.two_eq_zero (R:=F)*(2*x1*x1*x2+2*x1*x1*x3+2*x1*x2*x2+5*x1*x2*x3+3*x1*x3*x3+x1*x3*x6+x1*x3*x7+x2*x2*x2+3*x2*x2*x3+4*x2*x3*x3+x2*x3*x6+2*x2*x3*x7+2*x3*x3*x3+x3*x3*x6+2*x3*x3*x7+2*x0*x2*x2+4*x0*x2*x3+2*x0*x3*x3+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+3*x0*x1*x2+3*x0*x1*x3)

private theorem Mexp45 (x0 x1 x2 x3 x6 x7 : F) :
    (x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2 = pM45 x0 x1 x2 x3 x6 x7 := by
  unfold pM45
  linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3*x3+x3*x7)

variable (s : Coeff F) (u : F)
private theorem components45 (hu : u≠0) :
    pH45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8) =
      u^12*tri45 s u ∧
    pM45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8) =
      u^2*raw s u := by
  constructor
  · rw [← Hexp45]
    unfold tri45 y4 y5 y6 lower45 g g1 g2 g3 c0 c1 c2 c3
    simp only [zero_pow (by decide : 8≠0),mul_zero,add_zero]
    field_simp
    ring
  · rw [← Mexp45]
    unfold raw g2 g3 c2 c3 lowPart
    rw [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
    ring

/-- Simultaneous vanishing forces extra divisibility at a simple sixth-order site. -/
theorem six45 {A f : F} (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0)
    (hn : A≠0) (az : p.ord A=0) (fn : f≠0)
    (hf : g s u=u/f) (unit : p.ord f=6)
    (hz : tri45 s u = 0) (hp : rawP45 s u=0)
    (nz : psiV s u A≠0) : 0 ≤ p.ord (psiV s u A) := by
  have gp : p.ord (g s u)= -5 := by rw [hf,p.div hu fn,us,unit]; omega
  have u1 : p.lb u 1 := Or.inr us.ge
  have xx : p.lb (g (plusOne s) u) (-5) := by
    rw [shift_g]
    have gg : p.lb (g s u) (-5) := Or.inr gp.ge
    exact gg.add (u1.weaken (by decide))
  obtain ⟨a,b,c,d,e,t,i,j⟩ := p.weight_lower (plusOne s) u hu (Or.inl us) (-5) xx
  simp only [plusOne] at a b c d e t i j
  have six : p.lb (u^6*s.i^8) 0 → p.lb (u^6*s.i^8) 2 := by
    intro bound
    by_cases sn : s.i=0
    · left; simp [sn]
    right
    have d := bound.resolve_left (mul_ne_zero (pow_ne_zero 6 hu) (pow_ne_zero 8 sn))
    rw [p.mul (pow_ne_zero 6 hu) (pow_ne_zero 8 sn),p.pow hu,p.pow sn] at d ⊢
    omega
  have sev : p.lb (u^7*s.j^8) 0 → p.lb (u^7*s.j^8) 1 := by
    intro bound
    by_cases sn : s.j=0
    · left; simp [sn]
    right
    have d := bound.resolve_left (mul_ne_zero (pow_ne_zero 7 hu) (pow_ne_zero 8 sn))
    rw [p.mul (pow_ne_zero 7 hu) (pow_ne_zero 8 sn),p.pow hu,p.pow sn] at d ⊢
    omega
  have tot : ¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
      (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-4) := by
    have id : (u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
        (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8) = g s u := by
      unfold g c0 c1 c2 c3
      rw [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
      linear_combination u * CharTwo.two_eq_zero (R:=F)
    rw [id]; intro h; have := h.resolve_left hg; omega
  obtain ⟨H,M⟩ := components45 s u hu
  rw [hz,mul_zero] at H
  have mm := raise45 p _ _ _ _ _ _ _ _ u u1 (improve p (b:=0) a (by omega))
    ((u1.mul (improve p (b:=0) b (by omega))).weaken (by decide))
    (((p.power_lb hu 2).mul (improve p (b:=0) c (by omega))).weaken (by omega))
    (((p.power_lb hu 3).mul d).weaken (by omega))
    (((p.power_lb hu 4).mul (improve p (b:=-8) e (by omega))).weaken (by omega))
    (((p.power_lb hu 5).mul (improve p (b:=-8) t (by omega))).weaken (by omega))
    (((p.power_lb hu 6).mul (improve p (b:=-8) i (by omega))).weaken (by omega))
    (((p.power_lb hu 7).mul (improve p (b:=-8) j (by omega))).weaken (by omega))
    six sev tot hp H
  rw [M] at mm
  have lr := mm.div (pow_ne_zero 2 hu)
  rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hu),p.pow hu,us] at lr
  have d0 := (((p.power_lb hn 10).mul lr).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))).resolve_left nz
  rw [p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d0
  unfold psiV
  omega

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJRaise45

-- Source unit JRaise46.lean
section UnitOfJRaise46
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F)
private theorem remove46 {x y : F} {n : ℤ} (a : p.lb (x+y) n) (b : p.lb y n) : p.lb x n := by
  simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b

omit [CharP F 2] in
private theorem peel46 {x y : F} {n : ℤ} (a : p.lb (x*y) n)
    (b : ¬ p.lb x (-1)) : p.lb y (n+2) := by
  have xn : x ≠ 0 := fun h => b (Or.inl h)
  have xc : p.ord x < -1 := lt_of_not_ge (fun h => b (Or.inr h))
  by_cases z : y=0
  · exact Or.inl z
  have hh := a.resolve_left (mul_ne_zero xn z)
  rw [p.mul xn z] at hh
  right
  omega

private theorem raise46 (x0 x1 x2 x3 x4 x5 x6 x7 u : F) (hu : p.lb u 1)
    (h0 : p.lb x0 0) (h1 : p.lb x1 1) (h2 : p.lb x2 2) (h3 : p.lb x3 3)
    (h4 : p.lb x4 4) (h5 : p.lb x5 5) (h6 : p.lb x6 (-2)) (h7 : p.lb x7 (-1))
    (tot : ¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-1))
    (vp : VP45 x0 x1 x2 x3 x4 x5 x6 x7 u = 0) :
    p.lb (pM45 x0 x1 x2 x3 x6 x7) (-1) := by
  have odd : p.lb (x1+x3+x5+x7+u) (-1) :=
    ((((h1.weaken (by decide)).add (h3.weaken (by decide))).add
      (h5.weaken (by decide))).add h7).add (hu.weaken (by decide))
  have noR : ¬ p.lb (x0+x2+x4+x6) (-1) := fun h => tot (odd.add h)
  have no6 : ¬ p.lb x6 (-1) := fun h => noR ((((h0.weaken (by decide)).add
    (h2.weaken (by decide))).add (h4.weaken (by decide))).add h)
  have ht : p.lb (pT45 x0 x1 x2 x3 x4 x5 x6 x7) 0 :=
    ((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(0)) (by decide)).add
      (((h0.mul h0).mul h4).weaken (m:=(0)) (by decide))).add
      (((h0.mul h1).mul h1).weaken (m:=(0)) (by decide))).add
      (((h0.mul h2).mul h4).weaken (m:=(0)) (by decide))).add
      (((h0.mul h2).mul h6).weaken (m:=(0)) (by decide))).add
      (((h0.mul h3).mul h3).weaken (m:=(0)) (by decide))).add
      (((h0.mul h4).mul h6).weaken (m:=(0)) (by decide))).add
      (((h1.mul h1).mul h2).weaken (m:=(0)) (by decide))).add
      (((h1.mul h1).mul h4).weaken (m:=(0)) (by decide))).add
      (((h1.mul h1).mul h6).weaken (m:=(0)) (by decide))).add
      (((h2.mul h2).mul h2).weaken (m:=(0)) (by decide))).add
      (((h2.mul h2).mul h6).weaken (m:=(0)) (by decide))).add
      (((h2.mul h4).mul h6).weaken (m:=(0)) (by decide))).add
      (((h2.mul h7).mul h7).weaken (m:=(0)) (by decide))).add
      (((h3.mul h3).mul h6).weaken (m:=(0)) (by decide))).add
      (((h4.mul h7).mul h7).weaken (m:=(0)) (by decide)))
  have hk : p.lb (pK45 x0 x1 x2 x3 x4 x5 x6 x7) (-1) :=
    (((((((h0.mul h3).weaken (m:=(-1)) (by decide)).add
      ((h0.mul h7).weaken (m:=(-1)) (by decide))).add
      ((h1.mul h2).weaken (m:=(-1)) (by decide))).add
      ((h1.mul h6).weaken (m:=(-1)) (by decide))).add
      ((h2.mul h7).weaken (m:=(-1)) (by decide))).add
      ((h3.mul h6).weaken (m:=(-1)) (by decide)))
  rw [VP45_split,add_comm,pow_two (x0+x2+x4+x6),mul_assoc (x0+x2+x4+x6)] at vp
  have prod := remove46 p (n:=-2) (Or.inl vp)
    (((odd.power 2 (by decide)).mul ht).weaken (by decide))
  have pr := peel46 p (peel46 p prod noR) noR
  have hw : p.lb (pW45 x0 x1 x2 x3 x4 x5 x6 x7) 0 :=
    remove46 p (pr.weaken (by decide)) ((hu.mul hk).weaken (by decide))
  rw [show pW45 x0 x1 x2 x3 x4 x5 x6 x7 =
      x6*(x0*x6+x7*x7)+(x0*x0*x0+x0*x0*x2+x0*x0*x4+x0*x0*x6+x0*x1*x1+x0*x3*x5+x0*x3*x7+x0*x5*x7+x1*x1*x4+x1*x2*x5+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x1*x5*x6+x2*x2*x4+x2*x2*x6+x2*x5*x7+x2*x6*x6+x2*x7*x7+x3*x4*x7+x3*x5*x6) by unfold pW45; ring] at hw
  have sub := remove46 p (n:=-2) (hw.weaken (by decide)) ((((((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-2)) (by decide)).add
      (((h0.mul h0).mul h2).weaken (m:=(-2)) (by decide))).add
      (((h0.mul h0).mul h4).weaken (m:=(-2)) (by decide))).add
      (((h0.mul h0).mul h6).weaken (m:=(-2)) (by decide))).add
      (((h0.mul h1).mul h1).weaken (m:=(-2)) (by decide))).add
      (((h0.mul h3).mul h5).weaken (m:=(-2)) (by decide))).add
      (((h0.mul h3).mul h7).weaken (m:=(-2)) (by decide))).add
      (((h0.mul h5).mul h7).weaken (m:=(-2)) (by decide))).add
      (((h1.mul h1).mul h4).weaken (m:=(-2)) (by decide))).add
      (((h1.mul h2).mul h5).weaken (m:=(-2)) (by decide))).add
      (((h1.mul h2).mul h7).weaken (m:=(-2)) (by decide))).add
      (((h1.mul h3).mul h4).weaken (m:=(-2)) (by decide))).add
      (((h1.mul h3).mul h6).weaken (m:=(-2)) (by decide))).add
      (((h1.mul h4).mul h7).weaken (m:=(-2)) (by decide))).add
      (((h1.mul h5).mul h6).weaken (m:=(-2)) (by decide))).add
      (((h2.mul h2).mul h4).weaken (m:=(-2)) (by decide))).add
      (((h2.mul h2).mul h6).weaken (m:=(-2)) (by decide))).add
      (((h2.mul h5).mul h7).weaken (m:=(-2)) (by decide))).add
      (((h2.mul h6).mul h6).weaken (m:=(-2)) (by decide))).add
      (((h2.mul h7).mul h7).weaken (m:=(-2)) (by decide))).add
      (((h3.mul h4).mul h7).weaken (m:=(-2)) (by decide))).add
      (((h3.mul h5).mul h6).weaken (m:=(-2)) (by decide)))
  have lead : p.lb (x0*x6+x7*x7) 0 := peel46 p sub no6
  rw [show pM45 x0 x1 x2 x3 x6 x7 =
      (x0*x6+x7*x7)+(x0*x2+x0*x3+x0*x7+x1*x2+x1*x3+x1*x6+x1*x7+x2*x2+x2*x6+x2*x7+x3*x6+x3*x7) by unfold pM45; ring]
  exact (lead.weaken (by decide)).add (((((((((((((h0.mul h2).weaken (m:=(-1)) (by decide)).add
      ((h0.mul h3).weaken (m:=(-1)) (by decide))).add
      ((h0.mul h7).weaken (m:=(-1)) (by decide))).add
      ((h1.mul h2).weaken (m:=(-1)) (by decide))).add
      ((h1.mul h3).weaken (m:=(-1)) (by decide))).add
      ((h1.mul h6).weaken (m:=(-1)) (by decide))).add
      ((h1.mul h7).weaken (m:=(-1)) (by decide))).add
      ((h2.mul h2).weaken (m:=(-1)) (by decide))).add
      ((h2.mul h6).weaken (m:=(-1)) (by decide))).add
      ((h2.mul h7).weaken (m:=(-1)) (by decide))).add
      ((h3.mul h6).weaken (m:=(-1)) (by decide))).add
      ((h3.mul h7).weaken (m:=(-1)) (by decide)))

private theorem Mexp46 (x0 x1 x2 x3 x6 x7 : F) :
    (x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2 = pM45 x0 x1 x2 x3 x6 x7 := by
  unfold pM45
  linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3*x3+x3*x7)

variable (s : Coeff F) (u : F)
private theorem components46 :
    pM45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8) =
      u^2*raw s u := by
  rw [← Mexp46]
  unfold raw g2 g3 c2 c3 lowPart
  rw [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring

/-- At a simple third-order site, the leading term of the degree-five expression
   would be the product of the sixth coordinate cubed and the leading minor. -/
theorem three46 {A f : F} (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0)
    (hn : A≠0) (az : p.ord A=0) (fn : f≠0)
    (hf : g s u=u/f) (unit : p.ord f=3)
    (hp : rawP45 s u=0)
    (nz : psiV s u A≠0) : -3 ≤ p.ord (psiV s u A) := by
  have gp : p.ord (g s u)= -2 := by rw [hf,p.div hu fn,us,unit]; omega
  have u1 : p.lb u 1 := Or.inr us.ge
  have xx : p.lb (g (plusOne s) u) (-2) := by
    rw [shift_g]
    have gg : p.lb (g s u) (-2) := Or.inr gp.ge
    exact gg.add (u1.weaken (by decide))
  obtain ⟨a,b,c,d,e,t,i,j⟩ := p.weight_lower (plusOne s) u hu (Or.inl us) (-2) xx
  simp only [plusOne] at a b c d e t i j
  have tot : ¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
      (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-1) := by
    have id : (u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
        (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8) = g s u := by
      unfold g c0 c1 c2 c3
      rw [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
      linear_combination u * CharTwo.two_eq_zero (R:=F)
    rw [id]; intro h; have := h.resolve_left hg; omega
  have mm := raise46 p _ _ _ _ _ _ _ _ u u1 (improve p (b:=0) a (by omega))
    ((u1.mul (improve p (b:=0) b (by omega))).weaken (by decide))
    (((p.power_lb hu 2).mul (improve p (b:=0) c (by omega))).weaken (by omega))
    (((p.power_lb hu 3).mul (improve p (b:=0) d (by omega))).weaken (by omega))
    (((p.power_lb hu 4).mul (improve p (b:=0) e (by omega))).weaken (by omega))
    (((p.power_lb hu 5).mul (improve p (b:=0) t (by omega))).weaken (by omega))
    (((p.power_lb hu 6).mul (improve p (b:=-8) i (by omega))).weaken (by omega))
    (((p.power_lb hu 7).mul (improve p (b:=-8) j (by omega))).weaken (by omega))
    tot hp
  rw [components46] at mm
  have lr := mm.div (pow_ne_zero 2 hu)
  rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hu),p.pow hu,us] at lr
  have d0 := (((p.power_lb hn 10).mul lr).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))).resolve_left nz
  rw [p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d0
  unfold psiV
  omega

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJRaise46

-- Source unit JENative45.lean
section UnitOfJENative45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial B6407NativePlace Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

local notation "φ" => algebraMap F[X] E

/-- Both exceptional identities refer to the same eighth-power decomposition. -/
def Trial.ZeroE45 (J e : F[X]) (f : E) : Prop :=
  ∃ s : Coeff E, g s (φ J / φ e) = (φ J / φ e)/f ∧
    jet45 s (φ J / φ e) (φ ((J*e).derivative))=0 ∧
    jetP45 s (φ J / φ e) (φ ((J*e).derivative))=0

def Trial.HigherE45 (k : Trial) (m b ν T : ℤ) : Prop :=
  Higher42 k m b ν T ∧
  (k=.psi → m=1 → (b=6 → 0≤T) ∧ (b=3 → -3≤T)) ∧
  (k=.psi → m=1 → b=0 → (2≤ν → 1≤T) ∧ (3≤ν → 6≤T)) ∧
  (k=.aux → m=1 → b=0 → 3≤ν → 7≤T)

theorem Trial.HigherE45.forget {k : Trial} {m b ν T : ℤ}
    (h : HigherE45 k m b ν T) : HigherE45 k m b 0 T :=
  ⟨Higher42.forget h.1,h.2.1,fun _ _ _ => by omega,fun _ _ _ => by omega⟩

theorem Trial.native_certificateE45 (J e : F[X]) (hJ : J ≠ 0) (he : e ≠ 0)
    (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → (e.rootMultiplicity x : ℤ)=0)
    (f : E) (fn : f ≠ 0) (f1 : f+1 ≠ 0) (fd : rationalDerivative f ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y)
    (deg : e.natDegree ≤ J.natDegree) (zeros : ZeroE45 J e f) :
    ∃ (mode : Branch) (jet : E), jet ≠ 0 ∧ H*spatialDegree jet ≤ Price mode Z Y ∧
      (∀ x : F, FifthJet.Local mode (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1))
        (ord x (rationalDerivative f / f)) (ord x jet) ∧ (1 ≤ (e.rootMultiplicity x : ℤ) → 0 ≤ ord x jet)) ∧
    ∃ (d : Trial) (w : E), w ≠ 0 ∧
      2*H*spatialDegree w ≤ d.price42 Z Y
        (H*(spatialDegree f - 4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) ∧
      (∀ x : F, Trial.HigherE45 d (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1)) (ord x w) ∧
        (d=.psi → (J.rootMultiplicity x : ℤ)=0 → 0<(e.rootMultiplicity x:ℤ) → min 0 (ord x f) ≤ ord x w)) ∧
    ∃ (r : E), r ≠ 0 ∧ 4*H*spatialDegree r ≤ 3*(8*Z+Y) ∧
      (mode ≠ .z → d = .skip → ∀ x : F, Skip41 (J.rootMultiplicity x : ℤ) (ord x f)
        (ord x (f+1)) (ord x r)) := by
  obtain ⟨mode,jet,jetNZ,jetCap,jetLocal⟩ :=
    native_certificate39 J e hJ he ha cop f fn fd H Z Y hh hz hy cap
  have one : spatialDegree (1:E)=0 := by
    have := one_zero (infinity F)
    change -spatialDegree (1:E)=0 at this
    omega
  have trivialCap : 4*H*spatialDegree (1:E) ≤ 3*(8*Z+Y) := by rw [one,mul_zero,hz]; positivity
  obtain ⟨d,N⟩ := native_exists F
  have hx : ∀ P : F[X], P ≠ 0 → φ P ≠ 0 := fun P hp =>
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
  have ip (a : F[X]) : (infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
    congrArg Neg.neg (spatialDegree_algebraMap a)
  have ep (x : F) (a : F[X]) : (finite x).ord (φ a) = (a.rootMultiplicity x : ℤ) :=
    ord_algebraMap x a
  let u := φ J / φ e
  let A := φ ((J*e).derivative)
  have hn : A ≠ 0 := hx _ ha
  have un : u ≠ 0 := div_ne_zero (hx J hJ) (hx e he)
  obtain ⟨du,ns⟩ := N.ratio_nonzero J e (hx e he) ha
  obtain ⟨s,gs,vg,vp⟩ := zeros
  have hs : u/f=g s u := gs.symm
  have hG : tri45 s u = 0 := by
    by_contra ht
    exact (div_ne_zero (mul_ne_zero (pow_ne_zero 21 hn) ht) (pow_ne_zero 3
      (show g s u≠0 by rw [←hs];exact div_ne_zero un fn))) vg
  have hP : rawP45 s u = 0 := by
    by_contra ht
    exact (div_ne_zero (mul_ne_zero (pow_ne_zero 15 hn) ht) (mul_ne_zero (pow_ne_zero 9 un)
      (pow_ne_zero 5 (show g s u≠0 by rw [←hs];exact div_ne_zero un fn)))) vp
  have hg : g s u ≠ 0 := by rw [← hs]; exact div_ne_zero un fn
  let P := (8*Z+Y)/(4*H)
  have hp : 2*(e.natDegree:ℤ) ≤ P := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mpr
    rw [hz]
    linarith
  have cap' (i : ℕ) : ((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ P := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mpr
    rw [mul_comm]
    exact cap i
  have cost : P*(4*H) ≤ 8*Z+Y :=
    (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mp (le_refl P)
  obtain ⟨q1,q2⟩ := N.global_jet39 (infinity F) rational_square_parity ip s J e
    (hx J hJ) (hx e he) hg P hp deg cap'
  have localcap (x : F) := N.finite_jet39 (finite x) rational_square_parity x (ep x)
    s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
    f fn f1 hs.symm
  have multi42 (x : F) := N.finite_multiple42 (finite x) rational_square_parity x (ep x)
    s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
    f fn f1 hs.symm
  have good (x : F) (hm : (finite x).ord (φ J) = 1) :
      (finite x).ord A=0 ∧ (finite x).ord u=1 ∧ (finite x).ord (φ e)=0 := by
    have ep0 : (finite x).ord (φ e)=0 := by rw [ep]; rw [ep] at hm; exact cop x hm
    obtain ⟨ao,us,_⟩ := (N.finite_jet_cap (finite x) rational_square_parity x (ep x)
      s J e (hx J hJ) (hx e he) hn hg).2.2.2.2.2.2 hm ep0
    exact ⟨ao,us,ep0⟩
  by_cases z : raw s u=0
  · by_cases az : alt s u=0
    · have skipInfo : 2*H*spatialDegree (1:E) ≤ Trial.price42 .skip Z Y (H*(spatialDegree f -
          4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) := by rw [one,mul_zero]; exact le_refl _
      have skipLocal : ∀ x : F, Trial.HigherE45 .skip (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1))
          (ord x (1:E)) ∧ (Trial.skip=Trial.psi → (J.rootMultiplicity x : ℤ)=0 →
            0<(e.rootMultiplicity x:ℤ) → min 0 (ord x f) ≤ ord x (1:E)) := by
        intro x
        rw [← ep x J]
        exact ⟨⟨⟨one_zero (finite x),(localcap x).2.2 az⟩,
          (fun h => by cases h),(fun h => by cases h),fun h => by cases h⟩,fun h => by cases h⟩
      by_cases null : g2 s u=0
      · have null3 : g3 s u=0 := by
          unfold raw at z
          rw [null,zero_mul,add_zero] at z
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
        have dd : determinant s u=0 := by unfold determinant; rw [null,null3,mul_zero,mul_zero,add_zero]
        refine ⟨.z,1,one_ne_zero,by rw [one,mul_zero];exact le_refl _,?_,
          .skip,1,one_ne_zero,skipInfo,skipLocal,1,one_ne_zero,trivialCap,fun h => False.elim (h rfl)⟩
        intro x
        have h1 : ord x (1:E)=0 := one_zero (finite x)
        refine ⟨⟨h1,?_⟩,fun _ => h1.ge⟩
        intro hm
        have hd : (nativeDerivative F).dx (φ X) = 1 := by
          change rationalDerivative (φ X) = 1
          rw [rationalDerivative_algebraMap,derivative_X,map_one]
        have heq : d.d1 f = rationalDerivative f :=
          N.d1_eq rational_square_parity (nativeDerivative F) hd f
        have pair : d.d1 (u*g s u)/(u*g s u) = rationalDerivative f/f := by
          have hh : u*g s u*f=u^2 := by rw[←hs]; field_simp
          have h := congrArg d.d1 hh
          rw [d.m1,d.sq1, heq] at h
          apply (div_eq_div_iff (mul_ne_zero un hg) fn).mpr
          linear_combination h - CharTwo.two_eq_zero (R:=E)*(u*g s u*rationalDerivative f)
        have hl := d.rules.normalized_log s u
        change d.d1 (u*g s u)/(u*g s u) = _ at hl
        rw [pair] at hl
        have hd' : g s u + u*g1 s u ≠ 0 := by
          intro h
          rw [h,zero_div,mul_zero] at hl
          exact div_ne_zero fd fn hl
        rw [hl]
        have unit := (N.finite_jet_cap (finite x) rational_square_parity x (ep x) s J e
          (hx J hJ) (hx e he) hn hg).2.2.2.2.2.2
        obtain ⟨_,us,ds⟩ := unit (by rw [ep];exact hm) (by rw [ep];exact cop x hm)
        exact zero_local (finite x) s u un du us ds hg dd hd'
      · have tw : t2 s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) null) hg
        refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.skip,1,one_ne_zero,skipInfo,skipLocal,
          t2 s u A,tw,?_,?_⟩
        · have high : -3*P ≤ -spatialDegree (t2 s u A) :=
            (N.global_jet41 (infinity F) rational_square_parity ip s J e
              (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
          linarith only [mul_le_mul_of_nonneg_left high hh.le,cost]
        · intro _ _ x
          rw [←ep x J]
          exact N.finite_jet41 (finite x) rational_square_parity x (ep x)
            s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
            f fn f1 hs.symm az tw
    · have wn : auxV s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 6 hn) az)
        (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 hg))
      have nn : g2 s u ≠ 0 := by
        intro null
        have null3 : g3 s u=0 := by
          unfold raw at z
          rw [null,zero_mul,add_zero] at z
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
        apply az
        rw [alt_eq,null,null3]
        ring
      have tw : t2 s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) nn) hg
      refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.aux,auxV s u A*t2 s u A,mul_ne_zero wn tw,
        ?_,?_,1,one_ne_zero,trivialCap,fun _ h => by cases h⟩
      · have high : -6*P ≤ -spatialDegree (auxV s u A) := q2.resolve_left wn
        have hi : -3*P ≤ -spatialDegree (t2 s u A) :=
          (N.global_jet41 (infinity F) rational_square_parity ip s J e
            (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
        change 2*H*spatialDegree (auxV s u A*t2 s u A) ≤ 36*Z+5*Y
        rw [spatialDegree_mul wn tw]
        linarith only [mul_le_mul_of_nonneg_left high hh.le,mul_le_mul_of_nonneg_left hi hh.le,cost,hy]
      · intro x
        rw [← ep x J]
        have two := N.finite_two42 (finite x) rational_square_parity x (ep x)
          s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
          f fn f1 hs.symm tw
        refine ⟨⟨⟨(finite x).ord (auxV s u A),(finite x).ord (t2 s u A),
          (finite x).mul wn tw,(localcap x).2.1 z wn,?_,two⟩,
          (fun h => by cases h),(fun h => by cases h),?_⟩,fun h => by cases h⟩
        · intro hm _
          exact ((multi42 x hm).2.resolve_left wn)
        · intro _ hm hb hv
          obtain ⟨ao,us,_⟩ := good x hm
          have stronger := (improved_simple45 (finite x) s u un us hg hn ao fn f1 hs.symm hb).2 wn hv
          have gain : 3≤(finite x).ord (t2 s u A) := ((two.2.2 hm).2.2 hb).2 hv
          change 7≤(finite x).ord (auxV s u A*t2 s u A)
          rw [(finite x).mul wn tw]
          exact add_le_add stronger gain
  · have wn : psiV s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 10 hn) z)
      (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 hg))
    have den := pow_ne_zero 6 (hx e he)
    refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.psi,psiV s u A / (φ e)^6,div_ne_zero wn den,?_,?_,1,one_ne_zero,trivialCap,fun _ h => by cases h⟩
    · have high : -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
          ≤ -spatialDegree (psiV s u A) := q1.resolve_left wn
      have uf : u/g s u=f := by rw [←hs]; exact div_div_cancel₀ un
      have us : (infinity F).ord u = -(J.natDegree:ℤ)+(e.natDegree:ℤ) := by
        unfold u
        rw [(infinity F).div (hx J hJ) (hx e he),ip,ip]; omega
      rw [uf,us] at high
      change -10*P+min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
        ≤ -spatialDegree (psiV s u A) at high
      have sub : -spatialDegree (psiV s u A/(φ e)^6)= -spatialDegree (psiV s u A)+6*(e.natDegree:ℤ) := by
        change (infinity F).ord (psiV s u A/(φ e)^6)= (infinity F).ord (psiV s u A)+6*(e.natDegree:ℤ)
        rw [(infinity F).div wn den,(infinity F).pow (hx e he),ip]
        norm_num
      simp only [Trial.price42]
      rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
      · rw [min_eq_left v] at high
        linarith only [mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
          le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
      · rw [min_eq_right v] at high
        linarith only [mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
          le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
    · intro x
      rw [←ep x J]
      rw [←ep x e]
      change Trial.HigherE45 .psi _ _ _ ((finite x).ord _) ∧ (_ → _ → _ → _ ≤ (finite x).ord _)
      rw [(finite x).div wn den,(finite x).pow (hx e he)]
      norm_num only [Nat.cast_ofNat]
      refine ⟨⟨⟨((localcap x).1 wn).1,?_⟩,?_,?_,fun h => by cases h⟩,
        fun _ => ((localcap x).1 wn).2⟩
      · intro hm _
        exact le_sub_iff_add_le.mpr ((multi42 x hm).1.resolve_left wn)
      · intro _ hm
        obtain ⟨ao,us,ev⟩ := good x hm
        rw [ev,mul_zero,sub_zero]
        exact ⟨fun hb => six45 (finite x) s u un us hg hn ao fn hs.symm hb hG hP wn,
          fun hb => three46 (finite x) s u un us hg hn ao fn hs.symm hb hP wn⟩
      · intro _ hm hb
        obtain ⟨ao,us,ev⟩ := good x hm
        rw [ev,mul_zero,sub_zero]
        exact (improved_simple45 (finite x) s u un us hg hn ao fn f1 hs.symm hb).1 wn

end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJENative45

-- Source unit JPNative45.lean
section UnitOfJPNative45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial B6407NativePlace Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

local notation "φ" => algebraMap F[X] E

def Trial.ExtraP45 (J e : F[X]) (f : E) (H Z Y δ : ℤ) : Prop :=
  ∃ v : E, v≠0 ∧ 4*H*spatialDegree v ≤ 15*(8*Z+Y)+8*max 0 δ ∧
    ∀ x : F, TableP45 (J.rootMultiplicity x : ℤ) (e.rootMultiplicity x : ℤ)
      (ord x f) (ord x (f+1)) (ord x v)

theorem Trial.native_certificateP45 (J e : F[X]) (hJ : J ≠ 0) (he : e ≠ 0)
    (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → (e.rootMultiplicity x : ℤ)=0)
    (f : E) (fn : f ≠ 0) (f1 : f+1 ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y)
    (deg : e.natDegree ≤ J.natDegree) (gate : Zero45 J e f) (res : ¬ZeroE45 J e f) :
    ExtraP45 J e f H Z Y (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) := by
  obtain ⟨d,N⟩ := native_exists F
  have hx : ∀ P : F[X], P ≠ 0 → φ P ≠ 0 := fun P hp =>
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
  have ip (a : F[X]) : (infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
    congrArg Neg.neg (spatialDegree_algebraMap a)
  have ep (x : F) (a : F[X]) : (finite x).ord (φ a) = (a.rootMultiplicity x : ℤ) :=
    ord_algebraMap x a
  let u := φ J / φ e
  let A := φ ((J*e).derivative)
  have hn : A ≠ 0 := hx _ ha
  have un : u ≠ 0 := div_ne_zero (hx J hJ) (hx e he)
  obtain ⟨du,ns⟩ := N.ratio_nonzero J e (hx e he) ha
  obtain ⟨s,hs',gzero⟩ := gate
  have hs : u/f=g s u := hs'.symm
  have hg : g s u ≠ 0 := by rw [← hs]; exact div_ne_zero un fn
  let P := (8*Z+Y)/(4*H)
  have hp : 2*(e.natDegree:ℤ) ≤ P := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mpr
    rw [hz]
    linarith
  have cap' (i : ℕ) : ((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ P := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mpr
    rw [mul_comm]
    exact cap i
  have cost : P*(4*H) ≤ 8*Z+Y :=
    (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mp (le_refl P)
  by_cases z : jetP45 s u A=0
  · exact False.elim (res ⟨s,hs.symm,gzero,z⟩)
  have tzero : tri45 s u = 0 := by
    change jet45 s u A=0 at gzero
    unfold jet45 at gzero
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp gzero).resolve_right (pow_ne_zero 3 hg))).resolve_left (pow_ne_zero 21 hn)
  refine ⟨jetP45 s u A,z,?_,?_⟩
  · have q1 := N.global_jetP45 (infinity F) rational_square_parity ip s J e
      (hx J hJ) (hx e he) hg P hp deg cap'
    have high : -15*P+2*min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
        ≤ -spatialDegree (jetP45 s u A) := q1.resolve_left z
    have uf : u/g s u=f := by rw [←hs]; exact div_div_cancel₀ un
    have us : (infinity F).ord u = -(J.natDegree:ℤ)+(e.natDegree:ℤ) := by
      unfold u
      rw [(infinity F).div (hx J hJ) (hx e he),ip,ip]; omega
    rw [uf,us] at high
    change -15*P+2*min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
      ≤ -spatialDegree (jetP45 s u A) at high
    rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
    · rw [min_eq_left v] at high
      linarith only [mul_le_mul_of_nonneg_left high hh.le,cost,
        le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
    · rw [min_eq_right v] at high
      linarith only [mul_le_mul_of_nonneg_left high hh.le,cost,
        le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  · intro x
    rw [←ep x J,←ep x e]
    exact N.finite_jetP45 (finite x) rational_square_parity x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
      f fn f1 hs.symm tzero z

end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJPNative45
