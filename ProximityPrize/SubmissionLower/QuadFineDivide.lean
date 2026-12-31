import ProximityPrize.SubmissionLower.QuadFineClash
import ProximityPrize.SubmissionLower.QuadFineCompare
import ProximityPrize.SubmissionLower.QuadFinePack
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
section
open Polynomial Vertical
section
open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)
variable {k K : Type} [Field k] [Field K] {P Q : Form k}
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
def sensor (P : Form k) : Form k :=
  if degreeOf 2 P ≤ 2 then 1 else pderiv 2 (pderiv 2 (pderiv 2 P))

section
open MvPolynomial
private theorem down (i j : Fin 4) (P : Form k) :
    degreeOf i (pderiv j P) ≤ degreeOf i P := by
  refine degreeOf_le_iff.mpr fun m hm => ?_
  have h := mem_support_iff.mp hm
  rw [coeff_pderiv] at h
  have hh := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h))
  rw [Finsupp.add_apply] at hh
  exact (Nat.le_add_right ..).trans hh

private theorem lower (P : Form k) :
    degreeOf 2 (pderiv 2 P) ≤ degreeOf 2 P - 1 := by
  refine degreeOf_le_iff.mpr fun m hm => ?_
  have h := mem_support_iff.mp hm
  rw [coeff_pderiv] at h
  have hh := monomial_le_degreeOf 2 (mem_support_iff.mpr (left_ne_zero_of_mul h))
  rw [Finsupp.add_apply,Finsupp.single_eq_same] at hh
  omega

private theorem back [CharP k 2130706433] (h : degreeOf 2 P ≤ 30) (hP : 0 < degreeOf 2 P) :
    pderiv 2 P ≠ 0 ∧ degreeOf 2 P ≤ degreeOf 2 (pderiv 2 P)+1 := by
  have hb (m : Fin 4 →₀ ℕ) (hm : m ∈ P.support) (hn : 1 ≤ m 2) :
      ∃ n ∈ (pderiv 2 P).support, m 2 = n 2 + 1 := by
    let n := m - Finsupp.single 2 1
    have hn' : n + Finsupp.single 2 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hn)
    have eq : m 2 = n 2 + 1 := by
      simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
        congrArg (fun f : Fin 4 →₀ ℕ => f 2) hn'.symm
    refine ⟨n,mem_support_iff.mpr ?_,eq⟩
    rw [coeff_pderiv,hn',←Nat.cast_add_one,←eq]
    refine mul_ne_zero (mem_support_iff.mp hm) ?_
    rw [Ne,CharP.cast_eq_zero_iff k 2130706433]
    have := (monomial_le_degreeOf 2 hm).trans h
    intro hd
    have := Nat.le_of_dvd hn hd
    omega
  constructor
  · have hnot : ¬ degreeOf 2 P ≤ 0 := by omega
    rw [degreeOf_le_iff] at hnot
    push Not at hnot
    obtain ⟨m,hm,hn⟩ := hnot
    obtain ⟨n,hn,_⟩ := hb m hm hn
    intro h₀
    simp [h₀] at hn
  refine degreeOf_le_iff.mpr fun m hm => ?_
  by_cases h₀ : m 2=0
  · omega
  obtain ⟨n,hn,he⟩ := hb m hm (by omega)
  exact he.le.trans (Nat.add_le_add_right (monomial_le_degreeOf 2 hn) _)

theorem sensor_bounds [CharP k 2130706433] (P : Form k)
    (h₁ : degreeOf 1 P ≤ 85) (h₂ : degreeOf 2 P ≤ 30) (h₃ : degreeOf 3 P ≤ 359) :
    sensor P ≠ 0 ∧ degreeOf 3 (sensor P) ≤ 359 ∧ degreeOf 1 (sensor P) ≤ 500 := by
  unfold sensor
  split
  · simp
  have h₂' := (down 2 2 P).trans h₂
  have h₂'' := (down 2 2 _).trans h₂'
  obtain ⟨_,hu⟩ := back h₂ (by omega)
  obtain ⟨_,hv⟩ := back h₂' (by omega)
  exact ⟨(back h₂'' (by omega)).1,
    (down 3 2 _).trans ((down 3 2 _).trans ((down 3 2 _).trans h₃)),
    (down 1 2 _).trans ((down 1 2 _).trans ((down 1 2 _).trans (h₁.trans (by decide))))⟩

private theorem side_degree (P : Form k) : degreeOf 2 (Rank.side P) ≤ 1+degreeOf 2 P := by
  apply (degreeOf_add_le ..).trans
  refine max_le ((down 2 0 _).trans (Nat.le_add_left ..)) ((degreeOf_mul_le ..).trans ?_)
  rw [degreeOf_X_self]
  exact Nat.add_le_add_left (down 2 1 _) _

theorem jet_degree (hP : degreeOf 2 P ≤ 2) (hQ : degreeOf 2 Q = 0) :
    degreeOf 2 (Ray.chartJetFull P Q) ≤ 3 := by
  have hzero : pderiv 2 Q=0 := by
    exact pderiv_eq_zero_of_notMem_vars (fun h => mem_vars_iff_degreeOf_ne_zero.mp h hQ)
  rw [Ray.chartJetFull,Ray.chartJet,hzero,mul_zero,sub_zero]
  have hpq := (degreeOf_mul_le 2 P Q).trans (Nat.add_le_add hP hQ.le)
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le ?_ ?_)) ?_)
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_pow_le ..)
      (side_degree _)).trans (by omega))
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add hpq (lower _)).trans (by omega))
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add hpq (side_degree _)).trans (by omega))
end

theorem sensor_grade {ι : k →+* K} {ξ y x s : K}
    (hs : eval₂Hom ι ![ξ,y,x,s] (sensor P)≠0)
    (hd : (curve ι ξ y 0 s P).natDegree≤2) : degreeOf 2 P≤2 := by
  by_contra! hn
  apply hs
  rw [sensor,if_neg (by omega),←add_zero x,←curve_eval,curve_diff,curve_diff,curve_diff]
  have h₁ := natDegree_derivative_le (curve ι ξ y 0 s P)
  have h₂ := natDegree_derivative_le (curve ι ξ y 0 s P).derivative
  rw [derivative_of_natDegree_zero (by omega),eval_zero]

end
section
variable {K : Type} [Field K] {c : Coef K[X]} {r : Roots c}
  {p q : Point c} {τ : K →+* K} {d x : K}
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
private theorem ray_nonzero {U V : K[X]} (hu : U.natDegree=1) (hv : V.natDegree=1)
    (he : U.eval x=V.eval x) (hn : ¬∃m:K,V=C m*U) : U.eval x ≠ 0 := by
  intro hz
  obtain ⟨u,hu',a,hu₀⟩ := natDegree_eq_one.mp hu
  obtain ⟨v,_,b,hv₀⟩ := natDegree_eq_one.mp hv
  rw [←hu₀,←hv₀,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_C,eval_C,eval_X] at he
  rw [←hu₀,eval_add,eval_mul,eval_C,eval_C,eval_X] at hz
  have ha : a= -(u*x) := by linear_combination hz
  have hb : b= -(v*x) := by linear_combination hz - he
  apply hn
  refine ⟨v/u,?_⟩
  have hg : C (v/u)*C u = C v := by rw [←map_mul,div_mul_cancel₀ _ hu']
  rw [←hu₀,←hv₀,ha,hb,map_neg,map_neg,map_mul,map_mul,←hg]
  ring

theorem Clash.reduce (f : Clash r p q τ d x)
    (h₀ : c.E.natDegree≤1)
    (hd : d≠0) (hE : c.E.map τ=C d*c.E)
    (hs : c.E.natDegree=0 → 2≤f.A.natDegree → 2≤f.B.natDegree → False)
    (hl : c.E.natDegree=1 → c.E ∣ f.B) :
    ∃ U V : K[X], U.natDegree=1 ∧ V.natDegree=1 ∧ U.eval x=V.eval x ∧
      U.eval x≠0 ∧ (¬∃ m:K, V=C m*U) ∧ f.A*V=f.A'*U ∧ f.B*U=f.B'*V := by
  have he : f.A*f.B=f.A'*f.B' := f.left.1.trans f.right.1.symm
  have ha := f.degA
  have hb := f.degB
  obtain ⟨ha₀,hb₀,hsum⟩ := f.order
  by_cases ha₁ : f.A.natDegree=1
  · have ha₁' : f.A'.natDegree=1 := ha.symm.trans ha₁
    exact ⟨f.A,f.A',ha₁,ha₁',f.meetA,ray_nonzero ha₁ ha₁' f.meetA f.altA,f.altA,
      mul_comm _ _,by rw [mul_comm,he,mul_comm]⟩
  have hr : ∃ Y : K[X], Y∣f.B ∧ Y∣f.B' ∧ Y.natDegree+1=f.B.natDegree := by
    by_cases hb₁ : f.B.natDegree=1
    · exact ⟨1,one_dvd _,one_dvd _,by simp [hb₁]⟩
    have hw : c.E.natDegree=1 := by
      by_contra hn
      exact hs (by omega) (by omega) (by omega)
    refine ⟨c.E,hl hw,?_,by omega⟩
    obtain ⟨L,hL⟩ := hl hw
    have h := congrArg (Polynomial.map τ) hL
    rw [f.shiftB,Polynomial.map_mul,hE] at h
    have hi : C (d^2)⁻¹ * C (d^2)=1 := by rw [←map_mul,inv_mul_cancel₀ (pow_ne_zero 2 hd),map_one]
    refine ⟨C (d^2)⁻¹*C d*L.map τ,?_⟩
    calc
      f.B' = C (d^2)⁻¹ * (C (d^2)*f.B') := by rw [←mul_assoc,hi,one_mul]
      _ = _ := by rw [h]; ring
  obtain ⟨Y,⟨V,hV⟩,⟨U,hU⟩,hy⟩ := hr
  have hn := f.nonzero.2
  have hn' : f.B' ≠ 0 := by intro e; exact f.altB ⟨0,by simp [e]⟩
  have hY : Y ≠ 0 := left_ne_zero_of_mul (show Y*V≠0 from hV ▸ hn)
  have hu := right_ne_zero_of_mul (show Y*U≠0 from hU ▸ hn')
  have hv := right_ne_zero_of_mul (show Y*V≠0 from hV ▸ hn)
  rw [hV,hU,natDegree_mul hY hv,natDegree_mul hY hu] at hb
  rw [hV,natDegree_mul hY hv] at hy
  have hu₁ : U.natDegree=1 := by omega
  have hv₁ : V.natDegree=1 := by omega
  have hA : f.A*V=f.A'*U := by
    apply mul_left_cancel₀ hY
    rw [mul_left_comm,←hV,mul_left_comm Y,←hU,he]
  have hB : f.B*U=f.B'*V := by rw [hV,hU];ring
  have hne : ¬∃m:K,V=C m*U := by
    rintro ⟨m,hm⟩
    refine f.altA ⟨m,mul_right_cancel₀ hu ?_⟩
    rw [←hA,hm];ring
  have hvx : U.eval x=V.eval x := by
    by_cases ha : f.A.eval x=0
    · have hbx : f.B.eval x≠0 := fun h => f.simple (ha.trans h.symm)
      apply mul_left_cancel₀ hbx
      rw [←eval_mul,hB,eval_mul,←f.meetB]
    apply mul_left_cancel₀ ha
    rw [←eval_mul (p:=f.A) (q:=V),hA,eval_mul,←f.meetA]
  exact ⟨U,V,hu₁,hv₁,hvx,ray_nonzero hu₁ hv₁ hvx hne,hne,hA,hB⟩

end
end
section
set_option backward.isDefEq.respectTransparency false
open FormalFlow Polynomial Vertical
open MvPolynomial (eval₂Hom)
variable {k K : Type} [Field k] [Field K] {ι : k →+* K} {ξ y s x : K} {σ : k →+* k}
  {τ : K →+* K} {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ι₀" => (algebraMap K[X] L)
local notation "D₀" => (Label.strand ι ξ y 0 Q)
local notation "c₀" => (coef H (curve ι ξ y 0 0))
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
theorem Contest.ratio [CharP K 2130706433] (c : Contest ι ξ y s x σ τ P Q H)
    (hsensor : eval₂Hom ι ![ξ,y,c.v,s] (sensor P) ≠ 0) :
    ∃ U V : K[X], U.natDegree=1 ∧ V.natDegree=1 ∧ U.eval x=V.eval x ∧
      U.eval x≠0 ∧ (¬∃ m:K, V=C m*U) ∧ c.f.A*V=c.f.A'*U ∧ c.f.B*U=c.f.B'*V := by
  let V := C (ι₀ D₀)⁻¹*generic ι ξ y P
  let W := C (ι₀ D₀)⁻¹^3*generic ι ξ y (Ray.chartJetFull P Q)
  have hN : goldN ι ξ y P Q H = c.r.D.map cc + c.f.A.map cc * C c.l + c.f.B.map cc * C c.l⁻¹ :=
    c.rep.1.1
  have hY : goldY ι ξ y P Q H =
      (goldN ι ξ y P Q H - c.r.w.map cc)*(c.f.A.map cc * C c.l - c.f.B.map cc * C c.l⁻¹) :=
    c.rep.1.2
  have hv : goldN ι ξ y P Q H = (c₀).e.map cc^2*V := rfl
  have hw : goldY ι ξ y P Q H =
      (c₀).e.map cc^3*(2*(c₀).E.map cc*W+((c₀).e.map cc*V^2+(c₀).p.map cc*V+(c₀).q.map cc)) := rfl
  have low := low_curve ι ξ y 0 0 c.p.weight
  have ee : (c₀).e.natDegree = 0 := Nat.eq_zero_of_le_zero low.he
  refine c.f.reduce low.hE c.hd (congrArg Coef.E c.hc) ?_ (linear_factor c.rep.2.2.2.1 hN hY hv hw)
  intro he ha hb
  obtain ⟨_,_,hsize⟩ := c.f.order
  have hp : c.p.point.N.natDegree≤2 := by
    rw [c.f.left.2.1]
    exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le c.r.dw (by omega))) (by omega))
  have hne0 : (c₀).e ≠0 := by
    intro h
    apply c.he
    have heq : curve ι ξ y 0 s (part H 2 1)=0 := by rw [curve_part ι ξ y 0 s 0]; exact h
    rw [←add_zero c.v,←curve_eval,heq,eval_zero]
  change ((c₀).e^2*(C c.α⁻¹*curve ι ξ y 0 s P)).natDegree ≤ 2 at hp
  rw [←mul_assoc] at hp
  have hhot : (c₀).e^2*C c.α⁻¹ ≠0 := mul_ne_zero (pow_ne_zero 2 hne0) (C_ne_zero.mpr (inv_ne_zero c.p.nq))
  have hd : (curve ι ξ y 0 s P).natDegree≤2 := by
    by_cases h:curve ι ξ y 0 s P=0
    · simp [h]
    rw [natDegree_mul hhot h] at hp
    omega
  have hw0 : W.natDegree≤3 := by
    unfold W
    rw [←map_pow]
    exact (natDegree_C_mul_le ..).trans ((curve_width ..).trans (jet_degree (sensor_grade hsensor hd) c.hq))
  have := narrow_factor c.rep.2.2.2.1 hN hY hv hw he ee hw0
  omega

theorem Setup.sensor_shield [CharP k 2130706433] (h: Setup P Q H) : Shield (sensor P) := by
  obtain ⟨ha,hb,hc⟩ := sensor_bounds P h.py h.pdeg h.pz
  exact ⟨ha,hc,hb⟩

end
end Aster71.Plane.QuadTaylor.Singular.Fine
end
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
open FormalFlow Polynomial Vertical
open MvPolynomial (eval₂Hom)
variable {k K : Type} [Field k] [Field K] {ι : k →+* K} {ξ y s x : K} {σ : k →+* k}
  {τ : K →+* K} {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
private theorem line_pair {U V : K[X]} (hu : U.natDegree=1) (hv : V.natDegree=1)
    (hx : U.eval x=V.eval x) (hn : ¬∃m:K, V=C m*U) :
    X-C x ∣ U-V ∧ U-V ∣ X-C x := by
  have hz : U-V≠0 := by intro h;exact hn ⟨1,by rw [map_one,one_mul,sub_eq_zero.mp h]⟩
  have hd : (U-V).natDegree ≤ 1 := (natDegree_sub_le U V).trans (max_le hu.le hv.le)
  have he : (U-V).eval x=0 := by rw [eval_sub,hx,sub_self]
  obtain ⟨a,b,h⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  rw [h,eval_add,eval_mul,eval_C,eval_C,eval_X] at he
  have he' : b= -(a*x) := by linear_combination he
  have eq : U-V=C a*(X-C x) := by rw [h,he',map_neg,map_mul];ring
  have ha : a≠0 := by intro e;apply hz;rw [eq,e,map_zero,zero_mul]
  have hi : C a*C a⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ ha,map_one]
  rw [eq]
  exact ⟨dvd_mul_left ..,C a⁻¹,by rw [mul_right_comm,hi,one_mul]⟩

theorem Clash.divide [CharP K 2130706433] {c : Coef K[X]} {r : Roots c} {p q : Point c}
    {d : K} (f : Clash r p q τ d x)
    {U V : K[X]} (hu : U.natDegree=1) (hv : V.natDegree=1)
    (hx : U.eval x=V.eval x) (hn : ¬∃m:K, V=C m*U)
    (ha : f.A*V=f.A'*U) (hb : f.B*U=f.B'*V) :
    p.N-q.N ∣ (X-C x)*(p.Y+q.Y) ∧ p.N-q.N≠0 ∧ (p.N-q.N).natDegree≤3 := by
  have hw : (U-V)*((f.A-f.B)+(f.A'-f.B'))=(p.N-q.N)*(U+V) := by
    rw [f.left.2.1,f.right.2.1]
    linear_combination -2*ha -2*hb
  obtain ⟨_,g,hg⟩ := line_pair hu hv hx hn
  refine ⟨⟨g*((p.N-r.w)*(U+V)-(U-V)*(f.A'-f.B')),?_⟩,?_,?_⟩
  · rw [hg,f.left.2.2,f.right.2.2]
    linear_combination g*(p.N-r.w)*hw
  · intro hz
    rw [hz,zero_mul] at hw
    have hn' : U-V≠0 := by intro h;exact hn ⟨1,by rw [map_one,one_mul,sub_eq_zero.mp h]⟩
    have hh := congrArg (eval x) ((mul_eq_zero.mp hw).resolve_left hn')
    rw [eval_add,eval_sub,eval_sub,←f.meetA,←f.meetB,eval_zero] at hh
    have ht : (2:K)≠0 := by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp (by decide))
    exact mul_ne_zero ht (sub_ne_zero.mpr f.simple) (by linear_combination hh)
  · obtain ⟨h₁,h₂,h₃⟩ := f.order
    have h₄ := f.degA
    have h₅ := f.degB
    have hd := r.dw
    rw [f.left.2.1,f.right.2.1]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le ((natDegree_add_le ..).trans (max_le (by omega) (by omega))) (by omega)))
      ((natDegree_add_le ..).trans
      (max_le ((natDegree_add_le ..).trans (max_le (by omega) (by omega))) (by omega))))

theorem Contest.divide [CharP K 2130706433] (c : Contest ι ξ y s x σ τ P Q H)
    (hsensor : eval₂Hom ι ![ξ,y,c.v,s] (sensor P) ≠ 0) :
    c.p.point.N-c.q.point.N ∣ (X-C x)*(c.p.point.Y+c.q.point.Y) ∧
    c.p.point.N-c.q.point.N ≠ 0 ∧ (c.p.point.N-c.q.point.N).natDegree ≤ 3 := by
  obtain ⟨U,V,hu,hv,hx,-,hn,ha,hb⟩ := c.ratio hsensor
  exact c.f.divide hu hv hx hn ha hb

end Aster71.Plane.QuadTaylor.Singular.Fine
end
